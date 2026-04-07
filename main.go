package main

import (
	_ "embed"
	"fmt"
	"math/rand"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"sync/atomic"
	"syscall"
	"time"
	"unsafe"

	"fyne.io/fyne/v2"
	"fyne.io/fyne/v2/app"
	"fyne.io/fyne/v2/container"
	"fyne.io/fyne/v2/dialog"
	"fyne.io/fyne/v2/driver/desktop"
	"fyne.io/fyne/v2/widget"
)

//go:embed icon.png
var iconData []byte

// ── Win32 ─────────────────────────────────────────────────────────────────────

var (
	user32                  = syscall.NewLazyDLL("user32.dll")
	kernel32                = syscall.NewLazyDLL("kernel32.dll")
	shell32                 = syscall.NewLazyDLL("shell32.dll")
	ole32                   = syscall.NewLazyDLL("ole32.dll")
	shBrowseForFolder       = shell32.NewProc("SHBrowseForFolderW")
	shGetPathFromIDList     = shell32.NewProc("SHGetPathFromIDListW")
	coTaskMemFree           = ole32.NewProc("CoTaskMemFree")
	coInitializeEx          = ole32.NewProc("CoInitializeEx")
	keybdEvent              = user32.NewProc("keybd_event")
	procSetWindowsHookExW   = user32.NewProc("SetWindowsHookExW")
	procUnhookWindowsHookEx = user32.NewProc("UnhookWindowsHookEx")
	procCallNextHookEx      = user32.NewProc("CallNextHookEx")
	procPostMessageW        = user32.NewProc("PostMessageW")
	procMapVirtualKeyW      = user32.NewProc("MapVirtualKeyW")
	procEnumWindows         = user32.NewProc("EnumWindows")
	procGetWindowTID        = user32.NewProc("GetWindowThreadProcessId")
	procIsWindowVisible     = user32.NewProc("IsWindowVisible")
	procOpenProcess         = kernel32.NewProc("OpenProcess")
	procQueryFullProcName   = kernel32.NewProc("QueryFullProcessImageNameW")
	procCloseHandle         = kernel32.NewProc("CloseHandle")
	procGetWindowTextW      = user32.NewProc("GetWindowTextW")
)

const (
	WH_KEYBOARD_LL                    = 13
	WM_KEYDOWN                        = 0x0100
	WM_KEYUP                          = 0x0101
	WM_SYSKEYDOWN                     = 0x0104
	KEYEVENTF_KEYUP                   = 0x0002
	MAPVK_VK_TO_VSC                   = 0
	PROCESS_QUERY_LIMITED_INFORMATION = 0x1000

	VK_BACK   = 0x08
	VK_TAB    = 0x09
	VK_RETURN = 0x0D
	VK_ESCAPE = 0x1B
	VK_SPACE  = 0x20
	VK_R      = 0x52
	VK_X      = 0x58
	VK_NUM_0  = 0x30
)

const (
	BIF_RETURNONLYFSDIRS     = 0x0001
	BIF_NEWDIALOGSTYLE       = 0x0040
	COINIT_APARTMENTTHREADED = 0x2
)

type BROWSEINFO struct {
	HwndOwner      uintptr
	PidlRoot       uintptr
	PszDisplayName uintptr
	LpszTitle      uintptr
	UlFlags        uint32
	Lpfn           uintptr
	LParam         uintptr
	IImage         int32
}

// pickFolder shows the native Windows folder picker dialog.
func pickFolder() string {
	title, _ := syscall.UTF16PtrFromString("选择游戏安装目录")
	var displayBuf [syscall.MAX_PATH]uint16
	bi := BROWSEINFO{
		PszDisplayName: uintptr(unsafe.Pointer(&displayBuf[0])),
		LpszTitle:      uintptr(unsafe.Pointer(title)),
		UlFlags:        BIF_RETURNONLYFSDIRS | BIF_NEWDIALOGSTYLE,
	}
	pidl, _, _ := shBrowseForFolder.Call(uintptr(unsafe.Pointer(&bi)))
	if pidl == 0 {
		return ""
	}
	defer coTaskMemFree.Call(pidl)
	var pathBuf [syscall.MAX_PATH]uint16
	ret, _, _ := shGetPathFromIDList.Call(pidl, uintptr(unsafe.Pointer(&pathBuf[0])))
	if ret == 0 {
		return ""
	}
	return syscall.UTF16ToString(pathBuf[:])
}

type KBDLLHOOKSTRUCT struct {
	VkCode      uint32
	ScanCode    uint32
	Flags       uint32
	Time        uint32
	DwExtraInfo uintptr
}

// ── App State ─────────────────────────────────────────────────────────────────

var (
	hookHandle uintptr
	hookCb     uintptr

	// key capture
	captureTarget int32       = 0
	capturedCh    chan uint16 = make(chan uint16, 1)

	emojiVK    uint16 = VK_TAB
	startHotVK uint16 = 0
	stopHotVK  uint16 = 0

	running     int32 // atomic
	launcherDir string

	// UI refs
	mainWin        fyne.Window
	statusLabel    *widget.Label
	startBtn       *widget.Button
	emojiLabel     *widget.Label
	startHotLabel  *widget.Label
	stopHotLabel   *widget.Label
	numberEdit     *widget.Entry
	holdEdit       *widget.Entry
	stepEdit       *widget.Entry
	loopEdit       *widget.Entry
	targetCheck    *widget.Check
	targetProcEdit *widget.Entry
	mountCheck     *widget.Check
)

// ── VK name ───────────────────────────────────────────────────────────────────

func vkName(vk uint16) string {
	switch vk {
	case VK_BACK:
		return "Backspace"
	case VK_TAB:
		return "Tab"
	case VK_RETURN:
		return "Enter"
	case VK_ESCAPE:
		return "Esc"
	case VK_SPACE:
		return "Space"
	case 0x25:
		return "Left"
	case 0x26:
		return "Up"
	case 0x27:
		return "Right"
	case 0x28:
		return "Down"
	case 0x2E:
		return "Delete"
	case 0x10:
		return "Shift"
	case 0x11:
		return "Ctrl"
	case 0x12:
		return "Alt"
	}
	switch {
	case vk >= 0x41 && vk <= 0x5A:
		return string(rune(vk))
	case vk >= 0x30 && vk <= 0x39:
		return string(rune(vk))
	case vk >= 0x70 && vk <= 0x7B:
		return fmt.Sprintf("F%d", vk-0x6F)
	case vk >= 0x60 && vk <= 0x69:
		return fmt.Sprintf("Num%d", vk-0x60)
	}
	return fmt.Sprintf("VK_%02X", vk)
}

// ── Find target window ────────────────────────────────────────────────────────

type winInfo struct {
	hwnd  uintptr
	pid   uint32
	title string
}

// findAllWindows returns all visible windows whose process name matches exeName (case-insensitive).
func findAllWindows(exeName string) []winInfo {
	target := strings.ToUpper(exeName)
	var results []winInfo

	cb := syscall.NewCallback(func(hwnd, _ uintptr) uintptr {
		vis, _, _ := procIsWindowVisible.Call(hwnd)
		if vis == 0 {
			return 1
		}
		var pid uint32
		procGetWindowTID.Call(hwnd, uintptr(unsafe.Pointer(&pid)))

		hProc, _, _ := procOpenProcess.Call(PROCESS_QUERY_LIMITED_INFORMATION, 0, uintptr(pid))
		if hProc == 0 {
			return 1
		}
		defer procCloseHandle.Call(hProc)

		var pathBuf [512]uint16
		size := uint32(len(pathBuf))
		procQueryFullProcName.Call(hProc, 0, uintptr(unsafe.Pointer(&pathBuf[0])), uintptr(unsafe.Pointer(&size)))
		if !strings.HasSuffix(strings.ToUpper(syscall.UTF16ToString(pathBuf[:size])), target) {
			return 1
		}

		var titleBuf [256]uint16
		procGetWindowTextW.Call(hwnd, uintptr(unsafe.Pointer(&titleBuf[0])), uintptr(len(titleBuf)))
		title := syscall.UTF16ToString(titleBuf[:])
		if title == "" {
			title = "(无标题)"
		}
		results = append(results, winInfo{hwnd: hwnd, pid: pid, title: title})
		return 1
	})
	procEnumWindows.Call(cb, 0)
	return results
}

// pickWindow shows a Fyne list dialog when multiple windows match.
// Blocks the calling goroutine until the user picks or cancels.
func pickWindow(windows []winInfo) uintptr {
	result := make(chan uintptr, 1)
	selected := -1

	items := make([]string, len(windows))
	for i, w := range windows {
		items[i] = fmt.Sprintf("[PID %d]  %s", w.pid, w.title)
	}

	lst := widget.NewList(
		func() int { return len(items) },
		func() fyne.CanvasObject { return widget.NewLabel("") },
		func(id widget.ListItemID, obj fyne.CanvasObject) {
			obj.(*widget.Label).SetText(items[id])
		},
	)
	lst.OnSelected = func(id widget.ListItemID) { selected = int(id) }

	d := dialog.NewCustomConfirm(
		fmt.Sprintf("找到 %d 个同名窗口，请选择目标：(可以逐个尝试)", len(windows)),
		"确定", "取消",
		container.NewScroll(lst),
		func(confirmed bool) {
			if confirmed && selected >= 0 {
				result <- windows[selected].hwnd
			} else {
				result <- 0
			}
		},
		mainWin,
	)
	d.Resize(fyne.NewSize(420, 260))
	d.Show()

	return <-result
}

// ── Key press ─────────────────────────────────────────────────────────────────

// pressKeyGlobal sends a key via keybd_event (goes to foreground window).
func pressKeyGlobal(vk uint16, hold time.Duration) {
	keybdEvent.Call(uintptr(vk), 0, 0, 0)
	time.Sleep(hold)
	keybdEvent.Call(uintptr(vk), 0, KEYEVENTF_KEYUP, 0)
}

// pressKeyTo sends WM_KEYDOWN/WM_KEYUP directly to a specific window handle.
func pressKeyTo(hwnd uintptr, vk uint16, hold time.Duration) {
	sc, _, _ := procMapVirtualKeyW.Call(uintptr(vk), MAPVK_VK_TO_VSC)
	lDown := uintptr(1) | (sc << 16)
	lUp := uintptr(1) | (sc << 16) | (1 << 30) | (1 << 31)
	procPostMessageW.Call(hwnd, WM_KEYDOWN, uintptr(vk), lDown)
	time.Sleep(hold)
	procPostMessageW.Call(hwnd, WM_KEYUP, uintptr(vk), lUp)
}

func pressKey(hwnd uintptr, vk uint16, hold time.Duration) {
	if hwnd != 0 {
		pressKeyTo(hwnd, vk, hold)
	} else {
		pressKeyGlobal(vk, hold)
	}
}

// ── Keyboard hook ─────────────────────────────────────────────────────────────

func hookProc(nCode, wParam, lParam uintptr) uintptr {
	if int32(nCode) >= 0 && (wParam == WM_KEYDOWN || wParam == WM_SYSKEYDOWN) {
		kb := (*KBDLLHOOKSTRUCT)(unsafe.Pointer(lParam))
		vk := uint16(kb.VkCode)

		if atomic.LoadInt32(&captureTarget) != 0 {
			atomic.StoreInt32(&captureTarget, 0)
			select {
			case capturedCh <- vk:
			default:
			}
			return 1
		}

		if startHotVK != 0 && vk == startHotVK && atomic.LoadInt32(&running) == 0 {
			go clickStart()
			return 1
		}
		if stopHotVK != 0 && vk == stopHotVK && atomic.LoadInt32(&running) != 0 {
			clickStop()
			return 1
		}
	}
	ret, _, _ := procCallNextHookEx.Call(hookHandle, nCode, wParam, lParam)
	return ret
}

func installHook() {
	hookCb = syscall.NewCallback(hookProc)
	hookHandle, _, _ = procSetWindowsHookExW.Call(WH_KEYBOARD_LL, hookCb, 0, 0)
}

// ── Key capture helper ────────────────────────────────────────────────────────

func captureKey(target int32, lbl *widget.Label, onCapture func(vk uint16)) {
	prev := lbl.Text
	select {
	case <-capturedCh:
	default:
	}
	lbl.SetText("请按任意键...")
	atomic.StoreInt32(&captureTarget, target)

	go func() {
		select {
		case vk := <-capturedCh:
			onCapture(vk)
			lbl.SetText(vkName(vk))
		case <-time.After(8 * time.Second):
			atomic.StoreInt32(&captureTarget, 0)
			lbl.SetText(prev)
		}
	}()
}

// ── Loop ─────────────────────────────────────────────────────────────────────

func jitter(d time.Duration) time.Duration {
	return time.Duration(float64(d) * (1.0 + rand.Float64()*0.2))
}

func sleepCheck(d time.Duration) bool {
	end := time.Now().Add(d)
	for time.Now().Before(end) {
		if atomic.LoadInt32(&running) == 0 {
			return false
		}
		time.Sleep(50 * time.Millisecond)
	}
	return true
}

// runLoop: [R → X →] emojiKey → number → Esc, repeat
// mount=true prepends R and X to the sequence.
func runLoop(hwnd uintptr, emojiKey uint16, number int, hold, step, loop time.Duration, mount bool) {
	var seq []uint16
	if mount {
		seq = []uint16{VK_R, VK_X, emojiKey, uint16(VK_NUM_0 + number), VK_ESCAPE}
	} else {
		seq = []uint16{emojiKey, uint16(VK_NUM_0 + number), VK_ESCAPE}
	}
	for atomic.LoadInt32(&running) == 1 {
		for _, vk := range seq {
			if atomic.LoadInt32(&running) == 0 {
				return
			}
			pressKey(hwnd, vk, jitter(hold))
			if !sleepCheck(jitter(step)) {
				return
			}
		}
		if loop > 0 {
			if !sleepCheck(jitter(loop)) {
				return
			}
		}
	}
}

// ── Start / Stop ──────────────────────────────────────────────────────────────

func parseInt(s string, def int) int {
	v, err := strconv.Atoi(strings.TrimSpace(s))
	if err != nil || v < 0 {
		return def
	}
	return v
}

func parseSeconds(s string, defSec float64) time.Duration {
	v, err := strconv.ParseFloat(strings.TrimSpace(s), 64)
	if err != nil || v < 0 {
		v = defSec
	}
	return time.Duration(v * float64(time.Second))
}

func clickStart() {
	if atomic.LoadInt32(&running) != 0 {
		return
	}
	number := parseInt(numberEdit.Text, 1)
	if number < 0 || number > 9 {
		dialog.ShowError(fmt.Errorf("数字键须在 0–9 之间"), mainWin)
		return
	}
	hold := parseSeconds(holdEdit.Text, 0.1)
	step := parseSeconds(stepEdit.Text, 2)
	loop := parseSeconds(loopEdit.Text, 60)
	emojiKey := emojiVK
	mount := mountCheck.Checked

	// Resolve target window once at start
	var hwnd uintptr
	if targetCheck.Checked {
		procName := strings.TrimSpace(targetProcEdit.Text)
		if procName == "" {
			dialog.ShowError(fmt.Errorf("请填写目标进程名"), mainWin)
			return
		}
		wins := findAllWindows(procName)
		switch len(wins) {
		case 0:
			dialog.ShowInformation("未找到进程",
				fmt.Sprintf("未找到进程 %s 的窗口\n请先启动该程序再开始", procName),
				mainWin)
			return
		case 1:
			hwnd = wins[0].hwnd
		default:
			hwnd = pickWindow(wins)
			if hwnd == 0 {
				return
			}
		}
	}

	atomic.StoreInt32(&running, 1)
	startBtn.SetText("停止")

	go func() {
		for i := 5; i >= 1; i-- {
			if atomic.LoadInt32(&running) == 0 {
				return
			}
			statusLabel.SetText(fmt.Sprintf("倒计时 %d 秒...", i))
			if !sleepCheck(time.Second) {
				return
			}
		}

		target := "全局"
		if hwnd != 0 {
			target = targetProcEdit.Text
		}
		statusLabel.SetText(fmt.Sprintf(
			"运行中 [%s]  表情键=%s  数字=%d  按住=%.2fs  间隔=%.1fs(±20%%)",
			target, vkName(emojiKey), number, hold.Seconds(), step.Seconds(),
		))

		runLoop(hwnd, emojiKey, number, hold, step, loop, mount)

		if atomic.CompareAndSwapInt32(&running, 1, 0) {
			startBtn.SetText("开始")
			statusLabel.SetText("状态：已停止")
		}
	}()
}

func clickStop() {
	if atomic.LoadInt32(&running) == 0 {
		return
	}
	atomic.StoreInt32(&running, 0)
	startBtn.SetText("开始")
	statusLabel.SetText("状态：已停止")
}

// ── Main ──────────────────────────────────────────────────────────────────────

func main() {
	coInitializeEx.Call(0, COINIT_APARTMENTTHREADED)
	installHook()
	defer procUnhookWindowsHookEx.Call(hookHandle)

	a := app.NewWithID("com.jahom.luoke")
	iconRes := fyne.NewStaticResource("icon.png", iconData)
	a.SetIcon(iconRes)
	mainWin = a.NewWindow("洛克刷花助手 v1.0")
	mainWin.SetIcon(iconRes)
	mainWin.Resize(fyne.NewSize(460, 620))
	mainWin.SetFixedSize(false)

	// ── 按键序列配置 ──
	mountCheck = widget.NewCheck("是否上下马 (R → X)", nil)
	mountCheck.Checked = true

	emojiLabel = widget.NewLabel("Tab")
	emojiBtn := widget.NewButton("录制", func() {
		captureKey(1, emojiLabel, func(vk uint16) { emojiVK = vk })
	})

	numberEdit = widget.NewEntry()
	numberEdit.SetText("2")
	holdEdit = widget.NewEntry()
	holdEdit.SetText("0.1")
	stepEdit = widget.NewEntry()
	stepEdit.SetText("2")
	loopEdit = widget.NewEntry()
	loopEdit.SetText("10")

	seqForm := widget.NewForm(
		widget.NewFormItem("表情键", container.NewBorder(nil, nil, nil, emojiBtn, emojiLabel)),
		widget.NewFormItem("鞠躬键 (0–9)", numberEdit),
		widget.NewFormItem("按住时长 (秒)", holdEdit),
		widget.NewFormItem("按键间隔 (秒) ±20%", stepEdit),
		widget.NewFormItem("每轮间隔 (秒) ±20%", loopEdit),
	)

	seqCard := widget.NewCard("按键序列", "[R→X→] 表情键 → 数字 → Esc",
		container.NewVBox(mountCheck, widget.NewSeparator(), seqForm))

	// ── 目标进程 ──
	targetCheck = widget.NewCheck("启用定向发送（不影响其他窗口）", nil)
	targetCheck.Checked = true
	targetProcEdit = widget.NewEntry()
	targetProcEdit.SetText("NRC-Win64-Shipping.exe")
	targetProcEdit.SetPlaceHolder("目标进程 .exe 名称，大小写不敏感")

	targetCard := widget.NewCard("目标进程", "",
		container.NewVBox(
			targetCheck,
			widget.NewForm(widget.NewFormItem("进程名", targetProcEdit)),
		))

	// ── 全局快捷键 ──
	startHotLabel = widget.NewLabel("无")
	startHotBtn := widget.NewButton("录制", func() {
		captureKey(2, startHotLabel, func(vk uint16) { startHotVK = vk })
	})
	stopHotLabel = widget.NewLabel("无")
	stopHotBtn := widget.NewButton("录制", func() {
		captureKey(3, stopHotLabel, func(vk uint16) { stopHotVK = vk })
	})

	hotCard := widget.NewCard("全局快捷键", "",
		widget.NewForm(
			widget.NewFormItem("开始快捷键", container.NewBorder(nil, nil, nil, startHotBtn, startHotLabel)),
			widget.NewFormItem("停止快捷键", container.NewBorder(nil, nil, nil, stopHotBtn, stopHotLabel)),
		))

	// ── 状态 + 按钮 ──
	statusLabel = widget.NewLabel("状态：已停止")
	statusLabel.Alignment = fyne.TextAlignCenter
	statusLabel.Wrapping = fyne.TextWrapWord

	startBtn = widget.NewButton("开始", func() {
		if atomic.LoadInt32(&running) == 0 {
			go clickStart()
		} else {
			clickStop()
		}
	})
	startBtn.Importance = widget.HighImportance

	// ── 一键多开 ──
	launcherDirLabel := widget.NewLabel("未选择")
	launcherDirLabel.Wrapping = fyne.TextWrapWord
	launchBtn := widget.NewButton("一键多开", func() {
		go func() {
			exec.Command("taskkill", "/F", "/IM", "nrc_launcher.exe").Run()
			time.Sleep(500 * time.Millisecond)
			exePath := filepath.Join(launcherDir, "launcher", "nrc_launcher.exe")
			cmd := exec.Command(exePath)
			cmd.Dir = filepath.Dir(exePath)
			if err := cmd.Start(); err != nil {
				dialog.ShowError(fmt.Errorf("启动失败，请确认游戏目录。不支持wegame版: %v", err), mainWin)
			}
		}()
	})
	launchBtn.Importance = widget.HighImportance
	launchBtn.Disable()

	browseBtn := widget.NewButton("浏览", func() {
		go func() {
			path := pickFolder()
			if path == "" {
				return
			}
			launcherDir = path
			launcherDirLabel.SetText(path)
			launchBtn.Enable()
		}()
	})

	multiCard := widget.NewCard("多开工具", "",
		container.NewVBox(
			widget.NewForm(widget.NewFormItem("游戏目录（不支持wegame版）",
				container.NewBorder(nil, nil, nil, browseBtn, launcherDirLabel))),
			launchBtn,
		))

	byLabel := container.NewBorder(nil, nil,
		widget.NewLabelWithStyle("本软件仅供学习研究使用，对产生一切后果概不负责", fyne.TextAlignLeading, fyne.TextStyle{Italic: true}),
		widget.NewLabelWithStyle("by: Jahom", fyne.TextAlignTrailing, fyne.TextStyle{Italic: true}),
	)

	content := container.NewVBox(
		seqCard,
		targetCard,
		hotCard,
		multiCard,
		widget.NewSeparator(),
		statusLabel,
		startBtn,
		byLabel,
	)

	mainWin.SetContent(container.NewPadded(content))

	// ── 配置持久化 ──
	prefs := a.Preferences()

	saveConfig := func() {
		prefs.SetInt("emojiVK", int(emojiVK))
		prefs.SetInt("startHotVK", int(startHotVK))
		prefs.SetInt("stopHotVK", int(stopHotVK))
		prefs.SetString("number", numberEdit.Text)
		prefs.SetString("hold", holdEdit.Text)
		prefs.SetString("step", stepEdit.Text)
		prefs.SetString("loop", loopEdit.Text)
		prefs.SetBool("targetEnabled", targetCheck.Checked)
		prefs.SetString("targetProc", targetProcEdit.Text)
		prefs.SetBool("mount", mountCheck.Checked)
		prefs.SetString("launcherDir", launcherDir)
	}

	// 加载上次配置
	if v := prefs.Int("emojiVK"); v != 0 {
		emojiVK = uint16(v)
		emojiLabel.SetText(vkName(emojiVK))
	}
	if v := prefs.Int("startHotVK"); v != 0 {
		startHotVK = uint16(v)
		startHotLabel.SetText(vkName(startHotVK))
	}
	if v := prefs.Int("stopHotVK"); v != 0 {
		stopHotVK = uint16(v)
		stopHotLabel.SetText(vkName(stopHotVK))
	}
	if v := prefs.String("number"); v != "" {
		numberEdit.SetText(v)
	}
	if v := prefs.String("hold"); v != "" {
		holdEdit.SetText(v)
	}
	if v := prefs.String("step"); v != "" {
		stepEdit.SetText(v)
	}
	if v := prefs.String("loop"); v != "" {
		loopEdit.SetText(v)
	}
	targetCheck.SetChecked(prefs.BoolWithFallback("targetEnabled", true))
	if v := prefs.String("targetProc"); v != "" {
		targetProcEdit.SetText(v)
	}
	mountCheck.SetChecked(prefs.BoolWithFallback("mount", true))
	if v := prefs.String("launcherDir"); v != "" {
		launcherDir = v
		launcherDirLabel.SetText(v)
		launchBtn.Enable()
	}

	// ── 关闭拦截：询问后台还是退出 ──
	mainWin.SetCloseIntercept(func() {
		saveConfig()
		dialog.ShowCustomConfirm("关闭", "后台运行", "直接关闭",
			widget.NewLabel("请选择关闭方式："),
			func(background bool) {
				if background {
					mainWin.Hide()
				} else {
					a.Quit()
				}
			}, mainWin)
	})

	// 系统托盘
	if desk, ok := a.(desktop.App); ok {
		desk.SetSystemTrayIcon(iconRes)
		desk.SetSystemTrayMenu(fyne.NewMenu("洛克刷花助手",
			fyne.NewMenuItem("显示窗口", func() { mainWin.Show() }),
			fyne.NewMenuItemSeparator(),
			fyne.NewMenuItem("退出", func() { saveConfig(); a.Quit() }),
		))
	}

	mainWin.ShowAndRun()
}
