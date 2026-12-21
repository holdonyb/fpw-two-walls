# 一套 Lean 4 证明的复现路径

[English](README.md) · [中文首页](../README.zh.md) · [数学与源码对照](../docs/lean.zh.md) · [完整模块表](../catalog/lean/primary.zh.md)

## 从数学陈述入手

1. 先读 [check/Neutral.lean](check/Neutral.lean)。这个文件只导入 Mathlib。在 `ℝ × ℝ` 上，`admissible` 写出几何条件，`solves` 写出单位入射、Helmholtz 方程、声软零迹、Sommerfeld 条件和全角复远场的统一余项。`answer` 先量化波数和入射方向，再给出非空的不同障碍及公共散射场与远场。
2. [check/LocalMatch.lean](check/LocalMatch.lean) 从 [FPW.real_plane_counterexamples](FPW/RealPlane.lean) 逐项给出 `TwoWallsTest.matched_local` 和 `TwoWallsTest.rejected_local`。用这两个短文件核对命题是否符合原问题。
3. [FPW.lean](FPW.lean) 是证明库入口。构造见 [Counterexample](FPW/Counterexample.lean) 与 [Expanded](FPW/Expanded.lean)，正问题数据的单值性与可实现障碍上远场映射的非单射性见 [ForwardMap](FPW/ForwardMap.lean)。
4. [check/LayerCheck.lean](check/LayerCheck.lean) 还单独检查运动内壁的层势算子及逆。三个检查文件均使用同一份证明库或它的依赖。它们不作为假设导入主证明。

## 构建与回放

使用启用 Elan 的 Lean 4.31.0、[固定的 Mathlib 与其他依赖](lake-manifest.json)、Python 3.11 以及可选的 PowerShell 7。首次安装需要网络和足够的磁盘空间。以下命令从仓库根目录开始。

```sh
cd lean
lake exe cache get
pwsh -NoProfile -File ./verify.ps1 -Threads 3 -Fresh
python -I -B -W error -X utf8 check_contract.py --threads 3
```

可以不使用 PowerShell。从 `lean` 目录执行以下命令，每行成功后再运行下一行。

```sh
lake --no-ansi --wfail build FPW
lake --no-ansi --wfail --no-build build FPW
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env leanchecker -v FPW
lake env leanchecker --fresh -v FPW
python -I -B -W error -X utf8 check_contract.py --threads 3
```

[verify.ps1](verify.ps1) 还会比较所有项目模块与两份回放记录中的模块清单。[check_contract.py](check_contract.py) 先从搜索路径排除本工程编译结果，再编译实坐标问题。随后它开放已编译的证明库用于另外两项检查。所有测试均要求成功退出。每次运行的记录在 `record` 下，示例见[本次发布核验](release-checks/README.zh.md)。

## 验收范围

[Audit.lean](Audit.lean) 遍历 164 个项目模块中的全部 7,194 条声明记录，拒绝项目自设公理，检查依赖只用 `propext`、`Classical.choice`、`Quot.sound`。其中 5,841 条被归为定理，包括自动生成的辅助项。若需打印更多定理，可运行 `lake env lean Inspect.lean`。

`--fresh` 重建检查器环境。本次构建使用已锁定的第三方依赖缓存。人工仍需检查陈述、物理解读及书面证明。反例允许任意有限多分量，构造出的障碍均不连通，外部连通。补篇、历史路线和学生读本没有整体形式化。
