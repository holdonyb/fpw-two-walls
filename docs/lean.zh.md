# 从实坐标命题读 Lean 4 形式化

[English](lean.en.md) · [PDF](lean.zh.pdf) · [TeX](tex/lean.zh.tex) · [Index / 目录](README.md)

直接核对数学结论时，先看[独立陈述](../lean/check/Neutral.lean)，再看[如何从证明库给出见证](../lean/check/LocalMatch.lean)。公开版只用一个 Lake 工程。复建命令在[执行说明](../lean/README.zh.md)。所有模块、声明类型、源码行和直接依赖可从[目录](../catalog/README.zh.md)查找。

## 1　检查机器究竟证明了什么

`Neutral.lean` 只导入 Mathlib 模块。为避开不同项目的内部约定，它把点写成两实数，单位方向由 $`d_1^2+d_2^2=1`$ 定义。点积直接展开。这里的单位圆与乘积空间默认采用的范数无关。

**几何。** `admissible` 要求外域连通、有限个有界连通开分量、分量闭包两两不交。每一分量的边界恰为一条实解析、导数处处非零的参数曲线的像。两个参数对应同一个边界点，当且仅当它们相差 $`2\pi`$ 的整数倍。`collision` 另要求两组均非空，开集及其闭包都严格不同，且有同向严格包含关系。没有要求小障碍闭包包含在大开障碍内。

**方程。** `solves` 先定义 $`u(x)=\exp(ik(d_1x_1+d_2x_2))+s(x)`$。检查 $`u`$ 在开障碍的补集上连续、在整个边界为零，在闭障碍的补集上为 $`C^2`$。用两条坐标方向的迭代 Fréchet 导数写出 $`\Delta u+k^2u=0`$。出射条件用沿 $`t\mapsto te`$ 的导数，阈值半径对所有单位 $`e`$ 通用。还要求存在同一 $`C,R>0`$，使

```math
\left|\sqrt r\,e^{-ikr}s(re)-F(e)\right|\le C/r
 \quad (r\ge R,\ |e|=1).
```

这比仅要求趋零的余项更强。

**量词。** `uniqueAt` 比较同一 $`k,d`$ 下的任意两个容许解，远场相同只对单位方向要求。`answer` 先量化 $`k>0`$ 和任意单位 $`d`$，再给出 $`D,E,s,F`$。同一对 $`s,F`$ 同时满足两个 `solves`。Lean 中函数可以定义在整个平面上，命题只在相应集合上约束其值。`defeats` 把每一对见证变成逐参数非唯一性，`neg` 再推出全称命题的否定。

## 2　怎样从实际的场得到否证

**构造。** `lean/FPW` 中，`Counterexample.lean` 将 `WallProblemCenter` 的归约实例化为实际中心密度。`Contract`、`Coordinates` 和 `RealPlane` 把物理条件写回实坐标。`LocalMatch.lean` 给出 `TwoWallsTest.matched_local` 与 `rejected_local`。对正问题的远场单值性另看第 5 节。

**核对见证。** 打开 [RealPlane.lean](../lean/FPW/RealPlane.lean)，从 `real_plane_counterexamples` 的类型开始。先取出两个开集、散射场、远场和总场，再看同时适用于两个障碍的那一条断言。实坐标核验文件把该断言分别用于两个集合。证明需要调整并集等式的方向、拆出边界参数的解析性和非零导数，并把总场代回方程。

**关键一步。** 两份解使用同一远场函数，因此在单位圆上的相等性由自反性给出。若固定参数下唯一性成立，就得到两集合相等，与已构造的真包含矛盾。反例没有把非唯一性预设为任何几何或解条件。

## 3　主文与源码如何对应

**基准模与几何。** `BesselZeros`、`HankelPhysical`、`HankelOrders`、`NicholsonIdentity`、`ModeBlock` 和 `ModeBanach` 覆盖参考零点、出射径向函数、严格模比较与有界逆。`ShapeGeometry`、`ExteriorConnected`、`Geometry`、`PhysicalAssembly` 和 `Scaling` 处理两条真壁、闭包、分量间隔、连通外域和任意物理参数。

**中心求解。** 主文用固定外圆的出射边界算子。Lean 用层势构造实际解。`WallLayerKernel`、`WallDivide`、`WallLayerShape` 控制运动曲线上的对角奇性。`WallDiagonal.sourceRadius` 对 $`|n|=1`$ 取内部辅助半径 $`a/2`$，其余模取 $`a`$。这样处理 $`J_1(a)=0`$ 的两个共振模。`WallSolve` 构造修正的逆，`DeformedRadiator` 等核对物理场。辅助源藏在中心障碍内部，外域方程右端仍为零。

在实坐标匹配之外，`LayerCheck.lean` 把解析性、左右逆和物理迹并列。设修正迹算子为 $`A(g)`$，则局部 $`I(g)=-\operatorname{response}(g)`$ 满足 $`A(g)I(g)q=q,\ I(g)A(g)f=f`$。负号来自求解 $`Af=-q`$。积分迹的几乎处处陈述还须借连续性升为逐点零边界，见 `WallSolve.response_pointwise`。此处只需要基圆附近的修正算子可逆。

**带宽和选壁。** `StripKernel`、`StripInverse`、`StripCauchy`、`WallModesODE` 连接真实 Fourier 模与实柱估计。`WallProjection` 处理移频，`ImplicitWall` 解投影方程，`WallFlux.recover_zero` 消去最后标量。`CenterSolveRotation` 与 `WallRecovery` 负责壁的实解析性。Lean 用 `RegularInput` 和 `RegularEvaluation` 的双向系数表示局部正则解，工作半径也放大为 $`10(1+b+ae^{2L})`$。旋转正则性针对实际使用的输入验证。

**真实盘组与反馈。** `RingGeometry`、`Oscillation`、`Circulant` 处理盘组与相互作用。`CircleSelf`、`CrossDisk`、`HankelArrayInverse` 解包括非常模的边界问题。`FocusSums`、`FocusWall` 检查离散和、近似与盘壁。`ArrayCoupling`、`CenterCoupling`、`FeedbackAssembly`、`CoupledSelection`、`PhysicalReduction` 选择同时满足约束的有限参数。`Realization` 的 `LocalLaws.realize` 装配同一个有效背景下的场。

## 4　哪些数字可以复查

Lean 和 Mathlib 均固定在 4.31.0。计入根模块，公开工程有 164 个模块、7,194 条声明记录，其中定理类 5,841 条。统计包含编译器生成的辅助声明。模块与声明名共同定位一条记录。独立陈述、类型匹配和层势核对文件在库入口之外，另行编译和回放。

逐声明追溯公理，主入口只用 `propext`、`Classical.choice`、`Quot.sound`。普通回放检查项目模块集合，`leanchecker --fresh` 从空环境回放入口的导入闭包。项目编译复用了已有的固定版本第三方依赖。两种回放使用同一个 Lean 内核。外部数学同行评审仍是单独的工作。

## 5　从解对到远场映射

见 `ForwardMap.lean`。`Solution.sameData` 证明同一配置的任意两个容许解有相同远场。`Difference` 和各 `Flux` 模块给出截断、弱积分、径向通量极限和由连续性获得的逐方向相等。使用的是远场数据单值性。`farFieldMap` 的定义域为有解配置，`farFieldMap_not_injective` 与 `no_injective_solver` 给出映射版本。反例自身已经为两侧提供存在性，故不需要附加“所有障碍都可解”的公理。

本目录核验主结论。PI526 的谱分裂、远隔复制、等径微盘以及七篇相关笔记按各自的数学论证阅读，不能从主文的 Lean 验收记录推出它们也获得了形式化认证。
