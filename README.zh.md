# 一次入射，两条零壁

**[Nonuniqueness in planar inverse obstacle scattering for a single incident plane wave](paper/Yin-Nonuniqueness-Planar-Scattering.pdf)**

Peijie Yin · SenseDynamics.ai · [下载英文论文全文（PDF，21 页）](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.2.0/Yin-Nonuniqueness-Planar-Scattering.pdf) · [LaTeX 源码](paper/)

[English](README.md) · [中文合订本 PDF](docs/volume.zh.pdf) · [中文论文 PDF](docs/paper.zh.pdf) · [Lean 4 源码与回放](lean/README.zh.md) · [全目录](docs/README.md)

**一个指定平面波，即使测得所有方向的精确复远场，也不能唯一确定任意有限多分量的二维声软障碍。** 本文给出存在性反例及 Lean 4 证明。构造出的每个障碍自身不连通，外域连通。**单个 Jordan 域的情形仍未由本例解决。**

![两组共享外围圆盘的障碍。中心从内壁填到外部零壁。](docs/figures/samefield.zh.png)

*在白点 X 放一只接收器。把中心填到左图的虚线，它的两个读数都会保留。金色小盘的数量、距离和半径仅作示意。*

## 只能改圆盘的大小，怎么让回声朝想要的方向叠加？

在纸上画四支箭头，依次向右、向上、向左、向下，长度都是 2。它们首尾相接，正好回到原点。现在只许改长度。把第一支加长一格、第三支缩短一格。竖直方向仍抵消，水平方向还剩 3 − 1 = 2。四支平均，向右半格。

最难的是，盘子收到的波本身也在转。上面那支“向右”的箭头，到了下一个位置，就可能朝左了。怎样预先把这种变化算进每只盘的半径？打开[中文合订本](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.1.0/volume.zh.pdf)第 3 页第 9 题。三个页码分别带你去看四支箭头（第 110 页）、推导调制公式（第 161 页）、核对声波来回传播的相位（第 38 页）。

- [跨学科预备课](docs/background.zh.md) · [单独下载 PDF](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.1.0/background.zh.pdf)。读到某个概念卡住，可以直接点读本里的预备课。比如用热传导算出为什么半径缩到千分之一，响应却只减半，再回到声波重算常数。
- [高中读本](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.1.0/school.zh.pdf)从一秒钟里声压怎样变化讲起。试着只看两张照片，挑出哪条线真的可以砌成墙。
- [本科读本](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.1.0/college.zh.pdf)把几乎安静的圆调到精确安静。算到第 4 节，你能说出在 45° 处两条线分别该往哪边挪。
- [证明导读](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.1.0/proof.zh.pdf)追问为什么能排除许多入射，偏偏漏掉一束，以及为什么算完前一百种起伏还不能停。

[下载双语实验室](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.1.0/lab.html)，用浏览器打开即可离线拖动时间、放置探针、改变方向数和调节壁形。也可直接看[图与原始数据](docs/figures/README.zh.md)或[复算书中例题](tools/worked_examples.py)。

## 定理

任给波数 $k>0$ 和单位入射方向 $d$，都存在有限个公共被动声软圆盘组成的非空集合 $B$ 和两个有界正则实解析 Jordan 域 $H,O$。内域闭包严格位于外域内部，盘组与外域闭包正距分离，每一组内的分量闭包两两不交。取

```math
 D_- = B\sqcup H,\qquad D_+ = B\sqcup O .
```

对同一束单位平面波 $e^{ikd\cdot x}$，两组总场在共同外域逐点相等。散射场满足 Sommerfeld 辐射条件。特别地，

```math
 D_-\subsetneq D_+,\quad \overline{D_-}\subsetneq\overline{D_+},
 \qquad F_{D_-}(\omega;d,k)=F_{D_+}(\omega;d,k)\quad(\omega\in S^1).
```

两次实验的公共盘完全相同，所以小障碍的闭包并不包含在大障碍的开集内。构造依赖给定的波数和方向，没有要求同一对障碍适用于所有入射。

## 为什么会相同

1. 一阶 Bessel 模有两条同心零圆。对足够接近这个参考波的局部背景，实线性逆和通量守恒允许两条壁一起变形，仍是精确零壁。
2. 用有限个无源小盘把单束入射在中心附近合成为所需的局部背景。离散振荡和控制盘间相互作用，边界积分方程保留全部角模。
3. 联立中心和盘组的多重散射，在固定的有限阵列上求得精确不动点。第一组的解已经满足第二组的边界条件，直接限制到较小外域即可。

## 阅读与复查

| 目的 | 中文 | English |
|---|---|---|
| 直接读合订本 | [195 页 PDF](docs/volume.zh.pdf) | [209-page PDF](docs/volume.en.pdf) |
| 阅读完整论文 | [英文全文，21 页](paper/Yin-Nonuniqueness-Planar-Scattering.pdf) | [Full paper](paper/Yin-Nonuniqueness-Planar-Scattering.pdf) · [LaTeX](paper/) |
| 核对主定理 | [主文](docs/paper.zh.md) · [PDF](docs/paper.zh.pdf) | [Short version](docs/paper.en.md) · [11-page PDF](docs/paper.en.pdf) |
| 先看证明如何运作 | [证明导读](docs/proof.zh.md) · [结论与边界](docs/results.zh.md) | [Proof guide](docs/proof.en.md) · [Scope](docs/results.en.md) |
| 面向学生 | [高中](docs/school.zh.md) · [数学本科](docs/college.zh.md) | [High school](docs/school.en.md) · [Undergraduate](docs/college.en.md) |
| 附属定理与计算 | [数学补篇](docs/supplement.zh.md) · [七篇笔记](docs/notes.zh.md) | [Supplement](docs/supplement.en.md) · [Companion notes](docs/notes.en.md) |
| 研究如何转向 | [AI 辅助研究史](docs/history.zh.md) · [年表](catalog/timeline/README.md) · [修订与审查](docs/review.zh.md) | [Research history](docs/history.en.md) · [Review](docs/review.en.md) |
| 从代码核对 | [形式化导读](docs/lean.zh.md) · [回放](lean/README.zh.md) | [Formalization](docs/lean.en.md) · [Replay](lean/README.md) |
| 检索 | [命题与依赖](catalog/README.zh.md) · [诊断与区间计算](diagnostics/README.zh.md) | [Catalogue](catalog/README.md) · [Diagnostics](diagnostics/README.md) |

下载整个仓库并解压，双击 [离线检索](catalog/search.html) · [打开方法](catalog/README.zh.md)。输入 T1717、FPW.refutation 或“临界带宽”，可直接查到原命题、证明依赖和源码行。

## 证据和限制

- [实坐标问题](lean/check/Neutral.lean)明确写出几何条件、方程、逐方向复远场和辐射条件。可先检查 `answer`，再看[主工程比对](lean/check/LocalMatch.lean)和[正问题与非单射性](lean/FPW/ForwardMap.lean)。
- 主结论用 Lean 4.31.0 与 Mathlib v4.31.0 核验，主入口的公理清单仅含 `propext`、`Classical.choice`、`Quot.sound`。仓库发布一套完整的 Lean 证明库。重建复用固定的第三方依赖。见[发布核验](lean/release-checks/README.zh.md)。
- 补篇给出随数据变化可出现任意多候选的构造。相关笔记证明每一份固定数据仍只有有限个候选。二者的量词不同。这些扩展、历史命题和数值检查均与主定理的形式化范围分开。
- 英文完整版为 Peijie Yin 署名的预印本。两轮隔离 AI 审查已有记录，尚未经过外部数学同行评审。文末说明了 AI 在研究、形式化与写作中的用途。
- [资料完整性与工具](tools/README.zh.md) · [文件校验值](SHA256SUMS) · [下载整个仓库 ZIP](https://github.com/holdonyb/fpw-two-walls/archive/refs/heads/main.zip)
