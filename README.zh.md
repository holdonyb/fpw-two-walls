# 一次入射，两条零壁

[English](README.md) · [中文合订本 PDF](docs/volume.zh.pdf) · [中文论文 PDF](docs/paper.zh.pdf) · [Lean 4 源码与回放](lean/README.zh.md) · [全目录](docs/README.md)

**一个指定平面波，即使测得所有方向的精确复远场，也不能唯一确定任意有限多分量的二维声软障碍。** 本文给出存在性反例及 Lean 4 证明。构造出的每个障碍自身不连通，外域连通。**单个 Jordan 域的情形仍未由本例解决。**

![两组共享外围圆盘的障碍。中心从内壁填到外部零壁。](docs/figures/geometry.zh.png)

*示意图。左图虚线上的总场已经为零。将中心填到这条线，余下外域的波场完全不变。图中的数量、半径和形状不代表经认证的具体装置。*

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
| 直接读合订本 | [51 页 PDF](docs/volume.zh.pdf) | [65-page PDF](docs/volume.en.pdf) |
| 核对主定理 | [主文](docs/paper.zh.md) · [PDF](docs/paper.zh.pdf) | [Paper](docs/paper.en.md) · [PDF](docs/paper.en.pdf) |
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
- 论文暂不署名，公开供复核。两轮隔离 AI 审查已有记录，尚未经过外部数学同行评审。Vertex AI 上的 Gemini 辅助了双语编辑。
- [资料完整性与工具](tools/README.zh.md) · [文件校验值](SHA256SUMS) · [下载整个仓库 ZIP](https://github.com/holdonyb/fpw-two-walls/archive/refs/heads/main.zip)
