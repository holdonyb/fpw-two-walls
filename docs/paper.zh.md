# 单平面波不能唯一确定有限多分量声软障碍

[English](paper.en.md) · [英文论文全文（21 页）](../paper/Yin-Nonuniqueness-Planar-Scattering.pdf) · [中文 PDF](paper.zh.pdf) · [TeX](tex/paper.zh.tex) · [Index / 目录](README.md)

**摘要**　固定二维中的波数和入射方向。我们构造两组不同的有限多分量声软障碍，每组障碍的各分量闭包互不相交，边界为正则实解析 Jordan 曲线，两组外域均连通。在同一个单位平面波照射下，两组障碍在共同外域产生完全相同的场。构造先在局部正则波附近同时求出两条零值边界，再以一圈有限个被动圆盘合成所需的局部入射。精确带宽估计使形状方程在无限维空间中可逆，圆盘之间的相互作用由一致的离散振荡和估计控制。最后用压缩映射闭合中心与圆盘之间的多重散射。共同圆盘组是构造的一部分，本文未解决单个 Jordan 域的问题。

## 0　散射问题与主定理

设 $`D\subset\mathbb R^2`$ 是有限个非空有界 Jordan 域之并，同一组中各域闭包两两不交，边界正则且实解析。给定 $`k_0>0`$ 和 $`d_0\in S^1`$，令 $`E_D=\mathbb R^2\setminus\overline D`$。总场 $`U_D=e^{ik_0 d_0\cdot x}+s_D`$ 满足

```math
(\Delta+k_0^2)U_D=0\quad\text{于 }E_D,\qquad U_D|_{\partial D}=0 .
```

散射场满足一致的 Sommerfeld 辐射条件 $`\sqrt r(\partial_r-ik_0)s_D(r\omega)\to0`$。
本文把 $`s_D(r\omega)=e^{ik_0r}r^{-1/2}(F_D(\omega)+o(1))`$ 中的复系数称为远场，余项对 $`\omega\in S^1`$ 一致。若两场在远区逐点相等，则任何相同的远场归一化都给出相同数据。

**背景。** 经典多入射唯一性论证会在两障碍的差域中构造许多线性无关的 Dirichlet 本征函数，参见 [Colton 与 Kress，第 2 节](https://num.math.uni-goettingen.de/kress/looking-back.pdf)。一次入射只能直接给出一个复场。几何限制也会改变问题，例如 [Alessandrini 与 Rondi](https://arxiv.org/abs/math/0307004) 给出了多面体情形的单次测量唯一性。这里选取光滑曲壁，在两条边界之间保留一个与外场法向数据相符的本征函数。

**定理。** 对给定的 $`k_0>0`$ 和 $`d_0\in S^1`$，下面构造两组不同的有限并
$`D_-=B\sqcup H`$ 和 $`D_+=B\sqcup O`$，其中 $`H\Subset O`$，
$`B`$ 是与 $`\overline O`$ 正距的有限非空圆盘组，各开圆盘的闭包两两不交。
所有壁为正则实解析 Jordan 曲线。一束单位入射平面波的两个总场在较大障碍外逐点相等。
特别地，全角复远场相等。这里允许任意有限个分量，且比较的是同一坐标下的实际开集。
严格嵌套针对中心组件。两个开集满足 $`D_-\subsetneq D_+`$，但因公共盘壁有 $`\overline{D_-}\not\subset D_+`$。

下文给出存在性构造。只需选取充分大的有限整数作为微盘数。
不提供最小数目、可加工精度或指定一组有限参数的区间证书。没有用数值零代替精确零。
以下证明不依赖数值模拟。

记 $`e_x=(1,0)`$。取 $`Q\in SO(2)`$ 使 $`Qe_x=d_0`$，用 $`X=k_0 Q^T x`$ 归一到 $`k=1,\ d=e_x`$。
以下用 $`X\in\mathbb R^2\simeq\mathbb C`$，入射 $`p(X)=e^{iX_1}`$，
出射函数 $`H_n=H_n^{(1)}`$，基本解 $`G(X,Y)=iH_0(|X-Y|)/4`$。
角 Fourier 约定为 $`f=\sum f_n e^{in\theta}`$，均值测度为 $`d\theta/(2\pi)`$。
参数实解析性按实 Banach 空间理解。$`H^s`$ 在圆周上用权 $`\langle n\rangle^s`$ 定义。
圆盘的自作用部分会改用核 $`H_0`$ 和源角均值，所有系数均按该约定重新计算。

思路是先证明局部正则背景中有一个稳定的双零壁问题，再用真实声软微盘合成该背景。
目标模 $`J_1(r)e^{i\theta}`$ 只出现在局部逆映射的基点。最终只发射 $`p`$。
局部选择的要点是锁住两个壁之间的**精确**指数带宽。微盘部分的要点是
在所有环向模上控制相互作用，固定聚焦强度后再增加盘数，最后在有限盘数下闭合反馈。

![相同的蓝色小圆盘组围绕两个不同的中心域。虚线是第一组总场的另一条零线。盘数、间距、形状和半径均为示意。](figures/geometry.zh.png)

*相同的蓝色小圆盘组围绕两个不同的中心域。虚线是第一组总场的另一条零线。盘数、间距、形状和半径均为示意。*

## 1　局部双壁命题

令 $`a=j_{1,1},\ b=j_{1,2},\ L=\log(b/a),\ T=2L,\ A=ae^T`$。
记

```math
v_0(X)=J_1(|X|)e^{i\arg X},\qquad
\mathcal V=\{v\in L^2(B_{4A}):(\Delta+1)v=0\text{ 分布意义}\}.
```

这是闭子空间。取整数 $`s\ge6`$。令 $`\mathcal X`$ 由

```math
g(\xi)=\sum_{n\in\mathbb Z} g_ne^{n\xi},\quad g_0\in\mathbb R,\qquad
\sum_n \langle n\rangle^{2s}(1+e^{2nT})|g_n|^2<\infty
```

给出，$`\langle n\rangle=(1+n^2)^{1/2}`$。定义

```math
P_g(\xi)=ae^\xi(1+g(\xi)),\quad \xi=x+i\theta,\quad 0\le x\le T .
```

端迹均为 $`H^s`$，内部全纯。小球上的 $`P_g`$ 是圆柱到平面环的保向共形嵌入。
事实上相对 $`ae^\xi`$ 的位移有小的 $`C^1`$ 范数，可在两端沿半径用端点位移乘光滑截断，
向原点和向外延为全平面上 Lipschitz 常数小于 1 的位移，在 $`2A`$ 附近已为零。
恒等加位移是双 Lipschitz 同胚。截断拼接处不需要一阶导相等。
记 $`P_g(i\theta),P_g(L+i\theta)`$ 所围的域依次为 $`H_g,O_g`$，有
$`\overline H_g\subset O_g\Subset B_{2A}`$。

对 $`v\in\mathcal V`$，用 $`s_g[v]`$ 表示外部出射解，其内壁值为 $`-v|_{\partial H_g}`$。
在 $`B_{4A}\setminus\overline H_g`$ 写 $`U=v+s_g[v]`$ 和
$`V(x,\theta)=U(P_g(x+i\theta))`$。不需要把 $`v`$ 当作全平面出射或入射解。

**局部命题。** 在 $`v_0`$ 的固定小邻域内，存在唯一小 $`g=\mathcal G(v)`$ 使
$`V(L,\cdot)=0`$。$`\mathcal G`$ 实解析，$`\mathcal G(v_0)=0`$。
若 $`v`$ 还在更大的同心球正则，则内外两壁均实解析。
证明分为以下四步。

### 1.1　无权解析依赖与第二个端迹

在固定环 $`a<|X|<2A`$ 拉回真实外部问题。外圆出射 DtN 的模为
$`\lambda_n=H'_n(2A)/H_n(2A)`$。由 Wronskian，$`\Im\lambda_n>0`$。
Nicholson 积分给 $`\Re\lambda_n<0`$，大阶渐近及递推给 $`\lambda_n=O(1+|n|)`$。
在内迹零的 $`H^1`$ 上，基点弱形式

```math
\int(\nabla u\cdot\nabla\bar\varphi-u\bar\varphi)-\langle\Lambda u,\bar\varphi\rangle_{\partial B_{2A}}
```

加 $`2\int u\bar\varphi`$ 强制，移除项紧。核元由虚部得外迹零，继由外法迹零及逐模 ODE 得零。
加项后的有界强制形式由 Riesz 表示给值域闭、伴随核零的算子。
紧性用有界圆环的 $`H^1\hookrightarrow L^2`$ 紧嵌入，继用紧算子的 Fredholm 择一，得到原形式的有界逆。
外圆的配对为 $`H^{-1/2},H^{1/2}`$ 对偶，角模出射商来自唯一的
$`H_n(r)/H_n(2A)`$ 圆外扩张。对大正阶，$`H_n'/H_n=H_{n-1}/H_n-n/r`$，
前一项 $`O(1/n)`$，负阶商相同。实部号可由 1.3 的 Nicholson 正核直接微分，
虚部为 $`2/(\pi r |H_n(r)|^2)>0`$。

圆外扩张可先取有限模。对任意固定 $`R'>r_0=2A`$，在 $`r_0\le r\le R'`$ 上，
$`u_n=f_nH_{|n|}(r)/H_{|n|}(r_0)`$ 满足

```math
|u_n|+(1+|n|)^{-1}|u'_n|\le C_{R'}|f_n|(r_0/r)^{|n|}.
```

这里的模界指归一化商 $`|H_n(r)/H_n(r_0)|\le 1`$。它和对数导数的实部符号也可直接从 Nicholson 积分得到。为说明上式的一致性，
由 $`J_n`$ 的[幂级数](https://dlmf.nist.gov/10.2.E2)，
$`J_n(r)=(r/2)^n(1+O_{R'}(1/n))/n!`$。
对充分大 $`n`$ 按 Wronskian 与[递推](https://dlmf.nist.gov/10.6.E2) 写

```math
Y_n/J_n-Y_{n-1}/J_{n-1}=-2/(\pi r J_n J_{n-1}).
```

相邻增量的前后模比为 $`O_{R'}(n^{-2})`$，故从一个固定大阶累加，末项统一占主导。
这给 $`H_n(r)=-(i/\pi)(n-1)!(2/r)^n(1+O_{R'}(1/n))`$，再用导数递推得所需界。
由于 $`\int_{r_0}^{R'}(r_0/r)^{2|n|}dr\le C_{R'}/(1+|n|)`$，
$`f\in H^{1/2}`$ 的扩张在每个上述外环按 $`H^1`$ 收敛，法导迹按 $`H^{-1/2}`$ 收敛。
在有限和的外圈 Green 表示中对双迹取极限，即得紧源出射单、双层之和，满足 Sommerfeld 条件。

取散射场为未知，先对内迹 $`-v\circ P_g(i\cdot)`$ 作固定有界提升。
设上述双 Lipschitz 映射的微分矩阵为 $`B_g`$，则梯度系数为
$`(\det B_g)B_g^{-1}B_g^{-T}`$，质量系数为 $`\det B_g`$。
它们对 $`g`$ 实解析取值于 $`L^\infty`$，外边界不动。
微扰逆由 Neumann 级数给出。这一步在 $`J_1(a)=0`$ 仍成立。

这里及下文用到 $`v`$ 在 $`B_{3A}`$ 内的点值和导数与 $`\|v\|_{\mathcal V}`$ 的一致控制。
例如在 $`3A`$ 与 $`4A`$ 之间取固定圆，内域椭圆估计控制该圆的 Cauchy 数据，
在内侧使用 Green 表示。核对远离源圆的观测点实解析，有一致的 Taylor 几何界。
因此把观测点代成靠近基态的 $`P_g`$，所得映射对 $`v`$ 线性有界，对 $`g`$ 实解析，
在柱上取 $`H^1`$ 或在固定纬圈取 $`H^s`$ 均可。具体地，Taylor 系数在紧基态像上的至多
$`s`$ 次切向导数只多出阶数的固定多项式，吸收到略大的几何常数，再用 Sobolev 乘法。
散射场的依赖在拉回后求得，全程不对任意运动逆映射的 Sobolev 复合假设可微性。
于是 $`V`$ 实解析取值于柱的 $`H^1`$，且

```math
V(0)=0,\qquad -(\partial_x^2+\partial_\theta^2)V=C_g V,\qquad C_g=|P'_g|^2 .
```

需要外端 $`Z=V(T,\cdot)`$ 的完整 $`H^s`$ 控制，普通 $`H^1`$ 迹不足。
由上式 $`V_x(0)`$ 为 $`H^{-1/2}`$ 的解析弱法迹，取增加 $`x`$ 的方向。
对给定的 $`\psi\in H^{1/2}`$，取 $`\Psi\in H^1`$ 内迹为 $`\psi`$、外迹为零。按双线性记号，

```math
\langle V_x(0),\psi\rangle=
 -\int_{(0,T)\times\mathbb T}
       (\nabla V\cdot\nabla\Psi-C_g V\Psi)\,dx\,d\theta .
```

右端负号来自柱的内侧外法向 $`-\partial_x`$。方程保证与提升无关。
提升可逐模取 $`\psi_n e^{-|n|x}`$ 乘靠近另一端消失的截断，按模积分给有界性。
因 $`\partial_{\nu_{H_g}}U\,ds=V_x(0,\psi)d\psi`$，出射表示和 $`v`$ 的内域表示相减给

```math
s_g[v](X)=-\int_0^{2\pi}G(X,P_g(i\psi))V_x(0,\psi)\,d\psi,\qquad X\notin\overline H_g . \tag{1}
```

这里为弱配对，法向指向内障碍的外部。可先对散射场用外域表示，再将内域为正则解的
$`v`$ 对外部观测点的零 Green 积分加入，故不要求 $`v`$ 在球外有定义。
对 $`X=P_g(T+i\theta)`$ 两圈正距，核实解析取值于混合
$`H_\theta^s H_\psi^1`$。这由基态两圈紧分离时的二点 Taylor 展开和两变量分别的乘法估计得到。
因而 $`Z\in H^s`$ 实解析依赖。同理在 $`x=L`$ 上可取任意固定有限阶物理导数。
式 (1) 另给出，在小形状球上一致地，

```math
\sup_{|X|\ge R-1}(|s_g[v](X)|+|\nabla s_g[v](X)|)
 \le C R^{-1/2}\|v\|_{\mathcal V},\quad R\gg1 . \tag{2}
```

同一界适用于一阶形状微分，右侧再乘形状增量范数。对远场 Hankel 核取固定有限阶的
源和观测点导数均保持 $`O(R^{-1/2})`$，这足够控制配对和它的导数。

### 1.2　精确带宽，无端点损失

令 $`d(x)=\min(x,T-x)`$。对模系数连续的函数引入范数

```math
\|f\|_{\mathcal B_q}^2=\sum_n\langle n\rangle^{2q}
  \left(\sup_{0\le x\le T} e^{|n|d(x)} |f_n(x)|\right)^2 .
```

$`q>1/2`$ 时这是 Banach 代数。逐模加指数权后乘积被两列非负数的卷积控制。
由 $`\langle j+l\rangle^q\le C_q(\langle j\rangle^q+\langle l\rangle^q)`$、
$`\ell_q^2\hookrightarrow\ell^1`$ 和 Young 不等式得有界性。
由 $`P_g`$ 的各模单向指数增长或衰减，$`P_g\in\mathcal B_s,\ P'_g\in\mathcal B_{s-1}`$，
所以 $`C_g`$ 实解析入 $`\mathcal B_{s-1}`$，$`C_0=a^2e^{2x}`$ 没有角依赖。

固定足够大的整数 $`K`$。低模 $`V_<`$ 直接取物理解在 $`|n|\le K`$ 的投影，
由 $`H^1_x\hookrightarrow C_x`$ 它在 $`\mathcal B_s`$ 中实解析。
令 $`G_>`$ 在 $`|n|>K`$ 上为 $`-\partial_x^2+n^2`$ 的双端零 Dirichlet 逆，
其余模式上为零。正核不超过 $`e^{-|n||x-y|}/(2|n|)`$。
由 $`|d(x)-d(y)|\le|x-y|`$，加权后每模积分算子范数至多 $`T/(2|n|)`$。
因此 $`G_>:\mathcal B_{s-1}\to\mathcal B_s`$ 一致有界，且

```math
\|G_>C_0\|_{\mathcal B_s\to\mathcal B_s}
 \le T\sup C_0/(2(K+1)).
```

先取 $`K`$ 大使右边小于 $`1/4`$，再将形状球取得足够小，使
$`\|G_>(C_g-C_0)\|_{\mathcal B_s\to\mathcal B_s}<1/4`$。
外端数据的高模谐提升 $`E_>Z`$ 的乘子
$`\sinh(|n|x)/\sinh(|n|T)\le e^{-|n|(T-x)}`$。故

```math
W=E_>Z+G_>\{C_g(V_<+W)\} \tag{3}
```

有唯一 $`\mathcal B_s`$ 解且实解析依赖。真实高模也在无权 $`L^2`$ 中满足 (3)。
两高模之差满足无权算子不动点方程，算子范数至多 $`\|C_g\|_\infty/(K+1)^2<1`$。
故二者在无权 $`L^2`$ 相等。每模的 $`H_x^1`$ 代表和 $`\mathcal B_s`$ 代表都连续，
相等延伸到每个 $`x`$，包括 $`x=L`$。
无需假定整个人工环域的 Dirichlet 算子可逆。由 $`d(L)=L`$，

```math
\mathcal F(g,v)= e^{-i\theta}V(L,\theta)/J'_1(b)
 \quad\text{实解析入}\quad
 \mathcal Y=\ell^2(\langle n\rangle^{2s}e^{2L|n|}) . \tag{4}
```

固定移频在此空间上有界。证明只用了实柱上的方程。

### 1.3　实线性逆与唯一标量余项

令 $`\Pi`$ 只删去零模虚部。在 $`(0,v_0)`$ 散射场恒零。
对形状增量仍记 $`g`$，令 $`h=\Re g(i\theta),\ l=\Re g(L+i\theta)`$。
基态两壁上角导数为零，内壁的散射场变分 Dirichlet 值为
$`-aJ_1'(a)h e^{i\theta}`$。对拉回的散射方程求导时，系数变分乘基态零解，故无体积项。
外壁自身的运动再给 $`b l`$。以偏导 $`D_g\mathcal F`$ 记输出变分，

```math
\delta\mathcal F_n=b l_n-C R_{|1+n|}h_n,\qquad
 C=aJ'_1(a)/J'_1(b),\qquad R_j=H_j(b)/H_j(a). \tag{5}
```

对每个 $`n>0`$，记 $`x_n=\bar g_{-n},\ y_n=e^{2nL}g_n`$。
于是 $`2(h_n,e^{nL}l_n)=(x_n+e^{-2nL}y_n,x_n+y_n)`$，该变换与逆一致有界。
对后一坐标对 $`(h_n,e^{nL}l_n)`$，把输出按 $`e^{nL}(\delta\mathcal F_n,\overline{\delta\mathcal F_{-n}})`$ 排列，
矩阵两行为 $`(-C e^{nL}R_{n+1},b),(-C e^{nL}\bar R_{n-1},b)`$。

验证可逆性的关键是不等式 $`|R_{j+1}|<|R_j|`$。由
[Nicholson 积分](https://dlmf.nist.gov/10.9.E30)，
$`|R_j|^2`$ 是 $`K_0(2b\sinh t)/K_0(2a\sinh t)`$ 对密度正比于
$`K_0(2a\sinh t)\cosh(2jt)`$ 的期望。
由 [$`K_\nu`$ 的积分](https://dlmf.nist.gov/10.32.E9)，
$`q(x)=xK_1(x)/K_0(x)>x`$，微分方程给 $`q'=(q^2-x^2)/x>0`$。
故被积比严格递减，而相邻密度的比严格递增。双积分协方差公式给出严格不等式。
由[固定正参数、大阶渐近](https://dlmf.nist.gov/10.19.E2)，
$`e^{nL} R_{n\pm1}\to e^{\mp L}`$。两行第一列之差与零一致分离，矩阵及逆一致有界。
零模 $`h_0=l_0=g_0`$ 为实数。由 [Wronskian](https://dlmf.nist.gov/10.5.E2)，
$`R_1=Y_1(b)/Y_1(a)=C/b`$ 为实数，
$`\delta\mathcal F_0=b(1-R_1^2)g_0`$，且 $`|R_1|<1`$ 由同一正核积分得到。
故 $`D_g(\Pi\mathcal F):\mathcal X\to\Pi\mathcal Y`$ 为有界实同构。

为说明这里的局部逆不含额外相容性，记 $`D=D_g(\Pi\mathcal F)(0,v_0)`$。
实解析映射 $`g\mapsto g-D^{-1}\Pi\mathcal F(g,v)`$ 在基点的形状导数为零。
在充分小的闭球和相应背景邻域内它把球送入自身，形状导数范数至多 $`1/2`$。
实解析级数在实 Banach 空间的复化中经缩球后仍收敛，同一压缩迭代局部一致收敛，
由逐直线 Cauchy 积分得极限解析。这即为所需的解析隐函数定理。
于是有唯一小解 $`g=\mathcal G(v)`$，尚余 $`\mathcal F=i c`$，$`c\in\mathbb R`$。
在 $`0<x<L`$ 内作 Green 公式，内壁为零，实势给

```math
0=\Im\int_0^{2\pi}\overline{V(L,\theta)}\,V_x(L,\theta)d\theta
 =-cJ'_1(b)\Re\int_0^{2\pi}e^{-i\theta}V_x(L,\theta)d\theta .
```

最后的实部在基态为 $`2\pi bJ'_1(b)\ne0`$，由连续性在小邻域非零，所以 $`c=0`$。
这一步只使用局部背景和内壁，不假设外壁边界条件。

### 1.4　解析内壁

对固定的正则背景 $`v`$ 若有更大球的正则延拓，令
$`v_\alpha(X)=e^{i\alpha}v(e^{-i\alpha}X)`$。
在 $`\mathcal V`$ 中它对小实 $`\alpha`$ 实解析，这由紧内球上的统一实解析导数界可得。
旋转协变及唯一小解给

```math
\mathcal G(v_\alpha)(\xi)=\mathcal G(v)(\xi-i\alpha).
```

右移参数保留 $`g_0\in\mathbb R`$ 规范，旋转不改变小球范数。
由左侧实解析性，平移曲线的 $`j`$ 阶导数在零点满足 $`C j! r^{-j}`$ 范数界，某 $`r>0`$。
逐模取导为 $`(-in)^j g_n`$，所以 $`\|(|n|^j g_n)_n\|_{\mathcal X}\le C j!r^{-j}`$。
对 $`0<\epsilon<r`$ 乘 $`\epsilon^j/j!`$ 后求和，得到额外的 $`e^{\epsilon|n|}`$ 权。
故内端亦为实解析正则曲线。此时只固定最终有效背景，不要求旋转后的背景解同一个微盘反馈方程。
旋转仅用于验证固定背景的正则性，不需要任何新增观测。

## 2　把入射背景做成有限个真实微盘的场

选择 $`M>1`$，先固定 $`M`$ 再令整数 $`N`$ 足够大。固定球半径的常数可随 $`A`$ 而变，绝不随 $`N`$ 而变。
记 $`e(\theta)=(\cos\theta,\sin\theta)`$。

```math
R=N/5,\quad \theta_j=2\pi j/N,\quad e_j=e(\theta_j),
 \quad y_j=R e_j,\quad 0\le j<N ,
```

```math
h_j=2+\cos(\theta_j-R\cos\theta_j),\qquad
 \rho_j=\exp[-\pi N/(2M\sqrt R\,h_j)],\qquad
 \rho=\max_j\rho_j\le \exp(-c\sqrt N/M). \tag{6}
```

$`1\le h_j\le3`$，中心间最小距离趋于 $`2\pi/5`$。
取 $`B_N=\bigsqcup_j B_{\rho_j}(y_j)`$，对大 $`N`$ 有 $`\rho<1/4`$，且各闭盘互离、都在 $`\overline B_{5A}`$ 外。

### 2.1　相互作用矩阵

以 $`\mathbf A_N`$ 表示对角为零、非对角为 $`H_0(|y_j-y_l|)`$ 的矩阵。则

```math
\|\mathbf A_N\|_{\ell^2\to\ell^2}\le C N^{1/3}. \tag{7}
```

它为循环矩阵，故范数是下列数的最大模

```math
\sum_{l=1}^{N-1} H_0(d_l)e^{-2\pi i m l/N},\qquad d_l=2R\sin(\pi l/N).
```

取前半圈，后半圈由 $`l\mapsto N-l`$ 同理。此时 $`d_l\asymp l`$，
[Hankel 渐近](https://dlmf.nist.gov/10.17.E5)给
$`H_0(d)=\gamma e^{id}/\sqrt d+O(d^{-3/2})`$，
$`\gamma=\sqrt{2/\pi}e^{-i\pi/4}`$。余项总和有界。
$`l\le N^{2/3}`$ 用绝对值和，得 $`O(N^{1/3})`$。
其余以 $`P\le l<2P,\ l\le N/2`$ 分成倍增段。相位
$`\varphi_l=d_l-2\pi m l/N`$ 前差单调，总摆幅有界，前差的相邻差模
$`4d_{l+1}\sin^2(\pi/(2N))\asymp P/N^2`$。
令 $`\eta=\sqrt P/N`$。前差距 $`2\pi\mathbb Z`$ 不超过 $`\eta`$ 的项数至多
$`C(1+\eta N^2/P)`$。其余分成有界段数，利用

```math
e^{i\varphi_l}=(e^{i\varphi_{l+1}}-e^{i\varphi_l})/(e^{i(\varphi_{l+1}-\varphi_l)}-1)
```

分部求和。倒分母的上界及总变差均为 $`O(1/\eta)`$，因其实部常值、虚部在每段单调。
任意子段的未加权和均为 $`O(N/\sqrt P)`$。再对单调振幅 $`d_l^{-1/2}`$ 求和分部得
$`O(N/P)`$。倍增段相加得 (7)，常数对模 $`m`$ 一致。

### 2.2　精确的边界方程，包括全部角模

在第 $`j`$ 个圆上写 $`Y_j(t)=y_j+\rho_j e^{it}`$。设 $`f`$ 在各
$`B_{1/4}(y_j)`$ 上给定，令 $`D_f=\max_j\|f\|_{C^1(\overline{B_{1/4}(y_j)})}`$。
以

```math
W_N[f](X)=\sum_j\int H_0(|X-Y_j(t)|)\mu_j(t)\,\frac{dt}{2\pi},
 \qquad (\mathsf S\mu)_j=W_N[f](Y_j(\cdot))=-f(Y_j(\cdot)) \tag{8}
```

求散射修正。角均值为 $`\mathbf b`$，余密度为 $`\boldsymbol\sigma`$。
向量范数均取归一 $`\ell^2_N`$，即平方和除以 $`N`$ 后开方。
$`\mathsf S`$ 从 $`\ell^2_N(L^2)`$ 到 $`\ell^2_N(H^1)`$。设 $`\mathsf P`$ 为角均值投影，
$`\mathsf Q=I-\mathsf P`$，则

```math
\mathsf S=\mathsf D+\mathbf A_N\mathsf P+\mathsf E,\qquad
 \|\mathsf E\|\le C N\rho .
```

这里 $`\mathsf D`$ 是各盘精确自作用。异盘核在相距有统一正下界的点上函数值和一阶导数有界，
从中心值到核的误差及其对观测角的导数均 $`O(\rho)`$，逐块求和给所示界。
自作用是卷积，保持二投影。由 [$`Y_0`$ 的小参数展开](https://dlmf.nist.gov/10.8.E2)，
$`H_0(t)=1+(2i/\pi)(\log(t/2)+\gamma_{\rm E})+O(t^2(1+|\log t|))`$，
余项导数 $`O(t(1+|\log t|))`$。代入 $`t=\rho_j|1-e^{iu}|`$，扣除常数和
$`(2i/\pi)\log|1-e^{iu}|`$ 后余核 $`H^1`$ 范数
$`O(\rho_j^2(1+|\log\rho_j|))`$，因 $`u\log|u|\in L^2_{\rm loc}`$。
常模乘子为

```math
d_j=-i N/(M\sqrt R\,h_j)+O(1),\qquad d_j^{-1}=iM\sqrt R\,h_j/N+O_M(N^{-1}).
```

零均值部分的主核乘子为 $`-i/(\pi |n|)`$（由 $`\log|1-re^{iu}|`$ 令 $`r\uparrow1`$），
从零均值 $`L^2`$ 到零均值 $`H^1`$ 是同构。余卷积小，故
$`\mathsf D^{-1}\mathsf P=O_M(N^{-1/2})`$，$`\mathsf D^{-1}\mathsf Q=O(1)`$。

由 (7) 有 $`\|\mathsf D^{-1}(\mathbf A_N\mathsf P+\mathsf E)\|
\le C_M N^{-1/6}+CN\rho<1/2`$。
右端 $`f(Y_j(\cdot))`$ 与 $`f(y_j)`$ 的 $`H^1`$ 差至多 $`C\rho D_f`$，
故 $`\|\mu\|\le C_M N^{-1/2}D_f`$。将方程再投影到非常模，并对均值用预条件首项估计得

```math
\|\boldsymbol\sigma\|\le C_M \sqrt N\,\rho D_f,\qquad
 \left\|\mathbf b+iM\sqrt R\,(h_j f(y_j))_j/N\right\|
 \le C_M N^{-2/3} D_f . \tag{9}
```

这里 $`H_0\mu_j\,dt/(2\pi)=G[-2i\mu_j/(\pi\rho_j)]\,ds`$，
密度的换算只需每个 $`\rho_j>0`$。这些是无限维边界方程的估计。单层取迹连续且出射，(8) 就是圆盘组的精确外部修正。
这里没有截断微盘模，也没有忽略交叉散射。

**迹的归一化。** 固定有限的 $`N`$。若式 (8) 的密度为 $`\mu_j`$，则把角均值与 $`H_0`$ 改为弧长与 $`iH_0/4`$ 后，相应密度为 $`-2i\mu_j/(\pi\rho_j)`$。圆周对数核的非零 Fourier 模沿径向逼近时，系数为 $`O(1/|n|)`$ 乘以内外半径比的 $`|n|`$ 次方。对 $`L^2`$ 密度，控制加权平方和并逐模取极限，即得 $`H^1`$ 圆周迹，因而也得连续边值。较光滑的余项与相隔正距的异盘项可直接取极限。这里无须让弧长密度关于 $`N`$ 一致有界。

### 2.3　聚焦项

在固定 $`\overline B_{5A}`$ 上，(8) 的核对每一固定阶观测导数一致为 $`O(R^{-1/2})`$，
故从密度到此球 $`C^j`$ 的算子上界为 $`C_j N/\sqrt R`$。
设 $`K_N f=W_N[f]|_{B_{4A}}`$。由 (9)，

```math
\|K_N f\|_{\mathcal V}\le C_M D_f .
```

用 $`H_0(|X-y_j|)=\gamma R^{-1/2}e^{iR}e^{-ie_j\cdot X}+O_A(R^{-3/2})`$，
用圆心代圆周的另一个误差为 $`O_A(\rho/\sqrt R)`$。于是

```math
K_N p=-i M\gamma e^{iR}\frac{1}{N}\sum_j
 h_j e^{iR\cos\theta_j}e^{-ie_j\cdot X}+O_{M,A}(N^{-1/6}). \tag{10}
```

角权展开为
$`2e^{iR\cos\theta}+\tfrac12e^{i\theta}+\tfrac12e^{-i\theta}e^{2iR\cos\theta}`$。
对三个周期整函数乘 $`e^{-ie(\theta)\cdot X}`$ 后，沿 $`\Im\theta=\pm1`$
估 Fourier 系数，离散均值与积分均值的差在固定球上一致
$`O_A(e^{-N+2R\sinh 1}/(1-e^{-N}))`$。它指数小，通常不为零。
两个快速项的积分均值为 $`O_A(R^{-1/2})`$，直接用实向量
$`qR e_x-X`$ 的零阶和一阶 Bessel 表示，$`q=1,2`$。
由 [Jacobi–Anger 展开](https://dlmf.nist.gov/10.12)，
$`\int e^{i\theta} e^{-ie(\theta)\cdot X}d\theta/(2\pi)=-i v_0(X)`$。
令 $`\lambda=-M\gamma e^{iR}/2\ne0`$。得到

```math
v_{\rm free}=(p+K_Np)/\lambda,\qquad
 \|v_{\rm free}-v_0\|_{\mathcal V}\le C_A/M+C_{M,A}N^{-1/6} . \tag{11}
```

两个因子 $`-i`$ 给出负号。背景从唯一一束入射和实盘的被动散射产生。

## 3　精确反馈和物理解

在第 1 节的形状小球上取

```math
T_g v=K_N(s_g[v]|_{\cup_j B_{1/4}(y_j)}).
```

由 (2)、(9)，从 $`\mathcal V`$ 到自身的算子范数及对形状的一阶导数范数均为
$`O_M(R^{-1/2})`$。角均值和角非常模在这里均按 (8) 精确求解。
$`T_g`$ 对背景变量是复线性的。常数只依赖所选小球和固定的 $`M`$，
微盘附近的输入只需取中心散射场，无须把 $`v`$ 延续到那些盘上。
对充分大 $`N`$，令

```math
v(g)=(I-T_g)^{-1}v_{\rm free},\qquad g=\mathcal G(v(g)). \tag{12}
```

先在隐函数定理邻域选一个闭形状小球，选一个背景小球使 $`\mathcal G`$ 映入前球的半径一半内，
并使其导数范数至多 $`C_*`$。记背景半径为 $`\delta`$。先固定充分大的 $`M`$ 使 (11) 的第一项小于 $`\delta/4`$，
再取充分大的**有限** $`N`$，使 (11) 余项小于 $`\delta/4`$，且令
$`\tau=\sup_g\max(\|T_g\|,\|D_gT_g\|)<1/2`$ 充分小使

```math
2\tau(\|v_0\|_{\mathcal V}+\delta)<\delta/4,\qquad
 4 C_*\tau(\|v_0\|_{\mathcal V}+\delta)<1/2.
```

第一式控制 $`\|v(g)-v_{\rm free}\|`$，因此形状映射在闭球内自映。
由 $`D_g v=(I-T_g)^{-1}(D_gT_g)v`$ 得 (12) 的形状映射 Lipschitz 常数小于 $`1/2`$。
Banach 不动点定理给精确解 $`g_*,v_*`$。
$`v_*`$ 在 $`B_{5A}`$ 正则，因为它等于平面波和远方各盘单层的线性组合。
冻结此背景用 1.4，故 $`H=H_{g_*},O=O_{g_*}`$ 是合同要求的解析域。

令

```math
s_c=\lambda s_{g_*}[v_*],\qquad
 W=W_N[p+s_c],\qquad U=p+s_c+W .
```

用 (12) 和 $`W_N`$ 的复线性，在 $`B_{4A}`$ 有

```math
\lambda v_*=p+K_Np+\lambda K_Ns_{g_*}[v_*]=p+W .
```

正则解的 $`L^2`$ 等式就是点态等式。因此 $`U`$ 在 $`\partial H,\partial O`$
严格为零。在每个微盘壁上，(8) 直接给 $`U=0`$。在
$`\mathbb R^2\setminus\overline{B_N\sqcup H}`$ 上 $`U`$ 解 Helmholtz 方程，
$`U-p=s_c+W`$ 为有限出射和，满足 Sommerfeld 条件。
它是第一障碍的唯一总场，限制在 $`\mathbb R^2\setminus\overline{B_N\sqcup O}`$
就是第二障碍的唯一总场。两散射场在同一远区逐点相等。两个障碍严格不同，且成对的各分量闭包互离。
有限个正距闭 Jordan 域的补集连通，任意连接外部两点的折线路径均可逐域绕外领圈，
每次替换从首入至末出的整段，各领圈互离。
内外域面积严格不同，也不能经刚性运动相认。还原 $`x=QX/k_0`$ 即得到原指定波数和方向。
若 $`S`$ 表示归一化散射项，令 $`r=|x|, R'=k_0r`$，则实际出射余项
$`\sqrt{r}(\partial_r-ik_0)S(k_0 Q^T x)=
\sqrt{k_0}\sqrt{R'}(\partial_{R'}-i)S(R' Q^T x/r)`$ 一致趋零。
没有更换物理问题中的入射幅值、方向或波数。

## 4　壳域谱与法向匹配

在 $`O\setminus\overline H`$，小障碍的物理解本身给出一个 Dirichlet 本征函数，
它在 $`\partial O`$ 的外法迹正是大障碍解的外法迹，因为二者在该壁的外侧是同一函数。
它的实部和虚部线性无关。否则一个非零实组合在壳内消失，由唯一延拓在小障碍整个连通外部消失。
若 $`a_0\Re U+b_0\Im U=0`$，先令 $`X_1=0,\ X_2\to+\infty`$，再令
$`X_1=\pi/2,\ X_2\to+\infty`$。两次散射修正都趋零，第一次给 $`a_0=0`$，第二次给 $`b_0=0`$。
故壳的谱重数至少为二。令 $`Q_{d_0}`$ 为大侧外壁取上述同向法导的迹，
$`Y`$ 为在壳的所有壁均零的 Dirichlet 本征函数在外壁的相应法导迹空间。
取 $`B=B_N,\ e=U_-|_{O\setminus\overline H}`$，这给出 $`Q_{d_0}\in Y`$ 的见证。
壳内本征函数的法向数据与真实外场相符，这比仅有壳内共振更强。

## 5　依赖与适用范围

基础输入为合同的外部 Dirichlet 出射唯一性、Green 表示、正则性与唯一延拓。
固定圆环上用到的有界 Lipschitz 域迹与紧嵌入也可由圆柱 Fourier 截断得到，
高模 $`L^2`$ 尾由角一阶导数界一致控制，有限模是有界区间的 $`H^1`$ 有界集。
对每个模 $`w_n`$ 用
$`|w_n(0)|^2\le T^{-1}\|w_n\|_2^2+2\|w_n\|_2\|w'_n\|_2`$，
乘 $`\langle n\rangle`$ 求和即得 $`H^{1/2}`$ 迹，另一端同理。
主证明中 Bessel 特殊函数引用均在使用处给出。Nicholson 和修正 Bessel 积分只用正实自变量和实整数阶，
固定阶大参数只用 $`H_0`$ 及有限次求导产生的固定阶，固定正参数大阶只用于 1.1 与 1.3。
各个 $`J_1`$ 正零点简单由二阶 ODE 初值唯一性得出。

极限只用于选定一个有限的配置。微盘的半径始终为正，局部正则模只用于建立逆映射。两组障碍在每个公共盘处都完全重合，中心边界互不相交。因而本例没有回答禁止公共分量或只允许一个连通分量时的唯一性问题。
