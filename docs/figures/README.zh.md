# 沿着十四张图，试着自己想出下一步

[English](README.md) · [回到目录](../README.md) · [实验室 · 下载后打开](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.1.0/lab.html)

先看问题，把答案写在纸上，再展开图下的解释。比如第一张，沿着同一根直径在左右两幅各取三个点，比较颜色。颜色换了，哪两个位置的读数却始终没变？

图上的读数来自公式或数值计算。几何示意图没有按比例绘制。两壁校正使用截断圆波，检验点与拟合点分开。这里没有宣称找到一套带具体盘数和误差证书的制造参数。

[绘图程序](../../tools/plates.py) · [数据与校验值](plate-data.json) · [手算复核](../../tools/worked_examples.py) · [再生成方法](../../tools/README.zh.md)

## 01　哪条线隔四分之一周期就不见了？

![同一个参考波相隔四分之一周期的两次读数。两幅图共用色标。虚线直径随时刻改变，两条实线圆则在两幅图里都为零。](quadrature.zh.png)

<details>
<summary>展开读图提示</summary>

同一个参考波相隔四分之一周期的两次读数。两幅图共用色标。虚线直径随时刻改变，两条实线圆则在两幅图里都为零。

</details>

[PDF](quadrature.zh.pdf) · [PNG](quadrature.zh.png) · [高中](../school.zh.md) · [导读](../proof.zh.md)

## 02　接收器一直放在 X，哪些量会保留下来？

![两次实验只改变中心的填充范围。任选白点 X 所在的共同外域中的一点，保留下来的解都一样。金色小盘的个数、大小和距离仅为示意。](samefield.zh.png)

<details>
<summary>展开读图提示</summary>

两次实验只改变中心的填充范围。任选白点 X 所在的共同外域中的一点，保留下来的解都一样。金色小盘的个数、大小和距离仅为示意。

</details>

[PDF](samefield.zh.pdf) · [PNG](samefield.zh.png) · [高中](../school.zh.md) · [本科](../college.zh.md) · [导读](../proof.zh.md)

## 03　近乎安静，为什么偏偏碰不到零？

![横轴和纵轴记同一点的两次读数。空心点是目标。只挪横向位置，轨迹可能整条错过它。](miss.zh.png)

<details>
<summary>展开读图提示</summary>

横轴和纵轴记同一点的两次读数。空心点是目标。只挪横向位置，轨迹可能整条错过它。

</details>

[PDF](miss.zh.pdf) · [PNG](miss.zh.png) · [高中](../school.zh.md) · [导读](../proof.zh.md)

## 04　形状上两次起伏，乘上旋转的波，会变成哪两种起伏？

![左图夸大二阶起伏以便看清。右图中实、虚分量按单位振幅画出，角度从 0 走到一整圈。最右列是两种传播的振幅比。](split.zh.png)

<details>
<summary>展开读图提示</summary>

左图夸大二阶起伏以便看清。右图中实、虚分量按单位振幅画出，角度从 0 走到一整圈。最右列是两种传播的振幅比。

</details>

[PDF](split.zh.pdf) · [PNG](split.zh.png) · [高中](../school.zh.md) · [本科](../college.zh.md) · [导读](../proof.zh.md)

## 05　扰动减半，校正后的误差也只减半吗？

![左图给出每单位扰动的两条径向位移。右图逐次把扰动加倍，用 37 个出射模重新求解，在 3,072 个角度检查外壁。两轴按对数刻度排列。](correction.zh.png)

<details>
<summary>展开读图提示</summary>

左图给出每单位扰动的两条径向位移。右图逐次把扰动加倍，用 37 个出射模重新求解，在 3,072 个角度检查外壁。两轴按对数刻度排列。

</details>

[PDF](correction.zh.pdf) · [PNG](correction.zh.png) · [本科](../college.zh.md)

## 06　高频传到外壁时很弱，倒推回来会发生什么？

![同一组传播系数，左图直接取差的模，右图乘回指数权。两纵轴为不同的对数刻度。虚线是解析极限，实线按前 100 阶计算。](ratios.zh.png)

<details>
<summary>展开读图提示</summary>

同一组传播系数，左图直接取差的模，右图乘回指数权。两纵轴为不同的对数刻度。虚线是解析极限，实线按前 100 阶计算。

</details>

[PDF](ratios.zh.pdf) · [PNG](ratios.zh.png) · [本科](../college.zh.md) · [导读](../proof.zh.md)

## 07　缺少一点点指数宽度，能用多算几项补回来吗？

![左图的高度是可用的指数宽度，峰顶落在外零壁。右图纵轴为对数刻度。宽度少 0.01，到了第 800 阶，额外代价已接近三千倍。](band.zh.png)

<details>
<summary>展开读图提示</summary>

左图的高度是可用的指数宽度，峰顶落在外零壁。右图纵轴为对数刻度。宽度少 0.01，到了第 800 阶，额外代价已接近三千倍。

</details>

[PDF](band.zh.pdf) · [PNG](band.zh.png) · [本科](../college.zh.md) · [导读](../proof.zh.md)

## 08　能量守恒怎样确定最后一个数？

![左边是出入相抵的示意。右边假设最后的偏差仍存在，以基准导数示意一种符号。精确证明只需总流量的系数非零。](balance.zh.png)

<details>
<summary>展开读图提示</summary>

左边是出入相抵的示意。右边假设最后的偏差仍存在，以基准导数示意一种符号。精确证明只需总流量的系数非零。

</details>

[PDF](balance.zh.pdf) · [PNG](balance.zh.png) · [高中](../school.zh.md) · [本科](../college.zh.md) · [导读](../proof.zh.md)

## 09　八束波已能画出一圈很暗的环，它真的安静吗？

![用等角方向对理想叠加式取平均，颜色表示复振幅的模，三图同尺度。虚线固定在前两个理论零圆上。方向数只用于积分演示。](design.zh.png)

<details>
<summary>展开读图提示</summary>

用等角方向对理想叠加式取平均，颜色表示复振幅的模，三图同尺度。虚线固定在前两个理论零圆上。方向数只用于积分演示。

</details>

[PDF](design.zh.pdf) · [PNG](design.zh.png) · [高中](../school.zh.md) · [本科](../college.zh.md) · [导读](../proof.zh.md)

## 10　只改箭头的长度，怎样让平均值朝右？

![把每支箭头放到各自的目标方向上看。改变长度后，竖直分量仍抵消，水平方向却留下了 2。这里用四个相位做算术。](arrows.zh.png)

<details>
<summary>展开读图提示</summary>

把每支箭头放到各自的目标方向上看。改变长度后，竖直分量仍抵消，水平方向却留下了 2。这里用四个相位做算术。

</details>

[PDF](arrows.zh.pdf) · [PNG](arrows.zh.png) · [高中](../school.zh.md)

## 11　盘子该放在哪里，又该多大？

![左图用 56 个角位置演示权重公式。圆上小点是盘心，向外短线表示权重，右图把同一规则画成相位差的函数。实际盘半径需另算。](array.zh.png)

<details>
<summary>展开读图提示</summary>

左图用 56 个角位置演示权重公式。圆上小点是盘心，向外短线表示权重，右图把同一规则画成相位差的函数。实际盘半径需另算。

</details>

[PDF](array.zh.pdf) · [PNG](array.zh.png) · [高中](../school.zh.md) · [本科](../college.zh.md) · [导读](../proof.zh.md)

## 12　回声加倍，半径应该乘几？

![同样的权重增量，需要很不一样的半径变化。相邻刻度相差一百倍，横轴是无量纲半径。](gain.zh.png)

<details>
<summary>展开读图提示</summary>

同样的权重增量，需要很不一样的半径变化。相邻刻度相差一百倍，横轴是无量纲半径。

</details>

[PDF](gain.zh.pdf) · [PNG](gain.zh.png) · [高中](../school.zh.md)

## 13　把每只盘的贡献先取绝对值，会损失什么？

![盘数从 64 到 65,536。逐项取模的行和与循环矩阵谱范数都除以根号 N。图示有限阶对照，幂次界另由振荡和证明。](ring.zh.png)

<details>
<summary>展开读图提示</summary>

盘数从 64 到 65,536。逐项取模的行和与循环矩阵谱范数都除以根号 N。图示有限阶对照，幂次界另由振荡和证明。

</details>

[PDF](ring.zh.pdf) · [PNG](ring.zh.png) · [本科](../college.zh.md) · [导读](../proof.zh.md)

## 14　中心和远盘互相影响，哪一次折返能保证收敛？

![从左读入射，从右读反馈。传回远盘的是中心出射波。盘组的输入还包括原来的平面波。只画了一段盘阵，箭头表示方程里的依赖。](roundtrip.zh.png)

<details>
<summary>展开读图提示</summary>

从左读入射，从右读反馈。传回远盘的是中心出射波。盘组的输入还包括原来的平面波。只画了一段盘阵，箭头表示方程里的依赖。

</details>

[PDF](roundtrip.zh.pdf) · [PNG](roundtrip.zh.png) · [高中](../school.zh.md) · [本科](../college.zh.md) · [导读](../proof.zh.md)
