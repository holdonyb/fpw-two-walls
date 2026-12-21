# 数值反检与区间计算

[English](README.md) · [首页](../README.zh.md) · [主文](../docs/paper.zh.md) · [补篇](../docs/supplement.zh.md) · [七篇笔记](../docs/notes.zh.md) · [Lean 核验](../lean/README.zh.md)

从仓库根目录新建独立 Python 3.11 环境，激活后运行以下命令。依赖版本见 [requirements.txt](requirements.txt)。驱动程序给每个子进程设置单线程数值库环境变量。所有检查用隔离模式运行，禁止优化掉断言。

```sh
python -m pip install -r diagnostics/requirements.txt
python -I -B -W error -X utf8 diagnostics/run.py
python -I -B -W error -X utf8 diagnostics/run.py --all
```

第一条运行命令检查 PI525 与 PI526 的五组算例。加 `--all` 后包含其余八组。[一次执行记录](tested.log)列出输入哈希与输出。浮点末位可能随平台而变。另一个入口 [check_pi525_526_suite.py](check_pi525_526_suite.py) 对同样五组程序给出 JSON 汇总，不重复计数。

| 主题 | 反检内容 |
|---|---|
| PI519、521 | 有限族、几何分组和极小极大计数中的加减。网格不宣称给出真实同远场障碍 |
| PI520 | 截面流量采样与指定双盘的单独区间证书。采样本身不给出严格包络 |
| PI522 | 非圆壁附近回流与对数乘积积分 |
| PI523、524 | 单侧尺寸、能量和切向零迹约束。严格比较以程序中的区间与解析尾项为准 |
| PI525 | 环形相位、交叉散射量级、形状线性化和模态 |
| PI526 | 稀疏阵列、谱分裂、共轭测度和复制相关的有限检查 |

有限程序可以暴露符号、量词或常数错误。它们没有选出一对达到精确远场相等的可加工几何。主文的存在性结论由数学论证和对应的机器证明支持。
