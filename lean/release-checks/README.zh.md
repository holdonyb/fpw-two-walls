# 发布版编译与核验记录

[English](README.md) · [重新运行](../README.zh.md) · [公式与源码对照](../../docs/lean.zh.md)

在单独的编译目录中，用与发布版相同的 Lean 源码重新构建项目。Lean 与 Mathlib 均为 4.31.0，第三方依赖沿用已固定的缓存。每个阶段的命令返回成功才进入下一阶段。

| 检查 | 记录 | 具体含义 |
|---|---|---|
| 环境与构建 | [版本](toolchain.log) · [构建](build.log) · [禁止重建的复查](trace.log) | 构建任务数包含依赖，项目模块共 164 个 |
| 公理 | [audit.log](audit.log) | 各入口的依赖、模块表、所有项目声明的公理检查 |
| 内核 | [逐模块](kernel.log) · [空环境](fresh.log) · [结束标记](PASS.txt) | 前者列出模块，后者仅打印启动行。执行脚本在回放成功退出后才生成结束标记 |
| 独立实坐标陈述 | [编译结果](contract/Neutral.pass.txt) · [回放](contract/Neutral.kernel.log) | 编译时不加载 FPW，正常情况下编译日志为空 |
| 与实坐标陈述比对 | [公理](contract/LocalMatch.log) · [回放](contract/LocalMatch.kernel.log) | 从同一证明库导出反例并否定对应的全称唯一性命题 |
| 层势核验 | [类型与公理](contract/LayerCheck.log) · [回放](contract/LayerCheck.kernel.log) | 检查实际运动内壁问题的局部解析逆 |

原工程较早的输出保留在 [evidence](../evidence/)。这些日志是核验记录。独立审查应检查数学定义并重新运行命令。
