# 定理、引理与研究分支

[English](README.md) · [首页](../README.zh.md) · [证明路线](../docs/proof.zh.md) · [研究历程](../docs/history.zh.md)

[803 个研究主题的年表](timeline/README.md) · [证据与分类](records/README.md)

## 离线检索页

[下载整个仓库](https://github.com/holdonyb/fpw-two-walls/archive/refs/heads/main.zip)并解压，在浏览器打开 [catalog/search.html](search.html)。GitHub 的文件预览只显示源码。索引嵌入单个 HTML 文件，查询无需联网。本地链接按仓库目录定位，另有带行号的 GitHub 链接。可选中文或英文，输入 T1717、PI525、临界带宽、FPW.refutation 或其他词。点一条结果可查直接依赖与反向引用。

共 9,780 项，含 Lean 库的声明、研究记录、旁支和年表。同名项可能来自多个模块，历史条目包括已经被否定的主张。选择仅看定理可过滤定义及其他非定理条目，但仍包含由 Lean 生成的定理。读取时请连同模块和状态标签检查。

## 机器核验的声明

| 工程 | 模块 | 声明记录 | 其中定理类 | 去重显示名 |
|---|---:|---:|---:|---:|
| [主工程](lean/primary.zh.md) | 164 | 7,194 | 5,841 | 7,173 |

点模块名读源码，点声明数量读该模块的完整清单。`type` 是 Lean 对类型的排印，可能用省略号略去证明项。`uses` 只列同一项目内直接引用的常量。`line` 为 0 表示没有可靠的唯一源码行。按工程、模块和名字联合定位。一个名字可能对应多个编译器辅助项。统计包含编译器生成项。

[声明总表](lean/primary.jsonl)为 UTF-8 JSON Lines，可下载后离线查询。表只统计工程根模块下的声明，额外核验文件见[实坐标比对](../lean/README.zh.md)。

## 研究过程中提出的主张

[历史全表 JSON](records.json)包含 1,725 条带依赖的主记录、201 个输入引用编号和 58 个[旁支问题](records/questions.md)。记录给出原始数学陈述与检索用译文，可沿直接依赖向前阅读。短句中出现的“上述”等词指相应的研究阶段。输入编号和 PI 号用于溯源。这里没有把所有内部阶段稿、私人通信或脚本的原始日志作为文献发布。

### 入口

- [T0074 至 T0076](records/02.md#t0074) 并列原交叉壁主张、壳迹非归属主张和唯一性目标。记录中的 `open` 是旧肯定性路线状态。另列的否证已经推翻后两条普遍断言。
- [T1706 至 T1714](records/35.md#t1706) 涵盖候选有限性、回流和单侧条件，对应[七篇笔记](../docs/notes.zh.md)。
- [T1715 至 T1717](records/35.md#t1715) 对应[反例主文](../docs/paper.zh.md)，[T1718 至 T1720](records/35.md#t1718) 对应[数学补篇](../docs/supplement.zh.md)。
- [T1721 至 T1723](records/35.md#t1721) 标出正式库的主结论及入口。T1724、T1725 仅保留另一次交叉检查的历史记录，不另附工程。

早期表保留 1,657 条 `author-proof`、64 条 `conditional-author-proof`、一条 `inherited-author-proof` 和三条 `open`。前三种分别是当时判断在所述范围内给出了论证、依赖附加条件和沿用了既有论证。它们不等于独立同行评审或 Lean 结果。遇到数学问题应核对原文、条件和依赖。旁支表包含被否定的提案。

[分册目录](records/README.md) · [第一册](records/01.md) · [末册](records/35.md) · [所有旁支](records/questions.md)

## 离线查询

在仓库根运行，无需安装第三方包。`--deps` 列出直接引用。逐条记录保留证据层次。`--type` 同时检索 Lean 类型。

```sh
python -I -B -X utf8 tools/find.py T1717 --deps
python -I -B -X utf8 tools/find.py PI525 --from history --exact
python -I -B -X utf8 tools/find.py FPW.refutation --exact --deps
python -I -B -X utf8 tools/find.py farFieldMap --from primary --type
```
