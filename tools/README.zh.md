# 资料校验与再生成

[English](README.md) · [中文首页](../README.zh.md) · [全文与读本](../docs/README.md) · [Lean 4 回放](../lean/README.zh.md)

## 拿到文件以后

在解压后的仓库根目录运行。前两条只需 Python 3.11 标准库，可完全离线执行。

```sh
python -I -B -W error -X utf8 tools/verify.py
python -I -B -W error -X utf8 tools/find.py T1717 --deps
```

[verify.py](verify.py) 核对 [SHA256SUMS](../SHA256SUMS) 列出的字节、内部文档链接、声明总表与分表、Lean 模块清单和已记录的回放结果。它也检查研究记录的引用与 13 个反检程序的摘要。中英文正文和首页的 364 对独立陈列公式在去掉翻译文字、空白和句末英文句点后逐对比较 TeX 源码。这项检查不涵盖行内公式，也不能判定推导是否正确。它不会重新执行 Lean，不调用网络，也不对校验表本身提供签名认证。校验表不包含自身，额外的本地编译输出不会影响校验。请保留下载时的行尾格式。

若要自己重做推导检查，请另行执行 [Lean 回放](../lean/README.zh.md)和[反检程序](../diagnostics/README.zh.md)。[检索说明](../catalog/README.zh.md)给出记录编号、Lean 名字和依赖查询示例。

## 从编译结果重新生成声明索引

构建完 Lean 工程后，在仓库根目录运行以下 Python 代码。导出过程使用临时文件，最后一步会更新本地 `catalog/lean/`。

```python
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path.cwd()
with tempfile.TemporaryDirectory() as tmp:
    dest = Path(tmp, "primary.log")
    with dest.open("wb") as out:
        subprocess.run(["lake", "env", "lean", str(root / "tools/DeclIndex.lean")],
                       cwd=root / "lean", stdout=out, check=True)
    subprocess.run([sys.executable, "-I", "-B", "-W", "error", "-X", "utf8",
                    "tools/build_index.py", str(dest)], check=True)
```

[DeclIndex.lean](DeclIndex.lean) 只读取已编译环境。查询使用 `(工程, 模块, 声明名)` 三元组，以免把跨模块同名的辅助项合并。核对证明请直接读源文件，打印的类型可能省略证明项。

更新目录后执行 `python tools/build_search.py` 可重新生成[离线检索页](../catalog/search.html)。生成器读取历史表、年表和 Lean 目录，不依赖任何网络服务。

## 重新排版

每个文档有 Markdown、[XeLaTeX 稿](../docs/tex/)和 PDF。图表已附在 [figures](../docs/figures/)。在仓库根目录运行下列命令即可单独重排两份主文。生成其他分册时换用相应的文件名。

```sh
cd docs/tex
tectonic --outdir .. paper.zh.tex
tectonic --outdir .. paper.en.tex
cd ../..
```

中文需要可用的 CJK 字体。源文件优先使用宋体、黑体和微软雅黑，备用字体是 Noto Serif CJK SC 和 Noto Sans CJK SC。Tectonic 初次获取 TeX 依赖可能需要联网。

- [figures.py](figures.py) 生成概念示意图与 Bessel 曲线。排版环境使用 Python 3.11、NumPy 2.4.1、SciPy 1.17.1 和 Matplotlib 3.11.2。若重绘，先运行 `python tools/figures.py` 再排版相应分册。
- [worked_examples.py](worked_examples.py) 用 Python 3.11 标准库从幂级数出发复算两个零点、采样混叠、墙的位移、通量、盘半径与反馈。试用 `python -I -B -X utf8 -W error tools/worked_examples.py --n 9 --theta 45`。把 9 换成 10，镜像伙伴现在恰好落在采样点上。
- [plates.py](plates.py) 生成[十四对图解](../docs/figures/README.zh.md)和 [plate-data.json](../docs/figures/plate-data.json)。先用 `python tools/plates.py --check` 复算绘图所用的数值。已收录图件的文件校验值由上述 verify.py 核对。重绘时去掉 `--check`，之后重新排版引用它们的分册。中文字体用 Microsoft YaHei，英文字体用 DejaVu Sans。字体或绘图库变动可能改变图件字节。
- [reading-paths.json](reading-paths.json) 每个问题中的三个整数指向高中、本科和导读各自的分册页码。合订时自动换算为全书页码，并检查正反向跳转。调整分页后需要重新核对问题所指的段落。
- [background-paths.json](background-paths.json) 把三份读本的 129 个分册页码分配到 24 节预备课。合订本逐页检查去程和返程链接，网页锚点由上方的核验程序另查。
- [volumes.py](volumes.py) 读取现有的二十二份分册 PDF。装好 PyMuPDF 1.27.2.2 并将 Tectonic 加入 PATH 后，从仓库根目录执行 `python tools/volumes.py`。脚本会重新生成两本合订本，检查书签和目录跳转。
- 字体、打包器和时间信息可能改变重排 PDF 的字节。校验原发行文件应先于本地重排。
