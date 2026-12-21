"""Build the Chinese and English collected volumes from the individual PDFs.
Run with Tectonic on PATH and PyMuPDF installed. Each section keeps its own folios.
"""
from pathlib import Path
import subprocess
import tempfile

import pymupdf as pdf

DOCS = Path(__file__).resolve().parents[1] / 'docs'
CHAPTERS = [
    ('results', '结论、量词与适用范围', 'Result, quantifiers and scope'),
    ('paper', '单平面波不能唯一确定有限多分量声软障碍', 'Nonuniqueness for a single incident plane wave'),
    ('proof', '证明路线与关键估计', 'A proof guide to the two-wall construction'),
    ('lean', '从实坐标命题读 Lean 4 形式化', 'Formalization from the real-plane statement'),
    ('review', '审查、修订与证据', 'Objections, revisions and checks'),
    ('history', '从唯一性猜想到双壁反例', 'An AI-assisted research history'),
    ('supplement', '等径微盘、谱分裂与远隔复制', 'Equal disks, spectral splitting and replication'),
    ('notes', '计数、能流与谱的七篇笔记', 'Seven notes on counting, current and spectra'),
    ('school', '高中读本 · 一次照射能看出形状吗？', 'High school · Can one wave reveal the shape?'),
    ('college', '本科读本 · 从两条零曲线到相同的远场', 'Undergraduate · From nodal curves to the far field'),
]
LINK = 'https://github.com/holdonyb/fpw-two-walls'
TEMPLATE = r"""\documentclass[11pt,a4paper]{article}
\usepackage{fontspec}
@LANG@
\usepackage{geometry,graphicx,xcolor,hyperref}
\geometry{left=24mm,right=24mm,top=21mm,bottom=18mm}
\definecolor{ink}{HTML}{142E46}
\definecolor{green}{HTML}{00685E}
\definecolor{faint}{HTML}{496176}
\definecolor{rust}{HTML}{AB4B15}
\hypersetup{colorlinks=true,urlcolor=green,pdfauthor={}}
\pagestyle{empty}
\setlength{\parindent}{0pt}
\begin{document}
\sffamily
{\small\color{green}\bfseries @SERIES@ \hfill 2026-12-21}\par
\vspace{2pt}{\color{green}\hrule height .75pt}
\vspace{19pt}
{\fontsize{26}{31}\selectfont\color{ink}\bfseries @TITLE@\par}
\vspace{6pt}
{\color{faint}\normalsize @DESC@\par}
\vspace{8pt}
{\centering\includegraphics[width=.81\linewidth]{../figures/geometry.@LOCALE@.pdf}\par}
\vspace{2pt}
{\footnotesize\color{faint}\centering @EXAMPLE@\par}
\vspace{15pt}
{\small\color{green}\bfseries @CONTENTS@ \hfill @FOLIO@}\par
\vspace{5pt}
@ROWS@
\vfill
{\small\color{faint}@LEGEND@\par}
\vspace{7pt}
{\color{green}\hrule height .45pt}
\vspace{6pt}
{\footnotesize\color{ink}TS-FPW2D-v1 \hfill \href{@LINK@}{github.com/holdonyb/fpw-two-walls}}\par
\end{document}
"""
FONTS = r"""\usepackage{xeCJK}
\IfFontExistsTF{SimSun}{\setCJKmainfont[BoldFont=SimHei]{SimSun}\setCJKsansfont[BoldFont=SimHei]{Microsoft YaHei}}{\setCJKmainfont{Noto Serif CJK SC}\setCJKsansfont{Noto Sans CJK SC}}"""

def volume(locale, dest):
    zh = locale == 'zh'
    labels = {
        "LANG": FONTS if zh else '',
        "LOCALE": locale, "LINK": LINK,
        "SERIES": '二维声软逆散射　/　中文合订本' if zh else 'PLANAR INVERSE SCATTERING   /   COLLECTED EDITION',
        "TITLE": '一次入射，两条零壁' if zh else 'One wave, two nodal walls',
        "DESC": '同一束平面波照射两组不同的声软障碍，得到完全相同的全角复远场。' if zh else 'Two different sound-soft configurations have identical complex far fields for the same incident plane wave.',
        "CONTENTS": '点击章节跳转' if zh else 'Select a chapter',
        "FOLIO": '起始页' if zh else 'Starts on',
        "EXAMPLE": '公共盘组相同。虚线为另一条零壁。示意图不按比例。' if zh else 'The disks are shared. The dashed wall is also nodal. Schematic, not to scale.',
        "LEGEND": '各篇保留独立页码。Lean 4 核验覆盖反例主结论。补篇和笔记另附数学证明。' if zh else 'Each work retains its own pagination. Lean 4 checks the main refutation. The supplement and notes have separate mathematical arguments.',
    }
    sections = []
    rows = []
    pos = 2
    for idx, (stem, cn, en) in enumerate(CHAPTERS, 1):
        title = cn if zh else en
        file = DOCS / f'{stem}.{locale}.pdf'
        with pdf.open(file) as doc:
            assert not doc.metadata.get('author')
            sections.append((title, pos, file, len(doc)))
            rows.append(r'{\color{rust}\footnotesize\bfseries %02d}\quad{\color{ink}%s}\hfill{\color{green}\bfseries %d}\par\vspace{8pt}' % (idx, title, pos))
            pos += len(doc)
    labels['ROWS'] = '\n'.join(rows)
    tex = TEMPLATE
    for key, value in labels.items():
        tex = tex.replace('@' + key + '@', value)
    texfile = DOCS / 'tex' / f'cover.{locale}.tex'
    texfile.write_text(tex, encoding='utf8')
    with tempfile.TemporaryDirectory() as temp:
        subprocess.run(['tectonic','--outdir',temp,texfile.name],cwd=texfile.parent,check=True)
        with pdf.open(Path(temp)/f'cover.{locale}.pdf') as combined:
            assert len(combined)==1
            toc = [[1,labels['CONTENTS'],1]]
            for title, start, path, length in sections:
                with pdf.open(path) as chapter:
                    toc.append([1,title,start])
                    toc.extend([lvl+1,subtitle,page+start-1] for lvl,subtitle,page in chapter.get_toc() if page>0)
                    combined.insert_pdf(chapter)
            page = combined[0]
            index = [b for b in page.get_text('words') if b[0]<88 and b[4] in {str(n).zfill(2) for n in range(1,11)}]
            assert len(index)==10, index
            for j, (_, start, _, _) in enumerate(sections):
                _, top, _, bottom, num, *_ = index[j]
                assert int(num)==j+1
                rect = pdf.Rect(66,top-4,page.rect.width-64,bottom+3)
                page.insert_link({'kind':pdf.LINK_GOTO,'from':rect,'page':start-1,'to':pdf.Point(0,0)})
            combined.set_toc(toc)
            combined.set_metadata({'title':labels['TITLE'],'author':'','subject':labels['SERIES']})
            # Keep the original section folios visible. Viewer page numbers use volume positions.
            assert len(combined)==pos-1
            combined.save(dest, garbage=4,deflate=True)
    with pdf.open(dest) as check:
        links=check[0].get_links()
        assert sorted(item['page']+1 for item in links if item['kind']==pdf.LINK_GOTO)==[s[1] for s in sections]
        assert any(item.get('uri')==LINK for item in links)
        assert len(check.get_toc())==len(toc)
        print(dest.name, len(check), 'pages,', len(toc), 'bookmarks')

if __name__ == '__main__':
    for lang in ['zh','en']:
        volume(lang, DOCS / f'volume.{lang}.pdf')
