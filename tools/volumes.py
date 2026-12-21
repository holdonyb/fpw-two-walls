"""Build the Chinese and English collected volumes from the individual PDFs.
Run with Tectonic on PATH and PyMuPDF installed. Each section keeps its own folios.
"""
from pathlib import Path
import subprocess
import json
import tempfile

import pymupdf as pdf

DOCS = Path(__file__).resolve().parents[1] / 'docs'
CHAPTERS = [
    ('results', '结论、量词与适用范围', 'Result, quantifiers and scope'),
    ('paper', '单平面波不能唯一确定有限多分量声软障碍', 'Nonuniqueness for a single incident plane wave'),
    ('proof', '证明导读 · 怎样把反例做出来', 'Proof guide · From ruling it out to making it work'),
    ('lean', '从实坐标命题读 Lean 4 形式化', 'Formalization from the real-plane statement'),
    ('review', '审查、修订与证据', 'Objections, revisions and checks'),
    ('history', '从唯一性猜想到双壁反例', 'An AI-assisted research history'),
    ('supplement', '等径微盘、谱分裂与远隔复制', 'Equal disks, spectral splitting and replication'),
    ('notes', '计数、能流与谱的七篇笔记', 'Seven notes on counting, current and spectra'),
    ('school', '高中读本 · 哪条线可以变成一堵墙？', 'High school · Where could you put a wall?'),
    ('college', '本科读本 · 把一条几乎安静的圆调到处处安静', 'Undergraduate · Can we make a nearly quiet circle exactly quiet?'),
    ('background', '跨学科预备课 · 从一根粉笔线到一束波', 'Background · From a chalk line to a wave'),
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
{\centering\includegraphics[width=.81\linewidth]{../figures/samefield.@LOCALE@.pdf}\par}
\vspace{2pt}
{\footnotesize\color{faint}\centering @EXAMPLE@\par}
\vspace{15pt}
{\small\color{green}\bfseries @CONTENTS@ \hfill @FOLIO@}\par
\vspace{5pt}
@ROWS@
\vspace{8pt}
{\color{green!35}\hrule height .6pt}
\vspace{8pt}
{\small\bfseries\color{green}@GUIDE@\hfill 02 - 03}\par
\vfill
{\small\color{faint}@LEGEND@\par}
\vspace{7pt}
{\color{green}\hrule height .45pt}
\vspace{6pt}
{\footnotesize\color{ink}TS-FPW2D-v1 \hfill \href{@LINK@}{github.com/holdonyb/fpw-two-walls}}\par
@GUIDES@
\end{document}
"""
FONTS = r"""\usepackage{xeCJK}
\IfFontExistsTF{SimSun}{\setCJKmainfont[BoldFont=SimHei]{SimSun}\setCJKsansfont[BoldFont=SimHei]{Microsoft YaHei}}{\setCJKmainfont{Noto Serif CJK SC}\setCJKsansfont{Noto Sans CJK SC}}"""

# Guide references use printed folios within each booklet. Convert them to
# physical PDF positions so a click still works in the merged volume.
READERS = ('school', 'college', 'proof')
PATHS = json.loads(Path(__file__).with_name('reading-paths.json').read_text(encoding='utf8'))
LESSONS = json.loads(Path(__file__).with_name('background-paths.json').read_text(encoding='utf8'))
assert len(PATHS) == 16
assert len(LESSONS) == 24


def route_pages(locale, starts):
    cn = locale == 'zh'
    pages, titles, destinations = [], [], []
    intro = ('先挑一个问题。点击右边的页码，从现象、计算或证明进入。三个数字都是本书的实际页码。'
             if cn else 'Pick a question. The three links take you to the idea, the calculation and the argument.')
    columns = ['高中', '本科', '导读'] if cn else ['School', 'College', 'Proof']
    back = '回到总目录' if cn else 'Contents'
    for group in range(2):
        sub = (['从听到回声，到调出一圈零', '从一束来波，到许多盘的反馈'] if cn else
               ['From an echo to a whole curve of zeros', 'From one wave to an array of disks'])[group]
        titles.append(sub)
        other = ('下一组问题' if group == 0 else '上一组问题') if cn else ('Next questions' if group == 0 else 'Previous questions')
        problem = '从哪一步开始？' if cn else 'Where are you stuck?'
        pages.append(r'\clearpage {\footnotesize\bfseries\color{green}' + back + r'\hfill 0'
                     + str(group+1) + r' / 02}\par\vspace{9pt}' + '\n'
                     + r'{\fontsize{19}{24}\selectfont\bfseries\color{ink}' + sub + r'}\par\vspace{7pt}' + '\n'
                     + r'{\small\color{faint}' + intro + r'}\par\vspace{12pt}' + '\n'
                     + r'{\small\bfseries\color{green}' + problem + r'\hfill '
                     + ''.join(r'\makebox[13mm][c]{' + s + '}' for s in columns) + r'}\par\vspace{4pt}')
        this_page = []
        for i in range(8*group, 8*(group+1)):
            entry = PATHS[i]
            question, detail = (s.replace('%', r'\%') for s in entry[locale])
            numbers = [entry[k] + starts[k] - 1 for k in READERS]
            this_page.append(numbers)
            pages.append(r'{\color{green!28}\hrule height .4pt}\vspace{7pt}'
                         + r'\begin{minipage}[t][54pt][t]{\dimexpr\linewidth-39mm\relax}\raggedright '
                         + r'{\color{rust}\bfseries\footnotesize ' + f'{i+1:02d}' + r'}\quad '
                         + r'{\color{ink}\bfseries\fontsize{10.5}{12}\selectfont ' + question + r'}\par\vspace{4pt}'
                         + r'{\small\color{faint}'+ detail + r'}\end{minipage}%'+ '\n'
                         + ''.join(r'\makebox[13mm][c]{\bfseries\color{green}' + str(x) + '}' for x in numbers)
                         + r'\par\vspace{4pt}')
        pages.append(r'\vfill{\small\color{faint}' + ('点击分册页脚可返回问题。' if cn else 'Select Q in a guide footer to return to the questions.')
                     + r'\hfill\bfseries\color{green}' + other + r'}\par')
        destinations.append(this_page)
    return '\n'.join(pages), titles, destinations


def jump(doc, index, box, target):
    doc[index].insert_link({'kind': pdf.LINK_GOTO, 'from': pdf.Rect(box),
                            'page': target - 1, 'to': pdf.Point(0, 0)})


def route_links(doc, destinations, sections):
    # Every link is placed using the printed coordinates of the target numeral.
    here = doc[0].search_for('02 - 03')
    assert len(here) == 1
    jump(doc, 0, (64, here[0].y0-6, 532, here[0].y1+6), 2)
    for page, matrix in enumerate(destinations, 1):
        words = doc[page].get_text('words')
        nums = sorted((w for w in words if w[0] > 424 and w[4].isdecimal() and 118 < w[1] < 765),
                      key=lambda w: (round(w[1]), w[0]))
        assert len(nums) == 24, nums
        for r, expected in enumerate(matrix):
            row = nums[3*r:3*r+3]
            assert [int(x[4]) for x in row] == expected, (row, expected)
            for w, place in zip(row, expected):
                x = (w[0]+w[2])/2
                jump(doc, page, (x-17, w[1]-6, x+17, w[3]+17), place)
        jump(doc, page, (65, 38, 247, 84), 1)
        jump(doc, page, (364, 753, 546, 824), 4-page)
    for _, start, path, n in sections:
        key = path.name.split('.')[0]
        if key not in READERS:
            continue
        for folio in range(1, n+1):
            index = start+folio-2
            for left, text, target in ((242, 'Q 01 - 08', 2), (311, 'Q 09 - 16', 3)):
                doc[index].insert_text((left, 815), text, fontname='hebo',
                                       fontsize=9, color=(0, .41, .37))
                jump(doc, index, (left-5, 798, left+49, 824), target)


def lesson_links(doc, locale, starts):
    """Pair every reader page with a lesson and print its return address."""
    green = (0, .41, .37)
    rust = (.63, .27, .07)
    cn = locale == 'zh'
    labels = ('高中', '本科', '导读') if cn else ('School', 'College', 'Proof')
    for num, item in enumerate(LESSONS, 1):
        target = starts['background'] + num - 1
        pg = doc[target - 1]
        head = ('读到哪里，点页码回到那里。下列数字是合订本的页码。' if cn
                else 'Return to a passage by its page number in this volume.')
        pg.draw_line((66, 689), (528, 689), width=.65, color=green)
        pg.insert_text((66, 707), head, fontname='china-s' if cn else 'hebo',
                       fontsize=10, color=green)
        for row, key in enumerate(READERS):
            if not item[key]:
                continue
            y = 729 + row*22
            pg.insert_text((66, y), labels[row], fontname='china-s' if cn else 'hebo',
                           fontsize=10, color=rust)
            for j, folio in enumerate(item[key]):
                source = starts[key] + folio - 1
                x = 125 + j*38
                pg.insert_text((x, y), str(source), fontname='hebo', fontsize=10, color=green)
                jump(doc, target-1, (x-6, y-15, x+25, y+5), source)
                # Avoid dependencies on installed fonts and on a PDF viewer's back button.
                if cn:
                    doc[source-1].insert_text((375, 815), '预备课', fontname='china-s',
                                              fontsize=9, color=rust)
                    doc[source-1].insert_text((407, 815), f'{num:02}', fontname='hebo',
                                              fontsize=9, color=rust)
                    doc[source-1].insert_text((424, 815), item['zh'], fontname='china-s',
                                              fontsize=9, color=rust)
                else:
                    label = f"Lesson {num:02}   {item['en']}"
                    assert pdf.get_text_length(label, fontname='hebo', fontsize=9) < 130
                    doc[source-1].insert_text((375, 815), label, fontname='hebo',
                                              fontsize=9, color=rust)
                jump(doc, source-1, (370, 798, 504, 824), target)
        pg.insert_text((249, 815), '回到目录' if cn else '01   /   CONTENTS',
                       fontname='china-s' if cn else 'hebo', fontsize=9, color=green)
        jump(doc, target-1, (223, 798, 353, 824), 1)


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
        "EXAMPLE": '只改变中央物体。左图的虚线成为右图的边界。示意图不按比例。' if zh else 'Only the central object changes. The dashed zero becomes the boundary. Schematic.',
        "LEGEND": '页脚保留分册页码。点击棕色「预备课」可补背景，课后点页码返回。Lean 4 核验覆盖反例主结论。补篇和笔记另附数学证明。' if zh else 'Use the brown lesson links in the reader footers for background. Return via the page numbers after each lesson. Lean 4 checks the main refutation. The supplement and notes give separate arguments.',
    }
    sections = []
    rows = []
    pos = 4
    for idx, (stem, cn, en) in enumerate(CHAPTERS, 1):
        title = cn if zh else en
        file = DOCS / f'{stem}.{locale}.pdf'
        with pdf.open(file) as doc:
            assert not doc.metadata.get('author')
            sections.append((title, pos, file, len(doc)))
            rows.append(r'{\color{rust}\footnotesize\bfseries %02d}\quad{\color{ink}%s}\hfill{\color{green}\bfseries %d}\par\vspace{8pt}' % (idx, title, pos))
            pos += len(doc)
    starts = {path.name.split('.')[0]: start for _,start,path,_ in sections}
    labels['GUIDE'] = '先从一个问题读起。点击这里，按高中、本科、导读三种讲法跳转。' if zh else 'Start with a question. Click to compare the three explanations.'
    labels['GUIDES'], paths, destinations = route_pages(locale, starts)
    labels['ROWS'] = '\n'.join(rows)
    tex = TEMPLATE
    for key, value in labels.items():
        tex = tex.replace('@' + key + '@', value)
    texfile = DOCS / 'tex' / f'cover.{locale}.tex'
    texfile.write_text(tex, encoding='utf8', newline='\n')
    with tempfile.TemporaryDirectory() as temp:
        subprocess.run(['tectonic','--outdir',temp,texfile.name],cwd=texfile.parent,check=True)
        with pdf.open(Path(temp)/f'cover.{locale}.pdf') as combined:
            assert len(combined)==3, len(combined)
            toc = [[1,labels['CONTENTS'],1]]
            toc += [[1,title,i+2] for i,title in enumerate(paths)]
            for title, start, path, length in sections:
                with pdf.open(path) as chapter:
                    toc.append([1,title,start])
                    toc.extend([lvl+1,subtitle,page+start-1] for lvl,subtitle,page in chapter.get_toc() if page>0)
                    combined.insert_pdf(chapter)
            page = combined[0]
            index = [b for b in page.get_text('words') if b[0]<88 and b[4] in {str(n).zfill(2) for n in range(1,len(sections)+1)}]
            assert len(index)==len(sections), index
            for j, (_, start, _, _) in enumerate(sections):
                _, top, _, bottom, num, *_ = index[j]
                assert int(num)==j+1
                rect = pdf.Rect(66,top-4,page.rect.width-64,bottom+3)
                page.insert_link({'kind':pdf.LINK_GOTO,'from':rect,'page':start-1,'to':pdf.Point(0,0)})
            route_links(combined, destinations, sections)
            lesson_links(combined, locale, starts)
            combined.set_toc(toc)
            combined.set_metadata({'title':labels['TITLE'],'author':'','subject':labels['SERIES']})
            # Keep the original section folios visible. Viewer page numbers use volume positions.
            assert len(combined)==pos-1
            combined.save(dest, garbage=4,deflate=True)
    with pdf.open(dest) as check:
        links=check[0].get_links()
        assert sorted(item['page']+1 for item in links if item['kind']==pdf.LINK_GOTO)==[2]+[s[1] for s in sections]
        assert any(item.get('uri')==LINK for item in links)
        assert len(check.get_toc())==len(toc)
        for page, matrix in enumerate(destinations, 1):
            goals = sorted(l['page']+1 for l in check[page].get_links() if l['kind']==pdf.LINK_GOTO)
            assert goals == sorted([1, 4-page] + [n for row in matrix for n in row])
        for key in READERS:
            length = next(n for _,_,file,n in sections if file.name.split('.')[0] == key)
            for i in range(length):
                lesson, = [n for n, entry in enumerate(LESSONS) if i+1 in entry[key]]
                src, to = starts[key]-1+i, starts['background']-1+lesson
                assert {1, 2, to} <= {l.get('page') for l in check[src].get_links() if l['kind']==pdf.LINK_GOTO}
                assert src in {l.get('page') for l in check[to].get_links() if l['kind']==pdf.LINK_GOTO}
        print(dest.name, len(check), 'pages,', len(toc), 'bookmarks')

if __name__ == '__main__':
    for lang in ['zh','en']:
        volume(lang, DOCS / f'volume.{lang}.pdf')
