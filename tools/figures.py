"""Generate the geometry diagram and the radial plot used in the readers.
No numerical scattering solve is used in the diagram. Fonts are embedded in the PDFs.
"""
from pathlib import Path
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS","1")
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib import patches
from matplotlib import font_manager
import numpy as np
from scipy.special import j1, jn_zeros

DST=Path(__file__).resolve().parents[1]/'docs'/'figures'
DST.mkdir(exist_ok=True,parents=True)
ink='#142e46'
green='#00685e'
gold='#b45119'
light='#e6eeed'
slate='#496176'
plt.rcParams.update({'font.size':10, 'text.color':ink, 'font.family':'DejaVu Sans',
                     'mathtext.fontset':'dejavusans', 'pdf.fonttype':42,
                     'axes.unicode_minus':False,'axes.linewidth':.7,'axes.edgecolor':slate,
                     'xtick.color':slate,'ytick.color':slate,'axes.labelcolor':ink})
def labels(language):
    fonts={f.name for f in font_manager.fontManager.ttflist}
    if language=='zh':
        for font in ('Microsoft YaHei','SimHei','Noto Sans CJK SC','Noto Sans SC','SimSun'):
            if font in fonts:
                return {'fontfamily':font}
        raise RuntimeError('Install a Simplified Chinese sans-serif font for the figures.')
    return {}

def save(fig,key,lang):
    for ext in ['pdf','png']:
        path=DST/f'{key}.{lang}.{ext}'
        meta={'CreationDate':None,'ModDate':None,'Author':None,'Creator':'Matplotlib'} if ext=='pdf' else {}
        fig.savefig(path,format=ext,dpi=270,facecolor='white',metadata=meta)
    plt.close(fig)

def geometry(lang):
    fig,axs=plt.subplots(1,2,figsize=(6.52,3.0))
    zh=lang=='zh'
    cfg=labels(lang)
    th=np.linspace(0,2*np.pi,401)
    def contour(r):
        return (np.cos(th)*r*(1+.054*np.sin(3*th)),np.sin(th)*r*(1+.042*np.cos(2*th)))
    for p,ax in enumerate(axs):
        ax.axis('off')
        ax.set_xlim(-1.54,1.48)
        ax.set_ylim(-1.30,1.52)
        ax.set_aspect('equal')
        ax.text(-1.43,1.32,('A' if p==0 else 'B'),fontsize=11,fontweight='bold',color=green)
        ax.text(-1.11,1.32,(r'$D_- = B\ \sqcup\ H$' if p==0 else r'$D_+ = B\ \sqcup\ O$'),fontsize=11)
        for y in [-.32,0,.32]:
            ax.annotate('',xy=(-1.15,y),xytext=(-1.5,y),
                        arrowprops={'arrowstyle':'->','lw':1,'color':slate})
        for j in range(20):
            t=(j+.5)*np.pi/10
            r=.048+.014*np.sin(3*t-.67)
            ax.add_patch(patches.Circle((np.cos(t),np.sin(t)),r,color=ink))
        x,y=contour(.568)
        if p==0:
            ax.fill(x,y,color=light)
            ax.plot(x,y,color=gold,dashes=[3,2],lw=1.5)
            x,y=contour(.31)
        ax.fill(x,y,facecolor=green,edgecolor=ink,lw=1.15)
        ax.text(0,0,('H' if p==0 else 'O'),color='white',ha='center',va='center',fontsize=13,fontstyle='italic')
        if p==0:
            ax.annotate(r'$\partial O$',(.55,.12),xytext=(.60,.24),
                        fontsize=9.5, color=gold,arrowprops={'arrowstyle':'-','color':gold,'lw':.9})
        ax.text(1.08,.65,'B',fontstyle='italic',fontsize=11)
        ax.plot([.93,1.075],[.45,.615],color=slate,lw=.7)
    axs[0].text(-1.46,-1.27,'虚线处总场也为零' if zh else 'The dashed curve is also nodal.',fontsize=9.5,**cfg)
    axs[1].text(-1.46,-1.27,'把外层零线改作实体边界' if zh else 'Fill up to the outer nodal curve.',fontsize=9.5,**cfg)
    fig.subplots_adjust(left=0,right=1,wspace=.065,bottom=.025,top=.985)
    save(fig,'geometry',lang)

def radial(lang):
    fig,ax=plt.subplots(figsize=(6.52,2.95))
    zh=lang=='zh'
    font=labels(lang)
    x=np.linspace(0,8.9,1801)
    a,b=jn_zeros(1,2)
    ax.axvspan(a,b,color=light)
    ax.axhline(0,color=slate,lw=.65)
    ax.plot(x,j1(x),lw=1.95,color=green)
    for at,name in [(a,'a'),(b,'b')]:
        ax.axvline(at,color=gold,lw=.86,linestyle=(0,(3,3)))
        ax.plot(at,0,'o',markersize=5,mfc='white',color=gold,markeredgewidth=1.35)
        ax.text(at,.61,f'{name} = {at:.4f}…',ha='center',va='bottom',fontsize=9.4,color=gold)
    ax.text(.32,.545,r'$J_1(r)$',ha='left',color=green,fontsize=12)
    ax.text((a+b)/2,.24,'两圆之间的环域' if zh else 'Reference shell',ha='center',fontsize=9.7,**font)
    ax.set_ylim(-.42,.74)
    ax.set_xlim(0,8.9)
    ax.set_yticks([-.3,0,.3,.6])
    ax.set_xticks(range(9))
    ax.spines[['top','right']].set_visible(False)
    ax.set_xlabel('无量纲半径  r' if zh else 'Dimensionless radius  r',fontsize=9.6,**font)
    fig.subplots_adjust(left=.078,right=.985,top=.977,bottom=.20)
    save(fig,'radial',lang)
for language in ('en','zh'):
    geometry(language)
    radial(language)
