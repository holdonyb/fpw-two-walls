"""Rebuild the reader plates from equations in PI525, with no imported wave fields.

Usage: python -I -B -W error tools/plates.py [plate ...]
Use --check instead of a plate name for independent equation and convergence tests.
The numbered panels are teaching examples, not parameters for the existence theorem.
"""
from pathlib import Path
from hashlib import sha256
import json
import os
import sys
for name in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[name] = '1'
import numpy as np
import scipy
from scipy.special import jv, jvp, jn_zeros, hankel1 as H
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib import patches, font_manager, colors
from matplotlib.collections import LineCollection
from matplotlib.path import Path as MPath

OUT = Path(__file__).resolve().parents[1] / 'docs' / 'figures'
PI = np.pi
a,b = jn_zeros(1,2)
L = float(np.log(b/a))
R = lambda j: H(j,b)/H(j,a)
C = jvp(1,a) / jvp(1,b)  # Absolute normal displacements, not relative ones.
E = (jv(3,b)-R(3)*jv(3,a))/jvp(1,b)
f = E / (C*(R(3)-R(1).conjugate()))
g = C*R(1).conjugate()*f
ink, night, muted = '#102d43', '#081e33', '#476374'
teal, aqua, mint = '#00786e', '#57e4ce', '#b5f2dc'
burn, gold, hot = '#b54420', '#fac170', '#f08444'
paper, soft, line = '#fbfaf6', '#e7f2ef', '#cadad8'
blue, plum = '#24569b', '#894686'
fonts = {x.name for x in font_manager.fontManager.ttflist}
def pick(*names):
    return next((s for s in names if s in fonts), 'DejaVu Sans')
ZH = pick('Microsoft YaHei','Noto Sans CJK SC','Noto Sans SC','SimHei')
EN = pick('DejaVu Sans','Arial')
mpl.rcParams.update({'font.size':10,'font.family':EN,'text.color':ink,
                     'axes.linewidth':.6,'axes.edgecolor':muted,'axes.unicode_minus':True,
                     'pdf.fonttype':42,'mathtext.fontset':'stix','mathtext.default':'it',
                     'path.simplify':False, 'lines.solid_capstyle':'round'})
Z=True
def tr(c,e):
    return c if Z else e
def canvas(height=3.25,bg=paper):
    fig = plt.figure(figsize=(6.55,height),facecolor=bg)
    ax = fig.add_axes([0,0,1,1])
    ax.set(xlim=(0,655),ylim=(0,height*100))
    ax.set_aspect('equal')
    ax.set_axis_off()
    return fig, ax
def label(ax,x,y,s,sz=10,color=ink,align='center',bold=False,**kw):
    return ax.text(x,y,s,fontsize=sz,ha=align,va='center',color=color,
                   weight='bold' if bold else 'normal',
                   fontfamily=ZH if any('\u3400'<=i<='\u9fff' for i in s) else EN,**kw)
def stroke(ax, points, c=muted, lw=.8, ls='-', **kw):
    xx,yy=zip(*points)
    return ax.plot(xx,yy,color=c,lw=lw,ls=ls,**kw)
def arrow(ax,p,q,c=ink,lw=1.1,ms=9,**kw):
    ax.add_patch(patches.FancyArrowPatch(p,q,color=c,arrowstyle='-|>',
        mutation_scale=ms,shrinkA=0,shrinkB=0,linewidth=lw,zorder=3,**kw))
def circle(ax,x,y,r,c=ink,fc='none',lw=1,**kw):
    ax.add_patch(patches.Circle((x,y),r,edgecolor=c,facecolor=fc,lw=lw,**kw))
def heading(ax,x,y,code,title,dark=False,sz=10.2):
    textc,codecol=(paper,aqua) if dark else (ink,teal)
    label(ax,x,y,code,sz-.5,codecol,'left',True)
    label(ax,x+29,y,title,sz,textc,'left',True)
def save(fig,stem):
    key = stem+('.zh' if Z else '.en')
    for ext in ('png','pdf'):
        meta={'CreationDate':None,'ModDate':None,'Author':None,'Creator':'Matplotlib'} if ext=='pdf' else {}
        fig.savefig(OUT/(key+'.'+ext),dpi=300,facecolor=fig.get_facecolor(),metadata=meta)
    plt.close(fig)
    print(key,flush=True)

def samefield():
    """A single sample point in the common exterior, shapes shown schematically."""
    fig,ax=canvas(3.29,night)
    t=np.linspace(0,2*PI,601)
    for j,cx in enumerate((166,489)):
        cy=167
        heading(ax,cx-137,300,'A' if j==0 else 'B',
                [tr('中心放小障碍 H','Small obstacle H'),tr('填到外圈 O','Fill out to O')][j],True,11)
        # Short incident fronts end outside the array.
        for k in range(6):
            x=cx-155+5.4*k
            h=38+5*k
            stroke(ax,[(x,cy-h),(x,cy+h)],'#497b94',.65)
        arrow(ax,(cx-156,cy),(cx-117,cy),mint,1.6,9)
        for k in np.arange(28):
            u=2*PI*(k+.5)/28
            rr=3.5+1.9*np.cos(3*u-.4)
            circle(ax,cx+108*np.cos(u),cy+108*np.sin(u),rr,gold,gold,.5)
        stroke(ax,[(cx+83,cy+69),(cx+97,cy+97),(cx+121,cy+97)],'#bad0d9',.68)
        label(ax,cx+131,cy+97,r'$B$',12,gold)
        for k,r in [(0,65),(1,35)]:
            if j and k: continue
            rr=r*(1+.067*np.sin(3*t+.5)+.05*np.cos(2*t-.7))
            x=cx+rr*np.cos(t)
            y=cy+rr*np.sin(t)
            if j or k:
                ax.fill(x,y,color='#165b68',lw=0)
                ax.plot(x,y,color=aqua,lw=1.6)
                for rr2 in np.arange(.18,.99,.126):
                    ax.plot(cx+(x-cx)*rr2,cy+(y-cy)*rr2,lw=.44,color='#2f8187')
            else:
                ax.plot(x,y,color=gold,lw=1.5,ls=(0,(3.7,2.4)))
        circle(ax,cx,cy,15,night,night,.4)
        label(ax,cx,cy,r'$O$' if j else r'$H$',14,paper)
        circle(ax,cx+130,cy,3.4,paper,paper,1.1)
        label(ax,cx+130,cy+18,r'$X$',12,paper)
        if j==0:
            stroke(ax,[(cx+23,cy-56),(cx+51,cy-105),(cx+97,cy-105)],gold,.9)
            label(ax,cx+101,cy-105,r'$U=0$',10,gold,'left')
        label(ax,cx,26,[tr('虚线在空气里，已经是零线','The dashed curve is in the air.'),
                        tr('同一条线成为声软边界','That same curve is now a wall.')][j],9.6,paper)
    stroke(ax,[(328,44),(328,277)],'#34546a',.65)
    save(fig,'samefield')

def quadrature():
    """Two instantaneous pressure maps of the exact reference mode."""
    fig,ax=canvas(3.89,night)
    cmap=colors.LinearSegmentedColormap.from_list('phase',
         ['#99f3dd','#26b6ac','#176a82','#102b46','#753952','#ec7542','#ffdc87'],N=512)
    bound=8.65
    u=np.linspace(-bound,bound,801)
    xx,yy=np.meshgrid(u,u)
    r=np.hypot(xx,yy)
    factor=jv(1,r)
    for k,cx in enumerate((164,491)):
        cy=206
        heading(ax,cx-145,363,('A','B')[k],
                [tr('此刻的声压','Pressure now'),tr('四分之一周期后','A quarter cycle later')][k],True)
        z=factor*np.cos(np.arctan2(yy,xx)-k*PI/2)
        ax.imshow(z,extent=(cx-144,cx+144,cy-144,cy+144),origin='lower',vmin=-.59,vmax=.59,
                  cmap=cmap,interpolation='bilinear')
        ax.contour(cx+xx*144/bound,cy+yy*144/bound,z,levels=[-.5,-.4,-.3,-.2,-.1,.1,.2,.3,.4,.5],
                   colors='white',linewidths=.34,linestyles='solid',alpha=.30)
        stroke(ax,[(cx-141*k,cy-141*(1-k)),(cx+141*k,cy+141*(1-k))],'#edf8f1',.9,(0,(2.4,3.0)))
        for s,letter in [(a,'a'),(b,'b')]:
            d=s*144/bound
            circle(ax,cx,cy,d,'white',lw=1.08)
            angle=PI*.24
            x,y=cx+d*np.cos(angle),cy+d*np.sin(angle)
            circle(ax,x,y,10.7,paper,paper,.5)
            label(ax,x,y,'$'+letter+'$',12,night)
        label(ax,cx,48,[r'$J_1(r)\,\cos\theta$',r'$J_1(r)\,\sin\theta$'][k],11,paper)
    for j,(title,col) in enumerate([(tr('负','Negative'),mint),(tr('零','Zero'),paper),(tr('正','Positive'),gold)]):
        label(ax,195+132*j,17,title,8.4,col)
    grad=np.linspace(-1,1,256).reshape(1,-1)
    for j in [0,1]:
        ax.imshow(grad[:,j*128:(j+1)*128],cmap=cmap,extent=(232+130*j,292+130*j,13,21),
                  origin='lower',vmin=-1,vmax=1,aspect='auto')
    ax.set_aspect('equal')
    save(fig,'quadrature')

def miss():
    fig,ax=canvas(2.62)
    for k,x in enumerate([113,327,541]):
        y=124
        heading(ax,x-96,237,'ABC'[k],[tr('只差水平量','Horizontal error'),
            tr('多了一点虚部','A small offset'),tr('再加一种调整','Another control')][k],sz=9.1)
        arrow(ax,(x-91,y),(x+91,y),muted,.75,7)
        arrow(ax,(x,y-61),(x,y+73),muted,.75,7)
        if k:
            stroke(ax,[(x-80,y+31),(x+76,y+31)],burn,1.6)
            circle(ax,x,y+31,3,burn,burn,zorder=4)
            if k==1:
                stroke(ax,[(x,y+25),(x,y+5)],burn,1.15,(0,(2,2)))
                label(ax,x+12,y+17,r'$\varepsilon$',12,burn,'left')
            else:
                for dx in (-65,-32,0,32,65):
                    arrow(ax,(x+dx,y+27),(x+dx,y+4),teal,1.0,7)
        if k!=1:stroke(ax,[(x-80,y),(x+76,y)],teal,2)
        circle(ax,x,y,4,ink,paper,1.35,zorder=5)
        label(ax,x-8,y-14,'0',8.8,ink,'right')
        label(ax,x+75,y-14,tr('实','Re'),8.5,muted)
        label(ax,x-11,y+63,tr('虚','Im'),8.5,muted,'right')
        label(ax,x,41,[r'$x+\delta$',r'$x+\delta+i\varepsilon$',r'$x+\delta+i(\varepsilon+y)$'][k],12)
        label(ax,x,16,[tr('经过零点','Reaches zero'),tr('错过零点','Misses zero'),tr('让 y 抵消偏移','Choose the opposite y')][k],9,[teal,burn,teal][k])
    for x in [220,435]:stroke(ax,[(x,24),(x,239)],line,.75)
    save(fig,'miss')

def arrows():
    fig,ax=canvas(2.97)
    for k,cx in enumerate([166,490]):
        cy=157
        heading(ax,cx-140,271,'AB'[k],[tr('四支等长箭头','Four equal arrows'),
             tr('给箭头换长度','Change the lengths')][k])
        for i,r in enumerate([29,58,87]):
            circle(ax,cx,cy,r,line,lw=.64,ls=(0,(1.4,2.5)))
        stroke(ax,[(cx-100,cy),(cx+100,cy)],line,.8)
        stroke(ax,[(cx,cy-92),(cx,cy+92)],line,.8)
        for j,w in enumerate([[2]*4,[3,2,1,2]][k]):
            u=np.array([np.cos(j*PI/2),np.sin(j*PI/2)])
            pt=np.array([cx,cy])
            col=teal if j in [0,2] else blue
            arrow(ax,pt,pt+29*w*u,col,2.55,12)
            label(ax,*(pt+u*(29*w+16)),'$'+[['2','2i','-2','-2i'],['3','2i','-1','-2i']][k][j]+'$',11,col)
        circle(ax,cx,cy,2.5,ink,ink,zorder=4)
        label(ax,cx,26,[r'$2+2i-2-2i=0$',r'$3+2i-1-2i=2$'][k],13,[muted,burn][k])
        if k:
            arrow(ax,(cx+1,cy-13),(cx+58,cy-13),burn,1.4,8.5)
            label(ax,cx+58,cy-30,tr('合计','Net'),8.9,burn)
    stroke(ax,[(328,17),(328,276)],line,.85)
    save(fig,'arrows')

def split():
    """A real boundary mode shifts the complex frequency to 1+n and 1-n."""
    fig,ax=canvas(3.03)
    th=np.linspace(0,2*PI,602)
    cx,cy=119,155
    heading(ax,20,278,'A',tr('二阶形变','Two ripples'))
    heading(ax,279,278,'B',tr('送到外圈的两个分量','Two outgoing harmonics'))
    circle(ax,cx,cy,71,muted,lw=.75,ls=(0,(3,3)))
    for i in range(16):
        phi=i*PI/8
        rr=71*(1+.32*np.cos(2*phi))
        if abs(rr-71)>3:
            u=np.array([np.cos(phi),np.sin(phi)])
            arrow(ax,np.array([cx,cy])+u*71,np.array([cx,cy])+u*rr,muted,.8,6)
    rad=71*(1+.32*np.cos(2*th))
    ax.plot(cx+rad*np.cos(th),cy+rad*np.sin(th),c=teal,lw=2.1)
    label(ax,cx,cy,r'$\cos(2\theta)$',12)
    label(ax,cx,42,r'$e^{i\theta}\cos(2\theta)$',12)
    for n,y,col in [(3,207,teal),(-1,95,burn)]:
        yy=28*np.cos(th*n)
        xx=349+166*th/(2*PI)
        stroke(ax,[(349,y),(515,y)],line,.9)
        ax.plot(xx,y+yy,color=col,lw=1.6)
        ax.plot(xx,y+28*np.sin(th*n),color=col,ls=(0,(3,2)),lw=1.05)
        label(ax,298,y,r'$\frac{1}{2}e^{3i\theta}$' if n==3 else r'$\frac{1}{2}e^{-i\theta}$',12,col)
        label(ax,579,y+13,r'$|R_{'+str(abs(n))+r'}|$',11,col)
        label(ax,579,y-13,f'{abs(R(abs(n))):.4f}',9.7,col)
        v=1 if n>0 else -1
        stroke(ax,[(217,155),(239,155),(256,y)],muted,.8)
        arrow(ax,(256,y),(269,y),muted,.95,6.5)
    label(ax,439,27,tr('实部为实线，虚部为虚线','Solid real part, dashed imaginary part'),9,muted)
    save(fig,'split')

def band():
    fig,ax=canvas(3.49)
    heading(ax,18,324,'A',tr('把外零壁放在正中','Put the test wall midway'),sz=9.7)
    heading(ax,350,324,'B',tr('只少一点会怎样？','What if we lose a little?'),sz=9.7)
    left,mid,right=37,172,307
    for x,y,labeltext in [(left,86,'0'),(mid,248,'L'),(right,86,'2L')]:
        if x==mid:continue
        stroke(ax,[(x,86),(x,254)],muted,.75,(0,(2,2)))
    ax.fill_between([left,mid,right],86,[86,248,86],color='#d5ede7')
    for n in range(8):
        s=n/9
        stroke(ax,[(left+135*s,86+s*162),(right-135*s,86+s*162)],'#9ad3c6',.55)
    stroke(ax,[(left,86),(mid,248),(right,86)],teal,2)
    stroke(ax,[(left-5,86),(right+6,86)],muted,.85)
    stroke(ax,[(mid,86),(mid,248)],burn,1.35,(0,(2,2)))
    circle(ax,mid,248,3.5,burn,burn)
    label(ax,mid,272,r'$d(x)=\min(x,2L-x)$',11)
    for x,m,words in [(left,'0',tr('内壁','Inner')),(mid,'L',tr('外零壁','Test wall')),(right,'2L',tr('辅助圈','Extra circle'))]:
        label(ax,x,68,'$'+m+'$',10.5)
        label(ax,x,43,words,8.7,burn if m=='L' else muted)
    label(ax,mid,19,r'$e^{-nL}\,\cdot\,e^{nL}=1$',11,teal)
    x0,x1,y0,y1=393,618,86,250
    ax.fill_between([x0,x1],y0,[y0,y0+41*9/np.log(10)],color='#ffebdc')
    for q in range(0,5):
        y=y0+q*41
        stroke(ax,[(x0,y),(x1,y)],line,.62)
        label(ax,x0-8,y,r'$10^{'+str(q)+'}$',9.3,muted,'right')
    stroke(ax,[(x0,y1+9),(x0,y0),(x1+5,y0)],muted,.82)
    for q in [0,200,400,600,800]:
        x=x0+(x1-x0)*q/900
        stroke(ax,[(x,y0),(x,y0-4)],muted,.75)
        label(ax,x,y0-16,str(q),8.3,muted)
    ytop=y0+41*9/np.log(10)
    stroke(ax,[(x0,y0),(x1,ytop)],burn,1.8)
    stroke(ax,[(x0,y0),(x1,y0)],teal,1.9)
    for n in [200,500,800]:
        x=x0+(x1-x0)*n/900
        y=y0+41*.01*n/np.log(10)
        circle(ax,x,y,2.8,burn,paper,1.1,zorder=4)
    label(ax,481,232,r'$e^{0.01n}$',12,burn)
    label(ax,509,271,tr('多出的放大倍数','Extra amplification'),8.9,muted)
    label(ax,x1-2,105,r'$1$',10.3,teal)
    label(ax,505,43,tr('角频率 n','Angular index n'),8.7,muted)
    label(ax,505,19,r'$e^{-n(L-0.01)}\,\cdot\,e^{nL}=e^{0.01n}$',10,burn)
    save(fig,'band')

def array():
    fig,ax=canvas(3.51,night)
    cx=174
    cy=176
    heading(ax,19,326,'A',tr('沿圆周布盘','A ring of centres'),True,9.6)
    heading(ax,349,326,'B',tr('从目标相位倒推权重','Work back to a weight'),True,9.6)
    N=56
    radius=N/5
    th=2*PI*np.arange(N)/N
    weights=2+np.cos(th-radius*np.cos(th))
    for y in range(-83,87,42):
        arrow(ax,(12,cy+y),(38,cy+y),aqua,1.05,8)
    for r in [17,30]:
        circle(ax,cx,cy,r,'#529aa1',lw=1,ls=(0,(2.6,2)))
    circle(ax,cx,cy,108,'#2d526a',lw=.8)
    label(ax,cx,cy,r'$X$',11,mint)
    # Radial length of each tick depicts h, never rho.
    for n,(t,w) in enumerate(zip(th,weights)):
        u=np.array([np.cos(t),np.sin(t)])
        pt=np.array([cx,cy])+u*108
        color=colors.to_hex((np.array(colors.to_rgb(hot))*(3-w)+np.array(colors.to_rgb('#ffedaa'))*(w-1))/2)
        stroke(ax,[pt,pt+u*9*w],color,2.05)
        circle(ax,*pt,1.7,color,color,.6)
        if n in [3,18,31,43]:
            arrow(ax,pt-6*u,pt-u*71,'#93d8d1',.65,7)
    label(ax,cx,19,tr('短线的长度表示权重 h','Tick length shows the weight h'),9,mint)
    for n in [1,2,3]:
        y=79+(n-1)*85
        stroke(ax,[(363,y),(619,y)],'#345772',.7,ls=(0,(2,3)))
        label(ax,350,y,str(n),8.7,mint)
    t=np.linspace(-PI,PI,601)
    x=363+256*(t+PI)/(2*PI)
    ax.plot(x,79+(1+np.cos(t))*85,c=gold,lw=2.0)
    for q in range(5):
        x=363+64*q
        y=79+(1+np.cos((q-2)*PI/2))*85
        circle(ax,x,y,3.4,gold,night,1.4,zorder=5)
        label(ax,x,59,['$-\\pi$','$-\\pi/2$','$0$','$\\pi/2$','$\\pi$'][q],9.6,paper)
    label(ax,490,284,r'$h=2+\cos\delta$',13,gold)
    label(ax,490,21,r'$\delta=\theta_j-R\cos\theta_j$',11.5,mint)
    save(fig,'array')

def sample(eps,order,nt=3072):
    """Re-solve the deformed inner problem by outgoing radial harmonics."""
    n=np.arange(-order,order+1)[None,:]
    def points(num,offset=0):
        return (np.arange(num)[:,None]+offset)*2*PI/num
    def radius(r,z,t):
        return r+2*eps*(z*np.exp(2j*t)).real
    def inc(r,t):
        return jv(1,r)*np.exp(1j*t)+eps*jv(3,r)*np.exp(3j*t)
    def wave(r,t):
        return H(abs(n),r)/H(abs(n),a)*np.exp(1j*n*t)
    s=points(6*order+5)
    rr=radius(a,f,s)
    coef=np.linalg.lstsq(wave(rr,s),-inc(rr,s),rcond=None)[0]
    t=points(nt,.375)
    def residual(r):
        return float(abs(inc(r,t)+wave(r,t)@coef).max())
    return {'epsilon':eps,'truncation':order,'test_count':nt,
            'original':float(abs(E*jvp(1,b)*eps)),
            'adjusted':residual(radius(b,g,t)),'inner_check':residual(radius(a,f,t))}

def correction():
    fig,ax=canvas(3.52)
    heading(ax,16,323,'A',tr('位移怎样随角度变化','Radial displacement'),sz=9.8)
    heading(ax,338,323,'B',tr('重新解一次内壁散射','Solve again on the moved wall'),sz=9.35)
    t=np.linspace(0,2*PI,650)
    for cy,c,base,title,col in [(231,f,a,tr('内壁','Inner'),teal),(112,g,b,tr('外壁','Outer'),burn)]:
        label(ax,166,cy+53,title,9.6,col,bold=True)
        x=41+248*t/(2*PI)
        y=cy+17*2*np.real(c*np.exp(2j*t))
        stroke(ax,[(41,cy),(289,cy)],muted,.7)
        ax.fill_between(x,y,cy,color=col,alpha=.095)
        ax.plot(x,y,c=col,lw=1.5)
        for q in [-2,0,2]:
            label(ax,29,cy+17*q,f'{q}',8.5,muted,'right')
        for q in range(5):
            stroke(ax,[(41+62*q,cy-37),(41+62*q,cy+37)],line,.58,(0,(2,3)))
    for q in [0,1,2,3,4]:
        label(ax,41+62*q,54,['$0$','$\\pi/2$','$\\pi$','$3\\pi/2$','$2\\pi$'][q],9)
    label(ax,165,21,tr('纵轴为径向位移除以扰动强度','Displacement / perturbation size'),8.9,muted)
    rows=data()
    points=[i for i in rows if i['truncation']==18]
    x=np.array([416,506,596])
    y=lambda v: 77+64*np.log10(v*1e5)
    for exp in [-5,-4,-3]:
        y0=y(10.**exp)
        stroke(ax,[(387,y0),(624,y0)],line,.72)
        label(ax,378,y0,r'$10^{'+str(exp)+'}$',9.4,muted,'right')
    for i,v in enumerate(points):
        label(ax,x[i],54,f"{v['epsilon']:.3f}",8.5,muted)
    for typ,col,off,txt,style in [('original',blue,22,tr('原圆','Circles'),'-'),
         ('adjusted',burn,13,tr('一步修正','One step'),(0,(3,2)))]:
        ys=y(np.array([v[typ] for v in points]))
        ax.plot(x,ys,c=col,ls=style,lw=1.65,marker='o' if typ=='original' else 's',mfc=paper,mew=1.1,ms=4.6)
        label(ax,x[1]-5,ys[1]+off,txt,9.0,col)
    label(ax,510,279,tr('外壁残差的采样最大值','Sampled maximum outer residual'),8.9,muted)
    label(ax,508,21,tr('扰动强度','Perturbation size'),8.9,muted)
    save(fig,'correction')

def roundtrip():
    """Only the outgoing central correction travels back to the array."""
    fig,ax=canvas(3.22,night)
    heading(ax,23,293,'A',tr('同一束入射','One incident wave'),True)
    heading(ax,345,293,'B',tr('两种散射一起求','Solve both scatterings together'),True,9.65)
    for x in np.arange(32,191,16):
        stroke(ax,[(x,74),(x,234)],'#35667b',.8)
    for y in [96,154,212]:
        arrow(ax,(26,y),(195,y),aqua,1.3,9)
    y=np.linspace(61,245,11)
    for i,yy in enumerate(y):
        xx=240-23*np.cos((yy-154)*PI/178)
        rr=4.25+2.3*np.sin(i*1.67)
        circle(ax,xx,yy,rr,gold,gold,.75)
    t=np.linspace(0,2*PI,400)
    for r in [29,52]:
        rad=r*(1+.072*np.sin(3*t+.11))
        x=545+np.cos(t)*rad
        yy=154+np.sin(t)*rad
        if r==29:
            ax.fill(x,yy,facecolor='#185869',edgecolor=aqua,lw=1)
        else:
            ax.plot(x,yy,color=gold,ls=(0,(3.5,2.1)),lw=1)
    label(ax,545,154,r'$H$',13,paper)
    label(ax,621,154,r'$\partial O$',11,gold)
    arrow(ax,(248,183),(496,186),gold,1.65,10,connectionstyle='arc3,rad=-.24')
    arrow(ax,(518,132),(249,130),aqua,1.65,10,connectionstyle='arc3,rad=-.25')
    label(ax,366,244,tr('小盘传回中心','Array to centre'),9.6,gold)
    label(ax,366,188,r'$W_N[p+s_c]$',11.4,gold)
    label(ax,374,135,r'$s_c$',12.4,aqua)
    label(ax,383,70,tr('中心出射波返回小盘','Centre back to array'),9.6,mint)
    label(ax,104,35,r'$p=e^{iX_1}$',11.5,paper)
    label(ax,229,35,tr('微盘','Disks'),9.25,gold)
    label(ax,545,35,r'$p+W_N=\lambda v_*$',12,paper)
    save(fig,'roundtrip')

def design():
    """The same angular integral sampled with 4, 8 and 32 equally spaced directions."""
    fig,ax=canvas(2.97,night)
    bound=8.4
    q=np.linspace(-bound,bound,351)
    xx,yy=np.meshgrid(q,q)
    cmap=colors.LinearSegmentedColormap.from_list('ocean',
        ['#09182e','#173f64','#126978','#47ac9f','#ceecbc','#ffc777','#f47238'],N=512)
    for i,num in enumerate((4,8,32)):
        cx=113+214.5*i
        cy=158
        heading(ax,cx-98,274,'ABC'[i],tr(str(num)+' 个方向',str(num)+' directions'),True)
        t=2*PI*np.arange(num)/num
        y=sum(np.exp(1j*(p-xx*np.cos(p)-yy*np.sin(p))) for p in t)/num
        ax.imshow(abs(y),extent=(cx-99,cx+99,cy-99,cy+99),origin='lower',vmin=0,vmax=.8,
                  cmap=cmap,interpolation='bilinear')
        for r in (a,b):
            circle(ax,cx,cy,99*r/bound,paper,lw=.75,ls=(0,(2,2)))
    ax.imshow(np.linspace(0,.8,256)[None,:],extent=(218,492,24,36),origin='lower',vmin=0,vmax=.8,
              cmap=cmap,aspect='auto')
    label(ax,146,30,tr('振幅','Magnitude'),9.25,paper)
    label(ax,205,30,'0',8.8,paper)
    label(ax,511,30,'0.8',8.8,paper)
    ax.set_aspect('equal')
    save(fig,'design')

from functools import lru_cache
@lru_cache(None)
def data():
    return [sample(e,order) for order in (12,18,24) for e in (.005,.01,.02)]

def tests():
    def ck(x,name):
        if not x:
            raise ValueError(name)
    for rad in (a,b):
        ck(abs(jv(1,rad))<1.e-14 and abs(jvp(1,rad))>.25,'simple zeros')
    ck(abs(E+g-C*R(3)*f)<1e-12 and abs(g-C*R(1).conjugate()*f)<1e-12,'paired residual')
    ck(abs(R(1)-a*C/b)<1e-14,'mean Wronskian')
    for j in range(1,111):
        ck(abs(R(j))<abs(R(j-1)),'finite ratio comparison')
    ck(abs(np.exp(100*L)*(R(101)-np.conj(R(99)))-(a/b-b/a))<.2,'scaled difference')
    phi=2*PI*np.arange(4)/4
    ck(abs(np.mean((2+np.cos(phi))*np.exp(-1j*phi))-.5)<1e-12,'four arrows')
    t=2*PI*np.arange(512)/512
    for x,y in [(0.,0.),(1.,0.),(a,0.),(0.,b),(-3.,2.),(-7.,-2.)]:
        res=np.mean(np.exp(1j*(t-x*np.cos(t)-y*np.sin(t))))
        ck(abs(res+1j*jv(1,np.hypot(x,y))*np.exp(1j*np.arctan2(y,x)))<1e-13,'angular integral')
    for n in (56,2000):
        t=2*PI*np.arange(n)/n
        p=n/5*np.cos(t)
        w=2+np.cos(t-p)
        ck(np.all((1<=w)&(w<=3)),'weights')
        ck(abs(w*np.exp(1j*p)-2*np.exp(1j*p)-.5*np.exp(1j*t)-.5*np.exp(1j*(2*p-t))).max()<1e-12,'phase identity')
    for order in (12,18,24):
        rows=[item for item in data() if item['truncation']==order]
        ck(max(v['inner_check'] for v in rows)<1e-9,'inner trace')
        for ls,rs in zip(rows,rows[1:]):
            ck(3.97<rs['adjusted']/ls['adjusted']<4.08,'quadratic improvement')
    for e in (.005,.01,.02):
        errs=[item['adjusted'] for item in data() if item['epsilon']==e]
        ck(np.ptp(errs)<1e-11,'modal truncation')
    for n in (64,96,128):
        ii=np.arange(n)
        diff=(ii[:,None]-ii[None,:])%n
        first=np.r_[0.+0.j,H(0,2*(n/5)*np.sin(PI*ii[1:]/n))]
        ck(abs(np.linalg.norm(first[diff],2)-interactions(n)[1])<1e-10,'circulant SVD')
    print('Reader examples verified. These finite checks do not certify an exact scattering pair.')

def manifest(functions):
    tests()
    radii=[np.exp(-PI*2000/(2*5*20*w)) for w in (1.,2.,3.)]
    def pair(z):
        return [z.real,z.imag]
    def digest(path):
        return sha256(path.read_bytes()).hexdigest()
    papers=OUT.parent
    figures={k:{ln:{ext:digest(OUT/f'{k}.{ln}.{ext}') for ext in ('png','pdf')}
                for ln in ('zh','en')} for k in functions}
    source={'protocol':'PI525-reader-1.1','script_sha256':digest(Path(__file__)),
            'papers':{lang:digest(papers/f'paper.{lang}.pdf') for lang in ('zh','en')},
            'width_in':6.55,'dpi':300,
            'versions':{'python':sys.version.split()[0],'numpy':np.__version__,
                        'scipy':scipy.__version__,'matplotlib':mpl.__version__,
                        'zh_font':ZH,'en_font':EN},
            'a':a,'b':b,'L':L,'C_absolute':C,'E':pair(E),'f':pair(f),'g':pair(g),
            'R1':pair(R(1)),'R3':pair(R(3)),'flux_coefficient':2*PI*b*jvp(1,b)**2,
            'examples':{'radii':radii,'disk_gains':[abs(jv(0,x)/H(0,x)) for x in radii],
                        'correction':data(),
                        'ring_abs_and_norm':{str(2**n):interactions(2**n) for n in range(6,17)}},
            'plates':figures}
    (OUT/'plate-data.json').write_bytes((json.dumps(source,ensure_ascii=False,indent=2)+'\n').encode())

def balance():
    """Flux patterns are hypothetical tests at the reference derivative."""
    fig,ax=canvas(2.71)
    for k,cx in enumerate((165,492)):
        cy=137
        heading(ax,cx-148,246,'AB'[k],
                [tr('不同位置可以抵消','Local flows can cancel'),
                 tr('若只剩同向偏差','If only one sign remains')][k],sz=9.3)
        circle(ax,cx,cy,60,line,soft,.78)
        circle(ax,cx,cy,60,ink,lw=1.2)
        circle(ax,cx,cy,29,ink,ink,.9)
        label(ax,cx,cy,r'$H$',13,paper)
        for t in np.arange(20)*PI/10:
            val=np.cos(t) if not k else 1.
            if abs(val)<.02: continue
            u=np.array([np.cos(t),np.sin(t)])
            origin=np.array([cx,cy])+u*60
            c=teal if val<0 else burn
            arrow(ax,origin,origin+val*23*u,c,1.15,6.2)
        if k==0:
            label(ax,cx-102,cy,tr('流入','In'),9.35,teal)
        label(ax,cx+108,cy,tr('流出','Out'),9.35,burn)
        label(ax,cx,23,[tr('净流量可以为零','Zero net flow is possible'),
                        tr('非零净流量违反守恒','A net flow violates conservation')][k],9.2,teal if not k else burn)
    stroke(ax,[(328,17),(328,250)],line,.75)
    save(fig,'balance')

def gain():
    fig,ax=canvas(2.32)
    heading(ax,22,206,'A',tr('每一大格相差一百倍','A logarithmic radius scale'),sz=9.7)
    label(ax,631,206,r'$N=2000\qquad R=400\qquad M=5$',10,muted,'right')
    x0,x1=115,606
    for i in range(0,11,2):
        x=x0+(x1-x0)*i/10
        stroke(ax,[(x,55),(x,177)],line,.7)
        label(ax,x,35,r'$10^{'+str(i-14)+'}$',10.0,muted)
    for i,(c,m) in enumerate([(teal,'o'),(blue,'s'),(burn,'D')]):
        v=i+1
        y=155-i*43
        x=x0+(x1-x0)*(14-10*PI/v/np.log(10))/10
        stroke(ax,[(x0,y),(x1,y)],line,.64,(0,(2,2)))
        stroke(ax,[(x0,y),(x,y)],c,1.7)
        ax.plot(x,y,marker=m,mec=paper,mew=1.1,ms=7.4,color=c,zorder=4)
        label(ax,x0-32,y,'$h='+str(v)+'$',11,c,'right')
        text=[r'$2.27\,\times10^{-14}$',r'$1.51\,\times10^{-7}$',r'$2.83\,\times10^{-5}$'][i]
        label(ax,x+15 if not i else x-15,y+12,text,10,c,'left' if not i else 'right')
    save(fig,'gain')

def ratios():
    """Show how small singular factors become manageable in the correct norm."""
    fig,ax=canvas(2.72)
    q=np.arange(1,101)
    gap=abs(R(q+1)-np.conj(R(q-1)))
    for i,(left,txt) in enumerate([(57,tr('原始分母中的差','Unscaled gap')),
                              (389,tr('乘回指数权','With the weight restored'))]):
        heading(ax,left-38,249,'AB'[i],txt,sz=9.45)
        xx=left+(q-1)*233/99
        right=left+233
        y0=55
        z=((np.log10(gap)+27)*4.82 if not i else (1+np.log10(gap*np.exp(q*L)))*58)
        for v in ([-24,-16,-8,0] if not i else [-1,0,1]):
            at=y0+((27+v)*4.82 if not i else (v+1)*58)
            stroke(ax,[(left,at),(right,at)],line,.65)
            label(ax,left-9,at,r'$10^{'+str(v)+'}$' if not i else {0:'1',-1:'0.1',1:'10'}[v],8.7,muted,'right')
        if i:
            asym=y0+58*(1+np.log10(b/a-a/b))
            stroke(ax,[(left,asym),(right,asym)],burn,.9,(0,(3,2)))
            label(ax,right,asym-15,r'$b/a-a/b$',9.65,burn,'right')
        stroke(ax,[(left,196),(left,55),(right,55)],muted,.8)
        ax.plot(xx,y0+z,color=teal,lw=1.7)
        for j in (1,25,50,75,100):
            circle(ax,xx[j-1],y0+z[j-1],2.8,teal,paper,.95,zorder=3)
            label(ax,xx[j-1],39,str(j),8.2,muted)
        label(ax,left+114,214,[r'$|R_{n+1}-\overline{R_{n-1}}|$',
             r'$e^{nL}|R_{n+1}-\overline{R_{n-1}}|$'][i],10.2)
        label(ax,left+114,15,tr('角频率 n','Angular index n'),8.5,muted)
    save(fig,'ratios')

def interactions(n):
    d=2*(n/5)*np.sin(PI*np.arange(1,n)/n)
    row=np.r_[0.+0.j,H(0,d)]
    return float(np.abs(row).sum()),float(np.max(np.abs(np.fft.fft(row))))

def ring():
    """Absolute sum versus a circulant spectral norm. Same normalisation."""
    fig,ax=canvas(2.71)
    pts=np.arange(6,17)
    dataN=[interactions(2**int(k)) for k in pts]
    left,right=65,611
    x=np.linspace(left,right,len(pts))
    heading(ax,18,246,'A',tr('盘与盘之间，丢掉相位的代价','How much does ignoring phase cost?'),sz=9.7)
    label(ax,622,246,tr('两者均除以根号 N','Both divided by the square root of N'),8.5,muted,'right')
    for v in [0,.5,1.,1.5,2.]:
        y=55+73*v
        stroke(ax,[(left,y),(right,y)],line,.64)
        label(ax,left-9,y,f'{v:g}',8.3,muted,'right')
    stroke(ax,[(left,213),(left,55),(right,55)],muted,.8)
    for j in range(2):
        col=[burn,teal][j]
        curve=np.array([item[j] for item in dataN])/np.sqrt(2.**pts)
        ax.plot(x,55+73*curve,color=col,lw=1.7,ls='-' if j else (0,(4,3)),
                marker='o' if j else 's',mec=col,mew=1.1,ms=4.6,mfc=paper)
        text=[tr('各项取模后求和','Sum of magnitudes'),tr('保留相位的算子范数','Operator norm with phases')][j]
        label(ax,x[7],55+73*curve[7]+(-17 if not j else 17),text,9.2,col)
    for j in range(0,len(pts),2):
        label(ax,x[j],36,f'{2**int(pts[j]):,}',8.5,muted)
    label(ax,(left+right)/2,13,tr('盘数 N，每一格增为四倍','Disk count N, increasing fourfold per label'),8.6,muted)
    save(fig,'ring')

if __name__ == '__main__':
    functions = {fn.__name__: fn for fn in (samefield,quadrature,miss,arrows,split,band,array,correction,roundtrip,design,balance,gain,ratios,ring)}
    OUT.mkdir(parents=True,exist_ok=True)
    todo = sys.argv[1:] or list(functions)
    if '--check' in todo:
        tests()
    else:
        for Z in (True,False):
            for item in todo:
                functions[item]()
        if set(todo)==set(functions):
            manifest(functions)
