"""Reproduce the numerical answers independently of the Lean proof audit."""
import csv
import sys
from pathlib import Path
from math import (atan, asin, cos, cosh, exp, hypot, log, pi, sin, sinh,
                  sqrt, tan, tanh, fsum)

directory = Path("../docs/coverage")
verify = "verify" in sys.argv


def table(name, rows):
    path = directory / (name+".csv")
    if verify:
        with path.open(encoding="utf8") as f:
            if list(csv.reader(f)) != rows:
                raise ValueError(f"Stale {name}")
        print(f"Checked {len(rows)-1} {name} rows")
    else:
        with path.open("w",encoding="utf8",newline="") as f:
            csv.writer(f,lineterminator="\n").writerows(rows)


def root(f,a,b):
    if f(a)*f(b) >= 0:
        raise ValueError("Missing sign change")
    for _ in range(65):
        m = (a+b)/2
        if f(m)==0:
            return m
        if f(m)*f(a)<0:
            b=m
        else:
            a=m
    assert abs(f(m))<1e-10
    return m


def simpson(f,a,b,n):
    h = (b-a)/n
    return (h/3)*(f(a)+f(b)+fsum((4 if i%2 else 2)*f(a+i*h) for i in range(1,n)))


answers = [["Source","Quantity","Value"]]


def answer(item,description,value):
    answers.append([str(item),description,f"{value:.10g}"])


def integrate(item,description,f,*pts):
    v,w = [sum(simpson(f,a,b,n) for a,b in zip(pts,pts[1:])) for n in (2048,8192)]
    if abs(v-w)>1e-6*max(1,abs(w)):
        raise ValueError((item,v,w))
    answer(item,description,w)


gap = lambda x: log(x)+2-x
a,b = root(gap,.01,1),root(gap,1,6)
for i in [38,445]:
    answer(i,"Left intersection x",a)
    answer(i,"Right intersection x",b)
    integrate(i,"Area",gap,a,b)
integrate(445,"Volume about x",lambda x:pi*((log(x)+2)**2-x*x),a,b)
integrate(445,"Volume about y",lambda x:2*pi*x*gap(x),a,b)
r = sqrt((sqrt(5)-1)/2)
answer(39,"Positive intersection x (other is its negative)",r)
integrate(39,"Area",lambda x:sqrt(1-x*x)-x*x,-r,r)
a,b = (-23-sqrt(421))/18,(-23+sqrt(421))/18
integrate(40,"Area",lambda x:(x+24)/3-(3*x*x+8*x+9),a,b)
answer(41,"Intersection x",sqrt(1.5))
answer(41,"Positive intersection y (other is its negative)",sqrt(2.5))
answer(42,"Area",3*81/2-2*9**2.5/5)
f = lambda x:sin(x)**3+2-tan(x)
r = root(f,0,1.5)
answer(43,"Intersection x",r)
integrate(43,"Area",lambda x:abs(f(x)),-1.5,r,1.5)
answer(44,"Upper central area",pi/4)
answer(45,"Area",pi/4-1/3)
integrate(46,"Area",lambda y:3-3*y-2*y*y,(-3-sqrt(33))/4,(-3+sqrt(33))/4)
r = root(lambda x:cos(x)-exp(x),-pi,-.1)
answer(47,"Interior intersection x",r)
integrate(47,"Area",lambda x:abs(cos(x)-exp(x)),-pi,r,0)
f = lambda t:1-cos(pi*t/2)-atan(t/4)/2
a,b = root(f,.001,1),root(f,2,4)
answer(51,"First equal speed after one hour",b)
integrate(51,"Integrated absolute speed difference",lambda x:abs(f(x)),0,a,b)
f = lambda x: .5-.5*cos(2*pi*x)-sqrt(x)
a,b = root(f,.01,.5),root(f,.5,1)
integrate(52,"Integrated absolute speed difference",lambda t:2*t*abs(f(t*t)),0,sqrt(a),sqrt(b),1)
r = root(lambda x:cos(x)-exp(-x),.01,pi/2)
answer(94,"Positive intersection x",r)
integrate(94,"Washer volume",lambda x:pi*(cos(x)**2-exp(-2*x)),0,r)
for i,f,a,b in [
    (175,exp,0,1),(180,cos,0,pi),(184,lambda x:2*x,0,1),(185,lambda x:2*x,0,1),(186,lambda x:2*x*sqrt(1+x*x),1,3),
    (187,lambda x:1/cos(x)**2,0,.75),(188,lambda x:-sin(2*x),-pi/2,pi/2),(189,lambda x:4**x*log(4),0,2),
    (190,lambda x:1/x,1/exp(1),exp(1)),(210,lambda x:-12*exp(-x/2),0,2*log(24)),(211,lambda x:pi*cos(pi*x/5),0,10),
    (213,lambda x:2*x,0,1),(213,lambda x:6*x**5,0,1),(213,lambda x:10*x**9,0,1),
    (216,lambda x:1/x**2,1,2),(336,lambda x:1/x,1,2),(341,lambda x:1/x**2,1,4),
    (453,lambda x:2*x,0,2)]:
    integrate(i,("Arc length n="+str(int(f(1))) if i==213 else "Arc length"),lambda x:hypot(1,f(x)),a,b)
for i,r,d,a,b in [
    (192,lambda x:x**3,lambda x:3*x*x,0,1),
    (194,lambda x:1/x**2,lambda x:-2/x**3,1,3),
    (198,lambda x:abs(tan(x)),lambda x:1/cos(x)**2,0,pi/4),
    (202,lambda x:x,lambda x:-1/x**2,.5,1),
    (204,lambda x:x,lambda x:12*x**3,0,1),
    (205,lambda x:x,lambda x:-.5*x**-1.5,1,3),
    (206,lambda x:x,sin,0,pi/2),
    (209,lambda x:1/x,lambda x:-1/x**2,.5,1),
    (339,log,lambda x:1/x,1,2),
    (455,lambda x:1/x,lambda x:-1/x**2,1,4)]:
    integrate(i,"Curved surface area",lambda x:(4 if i==198 else 2)*pi*r(x)*hypot(1,d(x)),a,b)
integrate(449,"Mass if x is Cartesian",lambda t:32*exp(-4*sin(t))*cos(t)**2,-pi/2,pi/2)
answer(449,"Mass if x is radial",2*pi*(1-5*exp(-4)))

answer(52,"Tortoise lead in kilometers",1/6)
r = root(lambda y:sin(pi*y)-y,.25,1)
answer(149,"Positive intersection y",r)
integrate(149,"Washer volume",lambda y:pi*(sin(pi*y)**2-y*y),0,r)
for tag,y,k,t,target in [
    ("Example 42",200,.02,300,100000),("Checkpoint 42",500,.05,240,100000000),
    ("Example 46",100,-log(2)/5730,50,10),("Checkpoint 46",100,-log(2)/5730,500,20)]:
    answer(tag,"Quantity after stated time",y*exp(k*t))
    answer(tag,"Time to target",log(target/y)/k)
for tag,n in [("Example 43",40),("Checkpoint 43",30)]:
    for k in (.05,.06):
        answer(tag,f"Present value at {k:.0%}",1e6*exp(-n*k))
for tag,d in [("Example 44",6),("Checkpoint 44",9)]:
    answer(tag,"Months to 10000 fish",d*log(20)/log(2))
for tag,ambient,two in [("Example 45",70,180),("Checkpoint 45",75,185)]:
    for threshold in (175,155):
        m=2*log((threshold-ambient)/(200-ambient))/log((two-ambient)/(200-ambient))
        answer(tag,f"Minutes to {threshold} F",m)
        answer(tag,f"Rounded to half minute for {threshold} F",round(2*m)/2)
answer("Example 51","Cable length",20*sinh(1.5))
answer("Checkpoint 51","Cable length",30*sinh(4/3))
for i,label,value in [
    (350,"Minutes saved",50*log((75/45)/(95/65))),
    (352,"Hours",3*log(10)/log(2)),(353,"Hours",20),
    (354,"Years",5730*log(5)/log(2)),(355,"Years",-5730*log(.9)/log(2)),
    (356,"Years",20*log(8/5)/log(2)),(357,"Years",log(8/6)/.004),
    (358,"Years continuous decline",log(250)/.02),(359,"Days",3*log(.2)/log(.4)),
    (360,"Initial value",1000/27),(361,"Time",12),(362,"Effective annual yield",exp(.0725)-1),
    (363,"Continuous rate",log(1.09)),(364,"Full withdrawals",20),
    (365,"Initial deposit",50000*exp(-2)),(366,"Fahrenheit",70+85**2/95),
    (367,"Hours",2*log(11/43)/log(32/43)),(368,"Model age in years",5730*log(1e8)/log(2)),
    (369,"Years",24000*log(1000)/log(2)),(373,"Predicted year",1950+log(10000/2686)/.01604),
    (421,"Meters using g = 9.8",log(cosh(12*sqrt(9.8)))),
    (425,"Slope",-sinh(.5)),(426,"Length",8*sinh(.5)),
    (456,"Newtons",9800*388*180**3/(205*6)),(457,"Elapsed minutes",log(53/33)/.00824),
    (458,"Model in 2014",40.71+1.224**94)]:
    answer(i,label,value)
r = root(lambda y:9-y*y-exp(-2*y),2,3)
answer(102,"Intersection y",r)
integrate(102,"Washer volume",lambda y:pi*abs(9-y*y-exp(-2*y)),0,r,3)
table("ChapterSixEstimates",answers)
if verify:
    sys.exit(0)

from html import escape


INK, LINE, ACCENT = "#162e44", "#086e77", "#b54323"


def sheet(name, panels):
    svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 920 {310*((len(panels)+1)//2)}" font-family="DejaVu Sans, sans-serif">',
           '<rect width="100%" height="100%" fill="white"/>']
    for i, (title, bounds, segments, points) in enumerate(panels):
        lo, hi, bottom, top = bounds
        x0, y0 = 460*(i % 2), 310*(i//2)
        def X(x):
            return round(x0+52+379*(x-lo)/(hi-lo), 2)
        def Y(y):
            return round(y0+267-211*(y-bottom)/(top-bottom), 2)
        def label(x, y, text, size, anchor):
            svg.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" fill="{INK}">{escape(str(text))}</text>')
        def line(x1, y1, x2, y2, axis):
            color = "#708699" if axis else "#e1ebee"
            svg.append(f'<path d="M{x1} {y1} L{x2} {y2}" stroke="{color}"/>')
        label(x0+52, y0+32, title, 16, "start")
        for low, high, horiz in [(lo, hi, True), (bottom, top, False)]:
            step = next(s for s in [.1, .2, .5, 1, 2, 4, 5, 10, 20, 50, 100, 200, 400, 500, 1000, 2000, 5000, 10000] if (high-low)/s <= 9)
            for n in range(-100, 101):
                v = n*step
                if low <= v <= high:
                    if horiz:
                        line(X(v), Y(bottom), X(v), Y(top), not n)
                        label(X(v), Y(bottom)+19, f"{v:g}", 12, "middle")
                    else:
                        line(X(lo), Y(v), X(hi), Y(v), not n)
                        label(X(lo)-8, Y(v)+4, f"{v:g}", 12, "end")
        for a,b,f,*options in segments:
            mode = options[0] if options else ""
            xy = []
            for j in range(151):
                x = a+(b-a)*j/150
                y = f(x)
                if bottom <= y <= top:
                    xy.append(f"{X(x)},{Y(y)}")
            if mode == "area":
                svg.append(f'<polygon points="{X(a)},{Y(0)} {" ".join(xy)} {X(b)},{Y(0)}" fill="#b3e4db" opacity="0.6"/>')
            color = ACCENT if mode == "second" else LINE
            svg.append(f'<polyline points="{" ".join(xy)}" fill="none" stroke="{color}" stroke-width="2.6"/>')
        for x,y,solid in points:
            fill = ACCENT if solid else "white"
            svg.append(f'<circle cx="{X(x)}" cy="{Y(y)}" r="4" fill="{fill}" stroke="{ACCENT}" stroke-width="2"/>')
    svg.append("</svg>")
    Path(f"../docs/coverage/{name}.svg").write_text("\n".join(svg)+"\n", encoding="utf8")



def pair(title,a,b,c,d,f,g):
    return title,(a,b,c,d),[(a,b,f),(a,b,g,"second")],[]


panels=[]
for start,place,p,k,values in [
    (370,"World (millions)",2686,.01604,[2556,3039,3706,4453,5279,6083,6849]),
    (374,"San Francisco (thousands)",35.26,.06407,[21,56.8,149.5,234])]:
    b=10*(len(values)-1)
    for n in range(3):
        model=lambda t,n=n,p=p,k=k:p*k**n*exp(k*t)
        points=[] if n else [(10*i,y,1) for i,y in enumerate(values)]
        title=f"{start+n}    {place}    "+["P","P′","P″"][n]
        panels.append((title,(0,b,0,1.08*model(b)),[(0,b,model)],points))
sheet("ChapterSixGrowth",panels)
sheet("ChapterSixRegions",[
    pair("150    y vs x",0,4,0,17,lambda x:x*x,lambda x:4*x),
    pair("151    y vs x",.25,1.25,-1.2,1.2,lambda x:sin(pi*x),lambda x:cos(pi*x)),
    pair("152 & 153    y vs x",2,4,-1,9,lambda x:x*x-2*x,lambda x:0),
    pair("154 & 155    y vs x",1,2,0,23,lambda x:3*x**3-2,lambda x:x),
    pair("156    x vs y",0,1/sqrt(2),0,1.1,lambda y:sqrt(2)*y,lambda y:sin(pi*y*y)),
    ("157    x vs y",(-.5,1.5,0,2.2),[(-.5,1.5,lambda y:y*y),(-.5,1.5,lambda y:(y-1)**2,"second"),(-.5,1.5,lambda y:2)],[])])

sheet("ChapterSixLog",[
    pair("300    ln(x)/x",.5,5,-2,7,lambda x:log(x)/x,lambda x:(1-log(x))/x**2),
    pair("301    x ln(x)",.1,3,-2,4,lambda x:x*log(x),lambda x:1+log(x)),
    pair("302    log base 10",.1,5,-2,5,lambda x:log(x,10),lambda x:1/x/log(10)),
    pair("303    ln(sin x)",.2,pi-.2,-5,5,lambda x:log(sin(x)),lambda x:1/tan(x)),
    pair("304    ln(ln x)",1.15,5,-3,7,lambda x:log(log(x)),lambda x:1/x/log(x)),
    pair("305    7 ln(4x)",.3,4,0,24,lambda x:7*log(4*x),lambda x:7/x),
    pair("306    ln((4x)⁷)",.3,4,0,24,lambda x:log((4*x)**7),lambda x:7/x),
    pair("307    ln(tan x)",.1,pi/2-.1,-3,11,lambda x:log(tan(x)),lambda x:2/sin(2*x)),
    pair("308    ln(tan(3x))",.06,pi/6-.06,-3,18,lambda x:log(tan(3*x)),lambda x:6/sin(6*x)),
    pair("309    ln(cos² x)",-1.3,1.3,-8,8,lambda x:log(cos(x)**2),lambda x:-2*tan(x))])
sheet("ChapterSixHyperbolic",[
    pair("385    cosh(3x + 1)",-1,.5,-20,20,lambda x:cosh(3*x+1),lambda x:3*sinh(3*x+1)),
    pair("386    sinh(x²)",-1,1,-4,4,lambda x:sinh(x*x),lambda x:2*x*cosh(x*x)),
    pair("387    sech x",-4,4,-.6,1.1,lambda x:1/cosh(x),lambda x:-tanh(x)/cosh(x)),
    pair("388    sinh(ln x)",.3,4,-2,7,lambda x:sinh(log(x)),lambda x:cosh(log(x))/x),
    pair("389    cosh² x + sinh² x",-1,1,-8,8,lambda x:cosh(2*x),lambda x:2*sinh(2*x)),
    pair("390    cosh² x − sinh² x",-1,1,-.5,1.5,lambda x:1,lambda x:0),
    pair("391    tanh(√(x² + 1))",-3,3,-.4,1.1,lambda x:tanh(hypot(x,1)),lambda x:x/hypot(x,1)/cosh(hypot(x,1))**2),
    pair("392    (1 + tanh x)/(1 − tanh x)",-1,1,0,15,lambda x:exp(2*x),lambda x:2*exp(2*x)),
    pair("393    sinh⁶ x",-.9,.9,-10,10,lambda x:sinh(x)**6,lambda x:6*sinh(x)**5*cosh(x)),
    pair("394    ln(sech x + tanh x)",-.75,3,-3,9,lambda x:log(1/cosh(x)+tanh(x)),lambda x:(1-sinh(x))/cosh(x)/(1+sinh(x)))])
