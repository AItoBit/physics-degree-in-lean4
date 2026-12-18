"""Plot chapter examples without using the plots as proof inputs."""
from pathlib import Path
from math import cos, pi, sin, sqrt, exp, log, atan, tan, asin, acos, erf
import csv
import sys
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
            for j in range(501):
                x = a+(b-a)*j/500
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


def rectangle(f,a,b,n,right=False):
    d = (b-a)/n
    return d*sum(f(a+(i+int(right))*d) for i in range(n))


def results():
    r = (3-sqrt(5))/2
    yield 28,lambda x:x*x-3*x+1,-1,1,8/3,8/3+2*(r**3/3-1.5*r*r+r+1/6)
    yield 29,lambda x:x*x,0,1,1/3,1/3
    yield 30,lambda x:(x+1)/(x*x-1),2,4,log(3),log(3)
    yield 31,lambda x:x**3,-1,1,0,.5
    yield 32,tan,0,pi/4,log(2)/2,log(2)/2
    yield 33,lambda x:exp(2*x),-1,1,(exp(2)-exp(-2))/2,(exp(2)-exp(-2))/2
    yield 164,lambda x:x*x,0,4,64/3,64/3
    yield 165,lambda x:x**3+6*x*x+x-5,-4,2,48,None
    yield 166,lambda x:x**1.5,0,6,6**2.5/2.5,6**2.5/2.5
    yield 167,lambda x:sqrt(x)+x*x,1,9,260,260
    yield 168,lambda x:cos(x)-sin(x),0,pi,-2,2*sqrt(2)
    yield 169,lambda x:4/x**2,1,4,3,3
    yield 288,lambda x:3*(1-x)**2,0,2,2,2
    yield 289,lambda x:x*(1-x*x)**3,-1,2,-81/8,83/8
    yield 290,lambda x:sin(x)*(1-cos(x))**2,0,pi,8/3,8/3
    yield 291,lambda x:x/(x*x+1)**2,-1,1,0,.5
    yield 443,lambda x:3*x*x-2*x+1,-1,1,4,4
    e = exp(1)
    v = e*log(e*e+1)-2*e+2*atan(e)
    yield 444,lambda x:log(x*x+1),0,e,v,v
    yield 445,lambda x:x*x*sin(x),0,pi,pi*pi-4,pi*pi-4
    v = 14/3+log(4)
    yield 446,lambda x:sqrt(x)+1/x,1,4,v,v


rows = [["Exercise","Rectangles","Left","Right","Signed integral","Area","Left absolute heights","Trapezoid"]]
for i,f,a,b,s,v in results():
    n = 100 if i in (28,29,31,33) else 10 if 164 <= i <= 169 else 50 if i < 400 else 4
    if v is None:
        v = (rectangle(lambda x:abs(f(x)),a,b,200000)+rectangle(lambda x:abs(f(x)),a,b,200000,True))/2
    values = [rectangle(f,a,b,n),rectangle(f,a,b,n,True),s,v,rectangle(lambda x:abs(f(x)),a,b,n)]
    values.append((values[0]+values[1])/2)
    assert abs(values[1]-values[0]-(b-a)/n*(f(b)-f(a))) < 1e-10
    assert abs(rectangle(f,a,b,100000)+rectangle(f,a,b,100000,True)-2*s) < 1e-6
    rows.append([str(i),str(n)]+[f"{(0 if abs(x)<1e-10 else x):.8f}" for x in values])
table = Path("../docs/coverage/IntegrationEstimates.csv")
accuracy = [["Exercise","Quantity","N","Left","Right","Reference","Left error","Right error"]]
for i,f,a,b,target in [
    (46,lambda x:sqrt(max(0,1-x*x)),-1,1,pi/2),
    (47,lambda x:1/sqrt(1+x*x),-1,1,2*log(1+sqrt(2))),
    (48,lambda x:sin(x)**2,0,2*pi,pi),
    (49,lambda x:cos(pi*x),0,1,0),
    (50,lambda x:3*x+2,3,5,28),
    (51,lambda x:x**4-5*x*x+4,-2,2,32/15),
    (52,log,1,2,2*log(2)-1),
    (116,log,1,4,log(256)/3-1),
    (117,lambda x:exp(x/2),0,1,2*(exp(.5)-1)),
    (118,tan,0,pi/4,2*log(2)/pi),
    (119,lambda x:(x+1)/sqrt(4-x*x),-1,1,pi/6),
    (120,lambda x:x*x-4,0,2,-8/3),
    (121,lambda x:x*exp(x*x),0,2,(exp(4)-1)/4),
    (122,lambda x:.5**x,0,4,15/(64*log(2))),
    (123,lambda x:x*sin(x*x),-pi,0,(cos(pi*pi)-1)/(2*pi)),
]:
    scale = b-a if i >= 116 else 1
    for n in ([10,30,50] if i<=48 else [100] if 116<=i<=119 else [1,10,100]):
        left,right = [rectangle(f,a,b,n,r)/scale for r in [False,True]]
        assert abs(right-left-(b-a)/scale/n*(f(b)-f(a))) < 1e-10
        accuracy.append([str(i),"Average" if i>=116 else "Integral",str(n)]+
                        [f"{(0 if abs(x)<1e-10 else x):.8f}" for x in [left,right,target,abs(left-target),abs(right-target)]])
for i,f,a,b,v in [
    (366,exp,0,1,exp(1)-1),
    (367,lambda x:exp(-x),0,1,1-exp(-1)),
    (368,log,1,2,2*log(2)-1),
    (369,lambda x:(x+1)/(x*x+2*x+6),0,1,log(1.5)/2),
    (370,lambda x:2**x,-1,0,.5/log(2)),
    (371,lambda x:-2**(-x),0,1,-.5/log(2)),
    (389,lambda x:exp(-x*x/2)/sqrt(2*pi),-1,1,erf(1/sqrt(2))),
    (390,lambda x:exp(-(x-1)**2/8)/(2*sqrt(2*pi)),-3,5,erf(sqrt(2)))
]:
    for n in ([10,100] if i == 389 else [50,100] if i == 390 else [50]):
        left,right = [rectangle(f,a,b,n,r) for r in [False,True]]
        if i < 389:
            assert (right > v) == (i != 367)
        assert abs(right-left-(b-a)/n*(f(b)-f(a))) < 1e-10
        accuracy.append([str(i),"Integral",str(n)]+
                        [f"{(0 if abs(x)<1e-10 else x):.8f}" for x in [left,right,v,abs(left-v),abs(right-v)]])
detail = table.with_name("IntegrationAccuracy.csv")
if "verify" in sys.argv:
    if list(csv.reader(detail.open(encoding="utf8"))) != accuracy:
        raise ValueError("Stale accuracy comparison")
    print(f"Checked {len(accuracy)-1} convergence rows")
    if list(csv.reader(table.open(encoding="utf8"))) != rows:
        raise ValueError("Stale integration estimates")
    print("Checked twenty integration estimates")
    sys.exit(0)
with detail.open("w",encoding="utf8",newline="") as out:
    csv.writer(out,lineterminator="\n").writerows(accuracy)
with table.open("w",encoding="utf8",newline="") as out:
    csv.writer(out,lineterminator="\n").writerows(rows)


def pair(title,a,b,c,d,f,F):
    return title,(a,b,c,d),[(a,b,f),(a,b,F,"second")],[]


sheet("IntegrationSubstitution", [
    pair("298    C = −1",-3,2,-5.5,5.5,lambda x:(2*x+1)*exp(x*x+x-6),lambda x:exp(x*x+x-6)),
    pair("299    Detail away from zero",.08,2,-5,4,lambda x:cos(log(2*x))/x,lambda x:sin(log(2*x))),
    pair("300    C = −log 3",-1,2,0,3.5,lambda x:(3*x*x+2*x+1)/(x**3+x*x+x+4),lambda x:log(x**3+x*x+x+4)),
    pair("301    C = −2",-pi/3,pi/3,-7,7,lambda x:sin(x)/cos(x)**3,lambda x:1/(2*cos(x)**2)),
    pair("302    C = exp(−2)/2",-5,1,-600,600,lambda x:(x+2)*exp(-x*x-4*x+3),lambda x:-exp(-x*x-4*x+3)/2),
    pair("303    C = −1/3",0,1,0,5.5,lambda x:3*x*x*sqrt(2*x**3+1),lambda x:(2*x**3+1)**1.5/3)
])
sheet("IntegrationModels", [
    ("318    2 sin(3t) + sin(2t)",(0,2*pi,-3,3),[(0,2*pi,lambda x:2*sin(3*x)+sin(2*x))],[]),
    ("319    2 cos(3t) − cos(2t)",(0,2*pi,-3,3),[(0,2*pi,lambda x:2*cos(3*x)-cos(2*x))],[])
])

sheet("IntegrationRectangles",[
    (str(i)+"    Endpoint estimates",(a,b,c,d),[(a,b,f,"area")],[])
    for (i,f,a,b,s,v),(c,d) in zip(results(),[(-1,5),(0,1),(0,1),(-1,1),(0,1),(0,8)])
])

sheet("IntegrationInverse", [
    pair("417    C = 0",2,6,0,1.5,lambda x:1/(x*sqrt(x*x-4)) if x>2 else float("inf"),lambda x:acos(2/x)/2),
    pair("418    C = 0",0,6,0,2,lambda x:1/((2*x+2)*sqrt(x)) if x>0 else float("inf"),lambda x:atan(sqrt(x))),
    pair("419    C = −arctan(6 sin 6)",-6,6,-5,5,lambda x:(sin(x)+x*cos(x))/(1+x*x*sin(x)**2),lambda x:atan(x*sin(x))),
    pair("420    C = π/2",0,2,-2,4,lambda x:2*exp(-2*x)/sqrt(1-exp(-4*x)) if x>0 else float("inf"),lambda x:-asin(exp(-2*x))),
    pair("421    C = π/2",0,2,-2,4,lambda x:1/(x+x*log(x)**2) if x>0 else float("inf"),lambda x:atan(log(x)) if x>0 else -pi/2),
    pair("422    C = −π²/8",-1,1,-4,4,lambda x:asin(x)/sqrt(1-x*x) if abs(x)<1 else float("inf"),lambda x:asin(x)**2/2)
])
