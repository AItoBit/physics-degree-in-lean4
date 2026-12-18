"""Plot chapter examples without using the plots as proof inputs."""
from pathlib import Path
from math import cos, pi, sin, sqrt, exp
import csv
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
            step = next(s for s in [.1, .2, .5, 1, 2, 4, 5, 10, 20, 50] if (high-low)/s <= 9)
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
            if mode == "cobweb":
                xy.append(f"{X(f[0])},{Y(0)}")
                for u,v in zip(f,f[1:]):
                    xy.extend([f"{X(u)},{Y(v)}", f"{X(v)},{Y(v)}"])
                svg.append(f'<polyline points="{" ".join(xy)}" fill="none" stroke="{ACCENT}" stroke-width="1.2" opacity=".8"/>')
                continue
            for j in range(101):
                x = a+(b-a)*j/100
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


orbits = {}
with Path("../docs/coverage/Logistic.csv").open() as source:
    for row in csv.DictReader(source):
        orbits.setdefault((float(row["Rate"]), float(row["Initial"])), []).append(float(row["Value"]))
sheet("ApplicationsCobweb", [
    (f"r = {r:g}     Starting value {a:g}", (0,1,0,1),
     [(0,1,lambda x:x), (0,1,lambda x,r=r:r*x*(1-x)), (0,1,values,"cobweb")], [])
    for (r,a),values in orbits.items()
])

sheet("ApplicationsReview", [
    ("529    A model for the derivative", (-3,5,-4,6),
     [(-3,5,lambda x:.04*(x+2)*x*(x-2)**2*(x-4))], [(x,0,1) for x in [-2,0,2,4]]),
    ("530    A model for the function", (-2.8,4,-35,12),
     [(-2.8,4,lambda x:x**6/6-3*x**5/5-3*x**4/4+11*x**3/3-3*x*x+1)], []),
    ("547    Two vertical asymptotes", (-4,3,-10,5),
     [(a,b,lambda x:1/(x*(x+1)**2)) for a,b in [(-4,-1.01),(-.99,-.01),(.01,3)]], []),
    ("548    Closed interval", (-2,2,-3,2.5),
     [(-2,2,lambda x:x-sqrt(4-x*x))], [(-2,-2,1),(-sqrt(2),-2*sqrt(2),1),(sqrt(2),0,1),(2,2,1)])
])

sheet("ApplicationsPrimitives", [
    (str(n)+"    F(0) = 0", (a,b,c,d), [(a,b,f)], [(0,0,1)])
    for n,a,b,c,d,f in [
        (515,-2,2,-7,7,lambda x:x**3/3+2*x),
        (516,0,1,-.05,1.4,lambda x:2*x*x-2*x**1.5/3),
        (517,-3,3,-1,12,lambda x:1-cos(x)+x*x),
        (518,-3,2,-1,7,lambda x:exp(x)-1),
        (519,-.8,4,-4,1,lambda x:1-1/(1+x)),
        (520,-1,1,-5,2,lambda x:-exp(-2*x)/2+x**3+.5)
    ]
])
