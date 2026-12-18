"""Plot chapter examples without using the plots as proof inputs."""
from pathlib import Path
from math import cos, pi, sin, sqrt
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


def const(v):
    return lambda x: v


sheet("LimitsPreview", [
    ("3    Quadratic and tangent", (-1,3,-2,10),
     [(-1,3,lambda x:x*x+1),(-1,3,lambda x:2*x,"second")], [(1,2,1)]),
    ("6    Cubic and tangent", (-2,2,-8,8),
     [(-2,2,lambda x:x**3),(-2,2,lambda x:3*x-2,"second")], [(1,1,1)]),
    ("9    Square root and tangent", (0,8,0,3),
     [(0,8,sqrt),(0,8,lambda x:1+x/4,"second")], [(4,2,1)]),
    ("24–25    Absolute value", (-1,2,0,2),
     [(-1,2,abs,"area")], []),
    ("26–27    Upper semicircle", (-1,1,0,1.12),
     [(-1,1,lambda x:sqrt(1-x*x),"area")], []),
    ("28–29    Parabola", (-1,1,0,1.12),
     [(-1,1,lambda x:1-x*x,"area")], []),
])

sheet("LimitsSketches", [
    ("76    Distinct limits at 4", (-1,7,-2,7),
     [(-1,4,lambda x:x-1),(4,7,const(6))], [(4,3,0),(4,6,0)]),
    ("77    Simple pole at −1", (-4,4,-5,5),
     [(-4,-2,const(0)),(-2,-1.01,lambda x:1/(x+1)),(-.99,1,lambda x:1/(x+1)),(1,4,lambda x:-x)],
     [(-2,0,0),(-2,-1,1),(-1,0,1),(0,1,1),(1,.5,1),(1,-1,0)]),
    ("78    Simple pole at 3", (-2,6,-5,5),
     [(-2,2,const(2)),(2,2.99,lambda x:1/(x-3)),(3.01,4,lambda x:1/(x-3)),(4,6,const(2))],
     [(0,2,0),(0,-1/3,1),(2,2,0),(2,-1,1),(3,0,1),(4,1,1),(4,2,0)]),
    ("79    Negative divergence at 2", (-2,6,-6,3),
     [(-2,1,const(2)),(1,1.99,lambda x:-1/(x-2)**2),(2.01,3,lambda x:-1/(x-2)**2),(3,6,const(2))],
     [(0,2,0),(0,0,1),(1,2,0),(1,-1,1),(2,0,1),(3,-1,1),(3,2,0)]),
    ("80    Two vertical asymptotes", (-4,4,-5,5),
     [(-4,-2,const(0)),(-2,-1.01,lambda x:-1/(x+1)),(-.99,0,lambda x:-1/(x+1)),
      (0,.99,lambda x:1/(x-1)),(1.01,2,lambda x:1/(x-1)),(2,4,const(0))],
     [(-2,0,0),(-2,1,1),(-1,0,1),(0,-1,1),(1,0,1),(2,1,1),(2,0,0)]),
    ("155    Incompatible branches", (-1,2,-1,6),
     [(-1,1,lambda x:x**3),(1,2,lambda x:3*x)], [(1,1,0),(1,3,0)]),
    ("157    Prescribed jumps and limits", (-8,6,-8,8),
     [(-8,-6,lambda x:x),(-5.99,-5,lambda x:1/(x+6)),(-5,3,const(2)),(3,6,lambda x:x)],
     [(-6,-6,0),(-6,3,1),(-5,1,0),(-5,2,1),(-3,2,0),(-3,3,1),(3,2,1),(3,3,0)]),
    ("158    Domain [0, 5]", (0,5,-5,3),
     [(0,2,const(0)),(2,2.99,lambda x:1/(x-3)),(3,5,const(2))],
     [(0,0,1),(1,0,0),(1,1,1),(2,0,1),(2,-1,0),(3,2,1),(5,2,1)]),
])

sheet("LimitsApplications", [
    ("129    Electric field, positive radius", (0,4,0,10),
     [(.1,4,lambda r:.8988/r**2)], []),
    ("130    Volume, positive density", (0,8,0,16),
     [(.1,8,lambda x:8/x)], []),
    ("156    Two removable holes", (-2,2,0,5),
     [(-2,2,lambda x:x*x+1)], [(-1,2,0),(1,2,0)]),
    ("159    Jump at 1", (-2,3,-2,5),
     [(-2,1,const(-1)),(1,3,const(4))], [(1,-1,1),(1,4,0)]),
    ("160    Exception at 2", (-1,4,0,1.2),
     [(-1,4,const(.5))], [(2,.5,0),(2,1,1)]),
    ("230    Projectile height in metres", (0,6,-25,40),
     [(0,6,lambda x:-4.9*x*x+25*x+5)], [(0,5,1)]),
])

sheet("LimitsReview", [
    ("44    Oscillation near zero", (-.5,.5,-1.2,1.2),
     [(s/(n+1),s/n,lambda x:sin(pi/x)) for s in (-1,1) for n in range(2,15)], []),
    ("45    Growing oscillation", (0,.5,-16,16),
     [(1/(n+1),1/n,lambda x:cos(pi/x)/x) for n in range(2,15)], []),
    ("226    Joined at 1", (-1,3,-2,10),
     [(-1,1,lambda x:2*x),(1,3,lambda x:x*x+1)], [(1,2,1)]),
    ("227    Joined at −1", (-3,3,0,8),
     [(-3,-1,lambda x:x*x-1),(-1,3,lambda x:sqrt(x+1))], [(-1,0,1)]),
])
