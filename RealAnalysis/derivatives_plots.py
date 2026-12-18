"""Plot chapter examples without using the plots as proof inputs."""
from pathlib import Path
from math import cos, pi, sin, sqrt, tan, log, exp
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
            if mode == "curve":
                # March through a rectangular mesh. Do not join traces across poles.
                paths = []
                dx, dy = (hi-lo)/128, (top-bottom)/96
                for j in range(128):
                    for k in range(96):
                        x,y = lo+j*dx,bottom+k*dy
                        corners = [(x,y),(x+dx,y),(x+dx,y+dy),(x,y+dy)]
                        hits = []
                        for (x1,y1),(x2,y2) in zip(corners,corners[1:]+corners[:1]):
                            v,w = f(x1,y1),f(x2,y2)
                            if (v>0) != (w>0):
                                t = v/(v-w)
                                hits.append((X(x1+t*(x2-x1)),Y(y1+t*(y2-y1))))
                        if len(hits)==2:
                            paths.append("M%s %sL%s %s" % (*hits[0],*hits[1]))
                svg.append(f'<path d="{"".join(paths)}" stroke="{LINE}" stroke-width="2.4" stroke-linecap="round"/>')
                continue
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



heights = [0,2,4,13,25,32]
velocities = [2,2,5.5,10.5,9.5,7]
data = [(t,h,1) for t,h in enumerate(heights)]
line = lambda x: 7.229*x-4.905
quad = lambda x: 1.429*x*x+.0857*x-.1429
cubic = lambda x: .2037*x**3+2.956*x*x-2.705*x+.4683
corrected = lambda x: cubic(x)-.4074*x**3
sheet("DerivativesFits", [
    ("101    Height and estimated velocity", (0,5,0,35), [],
     data+[(t,v,0) for t,v in enumerate(velocities)]),
    ("102    Linear fit and slope", (0,5,-5,35),
     [(0,5,line),(0,5,const(7.229),"second")], data),
    ("103    Quadratic fit and slope", (0,5,-1,35),
     [(0,5,quad),(0,5,lambda x:2.858*x+.0857,"second")], data),
    ("104    Printed cubic and slope", (0,5,-5,90),
     [(0,5,cubic),(0,5,lambda x:.6111*x*x+5.912*x-2.705,"second")],data),
    ("104    Sign change and slope", (0,5,-5,35),
     [(0,5,corrected),(0,5,lambda x:-.6111*x*x+5.912*x-2.705,"second")],data),
    ("174    Type III response and observations", (0,100,0,70),
     [(0,100,lambda x:125*x*x/(95**2+x*x))],[(20,10,1),(55,15,1),(65,55,1),(95,60,1)]),
])

def tangent(n,bounds,f,a,b,m):
    return (f"{n}    Curve and tangent",bounds,
            [(0,0,f,"curve"),(bounds[0],bounds[1],lambda x:b+m*(x-a),"second")],[(a,b,1)])

sheet("DerivativesImplicit", [
    tangent(310,(-2,1,-2,1),lambda x,y:x**4*y-x*y**3+2,-1,-1,-5/4),
    tangent(311,(0,4,0,4),lambda x,y:x*x*y*y+5*x*y-14,2,1,-.5),
    tangent(312,(.4,1.1,.2,1.4),lambda x,y:tan(x*y)-y,pi/4,1,4/(2-pi)),
    tangent(313,(1,3,-4,-2),lambda x,y:x*y*y+sin(pi*y)-2*x*x-10,2,-3,1/(12+pi)),
    tangent(314,(.5,1.5,.5,4),lambda x,y:x/y+5*x-7+.75*y,1,2,-11),
    tangent(315,(.5,3,-.25,1.1),lambda x,y:x*y+sin(x)-1,pi/2,0,0),
    tangent(316,(-1,3,-1,3),lambda x,y:2*x**3+2*y**3-9*x*y,2,1,1.25),
    tangent(356,(1.6,2.2,.1,2.2),lambda x,y:x**3-x*log(y)+y**3-2*x-5,2,1,-10),
])

sheet("DerivativesInverse", [
    ("260    Reflection across the diagonal", (-3,4,-3,4),
     [(-3,4,lambda x:2*x-3),(-3,4,lambda x:(x+3)/2,"second")],[(1,2,1)]),
    ("261    Reflection across the diagonal", (-2,4,-2,4),
     [(-2,4,lambda x:sqrt(x+2)),(0,sqrt(6),lambda x:x*x-2,"second")],[(1,-1,1)]),
    ("262    Local reciprocal model", (-1,3,-1,3),
     [(-1,3,lambda x:4/(x+2)-1),(0,3,lambda x:4/(x+1)-2,"second")],[(1,0,1)]),
    ("263    Self-inverse circular arc", (0,4,0,4),
     [(0,4,lambda x:sqrt(16-x*x))],[(1,sqrt(15),1)]),
    ("354    Tangent at −1", (-1.5,1.5,-15,15),
     [(-1.5,1.5,lambda x:4*x*exp(x*x-1)),(-1.5,1.5,lambda x:12*x+8,"second")],[(-1,-4,1)]),
    ("355    Normal at 1", (0,2,0,20),
     [(0,2,lambda x:x*5**x),(0,2,lambda x:5-(x-1)/(5+5*log(5)),"second")],[(1,5,1)]),
])

sheet("DerivativesReview", [
    ("299    Viewing angle derivative", (0,40,-.02,.08),
     [(0,40,lambda x:10/(100+x*x)-40/(1600+x*x))],[(20,0,1)]),
    ("358    Current and its derivative", (0,6,-.2,1),
     [(0,6,lambda x:sin(x)/exp(x)),(0,6,lambda x:(cos(x)-sin(x))/exp(x),"second")],
     [(pi/4,0,1),(5*pi/4,0,1)]),
    ("386    Smooth interpolation and slope", (-3,3,-12,8),
     [(-3,3,lambda x:2+.75*x**3-5*x**5/64),(-3,3,lambda x:x*x*(144-25*x*x)/64,"second")],
     [(-2.4,0,1),(0,0,1),(2.4,0,1)]),
    ("387    Corner and one-sided slopes", (-1,2,-5,5),
     [(-1,0,lambda x:-4*x),(0,2,lambda x:x*x),(-1,0,const(-4),"second"),
      (0,2,lambda x:2*x,"second")],[(0,-4,0),(0,0,0)]),
])
