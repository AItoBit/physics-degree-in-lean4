"""Reproduce the iteration tables for section 4.9 with decimal arithmetic."""
from decimal import Decimal as D, localcontext
from pathlib import Path
import sys
import csv
import io


def trig(x, shift=0):
    # Taylor series on the bounded range used in these examples.
    term = x if not shift else D(1)
    total = term
    for j in range(3-shift, 144, 2):
        term *= -x*x / (j*(j-1))
        total += term
    return total


def render(precision):
    with localcontext() as ctx:
        ctx.prec = precision
        pi = D("3.141592653589793238462643383279502884197169399375105820974944592307816406286")
        s, c = trig, lambda x: trig(x,1)
        exp, log = D.exp, D.ln
        table = io.StringIO()
        out = csv.writer(table,lineterminator="\n")
        out.writerow(["Item","Method","Start","Second start","Updates","Final iterate","Residual","Rounded"])
        data = {}

        def solve(n,x,f,d=None,places=4,y=None,count=None):
            a = D(str(x))
            b = D(str(y)) if y is not None else None
            values = [a] if b is None else [a,b]
            for i in range(1,81):
                t = values[-1]
                if b is None:
                    slope = d(t)
                else:
                    u = values[-2]
                    slope = (f(t)-f(u))/(t-u)
                z = t-f(t)/slope
                values.append(z)
                if (count and i == count) or (not count and (abs(z-t)<D("1e-15") or abs(f(z))<D("1e-30") or (455<=n<=459 and abs(f(z))<D("1e-15")))):
                    break
            else:
                raise ArithmeticError(n)
            if 455 <= n <= 459:
                # The target is a known root in this comparison.
                root = {455:-1,456:0,457:0,458:0,459:D('-1.179509024602917')}[n]
                i = next(k for k,v in enumerate(values[1 if b is None else 2:],1)
                         if round(v,3)==round(D(root),3))
                z = values[i if b is None else i+1]
            if abs(z)<D("1e-19"): z = D(0)
            out.writerow([n,"Newton" if b is None else "Secant",a,b,i,f"{z:.12f}",
                          f"{abs(f(z)):.12f}",f"{abs(z) if not round(z,places) else z:.{places}f}"])
            data[n] = z

        solve(422,3,lambda x:x*x-10,lambda x:2*x)
        solve(423,3,lambda x:x**4-100,lambda x:4*x**3)
        solve(424,2,lambda x:x*x-x,lambda x:2*x-1)
        solve(425,2,lambda x:x**3-x,lambda x:3*x*x-1)
        solve(426,2,lambda x:x+5*c(x),lambda x:1-5*s(x))
        solve(427,.5,lambda x:x+s(x)/c(x),lambda x:1+1/c(x)**2)
        solve(428,.6,lambda x:1/(1-x)-2,lambda x:1/(1-x)**2)
        solve(429,1,lambda x:x+x*x+x**3+x**4-1,lambda x:1+2*x+3*x*x+4*x**3)
        solve(430,7,lambda x:x**3+(x+1)**3-1000,lambda x:3*x*x+3*(x+1)**2)
        solve(431,.1,lambda x:x-s(x)**2,lambda x:1-2*s(x)*c(x))
        out.writerow([432,"No real solution","","","","","","sin(x) ≤ 1 < π"])
        solve(433,4.4,lambda x:s(x)/c(x)-pi,lambda x:1/c(x)**2,3)
        solve(434,2,lambda x:exp(x)-2-pi,exp,3)
        solve(435,3,lambda x:log(x)+2-pi,lambda x:1/x,3)
        solve(438,1,lambda x:2*x+2,lambda x:D(2),3)
        solve(439,.1,lambda x:9*x*x+4*x,lambda x:18*x+4,3)
        solve(440,.1,lambda x:exp(x)*(x*x+2*x),lambda x:exp(x)*(x*x+4*x+2),3)
        solve(441,-.9,lambda x:1-1/x**2,lambda x:2/x**3,3)
        solve(442,-6,lambda x:3*x*x+20*x+15,lambda x:6*x+20,3)
        solve(443,5,lambda x:-D('.5')*x**D('-1.5')+D(2)/3*x**(-D(5)/3),
              lambda x:D('.75')*x**D('-2.5')-D(10)/9*x**(-D(8)/3),3)
        solve(444,-2.5,lambda x:2*x*s(x)+x*x*c(x),lambda x:2*s(x)+4*x*c(x)-x*x*s(x),3)
        solve(445,-1,lambda x:4*x**3+3*x*x+6*x+12,lambda x:12*x*x+6*x+6,3)
        solve(450,2,lambda x:x*x-x-3,places=3,y=3)
        solve(451,-1,lambda x:s(x)+3*x,y=.5)
        solve(452,0,lambda x:exp(x)-2,y=1)
        solve(453,0,lambda x:log(x+2)-D('.5'),y=-1)
        for n,start,f,d in [
            (455,1,lambda x:(x+1)**2,lambda x:2*x+2),
            (456,1,lambda x:x*x,lambda x:2*x),
            (457,1,s,c),(458,2,lambda x:exp(x)-1,exp),
            (459,0,lambda x:x**3+2*x+4,lambda x:3*x**2+2)]:
            solve(n,start,f,d,3)
            solve(n,start,f,places=3,y=D(start)-D('0.1'))
        for n,m,e in [(460,pi/3,D('.25')),(461,3*pi/2,D('.8'))]:
            solve(n,round(m,5),lambda x:x-e*s(x)-m,lambda x:1-e*c(x),3)
        solve(462,.04,lambda x:(1+x)**25-3,lambda x:25*(1+x)**24,7)
        solve(463,.04,lambda x:exp(25*x)-3,lambda x:25*exp(25*x),7)
        solve(464,125,lambda x:8*x-1000-x**(D(2)/3)/2,
              lambda x:8-x**(-D(1)/3)/3,5)
        return table.getvalue()


def logistic():
    with localcontext() as ctx:
        ctx.prec = 100
        out = io.StringIO()
        rows = csv.writer(out,lineterminator="\n")
        rows.writerow(["Rate","Initial","Index","Value"])
        for r,start in [(".5",".2"),("2",".2"),("3.2",".2"),("3.5",".2"),("4",".2"),("4",".201")]:
            x = D(start)
            for i in range(101):
                rows.writerow([r,start,i,f"{x:.14f}"])
                x = D(r)*x*(1-x)
        return out.getvalue()


if __name__ == "__main__":
    results = render(45)
    if results != render(65):
        raise ValueError("Unstable rounding")
    for name,body in [("Newton",results),("Logistic",logistic())]:
        p = Path("../docs/coverage")/(name+".csv")
        if sys.argv[1] == "generate":
            p.write_text(body,encoding="utf8")
        elif p.read_text(encoding="utf8") != body:
            raise ValueError(name)
        print(f"Checked {len(body.splitlines())-1} {name} rows")
