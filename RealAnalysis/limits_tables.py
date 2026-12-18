"""Generate decimal displays for the limit tables independently of the Lean proofs."""
from decimal import Decimal as D, localcontext
from pathlib import Path
import csv
import io
import sys


def trig(x, cosine=False):
    # All arguments here have magnitude at most pi/10.
    term = D(1) if cosine else x
    total = term
    for i in range(2 if cosine else 3, 54, 2):
        term *= -x*x / (i*(i-1))
        total += term
    return total


def render(precision):
    with localcontext() as ctx:
        ctx.prec = precision
        pi = D("3.141592653589793238462643383279502884197169399375105820974944592307816406286")
        out = io.StringIO()
        rows = csv.writer(out, lineterminator="\n")
        rows.writerow(["Item", "Input", "Value", "Secant slope"])

        def secants(number, a, values, function):
            for x in map(D, values.split()):
                y = function(x)
                rows.writerow([f"Exercise {number}", x, f"{y:.8g}", f"{(y-function(a))/(x-a):.8g}"])

        xs = "1.1 1.01 1.001 1.0001"
        secants(1, D(1), xs, lambda x: x*x+1)
        secants(4, D(1), xs, lambda x: x**3)
        secants(7, D(4), "4.1 4.01 4.001 4.0001", D.sqrt)
        secants(10, D("1.5"), "1.4 1.49 1.499 1.4999", lambda x: trig(pi*(x-D("1.5"))))
        secants(13, D(-1), "-1.05 -1.01 -1.005 -1.001", lambda x: 1/x)

        def sample(item, center, function, fmt=".8f", start=1, end=4, signs=(-1, 1)):
            for sign in signs:
                for n in range(start, end+1):
                    x = center + sign * D(10)**(-n)
                    rows.writerow([item, x, format(function(x), fmt), ""])

        sample("Example 4", 0, lambda x: trig(x)/x, ".12f")
        sample("Example 5", 4, lambda x: 1/(x.sqrt()+2), ".12f", end=5)
        sample("Checkpoint 4", 1, lambda x: -1/x)
        sample("Example 8", 2, lambda x: x+1 if x < 2 else x*x-4, ".10f", end=5)
        sample("Example 9", 0, lambda x: 1/x, ".0f", end=6)
        sample("Checkpoint 8", 0, lambda x: 1/(x*x), ".0f", end=6)
        sample("Example 12", 1, lambda x: 1/(1-x*x).sqrt(), ".4g", 2, 4, (-1,))
        sample("Exercise 30", 1, lambda x: (x*x-1)/abs(x-1), ".4f")
        sample("Exercise 32", 0, lambda x: (1+x)**(1/x), ".5f", 2, 5)
        sample("Exercise 35", 0, lambda x: trig(2*x)/x)
        sample("Exercise 36", 0, lambda x: trig(3*x)/x)
        sample("Exercise 38", 2, lambda x: (x*x-4)/(x*x+x-6), ".8g")
        sample("Exercise 39", 1, lambda x: 1-2*x, ".8g")
        sample("Exercise 40", 0, lambda x: 5/(1-(1/x).exp()), ".8g")
        sample("Exercise 41", 0, lambda x: (x-1)/(x*x*(x+3)), ".8g")
        sample("Exercise 42", 0, lambda x: trig(x, True)/x, ".8g", signs=(1,))
        sample("Exercise 43", 2, lambda x: (1-2/x)/(x*x-4), ".8g")
        # For x = ±10^(-n), pi/x is an even integer multiple of pi.
        sample("Exercise 44", 0, lambda x: D(0))
        sample("Exercise 45", 0, lambda x: 1/x, ".8g", signs=(1,))
        return out.getvalue()


if __name__ == "__main__":
    target = Path("../docs/coverage/LimitsTables.csv")
    body = render(55)
    if body != render(72):
        raise ValueError("Unstable decimal rendering")
    if sys.argv[1] == "generate":
        target.write_text(body, encoding="utf8")
    elif target.read_text(encoding="utf8") != body:
        raise ValueError("Regenerate the numerical tables")
    print(f"Checked {len(body.splitlines()) - 1} decimal rows")
