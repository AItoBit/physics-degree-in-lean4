"""Numerical companion. Run from RealAnalysis using Python 3."""
from decimal import Decimal as D, localcontext
from pathlib import Path
import sys


def report(precision):
    with localcontext() as ctx:
        ctx.prec = precision
        counts = [33131,60515,96373,123706,202300,312710,515547,813669]
        years = list(range(0,80,10))
        mean = sum(D(n).ln() for n in counts)/8
        beta = sum((x-35)*D(n).ln() for x,n in zip(years,counts))/4200
        alpha = (mean-35*beta).exp()
        base = beta.exp()
        rows = ["# Numerical applications", "", "## 363–366 · Population model", "",
                "Least squares on log population gives the model P(t) = a bᵗ, with t in years since 1790.",
                f"The fitted parameters are a ≈ {alpha:.6f} and b ≈ {base:.10f}.",
                "The first and second derivatives are βP and β²P, where β = ln b.", "",
                "| Year | Count | Fitted | People per year | People per year² |",
                "|---:|---:|---:|---:|---:|"]
        for x,n in zip(years+[220],counts+[8175133]):
            value = (mean+beta*(x-35)).exp()
            rows.append(f"| {1790+x} | {n:,} | {value:,.1f} | {beta*value:,.2f} | {beta**2*value:,.2f} |")
        rows.extend(["", f"The 2010 prediction is {value/8175133:.1f} times the [2010 census count](https://www.nyc.gov/assets/planning/download/pdf/planning-level/nyc-population/census2010/pgrhc.pdf#page=4). The extrapolation assumes the same relative growth rate for 150 years beyond the last observation. The Lean proof also constructs alternative continuations that match the model through 1860.", "",
                     "## 295 · Hockey puck", "", "| Seconds | Velocity | Acceleration |","|---:|---:|---:|"])
        for t in (2,4,6):
            rows.append(f"| {t} | {D(1)/(1+t*t):.8f} | {-D(2)*t/(1+t*t)**2:.8f} |")
        rows.extend(["", "Positive velocity with negative acceleration indicates slowing motion.", "",
                     "## 296–299 · Angular rates", "",
                     f"- Building at 272 ft — {-D(225)/(272**2+225**2):.9f} rad/ft",
                     f"- Wire at 90 ft — {-D(75)/90**2/(1-(D(75)/90)**2).sqrt():.9f} rad/ft",
                     "- Camera at a slant distance of 5000 ft — 0.00008 rad/ft",
                     "", "| Seat distance (ft) | Angular rate (rad/ft) |", "|---:|---:|"])
        for x in range(5,41,5):
            rows.append(f"| {x} | {D(10)/(100+x*x)-D(40)/(1600+x*x):.8f} |")
        rows.extend(["", "At 20 feet the viewing angle changes from increasing to decreasing.", "",
                     "## 359–362 · Exponential rates", "",
                     f"- Toledo, continuous growth at year 10 — {25000*D('0.5').exp():,.2f} people per year.",
                     f"- Erbium at hour 4 — {-9*D(2).ln()/12*(-D(2).ln()/3).exp():.6f} grams per hour.",
                     f"- Influenza N(0) = 5.3 and N(4) ≈ {D('5.3')*D('-1.992').exp():.5f} thousand cases. Rates at 0 and 3 are −4.611 and {D('-1.6536')*D('-1.773').exp():.5f} thousand cases per unit of model time.",
                     f"- Gompertz at 20 months — {D('0.297')*D(-3).exp():.6f}% per month.", ""])
        return "\n".join(rows)


if __name__ == "__main__":
    path = Path("../docs/coverage/DerivativeApplications.md")
    body = report(50)
    if body != report(75):
        raise ValueError("Unstable numerical results")
    if sys.argv[1] == "generate":
        path.write_text(body, encoding="utf8")
    elif path.read_text(encoding="utf8") != body:
        raise ValueError("Regenerate numerical applications")
    print("Checked derivative applications at two precisions")
