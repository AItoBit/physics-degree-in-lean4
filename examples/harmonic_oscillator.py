"""Compare implicit midpoint with the exact unit-frequency oscillator.

The simulation uses rational arithmetic; floating point is used only to
compare positions and velocities with the analytical solution.
Run: python3 examples/harmonic_oscillator.py
"""

from fractions import Fraction
from math import cos, hypot, sin


def simulate(steps: int, duration: int = 10) -> tuple[Fraction, Fraction]:
    """Solve x' = v, v' = -x from (1, 0), using equal midpoint steps."""
    q = Fraction(duration, 2 * steps)
    a = (1 - q * q) / (1 + q * q)
    b = (2 * q) / (1 + q * q)
    x, v = Fraction(1), Fraction(0)
    for _ in range(steps):
        x, v = a * x + b * v, a * v - b * x
        if x * x + v * v != 1:
            raise ArithmeticError("The exact discrete energy changed")
    return x, v


def state_error(steps: int, duration: int = 10) -> float:
    x, v = simulate(steps, duration)
    return hypot(float(x) - cos(duration), float(v) + sin(duration))


if __name__ == "__main__":
    coarse, fine = state_error(80), state_error(160)
    print(f"t=10: state error with 80 steps:  {coarse:.8g}")
    print(f"t=10: state error with 160 steps: {fine:.8g}")
    print(f"Error reduction: {coarse / fine:.4f}x; discrete energy exact")
    if fine >= coarse / 3.9:
        raise ArithmeticError("Expected near fourfold error reduction")
