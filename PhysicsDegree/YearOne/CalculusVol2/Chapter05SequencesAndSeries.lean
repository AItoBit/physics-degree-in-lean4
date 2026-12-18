import Std

/-! # Sequences and Series -/

namespace PhysicsDegree.YearOne.CalculusVol2.Chapter05

/-- A three-term geometric sum telescopes after multiplication by one minus the ratio. -/
theorem geometricSum (r : Rat) :
    (1-r)*(1+r+r^2) = 1-r^3 := by grind

/-- Sum of the first n powers starting at exponent zero. -/
def partialSum (r : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => partialSum r n + r^n

/-- The undivided identity also covers the exceptional ratio one. -/
theorem finiteGeometricSum (r : Rat) (n : Nat) :
    (1-r)*partialSum r n = 1-r^n := by
  induction n with
  | zero => simp [partialSum]; grind
  | succ n ih =>
    rw [partialSum, Rat.pow_succ]
    grind

/-- Recover the quotient only for ratios distinct from one. -/
theorem geometricClosedForm (r : Rat)
    (n : Nat) (h : r ≠ 1) : partialSum r n = (1-r^n)/(1-r) := by
  have hn : 1-r ≠ 0 := by grind
  rw [← finiteGeometricSum r n, Rat.mul_comm (1-r), Rat.mul_div_cancel hn]

end PhysicsDegree.YearOne.CalculusVol2.Chapter05
