import Std

/-! # Dynamic Behavior -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter05

/-- A fixed point remains fixed after any number of discrete steps. -/
theorem equilibrium {S : Type} (step : S → S) (x : Nat → S)
    (e : S) (he : step e = e) (h₀ : x 0 = e) (h : ∀ n, x (n+1) = step (x n)) :
    ∀ n, x n = e := by
  intro n
  induction n with
  | zero => exact h₀
  | succ n ih => rw [h, ih, he]

/-- The equilibrium of a scalar affine step is unique away from unit gain. -/
theorem uniqueAffineEquilibrium (k d x y : Rat) (gain : k ≠ 1)
    (hx : k*x+d = x) (hy : k*y+d = y) : x = y := by
  have product : (k-1)*(x-y) = 0 := by grind
  rcases Rat.mul_eq_zero.mp product with h | h <;> grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter05
