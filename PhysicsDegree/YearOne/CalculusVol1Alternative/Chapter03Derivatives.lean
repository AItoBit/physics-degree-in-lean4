import PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter02Limits

/-! # Derivatives

The companion Mathlib project develops the [real derivatives](../../../RealAnalysis/Derivatives.lean).
The [chapter index](../../../docs/coverage/Derivatives.md) links individual exercises to proofs.
-/

namespace PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter03

/-- The linear part of the increment of a square leaves a quadratic remainder. -/
theorem squareIncrement (x h : Rat) :
    (x + h)^2 - x^2 - 2*x*h = h^2 := by grind

open PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter02

/-- The derivative is the limit of the secant slope, evaluated away from the base point. -/
def HasSlopeAt (f : Rat → Rat) (a m : Rat) : Prop :=
  HasLimitAt (fun x => (f x - f a) / (x - a)) a m

theorem squareDerivative (a : Rat) : HasSlopeAt (fun x => x^2) a (2*a) := by
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro x hx hl hr
  have hn : x - a ≠ 0 := by grind
  have hs : (x^2 - a^2) / (x - a) = x + a := by
    rw [removableFactor, Rat.mul_comm (x-a), Rat.mul_div_cancel hn]
  change 2*a - ε < (x^2 - a^2) / (x - a) ∧ (x^2 - a^2) / (x - a) < 2*a + ε
  rw [hs]
  constructor <;> grind

/-- The secant slope of an affine function is constant on the punctured domain. -/
theorem affineSlope (a m b : Rat)
    : HasSlopeAt (fun x => m*x+b) a m := by
  intro ε he
  refine ⟨ε, he, ?_⟩
  intro x hx _ _
  have hn : x-a ≠ 0 := by grind
  have eq : (m*x+b-(m*a+b))/(x-a) = m := by
    rw [show m*x+b-(m*a+b) = m*(x-a) by grind, Rat.mul_div_cancel hn]
  change m-ε < (m*x+b-(m*a+b))/(x-a) ∧ (m*x+b-(m*a+b))/(x-a) < m+ε
  rw [eq]
  constructor <;> grind

end PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter03
