import PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter02Limits

/-! # Derivatives -/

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

end PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter03
