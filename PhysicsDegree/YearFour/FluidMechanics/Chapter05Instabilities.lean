import Std

/-! # Instabilities -/

namespace PhysicsDegree.YearFour.FluidMechanics.Chapter05

/-- Linearized discrete perturbations with multiplier g have geometric evolution. -/
theorem modeGrowth (a : Nat → Rat) (g : Rat) (step : ∀ n, a (n+1) = g*a n) :
    ∀ n, a n = g^n * a 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [step, ih, Rat.pow_succ]; grind

end PhysicsDegree.YearFour.FluidMechanics.Chapter05
