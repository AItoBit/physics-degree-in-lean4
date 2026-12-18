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

/-- A discrete mode at the neutral multiplier minus one repeats
after two samples even if its initial amplitude is nonzero. -/
theorem neutralOscillation (a : Nat → Rat) (step : ∀ n, a (n+1) = -a n)
    (n : Nat) : a (n+2) = a n := by
  rw [step (n+1), step n]
  grind

end PhysicsDegree.YearFour.FluidMechanics.Chapter05
