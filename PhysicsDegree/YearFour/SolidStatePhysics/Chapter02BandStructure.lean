import Std

/-! # Band Structure -/

namespace PhysicsDegree.YearFour.SolidStatePhysics.Chapter02

/-- A periodic band is invariant under any natural multiple of a reciprocal period. -/
theorem periodicBand (energy : Int → Rat) (period : Int)
    (h : ∀ k, energy (k + period) = energy k) (k : Int) (n : Nat) :
    energy (k + n*period) = energy k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have eq : k + ((n+1 : Nat) : Int)*period = k + (n : Int)*period + period := by grind
    rw [eq, h, ih]

end PhysicsDegree.YearFour.SolidStatePhysics.Chapter02
