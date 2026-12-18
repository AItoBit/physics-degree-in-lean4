import Std

/-! # Counting Zeros and Singularities -/

namespace PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter05

/-- Once a local factorization has been established, its nonvanishing factor
introduces no additional zeros on a rational slice. -/
theorem simpleZero (x a unit : Rat) (hu : unit ≠ 0) :
    (x-a)*unit = 0 ↔ x = a := by
  rw [Rat.mul_eq_zero]
  grind

/-- Two simple local factors at the same point yield a quadratic
factor with nonvanishing coefficient (multiplicity, chapter PDF p. 1). -/
theorem doubleFactor (x a u v : Rat) (hu : u ≠ 0) (hv : v ≠ 0) :
    ((x-a)*u)*((x-a)*v) = (x-a)^2*(u*v) ∧ u*v ≠ 0 := by
  constructor
  · grind
  · intro h
    exact hv ((Rat.mul_eq_zero.mp h).resolve_left hu)

end PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter05
