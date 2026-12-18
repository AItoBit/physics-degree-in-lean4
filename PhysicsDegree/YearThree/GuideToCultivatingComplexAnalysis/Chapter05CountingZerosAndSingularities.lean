import Std

/-! # Counting Zeros and Singularities -/

namespace PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter05

/-- Once a local factorization has been established, its nonvanishing factor
introduces no additional zeros on a rational slice. -/
theorem simpleZero (x a unit : Rat) (hu : unit ≠ 0) :
    (x-a)*unit = 0 ↔ x = a := by
  rw [Rat.mul_eq_zero]
  grind

end PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter05
