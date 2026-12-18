import Std

/-! # Geometrical Optics -/

namespace PhysicsDegree.YearThree.BScOptics.Chapter02

/-- Snell's law implies equal angle sines across an index-matched interface. -/
theorem matchedIndex (n incident transmitted : Rat) (hn : n ≠ 0)
    (h : n * incident = n * transmitted) : incident = transmitted := by
  have prod : (incident-transmitted)*n = 0 := by grind
  have hz := (Rat.mul_eq_zero.mp prod).resolve_right hn
  grind

/-- Two successive Snell relations for parallel interfaces eliminate the middle
index, regardless of its value (chapter PDF p. 1). -/
theorem parallelInterfaces (n₁ n₂ n₃ s₁ s₂ s₃ : Rat)
    (first : n₁*s₁ = n₂*s₂) (second : n₂*s₂ = n₃*s₃) :
    n₁*s₁ = n₃*s₃ := first.trans second

end PhysicsDegree.YearThree.BScOptics.Chapter02
