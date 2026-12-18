import Std

/-! # Geometrical Optics -/

namespace PhysicsDegree.YearThree.BScOptics.Chapter02

/-- Snell's law implies equal angle sines across an index-matched interface. -/
theorem matchedIndex (n incident transmitted : Rat) (hn : n ≠ 0)
    (h : n * incident = n * transmitted) : incident = transmitted := by
  have prod : (incident-transmitted)*n = 0 := by grind
  have hz := (Rat.mul_eq_zero.mp prod).resolve_right hn
  grind

end PhysicsDegree.YearThree.BScOptics.Chapter02
