import Std

/-! # Linear Systems -/

namespace PhysicsDegree.YearOne.LinearAlgebra.Chapter01

/-- Eliminate the second variable from two simultaneous equations. -/
theorem eliminateVariable (a b c d x y u v : Rat) (h : a*x+b*y=u) (k : c*x+d*y=v) : (a*d-b*c)*x=d*u-b*v := by grind

/-- A nonzero determinant forces two solutions of a planar system to agree in their first coordinate. -/
theorem uniqueFirstCoordinate (a b c d x y u v : Rat)
    (hd : a*d-b*c ≠ 0) (h : a*x+b*y=a*u+b*v) (k : c*x+d*y=c*u+d*v) : x=u := by
  have hz : (a*d-b*c)*(x-u)=0 := by grind
  have he := (Rat.mul_eq_zero.mp hz).resolve_left hd
  grind

end PhysicsDegree.YearOne.LinearAlgebra.Chapter01
