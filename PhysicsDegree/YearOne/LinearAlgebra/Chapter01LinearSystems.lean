import Std

/-! # Linear Systems -/

namespace PhysicsDegree.YearOne.LinearAlgebra.Chapter01

/-- Eliminate the second variable from two simultaneous equations. -/
theorem eliminateVariable (a b c d x y u v : Rat) (h : a*x+b*y=u) (k : c*x+d*y=v) : (a*d-b*c)*x=d*u-b*v := by grind

end PhysicsDegree.YearOne.LinearAlgebra.Chapter01
