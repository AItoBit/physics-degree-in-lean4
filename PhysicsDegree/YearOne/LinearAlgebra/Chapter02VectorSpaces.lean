import Std

/-! # Vector Spaces -/

namespace PhysicsDegree.YearOne.LinearAlgebra.Chapter02

/-- The kernel of a row vector is closed under addition. -/
theorem kernelClosed (a b x y u v : Rat) (h : a*x+b*y=0) (k : a*u+b*v=0) : a*(x+u)+b*(y+v)=0 := by grind

end PhysicsDegree.YearOne.LinearAlgebra.Chapter02
