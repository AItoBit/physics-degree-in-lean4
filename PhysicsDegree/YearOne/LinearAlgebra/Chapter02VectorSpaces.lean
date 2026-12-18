import Std

/-! # Vector Spaces -/

namespace PhysicsDegree.YearOne.LinearAlgebra.Chapter02

/-- The kernel of a row vector is closed under addition. -/
theorem kernelClosed (a b x y u v : Rat) (h : a*x+b*y=0) (k : a*u+b*v=0) : a*(x+u)+b*(y+v)=0 := by grind

/-- A linear combination of two vectors annihilated by a row remains in its kernel. -/
theorem kernelSpan (a b x y u v s t : Rat)
    (h : a*x+b*y=0) (k : a*u+b*v=0) : a*(s*x+t*u)+b*(s*y+t*v)=0 := by grind

end PhysicsDegree.YearOne.LinearAlgebra.Chapter02
