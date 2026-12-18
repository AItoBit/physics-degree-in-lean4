import Std

/-! # Applications of Integration -/

namespace PhysicsDegree.YearOne.CalculusVol2.Chapter02

/-- The exact annulus volume equals mean circumference times thickness times height. -/
theorem shellVolume (p r h t : Rat) :
    p*((r+t)^2-r^2)*h = p*(2*r+t)*t*h := by grind

/-- Taking moments about the center of mass gives zero total moment. -/
theorem centroidBalance (m n x y c : Rat)
    (h : (m+n)*c=m*x+n*y) : m*(x-c)+n*(y-c)=0 := by grind

end PhysicsDegree.YearOne.CalculusVol2.Chapter02
