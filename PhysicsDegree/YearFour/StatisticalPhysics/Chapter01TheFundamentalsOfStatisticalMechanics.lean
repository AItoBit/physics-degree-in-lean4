import Std

/-! # The Fundamentals of Statistical Mechanics -/

namespace PhysicsDegree.YearFour.StatisticalPhysics.Chapter01

/-- Two independent binary systems have a factorized partition sum. -/
theorem partitionProduct (a b c d : Rat) :
    a*c + a*d + b*c + b*d = (a+b)*(c+d) := by grind

end PhysicsDegree.YearFour.StatisticalPhysics.Chapter01
