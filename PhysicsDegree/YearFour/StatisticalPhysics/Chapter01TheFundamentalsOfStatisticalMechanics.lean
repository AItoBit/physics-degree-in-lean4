import Std

/-! # The Fundamentals of Statistical Mechanics -/

namespace PhysicsDegree.YearFour.StatisticalPhysics.Chapter01

/-- Two independent binary systems have a factorized partition sum. -/
theorem partitionProduct (a b c d : Rat) :
    a*c + a*d + b*c + b*d = (a+b)*(c+d) := by grind

/-- For two normalized weights the variance reduces to the product
of probabilities times the squared energy gap. -/
theorem binaryVariance (p x y : Rat) :
    p*x^2+(1-p)*y^2-(p*x+(1-p)*y)^2 = p*(1-p)*(x-y)^2 := by grind

end PhysicsDegree.YearFour.StatisticalPhysics.Chapter01
