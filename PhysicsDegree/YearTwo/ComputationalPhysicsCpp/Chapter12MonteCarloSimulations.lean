import Std

/-! # Monte Carlo Simulations -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter12

/-- The sum of centered observations vanishes at the empirical mean. -/
theorem centeredSample (a b c m : Rat) :
    (3*m=a+b+c) → (a-m)+(b-m)+(c-m)=0 := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter12
