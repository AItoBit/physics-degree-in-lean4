import Std

/-! # Monte Carlo Simulations -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter12

/-- The sum of centered observations vanishes at the empirical mean. -/
theorem centeredSample (a b c m : Rat) :
    (3*m=a+b+c) → (a-m)+(b-m)+(c-m)=0 := by grind

/-- Combining independent batches by their sample counts gives the pooled sum. (Topic reference, chapter PDF p. 1.) -/
theorem mergeSamples (a b n m s t : Rat) :
    n*a=s → m*b=t → n*a+m*b=s+t := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter12
