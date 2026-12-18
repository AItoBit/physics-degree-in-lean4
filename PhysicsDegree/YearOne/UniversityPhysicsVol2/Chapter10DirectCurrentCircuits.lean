import Std

/-! # Direct Current Circuits -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter10

/-- Voltage drops in a series pair add at fixed current. -/
theorem seriesResistance (i a b : Rat) :
    i*a+i*b=i*(a+b) := by grind

/-- Combining a shared voltage and current conservation eliminates the branch currents. -/
theorem parallelResistance (a b x y v : Rat)
    (h : a*x=v) (k : b*y=v) : a*b*(x+y)=(a+b)*v := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter10
