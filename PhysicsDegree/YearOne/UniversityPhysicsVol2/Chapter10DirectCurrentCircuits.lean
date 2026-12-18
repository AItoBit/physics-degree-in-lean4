import Std

/-! # Direct Current Circuits -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter10

/-- Voltage drops in a series pair add at fixed current. -/
theorem seriesResistance (i a b : Rat) :
    i*a+i*b=i*(a+b) := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter10
