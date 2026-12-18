import Std

/-! # The Kinetic Theory of Gases -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter02

/-- Combining the ideal gas law and monatomic kinetic energy formula eliminates temperature. -/
theorem gasEnergy (p v n k t e : Rat) (h : p*v=n*k*t) (he : 2*e=3*n*k*t) : 2*e=3*p*v := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter02
