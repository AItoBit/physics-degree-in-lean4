import Std

/-! # The Kinetic Theory of Gases -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter02

/-- Combining the ideal gas law and monatomic kinetic energy formula eliminates temperature. -/
theorem gasEnergy (p v n k t e : Rat) (h : p*v=n*k*t) (he : 2*e=3*n*k*t) : 2*e=3*p*v := by grind

/-- The ideal gas equation at fixed particle number and temperature yields Boyle's law. -/
theorem isothermalCompression (p v q w n k t : Rat)
    (h : p*v=n*k*t) (e : q*w=n*k*t) : p*v=q*w := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter02
