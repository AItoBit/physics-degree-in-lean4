import Std

/-! # Sound -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter17

/-- For fixed radiated power, intensity times spherical area is constant across two radii (common factor removed). -/
theorem soundSpreading (i j r s p : Rat) (h : i*r^2=p) (k : j*s^2=p) : i*r^2=j*s^2 := by grind

/-- A one-cycle phase difference follows from the beat frequency relation. -/
theorem beatPeriod (f g t : Rat)
    (h : (f-g)*t=1) : f*t=g*t+1 := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter17
