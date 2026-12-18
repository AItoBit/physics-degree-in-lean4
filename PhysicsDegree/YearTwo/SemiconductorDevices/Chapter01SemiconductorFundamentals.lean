import Std

/-! # Semiconductor Fundamentals -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter01

/-- Electron and hole contributions to drift current share a common electric field. -/
theorem driftCurrent (q n p u v e : Rat) :
    q*n*u*e+q*p*v*e=q*(n*u+p*v)*e := by grind

/-- Charge neutrality gives the excess mobile electron density. (Topic reference, chapter PDF p. 1.) -/
theorem neutrality (n p donors acceptors : Rat) :
    p+donors=n+acceptors → n-p=donors-acceptors := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter01
