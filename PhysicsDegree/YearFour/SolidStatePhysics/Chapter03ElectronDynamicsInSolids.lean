import Std

/-! # Electron Dynamics in Solids -/

namespace PhysicsDegree.YearFour.SolidStatePhysics.Chapter03

/-- A charge carrier and an opposite carrier drifting oppositely add equal currents. -/
theorem oppositeDrift (n q v : Rat) :
    n*q*v + n*(-q)*(-v) = 2*n*q*v := by grind

end PhysicsDegree.YearFour.SolidStatePhysics.Chapter03
