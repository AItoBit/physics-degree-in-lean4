import Std

/-! # Electron Dynamics in Solids -/

namespace PhysicsDegree.YearFour.SolidStatePhysics.Chapter03

/-- A charge carrier and an opposite carrier drifting oppositely add equal currents. -/
theorem oppositeDrift (n q v : Rat) :
    n*q*v + n*(-q)*(-v) = 2*n*q*v := by grind

/-- In a parabolic band the symmetric energy difference determines
the slope term exactly for any momentum increment. -/
theorem parabolicBand (a k h : Rat) :
    a*(k+h)^2 - a*(k-h)^2 = 4*a*k*h := by grind

end PhysicsDegree.YearFour.SolidStatePhysics.Chapter03
