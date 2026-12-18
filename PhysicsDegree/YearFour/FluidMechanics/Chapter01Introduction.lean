import Std

/-! # Introduction -/

namespace PhysicsDegree.YearFour.FluidMechanics.Chapter01

/-- Local continuity with zero velocity divergence reduces to material conservation. -/
theorem incompressibleDensity (rate density divergence : Rat)
    (h : rate + density*divergence = 0) (hd : divergence = 0) : rate = 0 := by grind

/-- Equal density flux through two sections implies equal speeds
if the cross sections are equal and the density-area product is nonzero. -/
theorem constantSection (rho area u v : Rat) (ha : rho*area ≠ 0)
    (flux : rho*area*u = rho*area*v) : u = v := by
  have hz : (rho*area)*(u-v) = 0 := by grind
  have hd := (Rat.mul_eq_zero.mp hz).resolve_left ha
  grind

end PhysicsDegree.YearFour.FluidMechanics.Chapter01
