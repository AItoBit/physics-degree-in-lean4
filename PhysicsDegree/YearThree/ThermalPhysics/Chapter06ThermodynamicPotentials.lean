import Std

/-! # Thermodynamic potentials -/

namespace PhysicsDegree.YearThree.ThermalPhysics.Chapter06

/-- Gibbs free energy from enthalpy equals Helmholtz free energy plus pV. -/
theorem gibbsFromHelmholtz (u p v t s : Rat) :
    (u+p*v)-t*s = (u-t*s)+p*v := by grind

end PhysicsDegree.YearThree.ThermalPhysics.Chapter06
