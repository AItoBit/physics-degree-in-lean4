import Std

/-! # Thermodynamic potentials -/

namespace PhysicsDegree.YearThree.ThermalPhysics.Chapter06

/-- Gibbs free energy from enthalpy equals Helmholtz free energy plus pV. -/
theorem gibbsFromHelmholtz (u p v t s : Rat) :
    (u+p*v)-t*s = (u-t*s)+p*v := by grind

/-- At fixed temperature and pressure the Gibbs change separates into
internal energy, volume and entropy changes (chapter PDF p. 1). -/
theorem gibbsChange (u v s u' v' s' p t : Rat) :
    (u'+p*v'-t*s')-(u+p*v-t*s) = (u'-u)+p*(v'-v)-t*(s'-s) := by grind

end PhysicsDegree.YearThree.ThermalPhysics.Chapter06
