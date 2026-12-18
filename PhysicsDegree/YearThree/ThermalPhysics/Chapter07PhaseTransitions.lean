import Std

/-! # Phase transitions -/

namespace PhysicsDegree.YearThree.ThermalPhysics.Chapter07

/-- Equality of molar Gibbs energies gives the latent enthalpy at coexistence. -/
theorem coexistenceEnthalpy (h₁ h₂ t s₁ s₂ : Rat)
    (eq : h₁-t*s₁ = h₂-t*s₂) : h₂-h₁ = t*(s₂-s₁) := by grind

end PhysicsDegree.YearThree.ThermalPhysics.Chapter07
