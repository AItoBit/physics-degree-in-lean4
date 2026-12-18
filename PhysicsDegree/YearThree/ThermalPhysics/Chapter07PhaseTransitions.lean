import Std

/-! # Phase transitions -/

namespace PhysicsDegree.YearThree.ThermalPhysics.Chapter07

/-- Equality of molar Gibbs energies gives the latent enthalpy at coexistence. -/
theorem coexistenceEnthalpy (h₁ h₂ t s₁ s₂ : Rat)
    (eq : h₁-t*s₁ = h₂-t*s₂) : h₂-h₁ = t*(s₂-s₁) := by grind

/-- At nonzero transition temperature, coexistence with vanishing
latent enthalpy forces equal molar entropies (chapter PDF p. 1). -/
theorem noLatentHeat (h t a b : Rat) (nz : t ≠ 0)
    (eq : h-t*a = h-t*b) : a = b := by
  have prod : t*(a-b) = 0 := by grind
  have hz := (Rat.mul_eq_zero.mp prod).resolve_left nz
  grind

end PhysicsDegree.YearThree.ThermalPhysics.Chapter07
