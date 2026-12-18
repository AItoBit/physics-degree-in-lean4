import Std

/-! # Introduction -/

namespace PhysicsDegree.YearFour.SolidStatePhysics.Chapter00

/-- Combining two samples with the same particle density preserves that density. -/
theorem extensiveCount (n₁ n₂ v₁ v₂ density : Rat)
    (h₁ : n₁ = density*v₁) (h₂ : n₂ = density*v₂) :
    n₁+n₂ = density*(v₁+v₂) := by grind

end PhysicsDegree.YearFour.SolidStatePhysics.Chapter00
