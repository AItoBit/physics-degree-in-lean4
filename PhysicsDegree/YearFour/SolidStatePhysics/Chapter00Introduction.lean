import Std

/-! # Introduction -/

namespace PhysicsDegree.YearFour.SolidStatePhysics.Chapter00

/-- Combining two samples with the same particle density preserves that density. -/
theorem extensiveCount (n₁ n₂ v₁ v₂ density : Rat)
    (h₁ : n₁ = density*v₁) (h₂ : n₂ = density*v₂) :
    n₁+n₂ = density*(v₁+v₂) := by grind

/-- Three independent lattice directions with two sites per cell
give a volume count independent of the order of replication. -/
theorem latticeSites (x y z : Nat) :
    x*(y*(2*z)) = 2*(x*y*z) := by grind

end PhysicsDegree.YearFour.SolidStatePhysics.Chapter00
