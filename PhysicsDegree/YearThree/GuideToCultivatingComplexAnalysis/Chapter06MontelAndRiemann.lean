import Std

/-! # Montel and Riemann -/

namespace PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter06

/-- Two bijective charts to the disk induce mutually inverse transition maps. -/
theorem chartTransition {U D : Type} (f g : U → D) (fi gi : D → U)
    (hf : ∀ z, f (fi z) = z) (hg : ∀ x, gi (g x) = x) (z : D) :
    f (gi (g (fi z))) = z := by rw [hg, hf]

end PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter06
