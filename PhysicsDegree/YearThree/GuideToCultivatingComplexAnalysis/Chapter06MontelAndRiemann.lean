import Std

/-! # Montel and Riemann -/

namespace PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter06

/-- Two bijective charts to the disk induce mutually inverse transition maps. -/
theorem chartTransition {U D : Type} (f g : U → D) (fi gi : D → U)
    (hf : ∀ z, f (fi z) = z) (hg : ∀ x, gi (g x) = x) (z : D) :
    f (gi (g (fi z))) = z := by rw [hg, hf]

/-- Composing a chart with the inverse of another gives an injective
transition when the required inverse laws hold (chapter PDF p. 9). -/
theorem transitionInjective {U D : Type} (f g : U → D) (fi gi : D → U)
    (hf : ∀ z, f (fi z) = z) (hg : ∀ x, gi (g x) = x)
    (x y : D) (e : g (fi x) = g (fi y)) : x = y := by
  calc
    x = f (gi (g (fi x))) := (chartTransition f g fi gi hf hg x).symm
    _ = f (gi (g (fi y))) := by rw [e]
    _ = y := chartTransition f g fi gi hf hg y

end PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter06
