import Std

/-! # Analytic Continuation -/

namespace PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter10

/-- Reflection by conjugation agrees with the original function at a fixed
point where the function value is also fixed. -/
theorem reflectionBoundary {Z : Type} (conj f : Z → Z) (x : Z)
    (hx : conj x = x) (hf : conj (f x) = f x) :
    conj (f (conj x)) = f x := by rw [hx, hf]

/-- Reflection of functions by conjugation is itself an involution
(Schwarz reflection, chapter PDF p. 1). -/
theorem reflectionInvolution {Z : Type} (conj f : Z → Z)
    (inv : ∀ x, conj (conj x) = x) :
    (fun x => conj (conj (f (conj (conj x))))) = f := by
  funext x
  rw [inv, inv]

end PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter10
