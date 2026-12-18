import Std

/-! # Discrete Symmetries -/

namespace PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter01

/-- Applying spatial parity twice restores a one-dimensional wave function. -/
theorem parityTwice {V : Type} (ψ : Int → V) :
    (fun x : Int => ψ (-(-x))) = ψ := by
  funext x
  simp

/-- Spatial reflection negates the odd part of a wave function
(here doubled, chapter PDF p. 1). -/
theorem oddProjection (ψ : Int → Rat) (x : Int) :
    ψ (-x) - ψ (-(-x)) = -(ψ x - ψ (-x)) := by
  simp only [Int.neg_neg]
  grind

end PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter01
