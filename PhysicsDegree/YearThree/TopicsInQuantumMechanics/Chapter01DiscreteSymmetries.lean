import Std

/-! # Discrete Symmetries -/

namespace PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter01

/-- Applying spatial parity twice restores a one-dimensional wave function. -/
theorem parityTwice {V : Type} (ψ : Int → V) :
    (fun x : Int => ψ (-(-x))) = ψ := by
  funext x
  simp

end PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter01
