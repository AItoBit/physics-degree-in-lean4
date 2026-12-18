import Std

/-! # The Formalism of Quantum Mechanics -/

namespace PhysicsDegree.YearThree.QuantumMechanics.Chapter03

/-- Commuting operators preserve each other's eigenvectors up to a possible
zero image, provided the second operator respects scalar multiplication. -/
theorem invariantEigenspace {V : Type} (A B scale : V → V)
    (commute : ∀ x, A (B x) = B (A x))
    (linear : ∀ x, B (scale x) = scale (B x))
    (v : V) (eigen : A v = scale v) :
    A (B v) = scale (B v) := by rw [commute, eigen, linear]

end PhysicsDegree.YearThree.QuantumMechanics.Chapter03
