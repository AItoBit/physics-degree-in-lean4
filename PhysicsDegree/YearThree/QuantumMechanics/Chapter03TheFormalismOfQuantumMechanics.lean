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

/-- Distinct eigenvalues of a symmetric operator force the inner product
of their eigenvectors to vanish, using the two matrix elements
(eigenstates, chapter PDF p. 6). -/
theorem distinctEigenvalues (a b overlap left right : Rat)
    (symmetry : left = right) (ha : left = a*overlap)
    (hb : right = b*overlap) (distinct : a ≠ b) : overlap = 0 := by
  have prod : (a-b)*overlap = 0 := by grind
  have nonzero : a-b ≠ 0 := by grind
  exact (Rat.mul_eq_zero.mp prod).resolve_left nonzero

end PhysicsDegree.YearThree.QuantumMechanics.Chapter03
