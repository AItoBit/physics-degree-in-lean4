import PhysicsDegree.YearOne.LinearAlgebra.Chapter03MapsBetweenSpaces

/-! # Determinants -/

namespace PhysicsDegree.YearOne.LinearAlgebra.Chapter04

/-- The determinant of a product of two two-by-two matrices is multiplicative. -/
theorem determinantProduct (a b c d e f g h : Rat) :
    (a*e+b*g)*(c*f+d*h)-(a*f+b*h)*(c*e+d*g)=(a*d-b*c)*(e*h-f*g) := by grind

/-- Adding a multiple of the first row to the second preserves the determinant. -/
theorem rowReplacement (a b c d k : Rat)
    : a*(d+k*b)-b*(c+k*a)=a*d-b*c := by grind

open PhysicsDegree.YearOne.LinearAlgebra.Chapter01
open PhysicsDegree.YearOne.LinearAlgebra.Chapter03

theorem detMultiply (m n : Matrix) :
    (multiply m n).det = m.det * n.det :=
  determinantProduct m.a m.b m.c m.d n.a n.b n.c n.d

theorem detIdentity : identityMatrix.det = 1 := by
  simp only [Matrix.det, identityMatrix]
  grind

theorem detPower (m : Matrix) (n : Nat) : (power m n).det = m.det^n := by
  induction n with
  | zero => rw [power, detIdentity]; simp
  | succ n ih => rw [power, detMultiply, ih, Rat.pow_succ, Rat.mul_comm]

theorem singularProduct (m n : Matrix) :
    (multiply m n).det = 0 ↔ m.det = 0 ∨ n.det = 0 := by
  rw [detMultiply, Rat.mul_eq_zero]

theorem nonsingularFactors (m n : Matrix) :
    (multiply m n).det ≠ 0 ↔ m.det ≠ 0 ∧ n.det ≠ 0 := by
  rw [Ne, singularProduct]
  grind

theorem adjugateDet (m : Matrix) : m.adjugate.det = m.det := by
  simp only [Matrix.det, Matrix.adjugate]
  grind

end PhysicsDegree.YearOne.LinearAlgebra.Chapter04
