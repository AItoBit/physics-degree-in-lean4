import PhysicsDegree.YearOne.LinearAlgebra.Chapter04Determinants

/-! # Similarity -/

namespace PhysicsDegree.YearOne.LinearAlgebra.Chapter05

/-- Cyclicity of trace for two-by-two matrices, used in similarity invariance. -/
theorem cyclicTrace (a b c d e f g h : Rat) :
    (a*e+b*g)+(c*f+d*h)=(e*a+f*c)+(g*b+h*d) := by grind

/-- Conjugation by a unit upper triangular shear preserves determinant. -/
theorem shearConjugation (a b c d t : Rat)
    : (a+t*c)*(d-t*c)-c*(b+t*d-t*(a+t*c))=a*d-b*c := by grind

open PhysicsDegree.YearOne.LinearAlgebra.Chapter01
open PhysicsDegree.YearOne.LinearAlgebra.Chapter03
open PhysicsDegree.YearOne.LinearAlgebra.Chapter04

def traceOf (m : Matrix) := m.a + m.d
def characteristic (m : Matrix) (x : Rat) := x^2 - traceOf m*x + m.det
def shifted (m : Matrix) (x : Rat) : Matrix := ⟨m.a-x, m.b, m.c, m.d-x⟩
def IsEigenvalue (m : Matrix) (x : Rat) : Prop :=
  ∃ p : Point, p ≠ (0,0) ∧ m.act p = scale x p

theorem shiftedDet (m : Matrix) (x : Rat) : (shifted m x).det = characteristic m x := by
  simp only [shifted, characteristic, traceOf, Matrix.det]
  grind

theorem shiftedKernel (m : Matrix) (x : Rat) (p : Point) :
    (shifted m x).act p = (0,0) ↔ m.act p = scale x p := by
  simp only [Matrix.act, shifted, scale, Prod.mk.injEq]
  grind

/-- Rational eigenvalues are exactly the rational roots of the characteristic polynomial. -/
theorem eigenvalueCriterion (m : Matrix) (x : Rat) :
    IsEigenvalue m x ↔ characteristic m x = 0 := by
  rw [← shiftedDet]
  constructor
  · rintro ⟨p,hp,e⟩
    by_cases h : (shifted m x).det = 0
    · exact h
    · have hzero : (shifted m x).act (0,0) = (0,0) := by
        apply Prod.ext <;> simp only [Matrix.act] <;> grind
      exact False.elim (hp (nonsingularUnique _ h p (0,0)
        (((shiftedKernel m x p).mpr e).trans hzero.symm)))
  · intro h
    obtain ⟨p,hp,e⟩ := singularKernel _ h
    exact ⟨p,hp,(shiftedKernel m x p).mp e⟩

theorem cayleyHamilton (m : Matrix) (p : Point) :
    plus (m.act (m.act p)) (scale m.det p) = scale (traceOf m) (m.act p) := by
  apply Prod.ext <;> simp only [plus, scale, Matrix.act, Matrix.det, traceOf] <;> grind

theorem traceCyclic (a b : Matrix) : traceOf (multiply a b) = traceOf (multiply b a) :=
  cyclicTrace a.a a.b a.c a.d b.a b.b b.c b.d

theorem conjugateTrace (a s t : Matrix) (h : multiply t s = identityMatrix) :
    traceOf (multiply s (multiply a t)) = traceOf a := by
  rw [traceCyclic, multiplyAssoc, h, identityRight]

theorem conjugateDet (a s t : Matrix) (h : multiply t s = identityMatrix) :
    (multiply s (multiply a t)).det = a.det := by
  have inv : t.det*s.det=1 := by rw [← detMultiply,h,detIdentity]
  rw [detMultiply, detMultiply]
  grind

theorem conjugateSpectrum (a s t : Matrix) (h : multiply t s = identityMatrix) (x : Rat) :
    IsEigenvalue (multiply s (multiply a t)) x ↔ IsEigenvalue a x := by
  rw [eigenvalueCriterion, eigenvalueCriterion, characteristic, characteristic,
    conjugateTrace a s t h, conjugateDet a s t h]

end PhysicsDegree.YearOne.LinearAlgebra.Chapter05
