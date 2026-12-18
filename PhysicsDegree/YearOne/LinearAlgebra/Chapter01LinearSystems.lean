import Std

/-! # Linear Systems -/

namespace PhysicsDegree.YearOne.LinearAlgebra.Chapter01

/-- Eliminate the second variable from two simultaneous equations. -/
theorem eliminateVariable (a b c d x y u v : Rat) (h : a*x+b*y=u) (k : c*x+d*y=v) : (a*d-b*c)*x=d*u-b*v := by grind

/-- A nonzero determinant forces two solutions of a planar system to agree in their first coordinate. -/
theorem uniqueFirstCoordinate (a b c d x y u v : Rat)
    (hd : a*d-b*c ≠ 0) (h : a*x+b*y=a*u+b*v) (k : c*x+d*y=c*u+d*v) : x=u := by
  have hz : (a*d-b*c)*(x-u)=0 := by grind
  have he := (Rat.mul_eq_zero.mp hz).resolve_left hd
  grind

/-- A two-equation system in two unknowns. The right hand side is supplied
    separately so that homogeneous and inhomogeneous systems share the map. -/
structure Matrix where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

abbrev Point := Rat × Rat

def Matrix.act (m : Matrix) (p : Point) : Point :=
  (m.a*p.1+m.b*p.2, m.c*p.1+m.d*p.2)

def Matrix.det (m : Matrix) := m.a*m.d-m.b*m.c

def Matrix.adjugate (m : Matrix) : Matrix := ⟨m.d,-m.b,-m.c,m.a⟩

def scale (k : Rat) (p : Point) : Point := (k*p.1,k*p.2)
def plus (p q : Point) : Point := (p.1+q.1,p.2+q.2)

theorem actionAdd (m : Matrix) (p q : Point) :
    m.act (plus p q) = plus (m.act p) (m.act q) := by
  apply Prod.ext <;> simp only [Matrix.act, plus] <;> grind

theorem actionScale (m : Matrix) (k : Rat) (p : Point) :
    m.act (scale k p) = scale k (m.act p) := by
  apply Prod.ext <;> simp only [Matrix.act, scale] <;> grind

theorem adjugateLeft (m : Matrix) (p : Point) :
    m.adjugate.act (m.act p) = scale m.det p := by
  apply Prod.ext <;> simp only [Matrix.adjugate, Matrix.act, scale, Matrix.det] <;> grind

theorem adjugateRight (m : Matrix) (p : Point) :
    m.act (m.adjugate.act p) = scale m.det p := by
  apply Prod.ext <;> simp only [Matrix.adjugate, Matrix.act, scale, Matrix.det] <;> grind

theorem inverseScale (k : Rat) (hk : k ≠ 0) (p : Point) :
    scale (1/k) (scale k p) = p := by
  have h : (1/k)*k = 1 := Rat.div_mul_cancel hk
  apply Prod.ext <;> simp only [scale] <;> grind

/-- Cramer's rule, with the nonzero determinant required in both correctness lemmas. -/
def Matrix.solve (m : Matrix) (y : Point) : Point :=
  scale (1/m.det) (m.adjugate.act y)

theorem solveCorrect (m : Matrix) (h : m.det ≠ 0) (y : Point) :
    m.act (m.solve y) = y := by
  rw [Matrix.solve, actionScale, adjugateRight, inverseScale _ h]

theorem solveRecovers (m : Matrix) (h : m.det ≠ 0) (p : Point) :
    m.solve (m.act p) = p := by
  rw [Matrix.solve, adjugateLeft, inverseScale _ h]

theorem nonsingularUnique (m : Matrix) (h : m.det ≠ 0) (p q : Point)
    (he : m.act p = m.act q) : p = q := by
  calc
    p = m.solve (m.act p) := (solveRecovers m h p).symm
    _ = m.solve (m.act q) := by rw [he]
    _ = q := solveRecovers m h q

/-- Every singular matrix admits a nonzero null vector, even if its first
    or both rows vanish. -/
theorem singularKernel (m : Matrix) (h : m.det = 0) :
    ∃ p : Point, p ≠ (0,0) ∧ m.act p = (0,0) := by
  unfold Matrix.det at h
  by_cases first : m.a = 0 ∧ m.b = 0
  · by_cases second : m.c = 0 ∧ m.d = 0
    · refine ⟨(1,0), ?_, ?_⟩
      · intro he
        have h1 : (1 : Rat) = 0 := congrArg Prod.fst he
        grind
      · apply Prod.ext <;> simp only [Matrix.act] <;> grind
    · refine ⟨(m.d,-m.c), ?_, ?_⟩
      · intro he
        have hd : m.d = 0 := congrArg Prod.fst he
        have hc : -m.c = 0 := congrArg Prod.snd he
        grind
      · apply Prod.ext <;> simp only [Matrix.act] <;> grind
  · refine ⟨(m.b,-m.a), ?_, ?_⟩
    · intro he
      have hb : m.b = 0 := congrArg Prod.fst he
      have ha : -m.a = 0 := congrArg Prod.snd he
      grind
    · apply Prod.ext <;> simp only [Matrix.act] <;> grind

theorem singularAlternative (m : Matrix) (h : m.det = 0) (p : Point) :
    ∃ q : Point, q ≠ p ∧ m.act q = m.act p := by
  obtain ⟨v,hv,he⟩ := singularKernel m h
  refine ⟨plus p v, ?_, ?_⟩
  · intro equality
    have hx : p.1 + v.1 = p.1 := congrArg Prod.fst equality
    have hy : p.2 + v.2 = p.2 := congrArg Prod.snd equality
    apply hv
    apply Prod.ext <;> simp only <;> grind
  · rw [actionAdd, he]
    apply Prod.ext <;> simp only [plus] <;> grind

theorem determinantCriterion (m : Matrix) :
    (∀ p q : Point, m.act p = m.act q → p = q) ↔ m.det ≠ 0 := by
  constructor
  · intro inj hz
    obtain ⟨q,hq,he⟩ := singularAlternative m hz (0,0)
    exact hq (inj q (0,0) he)
  · exact nonsingularUnique m

end PhysicsDegree.YearOne.LinearAlgebra.Chapter01
