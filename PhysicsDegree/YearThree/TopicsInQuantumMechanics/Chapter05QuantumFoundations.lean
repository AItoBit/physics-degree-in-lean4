import Std

/-! # Quantum Foundations -/

namespace PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter05

/-- A deterministic local assignment of four binary outcomes has CHSH value ±2. -/
theorem deterministicCHSH (a b c d : Int)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    a*(c+d) + b*(c-d) = 2 ∨ a*(c+d) + b*(c-d) = -2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> decide

/-- A predetermined assignment of outcomes for both settings on each side. -/
structure Assignment where
  a : Int
  b : Int
  c : Int
  d : Int
  ha : a = 1 ∨ a = -1
  hb : b = 1 ∨ b = -1
  hc : c = 1 ∨ c = -1
  hd : d = 1 ∨ d = -1

def score (s : Assignment) : Int :=
  s.a*(s.c+s.d) + s.b*(s.c-s.d)

/-- A finite ensemble obeys both CHSH bounds, without dividing by the sample size. -/
theorem ensembleCHSH (samples : List Assignment) :
    -2 * (samples.length : Int) ≤ (samples.map score).sum ∧
    (samples.map score).sum ≤ 2 * (samples.length : Int) := by
  induction samples with
  | nil => decide
  | cons s rest ih =>
    have h : score s = 2 ∨ score s = -2 :=
      deterministicCHSH s.a s.b s.c s.d s.ha s.hb s.hc s.hd
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- Two deterministic local assignments obey the CHSH bound also
after averaging, with denominators cleared (Bell, chapter PDF p. 4). -/
theorem twoSampleBound (x y : Int) (hx : x = 2 ∨ x = -2)
    (hy : y = 2 ∨ y = -2) : -4 ≤ x+y ∧ x+y ≤ 4 := by omega

/-- Section 5.1.3, PDF p. 8. A deterministic local ensemble admits no
    observed mean above two, after cross multiplication by its size. -/
theorem incompatibleCorrelation (observed : Int) (n : Nat)
    (violation : 2*(n : Int) < observed) :
    ¬ ∃ xs : List Assignment, xs.length = n ∧ (xs.map score).sum = observed := by
  rintro ⟨xs, hl, hs⟩
  have bound := (ensembleCHSH xs).2
  rw [hl, hs] at bound
  omega

/-- Two independent ensembles may be pooled without exceeding either bound. -/
theorem pooledCHSH (xs ys : List Assignment) :
    -2*((xs.length : Int) + (ys.length : Int)) ≤
      (xs.map score).sum + (ys.map score).sum ∧
    (xs.map score).sum + (ys.map score).sum ≤
      2*((xs.length : Int) + (ys.length : Int)) := by
  have a := ensembleCHSH xs
  have b := ensembleCHSH ys
  omega

end PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter05
