import Std

/-! # Band Structure -/

namespace PhysicsDegree.YearFour.SolidStatePhysics.Chapter02

/-- A periodic band is invariant under any natural multiple of a reciprocal period. -/
theorem periodicBand (energy : Int → Rat) (period : Int)
    (h : ∀ k, energy (k + period) = energy k) (k : Int) (n : Nat) :
    energy (k + n*period) = energy k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have eq : k + ((n+1 : Nat) : Int)*period = k + (n : Int)*period + period := by grind
    rw [eq, h, ih]

/-- Chapter PDF p. 16. The determinant-one transfer matrix has a
reciprocal pair of roots when its characteristic polynomial factors. -/
theorem reciprocalRoots (a b trace : Rat)
    (factorization : ∀ x : Rat, (x-a)*(x-b) = x^2 - trace*x + 1) :
    a*b = 1 ∧ a+b = trace := by
  have h₀ := factorization 0
  have h₁ := factorization 1
  grind

/-! ## Transfer matrices for a chain of unit cells

The state is a pair of boundary data. Matrix entries are rational
and the transfer direction runs from left to right. -/

structure Transfer where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

def det (t : Transfer) := t.a*t.d - t.b*t.c

def applyCell (t : Transfer) (v : Rat × Rat) : Rat × Rat :=
  (t.a*v.1+t.b*v.2, t.c*v.1+t.d*v.2)

def signedArea (u v : Rat × Rat) := u.1*v.2 - u.2*v.1

/-- A cell rescales the oriented area by its determinant. -/
theorem areaFactor (t : Transfer) (u v : Rat × Rat) :
    signedArea (applyCell t u) (applyCell t v) = det t * signedArea u v := by
  simp only [signedArea, applyCell, det]
  grind

/-- The adjugate transfers data backwards for determinant-one cells. -/
def reverseCell (t : Transfer) : Transfer := ⟨t.d, -t.b, -t.c, t.a⟩

theorem reverseDet (t : Transfer) : det (reverseCell t) = det t := by
  simp only [det, reverseCell]
  grind

theorem reverseTwice (t : Transfer) : reverseCell (reverseCell t) = t := by
  cases t
  simp [reverseCell]

theorem undoCell (t : Transfer) (h : det t = 1) (v : Rat × Rat) :
    applyCell (reverseCell t) (applyCell t v) = v := by
  have hx : det t * v.1 = v.1 := by rw [h]; simp
  have hy : det t * v.2 = v.2 := by rw [h]; simp
  unfold det at hx hy
  apply Prod.ext <;> simp only [applyCell, reverseCell] <;> grind

/-- The propagation convention puts the first cell at the list head. -/
def propagate : List Transfer → Rat × Rat → Rat × Rat
  | [], v => v
  | t :: ts, v => propagate ts (applyCell t v)

/-- Joining chains corresponds to composing their transfer maps. -/
theorem chainAppend (xs ys : List Transfer) (v : Rat × Rat) :
    propagate (xs ++ ys) v = propagate ys (propagate xs v) := by
  induction xs generalizing v with
  | nil => rfl
  | cons t ts ih => simp only [List.cons_append, propagate, ih]

/-- Unimodular cells preserve the discrete Wronskian across a heterogeneous stack. -/
theorem stackArea (ts : List Transfer) (h : ∀ t ∈ ts, det t = 1)
    (u v : Rat × Rat) :
    signedArea (propagate ts u) (propagate ts v) = signedArea u v := by
  induction ts generalizing u v with
  | nil => rfl
  | cons t ts ih =>
    have ht := h t (by simp)
    have rest : ∀ s ∈ ts, det s = 1 := fun s hs => h s (by simp [hs])
    simp only [propagate, ih rest, areaFactor, ht, Rat.one_mul]

/-- The reverse path inverts each cell in reverse spatial order. -/
def backward : List Transfer → Rat × Rat → Rat × Rat
  | [], v => v
  | t :: ts, v => applyCell (reverseCell t) (backward ts v)

theorem undoStack (ts : List Transfer) (h : ∀ t ∈ ts, det t = 1) (v : Rat × Rat) :
    backward ts (propagate ts v) = v := by
  induction ts generalizing v with
  | nil => rfl
  | cons t ts ih =>
    have ht := h t (by simp)
    have rest : ∀ s ∈ ts, det s = 1 := fun s hs => h s (by simp [hs])
    rw [propagate, backward, ih rest, undoCell t ht]

theorem stackInjective (ts : List Transfer) (h : ∀ t ∈ ts, det t = 1) :
    Function.Injective (propagate ts) := by
  intro u v eq
  have recovered := congrArg (backward ts) eq
  rw [undoStack ts h, undoStack ts h] at recovered
  exact recovered

end PhysicsDegree.YearFour.SolidStatePhysics.Chapter02
