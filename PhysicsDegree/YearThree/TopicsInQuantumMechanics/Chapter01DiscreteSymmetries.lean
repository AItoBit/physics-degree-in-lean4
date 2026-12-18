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

/-- Rational amplitudes sampled on a symmetric integer lattice. -/
abbrev Wave := Int → Rat

def reflect (ψ : Wave) : Wave := fun x => ψ (-x)
def symmetricPart (ψ : Wave) : Wave := fun x => ψ x + ψ (-x)
def antisymmetricPart (ψ : Wave) : Wave := fun x => ψ x - ψ (-x)

def evenWave (ψ : Wave) : Prop := ∀ x, ψ (-x) = ψ x
def oddWave (ψ : Wave) : Prop := ∀ x, ψ (-x) = -(ψ x)

theorem symmetricEven (ψ : Wave) : evenWave (symmetricPart ψ) := by
  intro x
  simp only [symmetricPart, Int.neg_neg]
  grind

theorem antisymmetricOdd (ψ : Wave) : oddWave (antisymmetricPart ψ) :=
  oddProjection ψ

/-- The projections are doubled to avoid division by two. -/
theorem parityDecomposition (ψ : Wave) (x : Int) :
    symmetricPart ψ x + antisymmetricPart ψ x = 2*ψ x := by
  simp only [symmetricPart, antisymmetricPart]
  grind

theorem oddAtOrigin (ψ : Wave) (h : oddWave ψ) : ψ 0 = 0 := by
  have hz := h 0
  have neg : -(0 : Int) = 0 := by decide
  rw [neg] at hz
  grind

theorem disjointParity (ψ : Wave) (he : evenWave ψ) (ho : oddWave ψ) :
    ψ = fun _ => 0 := by
  funext x
  have e := he x
  have o := ho x
  grind

theorem uniqueDecomposition (a b c d : Wave) (ha : evenWave a) (hb : oddWave b)
    (hc : evenWave c) (hd : oddWave d) (eq : ∀ x, a x + b x = c x + d x) :
    a = c ∧ b = d := by
  have point : ∀ x, a x = c x ∧ b x = d x := by
    intro x
    have forward := eq x
    have backward := eq (-x)
    rw [ha x, hb x, hc x, hd x] at backward
    grind
  exact ⟨funext (fun x => (point x).1), funext (fun x => (point x).2)⟩

/-- Sum of a pointwise product on the symmetric interval from -n to n. -/
def latticeOverlap (ψ φ : Wave) : Nat → Rat
  | 0 => ψ 0 * φ 0
  | n+1 => latticeOverlap ψ φ n + ψ (Int.ofNat (n+1))*φ (Int.ofNat (n+1))
      + ψ (-(Int.ofNat (n+1)))*φ (-(Int.ofNat (n+1)))

theorem oppositeParityOrthogonal (ψ φ : Wave) (he : evenWave ψ)
    (ho : oddWave φ) (n : Nat) : latticeOverlap ψ φ n = 0 := by
  induction n with
  | zero => rw [latticeOverlap, oddAtOrigin φ ho]; grind
  | succ n ih =>
    rw [latticeOverlap, ih, he (Int.ofNat (n+1)), ho (Int.ofNat (n+1))]
    grind

theorem parityComponentsOrthogonal (ψ : Wave) (n : Nat) :
    latticeOverlap (symmetricPart ψ) (antisymmetricPart ψ) n = 0 :=
  oppositeParityOrthogonal _ _ (symmetricEven ψ) (antisymmetricOdd ψ) n

/-- An operation commuting with reflection maps even states to even states. -/
theorem commutingPreservesEven (op : Wave → Wave)
    (commute : ∀ ψ, reflect (op ψ) = op (reflect ψ))
    (ψ : Wave) (he : evenWave ψ) : evenWave (op ψ) := by
  have fixed : reflect ψ = ψ := funext he
  have result := commute ψ
  rw [fixed] at result
  exact fun x => congrFun result x

end PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter01
