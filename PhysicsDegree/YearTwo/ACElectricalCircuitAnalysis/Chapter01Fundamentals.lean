import Std

/-! # Fundamentals -/

namespace PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter01

def quarterTurn (z : Rat × Rat) : Rat × Rat := (-z.2, z.1)

/-- Phasor multiplication by the imaginary unit twice reverses sign. -/
theorem doubleQuarterTurn (x y : Rat) :
    quarterTurn (quarterTurn (x,y)) = (-x, -y) := rfl

/-- A quarter turn preserves squared phasor magnitude. (Topic reference, chapter PDF p. 1.) -/
theorem turnPreservesNorm (x y : Rat) :
    (quarterTurn (x,y)).1^2 + (quarterTurn (x,y)).2^2 = x^2 + y^2 := by simp only [quarterTurn]; grind

/-- Multiplication of rectangular phasors. -/
def product (a b : Rat × Rat) : Rat × Rat :=
  (a.1*b.1 - a.2*b.2, a.1*b.2 + a.2*b.1)

def magnitudeSq (a : Rat × Rat) : Rat := a.1^2 + a.2^2

theorem productAssoc (a b c : Rat × Rat) :
    product (product a b) c = product a (product b c) := by
  apply Prod.ext <;> simp only [product] <;> grind

theorem productMagnitude (a b : Rat × Rat) :
    magnitudeSq (product a b) = magnitudeSq a * magnitudeSq b := by
  simp only [magnitudeSq, product]
  grind

theorem productQuarterTurn (a : Rat × Rat) :
    product (0,1) a = quarterTurn a := by
  apply Prod.ext <;> simp only [quarterTurn, product] <;> grind

/-- Cascaded phasor multipliers acting on a load phasor, rightmost first. -/
def cascade (load : Rat × Rat) : List (Rat × Rat) → Rat × Rat
  | [] => load
  | z :: zs => product z (cascade load zs)

theorem cascadeAppend (a b : List (Rat × Rat)) (x : Rat × Rat) :
    cascade x (a ++ b) = cascade (cascade x b) a := by
  induction a with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.cons_append, cascade, ih]

theorem cascadeFactor (a : List (Rat × Rat)) (x : Rat × Rat) :
    cascade x a = product (cascade (1,0) a) x := by
  induction a with
  | nil =>
    apply Prod.ext <;> simp only [cascade, product] <;> grind
  | cons z zs ih =>
    simp only [cascade, ih, productAssoc]

theorem losslessCascade (a : List (Rat × Rat)) (x : Rat × Rat)
    (h : ∀ z ∈ a, magnitudeSq z = 1) :
    magnitudeSq (cascade x a) = magnitudeSq x := by
  induction a with
  | nil => rfl
  | cons z zs ih =>
    have hz := h z (by simp)
    have ht := ih (fun w hw => h w (by simp [hw]))
    rw [cascade, productMagnitude, hz, ht]
    grind

end PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter01
