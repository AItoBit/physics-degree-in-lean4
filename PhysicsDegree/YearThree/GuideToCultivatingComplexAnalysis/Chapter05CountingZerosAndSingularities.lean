import Std

/-! # Counting Zeros and Singularities -/

namespace PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter05

/-- Once a local factorization has been established, its nonvanishing factor
introduces no additional zeros on a rational slice. -/
theorem simpleZero (x a unit : Rat) (hu : unit ≠ 0) :
    (x-a)*unit = 0 ↔ x = a := by
  rw [Rat.mul_eq_zero]
  grind

/-- Two simple local factors at the same point yield a quadratic
factor with nonvanishing coefficient (multiplicity, chapter PDF p. 1). -/
theorem doubleFactor (x a u v : Rat) (hu : u ≠ 0) (hv : v ≠ 0) :
    ((x-a)*u)*((x-a)*v) = (x-a)^2*(u*v) ∧ u*v ≠ 0 := by
  constructor
  · grind
  · intro h
    exact hv ((Rat.mul_eq_zero.mp h).resolve_left hu)

/-- Polynomial on the rational axis, coefficients in ascending order. -/
def evaluate : List Rat → Rat → Rat
  | [], _ => 0
  | a :: cs, x => a + x * evaluate cs x

/-- Divided difference computed without division. This recurrence
also defines its diagonal value at a repeated argument. -/
def dividedDifference : List Rat → Rat → Rat → Rat
  | [], _, _ => 0
  | _ :: cs, x, y => evaluate cs y + x * dividedDifference cs x y

/-- Formal derivative evaluated by a simultaneous Horner recurrence. -/
def derivativeAt : List Rat → Rat → Rat
  | [], _ => 0
  | _ :: cs, x => evaluate cs x + x * derivativeAt cs x

theorem differenceFactorization (cs : List Rat) (x y : Rat) :
    evaluate cs x - evaluate cs y = (x-y)*dividedDifference cs x y := by
  induction cs with
  | nil => simp only [evaluate, dividedDifference]; grind
  | cons a cs ih =>
    simp only [evaluate, dividedDifference]
    calc
      _ = (x-y)*evaluate cs y + x*(evaluate cs x - evaluate cs y) := by grind
      _ = _ := by rw [ih]; grind

theorem diagonalDifference (cs : List Rat) (x : Rat) :
    dividedDifference cs x x = derivativeAt cs x := by
  induction cs with
  | nil => rfl
  | cons a cs ih => rw [dividedDifference, derivativeAt, ih]

theorem rootFactor (cs : List Rat) (a : Rat) (root : evaluate cs a = 0)
    (x : Rat) : evaluate cs x = (x-a)*dividedDifference cs x a := by
  have h := differenceFactorization cs x a
  rw [root] at h
  grind

/-- Every distinct root survives removal of one linear factor. -/
theorem deflatedRoot (cs : List Rat) (a b : Rat) (ha : evaluate cs a = 0)
    (hb : evaluate cs b = 0) (hne : a ≠ b) :
    dividedDifference cs b a = 0 := by
  have h := rootFactor cs a ha b
  rw [hb] at h
  have nz : b-a ≠ 0 := by grind
  exact (Rat.mul_eq_zero.mp h.symm).resolve_left nz

theorem symmetricDifference (cs : List Rat) (x y : Rat) :
    dividedDifference cs x y = dividedDifference cs y x := by
  by_cases e : x = y
  · rw [e]
  have h : (x-y)*(dividedDifference cs x y - dividedDifference cs y x) = 0 := by
    calc
      _ = (x-y)*dividedDifference cs x y + (y-x)*dividedDifference cs y x := by grind
      _ = _ := by rw [← differenceFactorization, ← differenceFactorization]; grind
  have nz : x-y ≠ 0 := by grind
  have z := (Rat.mul_eq_zero.mp h).resolve_left nz
  grind

/-- Remainder quotient after removing the constant and linear terms
in the expansion about a. -/
def secondDifference : List Rat → Rat → Rat → Rat
  | [], _, _ => 0
  | _ :: cs, x, a => derivativeAt cs a + x*secondDifference cs x a

theorem slopeFactor (cs : List Rat) (x a : Rat) :
    dividedDifference cs x a - derivativeAt cs a = (x-a)*secondDifference cs x a := by
  induction cs with
  | nil => simp only [dividedDifference, derivativeAt, secondDifference]; grind
  | cons c cs ih =>
    simp only [dividedDifference, derivativeAt, secondDifference]
    calc
      _ = (x-a)*derivativeAt cs a + x*(dividedDifference cs x a - derivativeAt cs a) := by grind
      _ = _ := by rw [ih]; grind

/-- Exact first-order Taylor formula with polynomial remainder. -/
theorem taylorRemainder (cs : List Rat) (x a : Rat) :
    evaluate cs x - evaluate cs a - (x-a)*derivativeAt cs a =
      (x-a)^2 * secondDifference cs x a := by
  rw [differenceFactorization]
  calc
    _ = (x-a)*(dividedDifference cs x a - derivativeAt cs a) := by grind
    _ = _ := by rw [slopeFactor]; grind

theorem repeatedRoot (cs : List Rat) (a : Rat) (ha : evaluate cs a = 0)
    (hd : derivativeAt cs a = 0) (x : Rat) :
    evaluate cs x = (x-a)^2 * secondDifference cs x a := by
  have h := taylorRemainder cs x a
  rw [ha, hd] at h
  grind

end PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter05
