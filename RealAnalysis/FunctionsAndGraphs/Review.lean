import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped Real
noncomputable section
namespace PhysicsDegree.Calculus.Review

/-! ## Calculus Volume 1, §1.1. Review of functions (chapter PDF pp. 2–29)

Natural domains are kept explicit. In particular, Lean's totalized division
and square root must never add a point to a graph. A range statement is
bidirectional and includes an input witness for each proposed output.
-/

def Attained (D : ℝ → Prop) (f : ℝ → ℝ) (y : ℝ) : Prop :=
  ∃ x, D x ∧ f x = y

def VerticalTest (R : ℝ → ℝ → Prop) : Prop :=
  ∀ x y z, R x y → R x z → y = z

theorem functionGraph (D : ℝ → Prop) (f : ℝ → ℝ) :
    VerticalTest (fun x y => D x ∧ y = f x) := by
  intro x y z hy hz
  exact hy.2.trans hz.2.symm

theorem piecewiseEvaluation :
    let f := fun x : ℝ => if 2 ≤ x then 3*x+1 else x^2
    f 5 = 16 ∧ f (-1) = 1 := by norm_num

theorem example1 (a h : ℝ) :
    let f := fun x : ℝ => 3*x^2+2*x-1
    f (-2) = 7 ∧ f (Real.sqrt 2) = 5+2*Real.sqrt 2 ∧
    f (a+h) = 3*a^2+6*a*h+3*h^2+2*a+2*h-1 := by
  dsimp only
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨by norm_num, by ring, by ring⟩

theorem checkpoint1 (a h : ℝ) :
    let f := fun x : ℝ => x^2-3*x+5
    f 1 = 3 ∧ f (a+h) = a^2+2*a*h+h^2-3*a-3*h+5 := by
  exact ⟨by norm_num, by ring⟩

theorem shiftedReciprocal (c y : ℝ) :
    Attained (fun x => x ≠ c) (fun x => 3/(x-c)) y ↔ y ≠ 0 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact div_ne_zero (by norm_num) (sub_ne_zero.mpr hx)
  · intro hy
    refine ⟨3/y+c, ?_, ?_⟩
    · have h := div_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hy
      intro hx
      exact h (by linarith)
    · dsimp only; rw [add_sub_cancel_right]
      field_simp

theorem example2 (x y : ℝ) :
    ((∃ t : ℝ, (t-4)^2+5 = y) ↔ 5 ≤ y) ∧
    (0 ≤ 3*x+2 ↔ -2/3 ≤ x) ∧
    (Attained (fun t => -2/3 ≤ t) (fun t => Real.sqrt (3*t+2)-1) y ↔ -1 ≤ y) ∧
    (x-2 ≠ 0 ↔ x ≠ 2) ∧
    (Attained (fun t => t ≠ 2) (fun t => 3/(t-2)) y ↔ y ≠ 0) := by
  refine ⟨?_, by constructor <;> intro h <;> linarith, ?_, sub_ne_zero, shiftedReciprocal 2 y⟩
  · constructor
    · rintro ⟨t,rfl⟩
      linarith [sq_nonneg (t-4)]
    · intro h
      exact ⟨Real.sqrt (y-5)+4, by
        rw [add_sub_cancel_right, Real.sq_sqrt (by linarith : 0 ≤ y-5)]; ring⟩
  · constructor
    · rintro ⟨t,_,rfl⟩
      linarith [Real.sqrt_nonneg (3*t+2)]
    · intro h
      refine ⟨((y+1)^2-2)/3, by nlinarith [sq_nonneg (y+1)], ?_⟩
      dsimp only; rw [show 3*(((y+1)^2-2)/3)+2 = (y+1)^2 by ring, Real.sqrt_sq (by linarith : 0 ≤ y+1)]
      ring

theorem checkpoint2 (x y : ℝ) :
    (0 ≤ 4-2*x ↔ x ≤ 2) ∧
    (Attained (fun t => t ≤ 2) (fun t => Real.sqrt (4-2*t)+5) y ↔ 5 ≤ y) := by
  refine ⟨by constructor <;> intro h <;> linarith, ?_⟩
  constructor
  · rintro ⟨t,_,rfl⟩
    linarith [Real.sqrt_nonneg (4-2*t)]
  · intro h
    refine ⟨(4-(y-5)^2)/2, by nlinarith [sq_nonneg (y-5)], ?_⟩
    dsimp only; rw [show 4-2*((4-(y-5)^2)/2) = (y-5)^2 by ring, Real.sqrt_sq (sub_nonneg.mpr h)]
    ring

/-- Table 1.1 in chronological order, degrees Fahrenheit. -/
def temperatures : List Nat :=
  [58,54,53,52,52,55,60,64,72,75,78,80,84,85,85,83,82,80,77,74,69,65,60,58]

theorem temperatureExtrema :
    temperatures.length = 24 ∧ temperatures[3]? = some 52 ∧ temperatures[4]? = some 52 ∧
    temperatures[13]? = some 85 ∧ temperatures[14]? = some 85 ∧
    temperatures.all (fun t => decide (52 ≤ t ∧ t ≤ 85)) = true := by decide

theorem example3 (x : ℝ) :
    (-4*x+2 = 0 ↔ x = 1/2) ∧ (-4 : ℝ)*0+2 = 2 ∧
    StrictAnti (fun t : ℝ => -4*t+2) := by
  refine ⟨by constructor <;> intro h <;> linarith, by norm_num, ?_⟩
  intro a b h
  linarith

theorem example4 (x : ℝ) :
    (0 ≤ x+3 ↔ -3 ≤ x) ∧ 0 < Real.sqrt (x+3)+1 ∧
    ([0,-3,-2,1] : List ℝ).map (fun t => Real.sqrt (t+3)+1) =
      [Real.sqrt 3+1,1,2,3] := by
  refine ⟨by constructor <;> intro h <;> linarith, by positivity, ?_⟩
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [h4]

theorem checkpoint3 (x : ℝ) :
    x^3-5*x^2+6*x = 0 ↔ x = 0 ∨ x = 2 ∨ x = 3 := by
  rw [show x^3-5*x^2+6*x = x*((x-2)*(x-3)) by ring]
  simp [mul_eq_zero, sub_eq_zero]

theorem example5 (t : ℝ) (ht : 0 ≤ t) :
    ([0,0.5,1,1.5,2,2.5] : List ℝ).map (fun s => -16*s^2+100) = [100,96,84,64,36,0] ∧
    (0 ≤ -16*t^2+100 ↔ t ≤ 2.5) ∧ (-16*t^2+100 = 0 ↔ t = 2.5) ∧
    StrictAntiOn (fun s : ℝ => -16*s^2+100) (Set.Icc 0 2.5) := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> nlinarith
  · constructor <;> intro h <;> nlinarith
  · intro x hx y _ hxy
    nlinarith [hx.1]

def Operations (f g : ℝ → ℝ) (x sum diff prod : ℝ) (Q : Prop) (quot : ℝ) : Prop :=
  f x + g x = sum ∧ f x - g x = diff ∧ f x * g x = prod ∧
  (g x ≠ 0 ↔ Q) ∧ (Q → f x / g x = quot)

theorem example6 (x : ℝ) :
    Operations (fun t => 2*t-3) (fun t => t^2-1) x (x^2+2*x-4)
      (-x^2+2*x-2) (2*x^3-3*x^2-2*x+3) (x ≠ 1 ∧ x ≠ -1) ((2*x-3)/(x^2-1)) := by
  refine ⟨by ring, by ring, by ring, ?_, fun _ => rfl⟩
  change x^2-1 ≠ 0 ↔ _
  rw [show x^2-1=(x-1)*(x-(-1)) by ring, mul_ne_zero_iff, sub_ne_zero, sub_ne_zero]

theorem checkpoint4 (x : ℝ) :
    (2*x-5 ≠ 0 ↔ x ≠ 5/2) ∧
    ((fun t : ℝ => t^2+3) x)/((fun t => 2*t-5) x) = (x^2+3)/(2*x-5) := by
  exact ⟨not_congr (by constructor <;> intro h <;> linarith), rfl⟩

theorem example7 (y : ℝ) :
    ((∃ x : ℝ, 1/(x^2+1) = y) ↔ 0 < y ∧ y ≤ 1) ∧
    (Attained (fun x => x ≠ 0) (fun x => (1/x)^2+1) y ↔ 1 < y) ∧
    ([4,-1/2] : List ℝ).map (fun x => 1/(x^2+1)) = [1/17,4/5] ∧
    ([4,-1/2] : List ℝ).map (fun x => (1/x)^2+1) = [17/16,5] := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · constructor
    · rintro ⟨x,rfl⟩
      exact ⟨by positivity, (div_le_iff₀ (by positivity : 0 < x^2+1)).mpr (by nlinarith)⟩
    · rintro ⟨hp,hu⟩
      have h : 0 ≤ 1/y-1 := sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by linarith))
      refine ⟨Real.sqrt (1/y-1), ?_⟩
      rw [Real.sq_sqrt h, sub_add_cancel]
      field_simp
  · constructor
    · rintro ⟨x,hx,rfl⟩
      have h := sq_pos_of_ne_zero (div_ne_zero (one_ne_zero : (1 : ℝ) ≠ 0) hx)
      linarith
    · intro h
      have hp := Real.sqrt_pos.mpr (sub_pos.mpr h)
      refine ⟨1/Real.sqrt (y-1), by positivity, ?_⟩
      dsimp only; rw [one_div, one_div, inv_inv, Real.sq_sqrt (sub_pos.mpr h).le]
      ring

theorem checkpoint5 (x : ℝ) (hx : 0 ≤ x) :
    ((fun t => 2-5*t) ∘ Real.sqrt) x = 2-5*Real.sqrt x ∧ (Real.sqrt x)^2=x :=
  ⟨rfl, Real.sq_sqrt hx⟩

def inputRows : List Int := [-3,-2,-1,0,1,2,3,4]

def tableF : List (Int × Int) :=
  [(-3,0),(-2,4),(-1,2),(0,4),(1,-2),(2,0),(3,-2),(4,4)]

def tableG : List (Int × Int) := [(-4,1),(-2,0),(0,3),(2,0),(4,5)]

/-- The Option lookup displays any undefined composite entry as none. -/
def compositeLookup (g : List (Int × Int)) (x : Int) : Option Int :=
  (tableF.lookup x).bind (fun y => g.lookup y)

theorem example8 :
    inputRows.map (compositeLookup tableG) =
      [some 3,some 5,some 0,some 5,some 0,some 3,some 0,some 5] ∧
    inputRows.map (compositeLookup tableF) =
      [some 4,some 4,some 0,some 4,some 4,some 4,some 4,some 4] := by decide

theorem example9 (x : ℝ) : (1-0.15)*((1-0.20)*x) = 0.68*x := by ring

theorem checkpoint6 (x : ℝ) : (1-0.30)*((1-0.10)*x) = 0.63*x := by ring

def Neither (f : ℝ → ℝ) : Prop :=
  (¬ ∀ x, f (-x) = f x) ∧ (¬ ∀ x, f (-x) = -f x)

theorem example10 (x : ℝ) :
    -5*(-x)^4+7*(-x)^2-2 = -5*x^4+7*x^2-2 ∧
    Neither (fun t => 2*t^5-4*t+5) ∧
    3*(-x)/((-x)^2+1) = -(3*x/(x^2+1)) := by
  refine ⟨by ring, ⟨?_, ?_⟩, by rw [neg_sq, mul_neg, neg_div]⟩
  · intro h
    specialize h 1
    norm_num at h
  · intro h
    specialize h 0
    norm_num at h

theorem checkpoint7 (x : ℝ) : 4*(-x)^3-5*(-x) = -(4*x^3-5*x) := by ring

theorem example11 (y : ℝ) : (∃ x : ℝ, 2*|x-3|+4 = y) ↔ 4 ≤ y := by
  constructor
  · rintro ⟨x,rfl⟩
    linarith [abs_nonneg (x-3)]
  · intro h
    exact ⟨(y-4)/2+3, by rw [add_sub_cancel_right, abs_of_nonneg (by linarith : 0 ≤ (y-4)/2)]; ring⟩

theorem checkpoint8 (y : ℝ) : (∃ x : ℝ, |x+2|-4 = y) ↔ -4 ≤ y := by
  constructor
  · rintro ⟨x,rfl⟩
    linarith [abs_nonneg (x+2)]
  · intro h
    exact ⟨y+2, by rw [abs_of_nonneg (by linarith : 0 ≤ y+2+2)]; ring⟩

/-! ## Exercises 1–6. Projections remove repeated values in first-occurrence order.
The Boolean test compares every pair of rows with the same input. -/

def singleValued (rows : List (Int × Int)) : Bool :=
  rows.all fun p => rows.all fun q => p.1 != q.1 || p.2 == q.2

theorem singleValuedSpec (rows : List (Int × Int)) :
    singleValued rows = true ↔
      ∀ p ∈ rows, ∀ q ∈ rows, p.1 = q.1 → p.2 = q.2 := by
  simp [singleValued, List.all_eq_true, or_iff_not_imp_left]

theorem exercise1 :
    let rows : List (Int × Int) := [(-3,9),(-2,4),(-1,1),(0,0),(1,1),(2,4),(3,9)]
    (rows.map Prod.fst).eraseDups = [-3,-2,-1,0,1,2,3] ∧
    (rows.map Prod.snd).eraseDups = [9,4,1,0] ∧
    singleValued rows = true := by decide

theorem exercise2 :
    let rows : List (Int × Int) := [(-3,-2),(-2,-8),(-1,-1),(0,0),(1,1),(2,8),(3,-2)]
    (rows.map Prod.fst).eraseDups = [-3,-2,-1,0,1,2,3] ∧
    (rows.map Prod.snd).eraseDups = [-2,-8,-1,0,1,8] ∧
    singleValued rows = true := by decide

theorem exercise3 :
    let rows : List (Int × Int) := [(1,-3),(2,-2),(3,-1),(0,0),(1,1),(2,2),(3,3)]
    (rows.map Prod.fst).eraseDups = [1,2,3,0] ∧
    (rows.map Prod.snd).eraseDups = [-3,-2,-1,0,1,2,3] ∧
    singleValued rows = false := by decide

theorem exercise4 :
    let rows : List (Int × Int) := [(1,1),(2,1),(3,1),(4,1),(5,1),(6,1),(7,1)]
    (rows.map Prod.fst).eraseDups = [1,2,3,4,5,6,7] ∧
    (rows.map Prod.snd).eraseDups = [1] ∧
    singleValued rows = true := by decide

theorem exercise5 :
    let rows : List (Int × Int) := [(3,3),(5,2),(8,1),(10,0),(15,1),(21,2),(33,3)]
    (rows.map Prod.fst).eraseDups = [3,5,8,10,15,21,33] ∧
    (rows.map Prod.snd).eraseDups = [3,2,1,0] ∧
    singleValued rows = true := by decide

theorem exercise6 :
    let rows : List (Int × Int) := [(-7,11),(-2,5),(-2,1),(0,-1),(1,-2),(3,4),(6,11)]
    (rows.map Prod.fst).eraseDups = [-7,-2,0,1,3,6] ∧
    (rows.map Prod.snd).eraseDups = [11,5,1,-1,-2,4] ∧
    singleValued rows = false := by decide

/-! ## Exercises 7–13. Evaluation and admissibility -/

theorem exercise7 (x a h : ℝ) :
    let f := fun t : ℝ => 5*t-2
    [f 0,f 1,f 3,f (-x),f a,f (a+h)] = [-2,3,13,-5*x-2,5*a-2,5*a+5*h-2] := by
  norm_num <;> first | ring | (constructor <;> ring)

theorem exercise8 (x a h : ℝ) :
    let f := fun t : ℝ => 4*t^2-3*t+1
    f 0 = 1 ∧ f 1 = 2 ∧ f 3 = 28 ∧ f (-x) = 4*x^2+3*x+1 ∧
    f a = 4*a^2-3*a+1 ∧ f (a+h) = 4*a^2+8*a*h+4*h^2-3*a-3*h+1 := by
  exact ⟨by ring, by ring, by ring, by ring, rfl, by ring⟩

theorem exercise9 (x a h : ℝ) :
    let f := fun t : ℝ => 2/t
    (¬ (0 : ℝ) ≠ 0) ∧ f 1 = 2 ∧ f 3 = 2/3 ∧
    (x ≠ 0 → f (-x) = -(2/x)) ∧ (a ≠ 0 → f a = 2/a) ∧
    (a+h ≠ 0 → f (a+h) = 2/(a+h)) := by
  exact ⟨by simp, by norm_num, rfl, fun _ => by simp [div_neg], fun _ => rfl, fun _ => rfl⟩

theorem exercise10 (x a h : ℝ) :
    let f := fun t : ℝ => |t-7|+8
    f 0 = 15 ∧ f 1 = 14 ∧ f 3 = 12 ∧ f (-x) = |x+7|+8 ∧
    f a = |a-7|+8 ∧ f (a+h) = |a+h-7|+8 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, rfl, rfl⟩
  change |-x-7|+8 = _
  rw [show -x-7 = -(x+7) by ring, abs_neg]

theorem exercise11 (x a h : ℝ) :
    let f := fun t : ℝ => Real.sqrt (6*t+5)
    f 0 = Real.sqrt 5 ∧ f 1 = Real.sqrt 11 ∧ f 3 = Real.sqrt 23 ∧
    (x ≤ 5/6 → f (-x) = Real.sqrt (5-6*x)) ∧
    (-5/6 ≤ a → f a = Real.sqrt (6*a+5)) ∧
    (-5/6 ≤ a+h → f (a+h) = Real.sqrt (6*a+6*h+5)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, fun _ => rfl, ?_⟩ <;>
    intro h₀ <;> congr 1 <;> ring

theorem exercise12 (x a h : ℝ) :
    let f := fun t : ℝ => (t-2)/(3*t+7)
    f 0 = -2/7 ∧ f 1 = -1/10 ∧ f 3 = 1/16 ∧
    (x ≠ 7/3 → f (-x) = (x+2)/(3*x-7)) ∧
    (a ≠ -7/3 → f a = (a-2)/(3*a+7)) ∧
    (a+h ≠ -7/3 → f (a+h) = (a+h-2)/(3*a+3*h+7)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, fun _ => rfl, ?_⟩
  · intro _
    change (-x-2)/(3*(-x)+7) = _
    rw [show -x-2 = -(x+2) by ring, show 3*(-x)+7 = -(3*x-7) by ring, neg_div_neg_eq]
  · intro _
    rw [← mul_add]

theorem exercise13 (x a h : ℝ) :
    ([0,1,3,-x,a,a+h] : List ℝ).map (fun _ => (9 : ℝ)) = [9,9,9,9,9,9] := rfl

/-! ## Domains, ranges and intercepts -/

theorem exercise14 (x y : ℝ) :
    (x^2-16 ≠ 0 ↔ x ≠ 4 ∧ x ≠ -4) ∧
    (x^2-16 ≠ 0 → (x/(x^2-16)=0 ↔ x=0)) ∧
    Attained (fun t => t^2-16 ≠ 0) (fun t => t/(t^2-16)) y := by
  refine ⟨?_, fun h => by simp [div_eq_zero_iff, h], ?_⟩
  · rw [show x^2-16=(x-4)*(x-(-4)) by ring, mul_ne_zero_iff, sub_ne_zero, sub_ne_zero]
  · by_cases hy : y = 0
    · exact ⟨0, by norm_num, by simp [hy]⟩
    let t := (1+Real.sqrt (1+64*y^2))/(2*y)
    have ht : t ≠ 0 := div_ne_zero (by positivity) (mul_ne_zero (by norm_num) hy)
    have h : t = y*(t^2-16) := by
      unfold t
      have hs := Real.sq_sqrt (by positivity : 0 ≤ 1+64*y^2)
      field_simp
      nlinarith [congrArg (fun z : ℝ => y*z) hs]
    have hd : t^2-16 ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at h
      exact ht h
    exact ⟨t, hd, (div_eq_iff hd).mpr h⟩

theorem exercise15 (x y : ℝ) :
    (0 ≤ 8*x-1 ↔ 1/8 ≤ x) ∧
    (0 ≤ 8*x-1 → (Real.sqrt (8*x-1)=0 ↔ x=1/8)) ∧
    (Attained (fun t => 1/8 ≤ t) (fun t => Real.sqrt (8*t-1)) y ↔ 0 ≤ y) := by
  refine ⟨by constructor <;> intro h <;> linarith, ?_, ?_⟩
  · intro h
    rw [Real.sqrt_eq_zero h]
    constructor <;> intro he <;> linarith
  · constructor
    · rintro ⟨t,_,rfl⟩
      exact Real.sqrt_nonneg _
    · intro h
      exact ⟨(y^2+1)/8, by nlinarith, by
        dsimp only; rw [show 8*((y^2+1)/8)-1=y^2 by ring, Real.sqrt_sq h]⟩

theorem exercise16 (x y : ℝ) :
    0 < 3/(x^2+4) ∧ (3 : ℝ)/(0^2+4) = 3/4 ∧
    ((∃ t : ℝ, 3/(t^2+4)=y) ↔ 0 < y ∧ y ≤ 3/4) := by
  refine ⟨by positivity, by norm_num, ?_⟩
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨by positivity, (div_le_iff₀ (by positivity : 0 < t^2+4)).mpr (by nlinarith)⟩
  · rintro ⟨hp,hu⟩
    have h : 0 ≤ 3/y-4 := sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by linarith))
    refine ⟨Real.sqrt (3/y-4), ?_⟩
    rw [Real.sq_sqrt h, sub_add_cancel]
    field_simp

theorem exercise17 (x y : ℝ) :
    (0 ≤ x+2 ↔ -2 ≤ x) ∧
    (0 ≤ x+2 → (-1+Real.sqrt (x+2)=0 ↔ x= -1)) ∧
    (Attained (fun t => -2 ≤ t) (fun t => -1+Real.sqrt (t+2)) y ↔ -1 ≤ y) := by
  refine ⟨by constructor <;> intro h <;> linarith, ?_, ?_⟩
  · intro h
    constructor
    · intro he
      nlinarith [Real.sq_sqrt h]
    · intro he
      rw [he]; norm_num
  · constructor
    · rintro ⟨t,_,rfl⟩
      linarith [Real.sqrt_nonneg (t+2)]
    · intro h
      exact ⟨(y+1)^2-2, by nlinarith [sq_nonneg (y+1)], by
        dsimp only; rw [sub_add_cancel, Real.sqrt_sq (by linarith : 0 ≤ y+1)]; ring⟩

theorem exercise18 (x y : ℝ) :
    (0 < Real.sqrt (x-9) ↔ 9 < x) ∧
    (Attained (fun t => 9 < t) (fun t => 1/Real.sqrt (t-9)) y ↔ 0 < y) := by
  refine ⟨Real.sqrt_pos.trans sub_pos, ?_⟩
  constructor
  · rintro ⟨t,h,rfl⟩
    exact one_div_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr h))
  · intro h
    have hp : 0 < 1/y := by positivity
    refine ⟨(1/y)^2+9, by linarith [sq_pos_of_pos hp], ?_⟩
    dsimp only; rw [add_sub_cancel_right, Real.sqrt_sq hp.le, one_div, one_div, inv_inv]

theorem exercise19 (y : ℝ) :
    (Attained (fun t => t ≠ 4) (fun t => 3/(t-4)) y ↔ y ≠ 0) ∧
    (3 : ℝ)/(0-4) = -3/4 := ⟨shiftedReciprocal 4 y, by norm_num⟩

theorem exercise20 (x y : ℝ) :
    (4*|x+5|=0 ↔ x= -5) ∧ (4 : ℝ)*|0+5|=20 ∧
    ((∃ t : ℝ, 4*|t+5|=y) ↔ 0 ≤ y) := by
  refine ⟨?_, by norm_num, ?_⟩
  · rw [mul_eq_zero, abs_eq_zero]
    norm_num
    <;> constructor <;> intro h <;> linarith
  · constructor
    · rintro ⟨t,rfl⟩
      positivity
    · intro h
      exact ⟨y/4-5, by rw [sub_add_cancel, abs_of_nonneg (by positivity : 0 ≤ y/4)]; ring⟩

theorem exercise21 (x y : ℝ) :
    (x-5 ≠ 0 ∧ 0 ≤ 7/(x-5) ↔ 5 < x) ∧
    (Attained (fun t => 5 < t) (fun t => Real.sqrt (7/(t-5))) y ↔ 0 < y) := by
  constructor
  · constructor
    · rintro ⟨hne,h⟩
      by_contra! hle
      have hn : x-5 < 0 := lt_of_le_of_ne (by linarith) hne
      exact (div_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 7) hn).not_ge h
    · intro h
      exact ⟨(sub_pos.mpr h).ne', (div_pos (by norm_num) (sub_pos.mpr h)).le⟩
  · constructor
    · rintro ⟨t,h,rfl⟩
      exact Real.sqrt_pos.mpr (div_pos (by norm_num) (sub_pos.mpr h))
    · intro h
      refine ⟨7/y^2+5, by linarith [show 0 < 7/y^2 by positivity], ?_⟩
      dsimp only; rw [add_sub_cancel_right, show 7/(7/y^2)=y^2 by field_simp, Real.sqrt_sq h.le]

def sample : List ℝ := [-3,-2,-1,0,1,2,3]

theorem exercise22 : sample.map (fun x => x^2+1) =
    [10,5,2,1,2,5,10] := by norm_num [sample]

theorem exercise23 : sample.map (fun x => 3*x-6) =
    [-15,-12,-9,-6,-3,0,3] := by norm_num [sample]

theorem exercise24 : sample.map (fun x => x/2+1) =
    [-1/2,0,1/2,1,3/2,2,5/2] := by norm_num [sample]

theorem exercise25 : sample.map (fun x => 2*|x|) =
    [6,4,2,0,2,4,6] := by norm_num [sample]

theorem exercise26 : sample.map (fun x => -x^2) =
    [-9,-4,-1,0,-1,-4,-9] := by norm_num [sample]

theorem exercise27 : sample.map (fun x => x^3) =
    [-27,-8,-1,0,1,8,27] := by norm_num [sample]

/-! ## Graphs 28–35 (PDF pp. 25–26)
The drawings supply no formulas. We use explicit models matching their
landmarks. Results are conditional on that reconstruction, including the
asymptotes in 31 and the interpolating quadratic in 35. Each single-valued
model passes the vertical test by functionGraph. -/

theorem exercise28 : ¬ VerticalTest (fun x y => x^2+y^2=1) := by
  intro h
  have he := h 0 1 (-1) (by norm_num) (by norm_num)
  norm_num at he

def doubleWell (x : ℝ) := (x^2-1)^2

theorem exercise29 (x y : ℝ) :
    ((∃ t, doubleWell t = y) ↔ 0 ≤ y) ∧ (doubleWell x = 0 ↔ x=1 ∨ x= -1) ∧
    doubleWell 0 = 1 ∧ doubleWell (-x) = doubleWell x := by
  unfold doubleWell
  refine ⟨?_, ?_, by norm_num, by ring⟩
  · constructor
    · rintro ⟨t,rfl⟩
      exact sq_nonneg _
    · intro h
      exact ⟨Real.sqrt (Real.sqrt y+1), by
        rw [Real.sq_sqrt (by positivity : 0 ≤ Real.sqrt y+1), add_sub_cancel_right,
          Real.sq_sqrt h]⟩
  · rw [show x^2-1=(x-1)*(x-(-1)) by ring]
    simp [mul_eq_zero, sub_eq_zero]
    exact or_congr_right (by constructor <;> intro h <;> linarith)

theorem exercise29Intervals :
    StrictAntiOn doubleWell (Set.Iic (-1)) ∧ StrictMonoOn doubleWell (Set.Icc (-1) 0) ∧
    StrictAntiOn doubleWell (Set.Icc 0 1) ∧ StrictMonoOn doubleWell (Set.Ici 1) := by
  unfold doubleWell
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a _ b hb h
    change b ≤ -1 at hb
    nlinarith [show 1 ≤ b^2 by nlinarith, show b^2 < a^2 by nlinarith]
  · intro a ha b hb h
    nlinarith [show a^2 ≤ 1 by nlinarith [ha.1,ha.2], show b^2 < a^2 by nlinarith [hb.2]]
  · intro a ha b hb h
    nlinarith [show b^2 ≤ 1 by nlinarith [hb.1,hb.2], show a^2 < b^2 by nlinarith [ha.1]]
  · intro a ha b _ h
    change 1 ≤ a at ha
    nlinarith [show 1 ≤ a^2 by nlinarith, show a^2 < b^2 by nlinarith]

def arch (x : ℝ) := 3-(x-2)^2

theorem exercise30 (x y : ℝ) :
    ((∃ t, arch t=y) ↔ y ≤ 3) ∧
    (arch x=0 ↔ x=2-Real.sqrt 3 ∨ x=2+Real.sqrt 3) ∧ arch 0= -1 ∧
    StrictMonoOn arch (Set.Iic 2) ∧ StrictAntiOn arch (Set.Ici 2) ∧ Neither arch := by
  unfold arch
  refine ⟨?_, ?_, by norm_num, ?_, ?_, ⟨?_,?_⟩⟩
  · constructor
    · rintro ⟨t,rfl⟩
      linarith [sq_nonneg (t-2)]
    · intro h
      exact ⟨Real.sqrt (3-y)+2, by rw [add_sub_cancel_right, Real.sq_sqrt (sub_nonneg.mpr h)]; ring⟩
  · rw [show 3-(x-2)^2=(x-(2-Real.sqrt 3))*((2+Real.sqrt 3)-x) by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)], mul_eq_zero,
        sub_eq_zero, sub_eq_zero, show (2+Real.sqrt 3 = x) ↔ (x = 2+Real.sqrt 3) from eq_comm]
  · intro a _ b hb h
    change b ≤ 2 at hb
    nlinarith
  · intro a ha b _ h
    change 2 ≤ a at ha
    nlinarith
  · intro h
    specialize h 1
    norm_num at h
  · intro h
    specialize h 0
    norm_num at h

theorem exercise31 (x y : ℝ) :
    StrictMono (fun t : ℝ => Real.arctan (3*t)) ∧
    Real.arctan (3*(-x)) = -Real.arctan (3*x) ∧
    (Real.arctan (3*x) = 0 ↔ x = 0) ∧
    ((∃ t : ℝ, Real.arctan (3*t) = y) ↔ -(Real.pi/2)<y ∧ y<Real.pi/2) := by
  refine ⟨?_, by rw [mul_neg, Real.arctan_neg], ?_, ?_⟩
  · intro a b h
    exact Real.arctan_strictMono (by linarith)
  · constructor
    · intro h
      have hh := congrArg Real.tan h
      rw [Real.tan_arctan, Real.tan_zero] at hh
      linarith
    · intro h
      simp [h]
  · constructor
    · rintro ⟨t,rfl⟩
      exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    · rintro ⟨hl,hu⟩
      exact ⟨Real.tan y/3, by rw [show 3*(Real.tan y/3)=Real.tan y by ring, Real.arctan_tan hl hu]⟩

theorem exercise32 : ¬ VerticalTest (fun x y => x=y^2) := by
  intro h
  have he := h 1 1 (-1) (by norm_num) (by norm_num)
  norm_num at he

def clipped (x : ℝ) := if x < -2 then -2 else if 2 < x then 2 else x

theorem exercise33 (x y : ℝ) :
    ((∃ t, clipped t=y) ↔ -2 ≤ y ∧ y ≤ 2) ∧ (clipped x=0 ↔ x=0) ∧
    clipped (-x) = -clipped x ∧ (x ≤ -2 → clipped x= -2) ∧
    (-2 ≤ x → x ≤ 2 → clipped x=x) ∧ (2 ≤ x → clipped x=2) := by
  unfold clipped
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨t,rfl⟩
      split_ifs <;> constructor <;> linarith
    · rintro ⟨hl,hu⟩
      exact ⟨y, by split_ifs <;> linarith⟩
  · split_ifs <;> constructor <;> intro h <;> linarith
  · split_ifs <;> linarith
  · intro h; split_ifs <;> linarith
  · intro h k; split_ifs <;> linarith
  · intro h; split_ifs <;> linarith

theorem exercise34 (x y : ℝ) :
    ((∃ t : ℝ, max 0 t=y) ↔ 0 ≤ y) ∧ (max 0 x=0 ↔ x ≤ 0) ∧
    (0 ≤ x → max 0 x=x) ∧ Neither (fun t => max 0 t) := by
  refine ⟨?_, ?_, max_eq_right, ⟨?_,?_⟩⟩
  · constructor
    · rintro ⟨t,rfl⟩
      exact le_max_left _ _
    · intro h
      exact ⟨y,max_eq_right h⟩
  · exact max_eq_left_iff
  · intro h; specialize h 1; norm_num [max_def] at h
  · intro h; specialize h 1; norm_num [max_def] at h

def plateau (x : ℝ) := if x ≤ 0 then 4 else (x-4)^2/2-4

theorem exercise35 (x y : ℝ) :
    (Attained (fun t => -4 ≤ t ∧ t ≤ 4) plateau y ↔ -4 ≤ y ∧ y ≤ 4) ∧
    (x ≤ 0 → plateau x=4) ∧ StrictAntiOn plateau (Set.Icc 0 4) ∧
    (x ≤ 4 → (plateau x=0 ↔ x=4-Real.sqrt 8)) := by
  have hp (t : ℝ) (ht : 0 ≤ t) : plateau t = (t-4)^2/2-4 := by
    unfold plateau
    split_ifs with h
    · rw [le_antisymm h ht]; norm_num
    · rfl
  refine ⟨?_, fun h => if_pos h, ?_, ?_⟩
  · constructor
    · rintro ⟨t,⟨hl,hu⟩,rfl⟩
      unfold plateau
      split_ifs <;> constructor <;> nlinarith [sq_nonneg (t-4)]
    · rintro ⟨hl,hu⟩
      have hs := Real.sq_sqrt (by linarith : 0 ≤ 2*(y+4))
      have hn := Real.sqrt_nonneg (2*(y+4))
      have h : 0 ≤ 4-Real.sqrt (2*(y+4)) := by nlinarith
      exact ⟨4-Real.sqrt (2*(y+4)), ⟨by linarith, by linarith⟩, by rw [hp _ h]; nlinarith⟩
  · intro a ha b hb h
    rw [hp a ha.1, hp b hb.1]
    nlinarith [hb.2]
  · intro hx
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)
    have hn := Real.sqrt_nonneg 8
    unfold plateau
    split_ifs <;> constructor <;> intro h <;> nlinarith

/-! ## Pairwise operations and composition -/

theorem exercise36 (x : ℝ) :
    Operations (fun t => 3*t+4) (fun t => t-2) x (4*x+2) (2*x+6)
      (3*x^2-2*x-8) (x ≠ 2) ((3*x+4)/(x-2)) :=
  ⟨by ring, by ring, by ring, sub_ne_zero, fun _ => rfl⟩

theorem exercise37 (x : ℝ) :
    Operations (fun t => t-8) (fun t => 5*t^2) x (5*x^2+x-8) (-5*x^2+x-8)
      (5*x^3-40*x^2) (x ≠ 0) ((x-8)/(5*x^2)) :=
  ⟨by ring, by ring, by ring, by simp, fun _ => rfl⟩

theorem exercise38 (x : ℝ) :
    Operations (fun t => 3*t^2+4*t+1) (fun t => t+1) x (3*x^2+5*x+2) (3*x^2+3*x)
      (3*x^3+7*x^2+5*x+1) (x ≠ -1) (3*x+1) := by
  have hd : x+1 ≠ 0 ↔ x ≠ -1 := not_congr (by constructor <;> intro h <;> linarith)
  exact ⟨by ring, by ring, by ring, hd, fun h => (div_eq_iff (hd.mpr h)).mpr (by ring)⟩

theorem exercise39 (x : ℝ) :
    Operations (fun t => 9-t^2) (fun t => t^2-2*t-3) x (6-2*x) (12+2*x-2*x^2)
      (-x^4+2*x^3+12*x^2-18*x-27) (x ≠ 3 ∧ x ≠ -1) (-(x+3)/(x+1)) := by
  have hd : x^2-2*x-3 ≠ 0 ↔ x ≠ 3 ∧ x ≠ -1 := by
    rw [show x^2-2*x-3=(x-3)*(x-(-1)) by ring, mul_ne_zero_iff, sub_ne_zero, sub_ne_zero]
  refine ⟨by ring, by ring, by ring, hd, ?_⟩
  intro h
  have hx : x+1 ≠ 0 := by intro e; exact h.2 (by linarith)
  exact (div_eq_div_iff (hd.mpr h) hx).mpr (by ring)

theorem exercise40 (x : ℝ) (hx : 0 ≤ x) :
    Operations Real.sqrt (fun t => t-2) x (Real.sqrt x+x-2) (Real.sqrt x-x+2)
      (x*Real.sqrt x-2*Real.sqrt x) (x ≠ 2) (Real.sqrt x/(x-2)) ∧ (Real.sqrt x)^2=x :=
  ⟨⟨by ring, by ring, by ring, sub_ne_zero, fun _ => rfl⟩, Real.sq_sqrt hx⟩

theorem exercise41 (x : ℝ) (hx : x ≠ 0) :
    Operations (fun t => 6+1/t) (fun t => 1/t) x (6+2/x) 6 ((6*x+1)/x^2)
      (x ≠ 0) (6*x+1) := by
  refine ⟨by ring, by ring, ?_, by simp, ?_⟩
  · field_simp <;> ring
  · intro _; field_simp <;> ring

def Compositions (f g : ℝ → ℝ) (x a b : ℝ) : Prop :=
  f (g x)=a ∧ g (f x)=b

theorem exercise42 (x : ℝ) :
    Compositions (fun t => 3*t) (fun t => t+5) x (3*x+15) (3*x+5) :=
  ⟨by ring, by ring⟩

theorem exercise43 (x : ℝ) :
    Compositions (fun t => t+4) (fun t => 4*t-1) x (4*x+3) (4*x+15) :=
  ⟨by ring, by ring⟩

theorem exercise44 (x : ℝ) :
    Compositions (fun t => 2*t+4) (fun t => t^2-2) x (2*x^2) (4*x^2+16*x+14) :=
  ⟨by ring, by ring⟩

theorem exercise45 (x : ℝ) :
    Compositions (fun t => t^2+7) (fun t => t^2-3) x (x^4-6*x^2+16) (x^4+14*x^2+46) :=
  ⟨by ring, by ring⟩

theorem exercise46 (x : ℝ) :
    (0 ≤ x+9 ↔ -9 ≤ x) ∧
    (-9 ≤ x → (Real.sqrt (x+9))^2 = x+9) ∧
    (0 ≤ x → (Real.sqrt x+9-9)^2 = x) := by
  refine ⟨by constructor <;> intro h <;> linarith,
    fun h => Real.sq_sqrt (by linarith), fun h => ?_⟩
  rw [add_sub_cancel_right, Real.sq_sqrt h]

theorem exercise47 (x : ℝ) :
    (x ≠ 0 → (2*(2/x)+1 ≠ 0 ↔ x ≠ -4)) ∧
    (x ≠ 0 → x ≠ -4 → 3/(2*(2/x)+1)=3*x/(x+4)) ∧
    (x ≠ -1/2 → 3/(2*x+1) ≠ 0 ∧ 2/(3/(2*x+1))=(4*x+2)/3) := by
  have aux (hx : x ≠ 0) : 2*(2/x)+1 = (x+4)/x := by field_simp <;> ring
  refine ⟨?_, ?_, ?_⟩
  · intro hx
    rw [aux hx, div_ne_zero_iff]
    exact ⟨fun h e => h.1 (by linarith), fun h => ⟨fun e => h (by linarith), hx⟩⟩
  · intro hx _
    rw [aux hx, div_div_eq_mul_div]
  · intro h
    have hn : 2*x+1 ≠ 0 := fun e => h (by linarith)
    exact ⟨div_ne_zero (by norm_num) hn, by field_simp <;> ring⟩

theorem exercise48 (x : ℝ) :
    Compositions (fun t => |t+1|) (fun t => t^2+t-4) x |x^2+x-3| (x^2+2*x-3+|x+1|) := by
  constructor
  · change |x^2+x-4+1| = _
    rw [show x^2+x-4+1=x^2+x-3 by ring]
  · change |x+1|^2+|x+1|-4 = _
    rw [sq_abs]
    ring

/-! ## Applications. Exercise 49 codes teams by name and years in chronological order. -/

def champions : List (Nat × String) :=
  [(2001,"Lakers"),(2002,"Lakers"),(2003,"Spurs"),(2004,"Pistons"),(2005,"Spurs"),
   (2006,"Heat"),(2007,"Spurs"),(2008,"Celtics"),(2009,"Lakers"),(2010,"Lakers"),
   (2011,"Mavericks"),(2012,"Heat")]

theorem exercise49 :
    (champions.map Prod.fst).Nodup ∧ (2001,"Lakers") ∈ champions ∧
    (2002,"Lakers") ∈ champions ∧ ¬ (champions.map Prod.snd).Nodup := by decide

theorem exercise50 :
    (6.5 : ℝ)^2=42.25 ∧ (Real.sqrt 56)^2=56 ∧
    7.45 < Real.sqrt 56 ∧ Real.sqrt 56 < 7.55 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 56)
  have hn := Real.sqrt_nonneg 56
  exact ⟨by norm_num,h,by nlinarith,by nlinarith⟩

theorem exercise51 : (11.8 : ℝ)^3 = 1643.032 := by norm_num

def rentalCost (h : ℝ) := 20+10.25*h

theorem exercise52 (h : ℝ) : rentalCost (2*24+7)=583.75 ∧
    (rentalCost h=432.73 ↔ h=41273/1025) := by
  unfold rentalCost
  exact ⟨by norm_num, by constructor <;> intro e <;> linarith⟩

theorem exercise53 (m : ℝ) :
    (Attained (fun t => 0 ≤ t ∧ t ≤ 20) (fun t => 15*t) m ↔ 0 ≤ m ∧ m ≤ 300) ∧
    (15 : ℝ)*20=300 ∧ (15 : ℝ)*(3/4*20)=225 ∧ (300 : ℝ)<578 ∧ (578 : ℝ)≤2*300 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  constructor
  · rintro ⟨t,⟨h,k⟩,rfl⟩
    constructor <;> linarith
  · rintro ⟨h,k⟩
    exact ⟨m/15, ⟨by linarith, by linarith⟩, by ring⟩

theorem exercise54 : (4/3 : ℝ)*Real.pi*(6.371*10^6)^3 =
    4*6371000^3*Real.pi/3 := by ring

def radius (t : ℝ) := 6-5/(t^2+1)

theorem exercise55 :
    Real.pi*(radius 3)^2 = 121*Real.pi/4 ∧ 2*Real.pi*radius 3 = 11*Real.pi ∧
    95.03 < 121*Real.pi/4 ∧ 121*Real.pi/4 < 95.04 ∧
    34.55 < 11*Real.pi ∧ 11*Real.pi < 34.56 := by
  unfold radius
  have hl := Real.pi_gt_d20
  have hu := Real.pi_lt_d20
  exact ⟨by ring, by ring, by linarith, by linarith, by linarith, by linarith⟩

theorem exercise56 (x : ℝ) (hx : 0 < x) :
    1.245*(0.79*x)=0.98355*x ∧ 0.98355*x<x ∧ (1.245 : ℝ)*(0.79*200)=196.71 :=
  ⟨by ring, by linarith, by norm_num⟩

def salary (n : ℝ) := 750+8.50*n

theorem exercise57 (x : ℝ) :
    ([25,40,55] : List ℝ).map salary = [962.5,1090,1217.5] ∧
    (salary x=1400 ↔ x=1300/17) ∧ salary 76<1400 ∧ 1400<salary 77 := by
  unfold salary
  exact ⟨by norm_num, by constructor <;> intro h <;> linarith, by norm_num, by norm_num⟩

theorem exercise58 (x : ℝ) :
    (0 ≤ 25-(x-4)^2 ↔ -1 ≤ x ∧ x ≤ 9) ∧
    (0 ≤ 25-(x-4)^2 → (Real.sqrt (25-(x-4)^2)=0 ↔ x= -1 ∨ x=9)) ∧
    Real.sqrt (25-(0-4)^2) = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h; constructor <;> nlinarith
    · rintro ⟨h,k⟩; nlinarith
  · intro h
    rw [Real.sqrt_eq_zero h, show 25-(x-4)^2=(x-(-1))*(9-x) by ring, mul_eq_zero,
      sub_eq_zero, sub_eq_zero, show ((9:ℝ) = x) ↔ (x = (9:ℝ)) from eq_comm]
  · rw [show (25-(0-4)^2 : ℝ)=3^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3)]

/-! ### Domains, operations and the two directions of the vertical line test -/

structure PartialMap where
  domain : Set ℝ
  value : ℝ → ℝ

def onGraph (f : PartialMap) (x y : ℝ) := x ∈ f.domain ∧ y = f.value x

theorem verticalCharacterization (R : ℝ → ℝ → Prop) :
    VerticalTest R ↔ ∃ f : PartialMap, ∀ x y, R x y ↔ onGraph f x y := by
  classical
  constructor
  · intro test
    let D : Set ℝ := {x | ∃ y, R x y}
    let v := fun x => if h : ∃ y, R x y then Classical.choose h else 0
    have e (x : ℝ) (hx : x ∈ D) : R x (v x) := by
      change ∃ y, R x y at hx
      simp only [v,dif_pos hx]
      exact Classical.choose_spec hx
    refine ⟨⟨D,v⟩, ?_⟩
    intro x y
    change R x y ↔ x ∈ D ∧ y = v x
    constructor
    · intro h
      exact ⟨⟨y,h⟩,test x y _ h (e x ⟨y,h⟩)⟩
    · rintro ⟨hx,rfl⟩
      exact e x hx
  · rintro ⟨f,h⟩ x y z hy hz
    exact ((h x y).mp hy).2.trans ((h x z).mp hz).2.symm

def composeMaps (f g : PartialMap) : PartialMap :=
  ⟨{x | x ∈ g.domain ∧ g.value x ∈ f.domain}, fun x => f.value (g.value x)⟩

theorem compositionGraph (f g : PartialMap) (x y : ℝ) :
    onGraph (composeMaps f g) x y ↔ ∃ t, onGraph g x t ∧ onGraph f t y := by
  constructor
  · rintro ⟨⟨hx,ht⟩,hy⟩
    exact ⟨g.value x,⟨hx,rfl⟩,ht,hy⟩
  · rintro ⟨_,⟨hx,rfl⟩,ht,hy⟩
    exact ⟨⟨hx,ht⟩,hy⟩

theorem associativeComposition (f g h : PartialMap) :
    composeMaps (composeMaps f g) h = composeMaps f (composeMaps g h) := by
  unfold composeMaps
  rw [PartialMap.mk.injEq]
  refine ⟨?_, rfl⟩
  ext x
  simp [and_assoc]

def pointwise (op : ℝ → ℝ → ℝ) (f g : PartialMap) : PartialMap :=
  ⟨f.domain ∩ g.domain, fun t => op (f.value t) (g.value t)⟩

theorem pointwiseGraph (op : ℝ → ℝ → ℝ) (f g : PartialMap) (x y : ℝ) :
    onGraph (pointwise op f g) x y ↔ ∃ a b, onGraph f x a ∧ onGraph g x b ∧ y = op a b := by
  constructor
  · rintro ⟨⟨hf,hg⟩,hy⟩
    exact ⟨_,_,⟨hf,rfl⟩,⟨hg,rfl⟩,hy⟩
  · rintro ⟨_,_,⟨hf,rfl⟩,⟨hg,rfl⟩,hy⟩
    exact ⟨⟨hf,hg⟩,hy⟩

def quotientMap (f g : PartialMap) : PartialMap :=
  ⟨{x | x ∈ f.domain ∧ x ∈ g.domain ∧ g.value x ≠ 0}, fun x => f.value x/g.value x⟩

theorem quotientGraph (f g : PartialMap) (x y : ℝ) :
    onGraph (quotientMap f g) x y ↔
      x ∈ f.domain ∧ x ∈ g.domain ∧ g.value x ≠ 0 ∧ y*g.value x = f.value x := by
  change ((x ∈ f.domain ∧ x ∈ g.domain ∧ g.value x ≠ 0) ∧ y = f.value x/g.value x) ↔ _
  constructor
  · rintro ⟨⟨hf,hg,hn⟩,hy⟩
    exact ⟨hf,hg,hn,(eq_div_iff hn).mp hy⟩
  · rintro ⟨hf,hg,hn,hy⟩
    exact ⟨⟨hf,hg,hn⟩,(eq_div_iff hn).mpr hy⟩

theorem exercise18NoIntercept (x : ℝ) (hx : 9 < x) :
    x ≠ 0 ∧ 0 < 1/Real.sqrt (x-9) :=
  ⟨by linarith,one_div_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hx))⟩

theorem exercise21NoIntercept (x : ℝ) (hx : 5 < x) :
    x ≠ 0 ∧ 0 < Real.sqrt (7/(x-5)) :=
  ⟨by linarith,Real.sqrt_pos.mpr (div_pos (by norm_num) (sub_pos.mpr hx))⟩

theorem exercise33Intervals :
    StrictMonoOn clipped (Set.Icc (-2) 2) ∧ clipped 0 = 0 ∧
    (∀ x ≤ -2, clipped x = -2) ∧ (∀ x ≥ 2, clipped x = 2) := by
  have e (x : ℝ) := exercise33 x 0
  refine ⟨?_, by norm_num [clipped],fun x => (e x).2.2.2.1,fun x => (e x).2.2.2.2.2⟩
  intro a ha b hb h
  rw [(e a).2.2.2.2.1 ha.1 ha.2, (e b).2.2.2.2.1 hb.1 hb.2]
  exact h

theorem exercise34Intervals :
    StrictMonoOn (fun x : ℝ => max 0 x) (Set.Ici 0) ∧
    (∀ x : ℝ, x ≤ 0 → max 0 x = 0) := by
  refine ⟨?_,fun _ h => max_eq_left h⟩
  intro a ha b hb h
  simpa only [max_eq_right (show 0 ≤ a from ha), max_eq_right (show 0 ≤ b from hb)] using h

theorem exercise35Parity : Neither plateau ∧ plateau 0 = 4 := by
  refine ⟨⟨?_, ?_⟩, by norm_num [plateau]⟩
  · intro h
    specialize h 4
    norm_num [plateau] at h
  · intro h
    specialize h 0
    norm_num [plateau] at h

end PhysicsDegree.Calculus.Review
end
