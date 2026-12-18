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
namespace PhysicsDegree.Calculus.Classes

/-! ## Calculus Volume 1, §1.2. Basic classes of functions, PDF pp. 30–55

Graphs are sets of points, encoded as predicates on real coordinates. An
equivalence valid for every x and y describes all points, including open
and closed endpoints. Domain restrictions are separate from the total
real division and real square-root operations used internally by Lean.
-/

/-- Secant slope, used only with distinct horizontal coordinates. -/
def slope (x₁ y₁ x₂ y₂ : ℝ) : ℝ := (y₂-y₁)/(x₂-x₁)

def line (m b x : ℝ) : ℝ := m*x+b

theorem slopeIndependent (m b x z : ℝ) (hne : z ≠ x) :
    slope x (line m b x) z (line m b z) = m := by
  apply (div_eq_iff (sub_ne_zero.mpr hne)).2
  unfold line
  ring

theorem throughPoint (m b x₀ y₀ x y : ℝ) (h : line m b x₀ = y₀) :
    y-y₀ = m*(x-x₀) ↔ y = line m b x := by
  unfold line at *
  constructor <;> intro hy <;> linarith

theorem increasingLine (m b : ℝ) (h : 0 < m) : StrictMono (line m b) := by
  intro x z hx
  unfold line
  linarith [mul_lt_mul_of_pos_left hx h]

theorem decreasingLine (m b : ℝ) (h : m < 0) : StrictAnti (line m b) := by
  intro x z hx
  unfold line
  linarith [mul_lt_mul_of_neg_left hx h]

/-- Example 1.12, PDF pp. 32–33. The two equations define the same graph. -/
theorem example12 (x y : ℝ) :
    slope 11 (-4) (-4) 5 = -3/5 ∧
    (y+4 = (-3/5)*(x-11) ↔ y = (-3/5)*x+13/5) := by
  constructor
  · norm_num [slope]
  · constructor <;> intro h <;> linarith

/-- Checkpoint 1.9. Point-slope and slope-intercept forms. -/
theorem checkpoint9 (x y : ℝ) :
    slope (-3) 2 1 4 = 1/2 ∧ (y-2 = (x+3)/2 ↔ y = x/2+7/2) := by
  constructor
  · norm_num [slope]
  · constructor <;> intro h <;> linarith

/-- Example 1.13. Distance traveled in miles as a function of minutes
since 5:50 a.m. The graph is the segment from (0,0) to (78,9). -/
theorem example13 (m b : ℝ) (start : line m b 0 = 0)
    (finish : line m b 78 = 9) :
    m = 3/26 ∧ b = 0 ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 78 →
      line m b t = 3*t/26 ∧ 0 ≤ line m b t ∧ line m b t ≤ 9 := by
  unfold line at *
  have hm : m = 3/26 := by linarith
  have hb : b = 0 := by linarith
  refine ⟨hm, hb, ?_⟩
  intro t h k
  rw [hm, hb]
  exact ⟨by ring, by linarith, by linarith⟩

/-- Zero loci from completing the square, with both branches preserved. -/
theorem squareRoots (u a : ℝ) (ha : 0 ≤ a) :
    u^2 = a ↔ u = Real.sqrt a ∨ u = -Real.sqrt a := by
  have h := Real.sq_sqrt ha
  constructor
  · intro hu
    have e : (u-Real.sqrt a)*(u+Real.sqrt a) = 0 := by nlinarith
    rcases mul_eq_zero.mp e with k | k
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> nlinarith

/-- Example 1.14(a). Vertex, zeros and maximum of the downward parabola. -/
theorem example14 (x : ℝ) :
    -2*x^2+4*x-1 = 1-2*(x-1)^2 ∧
    (-2*x^2+4*x-1 = 0 ↔
      x = 1+Real.sqrt (1/2) ∨ x = 1-Real.sqrt (1/2)) ∧ -2*x^2+4*x-1 ≤ 1 := by
  refine ⟨by ring, ?_, by nlinarith [sq_nonneg (x-1)]⟩
  have e : -2*x^2+4*x-1 = 0 ↔ (x-1)^2 = 1/2 := by
    constructor <;> intro h <;> nlinarith
  rw [e, squareRoots _ _ (by norm_num)]
  constructor <;> rintro (h | h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

/-- Example 1.14(b). The three simple roots locate all axis crossings. -/
theorem example14b (x : ℝ) :
    x^3-3*x^2-4*x = x*(x-4)*(x+1) ∧
    (x^3-3*x^2-4*x = 0 ↔ x = 0 ∨ x = 4 ∨ x = -1) := by
  have e : x^3-3*x^2-4*x = x*(x-4)*(x+1) := by ring
  refine ⟨e, ?_⟩
  rw [e, mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

/-- Checkpoint 1.10. Positive quadratic coefficient and its two zeros. -/
theorem checkpoint10 (x : ℝ) :
    3*x^2-6*x+2 = 3*(x-1)^2-1 ∧ -1 ≤ 3*x^2-6*x+2 ∧
    (3*x^2-6*x+2 = 0 ↔ x-1 = Real.sqrt (1/3) ∨ x-1 = -Real.sqrt (1/3)) := by
  refine ⟨by ring, by nlinarith [sq_nonneg (x-1)], ?_⟩
  rw [← squareRoots _ _ (by norm_num)]
  constructor <;> intro h <;> nlinarith

def revenue (p : ℝ) : ℝ := p*(-1.04*p+26)

/-- Example 1.15. Thousands of dollars. Direct substitution yields
141.44 at $17, correcting the conflicting dollar conversion on PDF p. 40. -/
theorem example15 (p : ℝ) :
    revenue 5 = 104 ∧ revenue 17 = 141.44 ∧
    (revenue p = 0 ↔ p = 0 ∨ p = 25) ∧
    revenue p = 162.5-1.04*(p-12.5)^2 ∧
    revenue p ≤ revenue 12.5 ∧ (revenue p = revenue 12.5 ↔ p = 12.5) := by
  unfold revenue
  refine ⟨by norm_num, by norm_num, ?_, by ring, ?_, ?_⟩
  · rw [mul_eq_zero]
    constructor <;> rintro (h | h)
    · exact Or.inl h
    · right; linarith
    · exact Or.inl h
    · right; linarith
  · nlinarith [sq_nonneg (p-12.5)]
  · constructor
    · intro h
      have e : (p-12.5)*(p-12.5) = 0 := by nlinarith
      rcases mul_eq_zero.mp e with k | k <;> linarith
    · intro h; rw [h]

/-- A nonzero determinant both excludes the pole and prevents an
exceptional horizontal value from being attained by a fractional line. -/
theorem fractionalRange (a b c d y : ℝ) (det : a*d-b*c ≠ 0) :
    (∃ x : ℝ, c*x+d ≠ 0 ∧ (a*x+b)/(c*x+d) = y) ↔ a-y*c ≠ 0 := by
  constructor
  · rintro ⟨x, hn, h⟩ hz
    have e := (div_eq_iff hn).mp h
    have ha : a = y*c := sub_eq_zero.mp hz
    rw [ha] at e
    have hb : b = y*d := by linarith
    apply det
    rw [ha, hb]
    ring
  · intro hn
    let x := (y*d-b)/(a-y*c)
    have h : x*(a-y*c) = y*d-b := div_mul_cancel₀ _ hn
    have e : a*x+b = y*(c*x+d) := by linarith
    have den : c*x+d ≠ 0 := by
      intro z
      rw [z, mul_zero] at e
      have hd : d = -(c*x) := by linarith
      have hb : b = -(a*x) := by linarith
      apply det
      rw [hd, hb]
      ring
    exact ⟨x, den, (div_eq_iff den).2 e⟩

/-- Example 1.16(a). Both exceptional values of the fractional function. -/
theorem example16 (x y : ℝ) :
    (5*x+2 ≠ 0 ↔ x ≠ -2/5) ∧
    ((∃ z : ℝ, 5*z+2 ≠ 0 ∧ (3*z-1)/(5*z+2) = y) ↔ y ≠ 3/5) := by
  constructor
  · constructor <;> intro h k <;> apply h <;> linarith
  · simp only [sub_eq_add_neg]
    rw [fractionalRange 3 (-1) 5 2 y (by norm_num)]
    constructor <;> intro h k <;> apply h <;> linarith

/-- Example 1.16(b). Domain and range of the upper semicircle. -/
theorem example16b (x y : ℝ) :
    (0 ≤ 4-x^2 ↔ -2 ≤ x ∧ x ≤ 2) ∧
    ((∃ z : ℝ, 0 ≤ 4-z^2 ∧ Real.sqrt (4-z^2) = y) ↔ 0 ≤ y ∧ y ≤ 2) := by
  constructor
  · constructor
    · intro h; constructor <;> nlinarith [sq_nonneg (x-2), sq_nonneg (x+2)]
    · rintro ⟨h,k⟩; nlinarith
  · constructor
    · rintro ⟨z,h,rfl⟩
      exact ⟨Real.sqrt_nonneg _, by nlinarith [Real.sq_sqrt h, sq_nonneg z, sq_nonneg (Real.sqrt (4-z^2)-2)]⟩
    · rintro ⟨h,k⟩
      have hp : 0 ≤ 4-y^2 := by nlinarith
      refine ⟨Real.sqrt (4-y^2), ?_, ?_⟩
      · rw [Real.sq_sqrt hp]; nlinarith
      · rw [Real.sq_sqrt hp, sub_sub_cancel, Real.sqrt_sq h]

/-- Checkpoint 1.11. The pole and the omitted range value. -/
theorem checkpoint11 (x y : ℝ) :
    (2*x-1 ≠ 0 ↔ x ≠ 1/2) ∧
    ((∃ z : ℝ, 2*z-1 ≠ 0 ∧ (5*z+2)/(2*z-1) = y) ↔ y ≠ 5/2) := by
  constructor
  · constructor <;> intro h k <;> apply h <;> linarith
  · simp only [sub_eq_add_neg]
    rw [fractionalRange 5 2 2 (-1) y (by norm_num)]
    constructor <;> intro h k <;> apply h <;> linarith

/-- A real cube root exists even for a negative input. The IVT on
[-(x²+1),x²+1] avoids using fractional powers of negative reals. -/
theorem cubeRootExists (x : ℝ) : ∃ y : ℝ, y^3 = x := by
  let b := x^2+1
  have hb : 1 ≤ b := by unfold b; nlinarith
  have hx : x ≤ b := by unfold b; nlinarith [sq_nonneg (x-1)]
  have hn : -x ≤ b := by unfold b; nlinarith [sq_nonneg (x+1)]
  have hp : b ≤ b^3 := by
    have e : 0 ≤ (b-1)*b*(b+1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    nlinarith
  have h : x ∈ Set.Icc ((-b)^3) (b^3) := ⟨by linarith, by linarith⟩
  have c : Continuous (fun t : ℝ => t^3) := continuous_id.pow 3
  obtain ⟨y, _, hy⟩ := intermediate_value_Icc (show -b ≤ b by linarith) c.continuousOn h
  exact ⟨y, hy⟩

/-- Example 1.17. Domain conditions for the two fractions, square
root and cube root in their original order. -/
theorem example17 (x : ℝ) :
    (x^2-1 ≠ 0 ↔ x ≠ -1 ∧ x ≠ 1) ∧ 3*x^2+4 ≠ 0 ∧
    (0 ≤ 4-3*x ↔ x ≤ 4/3) ∧ ∃ y : ℝ, y^3 = 2*x-1 := by
  refine ⟨?_, by nlinarith [sq_nonneg x], ?_, cubeRootExists _⟩
  · rw [show x^2-1 = (x+1)*(x-1) by ring, mul_ne_zero_iff, sub_ne_zero]
    constructor
    · rintro ⟨h,k⟩
      exact ⟨fun e => h (by linarith), k⟩
    · rintro ⟨h,k⟩
      exact ⟨fun e => h (by linarith), k⟩
  · constructor <;> intro h <;> linarith

theorem checkpoint12 (x : ℝ) :
    x^2+2 ≠ 0 ∧ (0 ≤ 5*x-1 ↔ 1/5 ≤ x) := by
  constructor
  · nlinarith [sq_nonneg x]
  · constructor <;> intro h <;> linarith

/-- Syntax classification in the sense of §1.2. This tests the operations
in a supplied formula, not semantic transcendence under all equivalent
representations. Real constants and the input count as atoms. -/
inductive Formula where
  | input
  | const (a : ℝ)
  | add (a b : Formula)
  | mul (a b : Formula)
  | div (a b : Formula)
  | root (index : Nat) (a : Formula)
  | power (a : Formula) (exponent : Nat)
  | exponential (base : ℝ) (a : Formula)
  | sine (a : Formula)
  | logarithm (a : Formula)

def basicOperations : Formula → Prop
  | .input | .const _ => True
  | .add a b | .mul a b | .div a b => basicOperations a ∧ basicOperations b
  | .root n a => 2 ≤ n ∧ basicOperations a
  | .power a _ => basicOperations a
  | .exponential _ _ | .sine _ | .logarithm _ => False

/-- Example 1.18. Operations in the radical fraction, 2^(x²), and sin(2x). -/
theorem example18 :
    basicOperations (.div (.root 2 (.add (.power .input 3) (.const 1)))
      (.add (.mul (.const 4) .input) (.const 2))) ∧
    ¬ basicOperations (.exponential 2 (.power .input 2)) ∧
    ¬ basicOperations (.sine (.mul (.const 2) .input)) := by
  simp [basicOperations]

theorem checkpoint13 : basicOperations (.div .input (.const 2)) := by
  simp [basicOperations]

/-- Graph of a function defined by a predicate selecting its first branch. -/
theorem branches (p : Prop) [Decidable p] (u v y : ℝ) :
    y = (if p then u else v) ↔ (p ∧ y = u) ∨ (¬p ∧ y = v) := by
  by_cases h : p <;> simp [h]

/-- Example 1.19. The left branch omits (1,4) and the right includes (1,1). -/
theorem example19 (x y : ℝ) :
    y = (if x < 1 then x+3 else (x-2)^2) ↔
      (x < 1 ∧ y = x+3) ∨ (1 ≤ x ∧ y = (x-2)^2) := by
  rw [branches, not_lt]

theorem checkpoint14 (x y : ℝ) :
    y = (if x ≤ 2 then 2-x else x+2) ↔
      (x ≤ 2 ∧ y = 2-x) ∨ (2 < x ∧ y = x+2) := by
  rw [branches, not_le]

/-- The first ten unit intervals are open on the left. The last
interval combines all hours at the daily cap. -/
def parkingGraph (x cost : ℝ) : Prop :=
  (∃ n : ℕ, n < 10 ∧ (n : ℝ) < x ∧ x ≤ (n : ℝ)+1 ∧ cost = 10+2*(n : ℝ)) ∨
    (10 < x ∧ x ≤ 18 ∧ cost = 30)

/-- Example 1.20. Every graphed parking fee satisfies the opening
hours and the two price bounds. -/
theorem example20 (x cost : ℝ) (h : parkingGraph x cost) :
    0 < x ∧ x ≤ 18 ∧ 10 ≤ cost ∧ cost ≤ 30 := by
  rcases h with ⟨n,hn,lo,hi,rfl⟩ | ⟨lo,hi,rfl⟩
  · have a : (n : ℝ) < 10 := by exact_mod_cast hn
    have b : (0 : ℝ) ≤ n := by positivity
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact ⟨by linarith, hi, by norm_num, le_rfl⟩

theorem example20Unique (x c d : ℝ) (hc : parkingGraph x c) (hd : parkingGraph x d) :
    c = d := by
  rcases hc with ⟨n,hn,lo,hi,rfl⟩ | ⟨lo,hi,rfl⟩ <;>
    rcases hd with ⟨m,hm,low,high,rfl⟩ | ⟨low,high,rfl⟩
  · have h : n = m := by
      by_contra e
      rcases lt_or_gt_of_ne e with lt | gt
      · have : (n : ℝ)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m from lt)
        linarith
      · have : (m : ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n from gt)
        linarith
    rw [h]
  · have : (n : ℝ)+1 ≤ 10 := by exact_mod_cast (show n+1 ≤ 10 from hn)
    linarith
  · have : (m : ℝ)+1 ≤ 10 := by exact_mod_cast (show m+1 ≤ 10 from hm)
    linarith
  · rfl

/-- Checkpoint 1.15. Postage in cents for up to three ounces. -/
theorem checkpoint15 (x : ℝ) (lo : 0 < x) (hi : x ≤ 3) :
    let c : ℝ := if x ≤ 1 then 49 else if x ≤ 2 then 70 else 91
    (x ≤ 1 ∧ c = 49) ∨ (1 < x ∧ x ≤ 2 ∧ c = 49+21) ∨
    (2 < x ∧ c = 49+2*21) := by
  by_cases a : x ≤ 1
  · exact Or.inl ⟨a, if_pos a⟩
  · by_cases b : x ≤ 2
    · exact Or.inr (Or.inl ⟨by linarith, b, by norm_num [a,b]⟩)
    · exact Or.inr (Or.inr ⟨by linarith, by norm_num [a,b]⟩)

/-- Table 1.7. A single coordinate map describes shifts, reflections
and nonzero horizontal scalings, including their compositions. -/
theorem transformGraph (f : ℝ → ℝ) (a b h k x : ℝ) (ha : a ≠ 0) :
    b*f (((a*x+h)-h)/a)+k = b*f x+k := by
  rw [add_sub_cancel_right, mul_comm a x, mul_div_cancel_right₀ _ ha]

/-- Example 1.21. Images of all points of the two parent graphs. -/
theorem example21 (x : ℝ) (hx : 0 ≤ x) :
    -|(x-2)+2|-3 = -|x|-3 ∧
    0 ≤ -(-x) ∧ 3*Real.sqrt (-(-x))+1 = 3*Real.sqrt x+1 := by
  simp [hx]

theorem checkpoint16 (x : ℝ) : -((x-1)+1)^2-4 = -x^2-4 := by ring

/-! ### Exercises 59–82. Equations and complete graphs of lines -/

theorem exercise59 (b : ℝ) :
    slope (-2) 4 1 1 = -1 ∧ StrictAnti (line (-1) b) :=
  ⟨by norm_num [slope], decreasingLine _ _ (by norm_num)⟩

theorem exercise60 (b : ℝ) :
    slope (-1) 4 3 (-1) = -5/4 ∧ StrictAnti (line (-5/4) b) :=
  ⟨by norm_num [slope], decreasingLine _ _ (by norm_num)⟩

theorem exercise61 (b : ℝ) :
    slope 3 5 (-1) 2 = 3/4 ∧ StrictMono (line (3/4) b) :=
  ⟨by norm_num [slope], increasingLine _ _ (by norm_num)⟩

theorem exercise62 (b : ℝ) :
    slope 6 4 4 (-3) = 7/2 ∧ StrictMono (line (7/2) b) :=
  ⟨by norm_num [slope], increasingLine _ _ (by norm_num)⟩

theorem exercise63 (b : ℝ) :
    slope 2 3 5 7 = 4/3 ∧ StrictMono (line (4/3) b) :=
  ⟨by norm_num [slope], increasingLine _ _ (by norm_num)⟩

theorem exercise64 (b : ℝ) :
    slope 1 9 (-8) 5 = 4/9 ∧ StrictMono (line (4/9) b) :=
  ⟨by norm_num [slope], increasingLine _ _ (by norm_num)⟩

theorem exercise65 : slope 2 4 1 4 = 0 ∧ ∀ x : ℝ, line 0 4 x = 4 := by
  simp [slope, line]

/-- Vertical line x = 1. No affine graph contains both points. -/
theorem exercise66 : ¬∃ m b : ℝ, line m b 1 = 4 ∧ line m b 1 = 0 := by
  rintro ⟨m,b,h,k⟩
  linarith

theorem exercise67 (m b : ℝ) :
    (m = -6 ∧ line m b 1 = 3) ↔ (m = -6 ∧ b = 9) := by
  unfold line
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem exercise68 (m b : ℝ) :
    (m = 3 ∧ line m b (-3) = 2) ↔ (m = 3 ∧ b = 11) := by
  unfold line
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem exercise69 (m b : ℝ) :
    (m = 1/3 ∧ line m b 0 = 4) ↔ (m = 1/3 ∧ b = 4) := by
  unfold line
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem exercise70 (m b : ℝ) :
    (m = 2/5 ∧ line m b 8 = 0) ↔ (m = 2/5 ∧ b = -16/5) := by
  unfold line
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem exercise71 (m b : ℝ) :
    (line m b 2 = 1 ∧ line m b (-2) = -1) ↔ (m = 1/2 ∧ b = 0) := by
  unfold line
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem exercise72 (m b : ℝ) :
    (line m b (-3) = 7 ∧ line m b 1 = 2) ↔ (m = -5/4 ∧ b = 13/4) := by
  unfold line
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem exercise73 (m b : ℝ) :
    (line m b 5 = 0 ∧ line m b 0 = -3) ↔ (m = 3/5 ∧ b = -3) := by
  unfold line
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem exercise74 (m b : ℝ) :
    (line m b (-6) = 0 ∧ line m b 0 = 9) ↔ (m = 3/2 ∧ b = 9) := by
  unfold line
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem exercise75 (x y : ℝ) :
    (y = 2*x-3 ↔ y = line (2) (-3) x) ∧ line (2) (-3) 0 = -3 := by
  unfold line
  refine ⟨?_, by norm_num⟩
  constructor <;> intro h <;> linarith

theorem exercise76 (x y : ℝ) :
    (y = -x/7+1 ↔ y = line (-1/7) (1) x) ∧ line (-1/7) (1) 0 = 1 := by
  unfold line
  refine ⟨?_, by norm_num⟩
  constructor <;> intro h <;> linarith

theorem exercise77 (x y : ℝ) :
    (y = -6*x ↔ y = line (-6) (0) x) ∧ line (-6) (0) 0 = 0 := by
  unfold line
  refine ⟨?_, by norm_num⟩
  constructor <;> intro h <;> linarith

theorem exercise78 (x y : ℝ) :
    (y = -5*x+4 ↔ y = line (-5) (4) x) ∧ line (-5) (4) 0 = 4 := by
  unfold line
  refine ⟨?_, by norm_num⟩
  constructor <;> intro h <;> linarith

theorem exercise79 (x y : ℝ) :
    (4*y+24 = 0 ↔ y = line (0) (-6) x) ∧ line (0) (-6) 0 = -6 := by
  unfold line
  refine ⟨?_, by norm_num⟩
  constructor <;> intro h <;> linarith

/-- No y-intercept and undefined slope. -/
theorem exercise80 (x : ℝ) : (8*x-4 = 0 ↔ x = 1/2) ∧ (8:ℝ)*0-4 ≠ 0 := by
  refine ⟨?_, by norm_num⟩
  constructor <;> intro h <;> linarith

theorem exercise81 (x y : ℝ) :
    (2*x+3*y = 6 ↔ y = line (-2/3) (2) x) ∧ line (-2/3) (2) 0 = 2 := by
  unfold line
  refine ⟨?_, by norm_num⟩
  constructor <;> intro h <;> linarith

theorem exercise82 (x y : ℝ) :
    (6*x-5*y+15 = 0 ↔ y = line (6/5) (3) x) ∧ line (6/5) (3) 0 = 3 := by
  unfold line
  refine ⟨?_, by norm_num⟩
  constructor <;> intro h <;> linarith


/-! ### Exercises 83–87. Degree certificates and two-sided end behavior -/

def quadratic (f : ℝ → ℝ) : Prop :=
  ∃ a b c : ℝ, a ≠ 0 ∧ ∀ x, f x = a*x^2+b*x+c

def cubic (f : ℝ → ℝ) : Prop :=
  ∃ a b c d : ℝ, a ≠ 0 ∧ ∀ x, f x = a*x^3+b*x^2+c*x+d

def neitherParity (f : ℝ → ℝ) : Prop :=
  ¬ (∀ x, f (-x) = f x) ∧ ¬ (∀ x, f (-x) = -f x)

/-- A signed linear lower bound outside [-10,10] gives explicit
thresholds for the limits at both ends. Sign +1 means growth to +∞. -/
def ends (f : ℝ → ℝ) (left right : ℝ) : Prop :=
  ∀ M : ℝ, ∃ B : ℝ, ∀ x : ℝ, (x ≤ -B → M ≤ left*f x) ∧ (B ≤ x → M ≤ right*f x)

theorem endCriterion (f : ℝ → ℝ) (l r : ℝ)
    (cert : ∀ t : ℝ, 0 ≤ t → t ≤ l*f (-(10+t)) ∧ t ≤ r*f (10+t)) :
    ends f l r := by
  intro M
  refine ⟨10+|M|, ?_⟩
  intro x
  have hm := le_abs_self M
  have hp := abs_nonneg M
  constructor
  · intro hx
    have h := (cert (-x-10) (by linarith)).1
    rw [show -(10+(-x-10)) = x by ring] at h
    linarith
  · intro hx
    have h := (cert (x-10) (by linarith)).2
    rw [show 10+(x-10) = x by ring] at h
    linarith

def poly83 (x : ℝ) : ℝ := 2*x^2-3*x-5

theorem exercise83 (x : ℝ) :
    quadratic poly83 ∧ poly83 0 = -5 ∧
    neitherParity poly83 ∧
    (poly83 x = 0 ↔ x = 5/2 ∨ x = -1) := by
  refine ⟨⟨2, -3, -5, by norm_num, by intro t; unfold poly83; ring⟩,
    by norm_num [poly83], ?_, ?_⟩
  · constructor <;> intro h <;> specialize h 1 <;> norm_num [poly83] at h
  unfold poly83
  rw [show 2*x^2-3*x-5 = (2*x-5)*(x+1) by ring, mul_eq_zero]
  constructor <;> rintro (h | h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

def poly84 (x : ℝ) : ℝ := -3*x^2+6*x

theorem exercise84 (x : ℝ) :
    quadratic poly84 ∧ poly84 0 = 0 ∧
    neitherParity poly84 ∧
    (poly84 x = 0 ↔ x = 0 ∨ x = 2) := by
  refine ⟨⟨-3, 6, 0, by norm_num, by intro t; unfold poly84; ring⟩,
    by norm_num [poly84], ?_, ?_⟩
  · constructor <;> intro h <;> specialize h 1 <;> norm_num [poly84] at h
  unfold poly84
  rw [show -3*x^2+6*x = x*(6-3*x) by ring, mul_eq_zero]
  constructor <;> rintro (h | h)
  · exact Or.inl h
  · right; linarith
  · exact Or.inl h
  · right; linarith

def poly85 (x : ℝ) : ℝ := x^2/2-1

theorem exercise85 (x : ℝ) :
    quadratic poly85 ∧ poly85 0 = -1 ∧
    (∀ t, poly85 (-t) = poly85 t) ∧
    (poly85 x = 0 ↔ x = Real.sqrt 2 ∨ x = -Real.sqrt 2) := by
  refine ⟨⟨1/2, 0, -1, by norm_num, by intro t; unfold poly85; ring⟩,
    by norm_num [poly85], ?_, ?_⟩
  · intro t; unfold poly85; ring
  unfold poly85
  rw [← squareRoots _ _ (by norm_num)]
  constructor <;> intro h <;> linarith

def poly86 (x : ℝ) : ℝ := x^3+3*x^2-x-3

theorem exercise86 (x : ℝ) :
    cubic poly86 ∧ poly86 0 = -3 ∧
    neitherParity poly86 ∧
    (poly86 x = 0 ↔ x = -3 ∨ x = 1 ∨ x = -1) := by
  refine ⟨⟨1, 3, -1, -3, by norm_num, by intro t; unfold poly86; ring⟩,
    by norm_num [poly86], ?_, ?_⟩
  · constructor <;> intro h <;> specialize h 2 <;> norm_num [poly86] at h
  unfold poly86
  rw [show x^3+3*x^2-x-3 = (x+3)*((x-1)*(x+1)) by ring,
    mul_eq_zero, mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero, add_eq_zero_iff_eq_neg]

def poly87 (x : ℝ) : ℝ := 3*x-x^3

theorem exercise87 (x : ℝ) :
    cubic poly87 ∧ poly87 0 = 0 ∧
    (∀ t, poly87 (-t) = -poly87 t) ∧
    (poly87 x = 0 ↔ x = 0 ∨ x = Real.sqrt 3 ∨ x = -Real.sqrt 3) := by
  refine ⟨⟨-1, 0, 3, 0, by norm_num, by intro t; unfold poly87; ring⟩,
    by norm_num [poly87], ?_, ?_⟩
  · intro t; unfold poly87; ring
  unfold poly87
  rw [show 3*x-x^3 = x*(3-x^2) by ring, mul_eq_zero, sub_eq_zero, show ((3 : ℝ) = x^2) ↔ x^2 = 3 from eq_comm, squareRoots _ _ (by norm_num)]

theorem exercise83Ends : ends poly83 (1) (1) := by
  apply endCriterion
  intro t ht
  unfold poly83
  have cube : 0 ≤ t^3 := by positivity
  constructor <;> nlinarith [sq_nonneg t]

theorem exercise84Ends : ends poly84 (-1) (-1) := by
  apply endCriterion
  intro t ht
  unfold poly84
  have cube : 0 ≤ t^3 := by positivity
  constructor <;> nlinarith [sq_nonneg t]

theorem exercise85Ends : ends poly85 (1) (1) := by
  apply endCriterion
  intro t ht
  unfold poly85
  have cube : 0 ≤ t^3 := by positivity
  constructor <;> nlinarith [sq_nonneg t]

theorem exercise86Ends : ends poly86 (-1) (1) := by
  apply endCriterion
  intro t ht
  unfold poly86
  have cube : 0 ≤ t^3 := by positivity
  constructor <;> nlinarith [sq_nonneg t]

theorem exercise87Ends : ends poly87 (1) (-1) := by
  apply endCriterion
  intro t ht
  unfold poly87
  have cube : 0 ≤ t^3 := by positivity
  constructor <;> nlinarith [sq_nonneg t]

theorem example14aEnds : ends (fun x => -2*x^2+4*x-1) (-1) (-1) := by
  apply endCriterion
  intro t ht
  have cube : 0 ≤ t^3 := by positivity
  constructor <;> nlinarith [sq_nonneg t]

theorem example14bEnds : ends (fun x => x^3-3*x^2-4*x) (-1) (1) := by
  apply endCriterion
  intro t ht
  have cube : 0 ≤ t^3 := by positivity
  constructor <;> nlinarith [sq_nonneg t]


/-! ### Exercises 88–97. Coordinate transformations and piecewise graphs -/

theorem exercise88 (x y : ℝ) :
    y = x^2-1 ↔ y+1 = x^2 := by constructor <;> intro h <;> linarith

theorem exercise89 (x y : ℝ) :
    y = (x+3)^2+1 ↔ y-1 = (x+3)^2 := by constructor <;> intro h <;> linarith

theorem exercise90 (x y : ℝ) :
    (-2 ≤ x ∧ y = Real.sqrt (x+2)) ↔ (0 ≤ x+2 ∧ y = Real.sqrt (x+2)) := by
  constructor <;> rintro ⟨h,k⟩ <;> exact ⟨by linarith, k⟩

theorem exercise91 (x y : ℝ) :
    (0 ≤ x ∧ y = -Real.sqrt x-1) ↔ (0 ≤ x ∧ -(y+1) = Real.sqrt x) := by
  constructor <;> rintro ⟨h,k⟩ <;> exact ⟨h, by linarith⟩

/-- Piecewise graph in the figure on PDF p. 54. -/
def tent (x y : ℝ) : Prop :=
  (-3 ≤ x ∧ x ≤ -1 ∧ y = x+3) ∨
  (-1 ≤ x ∧ x ≤ 1 ∧ y = 2) ∨ (1 ≤ x ∧ x ≤ 3 ∧ y = 3-x)

theorem exercise92 (x y : ℝ) :
    tent x (y-1) ↔
      (-3 ≤ x ∧ x ≤ -1 ∧ y = x+4) ∨
      (-1 ≤ x ∧ x ≤ 1 ∧ y = 3) ∨ (1 ≤ x ∧ x ≤ 3 ∧ y = 4-x) := by
  unfold tent
  constructor <;> rintro (⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩)
  · exact Or.inl ⟨a,b,by linarith⟩
  · exact Or.inr (Or.inl ⟨a,b,by linarith⟩)
  · exact Or.inr (Or.inr ⟨a,b,by linarith⟩)
  · exact Or.inl ⟨a,b,by linarith⟩
  · exact Or.inr (Or.inl ⟨a,b,by linarith⟩)
  · exact Or.inr (Or.inr ⟨a,b,by linarith⟩)

theorem exercise93 (x y : ℝ) :
    tent (x-1) (y-2) ↔
      (-2 ≤ x ∧ x ≤ 0 ∧ y = x+4) ∨
      (0 ≤ x ∧ x ≤ 2 ∧ y = 4) ∨ (2 ≤ x ∧ x ≤ 4 ∧ y = 6-x) := by
  unfold tent
  constructor <;> rintro (⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩)
  · left; exact ⟨by linarith, by linarith, by linarith⟩
  · right; left; exact ⟨by linarith, by linarith, by linarith⟩
  · right; right; exact ⟨by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith⟩
  · right; left; exact ⟨by linarith, by linarith, by linarith⟩
  · right; right; exact ⟨by linarith, by linarith, by linarith⟩

def piece94 (x : ℝ) := if x ≤ 0 then 4*x+3 else -x+1
def piece95 (x : ℝ) := if x < 0 then x^2-3 else 4*x-3
def piece96 (x : ℝ) := if x ≤ 5 then x+1 else 4
def piece97 (x : ℝ) := if x ≠ 2 then 3/(x-2) else 4

theorem exercise94 (x y : ℝ) :
    piece94 (-3) = -9 ∧ piece94 0 = 3 ∧ piece94 2 = -1 ∧
    (y = piece94 x ↔ (x ≤ 0 ∧ y = 4*x+3) ∨ (0 < x ∧ y = -x+1)) := by
  refine ⟨by norm_num [piece94], by norm_num [piece94], by norm_num [piece94], ?_⟩
  rw [piece94, branches, not_le]

theorem exercise95 (x y : ℝ) :
    piece95 (-4) = 13 ∧ piece95 0 = -3 ∧ piece95 2 = 5 ∧
    (y = piece95 x ↔ (x < 0 ∧ y = x^2-3) ∨ (0 ≤ x ∧ y = 4*x-3)) := by
  refine ⟨by norm_num [piece95], by norm_num [piece95], by norm_num [piece95], ?_⟩
  rw [piece95, branches, not_lt]

theorem exercise96 (x y : ℝ) :
    piece96 0 = 1 ∧ piece96 Real.pi = Real.pi+1 ∧ piece96 5 = 6 ∧
    (y = piece96 x ↔ (x ≤ 5 ∧ y = x+1) ∨ (5 < x ∧ y = 4)) := by
  have hp : Real.pi ≤ 5 := by linarith [Real.pi_le_four]
  refine ⟨by norm_num [piece96], by simp [piece96,hp], by norm_num [piece96], ?_⟩
  rw [piece96, branches, not_le]

theorem exercise97 (x y : ℝ) :
    piece97 0 = -3/2 ∧ piece97 (-4) = -1/2 ∧ piece97 2 = 4 ∧
    (y = piece97 x ↔ (x ≠ 2 ∧ y = 3/(x-2)) ∨ (x = 2 ∧ y = 4)) := by
  refine ⟨by norm_num [piece97], by norm_num [piece97], by norm_num [piece97], ?_⟩
  rw [piece97, branches, not_not]

/-! ### Exercises 98–102. Classifications and counterexamples -/

theorem exercise98 (x : ℝ) (h : 7*x-2 ≠ 0) :
    basicOperations (.div (.add (.mul (.const 4) .input) (.const 1))
      (.add (.mul (.const 7) .input) (.const (-2)))) ∧
    (4*x+1)/(7*x-2)*(7*x-2) = 4*x+1 :=
  ⟨by simp [basicOperations], div_mul_cancel₀ _ h⟩

/-- The cube-root graph is invariant under reflection through the origin. -/
theorem exercise99 (x y : ℝ) :
    (∃ z : ℝ, z^3 = x) ∧ (y^3 = x ↔ (-y)^3 = -x) := by
  refine ⟨cubeRootExists x, ?_⟩
  constructor <;> intro h <;> linarith

/-- Classification by operations, as in Example 1.18. -/
theorem exercise100 : ¬ basicOperations (.logarithm .input) := by
  simp [basicOperations]

/-- A fixed power need not be exponential. Squaring vanishes at zero
whereas every real exponential with positive base takes value one. -/
theorem exercise101 : ¬ ∃ b : ℝ, ∀ x : ℝ, x^2 = b^x := by
  rintro ⟨b,h⟩
  have e := h 0
  norm_num at e

theorem exercise102 (n : ℕ) : ¬ ∃ y : ℝ, y^(2*n) = -1 := by
  rintro ⟨y,h⟩
  rw [pow_mul] at h
  have hn := pow_nonneg (sq_nonneg y) n
  linarith

/-! ### Exercises 103–112. Linear models with units and thresholds -/

/-- Dollars after t years. Depreciation extrapolated to zero at 7.5 years. -/
def equipment (t : ℝ) := 20500-8200*t/3

theorem exercise103 (t : ℝ) :
    equipment 0 = 20500 ∧ equipment 3 = 12300 ∧ (equipment t = 0 ↔ t = 7.5) ∧
    equipment 5 = 20500/3 ∧ (equipment t = 3000 ↔ t = 525/82) := by
  unfold equipment
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, ?_⟩ <;>
    constructor <;> intro h <;> linarith

/-- Billions of dollars, t years from 2012. The continuous model crosses
60 during 2015. The first integer year at or above 60 is 2016. -/
def holidaySales (t : ℝ) := 42.3+5.8*t

theorem exercise104 (t : ℝ) :
    holidaySales 0 = 42.3 ∧ holidaySales 1 = 48.1 ∧
    holidaySales (t+1)-holidaySales t = 5.8 ∧
    (holidaySales t = 60 ↔ t = 177/58) ∧ holidaySales 3 < 60 ∧ 60 ≤ holidaySales 4 := by
  unfold holidaySales
  refine ⟨by norm_num, by norm_num, by ring, ?_, by norm_num, by norm_num⟩
  constructor <;> intro h <;> linarith

/-- Cent-denominated integer condition avoids rounding the profit threshold. -/
theorem exercise105 (n : ℕ) :
    line 0.75 125 160 = 245 ∧ (12500+75*n < 150*n ↔ 167 ≤ n) := by
  exact ⟨by norm_num [line], by omega⟩

theorem exercise106 (t : ℝ) :
    let P := line (125000/9) 250000
    P 0 = 250000 ∧ P 18 = 500000 ∧ P (t+1)-P t = 125000/9 ∧ P 15 = 1375000/3 := by
  dsimp only [line]
  exact ⟨by norm_num, by norm_num, by ring, by norm_num⟩

theorem exercise107 (t : ℝ) :
    line (-1500) 26000 4 = 20000 ∧
    line (-1500) 26000 (t+1)-line (-1500) 26000 t = -1500 := by
  unfold line
  constructor <;> ring

/-- Signed value change in dollars per year. -/
theorem exercise108 : slope 0 432000 35 60500 = -74300/7 := by norm_num [slope]

/-- The cost scale in the question is thousands of dollars. -/
theorem exercise109 : 1000*line 10.50 28500 175 = 30337500 := by norm_num [line]

/-- Pages typed as a continuous estimate with time in minutes. -/
theorem exercise110 (t : ℝ) :
    let pages := line (1/9) (-1)
    pages 45 = 4 ∧ pages 90 = 9 ∧ pages 120 = 37/3 ∧ (pages t = 20 ↔ t = 189) := by
  dsimp only [line]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  constructor <;> intro h <;> linarith

theorem exercise111 : line 1.8576 68.052 15 = 95.916 := by norm_num [line]

/-- A 65 percent yield gives expected enrollment, not a guarantee.
The inequality after clearing the denominator is exact for integer offers. -/
theorem exercise112 (n : ℕ) (x : ℝ) :
    line 0.65 0 x = 65*x/100 ∧ (1350*100 ≤ 65*n ↔ 2077 ≤ n) := by
  exact ⟨by unfold line; ring, by omega⟩

end PhysicsDegree.Calculus.Classes
end
