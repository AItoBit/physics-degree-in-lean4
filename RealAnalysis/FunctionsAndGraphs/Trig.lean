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
namespace PhysicsDegree.Calculus.Trig

/-! ## Calculus Volume 1, §1.3, PDF pp. 56–71

Angles are in radians unless a conversion is explicit. Trigonometric
quotients are used only on the indicated domains. Graph specifications
use equations, exact extrema, and periods in place of raster sketches.
-/

open Real

def radians (d : ℝ) : ℝ := d*π/180
def degrees (x : ℝ) : ℝ := x*180/π

theorem conversionInverse (d x : ℝ) :
    degrees (radians d) = d ∧ radians (degrees x) = x := by
  unfold degrees radians
  have hp := Real.pi_ne_zero
  constructor <;> field_simp <;> ring

theorem example22 : radians 225 = 5*π/4 ∧ degrees (5*π/3) = 300 := by
  unfold degrees radians
  have hp := Real.pi_ne_zero
  constructor <;> field_simp <;> ring

theorem checkpoint17 : radians 210 = 7*π/6 ∧ degrees (11*π/6) = 330 := by
  unfold degrees radians
  have hp := Real.pi_ne_zero
  constructor <;> field_simp <;> ring

/-- Circle coordinates recover the radius and the six triangle ratios.
The order throughout is sine, cosine, tangent, cotangent, secant, cosecant. -/
def ratios (a b c : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (a/c, b/c, a/b, b/a, c/b, c/a)

theorem circularRatios (r x : ℝ) (hr : 0 < r)
    (hs : sin x ≠ 0) (hc : cos x ≠ 0) :
    (r*sin x)^2 + (r*cos x)^2 = r^2 ∧
    ratios (r*sin x) (r*cos x) r =
      (sin x, cos x, tan x, cos x/sin x, 1/cos x, 1/sin x) := by
  constructor
  · rw [mul_pow, mul_pow, ← mul_add, sin_sq_add_cos_sq, mul_one]
  · simp only [ratios, tan_eq_sin_div_cos, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp

theorem example23 :
    sin (2*π/3) = √3/2 ∧ cos (-(5*π/6)) = -(√3/2) ∧ tan (15*π/4) = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show 2*π/3 = π-π/3 by ring, sin_pi_sub, sin_pi_div_three]
  · rw [cos_neg, show 5*π/6 = π-π/6 by ring, cos_pi_sub, cos_pi_div_six]
  · rw [show 15*π/4 = -(π/4)+π+π+π+π by ring, tan_add_pi, tan_add_pi,
      tan_add_pi, tan_add_pi, tan_neg, tan_pi_div_four]

theorem checkpoint18 : cos (3*π/4) = -(√2/2) ∧ sin (-(π/6)) = -(1/2) := by
  rw [show 3*π/4 = π-π/4 by ring, cos_pi_sub, cos_pi_div_four, sin_neg,
    sin_pi_div_six]
  exact ⟨rfl, rfl⟩

/-- Ramp length in feet, exact rather than rounded. -/
theorem example24 (length : ℝ) (hl : 0 < length)
    (slope : sin (radians 10) = 4/length) :
    length = 4/sin (π/18) := by
  rw [show π/18 = radians 10 by unfold radians; ring, slope]
  field_simp

theorem checkpoint19 (distance : ℝ) (ladder : distance = 20*cos (radians 60)) :
    distance = 10 := by
  rw [ladder, show radians 60 = π/3 by unfold radians; ring, cos_pi_div_three]
  norm_num

/-- A cosine level set consists of two angle classes, possibly identical. -/
theorem cosineClasses (x a : ℝ) :
    cos x = cos a ↔ (∃ n : ℤ, x = a+n*(2*π)) ∨ (∃ n : ℤ, x = -a+n*(2*π)) := by
  constructor
  · intro h
    have hz : sin ((x-a)/2)*sin ((x+a)/2) = 0 := by
      have q := cos_sub ((x-a)/2) ((x+a)/2)
      have p := cos_add ((x-a)/2) ((x+a)/2)
      rw [show (x-a)/2-(x+a)/2 = -a by ring, cos_neg] at q
      rw [show (x-a)/2+(x+a)/2 = x by ring] at p
      linarith
    rcases mul_eq_zero.mp hz with left | right
    · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp left
      exact Or.inl ⟨n, by linarith⟩
    · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp right
      exact Or.inr ⟨n, by linarith⟩
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · rw [cos_add_int_mul_two_pi]
    · rw [cos_add_int_mul_two_pi, cos_neg]

theorem cosineZeros (x : ℝ) :
    cos x = 0 ↔ ∃ n : ℤ, x = π/2 + n*π := by
  have shift : cos x = 0 ↔ sin (x-π/2) = 0 := by rw [sin_sub_pi_div_two, neg_eq_zero]
  rw [shift, sin_eq_zero_iff]
  constructor <;> rintro ⟨n, hn⟩ <;> exact ⟨n, by linarith⟩

theorem example25 (x : ℝ) :
    1+cos (2*x) = cos x ↔
      (∃ n : ℤ, x = π/2+n*π) ∨ (∃ n : ℤ, x = π/3+n*(2*π)) ∨
      (∃ n : ℤ, x = -(π/3)+n*(2*π)) := by
  rw [← cosineZeros, ← cosineClasses, cos_pi_div_three, cos_two_mul]
  constructor
  · intro h
    have eq : cos x*(cos x-1/2) = 0 := by linarith
    simpa only [sub_eq_zero] using mul_eq_zero.mp eq
  · rintro (h|h) <;> rw [h] <;> norm_num

theorem example25b (x : ℝ) (hc : cos x ≠ 0) :
    sin (2*x) = tan x ↔
    (∃ n : ℤ, (n : ℝ)*π = x) ∨ (∃ n : ℤ, x = π/4+n*π/2) := by
  have z : cos (2*x) = 0 ↔ ∃ n : ℤ, x = π/4+n*π/2 := by
    rw [cosineZeros]
    constructor <;> rintro ⟨n, hn⟩ <;> exact ⟨n, by linarith⟩
  rw [← z, ← sin_eq_zero_iff, ← mul_eq_zero, cos_two_mul, sin_two_mul,
    tan_eq_sin_div_cos, eq_div_iff hc]
  constructor <;> intro h <;> linarith

/-- Solve via cos(2x) = 1 - 2 sin²(x), then shift to cosine classes. -/
theorem checkpoint20 (x : ℝ) :
    cos (2*x) = sin x ↔ sin x = 1/2 ∨ sin x = -1 := by
  have eq : cos (2*x) = 1-2*(sin x)^2 := by
    rw [cos_two_mul]
    linarith [sin_sq_add_cos_sq x]
  rw [eq]
  constructor
  · intro h
    have z : (sin x-1/2)*(sin x-(-1)) = 0 := by linarith
    simpa only [sub_eq_zero] using mul_eq_zero.mp z
  · rintro (h|h) <;> rw [h] <;> norm_num

theorem example26 (x : ℝ) (hc : cos x ≠ 0) :
    1+(tan x)^2 = (1/cos x)^2 := by
  rw [tan_eq_sin_div_cos]
  field_simp
  <;> linarith [sin_sq_add_cos_sq x]

theorem checkpoint21 (x : ℝ) (hs : sin x ≠ 0) :
    1+(cos x/sin x)^2 = (1/sin x)^2 := by
  field_simp
  <;> linarith [sin_sq_add_cos_sq x]

/-- Basic reciprocal periods, understood where the original quotients exist. -/
theorem basicPeriods (x : ℝ) :
    sin (x+2*π) = sin x ∧ cos (x+2*π) = cos x ∧ tan (x+π) = tan x ∧
    cos (x+π)/sin (x+π) = cos x/sin x ∧ 1/sin (x+2*π) = 1/sin x ∧
    1/cos (x+2*π) = 1/cos x := by
  simp [sin_add_two_pi, cos_add_two_pi, tan_add_pi, sin_add_pi, cos_add_pi]

/-- A graph certificate records the equation with a signed phase shift,
the amplitude, the least positive period and the range bounds. The phase
offset q is zero for cosine and π/2 for sine. -/
def wave (f : ℝ → ℝ) (a b s d q amplitude period : ℝ) : Prop :=
  (∀ x, f x = a*cos (b*(x-s)-q)+d) ∧ |a| = amplitude ∧
  0 < period ∧ Function.Periodic f period ∧
  (∀ t, 0 < t → Function.Periodic f t → period ≤ t) ∧
  (∀ x, |f x-d| ≤ amplitude) ∧
  (∃ x, f x = a+d) ∧ (∃ x, f x = -a+d)

theorem certifyWave {f : ℝ → ℝ} {a b s d q A p : ℝ}
    (eq : ∀ x, f x = a*cos (b*(x-s)-q)+d) (ha : a ≠ 0)
    (hb : 0 < b) (amp : |a| = A) (turn : b*p = 2*π) :
    wave f a b s d q A p := by
  have hp := Real.pi_pos
  have peak : b*(q/b+s-s)-q = 0 := by field_simp <;> ring
  refine ⟨eq, amp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hb.le h]
  · intro x
    rw [eq, eq x, show b*(x+p-s)-q = (b*(x-s)-q)+2*π by linarith,
      cos_add_two_pi]
  · intro t ht periodic
    have test := periodic (q/b+s)
    rw [eq, eq (q/b+s), peak, cos_zero,
      show b*(q/b+s+t-s)-q = b*t by linarith] at test
    have one : cos (b*t) = 1 := mul_left_cancel₀ ha (add_right_cancel test)
    by_contra! small
    have upper : b*t < 2*π := by linarith [mul_lt_mul_of_pos_left small hb]
    have lower := mul_pos hb ht
    exact lower.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith) upper).mp one)
  · intro x
    rw [eq, add_sub_cancel_right, abs_mul, ← amp]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (abs_cos_le_one (b*(x-s)-q)) (abs_nonneg a)
  · refine ⟨q/b+s, ?_⟩
    rw [eq, peak, cos_zero, mul_one]
  · refine ⟨(q+π)/b+s, ?_⟩
    rw [eq, show b*((q+π)/b+s-s)-q = π by field_simp <;> ring, cos_pi]
    ring

theorem example27 : wave (fun x => 3*sin (2*(x-π/4))+1) 3 2 (π/4) 1 (π/2) 3 (π) := by
  apply certifyWave
  · intro x
    rw [cos_sub_pi_div_two] <;> ring_nf
  · norm_num
  · positivity
  · norm_num
  · ring

theorem checkpoint22 : wave (fun x => 3*sin (4*x)-5) 3 4 0 (-5) (π/2) 3 (π/2) := by
  apply certifyWave
  · intro x
    rw [cos_sub_pi_div_two] <;> ring_nf
  · norm_num
  · positivity
  · norm_num
  · ring

theorem exercise113 : radians (240) = 4*π/3 := by unfold radians; ring

theorem exercise114 : radians (15) = π/12 := by unfold radians; ring

theorem exercise115 : radians (-60) = -π/3 := by unfold radians; ring

theorem exercise116 : radians (-225) = -5*π/4 := by unfold radians; ring

theorem exercise117 : radians (330) = 11*π/6 := by unfold radians; ring

theorem exercise118 : degrees (π/2) = 90 := by
  unfold degrees
  have hp := Real.pi_ne_zero
  field_simp <;> ring

theorem exercise119 : degrees (7*π/6) = 210 := by
  unfold degrees
  have hp := Real.pi_ne_zero
  field_simp <;> ring

theorem exercise120 : degrees (11*π/2) = 990 := by
  unfold degrees
  have hp := Real.pi_ne_zero
  field_simp <;> ring

theorem exercise121 : degrees (-3*π) = -540 := by
  unfold degrees
  have hp := Real.pi_ne_zero
  field_simp <;> ring

theorem exercise122 : degrees (5*π/12) = 75 := by
  unfold degrees
  have hp := Real.pi_ne_zero
  field_simp <;> ring

theorem exercise123 : cos (4*π/3) = -(1/2) := by
  rw [show 4*π/3 = π/3+π by ring, cos_add_pi, cos_pi_div_three]

theorem exercise124 : tan (19*π/4) = -1 := by
  rw [show 19*π/4 = 15*π/4+π by ring, tan_add_pi]
  exact example23.2.2

theorem exercise125 : sin (-(3*π/4)) = -(√2/2) := by
  rw [sin_neg, show 3*π/4 = π-π/4 by ring, sin_pi_sub, sin_pi_div_four]

theorem exercise126 : 1/cos (π/6) = 2*√3/3 := by
  rw [cos_pi_div_six]
  have h : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : √3 ≠ 0 := by positivity
  field_simp <;> linarith

theorem exercise127 : sin (π/12) = (√2*√3-√2)/4 := by
  rw [show π/12 = π/4-π/6 by ring, sin_sub, sin_pi_div_four, cos_pi_div_four,
    sin_pi_div_six, cos_pi_div_six]
  ring

theorem exercise128 : cos (5*π/12) = (√2*√3-√2)/4 := by
  rw [show 5*π/12 = π/2-π/12 by ring, cos_pi_div_two_sub, exercise127]

/-! ### Right triangles and circle points

The ordered tuple gives exact values without intermediate rounding.
Unknown lengths are positive. Points on the circle have hypotenuse 1. -/

theorem exercise129 (b : ℝ) (sign : 0 < b)
    (pythagoras : (4)^2 + (b)^2 = (7)^2) :
    b = √33 ∧ ratios (4) (b) (7) =
      (4/7, √33/7, 4/√33, √33/4, 7/√33, 7/4) := by
  have found : b = √33 := by
    have eq : b^2 = 33 := by linarith
    rw [← eq, Real.sqrt_sq sign.le]
  refine ⟨found, ?_⟩
  rw [found]
  rfl

theorem exercise130 (b : ℝ) (sign : 0 < b)
    (pythagoras : (21)^2 + (b)^2 = (29)^2) :
    b = 20 ∧ ratios (21) (b) (29) =
      (21/29, 20/29, 21/20, 20/21, 29/20, 29/21) := by
  have found : b = 20 := by
    have z : (b-(20))*(b+(20)) = 0 := by linarith
    rcases mul_eq_zero.mp z with h|h <;> linarith
  refine ⟨found, ?_⟩
  rw [found]
  norm_num [ratios]

theorem exercise131 (c : ℝ) (sign : 0 < c)
    (pythagoras : (85.3)^2 + (125.5)^2 = (c)^2) :
    c = √23026.34 ∧ ratios (85.3) (125.5) (c) =
      (85.3/√23026.34, 125.5/√23026.34, 85.3/125.5, 125.5/85.3, √23026.34/125.5, √23026.34/85.3) := by
  have found : c = √23026.34 := by
    have eq : c^2 = 23026.34 := by linarith
    rw [← eq, Real.sqrt_sq sign.le]
  refine ⟨found, ?_⟩
  rw [found]
  rfl

theorem exercise132 (a : ℝ) (sign : 0 < a)
    (pythagoras : (a)^2 + (40)^2 = (41)^2) :
    a = 9 ∧ ratios (a) (40) (41) =
      (9/41, 40/41, 9/40, 40/9, 41/40, 41/9) := by
  have found : a = 9 := by
    have z : (a-(9))*(a+(9)) = 0 := by linarith
    rcases mul_eq_zero.mp z with h|h <;> linarith
  refine ⟨found, ?_⟩
  rw [found]
  norm_num [ratios]

theorem exercise133 (c : ℝ) (sign : 0 < c)
    (pythagoras : (84)^2 + (13)^2 = (c)^2) :
    c = 85 ∧ ratios (84) (13) (c) =
      (84/85, 13/85, 84/13, 13/84, 85/13, 85/84) := by
  have found : c = 85 := by
    have z : (c-(85))*(c+(85)) = 0 := by linarith
    rcases mul_eq_zero.mp z with h|h <;> linarith
  refine ⟨found, ?_⟩
  rw [found]
  norm_num [ratios]

theorem exercise134 (a : ℝ) (sign : 0 < a)
    (pythagoras : (a)^2 + (28)^2 = (35)^2) :
    a = 21 ∧ ratios (a) (28) (35) =
      (21/35, 28/35, 21/28, 28/21, 35/28, 35/21) := by
  have found : a = 21 := by
    have z : (a-(21))*(a+(21)) = 0 := by linarith
    rcases mul_eq_zero.mp z with h|h <;> linarith
  refine ⟨found, ?_⟩
  rw [found]
  norm_num [ratios]

theorem exercise135 (y : ℝ) (sign : 0 < y)
    (pythagoras : (y)^2 + (7/25)^2 = (1)^2) :
    y = 24/25 ∧ ratios (y) (7/25) (1) =
      (24/25, 7/25, 24/7, 7/24, 25/7, 25/24) := by
  have found : y = 24/25 := by
    have z : (y-(24/25))*(y+(24/25)) = 0 := by linarith
    rcases mul_eq_zero.mp z with h|h <;> linarith
  refine ⟨found, ?_⟩
  rw [found]
  norm_num [ratios]

theorem exercise136 (y : ℝ) (sign : y < 0)
    (pythagoras : (y)^2 + (-15/17)^2 = (1)^2) :
    y = -8/17 ∧ ratios (y) (-15/17) (1) =
      (-8/17, -15/17, 8/15, 15/8, -17/15, -17/8) := by
  have found : y = -8/17 := by
    have z : (y-(-8/17))*(y+(-8/17)) = 0 := by linarith
    rcases mul_eq_zero.mp z with h|h <;> linarith
  refine ⟨found, ?_⟩
  rw [found]
  norm_num [ratios]

theorem exercise137 (x : ℝ) (sign : x < 0)
    (pythagoras : (√7/3)^2 + (x)^2 = (1)^2) :
    x = -√2/3 ∧ ratios (√7/3) (x) (1) =
      (√7/3, -√2/3, -√7*√2/2, -√2*√7/7, -3*√2/2, 3*√7/7) := by
  have h7 : (√7)^2 = 7 := Real.sq_sqrt (by norm_num)
  have h2 : (√2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have p7 : 0 < √7 := by positivity
  have p2 : 0 < √2 := by positivity
  have found : x = -√2/3 := by
    have eq : (x+√2/3)*(x-√2/3) = 0 := by linarith
    rcases mul_eq_zero.mp eq with h|h <;> linarith
  refine ⟨found, ?_⟩
  rw [found]
  simp only [ratios, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring_nf <;> nlinarith

theorem exercise138 (x : ℝ) (sign : 0 < x)
    (pythagoras : (-√15/4)^2 + (x)^2 = (1)^2) :
    x = 1/4 ∧ ratios (-√15/4) (x) (1) =
      (-√15/4, 1/4, -√15, -√15/15, 4, -4*√15/15) := by
  have h15 : (√15)^2 = 15 := Real.sq_sqrt (by norm_num)
  have p15 : 0 < √15 := by positivity
  have found : x = 1/4 := by
    have z : (x-(1/4))*(x+(1/4)) = 0 := by linarith
    rcases mul_eq_zero.mp z with h|h <;> linarith
  refine ⟨found, ?_⟩
  rw [found]
  simp only [ratios, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring_nf <;> nlinarith

theorem exercise139 (x : ℝ) (hs : sin x ≠ 0) (hc : cos x ≠ 0) :
    (tan x)^2 + sin x*(1/sin x) = (1/cos x)^2 := by
  rw [← example26 x hc]; field_simp <;> ring

theorem exercise140 (x : ℝ) (hs : sin x ≠ 0) (hc : cos x ≠ 0) :
    1/cos x*sin x*(cos x/sin x) = 1 := by
  field_simp <;> linarith [sin_sq_add_cos_sq x]

theorem exercise141 (x : ℝ) (hc : cos x ≠ 0) :
    (tan x)^2/(1/cos x)^2 = (sin x)^2 := by
  rw [tan_eq_sin_div_cos]
  field_simp <;> linarith [sin_sq_add_cos_sq x]

theorem exercise142 (x : ℝ) (hc : cos x ≠ 0) :
    1/cos x-cos x = sin x*tan x := by
  rw [tan_eq_sin_div_cos]
  field_simp <;> linarith [sin_sq_add_cos_sq x]

theorem exercise143 (x : ℝ) (hc : cos x ≠ 0) :
    (1+tan x)^2-2*tan x = (1/cos x)^2 := by
  rw [← example26 x hc]; ring

theorem exercise144 (x : ℝ) (hs : sin x ≠ 0) :
    sin x*(1/sin x-sin x) = (cos x)^2 := by
  field_simp <;> linarith [sin_sq_add_cos_sq x]

theorem exercise145 (x : ℝ) (hs : sin x ≠ 0) (hu : 1+cos x ≠ 0) :
    cos x/sin x + sin x/(1+cos x) = 1/sin x := by
  field_simp <;> linarith [sin_sq_add_cos_sq x]

theorem exercise146 (x : ℝ) (hs : sin x ≠ 0) (hc : cos x ≠ 0) :
    (1+(tan x)^2)/(1+(cos x/sin x)^2) = (tan x)^2 := by
  rw [example26 x hc, checkpoint21 x hs, tan_eq_sin_div_cos]
  field_simp <;> ring

theorem exercise147 (x : ℝ) (hs : sin x ≠ 0) (hc : cos x ≠ 0) :
    (tan x*(cos x/sin x))/(1/sin x) = sin x := by
  rw [tan_eq_sin_div_cos]
  field_simp <;> linarith [sin_sq_add_cos_sq x]

theorem exercise148 (x : ℝ) (hs : sin x ≠ 0) (hc : cos x ≠ 0) :
    (1/cos x)^2/tan x = (1/cos x)*(1/sin x) := by
  rw [tan_eq_sin_div_cos]
  field_simp <;> linarith [sin_sq_add_cos_sq x]

theorem exercise149 (x : ℝ) (hs : sin x ≠ 0) (hc : cos x ≠ 0) :
    sin x/(1/sin x) + cos x/(1/cos x) = 1 := by
  field_simp <;> linarith [sin_sq_add_cos_sq x]

theorem exercise150 (x : ℝ) (hs : sin x ≠ 0) (hv : cos x+1 ≠ 0) :
    sin x/(cos x+1) + (cos x-1)/sin x = 0 := by
  field_simp <;> linarith [sin_sq_add_cos_sq x]

theorem exercise151 (x : ℝ) (hs : sin x ≠ 0) (hc : cos x ≠ 0) :
    cos x/sin x + tan x = (1/cos x)*(1/sin x) := by
  rw [tan_eq_sin_div_cos]
  field_simp <;> linarith [sin_sq_add_cos_sq x]

theorem exercise152 (x : ℝ) (hc : cos x ≠ 0) :
    (sin x)^2+(tan x)^2+(cos x)^2 = (1/cos x)^2 := by
  rw [← example26 x hc]; linarith [sin_sq_add_cos_sq x]

theorem exercise153 (x : ℝ) (hc : cos x ≠ 0) (hp : 1+sin x ≠ 0) (hm : 1-sin x ≠ 0) :
    1/(1-sin x)+1/(1+sin x) = 2*(1/cos x)^2 := by
  field_simp <;> linarith [sin_sq_add_cos_sq x]

theorem exercise154 (x : ℝ) (hs : sin x ≠ 0) (hc : cos x ≠ 0) :
    (tan x-cos x/sin x)/(sin x*cos x) = (1/cos x)^2-(1/sin x)^2 := by
  rw [tan_eq_sin_div_cos]
  field_simp <;> linarith [sin_sq_add_cos_sq x]

/-! ### Complete solution sets on the half-open turn [0,2π). -/

theorem cosineTurn {x a : ℝ} (hx : 0 ≤ x) (hu : x < 2*π)
    (ha : 0 ≤ a) (hb : a ≤ π) :
    cos x = cos a ↔ x = a ∨ x = 2*π-a := by
  constructor
  · intro h
    by_cases small : x ≤ π
    · exact Or.inl (Real.injOn_cos ⟨hx, small⟩ ⟨ha, hb⟩ h)
    · have eq : 2*π-x = a := Real.injOn_cos
        ⟨by linarith, by linarith⟩ ⟨ha, hb⟩ (by rw [cos_two_pi_sub, h])
      exact Or.inr (by linarith)
  · rintro (rfl|rfl)
    · rfl
    · rw [cos_two_pi_sub]

theorem sineZeroTurn {x : ℝ} (hx : 0 ≤ x) (hu : x < 2*π) :
    sin x = 0 ↔ x = 0 ∨ x = π := by
  have hp := Real.pi_pos
  constructor
  · intro h
    by_cases low : x < π
    · left
      exact (sin_eq_zero_iff_of_lt_of_lt (by linarith : -π < x) low).mp h
    · have hz : sin (x-π) = 0 := by rw [sin_sub_pi, h, neg_zero]
      have eq := (sin_eq_zero_iff_of_lt_of_lt (by linarith : -π < x-π)
        (by linarith)).mp hz
      exact Or.inr (by linarith)
  · rintro (rfl|rfl) <;> simp

theorem exercise155 (x : ℝ) (hx : 0 ≤ x) (hu : x < 2*π) :
    2*sin x-1 = 0 ↔ x = π/6 ∨ x = 5*π/6 := by
  have hp := Real.pi_pos
  constructor
  · intro h
    by_cases low : x ≤ π/2
    · left
      apply Real.injOn_sin ⟨by linarith, low⟩ ⟨by linarith, by linarith⟩
      rw [sin_pi_div_six]
      linarith
    · have eq : cos (x-π/2) = cos (π/3) := by
        rw [cos_sub_pi_div_two, cos_pi_div_three]
        linarith
      rcases (cosineTurn (by linarith : 0 ≤ x-π/2) (by linarith)
        (by linarith : 0 ≤ π/3) (by linarith)).mp eq with e|e <;> right <;> linarith
  · rintro (rfl|rfl)
    · rw [sin_pi_div_six]; norm_num
    · rw [show 5*π/6 = π-π/6 by ring, sin_pi_sub, sin_pi_div_six]; norm_num

theorem exercise156 (x : ℝ) (hx : 0 ≤ x) (hu : x < 2*π) :
    1+cos x = 1/2 ↔ x = 2*π/3 ∨ x = 4*π/3 := by
  have hp := Real.pi_pos
  have roots := cosineTurn hx hu (by linarith : 0 ≤ 2*π/3) (by linarith)
  rw [show 2*π-2*π/3 = 4*π/3 by ring] at roots
  rw [← roots, show cos (2*π/3) = -(1/2) by
    rw [show 2*π/3 = π-π/3 by ring, cos_pi_sub, cos_pi_div_three]]
  constructor <;> intro h <;> linarith

theorem exercise158 (x : ℝ) (hx : 0 ≤ x) (hu : x < 2*π) :
    4*(sin x)^2-2 = 0 ↔
      (x = π/4 ∨ x = 7*π/4) ∨ (x = 3*π/4 ∨ x = 5*π/4) := by
  have hp := Real.pi_pos
  have a := cosineTurn hx hu (by linarith : 0 ≤ π/4) (by linarith)
  have b := cosineTurn hx hu (by linarith : 0 ≤ 3*π/4) (by linarith)
  rw [show 2*π-π/4 = 7*π/4 by ring] at a
  rw [show 2*π-3*π/4 = 5*π/4 by ring] at b
  rw [← a, ← b, cos_pi_div_four, checkpoint18.1]
  have sq : (√2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have unit := sin_sq_add_cos_sq x
  constructor
  · intro h
    have z : (cos x-√2/2)*(cos x-(-(√2/2))) = 0 := by linarith
    simpa only [sub_eq_zero] using mul_eq_zero.mp z
  · rintro (h|h) <;> rw [h] at unit <;> linarith

theorem exercise157 (x : ℝ) (hx : 0 ≤ x) (hu : x < 2*π) (hc : cos x ≠ 0) :
    2*(tan x)^2 = 2 ↔
      (x = π/4 ∨ x = 7*π/4) ∨ (x = 3*π/4 ∨ x = 5*π/4) := by
  rw [← exercise158 x hx hu, tan_eq_sin_div_cos, div_pow, ← mul_div_assoc,
    div_eq_iff (pow_ne_zero 2 hc)]
  constructor <;> intro h <;> linarith [sin_sq_add_cos_sq x]

theorem exercise159 (x : ℝ) (hx : 0 ≤ x) (hu : x < 2*π) (hs : sin x ≠ 0) :
    √3*(cos x/sin x)+1 = 0 ↔ x = 2*π/3 ∨ x = 5*π/3 := by
  have hp := Real.pi_pos
  have zero : √3*(cos x/sin x)+1 = 0 ↔ sin (x-2*π/3) = 0 := by
    rw [← mul_div_assoc, show (2*π/3) = π-π/3 by ring, sin_sub, sin_pi_sub,
      cos_pi_sub, sin_pi_div_three, cos_pi_div_three]
    constructor
    · intro h
      have e : √3*cos x/sin x = -1 := by linarith
      have g := (div_eq_iff hs).mp e
      linarith
    · intro h
      have e : √3*cos x/sin x = -1 := (div_eq_iff hs).mpr (by linarith)
      linarith
  rw [zero]
  constructor
  · intro h
    by_cases low : x-2*π/3 < π
    · have eq := (sin_eq_zero_iff_of_lt_of_lt (by linarith : -π < x-2*π/3) low).mp h
      exact Or.inl (by linarith)
    · rcases (sineZeroTurn (by linarith : 0 ≤ x-2*π/3) (by linarith)).mp h with e|e <;>
        right <;> linarith
  · rintro (rfl|rfl)
    · simp
    · rw [show 5*π/3-2*π/3 = π by ring, sin_pi]

theorem exercise160 (x : ℝ) (hx : 0 ≤ x) (hu : x < 2*π) (hc : cos x ≠ 0) :
    3*(1/cos x)-2*√3 = 0 ↔ x = π/6 ∨ x = 11*π/6 := by
  have hp := Real.pi_pos
  have roots := cosineTurn hx hu (by linarith : 0 ≤ π/6) (by linarith)
  rw [show 2*π-π/6 = 11*π/6 by ring] at roots
  rw [← roots, cos_pi_div_six, sub_eq_zero, ← mul_div_assoc, div_eq_iff hc]
  have sq : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    apply mul_left_cancel₀ (show √3 ≠ 0 by positivity)
    linarith
  · intro h
    rw [h]
    linarith

theorem exercise161 (x : ℝ) (hx : 0 ≤ x) (hu : x < 2*π) :
    2*cos x*sin x = sin x ↔ (x = 0 ∨ x = π) ∨ (x = π/3 ∨ x = 5*π/3) := by
  have hp := Real.pi_pos
  have roots := cosineTurn hx hu (by linarith : 0 ≤ π/3) (by linarith)
  rw [show 2*π-π/3 = 5*π/3 by ring] at roots
  rw [← sineZeroTurn hx hu, ← roots, cos_pi_div_three]
  constructor
  · intro h
    have z : sin x*(cos x-1/2) = 0 := by linarith
    simpa only [sub_eq_zero] using mul_eq_zero.mp z
  · rintro (h|h) <;> rw [h] <;> ring

theorem exercise162 (x : ℝ) (hx : 0 ≤ x) (hu : x < 2*π) (hs : sin x ≠ 0) :
    (1/sin x)^2 + 2*(1/sin x)+1 = 0 ↔ x = 3*π/2 := by
  have hp := Real.pi_pos
  constructor
  · intro h
    have z : (1/sin x+1)^2 = 0 := by linarith
    have eq : 1/sin x+1 = 0 := sq_eq_zero_iff.mp z
    have neg := (div_eq_iff hs).mp (show 1/sin x = -1 by linarith)
    have root : cos x = 0 := Real.cos_eq_zero_iff_sin_eq.mpr (Or.inr (by linarith))
    rw [← cos_pi_div_two] at root
    rcases (cosineTurn hx hu (by linarith : 0 ≤ π/2) (by linarith)).mp root with e|e
    · rw [e, sin_pi_div_two] at neg
      linarith
    · linarith
  · intro h
    rw [h, show 3*π/2 = π/2+π by ring, sin_add_pi, sin_pi_div_two]
    norm_num

/-! ### Graphs on pp. 69–70

For 163–166 the signed multiplier and waveform follow from the
vertical intercept and the direction at the origin. The period is the
horizontal spacing of successive crests. -/

theorem exercise163 : wave (fun x => 4*sin (π*x/4)) 4 (π/4) 0 0 (π/2) 4 8 := by
  apply certifyWave
  · intro x
    rw [cos_sub_pi_div_two] <;> ring_nf
  · norm_num
  · positivity
  · norm_num
  · ring

theorem exercise164 : wave (fun x => -2*cos (π*x)) (-2) (π) 0 0 0 2 2 := by
  apply certifyWave
  · intro x
    rw [sub_zero] <;> ring_nf
  · norm_num
  · positivity
  · norm_num
  · ring

theorem exercise165 : wave (fun x => cos (2*π*x)) 1 (2*π) 0 0 0 1 1 := by
  apply certifyWave
  · intro x
    rw [sub_zero] <;> ring_nf
  · norm_num
  · positivity
  · norm_num
  · ring

theorem exercise166 : wave (fun x => -(3/4)*sin (2*π*x)) (-3/4) (2*π) 0 0 (π/2) (3/4) 1 := by
  apply certifyWave
  · intro x
    rw [cos_sub_pi_div_two] <;> ring_nf
  · norm_num
  · positivity
  · norm_num
  · ring

theorem exercise167 : wave (fun x => sin (x-π/4)) 1 1 (π/4) 0 (π/2) 1 (2*π) := by
  apply certifyWave
  · intro x
    rw [cos_sub_pi_div_two] <;> ring_nf
  · norm_num
  · positivity
  · norm_num
  · ring

theorem exercise168 : wave (fun x => 3*cos (2*x+3)) 3 2 (-3/2) 0 0 3 (π) := by
  apply certifyWave
  · intro x
    rw [sub_zero] <;> ring_nf
  · norm_num
  · positivity
  · norm_num
  · ring

theorem exercise169 : wave (fun x => -(1/2)*sin (x/4)) (-1/2) (1/4) 0 0 (π/2) (1/2) (8*π) := by
  apply certifyWave
  · intro x
    rw [cos_sub_pi_div_two] <;> ring_nf
  · norm_num
  · positivity
  · norm_num
  · ring

theorem exercise170 : wave (fun x => 2*cos (x-π/3)) 2 1 (π/3) 0 0 2 (2*π) := by
  apply certifyWave
  · intro x
    rw [sub_zero] <;> ring_nf
  · norm_num
  · positivity
  · norm_num
  · ring

theorem exercise171 : wave (fun x => -3*sin (π*x+2)) (-3) (π) (-2/π) 0 (π/2) 3 2 := by
  apply certifyWave
  · intro x
    rw [cos_sub_pi_div_two]
    have phase : π*(x- -2/π) = π*x+2 := by
      have hp := Real.pi_ne_zero
      field_simp <;> ring
    rw [phase] <;> ring_nf
  · norm_num
  · positivity
  · norm_num
  · ring

theorem exercise172 : wave (fun x => 4*cos (2*x-π/2)) 4 2 (π/4) 0 0 4 (π) := by
  apply certifyWave
  · intro x
    rw [sub_zero] <;> ring_nf
  · norm_num
  · positivity
  · norm_num
  · ring

/-! ### Arc lengths, angular rates and periodic models -/

/-- The rolling distance rounds to 42 inches. -/
theorem exercise173 :
    41.5 < (40/2)*radians 120 ∧ (40/2)*radians 120 < 42.5 := by
  unfold radians
  constructor <;> linarith [Real.pi_gt_d6, Real.pi_lt_d6]

/-- Certified nearest-hundredth intervals, in centimetres. -/
theorem exercise174 :
    (33.505 < 12.8*(5*π/6) ∧ 12.8*(5*π/6) < 33.515) ∧
    (16.045 < 4.378*(7*π/6) ∧ 4.378*(7*π/6) < 16.055) ∧
    (0.835 < 0.964*radians 50 ∧ 0.964*radians 50 < 0.845) ∧
    (48.495 < 8.55*radians 325 ∧ 8.55*radians 325 < 48.505) := by
  unfold radians
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    linarith [Real.pi_gt_d6, Real.pi_lt_d6]

/-- Radians per second for (a,b), radians per minute for (c,d). -/
theorem exercise175 :
    (0.5495 < (7*π/4)/10 ∧ (7*π/4)/10 < 0.5505) ∧
    (0.2355 < (3*π/5)/8 ∧ (3*π/5)/8 < 0.2365) ∧
    (0.6975 < (2*π/9)/1 ∧ (2*π/9)/1 < 0.6985) ∧
    ((1.6965 : ℝ) < 23.76/14 ∧ (23.76 : ℝ)/14 < 1.6975) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    linarith [Real.pi_gt_d6, Real.pi_lt_d6]

/-- Radius of the full disk and curved length of the 45 degree sector, in m. -/
theorem exercise176 (r R : ℝ) (hr : 0 < r) (hR : 0 < R)
    (disk : π*r^2 = 250000) (sector : (π/4)*R^2/2 = 250000) :
    r = √(250000/π) ∧ (π/4)*R = (π/4)*√(2000000/π) := by
  have a : r^2 = 250000/π := (eq_div_iff Real.pi_ne_zero).mpr (by linarith)
  have b : R^2 = 2000000/π := (eq_div_iff Real.pi_ne_zero).mpr (by linarith)
  rw [← a, ← b, Real.sqrt_sq hr.le, Real.sqrt_sq hR.le]
  exact ⟨rfl, rfl⟩

theorem exercise177 : 8^2*sin (5*π/12)/2 = 8*(√2*√3+√2) := by
  rw [show 5*π/12 = π/4+π/6 by ring, sin_add, sin_pi_div_four,
    cos_pi_div_six, cos_pi_div_four, sin_pi_div_six]
  ring

theorem exercise178 : 9*|cos (π*9-π/12)| = 9*(√2*√3+√2)/4 := by
  have eq : cos (π/12) = (√2*√3+√2)/4 := by
    rw [show π/12 = π/4-π/6 by ring, cos_sub, cos_pi_div_four,
      cos_pi_div_six, sin_pi_div_four, sin_pi_div_six]
    ring
  rw [show π*9-π/12 = π-π/12+2*π+2*π+2*π+2*π by ring,
    cos_add_two_pi, cos_add_two_pi, cos_add_two_pi, cos_add_two_pi,
    cos_pi_sub, abs_neg, eq, abs_of_nonneg (by positivity)]
  ring

theorem exercise179 : wave (fun x => 150*cos (368*x)) 150 368 0 0 0 150 (π/184) := by
  apply certifyWave
  · intro x
    rw [sub_zero] <;> ring_nf
  · norm_num
  · positivity
  · norm_num
  · ring

/-- The period in seconds times the number of cycles per second is one. -/
theorem exercise179b : (π/184)*(184/π) = 1 ∧ 58 < 184/π ∧ 184/π < 59 := by
  have hp := Real.pi_pos
  refine ⟨by field_simp, (lt_div_iff₀ hp).mpr ?_, (div_lt_iff₀ hp).mpr ?_⟩ <;>
    linarith [Real.pi_gt_d6, Real.pi_lt_d6]

def daylight (t : ℝ) := 12+3*sin (2*π/365*(t-79))

theorem exercise180 : wave (fun x => 12+3*sin (2*π/365*(x-79))) 3 (2*π/365) 79 12 (π/2) 3 365 := by
  apply certifyWave
  · intro x
    rw [cos_sub_pi_div_two] <;> ring_nf
  · norm_num
  · positivity
  · norm_num
  · ring

theorem exercise180values :
    daylight (79+365/4) = 15 ∧ daylight (79+3*365/4) = 9 ∧
    daylight 90 = 12+3*sin (22*π/365) := by
  unfold daylight
  rw [show 2*π/365*(79+365/4-79) = π/2 by ring,
    show 2*π/365*(79+3*365/4-79) = π/2+π by ring,
    show 2*π/365*(90-79) = 22*π/365 by ring, sin_add_pi, sin_pi_div_two]
  norm_num

def temperature (t : ℝ) := 50+10*sin (π/12*(t-8))

theorem exercise181 : wave (fun x => 50+10*sin (π/12*(x-8))) 10 (π/12) 8 50 (π/2) 10 24 := by
  apply certifyWave
  · intro x
    rw [cos_sub_pi_div_two] <;> ring_nf
  · norm_num
  · positivity
  · norm_num
  · ring

theorem exercise181values :
    temperature 7 = 50-10*((√2*√3-√2)/4) ∧ temperature 14 = 60 := by
  unfold temperature
  rw [show π/12*(7-8) = -(π/12) by ring, sin_neg, exercise127,
    show π/12*(14-8) = π/2 by ring, sin_pi_div_two]
  constructor <;> ring

theorem exercise181unique (t : ℝ) (hl : 0 ≤ t) (hu : t ≤ 24)
    (h : temperature t = 60) : t = 14 := by
  have hp := Real.pi_pos
  unfold temperature at h
  have eq : cos (π/12*(t-8)-π/2) = 1 := by rw [cos_sub_pi_div_two]; linarith
  have lower : -(2*π) < π/12*(t-8)-π/2 := by linarith [mul_nonneg hp.le hl]
  have upper : π/12*(t-8)-π/2 < 2*π := by linarith [mul_le_mul_of_nonneg_left hu hp.le]
  have zero := (Real.cos_eq_one_iff_of_lt_of_lt lower upper).mp eq
  apply mul_left_cancel₀ Real.pi_ne_zero
  linarith

theorem exercise182 : wave (fun x => 8*sin (π/6*x)) 8 (π/6) 0 0 (π/2) 8 12 := by
  apply certifyWave
  · intro x
    rw [cos_sub_pi_div_two] <;> ring_nf
  · norm_num
  · positivity
  · norm_num
  · ring

/-- Height in feet at 4:30 a.m. -/
theorem exercise182height : 8*sin (π/6*4.5) = 4*√2 := by
  rw [show π/6*4.5 = π-π/4 by ring, sin_pi_sub, sin_pi_div_four]
  ring

/-! ### Numerical and domain certificates for §1.3

For the positive lengths and ratios in exercises 129–134, round a tie
upwards. In particular 1.05 rounds to 1.1 and 1.45 rounds to 1.5.
-/

open Real

def nearestTenth (value reported : ℝ) : Prop :=
  reported-0.05 ≤ value ∧ value < reported+0.05

theorem tenthRatio (u v r : ℝ) (hv : 0 < v) :
    nearestTenth (u/v) r ↔ (r-0.05)*v ≤ u ∧ u < (r+0.05)*v := by
  unfold nearestTenth
  rw [le_div_iff₀ hv, div_lt_iff₀ hv]

/-- The order is sine, cosine, tangent, cotangent, secant, cosecant. -/
def roundedTriangle (a b c s co t ct se cs : ℝ) : Prop :=
  nearestTenth (a/c) s ∧ nearestTenth (b/c) co ∧
  nearestTenth (a/b) t ∧ nearestTenth (b/a) ct ∧
  nearestTenth (c/b) se ∧ nearestTenth (c/a) cs

theorem exercise129rounded (b : ℝ) (sign : 0 < b)
    (sides : (4 : ℝ)^2 + (b : ℝ)^2 = (7 : ℝ)^2) :
    nearestTenth b 5.7 ∧ roundedTriangle 4 b 7 0.6 0.8 0.7 1.4 1.2 1.8 := by
  have lo : 5.744 < b := by
    by_contra! h
    linarith [pow_le_pow_left₀ sign.le h 2]
  have hi : b < 5.745 := by
    by_contra! h
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5.745) h 2]
  constructor
  · exact ⟨by linarith, by linarith⟩
  · unfold roundedTriangle
    refine ⟨(tenthRatio 4 7 0.6 (by norm_num)).mpr ?_,
      (tenthRatio b 7 0.8 (by norm_num)).mpr ?_,
      (tenthRatio 4 b 0.7 sign).mpr ?_,
      (tenthRatio b 4 1.4 (by norm_num)).mpr ?_,
      (tenthRatio 7 b 1.2 sign).mpr ?_,
      (tenthRatio 7 4 1.8 (by norm_num)).mpr ?_⟩ <;>
      constructor <;> linarith

theorem exercise130rounded (b : ℝ) (sign : 0 < b)
    (sides : (21 : ℝ)^2 + (b : ℝ)^2 = (29 : ℝ)^2) :
    nearestTenth b 20 ∧ roundedTriangle 21 b 29 0.7 0.7 1.1 1.0 1.5 1.4 := by
  rw [(exercise130 b sign sides).1]
  norm_num [roundedTriangle, nearestTenth]

theorem exercise131rounded (c : ℝ) (sign : 0 < c)
    (sides : (85.3 : ℝ)^2 + (125.5 : ℝ)^2 = (c : ℝ)^2) :
    nearestTenth c 151.7 ∧ roundedTriangle 85.3 125.5 c 0.6 0.8 0.7 1.5 1.2 1.8 := by
  have lo : 151.744 < c := by
    by_contra! h
    linarith [pow_le_pow_left₀ sign.le h 2]
  have hi : c < 151.745 := by
    by_contra! h
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 151.745) h 2]
  constructor
  · exact ⟨by linarith, by linarith⟩
  · unfold roundedTriangle
    refine ⟨(tenthRatio 85.3 c 0.6 sign).mpr ?_,
      (tenthRatio 125.5 c 0.8 sign).mpr ?_,
      (tenthRatio 85.3 125.5 0.7 (by norm_num)).mpr ?_,
      (tenthRatio 125.5 85.3 1.5 (by norm_num)).mpr ?_,
      (tenthRatio c 125.5 1.2 (by norm_num)).mpr ?_,
      (tenthRatio c 85.3 1.8 (by norm_num)).mpr ?_⟩ <;>
      constructor <;> linarith

theorem exercise132rounded (a : ℝ) (sign : 0 < a)
    (sides : (a : ℝ)^2 + (40 : ℝ)^2 = (41 : ℝ)^2) :
    nearestTenth a 9 ∧ roundedTriangle a 40 41 0.2 1.0 0.2 4.4 1.0 4.6 := by
  rw [(exercise132 a sign sides).1]
  norm_num [roundedTriangle, nearestTenth]

theorem exercise133rounded (c : ℝ) (sign : 0 < c)
    (sides : (84 : ℝ)^2 + (13 : ℝ)^2 = (c : ℝ)^2) :
    nearestTenth c 85 ∧ roundedTriangle 84 13 c 1.0 0.2 6.5 0.2 6.5 1.0 := by
  rw [(exercise133 c sign sides).1]
  norm_num [roundedTriangle, nearestTenth]

theorem exercise134rounded (a : ℝ) (sign : 0 < a)
    (sides : (a : ℝ)^2 + (28 : ℝ)^2 = (35 : ℝ)^2) :
    nearestTenth a 21 ∧ roundedTriangle a 28 35 0.6 0.8 0.8 1.3 1.3 1.7 := by
  rw [(exercise134 a sign sides).1]
  norm_num [roundedTriangle, nearestTenth]

/-! ### Angular solution sets with explicit domains

Each reverse implication below proves that all listed angles belong to
the domain. This precludes spurious solutions from division by zero.
-/

/-- Checkpoint 1.20. Both positive-sine families and the negative
extremum are now parametrized by full turns. -/
theorem checkpoint20angles (x : ℝ) :
    cos (2*x) = sin x ↔
      (∃ n : ℤ, x = π/6+n*(2*π)) ∨
      (∃ n : ℤ, x = 5*π/6+n*(2*π)) ∨
      (∃ n : ℤ, x = -(π/2)+n*(2*π)) := by
  rw [checkpoint20]
  constructor
  · intro h
    rcases h with half | bottom
    · have eq : cos (x-π/2) = cos (π/3) := by
        rw [cos_sub_pi_div_two, cos_pi_div_three, half]
      rcases (cosineClasses _ _).mp eq with ⟨n, hn⟩ | ⟨n, hn⟩
      · exact Or.inr (Or.inl ⟨n, by linarith⟩)
      · exact Or.inl ⟨n, by linarith⟩
    · have eq : cos (x+π/2) = 1 := by rw [cos_add_pi_div_two, bottom]; norm_num
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp eq
      exact Or.inr (Or.inr ⟨n, by linarith⟩)
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩)
    · left
      rw [sin_add_int_mul_two_pi, sin_pi_div_six]
    · left
      rw [sin_add_int_mul_two_pi, show 5*π/6 = π-π/6 by ring, sin_pi_sub, sin_pi_div_six]
    · right
      rw [sin_add_int_mul_two_pi, sin_neg, sin_pi_div_two]

theorem example25bDomain (x : ℝ) :
    (cos x ≠ 0 ∧ sin (2*x) = tan x) ↔
    (∃ n : ℤ, (n : ℝ)*π = x) ∨ (∃ n : ℤ, x = π/4+n*π/2) := by
  constructor
  · exact fun h => (example25b x h.1).mp h.2
  · intro roots
    have hc : cos x ≠ 0 := by
      intro zero
      rcases roots with first | ⟨n, hn⟩
      · have hz : sin x = 0 := Real.sin_eq_zero_iff.mpr first
        have unit := Real.sin_sq_add_cos_sq x
        rw [zero, hz] at unit
        norm_num at unit
      · have hz : cos (2*x) = 0 :=
          (cosineZeros _).mpr ⟨n, by linarith⟩
        rw [Real.cos_two_mul, zero] at hz
        norm_num at hz
    exact ⟨hc, (example25b x hc).mpr roots⟩

theorem exercise157domain (x : ℝ) (hx : 0 ≤ x) (hu : x < 2*π) :
    (cos x ≠ 0 ∧ 2*(tan x)^2 = 2) ↔
      (x = π/4 ∨ x = 7*π/4) ∨ (x = 3*π/4 ∨ x = 5*π/4) := by
  constructor
  · exact fun h => (exercise157 x hx hu h.1).mp h.2
  · intro roots
    have eq := (exercise158 x hx hu).mpr roots
    have hc : cos x ≠ 0 := by
      intro zero
      have unit := Real.sin_sq_add_cos_sq x
      rw [zero] at unit
      linarith
    exact ⟨hc, (exercise157 x hx hu hc).mpr roots⟩

theorem exercise159domain (x : ℝ) (hx : 0 ≤ x) (hu : x < 2*π) :
    (sin x ≠ 0 ∧ √3*(cos x/sin x)+1 = 0) ↔
    x = 2*π/3 ∨ x = 5*π/3 := by
  constructor
  · exact fun h => (exercise159 x hx hu h.1).mp h.2
  · intro roots
    have hs : sin x ≠ 0 := by
      intro zero
      have hp := Real.pi_pos
      rcases (sineZeroTurn hx hu).mp zero with h|h <;>
        rcases roots with root|root <;> linarith
    exact ⟨hs, (exercise159 x hx hu hs).mpr roots⟩

theorem exercise160domain (x : ℝ) (hx : 0 ≤ x) (hu : x < 2*π) :
    (cos x ≠ 0 ∧ 3*(1/cos x)-2*√3 = 0) ↔
    x = π/6 ∨ x = 11*π/6 := by
  constructor
  · exact fun h => (exercise160 x hx hu h.1).mp h.2
  · intro roots
    have hc : cos x ≠ 0 := by
      intro zero
      have hp := Real.pi_pos
      have eq : cos x = cos (π/2) := by rw [zero, cos_pi_div_two]
      have choices := (cosineTurn hx hu (by linarith : 0 ≤ π/2) (by linarith)).mp eq
      rcases choices with h|h <;> rcases roots with root|root <;> linarith
    exact ⟨hc, (exercise160 x hx hu hc).mpr roots⟩

theorem exercise162domain (x : ℝ) (hx : 0 ≤ x) (hu : x < 2*π) :
    (sin x ≠ 0 ∧ (1/sin x)^2 + 2*(1/sin x)+1 = 0) ↔ x = 3*π/2 := by
  constructor
  · exact fun h => (exercise162 x hx hu h.1).mp h.2
  · intro root
    have hs : sin x ≠ 0 := by
      rw [root, show 3*π/2 = π/2+π by ring, sin_add_pi, sin_pi_div_two]
      norm_num
    exact ⟨hs, (exercise162 x hx hu hs).mpr root⟩

end PhysicsDegree.Calculus.Trig
end
