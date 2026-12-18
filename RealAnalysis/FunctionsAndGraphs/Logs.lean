import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open scoped Real
noncomputable section
namespace PhysicsDegree.Calculus.Logs

/-! ## Calculus Volume 1, §1.5, exercises 229–309, PDF pp. 107–110

Real powers are written with a real exponent. Logarithms have explicit
domain conditions. Approximate values in prose are calculator readings,
separate from the exact theorems below. -/

open Real Filter Topology

/-- Apply the inverse map, with the positive-domain condition explicit. -/
theorem inverseExp {x y : ℝ} (hy : 0 < y) : exp x = y ↔ x = log y := by
  constructor
  · intro h
    rw [← h, log_exp]
  · intro h
    rw [h, exp_log hy]

theorem solvePower {b x y : ℝ} (hb : 0 < b) (hne : b ≠ 1) (hy : 0 < y) :
    b^x = y ↔ x = logb b y := by
  exact (Real.logb_eq_iff_rpow_eq hb hne hy).symm.trans eq_comm

/-- At the three arguments the values round to 125.00, 2.24, 9.74. -/
theorem exercise229 :
    (5 : ℝ)^3 = 125 ∧ (5 : ℝ)^(1/2 : ℝ) = √5 ∧
    (5 : ℝ)^√2 = exp (log 5 * √2) := by
  exact ⟨by norm_num, (Real.sqrt_eq_rpow 5).symm, rpow_def_of_pos (by norm_num) _⟩

/-- To two decimals, 3.33, 0.01 and 6.09. -/
theorem exercise230 :
    (0.3 : ℝ)^(-1 : ℝ) = 10/3 ∧ (0.3 : ℝ)^4 = 0.0081 ∧
    (0.3 : ℝ)^(-1.5 : ℝ) = exp (-(3*log 0.3/2)) := by
  refine ⟨by rw [rpow_neg_one]; norm_num, by norm_num, ?_⟩
  rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 0.3)]
  congr 1
  ring

/-- To two decimals, 0.01, 10000.00 and 46.42. -/
theorem exercise231 :
    (10 : ℝ)^(-2 : ℤ) = 0.01 ∧ (10 : ℝ)^4 = 10000 ∧
    (10 : ℝ)^(5/3 : ℝ) = exp (5*log 10/3) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)]
  congr 1
  ring

/-- To two decimals, 7.39, 0.04 and 23.14. -/
theorem exercise232 :
    exp 2 = exp 1 * exp 1 ∧ exp (-3.2) = (exp 3.2)⁻¹ ∧
    exp π = exp (π/2) * exp (π/2) := by
  rw [← exp_add, exp_neg, ← exp_add]
  norm_num
  <;> ring_nf

/-! ### Matching graphs

The six candidate curves have distinct vertical intercepts. For each
match a second point checks scale and direction. -/

/-- Curve d. -/
theorem exercise233 :
    let f := fun x : ℝ => (1/2 : ℝ)^x+2
    f 0 = 3 ∧ f (1) = 2.5 := by
  norm_num [Real.rpow_neg_one]

/-- Curve f. -/
theorem exercise234 :
    let f := fun x : ℝ => 1-(5 : ℝ)^x
    f 0 = 0 ∧ f (1) = -4 := by
  norm_num [Real.rpow_neg_one]

/-- Curve b. -/
theorem exercise235 :
    let f := fun x : ℝ => (3 : ℝ)^(x-1)
    f 0 = 1/3 ∧ f (1) = 1 := by
  norm_num [Real.rpow_neg_one]

/-- Curve a. -/
theorem exercise236 :
    let f := fun x : ℝ => (4 : ℝ)^(-x)
    f 0 = 1 ∧ f (1) = 1/4 := by
  norm_num [Real.rpow_neg_one]

/-- Curve e. -/
theorem exercise237 :
    let f := fun x : ℝ => -((3 : ℝ)^(-x))
    f 0 = -1 ∧ f (1) = -1/3 := by
  norm_num [Real.rpow_neg_one]

/-- Curve c. -/
theorem exercise238 :
    let f := fun x : ℝ => (2 : ℝ)^(x+1)
    f 0 = 2 ∧ f (-1) = 1 := by
  norm_num [Real.rpow_neg_one]

/-- A graph certificate for the whole real domain. With nonzero b,
the input b*x+c tends to minus infinity at one end of the axis.
The last clause gives an explicit error threshold for asymptote d. -/
def exponentialGraph (f : ℝ → ℝ) (a b c d : ℝ) : Prop :=
  b ≠ 0 ∧ a ≠ 0 ∧ (∀ x, f x = a*exp (b*x+c)+d) ∧
  (∀ y, (∃ x, f x = y) ↔ 0 < (y-d)/a) ∧
  (∀ ε : ℝ, 0 < ε → ∀ x, b*x+c < log ε → |f x-d| < |a| * ε)

theorem graphExp {f : ℝ → ℝ} {a b c d : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (form : ∀ x, f x = a*exp (b*x+c)+d) :
    exponentialGraph f a b c d := by
  refine ⟨hb, ha, form, ?_, ?_⟩
  · intro y
    constructor
    · rintro ⟨x, rfl⟩
      rw [form, add_sub_cancel_right, mul_div_assoc, mul_div_cancel₀ _ ha]
      exact exp_pos _
    · intro hy
      refine ⟨(log ((y-d)/a)-c)/b, ?_⟩
      rw [form, show b*((log ((y-d)/a)-c)/b)+c = log ((y-d)/a) by
        field_simp <;> ring, exp_log hy]
      field_simp <;> ring
  · intro ε he x hx
    have bound := Real.exp_lt_exp.mpr hx
    rw [exp_log he] at bound
    rw [form, add_sub_cancel_right, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_lt_mul_of_pos_left bound (abs_pos.mpr ha)

theorem exercise239 :
    exponentialGraph (fun x : ℝ => exp x+2) (1) (1) (0) (2) := by
  apply graphExp
  · norm_num
  · norm_num
  · intro x
    ring_nf

theorem exercise240 :
    exponentialGraph (fun x : ℝ => -((2 : ℝ)^x)) (-1) (log 2) (0) (0) := by
  apply graphExp
  · norm_num
  · exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  · intro x
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf

theorem exercise241 :
    exponentialGraph (fun x : ℝ => (3 : ℝ)^(x+1)) (1) (log 3) (log 3) (0) := by
  apply graphExp
  · norm_num
  · exact (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
  · intro x
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    ring_nf

theorem exercise242 :
    exponentialGraph (fun x : ℝ => (4 : ℝ)^x-1) (1) (log 4) (0) (-1) := by
  apply graphExp
  · norm_num
  · exact (Real.log_pos (by norm_num : (1 : ℝ) < 4)).ne'
  · intro x
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    ring_nf

theorem exercise243 :
    exponentialGraph (fun x : ℝ => 1-(2 : ℝ)^(-x)) (-1) (-log 2) (0) (1) := by
  apply graphExp
  · norm_num
  · exact neg_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  · intro x
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf

theorem exercise244 :
    exponentialGraph (fun x : ℝ => (5 : ℝ)^(x+1)+2) (1) (log 5) (log 5) (2) := by
  apply graphExp
  · norm_num
  · exact (Real.log_pos (by norm_num : (1 : ℝ) < 5)).ne'
  · intro x
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5)]
    ring_nf

theorem exercise245 :
    exponentialGraph (fun x : ℝ => exp (-x)-1) (1) (-1) (0) (-1) := by
  apply graphExp
  · norm_num
  · norm_num
  · intro x
    ring_nf

/-! ### Converting between powers and logarithms -/

/-- Rational powers can be checked with an integer power comparison. -/
theorem powerCertificate {b y : ℝ} (hb : 0 < b) (hy : 0 < y)
    (m n : ℕ) (hn : (n : ℝ) ≠ 0) (h : b^m = y^n) :
    b^((m : ℝ)/n) = y := by
  rw [rpow_def_of_pos hb, inverseExp hy, ← mul_div_assoc, div_eq_iff hn]
  have z := congrArg Real.log h
  rw [log_pow, log_pow] at z
  linarith

theorem exercise246 : (3 : ℝ)^4 = 81 := by norm_num

theorem exercise247 : (8 : ℝ)^(1/3 : ℝ) = 2 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using
    powerCertificate (b := 8) (y := 2) (by norm_num) (by norm_num) 1 3
      (by norm_num) (by norm_num)

theorem exercise248 : (5 : ℝ)^0 = 1 := by norm_num

theorem exercise249 : (5 : ℝ)^2 = 25 := by norm_num

theorem exercise250 : (10 : ℝ)^(-1 : ℝ) = 0.1 := by rw [rpow_neg_one]; norm_num

theorem exercise251 : exp (-3) = 1/exp 3 := by rw [exp_neg, one_div]

theorem exercise252 : (9 : ℝ)^(0.5 : ℝ) = 3 := by
  have eq := powerCertificate (b := 9) (y := 3) (by norm_num) (by norm_num)
    1 2 (by norm_num) (by norm_num)
  rw [show (0.5 : ℝ) = (↑(1 : ℕ) : ℝ)/(↑(2 : ℕ) : ℝ) by norm_num]
  exact eq

theorem exercise253 : exp 0 = 1 := exp_zero

theorem exercise254 : logb (2) (8) = 3 := by
  apply (Real.logb_eq_iff_rpow_eq (by norm_num : (0 : ℝ) < 2) (by norm_num)
    (by norm_num : (0 : ℝ) < 8)).mpr
  norm_num [Real.rpow_neg, Real.rpow_ofNat]

theorem exercise255 : logb (4) (1/16) = -2 := by
  apply (Real.logb_eq_iff_rpow_eq (by norm_num : (0 : ℝ) < 4) (by norm_num)
    (by norm_num : (0 : ℝ) < 1/16)).mpr
  norm_num [Real.rpow_neg, Real.rpow_ofNat]

theorem exercise256 : logb (10) (100) = 2 := by
  apply (Real.logb_eq_iff_rpow_eq (by norm_num : (0 : ℝ) < 10) (by norm_num)
    (by norm_num : (0 : ℝ) < 100)).mpr
  norm_num [Real.rpow_neg, Real.rpow_ofNat]

theorem exercise257 : logb (9) (1) = 0 := by
  apply (Real.logb_eq_iff_rpow_eq (by norm_num : (0 : ℝ) < 9) (by norm_num)
    (by norm_num : (0 : ℝ) < 1)).mpr
  norm_num [Real.rpow_neg, Real.rpow_ofNat]

theorem exercise258 : logb (1/3) (1/27) = 3 := by
  apply (Real.logb_eq_iff_rpow_eq (by norm_num : (0 : ℝ) < 1/3) (by norm_num)
    (by norm_num : (0 : ℝ) < 1/27)).mpr
  norm_num [Real.rpow_neg, Real.rpow_ofNat]

theorem exercise259 : logb (64) (4) = 1/3 := by
  apply (Real.logb_eq_iff_rpow_eq (by norm_num : (0 : ℝ) < 64) (by norm_num)
    (by norm_num : (0 : ℝ) < 4)).mpr
  have eq := powerCertificate (b := 64) (y := 4) (by norm_num) (by norm_num)
    1 3 (by norm_num) (by norm_num)
  simp only [Nat.cast_one, Nat.cast_ofNat] at eq
  exact eq

theorem exercise260 (x y : ℝ) (hy : 0 < y) : exp x = y ↔ log y = x :=
  (inverseExp hy).trans eq_comm

theorem exercise261 (y : ℝ) : (9 : ℝ)^y = 150 ↔ logb 9 150 = y :=
  (Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) (by norm_num)).symm

theorem exercise262 (b : ℝ) (hb : 0 < b) (hne : b ≠ 1) :
    b^(3 : ℝ) = 45 ↔ logb b 45 = 3 :=
  (Real.logb_eq_iff_rpow_eq hb hne (by norm_num)).symm

theorem exercise263 : logb 4 0.125 = -3/2 := by
  apply (Real.logb_eq_iff_rpow_eq (by norm_num : (0 : ℝ) < 4)
    (by norm_num) (by norm_num : (0 : ℝ) < 0.125)).mpr
  have eq := powerCertificate (b := 4) (y := 8) (by norm_num) (by norm_num)
    3 2 (by norm_num) (by norm_num)
  simp only [Nat.cast_one, Nat.cast_ofNat] at eq
  rw [neg_div, rpow_neg (by norm_num : (0 : ℝ) ≤ 4), eq]
  norm_num

/-! ### Logarithmic graphs

The domain s*(x-h)>0 is the right or left half-line adjacent to h.
At the vertical asymptote x=h the normalized ordinate eventually
falls below any prescribed real threshold M. -/

def logarithmicGraph (f : ℝ → ℝ) (h s a d : ℝ) : Prop :=
  a ≠ 0 ∧ s ≠ 0 ∧ (∀ x, 0 < s*(x-h) → f x = a*log (s*(x-h))+d) ∧
  (∀ y, ∃ x, 0 < s*(x-h) ∧ f x = y) ∧
  (∀ M x, 0 < s*(x-h) → s*(x-h) < exp M → (f x-d)/a < M)

theorem graphLog {f : ℝ → ℝ} {h s a d : ℝ}
    (hs : s ≠ 0) (ha : a ≠ 0) (form : ∀ x, f x = a*log (s*(x-h))+d) :
    logarithmicGraph f h s a d := by
  refine ⟨ha, hs, fun x _ => form x, ?_, ?_⟩
  · intro y
    refine ⟨exp ((y-d)/a)/s+h, ?_⟩
    rw [form, add_sub_cancel_right, mul_div_cancel₀ _ hs, log_exp, mul_div_cancel₀ _ ha]
    exact ⟨exp_pos _, by ring⟩
  · intro M x hx small
    rw [form, add_sub_cancel_right, mul_div_assoc, mul_div_cancel₀ _ ha]
    exact (Real.log_lt_iff_lt_exp hx).mpr small

theorem exercise264 :
    logarithmicGraph (fun x => 3+log x) (0) (1) (1) (3) := by
  apply graphLog
  · norm_num
  · norm_num
  · intro x
    ring_nf

theorem exercise265 :
    logarithmicGraph (fun x => log (x-1)) (1) (1) (1) (0) := by
  apply graphLog
  · norm_num
  · norm_num
  · intro x
    ring_nf

theorem exercise266 :
    logarithmicGraph (fun x => log (-x)) (0) (-1) (1) (0) := by
  apply graphLog
  · norm_num
  · norm_num
  · intro x
    ring_nf

theorem exercise267 :
    logarithmicGraph (fun x => 1-log x) (0) (1) (-1) (1) := by
  apply graphLog
  · norm_num
  · norm_num
  · intro x
    ring_nf

theorem exercise268 :
    logarithmicGraph (fun x => logb 10 x-1) (0) (1) (1/log 10) (-1) := by
  apply graphLog
  · norm_num
  · exact div_ne_zero one_ne_zero (Real.log_pos (by norm_num : (1 : ℝ) < 10)).ne'
  · intro x
    unfold Real.logb
    ring_nf

theorem exercise269 :
    logarithmicGraph (fun x => log (x+1)) (-1) (1) (1) (0) := by
  apply graphLog
  · norm_num
  · norm_num
  · intro x
    ring_nf

/-! ### Products, quotients and roots on positive domains -/

theorem exercise270 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    logb 10 (x^4*y) = 4*logb 10 x + logb 10 y := by
  rw [logb_mul (pow_ne_zero 4 hx.ne') hy.ne', logb_pow]
  norm_num

theorem exercise271 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    logb 3 (9*a^3/b) = 2+3*logb 3 a-logb 3 b := by
  have two : logb 3 9 = 2 := by
    rw [show (9 : ℝ) = 3^2 by norm_num, logb_pow, logb_self_eq_one (by norm_num)]
    norm_num
  rw [logb_div (by positivity) hb.ne', logb_mul (by norm_num) (pow_ne_zero 3 ha.ne'),
    two, logb_pow]
  norm_num

theorem exercise272 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    log (a*b^(1/3 : ℝ)) = log a + log b/3 := by
  rw [log_mul ha.ne' (by positivity), log_rpow hb]
  ring

theorem exercise273 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    logb 5 (√(125*x*y^3)) = (3+logb 5 x+3*logb 5 y)/2 := by
  have three : logb 5 125 = 3 := by
    rw [show (125 : ℝ) = 5^3 by norm_num, logb_pow, logb_self_eq_one (by norm_num)]
    norm_num
  rw [Real.sqrt_eq_rpow, logb_rpow_eq_mul_logb_of_pos (by positivity),
    logb_mul (by positivity) (pow_ne_zero 3 hy.ne'), logb_mul (by norm_num) hx.ne',
    three, logb_pow]
  norm_num <;> ring

theorem exercise274 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    logb 4 ((x*y)^(1/3 : ℝ)/64) = (logb 4 x+logb 4 y)/3-3 := by
  have three : logb 4 64 = 3 := by
    rw [show (64 : ℝ) = 4^3 by norm_num, logb_pow, logb_self_eq_one (by norm_num)]
    norm_num
  rw [logb_div (by positivity) (by norm_num), three,
    logb_rpow_eq_mul_logb_of_pos (mul_pos hx hy), logb_mul hx.ne' hy.ne']
  ring

theorem exercise275 : log (6/√(exp 3)) = log 6-3/2 := by
  rw [log_div (by norm_num) (by positivity), log_sqrt (exp_pos _).le, log_exp]

/-! ### Exact solutions. The equivalences include the reverse implication. -/

theorem exercise276 (x : ℝ) : (5 : ℝ)^x = 125 ↔ x = 3 := by
  rw [solvePower (by norm_num) (by norm_num) (by norm_num),
    show (125 : ℝ) = 5^3 by norm_num, logb_pow, logb_self_eq_one (by norm_num)]
  norm_num

theorem exercise277 (x : ℝ) : exp (3*x)-15 = 0 ↔ x = log 15/3 := by
  rw [sub_eq_zero, inverseExp (by norm_num)]
  constructor <;> intro h <;> linarith

theorem exercise278 (x : ℝ) : (8 : ℝ)^x = 4 ↔ x = 2/3 := by
  have h := powerCertificate (b := 8) (y := 4) (by norm_num) (by norm_num)
    2 3 (by norm_num) (by norm_num)
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  have eq := (solvePower (by norm_num) (by norm_num) (by norm_num)).mp h
  rw [solvePower (by norm_num) (by norm_num) (by norm_num), ← eq]

theorem exercise279 (x : ℝ) : (4 : ℝ)^(x+1)-32 = 0 ↔ x = 3/2 := by
  have h := powerCertificate (b := 4) (y := 32) (by norm_num) (by norm_num)
    5 2 (by norm_num) (by norm_num)
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  have eq := (solvePower (by norm_num) (by norm_num) (by norm_num)).mp h
  rw [sub_eq_zero, solvePower (by norm_num) (by norm_num) (by norm_num), ← eq]
  constructor <;> intro hyp <;> linarith

theorem exercise280 (x : ℝ) : (3 : ℝ)^(x/14) = 1/10 ↔ x = 14*logb 3 (1/10) := by
  rw [solvePower (by norm_num) (by norm_num) (by norm_num)]
  constructor <;> intro h <;> linarith

theorem exercise281 (x : ℝ) : (10 : ℝ)^x = 7.21 ↔ x = logb 10 7.21 :=
  solvePower (by norm_num) (by norm_num) (by norm_num)

theorem exercise282 (x : ℝ) :
    4*(2 : ℝ)^(3*x)-20 = 0 ↔ x = logb 2 5/3 := by
  have eq : 4*(2 : ℝ)^(3*x)-20 = 0 ↔ (2 : ℝ)^(3*x) = 5 := by
    constructor <;> intro h <;> linarith
  rw [eq, solvePower (by norm_num) (by norm_num) (by norm_num)]
  constructor <;> intro h <;> linarith

theorem exercise283 (x : ℝ) :
    (7 : ℝ)^(3*x-2) = 11 ↔ x = (logb 7 11+2)/3 := by
  rw [solvePower (by norm_num) (by norm_num) (by norm_num)]
  constructor <;> intro h <;> linarith

theorem exercise284 (x : ℝ) (domain : 0 < x) :
    logb 3 (x) = 0 ↔ x = 1 := by
  rw [Real.logb_eq_iff_rpow_eq (by norm_num : (0 : ℝ) < 3) (by norm_num) domain]
  norm_num [Real.rpow_neg, Real.rpow_ofNat] <;> constructor <;> intro h <;> linarith

theorem exercise285 (x : ℝ) (domain : 0 < x) :
    logb 5 (x) = -2 ↔ x = 1/25 := by
  rw [Real.logb_eq_iff_rpow_eq (by norm_num : (0 : ℝ) < 5) (by norm_num) domain]
  norm_num [Real.rpow_neg, Real.rpow_ofNat] <;> constructor <;> intro h <;> linarith

theorem exercise286 (x : ℝ) (domain : 0 < x+5) :
    logb 4 (x+5) = 0 ↔ x = -4 := by
  rw [Real.logb_eq_iff_rpow_eq (by norm_num : (0 : ℝ) < 4) (by norm_num) domain]
  norm_num [Real.rpow_neg, Real.rpow_ofNat] <;> constructor <;> intro h <;> linarith

theorem exercise287 (x : ℝ) (domain : 0 < 2*x-7) :
    logb 10 (2*x-7) = 0 ↔ x = 4 := by
  rw [Real.logb_eq_iff_rpow_eq (by norm_num : (0 : ℝ) < 10) (by norm_num) domain]
  norm_num [Real.rpow_neg, Real.rpow_ofNat] <;> constructor <;> intro h <;> linarith

theorem exercise288 (x : ℝ) (domain : 0 < x+3) :
    log (√(x+3)) = 2 ↔ x = exp 4-3 := by
  have inv := inverseExp (x := 4) domain
  rw [log_sqrt domain.le]
  constructor
  · intro h
    have eq := inv.mpr (by linarith)
    linarith
  · intro h
    have eq := inv.mp (by linarith)
    linarith

theorem exercise289 (x : ℝ) (hx : 0 < x) :
    logb 6 (x+9) + logb 6 x = 2 ↔ x = 3 := by
  have hp : 0 < x+9 := by linarith
  rw [← logb_mul hp.ne' hx.ne',
    Real.logb_eq_iff_rpow_eq (by norm_num : (0 : ℝ) < 6) (by norm_num) (mul_pos hp hx)]
  have k : (6 : ℝ)^(2 : ℝ) = 36 := by norm_num [Real.rpow_ofNat]
  rw [k]
  constructor
  · intro h
    have z : (x-3)*(x+12) = 0 := by linarith
    rcases mul_eq_zero.mp z with h|h <;> linarith
  · intro h
    rw [h]
    norm_num

theorem exercise290 (x : ℝ) (hx : 1 < x) :
    logb 4 (x+2) - logb 4 (x-1) ≠ 0 := by
  have a : 0 < x+2 := by linarith
  have b : 0 < x-1 := by linarith
  intro h
  rw [← logb_div a.ne' b.ne',
    Real.logb_eq_iff_rpow_eq (by norm_num : (0 : ℝ) < 4) (by norm_num)
      (div_pos a b), rpow_zero, eq_div_iff b.ne'] at h
  linarith

theorem exercise291 (x : ℝ) (hx : 2 < x) :
    log x + log (x-2) = log 4 ↔ x = 1+√5 := by
  have a : 0 < x := by linarith
  have b : 0 < x-2 := by linarith
  have sq : (√5)^2 = 5 := Real.sq_sqrt (by norm_num)
  rw [← log_mul a.ne' b.ne']
  constructor
  · intro h
    have eq : x*(x-2) = 4 := Real.log_injOn_pos (mul_pos a b) (by norm_num) h
    have z : (x-1-√5)*(x-1+√5) = 0 := by linarith
    have p := Real.sqrt_nonneg 5
    rcases mul_eq_zero.mp z with h|h <;> linarith
  · intro h
    rw [h]
    congr 1
    linarith

/-- Change of base. Calculator estimate 2.3922. -/
theorem exercise292 :
    logb 5 47 = log 47/log 5 ∧ (5 : ℝ)^(log 47/log 5) = 47 := by
  refine ⟨rfl, ?_⟩
  exact Real.rpow_logb (by norm_num : (0 : ℝ) < 5) (by norm_num)
    (by norm_num : (0 : ℝ) < 47)

/-- Change of base. Calculator estimate 2.2646. -/
theorem exercise293 :
    logb 7 82 = log 82/log 7 ∧ (7 : ℝ)^(log 82/log 7) = 82 := by
  refine ⟨rfl, ?_⟩
  exact Real.rpow_logb (by norm_num : (0 : ℝ) < 7) (by norm_num)
    (by norm_num : (0 : ℝ) < 82)

/-- Change of base. Calculator estimate 2.5867. -/
theorem exercise294 :
    logb 6 103 = log 103/log 6 ∧ (6 : ℝ)^(log 103/log 6) = 103 := by
  refine ⟨rfl, ?_⟩
  exact Real.rpow_logb (by norm_num : (0 : ℝ) < 6) (by norm_num)
    (by norm_num : (0 : ℝ) < 103)

/-- Change of base. Calculator estimate -7.7211. -/
theorem exercise295 :
    logb 0.5 211 = log 211/log 0.5 ∧ (0.5 : ℝ)^(log 211/log 0.5) = 211 := by
  refine ⟨rfl, ?_⟩
  exact Real.rpow_logb (by norm_num : (0 : ℝ) < 0.5) (by norm_num)
    (by norm_num : (0 : ℝ) < 211)

/-- Change of base. Calculator estimate 1.6515. -/
theorem exercise296 :
    logb 2 π = log π/log 2 ∧ (2 : ℝ)^(log π/log 2) = π := by
  refine ⟨rfl, ?_⟩
  exact Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num)
    (Real.pi_pos)

/-- Change of base. Calculator estimate 0.4934. -/
theorem exercise297 :
    logb 0.2 0.452 = log 0.452/log 0.2 ∧ (0.2 : ℝ)^(log 0.452/log 0.2) = 0.452 := by
  refine ⟨rfl, ?_⟩
  exact Real.rpow_logb (by norm_num : (0 : ℝ) < 0.2) (by norm_num)
    (by norm_num : (0 : ℝ) < 0.452)

theorem exercise298 (x : ℝ) (hx : 0 < x) :
    2*cosh (log x) = x+x⁻¹ ∧
    cosh (4*x)+sinh (4*x) = exp (4*x) ∧
    cosh (2*x)-sinh (2*x) = exp (-(2*x)) ∧
    log (cosh x+sinh x)+log (cosh x-sinh x) = 0 := by
  refine ⟨?_, cosh_add_sinh _, cosh_sub_sinh _, ?_⟩
  · rw [cosh_eq, exp_neg, exp_log hx]
    ring
  · rw [cosh_add_sinh, cosh_sub_sinh, log_exp, log_exp]
    ring

/-! ### Evaluating and inverting idealized growth models -/

/-- The model at day 15 rounds to 17491. A fourth-power comparison
certifies both rounding thresholds. -/
theorem exercise299 :
    17490.5 < 1300*(2 : ℝ)^(15/4 : ℝ) ∧
    1300*(2 : ℝ)^(15/4 : ℝ) < 17491.5 := by
  let z := 1300*(2 : ℝ)^(15/4 : ℝ)
  have hz : 0 < z := by unfold z; positivity
  have fourth : z^4 = (1300 : ℝ)^4*2^15 := by
    unfold z
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    <;> norm_num [Real.rpow_ofNat]
  change 17490.5 < z ∧ z < 17491.5
  constructor
  · by_contra! h
    have le := pow_le_pow_left₀ hz.le h 4
    rw [fourth] at le
    norm_num at le
  · by_contra! h
    have le := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 17491.5) h 4
    rw [fourth] at le
    norm_num at le

/-- Demand in millions of barrels lies between about 1.05 and 3.62
throughout the price interval. Rounded endpoint values are 1 and 4. -/
theorem exercise300 (p : ℝ) (lo : 15 ≤ p) (hi : p ≤ 20) :
    150*(2.7 : ℝ)^(-5 : ℝ) ≤ 150*(2.7 : ℝ)^(-0.25*p) ∧
    150*(2.7 : ℝ)^(-0.25*p) ≤ 150*(2.7 : ℝ)^(-3.75 : ℝ) := by
  constructor <;> apply mul_le_mul_of_nonneg_left _ (by norm_num) <;>
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num) <;> linarith

/-- The five-year continuously compounded amount is about $131653.07. -/
theorem exercise301 : 100000*exp (0.055*5) = 100000*exp (11/40) := by
  rw [show (0.055 : ℝ)*5 = 11/40 by norm_num]

def compounded (n : ℕ) := 100000*(1+(0.035 : ℝ)/n)^(n*5)

/-- Daily (365 days), monthly, quarterly and annual compounding give
about $119123.62, $119094.28, $119033.98 and $118768.63 respectively. -/
theorem exercise302 :
    compounded 365 = 100000*(73007/73000 : ℝ)^1825 ∧
    compounded 12 = 100000*(2407/2400 : ℝ)^60 ∧
    compounded 4 = 100000*(807/800 : ℝ)^20 ∧
    compounded 1 = 100000*(207/200 : ℝ)^5 := by
  unfold compounded
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply congrArg (fun z : ℝ => 100000*z) <;>
    congr 1 <;> norm_num

def acidity (c : ℝ) := -logb 10 c

theorem acidityThreshold (c : ℝ) (hc : 0 < c) :
    (7 < acidity c ↔ c < 1/10^7) ∧ (acidity c < 7 ↔ 1/10^7 < c) := by
  have h : (0 : ℝ) < 1/10^7 := by norm_num
  have eq : log (1/10^7) = -7*log 10 := by
    rw [one_div, log_inv, log_pow]
    norm_num
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 10)
  unfold acidity Real.logb
  rw [← Real.log_lt_log_iff hc h, ← Real.log_lt_log_iff h hc, eq]
  constructor
  · rw [← neg_lt_neg_iff, neg_neg, div_lt_iff₀ hp]
  · rw [← neg_lt_neg_iff, neg_neg, lt_div_iff₀ hp]

/-- Approximate pH values 7.8, 2.5 and 4.1.
The threshold comparison certifies basic, acidic and acidic respectively. -/
theorem exercise303 :
    7 < acidity (1.6/10^8) ∧ acidity (3.16/10^3) < 7 ∧ acidity (7.94/10^5) < 7 := by
  exact ⟨(acidityThreshold (1.6/10^8) (by norm_num)).1.mpr (by norm_num),
    (acidityThreshold (3.16/10^3) (by norm_num)).2.mpr (by norm_num),
    (acidityThreshold (7.94/10^5) (by norm_num)).2.mpr (by norm_num)⟩

/-- For 5% remaining the time is about 34.58 days, nearest day 35. -/
theorem exercise304 (t : ℝ) :
    exp (-0.08664*t) = 0.05 ↔ t = log 20/0.08664 := by
  rw [inverseExp (by norm_num), show (0.05 : ℝ) = (20 : ℝ)⁻¹ by norm_num, log_inv]
  rw [eq_div_iff (by norm_num : (0.08664:ℝ) ≠ 0)]
  constructor <;> intro h <;> linarith

/-- The model yields about 332.8 million in 2020 and doubles after 93.67 years. -/
theorem exercise305 (t : ℝ) :
    316*exp (0.0074*(2020-2013)) = 316*exp 0.0518 ∧
    (316*exp (0.0074*t) = 632 ↔ t = log 2/0.0074) := by
  constructor
  · rw [show (0.0074 : ℝ)*(2020-2013) = 0.0518 by norm_num]
  · have eq : 316*exp (0.0074*t) = 632 ↔ exp (0.0074*t) = 2 := by
      constructor <;> intro h <;> linarith
    rw [eq, inverseExp (by norm_num)]
    rw [eq_div_iff (by norm_num : (0.0074:ℝ) ≠ 0)]
    constructor <;> intro h <;> linarith

/-- Exact account balances and time in years to triple (about 28.01). -/
theorem exercise306 (t : ℝ) :
    1000*(1.04 : ℝ)^5 = 1216.6529024 ∧
    1000*(1.04 : ℝ)^10 = 1480.24428491834392576 ∧
    (1000*(1.04 : ℝ)^t = 3000 ↔ t = logb 1.04 3) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [← solvePower (by norm_num : (0 : ℝ) < 1.04) (by norm_num) (by norm_num)]
  constructor <;> intro h <;> linarith

/-- The exponential rate is about 0.0578 per hour. The model reaches
200 times the initial value at about 91.73 hours. -/
theorem exercise307 (k t : ℝ) (doubling : 1000*exp (k*12) = 2000) :
    k = log 2/12 ∧ (1000*exp (k*t) = 200000 ↔ t = 12*log 200/log 2) := by
  have two : exp (k*12) = 2 := by linarith
  have hk : k = log 2/12 := by
    have eq := (inverseExp (by norm_num : (0 : ℝ) < 2)).mp two
    linarith
  have goal : 1000*exp (k*t) = 200000 ↔ exp (k*t) = 200 := by
    constructor <;> intro h <;> linarith
  refine ⟨hk, ?_⟩
  rw [goal, inverseExp (by norm_num), hk,
    eq_div_iff (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  constructor <;> intro h <;> linarith

/-- Monthly multiplier about 1.1225. The threshold is reached after
approximately 29.20 months, with continuous interpolation. -/
theorem exercise308 (a t : ℝ) (ha : 0 < a) (doubling : 120*a^6 = 240) :
    a = exp (log 2/6) ∧ (120*a^t = 3500 ↔ t = 6*log (3500/120)/log 2) := by
  have eq : a^6 = 2 := by linarith
  have law := congrArg Real.log eq
  rw [log_pow] at law
  norm_num at law
  have rate : log a = log 2/6 := by linarith
  have goal : 120*a^t = 3500 ↔ a^t = 3500/120 := by
    constructor <;> intro h <;> linarith
  constructor
  · rw [← rate, exp_log ha]
  · rw [goal, rpow_def_of_pos ha, inverseExp (by norm_num), rate,
      eq_div_iff (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    constructor <;> intro h <;> linarith

/-- Example 1.39 models the ratio of recorded amplitudes by a base-ten
logarithm. It gives a factor near 2511.89. The question asks for energy,
which requires a separate relation. The second clause explicitly assumes
the model log₁₀(E₁/E₂) = 1.5 ΔM, yielding a factor near 125893. -/
theorem exercise309 (amplitudeRatio energyRatio : ℝ)
    (ha : 0 < amplitudeRatio) (he : 0 < energyRatio)
    (richter : logb 10 amplitudeRatio = 8.3-4.9)
    (energyModel : logb 10 energyRatio = 1.5*(8.3-4.9)) :
    amplitudeRatio = (10 : ℝ)^(3.4 : ℝ) ∧ energyRatio = (10 : ℝ)^(5.1 : ℝ) := by
  rw [Real.logb_eq_iff_rpow_eq (by norm_num : (0 : ℝ) < 10) (by norm_num) ha] at richter
  rw [Real.logb_eq_iff_rpow_eq (by norm_num : (0 : ℝ) < 10) (by norm_num) he] at energyModel
  rw [show (8.3 : ℝ)-4.9 = 3.4 by norm_num] at richter
  rw [show (1.5 : ℝ)*(8.3-4.9) = 5.1 by norm_num] at energyModel
  exact ⟨richter.symm, energyModel.symm⟩

/-! ### Certified calculator comparisons
Reduce arguments by sixteen. A Taylor remainder bounds the reduced exponential.
All decimal cutoffs below are rational numbers verified in Lean. -/

def series10 (x : ℝ) := ∑ m ∈ Finset.range 10, x^m / (m.factorial : ℝ)
def error10 (x : ℝ) := |x|^10 * (11 / (3628800 * 10))

theorem expWindow (x a b : ℝ) (hx : |x/16| ≤ 1) (ha : 0 ≤ a)
    (hl : a ≤ series10 (x/16) - error10 (x/16))
    (hr : series10 (x/16) + error10 (x/16) ≤ b) :
    a^16 ≤ Real.exp x ∧ Real.exp x ≤ b^16 := by
  have he : |Real.exp (x/16) - series10 (x/16)| ≤ error10 (x/16) := by
    unfold series10 error10
    have h := Real.exp_bound (x := x/16) (n := 10) hx (by norm_num)
    norm_num [Nat.factorial] at h ⊢
    exact h
  obtain ⟨l,r⟩ := abs_le.mp he
  have eq : Real.exp x = Real.exp (x/16)^16 := by
    rw [← Real.exp_nat_mul]
    norm_num
    <;> ring_nf
  rw [eq]
  exact ⟨pow_le_pow_left₀ ha (by linarith) 16,
    pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 16⟩

theorem logWindow (x l r a b : ℝ) (hx : 0 < x)
    (hl : Real.exp l ≤ a^16) (hr : b^16 ≤ Real.exp r)
    (left : a^16 < x) (right : x < b^16) :
    l < Real.log x ∧ Real.log x < r := by
  constructor
  · apply Real.exp_lt_exp.mp
    rw [Real.exp_log hx]
    exact hl.trans_lt left
  · apply Real.exp_lt_exp.mp
    rw [Real.exp_log hx]
    exact right.trans_le hr

set_option maxHeartbeats 1600000 in
theorem exercise292Rounded :
    2.39215 < Real.logb 5 47 ∧ Real.logb 5 47 < 2.39225 := by
  obtain ⟨ul,ur⟩ := logWindow 47 (3.8501474) (3.8501478) _ _ (by positivity)
    (expWindow (3.8501474) 1.2720556479 1.2720556483 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).2
    (expWindow (3.8501478) 1.2720556797 1.2720556801 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).1
    (by norm_num) (by norm_num)
  obtain ⟨vl,vr⟩ := logWindow 5 (1.60943771) (1.60943811) _ _ (by positivity)
    (expWindow (1.60943771) 1.1058230028 1.1058230032 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).2
    (expWindow (1.60943811) 1.1058230305 1.1058230309 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).1
    (by norm_num) (by norm_num)
  have hb : 0 < Real.log 5 := by linarith
  unfold Real.logb
  rw [lt_div_iff₀ hb, div_lt_iff₀ hb]
  constructor <;> linarith

set_option maxHeartbeats 1600000 in
theorem exercise293Rounded :
    2.26455 < Real.logb 7 82 ∧ Real.logb 7 82 < 2.26465 := by
  obtain ⟨ul,ur⟩ := logWindow 82 (4.40671905) (4.40671945) _ _ (by positivity)
    (expWindow (4.40671905) 1.3170836555 1.3170836559 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).2
    (expWindow (4.40671945) 1.3170836884 1.3170836888 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).1
    (by norm_num) (by norm_num)
  obtain ⟨vl,vr⟩ := logWindow 7 (1.94590995) (1.94591035) _ _ (by positivity)
    (expWindow (1.94590995) 1.1293241672 1.1293241676 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).2
    (expWindow (1.94591035) 1.1293241955 1.1293241959 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).1
    (by norm_num) (by norm_num)
  have hb : 0 < Real.log 7 := by linarith
  unfold Real.logb
  rw [lt_div_iff₀ hb, div_lt_iff₀ hb]
  constructor <;> linarith

set_option maxHeartbeats 1600000 in
theorem exercise294Rounded :
    2.58665 < Real.logb 6 103 ∧ Real.logb 6 103 < 2.58675 := by
  obtain ⟨ul,ur⟩ := logWindow 103 (4.63472879) (4.63472919) _ _ (by positivity)
    (expWindow (4.63472879) 1.3359872735 1.3359872739 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).2
    (expWindow (4.63472919) 1.3359873069 1.3359873073 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).1
    (by norm_num) (by norm_num)
  obtain ⟨vl,vr⟩ := logWindow 6 (1.79175927) (1.79175967) _ _ (by positivity)
    (expWindow (1.79175927) 1.1184960318 1.1184960322 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).2
    (expWindow (1.79175967) 1.1184960598 1.1184960602 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).1
    (by norm_num) (by norm_num)
  have hb : 0 < Real.log 6 := by linarith
  unfold Real.logb
  rw [lt_div_iff₀ hb, div_lt_iff₀ hb]
  constructor <;> linarith

set_option maxHeartbeats 1600000 in
theorem exercise295Rounded :
    -7.72115 < Real.logb 0.5 211 ∧ Real.logb 0.5 211 < -7.72105 := by
  obtain ⟨ul,ur⟩ := logWindow 211 (5.35185793) (5.35185833) _ _ (by positivity)
    (expWindow (5.35185793) 1.3972291830 1.3972291834 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).2
    (expWindow (5.35185833) 1.3972292179 1.3972292183 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).1
    (by norm_num) (by norm_num)
  obtain ⟨vl,vr⟩ := logWindow 0.5 (-0.69314738) (-0.69314698) _ _ (by positivity)
    (expWindow (-0.69314738) 0.9576032686 0.9576032690 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).2
    (expWindow (-0.69314698) 0.9576032925 0.9576032929 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).1
    (by norm_num) (by norm_num)
  have hb : Real.log 0.5 < 0 := by linarith
  unfold Real.logb
  rw [lt_div_iff_of_neg hb, div_lt_iff_of_neg hb]
  constructor <;> linarith

set_option maxHeartbeats 1600000 in
theorem exercise296Rounded :
    1.65145 < Real.logb 2 π ∧ Real.logb 2 π < 1.65155 := by
  obtain ⟨ul,ur⟩ := logWindow π (1.14472969) (1.14473009) _ _ (by positivity)
    (expWindow (1.14472969) 1.0741671374 1.0741671378 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).2
    (expWindow (1.14473009) 1.0741671643 1.0741671647 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).1
    (by norm_num; linarith [Real.pi_gt_d20]) (by norm_num; linarith [Real.pi_lt_d20])
  obtain ⟨vl,vr⟩ := logWindow 2 (0.69314698) (0.69314738) _ _ (by positivity)
    (expWindow (0.69314698) 1.0442737691 1.0442737695 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).2
    (expWindow (0.69314738) 1.0442737952 1.0442737956 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).1
    (by norm_num) (by norm_num)
  have hb : 0 < Real.log 2 := by linarith
  unfold Real.logb
  rw [lt_div_iff₀ hb, div_lt_iff₀ hb]
  constructor <;> linarith

set_option maxHeartbeats 1600000 in
theorem exercise297Rounded :
    0.49335 < Real.logb 0.2 0.452 ∧ Real.logb 0.2 0.452 < 0.49345 := by
  obtain ⟨ul,ur⟩ := logWindow 0.452 (-0.7940733) (-0.7940729) _ _ (by positivity)
    (expWindow (-0.7940733) 0.9515818428 0.9515818432 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).2
    (expWindow (-0.7940729) 0.9515818666 0.9515818670 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).1
    (by norm_num) (by norm_num)
  obtain ⟨vl,vr⟩ := logWindow 0.2 (-1.60943811) (-1.60943771) _ _ (by positivity)
    (expWindow (-1.60943811) 0.9043038280 0.9043038284 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).2
    (expWindow (-1.60943771) 0.9043038506 0.9043038510 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).1
    (by norm_num) (by norm_num)
  have hb : Real.log 0.2 < 0 := by linarith
  unfold Real.logb
  rw [lt_div_iff_of_neg hb, div_lt_iff_of_neg hb]
  constructor <;> linarith

theorem exercise230Rounded :
    3.325 < (0.3:ℝ)^(-1:ℝ) ∧ (0.3:ℝ)^(-1:ℝ) < 3.335 ∧
    0.005 < (0.3:ℝ)^4 ∧ (0.3:ℝ)^4 < 0.015 ∧
    6.085 < (0.3:ℝ)^(-1.5:ℝ) ∧ (0.3:ℝ)^(-1.5:ℝ) < 6.095 := by
  have he : ((0.3:ℝ)^(-1.5:ℝ))^2 = 1000/27 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 0.3)]
    norm_num [Real.rpow_neg,Real.rpow_ofNat]
  have hp := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 0.3) (-1.5)
  rw [exercise230.1, exercise230.2.1]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith, by nlinarith⟩

theorem exercise231Rounded :
    46.415 < (10:ℝ)^(5/3:ℝ) ∧ (10:ℝ)^(5/3:ℝ) < 46.425 := by
  have e : ((10:ℝ)^(5/3:ℝ))^3 = 100000 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 10)]
    norm_num [Real.rpow_ofNat]
  constructor
  · by_contra! h
    have le := pow_le_pow_left₀ (by positivity) h 3
    rw [e] at le
    norm_num at le
  · by_contra! h
    have le := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 46.425) h 3
    rw [e] at le
    norm_num at le

set_option maxHeartbeats 1600000 in
theorem exercise229Rounded :
    2.235 < Real.sqrt 5 ∧ Real.sqrt 5 < 2.245 ∧
    9.735 < (5:ℝ)^Real.sqrt 2 ∧ (5:ℝ)^Real.sqrt 2 < 9.745 := by
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have t := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have l : 1.41421 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have h : Real.sqrt 2 < 1.41422 := by nlinarith
  have a : 2.276 < Real.log 5 * Real.sqrt 2 := by
    linarith [mul_lt_mul_of_pos_left l (Real.log_pos (by norm_num : (1:ℝ) < 5)),Real.log_five_gt_d9]
  have b : Real.log 5 * Real.sqrt 2 < 2.2762 := by
    linarith [mul_lt_mul_of_pos_left h (Real.log_pos (by norm_num : (1:ℝ) < 5)),Real.log_five_lt_d9]
  rw [exercise229.2.2]
  refine ⟨by nlinarith [Real.sqrt_nonneg 5], by nlinarith, ?_, ?_⟩
  · exact lt_trans (lt_of_lt_of_le (by norm_num) (expWindow (2.276) 1.1528648285 1.1528648289 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).1) (Real.exp_lt_exp.mpr a)
  · exact lt_trans (Real.exp_lt_exp.mpr b) (lt_of_le_of_lt (expWindow (2.2762) 1.1528792394 1.1528792398 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).2 (by norm_num))

set_option maxHeartbeats 1600000 in
theorem exercise232Rounded :
    7.385 < Real.exp 2 ∧ Real.exp 2 < 7.395 ∧
    0.035 < Real.exp (-3.2) ∧ Real.exp (-3.2) < 0.045 ∧
    23.135 < Real.exp π ∧ Real.exp π < 23.145 := by
  have a := (expWindow (2) 1.1331484529 1.1331484533 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial]))
  have b := (expWindow (-3.2) 0.8187307529 0.8187307533 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial]))
  have c := (expWindow (3.141592) 1.2169521556 1.2169521560 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial]))
  have d := (expWindow (3.141593) 1.2169522317 1.2169522321 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial]))
  exact ⟨lt_of_lt_of_le (by norm_num) a.1, lt_of_le_of_lt a.2 (by norm_num),
    lt_of_lt_of_le (by norm_num) b.1, lt_of_le_of_lt b.2 (by norm_num),
    lt_trans (lt_of_lt_of_le (by norm_num) c.1) (Real.exp_lt_exp.mpr Real.pi_gt_d6),
    lt_trans (Real.exp_lt_exp.mpr Real.pi_lt_d6) (lt_of_le_of_lt d.2 (by norm_num))⟩

theorem exercise301Rounded :
    |100000*Real.exp (0.055*5)-131653.07| < 0.005 := by
  rw [show (0.055*5:ℝ) = 0.275 by norm_num]
  have h := (expWindow (0.275) 1.0173360548 1.0173360552 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial]))
  apply abs_lt.mpr
  constructor <;> linarith [h.1,h.2]

theorem acidityBin (x : ℝ) (l u : ℕ) (hx : 0 < x)
    (a : x^20*10^l < 1) (b : 1 < x^20*10^u) :
    (l : ℝ)/20 < acidity x ∧ acidity x < (u : ℝ)/20 := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 10)
  have hl := Real.log_lt_log (by positivity) a
  have hu := Real.log_lt_log (by norm_num) b
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_one] at hl hu
  norm_num at hl hu
  unfold acidity Real.logb
  rw [← neg_div, lt_div_iff₀ p, div_lt_iff₀ p]
  constructor <;> linarith

theorem exercise303Rounded :
    (7.75 < acidity (1.6/10^8) ∧ acidity (1.6/10^8) < 7.85) ∧
    (2.45 < acidity (3.16/10^3) ∧ acidity (3.16/10^3) < 2.55) ∧
    (4.05 < acidity (7.94/10^5) ∧ acidity (7.94/10^5) < 4.15) := by
  have a := acidityBin (1.6/10^8) 155 157 (by norm_num) (by norm_num) (by norm_num)
  have b := acidityBin (3.16/10^3) 49 51 (by norm_num) (by norm_num) (by norm_num)
  have c := acidityBin (7.94/10^5) 81 83 (by norm_num) (by norm_num) (by norm_num)
  norm_num at a b c ⊢
  exact ⟨a,b,c⟩

theorem exercise304Rounded :
    34.5 < Real.log 20/0.08664 ∧ Real.log 20/0.08664 < 35.5 := by
  rw [show (20:ℝ) = 4*5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_four_eq, lt_div_iff₀ (by norm_num : (0:ℝ) < 0.08664),
    div_lt_iff₀ (by norm_num : (0:ℝ) < 0.08664)]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9]

/-! ### Numerical conclusions in the final applications -/

theorem exercise300Endpoints :
    0.5 < 150*(2.7:ℝ)^(-5:ℝ) ∧ 150*(2.7:ℝ)^(-5:ℝ) < 1.5 ∧
    3.5 < 150*(2.7:ℝ)^(-3.75:ℝ) ∧ 150*(2.7:ℝ)^(-3.75:ℝ) < 4.5 := by
  let z := 150*(2.7:ℝ)^(-3.75:ℝ)
  have hz : 0 < z := by unfold z; positivity
  have he : z^4 = (150:ℝ)^4/(2.7:ℝ)^15 := by
    unfold z
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2.7)]
    norm_num [Real.rpow_neg,Real.rpow_ofNat]
  refine ⟨by norm_num [Real.rpow_neg,Real.rpow_ofNat],
    by norm_num [Real.rpow_neg,Real.rpow_ofNat], ?_, ?_⟩
  · by_contra! h
    have e := pow_le_pow_left₀ hz.le h 4
    rw [he] at e
    norm_num at e
  · by_contra! h
    have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4.5) h 4
    rw [he] at e
    norm_num at e

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem exercise302Rounded :
    |compounded 365-119123.62| < 0.005 ∧ |compounded 12-119094.28| < 0.005 ∧
    |compounded 4-119033.98| < 0.005 ∧ |compounded 1-118768.63| < 0.005 := by
  rw [exercise302.1, exercise302.2.1, exercise302.2.2.1, exercise302.2.2.2]
  constructor
  · have l : (1.00240002079 : ℝ) ≤ (73007/73000 : ℝ)^25 := by norm_num
    have r : (73007/73000 : ℝ)^25 ≤ 1.00240002080 := by norm_num
    have hl := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.00240002079) l 73
    have hr := pow_le_pow_left₀ (by positivity) r 73
    rw [show (1825 : ℕ) = 25*73 by decide, pow_mul]
    have low : (119123.615 : ℝ) < 100000 * 1.00240002079^73 := by norm_num
    have high : (100000 : ℝ) * 1.00240002080^73 < 119123.625 := by norm_num
    apply abs_lt.mpr
    constructor
    · linarith only [low,hl]
    · linarith only [high,hr]
  · norm_num [abs_lt]

theorem exercise305Rounded :
    |316*Real.exp 0.0518-332.8| < 0.05 ∧ |Real.log 2/0.0074-93.67| < 0.005 := by
  have e := (expWindow (0.0518) 1.0032427462 1.0032427466 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial]))
  constructor
  · apply abs_lt.mpr
    constructor <;> linarith [e.1,e.2]
  · rw [show Real.log 2/0.0074 = (5000/37)*Real.log 2 by ring]
    apply abs_lt.mpr
    constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]

set_option maxHeartbeats 800000 in
theorem exercise306Rounded :
    28.005 < Real.logb 1.04 3 ∧ Real.logb 1.04 3 < 28.015 := by
  obtain ⟨hl,hu⟩ := logWindow 1.04 0.0392205 0.039221 _ _ (by norm_num)
    (expWindow (0.0392205) 1.0024542879 1.0024542883 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).2
    (expWindow (0.039221) 1.0024543192 1.0024543196 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).1
    (by norm_num) (by norm_num)
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 1.04)
  unfold Real.logb
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith [Real.log_three_gt_d9,Real.log_three_lt_d9]

theorem exercise307Rounded :
    |Real.log 2/12-0.0578| < 0.00005 ∧ |12*Real.log 200/Real.log 2-91.73| < 0.005 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have e : Real.log 200 = 3*Real.log 2+2*Real.log 5 := by
    rw [show (200:ℝ) = 2^3*5^2 by norm_num,Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow,Real.log_pow]
    norm_num
  constructor
  · exact abs_lt.mpr ⟨by linarith [Real.log_two_gt_d9],by linarith [Real.log_two_lt_d9]⟩
  · rw [e,abs_lt,lt_sub_iff_add_lt, sub_lt_iff_lt_add,lt_div_iff₀ hp,div_lt_iff₀ hp]
    exact ⟨by linarith [Real.log_two_lt_d9,Real.log_five_gt_d9],
      by linarith [Real.log_two_gt_d9,Real.log_five_lt_d9]⟩

set_option maxHeartbeats 900000 in
theorem exercise308Rounded (a : ℝ) (ha : 0 < a) (doubling : 120*a^6 = 240) :
    (1.12245 < a ∧ a < 1.12255) ∧
    (29.195 < 6*Real.log (3500/120)/Real.log 2 ∧
      6*Real.log (3500/120)/Real.log 2 < 29.205) := by
  have e : a^6 = 2 := by linarith
  constructor
  · constructor
    · by_contra! h
      have l := pow_le_pow_left₀ ha.le h 6
      rw [e] at l
      norm_num at l
    · by_contra! h
      have l := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.12255) h 6
      rw [e] at l
      norm_num at l
  · obtain ⟨l,u⟩ := logWindow (3500/120) 3.373 3.3731 _ _ (by norm_num)
      (expWindow (3.373) 1.2346808305 1.2346808309 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).2
      (expWindow (3.3731) 1.2346885473 1.2346885477 (by norm_num) (by norm_num)
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [series10, error10, Finset.sum_range_succ, Nat.factorial])).1
      (by norm_num) (by norm_num)
    have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
    rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
    constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]

theorem exercise309Rounded :
    (2511.5 < (10:ℝ)^(3.4:ℝ) ∧ (10:ℝ)^(3.4:ℝ) < 2512.5) ∧
    (125892.5 < (10:ℝ)^(5.1:ℝ) ∧ (10:ℝ)^(5.1:ℝ) < 125893.5) := by
  have a : ((10:ℝ)^(3.4:ℝ))^5 = 10^17 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 10)]
    norm_num [Real.rpow_ofNat]
  have b : ((10:ℝ)^(5.1:ℝ))^10 = 10^51 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 10)]
    norm_num [Real.rpow_ofNat]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · by_contra! h
    have e := pow_le_pow_left₀ (by positivity) h 5
    rw [a] at e
    norm_num at e
  · by_contra! h
    have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2512.5) h 5
    rw [a] at e
    norm_num at e
  · by_contra! h
    have e := pow_le_pow_left₀ (by positivity) h 10
    rw [b] at e
    norm_num at e
  · by_contra! h
    have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 125893.5) h 10
    rw [b] at e
    norm_num at e

end PhysicsDegree.Calculus.Logs
end
