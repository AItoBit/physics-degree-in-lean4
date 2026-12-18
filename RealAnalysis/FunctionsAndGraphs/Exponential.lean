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
namespace PhysicsDegree.Calculus.Exponential

/-! ## Calculus Volume 1, §1.5. Exponential and logarithmic functions

PDF pp. 90–106. Exact values are retained instead of decimal approximations.
Base restrictions accompany theorems so totalized operations at invalid
inputs do not introduce extraneous solutions.
-/

def growth (b x : ℝ) : ℝ := Real.exp (Real.log b*x)
def logarithm (b x : ℝ) : ℝ := Real.log x / Real.log b

theorem growthRpow (b x : ℝ) (hb : 0 < b) : growth b x = b^x :=
  (Real.rpow_def_of_pos hb x).symm

theorem growthPositive (b x : ℝ) : 0 < growth b x := Real.exp_pos _

theorem growthAtZero (b : ℝ) : growth b 0 = 1 := by simp [growth]

theorem growthAtOne (b : ℝ) (hb : 0 < b) : growth b 1 = b := by
  simp [growth, Real.exp_log hb]

theorem growthIncreasing (b : ℝ) (hb : 1 < b) : StrictMono (growth b) := by
  intro x y h
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h (Real.log_pos hb))

theorem growthDecreasing (b : ℝ) (hb : 0 < b) (hu : b < 1) :
    StrictAnti (growth b) := by
  intro x y h
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left h (Real.log_neg hb hu))

theorem logBaseNonzero (b : ℝ) (hb : 0 < b) (hne : b ≠ 1) : Real.log b ≠ 0 := by
  intro h
  apply hne
  calc
    b = Real.exp (Real.log b) := (Real.exp_log hb).symm
    _ = 1 := by rw [h, Real.exp_zero]

theorem undoGrowth (b x : ℝ) (hb : 0 < b) (hne : b ≠ 1) :
    logarithm b (growth b x) = x := by
  rw [logarithm, growth, Real.log_exp]
  apply (div_eq_iff (logBaseNonzero b hb hne)).2
  ring

theorem undoLogarithm (b y : ℝ) (hb : 0 < b) (hne : b ≠ 1) (hy : 0 < y) :
    growth b (logarithm b y) = y := by
  have hn := logBaseNonzero b hb hne
  unfold growth logarithm
  rw [show Real.log b*(Real.log y/Real.log b) = Real.log y by field_simp, Real.exp_log hy]

theorem growthRange (b y : ℝ) (hb : 0 < b) (hne : b ≠ 1) :
    (∃ x, growth b x = y) ↔ 0 < y := by
  constructor
  · rintro ⟨x,rfl⟩; exact growthPositive b x
  · intro h; exact ⟨_, undoLogarithm b y hb hne h⟩

theorem reflectedGraph (b x y : ℝ) (hb : 0 < b) (hne : b ≠ 1) (hy : 0 < y) :
    growth b x = y ↔ x = logarithm b y := by
  constructor
  · intro h; rw [← h, undoGrowth b x hb hne]
  · intro h; rw [h, undoLogarithm b y hb hne hy]

/-- The five exponent laws on PDF pp. 92–93. -/
theorem exponentSum (b x y : ℝ) : growth b (x+y) = growth b x*growth b y := by
  unfold growth
  rw [mul_add, Real.exp_add]

theorem exponentDifference (b x y : ℝ) : growth b (x-y) = growth b x/growth b y := by
  unfold growth
  rw [mul_sub, Real.exp_sub]

theorem exponentProduct (b x y : ℝ) : growth (growth b x) y = growth b (x*y) := by
  unfold growth
  rw [Real.log_exp, mul_assoc]

theorem growthProduct (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) :
    growth (a*b) x = growth a x*growth b x := by
  unfold growth
  rw [Real.log_mul ha.ne' hb.ne', add_mul, Real.exp_add]

theorem growthQuotient (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) :
    growth (a/b) x = growth a x/growth b x := by
  unfold growth
  rw [Real.log_div ha.ne' hb.ne', sub_mul, Real.exp_sub]

theorem wholeExponent (b : ℝ) (hb : 0 < b) (n : ℕ) :
    growth b (n : ℝ) = b^n := by
  induction n with
  | zero => simp [growthAtZero]
  | succ n ih =>
    rw [Nat.cast_succ, exponentSum, ih, growthAtOne b hb, pow_succ]

theorem halfExponent (b : ℝ) (hb : 0 < b) :
    growth b (1/2) = Real.sqrt b := by
  have h : growth b (1/2)^2 = b := by
    rw [pow_two, ← exponentSum, show (1 : ℝ)/2+1/2 = 1 by norm_num, growthAtOne b hb]
  exact (Real.sqrt_sq (growthPositive b (1/2)).le).symm.trans (congrArg Real.sqrt h)

/-- Example 1.33. Continuous interpolation of a population doubling
every four hours. The outputs at 6 and 10 hours precede rounding. -/
def population (t : ℝ) := 1000*growth 2 (t/4)

theorem example33 (t : ℝ) :
    population (t+4) = 2*population t ∧ population 6 = 2000*Real.sqrt 2 ∧
    population 10 = 4000*Real.sqrt 2 ∧ population 24 = 64000 := by
  have two : growth 2 2 = 4 := by
    have h := wholeExponent 2 (by norm_num) 2
    norm_num at h
    exact h
  have six : growth 2 6 = 64 := by
    have h := wholeExponent 2 (by norm_num) 6
    norm_num at h
    exact h
  unfold population
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (t+4)/4 = t/4+1 by ring, exponentSum, growthAtOne _ (by norm_num)]; ring
  · rw [show (6 : ℝ)/4 = 1+1/2 by norm_num, exponentSum, growthAtOne _ (by norm_num),
      halfExponent _ (by norm_num)]
    ring
  · rw [show (10 : ℝ)/4 = 2+1/2 by norm_num, exponentSum, two, halfExponent _ (by norm_num)]
    ring
  · rw [show (24 : ℝ)/4 = 6 by norm_num, six]; norm_num

theorem checkpoint27 :
    100*growth 3 (4/2) = 900 ∧ 100*growth 3 (10/2) = 24300 := by
  rw [show (4 : ℝ)/2 = (↑(2 : ℕ) : ℝ) by norm_num,
      show (10 : ℝ)/2 = (↑(5 : ℕ) : ℝ) by norm_num,
      wholeExponent _ (by norm_num), wholeExponent _ (by norm_num)]
  norm_num

/-- Example 1.34. Negative exponents in part b use reciprocal powers. -/
theorem example34 (x y : ℝ) (hx : 0 < x) (hy : y ≠ 0) :
    (2*growth x (2/3))^3/(4*growth x (-1/3))^2 = growth x (8/3)/2 ∧
    (x^3*y⁻¹)^2/((x*y^2)^2)⁻¹ = x^8*y^2 := by
  constructor
  · have e : growth x (8/3) =
        growth x (2/3)^3/growth x (-1/3)^2 := by
      rw [show (8 : ℝ)/3 = (2/3+2/3+2/3)-(-1/3+ -1/3) by norm_num,
          exponentDifference, exponentSum, exponentSum, exponentSum]
      ring
    rw [e]
    have hn := (growthPositive x (-1/3)).ne'
    field_simp <;> ring
  · field_simp <;> ring

theorem checkpoint28 (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (6*(x^3)⁻¹*y^2)/(12*(x^4)⁻¹*y^5) = x/(2*y^3) := by
  field_simp <;> ring

/-- Characterization of the natural exponential by its unit slope
at the origin, PDF p. 94. -/
theorem slopeAtOrigin (b : ℝ) : HasDerivAt (growth b) (Real.log b) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).const_mul (Real.log b)).exp
  simpa [growth] using h

theorem uniqueNaturalBase (b : ℝ) (hb : 0 < b) :
    HasDerivAt (growth b) 1 0 ↔ b = Real.exp 1 := by
  constructor
  · intro h
    have e := (slopeAtOrigin b).unique h
    rw [← e, Real.exp_log hb]
  · intro e
    rw [e]
    simpa using slopeAtOrigin (Real.exp 1)

def compounded (principal rate t : ℝ) := principal*Real.exp (rate*t)

theorem compoundRate (P r t : ℝ) :
    HasDerivAt (compounded P r) (r*compounded P r t) t := by
  have h := (((hasDerivAt_id' t).const_mul r).exp).const_mul P
  unfold compounded
  convert h using 1 <;> ring

theorem example35 :
    compounded 500 0.055 10 = 500*Real.exp 0.55 ∧
    compounded 500 0.055 20 = 500*Real.exp 1.1 := by norm_num [compounded]

theorem checkpoint29 :
    compounded 750 0.04 30 = 750*Real.exp 1.2 := by norm_num [compounded]

/-! ### Inverse functions and change of base, PDF pp. 95–101 -/

theorem logarithmProduct (b x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    logarithm b (x*y) = logarithm b x+logarithm b y := by
  unfold logarithm
  rw [Real.log_mul hx.ne' hy.ne', add_div]

theorem logarithmQuotient (b x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    logarithm b (x/y) = logarithm b x-logarithm b y := by
  unfold logarithm
  rw [Real.log_div hx.ne' hy.ne', sub_div]

theorem logarithmPower (b a r : ℝ) :
    logarithm b (growth a r) = r*logarithm b a := by
  unfold logarithm growth
  rw [Real.log_exp]
  ring

theorem changeGrowthBase (a b x : ℝ) (hb : 0 < b) (hne : b ≠ 1) :
    growth a x = growth b (x*logarithm b a) := by
  rw [← logarithmPower, undoLogarithm b _ hb hne (growthPositive _ _)]

theorem changeLogBase (a b x : ℝ) (ha : 0 < a) (hane : a ≠ 1)
    (hb : 0 < b) (hbne : b ≠ 1) :
    logarithm a x = logarithm b x/logarithm b a := by
  have a0 := logBaseNonzero a ha hane
  have b0 := logBaseNonzero b hb hbne
  unfold logarithm
  field_simp

theorem expGraph (x y : ℝ) (hy : 0 < y) :
    Real.exp x = y ↔ x = Real.log y := by
  constructor
  · intro h; rw [← h, Real.log_exp]
  · intro h; rw [h, Real.exp_log hy]

theorem example36 (x : ℝ) :
    ((5 : ℝ)^x = 2 ↔ x = Real.log 2/Real.log 5) ∧
    (Real.exp x + 6*Real.exp (-x) = 5 ↔ x = Real.log 3 ∨ x = Real.log 2) := by
  constructor
  · rw [← growthRpow 5 x (by norm_num)]
    exact reflectedGraph 5 x 2 (by norm_num) (by norm_num) (by norm_num)
  · rw [Real.exp_neg, ← expGraph x 3 (by norm_num), ← expGraph x 2 (by norm_num),
      ← sub_eq_zero (a := Real.exp x) (b := 3),
      ← sub_eq_zero (a := Real.exp x) (b := 2), ← mul_eq_zero]
    have hn := (Real.exp_pos x).ne'
    constructor
    · intro h
      field_simp at h
      nlinarith
    · intro h
      field_simp
      nlinarith

theorem checkpoint30 (x : ℝ) :
    Real.exp (2*x)/(3+Real.exp (2*x)) = 1/2 ↔ x = Real.log 3/2 := by
  have h : Real.exp (2*x)/(3+Real.exp (2*x)) = 1/2 ↔ Real.exp (2*x) = 3 := by
    rw [div_eq_iff (by positivity : 3+Real.exp (2*x) ≠ 0)]
    constructor <;> intro k <;> linarith
  rw [h, expGraph _ _ (by norm_num)]
  constructor <;> intro k <;> linarith

theorem example37 (x : ℝ) (hx : 0 < x) :
    (Real.log (1/x) = 4 ↔ x = 1/Real.exp 4) ∧
    (logarithm 10 (Real.sqrt x)+logarithm 10 x = 2 ↔ x = growth 10 (4/3)) ∧
    (Real.log (2*x)-3*Real.log (x^2) = 0 ↔ x = growth 2 (1/5)) := by
  have root : 2*Real.log (Real.sqrt x) = Real.log x := by
    have h := Real.log_pow (Real.sqrt x) 2
    rw [Real.sq_sqrt hx.le] at h
    norm_num at h
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [one_div, Real.log_inv, one_div, ← Real.exp_neg, eq_comm (a := x), expGraph _ _ hx]
    constructor <;> intro h <;> linarith
  · have eq : x = growth 10 (4/3) ↔ logarithm 10 x = 4/3 := by
      rw [eq_comm (a := x), reflectedGraph 10 (4/3) x (by norm_num) (by norm_num) hx, eq_comm (a := (4 : ℝ)/3)]
    rw [eq]
    unfold logarithm
    have h10 := (Real.log_pos (by norm_num : (1 : ℝ) < 10)).ne'
    constructor <;> intro h <;> field_simp at h ⊢ <;> linarith
  · rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne', Real.log_pow,
      growth, eq_comm (a := x), expGraph _ _ hx]
    norm_num
    <;> constructor <;> intro h <;> linarith

theorem checkpoint31 (x : ℝ) (hx : 0 < x) :
    Real.log (x^3)-4*Real.log x = 1 ↔ x = Real.exp (-1) := by
  rw [Real.log_pow, eq_comm (a := x), expGraph _ _ hx]
  norm_num
  <;> constructor <;> intro h <;> linarith

/-- Exact change-of-base value, characterized by its exponential equation. -/
theorem example38 : (3 : ℝ)^(Real.log 7/Real.log 3) = 7 := by
  rw [← growthRpow _ _ (by norm_num)]
  exact undoLogarithm 3 7 (by norm_num) (by norm_num) (by norm_num)

theorem checkpoint32 : (4 : ℝ)^(Real.log 6/Real.log 4) = 6 := by
  rw [← growthRpow _ _ (by norm_num)]
  exact undoLogarithm 4 6 (by norm_num) (by norm_num) (by norm_num)

/-- Example 1.39. The modeled observable is the ratio of seismograph
amplitudes. Magnitudes are the values in the textbook scenario. -/
theorem example39 (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : logarithm 10 (a/b) = 9-7.3) : a/b = (10 : ℝ)^(1.7 : ℝ) := by
  rw [← growthRpow _ _ (by norm_num)]
  symm
  apply (reflectedGraph _ _ _ (by norm_num) (by norm_num) (div_pos ha hb)).2
  rw [h]
  norm_num

theorem checkpoint33 (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : logarithm 10 (a/b) = 8.4-7.4) : a = 10*b := by
  apply (div_eq_iff hb.ne').mp
  have e := undoLogarithm 10 (a/b) (by norm_num) (by norm_num) (div_pos ha hb)
  rw [h, show (8.4 : ℝ)-7.4 = 1 by norm_num, growthAtOne _ (by norm_num)] at e
  exact e.symm

/-! ### Hyperbolic functions, PDF pp. 101–106 -/

def ch (x : ℝ) := (Real.exp x+Real.exp (-x))/2
def sh (x : ℝ) := (Real.exp x-Real.exp (-x))/2
def th (x : ℝ) := sh x/ch x
def sech (x : ℝ) := 1/ch x
def csch (x : ℝ) := 1/sh x
def coth (x : ℝ) := ch x/sh x

theorem chPositive (x : ℝ) : 0 < ch x := by unfold ch; positivity
theorem chEven (x : ℝ) : ch (-x) = ch x := by unfold ch; rw [neg_neg, add_comm]
theorem shOdd (x : ℝ) : sh (-x) = -sh x := by unfold sh; rw [neg_neg]; ring

theorem recoverExp (x : ℝ) : ch x+sh x = Real.exp x := by unfold ch sh; ring
theorem recoverExpNeg (x : ℝ) : ch x-sh x = Real.exp (-x) := by unfold ch sh; ring

theorem hyperbola (x : ℝ) : ch x^2-sh x^2 = 1 := by
  calc
    _ = (ch x+sh x)*(ch x-sh x) := by ring
    _ = 1 := by rw [recoverExp, recoverExpNeg, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem tangentBounds (x : ℝ) : -1 < th x ∧ th x < 1 := by
  rw [th, lt_div_iff₀ (chPositive x), div_lt_iff₀ (chPositive x)]
  constructor
  · linarith [recoverExp x, Real.exp_pos x]
  · linarith [recoverExpNeg x, Real.exp_pos (-x)]

theorem hyperbolicTangentIdentity (x : ℝ) : 1-th x^2 = sech x^2 := by
  have hn := (chPositive x).ne'
  unfold th sech
  field_simp
  <;> nlinarith [hyperbola x]

theorem hyperbolicCotangentIdentity (x : ℝ) (hn : sh x ≠ 0) :
    coth x^2-1 = csch x^2 := by
  unfold coth csch
  field_simp
  <;> nlinarith [hyperbola x]

theorem shAdd (x y : ℝ) : sh (x+y) = sh x*ch y + ch x*sh y := by
  unfold sh ch
  rw [show -(x+y) = -x + -y by ring, Real.exp_add, Real.exp_add]
  ring

theorem chAdd (x y : ℝ) : ch (x+y) = ch x*ch y + sh x*sh y := by
  unfold sh ch
  rw [show -(x+y) = -x + -y by ring, Real.exp_add, Real.exp_add]
  ring

theorem shSub (x y : ℝ) : sh (x-y) = sh x*ch y - ch x*sh y := by
  rw [sub_eq_add_neg, shAdd, chEven, shOdd]
  ring

theorem chSub (x y : ℝ) : ch (x-y) = ch x*ch y - sh x*sh y := by
  rw [sub_eq_add_neg, chAdd, chEven, shOdd]
  ring

theorem catenaryMinimum (a c x : ℝ) (ha : 0 < a) :
    a*ch (0/a)+c ≤ a*ch (x/a)+c := by
  have h : 1 ≤ ch (x/a) := by
    nlinarith [chPositive (x/a), hyperbola (x/a), sq_nonneg (sh (x/a))]
  have z : ch (0/a) = 1 := by norm_num [ch]
  rw [z]
  linarith [mul_le_mul_of_nonneg_left h ha.le]

theorem example40 (x : ℝ) (hx : 0 < x) :
    sh (5*Real.log x) = (x^5-(x^5)⁻¹)/2 := by
  have h : Real.exp (5*Real.log x) = x^5 := by
    rw [expGraph _ _ (by positivity), Real.log_pow]
    norm_num
  rw [sh, Real.exp_neg, h]

theorem example40b (x : ℝ) (h : sh x = 3/4) :
    ch x = 5/4 ∧ th x = 3/5 ∧ csch x = 4/3 ∧ sech x = 4/5 ∧ coth x = 5/3 := by
  have e := hyperbola x
  rw [h] at e
  have k : ch x = 5/4 := by nlinarith [chPositive x]
  norm_num [th, csch, sech, coth, h, k]

theorem checkpoint34 (x : ℝ) (hx : 0 < x) :
    ch (2*Real.log x) = (x^2+(x^2)⁻¹)/2 := by
  have h : Real.exp (2*Real.log x) = x^2 := by
    rw [expGraph _ _ (by positivity), Real.log_pow]
    norm_num
  rw [ch, Real.exp_neg, h]

def inverseSh (x : ℝ) := Real.log (x+Real.sqrt (x^2+1))
def inverseCh (x : ℝ) := Real.log (x+Real.sqrt (x^2-1))
def inverseTh (x : ℝ) := Real.log ((1+x)/(1-x))/2

/-- The positive root of the quadratic for exp(y) determines the
inverse hyperbolic sine over all real inputs. -/
theorem inverseShCorrect (x : ℝ) : sh (inverseSh x) = x := by
  let r := Real.sqrt (x^2+1)
  have nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have sq : r^2 = x^2+1 := Real.sq_sqrt (by positivity)
  have pos : 0 < x+r := by
    by_contra! h
    have e : 0 ≤ (-x-r)*(-x+r) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have inv : (x+r)⁻¹ = r-x := by
    apply mul_left_cancel₀ pos.ne'
    rw [mul_inv_cancel₀ pos.ne']
    nlinarith
  change sh (Real.log (x+r)) = x
  rw [sh, Real.exp_neg, Real.exp_log pos, inv]
  ring

theorem inverseShUnique (x : ℝ) : inverseSh (sh x) = x := by
  have h : sh x^2+1 = ch x^2 := by linarith [hyperbola x]
  rw [inverseSh, h, Real.sqrt_sq (chPositive x).le, add_comm, recoverExp, Real.log_exp]

theorem inverseChCorrect (x : ℝ) (hx : 1 ≤ x) : ch (inverseCh x) = x := by
  let r := Real.sqrt (x^2-1)
  have nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have sq : r^2 = x^2-1 := Real.sq_sqrt (by nlinarith)
  have pos : 0 < x+r := by linarith
  have inv : (x+r)⁻¹ = x-r := by
    apply mul_left_cancel₀ pos.ne'
    rw [mul_inv_cancel₀ pos.ne']
    nlinarith
  change ch (Real.log (x+r)) = x
  rw [ch, Real.exp_neg, Real.exp_log pos, inv]
  ring

theorem inverseThCorrect (x : ℝ) (hl : -1 < x) (hu : x < 1) : th (inverseTh x) = x := by
  let t := inverseTh x
  have pos : 0 < (1+x)/(1-x) := div_pos (by linarith) (by linarith)
  have e : Real.exp t*Real.exp t = (1+x)/(1-x) := by
    rw [← Real.exp_add, expGraph _ _ pos]
    unfold t inverseTh
    ring
  have hd : 1-x ≠ 0 := by linarith
  have eq := (eq_div_iff hd).mp e
  change sh t/ch t = x
  apply (div_eq_iff (chPositive t).ne').2
  unfold sh ch
  rw [Real.exp_neg]
  have hn := (Real.exp_pos t).ne'
  field_simp
  <;> nlinarith

theorem example41 :
    inverseSh 2 = Real.log (2+Real.sqrt 5) ∧
    inverseTh (1/4) = Real.log (5/3)/2 := by
  unfold inverseSh inverseTh
  rw [show (2 : ℝ)^2+1 = 5 by norm_num,
      show (1+(1 : ℝ)/4)/(1-1/4) = 5/3 by norm_num]
  exact ⟨rfl,rfl⟩

theorem checkpoint35 : inverseTh (1/2) = Real.log 3/2 := by
  unfold inverseTh
  rw [show (1+(1 : ℝ)/2)/(1-1/2) = 3 by norm_num]

end PhysicsDegree.Calculus.Exponential
end
