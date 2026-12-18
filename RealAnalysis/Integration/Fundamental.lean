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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open Filter Topology
open scoped Real
noncomputable section
namespace PhysicsDegree.Integration.Fundamental

/-! ## Fundamental theorem, antiderivatives and net change
OpenStax Calculus Volume 1, §§5.3–5.4. The integral is oriented. All
numerical results are exact for the input coefficients displayed in the book.
-/

open Set MeasureTheory

section Rules
variable {f g : ℝ → ℝ} {a p q : ℝ}

theorem dadd (hf : HasDerivAt f p a) (hg : HasDerivAt g q a) :
    HasDerivAt (fun u => f u+g u) (p+q) a := hf.add hg

theorem dsub (hf : HasDerivAt f p a) (hg : HasDerivAt g q a) :
    HasDerivAt (fun u => f u-g u) (p-q) a := hf.sub hg

theorem dmul (hf : HasDerivAt f p a) (hg : HasDerivAt g q a) :
    HasDerivAt (fun u => f u*g u) (p*g a+f a*q) a := hf.mul hg

theorem ddiv (hf : HasDerivAt f p a) (hg : HasDerivAt g q a) (h : g a ≠ 0) :
    HasDerivAt (fun u => f u/g u) ((p*g a-f a*q)/g a^2) a := hf.div hg h

theorem dpow (hf : HasDerivAt f p a) (n : ℕ) :
    HasDerivAt (fun u => f u^n) ((n : ℝ)*f a^(n-1)*p) a := hf.pow n



end Rules

def meanValue (f : ℝ → ℝ) (a b : ℝ) : ℝ := (∫ x in a..b, f x)/(b-a)

section Fundamental
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem integralOfMean (h : a < b) :
    (∫ _ in a..b, meanValue f a b) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_const,smul_eq_mul,meanValue]
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')

/-- Mean value theorem for integrals, including an interval on which f is constant. -/
theorem law3 (h : a < b) (hf : ContinuousOn f (Icc a b)) :
    ∃ c ∈ Icc a b, f c = meanValue f a b := by
  have hc : ContinuousOn (fun _ : ℝ => meanValue f a b) (Icc a b) := continuousOn_const
  have low : ∃ c ∈ Icc a b, f c ≤ meanValue f a b := by
    by_contra! hh
    have hl := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      h hc hf (fun x hx => (hh x ⟨hx.1.le,hx.2⟩).le)
      ⟨a,⟨le_rfl,h.le⟩,hh a ⟨le_rfl,h.le⟩⟩
    exact hl.ne (integralOfMean h)
  have high : ∃ c ∈ Icc a b, meanValue f a b ≤ f c := by
    by_contra! hh
    have hl := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      h hf hc (fun x hx => (hh x ⟨hx.1.le,hx.2⟩).le)
      ⟨a,⟨le_rfl,h.le⟩,hh a ⟨le_rfl,h.le⟩⟩
    exact hl.ne (integralOfMean h).symm
  obtain ⟨u,hu,hl⟩ := low
  obtain ⟨v,hv,hr⟩ := high
  rcases le_total u v with huv|hvu
  · have hs : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
    obtain ⟨c,hc',he⟩ := intermediate_value_Icc huv (hf.mono hs)
      (show meanValue f a b ∈ Icc (f u) (f v) from ⟨hl,hr⟩)
    exact ⟨c,hs hc',he⟩
  · have hs : Icc v u ⊆ Icc a b := Icc_subset_Icc hv.1 hu.2
    obtain ⟨c,hc',he⟩ := intermediate_value_Icc' hvu (hf.mono hs)
      (show meanValue f a b ∈ Icc (f u) (f v) from ⟨hl,hr⟩)
    exact ⟨c,hs hc',he⟩

/-- Fundamental theorem, part I. -/
theorem law4 (f : ℝ → ℝ) (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (fun u => ∫ t in a..u, f t) (f x) x :=
  (hf.integral_hasStrictDerivAt a x).hasDerivAt

/-- Fundamental theorem, part II on the unordered closed interval. -/
theorem law5 (F f : ℝ → ℝ) (a b : ℝ) (hf : ContinuousOn f (uIcc a b))
    (hd : ∀ x ∈ uIcc a b, HasDerivAt F (f x) x) :
    (∫ x in a..b, f x) = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hd hf.intervalIntegrable

/-- The net change identity. -/
theorem law6 (F f : ℝ → ℝ) (a b : ℝ) (hf : ContinuousOn f (uIcc a b))
    (hd : ∀ x ∈ uIcc a b, HasDerivAt F (f x) x) :
    F b = F a + ∫ x in a..b, f x := by
  rw [law5 F f a b hf hd]
  ring

theorem primitive (F f : ℝ → ℝ) (hf : Continuous f)
    (hd : ∀ x, HasDerivAt F (f x) x) (a b : ℝ) :
    (∫ x in a..b, f x) = F b - F a :=
  law5 F f a b hf.continuousOn (fun x _ => hd x)

/-- A composition rule for the upper endpoint. -/
theorem upper (f : ℝ → ℝ) (hf : Continuous f) (a : ℝ)
    {g : ℝ → ℝ} {x d : ℝ} (hd : HasDerivAt g d x) :
    HasDerivAt (fun u => ∫ t in a..g u, f t) (f (g x)*d) x :=
  (law4 f hf a (g x)).comp x hd

theorem lower (f : ℝ → ℝ) (hf : Continuous f) (b : ℝ)
    {g : ℝ → ℝ} {x d : ℝ} (hd : HasDerivAt g d x) :
    HasDerivAt (fun u => ∫ t in g u..b, f t) (-f (g x)*d) x := by
  have h : HasDerivAt (fun u => ∫ t in u..b, f t) (-f (g x)) (g x) :=
    intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  exact h.comp x hd

theorem movingBounds (f : ℝ → ℝ) (hf : Continuous f)
    {g k : ℝ → ℝ} {x p q : ℝ} (hg : HasDerivAt g p x) (hk : HasDerivAt k q x) :
    HasDerivAt (fun u => ∫ t in g u..k u, f t) (f (k x)*q - f (g x)*p) x := by
  have he : (fun u => ∫ t in g u..k u, f t) =
      fun u => (∫ t in g u..0, f t) + ∫ t in 0..k u, f t := by
    funext u
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
  rw [he]
  apply (dadd (lower f hf 0 hg) (upper f hf 0 hk)).congr_deriv
  ring

theorem splitIntegral (f : ℝ → ℝ) (hf : Continuous f) (a c b : ℝ) :
    (∫ x in a..b, f x) = (∫ x in a..c, f x) + ∫ x in c..b, f x :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm

theorem absPositive (f : ℝ → ℝ) (a b : ℝ) (h : a ≤ b)
    (hs : ∀ x ∈ Icc a b, 0 ≤ f x) :
    (∫ x in a..b, |f x|) = ∫ x in a..b, f x := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h]
  exact fun x hx => abs_of_nonneg (hs x hx)

theorem absNegative (f : ℝ → ℝ) (a b : ℝ) (h : a ≤ b)
    (hs : ∀ x ∈ Icc a b, f x ≤ 0) :
    (∫ x in a..b, |f x|) = -(∫ x in a..b, f x) := by
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h]
  exact fun x hx => abs_of_nonpos (hs x hx)

theorem exercise200 (h : a < b) (hf : ContinuousOn f (Icc a b)) :
    ∃ c ∈ Icc a b, f c = (∫ t in a..b, f t)/(b-a) := law3 h hf

theorem exercise201 (h : a < b) (hf : ContinuousOn f (Icc a b))
    (hn : ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, f x ≠ f y) :
    (∃ c ∈ Icc a b, f c = meanValue f a b) ∧ (∃ m ∈ Icc a b, f m < meanValue f a b) := by
  refine ⟨law3 h hf,?_⟩
  by_contra! he
  obtain ⟨x,hx,y,hy,hxy⟩ := hn
  have hs : ∃ z ∈ Icc a b, meanValue f a b < f z := by
    rcases lt_or_gt_of_ne hxy with hl|hr
    · exact ⟨y,hy,(he x hx).trans_lt hl⟩
    · exact ⟨x,hx,(he y hy).trans_lt hr⟩
  have hl := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => meanValue f a b) h continuousOn_const hf
    (fun z hz => he z ⟨hz.1.le,hz.2⟩) hs
  exact hl.ne (integralOfMean h)

end Fundamental


/-! ### Polynomial evaluations. Each primitive is checked before substitution.
Exercise 252 uses the cubic with quadratic term −2.13 t² shown by the fitted curve,
correcting the repeated cubic exponent in the printed expression. The net calorie
models in 240–241 treat the quoted time-dependent amounts as hourly rates. -/

theorem example15IntegralPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 8*u-u^2) (8-2*x) (x) := by
  apply (dsub (dmul (hasDerivAt_const x (8 : ℝ)) (hasDerivAt_id' x)) (dpow (hasDerivAt_id' x) 2)).congr_deriv
  norm_num <;> ring

theorem example15Integral :
    (∫ t in (0)..(4), 8-2*t) = 16 := by
  rw [primitive (fun u => 8*u-u^2) (fun t => 8-2*t) (by fun_prop) (example15IntegralPrimitive ) (0) (4)]
  norm_num <;> ring

theorem checkpoint14IntegralPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2/4) (x/2) (x) := by
  apply (ddiv (dpow (hasDerivAt_id' x) 2) (hasDerivAt_const x (4 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem checkpoint14Integral :
    (∫ t in (0)..(6), t/2) = 9 := by
  rw [primitive (fun u => u^2/4) (fun t => t/2) (by fun_prop) (checkpoint14IntegralPrimitive ) (0) (6)]
  norm_num <;> ring

theorem example16IntegralPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3/3) (x^2) (x) := by
  apply (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem example16Integral :
    (∫ t in (0)..(3), t^2) = 9 := by
  rw [primitive (fun u => u^3/3) (fun t => t^2) (by fun_prop) (example16IntegralPrimitive ) (0) (3)]
  norm_num <;> ring

theorem checkpoint15IntegralPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 2*u^3/3-u) (2*x^2-1) (x) := by
  apply (dsub (ddiv (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (hasDerivAt_id' x)).congr_deriv
  norm_num <;> ring

theorem checkpoint15Integral :
    (∫ t in (0)..(3), 2*t^2-1) = 15 := by
  rw [primitive (fun u => 2*u^3/3-u) (fun t => 2*t^2-1) (by fun_prop) (checkpoint15IntegralPrimitive ) (0) (3)]
  norm_num <;> ring

theorem example20Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3/3-4*u) (x^2-4) (x) := by
  apply (dsub (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (dmul (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem example20 :
    (∫ t in (-2)..(2), t^2-4) = -32/3 := by
  rw [primitive (fun u => u^3/3-4*u) (fun t => t^2-4) (by fun_prop) (example20Primitive ) (-2) (2)]
  norm_num <;> ring

theorem example22JamesPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 5*u+u^2) (5+2*x) (x) := by
  apply (dadd (dmul (hasDerivAt_const x (5 : ℝ)) (hasDerivAt_id' x)) (dpow (hasDerivAt_id' x) 2)).congr_deriv
  norm_num <;> ring

theorem example22James :
    (∫ t in (0)..(5), 5+2*t) = 50 := by
  rw [primitive (fun u => 5*u+u^2) (fun t => 5+2*t) (by fun_prop) (example22JamesPrimitive ) (0) (5)]
  norm_num <;> ring

theorem checkpoint20JamesPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 5*u+u^2) (5+2*x) (x) := by
  apply (dadd (dmul (hasDerivAt_const x (5 : ℝ)) (hasDerivAt_id' x)) (dpow (hasDerivAt_id' x) 2)).congr_deriv
  norm_num <;> ring

theorem checkpoint20James :
    (∫ t in (0)..(3), 5+2*t) = 24 := by
  rw [primitive (fun u => 5*u+u^2) (fun t => 5+2*t) (by fun_prop) (checkpoint20JamesPrimitive ) (0) (3)]
  norm_num <;> ring

theorem checkpoint21Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3/3-3*u^2/2) (x^2-3*x) (x) := by
  apply (dsub (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (ddiv (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (2 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem checkpoint21 :
    (∫ t in (1)..(3), t^2-3*t) = -10/3 := by
  rw [primitive (fun u => u^3/3-3*u^2/2) (fun t => t^2-3*t) (by fun_prop) (checkpoint21Primitive ) (1) (3)]
  norm_num <;> ring

theorem example24Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*u^2/2-5*u) (3*x-5) (x) := by
  apply (dsub (ddiv (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (2 : ℝ)) (by norm_num)) (dmul (hasDerivAt_const x (5 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem example24 :
    (∫ t in (0)..(3), 3*t-5) = -3/2 := by
  rw [primitive (fun u => 3*u^2/2-5*u) (fun t => 3*t-5) (by fun_prop) (example24Primitive ) (0) (3)]
  norm_num <;> ring

theorem example26Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 5*u-u^4/4) (5-x^3) (x) := by
  apply (dsub (dmul (hasDerivAt_const x (5 : ℝ)) (hasDerivAt_id' x)) (ddiv (dpow (hasDerivAt_id' x) 4) (hasDerivAt_const x (4 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem example26 :
    (∫ t in (0)..(2), 5-t^3) = 6 := by
  rw [primitive (fun u => 5*u-u^4/4) (fun t => 5-t^3) (by fun_prop) (example26Primitive ) (0) (2)]
  norm_num <;> ring

theorem example28Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^9/3-2*u) (3*x^8-2) (x) := by
  apply (dsub (ddiv (dpow (hasDerivAt_id' x) 9) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (dmul (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem example28 :
    (∫ t in (-2)..(2), 3*t^8-2) = 1000/3 := by
  rw [primitive (fun u => u^9/3-2*u) (fun t => 3*t^8-2) (by fun_prop) (example28Primitive ) (-2) (2)]
  norm_num <;> ring

theorem checkpoint24Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^5/5) (x^4) (x) := by
  apply (ddiv (dpow (hasDerivAt_id' x) 5) (hasDerivAt_const x (5 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem checkpoint24 :
    (∫ t in (-2)..(2), t^4) = 64/5 := by
  rw [primitive (fun u => u^5/5) (fun t => t^4) (by fun_prop) (checkpoint24Primitive ) (-2) (2)]
  norm_num <;> ring

theorem exercise147IntegralPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u-u^2/2) (1-x) (x) := by
  apply (dsub (hasDerivAt_id' x) (ddiv (dpow (hasDerivAt_id' x) 2) (hasDerivAt_const x (2 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise147Integral :
    (∫ t in (1)..(2), 1-t) = -1/2 := by
  rw [primitive (fun u => u-u^2/2) (fun t => 1-t) (by fun_prop) (exercise147IntegralPrimitive ) (1) (2)]
  norm_num <;> ring

theorem exercise164Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3/3) (x^2) (x) := by
  apply (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem exercise164 :
    (∫ t in (0)..(4), t^2) = 64/3 := by
  rw [primitive (fun u => u^3/3) (fun t => t^2) (by fun_prop) (exercise164Primitive ) (0) (4)]
  norm_num <;> ring

theorem exercise165Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^4/4+2*u^3+u^2/2-5*u) (x^3+6*x^2+x-5) (x) := by
  apply (dsub (dadd (dadd (ddiv (dpow (hasDerivAt_id' x) 4) (hasDerivAt_const x (4 : ℝ)) (by norm_num)) (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 3))) (ddiv (dpow (hasDerivAt_id' x) 2) (hasDerivAt_const x (2 : ℝ)) (by norm_num))) (dmul (hasDerivAt_const x (5 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise165 :
    (∫ t in (-4)..(2), t^3+6*t^2+t-5) = 48 := by
  rw [primitive (fun u => u^4/4+2*u^3+u^2/2-5*u) (fun t => t^3+6*t^2+t-5) (by fun_prop) (exercise165Primitive ) (-4) (2)]
  norm_num <;> ring

theorem exercise170Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3/3-3*u^2/2) (x^2-3*x) (x) := by
  apply (dsub (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (ddiv (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (2 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise170 :
    (∫ t in (-1)..(2), t^2-3*t) = -3/2 := by
  rw [primitive (fun u => u^3/3-3*u^2/2) (fun t => t^2-3*t) (by fun_prop) (exercise170Primitive ) (-1) (2)]
  norm_num <;> ring

theorem exercise171Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3/3+3*u^2/2-5*u) (x^2+3*x-5) (x) := by
  apply (dsub (dadd (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (ddiv (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (2 : ℝ)) (by norm_num))) (dmul (hasDerivAt_const x (5 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise171 :
    (∫ t in (-2)..(3), t^2+3*t-5) = -35/6 := by
  rw [primitive (fun u => u^3/3+3*u^2/2-5*u) (fun t => t^2+3*t-5) (by fun_prop) (exercise171Primitive ) (-2) (3)]
  norm_num <;> ring

theorem exercise172Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3/3-u^2/2-6*u) ((x+2)*(x-3)) (x) := by
  apply (dsub (dsub (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (ddiv (dpow (hasDerivAt_id' x) 2) (hasDerivAt_const x (2 : ℝ)) (by norm_num))) (dmul (hasDerivAt_const x (6 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise172 :
    (∫ t in (-2)..(3), (t+2)*(t-3)) = -125/6 := by
  rw [primitive (fun u => u^3/3-u^2/2-6*u) (fun t => (t+2)*(t-3)) (by fun_prop) (exercise172Primitive ) (-2) (3)]
  norm_num <;> ring

theorem exercise173Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 13*u^3/3-u^5/5-36*u) ((x^2-9)*(4-x^2)) (x) := by
  apply (dsub (dsub (ddiv (dmul (hasDerivAt_const x (13 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (ddiv (dpow (hasDerivAt_id' x) 5) (hasDerivAt_const x (5 : ℝ)) (by norm_num))) (dmul (hasDerivAt_const x (36 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise173 :
    (∫ t in (2)..(3), (t^2-9)*(4-t^2)) = 62/15 := by
  rw [primitive (fun u => 13*u^3/3-u^5/5-36*u) (fun t => (t^2-9)*(4-t^2)) (by fun_prop) (exercise173Primitive ) (2) (3)]
  norm_num <;> ring

theorem exercise174Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^10/10) (x^9) (x) := by
  apply (ddiv (dpow (hasDerivAt_id' x) 10) (hasDerivAt_const x (10 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem exercise174 :
    (∫ t in (1)..(2), t^9) = 1023/10 := by
  rw [primitive (fun u => u^10/10) (fun t => t^9) (by fun_prop) (exercise174Primitive ) (1) (2)]
  norm_num <;> ring

theorem exercise175Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^100/100) (x^99) (x) := by
  apply (ddiv (dpow (hasDerivAt_id' x) 100) (hasDerivAt_const x (100 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem exercise175 :
    (∫ t in (0)..(1), t^99) = 1/100 := by
  rw [primitive (fun u => u^100/100) (fun t => t^99) (by fun_prop) (exercise175Primitive ) (0) (1)]
  norm_num <;> ring

theorem exercise213Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 4*u) (4) (x) := by
  apply (dmul (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_id' x)).congr_deriv
  norm_num <;> ring

theorem exercise213 :
    (∫ _ in (2)..(4), (4:ℝ)) = 8 := by
  rw [primitive (fun u => 4*u) (fun t => 4) (by fun_prop) (exercise213Primitive ) (2) (4)]
  norm_num <;> ring

theorem exercise232Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 12*u^2-4*u^3/3) (4*(6*x-x^2)) (x) := by
  apply (dsub (dmul (hasDerivAt_const x (12 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (ddiv (dmul (hasDerivAt_const x (4 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (3 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise232 :
    (∫ t in (2)..(3), 4*(6*t-t^2)) = 104/3 := by
  rw [primitive (fun u => 12*u^2-4*u^3/3) (fun t => 4*(6*t-t^2)) (by fun_prop) (exercise232Primitive ) (2) (3)]
  norm_num <;> ring

theorem exercise240Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 500*u-135*u^2) (500-50*x-55*(4*x)) (x) := by
  apply (dsub (dmul (hasDerivAt_const x (500 : ℝ)) (hasDerivAt_id' x)) (dmul (hasDerivAt_const x (135 : ℝ)) (dpow (hasDerivAt_id' x) 2))).congr_deriv
  norm_num <;> ring

theorem exercise240 :
    (∫ t in (0)..(3), 500-50*t-55*(4*t)) = 285 := by
  rw [primitive (fun u => 500*u-135*u^2) (fun t => 500-50*t-55*(4*t)) (by fun_prop) (exercise240Primitive ) (0) (3)]
  norm_num <;> ring

theorem exercise241Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 300*u-75*u^2) (300-50*x-100*x) (x) := by
  apply (dsub (dmul (hasDerivAt_const x (300 : ℝ)) (hasDerivAt_id' x)) (dmul (hasDerivAt_const x (75 : ℝ)) (dpow (hasDerivAt_id' x) 2))).congr_deriv
  norm_num <;> ring

theorem exercise241 :
    (∫ t in (0)..(3), 300-50*t-100*t) = 225 := by
  rw [primitive (fun u => 300*u-75*u^2) (fun t => 300-50*t-100*t) (by fun_prop) (exercise241Primitive ) (0) (3)]
  norm_num <;> ring

theorem exercise246IntegralPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 6.48*u^3/3-80.31*u^2/2+585.69*u) (6.48*x^2-80.31*x+585.69) (x) := by
  apply (dadd (dsub (ddiv (dmul (hasDerivAt_const x (6.48 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (ddiv (dmul (hasDerivAt_const x (80.31 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (2 : ℝ)) (by norm_num))) (dmul (hasDerivAt_const x (585.69 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise246Integral :
    (∫ t in (0)..(37), 6.48*t^2-80.31*t+585.69) = 15221763/200 := by
  rw [primitive (fun u => 6.48*u^3/3-80.31*u^2/2+585.69*u) (fun t => 6.48*t^2-80.31*t+585.69) (by fun_prop) (exercise246IntegralPrimitive ) (0) (37)]
  norm_num <;> ring

theorem exercise247IntegralPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 0.07*u^4/4+2.42*u^3/3-25.63*u^2/2+521.23*u) (0.07*x^3+2.42*x^2-25.63*x+521.23) (x) := by
  apply (dadd (dsub (dadd (ddiv (dmul (hasDerivAt_const x (0.07 : ℝ)) (dpow (hasDerivAt_id' x) 4)) (hasDerivAt_const x (4 : ℝ)) (by norm_num)) (ddiv (dmul (hasDerivAt_const x (2.42 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (3 : ℝ)) (by norm_num))) (ddiv (dmul (hasDerivAt_const x (25.63 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (2 : ℝ)) (by norm_num))) (dmul (hasDerivAt_const x (521.23 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise247Integral :
    (∫ t in (0)..(37), 0.07*t^3+2.42*t^2-25.63*t+521.23) = 18095923/240 := by
  rw [primitive (fun u => 0.07*u^4/4+2.42*u^3/3-25.63*u^2/2+521.23*u) (fun t => 0.07*t^3+2.42*t^2-25.63*t+521.23) (by fun_prop) (exercise247IntegralPrimitive ) (0) (37)]
  norm_num <;> ring

theorem exercise248Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 5*u^3/3-11*u^2/2+49*u) (5*x^2-11*x+49) (x) := by
  apply (dadd (dsub (ddiv (dmul (hasDerivAt_const x (5 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (ddiv (dmul (hasDerivAt_const x (11 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (2 : ℝ)) (by norm_num))) (dmul (hasDerivAt_const x (49 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise248 :
    (∫ t in (0)..(3), 5*t^2-11*t+49) = 285/2 := by
  rw [primitive (fun u => 5*u^3/3-11*u^2/2+49*u) (fun t => 5*t^2-11*t+49) (by fun_prop) (exercise248Primitive ) (0) (3)]
  norm_num <;> ring

theorem exercise249IntegralPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 0-0.70*u^3/3+1.44*u^2/2+10.44*u) (-0.70*x^2+1.44*x+10.44) (x) := by
  apply (dadd (dadd (dsub (hasDerivAt_const x (0 : ℝ)) (ddiv (dmul (hasDerivAt_const x (0.70 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (3 : ℝ)) (by norm_num))) (ddiv (dmul (hasDerivAt_const x (1.44 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (2 : ℝ)) (by norm_num))) (dmul (hasDerivAt_const x (10.44 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise249Integral :
    (∫ t in (0)..(5), -0.70*t^2+1.44*t+10.44) = 1231/30 := by
  rw [primitive (fun u => 0-0.70*u^3/3+1.44*u^2/2+10.44*u) (fun t => -0.70*t^2+1.44*t+10.44) (by fun_prop) (exercise249IntegralPrimitive ) (0) (5)]
  norm_num <;> ring

theorem exercise252IntegralPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 0.12*u^4/4-2.13*u^3/3+12.13*u^2/2+3.91*u) (0.12*x^3-2.13*x^2+12.13*x+3.91) (x) := by
  apply (dadd (dadd (dsub (ddiv (dmul (hasDerivAt_const x (0.12 : ℝ)) (dpow (hasDerivAt_id' x) 4)) (hasDerivAt_const x (4 : ℝ)) (by norm_num)) (ddiv (dmul (hasDerivAt_const x (2.13 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (3 : ℝ)) (by norm_num))) (ddiv (dmul (hasDerivAt_const x (12.13 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (2 : ℝ)) (by norm_num))) (dmul (hasDerivAt_const x (3.91 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise252Integral :
    (∫ t in (0)..(12), 0.12*t^3-2.13*t^2+12.13*t+3.91) = 7887/25 := by
  rw [primitive (fun u => 0.12*u^4/4-2.13*u^3/3+12.13*u^2/2+3.91*u) (fun t => 0.12*t^3-2.13*t^2+12.13*t+3.91) (by fun_prop) (exercise252IntegralPrimitive ) (0) (12)]
  norm_num <;> ring

theorem exercise253IntegralPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 0-0.068*u^2/2+5.14*u) (-0.068*x+5.14) (x) := by
  apply (dadd (dsub (hasDerivAt_const x (0 : ℝ)) (ddiv (dmul (hasDerivAt_const x (0.068 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (2 : ℝ)) (by norm_num))) (dmul (hasDerivAt_const x (5.14 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise253Integral :
    (∫ t in (0)..(40), -0.068*t+5.14) = 756/5 := by
  rw [primitive (fun u => 0-0.068*u^2/2+5.14*u) (fun t => -0.068*t+5.14) (by fun_prop) (exercise253IntegralPrimitive ) (0) (40)]
  norm_num <;> ring


theorem example15 :
    meanValue (fun x => 8-2*x) 0 4 = 4 ∧ 8-2*(2:ℝ) = 4 := by
  rw [meanValue,example15Integral]
  norm_num

theorem checkpoint14 :
    meanValue (fun x => x/2) 0 6 = 3/2 ∧ (3:ℝ) ∈ Icc (0:ℝ) 6 := by
  rw [meanValue,checkpoint14Integral]
  norm_num [mem_Icc]

theorem example16 : (Real.sqrt 3)^2 = meanValue (fun x => x^2) 0 3 ∧
    Real.sqrt 3 ∈ Icc (0:ℝ) 3 := by
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [meanValue,example16Integral,he]
  exact ⟨by norm_num,Real.sqrt_nonneg _,by nlinarith⟩

theorem checkpoint15 : 2*(Real.sqrt 3)^2-1 = meanValue (fun x => 2*x^2-1) 0 3 := by
  rw [meanValue,checkpoint15Integral,Real.sq_sqrt (by norm_num)]
  norm_num

theorem exercise147 :
    deriv (fun u : ℝ => ∫ t in (1:ℝ)..u, 1-t) 2 = -1 ∧
    meanValue (deriv (fun u : ℝ => ∫ t in (1:ℝ)..u, 1-t)) 1 2 = -1/2 := by
  have he : deriv (fun u : ℝ => ∫ t in (1:ℝ)..u, 1-t) = fun u => 1-u :=
    funext fun x => (law4 (fun t => 1-t) (by fun_prop) 1 x).deriv
  rw [he,meanValue,exercise147Integral]
  norm_num

theorem exercise246 : meanValue (fun x => 6.48*x^2-80.31*x+585.69) 0 37 = 411399/200 := by
  rw [meanValue,exercise246Integral]
  norm_num

theorem exercise247 : meanValue (fun x => 0.07*x^3+2.42*x^2-25.63*x+521.23) 0 37 = 489079/240 := by
  rw [meanValue,exercise247Integral]
  norm_num

theorem exercise249 : meanValue (fun x => -0.70*x^2+1.44*x+10.44) 0 5 = 1231/150 := by
  rw [meanValue,exercise249Integral]
  norm_num

theorem exercise252 : meanValue (fun x => 0.12*x^3-2.13*x^2+12.13*x+3.91) 0 12 = 2629/100 := by
  rw [meanValue,exercise252Integral]
  norm_num

theorem exercise253 : meanValue (fun x => -0.068*x+5.14) 0 40 = 189/50 := by
  rw [meanValue,exercise253Integral]
  norm_num

/-! ### Differentiating accumulation functions -/

theorem example17 (x : ℝ) (hx : -1 < x) :
    HasDerivAt (fun u : ℝ => ∫ t in (1:ℝ)..u, 1/(t^3+1)) (1/(x^3+1)) x := by
  have hn : ∀ t : ℝ, -1 < t → t^3+1 ≠ 0 := by
    intro t ht
    rw [show t^3+1 = (t+1)*(t^2-t+1) by ring]
    exact mul_ne_zero (by linarith) (by nlinarith [sq_nonneg (t-1/2)])
  have hc : ContinuousOn (fun t : ℝ => 1/(t^3+1)) (uIcc 1 x) := by
    have hd : ContinuousOn (fun t : ℝ => t^3+1) (uIcc 1 x) := by fun_prop
    refine continuousOn_const.div hd ?_
    intro t ht
    exact hn t ((lt_min (by norm_num : (-1:ℝ) < 1) hx).trans_le ht.1)
  apply intervalIntegral.integral_hasDerivAt_right hc.intervalIntegrable
  · have hm : Measurable (fun t : ℝ => 1/(t^3+1)) := by fun_prop
    exact hm.aestronglyMeasurable.stronglyMeasurableAtFilter
  · have hd : ContinuousAt (fun t : ℝ => t^3+1) x := by fun_prop
    exact continuousAt_const.div hd (hn x hx)

theorem checkpoint16 (x : ℝ) :
    HasDerivAt (fun u => ∫ t in (0:ℝ)..u, Real.sqrt (t^2+4)) (Real.sqrt (x^2+4)) x :=
  law4 (fun t => Real.sqrt (t^2+4)) (by fun_prop) 0 x

theorem example18 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u => ∫ t in (1:ℝ)..Real.sqrt u, Real.sin t)
      (Real.sin (Real.sqrt x)/(2*Real.sqrt x)) x := by
  apply (upper Real.sin Real.continuous_sin 1 (Real.hasDerivAt_sqrt hx.ne')).congr_deriv
  ring

theorem checkpoint17 (x : ℝ) :
    HasDerivAt (fun u => ∫ t in (1:ℝ)..u^3, Real.cos t)
      (3*x^2*Real.cos (x^3)) x := by
  apply (upper Real.cos Real.continuous_cos 1 (dpow (hasDerivAt_id' x) 3)).congr_deriv
  norm_num <;> ring

theorem example19 (x : ℝ) :
    HasDerivAt (fun u => ∫ t in u..2*u, t^3) (15*x^3) x := by
  apply (movingBounds (fun t => t^3) (by fun_prop) (hasDerivAt_id' x)
    (dmul (hasDerivAt_const x (2:ℝ)) (hasDerivAt_id' x))).congr_deriv
  ring

theorem checkpoint18 (x : ℝ) :
    HasDerivAt (fun u => ∫ t in u..u^2, Real.cos t) (2*x*Real.cos (x^2)-Real.cos x) x := by
  apply (movingBounds Real.cos Real.continuous_cos (hasDerivAt_id' x)
    (dpow (hasDerivAt_id' x) 2)).congr_deriv
  norm_num <;> ring

theorem exercise148 (x : ℝ) :
    HasDerivAt (fun u => ∫ t in (1:ℝ)..u, Real.exp (-t^2)) (Real.exp (-x^2)) x :=
  law4 (fun t => Real.exp (-t^2)) (by fun_prop) 1 x

theorem exercise149 (x : ℝ) :
    HasDerivAt (fun u => ∫ t in (1:ℝ)..u, Real.exp (Real.cos t))
      (Real.exp (Real.cos x)) x :=
  law4 (fun t => Real.exp (Real.cos t)) (by fun_prop) 1 x

theorem exercise150 (x : ℝ) (hx : |x| ≤ 3) :
    HasDerivAt (fun u => ∫ t in (3:ℝ)..u, Real.sqrt (9-t^2)) (Real.sqrt (9-x^2)) x :=
  law4 (fun t => Real.sqrt (9-t^2)) (by fun_prop) 3 x

/-- The nonnegative derivative of arcsin(t/4) is integrable even at the
singular endpoint, because its primitive is continuous on the closed segment. -/
theorem exercise151Integrable (x : ℝ) (hx : |x| < 4) :
    IntervalIntegrable (fun t : ℝ => 1/Real.sqrt (16-t^2)) volume 4 x := by
  have hh := abs_lt.mp hx
  have hc : ContinuousOn (fun t : ℝ => Real.arcsin (t/4)) (uIcc 4 x) := by fun_prop
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg hc
  · rw [min_eq_right hh.2.le,max_eq_left hh.2.le]
    rintro t ⟨hl,hr⟩
    have d : HasDerivAt (fun u : ℝ => u/4) (1/4) t := by
      apply (ddiv (hasDerivAt_id' t) (hasDerivAt_const t (4:ℝ)) (by norm_num)).congr_deriv
      norm_num
    have ha := Real.hasDerivAt_arcsin (by linarith [hh.1] : t/4 ≠ -1) (by linarith)
    apply (ha.comp t d).congr_deriv
    have hs : Real.sqrt (1-(t/4)^2) = Real.sqrt (16-t^2)/4 := by
      rw [show 1-(t/4)^2 = (16-t^2)/16 by ring,
        Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 16),
        show Real.sqrt 16 = 4 from (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
    rw [hs]
    ring
  · intro t _
    positivity

theorem exercise151 (x : ℝ) (hx : |x| < 4) :
    HasDerivAt (fun u => ∫ t in (4:ℝ)..u, 1/Real.sqrt (16-t^2)) (1/Real.sqrt (16-x^2)) x := by
  have h := abs_lt.mp hx
  have hp : 0 < 16-x^2 := by nlinarith [mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)]
  apply intervalIntegral.integral_hasDerivAt_right (exercise151Integrable x hx)
  · have hm : Measurable (fun t : ℝ => 1/Real.sqrt (16-t^2)) := by fun_prop
    exact hm.aestronglyMeasurable.stronglyMeasurableAtFilter
  · have hd : ContinuousAt (fun t : ℝ => Real.sqrt (16-t^2)) x := by fun_prop
    exact continuousAt_const.div hd (Real.sqrt_pos.mpr hp).ne'

theorem exercise152 (x : ℝ) :
    HasDerivAt (fun u => ∫ t in u..2*u, t) (3*x) x := by
  apply (movingBounds (fun t => t) (by fun_prop) (hasDerivAt_id' x)
    (dmul (hasDerivAt_const x (2:ℝ)) (hasDerivAt_id' x))).congr_deriv
  ring

theorem exercise153 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u => ∫ t in (0:ℝ)..Real.sqrt u, t) (1/2) x := by
  have hp := Real.sqrt_pos.mpr hx
  apply (upper (fun t => t) (by fun_prop) 0 (Real.hasDerivAt_sqrt hx.ne')).congr_deriv
  field_simp

theorem exercise154 (x : ℝ) :
    HasDerivAt (fun u => ∫ t in (0:ℝ)..Real.sin u, Real.sqrt (1-t^2))
      (Real.sqrt (1-Real.sin x^2)*Real.cos x) x :=
  upper (fun t => Real.sqrt (1-t^2)) (by fun_prop) 0 (Real.hasDerivAt_sin x)

theorem exercise155 (x : ℝ) :
    HasDerivAt (fun u => ∫ t in Real.cos u..(1:ℝ), Real.sqrt (1-t^2))
      (Real.sqrt (1-Real.cos x^2)*Real.sin x) x := by
  apply (lower (fun t => Real.sqrt (1-t^2)) (by fun_prop) 1 (Real.hasDerivAt_cos x)).congr_deriv
  ring

theorem exercise156 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u => ∫ t in (1:ℝ)..Real.sqrt u, t^2/(1+t^4))
      ((Real.sqrt x)^2/(1+(Real.sqrt x)^4)*(1/(2*Real.sqrt x))) x := by
  have hc : Continuous (fun t : ℝ => t^2/(1+t^4)) := by fun_prop (disch := intros; positivity)
  exact upper _ hc 1 (Real.hasDerivAt_sqrt hx.ne')

theorem exercise157 (x : ℝ) :
    HasDerivAt (fun u => ∫ t in (1:ℝ)..u^2, Real.sqrt t/(1+t))
      (2*x*Real.sqrt (x^2)/(1+x^2)) x := by
  have hp : ∀ t ∈ uIcc (1:ℝ) (x^2), 0 < 1+t := by
    intro t ht
    have hu : 0 ≤ t := (le_min (by norm_num : (0:ℝ) ≤ 1) (sq_nonneg x)).trans ht.1
    linarith
  have hc : ContinuousOn (fun t : ℝ => Real.sqrt t/(1+t)) (uIcc 1 (x^2)) :=
    Real.continuous_sqrt.continuousOn.div (by fun_prop) (fun t ht => (hp t ht).ne')
  have hm : Measurable (fun t : ℝ => Real.sqrt t/(1+t)) := by fun_prop
  have hd : ContinuousAt (fun t : ℝ => 1+t) (x^2) := by fun_prop
  have he := intervalIntegral.integral_hasDerivAt_right hc.intervalIntegrable
    hm.aestronglyMeasurable.stronglyMeasurableAtFilter
    (Real.continuous_sqrt.continuousAt.div hd (by positivity))
  apply (he.comp x (dpow (hasDerivAt_id' x) 2)).congr_deriv
  norm_num <;> ring

theorem exercise158 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u => ∫ t in (0:ℝ)..Real.log u, Real.exp t) 1 x := by
  apply (upper Real.exp Real.continuous_exp 0 (Real.hasDerivAt_log hx.ne')).congr_deriv
  rw [Real.exp_log hx]
  field_simp

theorem exercise159 (x : ℝ) :
    HasDerivAt (fun _ : ℝ => ∫ t in (1:ℝ)..Real.exp 2, Real.log (t^2)) 0 x :=
  hasDerivAt_const x _


/-! ### Evaluation on intervals avoiding poles
Only the derivative and continuity on the segment are required. -/

theorem evaluateOn (F f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) {v : ℝ}
    (hc : ∀ x ∈ Icc a b, ContinuousAt f x)
    (hd : ∀ x ∈ Icc a b, HasDerivAt F (f x) x)
    (he : F b - F a = v) : (∫ t in a..b, f t) = v := by
  have hc' : ContinuousOn f (Icc a b) := fun x hx => (hc x hx).continuousWithinAt
  have hi := law5 F f a b (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab])
  exact hi.trans he

theorem sqrtFour : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
theorem sqrtNine : Real.sqrt 9 = 3 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)

theorem checkpoint19 :
    (∫ t in (1)..(2), 1/t^4) = 7/24 := by
  apply evaluateOn (fun u => (0-1)/(3*u^3)) (fun t => 1/t^4) (1) (2) (by norm_num)
  · rintro x ⟨hl,hr⟩
    have hx : x ≠ 0 := by linarith
    fun_prop (disch := first | positivity | assumption | linarith)
  · rintro x ⟨hl,hr⟩
    have hx : x ≠ 0 := by linarith
    apply (ddiv (dsub (hasDerivAt_const x (0 : ℝ)) (hasDerivAt_const x (1 : ℝ))) (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (by first | positivity | assumption | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx))).congr_deriv
    norm_num <;> field_simp <;> ring
  · norm_num <;> ring

theorem exercise169 :
    (∫ t in (1)..(4), 4/t^2) = 3 := by
  apply evaluateOn (fun u => (0-4)/u) (fun t => 4/t^2) (1) (4) (by norm_num)
  · rintro x ⟨hl,hr⟩
    have hx : x ≠ 0 := by linarith
    fun_prop (disch := first | positivity | assumption | linarith)
  · rintro x ⟨hl,hr⟩
    have hx : x ≠ 0 := by linarith
    apply (ddiv (dsub (hasDerivAt_const x (0 : ℝ)) (hasDerivAt_const x (4 : ℝ))) (hasDerivAt_id' x) (by first | positivity | assumption | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx))).congr_deriv
    norm_num <;> field_simp <;> ring
  · norm_num <;> ring

theorem exercise177 :
    (∫ t in (1/4)..(4), t^2-1/t^2) = 1125/64 := by
  apply evaluateOn (fun u => u^3/3+1/u) (fun t => t^2-1/t^2) (1/4) (4) (by norm_num)
  · rintro x ⟨hl,hr⟩
    have hx : x ≠ 0 := by linarith
    fun_prop (disch := first | positivity | assumption | linarith)
  · rintro x ⟨hl,hr⟩
    have hx : x ≠ 0 := by linarith
    apply (dadd (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by first | positivity | assumption | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx))) (ddiv (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_id' x) (by first | positivity | assumption | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx)))).congr_deriv
    norm_num <;> field_simp <;> ring
  · norm_num <;> ring

theorem exercise178 :
    (∫ t in (1)..(2), 2/t^3) = 3/4 := by
  apply evaluateOn (fun u => (0-1)/u^2) (fun t => 2/t^3) (1) (2) (by norm_num)
  · rintro x ⟨hl,hr⟩
    have hx : x ≠ 0 := by linarith
    fun_prop (disch := first | positivity | assumption | linarith)
  · rintro x ⟨hl,hr⟩
    have hx : x ≠ 0 := by linarith
    apply (ddiv (dsub (hasDerivAt_const x (0 : ℝ)) (hasDerivAt_const x (1 : ℝ))) (dpow (hasDerivAt_id' x) 2) (by first | positivity | assumption | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx))).congr_deriv
    norm_num <;> field_simp <;> ring
  · norm_num <;> ring

theorem exercise179 :
    (∫ t in (1)..(4), 1/(2*(Real.sqrt t))) = 1 := by
  apply evaluateOn (fun u => (Real.sqrt u)) (fun t => 1/(2*(Real.sqrt t))) (1) (4) (by norm_num)
  · rintro x ⟨hl,hr⟩
    have hx : x ≠ 0 := by linarith
    have hw : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    fun_prop (disch := first | positivity | assumption | linarith)
  · rintro x ⟨hl,hr⟩
    have hx : x ≠ 0 := by linarith
    have hw : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    apply (Real.hasDerivAt_sqrt hx).congr_deriv
    norm_num <;> field_simp <;> ring
  · norm_num [sqrtFour]

theorem exercise188 :
    (∫ t in (1)..(2), 1/t^2-1/t^3) = 1/8 := by
  apply evaluateOn (fun u => (0-1)/u+1/(2*u^2)) (fun t => 1/t^2-1/t^3) (1) (2) (by norm_num)
  · rintro x ⟨hl,hr⟩
    have hx : x ≠ 0 := by linarith
    fun_prop (disch := first | positivity | assumption | linarith)
  · rintro x ⟨hl,hr⟩
    have hx : x ≠ 0 := by linarith
    apply (dadd (ddiv (dsub (hasDerivAt_const x (0 : ℝ)) (hasDerivAt_const x (1 : ℝ))) (hasDerivAt_id' x) (by first | positivity | assumption | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx))) (ddiv (hasDerivAt_const x (1 : ℝ)) (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (by first | positivity | assumption | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx)))).congr_deriv
    norm_num <;> field_simp <;> ring
  · norm_num <;> ring

theorem exercise189 :
    (∫ t in (-2)..(-1), 1/t^2-1/t^3) = 7/8 := by
  apply evaluateOn (fun u => (0-1)/u+1/(2*u^2)) (fun t => 1/t^2-1/t^3) (-2) (-1) (by norm_num)
  · rintro x ⟨hl,hr⟩
    have hx : x ≠ 0 := by linarith
    fun_prop (disch := first | positivity | assumption | linarith)
  · rintro x ⟨hl,hr⟩
    have hx : x ≠ 0 := by linarith
    apply (dadd (ddiv (dsub (hasDerivAt_const x (0 : ℝ)) (hasDerivAt_const x (1 : ℝ))) (hasDerivAt_id' x) (by first | positivity | assumption | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx))) (ddiv (hasDerivAt_const x (1 : ℝ)) (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (by first | positivity | assumption | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx)))).congr_deriv
    norm_num <;> field_simp <;> ring
  · norm_num <;> ring

theorem exercise167 :
    (∫ t in (1)..(9), (Real.sqrt t)+t^2) = 260 := by
  apply evaluateOn (fun u => 2*(Real.sqrt u)^3/3+u^3/3) (fun t => (Real.sqrt t)+t^2) (1) (9) (by norm_num)
  · rintro x ⟨hl,hr⟩
    have hx : x ≠ 0 := by linarith
    have hw : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    fun_prop (disch := first | positivity | assumption | linarith)
  · rintro x ⟨hl,hr⟩
    have hx : x ≠ 0 := by linarith
    have hw : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    apply (dadd (ddiv (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (Real.hasDerivAt_sqrt hx) 3)) (hasDerivAt_const x (3 : ℝ)) (by first | positivity | assumption | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx))) (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by first | positivity | assumption | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx)))).congr_deriv
    norm_num <;> field_simp <;> ring
  · norm_num [sqrtNine]

theorem example21 :
    (∫ t in (1)..(9), (t-1)/(Real.sqrt t)) = 40/3 := by
  apply evaluateOn (fun u => 2*(Real.sqrt u)^3/3-2*(Real.sqrt u)) (fun t => (t-1)/(Real.sqrt t)) (1) (9) (by norm_num)
  · rintro x ⟨hl,hr⟩
    have hx : x ≠ 0 := by linarith
    have hw : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    fun_prop (disch := first | positivity | assumption | linarith)
  · rintro x ⟨hl,hr⟩
    have hx : x ≠ 0 := by linarith
    have hw : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    apply (dsub (ddiv (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (Real.hasDerivAt_sqrt hx) 3)) (hasDerivAt_const x (3 : ℝ)) (by first | positivity | assumption | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx))) (dmul (hasDerivAt_const x (2 : ℝ)) (Real.hasDerivAt_sqrt hx))).congr_deriv
    rw [show x-1 = Real.sqrt x ^ 2 - 1 by rw [Real.sq_sqrt (by linarith)]]
    norm_num <;> field_simp <;> ring
  · norm_num [sqrtNine]

theorem example23 :
    (∫ t in (1)..(4), (Real.sqrt t)*(1+t)) = 256/15 := by
  apply evaluateOn (fun u => 2*(Real.sqrt u)^3/3+2*(Real.sqrt u)^5/5) (fun t => (Real.sqrt t)*(1+t)) (1) (4) (by norm_num)
  · rintro x ⟨hl,hr⟩
    have hx : x ≠ 0 := by linarith
    have hw : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    fun_prop (disch := first | positivity | assumption | linarith)
  · rintro x ⟨hl,hr⟩
    have hx : x ≠ 0 := by linarith
    have hw : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    apply (dadd (ddiv (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (Real.hasDerivAt_sqrt hx) 3)) (hasDerivAt_const x (3 : ℝ)) (by first | positivity | assumption | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx))) (ddiv (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (Real.hasDerivAt_sqrt hx) 5)) (hasDerivAt_const x (5 : ℝ)) (by first | positivity | assumption | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx)))).congr_deriv
    rw [show 1+x = 1+Real.sqrt x ^ 2 by rw [Real.sq_sqrt (by linarith)]]
    norm_num <;> field_simp <;> ring
  · norm_num [sqrtFour]

theorem exercise180 :
    (∫ t in (1)..(4), (2-(Real.sqrt t))/t^2) = 1/2 := by
  apply evaluateOn (fun u => (0-2)/u+2/(Real.sqrt u)) (fun t => (2-(Real.sqrt t))/t^2) (1) (4) (by norm_num)
  · rintro x ⟨hl,hr⟩
    have hx : x ≠ 0 := by linarith
    have hw : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    fun_prop (disch := first | positivity | assumption | linarith)
  · rintro x ⟨hl,hr⟩
    have hx : x ≠ 0 := by linarith
    have hw : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    apply (dadd (ddiv (dsub (hasDerivAt_const x (0 : ℝ)) (hasDerivAt_const x (2 : ℝ))) (hasDerivAt_id' x) (by first | positivity | assumption | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx))) (ddiv (hasDerivAt_const x (2 : ℝ)) (Real.hasDerivAt_sqrt hx) (by first | positivity | assumption | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx)))).congr_deriv
    have he : x^2 = (Real.sqrt x)^4 := by rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,Real.sq_sqrt (by linarith)]
    norm_num <;> rw [he] <;> field_simp <;> ring
  · norm_num [sqrtFour]


theorem exercise166 : (∫ t in (0:ℝ)..6, Real.sqrt (t^3)) =
    (6:ℝ)^((5:ℝ)/2)/(5/2) := by
  have he : (∫ t in (0:ℝ)..6, Real.sqrt (t^3)) =
      ∫ t in (0:ℝ)..6, t^((3:ℝ)/2) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 6)]
    intro x hx
    change Real.sqrt (x^3) = x^((3:ℝ)/2)
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul hx.1]
    norm_num
  rw [he,integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 3/2)),
    show (3:ℝ)/2 + 1 = 5/2 by norm_num,Real.zero_rpow (by norm_num),sub_zero]

theorem halfPower (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    (a^2)^((n:ℝ)/2) = a^n := by
  rw [← Real.rpow_natCast_mul ha, show ((2:ℕ):ℝ)*((n:ℝ)/2) = n by push_cast; ring,
    Real.rpow_natCast]

theorem exercise176 :
    (∫ t in (4:ℝ)..8, 4*t^((5:ℝ)/2)-3*t^((3:ℝ)/2)) =
    4*((8:ℝ)^((7:ℝ)/2)-128)/(7/2)-3*((8:ℝ)^((5:ℝ)/2)-32)/(5/2) := by
  have h₅ : Continuous (fun t : ℝ => 4*t^((5:ℝ)/2)) :=
    continuous_const.mul (continuous_id.rpow_const (by intro x; right; norm_num))
  have h₃ : Continuous (fun t : ℝ => 3*t^((3:ℝ)/2)) :=
    continuous_const.mul (continuous_id.rpow_const (by intro x; right; norm_num))
  rw [intervalIntegral.integral_sub (h₅.intervalIntegrable _ _) (h₃.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 5/2)),
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 3/2))]
  have h7 : (4:ℝ)^((7:ℝ)/2) = 128 := by
    rw [show (4:ℝ) = 2^2 by norm_num, show (7:ℝ)/2 = ((7:ℕ):ℝ)/2 by norm_num,
      halfPower 2 (by norm_num) 7]
    norm_num
  have h5 : (4:ℝ)^((5:ℝ)/2) = 32 := by
    rw [show (4:ℝ) = 2^2 by norm_num, show (5:ℝ)/2 = ((5:ℕ):ℝ)/2 by norm_num,
      halfPower 2 (by norm_num) 5]
    norm_num
  rw [show (5:ℝ)/2+1 = 7/2 by norm_num,show (3:ℝ)/2+1 = 5/2 by norm_num,h7,h5]
  ring

theorem exercise181 :
    (∫ t in (1:ℝ)..16, 1/t^((1:ℝ)/4)) = 28/3 := by
  have he : (∫ t in (1:ℝ)..16, 1/t^((1:ℝ)/4)) =
      ∫ t in (1:ℝ)..16, t^(-((1:ℝ)/4)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 16)]
    intro x hx
    change 1/x^((1:ℝ)/4) = x^(-((1:ℝ)/4))
    rw [Real.rpow_neg (by linarith [hx.1] : 0 ≤ x),one_div]
  rw [he,integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(1/4))),
    show -((1:ℝ)/4)+1 = 3/4 by norm_num,Real.one_rpow]
  have hr : (16:ℝ)^((3:ℝ)/4) = 8 := by
    rw [show (16:ℝ) = 2^4 by norm_num,← Real.rpow_natCast_mul (by norm_num),
      show ((4:ℕ):ℝ)*((3:ℝ)/4) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    norm_num
  rw [hr]
  norm_num

theorem exercise182 : (∫ t in (0:ℝ)..(2*π), Real.cos t) = 0 := by
  rw [integral_cos]
  simp

theorem exercise183 : (∫ t in (0:ℝ)..(π/2), Real.sin t) = 1 := by
  rw [integral_sin]
  simp

theorem exercise184 : (∫ t in (0:ℝ)..(π/4), 1/(Real.cos t)^2) = 1 := by
  apply evaluateOn Real.tan (fun t => 1/(Real.cos t)^2) 0 (π/4) (by positivity)
  · rintro x ⟨hl,hr⟩
    have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
    fun_prop (disch := positivity)
  · rintro x ⟨hl,hr⟩
    exact Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩).ne'
  · simp [Real.tan_pi_div_four]

theorem exercise185 :
    (∫ t in (0)..(π/4), 1/(Real.cos t)*((Real.sin t)/(Real.cos t))) = Real.sqrt 2 - 1 := by
  apply evaluateOn (fun u => 1/(Real.cos u)) (fun t => 1/(Real.cos t)*((Real.sin t)/(Real.cos t))) (0) (π/4) (by positivity)
  · rintro x ⟨hl,hr⟩
    have hx : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩).ne'
    fun_prop (disch := first | positivity | assumption)
  · rintro x ⟨hl,hr⟩
    have hx : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩).ne'
    apply (ddiv (hasDerivAt_const x (1 : ℝ)) (Real.hasDerivAt_cos x) (by first | positivity | assumption | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx))).congr_deriv
    norm_num <;> field_simp <;> ring
  · rw [Real.cos_pi_div_four,Real.cos_zero]
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hp : 0 < Real.sqrt 2 := by positivity
    field_simp
    nlinarith

theorem exercise186Reversed :
    (∫ t in (π/4)..(π/3), 1/(Real.sin t)*((Real.cos t)/(Real.sin t))) = 1/Real.sin (π/4)-1/Real.sin (π/3) := by
  apply evaluateOn (fun u => (0-1)/(Real.sin u)) (fun t => 1/(Real.sin t)*((Real.cos t)/(Real.sin t))) (π/4) (π/3) (by linarith [Real.pi_pos])
  · rintro x ⟨hl,hr⟩
    have hx : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).ne'
    fun_prop (disch := first | positivity | assumption)
  · rintro x ⟨hl,hr⟩
    have hx : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).ne'
    apply (ddiv (dsub (hasDerivAt_const x (0 : ℝ)) (hasDerivAt_const x (1 : ℝ))) (Real.hasDerivAt_sin x) (by first | positivity | assumption | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx))).congr_deriv
    norm_num <;> field_simp <;> ring
  · ring

theorem exercise187 :
    (∫ t in (π/4)..(π/2), 1/(Real.sin t)^2) = 1 := by
  apply evaluateOn (fun u => (0-(Real.cos u))/(Real.sin u)) (fun t => 1/(Real.sin t)^2) (π/4) (π/2) (by linarith [Real.pi_pos])
  · rintro x ⟨hl,hr⟩
    have hx : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).ne'
    fun_prop (disch := first | positivity | assumption)
  · rintro x ⟨hl,hr⟩
    have hx : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).ne'
    apply (ddiv (dsub (hasDerivAt_const x (0 : ℝ)) (Real.hasDerivAt_cos x)) (Real.hasDerivAt_sin x) (by first | positivity | assumption | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx))).congr_deriv
    norm_num
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq x]
  · rw [Real.sin_pi_div_two,Real.cos_pi_div_two,Real.sin_pi_div_four,Real.cos_pi_div_four]
    have hp : 0 < Real.sqrt 2 := by positivity
    field_simp <;> ring

theorem exercise186 : (∫ t in (π/3)..(π/4), 1/Real.sin t*(Real.cos t/Real.sin t)) =
    1/Real.sin (π/3)-1/Real.sin (π/4) := by
  rw [intervalIntegral.integral_symm,exercise186Reversed]
  ring

theorem exercise190 (a x : ℝ) : (∫ t in a..x, t^2) = (x^3-a^3)/3 := by
  rw [integral_pow]
  norm_num

theorem exercise191 (x : ℝ) : (∫ t in (1:ℝ)..x, Real.exp t) = Real.exp x-Real.exp 1 := integral_exp

theorem exercise192 (x : ℝ) : (∫ t in (0:ℝ)..x, Real.cos t) = Real.sin x := by
  rw [integral_cos,Real.sin_zero,sub_zero]

theorem exercise193 (x : ℝ) : (∫ t in (-x)..x, Real.sin t) = 0 := by
  rw [integral_sin,Real.cos_neg,sub_self]


/-! ### Project, chapter PDF pp. 54–55
Downward velocity is positive. Times are seconds, lengths feet. -/

def descent (v t : ℝ) :=
  (∫ s in (0:ℝ)..(v/32), 32*s) + ∫ _ in (v/32)..t, v

theorem descentFormula (v t : ℝ) : descent v t = v*t-v^2/64 := by
  rw [descent,intervalIntegral.integral_const_mul,integral_id,
    intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem project1 (t : ℝ) : 32*t = 176 ↔ t = 11/2 := by
  constructor <;> intro h <;> linarith

theorem project2 : descent 176 30 = 4796 := by rw [descentFormula]; norm_num

theorem project3 (t : ℝ) : 12500-descent 176 t = 3000 ↔ t = 9984/176 := by
  rw [descentFormula]
  constructor <;> intro h <;> linarith

theorem project4 (t : ℝ) (h : 12500-descent 176 t = 3000) :
    t+5+(3000-400)/16 = 4933/22 := by
  rw [(project3 t).mp h]
  norm_num

theorem project5 (t : ℝ) : 32*t = 220 ↔ t = 55/8 := by
  constructor <;> intro h <;> linarith

theorem project6 (t : ℝ) : 12500-descent 220 t = 4000 ↔ t = 7405/176 := by
  rw [descentFormula]
  constructor <;> intro h <;> linarith

theorem project7 (t : ℝ) : 12500-descent 44 t = 3000 ↔ t = 38121/176 := by
  rw [descentFormula]
  constructor <;> intro h <;> linarith

/-- Coincident starting and finishing positions imply an intermediate equal speed. -/
theorem exercise144 (f g : ℝ → ℝ) (a b : ℝ) (h : a < b)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (ha : f a = g a) (hb : f b = g b) :
    ∃ t ∈ Ioo a b, deriv f t = deriv g t := by
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_zero (f := fun u => f u - g u)
    h (hf.continuous.sub hg.continuous).continuousOn (by simp [ha,hb])
  rw [(dsub (hf t).hasDerivAt (hg t).hasDerivAt).deriv] at he
  exact ⟨t,ht,sub_eq_zero.mp he⟩

/-- The same argument applies to the altitudes, regardless of horizontal route. -/
theorem exercise145 (h₁ h₂ : ℝ → ℝ) (a b : ℝ) (h : a < b)
    (hf : Differentiable ℝ h₁) (hg : Differentiable ℝ h₂)
    (ha : h₁ a = h₂ a) (hb : h₁ b = h₂ b) :
    ∃ t ∈ Ioo a b, deriv h₁ t = deriv h₂ t := exercise144 h₁ h₂ a b h hf hg ha hb

theorem exercise146 (v : ℝ → ℝ) (a b limit : ℝ) (h : a < b)
    (hv : ContinuousOn v (Icc a b))
    (hfast : limit*(b-a) < ∫ t in a..b, v t) :
    ∃ t ∈ Icc a b, limit < v t := by
  obtain ⟨t,ht,he⟩ := law3 h hv
  refine ⟨t,ht,?_⟩
  rw [he,meanValue]
  exact (lt_div_iff₀ (sub_pos.mpr h)).mpr hfast

/-! ### Integrating speed over sign intervals -/

theorem example25SignedPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*u^2/2-5*u) (3*x-5) (x) := by
  apply (dsub (ddiv (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (2 : ℝ)) (by norm_num)) (dmul (hasDerivAt_const x (5 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem example25Signed (a b : ℝ) :
    (∫ t in a..b, 3*t-5) = (3*b^2/2-5*b) - (3*a^2/2-5*a) :=
  primitive (fun u => 3*u^2/2-5*u) (fun t => 3*t-5) (by fun_prop) (example25SignedPrimitive ) a b

theorem exercise195SignedPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3/3-u^2-3*u) (x^2-2*x-3) (x) := by
  apply (dsub (dsub (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (dpow (hasDerivAt_id' x) 2)) (dmul (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise195Signed (a b : ℝ) :
    (∫ t in a..b, t^2-2*t-3) = (b^3/3-b^2-3*b) - (a^3/3-a^2-3*a) :=
  primitive (fun u => u^3/3-u^2-3*u) (fun t => t^2-2*t-3) (by fun_prop) (exercise195SignedPrimitive ) a b

theorem exercise223SignedPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 4*u-u^2) (4-2*x) (x) := by
  apply (dsub (dmul (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_id' x)) (dpow (hasDerivAt_id' x) 2)).congr_deriv
  norm_num <;> ring

theorem exercise223Signed (a b : ℝ) :
    (∫ t in a..b, 4-2*t) = (4*b-b^2) - (4*a-a^2) :=
  primitive (fun u => 4*u-u^2) (fun t => 4-2*t) (by fun_prop) (exercise223SignedPrimitive ) a b

theorem exercise224SignedPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3/3-3*u^2/2-18*u) (x^2-3*x-18) (x) := by
  apply (dsub (dsub (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (3 : ℝ)) (by norm_num)) (ddiv (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (2 : ℝ)) (by norm_num))) (dmul (hasDerivAt_const x (18 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise224Signed (a b : ℝ) :
    (∫ t in a..b, t^2-3*t-18) = (b^3/3-3*b^2/2-18*b) - (a^3/3-3*a^2/2-18*a) :=
  primitive (fun u => u^3/3-3*u^2/2-18*u) (fun t => t^2-3*t-18) (by fun_prop) (exercise224SignedPrimitive ) a b

theorem exercise225SignedPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2-6*u) (2*x-6) (x) := by
  apply (dsub (dpow (hasDerivAt_id' x) 2) (dmul (hasDerivAt_const x (6 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise225Signed (a b : ℝ) :
    (∫ t in a..b, 2*t-6) = (b^2-6*b) - (a^2-6*a) :=
  primitive (fun u => u^2-6*u) (fun t => 2*t-6) (by fun_prop) (exercise225SignedPrimitive ) a b

theorem exercise226SignedPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3/6-3*u^2/2+3*u) (x^2/2-3*x+3) (x) := by
  apply (dadd (dsub (ddiv (dpow (hasDerivAt_id' x) 3) (hasDerivAt_const x (6 : ℝ)) (by norm_num)) (ddiv (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (2 : ℝ)) (by norm_num))) (dmul (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise226Signed (a b : ℝ) :
    (∫ t in a..b, t^2/2-3*t+3) = (b^3/6-3*b^2/2+3*b) - (a^3/6-3*a^2/2+3*a) :=
  primitive (fun u => u^3/6-3*u^2/2+3*u) (fun t => t^2/2-3*t+3) (by fun_prop) (exercise226SignedPrimitive ) a b

theorem checkpoint22SignedPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.exp u)/2-2*u) ((Real.exp x)/2-2) (x) := by
  apply (dsub (ddiv (Real.hasDerivAt_exp x) (hasDerivAt_const x (2 : ℝ)) (by norm_num)) (dmul (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem checkpoint22Signed (a b : ℝ) :
    (∫ t in a..b, (Real.exp t)/2-2) = ((Real.exp b)/2-2*b) - ((Real.exp a)/2-2*a) :=
  primitive (fun u => (Real.exp u)/2-2*u) (fun t => (Real.exp t)/2-2) (by fun_prop) (checkpoint22SignedPrimitive ) a b

theorem example25 : (∫ t in (0:ℝ)..3, |3*t-5|) = 41/6 := by
  rw [splitIntegral (fun x => |3*x-5|) (by fun_prop) 0 (5/3) 3,
    absNegative (fun x => 3*x-5) 0 (5/3) (by norm_num) (by rintro x ⟨hl,hr⟩; linarith),
    absPositive (fun x => 3*x-5) (5/3) 3 (by norm_num) (by rintro x ⟨hl,hr⟩; linarith),
    example25Signed, example25Signed]
  norm_num

theorem checkpoint22 :
    (∫ t in (0:ℝ)..2, Real.exp t/2-2) = Real.exp 2/2-9/2 := by
  rw [checkpoint22Signed,Real.exp_zero]
  ring

theorem checkpoint22Distance :
    (∫ t in (0:ℝ)..2, |Real.exp t/2-2|) = Real.exp 2/2+4*Real.log 4-15/2 := by
  have hp : (0:ℝ) < 4 := by norm_num
  have h₀ : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h₂ : Real.log 4 ≤ 2 := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log hp,show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.add_one_le_exp (1:ℝ)]
  rw [splitIntegral (fun t => |Real.exp t/2-2|) (by fun_prop) 0 (Real.log 4) 2,
    absNegative (fun t => Real.exp t/2-2) 0 (Real.log 4) h₀
      (by intro x hx; have h := Real.exp_le_exp.mpr hx.2; rw [Real.exp_log hp] at h; linarith),
    absPositive (fun t => Real.exp t/2-2) (Real.log 4) 2 h₂
      (by intro x hx; have h := Real.exp_le_exp.mpr hx.1; rw [Real.exp_log hp] at h; linarith),
    checkpoint22Signed,checkpoint22Signed,Real.exp_zero,Real.exp_log hp]
  ring

theorem exercise194 : (∫ t in (-2:ℝ)..3, |t|) = 13/2 := by
  rw [splitIntegral (fun t => |t|) (by fun_prop) (-2) 0 3,
    absNegative (fun t => t) (-2) 0 (by norm_num) (fun _ hx => hx.2),
    absPositive (fun t => t) 0 3 (by norm_num) (fun _ hx => hx.1),
    integral_id,integral_id]
  norm_num

theorem exercise195 : (∫ t in (-2:ℝ)..4, |t^2-2*t-3|) = 46/3 := by
  rw [splitIntegral (fun t => |t^2-2*t-3|) (by fun_prop) (-2) (-1) 4,
    splitIntegral (fun t => |t^2-2*t-3|) (by fun_prop) (-1) 3 4,
    absPositive (fun t => t^2-2*t-3) (-2) (-1) (by norm_num)
      (by rintro x ⟨hl,hr⟩; nlinarith),
    absNegative (fun t => t^2-2*t-3) (-1) 3 (by norm_num)
      (by rintro x ⟨hl,hr⟩; nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]),
    absPositive (fun t => t^2-2*t-3) 3 4 (by norm_num)
      (by rintro x ⟨hl,hr⟩; nlinarith),
    exercise195Signed,exercise195Signed,exercise195Signed]
  norm_num

theorem exercise196 : (∫ t in (0:ℝ)..π, |Real.cos t|) = 2 := by
  rw [splitIntegral (fun t => |Real.cos t|) (by fun_prop) 0 (π/2) π,
    absPositive Real.cos 0 (π/2) (by positivity)
      (by intro x hx; exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos,hx.1],hx.2⟩),
    absNegative Real.cos (π/2) π (by linarith [Real.pi_pos])
      (by intro x hx; exact Real.cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [Real.pi_pos,hx.2])),
    integral_cos,integral_cos]
  norm_num

theorem exercise197 : (∫ t in (-(π/2))..(π/2), |Real.sin t|) = 2 := by
  rw [splitIntegral (fun t => |Real.sin t|) (by fun_prop) (-(π/2)) 0 (π/2),
    absNegative Real.sin (-(π/2)) 0 (by linarith [Real.pi_pos])
      (by intro x hx; exact Real.sin_nonpos_of_nonpos_of_neg_pi_le hx.2 (by linarith [Real.pi_pos,hx.1])),
    absPositive Real.sin 0 (π/2) (by positivity)
      (by intro x hx; exact Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [Real.pi_pos,hx.2])),
    integral_sin,integral_sin]
  norm_num [Real.cos_neg]


/-! ### Symmetry, motion and net change -/

theorem evenIntegral (f : ℝ → ℝ) (hf : Continuous f) (h : ∀ t, f (-t) = f t) (a : ℝ) :
    (∫ t in (-a)..a, f t) = 2*∫ t in (0:ℝ)..a, f t := by
  have he : (∫ t in (0:ℝ)..a, f (-t)) = ∫ t in (-a)..(-0:ℝ), f t :=
    intervalIntegral.integral_comp_neg f
  simp only [h,neg_zero] at he
  rw [splitIntegral f hf (-a) 0 a,← he]
  ring

theorem oddIntegral (f : ℝ → ℝ) (h : ∀ t, f (-t) = -f t) (a : ℝ) :
    (∫ t in (-a)..a, f t) = 0 := by
  have he : (∫ t in (-a)..a, f (-t)) = ∫ t in (-a)..(-(-a)), f t :=
    intervalIntegral.integral_comp_neg f
  simp only [h,neg_neg,intervalIntegral.integral_neg] at he
  linarith

theorem example28Symmetry :
    (∫ t in (-2:ℝ)..2, 3*t^8-2) = 2*∫ t in (0:ℝ)..2, 3*t^8-2 :=
  evenIntegral (fun t => 3*t^8-2) (by fun_prop) (by intro t; ring) 2

theorem example29 : (∫ t in (-π)..π, -5*Real.sin t) = 0 :=
  oddIntegral (fun t => -5*Real.sin t) (by intro t; rw [Real.sin_neg]; ring) π

theorem exercise168 : (∫ t in (0:ℝ)..π, Real.cos t-Real.sin t) = -2 := by
  rw [intervalIntegral.integral_sub (Real.continuous_cos.intervalIntegrable _ _)
    (Real.continuous_sin.intervalIntegrable _ _),integral_cos,integral_sin]
  norm_num

theorem exercise211 : (∫ t in (0:ℝ)..π, Real.sin t-Real.cos t) = 2 := by
  rw [intervalIntegral.integral_sub (Real.continuous_sin.intervalIntegrable _ _)
    (Real.continuous_cos.intervalIntegrable _ _),integral_sin,integral_cos]
  norm_num

theorem exercise212 : (∫ t in (0:ℝ)..(π/2), t-Real.sin t) = π^2/8-1 := by
  have hi : Continuous (fun t : ℝ => t) := continuous_id
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable _ _)
    (Real.continuous_sin.intervalIntegrable _ _),integral_id,integral_sin]
  norm_num <;> ring

theorem exercise207 (x : ℝ) (hp : 0 < x) :
    HasDerivAt (fun t => 2*(Real.sqrt t)^3/3-2*Real.sqrt t)
      (Real.sqrt x-1/Real.sqrt x) x := by
  have hw := Real.sqrt_pos.mpr hp
  have d := Real.hasDerivAt_sqrt hp.ne'
  apply (dsub (ddiv (dmul (hasDerivAt_const x (2:ℝ)) (dpow d 3))
    (hasDerivAt_const x (3:ℝ)) (by norm_num)) (dmul (hasDerivAt_const x (2:ℝ)) d)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise208 (x : ℝ) :
    HasDerivAt (fun t => Real.exp (2*t)/2 - Real.exp (t/2))
      (Real.exp (2*x)-1/2*Real.exp (x/2)) x := by
  have d := hasDerivAt_id' x
  have c := hasDerivAt_const x (2:ℝ)
  apply (dsub (ddiv (dmul c d).exp c (by norm_num))
    (ddiv d c (by norm_num)).exp).congr_deriv
  ring

theorem exercise209 (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ => (Real.log u)/2) (1/(2*x)) (x) := by
  apply (ddiv (Real.hasDerivAt_log hx) (hasDerivAt_const x (2 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise210 (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ => (Real.log u)+1/u) ((x-1)/x^2) (x) := by
  apply (dadd (Real.hasDerivAt_log hx) (ddiv (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_id' x) (by exact hx))).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise226Velocity (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2/2-3*u+3) (x-3) (x) := by
  apply (dadd (dsub (ddiv (dpow (hasDerivAt_id' x) 2) (hasDerivAt_const x (2 : ℝ)) (by norm_num)) (dmul (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (3 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise227 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 1.5+40*u-4.9*u^2) (40-9.8*x) (x) := by
  apply (dsub (dadd (hasDerivAt_const x (1.5 : ℝ)) (dmul (hasDerivAt_const x (40 : ℝ)) (hasDerivAt_id' x))) (dmul (hasDerivAt_const x (4.9 : ℝ)) (dpow (hasDerivAt_id' x) 2))).congr_deriv
  norm_num <;> ring

theorem exercise227Acceleration (x : ℝ) :
    HasDerivAt (fun u : ℝ => 40-9.8*u) (-9.8) (x) := by
  apply (dsub (hasDerivAt_const x (40 : ℝ)) (dmul (hasDerivAt_const x (9.8 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise228 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3+60*u-4.9*u^2) (60-9.8*x) (x) := by
  apply (dsub (dadd (hasDerivAt_const x (3 : ℝ)) (dmul (hasDerivAt_const x (60 : ℝ)) (hasDerivAt_id' x))) (dmul (hasDerivAt_const x (4.9 : ℝ)) (dpow (hasDerivAt_id' x) 2))).congr_deriv
  norm_num <;> ring

theorem exercise228Acceleration (x : ℝ) :
    HasDerivAt (fun u : ℝ => 60-9.8*u) (-9.8) (x) := by
  apply (dsub (hasDerivAt_const x (60 : ℝ)) (dmul (hasDerivAt_const x (9.8 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise250 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 0-0.70*u^3/3+1.44*u^2/2+10.44*u) (-0.70*x^2+1.44*x+10.44) (x) := by
  apply (dadd (dadd (dsub (hasDerivAt_const x (0 : ℝ)) (ddiv (dmul (hasDerivAt_const x (0.70 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (3 : ℝ)) (by norm_num))) (ddiv (dmul (hasDerivAt_const x (1.44 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (2 : ℝ)) (by norm_num))) (dmul (hasDerivAt_const x (10.44 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise251Velocity (x : ℝ) :
    HasDerivAt (fun u : ℝ => (0-0.70*u^4/12+1.44*u^3/6+10.44*u^2/2)/3600) ((0-0.70*x^3/3+1.44*x^2/2+10.44*x)/3600) (x) := by
  apply (ddiv (dadd (dadd (dsub (hasDerivAt_const x (0 : ℝ)) (ddiv (dmul (hasDerivAt_const x (0.70 : ℝ)) (dpow (hasDerivAt_id' x) 4)) (hasDerivAt_const x (12 : ℝ)) (by norm_num))) (ddiv (dmul (hasDerivAt_const x (1.44 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (6 : ℝ)) (by norm_num))) (ddiv (dmul (hasDerivAt_const x (10.44 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (2 : ℝ)) (by norm_num))) (hasDerivAt_const x (3600 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem iceboatFirstPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 20*u^2+10*u) (2*(20*x+5)) (x) := by
  apply (dadd (dmul (hasDerivAt_const x (20 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (dmul (hasDerivAt_const x (10 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem iceboatFirst :
    (∫ t in (0)..(1/2), 2*(20*t+5)) = 10 := by
  rw [primitive (fun u => 20*u^2+10*u) (fun t => 2*(20*t+5)) (by fun_prop) (iceboatFirstPrimitive ) (0) (1/2)]
  norm_num <;> ring

theorem iceboatSecondPrimitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => 0-10*u^2+30*u) (2*(0-10*x+15)) (x) := by
  apply (dadd (dsub (hasDerivAt_const x (0 : ℝ)) (dmul (hasDerivAt_const x (10 : ℝ)) (dpow (hasDerivAt_id' x) 2))) (dmul (hasDerivAt_const x (30 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem iceboatSecond :
    (∫ t in (1/2)..(1), 2*(0-10*t+15)) = 15/2 := by
  rw [primitive (fun u => 0-10*u^2+30*u) (fun t => 2*(0-10*t+15)) (by fun_prop) (iceboatSecondPrimitive ) (1/2) (1)]
  norm_num <;> ring

theorem exercise214Primitive (s x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2) (2*x) (x) := by
  apply (dpow (hasDerivAt_id' x) 2).congr_deriv
  norm_num <;> ring

theorem exercise214 (s : ℝ) :
    (∫ t in (s)..(2*s), 2*t) = 3*s^2 := by
  rw [primitive (fun u => u^2) (fun t => 2*t) (by fun_prop) (exercise214Primitive s) (s) (2*s)]
  norm_num <;> ring

theorem squareScalePrimitive (k x : ℝ) :
    HasDerivAt (fun u : ℝ => k*u^2) (2*k*x) (x) := by
  apply (dmul (hasDerivAt_const x (k : ℝ)) (dpow (hasDerivAt_id' x) 2)).congr_deriv
  norm_num <;> ring

theorem squareScale (k : ℝ) (a b : ℝ) :
    (∫ t in a..b, 2*k*t) = (k*b^2) - (k*a^2) :=
  primitive (fun u => k*u^2) (fun t => 2*k*t) (by fun_prop) (squareScalePrimitive k) a b

theorem exercise219Primitive (s x : ℝ) :
    HasDerivAt (fun u : ℝ => 6*u^2) (12*x) (x) := by
  apply (dmul (hasDerivAt_const x (6 : ℝ)) (dpow (hasDerivAt_id' x) 2)).congr_deriv
  norm_num <;> ring

theorem exercise219 (s : ℝ) :
    (∫ t in (s)..(2*s), 12*t) = 18*s^2 := by
  rw [primitive (fun u => 6*u^2) (fun t => 12*t) (by fun_prop) (exercise219Primitive s) (s) (2*s)]
  norm_num <;> ring

theorem exercise220Primitive (s x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3) (3*x^2) (x) := by
  apply (dpow (hasDerivAt_id' x) 3).congr_deriv
  norm_num <;> ring

theorem exercise220 (s : ℝ) :
    (∫ t in (s)..(2*s), 3*t^2) = 7*s^3 := by
  rw [primitive (fun u => u^3) (fun t => 3*t^2) (by fun_prop) (exercise220Primitive s) (s) (2*s)]
  norm_num <;> ring

theorem exercise221Primitive (r x : ℝ) :
    HasDerivAt (fun u : ℝ => 4*π*u^2) (8*π*x) (x) := by
  apply (dmul (dmul (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_const x (π : ℝ))) (dpow (hasDerivAt_id' x) 2)).congr_deriv
  norm_num <;> ring

theorem exercise221 (r : ℝ) :
    (∫ t in (r)..(2*r), 8*π*t) = 12*π*r^2 := by
  rw [primitive (fun u => 4*π*u^2) (fun t => 8*π*t) (by fun_prop) (exercise221Primitive r) (r) (2*r)]
  norm_num <;> ring

theorem exercise222Primitive (r x : ℝ) :
    HasDerivAt (fun u : ℝ => 4*π*u^3/3) (4*π*x^2) (x) := by
  apply (ddiv (dmul (dmul (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_const x (π : ℝ))) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (3 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem exercise222 (r : ℝ) :
    (∫ t in (r)..(2*r), 4*π*t^2) = 28*π*r^3/3 := by
  rw [primitive (fun u => 4*π*u^3/3) (fun t => 4*π*t^2) (by fun_prop) (exercise222Primitive r) (r) (2*r)]
  norm_num <;> ring

theorem exercise251Primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => (0-0.70*u^4/12+1.44*u^3/6+10.44*u^2/2)/3600) ((0-0.70*x^3/3+1.44*x^2/2+10.44*x)/3600) (x) := by
  apply (ddiv (dadd (dadd (dsub (hasDerivAt_const x (0 : ℝ)) (ddiv (dmul (hasDerivAt_const x (0.70 : ℝ)) (dpow (hasDerivAt_id' x) 4)) (hasDerivAt_const x (12 : ℝ)) (by norm_num))) (ddiv (dmul (hasDerivAt_const x (1.44 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (hasDerivAt_const x (6 : ℝ)) (by norm_num))) (ddiv (dmul (hasDerivAt_const x (10.44 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (hasDerivAt_const x (2 : ℝ)) (by norm_num))) (hasDerivAt_const x (3600 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem exercise251 :
    (∫ t in (0)..(5), (0-0.70*t^3/3+1.44*t^2/2+10.44*t)/3600) = 2977/86400 := by
  rw [primitive (fun u => (0-0.70*u^4/12+1.44*u^3/6+10.44*u^2/2)/3600) (fun t => (0-0.70*t^3/3+1.44*t^2/2+10.44*t)/3600) (by fun_prop) (exercise251Primitive ) (0) (5)]
  norm_num <;> ring

theorem example27 :
    (∫ t in (0:ℝ)..(1/2), 2*(20*t+5)) + (∫ _ in (1/2:ℝ)..1, (30:ℝ)) = 25 := by
  rw [iceboatFirst,intervalIntegral.integral_const,smul_eq_mul]
  norm_num

theorem checkpoint23 :
    (∫ t in (0:ℝ)..(1/2), 2*(20*t+5)) + (∫ t in (1/2:ℝ)..1, 2*(0-10*t+15)) = 35/2 := by
  rw [iceboatFirst,iceboatSecond]
  norm_num

theorem exercise215 (n : ℕ) : (∫ _ in (1:ℝ)..2, (n:ℝ)) = n := by
  rw [intervalIntegral.integral_const,smul_eq_mul]
  ring

/-- Using the coefficient p printed in the chapter, in square feet. -/
def printedPentagon : ℝ := Real.sqrt (5+Real.sqrt (5+2*Real.sqrt 5))/4

theorem exercise216 : (∫ x in (360:ℝ)..920, 2*printedPentagon*x) = 716800*printedPentagon := by
  rw [squareScale]
  ring

/-- This calculation works for any common pentagonal area coefficient. -/
theorem exercise217 (p : ℝ) : (∫ x in (1:ℝ)..2, 2*(12*p)*x) = 36*p := by
  rw [squareScale]
  ring

theorem exercise218 : (∫ x in (1:ℝ)..2, 2*(20*Real.sqrt 3/4)*x) = 15*Real.sqrt 3 := by
  rw [squareScale]
  ring

theorem exercise223 (t : ℝ) :
    (∫ x in (0:ℝ)..t, 4-2*x) = 4*t-t^2 ∧
    (∫ x in (0:ℝ)..2, |4-2*x|) = 4 := by
  rw [absPositive (fun x => 4-2*x) 0 2 (by norm_num)
    (by rintro x ⟨hl,hr⟩; linarith),exercise223Signed,exercise223Signed]
  norm_num

theorem exercise224 (t : ℝ) :
    (∫ x in (0:ℝ)..t, x^2-3*x-18) = t^3/3-3*t^2/2-18*t ∧
    (∫ x in (0:ℝ)..6, |x^2-3*x-18|) = 90 := by
  rw [absNegative (fun x => x^2-3*x-18) 0 6 (by norm_num)
    (by rintro x ⟨hl,hr⟩; nlinarith [mul_nonneg hl (sub_nonneg.mpr hr)]),
    exercise224Signed,exercise224Signed]
  norm_num

theorem exercise225 (t : ℝ) (ht : 0 ≤ t) :
    (∫ x in (0:ℝ)..t, |2*x-6|) = if t ≤ 3 then 6*t-t^2 else t^2-6*t+18 := by
  split_ifs with h
  · rw [absNegative (fun x => 2*x-6) 0 t ht
      (by rintro x ⟨hl,hr⟩; linarith),exercise225Signed]
    ring
  · rw [splitIntegral (fun x => |2*x-6|) (by fun_prop) 0 3 t,
      absNegative (fun x => 2*x-6) 0 3 (by norm_num) (by rintro x ⟨hl,hr⟩; linarith),
      absPositive (fun x => 2*x-6) 3 t (by linarith) (by rintro x ⟨hl,hr⟩; linarith),
      exercise225Signed,exercise225Signed]
    ring

theorem exercise225Distance : (∫ x in (0:ℝ)..6, |2*x-6|) = 18 := by
  rw [exercise225 6 (by norm_num)]
  norm_num

theorem exercise226 :
    (∫ x in (0:ℝ)..6, |x^2/2-3*x+3|) = 4*Real.sqrt 3 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hp := Real.sqrt_nonneg 3
  have hm : Real.sqrt 3 ≤ 3 := by nlinarith
  let a := 3-Real.sqrt 3
  let b := 3+Real.sqrt 3
  have h₁ : 0 ≤ a := by dsimp [a]; linarith
  have h₂ : a ≤ b := by dsimp [a,b]; linarith
  have h₃ : b ≤ 6 := by dsimp [b]; linarith
  have fac (x : ℝ) : x^2/2-3*x+3 = (x-a)*(x-b)/2 := by
    dsimp [a,b]
    nlinarith
  rw [splitIntegral (fun x => |x^2/2-3*x+3|) (by fun_prop) 0 a 6,
    splitIntegral (fun x => |x^2/2-3*x+3|) (by fun_prop) a b 6,
    absPositive (fun x => x^2/2-3*x+3) 0 a h₁
      (by intro x hx; rw [fac]; exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr hx.2) (sub_nonpos.mpr (hx.2.trans h₂))) (by norm_num)),
    absNegative (fun x => x^2/2-3*x+3) a b h₂
      (by intro x hx; rw [fac]; linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1) (sub_nonpos.mpr hx.2)]),
    absPositive (fun x => x^2/2-3*x+3) b 6 h₃
      (by intro x hx; rw [fac]; exact div_nonneg (mul_nonneg
        (sub_nonneg.mpr (h₂.trans hx.1)) (sub_nonneg.mpr hx.1)) (by norm_num)),
    exercise226Signed,exercise226Signed,exercise226Signed]
  dsimp [a,b]
  nlinarith [congrArg (fun z : ℝ => z*Real.sqrt 3) hs]


/-! ### Cosine models, races, periodic averages and orbits -/

theorem cosinePrimitive (A B w p : ℝ) (hw : w ≠ 0) (t : ℝ) :
    HasDerivAt (fun x => A*x+B/w*Real.sin (w*x-p)) (A+B*Real.cos (w*t-p)) t := by
  have hd := dsub (dmul (hasDerivAt_const t w) (hasDerivAt_id' t)) (hasDerivAt_const t p)
  apply (dadd (dmul (hasDerivAt_const t A) (hasDerivAt_id' t))
    (dmul (hasDerivAt_const t (B/w)) hd.sin)).congr_deriv
  field_simp <;> ring

theorem cosineChange (A B w p : ℝ) (hw : w ≠ 0) (a b : ℝ) :
    (∫ x in a..b, A+B*Real.cos (w*x-p)) =
      A*(b-a)+B/w*(Real.sin (w*b-p)-Real.sin (w*a-p)) := by
  rw [primitive (fun x => A*x+B/w*Real.sin (w*x-p)) (fun x => A+B*Real.cos (w*x-p))
    (by fun_prop) (cosinePrimitive A B w p hw)]
  ring

theorem kathy (t : ℝ) :
    (∫ x in (0:ℝ)..t, 10+Real.cos (π/2*x)) = 10*t+2/π*Real.sin (π/2*t) := by
  have h := cosineChange 10 1 (π/2) 0 (by positivity) 0 t
  simp only [sub_zero,one_mul,mul_zero,Real.sin_zero] at h
  rw [h]
  ring

theorem example22 : (∫ t in (0:ℝ)..5, 5+2*t) < (∫ t in (0:ℝ)..5, 10+Real.cos (π/2*t)) := by
  rw [example22James,kathy,show π/2*5 = π/2+2*π by ring,Real.sin_add_two_pi,Real.sin_pi_div_two]
  linarith [show 0 < 2/π by positivity]

theorem checkpoint20 : (∫ t in (0:ℝ)..3, 5+2*t) < (∫ t in (0:ℝ)..3, 10+Real.cos (π/2*t)) := by
  rw [checkpoint20James,kathy,show π/2*3 = π/2+π by ring,Real.sin_add_pi,Real.sin_pi_div_two]
  have h : 2/π < 1 := (div_lt_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  linarith

def season (A B t : ℝ) := A+B*Real.cos (π/6*t)

theorem seasonIntegral (A B a b : ℝ) :
    (∫ t in a..b, season A B t) =
      A*(b-a)+B/(π/6)*(Real.sin (π/6*b)-Real.sin (π/6*a)) := by
  simpa only [season,sub_zero] using cosineChange A B (π/6) 0 (by positivity) a b

theorem annual (A B : ℝ) : (∫ t in (0:ℝ)..12, season A B t) = 12*A := by
  rw [seasonIntegral,show π/6*12 = 2*π by ring,Real.sin_two_pi,mul_zero,Real.sin_zero]
  ring

theorem halfYear (A B : ℝ) :
    (∫ t in (3:ℝ)..9, season A B t) = 6*A-12*B/π := by
  rw [seasonIntegral,show π/6*9 = π/2+π by ring,show π/6*3 = π/2 by ring,
    Real.sin_add_pi,Real.sin_pi_div_two]
  ring

theorem quarterPoints (A B : ℝ) : season A B 3 = A ∧ season A B 9 = A := by
  unfold season
  rw [show π/6*9 = π/2+π by ring,show π/6*3 = π/2 by ring,
    Real.cos_add_pi,Real.cos_pi_div_two]
  simp

/-- Daylight hours, in the month parameter of the exercise. -/
theorem exercise198 :
    meanValue (season 12.25 (-3.75)) 0 12 = 12.25 ∧
    season 12.25 (-3.75) 3 = 12.25 ∧ season 12.25 (-3.75) 9 = 12.25 ∧
    (∫ t in (3:ℝ)..9, season 12.25 (-3.75) t) = 73.5+45/π ∧
    meanValue (season 12.25 (-3.75)) 3 9 = 12.25+7.5/π := by
  refine ⟨?_,(quarterPoints _ _).1,(quarterPoints _ _).2,?_,?_⟩
  · rw [meanValue,annual]
    norm_num
  · rw [halfYear]
    ring
  · rw [meanValue,halfYear]
    ring

theorem exercise198Complement (A B : ℝ) :
    ((∫ t in (0:ℝ)..3, season A B t)+(∫ t in (9:ℝ)..12, season A B t))/6 = A+2*B/π ∧
    (A+2*B/π+meanValue (season A B) 3 9)/2 = A := by
  have hc : Continuous (season A B) := by unfold season; fun_prop
  have he := annual A B
  rw [splitIntegral _ hc 0 3 12,splitIntegral _ hc 3 9 12,halfYear] at he
  constructor
  · rw [show 12*B/π = 6*(2*B/π) by ring] at he
    linarith
  · rw [meanValue,halfYear]
    ring

/-- Gasoline consumption in billions of gallons. -/
theorem exercise199 :
    meanValue (season 11.21 (-1)) 0 12 = 11.21 ∧
    season 11.21 (-1) 3 = 11.21 ∧ season 11.21 (-1) 9 = 11.21 ∧
    (∫ t in (0:ℝ)..12, season 11.21 (-1) t)*10^9 = 134520000000 ∧
    meanValue (season 11.21 (-1)) 3 9 = 11.21+2/π := by
  refine ⟨?_,(quarterPoints _ _).1,(quarterPoints _ _).2,?_,?_⟩
  · rw [meanValue,annual]
    norm_num
  · rw [annual]
    norm_num
  · rw [meanValue,halfYear]
    ring

/-- At the apsides the velocity is transverse. Equal areal rates and the shorter
January radius imply a greater January speed. -/
theorem exercise202 (rJan rJul vJan vJul : ℝ) (hp : 0 < rJan) (hr : rJan < rJul)
    (hv : 0 < vJul) (he : rJan*vJan = rJul*vJul) : vJul < vJan := by
  apply (mul_lt_mul_iff_right₀ hp).mp
  rw [he]
  exact mul_lt_mul_of_pos_right hr hv

theorem exercise203 (a b c t : ℝ) (he : c^2 = a^2-b^2) (hc : 0 ≤ c) (ha : c ≤ a) :
    Real.sqrt ((a*Real.cos t+c)^2+(b*Real.sin t)^2) = a+c*Real.cos t := by
  have hn : 0 ≤ a+c*Real.cos t := by nlinarith [Real.neg_one_le_cos t]
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) hn).mpr
  have h₁ := congrArg (fun z : ℝ => b^2*z) (Real.sin_sq_add_cos_sq t)
  have h₂ := congrArg (fun z : ℝ => z*Real.cos t^2) he
  nlinarith

theorem exercise203Average (a c : ℝ) :
    meanValue (fun x => a+c*Real.cos x) 0 (2*π) = a := by
  have he := cosineChange a c 1 0 (by norm_num) 0 (2*π)
  simp only [one_mul,sub_zero,mul_zero,Real.sin_zero,Real.sin_two_pi,sub_self,add_zero] at he
  rw [meanValue,he,sub_zero]
  field_simp

theorem exercise204 :
    ((147098290:ℝ)+152098232)/2 = 149598261 ∧
    meanValue (fun x => 149598261+2499971*Real.cos x) 0 (2*π) = 149598261 :=
  ⟨by norm_num,exercise203Average _ _⟩

/-- The polar radius is b²/(a+c cos θ). This exercise asks only for the integral. -/
theorem exercise205 (G m M a b c : ℝ) :
    meanValue (fun t => G*m*M/(b^2/(a+c*Real.cos t))^2) 0 (2*π) =
      (∫ t in (0:ℝ)..(2*π), G*m*M*(a+c*Real.cos t)^2/b^4)/(2*π) := by
  rw [meanValue,sub_zero]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  change G*m*M/(b^2/(a+c*Real.cos t))^2 = G*m*M*(a+c*Real.cos t)^2/b^4
  rw [div_pow,div_div_eq_mul_div]
  ring

theorem exercise206 (A w p : ℝ) (hw : 0 < w) :
    meanValue (fun x => A*Real.cos (w*x-p)) 0 (2*π/w) = 0 ∧
    meanValue (fun x => -A*w*Real.sin (w*x-p)) 0 (2*π/w) = 0 := by
  have he : w*(2*π/w)-p = -p+2*π := by field_simp; ring
  have h := cosineChange 0 A w p hw.ne' 0 (2*π/w)
  simp only [zero_add,zero_mul,mul_zero,zero_sub,he,Real.sin_add_two_pi,sub_self,add_zero] at h
  constructor
  · rw [meanValue,h,zero_div]
  · have hd (x : ℝ) : HasDerivAt (fun t => A*Real.cos (w*t-p)) (-A*w*Real.sin (w*x-p)) x := by
      apply (dmul (hasDerivAt_const x A)
        (dsub (dmul (hasDerivAt_const x w) (hasDerivAt_id' x)) (hasDerivAt_const x p)).cos).congr_deriv
      ring
    rw [meanValue,primitive _ _ (by fun_prop) hd,he,mul_zero,zero_sub,Real.cos_add_two_pi,sub_self,zero_div]


/-! ### Related rates, tabular data and models -/

theorem exercise227Initial :
    (1.5:ℝ)+40*0-4.9*0^2 = 1.5 ∧ (40:ℝ)-9.8*0 = 40 := by norm_num

theorem exercise228Initial :
    (3:ℝ)+60*0-4.9*0^2 = 3 ∧ (60:ℝ)-9.8*0 = 60 := by norm_num

theorem exercise229 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : π*a^2 = 4*π) (h₂ : π*b^2 = 9*π) : b-a = 1 := by
  have he : a^2 = 4 := mul_left_cancel₀ Real.pi_ne_zero (h₁.trans (mul_comm _ _))
  have hf : b^2 = 9 := mul_left_cancel₀ Real.pi_ne_zero (h₂.trans (mul_comm _ _))
  have h : a = 2 := by nlinarith
  have k : b = 3 := by nlinarith
  linarith

theorem cubeUnique (x y : ℝ) (h : x^3 = y^3) : x = y := by
  have he : (x-y)*(x^2+x*y+y^2) = 0 := by nlinarith
  rcases mul_eq_zero.mp he with hz|hz
  · exact sub_eq_zero.mp hz
  · have hs : (x-y)^2 = 0 := by nlinarith [sq_nonneg (x+y),sq_nonneg (x-y)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)

theorem exercise230 (a b : ℝ) (h₁ : 4*π*a^3/3 = 36*π) (h₂ : 4*π*b^3/3 = 288*π) :
    b-a = 3 := by
  have h : a = 3 := cubeUnique _ _ (mul_left_cancel₀ Real.pi_ne_zero (by linarith))
  have k : b = 6 := cubeUnique _ _ (mul_left_cancel₀ Real.pi_ne_zero (by linarith))
  linarith

/-- Heights in meters after five and ten minutes, specified by their cubes. -/
theorem exercise231 (a b : ℝ) (h₁ : π*a^3/3 = 5) (h₂ : π*b^3/3 = 10) :
    a^3 = 15/π ∧ b^3 = 30/π ∧ ∀ z : ℝ, z^3 = 30/π → b-a = z-a := by
  have hb : b^3 = 30/π := (eq_div_iff Real.pi_ne_zero).mpr (by linarith)
  refine ⟨(eq_div_iff Real.pi_ne_zero).mpr (by linarith),hb,?_⟩
  intro z hz
  rw [cubeUnique b z (hb.trans hz.symm)]

theorem exercise232Rate (x v : ℝ) (hx : x ∈ Icc (2:ℝ) 3)
    (h : 4*(6*x-x^2)*v = 50/1000) :
    v = 1/(80*(6*x-x^2)) := by
  have hp : 0 < 6*x-x^2 := by nlinarith [hx.1,hx.2,mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
  rw [eq_div_iff (by positivity)]
  linarith

theorem exercise232Minutes :
    (∫ x in (2:ℝ)..3, 4*(6*x-x^2))/(50/1000) = 2080/3 := by
  rw [exercise232]
  norm_num

/-- Hourly gigawatts integrated for one day, in gigawatt-hours. -/
theorem exercise233 : (28+25+24+23+24+27+29+32+34+39+42+46+48+49+49+50+50+50+46+43+42+40+37+34:ℝ) = 911 := by norm_num

/-- Hundreds of watts to kWh and days to consume one ton of coal. -/
theorem exercise234 :
    (8+6+5+4+5+6+7+8+9+10+10+11+12+13+14+15+17+19+18+17+16+16+13+11:ℝ)/10 = 27 ∧
    (1842:ℝ)/27 = 614/9 ∧ (11.5:ℝ)-7.5 = 4 ∧ (11.5:ℝ)+7.5 = 19 := by norm_num

/-- Eighteen one-second samples. Energy in kJ and average power in W. -/
theorem exercise235 :
    let joules : ℝ := 600+500+575+1050+925+950+1050+950+1100+1200+1170+1125+1100+1075+1000+950+900+780
    joules/1000 = 17 ∧ joules/18 = 8500/9 := by norm_num

/-- Twenty samples of 900 seconds each, in kJ. -/
theorem exercise236 : (200+180+190+230+240+210+210+220+210+150+170+220+140+225+170+210+200+220+250+400:ℝ)*900/1000 = 3820.5 := by norm_num

/-- Use the complement for incomes above the second cutoff, avoiding the missing last cell. -/
theorem exercise237 :
    (3.5+4.1+5.9+5.7+5.9+5.4+5.5+5.1+4.8+4.1+4.3:ℝ) = 54.3 ∧
    100-(3.5+4.1+5.9+5.7+5.9+5.4+5.5+5.1+4.8+4.1+4.3+3.5+3.7+3.2+3+2.8+2.5:ℝ) = 27 := by norm_num

theorem exercise237Shape (a b c x : ℝ) :
    HasDerivAt (fun t => a*(t+c)*Real.exp (-b*(t+c)))
      (a*Real.exp (-b*(x+c))*(1-b*(x+c))) x := by
  have d := dadd (hasDerivAt_id' x) (hasDerivAt_const x c)
  apply (dmul (dmul (hasDerivAt_const x a) d)
    (dmul (hasDerivAt_const x (-b)) d).exp).congr_deriv
  ring

def satelliteCoefficient : ℝ := (6.67/10^11)*1400*(5.97219*10^24)

theorem exercise238 :
    (∫ r in (6371000:ℝ)..7221000, satelliteCoefficient/r^2) =
      satelliteCoefficient*(1/6371000-1/7221000) := by
  apply evaluateOn (fun r => -satelliteCoefficient/r) (fun r => satelliteCoefficient/r^2)
    6371000 7221000 (by norm_num)
  · rintro x ⟨hl,hr⟩
    have hp : 0 < x := by linarith
    fun_prop (disch := positivity)
  · rintro x ⟨hl,hr⟩
    have hp : 0 < x := by linarith
    apply (ddiv (hasDerivAt_const x (-satelliteCoefficient)) (hasDerivAt_id' x) hp.ne').congr_deriv
    ring
  · ring

theorem exercise238Joules :
    (∫ r in (6371000:ℝ)..7221000, satelliteCoefficient/r^2) ∈
      Ioo (10303895872:ℝ) 10303895873 := by
  rw [exercise238]
  norm_num [mem_Ioo,satelliteCoefficient]

theorem stoppingDistance (v a : ℝ) (ha : 0 < a) :
    (∫ t in (0:ℝ)..(v/a), v-a*t) = v^2/(2*a) := by
  rw [intervalIntegral.integral_sub
    ((show Continuous (fun _ : ℝ => v) from continuous_const).intervalIntegrable _ _)
    ((show Continuous (fun t : ℝ => a*t) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const,smul_eq_mul]
  field_simp
  ring

theorem exercise239 :
    (∫ t in (0:ℝ)..(30/7), 30-7*t) = 450/7 ∧
    (∫ t in (0:ℝ)..(25/7), 25-7*t) = 625/14 ∧
    (∫ t in (0:ℝ)..(30/2.5), 30-2.5*t) = 180 ∧
    (∫ t in (0:ℝ)..(25/2.5), 25-2.5*t) = 125 := by
  rw [stoppingDistance 30 7 (by norm_num),stoppingDistance 25 7 (by norm_num),
    stoppingDistance 30 2.5 (by norm_num),stoppingDistance 25 2.5 (by norm_num)]
  norm_num

theorem exercise242 :
    let mpg50 : ℝ := 33-0.1*(50-40)
    let mpg80 := mpg50-0.4*(80-50)
    mpg50 = 32 ∧ mpg80 = 20 ∧ 3.5*50/(33:ℝ) = 175/33 ∧
      3.5*50/mpg50 = 175/32 ∧ 3.5*50/mpg80 = 8.75 := by norm_num

theorem exercise243 :
    let mpg : ℝ → ℝ := fun h => 32-(h-50)/25
    mpg 150 = 28 ∧ mpg 300 = 22 ∧ mpg 450 = 16 := by norm_num

/-- Differences within the three relevant brackets of the printed 2013 schedule. -/
theorem exercise244 :
    let net : ℝ → ℝ → ℝ → ℝ := fun salary threshold rate =>
      10000-(rate*(salary+10000-threshold)-rate*(salary-threshold))
    net 40000 36250 0.25 = 7500 ∧ net 90000 87850 0.28 = 7200 ∧
    net 385000 183250 0.33 = 6700 := by norm_num

theorem exercise245 :
    (60-57:ℝ)/(1000-600) = 3/400 ∧ (57-54:ℝ)/(1500-1000) = 3/500 ∧
    (54-30:ℝ)/(2100-1500) = 1/25 ∧
    (60/57-60/60:ℝ)/(1000-600) ≠ (60/54-60/57)/(1500-1000) := by norm_num


/-! ### Reading accumulation graphs
For unit horizontal steps each secant increment is exactly the slope of
the corresponding linear piece. Endpoint jumps do not affect the integral. -/

def increments (a b c d e f g : ℝ) : List ℝ := [b-a,c-b,d-c,e-d,f-e,g-f]

theorem unitSlope (m k x : ℝ) : HasDerivAt (fun t => m*t+k) m x := by
  apply (dadd (dmul (hasDerivAt_const x m) (hasDerivAt_id' x))
    (hasDerivAt_const x k)).congr_deriv
  ring

theorem exercise160 :
    increments 0 3 2 0 3 3 2 = [3,-1,-2,3,0,-1] ∧
    ((3:ℝ)-1-2+3+0-1)/6 = 1/3 ∧
    (∀ m ∈ increments 0 3 2 0 3 3 2, -2 ≤ m ∧ m ≤ 3) ∧
    (-2:ℝ) ∈ increments 0 3 2 0 3 3 2 ∧ (3:ℝ) ∈ increments 0 3 2 0 3 3 2 := by
  have he : increments 0 3 2 0 3 3 2 = [3,-1,-2,3,0,-1] := by norm_num [increments]
  rw [he]
  refine ⟨rfl,by norm_num,?_,by simp,by simp⟩
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

theorem exercise161 :
    increments 0 (-1) 1 1 (-2) (-2) 0 = [-1,2,0,-3,0,2] ∧
    ((-1:ℝ)+2+0-3+0+2)/6 = 0 ∧
    (∀ m ∈ increments 0 (-1) 1 1 (-2) (-2) 0, -3 ≤ m ∧ m ≤ 2) ∧
    (-3:ℝ) ∈ increments 0 (-1) 1 1 (-2) (-2) 0 ∧ (2:ℝ) ∈ increments 0 (-1) 1 1 (-2) (-2) 0 := by
  have he : increments 0 (-1) 1 1 (-2) (-2) 0 = [-1,2,0,-3,0,2] := by norm_num [increments]
  rw [he]
  refine ⟨rfl,by norm_num,?_,by simp,by simp⟩
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

def accumulated (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t

theorem recoverGraph (f : ℝ → ℝ) (hf : Continuous f) : deriv (accumulated f) = f :=
  funext fun x => (law4 f hf 0 x).deriv

/-- Figure 162. Transfer the signs and concavity readings to the integrand. -/
theorem exercise162 (f : ℝ → ℝ) (hf : Continuous f) (hend : accumulated f 6 = 2)
    (hr : ∀ t ∈ Ioo (1:ℝ) 5, 0 < deriv (accumulated f) t)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1 ∪ Ioo 5 6, deriv (accumulated f) t < 0)
    (hz : deriv (accumulated f) 1 = 0 ∧ deriv (accumulated f) 5 = 0) :
    (∀ t ∈ Ioo (1:ℝ) 5, 0 < f t) ∧ (∀ t ∈ Ioo (0:ℝ) 1 ∪ Ioo 5 6, f t < 0) ∧
    f 1 = 0 ∧ f 5 = 0 ∧ meanValue f 0 6 = 1/3 := by
  rw [recoverGraph f hf] at hr hd hz
  refine ⟨hr,hd,hz.1,hz.2,?_⟩
  unfold accumulated at hend
  rw [meanValue,hend]
  norm_num

theorem exercise162Changes (f : ℝ → ℝ) (hf : Continuous f)
    (h₁ : AntitoneOn (deriv (accumulated f)) (Icc 0 1))
    (h₂ : MonotoneOn (deriv (accumulated f)) (Icc 1 2))
    (h₃ : MonotoneOn (deriv (accumulated f)) (Icc 3 4))
    (h₄ : AntitoneOn (deriv (accumulated f)) (Icc 5 6)) :
    AntitoneOn f (Icc 0 1) ∧ MonotoneOn f (Icc 1 2) ∧
    MonotoneOn f (Icc 3 4) ∧ AntitoneOn f (Icc 5 6) := by
  rw [recoverGraph f hf] at h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

/-- Figure 163. A corner is read via the two open intervals on either side. -/
theorem exercise163 (f : ℝ → ℝ) (hend : accumulated f 6 = 2)
    (hd : ∀ t ∈ Ioo (0:ℝ) 6, t ≠ 1 → t ≠ 3 → HasDerivAt (accumulated f) (f t) t)
    (hr : ∀ t ∈ Ioo (0:ℝ) 1 ∪ Ioo 3 6, 0 < deriv (accumulated f) t)
    (hn : ∀ t ∈ Ioo (1:ℝ) 3, deriv (accumulated f) t = -1) :
    (∀ t ∈ Ioo (0:ℝ) 1 ∪ Ioo 3 6, 0 < f t) ∧
    (∀ t ∈ Ioo (1:ℝ) 3, f t = -1) ∧ meanValue f 0 6 = 1/3 := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have hp := hr t ht
    have he : HasDerivAt (accumulated f) (f t) t := by
      rcases ht with ⟨hl,hu⟩|⟨hl,hu⟩ <;> apply hd <;> first | exact ⟨by linarith,by linarith⟩ | linarith
    rwa [he.deriv] at hp
  · rintro t ⟨hl,hu⟩
    rw [← (hd t ⟨by linarith,by linarith⟩ hl.ne' hu.ne).deriv]
    exact hn t ⟨hl,hu⟩
  · unfold accumulated at hend
    rw [meanValue,hend]
    norm_num


/-! ### Ten-panel trapezoid estimates
Writing the mean of the left and right sums as endpoint weights leaves only
the two endpoints with half weight. -/

def trapezoidTen (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  let h := (b-a)/10
  h*(f a/2 + f (a+1*h) + f (a+2*h) + f (a+3*h) + f (a+4*h) + f (a+5*h) + f (a+6*h) + f (a+7*h) + f (a+8*h) + f (a+9*h) + f b/2)

theorem exercise164Estimate : trapezoidTen (fun x => x^2) (0) 4 = 21.44 := by
  norm_num [trapezoidTen]

theorem exercise165Estimate : trapezoidTen (fun x => x^3+6*x^2+x-5) (-4) 2 = 49.08 := by
  norm_num [trapezoidTen]

theorem exercise169Estimate : trapezoidTen (fun x => 4/x^2) 1 4 ∈ Ioo (3.05804:ℝ) 3.05805 := by
  norm_num [trapezoidTen,mem_Ioo]

theorem rootBracket (x a b : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hl : a^2 ≤ x) (hr : x ≤ b^2) : a ≤ Real.sqrt x ∧ Real.sqrt x ≤ b := by
  have he := Real.sq_sqrt hx
  have hp := Real.sqrt_nonneg x
  constructor <;> nlinarith

set_option maxHeartbeats 800000 in
theorem exercise166Estimate : trapezoidTen (fun x => Real.sqrt (x^3)) 0 6 ∈ Ioo (35.374:ℝ) 35.377 := by
  have h0 := rootBracket ((0:ℝ)^3) 0 0.00001 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := rootBracket ((0.6:ℝ)^3) 0.46475 0.46476 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := rootBracket ((1.2:ℝ)^3) 1.31453 1.31454 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rootBracket ((1.8:ℝ)^3) 2.41495 2.41496 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rootBracket ((2.4:ℝ)^3) 3.71806 3.71807 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rootBracket ((3:ℝ)^3) 5.19615 5.19616 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rootBracket ((3.6:ℝ)^3) 6.83051 6.83052 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rootBracket ((4.2:ℝ)^3) 8.60743 8.60744 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rootBracket ((4.8:ℝ)^3) 10.51627 10.51628 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := rootBracket ((5.4:ℝ)^3) 12.54846 12.54847 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := rootBracket ((6:ℝ)^3) 14.69693 14.69694 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [trapezoidTen,mem_Ioo] at *
  constructor <;> linarith

set_option maxHeartbeats 800000 in
theorem exercise167Estimate : trapezoidTen (fun x => Real.sqrt x+x^2) 1 9 ∈ Ioo (260.834:ℝ) 260.837 := by
  have h0 := rootBracket (1) 1 1.00001 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := rootBracket (1.8) 1.34164 1.34165 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := rootBracket (2.6) 1.61245 1.61246 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rootBracket (3.4) 1.8439 1.84391 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rootBracket (4.2) 2.04939 2.0494 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rootBracket (5) 2.23606 2.23607 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rootBracket (5.8) 2.40831 2.40832 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rootBracket (6.6) 2.56904 2.56905 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rootBracket (7.4) 2.72029 2.7203 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := rootBracket (8.2) 2.86356 2.86357 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := rootBracket (9) 3 3.00001 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [trapezoidTen,mem_Ioo] at *
  constructor <;> linarith

theorem exercise168Estimate :
    trapezoidTen (fun x => Real.cos x - Real.sin x) 0 π =
      -(π/10)*(Real.sin (1*(π/10))+Real.sin (2*(π/10))+Real.sin (3*(π/10))+
        Real.sin (4*(π/10))+Real.sin (5*(π/10))+Real.sin (6*(π/10))+
        Real.sin (7*(π/10))+Real.sin (8*(π/10))+Real.sin (9*(π/10))) := by
  unfold trapezoidTen
  simp only [sub_zero,zero_add,Real.sin_zero,Real.cos_zero,Real.sin_pi,Real.cos_pi]
  have hc (i : ℝ) : Real.cos ((10-i)*(π/10)) = -Real.cos (i*(π/10)) := by
    rw [show (10-i)*(π/10) = π-i*(π/10) by ring,Real.cos_pi_sub]
  have h9 := hc 1
  have h8 := hc 2
  have h7 := hc 3
  have h6 := hc 4
  have h5 : Real.cos (5*(π/10)) = 0 := by
    rw [show 5*(π/10) = π/2 by ring,Real.cos_pi_div_two]
  norm_num at h9 h8 h7 h6 ⊢
  rw [h9,h8,h7,h6,h5]
  ring


/-! Magnitudes over one full spring cycle. The phase shift is arbitrary. -/

theorem twoHalfPeriods (f : ℝ → ℝ) (hc : Continuous f) (hp : Function.Periodic f π)
    (a : ℝ) (ha : (∫ x in a..(a+π), f x) = 2) (t : ℝ) :
    (∫ x in t..(t+2*π), f x) = 4 := by
  rw [splitIntegral f hc t (t+π) (t+2*π),show t+2*π = t+π+π by ring,
    hp.intervalIntegral_add_eq t a,hp.intervalIntegral_add_eq (t+π) a,ha]
  norm_num

theorem periodicMagnitude (f : ℝ → ℝ)
    (h : ∀ t : ℝ, (∫ x in t..(t+2*π), |f x|) = 4)
    (A w p : ℝ) (hw : 0 < w) :
    meanValue (fun x => |A*f (w*x-p)|) 0 (2*π/w) = 2*|A|/π := by
  have he : (∫ x in (0:ℝ)..(2*π/w), |f (w*x-p)|) =
      w⁻¹ • ∫ u in (w*0)..(w*(2*π/w)), |f (u-p)| :=
    intervalIntegral.integral_comp_mul_left (fun u => |f (u-p)|) hw.ne'
  have hu : (∫ u in (w*0)..(w*(2*π/w)), |f (u-p)|) =
      ∫ x in (w*0-p)..(w*(2*π/w)-p), |f x| :=
    intervalIntegral.integral_comp_sub_right (fun x => |f x|) p
  rw [hu,show w*(2*π/w)-p = w*0-p+2*π by field_simp; ring,h,smul_eq_mul] at he
  unfold meanValue
  simp only [abs_mul]
  rw [intervalIntegral.integral_const_mul,he,sub_zero]
  have hp := Real.pi_pos
  field_simp <;> ring

theorem exercise206Magnitudes (A w p : ℝ) (hw : 0 < w) :
    meanValue (fun x => |-A*w*Real.sin (w*x-p)|) 0 (2*π/w) = 2 * |A| * w/π ∧
    meanValue (fun x => |A*Real.cos (w*x-p)|) 0 (2*π/w) = 2*|A|/π := by
  constructor
  · have hs : ∀ t : ℝ, (∫ x in t..(t+2*π), |Real.sin x|) = 4 := by
      apply twoHalfPeriods (fun x => |Real.sin x|) (by fun_prop)
        (by intro x; change |Real.sin (x+π)| = |Real.sin x|; rw [Real.sin_add_pi,abs_neg]) (-(π/2))
      rw [show -(π/2)+π = π/2 by ring]
      exact exercise197
    rw [periodicMagnitude Real.sin hs (-A*w) w p hw,abs_mul,abs_neg,abs_of_pos hw]
    ring
  · refine periodicMagnitude Real.cos ?_ A w p hw
    apply twoHalfPeriods (fun x => |Real.cos x|) (by fun_prop)
      (by intro x; change |Real.cos (x+π)| = |Real.cos x|; rw [Real.cos_add_pi,abs_neg]) 0
    rw [zero_add]
    exact exercise196

/-- Literal repeated cubic term in the typeset formula, before the fit correction. -/
theorem exercise252Printed :
    meanValue (fun x => 0.12*x^3-2.13*x^3+12.13*x+3.91) 0 12 = -791.63 := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => -2.01*t^4/4+12.13*t^2/2+3.91*t)
      (0.12*x^3-2.13*x^3+12.13*x+3.91) x := by
    apply (((((hasDerivAt_pow 4 x).const_mul (-2.01)).div_const 4).add
      (((hasDerivAt_pow 2 x).const_mul 12.13).div_const 2)).add
      ((hasDerivAt_id' x).const_mul 3.91)).congr_deriv
    norm_num
    <;> ring
  rw [meanValue,primitive (fun t => -2.01*t^4/4+12.13*t^2/2+3.91*t) (fun x => 0.12*x^3-2.13*x^3+12.13*x+3.91) (by fun_prop) hd 0 12]
  norm_num

end PhysicsDegree.Integration.Fundamental
end
