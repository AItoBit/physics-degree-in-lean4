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

open Filter Topology
open scoped Real
noncomputable section
namespace PhysicsDegree.Limits.Continuity

/-! ## §2.4 Continuity, Calculus Volume 1, PDF pp. 57–71

Domain restrictions are separate from continuity of the real-valued
representative. In particular, division by zero in Lean must never
assign a missing textbook value. A pole is certified by divergence of
the absolute value. A jump records both distinct one-sided limits.
-/

open Real Set

def regular (D : Set ℝ) (f : ℝ → ℝ) (a : ℝ) : Prop :=
  a ∈ D ∧ ContinuousAt f a

def jump (f : ℝ → ℝ) (a l r : ℝ) : Prop :=
  Tendsto f (𝓝[<] a) (𝓝 l) ∧ Tendsto f (𝓝[>] a) (𝓝 r) ∧ l ≠ r

def pole (f : ℝ → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun x => |f x|) (𝓝[≠] a) atTop

theorem pointCriterion (D : Set ℝ) (f : ℝ → ℝ) (a : ℝ) :
    regular D f a ↔ a ∈ D ∧ Tendsto f (𝓝[≠] a) (𝓝 (f a)) := by
  rw [regular, continuousAt_iff_punctured_nhds]

theorem jumpFails {f : ℝ → ℝ} {a l r : ℝ} (h : jump f a l r) :
    ¬ ContinuousAt f a := by
  intro hc
  have left : l = f a := tendsto_nhds_unique h.1 (hc.tendsto.mono_left nhdsWithin_le_nhds)
  have right : r = f a := tendsto_nhds_unique h.2.1 (hc.tendsto.mono_left nhdsWithin_le_nhds)
  exact h.2.2 (left.trans right.symm)

theorem puncturedValue {f : ℝ → ℝ} {a L : ℝ} (h : Tendsto f (𝓝[≠] a) (𝓝 L)) :
    ContinuousAt f a ↔ f a = L := by
  rw [continuousAt_iff_punctured_nhds]
  constructor
  · intro hc
    exact tendsto_nhds_unique hc h
  · intro e
    rw [e]
    exact h

theorem agreeLimit {f g : ℝ → ℝ} {a : ℝ} (hg : ContinuousAt g a)
    (same : ∀ᶠ x in 𝓝[≠] a, g x = f x) :
    Tendsto f (𝓝[≠] a) (𝓝 (g a)) :=
  (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' same

theorem leftBranch {f g : ℝ → ℝ} {a : ℝ} (hg : ContinuousAt g a)
    (same : ∀ x, x < a → g x = f x) :
    Tendsto f (𝓝[<] a) (𝓝 (g a)) := by
  apply (hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx using same x hx

theorem rightBranch {f g : ℝ → ℝ} {a : ℝ} (hg : ContinuousAt g a)
    (same : ∀ x, a < x → g x = f x) :
    Tendsto f (𝓝[>] a) (𝓝 (g a)) := by
  apply (hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx using same x hx

/-- A nonzero numerator over a denominator vanishing only at the
specified point locally gives a genuine vertical asymptote. -/
theorem quotientPole {u v : ℝ → ℝ} {a : ℝ}
    (hu : ContinuousAt u a) (hv : ContinuousAt v a)
    (nz : u a ≠ 0) (zero : v a = 0)
    (away : ∀ᶠ x in 𝓝[≠] a, v x ≠ 0) :
    pole (fun x => u x/v x) a := by
  apply tendsto_atTop.2
  intro M
  have lt : M*|v a| < |u a| := by simpa [zero] using abs_pos.mpr nz
  have small : ∀ᶠ x in 𝓝 a, M*|v x| < |u x| :=
    (continuousAt_const.mul hv.abs).eventually_lt hu.abs lt
  filter_upwards [away, small.filter_mono nhdsWithin_le_nhds] with x hx hs
  rw [abs_div]
  exact ((lt_div_iff₀ (abs_pos.mpr hx)).mpr hs).le

theorem example26 : ¬ regular {x : ℝ | x-2 ≠ 0} (fun x => (x^2-4)/(x-2)) 2 :=
  fun h => h.1 (by norm_num)

def split27 (x : ℝ) := if x ≤ 3 then -x^2+4 else 4*x-8

theorem example31 : jump split27 3 (-5) 4 := by
  refine ⟨?_, ?_, by norm_num⟩
  · have h := leftBranch (f := split27) (g := fun x => -x^2+4) (a := 3)
      (by fun_prop) (fun x hx => by simp [split27, hx.le])
    norm_num at h
    exact h
  · have h := rightBranch (f := split27) (g := fun x => 4*x-8) (a := 3)
      (by fun_prop) (fun x hx => by simp [split27, not_le.mpr hx])
    norm_num at h
    exact h

theorem example27 : split27 3 = -5 ∧ ¬ ContinuousAt split27 3 :=
  ⟨by norm_num [split27], jumpFails example31⟩

theorem example28 :
    ContinuousAt (fun x : ℝ => if x ≠ 0 then sin x/x else 1) 0 := by
  have e : (fun x : ℝ => if x ≠ 0 then sin x/x else 1) = Real.sinc := by
    funext x
    by_cases h : x = 0 <;> simp [Real.sinc_apply, h]
  rw [e]
  exact Real.continuous_sinc.continuousAt

def patched21 (x : ℝ) := if x < 1 then 2*x+1 else if x = 1 then 2 else -x+4

theorem checkpoint21 :
    Tendsto patched21 (𝓝[≠] 1) (𝓝 3) ∧ ¬ ContinuousAt patched21 1 := by
  have h : Tendsto patched21 (𝓝[≠] 1) (𝓝 3) := by
    have hc : Continuous (fun x : ℝ => if x ≤ 1 then 2*x+1 else -x+4) := by
      apply continuous_if_le (f := id) (g := fun _ => (1 : ℝ))
        continuous_id continuous_const (by fun_prop) (by fun_prop)
      intro x hx
      change x = 1 at hx
      simp [hx] <;> norm_num
    have same : ∀ᶠ x in 𝓝[≠] (1 : ℝ),
        (if x ≤ 1 then 2*x+1 else -x+4) = patched21 x := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      change x ≠ 1 at hx
      rcases lt_or_gt_of_ne hx with l|r
      · simp [patched21, l, l.le]
      · simp [patched21, not_lt.mpr r.le, not_le.mpr r, hx]
    have lim := agreeLimit hc.continuousAt same
    norm_num at lim
    exact lim
  exact ⟨h, fun c => by have e := (puncturedValue h).mp c; norm_num [patched21] at e⟩

theorem law8 (p q : Polynomial ℝ) (a : ℝ) :
    ContinuousAt (fun x => p.eval x) a ∧
    (regular {x | q.eval x ≠ 0} (fun x => p.eval x/q.eval x) a ↔ q.eval a ≠ 0) :=
  ⟨p.continuousAt, fun h => h.1, fun h => ⟨h, p.continuousAt.div q.continuousAt h⟩⟩

theorem example29 (a : ℝ) :
    regular {x : ℝ | x-5 ≠ 0} (fun x => (x+1)/(x-5)) a ↔ a ≠ 5 := by
  constructor
  · exact fun h => sub_ne_zero.mp h.1
  · intro h
    exact ⟨sub_ne_zero.mpr h, ContinuousAt.div (show ContinuousAt (fun t : ℝ => t+1) a by fun_prop)
      (show ContinuousAt (fun t : ℝ => t-5) a by fun_prop) (sub_ne_zero.mpr h)⟩

theorem checkpoint22 : Continuous (fun x : ℝ => 3*x^4-4*x^2) := by fun_prop

theorem example30 :
    Tendsto (fun x : ℝ => (x^2-4)/(x-2)) (𝓝[≠] 2) (𝓝 4) := by
  have h : ContinuousAt (fun x : ℝ => x+2) 2 := by fun_prop
  suffices hh : Tendsto (fun x : ℝ => (x^2-4)/(x-2)) (𝓝[≠] 2) (𝓝 (2+2)) by
    norm_num at hh
    exact hh
  apply agreeLimit h
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x ≠ 2 at hx
  apply (eq_div_iff (sub_ne_zero.mpr hx)).mpr
  ring

theorem example32 : pole (fun x : ℝ => (x+2)/(x+1)) (-1) := by
  apply quotientPole (u := fun x => x+2) (v := fun x => x+1)
    (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x ≠ -1 at hx
  exact fun e => hx (by linarith)

theorem checkpoint23 :
    let f := fun x : ℝ => if x ≠ 1 then x^2 else 3
    Tendsto f (𝓝[≠] 1) (𝓝 1) ∧ ¬ ContinuousAt f 1 := by
  intro f
  have h : Tendsto f (𝓝[≠] 1) (𝓝 1) := by
    have c : ContinuousAt (fun x : ℝ => x^2) 1 := by fun_prop
    have e : ∀ᶠ x in 𝓝[≠] (1 : ℝ), x^2 = f x := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      change x ≠ 1 at hx
      simp [f, hx]
    simpa using agreeLimit c e
  exact ⟨h, fun c => by have e := (puncturedValue h).mp c; norm_num [f] at e⟩

theorem example33 (a : ℝ) :
    regular {x : ℝ | x^2+2*x ≠ 0} (fun x => (x-1)/(x^2+2*x)) a ↔
      a ≠ -2 ∧ a ≠ 0 := by
  have fact : a^2+2*a = (a-(-2))*a := by ring
  constructor
  · intro h
    have d : a^2+2*a ≠ 0 := h.1
    rw [fact, mul_ne_zero_iff, sub_ne_zero] at d
    exact d
  · rintro ⟨hl, hr⟩
    have d : a^2+2*a ≠ 0 := by rw [fact]; exact mul_ne_zero (sub_ne_zero.mpr hl) hr
    exact ⟨d, ContinuousAt.div (show ContinuousAt (fun t : ℝ => t-1) a by fun_prop)
      (show ContinuousAt (fun t : ℝ => t^2+2*t) a by fun_prop) d⟩

theorem example34 :
    ContinuousOn (fun x : ℝ => √(4-x^2)) (Icc (-2) 2) ∧
    ∀ x : ℝ, 0 ≤ 4-x^2 ↔ x ∈ Icc (-2 : ℝ) 2 := by
  refine ⟨by fun_prop, ?_⟩
  intro x
  rw [mem_Icc]
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg (x-2), sq_nonneg (x+2)]
  · rintro ⟨h, k⟩
    nlinarith

theorem checkpoint24 :
    ContinuousOn (fun x : ℝ => √(x+3)) (Ici (-3)) ∧
    ∀ x : ℝ, 0 ≤ x+3 ↔ x ∈ Ici (-3 : ℝ) := by
  refine ⟨by fun_prop, ?_⟩
  intro x
  rw [mem_Ici]
  constructor <;> intro h <;> linarith

theorem law9 {f g : ℝ → ℝ} {a L : ℝ} (hf : ContinuousAt f L)
    (hg : Tendsto g (𝓝[≠] a) (𝓝 L)) :
    Tendsto (fun x => f (g x)) (𝓝[≠] a) (𝓝 (f L)) := hf.tendsto.comp hg

theorem example35 :
    Tendsto (fun x => cos (x-π/2)) (𝓝[≠] (π/2)) (𝓝 1) := by
  have c : ContinuousAt (fun x => cos (x-π/2)) (π/2) := by fun_prop
  simpa using continuousAt_iff_punctured_nhds.mp c

theorem checkpoint25 :
    Tendsto (fun x => sin (x-π)) (𝓝[≠] π) (𝓝 0) := by
  have c : ContinuousAt (fun x => sin (x-π)) π := by fun_prop
  simpa using continuousAt_iff_punctured_nhds.mp c

theorem law10 (a : ℝ) :
    ContinuousAt sin a ∧ ContinuousAt cos a ∧
    (cos a ≠ 0 → ContinuousAt tan a ∧ ContinuousAt (fun x => 1/cos x) a) ∧
    (sin a ≠ 0 → ContinuousAt (fun x => cos x/sin x) a ∧
      ContinuousAt (fun x => 1/sin x) a) := by
  have s : ContinuousAt sin a := Real.continuous_sin.continuousAt
  have c : ContinuousAt cos a := Real.continuous_cos.continuousAt
  refine ⟨s, c, fun hc => ⟨?_, continuousAt_const.div c hc⟩,
    fun hs => ⟨c.div s hs, continuousAt_const.div s hs⟩⟩
  rw [show tan = (fun x => sin x/cos x) from funext (fun x => Real.tan_eq_sin_div_cos x)]
  exact s.div c hc

theorem law11 {f : ℝ → ℝ} {a b z : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (between : (f a ≤ z ∧ z ≤ f b) ∨ (f b ≤ z ∧ z ≤ f a)) :
    ∃ c ∈ Icc a b, f c = z := by
  rcases between with h|h
  · exact intermediate_value_Icc hab hf h
  · exact intermediate_value_Icc' hab hf h

theorem example36 : ∃ c ∈ Ioo (0 : ℝ) (π/2), c-cos c = 0 := by
  have hp := Real.pi_pos
  apply intermediate_value_Ioo (a := 0) (b := π/2) (f := fun x => x-cos x) (by linarith) (by fun_prop)
  constructor <;> simp <;> linarith

theorem example37 :
    ∃ f : ℝ → ℝ, Continuous f ∧ 0 < f 0 ∧ 0 < f 2 ∧ f 1 = 0 :=
  ⟨fun x => (x-1)^2, by fun_prop, by norm_num, by norm_num, by norm_num⟩

theorem example38 :
    (1/(-1 : ℝ) < 0 ∧ 0 < 1/(1 : ℝ)) ∧
    ¬ ∃ x ∈ Icc (-1 : ℝ) 1, x ≠ 0 ∧ 1/x = 0 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨x, _, hx, hz⟩
  exact div_ne_zero one_ne_zero hx hz

theorem checkpoint26 : ∃ c ∈ Ioo (0 : ℝ) 1, c^3-c^2-3*c+1 = 0 := by
  apply intermediate_value_Ioo' (a := 0) (b := 1) (f := fun x : ℝ => x^3-x^2-3*x+1)
    (by norm_num) (by fun_prop)
  constructor <;> norm_num

/-! ### Discontinuities on the natural domain -/

theorem exercise131 :
    ContinuousOn (fun x : ℝ => 1/√x) (Ioi 0) ∧
    Tendsto (fun x : ℝ => 1/√x) (𝓝[>] 0) atTop := by
  constructor
  · intro x hx
    exact (continuousAt_const.div Real.continuous_sqrt.continuousAt
      (Real.sqrt_pos.2 hx).ne').continuousWithinAt
  · have h : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with x hx using Real.sqrt_pos.2 hx
    simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp h

theorem exercise132 : Continuous (fun x : ℝ => 2/(x^2+1)) :=
  continuous_const.div (show Continuous (fun t : ℝ => t^2+1) by fun_prop)
    (fun x => (show 0 < x^2+1 by positivity).ne')

theorem exercise133 :
    ContinuousOn (fun x : ℝ => x/(x^2-x)) {x | x ≠ 0 ∧ x ≠ 1} ∧
    Tendsto (fun x : ℝ => x/(x^2-x)) (𝓝[≠] 0) (𝓝 (-1)) ∧
    pole (fun x : ℝ => x/(x^2-x)) 1 := by
  have d : ∀ x : ℝ, x ≠ 0 → x ≠ 1 → x^2-x ≠ 0 := by
    intro x h g
    rw [show x^2-x = x*(x-1) by ring]
    exact mul_ne_zero h (sub_ne_zero.mpr g)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (continuousAt_id.div (show ContinuousAt (fun t : ℝ => t^2-t) x by fun_prop) (d x hx.1 hx.2)).continuousWithinAt
  · have c : ContinuousAt (fun x : ℝ => 1/(x-1)) 0 :=
      continuousAt_const.div (show ContinuousAt (fun t : ℝ => t-1) 0 by fun_prop) (show (0-1 : ℝ) ≠ 0 by norm_num)
    have same : ∀ᶠ x in 𝓝[≠] (0 : ℝ), 1/(x-1) = x/(x^2-x) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      change x ≠ 0 at hx
      rw [show x^2-x = x*(x-1) by ring, div_mul_eq_div_div, div_self hx]
    simpa using agreeLimit c same
  · apply quotientPole (u := id) (v := fun x => x^2-x)
      (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x hx xp
    exact d x (show 0 < x from xp).ne' hx

theorem exercise134 :
    ContinuousOn (fun x : ℝ => x⁻¹+1) {x | x ≠ 0} ∧
    Tendsto (fun x : ℝ => x⁻¹+1) (𝓝[>] 0) atTop := by
  constructor
  · intro x hx
    exact ((continuousAt_id.inv₀ hx).add continuousAt_const).continuousWithinAt
  · apply tendsto_atTop.2
    intro M
    filter_upwards [(tendsto_atTop.1 tendsto_inv_nhdsGT_zero (M-1))] with x hx
    linarith

theorem exercise135 :
    ContinuousOn (fun x => 5/(exp x-2)) {x | x ≠ log 2} ∧
    pole (fun x => 5/(exp x-2)) (log 2) := by
  have d : ∀ x, x ≠ log 2 → exp x-2 ≠ 0 := by
    intro x hx h
    have eq := sub_eq_zero.mp h
    exact hx (by rw [← eq, log_exp])
  constructor
  · intro x hx
    exact (continuousAt_const.div (show ContinuousAt (fun t : ℝ => exp t-2) x by fun_prop) (d x hx)).continuousWithinAt
  · apply quotientPole (u := fun _ => 5) (v := fun x => exp x-2)
      (by fun_prop) (by fun_prop) (by norm_num) (by rw [exp_log (by norm_num), sub_self])
    filter_upwards [self_mem_nhdsWithin] with x hx using d x hx

theorem exercise136 :
    ContinuousOn (fun x : ℝ => |x-2|/(x-2)) {x | x ≠ 2} ∧
    jump (fun x : ℝ => |x-2|/(x-2)) 2 (-1) 1 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    exact ContinuousAt.div (show ContinuousAt (fun t : ℝ => |t-2|) x by fun_prop)
      (show ContinuousAt (fun t : ℝ => t-2) x by fun_prop) (sub_ne_zero.mpr hx)
  · apply leftBranch (g := fun _ => -1) continuousAt_const
    intro x hx
    rw [abs_of_neg (sub_neg.mpr hx), neg_div, div_self (sub_ne_zero.mpr hx.ne)]
  · apply rightBranch (g := fun _ => 1) continuousAt_const
    intro x hx
    rw [abs_of_pos (sub_pos.mpr hx), div_self (sub_ne_zero.mpr hx.ne')]

/-- Around a zero at π the sine has no second zero within a half turn. -/
theorem isolatedSine {a k : ℝ} (hk : k ≠ 0) :
    ∀ᶠ x in 𝓝[≠] a, sin (k*(x-a)) ≠ 0 := by
  have sm : ∀ᶠ x in 𝓝 a, k*(x-a) ∈ Ioo (-π) π := by
    have hc : ContinuousAt (fun x => k*(x-a)) a := by fun_prop
    exact hc.preimage_mem_nhds (Ioo_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
  filter_upwards [self_mem_nhdsWithin, sm.filter_mono nhdsWithin_le_nhds] with x hx h
  change sin (k*(x-a)) = 0 → False
  rw [sin_eq_zero_iff_of_lt_of_lt h.1 h.2]
  exact mul_ne_zero hk (sub_ne_zero.mpr hx)

theorem exercise137 (a : ℝ) :
    (cos (2*a) ≠ 0 → ContinuousAt (fun x => tan (2*x)) a) ∧
    (cos (2*a) = 0 → pole (fun x => tan (2*x)) a) := by
  simp only [tan_eq_sin_div_cos]
  constructor
  · intro hc
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hc
  · intro hc
    have hs : sin (2*a) ≠ 0 := by
      intro h
      have u := sin_sq_add_cos_sq (2*a)
      rw [h, hc] at u
      norm_num at u
    apply quotientPole (u := fun x => sin (2*x)) (v := fun x => cos (2*x))
      (by fun_prop) (by fun_prop) hs hc
    filter_upwards [isolatedSine (a := a) (k := 2) (by norm_num)] with x hx
    intro h
    apply hx
    rw [mul_sub, sin_sub, hc, h]
    ring

theorem exercise138 :
    ContinuousOn (fun x : ℝ => (x+3)/(x^2+5*x+6)) {x | x ≠ -3 ∧ x ≠ -2} ∧
    Tendsto (fun x : ℝ => (x+3)/(x^2+5*x+6)) (𝓝[≠] (-3)) (𝓝 (-1)) ∧
    pole (fun x : ℝ => (x+3)/(x^2+5*x+6)) (-2) := by
  have fac : ∀ x : ℝ, x^2+5*x+6 = (x+3)*(x+2) := by intro x; ring
  have nz : ∀ x : ℝ, x ≠ -3 → x ≠ -2 → x^2+5*x+6 ≠ 0 := by
    intro x h g
    rw [fac]
    exact mul_ne_zero (by intro e; apply h; linarith) (by intro e; apply g; linarith)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    exact ContinuousAt.div (show ContinuousAt (fun t : ℝ => t+3) x by fun_prop)
      (show ContinuousAt (fun t : ℝ => t^2+5*t+6) x by fun_prop) (nz x hx.1 hx.2)
  · have c : ContinuousAt (fun x : ℝ => 1/(x+2)) (-3) :=
      continuousAt_const.div (show ContinuousAt (fun t : ℝ => t+2) (-3) by fun_prop) (show ((-3)+2 : ℝ) ≠ 0 by norm_num)
    have same : ∀ᶠ x in 𝓝[≠] (-3 : ℝ), 1/(x+2) = (x+3)/(x^2+5*x+6) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      change x ≠ -3 at hx
      have n : x+3 ≠ 0 := by intro h; apply hx; linarith
      rw [fac, div_mul_eq_div_div, div_self n]
    have lim := agreeLimit c same
    norm_num at lim
    exact lim
  · apply quotientPole (u := fun x => x+3) (v := fun x => x^2+5*x+6)
      (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (-3 : ℝ) < -2 by norm_num))]
      with x hx hp
    exact nz x (show -3 < x from hp).ne' hx

theorem exercise139 :
    Tendsto (fun x : ℝ => (2*x^2-5*x+3)/(x-1)) (𝓝[≠] 1) (𝓝 (-1)) := by
  have same : ∀ᶠ x in 𝓝[≠] (1 : ℝ), 2*x-3 = (2*x^2-5*x+3)/(x-1) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    apply (eq_div_iff (sub_ne_zero.mpr hx)).mpr
    ring
  have lim := agreeLimit (g := fun x => 2*x-3) (by fun_prop) same
  norm_num at lim
  exact lim

theorem exercise140 : pole (fun x => (sin x-cos x)/tan x) π := by
  have c : cos π ≠ 0 := by simp
  apply quotientPole (u := fun x => sin x-cos x) (v := tan)
    (by fun_prop) ((law10 π).2.2.1 c).1 (by simp) Real.tan_pi
  have near : ∀ᶠ x in 𝓝 π, cos x ≠ 0 :=
    by
      filter_upwards [Real.continuous_cos.continuousAt.preimage_mem_nhds
        (isClosed_singleton.isOpen_compl.mem_nhds (show cos π ∈ ({0} : Set ℝ)ᶜ from c))] with x hx using hx
  filter_upwards [isolatedSine (a := π) (k := 1) one_ne_zero,
    near.filter_mono nhdsWithin_le_nhds] with x hx h
  rw [one_mul, sin_sub_pi, neg_ne_zero] at hx
  rw [tan_eq_sin_div_cos]
  exact div_ne_zero hx h

theorem exercise141 :
    ContinuousAt (fun u : ℝ => if u ≠ 1/2 then (6*u^2+u-2)/(2*u-1) else 7/2) (1/2) := by
  have same : (fun u : ℝ => if u ≠ 1/2 then (6*u^2+u-2)/(2*u-1) else 7/2) =
      fun u => 3*u+2 := by
    funext u
    split
    · rename_i h
      apply (div_eq_iff (show 2*u-1 ≠ 0 by intro e; apply h; linarith)).mpr
      ring
    · rename_i h
      have e := not_not.mp h
      rw [e]
      norm_num
  rw [same]
  fun_prop

theorem exercise142 :
    Tendsto (fun y => sin (π*y)/tan (π*y)) (𝓝[≠] 1) (𝓝 (-1)) := by
  have same : ∀ᶠ y in 𝓝[≠] (1 : ℝ), cos (π*y) = sin (π*y)/tan (π*y) := by
    filter_upwards [isolatedSine (a := 1) Real.pi_ne_zero] with y hy
    rw [mul_sub, mul_one, sin_sub_pi, neg_ne_zero] at hy
    rw [tan_eq_sin_div_cos, div_div_eq_mul_div]
    exact (eq_div_iff hy).mpr (by ring)
  simpa using agreeLimit (g := fun y => cos (π*y)) (by fun_prop) same

/-! ### Gluing two branches. The necessary direction uses the
one-sided limit from the branch which does not supply the value. -/

theorem joinAt {f g : ℝ → ℝ} {a : ℝ} (hf : ContinuousAt f a)
    (hg : ContinuousAt g a) (eq : f a = g a) :
    ContinuousAt (fun x => if x ≤ a then f x else g x) a := by
  rw [continuousAt_iff_punctured_nhds]
  simp only [le_refl, if_true]
  have hl := continuousAt_iff_punctured_nhds.mp hf
  have hr := continuousAt_iff_punctured_nhds.mp hg
  rw [← eq] at hr
  intro s hs
  have left : ∀ᶠ x in 𝓝[≠] a, f x ∈ s := hl hs
  have right : ∀ᶠ x in 𝓝[≠] a, g x ∈ s := hr hs
  change ∀ᶠ x in 𝓝[≠] a, (if x ≤ a then f x else g x) ∈ s
  filter_upwards [left, right] with x hx hy
  change (if x ≤ a then f x else g x) ∈ s
  split
  · exact hx
  · exact hy

theorem joinLeft {f g : ℝ → ℝ} (a : ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => if x < a then f x else g x) ↔ f a = g a := by
  constructor
  · intro hc
    have left := leftBranch (a := a) (f := fun x => if x < a then f x else g x)
      hf.continuousAt (fun x hx => by simp [hx])
    have e := tendsto_nhds_unique left
      ((hc.continuousAt (x := a)).tendsto.mono_left nhdsWithin_le_nhds)
    simpa using e
  · intro h
    have c := continuous_if_le (f := fun _ => a) (g := id)
      (f' := g) (g' := f) continuous_const continuous_id hg.continuousOn hf.continuousOn
      (by intro x hx; change a = x at hx; rw [← hx, h])
    have same : (fun x => if x < a then f x else g x) =
        (fun x => if a ≤ id x then g x else f x) := by
      funext x
      by_cases h : x < a
      · simp [h, not_le.mpr h]
      · simp [h, not_lt.mp h]
    rw [same]
    exact c

theorem exercise143 :
    Continuous (fun x : ℝ => if x < 0 then x^2-exp x else x-1) :=
  (joinLeft (f := fun x => x^2-exp x) (g := fun x => x-1)
    0 (by fun_prop) (by fun_prop)).mpr (by norm_num)

theorem exercise144 :
    ContinuousAt (fun x => if x ≤ π then x*sin x else x*tan x) π :=
  joinAt (f := fun x => x*sin x) (g := fun x => x*tan x)
    (by fun_prop) (continuousAt_id.mul ((law10 π).2.2.1 (by simp)).1) (by simp [tan_pi])

/-- The stitched formulas extend continuously to the line precisely
when their values match at the join. Restricting such an extension to
the textbook intervals preserves continuity. -/
theorem exercise145 (k : ℝ) :
    Continuous (fun x => if x < k then 3*x+2 else 2*x-3) ↔ k = -5 := by
  rw [joinLeft (f := fun x => 3*x+2) (g := fun x => 2*x-3) k (by fun_prop) (by fun_prop)]
  constructor <;> intro h <;> linarith

theorem exercise146 (k : ℝ) :
    Continuous (fun x => if x < π/2 then sin x else cos (x+k)) ↔
    ∃ n : ℤ, k = n*(2*π)-π/2 := by
  rw [joinLeft (f := sin) (g := fun x => cos (x+k)) (π/2) (by fun_prop) (by fun_prop),
    sin_pi_div_two, eq_comm, Real.cos_eq_one_iff]
  constructor <;> rintro ⟨n, hn⟩ <;> exact ⟨n, by linarith⟩

theorem exercise147 (k : ℝ) :
    Continuous (fun x : ℝ => if x ≠ -2 then (x^2+3*x+2)/(x+2) else k) ↔ k = -1 := by
  let f := fun x : ℝ => if x ≠ -2 then (x^2+3*x+2)/(x+2) else k
  have good : ∀ x : ℝ, x ≠ -2 → f x = x+1 := by
    intro x hx
    simp only [f, if_pos hx]
    apply (div_eq_iff (show x+2 ≠ 0 by intro h; apply hx; linarith)).mpr
    ring
  change Continuous f ↔ _
  constructor
  · intro h
    have lim := agreeLimit (a := -2) (f := f) (g := fun x => x+1) (by fun_prop)
      (by filter_upwards [self_mem_nhdsWithin] with x hx using (good x hx).symm)
    have eq := (puncturedValue lim).mp h.continuousAt
    norm_num [f] at eq
    exact eq
  · intro h
    have eq : f = fun x => x+1 := by
      funext x
      by_cases hx : x = -2
      · norm_num [f, hx, h]
      · exact good x hx
    rw [eq]
    fun_prop

theorem exercise148 (k : ℝ) :
    Continuous (fun x => if x < 4 then exp (k*x) else x+3) ↔ k = log 7/4 := by
  rw [joinLeft (f := fun x => exp (k*x)) (g := fun x => x+3) 4 (by fun_prop) (by fun_prop),
    show (4 : ℝ)+3 = 7 by norm_num]
  constructor
  · intro h
    have eq := congrArg Real.log h
    rw [log_exp] at eq
    linarith
  · intro h
    rw [show k*4 = log 7 by linarith, exp_log (by norm_num)]

theorem exercise149 (k : ℝ) (hk : 0 ≤ k) :
    ContinuousOn (fun x => if x ≤ 3 then √(k*x) else x+1) (Icc 0 10) ↔ k = 16/3 := by
  constructor
  · intro h
    have hc := (h 3 (by constructor <;> norm_num)).continuousAt
      (Icc_mem_nhds (by norm_num) (by norm_num))
    have r := rightBranch (a := 3) (f := fun x => if x ≤ 3 then √(k*x) else x+1)
      (g := fun x => x+1) (by fun_prop) (fun x hx => by simp [not_le.mpr hx])
    have e := tendsto_nhds_unique r (hc.tendsto.mono_left nhdsWithin_le_nhds)
    simp only [le_refl, if_true] at e
    have sq := Real.sq_sqrt (show 0 ≤ k*3 by positivity)
    rw [← e] at sq
    linarith
  · intro h
    apply Continuous.continuousOn
    apply continuous_if_le (f := id) (g := fun _ => (3 : ℝ)) continuous_id continuous_const
      (by fun_prop) (by fun_prop)
    intro x hx
    change x = 3 at hx
    rw [hx, h, show (16/3 : ℝ)*3 = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

def step150 (x : ℝ) := if x ≤ 2 then 3*x^2-4 else 5+4*x

theorem exercise150 :
    step150 0 < 10 ∧ 10 < step150 4 ∧
    (∀ x ∈ Icc (0 : ℝ) 4, step150 x ≠ 10) ∧ ¬ ContinuousOn step150 (Icc 0 4) := by
  have miss : ∀ x ∈ Icc (0 : ℝ) 4, step150 x ≠ 10 := by
    intro x hx
    unfold step150
    split
    · rename_i h
      intro e
      linarith [pow_le_pow_left₀ hx.1 h 2]
    · rename_i h
      intro e
      linarith
  have l : step150 0 < 10 := by norm_num [step150]
  have r : 10 < step150 4 := by norm_num [step150]
  refine ⟨l,r,miss,?_⟩
  intro hc
  obtain ⟨x, hx, eq⟩ := law11 (by norm_num) hc (Or.inl ⟨l.le, r.le⟩)
  exact miss x hx eq

theorem exercise151 (s : ℝ → ℝ) (hc : Continuous s) (h₂ : s 2 = 5) (h₅ : s 5 = 2) :
    ∃ c ∈ Ioo (2 : ℝ) 5, s c-c = 0 := by
  apply intermediate_value_Ioo' (a := 2) (b := 5) (f := fun x => s x-x) (by norm_num) (by fun_prop)
  constructor <;> norm_num [h₂, h₅]

/-- Bracket a solution to a hundredth using the cubic sine bound
at the complementary angle for the lower endpoint. -/
theorem exercise152 : ∃ t ∈ Ioo (0.86 : ℝ) 0.87, cos t = t^3 := by
  have h₁ : 0.86^3 < cos 0.86 := by
    rw [← sin_pi_div_two_sub]
    have low : 0.7107 < π/2-0.86 := by linarith [Real.pi_gt_d6]
    have high : π/2-0.86 < 0.711 := by linarith [Real.pi_lt_d6]
    have pos : 0 < π/2-0.86 := by linarith
    linarith [Real.sin_gt_sub_cube pos, pow_le_pow_left₀ pos.le high.le 3]
  have h₂ : cos 0.87 < 0.87^3 := by
    have h := Real.sin_gt_sub_cube (show (0 : ℝ) < 0.435 by norm_num)
    have sq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.435-0.435^3/6) h.le 2
    rw [show (0.87 : ℝ) = 2*0.435 by norm_num, cos_two_mul]
    linarith [sin_sq_add_cos_sq 0.435]
  obtain ⟨t, ht, eq⟩ := intermediate_value_Ioo (a := (0.86 : ℝ)) (b := 0.87)
    (f := fun x => x^3-cos x) (by norm_num) (by fun_prop)
    (show (0 : ℝ) ∈ Ioo (0.86^3-cos 0.86) (0.87^3-cos 0.87) from
      ⟨by linarith, by linarith⟩)
  exact ⟨t, ht, (sub_eq_zero.mp eq).symm⟩

theorem exercise153 :
    (∃ x ∈ Ioo (1.25 : ℝ) 1.375, (2 : ℝ)^x = x^3) ∧
    (∀ x ∈ Icc (1.375 : ℝ) 1.5, (2 : ℝ)^x < x^3) := by
  have lower : (1.25 : ℝ)^3 < (2 : ℝ)^(1.25 : ℝ) := by
    have e := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 : ℝ) ≤ 1.25)
    rw [Real.rpow_one] at e
    linarith
  have middle : (2 : ℝ)^(1.375 : ℝ) < 1.375^3 := by
    by_contra! h
    have eq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.375^3) h 8
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)] at eq
    norm_num [Real.rpow_ofNat] at eq
  have upper : (2 : ℝ)^(1.5 : ℝ) < 3 := by
    by_contra! h
    have eq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h 2
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)] at eq
    norm_num [Real.rpow_ofNat] at eq
  constructor
  · obtain ⟨x, hx, eq⟩ := intermediate_value_Ioo' (a := (1.25 : ℝ)) (b := 1.375)
      (f := fun x => (2 : ℝ)^x-x^3) (by norm_num)
      ((Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).sub
        (show Continuous (fun x : ℝ => x^3) by fun_prop)).continuousOn
      (show (0 : ℝ) ∈ Ioo ((2 : ℝ)^(1.375 : ℝ)-1.375^3)
        ((2 : ℝ)^(1.25 : ℝ)-1.25^3) from ⟨by linarith, by linarith⟩)
    exact ⟨x, hx, sub_eq_zero.mp eq⟩
  · intro x hx
    have lo := hx.1
    have hi := hx.2
    have maxVal : (2 : ℝ)^x ≤ 3 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hi).trans upper.le
    have a : (1.375-x)+1 ≤ (2 : ℝ)^(1.375-x) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have bound := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith [Real.add_one_le_exp (log 2*(1.375-x)),
        mul_le_mul_of_nonpos_right bound (show 1.375-x ≤ 0 by linarith)]
    have b := mul_le_mul_of_nonneg_right maxVal (sub_nonneg.mpr lo)
    have e := mul_le_mul_of_nonneg_left a (show 0 ≤ (2 : ℝ)^x by positivity)
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show x+(1.375-x) = 1.375 by ring] at e
    have factor : 0 ≤ x^2+1.375*x+1.375^2-3 := by nlinarith
    linarith [mul_nonneg (sub_nonneg.mpr lo) factor]

/-! ### Graph readings and explicit constructions -/

/-- The graph on p. 70 has no symbolic formula. Encode the plotted
one-sided data at −1, 0 and 1. Its lower open point at −1 is below 1. -/
theorem exercise154 (f : ℝ → ℝ) (r : ℝ) (low : r < 1)
    (left : Tendsto f (𝓝[<] (-1)) (𝓝 3)) (right : Tendsto f (𝓝[>] (-1)) (𝓝 r))
    (vertical : Tendsto f (𝓝[<] 0) atTop)
    (hole : Tendsto f (𝓝[≠] 1) (𝓝 1)) (dot : f 1 = 2) :
    ¬ ContinuousAt f (-1) ∧ ¬ ContinuousAt f 0 ∧ ¬ ContinuousAt f 1 := by
  refine ⟨jumpFails (l := 3) (r := r) ⟨left, right, by linarith⟩, ?_, ?_⟩
  · intro hc
    have near : ∀ᶠ x in 𝓝[<] (0 : ℝ), f x < f 0+1 :=
      (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (by linarith))
    obtain ⟨x, hx, bad⟩ := (near.and (tendsto_atTop.1 vertical (f 0+1))).exists
    exact hx.not_ge bad
  · intro hc
    linarith [(puncturedValue hole).mp hc]

theorem exercise155 (k : ℝ) :
    ¬ ContinuousAt (fun x : ℝ => if x < 1 then x^3 else if x = 1 then k else 3*x) 1 := by
  apply jumpFails (l := (1 : ℝ)^3) (r := 3*1)
  refine ⟨?_, ?_, by norm_num⟩
  · apply leftBranch (g := fun x => x^3) (by fun_prop)
    intro x h
    simp [h]
  · apply rightBranch (g := fun x => 3*x) (by fun_prop)
    intro x h
    simp [not_lt.mpr h.le, h.ne']

theorem exercise156 :
    Continuous (fun x : ℝ => if x^2 = 1 then 2 else (x^4-1)/(x^2-1)) ∧
    ∀ x : ℝ, x ≠ -1 → x ≠ 1 → (x^4-1)/(x^2-1) = x^2+1 := by
  have eq : ∀ x : ℝ, x^2 ≠ 1 → (x^4-1)/(x^2-1) = x^2+1 := by
    intro x h
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    ring
  constructor
  · have e : (fun x : ℝ => if x^2 = 1 then 2 else (x^4-1)/(x^2-1)) =
        fun x => x^2+1 := by
      funext x
      split
      · rename_i h
        linarith
      · exact eq x (by assumption)
    rw [e]
    fun_prop
  · intro x l r
    apply eq
    intro h
    have z : (x+1)*(x-1) = 0 := by linarith
    rcases mul_eq_zero.mp z with e|e
    · exact l (by linarith)
    · exact r (by linarith)

def graph157 (x : ℝ) : ℝ :=
  if x < -6 then x else if x = -6 then 3 else
  if x < -5 then 1/(x+6) else if x = -3 then 3 else if x ≤ 3 then 2 else x

theorem exercise157 :
    graph157 (-6) = 3 ∧ Tendsto graph157 (𝓝[>] (-6)) atTop ∧
    graph157 (-3) = 3 ∧ Tendsto graph157 (𝓝[≠] (-3)) (𝓝 2) ∧
    graph157 3 = 2 ∧ jump graph157 3 2 3 ∧
    Tendsto graph157 atBot atBot ∧ Tendsto graph157 atTop atTop := by
  refine ⟨by norm_num [graph157], ?_, by norm_num [graph157], ?_,
    by norm_num [graph157], ⟨?_, ?_, by norm_num⟩, ?_, ?_⟩
  · have h : Tendsto (fun x : ℝ => x+6) (𝓝[>] (-6)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have c : ContinuousAt (fun x : ℝ => x+6) (-6) := by fun_prop
        have lim := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (-6 : ℝ)))
        norm_num at lim
        exact lim
      · filter_upwards [self_mem_nhdsWithin] with x hx
        change -6 < x at hx
        change 0 < x+6
        linarith
    apply (tendsto_inv_nhdsGT_zero.comp h).congr'
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-6 : ℝ) < -5)] with x hx
    simp [Function.comp_def, graph157, not_lt.mpr hx.1.le, hx.1.ne', hx.2]
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (by norm_num : (-5 : ℝ) < -3) (by norm_num : (-3 : ℝ) < 3))]
      with x hx bounds
    change x ≠ -3 at hx
    have lo := bounds.1
    simp [graph157, hx, bounds.2.le, not_lt.mpr lo.le,
      show ¬ x < -6 by linarith, show x ≠ -6 by linarith]
  · apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-3 : ℝ) < 3)] with x hx
    have l := hx.1
    simp [graph157, hx.2.le, l.ne', show ¬ x < -6 by linarith,
      show x ≠ -6 by linarith, show ¬ x < -5 by linarith]
  · apply rightBranch (g := id) continuousAt_id
    intro x h
    simp [graph157, not_le.mpr h, show ¬ x < -6 by linarith,
      show x ≠ -6 by linarith, show x ≠ -3 by linarith, show ¬ x < -5 by linarith]
  · apply tendsto_id.congr'
    filter_upwards [eventually_lt_atBot (-6 : ℝ)] with x hx
    simp [graph157, hx]
  · apply tendsto_id.congr'
    filter_upwards [eventually_gt_atTop (3 : ℝ)] with x h
    simp [graph157, not_le.mpr h, show ¬ x < -6 by linarith,
      show x ≠ -6 by linarith, show x ≠ -3 by linarith, show ¬ x < -5 by linarith]

/-- Restrict this representative to [0,5]. The left piece is constant
apart from a raised point at 1, the middle branch has a pole at 3. -/
def graph158 (x : ℝ) : ℝ :=
  if x = 1 then 1 else if x ≤ 2 then 0 else if x < 3 then 1/(x-3) else 2

theorem exercise158 :
    graph158 1 = 1 ∧ Tendsto graph158 (𝓝[≠] 1) (𝓝 0) ∧
    graph158 2 = 0 ∧ jump graph158 2 0 (-1) ∧
    graph158 3 = 2 ∧ Tendsto graph158 (𝓝[<] 3) atBot ∧
    Tendsto graph158 (𝓝[>] 3) (𝓝 2) := by
  refine ⟨by norm_num [graph158], ?_, by norm_num [graph158],
    ⟨?_, ?_, by norm_num⟩, by norm_num [graph158], ?_, ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with x hx l
    change x ≠ 1 at hx
    simp [graph158, hx, (show x < 2 from l).le]
  · apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2)] with x h
    simp [graph158, h.1.ne', h.2.le]
  · have c : ContinuousAt (fun x : ℝ => 1/(x-3)) 2 :=
      continuousAt_const.div (show ContinuousAt (fun t : ℝ => t-3) 2 by fun_prop) (show (2-3 : ℝ) ≠ 0 by norm_num)
    have lim := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (2 : ℝ)))
    norm_num at lim
    apply lim.congr'
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (2 : ℝ) < 3)] with x hx
    have h := hx.1
    simp [graph158, hx.2, not_le.mpr h, show x ≠ 1 by linarith]
  · have h : Tendsto (fun x : ℝ => x-3) (𝓝[<] 3) (𝓝[<] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have c : ContinuousAt (fun x : ℝ => x-3) 3 := by fun_prop
        simpa using c.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (3 : ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with x hx
        change x-3 < 0
        exact sub_neg.mpr (show x < 3 from hx)
    apply (tendsto_inv_nhdsLT_zero.comp h).congr'
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (2 : ℝ) < 3)] with x hx
    have l := hx.1
    simp [graph158, hx.2, not_le.mpr l, show x ≠ 1 by linarith, Function.comp_def]
  · apply rightBranch (g := fun _ => 2) continuousAt_const
    intro x hx
    simp [graph158, not_lt.mpr hx.le, show ¬ x ≤ 2 by linarith, show x ≠ 1 by linarith]

theorem exercise159 :
    ∃ f : ℝ → ℝ, ¬ ContinuousAt f 1 ∧
      Tendsto f (𝓝[≠] (-1)) (𝓝 (-1)) ∧ Tendsto f (𝓝[≠] 2) (𝓝 4) := by
  let f : ℝ → ℝ := fun x : ℝ => if x ≤ 1 then -1 else 4
  have j : jump f 1 (-1) 4 := by
    refine ⟨leftBranch (g := fun _ => -1) continuousAt_const ?_,
      rightBranch (g := fun _ => 4) continuousAt_const ?_, by norm_num⟩
    · intro x h
      simp [f, h.le]
    · intro x h
      simp [f, not_le.mpr h]
  refine ⟨f, jumpFails j, tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1))] with x hx
    simp [f, (show x < 1 from hx).le]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2))] with x hx
    simp [f, not_le.mpr (show 1 < x from hx)]

theorem exercise160 :
    ∃ f : ℝ → ℝ, (∀ a, ContinuousAt f a ↔ a ≠ 2) ∧ Tendsto f (𝓝[≠] 0) (𝓝 (1/2)) := by
  let f : ℝ → ℝ := fun x : ℝ => if x = 2 then 1 else 1/2
  have criterion : ∀ a, ContinuousAt f a ↔ a ≠ 2 := by
    intro a
    by_cases h : a = 2
    · subst a
      have lim : Tendsto f (𝓝[≠] 2) (𝓝 (1/2)) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with x hx
        change x ≠ 2 at hx
        simp [f, hx]
      rw [puncturedValue lim]
      norm_num [f]
    · refine ⟨fun _ => h, fun _ => ?_⟩
      have ev : ∀ᶠ x in 𝓝 a, x ≠ 2 := by
        filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (show a ∈ ({2} : Set ℝ)ᶜ from h)] with x hx using hx
      change Tendsto f (𝓝 a) (𝓝 (f a))
      apply tendsto_const_nhds.congr'
      filter_upwards [ev] with x hx
      simp [f, h, hx]
  refine ⟨f, criterion, ?_⟩
  have lim := continuousAt_iff_punctured_nhds.mp ((criterion 0).mpr (by norm_num))
  norm_num [f] at lim ⊢
  exact lim

theorem exercise161 : pole (fun x => 2/(exp x-exp (-x))) 0 := by
  apply quotientPole (u := fun _ => 2) (v := fun x => exp x-exp (-x))
    (by fun_prop) (by fun_prop) (by norm_num) (by simp)
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x ≠ 0 at hx
  intro h
  have eq := Real.exp_injective (sub_eq_zero.mp h)
  exact hx (by linarith)

theorem exercise162 :
    ∃ f : ℝ → ℝ, Tendsto f (𝓝[<] 1) (𝓝 1) ∧
      Tendsto f (𝓝[>] 1) (𝓝 1) ∧ ¬ ContinuousAt f 1 := by
  let f := fun x : ℝ => if x ≠ 1 then x^2 else 3
  have lim : Tendsto f (𝓝[≠] 1) (𝓝 1) := checkpoint23.1
  refine ⟨f, lim.mono_left (nhdsWithin_mono _ ?_),
    lim.mono_left (nhdsWithin_mono _ ?_), checkpoint23.2⟩
  · intro x hx
    exact (show x < 1 from hx).ne
  · intro x hx
    exact (show 1 < x from hx).ne'

theorem exercise163 : ∃ f : ℝ → ℝ, f 3 = -5 ∧ ¬ ContinuousAt f 3 :=
  ⟨split27, example27⟩

theorem exercise164 : ∃ x ∈ Ioo (-1 : ℝ) 1, cos x-sin x-x = 2 := by
  have l := Real.sin_gt_sub_cube (show (0 : ℝ) < 1 by norm_num)
  have c : (1 : ℝ)/2 ≤ cos 1 := by
    have e := Real.sin_sq_le_sq (x := (1 : ℝ)/2)
    have h := Real.cos_two_mul (1/2)
    rw [show (2 : ℝ)*(1/2) = 1 by norm_num] at h
    linarith [sin_sq_add_cos_sq (1/2)]
  apply intermediate_value_Ioo' (a := -1) (b := 1) (f := fun x => cos x-sin x-x) (by norm_num) (by fun_prop)
  constructor
  · change cos 1-sin 1-1 < 2
    linarith [Real.cos_le_one 1]
  · change 2 < cos (-1)-sin (-1)-(-1)
    rw [cos_neg, sin_neg]
    linarith

theorem exercise165 :
    ∃ f : ℝ → ℝ, Continuous f ∧ f (-2) < 0 ∧ 0 < f 2 ∧
      f (-1) = 0 ∧ f 0 = 0 ∧ f 1 = 0 :=
  ⟨fun x => x^3-x, by fun_prop, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

theorem exercise166 :
    ¬ ∀ x ∈ Icc (0 : ℝ) 3, regular {y : ℝ | y^2-1 ≠ 0}
      (fun y => (y^2-4*y+3)/(y^2-1)) x := by
  intro h
  exact (h 1 (by constructor <;> norm_num)).1 (by norm_num)

theorem exercise167 :
    ∃ f : ℝ → ℝ, Continuous f ∧ 0 < f 0 ∧ 0 < f 2 ∧ f 1 = 0 := example37

/-! ### Cutoffs for inverse-square laws -/

def cutoff (C R B x : ℝ) := if x < R then C/x^2 else B

theorem cutoffCriterion (C R B : ℝ) (hr : 0 < R) :
    ContinuousAt (cutoff C R B) R ↔ C/R^2 = B := by
  have c : ContinuousAt (fun x : ℝ => C/x^2) R :=
    continuousAt_const.div (show ContinuousAt (fun t : ℝ => t^2) R by fun_prop) (pow_ne_zero 2 hr.ne')
  constructor
  · intro hc
    have h := leftBranch (a := R) (f := cutoff C R B) c
      (fun x hx => by simp [cutoff, hx])
    have e := tendsto_nhds_unique h (hc.tendsto.mono_left nhdsWithin_le_nhds)
    simpa [cutoff] using e
  · intro eq
    have same : cutoff C R B = (fun x => if x ≤ R then C/x^2 else B) := by
      funext x
      rcases lt_trichotomy x R with h|h|h
      · simp [cutoff, h, h.le]
      · simp [cutoff, h, eq]
      · simp [cutoff, not_lt.mpr h.le, not_le.mpr h]
    rw [same]
    exact joinAt c continuousAt_const eq

def protonFactor : ℝ := 8.988*10^9*(1.6022/10^19)^2

/-- At one metre the omitted force is small in absolute units, but the
relative error is 100 percent. No finite positive cutoff matches zero. -/
theorem exercise168 (R : ℝ) (hr : 0 < R) :
    ¬ ContinuousAt (cutoff protonFactor R 0) R ∧
    (R < 1 → cutoff protonFactor R 0 1 = 0 ∧
      0 < protonFactor/1^2 ∧ protonFactor/1^2 < 3/10^28) := by
  rw [cutoffCriterion _ _ _ hr]
  constructor
  · exact (div_pos (by unfold protonFactor; positivity) (sq_pos_of_pos hr)).ne'
  · intro h
    norm_num [cutoff, not_lt.mpr h.le, protonFactor]

theorem exercise169 :
    ∃ R : ℝ, 0 < R ∧ R = √(protonFactor*10^20) ∧
      ContinuousAt (cutoff protonFactor R (1/10^20)) R := by
  have hp : 0 < protonFactor := by unfold protonFactor; positivity
  have pos : 0 < protonFactor*10^20 := by positivity
  refine ⟨_, Real.sqrt_pos.2 pos, rfl, ?_⟩
  rw [cutoffCriterion _ _ _ (Real.sqrt_pos.2 pos), Real.sq_sqrt pos.le]
  field_simp

/-- Earth parameter in m³/s² using g = 9.8 m/s². -/
theorem exercise170 (k : ℝ)
    (surface : -(3000000*k)/6378000^2 = -(3000000*9.8)) :
    k = 9.8*6378000^2 := by linarith

/-- The printed positive plateau cannot meet the negative force. -/
theorem exercise171 (m k D : ℝ) (hm : 0 < m) (hk : 0 < k) (hd : 0 < D) :
    ¬ ContinuousAt (cutoff (-(m*k)) D 10000) D := by
  rw [cutoffCriterion _ _ _ hd]
  have neg := div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hm hk)) (sq_pos_of_pos hd)
  linarith

theorem exercise172 (m₁ m₂ k D : ℝ) (hk : 0 < k) (hd : 0 < D) (shed : m₁ ≠ m₂) :
    ¬ ContinuousAt (fun x => if x < D then -(m₁*k)/x^2 else -(m₂*k)/x^2) D := by
  intro hc
  have c : ContinuousAt (fun x : ℝ => -(m₁*k)/x^2) D :=
    continuousAt_const.div (show ContinuousAt (fun t : ℝ => t^2) D by fun_prop) (pow_ne_zero 2 hd.ne')
  have left := leftBranch (a := D)
    (f := fun x => if x < D then -(m₁*k)/x^2 else -(m₂*k)/x^2)
    c (fun x hx => by simp [hx])
  have e := tendsto_nhds_unique left (hc.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [lt_self_iff_false, if_false] at e
  field_simp at e
  apply shed
  linarith

theorem exercise173 : Continuous Real.sin := Real.continuous_sin

theorem exercise174 : Continuous (fun x : ℝ => |x|) := continuous_id.abs

/-- Density of both rational and irrational inputs rules out continuity
at every real point by a single half-unit tolerance. -/
theorem exercise175 (f : ℝ → ℝ) (rat : ∀ q : ℚ, f q = 1)
    (irr : ∀ y : ℝ, Irrational y → f y = 0) (x : ℝ) : ¬ ContinuousAt f x := by
  intro hc
  obtain ⟨δ, hd, close⟩ := Metric.continuousAt_iff.mp hc (1/2) (by norm_num)
  obtain ⟨q, hq, lq⟩ := exists_rat_btwn (show x < x+δ by linarith)
  obtain ⟨y, hy, ly, uy⟩ := exists_irrational_btwn (show x < x+δ by linarith)
  have dq : dist (q : ℝ) x < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have dy : dist y x < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have a := close dq
  have b := close dy
  rw [rat, Real.dist_eq, abs_lt] at a
  rw [irr y hy, Real.dist_eq, abs_lt] at b
  linarith


theorem exercise137Angles (a : ℝ) :
    cos (2*a) = 0 ↔ ∃ n : ℤ, a = π/4 + n*(π/2) := by
  rw [← Real.sin_add_pi_div_two, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n-1, ?_⟩
    push_cast
    linarith
  · rintro ⟨n,h⟩
    refine ⟨n+1, ?_⟩
    push_cast
    linarith

theorem exercise168Error (R : ℝ) (hr : R < 1) :
    protonFactor/1^2 = 2.307259902192/10^28 ∧
    |cutoff protonFactor R 0 1 - protonFactor| / protonFactor = 1 := by
  have hp : 0 < protonFactor := by unfold protonFactor; positivity
  constructor
  · norm_num [protonFactor]
  · rw [cutoff, if_neg (not_lt.mpr hr.le), zero_sub, abs_neg, abs_of_pos hp, div_self hp.ne']

/-- SI units. Surface acceleration times the squared radius has units m³/s². -/
theorem exercise170SI (k : ℝ)
    (surface : -(3000000*k)/6378000^2 = -(3000000*9.8)) :
    k = 398653063200000 := by
  rw [exercise170 k surface]
  norm_num

end PhysicsDegree.Limits.Continuity
end
