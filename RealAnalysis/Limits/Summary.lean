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
namespace PhysicsDegree.Limits.Summary

theorem evaluate {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousAt f a) (h : f a = b) :
    Tendsto f (𝓝[≠] a) (𝓝 b) := by
  rw [← h]
  exact hf.tendsto.mono_left nhdsWithin_le_nhds

theorem excluded (a : ℝ) : ∀ᶠ x in 𝓝[≠] a, x ≠ a := self_mem_nhdsWithin

theorem above {a b : ℝ} (h : b < a) : ∀ᶠ x in 𝓝[≠] a, b < x :=
  (nhdsWithin_le_nhds : 𝓝[≠] a ≤ 𝓝 a) (Ioi_mem_nhds h)

def hole (x : ℝ) := if x = 0 then (1:ℝ) else 0

theorem exercise208 : Tendsto hole (𝓝[≠] 0) (𝓝 0) ∧ ¬ ContinuousAt hole 0 := by
  have h : Tendsto hole (𝓝[≠] 0) (𝓝 0) := by
    apply (tendsto_const_nhds (x := (0:ℝ))).congr'
    filter_upwards [excluded 0] with x hx
    simp [hole,hx]
  refine ⟨h,fun hc => ?_⟩
  have e := tendsto_nhds_unique h (hc.tendsto.mono_left nhdsWithin_le_nhds)
  norm_num [hole] at e

theorem exercise209 : Tendsto (fun x : ℝ => Real.sin x/x) (𝓝[≠] 0) (𝓝 1) ∧
    ¬ ∃ L : ℝ, Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 L) ∧ L ≠ 0 := by
  refine ⟨Real.tendsto_sin_div_nhdsNE_zero, ?_⟩
  rintro ⟨L,h,n⟩
  exact n (tendsto_nhds_unique h (tendsto_id.mono_left nhdsWithin_le_nhds))

theorem exercise210 : ∃ f : ℝ → ℝ, f 0 = 0 ∧ Tendsto f (𝓝[≠] 0) atTop := by
  refine ⟨fun x => 1/x^2, by norm_num, ?_⟩
  have h : Tendsto (fun x : ℝ => x^2) (𝓝[≠] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨evaluate (by fun_prop) (by norm_num), ?_⟩
    filter_upwards [excluded 0] with x hx
    exact sq_pos_of_ne_zero hx
  simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp h

theorem noFiniteRatio {f g : ℝ → ℝ} {a : ℝ} (hf : ContinuousAt f a)
    (hg : ContinuousAt g a) (hn : f a ≠ 0) (hz : g a = 0)
    (hd : ∀ᶠ x in 𝓝[≠] a, g x ≠ 0) :
    ¬ ∃ L : ℝ, Tendsto (fun x => f x/g x) (𝓝[≠] a) (𝓝 L) := by
  rintro ⟨L,h⟩
  have t : Tendsto f (𝓝[≠] a) (𝓝 (L*0)) := by
    apply (h.mul (evaluate hg hz)).congr'
    filter_upwards [hd] with x hx
    exact div_mul_cancel₀ _ hx
  apply hn
  simpa using tendsto_nhds_unique (evaluate hf rfl) t

theorem exercise211 : ∃ f : ℝ → ℝ, f 0 = 0 ∧ ¬ ∃ L, Tendsto f (𝓝[≠] 0) (𝓝 L) := by
  exact ⟨fun x => 1/x, by norm_num,
    noFiniteRatio (f := fun _ => 1) (g := id) continuousAt_const continuousAt_id
      (by norm_num) rfl (excluded 0)⟩

/-- The drawing stops at 2. Use the horizontal branch through that endpoint,
and record separately which approach directions are in the drawn domain. -/
def graph (x : ℝ) :=
  if x < -1 then x^2 else if x ≤ 0 then x-1 else
  if x < 1 then √x else if x = 1 then -1 else 1

theorem exercise212A : ¬ ∃ L, Tendsto graph (𝓝[≠] (-1)) (𝓝 L) := by
  have l : Tendsto graph (𝓝[<] (-1)) (𝓝 1) := by
    have t : ContinuousAt (fun x : ℝ => x^2) (-1) := by fun_prop
    have h := t.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (-1)))
    norm_num at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [graph, show x < -1 from hx]
  have r : Tendsto graph (𝓝[>] (-1)) (𝓝 (-2)) := by
    have t : ContinuousAt (fun x : ℝ => x-1) (-1) := by fun_prop
    have h := t.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (-1)))
    norm_num at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (-1:ℝ)<0))] with x hx hu
    simp [graph, not_lt.mpr (show -1 < x from hx).le, (show x < 0 from hu).le]
  rintro ⟨L,h⟩
  rw [← nhdsLT_sup_nhdsGT, tendsto_sup] at h
  have e := (tendsto_nhds_unique l h.1).trans (tendsto_nhds_unique h.2 r)
  norm_num at e

theorem exercise212B : Tendsto graph (𝓝[≠] 1) (𝓝 1) ∧ graph 1 = -1 := by
  refine ⟨?_, by norm_num [graph]⟩
  have h : Tendsto (fun x : ℝ => min (√x) 1) (𝓝[≠] 1) (𝓝 1) :=
    evaluate (by fun_prop) (by simp)
  apply h.congr'
  filter_upwards [excluded 1, above (by norm_num : (0:ℝ)<1)] with x hx hp
  have s := Real.sq_sqrt hp.le
  unfold graph
  rw [if_neg (by linarith : ¬ x < -1), if_neg (not_le.mpr hp)]
  split
  · exact min_eq_left (by nlinarith)
  · exact min_eq_right (by nlinarith [Real.sqrt_nonneg x])

theorem exercise212C : Tendsto graph (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with x hx hu
  have p : 0 < x := hx
  simp [graph, show ¬ x < -1 by linarith, not_le.mpr p, show x < 1 from hu]

theorem exercise212D : Tendsto graph (𝓝[<] 2) (𝓝 1) ∧
    ¬ ∃ x : ℝ, 2 < x ∧ x ∈ Set.Iic (2:ℝ) := by
  refine ⟨?_,fun ⟨_,h,u⟩ => (not_le.mpr h) u⟩
  apply (tendsto_const_nhds (x := (1:ℝ))).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (1:ℝ)<2))] with x hx
  have h : 1 < x := hx
  simp [graph, show ¬ x < -1 by linarith, show ¬ x ≤ 0 by linarith, not_lt.mpr h.le,h.ne']

theorem exercise213 : Tendsto (fun x : ℝ => (2*x^2-3*x-2)/(x-2)) (𝓝[≠] 2) (𝓝 5) := by
  have h : Tendsto (fun x : ℝ => 2*x+1) (𝓝[≠] 2) (𝓝 5) := evaluate (by fun_prop) (by norm_num)
  apply h.congr'
  filter_upwards [excluded 2] with x hx
  have := sub_ne_zero.mpr hx
  field_simp
  ring

theorem exercise214 : Tendsto (fun x : ℝ => 3*x^2-2*x+4) (𝓝[≠] 0) (𝓝 4) :=
  evaluate (by fun_prop) (by norm_num)

theorem exercise215 : Tendsto (fun x : ℝ => (x^3-2*x^2-1)/(3*x-2)) (𝓝[≠] 3) (𝓝 (8/7)) :=
  evaluate (by fun_prop (disch := norm_num)) (by norm_num)

theorem exercise216 :
    Tendsto (fun x : ℝ => (Real.cos x/Real.sin x)/Real.cos x) (𝓝[≠] (π/2)) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => 1/Real.sin x) (𝓝[≠] (π/2)) (𝓝 1) :=
    evaluate (by fun_prop (disch := simp)) (by simp)
  apply h.congr'
  filter_upwards [excluded (π/2), above Real.pi_div_two_pos,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith [Real.pi_pos] : π/2 < π))] with x hx hp hu
  have u : x < π := hu
  have n : Real.cos x ≠ 0 := by
    rcases lt_or_gt_of_ne hx with l|l
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, l⟩).ne'
    · have p := Real.cos_pos_of_mem_Ioo (x := π-x) ⟨by linarith,by linarith⟩
      rw [Real.cos_pi_sub] at p
      linarith
  have sn := (Real.sin_pos_of_pos_of_lt_pi hp u).ne'
  field_simp

theorem exercise217 : ¬ ∃ L, Tendsto (fun x : ℝ => (x^2+25)/(x+5)) (𝓝[≠] (-5)) (𝓝 L) := by
  apply noFiniteRatio (f := fun x => x^2+25) (g := fun x => x+5)
    (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
  filter_upwards [excluded (-5)] with x hx
  intro e
  apply hx
  linarith

theorem exercise218 : Tendsto (fun x : ℝ => (3*x^2-2*x-8)/(x^2-4)) (𝓝[≠] 2) (𝓝 (5/2)) := by
  have t : Tendsto (fun x : ℝ => (3*x+4)/(x+2)) (𝓝[≠] 2) (𝓝 (5/2)) :=
    evaluate (by fun_prop (disch := norm_num)) (by norm_num)
  apply t.congr'
  filter_upwards [excluded 2, above (by norm_num : (0:ℝ)<2)] with x hx hp
  have n : x^2-4 ≠ 0 := by
    rw [show x^2-4 = (x-2)*(x+2) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hx) (by positivity)
  field_simp
  ring

theorem exercise219 : Tendsto (fun x : ℝ => (x^2-1)/(x^3-1)) (𝓝[≠] 1) (𝓝 (2/3)) := by
  have t : Tendsto (fun x : ℝ => (x+1)/(x^2+x+1)) (𝓝[≠] 1) (𝓝 (2/3)) :=
    evaluate (by fun_prop (disch := norm_num)) (by norm_num)
  apply t.congr'
  filter_upwards [excluded 1, above (by norm_num : (0:ℝ)<1)] with x hx hp
  have n : x^3-1 ≠ 0 := by
    rw [show x^3-1 = (x-1)*(x^2+x+1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hx) (by positivity)
  field_simp
  ring

theorem exercise220 : Tendsto (fun x : ℝ => (x^2-1)/(√x-1)) (𝓝[≠] 1) (𝓝 4) := by
  have t : Tendsto (fun x : ℝ => (x+1)*(√x+1)) (𝓝[≠] 1) (𝓝 4) :=
    evaluate (by fun_prop) (by norm_num)
  apply t.congr'
  filter_upwards [excluded 1, above (by norm_num : (0:ℝ)<1)] with x hx hp
  have s := Real.sq_sqrt hp.le
  have n : √x-1 ≠ 0 := by intro e; apply hx; nlinarith
  rw [eq_div_iff n, mul_assoc, show (√x+1)*(√x-1) = x-1 by nlinarith]
  ring

theorem four : √(4:ℝ) = 2 := by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]

theorem away : ∀ᶠ x in 𝓝[≠] (4:ℝ), √x-2 ≠ 0 := by
  filter_upwards [excluded 4, above (by norm_num : (0:ℝ)<4)] with x hx hp
  intro e
  apply hx
  nlinarith [Real.sq_sqrt hp.le]

theorem exercise221 : Tendsto (fun x : ℝ => (4-x)/(√x-2)) (𝓝[≠] 4) (𝓝 (-4)) := by
  have t : Tendsto (fun x : ℝ => -(√x+2)) (𝓝[≠] 4) (𝓝 (-4)) :=
    evaluate (by fun_prop) (by norm_num [four])
  apply t.congr'
  filter_upwards [away, above (by norm_num : (0:ℝ)<4)] with x hx hp
  rw [eq_div_iff hx]
  nlinarith [Real.sq_sqrt hp.le]

theorem exercise222 : ¬ ∃ L, Tendsto (fun x : ℝ => 1/(√x-2)) (𝓝[≠] 4) (𝓝 L) :=
  noFiniteRatio (f := fun _ => 1) (g := fun x => √x-2)
    continuousAt_const (by fun_prop) (by norm_num) (by simp [four]) away

theorem squeeze (u v : ℝ → ℝ) (hu : Tendsto u (𝓝[≠] 0) (𝓝 0)) (hv : ∀ x, |v x| ≤ 1) :
    Tendsto (fun x => u x*v x) (𝓝[≠] 0) (𝓝 0) := by
  have h : Tendsto (fun x => |u x|) (𝓝[≠] 0) (𝓝 0) := by simpa using hu.abs
  have k : Tendsto (fun x => -|u x|) (𝓝[≠] 0) (𝓝 0) := by simpa using h.neg
  have b (x : ℝ) : -|u x| ≤ u x*v x ∧ u x*v x ≤ |u x| := by
    apply abs_le.mp
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (hv x) (abs_nonneg (u x))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le k h (fun x => (b x).1) (fun x => (b x).2)

theorem exercise223 : Tendsto (fun x : ℝ => x^2*Real.cos (2*π*x)) (𝓝[≠] 0) (𝓝 0) :=
  squeeze (fun x => x^2) (fun x => Real.cos (2*π*x))
    (evaluate (by fun_prop) (by norm_num)) (fun _ => Real.abs_cos_le_one _)

theorem exercise224 : Tendsto (fun x : ℝ => x^3*Real.sin (π/x)) (𝓝[≠] 0) (𝓝 0) :=
  squeeze (fun x => x^3) (fun x => Real.sin (π/x))
    (evaluate (by fun_prop) (by norm_num)) (fun _ => Real.abs_sin_le_one _)

theorem exercise225 :
    {x : ℝ | ∃ y : ℝ, y^2 = x-2} = Set.Ici 2 ∧
    ContinuousOn (fun x : ℝ => √(x-2)+x*Real.exp x) (Set.Ici 2) := by
  refine ⟨?_, by fun_prop⟩
  ext x
  constructor
  · rintro ⟨y,e⟩
    change 2 ≤ x
    nlinarith
  · intro hx
    exact ⟨√(x-2), Real.sq_sqrt (sub_nonneg.mpr hx)⟩

theorem glue (f g : ℝ → ℝ) (c : ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => if x ≤ c then f x else g x) ↔ f c = g c := by
  constructor
  · intro h
    have r : Tendsto (fun x => if x ≤ c then f x else g x) (𝓝[>] c) (𝓝 (g c)) := by
      apply (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [not_le.mpr (show c < x from hx)]
    simpa using tendsto_nhds_unique (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) r
  · intro e
    apply continuous_if_le (f := id) (g := fun _ => c) continuous_id continuous_const
      hf.continuousOn hg.continuousOn
    intro x hx
    change x = c at hx
    exact hx.symm ▸ e

theorem exercise226 (c : ℝ) :
    Continuous (fun x : ℝ => if x ≤ c then 2*x else x^2+1) ↔ c = 1 := by
  rw [glue (fun x => 2*x) (fun x => x^2+1) c (by fun_prop) (by fun_prop)]
  constructor
  · intro h
    nlinarith [sq_nonneg (c-1)]
  · rintro rfl
    norm_num

theorem exercise227 (c : ℝ) :
    Continuous (fun x : ℝ => if x ≤ -1 then x^2+c else √(x+1)) ↔ c = -1 := by
  rw [glue (fun x => x^2+c) (fun x => √(x+1)) (-1) (by fun_prop) (by fun_prop)]
  norm_num
  constructor <;> intro h <;> linarith

theorem exercise228 (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < |x-1| → |x-1| < δ → |8*x+16-24| < ε := by
  refine ⟨ε/8, by positivity, ?_⟩
  intro x _ h
  obtain ⟨l,u⟩ := abs_lt.mp h
  apply abs_lt.mpr
  constructor <;> linarith

theorem exercise229 (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < |x| → |x| < δ → |x^3| < ε := by
  refine ⟨min 1 ε, by positivity, ?_⟩
  intro x _ h
  obtain ⟨l,u⟩ := lt_min_iff.mp h
  rw [abs_pow]
  exact lt_of_le_of_lt (pow_le_pow_of_le_one (abs_nonneg x) l.le (by norm_num : 1 ≤ 3))
    (by simpa using u)

theorem exercise230 : ∃ t ∈ Set.Ioo (5:ℝ) 6, -4.9*t^2+25*t+5 = 0 := by
  apply intermediate_value_Ioo' (a := 5) (b := 6) (f := fun t : ℝ => -4.9*t^2+25*t+5)
    (by norm_num) (by fun_prop)
  constructor <;> norm_num

def position (t : ℝ) := t^2-2*t+4
def average (a b : ℝ) := (position b-position a)/(b-a)

theorem exercise231 : average 0 2 = 0 := by norm_num [average, position]

theorem exercise232 : average 1.99 2 = 1.99 ∧ average 2 2.01 = 2.01 ∧
    Tendsto (average 2) (𝓝[≠] 2) (𝓝 2) := by
  refine ⟨by norm_num [average,position],by norm_num [average,position],?_⟩
  apply (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [excluded 2] with x hx
  change x = (position x-position 2)/(x-2)
  rw [eq_div_iff (sub_ne_zero.mpr hx)]
  unfold position
  ring

end PhysicsDegree.Limits.Summary
end
