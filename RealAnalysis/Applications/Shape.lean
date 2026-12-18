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

open Filter Topology
open scoped Real
noncomputable section
namespace PhysicsDegree.Applications.Shape

/-! ## Mean values, derivative tests and asymptotic behavior
OpenStax Calculus Volume 1, §§4.4–4.6. Graph data are specified analytically.
-/
open Set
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

section MeanValues
variable {f g : ℝ → ℝ} {a b c : ℝ}

/-- Rolle's theorem, with the differentiability hypothesis stated separately. -/
theorem law4 (h : a < b) (hf : ContinuousOn f (Icc a b))
    (_hd : DifferentiableOn ℝ f (Ioo a b)) (he : f a = f b) :
    ∃ x ∈ Ioo a b, deriv f x = 0 := exists_deriv_eq_zero h hf he

theorem law5 (h : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ x ∈ Ioo a b, deriv f x = (f b - f a)/(b-a) :=
  exists_deriv_eq_slope f h hf hd

theorem law6 (h : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) (hz : ∀ x ∈ Ioo a b, deriv f x = 0) :
    f b = f a := by
  obtain ⟨x,hx,he⟩ := law5 h hf hd
  rw [hz x hx, eq_comm, div_eq_zero_iff] at he
  exact sub_eq_zero.mp (he.resolve_right (sub_ne_zero.mpr h.ne'))

theorem law7 (h : a < b) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (he : ∀ x ∈ Ioo a b, deriv f x = deriv g x) :
    f b - g b = f a - g a := by
  apply law6 (f := fun x => f x - g x) h (hf.continuous.sub hg.continuous).continuousOn
    (hf.sub hg).differentiableOn
  intro x hx
  rw [(dsub (hf x).hasDerivAt (hg x).hasDerivAt).deriv, he x hx, sub_self]

theorem law8 {s : Set ℝ} (hs : Convex ℝ s) (hf : ContinuousOn f s) :
    ((∀ x ∈ interior s, 0 < deriv f x) → StrictMonoOn f s) ∧
    ((∀ x ∈ interior s, deriv f x < 0) → StrictAntiOn f s) :=
  ⟨strictMonoOn_of_deriv_pos hs hf, strictAntiOn_of_deriv_neg hs hf⟩

theorem law9 (hac : a < c) (hcb : c < b)
    (hl : ContinuousOn f (Icc a c)) (hr : ContinuousOn f (Icc c b))
    (hp : ∀ x ∈ Ioo a c, 0 < deriv f x) (hn : ∀ x ∈ Ioo c b, deriv f x < 0) :
    IsLocalMax f c := by
  have l := (law8 (convex_Icc a c) hl).1 (by rwa [interior_Icc])
  have r := (law8 (convex_Icc c b) hr).2 (by rwa [interior_Icc])
  filter_upwards [Ioo_mem_nhds hac hcb] with x hx
  rcases le_total x c with h|h
  · exact l.monotoneOn ⟨hx.1.le,h⟩ ⟨hac.le,le_rfl⟩ h
  · exact r.antitoneOn ⟨le_rfl,hcb.le⟩ ⟨h,hx.2.le⟩ h

theorem law9Min (hac : a < c) (hcb : c < b)
    (hl : ContinuousOn f (Icc a c)) (hr : ContinuousOn f (Icc c b))
    (hn : ∀ x ∈ Ioo a c, deriv f x < 0) (hp : ∀ x ∈ Ioo c b, 0 < deriv f x) :
    IsLocalMin f c := by
  have l := (law8 (convex_Icc a c) hl).2 (by rwa [interior_Icc])
  have r := (law8 (convex_Icc c b) hr).1 (by rwa [interior_Icc])
  filter_upwards [Ioo_mem_nhds hac hcb] with x hx
  rcases le_total x c with h|h
  · exact l.antitoneOn ⟨hx.1.le,h⟩ ⟨hac.le,le_rfl⟩ h
  · exact r.monotoneOn ⟨le_rfl,hcb.le⟩ ⟨h,hx.2.le⟩ h

theorem law10 {s : Set ℝ} (hs : Convex ℝ s) (hf : ContinuousOn (deriv f) s) :
    ((∀ x ∈ interior s, 0 < deriv (deriv f) x) → StrictMonoOn (deriv f) s) ∧
    ((∀ x ∈ interior s, deriv (deriv f) x < 0) → StrictAntiOn (deriv f) s) :=
  law8 hs hf

theorem law11 (hac : a < c) (hcb : c < b) (hf : Continuous f)
    (hd : ContinuousOn (deriv f) (Icc a b)) (hc : deriv f c = 0) :
    ((∀ x ∈ Ioo a b, 0 < deriv (deriv f) x) → IsLocalMin f c) ∧
    ((∀ x ∈ Ioo a b, deriv (deriv f) x < 0) → IsLocalMax f c) := by
  have h := law10 (convex_Icc a b) hd
  rw [interior_Icc] at h
  have hmem : c ∈ Icc a b := ⟨hac.le,hcb.le⟩
  constructor
  · intro hp
    apply law9Min hac hcb hf.continuousOn hf.continuousOn
    · intro x hx
      exact (h.1 hp ⟨hx.1.le,(hx.2.trans hcb).le⟩ hmem hx.2).trans_eq hc
    · intro x hx
      exact hc.symm.trans_lt (h.1 hp hmem ⟨(hac.trans hx.1).le,hx.2.le⟩ hx.1)
  · intro hn
    apply law9 hac hcb hf.continuousOn hf.continuousOn
    · intro x hx
      exact hc.symm.trans_lt (h.2 hn ⟨hx.1.le,(hx.2.trans hcb).le⟩ hmem hx.2)
    · intro x hx
      exact (h.2 hn hmem ⟨(hac.trans hx.1).le,hx.2.le⟩ hx.1).trans_eq hc
end MeanValues

theorem example14 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2+2*u) (2*(x+1)) (x) := by
  apply (dadd (dpow (hasDerivAt_id' x) 2) (dmul (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem example14B (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3-4*u) (3*x^2-4) (x) := by
  apply (dsub (dpow (hasDerivAt_id' x) 3) (dmul (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem checkpoint14 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 2*u^2-8*u+6) (4*(x-2)) (x) := by
  apply (dadd (dsub (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (dmul (hasDerivAt_const x (8 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (6 : ℝ))).congr_deriv
  norm_num <;> ring

theorem example16 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 100-16*u^2) (-32*x) (x) := by
  apply (dsub (hasDerivAt_const x (100 : ℝ)) (dmul (hasDerivAt_const x (16 : ℝ)) (dpow (hasDerivAt_id' x) 2))).congr_deriv
  norm_num <;> ring

theorem checkpoint15 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 200-16*u^2) (-32*x) (x) := by
  apply (dsub (hasDerivAt_const x (200 : ℝ)) (dmul (hasDerivAt_const x (16 : ℝ)) (dpow (hasDerivAt_id' x) 2))).congr_deriv
  norm_num <;> ring

theorem example14Roots (x : ℝ) :
    (deriv (fun u : ℝ => u^2+2*u) x = 0 ↔ x = -1) ∧
    (deriv (fun u : ℝ => u^3-4*u) x = 0 ↔ x^2 = 4/3) ∧
    (deriv (fun u : ℝ => 2*u^2-8*u+6) x = 0 ↔ x = 2) := by
  rw [(example14 x).deriv, (example14B x).deriv, (checkpoint14 x).deriv]
  constructor
  · constructor <;> intro h <;> linarith
  constructor <;> constructor <;> intro h <;> linarith

theorem example15 :
    HasDerivAt Real.sqrt ((3-0)/(9-0)) (9/4) := by
  have hs : Real.sqrt (9/4) = 3/2 := by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  apply (Real.hasDerivAt_sqrt (by norm_num : (9:ℝ)/4 ≠ 0)).congr_deriv
  rw [hs]
  norm_num

theorem example16Time :
    (100-16*(5/2:ℝ)^2 = 0) ∧
    deriv (fun u : ℝ => 100-16*u^2) (5/4) = (0-100)/(5/2) := by
  rw [(example16 _).deriv]
  norm_num

theorem checkpoint15Time (t : ℝ) (ht : 0 < t) (h : 16*t^2 = 200) :
    deriv (fun u : ℝ => 200-16*u^2) (t/2) = (0-200)/t := by
  rw [(checkpoint15 _).deriv, eq_div_iff ht.ne']
  nlinarith


/-! ### Exercises 148–193. Applicability, obstructions and secant equations -/

def AdmitsMVT (f : ℝ → ℝ) (a b : ℝ) :=
  ContinuousOn f (Icc a b) ∧ DifferentiableOn ℝ f (Ioo a b)

theorem acceptsMVT {f : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x) : AdmitsMVT f a b :=
  ⟨fun x hx => (hd x hx).continuousAt.continuousWithinAt,
    fun x hx => (hd x ⟨hx.1.le,hx.2.le⟩).differentiableWithinAt⟩

/-- A jump at the left endpoint. On the interior all slopes vanish. -/
theorem exercise148 (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    let f : ℝ → ℝ := fun t => if t = 0 then 1 else 0
    deriv f x ≠ (f 1 - f 0)/(1-0) := by
  have he : (fun t : ℝ => if t = 0 then (1:ℝ) else 0) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hx.1] with t ht
    simp [ne_of_gt ht]
  dsimp
  rw [he.deriv_eq, (hasDerivAt_const x (0:ℝ)).deriv]
  norm_num

theorem exercise149 : Continuous (abs : ℝ → ℝ) ∧ ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 :=
  ⟨continuous_abs, not_differentiableAt_abs_zero⟩

theorem exercise150 (a b p q : ℝ) (h : a < b) : (q-p)/(b-a) = 0 ↔ p = q := by
  simp [div_eq_zero_iff, sub_ne_zero.mpr h.ne', sub_eq_zero, eq_comm]

/-- The isolated jump at zero does not prevent equality of slopes at 1/2. -/
theorem exercise151 :
    let f : ℝ → ℝ := fun t => if t = 0 then 1 else 0
    deriv f (1/2) = (f 1 - f (-1))/(1-(-1)) := by
  have he : (fun t : ℝ => if t = 0 then (1:ℝ) else 0) =ᶠ[𝓝 ((1:ℝ)/2)] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0:ℝ) < 1/2)] with t ht
    simp [ne_of_gt ht]
  dsimp
  rw [he.deriv_eq, (hasDerivAt_const _ (0:ℝ)).deriv]
  norm_num

theorem exercise152 (a b : ℝ) : AdmitsMVT (fun x => Real.sin (π*x)) a b := by
  apply acceptsMVT
  intro x _
  fun_prop

theorem exercise153 (a b : ℝ) (h : b < 0 ∨ 0 < a) :
    AdmitsMVT (fun x => 1/x^3) a b := by
  apply acceptsMVT
  rintro x ⟨ha,hb⟩
  have hx : x ≠ 0 := by rcases h with h|h <;> linarith
  exact (differentiableAt_const (1:ℝ)).div (differentiableAt_id.pow 3) (pow_ne_zero 3 hx)

theorem exercise154 (a b : ℝ) (ha : -2 ≤ a) (hb : b ≤ 2) :
    AdmitsMVT (fun x => Real.sqrt (4-x^2)) a b := by
  refine ⟨by fun_prop, ?_⟩
  rintro x ⟨hl,hr⟩
  have hx : 4-x^2 ≠ 0 := ne_of_gt (by nlinarith [mul_pos (show 0 < x+2 by linarith) (show 0 < 2-x by linarith)])
  exact (((differentiableAt_const (4:ℝ)).sub (differentiableAt_id.pow 2)).sqrt hx).differentiableWithinAt

theorem exercise155 (a b : ℝ) (h : b ≤ -2 ∨ 2 ≤ a) :
    AdmitsMVT (fun x => Real.sqrt (x^2-4)) a b := by
  refine ⟨by fun_prop, ?_⟩
  rintro x ⟨hl,hr⟩
  have hx : x^2-4 ≠ 0 := ne_of_gt (by rcases h with h|h <;> nlinarith)
  exact (((differentiableAt_id.pow 2).sub (differentiableAt_const (4:ℝ))).sqrt hx).differentiableWithinAt

theorem exercise156 (a b : ℝ) (ha : 5/3 < a) :
    AdmitsMVT (fun x => Real.log (3*x-5)) a b := by
  apply acceptsMVT
  rintro x ⟨hl,_⟩
  exact DifferentiableAt.log (by fun_prop) (by linarith)

theorem exercise157 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*u^3+2*u+1) (9*x^2+2) (x) := by
  apply (dadd (dadd (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (dmul (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (1 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise159 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2*(Real.cos (π*u))) (2*x*(Real.cos (π*x))-π*x^2*(Real.sin (π*x))) (x) := by
  apply (dmul (dpow (hasDerivAt_id' x) 2) ((dmul (hasDerivAt_const x (π : ℝ)) (hasDerivAt_id' x)).cos)).congr_deriv
  norm_num <;> ring

theorem exercise160 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^6-3/4*u^5-9/8*u^4+15/16*u^3+3/32*u^2+3/16*u+1/32) (6*x^5-15/4*x^4-9/2*x^3+45/16*x^2+3/16*x+3/16) (x) := by
  apply (dadd (dadd (dadd (dadd (dsub (dsub (dpow (hasDerivAt_id' x) 6) (dmul (ddiv (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_const x (4 : ℝ)) (by norm_num)) (dpow (hasDerivAt_id' x) 5))) (dmul (ddiv (hasDerivAt_const x (9 : ℝ)) (hasDerivAt_const x (8 : ℝ)) (by norm_num)) (dpow (hasDerivAt_id' x) 4))) (dmul (ddiv (hasDerivAt_const x (15 : ℝ)) (hasDerivAt_const x (16 : ℝ)) (by norm_num)) (dpow (hasDerivAt_id' x) 3))) (dmul (ddiv (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_const x (32 : ℝ)) (by norm_num)) (dpow (hasDerivAt_id' x) 2))) (dmul (ddiv (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_const x (16 : ℝ)) (by norm_num)) (hasDerivAt_id' x))) (ddiv (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_const x (32 : ℝ)) (by norm_num))).congr_deriv
  norm_num <;> ring

theorem exercise161 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3) (3*x^2) (x) := by
  apply (dpow (hasDerivAt_id' x) 3).congr_deriv
  norm_num <;> ring

theorem exercise162 (x : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.sin (π*u))) (π*(Real.cos (π*x))) (x) := by
  apply ((dmul (hasDerivAt_const x (π : ℝ)) (hasDerivAt_id' x)).sin).congr_deriv
  norm_num <;> ring

theorem exercise163 (x : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.cos (2*π*u))) (-2*π*Real.sin (2*π*x)) (x) := by
  apply ((dmul (hasDerivAt_const x (2*π : ℝ)) (hasDerivAt_id' x)).cos).congr_deriv
  norm_num <;> ring

theorem exercise164 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 1+u+u^2) (1+2*x) (x) := by
  apply (dadd (dadd (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_id' x)) (dpow (hasDerivAt_id' x) 2)).congr_deriv
  norm_num <;> ring

theorem exercise165 (x : ℝ) :
    HasDerivAt (fun u : ℝ => (u-1)^10) (10*(x-1)^9) (x) := by
  apply (dpow (dsub (hasDerivAt_id' x) (hasDerivAt_const x (1 : ℝ))) 10).congr_deriv
  norm_num <;> ring

theorem exercise166 (x : ℝ) :
    HasDerivAt (fun u : ℝ => (u-1)^9) (9*(x-1)^8) (x) := by
  apply (dpow (dsub (hasDerivAt_id' x) (hasDerivAt_const x (1 : ℝ))) 9).congr_deriv
  norm_num <;> ring

theorem exercise157Slope (x : ℝ) :
    deriv (fun u : ℝ => 3*u^3+2*u+1) x = 5 ↔ x^2 = 1/3 := by
  rw [(exercise157 x).deriv]
  constructor <;> intro h <;> linarith

theorem exercise158 (x : ℝ) (h : Real.cos (π/4*x) ≠ 0) :
    HasDerivAt (fun u => Real.tan (π/4*u)) (π/4 / Real.cos (π/4*x)^2) x := by
  apply ((Real.hasDerivAt_tan h).comp x (dmul (hasDerivAt_const x (π/4)) (hasDerivAt_id' x))).congr_deriv
  ring

theorem exercise161Slope (x : ℝ) :
    deriv (fun u : ℝ => u^3) x = 4 ↔ x^2 = 4/3 := by
  rw [(exercise161 x).deriv]
  constructor <;> intro h <;> linarith

theorem exercise162Roots :
    deriv (fun u : ℝ => Real.sin (π*u)) (1/2) = 0 ∧
    deriv (fun u : ℝ => Real.sin (π*u)) (3/2) = 0 := by
  rw [(exercise162 _).deriv, (exercise162 _).deriv,
    show π*(1/2) = π/2 by ring, show π*(3/2) = π/2 + π by ring]
  simp [Real.cos_add]

theorem exercise164Slope (x : ℝ) :
    deriv (fun u : ℝ => 1+u+u^2) x = 3 ↔ x = 1 := by
  rw [(exercise164 x).deriv]
  constructor <;> intro h <;> linarith

theorem exercise165Slope (x : ℝ) :
    deriv (fun u : ℝ => (u-1)^10) x = 0 ↔ x = 1 := by
  rw [(exercise165 x).deriv]
  simp [sub_eq_zero]

theorem exercise166Slope (x : ℝ) :
    deriv (fun u : ℝ => (u-1)^9) x = 1 ↔ (x-1)^8 = 1/9 := by
  rw [(exercise166 x).deriv]
  constructor <;> intro h <;> linarith

theorem exercise167 (x : ℝ) (h : x ≠ 1/2) :
    deriv (fun u : ℝ => |u-1/2|) x * 2 ≠ -1 := by
  have d := dsub (hasDerivAt_id' x) (hasDerivAt_const x ((1:ℝ)/2))
  rcases lt_or_gt_of_ne h with h|h
  · have he : (fun u : ℝ => |u-1/2|) =ᶠ[𝓝 x] fun u => 0-(u-1/2) := by
      filter_upwards [Iio_mem_nhds h] with u hu
      rw [abs_of_neg (sub_neg.mpr (show u < 1/2 from hu)),zero_sub]
    rw [he.deriv_eq, (dsub (hasDerivAt_const x (0:ℝ)) d).deriv]
    norm_num
  · have he : (fun u : ℝ => |u-1/2|) =ᶠ[𝓝 x] fun u => u-1/2 := by
      filter_upwards [Ioi_mem_nhds h] with u hu
      exact abs_of_pos (sub_pos.mpr (show 1/2 < u from hu))
    rw [he.deriv_eq, d.deriv]
    norm_num

theorem exercise168 (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ => 1/u^2) (-2/x^3) (x) := by
  apply (ddiv (hasDerivAt_const x (1 : ℝ)) (dpow (hasDerivAt_id' x) 2) (by exact pow_ne_zero 2 hx)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise168Slope (x : ℝ) (hx : x ≠ 0) :
    deriv (fun u : ℝ => 1/u^2) x ≠ 0 := by
  rw [(exercise168 x hx).deriv]
  exact div_ne_zero (by norm_num) (pow_ne_zero 3 hx)

theorem exercise169 (x : ℝ) (hx : x ≠ 0) : deriv (abs : ℝ → ℝ) x ≠ 0 := by
  rcases lt_or_gt_of_ne hx with h|h
  · rw [(hasDerivAt_abs_neg h).deriv]
    norm_num
  · rw [(hasDerivAt_abs_pos h).deriv]
    norm_num

theorem exercise170 (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) (hne : x ≠ 0) :
    deriv (fun u : ℝ => (⌊u⌋ : ℝ)) x ≠ 1 := by
  rcases lt_or_gt_of_ne hne with h|h
  · have he : (fun u : ℝ => (⌊u⌋ : ℝ)) =ᶠ[𝓝 x] fun _ => -1 := by
      filter_upwards [Ioo_mem_nhds hx.1 h] with y hy
      have hy' : ⌊y⌋ = -1 := Int.floor_eq_iff.mpr (by norm_num; exact ⟨hy.1.le,hy.2⟩)
      simp [hy']
    rw [he.deriv_eq, (hasDerivAt_const _ _).deriv]
    norm_num
  · have he : (fun u : ℝ => (⌊u⌋ : ℝ)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds h hx.2] with y hy
      have hy' : ⌊y⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num; exact ⟨hy.1.le,hy.2⟩)
      simp [hy']
    rw [he.deriv_eq, (hasDerivAt_const _ _).deriv]
    norm_num


theorem exercise171 : AdmitsMVT Real.exp 0 1 :=
  acceptsMVT (fun x _ => (Real.hasDerivAt_exp x).differentiableAt)

theorem exercise172 : (2*((-3:ℝ)/2)+3 = 0) := by norm_num

theorem exercise173 :
    (1/4:ℝ) ∈ Ioo (0:ℝ) 2 ∧ ¬ ContinuousAt Real.tan (2*π*(1/4)) := by
  rw [show 2*π*(1/4) = π/2 by ring, Real.continuousAt_tan]
  norm_num [mem_Ioo]

theorem exercise174 : AdmitsMVT (fun x => Real.sqrt (9-x^2)) (-3) 3 := by
  refine ⟨by fun_prop, ?_⟩
  rintro x ⟨hl,hr⟩
  have hx : 9-x^2 ≠ 0 := ne_of_gt (by nlinarith [mul_pos (show 0 < x+3 by linarith) (show 0 < 3-x by linarith)])
  exact (((differentiableAt_const (9:ℝ)).sub (differentiableAt_id.pow 2)).sqrt hx).differentiableWithinAt

theorem exercise175 : AdmitsMVT (fun x => 1/|x+1|) 0 3 := by
  apply acceptsMVT
  rintro x ⟨hl,_⟩
  have h : x+1 ≠ 0 := by linarith
  exact (differentiableAt_const (1:ℝ)).div ((differentiableAt_id.add (differentiableAt_const (1:ℝ))).abs h) (abs_ne_zero.mpr h)

theorem exercise176 : AdmitsMVT (fun x => x^3+2*x+1) 0 6 := by
  apply acceptsMVT
  intro x _
  fun_prop

theorem exercise177 : (0:ℝ) ∈ Ioo (-1:ℝ) 1 ∧ (0:ℝ)^2+3*0+2 ≠ 0 := by
  norm_num [mem_Ioo]

theorem exercise178 : AdmitsMVT (fun x => x/(Real.sin (π*x)+1)) 0 1 := by
  apply acceptsMVT
  rintro x ⟨hl,hr⟩
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hl)
    (show π*x ≤ π by nlinarith [Real.pi_pos])
  have hd : DifferentiableAt ℝ (fun t : ℝ => Real.sin (π*t)+1) x := by fun_prop
  exact differentiableAt_id.div hd (show Real.sin (π*x)+1 ≠ 0 by linarith)

theorem exercise179 : AdmitsMVT (fun x => Real.log (x+1)) 0 (Real.exp 1 - 1) := by
  apply acceptsMVT
  rintro x ⟨hl,_⟩
  exact DifferentiableAt.log (by fun_prop) (by linarith)

theorem exercise180 : AdmitsMVT (fun x => x*Real.sin (π*x)) 0 2 := by
  apply acceptsMVT
  intro x _
  fun_prop

theorem exercise181 : ¬ DifferentiableAt ℝ (fun x : ℝ => 5+|x|) 0 := by
  intro h
  have hd := h.sub (differentiableAt_const (c := (5:ℝ)))
  apply not_differentiableAt_abs_zero
  simpa [Pi.sub_def] using hd

theorem exercise182 (x : ℝ) : x^3+3*x^2+16 = 0 ↔ x = -4 := by
  rw [show x^3+3*x^2+16 = (x+4)*(x^2-x+4) by ring, mul_eq_zero]
  have h : 0 < x^2-x+4 := by nlinarith [sq_nonneg (x-1/2)]
  constructor
  · intro hx
    linarith [hx.resolve_right h.ne']
  · intro hx
    left
    linarith

theorem exercise183 (b c : ℝ) : (∃! x : ℝ, x^2+b*x+c = 0) ↔ b^2 = 4*c := by
  constructor
  · rintro ⟨x,hx,hu⟩
    have he := hu (-b-x) (by nlinarith)
    nlinarith [congrArg (fun t : ℝ => t^2) (show b = -2*x by linarith)]
  · intro h
    refine ⟨-b/2, by nlinarith, ?_⟩
    intro x hx
    have he : (x-(-b/2))^2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)

theorem exercise184 (b : ℝ) : (∃! x : ℝ, Real.exp x - b = 0) ↔ 0 < b := by
  constructor
  · rintro ⟨x,hx,_⟩
    linarith [Real.exp_pos x]
  · intro hb
    refine ⟨Real.log b, by simp [Real.exp_log hb], ?_⟩
    intro x hx
    apply Real.exp_injective
    rw [Real.exp_log hb]
    exact sub_eq_zero.mp hx

theorem exercise185 (x : ℝ) (h : Real.cos (π*x) ≠ 0) :
    HasDerivAt (fun u => Real.tan (π*u)) (π / Real.cos (π*x)^2) x := by
  apply ((Real.hasDerivAt_tan h).comp x (dmul (hasDerivAt_const x π) (hasDerivAt_id' x))).congr_deriv
  ring

theorem exercise186 (r : ℝ) (hr : 0 < r) :
    -1/(2*r^3) = (1/2-1)/3 ↔ r^3 = 3 := by
  rw [div_eq_iff (by positivity : 2*r^3 ≠ 0)]
  constructor <;> intro h <;> linarith

theorem exercise187 :
    deriv (fun u : ℝ => |u^2+2*u-4|) (-1) = ((4:ℝ)-4)/(0-(-4)) := by
  have hd := dsub (dadd (dpow (hasDerivAt_id' (-1:ℝ)) 2)
    (dmul (hasDerivAt_const (-1:ℝ) (2:ℝ)) (hasDerivAt_id' (-1:ℝ))))
    (hasDerivAt_const (-1:ℝ) (4:ℝ))
  have he : (fun u : ℝ => |u^2+2*u-4|) =ᶠ[𝓝 (-1)] (fun u : ℝ => -(u^2+2*u-4)) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-2:ℝ) < -1) (by norm_num : (-1:ℝ) < 0)] with u hu
    exact abs_of_neg (by nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hu.1) hu.2])
  rw [he.deriv_eq]
  have hneg := dsub (hasDerivAt_const (-1:ℝ) (0:ℝ)) hd
  simp only [zero_sub] at hneg
  rw [hneg.deriv]
  norm_num

theorem exercise188 (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ => u+1/u) (1-1/x^2) (x) := by
  apply (dadd (hasDerivAt_id' x) (ddiv (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_id' x) (by exact hx))).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise188Slope (x : ℝ) (hx : x ≠ 0) :
    deriv (fun u : ℝ => u + 1/u) x = 1/2 ↔ x^2 = 2 := by
  rw [(exercise188 x hx).deriv]
  have hn := pow_ne_zero 2 hx
  constructor <;> intro h
  · field_simp at h
    linarith
  · rw [h]
    norm_num

theorem exercise189 (x : ℝ) (h : 3 < x) :
    HasDerivAt (fun u : ℝ => Real.sqrt (u+1)+1/u^2)
      (1/(2*Real.sqrt (x+1))-2/x^3) x := by
  have h₁ : x+1 ≠ 0 := by linarith
  have hx : x ≠ 0 := by linarith
  apply (dadd ((dadd (hasDerivAt_id' x) (hasDerivAt_const x (1:ℝ))).sqrt h₁)
    (exercise168 x hx)).congr_deriv
  ring

/-- At least one instantaneous speed exceeds 60 mph during the 36 minutes. -/
theorem exercise190 (f : ℝ → ℝ) (h : AdmitsMVT f 0 (36/60))
    (hd : f (36/60) - f 0 = 39) :
    ∃ c ∈ Ioo (0:ℝ) (36/60), 60 < deriv f c := by
  obtain ⟨c,hc,he⟩ := law5 (by norm_num) h.1 h.2
  exact ⟨c,hc,by rw [he,hd]; norm_num⟩

theorem exercise191 (f g : ℝ → ℝ) (a b : ℝ) (h : a < b)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hs : f a = g a) (he : f b = g b) :
    ∃ c ∈ Ioo a b, deriv f c = deriv g c := by
  obtain ⟨c,hc,hz⟩ := law4 (f := fun t => f t - g t) h
    (hf.continuous.sub hg.continuous).continuousOn (hf.sub hg).differentiableOn (by simp [hs,he])
  rw [(dsub (hf c).hasDerivAt (hg c).hasDerivAt).deriv] at hz
  exact ⟨c,hc,sub_eq_zero.mp hz⟩

theorem exercise192 (x : ℝ) (h : Real.cos x ≠ 0) :
    (1/Real.cos x)^2 - (Real.tan x)^2 = 1 := by
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq x]

theorem exercise193 (x : ℝ) (h : Real.sin x ≠ 0) :
    (1/Real.sin x)^2 - (Real.cos x/Real.sin x)^2 = 1 := by
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq x]


/-! ### Shape and concavity
For cube-root expressions the increasing parameter x = t³ gives polynomial
coordinates and preserves the order of extrema.
-/

theorem example17 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3-3*u^2-9*u-1) (3*(x+1)*(x-3)) (x) := by
  apply (dsub (dsub (dsub (dpow (hasDerivAt_id' x) 3) (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 2))) (dmul (hasDerivAt_const x (9 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (1 : ℝ))).congr_deriv
  norm_num <;> ring

theorem example17Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*(u+1)*(u-3)) (6*(x-1)) (x) := by
  apply (dmul (dmul (hasDerivAt_const x (3 : ℝ)) (dadd (hasDerivAt_id' x) (hasDerivAt_const x (1 : ℝ)))) (dsub (hasDerivAt_id' x) (hasDerivAt_const x (3 : ℝ)))).congr_deriv
  norm_num <;> ring

theorem checkpoint16 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 0-u^3+3/2*u^2+18*u) (3*(3-x)*(x+2)) (x) := by
  apply (dadd (dadd (dsub (hasDerivAt_const x (0 : ℝ)) (dpow (hasDerivAt_id' x) 3)) (dmul (ddiv (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_const x (2 : ℝ)) (by norm_num)) (dpow (hasDerivAt_id' x) 2))) (dmul (hasDerivAt_const x (18 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem checkpoint16Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*(3-u)*(u+2)) (3-6*x) (x) := by
  apply (dmul (dmul (hasDerivAt_const x (3 : ℝ)) (dsub (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x))) (dadd (hasDerivAt_id' x) (hasDerivAt_const x (2 : ℝ)))).congr_deriv
  norm_num <;> ring

theorem example18 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 5*u-u^5) (5*(1-x^4)) (x) := by
  apply (dsub (dmul (hasDerivAt_const x (5 : ℝ)) (hasDerivAt_id' x)) (dpow (hasDerivAt_id' x) 5)).congr_deriv
  norm_num <;> ring

theorem example18Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => 5*(1-u^4)) (-20*x^3) (x) := by
  apply (dmul (hasDerivAt_const x (5 : ℝ)) (dsub (hasDerivAt_const x (1 : ℝ)) (dpow (hasDerivAt_id' x) 4))).congr_deriv
  norm_num <;> ring

theorem example19 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3-6*u^2+9*u+30) (3*(x-1)*(x-3)) (x) := by
  apply (dadd (dadd (dsub (dpow (hasDerivAt_id' x) 3) (dmul (hasDerivAt_const x (6 : ℝ)) (dpow (hasDerivAt_id' x) 2))) (dmul (hasDerivAt_const x (9 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (30 : ℝ))).congr_deriv
  norm_num <;> ring

theorem example19Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*(u-1)*(u-3)) (6*(x-2)) (x) := by
  apply (dmul (dmul (hasDerivAt_const x (3 : ℝ)) (dsub (hasDerivAt_id' x) (hasDerivAt_const x (1 : ℝ)))) (dsub (hasDerivAt_id' x) (hasDerivAt_const x (3 : ℝ)))).congr_deriv
  norm_num <;> ring

theorem example20 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^5-5*u^3) (5*x^2*(x^2-3)) (x) := by
  apply (dsub (dpow (hasDerivAt_id' x) 5) (dmul (hasDerivAt_const x (5 : ℝ)) (dpow (hasDerivAt_id' x) 3))).congr_deriv
  norm_num <;> ring

theorem example20Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => 5*u^2*(u^2-3)) (10*x*(2*x^2-3)) (x) := by
  apply (dmul (dmul (hasDerivAt_const x (5 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (dsub (dpow (hasDerivAt_id' x) 2) (hasDerivAt_const x (3 : ℝ)))).congr_deriv
  norm_num <;> ring

theorem checkpoint19 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3-3/2*u^2-18*u) (3*(x-3)*(x+2)) (x) := by
  apply (dsub (dsub (dpow (hasDerivAt_id' x) 3) (dmul (ddiv (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_const x (2 : ℝ)) (by norm_num)) (dpow (hasDerivAt_id' x) 2))) (dmul (hasDerivAt_const x (18 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem checkpoint19Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*(u-3)*(u+2)) (6*x-3) (x) := by
  apply (dmul (dmul (hasDerivAt_const x (3 : ℝ)) (dsub (hasDerivAt_id' x) (hasDerivAt_const x (3 : ℝ)))) (dadd (hasDerivAt_id' x) (hasDerivAt_const x (2 : ℝ)))).congr_deriv
  norm_num <;> ring

theorem checkpoint17 (f : ℝ → ℝ) (hf : ∀ x, (f x)^3 = x-1) : StrictMono f := by
  intro x y h
  by_contra! hle
  have he : f y ^ 3 ≤ f x ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ (f x)^2+f x*f y+(f y)^2 by nlinarith [sq_nonneg (f x+f y),sq_nonneg (f x),sq_nonneg (f y)])]
  rw [hf,hf] at he
  linarith

theorem example19Inflection (x : ℝ) :
    (6*(x-2) < 0 ↔ x < 2) ∧ (0 < 6*(x-2) ↔ 2 < x) ∧
    ((2:ℝ)^3-6*2^2+9*2+30 = 32) := by
  refine ⟨?_,?_,by norm_num⟩ <;> constructor <;> intro h <;> linarith

theorem checkpoint18 (x : ℝ) :
    (3-6*x < 0 ↔ 1/2 < x) ∧ (0 < 3-6*x ↔ x < 1/2) := by
  constructor <;> constructor <;> intro h <;> linarith

theorem example20Critical (x : ℝ) :
    5*x^2*(x^2-3) = 0 ↔ x = 0 ∨ x^2 = 3 := by
  simp [mul_eq_zero, sub_eq_zero]

theorem checkpoint19Test : 6*(-2:ℝ)-3 < 0 ∧ 0 < 6*(3:ℝ)-3 := by norm_num

/-- A strictly increasing graph cannot have an extremum in its interior. -/
theorem exercise194 (f : ℝ → ℝ) (hf : StrictMono f) (c : ℝ) :
    ¬ IsLocalMax f c ∧ ¬ IsLocalMin f c := by
  constructor
  · intro hm
    have hh : ∀ᶠ x in 𝓝 c, f x ≤ f c := hm
    obtain ⟨x,hx,he⟩ := ((show ∀ᶠ x in 𝓝[>] c, c < x from self_mem_nhdsWithin).and
      (hh.filter_mono nhdsWithin_le_nhds)).exists
    exact (hf (show c < x from hx)).not_ge he
  · intro hm
    have hh : ∀ᶠ x in 𝓝 c, f c ≤ f x := hm
    obtain ⟨x,hx,he⟩ := ((show ∀ᶠ x in 𝓝[<] c, x < c from self_mem_nhdsWithin).and
      (hh.filter_mono nhdsWithin_le_nhds)).exists
    exact (hf (show x < c from hx)).not_ge he

theorem exercise195 : ¬ IsLocalMax (fun x : ℝ => x^3) 0 ∧
    ¬ IsLocalMin (fun x : ℝ => x^3) 0 := by
  apply exercise194
  intro x y h
  change x^3 < y^3
  nlinarith [mul_pos (sub_pos.mpr h)
    (show 0 < y^2+x*y+x^2 by nlinarith [sq_pos_of_pos (sub_pos.mpr h),sq_nonneg (x+y)])]

theorem exercise196 (x : ℝ) : HasDerivAt (deriv (fun u : ℝ => u^3)) (6*x) x := by
  rw [show deriv (fun u : ℝ => u^3) = fun t => 3*t^2 from funext (fun t => (exercise161 t).deriv)]
  apply (dmul (hasDerivAt_const x (3:ℝ)) (dpow (hasDerivAt_id' x) 2)).congr_deriv
  norm_num <;> ring

/-- For a horizontal tangent whose slope decreases then increases, both flanks have positive slope. -/
theorem exercise197 (d : ℝ → ℝ) (c : ℝ) (hc : d c = 0)
    (hl : StrictAntiOn d (Iic c)) (hr : StrictMonoOn d (Ici c)) :
    ∀ x ≠ c, 0 < d x := by
  intro x hx
  rcases lt_or_gt_of_ne hx with h|h
  · exact hc.symm.trans_lt (hl h.le (show c ∈ Iic c from le_rfl) h)
  · exact hc.symm.trans_lt (hr (show c ∈ Ici c from le_rfl) h.le h)

/-- Redefining the peak of a downward parabola creates a strict minimum. -/
theorem exercise198 : IsLocalMin (fun x : ℝ => if x = 0 then -1 else -x^2) 0 := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1)] with x hx
  by_cases h : x = 0
  · simp [h]
  · simp only [if_pos rfl,if_neg h,if_true]
    nlinarith [mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)]

theorem exercise199 (x : ℝ) : -x^2-1 < 0 := by nlinarith [sq_nonneg x]

theorem exercise200 (a b c x : ℝ) :
    HasDerivAt (fun u : ℝ => a*u^2+b*u+c) (2*a*x+b) (x) := by
  apply (dadd (dadd (dmul (hasDerivAt_const x (a : ℝ)) (dpow (hasDerivAt_id' x) 2)) (dmul (hasDerivAt_const x (b : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (c : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise200Second (a b c x : ℝ) :
    HasDerivAt (fun u : ℝ => 2*a*u+b) (2*a) (x) := by
  apply (dadd (dmul (dmul (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_const x (a : ℝ))) (hasDerivAt_id' x)) (hasDerivAt_const x (b : ℝ))).congr_deriv
  norm_num <;> ring


/-! Graphs 201–210. The hypotheses record the signs read from the plotted derivative.
Weak inequalities allow an isolated tangency to the axis. Endpoints are included
when the graph is continuous there. -/

theorem rising {f : ℝ → ℝ} {a b : ℝ} (hf : Differentiable ℝ f)
    (h : ∀ x ∈ Ioo a b, 0 ≤ deriv f x) : MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hf.continuous.continuousOn hf.differentiableOn
  rwa [interior_Icc]

theorem falling {f : ℝ → ℝ} {a b : ℝ} (hf : Differentiable ℝ f)
    (h : ∀ x ∈ Ioo a b, deriv f x ≤ 0) : AntitoneOn f (Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hf.continuous.continuousOn hf.differentiableOn
  rwa [interior_Icc]

theorem peak {f : ℝ → ℝ} {a b c : ℝ} (h : a < c) (k : c < b)
    (l : MonotoneOn f (Icc a c)) (r : AntitoneOn f (Icc c b)) : IsLocalMax f c := by
  filter_upwards [Ioo_mem_nhds h k] with x hx
  rcases le_total x c with e|e
  · exact l ⟨hx.1.le,e⟩ ⟨h.le,le_rfl⟩ e
  · exact r ⟨le_rfl,k.le⟩ ⟨e,hx.2.le⟩ e

theorem valley {f : ℝ → ℝ} {a b c : ℝ} (h : a < c) (k : c < b)
    (l : AntitoneOn f (Icc a c)) (r : MonotoneOn f (Icc c b)) : IsLocalMin f c := by
  filter_upwards [Ioo_mem_nhds h k] with x hx
  rcases le_total x c with e|e
  · exact l ⟨hx.1.le,e⟩ ⟨h.le,le_rfl⟩ e
  · exact r ⟨le_rfl,k.le⟩ ⟨e,hx.2.le⟩ e

theorem exercise201 (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (h0 : ∀ x ∈ Ioo (-5) (-2), deriv f x ≤ 0)
    (h1 : ∀ x ∈ Ioo (-2) (-1), 0 ≤ deriv f x)
    (h2 : ∀ x ∈ Ioo (-1) (2), deriv f x ≤ 0)
    (h3 : ∀ x ∈ Ioo (2) (5), 0 ≤ deriv f x) :
    AntitoneOn f (Icc (-5) (-2)) ∧
    MonotoneOn f (Icc (-2) (-1)) ∧
    IsLocalMin f (-2) ∧
    AntitoneOn f (Icc (-1) (2)) ∧
    IsLocalMax f (-1) ∧
    MonotoneOn f (Icc (2) (5)) ∧
    IsLocalMin f (2) := by
  have l0 := falling hf h0
  have l1 := rising hf h1
  have l2 := falling hf h2
  have l3 := rising hf h3
  exact ⟨l0, l1, valley (by norm_num) (by norm_num) l0 l1, l2, peak (by norm_num) (by norm_num) l1 l2, l3, valley (by norm_num) (by norm_num) l2 l3⟩

theorem exercise202 (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (h0 : ∀ x ∈ Ioo (-5) (-2), deriv f x ≤ 0)
    (h1 : ∀ x ∈ Ioo (-2) (0), 0 ≤ deriv f x)
    (h2 : ∀ x ∈ Ioo (0) (1), deriv f x ≤ 0)
    (h3 : ∀ x ∈ Ioo (1) (5), 0 ≤ deriv f x) :
    AntitoneOn f (Icc (-5) (-2)) ∧
    MonotoneOn f (Icc (-2) (0)) ∧
    IsLocalMin f (-2) ∧
    AntitoneOn f (Icc (0) (1)) ∧
    IsLocalMax f (0) ∧
    MonotoneOn f (Icc (1) (5)) ∧
    IsLocalMin f (1) := by
  have l0 := falling hf h0
  have l1 := rising hf h1
  have l2 := falling hf h2
  have l3 := rising hf h3
  exact ⟨l0, l1, valley (by norm_num) (by norm_num) l0 l1, l2, peak (by norm_num) (by norm_num) l1 l2, l3, valley (by norm_num) (by norm_num) l2 l3⟩

theorem exercise203 (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (h0 : ∀ x ∈ Ioo (-2) (1), deriv f x ≤ 0)
    (h1 : ∀ x ∈ Ioo (1) (2), 0 ≤ deriv f x) :
    AntitoneOn f (Icc (-2) (1)) ∧
    MonotoneOn f (Icc (1) (2)) ∧
    IsLocalMin f (1) := by
  have l0 := falling hf h0
  have l1 := rising hf h1
  exact ⟨l0, l1, valley (by norm_num) (by norm_num) l0 l1⟩

theorem exercise204 (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (h0 : ∀ x ∈ Ioo (-2) (0), 0 ≤ deriv f x)
    (h1 : ∀ x ∈ Ioo (0) (2), 0 ≤ deriv f x) :
    MonotoneOn f (Icc (-2) (0)) ∧
    MonotoneOn f (Icc (0) (2)) := by
  have l0 := rising hf h0
  have l1 := rising hf h1
  exact ⟨l0, l1⟩

theorem exercise205 (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (h0 : ∀ x ∈ Ioo (-2) (-1), deriv f x ≤ 0)
    (h1 : ∀ x ∈ Ioo (-1) (1), 0 ≤ deriv f x)
    (h2 : ∀ x ∈ Ioo (1) (2), deriv f x ≤ 0) :
    AntitoneOn f (Icc (-2) (-1)) ∧
    MonotoneOn f (Icc (-1) (1)) ∧
    IsLocalMin f (-1) ∧
    AntitoneOn f (Icc (1) (2)) ∧
    IsLocalMax f (1) := by
  have l0 := falling hf h0
  have l1 := rising hf h1
  have l2 := falling hf h2
  exact ⟨l0, l1, valley (by norm_num) (by norm_num) l0 l1, l2, peak (by norm_num) (by norm_num) l1 l2⟩

theorem exercise206 (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (h0 : ∀ x ∈ Ioo (-2) (-1), deriv f x ≤ 0)
    (h1 : ∀ x ∈ Ioo (-1) (1), 0 ≤ deriv f x) :
    AntitoneOn f (Icc (-2) (-1)) ∧
    MonotoneOn f (Icc (-1) (1)) ∧
    IsLocalMin f (-1) := by
  have l0 := falling hf h0
  have l1 := rising hf h1
  exact ⟨l0, l1, valley (by norm_num) (by norm_num) l0 l1⟩

theorem exercise207 (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (h0 : ∀ x ∈ Ioo (-2) (-1), 0 ≤ deriv f x)
    (h1 : ∀ x ∈ Ioo (-1) (0), deriv f x ≤ 0)
    (h2 : ∀ x ∈ Ioo (0) (1), 0 ≤ deriv f x)
    (h3 : ∀ x ∈ Ioo (1) (2), deriv f x ≤ 0) :
    MonotoneOn f (Icc (-2) (-1)) ∧
    AntitoneOn f (Icc (-1) (0)) ∧
    IsLocalMax f (-1) ∧
    MonotoneOn f (Icc (0) (1)) ∧
    IsLocalMin f (0) ∧
    AntitoneOn f (Icc (1) (2)) ∧
    IsLocalMax f (1) := by
  have l0 := rising hf h0
  have l1 := falling hf h1
  have l2 := rising hf h2
  have l3 := falling hf h3
  exact ⟨l0, l1, peak (by norm_num) (by norm_num) l0 l1, l2, valley (by norm_num) (by norm_num) l1 l2, l3, peak (by norm_num) (by norm_num) l2 l3⟩

theorem exercise208 (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (h0 : ∀ x ∈ Ioo (-2) (2), 0 ≤ deriv f x) :
    MonotoneOn f (Icc (-2) (2)) := by
  have l0 := rising hf h0
  exact l0

theorem exercise209 (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (h0 : ∀ x ∈ Ioo (-1) (0), deriv f x ≤ 0)
    (h1 : ∀ x ∈ Ioo (0) (1), 0 ≤ deriv f x) :
    AntitoneOn f (Icc (-1) (0)) ∧
    MonotoneOn f (Icc (0) (1)) ∧
    IsLocalMin f (0) := by
  have l0 := falling hf h0
  have l1 := rising hf h1
  exact ⟨l0, l1, valley (by norm_num) (by norm_num) l0 l1⟩

theorem exercise210 (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (h0 : ∀ x ∈ Ioo (-1.5) (-1), deriv f x ≤ 0)
    (h1 : ∀ x ∈ Ioo (-1) (1.5), 0 ≤ deriv f x) :
    AntitoneOn f (Icc (-1.5) (-1)) ∧
    MonotoneOn f (Icc (-1) (1.5)) ∧
    IsLocalMin f (-1) := by
  have l0 := falling hf h0
  have l1 := rising hf h1
  exact ⟨l0, l1, valley (by norm_num) (by norm_num) l0 l1⟩

/-- The tangent and secant slopes bound one another on a concave-up interval. -/
def CurvesUp (f : ℝ → ℝ) (a b : ℝ) :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y →
    deriv f x ≤ (f y-f x)/(y-x) ∧ (f y-f x)/(y-x) ≤ deriv f y

def CurvesDown (f : ℝ → ℝ) (a b : ℝ) :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y →
    deriv f y ≤ (f y-f x)/(y-x) ∧ (f y-f x)/(y-x) ≤ deriv f x

theorem upChart {a b : ℝ} {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h : MonotoneOn (deriv f) (Icc a b)) : CurvesUp f a b := by
  intro x hx y hy hxy
  obtain ⟨c,hc,e⟩ := law5 hxy hf.continuous.continuousOn hf.differentiableOn
  have hm : c ∈ Icc a b := ⟨hx.1.trans hc.1.le,hc.2.le.trans hy.2⟩
  rw [← e]
  exact ⟨h hx hm hc.1.le,h hm hy hc.2.le⟩

theorem downChart {a b : ℝ} {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h : AntitoneOn (deriv f) (Icc a b)) : CurvesDown f a b := by
  intro x hx y hy hxy
  obtain ⟨c,hc,e⟩ := law5 hxy hf.continuous.continuousOn hf.differentiableOn
  have hm : c ∈ Icc a b := ⟨hx.1.trans hc.1.le,hc.2.le.trans hy.2⟩
  rw [← e]
  exact ⟨h hm hy hc.2.le,h hx hm hc.1.le⟩

theorem exercise211 (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (h0 : MonotoneOn (deriv f) (Icc (-1) (1))) :
    CurvesUp f (-1) (1) :=
  upChart hf h0

theorem exercise212 (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (h0 : AntitoneOn (deriv f) (Icc (-2) (0)))
    (h1 : MonotoneOn (deriv f) (Icc (0) (2))) :
    CurvesDown f (-2) (0) ∧
    CurvesUp f (0) (2) :=
  ⟨downChart hf h0, upChart hf h1⟩

theorem exercise213 (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (h0 : MonotoneOn (deriv f) (Icc (-1) (1))) :
    CurvesUp f (-1) (1) :=
  upChart hf h0

theorem exercise214 (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (h0 : MonotoneOn (deriv f) (Icc (-1) (0)))
    (h1 : AntitoneOn (deriv f) (Icc (0) (1)))
    (h2 : MonotoneOn (deriv f) (Icc (1) (1.5))) :
    CurvesUp f (-1) (0) ∧
    CurvesDown f (0) (1) ∧
    CurvesUp f (1) (1.5) :=
  ⟨upChart hf h0, downChart hf h1, upChart hf h2⟩

theorem exercise215 (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (h0 : MonotoneOn (deriv f) (Icc (-2) (0)))
    (h1 : AntitoneOn (deriv f) (Icc (0) (1)))
    (h2 : MonotoneOn (deriv f) (Icc (1) (2))) :
    CurvesUp f (-2) (0) ∧
    CurvesDown f (0) (1) ∧
    CurvesUp f (1) (2) :=
  ⟨upChart hf h0, downChart hf h1, upChart hf h2⟩


/-- Three affine pieces, joined at 0 and 1, for the positive increasing–flat–increasing graph. -/
theorem exercise216 (x : ℝ) (hx : -3 ≤ x) :
    0 < (if x < 0 then x+4 else if x < 1 then 4 else x+3) := by
  split_ifs <;> linarith

/-- Two downward arcs centered at -1 and 3. Switch branches at the discontinuity at 2. -/
theorem exercise217 (x : ℝ) :
    (x < -1 → 0 < -2*(x+1)) ∧ (-1 < x → -2*(x+1) < 0) ∧
    (x < 3 → 0 < -2*(x-3)) ∧ ((-2:ℝ) < 0) := by
  refine ⟨?_,?_,?_,by norm_num⟩ <;> intro h <;> linarith

/-- Join (x+2)², 2−x² and (x−2)² at ±1. The joins match in value and slope. -/
theorem exercise218 :
    ((-1:ℝ)+2)^2 = 2-(-1)^2 ∧ ((1:ℝ)-2)^2 = 2-1^2 ∧
    2*((-1:ℝ)+2) = -2*(-1) ∧ 2*((1:ℝ)-2) = -2*1 := by norm_num

theorem exercise219 :
    let f : ℝ → ℝ := fun x => if x = 1 then -1 else if x = 2 then 1 else 0
    IsLocalMin f 1 ∧ IsLocalMax f 2 := by
  intro f
  constructor
  · filter_upwards with x
    simp [f]
    <;> split_ifs <;> norm_num
  · filter_upwards with x
    simp [f]
    <;> split_ifs <;> norm_num

/-- Two isolated peaks above the strictly positive parabola on the requested domain. -/
theorem exercise220 (x : ℝ) (hx : x ∈ Icc (-3:ℝ) 3) :
    let f : ℝ → ℝ := fun t => if t^2 = 1 then 11 else t^2+1
    0 < f x ∧ f x ≤ f 1 ∧ f x ≤ f (-1) := by
  dsimp
  have he : x^2 ≤ 9 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
  have h1 : (1:ℝ)^2 = 1 := by norm_num
  have h2 : (-1:ℝ)^2 = 1 := by norm_num
  simp only [h1,h2,if_true,if_pos rfl]
  by_cases h : x^2 = 1
  · norm_num [h]
  · simp only [if_neg h]
    exact ⟨by positivity,by linarith,by linarith⟩

/-! Each pair below gives the exact slope and its derivative. Factored
expressions expose the sign changes, including stationary inflections. -/

theorem exercise221 (x : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.sin u)+(Real.sin u)^3) ((Real.cos x)*(1+3*(Real.sin x)^2)) (x) := by
  apply (dadd (Real.hasDerivAt_sin x) (dpow (Real.hasDerivAt_sin x) 3)).congr_deriv
  have hs := congrArg (fun z : ℝ => z*Real.sin x) (Real.sin_sq_add_cos_sq x)
  norm_num <;> nlinarith [hs]

theorem exercise221Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.cos u)*(1+3*(Real.sin u)^2)) ((Real.sin x)*(5-9*(Real.sin x)^2)) (x) := by
  apply (dmul (Real.hasDerivAt_cos x) (dadd (hasDerivAt_const x (1 : ℝ)) (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (Real.hasDerivAt_sin x) 2)))).congr_deriv
  have hs := congrArg (fun z : ℝ => z*Real.sin x) (Real.sin_sq_add_cos_sq x)
  norm_num <;> nlinarith [hs]

theorem exercise222 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2+(Real.cos u)) (2*x-(Real.sin x)) (x) := by
  apply (dadd (dpow (hasDerivAt_id' x) 2) (Real.hasDerivAt_cos x)).congr_deriv
  norm_num <;> ring

theorem exercise222Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => 2*u-(Real.sin u)) (2-(Real.cos x)) (x) := by
  apply (dsub (dmul (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x)) (Real.hasDerivAt_sin x)).congr_deriv
  norm_num <;> ring

theorem exercise223 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3-4*u^2+u+2) (3*x^2-8*x+1) (x) := by
  apply (dadd (dadd (dsub (dpow (hasDerivAt_id' x) 3) (dmul (hasDerivAt_const x (4 : ℝ)) (dpow (hasDerivAt_id' x) 2))) (hasDerivAt_id' x)) (hasDerivAt_const x (2 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise223Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*u^2-8*u+1) (6*x-8) (x) := by
  apply (dadd (dsub (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (dmul (hasDerivAt_const x (8 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (1 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise224 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2-6*u) (2*(x-3)) (x) := by
  apply (dsub (dpow (hasDerivAt_id' x) 2) (dmul (hasDerivAt_const x (6 : ℝ)) (hasDerivAt_id' x))).congr_deriv
  norm_num <;> ring

theorem exercise224Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => 2*(u-3)) (2) (x) := by
  apply (dmul (hasDerivAt_const x (2 : ℝ)) (dsub (hasDerivAt_id' x) (hasDerivAt_const x (3 : ℝ)))).congr_deriv
  norm_num <;> ring

theorem exercise225 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3-6*u^2) (3*x*(x-4)) (x) := by
  apply (dsub (dpow (hasDerivAt_id' x) 3) (dmul (hasDerivAt_const x (6 : ℝ)) (dpow (hasDerivAt_id' x) 2))).congr_deriv
  norm_num <;> ring

theorem exercise225Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*u*(u-4)) (6*(x-2)) (x) := by
  apply (dmul (dmul (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x)) (dsub (hasDerivAt_id' x) (hasDerivAt_const x (4 : ℝ)))).congr_deriv
  norm_num <;> ring

theorem exercise226 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^4-6*u^3) (2*x^2*(2*x-9)) (x) := by
  apply (dsub (dpow (hasDerivAt_id' x) 4) (dmul (hasDerivAt_const x (6 : ℝ)) (dpow (hasDerivAt_id' x) 3))).congr_deriv
  norm_num <;> ring

theorem exercise226Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => 2*u^2*(2*u-9)) (12*x*(x-3)) (x) := by
  apply (dmul (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (dsub (dmul (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (9 : ℝ)))).congr_deriv
  norm_num <;> ring

theorem exercise227 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^11-6*u^10) (x^9*(11*x-60)) (x) := by
  apply (dsub (dpow (hasDerivAt_id' x) 11) (dmul (hasDerivAt_const x (6 : ℝ)) (dpow (hasDerivAt_id' x) 10))).congr_deriv
  norm_num <;> ring

theorem exercise227Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^9*(11*u-60)) (10*x^8*(11*x-54)) (x) := by
  apply (dmul (dpow (hasDerivAt_id' x) 9) (dsub (dmul (hasDerivAt_const x (11 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (60 : ℝ)))).congr_deriv
  norm_num <;> ring

theorem exercise228 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u+u^2-u^3) ((1-x)*(3*x+1)) (x) := by
  apply (dsub (dadd (hasDerivAt_id' x) (dpow (hasDerivAt_id' x) 2)) (dpow (hasDerivAt_id' x) 3)).congr_deriv
  norm_num <;> ring

theorem exercise228Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => (1-u)*(3*u+1)) (2-6*x) (x) := by
  apply (dmul (dsub (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_id' x)) (dadd (dmul (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (1 : ℝ)))).congr_deriv
  norm_num <;> ring

theorem exercise229 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2+u+1) (2*x+1) (x) := by
  apply (dadd (dadd (dpow (hasDerivAt_id' x) 2) (hasDerivAt_id' x)) (hasDerivAt_const x (1 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise229Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => 2*u+1) (2) (x) := by
  apply (dadd (dmul (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (1 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise230 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3+u^4) (x^2*(3+4*x)) (x) := by
  apply (dadd (dpow (hasDerivAt_id' x) 3) (dpow (hasDerivAt_id' x) 4)).congr_deriv
  norm_num <;> ring

theorem exercise230Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2*(3+4*u)) (6*x*(1+2*x)) (x) := by
  apply (dmul (dpow (hasDerivAt_id' x) 2) (dadd (hasDerivAt_const x (3 : ℝ)) (dmul (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_id' x)))).congr_deriv
  norm_num <;> ring


theorem exercise231 (x : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.sin (π*u))-(Real.cos (π*u))) (π*((Real.cos (π*x))+(Real.sin (π*x)))) (x) := by
  apply (dsub ((dmul (hasDerivAt_const x (π : ℝ)) (hasDerivAt_id' x)).sin) ((dmul (hasDerivAt_const x (π : ℝ)) (hasDerivAt_id' x)).cos)).congr_deriv
  norm_num <;> ring

theorem exercise231Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => π*((Real.cos (π*u))+(Real.sin (π*u)))) (π^2*((Real.cos (π*x))-(Real.sin (π*x)))) (x) := by
  apply (dmul (hasDerivAt_const x (π : ℝ)) (dadd ((dmul (hasDerivAt_const x (π : ℝ)) (hasDerivAt_id' x)).cos) ((dmul (hasDerivAt_const x (π : ℝ)) (hasDerivAt_id' x)).sin))).congr_deriv
  norm_num <;> ring

theorem exercise232 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u+(Real.sin (2*u))) (1+2*Real.cos (2*x)) (x) := by
  apply (dadd (hasDerivAt_id' x) ((dmul (hasDerivAt_const x (2:ℝ)) (hasDerivAt_id' x)).sin)).congr_deriv
  norm_num <;> ring

theorem exercise232Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => 1+2*(Real.cos (2*u))) (-4*Real.sin (2*x)) (x) := by
  apply (dadd (hasDerivAt_const x (1 : ℝ)) (dmul (hasDerivAt_const x (2 : ℝ)) ((dmul (hasDerivAt_const x (2:ℝ)) (hasDerivAt_id' x)).cos))).congr_deriv
  norm_num <;> ring

theorem exercise233 (x : ℝ) (hx : Real.cos x ≠ 0) :
    HasDerivAt (fun u : ℝ => (Real.sin u)+(Real.tan u)) ((Real.cos x)+1/(Real.cos x)^2) (x) := by
  apply (dadd (Real.hasDerivAt_sin x) (Real.hasDerivAt_tan hx)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise233Second (x : ℝ) (hx : Real.cos x ≠ 0) :
    HasDerivAt (fun u : ℝ => (Real.cos u)+1/(Real.cos u)^2) (0-(Real.sin x)+2*(Real.sin x)/(Real.cos x)^3) (x) := by
  apply (dadd (Real.hasDerivAt_cos x) (ddiv (hasDerivAt_const x (1 : ℝ)) (dpow (Real.hasDerivAt_cos x) 2) (by exact pow_ne_zero _ hx))).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise234 (x : ℝ) :
    HasDerivAt (fun u : ℝ => (u-2)^2*(u-4)^2) (4*(x-2)*(x-3)*(x-4)) (x) := by
  apply (dmul (dpow (dsub (hasDerivAt_id' x) (hasDerivAt_const x (2 : ℝ))) 2) (dpow (dsub (hasDerivAt_id' x) (hasDerivAt_const x (4 : ℝ))) 2)).congr_deriv
  norm_num <;> ring

theorem exercise234Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => 4*(u-2)*(u-3)*(u-4)) (12*(x-3)^2-4) (x) := by
  apply (dmul (dmul (dmul (hasDerivAt_const x (4 : ℝ)) (dsub (hasDerivAt_id' x) (hasDerivAt_const x (2 : ℝ)))) (dsub (hasDerivAt_id' x) (hasDerivAt_const x (3 : ℝ)))) (dsub (hasDerivAt_id' x) (hasDerivAt_const x (4 : ℝ)))).congr_deriv
  norm_num <;> ring

theorem exercise235 (x : ℝ) (hx : 1-x ≠ 0) :
    HasDerivAt (fun u : ℝ => 1/(1-u)) (1/(1-x)^2) (x) := by
  apply (ddiv (hasDerivAt_const x (1 : ℝ)) (dsub (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_id' x)) (by first | exact hx | exact pow_ne_zero _ hx)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise235Second (x : ℝ) (hx : 1-x ≠ 0) :
    HasDerivAt (fun u : ℝ => 1/(1-u)^2) (2/(1-x)^3) (x) := by
  apply (ddiv (hasDerivAt_const x (1 : ℝ)) (dpow (dsub (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_id' x)) 2) (by first | exact hx | exact pow_ne_zero _ hx)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise236 (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ => (Real.sin u)/u) ((x*(Real.cos x)-(Real.sin x))/x^2) (x) := by
  apply (ddiv (Real.hasDerivAt_sin x) (hasDerivAt_id' x) (by first | exact hx | exact pow_ne_zero _ hx)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise236Second (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ => (u*(Real.cos u)-(Real.sin u))/u^2) (((2-x^2)*(Real.sin x)-2*x*(Real.cos x))/x^3) (x) := by
  apply (ddiv (dsub (dmul (hasDerivAt_id' x) (Real.hasDerivAt_cos x)) (Real.hasDerivAt_sin x)) (dpow (hasDerivAt_id' x) 2) (by first | exact hx | exact pow_ne_zero _ hx)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise237 (x : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.sin u)*(Real.exp u)) ((Real.exp x)*((Real.sin x)+(Real.cos x))) (x) := by
  apply (dmul (Real.hasDerivAt_sin x) (Real.hasDerivAt_exp x)).congr_deriv
  norm_num <;> ring

theorem exercise237Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.exp u)*((Real.sin u)+(Real.cos u))) (2*(Real.exp x)*(Real.cos x)) (x) := by
  apply (dmul (Real.hasDerivAt_exp x) (dadd (Real.hasDerivAt_sin x) (Real.hasDerivAt_cos x))).congr_deriv
  norm_num <;> ring

theorem exercise238 (x : ℝ) (hx : x ≠ 0) (hw : Real.sqrt x ≠ 0) :
    HasDerivAt (fun u : ℝ => (Real.log u)*(Real.sqrt u)) ((Real.sqrt x)/x+(Real.log x)/(2*(Real.sqrt x))) (x) := by
  apply (dmul (Real.hasDerivAt_log hx) (Real.hasDerivAt_sqrt hx)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise238Second (x : ℝ) (hx : x ≠ 0) (hw : Real.sqrt x ≠ 0) :
    HasDerivAt (fun u : ℝ => (Real.sqrt u)/u+(Real.log u)/(2*(Real.sqrt u))) (1/(2*(Real.sqrt x)*x)-(Real.sqrt x)/x^2+1/(2*x*(Real.sqrt x))-(Real.log x)/(4*(Real.sqrt x)^3)) (x) := by
  apply (dadd (ddiv (Real.hasDerivAt_sqrt hx) (hasDerivAt_id' x) (by first | positivity | exact hx | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) hw)) (ddiv (Real.hasDerivAt_log hx) (dmul (hasDerivAt_const x (2 : ℝ)) (Real.hasDerivAt_sqrt hx)) (by first | positivity | exact hx | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) hw))).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise239 (x : ℝ) (hx : x ≠ 0) (hw : Real.sqrt x ≠ 0) :
    HasDerivAt (fun u : ℝ => 1/4*(Real.sqrt u)+1/u) (1/(8*(Real.sqrt x))-1/x^2) (x) := by
  apply (dadd (dmul (ddiv (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_const x (4 : ℝ)) (by first | positivity | exact hx | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) hw)) (Real.hasDerivAt_sqrt hx)) (ddiv (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_id' x) (by first | positivity | exact hx | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) hw))).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise239Second (x : ℝ) (hx : x ≠ 0) (hw : Real.sqrt x ≠ 0) :
    HasDerivAt (fun u : ℝ => 1/(8*(Real.sqrt u))-1/u^2) (2/x^3-1/(16*(Real.sqrt x)^3)) (x) := by
  apply (dsub (ddiv (hasDerivAt_const x (1 : ℝ)) (dmul (hasDerivAt_const x (8 : ℝ)) (Real.hasDerivAt_sqrt hx)) (by first | positivity | exact hx | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) hw)) (ddiv (hasDerivAt_const x (1 : ℝ)) (dpow (hasDerivAt_id' x) 2) (by first | positivity | exact hx | exact pow_ne_zero _ hx | exact mul_ne_zero (by norm_num) hw))).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise240 (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ => (Real.exp u)/u) ((Real.exp x)*(x-1)/x^2) (x) := by
  apply (ddiv (Real.hasDerivAt_exp x) (hasDerivAt_id' x) (by first | exact hx | exact pow_ne_zero _ hx)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise240Second (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ => (Real.exp u)*(u-1)/u^2) ((Real.exp x)*((x-1)^2+1)/x^3) (x) := by
  apply (ddiv (dmul (Real.hasDerivAt_exp x) (dsub (hasDerivAt_id' x) (hasDerivAt_const x (1 : ℝ)))) (dpow (hasDerivAt_id' x) 2) (by first | exact hx | exact pow_ne_zero _ hx)).congr_deriv
  norm_num <;> field_simp <;> ring


theorem exercise241 (p : ℝ → ℝ) (t : ℝ) (g : 0 < deriv p t)
    (s : deriv (deriv p) t < 0) : 0 < deriv p t - deriv (deriv p) t := by linarith

theorem exercise242 (bike car : ℝ → ℝ) (t : ℝ)
    (hb : Differentiable ℝ bike) (hc : Differentiable ℝ car)
    (hb' : Differentiable ℝ (deriv bike)) (hc' : Differentiable ℝ (deriv car))
    (hv : deriv bike t < deriv car t) (ha : deriv (deriv car) t < deriv (deriv bike) t) :
    deriv (fun u => bike u-car u) t < 0 ∧ 0 < deriv (deriv (fun u => bike u-car u)) t := by
  have he : deriv (fun u => bike u-car u) = fun u => deriv bike u - deriv car u :=
    funext fun u => (dsub (hb u).hasDerivAt (hc u).hasDerivAt).deriv
  rw [he,(dsub (hb' t).hasDerivAt (hc' t).hasDerivAt).deriv]
  exact ⟨sub_neg.mpr hv,sub_pos.mpr ha⟩

theorem exercise243 (altitude : ℝ → ℝ) (t : ℝ) (hg : altitude t = 0)
    (hn : ∀ x, 0 ≤ altitude x) : deriv altitude t = 0 := by
  have hm : IsLocalMin altitude t := by
    filter_upwards with x
    exact hg.trans_le (hn x)
  exact hm.deriv_eq_zero

theorem exercise244 (price : ℝ → ℝ) (t : ℝ) (h : IsLocalMax price t) :
    deriv price t = 0 := h.deriv_eq_zero

theorem exercise245 (gdp : ℝ → ℝ) (h : ∀ t, 0 < deriv (deriv gdp) t) :
    StrictMono (deriv gdp) := strictMono_of_deriv_pos h

/-- A cubic with the prescribed stationary points and no zero in [1,3]. -/
theorem exercise246 (x : ℝ) (hx : x ∈ Icc (1:ℝ) 3) : 0 < x^3-6*x^2+9*x+1 := by
  nlinarith [mul_nonneg (show 0 ≤ x by linarith [hx.1]) (sq_nonneg (x-3))]

theorem exercise247 (f : ℝ → ℝ) (hc : Continuous (deriv f))
    (h₁ : deriv f 1 = 0) (h₃ : deriv f 3 = 0) :
    ∃ c ∈ Ioo (1:ℝ) 3, deriv (deriv f) c = 0 :=
  exists_deriv_eq_zero (by norm_num) hc.continuousOn (h₁.trans h₃.symm)

/-- The shifted cubic x³−6x²+9x+1 takes larger values than at 3. -/
theorem exercise248 : (3:ℝ)^3-6*3^2+9*3+1 < 1^3-6*1^2+9*1+1 := by norm_num

theorem exercise249 (a b : ℝ) (ha : a ≠ 0) :
    ∃! x : ℝ, 6*a*x+2*b = 0 := by
  refine ⟨-b/(3*a),by field_simp; ring,?_⟩
  intro x hx
  rw [eq_div_iff (by positivity : 3*a ≠ 0)]
  linarith

theorem exercise250 (x : ℝ) : x^3-6*x^2+9*x+1 = 0 → x < 0 := by
  intro h
  by_contra! hx
  nlinarith [mul_nonneg hx (sq_nonneg (x-3))]

theorem exercise246Cubic (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3-6*u^2+9*u+1) (3*(x-1)*(x-3)) (x) := by
  apply (dadd (dadd (dsub (dpow (hasDerivAt_id' x) 3) (dmul (hasDerivAt_const x (6 : ℝ)) (dpow (hasDerivAt_id' x) 2))) (dmul (hasDerivAt_const x (9 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (1 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise246CubicSecond (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*(u-1)*(u-3)) (6*(x-2)) (x) := by
  apply (dmul (dmul (hasDerivAt_const x (3 : ℝ)) (dsub (hasDerivAt_id' x) (hasDerivAt_const x (1 : ℝ)))) (dsub (hasDerivAt_id' x) (hasDerivAt_const x (3 : ℝ)))).congr_deriv
  norm_num <;> ring


/-! ### Limits at infinity
Use the coordinate t = 1/x. A function continuous at t = 0 provides a
limit at either end, even when the displayed expression has finite poles.
-/

def EndFilter (l : Filter ℝ) : Prop := l = atTop ∨ l = atBot

theorem inverseLimit {l : Filter ℝ} (hl : EndFilter l) :
    Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0) := by
  rcases hl with rfl|rfl
  · exact tendsto_inv_atTop_zero
  · exact tendsto_inv_atBot_zero

theorem awayFromZero {l : Filter ℝ} (hl : EndFilter l) :
    ∀ᶠ x in l, x ≠ 0 := by
  rcases hl with rfl|rfl
  · exact (eventually_gt_atTop (0:ℝ)).mono fun _ h => h.ne'
  · exact (eventually_lt_atBot (0:ℝ)).mono fun _ h => h.ne

theorem viaInverse {l : Filter ℝ} (hl : EndFilter l) {f : ℝ → ℝ} {a : ℝ}
    (g : ℝ → ℝ) (hc : ContinuousAt g 0) (he : g 0 = a)
    (h : ∀ᶠ x in l, g x⁻¹ = f x) : Tendsto f l (𝓝 a) := by
  rw [← he]
  exact (hc.tendsto.comp (inverseLimit hl)).congr' h

theorem scaledFraction {p q r s k : ℝ} (hk : k ≠ 0)
    (hp : r*k = p) (hq : s*k = q) : r/s = p/q := by
  rw [← hp, ← hq, mul_div_mul_right _ _ hk]

theorem example21 (l : Filter ℝ) (hl : EndFilter l) :
    Tendsto (fun x : ℝ => 5-2/x^2) l (𝓝 5) := by
  apply viaInverse hl (fun t => 5-2*t^2) (by fun_prop) (by norm_num)
  filter_upwards with x
  simp [div_eq_mul_inv]

theorem example21B (l : Filter ℝ) (hl : EndFilter l) :
    Tendsto (fun x : ℝ => Real.sin x/x) l (𝓝 0) := by
  have hh := (inverseLimit hl).abs
  rw [abs_zero] at hh
  have hn := hh.neg
  rw [neg_zero] at hn
  have hb (x : ℝ) : |Real.sin x/x| ≤ |x⁻¹| := by
    rw [div_eq_mul_inv,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hn hh
    (fun x => (abs_le.mp (hb x)).1) (fun x => (abs_le.mp (hb x)).2)

theorem example21C :
    Tendsto Real.arctan atTop (𝓝 (π/2)) ∧ Tendsto Real.arctan atBot (𝓝 (-(π/2))) :=
  ⟨Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds,
    Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds⟩

theorem checkpoint20 (l : Filter ℝ) (hl : EndFilter l) :
    Tendsto (fun x : ℝ => 3 + 4/x) l (𝓝 3) := by
  apply viaInverse hl (fun t => 3+4*t) (by fun_prop) (by norm_num)
  filter_upwards with x
  rw [div_eq_mul_inv]

theorem example22 : Tendsto (fun x : ℝ => 2 + 1/x) atTop (𝓝 2) := by
  apply viaInverse (Or.inl rfl) (fun t => 2+t) (by fun_prop) (by norm_num)
  filter_upwards with x
  rw [one_div]

theorem checkpoint21 : Tendsto (fun x : ℝ => 3 - 1/x^2) atTop (𝓝 3) := by
  apply viaInverse (Or.inl rfl) (fun t => 3-t^2) (by fun_prop) (by norm_num)
  filter_upwards with x
  simp [one_div]


theorem example23 : Tendsto (fun x : ℝ => x^3) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (M)] with x hx hM
  have h : 1 ≤ x := by linarith
  have h₂ : x ≤ x^2 := by nlinarith
  have h₃ : x ≤ x^3 := by nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ x by linarith)]
  have h₄ : x ≤ x^4 := by nlinarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ x by linarith)]
  nlinarith

theorem checkpoint22 : Tendsto (fun x : ℝ => 3*x^2) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (M)] with x hx hM
  have h : 1 ≤ x := by linarith
  have h₂ : x ≤ x^2 := by nlinarith
  have h₃ : x ≤ x^3 := by nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ x by linarith)]
  have h₄ : x ≤ x^4 := by nlinarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ x by linarith)]
  nlinarith

theorem example24 : Tendsto (fun x : ℝ => -5*x^3) atTop atBot := by
  apply tendsto_atBot.2
  intro M
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((-M))] with x hx hM
  have h : 1 ≤ x := by linarith
  have h₂ : x ≤ x^2 := by nlinarith
  have h₃ : x ≤ x^3 := by nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ x by linarith)]
  have h₄ : x ≤ x^4 := by nlinarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ x by linarith)]
  nlinarith

theorem example24Left : Tendsto (fun x : ℝ => -5*x^3) atBot atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_le_atBot ((-12) : ℝ), eventually_le_atBot (-M)] with x hx hM
  have h : 1 ≤ (-x) := by linarith
  have h₂ : (-x) ≤ (-x)^2 := by nlinarith
  have h₃ : (-x) ≤ (-x)^3 := by nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (-x) by linarith)]
  have h₄ : (-x) ≤ (-x)^4 := by nlinarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (-x) by linarith)]
  nlinarith

theorem example24B : Tendsto (fun x : ℝ => 2*x^4) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (M)] with x hx hM
  have h : 1 ≤ x := by linarith
  have h₂ : x ≤ x^2 := by nlinarith
  have h₃ : x ≤ x^3 := by nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ x by linarith)]
  have h₄ : x ≤ x^4 := by nlinarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ x by linarith)]
  nlinarith

theorem example24BLeft : Tendsto (fun x : ℝ => 2*x^4) atBot atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_le_atBot ((-12) : ℝ), eventually_le_atBot (-M)] with x hx hM
  have h : 1 ≤ (-x) := by linarith
  have h₂ : (-x) ≤ (-x)^2 := by nlinarith
  have h₃ : (-x) ≤ (-x)^3 := by nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (-x) by linarith)]
  have h₄ : (-x) ≤ (-x)^4 := by nlinarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (-x) by linarith)]
  nlinarith

theorem checkpoint23 : Tendsto (fun x : ℝ => -3*x^4) atTop atBot := by
  apply tendsto_atBot.2
  intro M
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((-M))] with x hx hM
  have h : 1 ≤ x := by linarith
  have h₂ : x ≤ x^2 := by nlinarith
  have h₃ : x ≤ x^3 := by nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ x by linarith)]
  have h₄ : x ≤ x^4 := by nlinarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ x by linarith)]
  nlinarith

theorem exercise291 : Tendsto (fun x : ℝ => x^2+10*x+25) atBot atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_le_atBot ((-12) : ℝ), eventually_le_atBot (-M)] with x hx hM
  have h : 1 ≤ (-x) := by linarith
  have h₂ : (-x) ≤ (-x)^2 := by nlinarith
  have h₃ : (-x) ≤ (-x)^3 := by nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (-x) by linarith)]
  have h₄ : (-x) ≤ (-x)^4 := by nlinarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (-x) by linarith)]
  nlinarith


theorem continuousQuotient (p q : ℝ → ℝ) (x : ℝ)
    (hp : ContinuousAt p x) (hq : ContinuousAt q x) (h : q x ≠ 0) :
    ContinuousAt (fun t => p t / q t) x := hp.div hq h

theorem example25 (l : Filter ℝ) (hl : EndFilter l) :
    Tendsto (fun x : ℝ => (3*x-1)/(2*x+5)) l (𝓝 (3/2)) := by
  apply viaInverse hl (fun t => (3-t)/(2+5*t))
    (continuousQuotient (fun t => (3-t)) (fun t => (2+5*t)) 0 (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
  filter_upwards [awayFromZero hl] with x hx
  apply scaledFraction (pow_ne_zero 1 hx) <;> field_simp <;> ring

theorem example25B (l : Filter ℝ) (hl : EndFilter l) :
    Tendsto (fun x : ℝ => (3*x^2+2*x)/(4*x^3-5*x+7)) l (𝓝 (0)) := by
  apply viaInverse hl (fun t => (3*t+2*t^2)/(4-5*t^2+7*t^3))
    (continuousQuotient (fun t => (3*t+2*t^2)) (fun t => (4-5*t^2+7*t^3)) 0 (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
  filter_upwards [awayFromZero hl] with x hx
  apply scaledFraction (pow_ne_zero 3 hx) <;> field_simp <;> ring

theorem example25CResidual (l : Filter ℝ) (hl : EndFilter l) :
    Tendsto (fun x : ℝ => (4)/(x+2)) l (𝓝 (0)) := by
  apply viaInverse hl (fun t => (4*t)/(1+2*t))
    (continuousQuotient (fun t => (4*t)) (fun t => (1+2*t)) 0 (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
  filter_upwards [awayFromZero hl] with x hx
  apply scaledFraction (pow_ne_zero 1 hx) <;> field_simp <;> ring

theorem checkpoint24 (l : Filter ℝ) (hl : EndFilter l) :
    Tendsto (fun x : ℝ => (3*x^2+2*x-1)/(5*x^2-4*x+7)) l (𝓝 (3/5)) := by
  apply viaInverse hl (fun t => (3+2*t-t^2)/(5-4*t+7*t^2))
    (continuousQuotient (fun t => (3+2*t-t^2)) (fun t => (5-4*t+7*t^2)) 0 (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
  filter_upwards [awayFromZero hl] with x hx
  apply scaledFraction (pow_ne_zero 2 hx) <;> field_simp <;> ring

theorem example29Limit (l : Filter ℝ) (hl : EndFilter l) :
    Tendsto (fun x : ℝ => (x^2)/(1-x^2)) l (𝓝 (-1)) := by
  apply viaInverse hl (fun t => (1)/(t^2-1))
    (continuousQuotient (fun t => (1)) (fun t => (t^2-1)) 0 (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
  filter_upwards [awayFromZero hl] with x hx
  apply scaledFraction (pow_ne_zero 2 hx) <;> field_simp <;> ring

theorem checkpoint28Limit (l : Filter ℝ) (hl : EndFilter l) :
    Tendsto (fun x : ℝ => (3*x+5)/(8+4*x)) l (𝓝 (3/4)) := by
  apply viaInverse hl (fun t => (3+5*t)/(8*t+4))
    (continuousQuotient (fun t => (3+5*t)) (fun t => (8*t+4)) 0 (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
  filter_upwards [awayFromZero hl] with x hx
  apply scaledFraction (pow_ne_zero 1 hx) <;> field_simp <;> ring

theorem checkpoint29Residual (l : Filter ℝ) (hl : EndFilter l) :
    Tendsto (fun x : ℝ => (4*x+1)/(2*x^2-4)) l (𝓝 (0)) := by
  apply viaInverse hl (fun t => (4*t+t^2)/(2-4*t^2))
    (continuousQuotient (fun t => (4*t+t^2)) (fun t => (2-4*t^2)) 0 (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
  filter_upwards [awayFromZero hl] with x hx
  apply scaledFraction (pow_ne_zero 2 hx) <;> field_simp <;> ring

theorem exercise261 :
    Tendsto (fun x : ℝ => (1)/(3*x+6)) atTop (𝓝 (0)) := by
  apply viaInverse (Or.inl rfl) (fun t => (t)/(3+6*t))
    (continuousQuotient (fun t => (t)) (fun t => (3+6*t)) 0 (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
  filter_upwards [awayFromZero (Or.inl rfl)] with x hx
  apply scaledFraction (pow_ne_zero 1 hx) <;> field_simp <;> ring

theorem exercise262 :
    Tendsto (fun x : ℝ => (2*x-5)/(4*x)) atTop (𝓝 (1/2)) := by
  apply viaInverse (Or.inl rfl) (fun t => (2-5*t)/(4))
    (continuousQuotient (fun t => (2-5*t)) (fun t => (4)) 0 (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
  filter_upwards [awayFromZero (Or.inl rfl)] with x hx
  apply scaledFraction (pow_ne_zero 1 hx) <;> field_simp <;> ring

theorem exercise265 :
    Tendsto (fun x : ℝ => (x^4-4*x^3+1)/(2-2*x^2-7*x^4)) atBot (𝓝 (-1/7)) := by
  apply viaInverse (Or.inr rfl) (fun t => (1-4*t+t^4)/(2*t^4-2*t^2-7))
    (continuousQuotient (fun t => (1-4*t+t^4)) (fun t => (2*t^4-2*t^2-7)) 0 (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
  filter_upwards [awayFromZero (Or.inr rfl)] with x hx
  apply scaledFraction (pow_ne_zero 4 hx) <;> field_simp <;> ring

theorem exercise272 (l : Filter ℝ) (hl : EndFilter l) :
    Tendsto (fun x : ℝ => (1)/(1-x^2)) l (𝓝 (0)) := by
  apply viaInverse hl (fun t => (t^2)/(t^2-1))
    (continuousQuotient (fun t => (t^2)) (fun t => (t^2-1)) 0 (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
  filter_upwards [awayFromZero hl] with x hx
  apply scaledFraction (pow_ne_zero 2 hx) <;> field_simp <;> ring


theorem exercise274 (l : Filter ℝ) (hl : EndFilter l) :
    Tendsto (fun x : ℝ => (x^2+3)/(x^2+1)) l (𝓝 (1)) := by
  apply viaInverse hl (fun t => (1+3*t^2)/(1+t^2))
    (continuousQuotient (fun t => (1+3*t^2)) (fun t => (1+t^2)) 0 (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
  filter_upwards [awayFromZero hl] with x hx
  apply scaledFraction (pow_ne_zero 2 hx) <;> field_simp <;> ring

theorem exercise279 (l : Filter ℝ) (hl : EndFilter l) :
    Tendsto (fun x : ℝ => (1)/(x^3+x^2)) l (𝓝 (0)) := by
  apply viaInverse hl (fun t => (t^3)/(1+t))
    (continuousQuotient (fun t => (t^3)) (fun t => (1+t)) 0 (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
  filter_upwards [awayFromZero hl] with x hx
  apply scaledFraction (pow_ne_zero 3 hx) <;> field_simp <;> ring

theorem exercise281 (l : Filter ℝ) (hl : EndFilter l) :
    Tendsto (fun x : ℝ => (x^3+1)/(x^3-1)) l (𝓝 (1)) := by
  apply viaInverse hl (fun t => (1+t^3)/(1-t^3))
    (continuousQuotient (fun t => (1+t^3)) (fun t => (1-t^3)) 0 (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
  filter_upwards [awayFromZero hl] with x hx
  apply scaledFraction (pow_ne_zero 3 hx) <;> field_simp <;> ring

theorem exercise289 (l : Filter ℝ) (hl : EndFilter l) :
    Tendsto (fun x : ℝ => (1)/(x+10)) l (𝓝 (0)) := by
  apply viaInverse hl (fun t => (t)/(1+10*t))
    (continuousQuotient (fun t => (t)) (fun t => (1+10*t)) 0 (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
  filter_upwards [awayFromZero hl] with x hx
  apply scaledFraction (pow_ne_zero 1 hx) <;> field_simp <;> ring

theorem exercise290 (l : Filter ℝ) (hl : EndFilter l) :
    Tendsto (fun x : ℝ => (x+1)/(x^2+7*x+6)) l (𝓝 (0)) := by
  apply viaInverse hl (fun t => (t+t^2)/(1+7*t+6*t^2))
    (continuousQuotient (fun t => (t+t^2)) (fun t => (1+7*t+6*t^2)) 0 (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
  filter_upwards [awayFromZero hl] with x hx
  apply scaledFraction (pow_ne_zero 2 hx) <;> field_simp <;> ring

theorem exercise292 :
    Tendsto (fun x : ℝ => (x+2)/(x^2+7*x+6)) atBot (𝓝 (0)) := by
  apply viaInverse (Or.inr rfl) (fun t => (t+2*t^2)/(1+7*t+6*t^2))
    (continuousQuotient (fun t => (t+2*t^2)) (fun t => (1+7*t+6*t^2)) 0 (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
  filter_upwards [awayFromZero (Or.inr rfl)] with x hx
  apply scaledFraction (pow_ne_zero 2 hx) <;> field_simp <;> ring

theorem exercise293 :
    Tendsto (fun x : ℝ => (3*x+2)/(x+5)) atTop (𝓝 (3)) := by
  apply viaInverse (Or.inl rfl) (fun t => (3+2*t)/(1+5*t))
    (continuousQuotient (fun t => (3+2*t)) (fun t => (1+5*t)) 0 (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
  filter_upwards [awayFromZero (Or.inl rfl)] with x hx
  apply scaledFraction (pow_ne_zero 1 hx) <;> field_simp <;> ring

theorem exercise296Limit (l : Filter ℝ) (hl : EndFilter l) :
    Tendsto (fun x : ℝ => (2*x+1)/(x^2+6*x+5)) l (𝓝 (0)) := by
  apply viaInverse hl (fun t => (2*t+t^2)/(1+6*t+5*t^2))
    (continuousQuotient (fun t => (2*t+t^2)) (fun t => (1+6*t+5*t^2)) 0 (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
  filter_upwards [awayFromZero hl] with x hx
  apply scaledFraction (pow_ne_zero 2 hx) <;> field_simp <;> ring

theorem exercise298Limit (l : Filter ℝ) (hl : EndFilter l) :
    Tendsto (fun x : ℝ => (x^2+x-2)/(x^2-3*x-4)) l (𝓝 (1)) := by
  apply viaInverse hl (fun t => (1+t-2*t^2)/(1-3*t-4*t^2))
    (continuousQuotient (fun t => (1+t-2*t^2)) (fun t => (1-3*t-4*t^2)) 0 (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
  filter_upwards [awayFromZero hl] with x hx
  apply scaledFraction (pow_ne_zero 2 hx) <;> field_simp <;> ring


theorem scaleRoot (x a b : ℝ) (hx : 0 ≤ x) (h : x^2*a = b) :
    Real.sqrt a*x = Real.sqrt b := by
  rw [← h,Real.sqrt_mul (sq_nonneg x),Real.sqrt_sq hx,mul_comm]

theorem sqrtFour : Real.sqrt 4 = 2 :=
  (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)

theorem example26 : Tendsto (fun x : ℝ => (3*x-2)/Real.sqrt (4*x^2+5)) atTop (𝓝 (3/2)) := by
  apply viaInverse (Or.inl rfl) (fun t => (3-2*t)/(Real.sqrt (4+5*t^2)))
    (continuousQuotient (fun t => (3-2*t)) (fun t => (Real.sqrt (4+5*t^2))) 0 (by fun_prop) (by fun_prop) (by norm_num [sqrtFour])) (by norm_num [sqrtFour])
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hn : x ≠ 0 := by linarith
  apply scaledFraction hx.ne'
  · field_simp <;> ring
  · apply scaleRoot _ _ _ hx.le
    field_simp <;> ring

theorem example26Left : Tendsto (fun x : ℝ => (3*x-2)/Real.sqrt (4*x^2+5)) atBot (𝓝 (-3/2)) := by
  apply viaInverse (Or.inr rfl) (fun t => (-3+2*t)/(Real.sqrt (4+5*t^2)))
    (continuousQuotient (fun t => (-3+2*t)) (fun t => (Real.sqrt (4+5*t^2))) 0 (by fun_prop) (by fun_prop) (by norm_num [sqrtFour])) (by norm_num [sqrtFour])
  filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
  have hn : x ≠ 0 := by linarith
  apply scaledFraction (neg_pos.mpr hx).ne'
  · field_simp <;> ring
  · apply scaleRoot _ _ _ (neg_pos.mpr hx).le
    field_simp <;> ring

theorem checkpoint25 : Tendsto (fun x : ℝ => Real.sqrt (3*x^2+4)/(x+6)) atTop (𝓝 (Real.sqrt 3)) := by
  apply viaInverse (Or.inl rfl) (fun t => (Real.sqrt (3+4*t^2))/(1+6*t))
    (continuousQuotient (fun t => (Real.sqrt (3+4*t^2))) (fun t => (1+6*t)) 0 (by fun_prop) (by fun_prop) (by norm_num [sqrtFour])) (by norm_num [sqrtFour])
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hn : x ≠ 0 := by linarith
  apply scaledFraction hx.ne'
  · apply scaleRoot _ _ _ hx.le
    field_simp <;> ring
  · field_simp <;> ring

theorem exercise266 : Tendsto (fun x : ℝ => 3*x/Real.sqrt (x^2+1)) atTop (𝓝 (3)) := by
  apply viaInverse (Or.inl rfl) (fun t => (3)/(Real.sqrt (1+t^2)))
    (continuousQuotient (fun t => (3)) (fun t => (Real.sqrt (1+t^2))) 0 (by fun_prop) (by fun_prop) (by norm_num [sqrtFour])) (by norm_num [sqrtFour])
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hn : x ≠ 0 := by linarith
  apply scaledFraction hx.ne'
  · field_simp <;> ring
  · apply scaleRoot _ _ _ hx.le
    field_simp <;> ring

theorem exercise267 : Tendsto (fun x : ℝ => Real.sqrt (4*x^2-1)/(x+2)) atBot (𝓝 (-2)) := by
  apply viaInverse (Or.inr rfl) (fun t => (Real.sqrt (4-t^2))/(-1-2*t))
    (continuousQuotient (fun t => (Real.sqrt (4-t^2))) (fun t => (-1-2*t)) 0 (by fun_prop) (by fun_prop) (by norm_num [sqrtFour])) (by norm_num [sqrtFour])
  filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
  have hn : x ≠ 0 := by linarith
  apply scaledFraction (neg_pos.mpr hx).ne'
  · apply scaleRoot _ _ _ (neg_pos.mpr hx).le
    field_simp <;> ring
  · field_simp <;> ring

theorem exercise268 : Tendsto (fun x : ℝ => 4*x/Real.sqrt (x^2-1)) atTop (𝓝 (4)) := by
  apply viaInverse (Or.inl rfl) (fun t => (4)/(Real.sqrt (1-t^2)))
    (continuousQuotient (fun t => (4)) (fun t => (Real.sqrt (1-t^2))) 0 (by fun_prop) (by fun_prop) (by norm_num [sqrtFour])) (by norm_num [sqrtFour])
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hn : x ≠ 0 := by linarith
  apply scaledFraction hx.ne'
  · field_simp <;> ring
  · apply scaleRoot _ _ _ hx.le
    field_simp <;> ring

theorem exercise269 : Tendsto (fun x : ℝ => 4*x/Real.sqrt (x^2-1)) atBot (𝓝 (-4)) := by
  apply viaInverse (Or.inr rfl) (fun t => (-4)/(Real.sqrt (1-t^2)))
    (continuousQuotient (fun t => (-4)) (fun t => (Real.sqrt (1-t^2))) 0 (by fun_prop) (by fun_prop) (by norm_num [sqrtFour])) (by norm_num [sqrtFour])
  filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
  have hn : x ≠ 0 := by linarith
  apply scaledFraction (neg_pos.mpr hx).ne'
  · field_simp <;> ring
  · apply scaleRoot _ _ _ (neg_pos.mpr hx).le
    field_simp <;> ring

theorem exercise270 : Tendsto (fun x : ℝ => 2*Real.sqrt x/(x-Real.sqrt (x+1))) atTop (𝓝 (0)) := by
  apply viaInverse (Or.inl rfl) (fun t => (2*Real.sqrt t)/(1-Real.sqrt (t+t^2)))
    (continuousQuotient (fun t => (2*Real.sqrt t)) (fun t => (1-Real.sqrt (t+t^2))) 0 (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hn : x ≠ 0 := by linarith
  apply scaledFraction hx.ne'
  · rw [mul_assoc,scaleRoot x x⁻¹ x hx.le (by field_simp)]
  · rw [sub_mul,one_mul,scaleRoot x (x⁻¹+(x⁻¹)^2) (x+1) hx.le (by field_simp <;> ring)]


theorem example25C (x : ℝ) (hx : x+2 ≠ 0) :
    (3*x^2+4*x)/(x+2) - (3*x-2) = 4/(x+2) := by
  field_simp
  ring

theorem checkpoint29 (x : ℝ) (hx : 2*x^2-4 ≠ 0) :
    (3*x^3-2*x+1)/(2*x^2-4) - 3*x/2 = (4*x+1)/(2*x^2-4) := by
  rw [sub_eq_iff_eq_add, div_eq_iff hx]
  rw [add_mul,div_mul_cancel₀ _ hx]
  ring

theorem exercise263 : Tendsto (fun x : ℝ => (x^2-2*x+5)/(x+2)) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (M+4)] with x hx hM
  rw [le_div_iff₀ (by linarith : 0 < x+2)]
  nlinarith [mul_le_mul_of_nonneg_right hM (show 0 ≤ x+2 by linarith)]

theorem exercise264 : Tendsto (fun x : ℝ => (3*x^3-2*x)/(x^2+2*x+8)) atBot atBot := by
  apply tendsto_atBot.2
  intro M
  filter_upwards [eventually_lt_atBot (-4:ℝ),eventually_le_atBot M] with x hx hM
  have hd : 0 < x^2+2*x+8 := by nlinarith [sq_nonneg (x+1)]
  rw [div_le_iff₀ hd]
  have he : 0 < 2*x^2-2*x-10 := by nlinarith
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (show x ≤ 0 by linarith) he.le,
    mul_le_mul_of_nonneg_right hM hd.le]

theorem example27 :
    Tendsto (fun x : ℝ => (2+3*Real.exp x)/(7-5*Real.exp x)) atTop (𝓝 (-(3/5))) := by
  have hc : ContinuousAt (fun t : ℝ => (2*t+3)/(7*t-5)) 0 :=
    continuousQuotient (fun t => (2*t+3)) (fun t => (7*t-5)) 0 (by fun_prop) (by fun_prop) (by norm_num)
  have he := hc.tendsto.comp (tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop)
  norm_num at he
  refine he.congr' ?_
  filter_upwards with x
  try simp only [Function.comp_apply]
  have hx := Real.exp_pos x
  apply scaledFraction hx.ne' <;> field_simp <;> ring

theorem example27Left :
    Tendsto (fun x : ℝ => (2+3*Real.exp x)/(7-5*Real.exp x)) atBot (𝓝 (2/7)) := by
  have hc : ContinuousAt (fun t : ℝ => (2+3*t)/(7-5*t)) 0 :=
    continuousQuotient (fun t => (2+3*t)) (fun t => (7-5*t)) 0 (by fun_prop) (by fun_prop) (by norm_num)
  simpa [Function.comp_def] using hc.tendsto.comp Real.tendsto_exp_atBot

theorem checkpoint26 :
    Tendsto (fun x : ℝ => (3*Real.exp x-4)/(5*Real.exp x+2)) atTop (𝓝 (3/5)) := by
  have hc : ContinuousAt (fun t : ℝ => (3-4*t)/(5+2*t)) 0 :=
    continuousQuotient (fun t => (3-4*t)) (fun t => (5+2*t)) 0 (by fun_prop) (by fun_prop) (by norm_num)
  have he := hc.tendsto.comp (tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop)
  norm_num at he
  refine he.congr' ?_
  filter_upwards with x
  try simp only [Function.comp_apply]
  have hx := Real.exp_pos x
  apply scaledFraction hx.ne' <;> field_simp <;> ring

theorem checkpoint26Left :
    Tendsto (fun x : ℝ => (3*Real.exp x-4)/(5*Real.exp x+2)) atBot (𝓝 (-2)) := by
  have hc : ContinuousAt (fun t : ℝ => (3*t-4)/(5+2*t)) 0 :=
    continuousQuotient (fun t => (3*t-4)) (fun t => (5+2*t)) 0 (by fun_prop) (by fun_prop) (by norm_num)
  have he := hc.tendsto.comp Real.tendsto_exp_atBot
  norm_num [Function.comp_def] at he
  exact he

theorem example30Asymptote (x : ℝ) (hx : x-1 ≠ 0) :
    x^2/(x-1) - (x+1) = 1/(x-1) := by field_simp; ring

/-- The parameter t gives (x,y) = (1+t³,t²). The tangent slope diverges at t = 0. -/
theorem example31 (t : ℝ) :
    (t^2)^3 = ((1+t^3)-1)^2 ∧ 0 ≤ t^2 ∧ (t^2 = 0 ↔ t = 0) :=
  ⟨by ring,sq_nonneg t,sq_eq_zero_iff⟩

theorem checkpoint30 (t : ℝ) :
    (5-(5-t^2))^3 = (t^3)^2 ∧ (5-t^2 ≤ 5) ∧ (5-t^2 = 5 ↔ t = 0) := by
  refine ⟨by ring,by nlinarith [sq_nonneg t],?_⟩
  constructor
  · intro h
    exact sq_eq_zero_iff.mp (by linarith)
  · intro h
    rw [h]; norm_num


theorem example28 (x : ℝ) :
    HasDerivAt (fun u : ℝ => (u-1)^2*(u+2)) (3*(x-1)*(x+1)) (x) := by
  apply (dmul (dpow (dsub (hasDerivAt_id' x) (hasDerivAt_const x (1 : ℝ))) 2) (dadd (hasDerivAt_id' x) (hasDerivAt_const x (2 : ℝ)))).congr_deriv
  norm_num <;> ring

theorem example28Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*(u-1)*(u+1)) (6*x) (x) := by
  apply (dmul (dmul (hasDerivAt_const x (3 : ℝ)) (dsub (hasDerivAt_id' x) (hasDerivAt_const x (1 : ℝ)))) (dadd (hasDerivAt_id' x) (hasDerivAt_const x (1 : ℝ)))).congr_deriv
  norm_num <;> ring

theorem checkpoint27 (x : ℝ) :
    HasDerivAt (fun u : ℝ => (u-1)^3*(u+2)) ((x-1)^2*(4*x+5)) (x) := by
  apply (dmul (dpow (dsub (hasDerivAt_id' x) (hasDerivAt_const x (1 : ℝ))) 3) (dadd (hasDerivAt_id' x) (hasDerivAt_const x (2 : ℝ)))).congr_deriv
  norm_num <;> ring

theorem checkpoint27Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => (u-1)^2*(4*u+5)) (6*(x-1)*(2*x+1)) (x) := by
  apply (dmul (dpow (dsub (hasDerivAt_id' x) (hasDerivAt_const x (1 : ℝ))) 2) (dadd (dmul (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (5 : ℝ)))).congr_deriv
  norm_num <;> ring

theorem example29 (x : ℝ) (hx : 1-x^2 ≠ 0) :
    HasDerivAt (fun u : ℝ => u^2/(1-u^2)) (2*x/(1-x^2)^2) (x) := by
  apply (ddiv (dpow (hasDerivAt_id' x) 2) (dsub (hasDerivAt_const x (1 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (by first | exact hx | exact pow_ne_zero _ hx)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem example29Second (x : ℝ) (hx : 1-x^2 ≠ 0) :
    HasDerivAt (fun u : ℝ => 2*u/(1-u^2)^2) (2*(1+3*x^2)/(1-x^2)^3) (x) := by
  apply (ddiv (dmul (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x)) (dpow (dsub (hasDerivAt_const x (1 : ℝ)) (dpow (hasDerivAt_id' x) 2)) 2) (by first | exact hx | exact pow_ne_zero _ hx)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem checkpoint28 (x : ℝ) (hx : 8+4*x ≠ 0) :
    HasDerivAt (fun u : ℝ => (3*u+5)/(8+4*u)) (4/(8+4*x)^2) (x) := by
  apply (ddiv (dadd (dmul (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (5 : ℝ))) (dadd (hasDerivAt_const x (8 : ℝ)) (dmul (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_id' x))) (by first | exact hx | exact pow_ne_zero _ hx)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem checkpoint28Second (x : ℝ) (hx : 8+4*x ≠ 0) :
    HasDerivAt (fun u : ℝ => 4/(8+4*u)^2) (-32/(8+4*x)^3) (x) := by
  apply (ddiv (hasDerivAt_const x (4 : ℝ)) (dpow (dadd (hasDerivAt_const x (8 : ℝ)) (dmul (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_id' x))) 2) (by first | exact hx | exact pow_ne_zero _ hx)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem example30 (x : ℝ) (hx : x-1 ≠ 0) :
    HasDerivAt (fun u : ℝ => u^2/(u-1)) (x*(x-2)/(x-1)^2) (x) := by
  apply (ddiv (dpow (hasDerivAt_id' x) 2) (dsub (hasDerivAt_id' x) (hasDerivAt_const x (1 : ℝ))) (by first | exact hx | exact pow_ne_zero _ hx)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem example30Second (x : ℝ) (hx : x-1 ≠ 0) :
    HasDerivAt (fun u : ℝ => u*(u-2)/(u-1)^2) (2/(x-1)^3) (x) := by
  apply (ddiv (dmul (hasDerivAt_id' x) (dsub (hasDerivAt_id' x) (hasDerivAt_const x (2 : ℝ)))) (dpow (dsub (hasDerivAt_id' x) (hasDerivAt_const x (1 : ℝ))) 2) (by first | exact hx | exact pow_ne_zero _ hx)).congr_deriv
  norm_num <;> field_simp <;> ring


/-! Graphs 251–255. Explicit rational representatives model the observed pole locations.
The multiplicity of a denominator factor records whether its sign changes.
-/

def Vertical (f : ℝ → ℝ) (a : ℝ) := Tendsto (fun x => |f x|) (𝓝[≠] a) atTop

theorem pole {p q : ℝ → ℝ} {a : ℝ} (hp : ContinuousAt p a) (hq : ContinuousAt q a)
    (hn : p a ≠ 0) (hz : q a = 0) (he : ∀ᶠ x in 𝓝[≠] a, q x ≠ 0) :
    Vertical (fun x => p x/q x) a := by
  have h : Tendsto (fun x => |q x|) (𝓝[≠] a) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [hz] using hq.abs.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
    · exact he.mono (fun _ hx => abs_pos.mpr hx)
  have he' := h.inv_tendsto_nhdsGT_zero.atTop_mul_pos (abs_pos.mpr hn)
    (hp.abs.tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [Vertical, Pi.inv_apply, div_eq_mul_inv, abs_mul, abs_inv, mul_comm] using he'

theorem avoid (a b : ℝ) : ∀ᶠ x in 𝓝[≠] a, x ≠ b := by
  by_cases h : a = b
  · subst b
    exact self_mem_nhdsWithin
  · have he : ∀ᶠ x in 𝓝 a, x ≠ b := by
      rcases lt_or_gt_of_ne h with h|h
      · filter_upwards [Iio_mem_nhds h] with x hx using (show x < b from hx).ne
      · filter_upwards [Ioi_mem_nhds h] with x hx using (show b < x from hx).ne'
    exact he.filter_mono nhdsWithin_le_nhds

theorem exercise251 :
    Vertical (fun x : ℝ => (x+1)/(x-1)) (1) := by
  apply pole (a := 1) (p := fun x => x+1) (q := fun x => x-1) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
  filter_upwards [avoid (1) (1)] with x h0
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | (intro h; first | (apply h0; linarith))

theorem exercise252 :
    Vertical (fun x : ℝ => (1)/((x+3)*(x-2))) (-3) ∧
    Vertical (fun x : ℝ => (1)/((x+3)*(x-2))) (2) := by
  refine ⟨?_,?_⟩
  · apply pole (a := -3) (p := fun x => 1) (q := fun x => (x+3)*(x-2)) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    filter_upwards [avoid (-3) (-3), avoid (-3) (2)] with x h0 h1
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | (intro h; first | (apply h0; linarith) | (apply h1; linarith))
  · apply pole (a := 2) (p := fun x => 1) (q := fun x => (x+3)*(x-2)) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    filter_upwards [avoid (2) (-3), avoid (2) (2)] with x h0 h1
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | (intro h; first | (apply h0; linarith) | (apply h1; linarith))

theorem exercise253 :
    Vertical (fun x : ℝ => (1)/((x+1)^2*(x-2))) (-1) ∧
    Vertical (fun x : ℝ => (1)/((x+1)^2*(x-2))) (2) := by
  refine ⟨?_,?_⟩
  · apply pole (a := -1) (p := fun x => 1) (q := fun x => (x+1)^2*(x-2)) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    filter_upwards [avoid (-1) (-1), avoid (-1) (2)] with x h0 h1
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | (intro h; first | (apply h0; linarith) | (apply h1; linarith))
  · apply pole (a := 2) (p := fun x => 1) (q := fun x => (x+1)^2*(x-2)) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    filter_upwards [avoid (2) (-1), avoid (2) (2)] with x h0 h1
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | (intro h; first | (apply h0; linarith) | (apply h1; linarith))

theorem exercise254 :
    Vertical (fun x : ℝ => (1)/(x*(1-x)*(x-2)^2)) (0) ∧
    Vertical (fun x : ℝ => (1)/(x*(1-x)*(x-2)^2)) (1) ∧
    Vertical (fun x : ℝ => (1)/(x*(1-x)*(x-2)^2)) (2) := by
  refine ⟨?_,?_,?_⟩
  · apply pole (a := 0) (p := fun x => 1) (q := fun x => x*(1-x)*(x-2)^2) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    filter_upwards [avoid (0) (0), avoid (0) (1), avoid (0) (2)] with x h0 h1 h2
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | (intro h; first | (apply h0; linarith) | (apply h1; linarith) | (apply h2; linarith))
  · apply pole (a := 1) (p := fun x => 1) (q := fun x => x*(1-x)*(x-2)^2) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    filter_upwards [avoid (1) (0), avoid (1) (1), avoid (1) (2)] with x h0 h1 h2
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | (intro h; first | (apply h0; linarith) | (apply h1; linarith) | (apply h2; linarith))
  · apply pole (a := 2) (p := fun x => 1) (q := fun x => x*(1-x)*(x-2)^2) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    filter_upwards [avoid (2) (0), avoid (2) (1), avoid (2) (2)] with x h0 h1 h2
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | (intro h; first | (apply h0; linarith) | (apply h1; linarith) | (apply h2; linarith))

theorem exercise255 :
    Vertical (fun x : ℝ => (x^2+1)/(x)) (0) := by
  apply pole (a := 0) (p := fun x => x^2+1) (q := fun x => x) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
  filter_upwards [avoid (0) (0)] with x h0
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | (intro h; first | (apply h0; linarith))

theorem exercise257 :
    Vertical (fun x : ℝ => (x)/(x-2)) (2) := by
  apply pole (a := 2) (p := fun x => x) (q := fun x => x-2) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
  filter_upwards [avoid (2) (2)] with x h0
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | (intro h; first | (apply h0; linarith))


theorem exercise271Pole :
    Vertical (fun x : ℝ => (x^2-9)/(x)) (0) := by
  apply pole (a := 0) (p := fun x => x^2-9) (q := fun x => x) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
  filter_upwards [avoid (0) (0)] with x h0
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | (intro h; first | (apply h0; linarith))

theorem exercise272Poles :
    Vertical (fun x : ℝ => (1)/((1-x)*(1+x))) (-1) ∧
    Vertical (fun x : ℝ => (1)/((1-x)*(1+x))) (1) := by
  refine ⟨?_,?_⟩
  · apply pole (a := -1) (p := fun x => 1) (q := fun x => (1-x)*(1+x)) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    filter_upwards [avoid (-1) (-1), avoid (-1) (1)] with x h0 h1
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | (intro h; first | (apply h0; linarith) | (apply h1; linarith))
  · apply pole (a := 1) (p := fun x => 1) (q := fun x => (1-x)*(1+x)) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    filter_upwards [avoid (1) (-1), avoid (1) (1)] with x h0 h1
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | (intro h; first | (apply h0; linarith) | (apply h1; linarith))

theorem exercise273 :
    Vertical (fun x : ℝ => (x^3)/((2-x)*(2+x))) (-2) ∧
    Vertical (fun x : ℝ => (x^3)/((2-x)*(2+x))) (2) := by
  refine ⟨?_,?_⟩
  · apply pole (a := -2) (p := fun x => x^3) (q := fun x => (2-x)*(2+x)) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    filter_upwards [avoid (-2) (-2), avoid (-2) (2)] with x h0 h1
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | (intro h; first | (apply h0; linarith) | (apply h1; linarith))
  · apply pole (a := 2) (p := fun x => x^3) (q := fun x => (2-x)*(2+x)) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    filter_upwards [avoid (2) (-2), avoid (2) (2)] with x h0 h1
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | (intro h; first | (apply h0; linarith) | (apply h1; linarith))

theorem exercise279Poles :
    Vertical (fun x : ℝ => (1)/(x^2*(x+1))) (-1) ∧
    Vertical (fun x : ℝ => (1)/(x^2*(x+1))) (0) := by
  refine ⟨?_,?_⟩
  · apply pole (a := -1) (p := fun x => 1) (q := fun x => x^2*(x+1)) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    filter_upwards [avoid (-1) (-1), avoid (-1) (0)] with x h0 h1
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | (intro h; first | (apply h0; linarith) | (apply h1; linarith))
  · apply pole (a := 0) (p := fun x => 1) (q := fun x => x^2*(x+1)) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    filter_upwards [avoid (0) (-1), avoid (0) (0)] with x h0 h1
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | (intro h; first | (apply h0; linarith) | (apply h1; linarith))

theorem exercise280Pole :
    Vertical (fun x : ℝ => (1-2*x*(x-1))/(x-1)) (1) := by
  apply pole (a := 1) (p := fun x => 1-2*x*(x-1)) (q := fun x => x-1) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
  filter_upwards [avoid (1) (1)] with x h0
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | (intro h; first | (apply h0; linarith))

theorem exercise281Pole :
    Vertical (fun x : ℝ => (x^3+1)/(x^3-1)) (1) := by
  apply pole (a := 1) (p := fun x => x^3+1) (q := fun x => x^3-1) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
  filter_upwards [avoid (1) (1)] with x h0
  rw [show x^3-1 = (x-1)*(x^2+x+1) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr h0) (by nlinarith [sq_nonneg (x+1/2)])

theorem exercise296Poles :
    Vertical (fun x : ℝ => (2*x+1)/((x+5)*(x+1))) (-5) ∧
    Vertical (fun x : ℝ => (2*x+1)/((x+5)*(x+1))) (-1) := by
  refine ⟨?_,?_⟩
  · apply pole (a := -5) (p := fun x => 2*x+1) (q := fun x => (x+5)*(x+1)) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    filter_upwards [avoid (-5) (-5), avoid (-5) (-1)] with x h0 h1
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | (intro h; first | (apply h0; linarith) | (apply h1; linarith))
  · apply pole (a := -1) (p := fun x => 2*x+1) (q := fun x => (x+5)*(x+1)) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    filter_upwards [avoid (-1) (-5), avoid (-1) (-1)] with x h0 h1
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | (intro h; first | (apply h0; linarith) | (apply h1; linarith))

theorem exercise298Poles :
    Vertical (fun x : ℝ => (x^2+x-2)/((x-4)*(x+1))) (-1) ∧
    Vertical (fun x : ℝ => (x^2+x-2)/((x-4)*(x+1))) (4) := by
  refine ⟨?_,?_⟩
  · apply pole (a := -1) (p := fun x => x^2+x-2) (q := fun x => (x-4)*(x+1)) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    filter_upwards [avoid (-1) (-1), avoid (-1) (4)] with x h0 h1
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | (intro h; first | (apply h0; linarith) | (apply h1; linarith))
  · apply pole (a := 4) (p := fun x => x^2+x-2) (q := fun x => (x-4)*(x+1)) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    filter_upwards [avoid (4) (-1), avoid (4) (4)] with x h0 h1
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | assumption | (intro h; first | (apply h0; linarith) | (apply h1; linarith))


theorem exercise256 : Tendsto (fun x : ℝ => (x+1)/(x^2+5*x+4)) (𝓝[≠] (-1)) (𝓝 (1/3)) := by
  have hc : ContinuousAt (fun x : ℝ => 1/(x+4)) (-1) :=
    continuousQuotient (fun t => 1) (fun t => (t+4)) (-1) (by fun_prop) (by fun_prop) (by norm_num)
  have he := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(-1:ℝ)}ᶜ))
  change Tendsto (fun x : ℝ => 1/(x+4)) (𝓝[≠] (-1)) (𝓝 (1/((-1:ℝ)+4))) at he
  rw [show (-1:ℝ)+4 = 3 by norm_num] at he
  refine he.congr' ?_
  filter_upwards [avoid (-1) (-1)] with x hx
  apply scaledFraction (by intro h; apply hx; linarith : x+1 ≠ 0) <;> ring

theorem exercise258 :
    Tendsto (fun x : ℝ => (Real.sqrt (x+2))^3) (𝓝[>] (-2)) (𝓝 0) := by
  have hc : ContinuousAt (fun x : ℝ => (Real.sqrt (x+2))^3) (-2) := by fun_prop
  simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (-2:ℝ)))

/-- Parametrize by x = 1+t³. -/
theorem exercise259 : Vertical (fun t : ℝ => 1/t) 0 :=
  pole (p := fun _ => 1) (q := fun t => t) (by fun_prop) (by fun_prop)
    one_ne_zero rfl (avoid 0 0)

/-- Parametrize by x = t⁵. -/
theorem exercise260 : Tendsto (fun t : ℝ => 1+1/t^2) (𝓝 1) (𝓝 2) := by
  have hc : ContinuousAt (fun t : ℝ => 1+1/t^2) 1 :=
    (show ContinuousAt (fun _ : ℝ => (1:ℝ)) 1 from continuousAt_const).add (continuousQuotient (fun t => 1) (fun t => t^2) 1 (by fun_prop) (by fun_prop) (by norm_num))
  have he := hc.tendsto
  norm_num at he
  exact he

theorem exercise271 (l : Filter ℝ) (hl : EndFilter l) :
    Tendsto (fun x : ℝ => (x-9/x)-x) l (𝓝 0) := by
  apply viaInverse hl (fun t => -9*t) (by fun_prop) (by norm_num)
  filter_upwards with x
  rw [div_eq_mul_inv]
  ring

theorem exercise273Oblique (x : ℝ) (hx : 4-x^2 ≠ 0) :
    x^3/(4-x^2) - (-x) = 4*x/(4-x^2) := by field_simp; ring

theorem exercise275 :
    let f : ℝ → ℝ := fun x => Real.sin x*Real.sin (2*x)
    Continuous f ∧ f 0 = 0 ∧ f (π/4) ≠ 0 := by
  refine ⟨by fun_prop,by simp,?_⟩
  dsimp
  rw [show 2*(π/4) = π/2 by ring,Real.sin_pi_div_two,mul_one]
  exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).ne'

theorem exercise276 :
    let f : ℝ → ℝ := fun x => Real.cos x+Real.cos (3*x)+Real.cos (5*x)
    Continuous f ∧ f 0 = 3 ∧ f (π/2) = 0 := by
  refine ⟨by fun_prop,by norm_num,?_⟩
  dsimp
  rw [show 3*(π/2) = π/2+π by ring,show 5*(π/2) = π/2+2*π by ring]
  simp [Real.cos_add_pi, Real.cos_add_two_pi]

theorem exercise277 (l : Filter ℝ) (hl : EndFilter l) :
    Tendsto (fun x : ℝ => x*Real.sin x/(x^2-1)) l (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 1/(1-(x⁻¹)^2)) l (𝓝 1) := by
    have hc : ContinuousAt (fun t : ℝ => 1/(1-t^2)) 0 :=
      continuousQuotient (fun t => 1) (fun t => (1-t^2)) 0 (by fun_prop) (by fun_prop) (by norm_num)
    simpa [Function.comp_def] using hc.tendsto.comp (inverseLimit hl)
  have ht := (example21B l hl).mul h
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [awayFromZero hl] with x hx
  rw [div_mul_div_comm]
  apply scaledFraction (pow_ne_zero 1 hx) <;> field_simp <;> ring

theorem exercise278 (a : ℝ) (ha : a ≠ 0) (hs : Real.sin a = 0)
    (hi : ∀ᶠ x in 𝓝[≠] a, Real.sin x ≠ 0) :
    Vertical (fun x => x/Real.sin x) a :=
  pole (p := fun x => x) (q := Real.sin) (by fun_prop) (by fun_prop) ha hs hi

theorem exercise280 (l : Filter ℝ) (hl : EndFilter l) :
    Tendsto (fun x : ℝ => (1/(x-1)-2*x)-(-2*x)) l (𝓝 0) := by
  apply viaInverse hl (fun t => t/(1-t))
    (continuousQuotient (fun t => t) (fun t => (1-t)) 0 (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
  filter_upwards [awayFromZero hl] with x hx
  rw [show 1/(x-1)-2*x-(-2*x) = 1/(x-1) by ring]
  apply scaledFraction hx <;> field_simp <;> ring

theorem exercise282 (a : ℝ) (hs : Real.sin a = Real.cos a)
    (hi : ∀ᶠ x in 𝓝[≠] a, Real.sin x - Real.cos x ≠ 0) :
    Vertical (fun x => (Real.sin x+Real.cos x)/(Real.sin x-Real.cos x)) a := by
  apply pole (a := a) (p := fun x => Real.sin x + Real.cos x)
    (q := fun x => Real.sin x - Real.cos x) (by fun_prop) (by fun_prop) _ (sub_eq_zero.mpr hs) hi
  intro h
  have hz : Real.sin a = 0 := by linarith
  have hc : Real.cos a = 0 := by linarith
  have he := Real.sin_sq_add_cos_sq a
  norm_num [hz,hc] at he

theorem exercise283 : Tendsto (fun x : ℝ => x-Real.sin x) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_ge_atTop (M+1)] with x hx
  linarith [Real.sin_le_one x]

theorem exercise284 : Tendsto (fun x : ℝ => 1/x-Real.sqrt x) atTop atBot := by
  apply tendsto_atBot.2
  intro M
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((1-M)^2)] with x hx hM
  have he : 1/x ≤ 1 := (div_le_iff₀ (by linarith : 0 < x)).mpr (by linarith)
  have hr : 1-M ≤ Real.sqrt x := by
    nlinarith [Real.sqrt_nonneg x,Real.sq_sqrt (show 0 ≤ x by linarith)]
  linarith

theorem translatedHyperbola (a b : ℝ) :
    Vertical (fun x : ℝ => (b*(x-a)+1)/(x-a)) a ∧
    ∀ l : Filter ℝ, EndFilter l →
      Tendsto (fun x : ℝ => (b*(x-a)+1)/(x-a)) l (𝓝 b) := by
  constructor
  · apply pole (a := a) (p := fun x => b*(x-a)+1) (q := fun x => x-a)
      (by fun_prop) (by fun_prop) (by simp) (by simp)
    filter_upwards [avoid a a] with x hx
    exact sub_ne_zero.mpr hx
  · intro l hl
    apply viaInverse hl (fun t => (b*(1-a*t)+t)/(1-a*t))
      (continuousQuotient (fun t => (b*(1-a*t)+t)) (fun t => (1-a*t)) 0 (by fun_prop) (by fun_prop) (by simp)) (by simp)
    filter_upwards [awayFromZero hl] with x hx
    apply scaledFraction hx <;> field_simp <;> ring

theorem exercise285 : ∃ f : ℝ → ℝ, Vertical f (1) ∧
    ∀ l : Filter ℝ, EndFilter l → Tendsto f l (𝓝 2) :=
  ⟨_,translatedHyperbola (1) 2⟩

theorem exercise286 : ∃ f : ℝ → ℝ, Vertical f (1) ∧
    ∀ l : Filter ℝ, EndFilter l → Tendsto f l (𝓝 0) :=
  ⟨_,translatedHyperbola (1) 0⟩

theorem exercise287 : ∃ f : ℝ → ℝ, Vertical f (-1) ∧
    ∀ l : Filter ℝ, EndFilter l → Tendsto f l (𝓝 4) :=
  ⟨_,translatedHyperbola (-1) 4⟩

theorem exercise288 : ∃ f : ℝ → ℝ, Vertical f (0) ∧
    ∀ l : Filter ℝ, EndFilter l → Tendsto f l (𝓝 0) :=
  ⟨_,translatedHyperbola (0) 0⟩


/-! Graphs 294–305. Paired derivatives, holes and domains. -/

theorem exercise294 (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*u^2+2*u+4) (6*x+2) (x) := by
  apply (dadd (dadd (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 2)) (dmul (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (4 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise294Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => 6*u+2) (6) (x) := by
  apply (dadd (dmul (hasDerivAt_const x (6 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (2 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise295 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^3-3*u^2+4) (3*x*(x-2)) (x) := by
  apply (dadd (dsub (dpow (hasDerivAt_id' x) 3) (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 2))) (hasDerivAt_const x (4 : ℝ))).congr_deriv
  norm_num <;> ring

theorem exercise295Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => 3*u*(u-2)) (6*(x-1)) (x) := by
  apply (dmul (dmul (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x)) (dsub (hasDerivAt_id' x) (hasDerivAt_const x (2 : ℝ)))).congr_deriv
  norm_num <;> ring

theorem exercise296 (x : ℝ) (hx : x^2+6*x+5 ≠ 0) :
    HasDerivAt (fun u : ℝ => (2*u+1)/(u^2+6*u+5)) ((4-2*x^2-2*x)/(x^2+6*x+5)^2) (x) := by
  apply (ddiv (dadd (dmul (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (1 : ℝ))) (dadd (dadd (dpow (hasDerivAt_id' x) 2) (dmul (hasDerivAt_const x (6 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (5 : ℝ))) (by first | exact hx | exact pow_ne_zero _ hx)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise296Second (x : ℝ) (hx : x^2+6*x+5 ≠ 0) :
    HasDerivAt (fun u : ℝ => (4-2*u^2-2*u)/(u^2+6*u+5)^2) (((0-4*x-2)*(x^2+6*x+5)-2*(4-2*x^2-2*x)*(2*x+6))/(x^2+6*x+5)^3) (x) := by
  apply (ddiv (dsub (dsub (hasDerivAt_const x (4 : ℝ)) (dmul (hasDerivAt_const x (2 : ℝ)) (dpow (hasDerivAt_id' x) 2))) (dmul (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x))) (dpow (dadd (dadd (dpow (hasDerivAt_id' x) 2) (dmul (hasDerivAt_const x (6 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (5 : ℝ))) 2) (by first | exact hx | exact pow_ne_zero _ hx)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise297Reduced (x : ℝ) :
    HasDerivAt (fun u : ℝ => u*(u+1)/3) ((2*x+1)/3) (x) := by
  apply (ddiv (dmul (hasDerivAt_id' x) (dadd (hasDerivAt_id' x) (hasDerivAt_const x (1 : ℝ)))) (hasDerivAt_const x (3 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem exercise297ReducedSecond (x : ℝ) :
    HasDerivAt (fun u : ℝ => (2*u+1)/3) (2/3) (x) := by
  apply (ddiv (dadd (dmul (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x)) (hasDerivAt_const x (1 : ℝ))) (hasDerivAt_const x (3 : ℝ)) (by norm_num)).congr_deriv
  norm_num <;> ring

theorem exercise298 (x : ℝ) (hx : x^2-3*x-4 ≠ 0) :
    HasDerivAt (fun u : ℝ => (u^2+u-2)/(u^2-3*u-4)) ((0-4*x^2-4*x-10)/(x^2-3*x-4)^2) (x) := by
  apply (ddiv (dsub (dadd (dpow (hasDerivAt_id' x) 2) (hasDerivAt_id' x)) (hasDerivAt_const x (2 : ℝ))) (dsub (dsub (dpow (hasDerivAt_id' x) 2) (dmul (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (4 : ℝ))) (by first | exact hx | exact pow_ne_zero _ hx)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise298Second (x : ℝ) (hx : x^2-3*x-4 ≠ 0) :
    HasDerivAt (fun u : ℝ => (0-4*u^2-4*u-10)/(u^2-3*u-4)^2) (((0-8*x-4)*(x^2-3*x-4)-2*(0-4*x^2-4*x-10)*(2*x-3))/(x^2-3*x-4)^3) (x) := by
  apply (ddiv (dsub (dsub (dsub (hasDerivAt_const x (0 : ℝ)) (dmul (hasDerivAt_const x (4 : ℝ)) (dpow (hasDerivAt_id' x) 2))) (dmul (hasDerivAt_const x (4 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (10 : ℝ))) (dpow (dsub (dsub (dpow (hasDerivAt_id' x) 2) (dmul (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (4 : ℝ))) 2) (by first | exact hx | exact pow_ne_zero _ hx)).congr_deriv
  norm_num <;> field_simp <;> ring


theorem exercise301 (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ => (Real.cos u)/u) ((0-x*(Real.sin x)-(Real.cos x))/x^2) (x) := by
  apply (ddiv (Real.hasDerivAt_cos x) (hasDerivAt_id' x) (by first | exact hx | exact pow_ne_zero _ hx)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise301Second (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ => (0-u*(Real.sin u)-(Real.cos u))/u^2) (((2-x^2)*(Real.cos x)+2*x*(Real.sin x))/x^3) (x) := by
  apply (ddiv (dsub (dsub (hasDerivAt_const x (0 : ℝ)) (dmul (hasDerivAt_id' x) (Real.hasDerivAt_sin x))) (Real.hasDerivAt_cos x)) (dpow (hasDerivAt_id' x) 2) (by first | exact hx | exact pow_ne_zero _ hx)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise302 (x : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.exp u)-u^3) ((Real.exp x)-3*x^2) (x) := by
  apply (dsub (Real.hasDerivAt_exp x) (dpow (hasDerivAt_id' x) 3)).congr_deriv
  norm_num <;> ring

theorem exercise302Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.exp u)-3*u^2) ((Real.exp x)-6*x) (x) := by
  apply (dsub (Real.hasDerivAt_exp x) (dmul (hasDerivAt_const x (3 : ℝ)) (dpow (hasDerivAt_id' x) 2))).congr_deriv
  norm_num <;> ring

theorem exercise303 (x : ℝ) (hx : Real.cos x ≠ 0) :
    HasDerivAt (fun u : ℝ => u*(Real.tan u)) ((Real.tan x)+x/(Real.cos x)^2) (x) := by
  apply (dmul (hasDerivAt_id' x) (Real.hasDerivAt_tan hx)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise303Second (x : ℝ) (hx : Real.cos x ≠ 0) :
    HasDerivAt (fun u : ℝ => (Real.tan u)+u/(Real.cos u)^2) (2/(Real.cos x)^2+2*x*(Real.sin x)/(Real.cos x)^3) (x) := by
  apply (dadd (Real.hasDerivAt_tan hx) (ddiv (hasDerivAt_id' x) (dpow (Real.hasDerivAt_cos x) 2) (by exact pow_ne_zero _ hx))).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise304 (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ => u*(Real.log u)) (1+(Real.log x)) (x) := by
  apply (dmul (hasDerivAt_id' x) (Real.hasDerivAt_log hx)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise304Second (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ => 1+(Real.log u)) (1/x) (x) := by
  apply (dadd (hasDerivAt_const x (1 : ℝ)) (Real.hasDerivAt_log hx)).congr_deriv
  norm_num <;> field_simp <;> ring

theorem exercise305 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^2*(Real.sin u)) (2*x*(Real.sin x)+x^2*(Real.cos x)) (x) := by
  apply (dmul (dpow (hasDerivAt_id' x) 2) (Real.hasDerivAt_sin x)).congr_deriv
  norm_num <;> ring

theorem exercise305Second (x : ℝ) :
    HasDerivAt (fun u : ℝ => 2*u*(Real.sin u)+u^2*(Real.cos u)) ((2-x^2)*(Real.sin x)+4*x*(Real.cos x)) (x) := by
  apply (dadd (dmul (dmul (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id' x)) (Real.hasDerivAt_sin x)) (dmul (dpow (hasDerivAt_id' x) 2) (Real.hasDerivAt_cos x))).congr_deriv
  norm_num <;> ring

theorem exercise297 (x : ℝ) (hx : x ≠ -3) :
    (x^3+4*x^2+3*x)/(3*x+9) = x*(x+1)/3 := by
  symm
  apply scaledFraction (by intro h; apply hx; linarith : x+3 ≠ 0) <;> ring

theorem exercise299Domain (x : ℝ) :
    0 ≤ x^2-5*x+4 ↔ x ≤ 1 ∨ 4 ≤ x := by
  constructor
  · intro h
    by_contra! h'
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr h'.1) (sub_neg.mpr h'.2)]
  · rintro (h|h) <;> nlinarith

theorem exercise299 (x : ℝ) (hx : x^2-5*x+4 ≠ 0) :
    HasDerivAt (fun u : ℝ => Real.sqrt (u^2-5*u+4)) ((2*x-5)/(2*Real.sqrt (x^2-5*x+4))) x := by
  have hd : HasDerivAt (fun u : ℝ => u^2-5*u+4) (2*x-5) x := by
    apply (dadd (dsub (dpow (hasDerivAt_id' x) 2) (dmul (hasDerivAt_const x (5 : ℝ)) (hasDerivAt_id' x))) (hasDerivAt_const x (4 : ℝ))).congr_deriv
    norm_num <;> ring
  exact hd.sqrt hx

theorem exercise300 (x : ℝ) (hx : 16-x^2 ≠ 0) :
    HasDerivAt (fun u : ℝ => 2*u*Real.sqrt (16-u^2))
      (2*Real.sqrt (16-x^2)-2*x^2/Real.sqrt (16-x^2)) x := by
  have hd : HasDerivAt (fun u : ℝ => 16-u^2) (-2*x) x := by
    apply (dsub (hasDerivAt_const x (16 : ℝ)) (dpow (hasDerivAt_id' x) 2)).congr_deriv
    norm_num <;> ring
  apply (dmul (dmul (hasDerivAt_const x (2:ℝ)) (hasDerivAt_id' x)) (hd.sqrt hx)).congr_deriv
  ring


/-- Equal-degree normalization. The ratio tends to 2 exactly when the two leading
coefficients are in ratio 2, provided the denominator coefficient is nonzero. -/
theorem exercise306 (p q : ℝ → ℝ) (n : ℕ) (a b : ℝ) (hb : b ≠ 0)
    (hp : Tendsto (fun x => p x / x^n) atTop (𝓝 a))
    (hq : Tendsto (fun x => q x / x^n) atTop (𝓝 b)) :
    Tendsto (fun x => p x/q x) atTop (𝓝 2) ↔ a = 2*b := by
  have he : Tendsto (fun x => p x/q x) atTop (𝓝 (a/b)) := by
    apply (hp.div hq hb).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    apply scaledFraction (pow_ne_zero n hx.ne') <;> field_simp
  constructor
  · intro h
    exact (div_eq_iff hb).mp (tendsto_nhds_unique he h)
  · intro h
    rwa [(div_eq_iff hb).mpr h] at he

theorem finiteNotVertical {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousAt f a) :
    ¬ Vertical f a := by
  intro h
  have he := hc.abs.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  have hs : ∀ᶠ x in 𝓝[≠] a, |f x| < |f a|+1 :=
    he.eventually (Iio_mem_nhds (by linarith))
  unfold Vertical at h
  have hl : ∀ᶠ x in 𝓝[≠] a, |f a|+1 ≤ |f x| := (tendsto_atTop.1 h) _
  obtain ⟨x,hx,hy⟩ := (hs.and hl).exists
  exact hx.not_ge hy

theorem exercise307 (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q)
    (h : Vertical (fun x => p x/q x) 0) : q 0 = 0 := by
  by_contra hn
  exact finiteNotVertical (hp.continuousAt.div hq.continuousAt hn) h

/-- A nonzero limiting derivative forces unbounded growth at the right end.
A pole in the derivative away from the tail is immaterial to this estimate. -/
theorem exercise308 (f : ℝ → ℝ) (hf : Tendsto (deriv f) atTop (𝓝 3)) :
    Tendsto f atTop atTop := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (hf.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ) < 3)))
  have hd : ∀ x ∈ Ici a, DifferentiableAt ℝ f x := by
    intro x hx
    by_contra hn
    have h : 1 < deriv f x := ha x hx
    rw [deriv_zero_of_not_differentiableAt hn] at h
    norm_num at h
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_gt_atTop a,eventually_ge_atTop (M-f a+a)] with x hx hm
  have hk : AdmitsMVT f a x := acceptsMVT (fun y hy => hd y hy.1)
  obtain ⟨c,hc,he⟩ := law5 hx hk.1 hk.2
  have hh : 1 < deriv f c := ha c hc.1.le
  rw [he,lt_div_iff₀ (sub_pos.mpr hx)] at hh
  linarith

theorem exercise309 (x : ℝ) (hx : x < 1) :
    1/(x-1) < 0 ∧ 0 < 1/(x-1)^2 :=
  ⟨div_neg_of_pos_of_neg one_pos (sub_neg.mpr hx),
    div_pos one_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.ne))⟩

theorem exercise310 (a : ℝ) : ¬ Vertical (fun x => 1/(x^2+1)) a :=
  finiteNotVertical (continuousQuotient (fun t => 1) (fun t => (t^2+1)) a (by fun_prop) (by fun_prop) (by positivity))


theorem example17Turning1 : IsLocalMax (fun u : ℝ => u^3-3*u^2-9*u-1) (-1) := by
  apply law9 (f := fun u : ℝ => u^3-3*u^2-9*u-1) (a := (-1)-1) (c := -1) (b := 3)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(example17 x).deriv]
    have hp0 : 0 < ((-1)-x) := by linarith
    have hp1 : 0 < ((3)-x) := by linarith
    convert (show 0 < 3*((-1)-x)*((3)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(example17 x).deriv]
    have hp0 : 0 < (x-(-1)) := by linarith
    have hp1 : 0 < ((3)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 3*(x-(-1))*((3)-x) by positivity) using 1 <;> ring

theorem example17Turning2 : IsLocalMin (fun u : ℝ => u^3-3*u^2-9*u-1) (3) := by
  apply law9Min (f := fun u : ℝ => u^3-3*u^2-9*u-1) (a := -1) (c := 3) (b := (3)+1)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(example17 x).deriv]
    have hp0 : 0 < (x-(-1)) := by linarith
    have hp1 : 0 < ((3)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 3*(x-(-1))*((3)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(example17 x).deriv]
    have hp0 : 0 < (x-(-1)) := by linarith
    have hp1 : 0 < (x-(3)) := by linarith
    convert (show 0 < 3*(x-(-1))*(x-(3)) by positivity) using 1 <;> ring

theorem checkpoint16Turning1 : IsLocalMin (fun u : ℝ => 0-u^3+3/2*u^2+18*u) (-2) := by
  apply law9Min (f := fun u : ℝ => 0-u^3+3/2*u^2+18*u) (a := (-2)-1) (c := -2) (b := 3)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(checkpoint16 x).deriv]
    have hp0 : 0 < ((-2)-x) := by linarith
    have hp1 : 0 < ((3)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 3*((-2)-x)*((3)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(checkpoint16 x).deriv]
    have hp0 : 0 < (x-(-2)) := by linarith
    have hp1 : 0 < ((3)-x) := by linarith
    convert (show 0 < 3*(x-(-2))*((3)-x) by positivity) using 1 <;> ring

theorem checkpoint16Turning2 : IsLocalMax (fun u : ℝ => 0-u^3+3/2*u^2+18*u) (3) := by
  apply law9 (f := fun u : ℝ => 0-u^3+3/2*u^2+18*u) (a := -2) (c := 3) (b := (3)+1)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(checkpoint16 x).deriv]
    have hp0 : 0 < (x-(-2)) := by linarith
    have hp1 : 0 < ((3)-x) := by linarith
    convert (show 0 < 3*(x-(-2))*((3)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(checkpoint16 x).deriv]
    have hp0 : 0 < (x-(-2)) := by linarith
    have hp1 : 0 < (x-(3)) := by linarith
    apply neg_pos.mp
    convert (show 0 < 3*(x-(-2))*(x-(3)) by positivity) using 1 <;> ring

theorem example18Turning1 : IsLocalMin (fun u : ℝ => 5*u-u^5) (-1) := by
  apply law9Min (f := fun u : ℝ => 5*u-u^5) (a := (-1)-1) (c := -1) (b := 1)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(example18 x).deriv]
    have hp0 : 0 < ((-1)-x) := by linarith
    have hp1 : 0 < ((1)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 5*(1+x^2)*((-1)-x)*((1)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(example18 x).deriv]
    have hp0 : 0 < (x-(-1)) := by linarith
    have hp1 : 0 < ((1)-x) := by linarith
    convert (show 0 < 5*(1+x^2)*(x-(-1))*((1)-x) by positivity) using 1 <;> ring

theorem example18Turning2 : IsLocalMax (fun u : ℝ => 5*u-u^5) (1) := by
  apply law9 (f := fun u : ℝ => 5*u-u^5) (a := -1) (c := 1) (b := (1)+1)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(example18 x).deriv]
    have hp0 : 0 < (x-(-1)) := by linarith
    have hp1 : 0 < ((1)-x) := by linarith
    convert (show 0 < 5*(1+x^2)*(x-(-1))*((1)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(example18 x).deriv]
    have hp0 : 0 < (x-(-1)) := by linarith
    have hp1 : 0 < (x-(1)) := by linarith
    apply neg_pos.mp
    convert (show 0 < 5*(1+x^2)*(x-(-1))*(x-(1)) by positivity) using 1 <;> ring

theorem example19Turning1 : IsLocalMax (fun u : ℝ => u^3-6*u^2+9*u+30) (1) := by
  apply law9 (f := fun u : ℝ => u^3-6*u^2+9*u+30) (a := (1)-1) (c := 1) (b := 3)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(example19 x).deriv]
    have hp0 : 0 < ((1)-x) := by linarith
    have hp1 : 0 < ((3)-x) := by linarith
    convert (show 0 < 3*((1)-x)*((3)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(example19 x).deriv]
    have hp0 : 0 < (x-(1)) := by linarith
    have hp1 : 0 < ((3)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 3*(x-(1))*((3)-x) by positivity) using 1 <;> ring

theorem example19Turning2 : IsLocalMin (fun u : ℝ => u^3-6*u^2+9*u+30) (3) := by
  apply law9Min (f := fun u : ℝ => u^3-6*u^2+9*u+30) (a := 1) (c := 3) (b := (3)+1)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(example19 x).deriv]
    have hp0 : 0 < (x-(1)) := by linarith
    have hp1 : 0 < ((3)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 3*(x-(1))*((3)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(example19 x).deriv]
    have hp0 : 0 < (x-(1)) := by linarith
    have hp1 : 0 < (x-(3)) := by linarith
    convert (show 0 < 3*(x-(1))*(x-(3)) by positivity) using 1 <;> ring


theorem checkpoint19Turning1 : IsLocalMax (fun u : ℝ => u^3-3/2*u^2-18*u) (-2) := by
  apply law9 (f := fun u : ℝ => u^3-3/2*u^2-18*u) (a := (-2)-1) (c := -2) (b := 3)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(checkpoint19 x).deriv]
    have hp0 : 0 < ((-2)-x) := by linarith
    have hp1 : 0 < ((3)-x) := by linarith
    convert (show 0 < 3*((-2)-x)*((3)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(checkpoint19 x).deriv]
    have hp0 : 0 < (x-(-2)) := by linarith
    have hp1 : 0 < ((3)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 3*(x-(-2))*((3)-x) by positivity) using 1 <;> ring

theorem checkpoint19Turning2 : IsLocalMin (fun u : ℝ => u^3-3/2*u^2-18*u) (3) := by
  apply law9Min (f := fun u : ℝ => u^3-3/2*u^2-18*u) (a := -2) (c := 3) (b := (3)+1)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(checkpoint19 x).deriv]
    have hp0 : 0 < (x-(-2)) := by linarith
    have hp1 : 0 < ((3)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 3*(x-(-2))*((3)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(checkpoint19 x).deriv]
    have hp0 : 0 < (x-(-2)) := by linarith
    have hp1 : 0 < (x-(3)) := by linarith
    convert (show 0 < 3*(x-(-2))*(x-(3)) by positivity) using 1 <;> ring

theorem exercise224Turning1 : IsLocalMin (fun u : ℝ => u^2-6*u) (3) := by
  apply law9Min (f := fun u : ℝ => u^2-6*u) (a := (3)-1) (c := 3) (b := (3)+1)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(exercise224 x).deriv]
    have hp0 : 0 < ((3)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 2*((3)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(exercise224 x).deriv]
    have hp0 : 0 < (x-(3)) := by linarith
    convert (show 0 < 2*(x-(3)) by positivity) using 1 <;> ring

theorem exercise225Turning1 : IsLocalMax (fun u : ℝ => u^3-6*u^2) (0) := by
  apply law9 (f := fun u : ℝ => u^3-6*u^2) (a := (0)-1) (c := 0) (b := 4)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(exercise225 x).deriv]
    have hp0 : 0 < ((0)-x) := by linarith
    have hp1 : 0 < ((4)-x) := by linarith
    convert (show 0 < 3*((0)-x)*((4)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(exercise225 x).deriv]
    have hp0 : 0 < (x-(0)) := by linarith
    have hp1 : 0 < ((4)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 3*(x-(0))*((4)-x) by positivity) using 1 <;> ring

theorem exercise225Turning2 : IsLocalMin (fun u : ℝ => u^3-6*u^2) (4) := by
  apply law9Min (f := fun u : ℝ => u^3-6*u^2) (a := 0) (c := 4) (b := (4)+1)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(exercise225 x).deriv]
    have hp0 : 0 < (x-(0)) := by linarith
    have hp1 : 0 < ((4)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 3*(x-(0))*((4)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(exercise225 x).deriv]
    have hp0 : 0 < (x-(0)) := by linarith
    have hp1 : 0 < (x-(4)) := by linarith
    convert (show 0 < 3*(x-(0))*(x-(4)) by positivity) using 1 <;> ring

theorem exercise226Turning3 : IsLocalMin (fun u : ℝ => u^4-6*u^3) (9/2) := by
  apply law9Min (f := fun u : ℝ => u^4-6*u^3) (a := 0) (c := 9/2) (b := (9/2)+1)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(exercise226 x).deriv]
    have hp0 : 0 < (x-(0)) := by linarith
    have hp1 : 0 < ((9/2)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 4*(x-(0))*(x-(0))*((9/2)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(exercise226 x).deriv]
    have hp0 : 0 < (x-(0)) := by linarith
    have hp1 : 0 < (x-(9/2)) := by linarith
    convert (show 0 < 4*(x-(0))*(x-(0))*(x-(9/2)) by positivity) using 1 <;> ring

theorem exercise227Turning1 : IsLocalMax (fun u : ℝ => u^11-6*u^10) (0) := by
  apply law9 (f := fun u : ℝ => u^11-6*u^10) (a := (0)-1) (c := 0) (b := 60/11)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(exercise227 x).deriv]
    have hp0 : 0 < ((0)-x) := by linarith
    have hp1 : 0 < ((60/11)-x) := by linarith
    convert (show 0 < 11*((0)-x)^9*((60/11)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(exercise227 x).deriv]
    have hp0 : 0 < (x-(0)) := by linarith
    have hp1 : 0 < ((60/11)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 11*(x-(0))^9*((60/11)-x) by positivity) using 1 <;> ring

theorem exercise227Turning2 : IsLocalMin (fun u : ℝ => u^11-6*u^10) (60/11) := by
  apply law9Min (f := fun u : ℝ => u^11-6*u^10) (a := 0) (c := 60/11) (b := (60/11)+1)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(exercise227 x).deriv]
    have hp0 : 0 < (x-(0)) := by linarith
    have hp1 : 0 < ((60/11)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 11*(x-(0))^9*((60/11)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(exercise227 x).deriv]
    have hp0 : 0 < (x-(0)) := by linarith
    have hp1 : 0 < (x-(60/11)) := by linarith
    convert (show 0 < 11*(x-(0))^9*(x-(60/11)) by positivity) using 1 <;> ring


theorem exercise228Turning1 : IsLocalMin (fun u : ℝ => u+u^2-u^3) (-1/3) := by
  apply law9Min (f := fun u : ℝ => u+u^2-u^3) (a := (-1/3)-1) (c := -1/3) (b := 1)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(exercise228 x).deriv]
    have hp0 : 0 < ((-1/3)-x) := by linarith
    have hp1 : 0 < ((1)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 3*((-1/3)-x)*((1)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(exercise228 x).deriv]
    have hp0 : 0 < (x-(-1/3)) := by linarith
    have hp1 : 0 < ((1)-x) := by linarith
    convert (show 0 < 3*(x-(-1/3))*((1)-x) by positivity) using 1 <;> ring

theorem exercise228Turning2 : IsLocalMax (fun u : ℝ => u+u^2-u^3) (1) := by
  apply law9 (f := fun u : ℝ => u+u^2-u^3) (a := -1/3) (c := 1) (b := (1)+1)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(exercise228 x).deriv]
    have hp0 : 0 < (x-(-1/3)) := by linarith
    have hp1 : 0 < ((1)-x) := by linarith
    convert (show 0 < 3*(x-(-1/3))*((1)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(exercise228 x).deriv]
    have hp0 : 0 < (x-(-1/3)) := by linarith
    have hp1 : 0 < (x-(1)) := by linarith
    apply neg_pos.mp
    convert (show 0 < 3*(x-(-1/3))*(x-(1)) by positivity) using 1 <;> ring

theorem exercise229Turning1 : IsLocalMin (fun u : ℝ => u^2+u+1) (-1/2) := by
  apply law9Min (f := fun u : ℝ => u^2+u+1) (a := (-1/2)-1) (c := -1/2) (b := (-1/2)+1)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(exercise229 x).deriv]
    have hp0 : 0 < ((-1/2)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 2*((-1/2)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(exercise229 x).deriv]
    have hp0 : 0 < (x-(-1/2)) := by linarith
    convert (show 0 < 2*(x-(-1/2)) by positivity) using 1 <;> ring

theorem exercise230Turning1 : IsLocalMin (fun u : ℝ => u^3+u^4) (-3/4) := by
  apply law9Min (f := fun u : ℝ => u^3+u^4) (a := (-3/4)-1) (c := -3/4) (b := 0)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(exercise230 x).deriv]
    have hp0 : 0 < ((-3/4)-x) := by linarith
    have hp1 : 0 < ((0)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 4*((-3/4)-x)*((0)-x)*((0)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(exercise230 x).deriv]
    have hp0 : 0 < (x-(-3/4)) := by linarith
    have hp1 : 0 < ((0)-x) := by linarith
    convert (show 0 < 4*(x-(-3/4))*((0)-x)*((0)-x) by positivity) using 1 <;> ring

theorem exercise234Turning1 : IsLocalMin (fun u : ℝ => (u-2)^2*(u-4)^2) (2) := by
  apply law9Min (f := fun u : ℝ => (u-2)^2*(u-4)^2) (a := (2)-1) (c := 2) (b := 3)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(exercise234 x).deriv]
    have hp0 : 0 < ((2)-x) := by linarith
    have hp1 : 0 < ((3)-x) := by linarith
    have hp2 : 0 < ((4)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 4*((2)-x)*((3)-x)*((4)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(exercise234 x).deriv]
    have hp0 : 0 < (x-(2)) := by linarith
    have hp1 : 0 < ((3)-x) := by linarith
    have hp2 : 0 < ((4)-x) := by linarith
    convert (show 0 < 4*(x-(2))*((3)-x)*((4)-x) by positivity) using 1 <;> ring

theorem exercise234Turning2 : IsLocalMax (fun u : ℝ => (u-2)^2*(u-4)^2) (3) := by
  apply law9 (f := fun u : ℝ => (u-2)^2*(u-4)^2) (a := 2) (c := 3) (b := 4)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(exercise234 x).deriv]
    have hp0 : 0 < (x-(2)) := by linarith
    have hp1 : 0 < ((3)-x) := by linarith
    have hp2 : 0 < ((4)-x) := by linarith
    convert (show 0 < 4*(x-(2))*((3)-x)*((4)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(exercise234 x).deriv]
    have hp0 : 0 < (x-(2)) := by linarith
    have hp1 : 0 < (x-(3)) := by linarith
    have hp2 : 0 < ((4)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 4*(x-(2))*(x-(3))*((4)-x) by positivity) using 1 <;> ring

theorem exercise234Turning3 : IsLocalMin (fun u : ℝ => (u-2)^2*(u-4)^2) (4) := by
  apply law9Min (f := fun u : ℝ => (u-2)^2*(u-4)^2) (a := 3) (c := 4) (b := (4)+1)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(exercise234 x).deriv]
    have hp0 : 0 < (x-(2)) := by linarith
    have hp1 : 0 < (x-(3)) := by linarith
    have hp2 : 0 < ((4)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 4*(x-(2))*(x-(3))*((4)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(exercise234 x).deriv]
    have hp0 : 0 < (x-(2)) := by linarith
    have hp1 : 0 < (x-(3)) := by linarith
    have hp2 : 0 < (x-(4)) := by linarith
    convert (show 0 < 4*(x-(2))*(x-(3))*(x-(4)) by positivity) using 1 <;> ring

theorem example28Turning1 : IsLocalMax (fun u : ℝ => (u-1)^2*(u+2)) (-1) := by
  apply law9 (f := fun u : ℝ => (u-1)^2*(u+2)) (a := (-1)-1) (c := -1) (b := 1)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(example28 x).deriv]
    have hp0 : 0 < ((-1)-x) := by linarith
    have hp1 : 0 < ((1)-x) := by linarith
    convert (show 0 < 3*((-1)-x)*((1)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(example28 x).deriv]
    have hp0 : 0 < (x-(-1)) := by linarith
    have hp1 : 0 < ((1)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 3*(x-(-1))*((1)-x) by positivity) using 1 <;> ring


theorem example28Turning2 : IsLocalMin (fun u : ℝ => (u-1)^2*(u+2)) (1) := by
  apply law9Min (f := fun u : ℝ => (u-1)^2*(u+2)) (a := -1) (c := 1) (b := (1)+1)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(example28 x).deriv]
    have hp0 : 0 < (x-(-1)) := by linarith
    have hp1 : 0 < ((1)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 3*(x-(-1))*((1)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(example28 x).deriv]
    have hp0 : 0 < (x-(-1)) := by linarith
    have hp1 : 0 < (x-(1)) := by linarith
    convert (show 0 < 3*(x-(-1))*(x-(1)) by positivity) using 1 <;> ring

theorem checkpoint27Turning1 : IsLocalMin (fun u : ℝ => (u-1)^3*(u+2)) (-5/4) := by
  apply law9Min (f := fun u : ℝ => (u-1)^3*(u+2)) (a := (-5/4)-1) (c := -5/4) (b := 1)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(checkpoint27 x).deriv]
    have hp0 : 0 < ((-5/4)-x) := by linarith
    have hp1 : 0 < ((1)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 4*((-5/4)-x)*((1)-x)*((1)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(checkpoint27 x).deriv]
    have hp0 : 0 < (x-(-5/4)) := by linarith
    have hp1 : 0 < ((1)-x) := by linarith
    convert (show 0 < 4*(x-(-5/4))*((1)-x)*((1)-x) by positivity) using 1 <;> ring

theorem exercise294Turning1 : IsLocalMin (fun u : ℝ => 3*u^2+2*u+4) (-1/3) := by
  apply law9Min (f := fun u : ℝ => 3*u^2+2*u+4) (a := (-1/3)-1) (c := -1/3) (b := (-1/3)+1)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(exercise294 x).deriv]
    have hp0 : 0 < ((-1/3)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 6*((-1/3)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(exercise294 x).deriv]
    have hp0 : 0 < (x-(-1/3)) := by linarith
    convert (show 0 < 6*(x-(-1/3)) by positivity) using 1 <;> ring

theorem exercise295Turning1 : IsLocalMax (fun u : ℝ => u^3-3*u^2+4) (0) := by
  apply law9 (f := fun u : ℝ => u^3-3*u^2+4) (a := (0)-1) (c := 0) (b := 2)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(exercise295 x).deriv]
    have hp0 : 0 < ((0)-x) := by linarith
    have hp1 : 0 < ((2)-x) := by linarith
    convert (show 0 < 3*((0)-x)*((2)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(exercise295 x).deriv]
    have hp0 : 0 < (x-(0)) := by linarith
    have hp1 : 0 < ((2)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 3*(x-(0))*((2)-x) by positivity) using 1 <;> ring

theorem exercise295Turning2 : IsLocalMin (fun u : ℝ => u^3-3*u^2+4) (2) := by
  apply law9Min (f := fun u : ℝ => u^3-3*u^2+4) (a := 0) (c := 2) (b := (2)+1)
    (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
  · rintro x ⟨hl,hr⟩
    rw [(exercise295 x).deriv]
    have hp0 : 0 < (x-(0)) := by linarith
    have hp1 : 0 < ((2)-x) := by linarith
    apply neg_pos.mp
    convert (show 0 < 3*(x-(0))*((2)-x) by positivity) using 1 <;> ring
  · rintro x ⟨hl,hr⟩
    rw [(exercise295 x).deriv]
    have hp0 : 0 < (x-(0)) := by linarith
    have hp1 : 0 < (x-(2)) := by linarith
    convert (show 0 < 3*(x-(0))*(x-(2)) by positivity) using 1 <;> ring

end PhysicsDegree.Applications.Shape
end
