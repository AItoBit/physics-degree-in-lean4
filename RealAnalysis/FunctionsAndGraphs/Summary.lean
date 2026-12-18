import Mathlib.Algebra.Polynomial.Degree.Operations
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
namespace PhysicsDegree.Calculus.Summary

/-! ## Chapter 1 review (chapter PDF pp. 114–115)
Natural domains and interval endpoints remain explicit. -/

theorem exercise310 : ¬ Function.Injective (fun x : ℝ => x^2) := by
  intro h
  have he : (-1 : ℝ)=1 := h (by norm_num)
  norm_num at he

theorem exercise311 : ∃ f g : ℝ → ℝ, f ∘ g ≠ g ∘ f := by
  refine ⟨fun x => x+1, fun x => x^2, ?_⟩
  intro h
  have he := congrFun h 1
  norm_num [Function.comp] at he

def Vertical (R : ℝ → ℝ → Prop) : Prop :=
  ∀ x y z, R x y → R x z → y=z

def Horizontal (R : ℝ → ℝ → Prop) : Prop :=
  ∀ x z y, R x y → R z y → x=z

/-- 312. The function is defined on the projection of the relation,
so no totality assumption on all real numbers is necessary. -/
theorem exercise312 (R : ℝ → ℝ → Prop) (hv : Vertical R) (hh : Horizontal R) :
    ∃ f : {x : ℝ // ∃ y, R x y} → ℝ, Function.Injective f ∧
      ∀ x y, R x.val y ↔ f x = y := by
  let f : {x : ℝ // ∃ y, R x y} → ℝ := fun x => Classical.choose x.property
  have graph (x : {x : ℝ // ∃ y, R x y}) : R x.val (f x) := Classical.choose_spec x.property
  refine ⟨f, ?_, ?_⟩
  · intro x z h
    apply Subtype.ext
    exact hh _ _ (f z) (h ▸ graph x) (graph z)
  · intro x y
    exact ⟨hv _ _ _ (graph x), fun h => h ▸ graph x⟩

theorem exercise313 : ∃ R : ℝ → ℝ → Prop, Horizontal R ∧ ¬ Vertical R := by
  refine ⟨fun x y => x=y^2, fun _ _ _ hx hz => hx.trans hz.symm, ?_⟩
  intro h
  have he := h 1 1 (-1) (by norm_num) (by norm_num)
  norm_num at he

def reviewF (x : ℝ) := x^2+2*x-3
def reviewG (x : ℝ) := Real.log (x-5)
def reviewH (x : ℝ) := 1/(x+4)

theorem exercise314 (x y : ℝ) :
    (x+4 ≠ 0 ↔ x ≠ -4) ∧ ((∃ t, t ≠ -4 ∧ reviewH t=y) ↔ y ≠ 0) := by
  refine ⟨not_congr (by constructor <;> intro h <;> linarith), ?_⟩
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact div_ne_zero one_ne_zero (fun h => ht (by linarith))
  · intro hy
    refine ⟨1/y-4, ?_, ?_⟩
    · have h := div_ne_zero (one_ne_zero : (1:ℝ) ≠ 0) hy
      intro e
      exact h (by linarith)
    · rw [reviewH, sub_add_cancel, one_div, one_div, inv_inv]

theorem exercise315 (x y : ℝ) :
    (0 < x-5 ↔ 5 < x) ∧ ∃ t, 5 < t ∧ reviewG t=y := by
  exact ⟨sub_pos, Real.exp y+5, by linarith [Real.exp_pos y],
    by rw [reviewG, add_sub_cancel_right, Real.log_exp]⟩

theorem exercise316 (x y : ℝ) :
    (reviewF x + 4 ≠ 0 ↔ x ≠ -1) ∧
    ((∃ t, t ≠ -1 ∧ reviewH (reviewF t)=y) ↔ 0 < y) := by
  have hs (t : ℝ) : reviewF t+4=(t+1)^2 := by unfold reviewF; ring
  constructor
  · rw [hs]
    constructor
    · intro h e; apply h; rw [e]; norm_num
    · intro h; exact pow_ne_zero 2 (fun e => h (by linarith))
  · constructor
    · rintro ⟨t,ht,rfl⟩
      rw [reviewH, hs]
      exact one_div_pos.mpr (sq_pos_of_ne_zero (fun e => ht (by linarith)))
    · intro h
      have hp : 0 < 1/y := by positivity
      refine ⟨Real.sqrt (1/y)-1, ?_, ?_⟩
      · intro he; linarith [Real.sqrt_pos.mpr hp]
      · rw [reviewH, hs, sub_add_cancel, Real.sq_sqrt hp.le, one_div, one_div, inv_inv]

theorem exercise317 (x y : ℝ) :
    (5 < reviewF x ↔ x < -4 ∨ 2 < x) ∧
    ∃ t, (t < -4 ∨ 2 < t) ∧ reviewG (reviewF t)=y := by
  simp only [reviewG, reviewF]
  constructor
  · constructor
    · intro h
      by_contra! h'
      nlinarith [h'.1,h'.2]
    · rintro (h|h) <;> nlinarith
  · have hp := Real.exp_pos y
    have hs := Real.sq_sqrt (by linarith : 0 ≤ Real.exp y + 9)
    refine ⟨Real.sqrt (Real.exp y+9)-1, Or.inr ?_, ?_⟩
    · nlinarith [Real.sqrt_nonneg (Real.exp y+9)]
    · rw [show (Real.sqrt (Real.exp y+9)-1)^2+2*(Real.sqrt (Real.exp y+9)-1)-3-5 =
          Real.exp y by nlinarith, Real.log_exp]

/-- 318. The displayed quadratic has leading coefficient two, degree two. -/
theorem exercise318 (x : ℝ) :
    (2 : ℝ)*0^2+9*0-5 = -5 ∧
    (2*x^2+9*x-5=0 ↔ x=1/2 ∨ x= -5) := by
  refine ⟨by norm_num, ?_⟩
  rw [show 2*x^2+9*x-5=(2*x-1)*(x+5) by ring, mul_eq_zero]
  constructor <;> rintro (h|h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

/-- 319. The displayed cubic is monic, degree three. -/
theorem exercise319 (x : ℝ) :
    (0 : ℝ)^3+2*0^2-2*0 = 0 ∧
    (x^3+2*x^2-2*x=0 ↔ x=0 ∨ x= -1-Real.sqrt 3 ∨ x= -1+Real.sqrt 3) := by
  have h : x^3+2*x^2-2*x =
      x*((x-(-1-Real.sqrt 3))*(x-(-1+Real.sqrt 3))) := by
    have he : (x-(-1-Real.sqrt 3))*(x-(-1+Real.sqrt 3)) = x^2+2*x-2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [he]; ring
  rw [h]
  simp [mul_eq_zero, sub_eq_zero]

theorem exercise320 (x : ℝ) (hx : Real.cos x ≠ 0) :
    Real.tan x^2/(1/Real.cos x)^2+Real.cos x^2 = 1 := by
  have h : Real.tan x^2/(1/Real.cos x)^2 = Real.sin x^2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  rw [h, Real.sin_sq_add_cos_sq]

/-- 321. The printed equals sign is interpreted literally. This is a
condition, not an identity. At zero its two sides are one and zero. -/
theorem exercise321 (x : ℝ) :
    (Real.cos (2*x)=Real.sin x^2 ↔ Real.sin x^2=1/3) ∧
    Real.cos (2*0) ≠ Real.sin 0^2 := by
  rw [Real.cos_two_mul]
  exact ⟨by constructor <;> intro h <;> linarith [Real.sin_sq_add_cos_sq x], by norm_num⟩

/-- Fold the specified interval onto the principal interval of cosine. -/
def foldedAngle (x : ℝ) :=
  if |x| ≤ Real.pi then |x| else 2*Real.pi-|x|

theorem foldProperties (x : ℝ) (hx : |x| ≤ 2*Real.pi) :
    foldedAngle x ∈ Set.Icc (0:ℝ) Real.pi ∧ Real.cos (foldedAngle x)=Real.cos x := by
  have he : Real.cos |x| = Real.cos x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg]
  unfold foldedAngle
  split_ifs with h
  · exact ⟨⟨abs_nonneg _, h⟩, he⟩
  · exact ⟨⟨by linarith, by linarith⟩, by rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, he]; ring⟩

theorem foldEquals (x a : ℝ) (ha : 0 ≤ a) (hu : a ≤ Real.pi) :
    foldedAngle x=a ↔ |x|=a ∨ |x|=2*Real.pi-a := by
  unfold foldedAngle
  split_ifs with h
  · constructor
    · exact Or.inl
    · rintro (e|e) <;> linarith
  · constructor
    · intro e; right; linarith
    · rintro (e|e) <;> linarith

theorem exercise322 (x : ℝ) (hx : |x| ≤ 2*Real.pi) :
    6*Real.cos x^2-3=0 ↔
      (|x|=Real.pi/4 ∨ |x|=2*Real.pi-Real.pi/4) ∨
      (|x|=3*Real.pi/4 ∨ |x|=2*Real.pi-3*Real.pi/4) := by
  have hp := Real.pi_pos
  obtain ⟨hi,he⟩ := foldProperties x hx
  have ha : Real.pi/4 ∈ Set.Icc (0:ℝ) Real.pi := ⟨by linarith,by linarith⟩
  have hb : 3*Real.pi/4 ∈ Set.Icc (0:ℝ) Real.pi := ⟨by linarith,by linarith⟩
  rw [← foldEquals x _ ha.1 ha.2, ← foldEquals x _ hb.1 hb.2]
  have hc : Real.cos (3*Real.pi/4) = -(Real.sqrt 2/2) := by
    rw [show 3*Real.pi/4=Real.pi-Real.pi/4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  constructor
  · intro h
    have hz : (Real.cos x-Real.sqrt 2/2)*(Real.cos x+Real.sqrt 2/2)=0 := by nlinarith
    rcases mul_eq_zero.mp hz with h₁|h₂
    · left; apply Real.strictAntiOn_cos.injOn hi ha; rw [he, Real.cos_pi_div_four]; linarith
    · right; apply Real.strictAntiOn_cos.injOn hi hb; rw [he,hc]; linarith
  · rintro (h|h)
    · rw [← he,h,Real.cos_pi_div_four]; nlinarith
    · rw [← he,h,hc]; nlinarith

theorem exercise323 (x : ℝ) (hx : |x| ≤ 2*Real.pi) :
    Real.cos x ≠ 0 ∧ (1/Real.cos x)^2-2*(1/Real.cos x)+1=0 ↔
      x=0 ∨ |x|=2*Real.pi := by
  obtain ⟨hi,he⟩ := foldProperties x hx
  have hf := foldEquals x 0 le_rfl Real.pi_pos.le
  rw [abs_eq_zero,sub_zero] at hf
  rw [← hf]
  constructor
  · rintro ⟨hn,h⟩
    have hu : 1/Real.cos x = 1 := by nlinarith
    apply Real.strictAntiOn_cos.injOn hi ⟨le_rfl,Real.pi_pos.le⟩
    rw [he, Real.cos_zero]
    linarith [(div_eq_iff hn).mp hu]
  · intro h
    rw [← he,h,Real.cos_zero]
    norm_num

theorem exercise324 (x : ℝ) :
    (5 : ℝ)^x = 16 ↔ x = Real.log 16/Real.log 5 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ)<5)
  rw [eq_div_iff hp.ne']
  constructor
  · intro h
    rw [← h, Real.log_rpow (by norm_num : (0:ℝ)<5)]
  · intro h
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<5), mul_comm, h,
      Real.exp_log (by norm_num : (0:ℝ)<16)]

theorem exercise325 (x : ℝ) :
    0 < x+4 ∧ Real.logb 2 (x+4)=3 ↔ x=4 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have he : Real.log 8 = 3*Real.log 2 := by
    rw [show (8:ℝ) = 2^(3:ℕ) by norm_num,Real.log_pow]
    norm_num
  rw [Real.logb,div_eq_iff hp.ne',← he]
  constructor
  · rintro ⟨h,e⟩
    have hh := congrArg Real.exp e
    rw [Real.exp_log h,Real.exp_log (by norm_num : (0:ℝ)<8)] at hh
    linarith
  · intro h; rw [h]; norm_num

theorem exercise326 : ¬ Function.Injective (fun x : ℝ => x^2+2*x+1) := by
  intro h
  have he : (-2 : ℝ)=0 := h (by norm_num)
  norm_num at he

theorem exercise327 :
    Set.InjOn (fun x : ℝ => 1/x) {x | x ≠ 0} ∧
    ∀ x : ℝ, x ≠ 0 → 1/x ≠ 0 ∧ 1/(1/x)=x := by
  constructor
  · intro x _ y _ h
    simpa using h
  · intro x h
    simp [h]

theorem exercise328 (x y : ℝ) :
    (0 ≤ 9-x ↔ x ≤ 9) ∧ (x ≤ 9 → 9-(Real.sqrt (9-x))^2=x) ∧
    (0 ≤ y → 9-y^2 ≤ 9 ∧ Real.sqrt (9-(9-y^2))=y) := by
  refine ⟨sub_nonneg, ?_, ?_⟩
  · intro hx; rw [Real.sq_sqrt (sub_nonneg.mpr hx)]; ring
  · intro hy; exact ⟨by nlinarith, by rw [sub_sub_cancel, Real.sqrt_sq hy]⟩

def parabola (x : ℝ) := x^2+3*x+4

/-- 329. Both maximal monotone branches and their two inverse choices. -/
theorem exercise329 (x y : ℝ) :
    (x ≥ -3/2 → -3/2+Real.sqrt (parabola x-7/4)=x) ∧
    (x ≤ -3/2 → -3/2-Real.sqrt (parabola x-7/4)=x) ∧
    (7/4 ≤ y → parabola (-3/2+Real.sqrt (y-7/4))=y ∧
      parabola (-3/2-Real.sqrt (y-7/4))=y) ∧
    (x ≠ -3/2 → parabola (-3-x)=parabola x ∧ -3-x ≠ x) := by
  unfold parabola
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    rw [show x^2+3*x+4-7/4=(x+3/2)^2 by ring, Real.sqrt_sq (by linarith : 0 ≤ x+3/2)]
    ring
  · intro h
    rw [show x^2+3*x+4-7/4=(-x-3/2)^2 by ring, Real.sqrt_sq (by linarith : 0 ≤ -x-3/2)]
    ring
  · intro h
    constructor <;> nlinarith [Real.sq_sqrt (sub_nonneg.mpr h)]
  · exact fun h => ⟨by ring, fun he => h (by linarith)⟩

/-- 330. Uniform motion, no additional turns between measurements.
Radius times angle divided by time converted to miles per hour. -/
theorem exercise330 :
    ((1/2 : ℝ)*(55*Real.pi/180))/5*3600 = 110*Real.pi := by ring

/-- 331. Recover the linear cost function from the two quoted prices.
Sales revenue covers the cost exactly at 100 shirts. -/
theorem exercise331 (a b x : ℝ) (ha : a*20+b=440) (hb : a*100+b=1000) :
    a=7 ∧ b=300 ∧ (10*x=a*x+b ↔ x=100) := by
  have he : a=7 := by linarith
  have hf : b=300 := by linarith
  rw [he,hf]
  exact ⟨rfl,rfl,by constructor <;> intro h <;> linarith⟩

/-- 332. The inverse gives the number of shirts affordable at the quoted cost. -/
theorem exercise332 (x C : ℝ) :
    (7*x+300=C ↔ x=(C-300)/7) ∧ ((8000:ℝ)-300)/7=1100 :=
  ⟨by constructor <;> intro h <;> linarith, by norm_num⟩

def population (t : ℝ) := 82.5-67.5*Real.cos (Real.pi/6*t)

/-- 333. Distances from New Year in months, folded at midsummer. -/
theorem exercise333 (t : ℝ) (hl : 0 ≤ t) (hu : t ≤ 12) :
    (population t < 20 ↔ min t (12-t) < 6*Real.arccos (25/27)/Real.pi) ∧
    (140 < population t ↔ 6*Real.arccos (-23/27)/Real.pi < min t (12-t)) := by
  have hp := Real.pi_pos
  let s := Real.pi/6*min t (12-t)
  have hi : s ∈ Set.Icc (0:ℝ) Real.pi := by
    unfold s
    rw [min_def]
    split_ifs <;> constructor <;> nlinarith
  have hc : Real.cos (Real.pi/6*t) = Real.cos s := by
    unfold s
    rw [min_def]
    split_ifs
    · rfl
    · rw [show Real.pi/6*(12-t)=2*Real.pi-Real.pi/6*t by ring,Real.cos_sub,
        Real.cos_two_pi, Real.sin_two_pi]; ring
  have h₁ : Real.arccos (25/27) ∈ Set.Icc (0:ℝ) Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have h₂ : Real.arccos (-23/27) ∈ Set.Icc (0:ℝ) Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have e₁ := Real.strictAntiOn_cos.lt_iff_gt h₁ hi
  have e₂ := Real.strictAntiOn_cos.lt_iff_gt hi h₂
  rw [Real.cos_arccos (by norm_num : (-1:ℝ) ≤ 25/27) (by norm_num)] at e₁
  rw [Real.cos_arccos (by norm_num : (-1:ℝ) ≤ -23/27) (by norm_num)] at e₂
  unfold population
  rw [hc, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor
  · exact (show 82.5-67.5*Real.cos s < 20 ↔ 25/27 < Real.cos s by
      constructor <;> intro h <;> linarith).trans (e₁.trans (by unfold s; constructor <;> intro h <;> linarith))
  · exact (show 140 < 82.5-67.5*Real.cos s ↔ Real.cos s < -23/27 by
      constructor <;> intro h <;> linarith).trans (e₂.trans (by unfold s; constructor <;> intro h <;> linarith))

def growingPopulation (t : ℝ) := population t+t

/-- 334. Characterize the first hitting time as a unique crossing
on the rising half-cycle between months 50 and 54. -/
theorem exercise334 :
    ∃ t : ℝ, 50 < t ∧ t < 54 ∧ growingPopulation t = 200 ∧
      ∀ u : ℝ, 0 ≤ u → u < t → growingPopulation u < 200 := by
  have hp := Real.pi_pos
  have he (u : ℝ) : Real.cos (Real.pi/6*u) = Real.cos (Real.pi/6*(u-48)) := by
    rw [show Real.pi/6*u=Real.pi/6*(u-48)+2*Real.pi+2*Real.pi+2*Real.pi+2*Real.pi by ring]
    simp only [Real.cos_add_two_pi]
  have h₀ : growingPopulation 50 < 200 := by
    unfold growingPopulation population
    rw [he,show Real.pi/6*(50-48)=Real.pi/3 by ring, Real.cos_pi_div_three]
    norm_num
  have h₁ : 200 < growingPopulation 54 := by
    unfold growingPopulation population
    rw [he,show Real.pi/6*(54-48)=Real.pi by ring, Real.cos_pi]
    norm_num
  have hc : Continuous growingPopulation := by
    unfold growingPopulation population
    exact (continuous_const.sub (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).add continuous_id
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc (by norm_num : (50:ℝ) ≤ 54)
    hc.continuousOn (show (200:ℝ) ∈ Set.Icc _ _ from ⟨h₀.le,h₁.le⟩)
  have ht0 : 50 < t := lt_of_le_of_ne ht.1 (fun h => h₀.ne (by rw [h,ht']))
  have ht1 : t < 54 := lt_of_le_of_ne ht.2 (fun h => h₁.ne (by rw [← h,ht']))
  refine ⟨t,ht0,ht1,ht',?_⟩
  intro u _ hu
  by_cases hw : u < 50
  · unfold growingPopulation population
    linarith [Real.neg_one_le_cos (Real.pi/6*u)]
  · have hi : Real.pi/6*(u-48) ∈ Set.Icc (0:ℝ) Real.pi := by constructor <;> nlinarith
    have hj : Real.pi/6*(t-48) ∈ Set.Icc (0:ℝ) Real.pi := by constructor <;> nlinarith
    have hlt := Real.strictAntiOn_cos hi hj (by nlinarith)
    unfold growingPopulation population at ht' ⊢
    rw [he t] at ht'
    rw [he u]
    linarith

/-- 335. Carbon fraction after 2000 years, converted to percentage. -/
theorem exercise335 :
    100*Real.exp (-0.0001210*2000)=100*Real.exp (-0.242) := by
  rw [show (-0.0001210:ℝ)*2000= -0.242 by norm_num]

/-- 336. Recover age in years from a positive fraction. -/
theorem exercise336 (t y : ℝ) (hy : 0 < y) :
    (Real.exp (-0.0001210*t)=y ↔ t=Real.log y/(-0.0001210)) ∧
    (Real.exp (-0.0001210*t)=1/4 ↔ t=Real.log 4/0.0001210) := by
  have inverse (q : ℝ) (hq : 0 < q) :
      Real.exp (-0.0001210*t)=q ↔ t=Real.log q/(-0.0001210) := by
    rw [eq_div_iff (by norm_num : (-0.0001210:ℝ) ≠ 0)]
    constructor
    · intro h; rw [← h,Real.log_exp,mul_comm]
    · intro h; rw [mul_comm,h,Real.exp_log hq]
  refine ⟨inverse y hy, ?_⟩
  rw [inverse _ (by norm_num), one_div, Real.log_inv, neg_div_neg_eq]

/-! ## Polynomial degree certificates, inverse domains and numerical error bounds -/

open Polynomial in
theorem exercise318Degree :
    (C (2 : ℝ) * X^2 + C 9 * X - C 5).natDegree = 2 := by
  have ha := natDegree_C_mul_X_pow 2 (2 : ℝ) (by norm_num)
  have hb := natDegree_C_mul_X (9 : ℝ) (by norm_num)
  have hc : (C (2 : ℝ) * X^2 + C 9 * X).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt,ha]
    rw [ha,hb]; norm_num
  rw [natDegree_sub_eq_left_of_natDegree_lt,hc]
  rw [hc,natDegree_C]; norm_num

open Polynomial in
theorem exercise319Degree :
    ((X : Polynomial ℝ)^3 + C 2 * X^2 - C 2 * X).natDegree = 3 := by
  have ha : ((X : Polynomial ℝ)^3).natDegree = 3 := natDegree_X_pow 3
  have hb := natDegree_C_mul_X_pow 2 (2 : ℝ) (by norm_num)
  have hc := natDegree_C_mul_X (2 : ℝ) (by norm_num)
  have hd : ((X : Polynomial ℝ)^3 + C 2 * X^2).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt,ha]
    rw [ha,hb]; norm_num
  rw [natDegree_sub_eq_left_of_natDegree_lt,hd]
  rw [hd,hc]; norm_num

/-- 328. The full natural domain works. Any domain on which every
radicand is real-admissible is contained in this one. -/
theorem exercise328Maximal :
    Set.InjOn (fun x : ℝ => Real.sqrt (9-x)) (Set.Iic 9) ∧
    (∀ D : Set ℝ, (∀ t ∈ D, 0 ≤ 9-t) → D ⊆ Set.Iic 9) ∧
    (∀ y : ℝ, (∃ x : ℝ, x ≤ 9 ∧ Real.sqrt (9-x)=y) ↔ 0 ≤ y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb he
    have e₁ := (exercise328 a 0).2.1 ha
    have e₂ := (exercise328 b 0).2.1 hb
    dsimp only at he
    rw [he] at e₁
    exact e₁.symm.trans e₂
  · intro D h x hx
    exact sub_nonneg.mp (h x hx)
  · intro y
    constructor
    · rintro ⟨x,_,rfl⟩
      exact Real.sqrt_nonneg _
    · intro hy
      exact ⟨9-y^2, (exercise328 0 y).2.2 hy⟩

/-- 329. The two branches are maximal even among arbitrary sets.
Adding a single point on the opposite side repeats a value. -/
theorem exercise329Maximal :
    Set.InjOn parabola (Set.Ici (-3/2)) ∧
    Set.InjOn parabola (Set.Iic (-3/2)) ∧
    (∀ D : Set ℝ, Set.Ici (-3/2) ⊆ D → Set.InjOn parabola D →
      D = Set.Ici (-3/2)) ∧
    (∀ D : Set ℝ, Set.Iic (-3/2) ⊆ D → Set.InjOn parabola D →
      D = Set.Iic (-3/2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha b hb he
    have e₁ := (exercise329 a 0).1 ha
    have e₂ := (exercise329 b 0).1 hb
    dsimp only at he
    rw [he] at e₁
    exact e₁.symm.trans e₂
  · intro a ha b hb he
    have e₁ := (exercise329 a 0).2.1 ha
    have e₂ := (exercise329 b 0).2.1 hb
    dsimp only at he
    rw [he] at e₁
    exact e₁.symm.trans e₂
  · intro D sub inj
    refine Set.Subset.antisymm ?_ sub
    intro x hx
    change -3/2 ≤ x
    by_contra! h
    obtain ⟨he,hne⟩ := (exercise329 x 0).2.2.2 h.ne
    have hr : -3-x ∈ D := sub (show -3/2 ≤ -3-x by linarith)
    exact hne (inj hr hx he)
  · intro D sub inj
    refine Set.Subset.antisymm ?_ sub
    intro x hx
    change x ≤ -3/2
    by_contra! h
    obtain ⟨he,hne⟩ := (exercise329 x 0).2.2.2 h.ne'
    have hr : -3-x ∈ D := sub (show -3-x ≤ -3/2 by linarith)
    exact hne (inj hr hx he)

/-- 329. The common output interval and the location of each inverse. -/
theorem exercise329Range (y : ℝ) :
    ((∃ t, parabola t=y) ↔ 7/4 ≤ y) ∧
    (7/4 ≤ y → (∃ t, -3/2 ≤ t ∧ parabola t=y) ∧
      (∃ t, t ≤ -3/2 ∧ parabola t=y)) := by
  have hboth (h : 7/4 ≤ y) := (exercise329 0 y).2.2.1 h
  have hn := Real.sqrt_nonneg (y-7/4)
  constructor
  · constructor
    · rintro ⟨t,rfl⟩
      unfold parabola
      nlinarith [sq_nonneg (t+3/2)]
    · intro h
      exact ⟨_,(hboth h).1⟩
  · intro h
    exact ⟨⟨-3/2+Real.sqrt (y-7/4),by linarith,(hboth h).1⟩,
      ⟨-3/2-Real.sqrt (y-7/4),by linarith,(hboth h).2⟩⟩

/-- 335. Six terms of the exponential series with a certified remainder
put the percentage strictly inside the rounding bin for 78.51 percent. -/
theorem exercise335Rounded :
    |100*Real.exp (-0.0001210*2000)-78.51| < 0.005 := by
  rw [exercise335]
  have h := Real.exp_bound (x := -0.242) (n := 6) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- 336. For 25 percent remaining, the recovered age rounds to 11,457 years. -/
theorem exercise336Rounded (t : ℝ) (ht : Real.exp (-0.0001210*t) = 1/4) :
    |t-11457| < 1/2 := by
  have he := (exercise336 t 1 (by norm_num)).2.mp ht
  rw [he,Real.log_four_eq, show (0.0001210:ℝ) = 121/1000000 by norm_num]
  rw [show 2*Real.log 2/(121/1000000) = (2000000/121)*Real.log 2 by ring]
  exact abs_lt.mpr ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

end PhysicsDegree.Calculus.Summary
end
