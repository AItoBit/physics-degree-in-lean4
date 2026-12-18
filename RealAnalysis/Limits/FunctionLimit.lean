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
namespace PhysicsDegree.Limits.FunctionLimit

/-! ## §2.2. The limit of a function (chapter PDF pp. 13–37)

All finite limits use real-valued functions. The punctured filter excludes
the value at the base point, including any default value assigned by Lean
to division by zero. Graphs without formulas are modeled by explicit local
pieces. These models encode the indicated branches, not inferred global laws.
-/

def NoLimit (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ¬ ∃ L : ℝ, Tendsto f (𝓝[≠] a) (𝓝 L)

def VerticalAsymptote (f : ℝ → ℝ) (a : ℝ) : Prop :=
  Tendsto f (𝓝[<] a) atTop ∨ Tendsto f (𝓝[<] a) atBot ∨
  Tendsto f (𝓝[>] a) atTop ∨ Tendsto f (𝓝[>] a) atBot

theorem law1 (a c : ℝ) :
    Tendsto (fun x : ℝ => x) (𝓝[≠] a) (𝓝 a) ∧
    Tendsto (fun _ : ℝ => c) (𝓝[≠] a) (𝓝 c) :=
  ⟨tendsto_id.mono_left nhdsWithin_le_nhds, tendsto_const_nhds⟩

theorem law2 (f : ℝ → ℝ) (a : ℝ) (l : Filter ℝ) :
    Tendsto f (𝓝[≠] a) l ↔ Tendsto f (𝓝[<] a) l ∧ Tendsto f (𝓝[>] a) l := by
  rw [← nhdsLT_sup_nhdsGT, tendsto_sup]

theorem jump {f : ℝ → ℝ} {a L R : ℝ}
    (hl : Tendsto f (𝓝[<] a) (𝓝 L)) (hr : Tendsto f (𝓝[>] a) (𝓝 R))
    (hne : L ≠ R) : NoLimit f a := by
  rintro ⟨y,h⟩
  obtain ⟨h₁,h₂⟩ := (law2 _ _ _).mp h
  exact hne ((tendsto_nhds_unique hl h₁).trans (tendsto_nhds_unique h₂ hr))

theorem removePoint {f g : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousAt g a) (h : ∀ x, x ≠ a → g x = f x) :
    Tendsto f (𝓝[≠] a) (𝓝 (g a)) := by
  apply (hc.continuousWithinAt : ContinuousWithinAt g {a}ᶜ a).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact h x hx

theorem leftPiece {f : ℝ → ℝ} (a : ℝ) (g : ℝ → ℝ)
    (hc : ContinuousAt g a) (h : ∀ x, x < a → g x = f x) :
    Tendsto f (𝓝[<] a) (𝓝 (g a)) := by
  apply (hc.continuousWithinAt : ContinuousWithinAt g (Set.Iio a) a).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact h x hx

theorem rightPiece {f : ℝ → ℝ} (a : ℝ) (g : ℝ → ℝ)
    (hc : ContinuousAt g a) (h : ∀ x, a < x → g x = f x) :
    Tendsto f (𝓝[>] a) (𝓝 (g a)) := by
  apply (hc.continuousWithinAt : ContinuousWithinAt g (Set.Ioi a) a).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact h x hx

theorem nearby {f : ℝ → ℝ} (a : ℝ) (g : ℝ → ℝ)
    (hc : ContinuousAt g a) (h : ∀ᶠ x in 𝓝[≠] a, g x=f x) :
    Tendsto f (𝓝[≠] a) (𝓝 (g a)) :=
  (hc.continuousWithinAt : ContinuousWithinAt g {a}ᶜ a).tendsto.congr' h

theorem finiteUnique {f : ℝ → ℝ} {a l m : ℝ}
    (h : Tendsto f (𝓝[≠] a) (𝓝 l)) (g : Tendsto f (𝓝[≠] a) (𝓝 m)) :
    l = m := tendsto_nhds_unique h g

theorem opener :
    Tendsto (fun x : ℝ => (x^2-4)/(x-2)) (𝓝[≠] 2) (𝓝 4) := by
  have h := removePoint (a := 2) (g := fun x => x+2)
    (f := fun x => (x^2-4)/(x-2)) (by fun_prop)
    (fun x hx => (eq_div_iff (sub_ne_zero.mpr hx)).mpr (by ring))
  norm_num at h
  exact h

theorem example4 : Tendsto (fun x : ℝ => Real.sin x/x) (𝓝[≠] 0) (𝓝 1) :=
  Real.tendsto_sin_div_nhdsNE_zero

theorem example5 :
    Tendsto (fun x : ℝ => (Real.sqrt x-2)/(x-4)) (𝓝[≠] 4) (𝓝 (1/4)) := by
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have he : 1/(Real.sqrt 4+2) = 1/4 := by rw [hs]; norm_num
  rw [← he]
  apply nearby 4 (fun x => 1/(Real.sqrt x+2)) (by fun_prop (disch := positivity))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (by norm_num : (0:ℝ)<4))] with x hx hp
  change x ≠ 4 at hx
  apply (div_eq_div_iff (by positivity : Real.sqrt x+2 ≠ 0) (sub_ne_zero.mpr hx)).mpr
  nlinarith [Real.sq_sqrt (le_of_lt (show 0 < x from hp))]

theorem checkpoint4 :
    Tendsto (fun x : ℝ => (1/x-1)/(x-1)) (𝓝[≠] 1) (𝓝 (-1)) := by
  have h : ContinuousAt (fun x : ℝ => -1/x) 1 := by fun_prop (disch := norm_num)
  have he : (-1:ℝ)/1= -1 := by norm_num
  rw [← he]
  apply nearby 1 (fun x => -1/x) h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))] with x hx hp
  have hn := (show 0 < x from hp).ne'
  have hn' := sub_ne_zero.mpr (show x ≠ 1 from hx)
  field_simp <;> ring

/-- Figure 2.15. Changing one ordinate leaves the deleted limit unchanged. -/
theorem example6 (g : ℝ → ℝ) (hg : ContinuousAt g (-1)) (h : g (-1)=3) :
    let f := fun x : ℝ => if x = -1 then (4 : ℝ) else g x
    f (-1)=4 ∧ Tendsto f (𝓝[≠] (-1)) (𝓝 3) := by
  refine ⟨by simp, ?_⟩
  rw [← h]
  exact removePoint hg (fun x hx => by simp [hx])

/-- Figure 2.16. Reconstruct the open vertex at (2,-1). -/
theorem checkpoint5 :
    Tendsto (fun x : ℝ => (x-2)^2/3-1) (𝓝[≠] 2) (𝓝 (-1)) := by
  have hc : ContinuousAt (fun x : ℝ => (x-2)^2/3-1) 2 := by fun_prop
  simpa using (hc.continuousWithinAt : ContinuousWithinAt _ {(2:ℝ)}ᶜ 2).tendsto

/-- Each phase yields a sequence approaching zero from the right. -/
def phaseSeq (c p : ℝ) (n : ℕ) := c/(p+(n:ℝ)*(2*Real.pi))

theorem phaseApproach (c p : ℝ) (hc : 0 < c) :
    Tendsto (phaseSeq c p) atTop (𝓝[>] 0) := by
  have hb : Tendsto (fun n : ℕ => p+(n:ℝ)*(2*Real.pi)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    have hu : Tendsto (fun n : ℕ => (n:ℝ)*(2*Real.pi)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_pos (by positivity) tendsto_const_nhds
    filter_upwards [hu.eventually (eventually_ge_atTop (b-p))] with n hn
    linarith
  refine tendsto_inf.mpr ⟨hb.const_div_atTop c, tendsto_principal.mpr ?_⟩
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with n hn
  exact div_pos hc hn

theorem phaseValue (c p : ℝ) (hc : 0 < c) (hp : 0 < p) (n : ℕ) :
    c/phaseSeq c p n = p+(n:ℝ)*(2*Real.pi) := by
  unfold phaseSeq
  field_simp

theorem sineOscillation (c : ℝ) (hc : 0 < c) :
    NoLimit (fun x => Real.sin (c/x)) 0 := by
  rintro ⟨l,h⟩
  have hr := ((law2 _ _ _).mp h).2
  have key (p : ℝ) (hp : 0 < p) : Real.sin p = l := by
    have hs := hr.comp (phaseApproach c p hc)
    simp only [Function.comp_def, phaseValue c p hc hp, Real.sin_add_nat_mul_two_pi] at hs
    exact tendsto_nhds_unique tendsto_const_nhds hs
  have ha := key Real.pi Real.pi_pos
  have hb := key (Real.pi/2) (by positivity)
  rw [Real.sin_pi] at ha
  rw [Real.sin_pi_div_two] at hb
  linarith

theorem example7 : NoLimit (fun x => Real.sin (1/x)) 0 := sineOscillation 1 one_pos

def splitAt (a : ℝ) (u v : ℝ → ℝ) (x : ℝ) := if x < a then u x else v x

theorem branchLimits (a : ℝ) (u v : ℝ → ℝ) (hu : ContinuousAt u a) (hv : ContinuousAt v a) :
    Tendsto (splitAt a u v) (𝓝[<] a) (𝓝 (u a)) ∧
    Tendsto (splitAt a u v) (𝓝[>] a) (𝓝 (v a)) :=
  ⟨leftPiece a u hu (fun x h => (if_pos h).symm),
   rightPiece a v hv (fun x h => (if_neg h.not_gt).symm)⟩

def breakAtTwo := splitAt 2 (fun x => x+1) (fun x => x^2-4)

theorem example8 :
    Tendsto breakAtTwo (𝓝[<] 2) (𝓝 3) ∧ Tendsto breakAtTwo (𝓝[>] 2) (𝓝 0) ∧
    NoLimit breakAtTwo 2 := by
  have h := branchLimits 2 (fun x => x+1) (fun x => x^2-4) (by fun_prop) (by fun_prop)
  norm_num at h
  exact ⟨h.1,h.2,jump h.1 h.2 (by norm_num)⟩

def absoluteNumerator (x : ℝ) := |x^2-4|/(x-2)

theorem checkpoint7 : Tendsto absoluteNumerator (𝓝[<] 2) (𝓝 (-4)) ∧
    Tendsto absoluteNumerator (𝓝[>] 2) (𝓝 4) := by
  have hl := leftPiece (f := absoluteNumerator) 2 (fun x => -|x+2|) (by fun_prop)
    (fun x hx => by
      unfold absoluteNumerator
      rw [show x^2-4=(x-2)*(x+2) by ring, abs_mul, abs_of_neg (sub_neg.mpr hx)]
      exact (eq_div_iff (sub_ne_zero.mpr hx.ne)).mpr (by ring))
  have hr := rightPiece (f := absoluteNumerator) 2 (fun x => |x+2|) (by fun_prop)
    (fun x hx => by
      unfold absoluteNumerator
      rw [show x^2-4=(x-2)*(x+2) by ring, abs_mul, abs_of_pos (sub_pos.mpr hx)]
      exact (eq_div_iff (sub_ne_zero.mpr hx.ne')).mpr (by ring))
  norm_num at hl hr
  exact ⟨hl,hr⟩

theorem checkpoint6 : NoLimit absoluteNumerator 2 :=
  jump checkpoint7.1 checkpoint7.2 (by norm_num)


/-- The order conditions on the source side make the inverse unbounded. -/
theorem inversePositive {l : Filter ℝ} {u : ℝ → ℝ}
    (hu : Tendsto u l (𝓝 0)) (hp : ∀ᶠ x in l, 0 < u x) :
    Tendsto (fun x => 1/u x) l atTop := by
  simp only [one_div]
  exact tendsto_inv_nhdsGT_zero.comp (tendsto_inf.mpr ⟨hu,tendsto_principal.mpr hp⟩)

theorem inverseNegative {l : Filter ℝ} {u : ℝ → ℝ}
    (hu : Tendsto u l (𝓝 0)) (hp : ∀ᶠ x in l, u x < 0) :
    Tendsto (fun x => 1/u x) l atBot := by
  simp only [one_div]
  exact tendsto_inv_nhdsLT_zero.comp (tendsto_inf.mpr ⟨hu,tendsto_principal.mpr hp⟩)

theorem noFiniteRight {f : ℝ → ℝ} {a : ℝ} (h : Tendsto f (𝓝[>] a) atTop) :
    NoLimit f a := by
  rintro ⟨L,hl⟩
  have hr := ((law2 _ _ _).mp hl).2
  obtain ⟨x,hx,hy⟩ := ((h.eventually (eventually_gt_atTop (L+1))).and
    (hr.eventually (Iio_mem_nhds (show L < L+1 by linarith)))).exists
  exact (show L+1 < f x from hx).not_gt (show f x < L+1 from hy)

theorem example9 :
    Tendsto (fun x : ℝ => 1/x) (𝓝[<] 0) atBot ∧
    Tendsto (fun x : ℝ => 1/x) (𝓝[>] 0) atTop ∧ NoLimit (fun x => 1/x) 0 := by
  have hr : Tendsto (fun x : ℝ => 1/x) (𝓝[>] 0) atTop := by
    simpa only [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  exact ⟨by simpa only [one_div] using (tendsto_inv_nhdsLT_zero (𝕜 := ℝ)),hr,noFiniteRight hr⟩

theorem powerAtPoint (a : ℝ) (n : ℕ) (hn : 0 < n) (s : Set ℝ) :
    Tendsto (fun x => (x-a)^n) (𝓝[s] a) (𝓝 0) := by
  have hc : ContinuousAt (fun x => (x-a)^n) a := by fun_prop
  simpa only [sub_self, zero_pow hn.ne'] using
    (hc.continuousWithinAt : ContinuousWithinAt _ s a).tendsto

theorem law3Even (a : ℝ) (n : ℕ) (hn : 0 < n) (he : Even n) :
    Tendsto (fun x => 1/(x-a)^n) (𝓝[≠] a) atTop := by
  apply inversePositive (powerAtPoint a n hn _)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact lt_of_le_of_ne (he.pow_nonneg _) (pow_ne_zero n (sub_ne_zero.mpr hx)).symm

theorem law3Odd (a : ℝ) (n : ℕ) (hn : Odd n) :
    Tendsto (fun x => 1/(x-a)^n) (𝓝[<] a) atBot ∧
    Tendsto (fun x => 1/(x-a)^n) (𝓝[>] a) atTop := by
  have hp : 0 < n := by obtain ⟨k,hk⟩ := hn; omega
  constructor
  · apply inverseNegative (powerAtPoint a n hp _)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hn.pow_neg_iff.mpr (sub_neg.mpr hx)
  · apply inversePositive (powerAtPoint a n hp _)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact pow_pos (sub_pos.mpr hx) _

theorem law3 (a : ℝ) (n : ℕ) (hn : 0 < n) :
    VerticalAsymptote (fun x => 1/(x-a)^n) a := by
  rcases Nat.even_or_odd n with he|ho
  · exact Or.inl (((law2 _ _ _).mp (law3Even a n hn he)).1)
  · exact Or.inr (Or.inl (law3Odd a n ho).1)

theorem checkpoint8 :
    Tendsto (fun x : ℝ => 1/x^2) (𝓝[<] 0) atTop ∧
    Tendsto (fun x : ℝ => 1/x^2) (𝓝[>] 0) atTop ∧
    Tendsto (fun x : ℝ => 1/x^2) (𝓝[≠] 0) atTop := by
  have h := law3Even 0 2 (by norm_num) (by norm_num)
  simp only [sub_zero] at h
  exact ⟨((law2 _ _ _).mp h).1,((law2 _ _ _).mp h).2,h⟩

theorem example10 :
    let f := fun x : ℝ => 1/(x+3)^4
    Tendsto f (𝓝[<] (-3)) atTop ∧ Tendsto f (𝓝[>] (-3)) atTop ∧
    Tendsto f (𝓝[≠] (-3)) atTop ∧ VerticalAsymptote f (-3) := by
  have h := law3Even (-3) 4 (by norm_num) ⟨2,rfl⟩
  simp only [sub_neg_eq_add] at h
  have hs := (law2 _ _ _).mp h
  exact ⟨hs.1,hs.2,h,Or.inl hs.1⟩

theorem checkpoint9 :
    let f := fun x : ℝ => 1/(x-2)^3
    Tendsto f (𝓝[<] 2) atBot ∧ Tendsto f (𝓝[>] 2) atTop ∧
    NoLimit f 2 ∧ VerticalAsymptote f 2 := by
  have h := law3Odd 2 3 ⟨1,rfl⟩
  exact ⟨h.1,h.2,noFiniteRight h.2,Or.inr (Or.inl h.1)⟩

/-- Figure 2.21. A continuous interpolation on the first branch and a
negative pole on the second. Its natural domain omits −2 and 3. -/
def figure21 (x : ℝ) :=
  if x ≤ 1 then (x+4)*(39-3*x)/30 else 4-4/(x-3)^2

def figure21Domain (x : ℝ) := x ≠ -2 ∧ x ≠ 3

theorem figure21Left (a : ℝ) (ha : a < 1) :
    Tendsto figure21 (𝓝[≠] a) (𝓝 ((a+4)*(39-3*a)/30)) := by
  apply nearby a (fun x => (x+4)*(39-3*x)/30) (by fun_prop)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)] with x hx
  exact (if_pos (le_of_lt (show x < 1 from hx))).symm

theorem example11 :
    Tendsto figure21 (𝓝[≠] (-4)) (𝓝 0) ∧ figure21 (-4)=0 ∧
    Tendsto figure21 (𝓝[≠] (-2)) (𝓝 3) ∧ ¬ figure21Domain (-2) := by
  have ha := figure21Left (-4) (by norm_num)
  have hb := figure21Left (-2) (by norm_num)
  norm_num at ha hb
  exact ⟨ha,by norm_num [figure21],hb,by simp [figure21Domain]⟩

theorem example11Jump :
    Tendsto figure21 (𝓝[<] 1) (𝓝 6) ∧ Tendsto figure21 (𝓝[>] 1) (𝓝 3) ∧
    NoLimit figure21 1 ∧ figure21 1=6 := by
  have hl := leftPiece (f := figure21) 1 (fun x => (x+4)*(39-3*x)/30) (by fun_prop)
    (fun x h => by simp [figure21,h.le])
  have hr := rightPiece (f := figure21) 1 (fun x => 4-4/(x-3)^2)
    (by fun_prop (disch := norm_num)) (fun x h => by simp [figure21,h.not_ge])
  norm_num at hl hr
  exact ⟨hl,hr,jump hl hr (by norm_num),by norm_num [figure21]⟩

theorem example11Pole : Tendsto figure21 (𝓝[≠] 3) atBot ∧ ¬ figure21Domain 3 := by
  refine ⟨tendsto_atBot.mpr ?_, by simp [figure21Domain]⟩
  intro b
  have h := law3Even 3 2 (by norm_num) (by norm_num)
  filter_upwards [h.eventually (eventually_ge_atTop ((4-b)/4)),
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (1:ℝ)<3))] with x hx hx'
  rw [figure21, if_neg (show 1 < x from hx').not_ge, show 4/(x-3)^2=4*(1/(x-3)^2) by ring]
  linarith

theorem checkpoint10 :
    NoLimit (splitAt 1 (fun x => 3-(x-1)^2) (fun x => 2-(x-1)^2)) 1 := by
  have h := branchLimits 1 (fun x => 3-(x-1)^2) (fun x => 2-(x-1)^2) (by fun_prop) (by fun_prop)
  exact jump h.1 h.2 (by norm_num)

/-- Speed ratio r=v/c approaches one from below. The ratio m/m₀
in the text is the Lorentz factor. -/
theorem example12 :
    Tendsto (fun r : ℝ => 1/Real.sqrt (1-r^2)) (𝓝[<] 1) atTop := by
  apply inversePositive
  · have hc : ContinuousAt (fun r : ℝ => Real.sqrt (1-r^2)) 1 := by fun_prop
    simpa using (hc.continuousWithinAt :
      ContinuousWithinAt (fun r : ℝ => Real.sqrt (1-r^2)) (Set.Iio 1) 1).tendsto
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))] with r hr hp
    exact Real.sqrt_pos.mpr (by nlinarith [show r < 1 from hr, show 0 < r from hp])


/-! ## Exercises 30–45. Exact samples and limiting behavior
For transcendental columns the symbolic values are retained, without
claiming a verified rounding of the calculator output. -/

def offsets : List ℝ := [0.1,0.01,0.001,0.0001]
def samples (f : ℝ → ℝ) (a : ℝ) := offsets.map fun h => (f (a-h),f (a+h))
def quotient30 (x : ℝ) := (x^2-1)/|x-1|

theorem exercise30 : samples quotient30 1 =
    [(-1.9,2.1),(-1.99,2.01),(-1.999,2.001),(-1.9999,2.0001)] := by
  norm_num [samples, offsets, quotient30]

theorem exercise31 : NoLimit quotient30 1 := by
  have hl := leftPiece (f := quotient30) 1 (fun x => -(x+1)) (by fun_prop)
    (fun x h => by
      rw [quotient30,abs_of_neg (sub_neg.mpr h)]
      exact (eq_div_iff (neg_ne_zero.mpr (sub_ne_zero.mpr h.ne))).mpr (by ring))
  have hr := rightPiece (f := quotient30) 1 (fun x => x+1) (by fun_prop)
    (fun x h => by
      rw [quotient30,abs_of_pos (sub_pos.mpr h)]
      exact (eq_div_iff (sub_ne_zero.mpr h.ne')).mpr (by ring))
  exact jump hl hr (by norm_num)

def ePower (x : ℝ) := (1+x)^(1/x)

theorem exercise32 (n : ℝ) (hn : 0 < n) :
    ePower (1/n)=(1+1/n)^n ∧ ePower (-1/n)=(1-1/n)^(-n) := by
  unfold ePower
  simp [neg_div, one_div, sub_eq_add_neg]

def table32 := ([100,1000,10000,100000] : List ℝ).map
  (fun n => ((1-1/n)^(-n),(1+1/n)^n))

theorem exercise33 :
    Tendsto (fun x : ℝ => Real.log (1+x)*(1/x)) (𝓝[≠] 0) (𝓝 1) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_log (x := 1) one_ne_zero)
  simpa only [Real.log_one,sub_zero, inv_one, smul_eq_mul,one_div,mul_comm] using h

theorem exercise34 : Tendsto ePower (𝓝[≠] 0) (𝓝 (Real.exp 1)) := by
  apply (Real.continuous_exp.continuousAt.tendsto.comp exercise33).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (by norm_num : (-1:ℝ)<0))] with x hx
  exact (Real.rpow_def_of_pos (by linarith [show -1 < x from hx] : 0 < 1+x) (1/x)).symm

theorem exercise37 (a : ℝ) :
    Tendsto (fun x : ℝ => Real.sin (a*x)/x) (𝓝[≠] 0) (𝓝 a) := by
  have hd : HasDerivAt (fun x : ℝ => a*x) a 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul a
  simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using
    (hasDerivAt_iff_tendsto_slope_zero.mp hd.sin)

theorem exercise35 : Tendsto (fun x : ℝ => Real.sin (2*x)/x) (𝓝[≠] 0) (𝓝 2) :=
  exercise37 2

theorem exercise36 : Tendsto (fun x : ℝ => Real.sin (3*x)/x) (𝓝[≠] 0) (𝓝 3) :=
  exercise37 3

theorem exercise38 : Tendsto (fun x : ℝ => (x^2-4)/(x^2+x-6)) (𝓝[≠] 2) (𝓝 (4/5)) := by
  have h := removePoint (a := 2) (g := fun x => (x+2)/(x+3))
    (f := fun x => (x^2-4)/(x^2+x-6)) (by fun_prop (disch := norm_num))
    (fun x hx => by
      rw [show x^2-4=(x-2)*(x+2) by ring, show x^2+x-6=(x-2)*(x+3) by ring,
        mul_div_mul_left _ _ (sub_ne_zero.mpr hx)])
  norm_num at h ⊢
  exact h

theorem exercise39 : Tendsto (fun x : ℝ => 1-2*x) (𝓝[≠] 1) (𝓝 (-1)) := by
  have h := (law1 1 1).2.sub ((law1 1 2).2.mul (law1 1 1).1)
  norm_num at h
  exact h

def steep (x : ℝ) := 5/(1-Real.exp (1/x))

theorem exercise40 : Tendsto steep (𝓝[<] 0) (𝓝 5) ∧
    Tendsto steep (𝓝[>] 0) (𝓝 0) ∧ NoLimit steep 0 := by
  have hl : Tendsto steep (𝓝[<] 0) (𝓝 5) := by
    have hc : ContinuousAt (fun t : ℝ => 5/(1-t)) 0 := by fun_prop (disch := norm_num)
    unfold steep
    simpa [Function.comp_def] using
      hc.tendsto.comp (Real.tendsto_exp_atBot.comp example9.1)
  have hr : Tendsto steep (𝓝[>] 0) (𝓝 0) := by
    have he := Real.tendsto_exp_atTop.comp example9.2.1
    have hd : Tendsto (fun x : ℝ => 1-Real.exp (1/x)) (𝓝[>] 0) atBot := by
      apply tendsto_atBot.mpr
      intro b
      filter_upwards [he.eventually (eventually_ge_atTop (1-b))] with x hx
      simp only [Function.comp_apply] at hx
      linarith
    exact hd.const_div_atBot 5
  exact ⟨hl,hr,jump hl hr (by norm_num)⟩

theorem exercise41 :
    Tendsto (fun z : ℝ => (z-1)/(z^2*(z+3))) (𝓝[≠] 0) atBot := by
  have hc : ContinuousAt (fun z : ℝ => (z-1)/(z+3)) 0 := by fun_prop (disch := norm_num)
  have h := (hc.continuousWithinAt : ContinuousWithinAt _ {(0:ℝ)}ᶜ 0).tendsto
  apply (h.neg_mul_atTop (by norm_num) checkpoint8.2.2).congr'
  exact Filter.Eventually.of_forall fun z => by
    change (z-1)/(z+3)*(1/z^2) = (z-1)/(z^2*(z+3))
    rw [div_mul_div_comm, mul_one, mul_comm (z+3) (z^2)]

theorem exercise42 : Tendsto (fun x : ℝ => Real.cos x/x) (𝓝[>] 0) atTop := by
  have h : Tendsto Real.cos (𝓝[>] 0) (𝓝 (Real.cos 0)) :=
    Real.continuous_cos.continuousWithinAt.tendsto
  apply (h.pos_mul_atTop (by norm_num) example9.2.1).congr'
  exact Filter.Eventually.of_forall fun x => by ring

theorem exercise43 :
    Tendsto (fun x : ℝ => (1-2/x)/(x^2-4)) (𝓝[≠] 2) (𝓝 (1/8)) := by
  rw [show (1:ℝ)/8=1/(2*(2+2)) by norm_num]
  apply nearby 2 (fun x => 1/(x*(x+2))) (by fun_prop (disch := norm_num))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (by norm_num : (0:ℝ)<2))] with x hx hp
  have ht := sub_ne_zero.mpr (show x ≠ 2 from hx)
  have hpos : 0 < x := hp
  rw [show x^2-4=(x-2)*(x+2) by ring]
  field_simp <;> ring

/-- All the displayed reciprocal-integer samples vanish. -/
theorem exercise44 :
    (∀ n : ℕ, Real.sin (Real.pi/(1/(n:ℝ)))=0) ∧
    NoLimit (fun x => Real.sin (Real.pi/x)) 0 := by
  refine ⟨?_,sineOscillation _ Real.pi_pos⟩
  intro n
  rw [div_div_eq_mul_div, div_one, mul_comm, Real.sin_nat_mul_pi]

def weightedCos (x : ℝ) := (1/x)*Real.cos (Real.pi/x)

/-- Along one positive sequence values diverge and along another they vanish. -/
theorem exercise45 :
    (¬ ∃ l : ℝ, Tendsto weightedCos (𝓝[>] 0) (𝓝 l)) ∧
    ¬ Tendsto weightedCos (𝓝[>] 0) atTop := by
  have h₀ := phaseApproach Real.pi (Real.pi/2) Real.pi_pos
  have h₁ := phaseApproach Real.pi (2*Real.pi) Real.pi_pos
  have hp : Tendsto (weightedCos ∘ phaseSeq Real.pi (2*Real.pi)) atTop atTop := by
    have h := example9.2.1.comp h₁
    simpa only [Function.comp_def, weightedCos, phaseValue _ _ Real.pi_pos
      (by positivity : 0 < 2*Real.pi), Real.cos_add_nat_mul_two_pi, Real.cos_two_pi, mul_one] using h
  have hz : Tendsto (weightedCos ∘ phaseSeq Real.pi (Real.pi/2)) atTop (𝓝 0) := by
    simp only [Function.comp_def, weightedCos, phaseValue _ _ Real.pi_pos
      (by positivity : 0 < Real.pi/2), Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two, mul_zero]
    exact tendsto_const_nhds
  constructor
  · rintro ⟨l,h⟩
    exact (h.comp h₁).not_tendsto (disjoint_nhds_atTop l) hp
  · intro h
    exact hz.not_tendsto (disjoint_nhds_atTop 0) (h.comp h₀)

/-! ## Local models for the graph readings -/

/-- Exercises 46–49. Each marked neighborhood is modeled separately.
The branch on the right of −2 leaves the viewing window. We represent
that branch by a positive pole. -/
theorem exercise46 :
    Tendsto (fun x : ℝ => -3*(x-10)) (𝓝[≠] 10) (𝓝 0) := by
  have hc : ContinuousAt (fun x : ℝ => -3*(x-10)) 10 := by fun_prop
  simpa using (hc.continuousWithinAt : ContinuousWithinAt _ {(10:ℝ)}ᶜ 10).tendsto

theorem exercise47 : ¬ Tendsto (fun x : ℝ => 1/(x-(-2))^2) (𝓝[>] (-2)) (𝓝 3) := by
  have h := ((law2 _ _ _).mp (law3Even (-2) 2 (by norm_num) (by norm_num))).2
  exact h.not_tendsto (disjoint_nhds_atTop 3).symm

def hollow (x : ℝ) := if x= -8 then -3 else (x+8)^2/3-6

theorem exercise48 : Tendsto hollow (𝓝[≠] (-8)) (𝓝 (-6)) ∧
    ¬ Tendsto hollow (𝓝[≠] (-8)) (𝓝 (hollow (-8))) := by
  have h := removePoint (f := hollow) (a := -8) (g := fun x => (x+8)^2/3-6)
    (by fun_prop) (fun x hx => by simp [hollow,hx])
  norm_num at h
  exact ⟨h,fun he => (by norm_num [hollow] : (-6:ℝ) ≠ hollow (-8)) (finiteUnique h he)⟩

theorem exercise49 :
    NoLimit (splitAt 6 (fun x => 2+(x-6)^2) (fun x => 5+(x-6))) 6 := by
  have h := branchLimits 6 (fun x => 2+(x-6)^2) (fun x => 5+(x-6)) (by fun_prop) (by fun_prop)
  exact jump h.1 h.2 (by norm_num)

def graph50 (x : ℝ) := if x ≤ 1 then x else 3-x

theorem exercise50 : Tendsto graph50 (𝓝[<] 1) (𝓝 (1)) := by
  have h := leftPiece (f := graph50) 1 (fun x => x) (by fun_prop)
    (fun x h => by simp [graph50,h.le])
  simpa using h

theorem exercise51 : Tendsto graph50 (𝓝[>] 1) (𝓝 (2)) := by
  have h := rightPiece (f := graph50) 1 (fun x => 3-x) (by fun_prop)
    (fun x h => by simp [graph50,h.not_ge])
  norm_num at h
  exact h

theorem exercise52 : NoLimit graph50 1 :=
  jump exercise50 exercise51 (by norm_num)

theorem exercise53 : Tendsto graph50 (𝓝[≠] 2) (𝓝 (1)) := by
  have e : (1:ℝ) = (fun x : ℝ => 3-x) 2 := by norm_num
  rw [e]
  apply nearby 2 (fun x => 3-x) (by fun_prop)
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (by norm_num : (1:ℝ)<2))] with x hx
  simp [graph50, (show 1 < x from hx).not_ge]

def graph55 (x : ℝ) := if x < 0 then 1-x else x^2-4

theorem exercise55 : Tendsto graph55 (𝓝[<] 0) (𝓝 (1)) := by
  have h := leftPiece (f := graph55) 0 (fun x => 1-x) (by fun_prop)
    (fun x h => by simp [graph55,h])
  simpa using h

theorem exercise56 : Tendsto graph55 (𝓝[>] 0) (𝓝 (-4)) := by
  have h := rightPiece (f := graph55) 0 (fun x => x^2-4) (by fun_prop)
    (fun x h => by simp [graph55,h.not_gt])
  norm_num at h
  exact h

theorem exercise57 : NoLimit graph55 0 :=
  jump exercise55 exercise56 (by norm_num)

theorem exercise58 : Tendsto graph55 (𝓝[≠] 2) (𝓝 (0)) := by
  have e : (0:ℝ) = (fun x : ℝ => x^2-4) 2 := by norm_num
  rw [e]
  apply nearby 2 (fun x => x^2-4) (by fun_prop)
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (by norm_num : (0:ℝ)<2))] with x hx
  simp [graph55, (show 0 < x from hx).not_gt]

def graph65 (x : ℝ) := if x ≤ 0 then 2*x^2+3 else -x^2

theorem exercise65 : Tendsto graph65 (𝓝[<] 0) (𝓝 (3)) := by
  have h := leftPiece (f := graph65) 0 (fun x => 2*x^2+3) (by fun_prop)
    (fun x h => by simp [graph65,h.le])
  simpa using h

theorem exercise66 : Tendsto graph65 (𝓝[>] 0) (𝓝 (0)) := by
  have h := rightPiece (f := graph65) 0 (fun x => -x^2) (by fun_prop)
    (fun x h => by simp [graph65,h.not_ge])
  norm_num at h
  exact h

theorem exercise67 : NoLimit graph65 0 :=
  jump exercise65 exercise66 (by norm_num)

def graph68 (x : ℝ) := if x < 0 then -x^2 else Real.sqrt x

theorem exercise68 : Tendsto graph68 (𝓝[<] 0) (𝓝 (0)) := by
  have h := leftPiece (f := graph68) 0 (fun x => -x^2) (by fun_prop)
    (fun x h => by simp [graph68,h])
  simpa using h

theorem exercise69 : Tendsto graph68 (𝓝[>] 0) (𝓝 (0)) := by
  have h := rightPiece (f := graph68) 0 (fun x => Real.sqrt x) (by fun_prop)
    (fun x h => by simp [graph68,h.not_gt])
  norm_num at h
  exact h

theorem exercise70 : Tendsto graph68 (𝓝[≠] 0) (𝓝 0) :=
  (law2 _ _ _).mpr ⟨exercise68,exercise69⟩

def graph71 (x : ℝ) := if x ≤ 0 then 2*x-2 else x^2-2*x

theorem exercise71 : Tendsto graph71 (𝓝[<] 0) (𝓝 (-2)) := by
  have h := leftPiece (f := graph71) 0 (fun x => 2*x-2) (by fun_prop)
    (fun x h => by simp [graph71,h.le])
  simpa using h

theorem exercise72 : Tendsto graph71 (𝓝[>] 0) (𝓝 (0)) := by
  have h := rightPiece (f := graph71) 0 (fun x => x^2-2*x) (by fun_prop)
    (fun x h => by simp [graph71,h.not_ge])
  norm_num at h
  exact h

theorem exercise73 : NoLimit graph71 0 :=
  jump exercise71 exercise72 (by norm_num)

theorem exercise74 : Tendsto graph71 (𝓝[≠] 1) (𝓝 (-1)) := by
  have e : (-1:ℝ) = (fun x : ℝ => x^2-2*x) 1 := by norm_num
  rw [e]
  apply nearby 1 (fun x => x^2-2*x) (by fun_prop)
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))] with x hx
  simp [graph71, (show 0 < x from hx).not_ge]

theorem exercise75 : Tendsto graph71 (𝓝[≠] 2) (𝓝 (0)) := by
  have e : (0:ℝ) = (fun x : ℝ => x^2-2*x) 2 := by norm_num
  rw [e]
  apply nearby 2 (fun x => x^2-2*x) (by fun_prop)
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (by norm_num : (0:ℝ)<2))] with x hx
  simp [graph71, (show 0 < x from hx).not_ge]

theorem exercise54 : graph50 1=1 := by norm_num [graph50]

def graph59 (x : ℝ) := if x < -2 then x+2 else if x ≤ 2 then -x else x

theorem exercise59 : Tendsto graph59 (𝓝[<] (-2)) (𝓝 0) := by
  have h := leftPiece (f := graph59) (-2) (fun x => x+2) (by fun_prop)
    (fun x h => by simp [graph59,h])
  norm_num at h
  exact h

theorem exercise60 : Tendsto graph59 (𝓝[>] (-2)) (𝓝 2) := by
  have h : ContinuousAt (fun x : ℝ => -x) (-2) := by fun_prop
  have hc := (h.continuousWithinAt :
    ContinuousWithinAt (fun x : ℝ => -x) (Set.Ioi (-2)) (-2)).tendsto
  norm_num at hc
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (by norm_num : (-2:ℝ)<2))] with x hx hu
  simp [graph59, (show -2<x from hx).not_gt, (show x<2 from hu).le]

theorem exercise61 : NoLimit graph59 (-2) := jump exercise59 exercise60 (by norm_num)

theorem exercise62 : Tendsto graph59 (𝓝[<] 2) (𝓝 (-2)) := by
  have h : ContinuousAt (fun x : ℝ => -x) 2 := by fun_prop
  apply (h.continuousWithinAt :
    ContinuousWithinAt (fun x : ℝ => -x) (Set.Iio 2) 2).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (by norm_num : (-2:ℝ)<2))] with x hx hu
  simp [graph59, (show -2<x from hu).not_gt, (show x<2 from hx).le]

theorem exercise63 : Tendsto graph59 (𝓝[>] 2) (𝓝 2) :=
  rightPiece 2 (fun x => x) (by fun_prop) (fun x h => by
    simp [graph59,h.not_ge,show ¬ x < -2 by linarith])

theorem exercise64 : NoLimit graph59 2 := jump exercise62 exercise63 (by norm_num)


/-! ## Constructing graphs with prescribed limits
A bounded interval carries the local singularity. Outside the interval we
choose the requested tails. Values right at a pole play no role. -/

def window (l r : ℝ) (u v w : ℝ → ℝ) (x : ℝ) :=
  if x < l then u x else if r < x then w x else v x

theorem windowLeft (l r : ℝ) (u v w : ℝ → ℝ) {L : Filter ℝ}
    (hu : Tendsto u atBot L) : Tendsto (window l r u v w) atBot L := by
  apply hu.congr'
  filter_upwards [eventually_lt_atBot l] with x h
  simp [window,h]

theorem windowRight (l r : ℝ) (u v w : ℝ → ℝ) {L : Filter ℝ}
    (hw : Tendsto w atTop L) : Tendsto (window l r u v w) atTop L := by
  apply hw.congr'
  filter_upwards [eventually_gt_atTop l,eventually_gt_atTop r] with x h k
  simp [window,h.not_gt,k]

theorem windowInside {l r a : ℝ} (u v w : ℝ → ℝ) (hl : l < a) (hr : a < r)
    {L : Filter ℝ} {S : Set ℝ} (hv : Tendsto v (𝓝[S] a) L) :
    Tendsto (window l r u v w) (𝓝[S] a) L := by
  apply hv.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hl),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with x hx hy
  simp [window,(show l<x from hx).not_gt,(show x<r from hy).not_gt]

def graph76 := splitAt 4 (fun x => x-1) (fun _ => 6)

def partial76 (x : ℝ) : Option ℝ := if x=4 then none else some (graph76 x)

theorem exercise76 : Tendsto graph76 (𝓝[≠] 2) (𝓝 1) ∧
    Tendsto graph76 (𝓝[<] 4) (𝓝 3) ∧ Tendsto graph76 (𝓝[>] 4) (𝓝 6) ∧
    partial76 4 = none := by
  have h := branchLimits 4 (fun x => x-1) (fun _ => 6) (by fun_prop) (by fun_prop)
  norm_num at h
  refine ⟨?_,h.1,h.2,by simp [partial76]⟩
  rw [show (1:ℝ)=2-1 by norm_num]
  apply nearby 2 (fun x => x-1) (by fun_prop)
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (by norm_num : (2:ℝ)<4))] with x hx
  simp [graph76,splitAt,show x<4 from hx]

def pole (a : ℝ) (x : ℝ) := 1/(x-a)

theorem poleSides (a : ℝ) : Tendsto (pole a) (𝓝[<] a) atBot ∧
    Tendsto (pole a) (𝓝[>] a) atTop := by
  unfold pole
  simpa only [pow_one] using law3Odd a 1 (by norm_num)

def graph77 := window (-2) 1 (fun _ => 0) (pole (-1)) (fun x => -x)

theorem exercise77 : Tendsto graph77 atBot (𝓝 0) ∧
    Tendsto graph77 (𝓝[<] (-1)) atBot ∧ Tendsto graph77 (𝓝[>] (-1)) atTop ∧
    Tendsto graph77 (𝓝[≠] 0) (𝓝 (graph77 0)) ∧ graph77 0=1 ∧ Tendsto graph77 atTop atBot := by
  have hc : ContinuousAt (pole (-1)) 0 := by unfold pole; fun_prop (disch := norm_num)
  have he : graph77 0 = pole (-1) 0 := by norm_num [graph77,window]
  refine ⟨windowLeft _ _ _ _ _ tendsto_const_nhds,
    windowInside _ _ _ (by norm_num) (by norm_num) (poleSides (-1)).1,
    windowInside _ _ _ (by norm_num) (by norm_num) (poleSides (-1)).2, ?_,
    by norm_num [graph77,window,pole], windowRight _ _ _ _ _ tendsto_neg_atTop_atBot⟩
  rw [he]
  exact windowInside _ _ _ (by norm_num) (by norm_num) hc.continuousWithinAt.tendsto

def graph78 (x : ℝ) :=
  if x=0 then -1/3 else window 2 4 (fun _ => 2) (pole 3) (fun _ => 2) x

theorem exercise78 : Tendsto graph78 atBot (𝓝 2) ∧ Tendsto graph78 (𝓝[<] 3) atBot ∧
    Tendsto graph78 (𝓝[>] 3) atTop ∧ Tendsto graph78 atTop (𝓝 2) ∧ graph78 0= -1/3 := by
  have hi {S : Set ℝ} {L : Filter ℝ} (h : Tendsto (pole 3) (𝓝[S] 3) L) :
      Tendsto graph78 (𝓝[S] 3) L := by
    apply (windowInside (l:=2) (r:=4) (fun _ => 2) (pole 3) (fun _ => 2)
      (by norm_num) (by norm_num) h).congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (by norm_num : (0:ℝ)<3))] with x hx
    simp [graph78,(show 0<x from hx).ne']
  refine ⟨?_,hi (poleSides 3).1,hi (poleSides 3).2,?_,by simp [graph78]⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
    simp [graph78,window,hx.ne,show x<2 by linarith]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (4:ℝ)] with x hx
    simp [graph78,window,hx,show x≠0 by linarith,show ¬ x<2 by linarith]

def graph79 := window 1 3 (fun x => if x=0 then 0 else 2)
  (fun x => -(1/(x-2)^2)) (fun _ => 2)

theorem exercise79 : Tendsto graph79 atBot (𝓝 2) ∧ Tendsto graph79 (𝓝[≠] 2) atBot ∧
    Tendsto graph79 atTop (𝓝 2) ∧ graph79 0=0 := by
  refine ⟨windowLeft _ _ _ _ _ ?_,windowInside _ _ _ (by norm_num) (by norm_num) ?_,
    windowRight _ _ _ _ _ tendsto_const_nhds,by norm_num [graph79,window]⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
    simp [hx.ne]
  · exact tendsto_neg_atTop_atBot.comp (law3Even 2 2 (by norm_num) (by norm_num))

def graph80 := window (-2) 2 (fun _ => 0)
  (splitAt 0 (fun x => -pole (-1) x) (pole 1)) (fun _ => 0)

theorem exercise80 : Tendsto graph80 atBot (𝓝 0) ∧
    Tendsto graph80 (𝓝[<] (-1)) atTop ∧ Tendsto graph80 (𝓝[>] (-1)) atBot ∧
    graph80 0= -1 ∧ Tendsto graph80 (𝓝[<] 1) atBot ∧
    Tendsto graph80 (𝓝[>] 1) atTop ∧ Tendsto graph80 atTop (𝓝 0) := by
  have hl {S : Set ℝ} {L : Filter ℝ}
      (h : Tendsto (fun x => -pole (-1) x) (𝓝[S] (-1)) L) :
      Tendsto graph80 (𝓝[S] (-1)) L := by
    apply windowInside (l := -2) (r := 2) (fun _ => 0) (splitAt 0 (fun x => -pole (-1) x) (pole 1))
      (fun _ => 0) (by norm_num) (by norm_num)
    apply h.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (-1:ℝ)<0))] with x hx
    simp [splitAt,show x<0 from hx]
  have hr {S : Set ℝ} {L : Filter ℝ} (h : Tendsto (pole 1) (𝓝[S] 1) L) :
      Tendsto graph80 (𝓝[S] 1) L := by
    apply windowInside (l := -2) (r := 2) (fun _ => 0) (splitAt 0 (fun x => -pole (-1) x) (pole 1))
      (fun _ => 0) (by norm_num) (by norm_num)
    apply h.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))] with x hx
    simp [splitAt,(show 0<x from hx).not_gt]
  exact ⟨windowLeft _ _ _ _ _ tendsto_const_nhds,
    hl (tendsto_neg_atBot_atTop.comp (poleSides (-1)).1),
    hl (tendsto_neg_atTop_atBot.comp (poleSides (-1)).2),
    by norm_num [graph80,window,splitAt,pole],hr (poleSides 1).1,hr (poleSides 1).2,
    windowRight _ _ _ _ _ tendsto_const_nhds⟩

/-- 81. A front separating two uniform densities. An observer crossing the
front encounters different limiting densities on the two sides. -/
theorem exercise81 (front upstream downstream : ℝ) (h : upstream ≠ downstream) :
    let ρ := splitAt front (fun _ => upstream) (fun _ => downstream)
    Tendsto ρ (𝓝[>] front) (𝓝 downstream) ∧
    Tendsto ρ (𝓝[<] front) (𝓝 upstream) ∧ NoLimit ρ front := by
  have he := branchLimits front (fun _ => upstream) (fun _ => downstream)
    (by fun_prop) (by fun_prop)
  exact ⟨he.2,he.1,jump he.1 he.2 h⟩

def cameraTimes : List ℝ := [1.75,1.95,1.99,2.01,2.05,2.25]
def runner (t : ℝ) := 6.5+8*(t-2)

/-- 82. The affine interpolation gives 6.5 metres at two seconds. -/
theorem exercise82 :
    cameraTimes.map runner = [4.5,6.1,6.42,6.58,6.9,8.5] ∧
    Tendsto runner (𝓝[≠] 2) (𝓝 6.5) := by
  refine ⟨by norm_num [cameraTimes,runner],?_⟩
  have h : ContinuousAt runner 2 := by unfold runner; fun_prop
  simpa [runner] using (h.continuousWithinAt : ContinuousWithinAt _ {(2:ℝ)}ᶜ 2).tendsto

/-- 82. The six samples alone do not force that estimate. Altering the
trajectory inside the unsampled interval can produce any real limit. -/
theorem exercise82Ambiguity (L : ℝ) :
    ∃ f : ℝ → ℝ, cameraTimes.map f = cameraTimes.map runner ∧
      Tendsto f (𝓝[≠] 2) (𝓝 L) := by
  refine ⟨fun t => if 1.99<t ∧ t<2.01 then L else runner t, by norm_num [cameraTimes],?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds
    (by norm_num : (1.99:ℝ)<2) (by norm_num : (2:ℝ)<2.01))] with x hx
  exact (if_pos (show 1.99<x ∧ x<2.01 from hx)).symm


/-! Exact table entries and identities for converting small arguments into
reciprocal integer samples. Numerical display precision is handled separately. -/

theorem example8Table :
    samples breakAtTwo 2 =
      [(2.9,0.41),(2.99,0.0401),(2.999,0.004001),(2.9999,0.00040001)] ∧
    breakAtTwo 1.99999 = 2.99999 ∧ breakAtTwo 2.00001 = 0.0000400001 := by
  norm_num [samples, offsets, breakAtTwo, splitAt]

theorem example9Table (n : ℝ) :
    1/(-1/n) = -n ∧ 1/(1/n) = n := by simp [one_div, neg_div]

theorem checkpoint8Table (n : ℝ) :
    1/(-1/n)^2 = n^2 ∧ 1/(1/n)^2 = n^2 := by simp [one_div, neg_div, inv_pow]

theorem example12Mass :
    7070 < 100/√(1-(0.9999:ℝ)^2) ∧ 100/√(1-(0.9999:ℝ)^2) < 7072 := by
  have p := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 1-0.9999^2)
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1-0.9999^2)
  rw [lt_div_iff₀ p, div_lt_iff₀ p]
  constructor <;> nlinarith

theorem sineTable (k n : ℝ) :
    Real.sin (k*(-1/n))/(-1/n) = n*Real.sin (k/n) ∧
    Real.sin (k*(1/n))/(1/n) = n*Real.sin (k/n) := by
  rw [show k*(-1/n) = -(k/n) by ring, show k*(1/n) = k/n by ring, Real.sin_neg]
  rw [show (-1:ℝ)/n = -(1/n) by ring, neg_div_neg_eq]
  simp [div_div_eq_mul_div, mul_comm]

theorem exercise35Table (n : ℝ) :
    Real.sin (2*(-1/n))/(-1/n) = n*Real.sin (2/n) ∧
    Real.sin (2*(1/n))/(1/n) = n*Real.sin (2/n) := sineTable 2 n

theorem exercise36Table (n : ℝ) :
    Real.sin (3*(-1/n))/(-1/n) = n*Real.sin (3/n) ∧
    Real.sin (3*(1/n))/(1/n) = n*Real.sin (3/n) := sineTable 3 n

theorem exercise38Table :
    samples (fun x => (x^2-4)/(x^2+x-6)) 2 =
      [(39/49,41/51),(399/499,401/501),(3999/4999,4001/5001),(39999/49999,40001/50001)] := by
  norm_num [samples,offsets]

theorem exercise39Table :
    samples (fun x => 1-2*x) 1 =
      [(-0.8,-1.2),(-0.98,-1.02),(-0.998,-1.002),(-0.9998,-1.0002)] := by
  norm_num [samples,offsets]

theorem exercise40Table (n : ℝ) :
    steep (-1/n) = 5/(1-Real.exp (-n)) ∧ steep (1/n) = 5/(1-Real.exp n) := by
  simp [steep,neg_div,one_div]

theorem exercise41Table :
    samples (fun x => (x-1)/(x^2*(x+3))) 0 =
      [(-1100/29,-900/31),
       (-1010000/299,-990000/301),
       (-1001000000/2999,-999000000/3001),
       (-1000100000000/29999,-999900000000/30001)] := by
  norm_num [samples,offsets]

theorem exercise42Table (n : ℝ) :
    Real.cos (1/n)/(1/n) = n*Real.cos (1/n) := by simp [div_div_eq_mul_div,mul_comm]

theorem exercise43Table :
    samples (fun x => (1-2/x)/(x^2-4)) 2 =
      [(100/741,100/861),
       (10000/79401,10000/80601),
       (1000000/7994001,1000000/8006001),
       (100000000/799940001,100000000/800060001)] := by
  norm_num [samples,offsets]

theorem exercise45Table (n : ℕ) :
    weightedCos (1/(2*(n:ℝ))) = 2*n := by
  unfold weightedCos
  have he : π/(1/(2*(n:ℝ))) = n*(2*π) := by
    rw [div_div_eq_mul_div, div_one]
    ring
  rw [he, Real.cos_nat_mul_two_pi]
  simp [one_div]

end PhysicsDegree.Limits.FunctionLimit
end
