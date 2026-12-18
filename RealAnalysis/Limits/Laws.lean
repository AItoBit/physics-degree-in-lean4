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
namespace PhysicsDegree.Limits.Laws

/-! ## Calculus Volume 1, §2.3. The limit laws, PDF pp. 38–56

Two-sided limits use the deleted neighborhood of a point. In particular
cancellation never presumes division by zero agrees with a continuous
extension. One-sided limits use strictly open half-lines.
-/

/-- Theorem 2.4. Identity and constant limits. -/
theorem law4 (a c : ℝ) :
    Tendsto (fun x : ℝ => x) (𝓝[≠] a) (𝓝 a) ∧
    Tendsto (fun _ : ℝ => c) (𝓝[≠] a) (𝓝 c) :=
  ⟨tendsto_id.mono_left nhdsWithin_le_nhds, tendsto_const_nhds⟩

/-- Theorem 2.5. The first six laws also hold for either one-sided filter. -/
theorem law5 {F : Filter ℝ} {f g : ℝ → ℝ} {L M : ℝ}
    (hf : Tendsto f F (𝓝 L)) (hg : Tendsto g F (𝓝 M)) (c : ℝ) (n : ℕ) :
    Tendsto (fun x => f x + g x) F (𝓝 (L+M)) ∧
    Tendsto (fun x => f x - g x) F (𝓝 (L-M)) ∧
    Tendsto (fun x => c*f x) F (𝓝 (c*L)) ∧
    Tendsto (fun x => f x*g x) F (𝓝 (L*M)) ∧
    (M ≠ 0 → Tendsto (fun x => f x/g x) F (𝓝 (L/M))) ∧
    Tendsto (fun x => f x^n) F (𝓝 (L^n)) :=
  ⟨hf.add hg, hf.sub hg, hf.const_mul c, hf.mul hg, fun h => hf.div hg h, hf.pow n⟩

/-- For odd indices the negative half-line uses the negative of the
principal root of the absolute value. Even roots are restricted to
nonnegative inputs in mathematical applications. -/
def realRoot (n : ℕ) (u : ℝ) : ℝ :=
  if Odd n then (max u 0)^((1 : ℝ)/n) - (max (-u) 0)^((1 : ℝ)/n)
  else u^((1 : ℝ)/n)

theorem law5Root {F : Filter ℝ} {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto f F (𝓝 L)) (n : ℕ) (hn : 0 < n)
    (domain : Odd n ∨ (0 ≤ L ∧ ∀ᶠ x in F, 0 ≤ f x)) :
    Tendsto (fun x => realRoot n (f x)) F (𝓝 (realRoot n L)) := by
  have hp : (0 : ℝ) ≤ 1/(n : ℝ) := by positivity
  by_cases ho : Odd n
  · simp only [realRoot, if_pos ho]
    have pos : ContinuousAt (fun z : ℝ => max z 0) L := by fun_prop
    have neg : ContinuousAt (fun z : ℝ => max (-z) 0) L := by fun_prop
    exact ((pos.tendsto.comp hf).rpow_const (Or.inr hp)).sub
      ((neg.tendsto.comp hf).rpow_const (Or.inr hp))
  · simp only [realRoot, if_neg ho]
    exact hf.rpow_const (Or.inr hp)

/-- Horner evaluation for an arbitrary finite polynomial, with the
constant coefficient first. -/
def polynomial : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c + x*polynomial cs x

theorem law6 (cs : List ℝ) (a : ℝ) :
    Tendsto (polynomial cs) (𝓝[≠] a) (𝓝 (polynomial cs a)) := by
  induction cs with
  | nil => exact tendsto_const_nhds
  | cons c cs ih =>
    change Tendsto (fun x => c+x*polynomial cs x) _ (𝓝 (c+a*polynomial cs a))
    exact tendsto_const_nhds.add ((law4 a 0).1.mul ih)

theorem law6Quotient (p q : List ℝ) (a : ℝ) (h : polynomial q a ≠ 0) :
    Tendsto (fun x => polynomial p x/polynomial q x) (𝓝[≠] a)
      (𝓝 (polynomial p a/polynomial q a)) :=
  (law6 p a).div (law6 q a) h

/-- Theorem 2.7. Eventual inequalities suffice. -/
theorem law7 {F : Filter ℝ} {f g h : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto f F (𝓝 L)) (hh : Tendsto h F (𝓝 L))
    (lo : ∀ᶠ x in F, f x ≤ g x) (hi : ∀ᶠ x in F, g x ≤ h x) :
    Tendsto g F (𝓝 L) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hh lo hi

theorem direct {a value : ℝ} {f : ℝ → ℝ} (hc : ContinuousAt f a) (eq : f a = value) :
    Tendsto f (𝓝[≠] a) (𝓝 value) := by
  rw [← eq]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

theorem nearPoint (a : ℝ) : ∀ᶠ x in 𝓝[≠] a, x ≠ a := self_mem_nhdsWithin

theorem nearAbove {a b : ℝ} (h : b < a) : ∀ᶠ x in 𝓝[≠] a, b < x :=
  (law4 a 0).1.eventually (Ioi_mem_nhds h)

theorem nearBelow {a b : ℝ} (h : a < b) : ∀ᶠ x in 𝓝[≠] a, x < b :=
  (law4 a 0).1.eventually (Iio_mem_nhds h)

/-- A removable singularity can be filled independently of its value
at the deleted point. -/
theorem removeHole {a value : ℝ} {f : ℝ → ℝ} (g : ℝ → ℝ)
    (hc : ContinuousAt g a) (eq : g a = value)
    (agree : ∀ᶠ x in 𝓝[≠] a, f x = g x) :
    Tendsto f (𝓝[≠] a) (𝓝 value) :=
  (direct hc eq).congr' (agree.mono fun _ h => h.symm)

theorem example13 :
    Tendsto (fun x : ℝ => x) (𝓝[≠] 2) (𝓝 2) ∧
    Tendsto (fun _ : ℝ => (5 : ℝ)) (𝓝[≠] 2) (𝓝 5) := law4 2 5

theorem example14 :
    Tendsto (fun x : ℝ => 4*x+2) (𝓝[≠] (-3)) (𝓝 (-10)) := by
  apply direct
  · fun_prop
  · norm_num

theorem example15 :
    Tendsto (fun x : ℝ => (2*x^2-3*x+1)/(x^3+4)) (𝓝[≠] 2) (𝓝 (1/4)) := by
  apply direct
  · fun_prop (disch := norm_num)
  · norm_num

theorem checkpoint11 :
    Tendsto (fun x : ℝ => (2*x-1)*Real.sqrt (x+4)) (𝓝[≠] 6) (𝓝 (11*Real.sqrt 10)) := by
  have hx := (law4 6 0).1
  have h := ((hx.const_mul 2).sub_const 1).mul (hx.add_const 4).sqrt
  norm_num at h
  exact h

theorem example16 :
    Tendsto (fun x : ℝ => (2*x^2-3*x+1)/(5*x+4)) (𝓝[≠] 3) (𝓝 (10/19)) := by
  apply direct
  · fun_prop (disch := norm_num)
  · norm_num

theorem checkpoint12 :
    Tendsto (fun x : ℝ => 3*x^3-2*x+7) (𝓝[≠] (-2)) (𝓝 (-13)) := by
  apply direct
  · fun_prop
  · norm_num

theorem example17 :
    Tendsto (fun x : ℝ => (x^2-3*x)/(2*x^2-5*x-3)) (𝓝[≠] 3) (𝓝 (3/7)) := by
  apply removeHole (fun x => x/(2*x+1))
  · fun_prop (disch := norm_num)
  · norm_num
  · filter_upwards [nearPoint 3] with x hx
    rw [show x^2-3*x = (x-3)*x by ring,
      show 2*x^2-5*x-3 = (x-3)*(2*x+1) by ring]
    exact mul_div_mul_left _ _ (sub_ne_zero.mpr hx)

theorem checkpoint13 :
    Tendsto (fun x : ℝ => (x^2+4*x+3)/(x^2-9)) (𝓝[≠] (-3)) (𝓝 (1/3)) := by
  apply removeHole (fun x => (x+1)/(x-3))
  · fun_prop (disch := norm_num)
  · norm_num
  · filter_upwards [nearPoint (-3)] with x hx
    rw [show x^2+4*x+3 = (x+3)*(x+1) by ring,
      show x^2-9 = (x+3)*(x-3) by ring]
    exact mul_div_mul_left _ _ (show x+3 ≠ 0 by intro h; apply hx; linarith)

/-- Rationalization of the difference quotient of a shifted square root.
The neighborhood is chosen so the radicand stays positive. -/
theorem radicalLimit (a b : ℝ) (hb : 0 < b) :
    Tendsto (fun x : ℝ => (Real.sqrt (x-a+b^2)-b)/(x-a))
      (𝓝[≠] a) (𝓝 (1/(2*b))) := by
  apply removeHole (fun x => 1/(Real.sqrt (x-a+b^2)+b))
  · have den : Real.sqrt (a-a+b^2)+b ≠ 0 := by positivity
    fun_prop (disch := exact den)
  · rw [sub_self, zero_add, Real.sqrt_sq hb.le, two_mul]
  · filter_upwards [nearPoint a, nearAbove (show a-b^2 < a by nlinarith)] with x hx h
    have d : 0 < Real.sqrt (x-a+b^2)+b := by positivity
    apply (div_eq_div_iff (sub_ne_zero.mpr hx) d.ne').2
    nlinarith [Real.sq_sqrt (show 0 ≤ x-a+b^2 by linarith)]

theorem example18 :
    Tendsto (fun x : ℝ => (Real.sqrt (x+2)-1)/(x+1)) (𝓝[≠] (-1)) (𝓝 (1/2)) := by
  have h := radicalLimit (-1) 1 (by norm_num)
  have e : ∀ x : ℝ, x-(-1)+1^2 = x+2 := by intro x; ring
  simp only [e, mul_one] at h
  simpa only [sub_neg_eq_add] using h

theorem checkpoint14 :
    Tendsto (fun x : ℝ => (Real.sqrt (x-1)-2)/(x-5)) (𝓝[≠] 5) (𝓝 (1/4)) := by
  have h := radicalLimit 5 2 (by norm_num)
  simp only [show ∀ x : ℝ, x-5+2^2 = x-1 by intro x; ring,
    show (2 : ℝ)*2 = 4 by norm_num] at h
  exact h

theorem example19 :
    Tendsto (fun x : ℝ => (1/(x+1)-1/2)/(x-1)) (𝓝[≠] 1) (𝓝 (-1/4)) := by
  apply removeHole (fun x => -1/(2*(x+1)))
  · fun_prop (disch := norm_num)
  · norm_num
  · filter_upwards [nearPoint 1, nearAbove (show (0 : ℝ) < 1 by norm_num)] with x hx h
    have d := sub_ne_zero.mpr hx
    field_simp <;> ring

theorem checkpoint15 :
    Tendsto (fun x : ℝ => (1/(x+2)+1)/(x+3)) (𝓝[≠] (-3)) (𝓝 (-1)) := by
  apply removeHole (fun x => 1/(x+2))
  · fun_prop (disch := norm_num)
  · norm_num
  · filter_upwards [nearPoint (-3), nearBelow (show (-3 : ℝ) < -2 by norm_num)] with x hx h
    have d : x+2 ≠ 0 := by linarith
    have e : x+3 ≠ 0 := by intro k; apply hx; linarith
    field_simp <;> ring

theorem example20 :
    Tendsto (fun x : ℝ => 1/x+5/(x*(x-5))) (𝓝[≠] 0) (𝓝 (-1/5)) := by
  apply removeHole (fun x => 1/(x-5))
  · fun_prop (disch := norm_num)
  · norm_num
  · filter_upwards [nearPoint 0, nearBelow (show (0 : ℝ) < 5 by norm_num)] with x hx h
    have d : x-5 ≠ 0 := by linarith
    field_simp <;> ring

theorem checkpoint16 :
    Tendsto (fun x : ℝ => 1/(x-3)-4/(x^2-2*x-3)) (𝓝[≠] 3) (𝓝 (1/4)) := by
  apply removeHole (fun x => 1/(x+1))
  · fun_prop (disch := norm_num)
  · norm_num
  · filter_upwards [nearPoint 3, nearAbove (show (0 : ℝ) < 3 by norm_num)] with x hx h
    have d := sub_ne_zero.mpr hx
    rw [show x^2-2*x-3 = (x-3)*(x+1) by ring]
    field_simp <;> ring

/-- Example 2.21. No left-hand points of the real square-root domain.
The right-hand limit is zero. -/
theorem example21 :
    (¬ ∃ x : ℝ, x < 3 ∧ 0 ≤ x-3) ∧
    Tendsto (fun x : ℝ => Real.sqrt (x-3)) (𝓝[>] 3) (𝓝 0) := by
  constructor
  · rintro ⟨x,h,k⟩; linarith
  · have h : Tendsto (fun x : ℝ => Real.sqrt (x-3)) (𝓝[≠] 3) (𝓝 0) := by
      apply direct
      · fun_prop
      · norm_num
    exact h.mono_left (nhdsGT_le_nhdsNE 3)

theorem leftBranch {a v : ℝ} {f : ℝ → ℝ} (g : ℝ → ℝ)
    (hc : ContinuousAt g a) (hv : g a = v) (eq : ∀ x < a, f x = g x) :
    Tendsto f (𝓝[<] a) (𝓝 v) := by
  apply ((direct hc hv).mono_left (nhdsLT_le_nhdsNE a)).congr'
  have side : ∀ᶠ x in 𝓝[<] a, x < a := self_mem_nhdsWithin
  exact side.mono fun x hx => (eq x hx).symm

theorem rightBranch {a v : ℝ} {f : ℝ → ℝ} (g : ℝ → ℝ)
    (hc : ContinuousAt g a) (hv : g a = v) (eq : ∀ x > a, f x = g x) :
    Tendsto f (𝓝[>] a) (𝓝 v) := by
  apply ((direct hc hv).mono_left (nhdsGT_le_nhdsNE a)).congr'
  have side : ∀ᶠ x in 𝓝[>] a, a < x := self_mem_nhdsWithin
  exact side.mono fun x hx => (eq x hx).symm

theorem unequalLimits {a L M : ℝ} {f : ℝ → ℝ}
    (hl : Tendsto f (𝓝[<] a) (𝓝 L)) (hr : Tendsto f (𝓝[>] a) (𝓝 M))
    (hne : L ≠ M) : ¬∃ v, Tendsto f (𝓝[≠] a) (𝓝 v) := by
  rintro ⟨v,h⟩
  exact hne ((tendsto_nhds_unique hl (h.mono_left (nhdsLT_le_nhdsNE a))).trans
    (tendsto_nhds_unique (h.mono_left (nhdsGT_le_nhdsNE a)) hr))

def jump (x : ℝ) := if x < 2 then 4*x-3 else (x-3)^2

theorem example22 :
    Tendsto jump (𝓝[<] 2) (𝓝 5) ∧ Tendsto jump (𝓝[>] 2) (𝓝 1) ∧
    ¬∃ v, Tendsto jump (𝓝[≠] 2) (𝓝 v) := by
  have l : Tendsto jump (𝓝[<] 2) (𝓝 5) :=
    leftBranch (fun x => 4*x-3) (by fun_prop) (by norm_num) (fun _ h => if_pos h)
  have r : Tendsto jump (𝓝[>] 2) (𝓝 1) :=
    rightBranch (fun x => (x-3)^2) (by fun_prop) (by norm_num) (fun _ h => if_neg (not_lt.mpr h.le))
  exact ⟨l,r,unequalLimits l r (by norm_num)⟩

def isolatedValue (x : ℝ) := if x < -1 then -x-2 else if x = -1 then 2 else x^3

theorem checkpoint17 :
    isolatedValue (-1) = 2 ∧ Tendsto isolatedValue (𝓝[≠] (-1)) (𝓝 (-1)) := by
  have l : Tendsto isolatedValue (𝓝[<] (-1)) (𝓝 (-1)) :=
    leftBranch (fun x => -x-2) (by fun_prop) (by norm_num) (fun _ h => if_pos h)
  have r : Tendsto isolatedValue (𝓝[>] (-1)) (𝓝 (-1)) :=
    rightBranch (fun x => x^3) (by fun_prop) (by norm_num)
      (fun x h => by simp [isolatedValue, not_lt.mpr h.le, h.ne'])
  refine ⟨by norm_num [isolatedValue], ?_⟩
  rw [← Set.Iio_union_Ioi, nhdsWithin_union]
  exact l.sup r

/-- A positive numerator and a positive vanishing denominator force
the quotient past every real upper bound. -/
theorem positivePole {F : Filter ℝ} {u d : ℝ → ℝ} {L : ℝ}
    (hu : Tendsto u F (𝓝 L)) (hl : 0 < L)
    (hd : Tendsto d F (𝓝 0)) (hp : ∀ᶠ x in F, 0 < d x) :
    Tendsto (fun x => u x/d x) F atTop := by
  have h : Tendsto d F (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within d hd hp
  simpa only [Pi.inv_apply, div_eq_mul_inv, mul_comm] using
    h.inv_tendsto_nhdsGT_zero.atTop_mul_pos hl hu

theorem example23 :
    Tendsto (fun x : ℝ => (x-3)/(x^2-2*x)) (𝓝[<] 2) atTop := by
  have hu : Tendsto (fun x : ℝ => 3-x) (𝓝[≠] 2) (𝓝 1) :=
    direct (by fun_prop) (by norm_num)
  have hd : Tendsto (fun x : ℝ => -(x^2-2*x)) (𝓝[≠] 2) (𝓝 0) :=
    direct (by fun_prop) (by norm_num)
  have side : ∀ᶠ x in 𝓝[<] (2 : ℝ), x < 2 := self_mem_nhdsWithin
  have hp : ∀ᶠ x in 𝓝[<] (2 : ℝ), 0 < -(x^2-2*x) := by
    filter_upwards [side, (nearAbove (show (0 : ℝ) < 2 by norm_num)).filter_mono
      (nhdsLT_le_nhdsNE 2)] with x h k
    nlinarith
  have h := positivePole (hu.mono_left (nhdsLT_le_nhdsNE 2)) zero_lt_one
    (hd.mono_left (nhdsLT_le_nhdsNE 2)) hp
  apply h.congr'
  exact Eventually.of_forall fun x => by
    change (3-x)/(-(x^2-2*x)) = (x-3)/(x^2-2*x)
    rw [show 3-x = -(x-3) by ring, div_neg, neg_div, neg_neg]

theorem checkpoint18 :
    Tendsto (fun x : ℝ => (x+2)/(x-1)^2) (𝓝[≠] 1) atTop := by
  have hu : Tendsto (fun x : ℝ => x+2) (𝓝[≠] 1) (𝓝 3) :=
    direct (by fun_prop) (by norm_num)
  exact positivePole hu (by norm_num) (direct (by fun_prop) (by norm_num))
    ((nearPoint 1).mono fun _ hx => sq_pos_of_ne_zero (sub_ne_zero.mpr hx))

/-- Multiplication by a bounded oscillation preserves a zero limit. -/
theorem boundedOscillation (a : ℝ) (u v : ℝ → ℝ)
    (hu : Tendsto u (𝓝[≠] a) (𝓝 0)) (hv : ∀ x, |v x| ≤ 1) :
    Tendsto (fun x => u x*v x) (𝓝[≠] a) (𝓝 0) := by
  have h : Tendsto (fun x => |u x|) (𝓝[≠] a) (𝓝 0) := by simpa using hu.abs
  have k : Tendsto (fun x => -|u x|) (𝓝[≠] a) (𝓝 0) := by simpa using h.neg
  have bound (x : ℝ) : -|u x| ≤ u x*v x ∧ u x*v x ≤ |u x| := by
    apply abs_le.mp
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (hv x) (abs_nonneg (u x))
  exact law7 k h (Eventually.of_forall fun x => (bound x).1)
    (Eventually.of_forall fun x => (bound x).2)

theorem example24 :
    Tendsto (fun x : ℝ => x*Real.cos x) (𝓝[≠] 0) (𝓝 0) :=
  boundedOscillation 0 (fun x => x) Real.cos (law4 0 0).1 Real.abs_cos_le_one

theorem checkpoint19 :
    Tendsto (fun x : ℝ => x^2*Real.sin (1/x)) (𝓝[≠] 0) (𝓝 0) :=
  boundedOscillation 0 (fun x => x^2) (fun x => Real.sin (1/x))
    (direct (by fun_prop) (by norm_num)) (fun _ => Real.abs_sin_le_one _)

/-- Equations 2.16–2.18. -/
theorem trigonometricLimits :
    Tendsto Real.sin (𝓝[≠] 0) (𝓝 0) ∧ Tendsto Real.cos (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun x : ℝ => Real.sin x/x) (𝓝[≠] 0) (𝓝 1) :=
  ⟨direct Real.continuous_sin.continuousAt Real.sin_zero,
   direct Real.continuous_cos.continuousAt Real.cos_zero, Real.tendsto_sin_div_nhdsNE_zero⟩

theorem example25 :
    Tendsto (fun x : ℝ => (1-Real.cos x)/x) (𝓝[≠] 0) (𝓝 0) :=
  Real.tendsto_one_sub_cos_div_nhdsNE_zero

theorem checkpoint20 :
    Tendsto (fun x : ℝ => (1-Real.cos x)/Real.sin x) (𝓝[≠] 0) (𝓝 0) := by
  have h := example25.div trigonometricLimits.2.2 one_ne_zero
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [nearPoint 0] with x hx
  exact div_div_div_cancel_right₀ hx _ _

/-! ### Student project. Archimedes' inscribed polygons, PDF p. 53

The circle area is obtained as the exhaustion limit of the areas of
regular inscribed polygons. Angle measurements are in radians.
-/

def height (r θ : ℝ) := r*Real.cos (θ/2)
def chord (r θ : ℝ) := 2*r*Real.sin (θ/2)
def wedgeArea (r θ : ℝ) := chord r θ * height r θ / 2
def polygonArea (r : ℝ) (n : ℕ) := (n : ℝ)*wedgeArea r (2*Real.pi/(n : ℝ))

theorem project1 (r θ : ℝ) :
    height r θ ^ 2 + (chord r θ / 2)^2 = r^2 := by
  unfold height chord
  calc
    _ = r^2*(Real.sin (θ/2)^2+Real.cos (θ/2)^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem project2 (r θ : ℝ) : wedgeArea r θ = r^2*Real.sin θ/2 := by
  have h : Real.sin θ = 2*Real.sin (θ/2)*Real.cos (θ/2) := by
    simpa only [show 2*(θ/2) = θ by ring] using Real.sin_two_mul (θ/2)
  rw [wedgeArea, chord, height, h]
  ring

theorem project3 (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    (n : ℝ)*θ = 2*Real.pi ↔ (n : ℝ) = 2*Real.pi/θ :=
  (eq_div_iff hθ.ne').symm

theorem project4 (r : ℝ) (n : ℕ) (hn : 0 < n) :
    polygonArea r n = Real.pi*r^2*(Real.sin (2*Real.pi/(n : ℝ))/(2*Real.pi/(n : ℝ))) := by
  have hp := Real.pi_pos
  have he : (0 : ℝ) < n := by exact_mod_cast hn
  rw [polygonArea, project2]
  field_simp <;> ring

theorem project5 (r : ℝ) :
    Tendsto (polygonArea r) atTop (𝓝 (Real.pi*r^2)) := by
  have hθ : Tendsto (fun n : ℕ => 2*Real.pi/(n : ℝ)) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (fun n : ℕ => 2*Real.pi/(n : ℝ)) (tendsto_const_div_atTop_nhds_zero_nat (2*Real.pi))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change 2*Real.pi/(n : ℝ) ≠ 0
    positivity
  have h := (trigonometricLimits.2.2.comp hθ).const_mul (Real.pi*r^2)
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (project4 r n hn).symm

/-! ### Exercises 83–92. Direct substitution -/

theorem exercise83 :
    Tendsto (fun x : ℝ => 4*x^2-2*x+3) (𝓝[≠] (0)) (𝓝 (3)) := by
  apply direct
  · fun_prop (disch := norm_num)
  · norm_num

theorem exercise84 :
    Tendsto (fun x : ℝ => (x^3+3*x^2+5)/(4-7*x)) (𝓝[≠] (1)) (𝓝 (-3)) := by
  apply direct
  · fun_prop (disch := norm_num)
  · norm_num

theorem exercise85 :
    Tendsto (fun x : ℝ => Real.sqrt (x^2-6*x+3)) (𝓝[≠] (-2)) (𝓝 (Real.sqrt 19)) := by
  apply direct
  · fun_prop (disch := norm_num)
  · norm_num

theorem exercise86 :
    Tendsto (fun x : ℝ => (9*x+1)^2) (𝓝[≠] (-1)) (𝓝 (64)) := by
  apply direct
  · fun_prop (disch := norm_num)
  · norm_num

theorem exercise87 :
    Tendsto (fun x : ℝ => x^2) (𝓝[≠] (7)) (𝓝 (49)) := by
  apply direct
  · fun_prop (disch := norm_num)
  · norm_num

theorem exercise88 :
    Tendsto (fun x : ℝ => 4*x^2-1) (𝓝[≠] (-2)) (𝓝 (15)) := by
  apply direct
  · fun_prop (disch := norm_num)
  · norm_num

theorem exercise89 :
    Tendsto (fun x : ℝ => 1/(1+Real.sin x)) (𝓝[≠] (0)) (𝓝 (1)) := by
  apply direct
  · fun_prop (disch := norm_num)
  · norm_num

theorem exercise90 :
    Tendsto (fun x : ℝ => Real.exp (2*x-x^2)) (𝓝[≠] (2)) (𝓝 (1)) := by
  apply direct
  · fun_prop (disch := norm_num)
  · norm_num

theorem exercise91 :
    Tendsto (fun x : ℝ => (2-7*x)/(x+6)) (𝓝[≠] (1)) (𝓝 (-5/7)) := by
  apply direct
  · fun_prop (disch := norm_num)
  · norm_num

theorem exercise92 :
    Tendsto (fun x : ℝ => Real.log (Real.exp (3*x))) (𝓝[≠] (3)) (𝓝 (9)) := by
  simp only [Real.log_exp]
  apply direct
  · fun_prop (disch := norm_num)
  · norm_num

/-! ### Exercises 93–102. Removable singularities -/

theorem exercise93 :
    Tendsto (fun x : ℝ => (x^2-16)/(x-4)) (𝓝[≠] 4) (𝓝 8) := by
  apply removeHole (fun x => x+4) (by fun_prop) (by norm_num)
  filter_upwards [nearPoint 4] with x hx
  apply (div_eq_iff (sub_ne_zero.mpr hx)).2
  ring

theorem exercise94 :
    Tendsto (fun x : ℝ => (x-2)/(x^2-2*x)) (𝓝[≠] 2) (𝓝 (1/2)) := by
  apply removeHole (fun x => 1/x) (by fun_prop (disch := norm_num)) (by norm_num)
  filter_upwards [nearPoint 2] with x hx
  rw [show x^2-2*x = (x-2)*x by ring]
  simpa only [mul_one] using mul_div_mul_left (1 : ℝ) x (sub_ne_zero.mpr hx)

theorem exercise95 :
    Tendsto (fun x : ℝ => (3*x-18)/(2*x-12)) (𝓝[≠] 6) (𝓝 (3/2)) := by
  apply removeHole (fun _ => 3/2) (by fun_prop) rfl
  filter_upwards [nearPoint 6] with x hx
  apply (div_eq_iff (show 2*x-12 ≠ 0 by intro h; apply hx; linarith)).2
  ring

theorem exercise96 :
    Tendsto (fun h : ℝ => ((1+h)^2-1)/h) (𝓝[≠] 0) (𝓝 2) := by
  apply removeHole (fun h => h+2) (by fun_prop) (by norm_num)
  filter_upwards [nearPoint 0] with x hx
  apply (div_eq_iff hx).2
  ring

theorem exercise97 :
    Tendsto (fun t : ℝ => (t-9)/(Real.sqrt t-3)) (𝓝[≠] 9) (𝓝 6) := by
  apply removeHole (fun t => Real.sqrt t+3) (by fun_prop)
  · have h : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h]; norm_num
  · filter_upwards [nearPoint 9, nearAbove (show (0 : ℝ) < 9 by norm_num)] with t ht hp
    have e := Real.sq_sqrt hp.le
    have nz : Real.sqrt t-3 ≠ 0 := by
      intro h
      rw [show Real.sqrt t = 3 by linarith] at e
      apply ht
      linarith
    apply (div_eq_iff nz).2
    nlinarith

/-- At a = 0 the original term 1/a is undefined. -/
theorem exercise98 (a : ℝ) (ha : a ≠ 0) :
    Tendsto (fun h : ℝ => (1/(a+h)-1/a)/h) (𝓝[≠] 0) (𝓝 (-1/a^2)) := by
  apply removeHole (fun h => -1/(a*(a+h)))
  · fun_prop (disch := simp [ha])
  · simp [pow_two]
  · have e : ∀ᶠ h in 𝓝[≠] (0 : ℝ), a+h ≠ 0 := by
      have hh : Tendsto (fun h => a+h) (𝓝[≠] (0 : ℝ)) (𝓝 a) :=
        direct (by fun_prop) (by norm_num)
      exact hh.eventually (eventually_ne_nhds ha)
    filter_upwards [nearPoint 0, e] with h hn he
    field_simp <;> ring

theorem exercise99 :
    Tendsto (fun x : ℝ => Real.sin x/Real.tan x) (𝓝[≠] Real.pi) (𝓝 (-1)) := by
  apply removeHole Real.cos Real.continuous_cos.continuousAt Real.cos_pi
  filter_upwards [nearPoint Real.pi, nearAbove Real.pi_pos,
    nearBelow (show Real.pi < 2*Real.pi by linarith [Real.pi_pos])] with x hn lo hi
  have h : Real.sin x ≠ 0 := by
    rcases lt_or_gt_of_ne hn with k | k
    · exact (Real.sin_pos_of_pos_of_lt_pi lo k).ne'
    · have e := Real.sin_pos_of_pos_of_lt_pi (show 0 < x-Real.pi by linarith)
        (show x-Real.pi < Real.pi by linarith)
      rw [Real.sin_sub_pi] at e
      linarith
  rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div]
  exact mul_div_cancel_left₀ _ h

theorem exercise100 :
    Tendsto (fun x : ℝ => (x^3-1)/(x^2-1)) (𝓝[≠] 1) (𝓝 (3/2)) := by
  apply removeHole (fun x => (x^2+x+1)/(x+1)) (by fun_prop (disch := norm_num)) (by norm_num)
  filter_upwards [nearPoint 1] with x hx
  rw [show x^3-1 = (x-1)*(x^2+x+1) by ring, show x^2-1 = (x-1)*(x+1) by ring]
  exact mul_div_mul_left _ _ (sub_ne_zero.mpr hx)

theorem exercise101 :
    Tendsto (fun x : ℝ => (2*x^2+3*x-2)/(2*x-1)) (𝓝[≠] (1/2)) (𝓝 (5/2)) := by
  apply removeHole (fun x => x+2) (by fun_prop) (by norm_num)
  filter_upwards [nearPoint (1/2)] with x hx
  apply (div_eq_iff (show 2*x-1 ≠ 0 by intro h; apply hx; linarith)).2
  ring

theorem exercise102 :
    Tendsto (fun x : ℝ => (Real.sqrt (x+4)-1)/(x+3)) (𝓝[≠] (-3)) (𝓝 (1/2)) := by
  have h := radicalLimit (-3) 1 (by norm_num)
  have e : ∀ x : ℝ, x-(-3)+1^2 = x+4 := by intro x; ring
  simp only [e, mul_one] at h
  simpa only [sub_neg_eq_add] using h

/-! ### Exercises 103–106. Signs at the two simple poles -/

theorem rightPole {a L : ℝ} {u : ℝ → ℝ} (hu : Tendsto u (𝓝[≠] a) (𝓝 L)) (hl : 0 < L) :
    Tendsto (fun x => u x/(x-a)) (𝓝[>] a) atTop := by
  have hd : Tendsto (fun x : ℝ => x-a) (𝓝[≠] a) (𝓝 0) :=
    direct (by fun_prop) (by simp)
  have side : ∀ᶠ x in 𝓝[>] a, a < x := self_mem_nhdsWithin
  exact positivePole (hu.mono_left (nhdsGT_le_nhdsNE a)) hl
    (hd.mono_left (nhdsGT_le_nhdsNE a)) (side.mono fun _ hx => sub_pos.mpr hx)

theorem leftPole {a L : ℝ} {u : ℝ → ℝ} (hu : Tendsto u (𝓝[≠] a) (𝓝 L)) (hl : 0 < L) :
    Tendsto (fun x => u x/(x-a)) (𝓝[<] a) atBot := by
  have hd : Tendsto (fun x : ℝ => a-x) (𝓝[≠] a) (𝓝 0) :=
    direct (by fun_prop) (by simp)
  have side : ∀ᶠ x in 𝓝[<] a, x < a := self_mem_nhdsWithin
  have pos := positivePole (hu.mono_left (nhdsLT_le_nhdsNE a)) hl
    (hd.mono_left (nhdsLT_le_nhdsNE a)) (side.mono fun _ hx => sub_pos.mpr hx)
  apply (tendsto_neg_atTop_atBot.comp pos).congr'
  exact Eventually.of_forall fun x => by
    change -(u x/(a-x)) = u x/(x-a)
    rw [show a-x = -(x-a) by ring, div_neg, neg_neg]

def twoPoles (x : ℝ) : ℝ := (2*x^2+7*x-4)/(x^2+x-2)
def firstFactor (x : ℝ) : ℝ := (2*x^2+7*x-4)/(x-1)
def secondFactor (x : ℝ) : ℝ := (2*x^2+7*x-4)/(x+2)

theorem firstResidue : Tendsto firstFactor (𝓝[≠] (-2)) (𝓝 (10/3)) := by
  unfold firstFactor
  apply direct
  · fun_prop (disch := norm_num)
  · norm_num

theorem secondResidue : Tendsto secondFactor (𝓝[≠] 1) (𝓝 (5/3)) := by
  unfold secondFactor
  apply direct
  · fun_prop (disch := norm_num)
  · norm_num

theorem firstExpansion : twoPoles = fun x => firstFactor x/(x-(-2)) := by
  funext x
  rw [twoPoles, firstFactor, div_div, show (x-1)*(x-(-2)) = x^2+x-2 by ring]

theorem secondExpansion : twoPoles = fun x => secondFactor x/(x-1) := by
  funext x
  rw [twoPoles, secondFactor, div_div, show (x+2)*(x-1) = x^2+x-2 by ring]

theorem exercise103 : Tendsto twoPoles (𝓝[<] (-2)) atBot := by
  rw [firstExpansion]
  exact leftPole firstResidue (by norm_num)

theorem exercise104 : Tendsto twoPoles (𝓝[>] (-2)) atTop := by
  rw [firstExpansion]
  exact rightPole firstResidue (by norm_num)

theorem exercise105 : Tendsto twoPoles (𝓝[<] 1) atBot := by
  rw [secondExpansion]
  exact leftPole secondResidue (by norm_num)

theorem exercise106 : Tendsto twoPoles (𝓝[>] 1) atTop := by
  rw [secondExpansion]
  exact rightPole secondResidue (by norm_num)

/-! ### Exercises 107–114. Only the stated component limits are used. -/

theorem exercise107 (f g : ℝ → ℝ) (hf : Tendsto f (𝓝[≠] 6) (𝓝 4))
    (hg : Tendsto g (𝓝[≠] 6) (𝓝 9)) :
    Tendsto (fun x => 2*f x*g x) (𝓝[≠] 6) (𝓝 72) := by
  simpa only [show (2 : ℝ)*4*9 = 72 by norm_num] using (hf.const_mul 2).mul hg

theorem exercise108 (f g : ℝ → ℝ) (hf : Tendsto f (𝓝[≠] 6) (𝓝 4))
    (hg : Tendsto g (𝓝[≠] 6) (𝓝 9)) :
    Tendsto (fun x => (g x-1)/f x) (𝓝[≠] 6) (𝓝 2) := by
  rw [← show ((9 : ℝ)-1)/4 = 2 by norm_num]
  exact (hg.sub_const 1).div hf (by norm_num)

theorem exercise109 (f g : ℝ → ℝ) (hf : Tendsto f (𝓝[≠] 6) (𝓝 4))
    (hg : Tendsto g (𝓝[≠] 6) (𝓝 9)) :
    Tendsto (fun x => f x+1/3*g x) (𝓝[≠] 6) (𝓝 7) := by
  rw [← show (4 : ℝ)+1/3*9 = 7 by norm_num]
  exact hf.add (hg.const_mul ((1 : ℝ)/3))

theorem exercise110 (h : ℝ → ℝ) (hh : Tendsto h (𝓝[≠] 6) (𝓝 6)) :
    Tendsto (fun x => h x^3/2) (𝓝[≠] 6) (𝓝 108) := by
  simpa only [show (6 : ℝ)^3/2 = 108 by norm_num] using (hh.pow 3).div_const 2

theorem exercise111 (f g : ℝ → ℝ) (hf : Tendsto f (𝓝[≠] 6) (𝓝 4))
    (hg : Tendsto g (𝓝[≠] 6) (𝓝 9)) :
    Tendsto (fun x => Real.sqrt (g x-f x)) (𝓝[≠] 6) (𝓝 (Real.sqrt 5)) := by
  simpa only [show (9 : ℝ)-4 = 5 by norm_num] using (hg.sub hf).sqrt

theorem exercise112 (h : ℝ → ℝ) (hh : Tendsto h (𝓝[≠] 6) (𝓝 6)) :
    Tendsto (fun x => x*h x) (𝓝[≠] 6) (𝓝 36) := by
  simpa only [show (6 : ℝ)*6 = 36 by norm_num] using (law4 6 0).1.mul hh

theorem exercise113 (f : ℝ → ℝ) (hf : Tendsto f (𝓝[≠] 6) (𝓝 4)) :
    Tendsto (fun x => (x+1)*f x) (𝓝[≠] 6) (𝓝 28) := by
  simpa only [show ((6 : ℝ)+1)*4 = 28 by norm_num] using ((law4 6 0).1.add_const 1).mul hf

theorem exercise114 (f g h : ℝ → ℝ) (hf : Tendsto f (𝓝[≠] 6) (𝓝 4))
    (hg : Tendsto g (𝓝[≠] 6) (𝓝 9)) (hh : Tendsto h (𝓝[≠] 6) (𝓝 6)) :
    Tendsto (fun x => f x*g x-h x) (𝓝[≠] 6) (𝓝 30) := by
  simpa only [show (4 : ℝ)*9-6 = 30 by norm_num] using (hf.mul hg).sub hh

/-! ### Exercises 115–117. Exact branch formulas and one-sided limits -/

def piece115 (x : ℝ) := if x ≤ 3 then x^2 else x+4
def piece116 (x : ℝ) := if x ≤ 0 then x^3-1 else 1
def piece117 (x : ℝ) := if x < 2 then x^2-2*x+1 else 3-x

theorem exercise115 : Tendsto piece115 (𝓝[<] 3) (𝓝 9) ∧ Tendsto piece115 (𝓝[>] 3) (𝓝 7) :=
  ⟨leftBranch (fun x => x^2) (by fun_prop) (by norm_num) (fun _ h => if_pos h.le),
   rightBranch (fun x => x+4) (by fun_prop) (by norm_num) (fun _ h => if_neg (not_le.mpr h))⟩

theorem exercise116 : Tendsto piece116 (𝓝[<] 0) (𝓝 (-1)) ∧ Tendsto piece116 (𝓝[>] 0) (𝓝 1) :=
  ⟨leftBranch (fun x => x^3-1) (by fun_prop) (by norm_num) (fun _ h => if_pos h.le),
   rightBranch (fun _ => 1) (by fun_prop) rfl (fun _ h => if_neg (not_le.mpr h))⟩

theorem exercise117 : Tendsto piece117 (𝓝[<] 2) (𝓝 1) ∧ Tendsto piece117 (𝓝[>] 2) (𝓝 1) :=
  ⟨leftBranch (fun x => x^2-2*x+1) (by fun_prop) (by norm_num) (fun _ h => if_pos h),
   rightBranch (fun x => 3-x) (by fun_prop) (by norm_num) (fun _ h => if_neg (not_lt.mpr h.le))⟩

/-! ### Exercises 118–125. Interpreting the graph, PDF p. 55

The left rays pass through (-3,0) and (-3,-2) with slope -1. The
right ray of f passes through (0,1) with slope 1. The curved branch
of g is modeled by the parabola with vertex (-3,2) and zero at -1.
The image alone cannot identify a unique interpolation. The results
at 0 and 1 depend on that reading. Values assigned at the jumps have
no effect on the limits.
-/

def graphF (x : ℝ) := if x < -3 then -x-3 else x+1
def graphG (x : ℝ) := if x < -3 then -x-5 else 2-(x+3)^2/2

theorem exercise118 :
    Tendsto (fun x => graphF x+graphG x) (𝓝[>] (-3)) (𝓝 0) := by
  apply rightBranch (fun x => x+1+(2-(x+3)^2/2)) (by fun_prop) (by norm_num)
  intro x hx
  simp [graphF, graphG, not_lt.mpr hx.le]

theorem exercise119 :
    Tendsto (fun x => graphF x-3*graphG x) (𝓝[<] (-3)) (𝓝 6) := by
  apply leftBranch (fun x => (-x-3)-3*(-x-5)) (by fun_prop) (by norm_num)
  intro x hx
  simp [graphF, graphG, hx]

theorem exercise120 :
    Tendsto (fun x => graphF x*graphG x/3) (𝓝[≠] (0)) (𝓝 (-5/6)) := by
  apply removeHole (fun x => (x+1)*(2-(x+3)^2/2)/3)
    (by fun_prop (disch := norm_num)) (by norm_num)
  filter_upwards [nearAbove (show (-3 : ℝ) < 0 by norm_num)] with x hx
  simp [graphF, graphG, not_lt.mpr hx.le]

theorem exercise121 :
    Tendsto (fun x => (2+graphG x)/graphF x) (𝓝[≠] (-5)) (𝓝 (1)) := by
  apply removeHole (fun x => (2+(-x-5))/(-x-3))
    (by fun_prop (disch := norm_num)) (by norm_num)
  filter_upwards [nearBelow (show (-5 : ℝ) < -3 by norm_num)] with x hx
  simp [graphF, graphG, hx]

theorem exercise122 :
    Tendsto (fun x => (graphF x)^2) (𝓝[≠] (1)) (𝓝 (4)) := by
  apply removeHole (fun x => ((x+1))^2)
    (by fun_prop (disch := norm_num)) (by norm_num)
  filter_upwards [nearAbove (show (-3 : ℝ) < 1 by norm_num)] with x hx
  simp [graphF, graphG, not_lt.mpr hx.le]

theorem exercise123 :
    Tendsto (fun x => Real.sqrt (graphF x-graphG x)) (𝓝[≠] (1)) (𝓝 (Real.sqrt 8)) := by
  apply removeHole (fun x => Real.sqrt ((x+1)-(2-(x+3)^2/2)))
    (by fun_prop (disch := norm_num)) (by norm_num)
  filter_upwards [nearAbove (show (-3 : ℝ) < 1 by norm_num)] with x hx
  simp [graphF, graphG, not_lt.mpr hx.le]

theorem exercise124 :
    Tendsto (fun x => x*graphG x) (𝓝[≠] (-7)) (𝓝 (-14)) := by
  apply removeHole (fun x => x*(-x-5))
    (by fun_prop (disch := norm_num)) (by norm_num)
  filter_upwards [nearBelow (show (-7 : ℝ) < -3 by norm_num)] with x hx
  simp [graphF, graphG, hx]

theorem exercise125 :
    Tendsto (fun x => x*graphF x+2*graphG x) (𝓝[≠] (-9)) (𝓝 (-46)) := by
  apply removeHole (fun x => x*(-x-3)+2*(-x-5))
    (by fun_prop (disch := norm_num)) (by norm_num)
  filter_upwards [nearBelow (show (-9 : ℝ) < -3 by norm_num)] with x hx
  simp [graphF, graphG, hx]

/-! ### Exercises 126–130. Squeeze theorem and physical domains -/

/-- The proposed zero limit is false. Every function satisfying the
bounds has limit three. -/
theorem exercise126 (g : ℝ → ℝ) (low : ∀ x, 2*x-1 ≤ g x)
    (high : ∀ x, g x ≤ x^2-2*x+3) :
    Tendsto g (𝓝[≠] 2) (𝓝 3) ∧ ¬ Tendsto g (𝓝[≠] 2) (𝓝 0) := by
  have l : Tendsto (fun x : ℝ => 2*x-1) (𝓝[≠] 2) (𝓝 3) :=
    direct (by fun_prop) (by norm_num)
  have r : Tendsto (fun x : ℝ => x^2-2*x+3) (𝓝[≠] 2) (𝓝 3) :=
    direct (by fun_prop) (by norm_num)
  have h := law7 l r (Eventually.of_forall low) (Eventually.of_forall high)
  exact ⟨h, fun h0 => (by norm_num : (3 : ℝ) ≠ 0) (tendsto_nhds_unique h h0)⟩

theorem exercise127 :
    Tendsto (fun θ : ℝ => θ^2*Real.cos (1/θ)) (𝓝[≠] 0) (𝓝 0) :=
  boundedOscillation 0 (fun x => x^2) (fun x => Real.cos (1/x))
    (direct (by fun_prop) (by norm_num)) (fun _ => Real.abs_cos_le_one _)

def rationalSplit (x : ℝ) : ℝ := by
  classical
  exact if ∃ q : ℚ, (q : ℝ) = x then 0 else x^2

theorem exercise128 : Tendsto rationalSplit (𝓝[≠] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x^2) (𝓝[≠] 0) (𝓝 0) :=
    direct (by fun_prop) (by norm_num)
  have low : ∀ x, 0 ≤ rationalSplit x := by
    intro x
    unfold rationalSplit
    split <;> first | exact sq_nonneg x | exact le_rfl
  have high : ∀ x, rationalSplit x ≤ x^2 := by
    intro x
    unfold rationalSplit
    split <;> first | exact sq_nonneg x | exact le_rfl
  exact law7 tendsto_const_nhds h (Eventually.of_forall low) (Eventually.of_forall high)

/-- Electric field in N/C for the given positive point charge. The
distance is strictly positive. Divergence describes the ideal model,
not a defined field value at the charge. -/
def pointField (r : ℝ) : ℝ := (8.988*10^9*(1/10^10))/r^2

theorem exercise129 :
    (∀ r : ℝ, 0 < r → pointField r = 0.8988/r^2) ∧
    Tendsto pointField (𝓝[>] 0) atTop := by
  constructor
  · intro r hr
    unfold pointField
    rw [show (8.988 : ℝ)*10^9*(1/10^10) = 0.8988 by norm_num]
  · have side : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    have d : Tendsto (fun r : ℝ => r^2) (𝓝[≠] 0) (𝓝 0) :=
      direct (by fun_prop) (by norm_num)
    unfold pointField
    exact positivePole tendsto_const_nhds (by norm_num)
      (d.mono_left (nhdsGT_le_nhdsNE 0)) (side.mono fun _ hr => sq_pos_of_pos hr)

/-- Density is positive. For fixed mass 8 kg the model requires
unbounded volume as density approaches zero from above. -/
theorem exercise130 :
    (∀ ρ : ℝ, 0 < ρ → ρ*(8/ρ) = 8) ∧
    Tendsto (fun ρ : ℝ => 8/ρ) (𝓝[>] 0) atTop := by
  constructor
  · intro ρ hp; field_simp
  · have side : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ := self_mem_nhdsWithin
    exact positivePole tendsto_const_nhds (by norm_num)
      ((law4 0 0).1.mono_left (nhdsGT_le_nhdsNE 0)) side

/-! ### Supporting checks for the root law and the removable singularities -/

/-- The fractional real power used above really is an nth root. -/
theorem rootPower (n : ℕ) (hn : 0 < n) (u : ℝ) (hu : 0 ≤ u) :
    (u^((1 : ℝ)/n))^n = u := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_mul_natCast hu, div_mul_cancel₀ _ hn', Real.rpow_one]

theorem signedRootPower (n : ℕ) (hn : 0 < n) (u : ℝ) (hu : Odd n ∨ 0 ≤ u) :
    (realRoot n u)^n = u := by
  have p : (1 : ℝ)/(n : ℝ) ≠ 0 := by positivity
  by_cases ho : Odd n
  · rw [realRoot, if_pos ho]
    rcases le_total 0 u with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), Real.zero_rpow p,
        sub_zero, rootPower n hn _ h]
    · have hp := neg_nonneg.mpr h
      rw [max_eq_right h, max_eq_left hp, Real.zero_rpow p, zero_sub,
        ho.neg_pow, rootPower n hn _ hp, neg_neg]
  · rw [realRoot, if_neg ho]
    exact rootPower n hn u (hu.resolve_left ho)

/-- The numerator and denominator vanish separately at the test point. -/
def indeterminate (p q : ℝ → ℝ) (a : ℝ) : Prop := p a = 0 ∧ q a = 0

theorem exercise93Form : indeterminate (fun x => x^2-16) (fun x => x-4) 4 := by
  norm_num [indeterminate]

theorem exercise94Form : indeterminate (fun x => x-2) (fun x => x^2-2*x) 2 := by
  norm_num [indeterminate]

theorem exercise95Form : indeterminate (fun x => 3*x-18) (fun x => 2*x-12) 6 := by
  norm_num [indeterminate]

theorem exercise96Form : indeterminate (fun x => (1+x)^2-1) (fun x => x) 0 := by
  norm_num [indeterminate]

theorem exercise97Form : indeterminate (fun x => x-9) (fun x => Real.sqrt x-3) 9 := by
  have h : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [indeterminate, h]

theorem exercise98Form (a : ℝ) (ha : a ≠ 0) :
    indeterminate (fun x => 1/(a+x)-1/a) (fun x => x) 0 := by
  simp [indeterminate]

theorem exercise99Form : indeterminate Real.sin Real.tan Real.pi := by
  simp [indeterminate, Real.tan_eq_sin_div_cos]

theorem exercise100Form : indeterminate (fun x => x^3-1) (fun x => x^2-1) 1 := by
  norm_num [indeterminate]

theorem exercise101Form : indeterminate (fun x => 2*x^2+3*x-2) (fun x => 2*x-1) (1/2) := by
  norm_num [indeterminate]

theorem exercise102Form :
    indeterminate (fun x => Real.sqrt (x+4)-1) (fun x => x+3) (-3) := by
  norm_num [indeterminate]

/-- On the physical half-line the graph decreases strictly and stays positive. -/
theorem exercise129Graph (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    0 < pointField b ∧ pointField b < pointField a := by
  have hb : 0 < b := ha.trans hab
  rw [exercise129.1 a ha, exercise129.1 b hb]
  constructor
  · positivity
  · apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith

theorem exercise130Graph (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    0 < 8/b ∧ 8/b < 8/a := by
  have hb : 0 < b := ha.trans hab
  exact ⟨by positivity, (div_lt_div_iff₀ hb ha).2 (by linarith)⟩

end PhysicsDegree.Limits.Laws
end
