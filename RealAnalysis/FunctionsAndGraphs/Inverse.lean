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
namespace PhysicsDegree.Calculus.Inverse

/-! ## §1.4 · Inverse functions (chapter PDF pp. 72–89)
A domain is part of the mathematical data. In particular, Lean's total
reciprocal and square root must not create spurious points on the graph. -/

def InversePair (f g : ℝ → ℝ) (D E : Set ℝ) : Prop :=
  (∀ x ∈ D, f x ∈ E ∧ g (f x) = x) ∧ (∀ y ∈ E, g y ∈ D ∧ f (g y) = y)

theorem horizontalLineTest (D : Set ℝ) (f : ℝ → ℝ) :
    Set.InjOn f D ↔ ∀ y, ∀ x ∈ D, ∀ z ∈ D, f x = y → f z = y → x = z := by
  constructor
  · exact fun h _ _ hx _ hz a b => h hx hz (a.trans b.symm)
  · exact fun h x hx z hz a => h (f z) x hx z hz a rfl

theorem inverseCharacterization {D E : Set ℝ} {f g : ℝ → ℝ} (h : InversePair f g D E) :
    Set.InjOn f D ∧ f '' D = E ∧ g '' E = D := by
  refine ⟨?_, Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx z hz eq
    exact (h.1 x hx).2.symm.trans ((congrArg g eq).trans (h.1 z hz).2)
  · rintro _ ⟨x,hx,rfl⟩
    exact (h.1 x hx).1
  · exact fun y hy => ⟨g y,(h.2 y hy).1,(h.2 y hy).2⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (h.2 y hy).1
  · exact fun x hx => ⟨f x,(h.1 x hx).1,(h.1 x hx).2⟩

theorem graphReflection {D E : Set ℝ} {f g : ℝ → ℝ} (h : InversePair f g D E) (x y : ℝ) :
    x ∈ D ∧ f x = y ↔ y ∈ E ∧ g y = x := by
  constructor
  · rintro ⟨hx,rfl⟩
    exact h.1 x hx
  · rintro ⟨hy,rfl⟩
    exact h.2 y hy

theorem inverseExists (f : ℝ → ℝ) (D : Set ℝ) (h : Set.InjOn f D) :
    ∃ g, InversePair f g D (f '' D) := by
  classical
  let g := fun y => if hy : y ∈ f '' D then Classical.choose hy else (0 : ℝ)
  have hg : ∀ y ∈ f '' D, g y ∈ D ∧ f (g y) = y := by
    intro y hy
    simp only [g, dif_pos hy]
    exact Classical.choose_spec hy
  refine ⟨g, ?_, hg⟩
  intro x hx
  have hm : f x ∈ f '' D := ⟨x,hx,rfl⟩
  exact ⟨hm,h (hg _ hm).1 hx (hg _ hm).2⟩

theorem affinePair (a b : ℝ) (ha : a ≠ 0) :
    InversePair (fun x => a*x+b) (fun y => (y-b)/a) Set.univ Set.univ := by
  constructor <;> intro t _ <;> refine ⟨Set.mem_univ _, ?_⟩ <;> field_simp <;> ring

theorem example28 :
    (¬ Set.InjOn (fun x : ℝ => ⌊x⌋) (Set.Ici 0)) ∧ Function.Injective (fun x : ℝ => 1/x) := by
  constructor
  · intro h
    have e := h (show (0 : ℝ) ∈ Set.Ici 0 by simp)
      (show (1/2 : ℝ) ∈ Set.Ici 0 by norm_num) (by norm_num)
    norm_num at e
  · intro x y h
    simpa using h

theorem checkpoint23 : ¬ Function.Injective (fun x : ℝ => x^3-x) := by
  intro h
  have : (0 : ℝ) = 1 := h (by norm_num)
  norm_num at this

theorem example29 :
    InversePair (fun x => 3*x-4) (fun y => (y+4)/3) Set.univ Set.univ := by
  constructor <;> intro t _ <;> refine ⟨Set.mem_univ _, ?_⟩ <;> ring

theorem checkpoint24 :
    InversePair (fun x => 3*x/(x-2)) (fun y => 2*y/(y-3)) {x | x ≠ 2} {y | y ≠ 3} := by
  constructor
  · intro x hx
    change x ≠ 2 at hx
    have hn := sub_ne_zero.mpr hx
    have h : 3*x/(x-2) ≠ 3 := fun e => by
      have := (div_eq_iff hn).mp e
      linarith
    refine ⟨h, ?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    field_simp
    <;> ring
  · intro y hy
    change y ≠ 3 at hy
    have hn := sub_ne_zero.mpr hy
    have h : 2*y/(y-3) ≠ 2 := fun e => by
      have := (div_eq_iff hn).mp e
      linarith
    refine ⟨h, ?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    field_simp
    <;> ring

theorem squareBranch (a b : ℝ) :
    InversePair (fun x => (x-a)^2+b) (fun y => Real.sqrt (y-b)+a)
      (Set.Ici a) (Set.Ici b) := by
  simp only [InversePair, Set.mem_Ici, Set.mem_Iic, Set.mem_Iio, Set.mem_Ioi, Set.mem_setOf_eq]
  constructor
  · intro x hx
    change a ≤ x at hx
    refine ⟨show b ≤ (x-a)^2+b by nlinarith, ?_⟩
    rw [add_sub_cancel_right, Real.sqrt_sq (sub_nonneg.mpr hx), sub_add_cancel]
  · intro y hy
    change b ≤ y at hy
    refine ⟨show a ≤ Real.sqrt (y-b)+a by linarith [Real.sqrt_nonneg (y-b)], ?_⟩
    rw [add_sub_cancel_right, Real.sq_sqrt (sub_nonneg.mpr hy), sub_add_cancel]

theorem example30 :
    InversePair (fun x => Real.sqrt (x+2)) (fun y => y^2-2) (Set.Ici (-2)) (Set.Ici 0) := by
  have h := squareBranch 0 (-2)
  simpa [InversePair, sub_eq_add_neg, and_comm] using h

theorem checkpoint25 :
    InversePair (fun x => 2*x+3) (fun y => (y-3)/2) Set.univ Set.univ :=
  affinePair 2 3 (by norm_num)

theorem example31 :
    (¬ Function.Injective (fun x : ℝ => (x+1)^2)) ∧
    InversePair (fun x => (x+1)^2) (fun y => Real.sqrt y-1) (Set.Ici (-1)) (Set.Ici 0) := by
  constructor
  · intro h
    have : (-2 : ℝ) = 0 := h (by norm_num)
    norm_num at this
  · simpa [sub_eq_add_neg] using squareBranch (-1) 0

theorem checkpoint26 :
    InversePair (fun x => 1/x^2) (fun y => -Real.sqrt (1/y)) (Set.Iio 0) (Set.Ioi 0) := by
  simp only [InversePair, Set.mem_Ici, Set.mem_Iic, Set.mem_Iio, Set.mem_Ioi, Set.mem_setOf_eq]
  constructor
  · intro x hx
    change x < 0 at hx
    refine ⟨show 0 < 1/x^2 from one_div_pos.mpr (sq_pos_of_ne_zero hx.ne), ?_⟩
    rw [one_div_one_div, Real.sqrt_sq_eq_abs, abs_of_neg hx, neg_neg]
  · intro y hy
    change 0 < y at hy
    refine ⟨show -Real.sqrt (1/y) < 0 from neg_neg_of_pos (by positivity), ?_⟩
    rw [neg_sq, Real.sq_sqrt (by positivity : 0 ≤ 1/y), one_div_one_div]

/-! Graphs on pp. 86–87 are modeled by functions matching their marked
features. Only sampled equal heights are needed for negative answers. -/
theorem exercise183 : ¬ Function.Injective (fun x : ℝ => |x|) := by
  intro h
  have : (-1 : ℝ) = 1 := h (by norm_num)
  norm_num at this

theorem exercise184 : Set.InjOn Real.log (Set.Ioi 0) := by
  intro x hx y hy e
  exact (Real.exp_log hx).symm.trans ((congrArg Real.exp e).trans (Real.exp_log hy))

theorem exercise185 : ¬ Set.InjOn (fun x : ℝ => Real.sqrt (9-x^2)) (Set.Icc (-3) 3) := by
  intro h
  have e := h (show (-3 : ℝ) ∈ Set.Icc (-3) 3 by norm_num)
    (show (3 : ℝ) ∈ Set.Icc (-3) 3 by norm_num) (by norm_num)
  norm_num at e

theorem exercise186 : ¬ Function.Injective (fun x : ℝ => x^3-3*x^2) := by
  intro h
  have : (0 : ℝ) = 3 := h (by norm_num)
  norm_num at this

/-- The real cube root, including negative inputs. -/
theorem cubeUnique (x y : ℝ) (e : x^3 = y^3) : x = y := by
  have h : (x-y)^2*((x-y)^2+3*(x+y)^2) = 0 := by
    have h' := congrArg (fun u : ℝ => (x-y)*u) e
    linarith
  rcases mul_eq_zero.mp h with h|h <;> nlinarith [sq_nonneg (x+y)]

theorem cubeExists (a : ℝ) : ∃ t : ℝ, t^3 = a := by
  let r := |a|+1
  have hr : 1 ≤ r := by unfold r; linarith [abs_nonneg a]
  have h : r ≤ r^3 := by nlinarith [mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ r^2-1 by nlinarith)]
  have he : a ∈ Set.Icc ((-r)^3) (r^3) := by
    have : |a|+1 ≤ r^3 := h
    constructor <;> linarith [le_abs_self a, neg_le_abs a]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show -r ≤ r by linarith)
    (show ContinuousOn (fun x : ℝ => x^3) (Set.Icc (-r) r) from
      (continuous_id.pow 3).continuousOn) he
  exact ⟨x,hx⟩

def cubeRoot (a : ℝ) := Classical.choose (cubeExists a)
theorem cubeRootCube (a : ℝ) : (cubeRoot a)^3 = a := Classical.choose_spec (cubeExists a)
theorem cubeCubeRoot (a : ℝ) : cubeRoot (a^3) = a := cubeUnique _ _ (cubeRootCube _)

theorem exercise187 : Function.Injective cubeRoot := by
  intro x y h
  exact (cubeRootCube x).symm.trans ((congrArg (fun t => t^3) h).trans (cubeRootCube y))

theorem exercise188 : ¬ Function.Injective (fun x : ℝ => min x 3) := by
  intro h
  have : (4 : ℝ) = 5 := h (by norm_num)
  norm_num at this

theorem exercise189 :
    InversePair (fun x => x^2-4) (fun y => Real.sqrt (y+4)) (Set.Ici 0) (Set.Ici (-4)) := by
  simpa [sub_eq_add_neg] using squareBranch 0 (-4)

theorem exercise190 :
    InversePair (fun x => cubeRoot (x-4)) (fun y => y^3+4) Set.univ Set.univ := by
  constructor <;> intro t _ <;> simp [cubeRootCube, cubeCubeRoot]

theorem exercise191 :
    InversePair (fun x => x^3+1) (fun y => cubeRoot (y-1)) Set.univ Set.univ := by
  constructor <;> intro t _ <;> simp [cubeRootCube, cubeCubeRoot]

theorem exercise192 :
    InversePair (fun x => (x-1)^2) (fun y => 1-Real.sqrt y) (Set.Iic 1) (Set.Ici 0) := by
  simp only [InversePair, Set.mem_Ici, Set.mem_Iic, Set.mem_Iio, Set.mem_Ioi, Set.mem_setOf_eq]
  constructor
  · intro x hx
    change x ≤ 1 at hx
    refine ⟨show 0 ≤ (x-1)^2 from sq_nonneg _, ?_⟩
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx)]
    ring
  · intro y hy
    refine ⟨show 1-Real.sqrt y ≤ 1 by linarith [Real.sqrt_nonneg y], ?_⟩
    rw [show 1-Real.sqrt y-1 = -Real.sqrt y by ring, neg_sq, Real.sq_sqrt hy]

theorem exercise193 :
    InversePair (fun x => Real.sqrt (x-1)) (fun y => y^2+1) (Set.Ici 1) (Set.Ici 0) := by
  have h := squareBranch 0 1
  simpa [InversePair, and_comm] using h

theorem exercise194 :
    InversePair (fun x => 1/(x+2)) (fun y => 1/y-2) {x | x ≠ -2} {y | y ≠ 0} := by
  simp only [InversePair, Set.mem_Ici, Set.mem_Iic, Set.mem_Iio, Set.mem_Ioi, Set.mem_setOf_eq]
  constructor
  · intro x hx
    change x ≠ -2 at hx
    refine ⟨one_div_ne_zero (by intro e; apply hx; linarith : x+2 ≠ 0), ?_⟩
    rw [one_div_one_div, add_sub_cancel_right]
  · intro y hy
    change y ≠ 0 at hy
    refine ⟨show 1/y-2 ≠ -2 by have := one_div_ne_zero hy; intro e; apply this; linarith, ?_⟩
    rw [sub_add_cancel, one_div_one_div]

theorem exercise195 :
    InversePair (fun x => x/2+1) (fun y => 2*y-2) Set.univ Set.univ := by
  constructor <;> intro t _ <;> refine ⟨Set.mem_univ _, ?_⟩ <;> ring

/-- Decreasing exponential through (0,1), (-1,2), (-2,4). -/
theorem exercise196 :
    InversePair (fun x => Real.exp (-x*Real.log 2)) (fun y => -Real.log y/Real.log 2)
      Set.univ (Set.Ioi 0) := by
  simp only [InversePair, Set.mem_Ici, Set.mem_Iic, Set.mem_Iio, Set.mem_Ioi, Set.mem_setOf_eq]
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  constructor
  · intro x _
    refine ⟨Real.exp_pos _, ?_⟩
    rw [Real.log_exp]
    field_simp
    <;> ring
  · intro y hy
    refine ⟨Set.mem_univ _, ?_⟩
    rw [show -(-Real.log y/Real.log 2)*Real.log 2 = Real.log y by field_simp]
    exact Real.exp_log hy

/-- Reflection of the two segments through (0,1), (4,6), (8,8). -/
theorem exercise197 (x y : ℝ) :
    ((0 ≤ x ∧ x ≤ 4 ∧ y = 1+5*x/4) ∨ (4 ≤ x ∧ x ≤ 8 ∧ y = 4+x/2)) ↔
    ((1 ≤ y ∧ y ≤ 6 ∧ x = 4*(y-1)/5) ∨ (6 ≤ y ∧ y ≤ 8 ∧ x = 2*(y-4))) := by
  constructor <;> rintro (⟨a,b,c⟩|⟨a,b,c⟩)
  · left; exact ⟨by linarith, by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith, by linarith⟩

theorem exercise198 :
    InversePair (fun x => Real.sqrt (-x)) (fun y => -y^2) (Set.Iic 0) (Set.Ici 0) := by
  simp only [InversePair, Set.mem_Ici, Set.mem_Iic, Set.mem_Iio, Set.mem_Ioi, Set.mem_setOf_eq]
  constructor
  · intro x hx
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt (neg_nonneg.mpr hx), neg_neg]
  · intro y hy
    refine ⟨show -y^2 ≤ 0 from neg_nonpos.mpr (sq_nonneg y), ?_⟩
    rw [neg_neg, Real.sqrt_sq hy]

theorem exercise199 :
    InversePair (fun x => 8*x) (fun y => y/8) Set.univ Set.univ := by
  simpa using affinePair 8 0 (by norm_num)

theorem exercise200 :
    InversePair (fun x => 8*x+3) (fun y => (y-3)/8) Set.univ Set.univ :=
  affinePair 8 3 (by norm_num)

theorem exercise201 : ¬ Function.LeftInverse (fun y : ℝ => (y+5)/7) (fun x => 5*x-7) := by
  intro h
  have := h 0
  norm_num at this

theorem exercise202 : ¬ Function.LeftInverse (fun y : ℝ => 3/2*y+3) (fun x => 2/3*x+2) := by
  intro h
  have := h 0
  norm_num at this

theorem exercise203 :
    InversePair (fun x => 1/(x-1)) (fun y => 1/y+1) {x | x ≠ 1} {y | y ≠ 0} := by
  simp only [InversePair, Set.mem_Ici, Set.mem_Iic, Set.mem_Iio, Set.mem_Ioi, Set.mem_setOf_eq]
  constructor
  · intro x hx
    refine ⟨one_div_ne_zero (sub_ne_zero.mpr hx), ?_⟩
    rw [one_div_one_div, sub_add_cancel]
  · intro y hy
    change y ≠ 0 at hy
    refine ⟨show 1/y+1 ≠ 1 by have := one_div_ne_zero hy; intro e; apply this; linarith, ?_⟩
    rw [add_sub_cancel_right, one_div_one_div]

theorem exercise204 :
    InversePair (fun x => x^3+1) (fun y => cubeRoot (y-1)) Set.univ Set.univ := exercise191

theorem exercise205 :
    InversePair (fun x => x^2+2*x+1) (fun y => -1+Real.sqrt y) (Set.Ici (-1)) (Set.Ici 0) := by
  rw [show (fun x : ℝ => x^2+2*x+1) = (fun x => (x+1)^2) by funext x; ring,
    show (fun y : ℝ => -1+Real.sqrt y) = (fun y => Real.sqrt y-1) by funext y; ring]
  exact example31.2

theorem exercise206 :
    InversePair (fun x => Real.sqrt (4-x^2)) (fun y => Real.sqrt (4-y^2))
      (Set.Icc 0 2) (Set.Icc 0 2) := by
  suffices h : ∀ x ∈ Set.Icc (0:ℝ) 2, Real.sqrt (4-x^2) ∈ Set.Icc (0:ℝ) 2 ∧
      Real.sqrt (4-Real.sqrt (4-x^2)^2) = x from ⟨h,h⟩
  rintro x ⟨h,k⟩
  have e := Real.sq_sqrt (by nlinarith : 0 ≤ 4-x^2)
  refine ⟨⟨Real.sqrt_nonneg _, by nlinarith [sq_nonneg x]⟩, ?_⟩
  rw [e, sub_sub_cancel, Real.sqrt_sq h]

theorem example32 :
    Real.arcsin (-Real.sqrt 3/2) = -(π/3) ∧ Real.tan (Real.arctan (-1/3)) = -1/3 ∧
    Real.arccos (Real.cos (5*π/4)) = 3*π/4 ∧ Real.arcsin (Real.cos (2*π/3)) = -(π/6) := by
  have hp := Real.pi_pos
  refine ⟨?_, Real.tan_arctan _, ?_, ?_⟩
  · rw [show -Real.sqrt 3/2 = Real.sin (-(π/3)) by rw [Real.sin_neg, Real.sin_pi_div_three]; ring]
    exact Real.arcsin_sin (by linarith) (by linarith)
  · rw [show 5*π/4 = 2*π-3*π/4 by ring, Real.cos_two_pi_sub]
    exact Real.arccos_cos (by linarith) (by linarith)
  · rw [show 2*π/3 = π-π/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three,
      show -(1/2 : ℝ) = Real.sin (-(π/6)) by rw [Real.sin_neg, Real.sin_pi_div_six]]
    exact Real.arcsin_sin (by linarith) (by linarith)

theorem exercise207 : Real.arctan (Real.sqrt 3/3) = π/6 := by
  have h : Real.sqrt 3/3 = 1/Real.sqrt 3 := by
    field_simp
    <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [h, ← Real.tan_pi_div_six]
  exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

theorem exercise208 : Real.arccos (-Real.sqrt 2/2) = 3*π/4 := by
  rw [show -Real.sqrt 2/2 = Real.cos (3*π/4) by
    rw [show 3*π/4 = π-π/4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]; ring]
  exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- Principal arccotangent takes values between 0 and π. -/
theorem exercise209 : π/2 - Real.arctan 1 = π/4 := by rw [Real.arctan_one]; ring

theorem exercise210 : Real.arcsin (-1) = -(π/2) := by rw [Real.arcsin_neg, Real.arcsin_one]

theorem exercise211 : Real.arccos (Real.sqrt 3/2) = π/6 := by
  rw [← Real.cos_pi_div_six]
  exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

theorem exercise212 : Real.cos (Real.arctan (Real.sqrt 3)) = 1/2 := by
  rw [Real.cos_arctan, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num [show Real.sqrt 4 = 2 from by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]

theorem exercise213 : Real.sin (Real.arccos (Real.sqrt 2/2)) = Real.sqrt 2/2 := by
  rw [← Real.cos_pi_div_four, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    Real.sin_pi_div_four, Real.cos_pi_div_four]

theorem exercise214 : Real.arcsin (Real.sin (π/3)) = π/3 :=
  Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

theorem exercise215 : Real.arctan (Real.tan (-(π/6))) = -(π/6) :=
  Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- Recover Fahrenheit from Celsius. -/
theorem exercise216 :
    InversePair (fun x => 5/9*(x-32)) (fun y => 9/5*y+32) Set.univ Set.univ := by
  constructor <;> intro t _ <;> refine ⟨Set.mem_univ _, ?_⟩ <;> ring

/-- The nonnegative radial distance in centimetres is recovered from speed. -/
theorem exercise217 (x v : ℝ) (hx : 0 ≤ x) (hv : v ≤ 20) :
    (500*(0.04-x^2) = v ↔ x = Real.sqrt (0.04-v/500)) := by
  constructor
  · intro h
    rw [show 0.04-v/500 = x^2 by linarith, Real.sqrt_sq hx]
  · intro h
    rw [h, Real.sq_sqrt (by linarith : 0 ≤ 0.04-v/500)]
    ring

theorem exercise217Values :
    (0.04-15/500 : ℝ) = 0.1^2 ∧ (0.04-10/500 : ℝ) = 0.02 ∧
      (0.04-5/500 : ℝ) = 0.03 := by norm_num

theorem exercise218 :
    InversePair (fun x => 2*x+24) (fun y => (y-24)/2) Set.univ Set.univ ∧
    (2*6+24 : ℝ) = 36 ∧ (2*8+24 : ℝ) = 40 ∧ (2*10+24 : ℝ) = 44 ∧
    (2*12+24 : ℝ) = 48 ∧ ((46-24)/2 : ℝ) = 11 ∧ ((52-24)/2 : ℝ) = 14 ∧
    ((62-24)/2 : ℝ) = 19 ∧ ((70-24)/2 : ℝ) = 23 :=
  ⟨affinePair 2 24 (by norm_num), by norm_num⟩

theorem exercise219 (p c : ℝ) (hp : p < 85) (hc : 0 ≤ c) :
    (75*p/(85-p) = c ↔ p = 85*c/(75+c)) ∧
    (75*25/(85-25) : ℝ) = 125/4 ∧ (75*40/(85-40) : ℝ) = 200/3 ∧
    (75*50/(85-50) : ℝ) = 750/7 ∧ (85*50/(75+50) : ℝ) = 34 := by
  refine ⟨?_, by norm_num⟩
  rw [div_eq_iff (by linarith : 85-p ≠ 0), eq_div_iff (by linarith : 75+c ≠ 0)]
  constructor <;> intro h <;> linarith

theorem exercise220 :
    InversePair (fun t => 25/4*t+54) (fun v => (v-54)/(25/4)) Set.univ Set.univ ∧
    (25/4*10+54 : ℝ) = 116.5 ∧ ((150-54)/(25/4) : ℝ) = 15.36 :=
  ⟨affinePair _ _ (by norm_num), by norm_num⟩

/-! ### Applications and principal values -/

def machDegrees (m : ℝ) := 360*Real.arcsin (1/m)/π

/-- Rational certificates for sine. Iterate the triple angle formula twice.
Starting with a small argument limits the cubic remainder. -/
def lo (a b : ℝ) := 3*a-4*b^3
def hi (a b : ℝ) := 3*b-4*a^3

theorem cubeMono (a b : ℝ) (h : a ≤ b) : a^3 ≤ b^3 := by
  have hn : 0 ≤ a^2+a*b+b^2 := by nlinarith [sq_nonneg (a+b),sq_nonneg a,sq_nonneg b]
  linarith [mul_nonneg (sub_nonneg.mpr h) hn]

theorem tripleBounds {a b t : ℝ} (h : a ≤ Real.sin t ∧ Real.sin t ≤ b) :
    lo a b ≤ Real.sin (3*t) ∧ Real.sin (3*t) ≤ hi a b := by
  rw [Real.sin_three_mul]
  unfold lo hi
  constructor <;> linarith [h.1,h.2,cubeMono _ _ h.1,cubeMono _ _ h.2]

def lowerSin (t : ℝ) :=
  let a := t-t^3/6
  let b := t+t^3/6
  lo (lo a b) (hi a b)

def upperSin (t : ℝ) :=
  let a := t-t^3/6
  let b := t+t^3/6
  hi (lo a b) (hi a b)

theorem nineBounds (t : ℝ) (ht : 0 ≤ t) :
    lowerSin t ≤ Real.sin (9*t) ∧ Real.sin (9*t) ≤ upperSin t := by
  have h := Real.abs_sub_sin_le t
  rw [abs_of_nonneg ht, abs_le] at h
  have r : t-t^3/6 ≤ Real.sin t ∧ Real.sin t ≤ t+t^3/6 := by
    constructor <;> linarith [h.1,h.2]
  rw [show 9*t = 3*(3*t) by ring]
  exact tripleBounds (tripleBounds r)

theorem roundMach (m n a b : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) (hc : 9*b ≤ π/2)
    (hm : -1 ≤ 1/m) (hm' : 1/m ≤ 1)
    (low : upperSin a < 1/m) (high : 1/m < lowerSin b)
    (l : (n-0.5)*π < 360*(9*a)) (r : 360*(9*b) < (n+0.5)*π) :
    n-0.5 < machDegrees m ∧ machDegrees m < n+0.5 := by
  have hp := Real.pi_pos
  have left : 9*a < Real.arcsin (1/m) := by
    by_contra! h
    have e := Real.strictMonoOn_sin.monotoneOn (Real.arcsin_mem_Icc (1/m))
      (show 9*a ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith, by linarith⟩) h
    rw [Real.sin_arcsin hm hm'] at e
    linarith [(nineBounds a ha).2]
  have right : Real.arcsin (1/m) < 9*b := by
    by_contra! h
    have e := Real.strictMonoOn_sin.monotoneOn
      (show 9*b ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith, hc⟩) (Real.arcsin_mem_Icc (1/m)) h
    rw [Real.sin_arcsin hm hm'] at e
    linarith [(nineBounds b (ha.trans hb)).1]
  unfold machDegrees
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith

set_option maxHeartbeats 1500000 in
theorem exercise221 :
    (91-0.5 < machDegrees 1.4 ∧ machDegrees 1.4 < 91+0.5) ∧
    (42-0.5 < machDegrees 2.8 ∧ machDegrees 2.8 < 42+0.5) ∧
    (27-0.5 < machDegrees 4.3 ∧ machDegrees 4.3 < 27+0.5) := by
  have p := Real.pi_gt_d6
  have q := Real.pi_lt_d6
  refine ⟨roundMach _ _ 0.08801 0.0886 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    roundMach _ _ 0.0403 0.04097 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    roundMach _ _ 0.02579 0.02647 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    norm_num [upperSin, lowerSin, lo, hi] <;> linarith

def machNumber (θ : ℝ) := 1/Real.sin (θ/2)
theorem machInverse (θ : ℝ) (h : 0 ≤ θ) (k : θ ≤ π) :
    2*Real.arcsin (1/machNumber θ) = θ := by
  unfold machNumber
  rw [one_div_one_div, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)]
  ring

theorem exercise222 :
    machNumber (π/6) = 1/Real.sin (π/12) ∧ machNumber (2*π/7) = 1/Real.sin (π/7) ∧
    machNumber (3*π/8) = 1/Real.sin (3*π/16) := by
  unfold machNumber
  rw [show π/6/2 = π/12 by ring, show 2*π/7/2 = π/7 by ring, show 3*π/8/2 = 3*π/16 by ring]
  exact ⟨rfl,rfl,rfl⟩

def city (x : ℝ) := 5+18*Real.sin (π/6*(x-4.6))
theorem exercise223 :
    city (4.6+6*Real.arcsin (8/9)/π) = 21 ∧
    city (4.6+6*(π-Real.arcsin (8/9))/π) = 21 := by
  have e (u : ℝ) : π/6*(4.6+6*u/π-4.6) = u := by field_simp; ring
  unfold city
  rw [e, e, Real.sin_pi_sub, Real.sin_arcsin (by norm_num : (-1:ℝ) ≤ 8/9) (by norm_num)]
  norm_num

def tide (t : ℝ) := 5*Real.sin (π/6*t-7*π/6)+8

/-- The first rising crossing after midnight occurs after hour seven. -/
theorem exercise224 :
    tide (7+6*Real.arcsin 0.75/π) = 11.75 := by
  unfold tide
  rw [show π/6*(7+6*Real.arcsin 0.75/π)-7*π/6 = Real.arcsin 0.75 by field_simp; ring,
    Real.sin_arcsin (by norm_num : (-1:ℝ) ≤ 0.75) (by norm_num)]
  norm_num

/-- Distance traveled from the initial position −6 before the first turn. -/
def travel (t : ℝ) := -6*Real.cos (π*t/2)+6

theorem exercise225 :
    travel (2*Real.arccos 0.25/π) = 4.5 ∧
    ∀ t : ℝ, 0 ≤ t → t < 2*Real.arccos 0.25/π → travel t < 4.5 := by
  have hp := Real.pi_pos
  have eq := Real.cos_arccos (by norm_num : (-1:ℝ) ≤ 0.25) (by norm_num)
  constructor
  · unfold travel
    rw [show π*(2*Real.arccos 0.25/π)/2 = Real.arccos 0.25 by field_simp, eq]
    norm_num
  · intro t ht h
    have hl := (lt_div_iff₀ hp).mp h
    have he := Real.strictAntiOn_cos (show π*t/2 ∈ Set.Icc 0 π from
      ⟨by positivity, by linarith [Real.arccos_le_pi 0.25]⟩) (show Real.arccos 0.25 ∈ Set.Icc 0 π from ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩) (by linarith)
    unfold travel
    linarith

/-- At four feet, the two slopes are exactly 11/8 and 5/8. -/
theorem exercise226 :
    Real.arctan (5.5/4)-Real.arctan (2.5/4) =
      Real.arctan (11/8)-Real.arctan (5/8) := by norm_num

theorem exercise227 :
    Real.arctan (Real.tan 2.1) = 2.1-π ∧ Real.arccos (Real.cos 2.1) = 2.1 := by
  have hp := Real.pi_gt_d6
  have hq := Real.pi_lt_d6
  constructor
  · rw [← Real.tan_sub_pi 2.1]
    exact Real.arctan_tan (by linarith) (by linarith)
  · exact Real.arccos_cos (by norm_num) (by linarith)

theorem exercise228 : (¬ ∃ x : ℝ, Real.sin x = -2) ∧ Real.tan (Real.arctan (-2)) = -2 := by
  refine ⟨?_, Real.tan_arctan _⟩
  rintro ⟨x,h⟩
  linarith [Real.neg_one_le_sin x]

/-! ### Project, pp. 84–85. The maximum of a linear combination -/

def signal (a b x : ℝ) := a*Real.sin x+b*Real.cos x

theorem signalPeriod (a b : ℝ) : Function.Periodic (signal a b) (2*π) := by
  intro t
  unfold signal
  rw [Real.sin_add_two_pi, Real.cos_add_two_pi]

theorem signalCircle (a b x : ℝ) :
    signal a b x ^ 2 + (a*Real.cos x-b*Real.sin x)^2 = a^2+b^2 := by
  unfold signal
  calc
    _ = (a^2+b^2)*(Real.sin x^2 + Real.cos x^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem signalBound (a b x : ℝ) : signal a b x ≤ Real.sqrt (a^2+b^2) := by
  have he := Real.sq_sqrt (show 0 ≤ a^2+b^2 by positivity)
  nlinarith [signalCircle a b x, sq_nonneg (a*Real.cos x-b*Real.sin x), Real.sqrt_nonneg (a^2+b^2)]

theorem signalPeak (a b : ℝ) (hb : 0 < b) :
    signal a b (Real.arctan (a/b)) = Real.sqrt (a^2+b^2) := by
  let t := Real.arctan (a/b)
  have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have ht : Real.tan t = a/b := Real.tan_arctan _
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc.ne' hb.ne'] at ht
  have h : a*Real.cos t-b*Real.sin t = 0 := by linarith
  have he := signalCircle a b t
  rw [h, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] at he
  have hs : 0 ≤ signal a b t := by
    have e : signal a b t*b = (a^2+b^2)*Real.cos t := by
      unfold signal
      linarith [congrArg (fun u : ℝ => a*u) ht]
    exact nonneg_of_mul_nonneg_left (show 0 ≤ signal a b t*b by rw [e]; positivity) hb
  change signal a b t = _
  rw [← he, Real.sqrt_sq hs]

theorem projectFirst :
    signal 1 1 (π/4) = Real.sqrt 2 ∧ ∀ x, signal 1 1 x ≤ signal 1 1 (π/4) := by
  have h := signalPeak 1 1 (by norm_num)
  rw [div_one, Real.arctan_one] at h
  exact ⟨by rw [h]; norm_num, fun x => (signalBound 1 1 x).trans h.ge⟩

theorem projectTable (a b : ℝ) (hb : 0 < b) :
    ∀ x, signal a b x ≤ signal a b (Real.arctan (a/b)) := by
  intro x
  rw [signalPeak a b hb]
  exact signalBound _ _ _

theorem projectSine : signal 1 0 (π/2) = 1 ∧ ∀ x, signal 1 0 x ≤ 1 := by
  simp [signal, Real.sin_le_one]

/- An interval certificate for the dates in problem 223. The extra
triple-angle step gives enough precision to locate the day. -/
set_option maxHeartbeats 1500000 in
theorem exercise223Interval :
    2.087 < 6*Real.arcsin (8/9)/π ∧ 6*Real.arcsin (8/9)/π < 2.095 := by
  have hp := Real.pi_gt_d6
  have hq := Real.pi_lt_d6
  have hs := Real.sin_arcsin (by norm_num : (-1:ℝ) ≤ 8/9) (by norm_num)
  have ha := tripleBounds (nineBounds 0.04049 (by norm_num))
  have hb := tripleBounds (nineBounds 0.04060 (by norm_num))
  have hl : Real.sin (3*(9*0.04049)) < 8/9 := by
    refine lt_of_le_of_lt ha.2 ?_
    norm_num [hi,lo,upperSin,lowerSin]
  have hr : 8/9 < Real.sin (3*(9*0.04060)) := by
    refine lt_of_lt_of_le ?_ hb.1
    norm_num [hi,lo,upperSin,lowerSin]
  have h := Real.arcsin_mem_Icc (8/9)
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]
    by_contra! h'
    have hle := Real.strictMonoOn_sin.monotoneOn h
      (show 3*(9*0.04049) ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith, by linarith⟩) (by linarith)
    linarith
  · rw [div_lt_iff₀ Real.pi_pos]
    by_contra! h'
    have hle := Real.strictMonoOn_sin.monotoneOn
      (show 3*(9*0.04060) ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith, by linarith⟩) h (by linarith)
    linarith

/-- The integer part of each fractional-month day offset counts completed
days since the first day of that month. June 21 and August 16 result. -/
theorem exercise223Dates :
    let a := 6*Real.arcsin (8/9)/π
    20 ≤ 30*(4.6+a-6) ∧ 30*(4.6+a-6) < 21 ∧
    15 ≤ 31*(10.6-a-8) ∧ 31*(10.6-a-8) < 16 := by
  obtain ⟨l,r⟩ := exercise223Interval
  dsimp only
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem exercise224First (t : ℝ) (ht : 0 ≤ t) (h : t < 7+6*Real.arcsin 0.75/π) :
    tide t < 11.75 := by
  have hp := Real.pi_pos
  unfold tide
  by_cases low : t ≤ 4
  · rw [show π/6*t-7*π/6 = -(π/6-π/6*t)-π by ring, Real.sin_sub_pi, Real.sin_neg, neg_neg]
    have hle := Real.strictMonoOn_sin.monotoneOn
      (show π/6-π/6*t ∈ Set.Icc (-(π/2)) (π/2) from ⟨by nlinarith, by nlinarith⟩)
      (show π/6 ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩)
      (by nlinarith)
    rw [Real.sin_pi_div_six] at hle
    linarith
  · have lt := (lt_div_iff₀ hp).mp (show t-7 < 6*Real.arcsin 0.75/π by linarith)
    have hlt : π/6*t-7*π/6 < Real.arcsin 0.75 := by linarith
    have hle := Real.strictMonoOn_sin
      (show π/6*t-7*π/6 ∈ Set.Icc (-(π/2)) (π/2) from
        ⟨by nlinarith, hlt.le.trans (Real.arcsin_le_pi_div_two _)⟩)
      (Real.arcsin_mem_Icc 0.75) hlt
    rw [Real.sin_arcsin (by norm_num : (-1:ℝ) ≤ 0.75) (by norm_num)] at hle
    linarith

end PhysicsDegree.Calculus.Inverse
end
