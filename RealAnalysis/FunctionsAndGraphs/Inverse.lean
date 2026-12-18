import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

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
  rw [← Real.tan_pi_div_six]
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
  norm_num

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

end PhysicsDegree.Calculus.Inverse
end
