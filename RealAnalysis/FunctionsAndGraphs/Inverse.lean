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
    have e := h (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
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
  constructor
  · intro x hx
    change x ≤ 1 at hx
    refine ⟨sq_nonneg _, ?_⟩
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
  constructor
  · intro x hx
    change x ≠ -2 at hx
    refine ⟨one_div_ne_zero (by linarith : x+2 ≠ 0), ?_⟩
    rw [one_div_one_div, add_sub_cancel_right]
  · intro y hy
    change y ≠ 0 at hy
    refine ⟨show 1/y-2 ≠ -2 by have := one_div_ne_zero hy; intro e; apply this; linarith, ?_⟩
    rw [sub_add_cancel, one_div_one_div]

end PhysicsDegree.Calculus.Inverse
end
