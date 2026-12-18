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
namespace PhysicsDegree.Limits.Precision

def WithinError (f : ℝ → ℝ) (a L ε δ : ℝ) :=
  ∀ x : ℝ, 0 < |x-a| → |x-a| < δ → |f x-L| < ε

def Precise (f : ℝ → ℝ) (a L : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ WithinError f a L ε δ

def FromRight (f : ℝ → ℝ) (a L : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x-a → x-a < δ → |f x-L| < ε

def FromLeft (f : ℝ → ℝ) (a L : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < a-x → a-x < δ → |f x-L| < ε

theorem precise_iff (f : ℝ → ℝ) (a L : ℝ) :
    Precise f a L ↔ Tendsto f (𝓝[≠] a) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  simp only [Precise, WithinError, Real.dist_eq, abs_pos, sub_ne_zero, Set.mem_compl_iff,
    Set.mem_singleton_iff]

theorem example39 : Precise (fun x => 2*x + (1)) (1) (3) := by
  intro ε he
  refine ⟨ε/2, by positivity, ?_⟩
  intro x _ hx
  rcases abs_lt.mp hx with ⟨hl,hu⟩
  apply abs_lt.mpr
  constructor <;> linarith

theorem example40 : Precise (fun x => 4*x + (1)) (-1) (-3) := by
  intro ε he
  refine ⟨ε/4, by positivity, ?_⟩
  intro x _ hx
  rcases abs_lt.mp hx with ⟨hl,hu⟩
  apply abs_lt.mpr
  constructor <;> linarith

theorem checkpoint27 : Precise (fun x => 3*x + (-2)) (2) (4) := by
  intro ε he
  refine ⟨ε/3, by positivity, ?_⟩
  intro x _ hx
  rcases abs_lt.mp hx with ⟨hl,hu⟩
  apply abs_lt.mpr
  constructor <;> linarith

theorem exercise188 : Precise (fun x => 5*x + (8)) (2) (18) := by
  intro ε he
  refine ⟨ε/5, by positivity, ?_⟩
  intro x _ hx
  rcases abs_lt.mp hx with ⟨hl,hu⟩
  apply abs_lt.mpr
  constructor <;> linarith

theorem quadraticBound {a b c K ε x : ℝ} (hk : |2*a+b|+1 ≤ K) (he : 0 < ε)
    (hx : |x-a| < min 1 (ε/K)) :
    |(x^2+b*x+c)-(a^2+b*a+c)| < ε := by
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  have hp : 0 < K := by linarith [abs_nonneg (2*a+b)]
  have hs : |x+a+b| ≤ K := by
    rw [show x+a+b = (x-a)+(2*a+b) by ring]
    linarith [abs_add_le (x-a) (2*a+b)]
  rw [show (x^2+b*x+c)-(a^2+b*a+c) = (x-a)*(x+a+b) by ring, abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) ((lt_div_iff₀ hp).mp h₂)

theorem example41 : Precise (fun x => x^2) (2) 4 := by
  intro ε he
  refine ⟨min 1 (ε/5), by positivity, ?_⟩
  intro x _ hx
  have h := quadraticBound (b := 0) (c := 0) (by norm_num) he hx
  convert h using 2 <;> ring

theorem example42 : Precise (fun x => x^2-2*x+3) (-1) 6 := by
  intro ε he
  refine ⟨min 1 (ε/5), by positivity, ?_⟩
  intro x _ hx
  have h := quadraticBound (b := -2) (c := 3) (by norm_num) he hx
  convert h using 2 <;> ring

theorem checkpoint29 : Precise (fun x => x^2) (1) 1 := by
  intro ε he
  refine ⟨min 1 (ε/3), by positivity, ?_⟩
  intro x _ hx
  have h := quadraticBound (b := 0) (c := 0) (by norm_num) he hx
  convert h using 2 <;> ring

theorem exercise192 : Precise (fun x => x^2+2*x) (2) 8 := by
  intro ε he
  refine ⟨min 1 (ε/7), by positivity, ?_⟩
  intro x _ hx
  have h := quadraticBound (b := 2) (c := 0) (by norm_num) he hx
  convert h using 2 <;> ring

theorem checkpoint28 : Precise Real.sqrt 9 3 := by
  intro ε he
  refine ⟨min 1 (3*ε), by positivity, ?_⟩
  intro x _ hx
  obtain ⟨u,v⟩ := lt_min_iff.mp hx
  have sx := Real.sq_sqrt (show 0 ≤ x by linarith [(abs_lt.mp u).1])
  have t : |√x-3| * 3 ≤ |x-9| := by
    calc
      _ ≤ |√x-3| * |√x+3| := mul_le_mul_of_nonneg_left (by
        linarith [Real.sqrt_nonneg x, le_abs_self (√x+3)]) (abs_nonneg _)
      _ = _ := by rw [← abs_mul, show (√x-3)*(√x+3) = x-9 by nlinarith]
  linarith

theorem addition {f g : ℝ → ℝ} {a L M : ℝ} (hf : Precise f a L) (hg : Precise g a M) :
    Precise (fun x => f x + g x) a (L + M) := by
  intro ε he
  obtain ⟨d,hd,F⟩ := hf (ε/2) (by positivity)
  obtain ⟨e,he',G⟩ := hg (ε/2) (by positivity)
  refine ⟨min d e, lt_min hd he', ?_⟩
  intro x h hx
  obtain ⟨u,v⟩ := lt_min_iff.mp hx
  rw [show f x+g x-(L+M) = (f x-L)+(g x-M) by ring]
  linarith [abs_add_le (f x-L) (g x-M), F x h u, G x h v]

theorem jump {f : ℝ → ℝ} {a L R : ℝ} (hne : L ≠ R)
    (hl : ∀ x, a-1 < x → x < a → f x = L) (hr : ∀ x, a < x → x < a+1 → f x = R) :
    ¬ ∃ y, Precise f a y := by
  rintro ⟨y,h⟩
  obtain ⟨d,hd,H⟩ := h (|L-R|/2) (by have := abs_pos.mpr (sub_ne_zero.mpr hne); positivity)
  let t := min d 1 / 2
  have ht : 0 < t := by unfold t; positivity
  have td : t < d := by unfold t; linarith [min_le_left d (1:ℝ)]
  have t1 : t < 1 := by unfold t; linarith [min_le_right d (1:ℝ)]
  have g : ∀ x, |x-a| = t → |f x-y| < |L-R|/2 := by
    intro x hx
    exact H x (hx.symm ▸ ht) (by rw [hx]; exact td)
  have l := g (a-t) (by rw [show a-t-a = -t by ring, abs_neg, abs_of_pos ht])
  have r := g (a+t) (by rw [show a+t-a = t by ring, abs_of_pos ht])
  rw [hl _ (by linarith) (by linarith)] at l
  rw [hr _ (by linarith) (by linarith)] at r
  linarith [abs_sub_le L y R, abs_sub_comm y R]

theorem signJump (a : ℝ) : ¬ ∃ y, Precise (fun x => |x-a|/(x-a)) a y := by
  apply jump (L := -1) (R := 1) (by norm_num)
  · intro x _ h
    rw [abs_of_neg (sub_neg.mpr h), neg_div, div_self (by linarith : x-a ≠ 0)]
  · intro x h _
    rw [abs_of_pos (sub_pos.mpr h), div_self (by linarith : x-a ≠ 0)]

theorem example43 : ¬ ∃ y, Precise (fun x => |x|/x) 0 y := by simpa using signJump 0

theorem example44 : FromRight (fun x => √(x-4)) 4 0 := by
  intro ε he
  refine ⟨ε^2, by positivity, ?_⟩
  intro x h hx
  rw [sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [Real.sq_sqrt h.le]

theorem checkpoint30 : FromLeft (fun x => √(1-x)) 1 0 := by
  intro ε he
  refine ⟨ε^2, by positivity, ?_⟩
  intro x h hx
  rw [sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [Real.sq_sqrt h.le]

theorem exercise176 (f : ℝ → ℝ) (a N : ℝ) :
    Tendsto f (𝓝[≠] a) (𝓝 N) ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, 0 < |x-a| → |x-a| < δ → |f x-N| < ε :=
  (precise_iff f a N).symm

theorem exercise177 (g : ℝ → ℝ) (b M : ℝ) :
    Tendsto g (𝓝[≠] b) (𝓝 M) ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, 0 < |x-b| → |x-b| < δ → |g x-M| < ε :=
  (precise_iff g b M).symm

theorem exercise178 (h : ℝ → ℝ) (c L : ℝ) :
    Tendsto h (𝓝[≠] c) (𝓝 L) ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, 0 < |x-c| → |x-c| < δ → |h x-L| < ε :=
  (precise_iff h c L).symm

theorem exercise179 (φ : ℝ → ℝ) (a A : ℝ) :
    Tendsto φ (𝓝[≠] a) (𝓝 A) ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, 0 < |x-a| → |x-a| < δ → |φ x-A| < ε :=
  (precise_iff φ a A).symm

theorem exercise180 : WithinError (fun x => x^2/2) 2 2 1 0.4 := by
  intro x _ hx
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  apply abs_lt.mpr
  constructor <;> nlinarith

theorem exercise181 : WithinError (fun x => x^2/2) 2 2 0.5 0.2 := by
  intro x _ hx
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  apply abs_lt.mpr
  constructor <;> nlinarith

theorem exercise182 : WithinError (fun x => 2-x) 3 (-1) 1 1 := by
  intro x _ hx
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  apply abs_lt.mpr
  constructor <;> linarith

theorem exercise183 : WithinError (fun x => 2-x) 3 (-1) 2 2 := by
  intro x _ hx
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  apply abs_lt.mpr
  constructor <;> linarith

theorem exercise184 : WithinError (fun x => 3*x-7) 3 2 1.5 0.5 := by
  intro x _ hx
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  apply abs_lt.mpr
  constructor <;> linarith

theorem exercise185 : WithinError (fun x => 3*x-7) 3 2 3 1 := by
  intro x _ hx
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  apply abs_lt.mpr
  constructor <;> linarith

theorem exercise186 (x : ℝ) (hx : |x-π/12| < 0.05) : |Real.sin (2*x)-1/2| < 0.1 := by
  have h := Real.abs_sin_sub_sin_le (2*x) (π/6)
  rw [Real.sin_pi_div_six, show 2*x-π/6 = 2*(x-π/12) by ring, abs_mul, abs_of_pos
    (by norm_num : (0:ℝ)<2)] at h
  linarith

theorem exercise187 (x : ℝ) (hx : |x-8| < 0.39) : |√(x-4)-2| < 0.1 := by
  obtain ⟨l,u⟩ := abs_lt.mp hx
  have h := Real.sq_sqrt (show 0 ≤ x-4 by linarith)
  apply abs_lt.mpr
  constructor <;> nlinarith [Real.sqrt_nonneg (x-4)]

theorem exercise189 : Precise (fun x => (x^2-9)/(x-3)) 3 6 := by
  intro ε he
  refine ⟨ε, he, ?_⟩
  intro x h hx
  have hn := abs_pos.mp h
  dsimp only
  rw [show (x^2-9)/(x-3) = x+3 by field_simp; ring, show x+3-6 = x-3 by ring]
  exact hx

theorem exercise190 : Precise (fun x => (2*x^2-3*x-2)/(x-2)) 2 5 := by
  intro ε he
  refine ⟨ε/2, by positivity, ?_⟩
  intro x h hx
  have hn := abs_pos.mp h
  dsimp only
  rw [show (2*x^2-3*x-2)/(x-2) = 2*x+1 by field_simp; ring,
    show 2*x+1-5 = 2*(x-2) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem exercise191 : Precise (fun x => x^4) 0 0 := by
  intro ε he
  refine ⟨min 1 ε, by positivity, ?_⟩
  intro x _ hx
  rw [sub_zero] at hx
  obtain ⟨l,u⟩ := lt_min_iff.mp hx
  rw [sub_zero,abs_pow]
  calc
    _ ≤ |x|^1 := pow_le_pow_of_le_one (abs_nonneg _) l.le (by norm_num)
    _ < ε := by simpa using u

theorem exercise193 : FromLeft (fun x => √(5-x)) 5 0 := by
  intro ε he
  refine ⟨ε^2, by positivity, ?_⟩
  intro x h hx
  rw [sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [Real.sq_sqrt h.le]

theorem exercise194 : FromRight (fun x => if x < 0 then 8*x-3 else 4*x-2) 0 (-2) := by
  intro ε he
  refine ⟨ε/4, by positivity, ?_⟩
  intro x h hx
  dsimp only
  rw [if_neg (by linarith : ¬ x < 0)]
  apply abs_lt.mpr
  constructor <;> linarith

theorem exercise195 : FromLeft (fun x => if x < 1 then 5*x-2 else 7*x-1) 1 3 := by
  intro ε he
  refine ⟨ε/5, by positivity, ?_⟩
  intro x h hx
  dsimp only
  rw [if_pos (by linarith : x < 1)]
  apply abs_lt.mpr
  constructor <;> linarith

def AboveAll (f : ℝ → ℝ) (a : ℝ) :=
  ∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ x, 0 < |x-a| → |x-a| < δ → M < f x

def BelowAll (f : ℝ → ℝ) (a : ℝ) :=
  ∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ x, 0 < |x-a| → |x-a| < δ → f x < M

theorem positivePole (a k : ℝ) (hk : 0 < k) : AboveAll (fun x => k/(x-a)^2) a := by
  intro M
  refine ⟨min 1 (k/(|M|+1)), by positivity, ?_⟩
  intro x h hx
  obtain ⟨l,u⟩ := lt_min_iff.mp hx
  have hp := sq_pos_of_ne_zero (abs_pos.mp h)
  apply (lt_div_iff₀ hp).mpr
  calc
    M*(x-a)^2 ≤ (|M|+1)*(x-a)^2 := by gcongr; linarith [le_abs_self M]
    _ ≤ (|M|+1)*|x-a| := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [sq_abs (x-a)]
    _ < k := by rw [mul_comm]; exact (lt_div_iff₀ (by positivity : 0 < |M|+1)).mp u

theorem exercise196 : AboveAll (fun x => 1/x^2) 0 := by
  simpa using positivePole 0 1 (by norm_num)

theorem exercise197 : AboveAll (fun x => 3/(x+1)^2) (-1) := by
  simpa using positivePole (-1) 3 (by norm_num)

theorem exercise198 : BelowAll (fun x => -(1/(x-2)^2)) 2 := by
  intro M
  obtain ⟨d,h,H⟩ := positivePole 2 1 (by norm_num) (-M)
  exact ⟨d,h,fun x u v => by linarith [H x u v]⟩

theorem exercise199 : WithinError (fun x => x^2) 12 144 8 (8/25) := by
  intro x _ h
  obtain ⟨l,u⟩ := abs_lt.mp h
  apply abs_lt.mpr
  constructor <;> nlinarith

theorem exercise199Tolerance (x : ℝ) (h : 0 ≤ x) :
    |x^2-144| ≤ 8 ↔ √136 ≤ x ∧ x ≤ √152 := by
  rw [abs_le]
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 136)
  have t := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 152)
  constructor <;> rintro ⟨l,u⟩ <;> constructor <;>
    nlinarith [Real.sqrt_nonneg 136, Real.sqrt_nonneg 152]

theorem exercise200 : ¬ ∃ y, Precise (fun x => |x-1|/(x-1)) 1 y := signJump 1

theorem exercise201 : ¬ ∃ y, Precise (fun x => (⌈x⌉ : ℝ)) 0 y := by
  apply jump (L := 0) (R := 1) (by norm_num)
  · intro x l u
    have e : ⌈x⌉ = (0:ℤ) := Int.ceil_eq_iff.mpr (by push_cast; constructor <;> linarith)
    simp [e]
  · intro x l u
    have e : ⌈x⌉ = (1:ℤ) := Int.ceil_eq_iff.mpr (by push_cast; constructor <;> linarith)
    simp [e]

open Classical in
def rationalPart (g : ℝ → ℝ) (x : ℝ) := if Irrational x then (0:ℝ) else g x

theorem densityObstruction (g : ℝ → ℝ) (a : ℝ) (hg : Precise g a (g a)) (ha : g a ≠ 0) :
    ¬ ∃ y, Precise (rationalPart g) a y := by
  rintro ⟨y,h⟩
  have hp : 0 < |g a| / 3 := by have := abs_pos.mpr ha; positivity
  obtain ⟨d,hd,H⟩ := h _ hp
  obtain ⟨e,he,G⟩ := hg _ hp
  obtain ⟨z,hz,l,u⟩ := exists_irrational_btwn (show a < a+d by linarith)
  have b := H z (abs_pos.mpr (by linarith)) (by rw [abs_of_pos (sub_pos.mpr l)]; linarith)
  rw [rationalPart, if_pos hz] at b
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show a < a + min d e from lt_add_of_pos_right _ (lt_min hd he))
  have hq0 : ¬ Irrational (q:ℝ) := fun h' => h' ⟨q,rfl⟩
  have k : |(q:ℝ)-a| < min d e := by rw [abs_of_pos (sub_pos.mpr hq)]; linarith
  have p := abs_pos.mpr (sub_ne_zero.mpr hq.ne')
  have c := H q p (lt_min_iff.mp k).1
  rw [rationalPart, if_neg hq0] at c
  have v := G q p (lt_min_iff.mp k).2
  rcases abs_lt.mp b with ⟨b₁,b₂⟩
  rcases abs_lt.mp c with ⟨c₁,c₂⟩
  rcases abs_lt.mp v with ⟨v₁,v₂⟩
  rcases le_total 0 (g a) with h'|h'
  · rw [abs_of_nonneg h'] at *
    linarith
  · rw [abs_of_nonpos h'] at *
    linarith

theorem exercise202 : ¬ ∃ y, Precise (rationalPart (fun _ => 1)) 0 y :=
  densityObstruction _ _ ((precise_iff _ _ _).mpr tendsto_const_nhds) (by norm_num)

theorem exercise203 : Precise (rationalPart id) 0 0 := by
  intro ε he
  refine ⟨ε, he, ?_⟩
  intro x _ h
  unfold rationalPart
  split
  · simpa using he
  · exact h

theorem exercise204 (a : ℝ) (h : a ≠ 0) : ¬ ∃ y, Precise (rationalPart id) a y :=
  densityObstruction _ _ ((precise_iff _ _ _).mpr (tendsto_id.mono_left nhdsWithin_le_nhds)) h

variable {f g : ℝ → ℝ} {a L M : ℝ}

theorem exercise205 (hf : Precise f a L) (hg : Precise g a M) :
    Precise (fun x => f x - g x) a (L-M) := by
  intro ε he
  obtain ⟨d,hd,F⟩ := hf (ε/2) (by positivity)
  obtain ⟨e,he',G⟩ := hg (ε/2) (by positivity)
  refine ⟨min d e, lt_min hd he', ?_⟩
  intro x h hx
  obtain ⟨u,v⟩ := lt_min_iff.mp hx
  obtain ⟨r,s⟩ := abs_lt.mp (F x h u)
  obtain ⟨t,w⟩ := abs_lt.mp (G x h v)
  apply abs_lt.mpr
  constructor <;> linarith

theorem exercise206 (c : ℝ) (hf : Precise f a L) : Precise (fun x => c*f x) a (c*L) := by
  intro ε he
  obtain ⟨d,hd,F⟩ := hf (ε/(|c|+1)) (by positivity)
  refine ⟨d,hd,?_⟩
  intro x h hx
  rw [← mul_sub, abs_mul]
  have b := (lt_div_iff₀ (by positivity : 0 < |c|+1)).mp (F x h hx)
  nlinarith [abs_nonneg (f x-L)]

theorem exercise207 (hf : Precise f a L) (hg : Precise g a M) :
    Precise (fun x => f x*g x) a (L*M) := by
  intro ε he
  obtain ⟨d,hd,F⟩ := hf (min 1 (ε/2/(|M|+1))) (by positivity)
  obtain ⟨e,he',G⟩ := hg (ε/2/(|L|+1)) (by positivity)
  refine ⟨min d e, lt_min hd he', ?_⟩
  intro x h hx
  obtain ⟨u,v⟩ := lt_min_iff.mp hx
  obtain ⟨l,r⟩ := lt_min_iff.mp (F x h u)
  have b := (lt_div_iff₀ (by positivity : 0 < |M|+1)).mp r
  have c := (lt_div_iff₀ (by positivity : 0 < |L|+1)).mp (G x h v)
  have k : |f x| ≤ |L|+1 := by
    have t := abs_sub_le (f x) L 0
    simp only [sub_zero] at t
    linarith
  rw [show f x*g x-L*M = f x*(g x-M)+M*(f x-L) by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul, abs_mul]
  nlinarith [mul_le_mul_of_nonneg_right k (abs_nonneg (g x-M)), abs_nonneg (f x-L)]


theorem right_iff (u : ℝ → ℝ) (b y : ℝ) :
    FromRight u b y ↔ Tendsto u (𝓝[>] b) (𝓝 y) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h ε he
    obtain ⟨d,hd,H⟩ := h ε he
    refine ⟨d,hd,?_⟩
    intro x hx ht
    have p : 0 < x-b := sub_pos.mpr hx
    rw [Real.dist_eq, abs_of_pos p] at ht
    rw [Real.dist_eq]
    exact H x p ht
  · intro h ε he
    obtain ⟨d,hd,H⟩ := h ε he
    refine ⟨d,hd,?_⟩
    intro x hx ht
    rw [← Real.dist_eq]
    exact H (show x ∈ Set.Ioi b from sub_pos.mp hx) (by rwa [Real.dist_eq, abs_of_pos hx])

theorem left_iff (u : ℝ → ℝ) (b y : ℝ) :
    FromLeft u b y ↔ Tendsto u (𝓝[<] b) (𝓝 y) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h ε he
    obtain ⟨d,hd,H⟩ := h ε he
    refine ⟨d,hd,?_⟩
    intro x hx ht
    have p : 0 < b-x := sub_pos.mpr hx
    rw [dist_comm, Real.dist_eq, abs_of_pos p] at ht
    rw [Real.dist_eq]
    exact H x p ht
  · intro h ε he
    obtain ⟨d,hd,H⟩ := h ε he
    refine ⟨d,hd,?_⟩
    intro x hx ht
    rw [← Real.dist_eq]
    exact H (show x ∈ Set.Iio b from sub_pos.mp hx)
      (by rwa [dist_comm, Real.dist_eq, abs_of_pos hx])

theorem aboveAll_iff (u : ℝ → ℝ) (b : ℝ) :
    AboveAll u b ↔ Tendsto u (𝓝[≠] b) atTop := by
  constructor
  · intro h
    apply tendsto_atTop.mpr
    intro B
    obtain ⟨d,hd,H⟩ := h B
    apply Metric.mem_nhdsWithin_iff.mpr
    refine ⟨d,hd,?_⟩
    rintro x ⟨hx,hne⟩
    have hd' := Metric.mem_ball.mp hx
    rw [Real.dist_eq] at hd'
    exact (H x (abs_pos.mpr (sub_ne_zero.mpr hne)) hd').le
  · intro h B
    have ev : {x | B < u x} ∈ 𝓝[≠] b := h.eventually (eventually_gt_atTop B)
    obtain ⟨d,hd,H⟩ := Metric.mem_nhdsWithin_iff.mp ev
    refine ⟨d,hd,?_⟩
    intro x hx ht
    exact H (show x ∈ Metric.ball b d ∩ {b}ᶜ from
      ⟨Metric.mem_ball.mpr (by rwa [Real.dist_eq]), sub_ne_zero.mp (abs_pos.mp hx)⟩)

theorem belowAll_iff (u : ℝ → ℝ) (b : ℝ) :
    BelowAll u b ↔ Tendsto u (𝓝[≠] b) atBot := by
  constructor
  · intro h
    apply tendsto_atBot.mpr
    intro B
    obtain ⟨d,hd,H⟩ := h B
    apply Metric.mem_nhdsWithin_iff.mpr
    refine ⟨d,hd,?_⟩
    rintro x ⟨hx,hne⟩
    have hd' := Metric.mem_ball.mp hx
    rw [Real.dist_eq] at hd'
    exact (H x (abs_pos.mpr (sub_ne_zero.mpr hne)) hd').le
  · intro h B
    have ev : {x | u x < B} ∈ 𝓝[≠] b := h.eventually (eventually_lt_atBot B)
    obtain ⟨d,hd,H⟩ := Metric.mem_nhdsWithin_iff.mp ev
    refine ⟨d,hd,?_⟩
    intro x hx ht
    exact H (show x ∈ Metric.ball b d ∩ {b}ᶜ from
      ⟨Metric.mem_ball.mpr (by rwa [Real.dist_eq]), sub_ne_zero.mp (abs_pos.mp hx)⟩)

end PhysicsDegree.Limits.Precision
end
