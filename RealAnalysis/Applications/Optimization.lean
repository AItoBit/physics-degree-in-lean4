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
namespace PhysicsDegree.Applications.Optimization

/-! ### 4.7 Applied optimization

Global bounds are certified on the entire feasible region. Critical points
alone need not settle an optimization problem. Lengths and rates use the
units of the individual problems. -/

open Real

theorem threeSides {x y b : ℝ} (h : 2*x+y=b) :
    b^2/8-x*y = 2*(x-b/4)^2 := by
  subst b
  ring

theorem example32 (x y : ℝ) (h : 2*x+y=100) :
    x*y ≤ 25*50 ∧ (x*y = 1250 ↔ x=25 ∧ y=50) := by
  have e := threeSides h
  constructor
  · nlinarith [sq_nonneg (x-25)]
  constructor
  · intro ha
    have z : (x-25)^2 = 0 := by linarith
    have : x-25 = 0 := sq_eq_zero_iff.mp z
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩; norm_num

theorem checkpoint31 (x y : ℝ) (h : 2*x+y=200) :
    x*y ≤ 50*100 := by nlinarith [threeSides h, sq_nonneg (x-50)]

def foldedVolume (a b x : ℝ) := x*(a-2*x)*(b-2*x)

/-- Factoring the gap at a stationary cut also compares both endpoints. -/
theorem bestCut {a b t x : ℝ} (hs : a*b-4*(a+b)*t+12*t^2=0)
    (h : 4*x+8*t ≤ 2*(a+b)) :
    foldedVolume a b x ≤ foldedVolume a b t := by
  apply sub_nonneg.mp
  have e : foldedVolume a b t-foldedVolume a b x =
      (x-t)^2*(2*(a+b)-8*t-4*x)+(t-x)*(a*b-4*(a+b)*t+12*t^2) := by
    unfold foldedVolume
    ring
  rw [e,hs,mul_zero,add_zero]
  exact mul_nonneg (sq_nonneg _) (by linarith)

theorem example33 (x : ℝ) (hx : x ≤ 12) :
    10-2*√7 ∈ Set.Icc (0:ℝ) 12 ∧
    foldedVolume 24 36 x ≤ foldedVolume 24 36 (10-2*√7) := by
  have s : (√7)^2 = 7 := sq_sqrt (by norm_num)
  have p := sqrt_nonneg (7:ℝ)
  have q : 2 < √7 := by nlinarith
  refine ⟨⟨by nlinarith, by linarith⟩,bestCut ?_ ?_⟩
  · nlinarith
  · linarith

theorem checkpoint32 (x : ℝ) :
    foldedVolume 20 30 x = 4*x^3-100*x^2+600*x ∧
    (0 ≤ x ∧ 0 ≤ 20-2*x ∧ 0 ≤ 30-2*x ↔ x ∈ Set.Icc (0:ℝ) 10) := by
  constructor
  · unfold foldedVolume; ring
  constructor
  · rintro ⟨a,b,c⟩; exact ⟨a,by linarith⟩
  · rintro ⟨a,b⟩; exact ⟨a,by linarith,by linarith⟩

/-- A supporting line to the distance function, proved by squaring. -/
theorem swimBound {a b c d u : ℝ} (hc : 0 ≤ c) (h : c^2=a^2+b^2) :
    a*u+b*d ≤ c*√(u^2+d^2) := by
  have hs : (√(u^2+d^2))^2 = u^2+d^2 := sq_sqrt (by positivity)
  have e : (c*√(u^2+d^2))^2 = (a*u+b*d)^2+(a*d-b*u)^2 := by
    rw [mul_pow,hs,h]; ring
  nlinarith [sq_nonneg (a*d-b*u),mul_nonneg hc (sqrt_nonneg (u^2+d^2))]

/-- The gap vanishes at x = 6 - 6/√55 miles. -/
theorem example34 (x : ℝ) :
    (18+2*√55)/24 ≤ x/8+√((6-x)^2+4)/3 := by
  have h := swimBound (a:=3) (b:=√55) (c:=8) (u:=6-x) (d:=2)
    (by norm_num) (by rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 55)]; norm_num)
  norm_num at h
  linarith

theorem checkpoint33 (x y : ℝ) (hy : 0 ≤ y) (h : y^2 = (15-x)^2+1) :
    x/6+y/2.5 = x/6+2*√((15-x)^2+1)/5 := by
  rw [← h,sqrt_sq hy]; ring

theorem example35 (p : ℝ) : p*(1000-5*p) ≤ 100*500 := by
  nlinarith [sq_nonneg (p-100)]

theorem checkpoint34 (p : ℝ) : p*(750-5*p) ≤ 75*375 := by
  nlinarith [sq_nonneg (p-75)]

theorem example36 (x y : ℝ) (h : x^2/4+y^2=1) :
    4*x*y ≤ 4 ∧ (√2)^2/4+(√2/2)^2 = 1 ∧ 4*√2*(√2/2)=4 := by
  have s : (√2)^2 = 2 := sq_sqrt (by norm_num)
  exact ⟨by nlinarith [sq_nonneg (x-2*y)],by nlinarith,by nlinarith⟩

theorem checkpoint35 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^2+y^2=1) :
    x ∈ Set.Icc (0:ℝ) 1 ∧ 4*x*y = 4*x*√(1-x^2) := by
  refine ⟨⟨hx,by nlinarith [sq_nonneg y]⟩,?_⟩
  rw [show 1-x^2=y^2 by linarith,sqrt_sq hy]

/-- A square-base box with volume t³/2 has optimal height t/2. -/
theorem boxBound {x y t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (h : 2*x^2*y = t^3) : 3*t^2 ≤ x^2+4*x*y := by
  apply le_of_mul_le_mul_left _ hx
  nlinarith only [h,mul_nonneg (sq_nonneg (x-t)) (show 0 ≤ x+2*t by linarith)]

theorem example37 (x y t : ℝ) (hx : 0 < x) (ht : 0 < t) (h : x^2*y=216)
    (rt : t^3=432) : t^2*(t/2)=216 ∧ 3*t^2 ≤ x^2+4*x*y :=
  ⟨by nlinarith,boxBound hx ht (by linarith)⟩

theorem checkpoint36 (x y : ℝ) (hx : 0 < x) (h : x^2*y=216) :
    20*x^2+30*(4*x*y) = 20*x^2+25920/x := by
  field_simp
  nlinarith

/-- A zero derivative can occur at a minimum. -/
theorem exercise311 :
    HasDerivAt (fun x : ℝ => x^2) 0 0 ∧ (0:ℝ)^2 < 1^2 := by
  exact ⟨((hasDerivAt_id' (0:ℝ)).pow 2).congr_deriv (by norm_num),by norm_num⟩

theorem exercise312 (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    id x < id 1 ∧ HasDerivAt (fun t : ℝ => t) 1 x :=
  ⟨hx.2,hasDerivAt_id' x⟩

theorem exercise313 : Continuous (fun x : ℝ => x^2) ∧
    ∀ x : ℝ, ∃ y : ℝ, x^2 < y^2 := by
  refine ⟨by fun_prop,fun x => ⟨|x|+1,?_⟩⟩
  nlinarith [sq_abs x,abs_nonneg x]

theorem exercise314 (f : ℝ → ℝ) (s : Set ℝ) (hc : IsCompact s) (hs : s.Nonempty)
    (h : ContinuousOn f s) :
    (∃ x ∈ s, IsMinOn f s x) ∧ (∃ x ∈ s, IsMaxOn f s x) :=
  ⟨hc.exists_isMinOn hs h,hc.exists_isMaxOn hs h⟩

theorem exercise315 (l w h : ℝ) (hl : 0 ≤ l) (hw : 0 ≤ w) (hh : 0 ≤ h)
    (fit : l+w+h ≤ 62) :
    l*w*h ≤ h*(31-h/2)^2 ∧ h*(31-h/2)^2 ≤ (62/3)^3 := by
  constructor
  · rw [mul_comm (l*w)]
    apply mul_le_mul_of_nonneg_left _ hh
    nlinarith [sq_nonneg (l-w),mul_nonneg (show 0 ≤ 62-h-(l+w) by linarith)
      (show 0 ≤ 62-h+(l+w) by linarith)]
  · nlinarith only [mul_nonneg (sq_nonneg (h-62/3)) (show 0 ≤ 248/3-h by linarith)]

theorem exercise316 (x : ℝ) (hx : x ≤ 1) :
    1-√3/3 ∈ Set.Icc (0:ℝ) 1 ∧
    foldedVolume 2 4 x ≤ foldedVolume 2 4 (1-√3/3) := by
  have s : (√3)^2 = 3 := sq_sqrt (by norm_num)
  have p := sqrt_nonneg (3:ℝ)
  refine ⟨⟨by nlinarith,by linarith⟩,bestCut ?_ ?_⟩
  · nlinarith
  · linarith

theorem exercise317 (n : ℕ) (hn : 0 < n) :
    2 ≤ (n:ℝ)+1/n := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  nlinarith [sq_nonneg ((n:ℝ)-1)]

theorem exercise318 (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (h : x+y=10) :
    5^2+5^2 ≤ x^2+y^2 ∧ x^2+y^2 ≤ 1^2+9^2 := by
  have a : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x from hx)
  have b : (1:ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y from hy)
  have c : (x:ℝ)+y=10 := by exact_mod_cast h
  have d : ((x:ℝ)+y)^2=100 := by rw [c]; norm_num
  have e : (50:ℝ) ≤ (x:ℝ)^2+(y:ℝ)^2 ∧ (x:ℝ)^2+(y:ℝ)^2 ≤ 82 := by
    constructor <;> nlinarith [sq_nonneg ((x:ℝ)-y),
      mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  norm_num
  exact_mod_cast e

theorem exercise319 (x y : ℝ) (h : 2*x+2*y=400) : x*y ≤ 100*100 := by
  nlinarith [sq_nonneg (x-y),congrArg (fun z : ℝ => z^2) h]

theorem exercise320 (x y : ℝ) (h : 2*x+y=800) : x*y ≤ 200*400 := by
  nlinarith [threeSides h,sq_nonneg (x-200)]

theorem exercise321 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x*y=1600) :
    4*40 ≤ 2*x+2*y := by
  by_contra h'
  have hlt := lt_of_not_ge h'
  have a : 0 < 80-(x+y) := by linarith
  nlinarith [sq_nonneg (x-y),mul_pos a (show 0 < 80+(x+y) by linarith)]

/-- Reflect one pole through the ground. The anchor at 20 ft realizes equality. -/
theorem exercise322 (x : ℝ) :
    √(20^2+20^2)+√(10^2+10^2) ≤ √(x^2+20^2)+√((30-x)^2+10^2) := by
  have h (u b : ℝ) : u+b ≤ √2*√(u^2+b^2) := by
    simpa using swimBound (a:=1) (b:=1) (c:=√2) (u:=u) (d:=b)
      (sqrt_nonneg _) (by rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num)
  have e (b : ℝ) (hb : 0 ≤ b) : √2*√(b^2+b^2) = 2*b := by
    rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 2),show 2*(b^2+b^2)=(2*b)^2 by ring,
      sqrt_sq (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < √2 by positivity)
  rw [mul_add,mul_add,e 20 (by norm_num),e 10 (by norm_num)]
  linarith [h x 20,h (30-x) 10]

/-- Let a,b be the optimal sine and cosine. Then the critical length L
satisfies L a³ = 8, L b³ = 6, i.e. L = (8^(2/3)+6^(2/3))^(3/2). -/
theorem exercise323 (a b u v L : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) (hL : 0 < L)
    (ab : a^2+b^2=1) (uv : u^2+v^2=1) (p : L*a^3=8) (q : L*b^3=6) :
    8/a+6/b=L ∧ L ≤ 8/u+6/v := by
  have aux (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
      (3*s^2-t^2)/2 ≤ s^3/t := by
    rw [le_div_iff₀ ht]
    nlinarith only [mul_nonneg (sq_nonneg (s-t)) (show 0 ≤ 2*s+t by linarith)]
  rw [← p,← q]
  constructor
  · calc
      _ = L*(a^2+b^2) := by field_simp <;> ring
      _ = L := by rw [ab,mul_one]
  · rw [mul_div_assoc,mul_div_assoc,← mul_add]
    exact le_mul_of_one_le_right hL.le (by linarith [aux a u ha hu,aux b v hb hv])

theorem exercise324 (x : ℝ) : 1400 ≤ (x-70)^2+(x-80)^2+(x-120)^2 := by
  nlinarith [sq_nonneg (x-90)]

theorem exercise325 (x : ℝ) : 860 ≤ (x-70)^2+(x-80)^2+(x-120)^2/2 := by
  nlinarith [sq_nonneg (x-84)]

/-- Run 4 - 1/√3 miles, then swim. -/
theorem exercise326 (x : ℝ) : (4+√3)/6 ≤ x/6+√((4-x)^2+1)/3 := by
  have h := swimBound (a:=1) (b:=√3) (c:=2) (u:=4-x) (d:=1)
    (by norm_num) (by rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]; norm_num)
  norm_num at h
  linarith

theorem exercise327 (v θ : ℝ) :
    40*cos θ/v + 20*(2*θ)/(3*v) = 40/v*(cos θ + θ/3) := by
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Running around the semicircle is optimal (θ = π/2). -/
theorem exercise328 (v θ : ℝ) (hv : 0 < v) (hθ : 0 ≤ θ) (ht : θ ≤ π/2) :
    40/v*(cos (π/2)+π/2/3) ≤ 40/v*(cos θ + θ/3) := by
  rw [cos_pi_div_two]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := Real.mul_le_sin (show 0 ≤ π/2-θ by linarith) (by linarith)
  rw [sin_pi_div_two_sub] at h
  have e : 1/3 ≤ 2/π := by
    rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four]
  linarith [mul_le_mul_of_nonneg_right e (show 0 ≤ π/2-θ by linarith)]

theorem exercise329 (a b v : ℝ) (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) :
    a*√(b/a)+b/√(b/a) ≤ a*v+b/v := by
  have h : b = a*(√(b/a))^2 := by rw [sq_sqrt (by positivity)]; field_simp
  have e : b/√(b/a) = a*√(b/a) := by
    rw [div_eq_iff (by positivity : √(b/a) ≠ 0)]; nlinarith
  have aux : a*√(b/a)+a*√(b/a)-a*v ≤ b/v := by
    rw [le_div_iff₀ hv]
    nlinarith only [h,mul_nonneg ha.le (sq_nonneg (v-√(b/a)))]
  linarith

theorem exercise330 (v : ℝ) :
    15/v+3.5/((120-2*v)/5) = 15/v+(35/4)/(60-v) := by
  rw [show (120-2*v)/5=2/5*(60-v) by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- The optimal speed t is the root in (0,60) of 60(60-t)² = 35t². -/
theorem exercise331 (v t : ℝ) (hv : 0 < v) (hv' : v < 60) (ht : 0 < t)
    (ht' : t < 60) (h : 60*(60-t)^2=35*t^2) :
    15/t+(35/4)/(60-t) ≤ 15/v+(35/4)/(60-v) := by
  have a : 0 < 60-t := by linarith
  have b : 0 < 60-v := by linarith
  have e : 35/4 = 15*(60-t)^2/t^2 := by
    rw [eq_div_iff (by positivity : t^2 ≠ 0)]; linarith
  rw [e]
  calc
    _ = 900/t^2 := by field_simp <;> ring
    _ ≤ _ := by
      field_simp
      nlinarith [sq_nonneg (v-t)]

/-- Profit per pizza is maximized at t = √(b/d) in the continuous model. -/
theorem exercise332 (a b c d x : ℝ) (hb : 0 < b) (hd : 0 < d) (hx : 0 < x) :
    (a*x-(b+c*x+d*x^2))/x = a-c-(d*x+b/x) ∧
    a-c-(d*x+b/x) ≤ a-c-(d*√(b/d)+b/√(b/d)) := by
  constructor
  · field_simp <;> ring
  · exact sub_le_sub_left (exercise329 d b x hd hb hx) _

theorem exercise333 (x : ℝ) : 10*x-(2*x+x^2) ≤ 16 := by
  nlinarith [sq_nonneg (x-4)]

theorem exercise334 (x : ℝ) : 15*x-(60+3*x+x^2/2) ≤ 12 := by
  nlinarith [sq_nonneg (x-12)]

/-- The entire wire forms a circle at x = 0. -/
theorem exercise335 (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 1) :
    x^2+4*(1-x)^2/π ≤ 4/π := by
  have hp := pi_pos
  field_simp
  nlinarith [mul_nonneg hx (sub_nonneg.mpr h),mul_nonneg (sq_nonneg x)
    (sub_nonneg.mpr pi_lt_four.le)]

theorem exercise336 (x : ℝ) :
    x^2+4*(1-x)^2/π-4/(4+π) = (4+π)/π*(x-4/(4+π))^2 ∧
    4/(4+π) ≤ x^2+4*(1-x)^2/π := by
  have e : x^2+4*(1-x)^2/π-4/(4+π) = (4+π)/π*(x-4/(4+π))^2 := by
    field_simp <;> ring
  exact ⟨e,sub_nonneg.mp (by rw [e]; positivity)⟩

theorem exercise337 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y=10) :
    0 ≤ x*y ∧ x*y ≤ 25 := by
  have e : (x+y)^2=100 := by rw [h]; norm_num
  exact ⟨mul_nonneg hx hy,by nlinarith [sq_nonneg (x-y)]⟩

theorem exercise338 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y=10) :
    0 ≤ x^2*y^2 ∧ x^2*y^2 ≤ 625 := by
  obtain ⟨a,b⟩ := exercise337 x y hx hy h
  rw [← mul_pow]
  exact ⟨sq_nonneg _,by nlinarith⟩

theorem exercise339 (x y : ℝ) (hx : 0 < x) (h : x+y=10) :
    y-1/x ≤ 8 := by
  rw [sub_le_comm,le_div_iff₀ hx]
  nlinarith [sq_nonneg (x-1),congrArg (fun z : ℝ => z*x) h]

theorem exercise339NoMinimum (M : ℝ) :
    ∃ x ∈ Set.Ioc (0:ℝ) 10, (10-x)-1/x < M := by
  have p := abs_nonneg M
  have h : 0 < 11+|M| := by linarith
  refine ⟨1/(11+|M|),⟨by positivity,by rw [div_le_iff₀ h]; linarith⟩,?_⟩
  rw [one_div_one_div]
  linarith [neg_le_abs M,show 0 < 1/(11+|M|) by positivity]

theorem exercise340 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y=10) :
    -10 ≤ x^2-y ∧ x^2-y ≤ 100 := by
  have e : x ≤ 10 := by linarith
  constructor <;> nlinarith

/-- Half-height z and radius squared 1-z². The optimum z is 1/√3. -/
theorem exercise341 (z t : ℝ) (hz : 0 ≤ z) (ht : 0 < t) (h : 3*t^2=1) :
    π*(1-z^2)*(2*z) ≤ π*(1-t^2)*(2*t) := by
  rw [mul_assoc π,mul_assoc π (1-t^2)]
  apply mul_le_mul_of_nonneg_left _ pi_pos.le
  nlinarith only [congrArg (fun u : ℝ => u*(z-t)) h,
    mul_nonneg (sq_nonneg (z-t)) (show 0 ≤ z+2*t by linarith)]

theorem exercise342 (h : ℝ) (hh : 0 ≤ h) :
    π*(2*h-h^2)*h/3 ≤ 32*π/81 := by
  have a : (2*h-h^2)*h ≤ 32/27 := by
    nlinarith only [mul_nonneg (sq_nonneg (h-4/3)) (show 0 ≤ h+2/3 by linarith)]
  linarith [mul_le_mul_of_nonneg_left a pi_pos.le]

theorem exercise343 (x y : ℝ) (h : x/4+y/6=1) : x*y ≤ 2*3 := by
  have : y = 6-3*x/2 := by linarith
  rw [this]; nlinarith [sq_nonneg (x-2)]

/-- Fraction t of the cone height gives radius R(1-t), optimal at t=1/3. -/
theorem exercise344 (R h t : ℝ) (hh : 0 ≤ h) (ht : t ≤ 1) :
    π*(R*(1-t))^2*(h*t) ≤ 4*π*R^2*h/27 := by
  have a : (1-t)^2*t ≤ 4/27 := by
    nlinarith only [mul_nonneg (sq_nonneg (t-1/3)) (show 0 ≤ 4/3-t by linarith)]
  linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ π*R^2*h by positivity)]

theorem exercise345 (r h : ℝ) (hr : 0 < r) (vol : r^2*h=16) :
    24*π ≤ 2*π*r^2+2*π*r*h := by
  have b := boxBound (x:=r) (y:=h/4) (t:=2) hr (by norm_num) (by linarith)
  linarith only [mul_le_mul_of_nonneg_left b pi_pos.le]

/-- At fixed total area 4π, r=1, slant length 3 and h=√8. -/
theorem exercise346 (r h s : ℝ) (area : r^2+r*s=4) (side : s^2=r^2+h^2) :
    π*r^2*h/3 ≤ π*√8/3 := by
  have e : (r*h)^2=16-8*r^2 := by
    have q : r*s=4-r^2 := by linarith
    have p : (r*s)^2=(4-r^2)^2 := by rw [q]
    rw [mul_pow,side] at p
    nlinarith
  have b : (r^2*h)^2 ≤ 8 := by
    rw [show (r^2*h)^2=r^2*(r*h)^2 by ring,e]
    nlinarith [sq_nonneg (r^2-1)]
  have l : r^2*h ≤ √8 := by
    nlinarith [sqrt_nonneg (8:ℝ),sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
  linarith only [mul_le_mul_of_nonneg_left l pi_pos.le]

theorem exercise347 (x : ℝ) : 2^2+1^2 ≤ x^2+(5-2*x)^2 := by
  nlinarith [sq_nonneg (x-2)]

theorem exercise348 (x : ℝ) :
    (9/5-1)^2+(7/5-1)^2 ≤ (x-1)^2+(5-2*x-1)^2 := by
  nlinarith [sq_nonneg (x-9/5)]

theorem exercise349 (x t : ℝ) (root : 2*t^3+t=2) :
    (t-2)^2+(t^2)^2 ≤ (x-2)^2+(x^2)^2 := by
  nlinarith only [congrArg (fun u : ℝ => u*(x-t)) root,
    mul_nonneg (sq_nonneg (x-t)) (show 0 ≤ (x+t)^2+2*t^2+1 by positivity)]

theorem exercise350 (x : ℝ) : x^2+(x^2-3)^2 = 11/4+(x^2-5/2)^2 := by ring

/-- Setups 351–355 eliminate the dependent variables. -/
theorem exercise351 (r h : ℝ) (frame : 2*r+2*h+π*r=20) :
    2*r*h+π*r^2/2 = 20*r-(2+π/2)*r^2 := by
  rw [show h=(20-2*r-π*r)/2 by linarith]; ring

theorem exercise352 (n : ℝ) : (20+n)*(30-n) = 625-(n-5)^2 := by ring

theorem exercise353 (x h : ℝ) (hx : 0 < x) (v : x^2*h=4) :
    5*x^2+2*(4*x*h)=5*x^2+32/x := by
  field_simp
  nlinarith

theorem exercise354 (x y : ℝ) (hx : 0 < x) (area : 5*x*y=1000) :
    10*x+6*y=10*x+1200/x := by
  field_simp
  nlinarith

theorem exercise355 (n : ℝ) :
    (800+25*n)*(50-n)-50*(50-n)=40000-25*(n-10)^2 := by ring

/-! ### 4.8 L'Hôpital's rule and comparison of growth rates -/

/-- The punctured-neighborhood version includes infinite limit filters. -/
theorem law12 {f g F G : ℝ → ℝ} {a : ℝ} {l : Filter ℝ}
    (df : ∀ᶠ x in 𝓝[≠] a, HasDerivAt f (F x) x)
    (dg : ∀ᶠ x in 𝓝[≠] a, HasDerivAt g (G x) x)
    (nz : ∀ᶠ x in 𝓝[≠] a, G x ≠ 0)
    (hf : Tendsto f (𝓝[≠] a) (𝓝 0)) (hg : Tendsto g (𝓝[≠] a) (𝓝 0))
    (lim : Tendsto (fun x => F x/G x) (𝓝[≠] a) l) :
    Tendsto (fun x => f x/g x) (𝓝[≠] a) l :=
  HasDerivAt.lhopital_zero_nhdsNE df dg nz hf hg lim

/-- Turn an eventual lower bound on the derivative ratio into a lower bound
on the ratio itself. The additive constant disappears as g grows. -/
theorem eventualLower {f g F G : ℝ → ℝ} {q r : ℝ} (qr : q < r)
    (df : ∀ᶠ x in atTop, HasDerivAt f (F x) x)
    (dg : ∀ᶠ x in atTop, HasDerivAt g (G x) x)
    (pos : ∀ᶠ x in atTop, 0 < G x)
    (hg : Tendsto g atTop atTop)
    (h : ∀ᶠ x in atTop, r < F x/G x) :
    ∀ᶠ x in atTop, q < f x/g x := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (df.and (dg.and (pos.and h)))
  have d (x : ℝ) (hx : a ≤ x) :
      HasDerivAt (fun t => f t-r*g t) (F x-r*G x) x :=
    (ha x hx).1.sub ((ha x hx).2.1.const_mul r)
  have m : MonotoneOn (fun t => f t-r*g t) (Set.Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a)
      (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have ax : a ≤ x := interior_subset hx
    rw [(d x ax).deriv]
    obtain ⟨p,b⟩ := (ha x ax).2.2
    exact sub_nonneg.mpr ((lt_div_iff₀ p).mp b).le
  filter_upwards [eventually_ge_atTop a,hg.eventually (eventually_gt_atTop 0),
    hg.eventually (eventually_gt_atTop ((r*g a-f a)/(r-q)))] with x ax gx b
  have cmp : f a-r*g a ≤ f x-r*g x := m (Set.mem_Ici.mpr le_rfl) ax ax
  rw [lt_div_iff₀ gx]
  linarith [(div_lt_iff₀ (sub_pos.mpr qr)).mp b]

/-- Infinite denominator, approaching +∞ with eventually positive derivative.
No divergence hypothesis on the numerator is required. -/
theorem law13 {f g F G : ℝ → ℝ} {L : ℝ}
    (df : ∀ᶠ x in atTop, HasDerivAt f (F x) x)
    (dg : ∀ᶠ x in atTop, HasDerivAt g (G x) x)
    (pos : ∀ᶠ x in atTop, 0 < G x)
    (hg : Tendsto g atTop atTop)
    (lim : Tendsto (fun x => F x/G x) atTop (𝓝 L)) :
    Tendsto (fun x => f x/g x) atTop (𝓝 L) := by
  apply tendsto_order.2
  constructor
  · intro q hq
    obtain ⟨r,qr,rl⟩ := exists_between hq
    exact eventualLower qr df dg pos hg (lim.eventually (lt_mem_nhds rl))
  · intro q hq
    obtain ⟨r,lr,rq⟩ := exists_between hq
    have n : ∀ᶠ x in atTop, HasDerivAt (fun t => -f t) (-F x) x :=
      df.mono fun _ hx => hx.neg
    have b : ∀ᶠ x in atTop, -r < -F x/G x := by
      filter_upwards [lim.eventually (gt_mem_nhds lr)] with x hx
      rw [neg_div]; exact neg_lt_neg hx
    filter_upwards [eventualLower (neg_lt_neg rq) n dg pos hg b] with x hx
    rw [neg_div] at hx
    exact neg_lt_neg_iff.mp hx

theorem slopeLimit {f : ℝ → ℝ} {a b : ℝ} (d : HasDerivAt f b a) :
    Tendsto (fun x => (f x-f a)/(x-a)) (𝓝[≠] a) (𝓝 b) := by
  exact (hasDerivAt_iff_tendsto_slope.mp d).congr fun x => by rw [slope_def_field]

theorem originSlope {f : ℝ → ℝ} {b : ℝ} (d : HasDerivAt f b 0) :
    Tendsto (fun x => (f x-f 0)/x) (𝓝[≠] 0) (𝓝 b) := by
  simpa using slopeLimit d

theorem reciprocalSlope {f : ℝ → ℝ} {a b : ℝ} (d : HasDerivAt f b a) (hb : b ≠ 0) :
    Tendsto (fun x => (x-a)/(f x-f a)) (𝓝[≠] a) (𝓝 (1/b)) := by
  simpa only [inv_div,one_div] using (slopeLimit d).inv₀ hb

theorem zeroId : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem rightId : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem sinRatio : Tendsto (fun x : ℝ => sin x/x) (𝓝[≠] 0) (𝓝 1) := by
  simpa using originSlope (hasDerivAt_sin 0)

theorem tanRatio : Tendsto (fun x : ℝ => tan x/x) (𝓝[≠] 0) (𝓝 1) := by
  have c : Tendsto cos (𝓝[≠] 0) (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_cos.tendsto 0).comp zeroId
  have h := sinRatio.div c (by norm_num)
  rw [div_one] at h
  exact h.congr fun x => by
    change sin x/x/cos x = tan x/x
    rw [tan_eq_sin_div_cos]
    ring

/-- A second-order quotient obtained by one application of Rule 4.12. -/
theorem quadraticLimit {f F : ℝ → ℝ} {b : ℝ} (h : f 0=0) (z : F 0=0)
    (df : ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt f (F x) x)
    (d : HasDerivAt F b 0) :
    Tendsto (fun x => f x/x^2) (𝓝[≠] 0) (𝓝 (b/2)) := by
  have hf := (df.self_of_nhds).continuousAt.tendsto
  rw [h] at hf
  refine law12 (F:=F) (G:=fun x => 2*x) (df.filter_mono nhdsWithin_le_nhds)
    (.of_forall fun x => ?_) ?_ (hf.mono_left nhdsWithin_le_nhds) ?_ ?_
  · exact ((hasDerivAt_id' x).pow 2).congr_deriv (by simp)
  · filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    exact mul_ne_zero (by norm_num) hx
  · simpa using zeroId.pow 2
  · have s := originSlope d
    simp only [z,sub_zero] at s
    exact (s.div_const 2).congr fun x => by ring

theorem example38 : Tendsto (fun x : ℝ => (1-cos x)/x) (𝓝[≠] 0) (𝓝 0) := by
  simpa using originSlope ((hasDerivAt_cos 0).const_sub 1)

theorem example38b : Tendsto (fun x : ℝ => sin (π*x)/log x) (𝓝[≠] 1) (𝓝 (-π)) := by
  have a : Tendsto (fun x : ℝ => sin (π*x)/(x-1)) (𝓝[≠] 1) (𝓝 (-π)) := by
    simpa using slopeLimit ((hasDerivAt_id' (1:ℝ)).const_mul π).sin
  have b : Tendsto (fun x : ℝ => (x-1)/log x) (𝓝[≠] 1) (𝓝 1) := by
    simpa using reciprocalSlope (hasDerivAt_log (by norm_num : (1:ℝ) ≠ 0)) (by norm_num)
  have h := a.mul b
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 1)
  have e := sub_ne_zero.mpr hx
  rw [div_mul_div_comm,mul_comm (x-1),mul_div_mul_right _ _ e]

theorem exercise396 : Tendsto (fun x : ℝ => (exp x-1)/x) (𝓝[≠] 0) (𝓝 1) := by
  simpa using originSlope (hasDerivAt_exp 0)

theorem inverseLimit : Tendsto (fun x : ℝ => 1/x) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [one_div] using
    (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)),?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact one_div_ne_zero hx.ne'

theorem example38c :
    Tendsto (fun x : ℝ => (exp (1/x)-1)/(1/x)) atTop (𝓝 1) :=
  exercise396.comp inverseLimit

theorem example38d : Tendsto (fun x : ℝ => (sin x-x)/x^2) (𝓝[≠] 0) (𝓝 0) := by
  have d : HasDerivAt (fun x => cos x-1) 0 0 := by
    simpa using (hasDerivAt_cos 0).sub_const 1
  simpa using quadraticLimit (f:=fun x => sin x-x) (by simp) (by simp)
    (.of_forall fun x => (hasDerivAt_sin x).sub (hasDerivAt_id' x)) d

theorem checkpoint37 : Tendsto (fun x : ℝ => x/tan x) (𝓝[≠] 0) (𝓝 1) := by
  simpa using tanRatio.inv₀ (by norm_num)

theorem example39 : Tendsto (fun x : ℝ => (3*x+5)/(2*x+1)) atTop (𝓝 (3/2)) := by
  refine law13 (F:=fun _ => 3) (G:=fun _ => 2) ?_ ?_ (.of_forall fun _ => by norm_num)
    ?_ tendsto_const_nhds
  · exact .of_forall fun x => by simpa using ((hasDerivAt_id' x).const_mul 3).add_const 5
  · exact .of_forall fun x => by simpa using ((hasDerivAt_id' x).const_mul 2).add_const 1
  · apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b,eventually_ge_atTop (0:ℝ)] with x xb hx
    linarith

theorem example41 : Tendsto (fun x : ℝ => x*log x) (𝓝[>] 0) (𝓝 0) := by
  simpa [mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ) < 1 by norm_num)

theorem example39b : Tendsto (fun x : ℝ => log x/(1/tan x)) (𝓝[>] 0) (𝓝 0) := by
  have h := example41.mul (tanRatio.mono_left (nhdsGT_le_nhdsNE 0))
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [one_div,div_inv_eq_mul]
  field_simp

theorem exercise358 (k : ℝ) (hk : 0 < k) :
    Tendsto (fun x : ℝ => log x/x^k) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop hk).tendsto_div_nhds_zero

theorem checkpoint38 : Tendsto (fun x : ℝ => log x/(5*x)) atTop (𝓝 0) := by
  have a : Tendsto (fun x : ℝ => log x/x) atTop (𝓝 0) := by
    simpa using exercise358 1 (by norm_num)
  have t := a.div_const 5
  rw [zero_div] at t
  exact t.congr fun x => by ring

theorem example40 :
    Tendsto (fun x : ℝ => (x^2+5)/(3*x+4)) (𝓝[≠] 1) (𝓝 (6/7)) ∧
    (6/7 : ℝ) ≠ 2/3 := by
  refine ⟨?_,by norm_num⟩
  have t : Tendsto (fun x : ℝ => x) (𝓝[≠] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  convert ((t.pow 2).add_const 5).div ((t.const_mul 3).add_const 4) (by norm_num) using 2
  norm_num

theorem checkpoint39 : Tendsto (fun x : ℝ => cos x/x) (𝓝[>] 0) atTop := by
  have c : Tendsto cos (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_cos.tendsto 0).comp rightId
  simpa only [div_eq_mul_inv] using c.pos_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero

theorem checkpoint40 : Tendsto (fun x : ℝ => x*(1/tan x)) (𝓝[≠] 0) (𝓝 1) := by
  simpa [div_eq_mul_inv] using checkpoint37

theorem example42 :
    Tendsto (fun x : ℝ => 1/x^2-1/tan x) (𝓝[>] 0) atTop := by
  have s := rightId.mul (checkpoint37.mono_left (nhdsGT_le_nhdsNE 0))
  have a : Tendsto (fun x : ℝ => 1-x*(x/tan x)) (𝓝[>] 0) (𝓝 1) := by
    simpa using s.const_sub 1
  have b : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have b2 : Tendsto (fun x : ℝ => x⁻¹*x⁻¹) (𝓝[>] 0) atTop := by
    apply tendsto_atTop.2
    intro R
    filter_upwards [b.eventually (eventually_ge_atTop R), b.eventually (eventually_ge_atTop 1)] with x hR h1
    nlinarith
  apply (a.pos_mul_atTop (by norm_num) b2).congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp only [div_eq_mul_inv]
  field_simp
  <;> ring

theorem checkpoint41 : Tendsto (fun x : ℝ => 1/x-1/sin x) (𝓝[>] 0) (𝓝 0) := by
  have h := example38d.div sinRatio (by norm_num)
  rw [zero_div] at h
  apply (h.mono_left (nhdsGT_le_nhdsNE 0)).congr'
  filter_upwards [self_mem_nhdsWithin,
    (rightId.eventually (gt_mem_nhds pi_pos))] with x (hx : 0 < x) (hp : x < π)
  have s := (sin_pos_of_pos_of_lt_pi hx hp).ne'
  change ((sin x-x)/x^2)/(sin x/x) = 1/x-1/sin x
  field_simp
  <;> ring

theorem example43 : Tendsto (fun x : ℝ => x^(1/x)) atTop (𝓝 1) :=
  tendsto_rpow_div

theorem checkpoint42 : Tendsto (fun x : ℝ => x^(1/log x)) atTop (𝓝 (exp 1)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hp := log_pos hx
  rw [rpow_def_of_pos (by linarith : 0 < x),mul_one_div,div_self hp.ne']

theorem logPowerLimit {l : Filter ℝ} {a b : ℝ → ℝ} {c : ℝ}
    (hp : ∀ᶠ x in l, 0 < a x) (h : Tendsto (fun x => log (a x)*b x) l (𝓝 c)) :
    Tendsto (fun x => a x ^ b x) l (𝓝 (exp c)) := by
  apply ((continuous_exp.tendsto c).comp h).congr'
  filter_upwards [hp] with x hx
  exact (rpow_def_of_pos hx _).symm

theorem example44 : Tendsto (fun x : ℝ => x ^ sin x) (𝓝[>] 0) (𝓝 1) := by
  rw [← exp_zero]
  apply logPowerLimit self_mem_nhdsWithin
  have s := example41.mul (sinRatio.mono_left (nhdsGT_le_nhdsNE 0))
  rw [zero_mul] at s
  apply s.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  field_simp

theorem checkpoint43 : Tendsto (fun x : ℝ => x ^ x) (𝓝[>] 0) (𝓝 1) := by
  rw [← exp_zero]
  exact logPowerLimit self_mem_nhdsWithin (example41.congr fun x => mul_comm _ _)

theorem example45 : Tendsto (fun x : ℝ => x^2/exp x) atTop (𝓝 0) := by
  simpa using (isLittleO_pow_exp_pos_mul_atTop 2 (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero

theorem example45b : Tendsto (fun x : ℝ => log x/x^2) atTop (𝓝 0) := by
  simpa using exercise358 2 (by norm_num)

theorem checkpoint44 : Tendsto (fun x : ℝ => x^100/(2:ℝ)^x) atTop (𝓝 0) := by
  have h := isLittleO_pow_exp_pos_mul_atTop 100 (log_pos (show (1:ℝ)<2 by norm_num))
  exact h.tendsto_div_nhds_zero.congr fun x => by rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2)]

theorem exercise356 : Tendsto (fun x : ℝ => exp x/x) atTop atTop := by
  simpa using tendsto_exp_div_rpow_atTop 1

theorem exercise357 (k : ℝ) : Tendsto (fun x : ℝ => exp x/x^k) atTop atTop :=
  tendsto_exp_div_rpow_atTop k

theorem exercise361 (a : ℝ) (ha : a ≠ 0) (n : ℕ) (hn : 0 < n) :
    Tendsto (fun x : ℝ => (x-a)/(x^n-a^n)) (𝓝[≠] a) (𝓝 (1/(n*a^(n-1)))) := by
  have d : HasDerivAt (fun x : ℝ => x^n) (n*a^(n-1)) a := by
    exact ((hasDerivAt_id' a).pow n).congr_deriv (by simp)
  exact reciprocalSlope d (mul_ne_zero (by positivity) (pow_ne_zero _ ha))

theorem exercise359 (a : ℝ) (ha : a ≠ 0) :
    Tendsto (fun x : ℝ => (x-a)/(x^2-a^2)) (𝓝[≠] a) (𝓝 (1/(2*a))) := by
  simpa using exercise361 a ha 2 (by norm_num)

theorem exercise360 (a : ℝ) (ha : a ≠ 0) :
    Tendsto (fun x : ℝ => (x-a)/(x^3-a^3)) (𝓝[≠] a) (𝓝 (1/(3*a^2))) := by
  simpa using exercise361 a ha 3 (by norm_num)

/-- A product, reducible to log x divided by 1/x². -/
theorem exercise362 : Tendsto (fun x : ℝ => x^2*log x) (𝓝[>] 0) (𝓝 0) := by
  simpa [mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<2 by norm_num)

/-- Taking a logarithm converts the power into log x / x. -/
theorem exercise363 : Tendsto (fun x : ℝ => x^(1/x)) atTop (𝓝 1) := example43

/-- On the positive real domain the log quotient tends to negative infinity.
Neither numerator nor denominator tends to the same indeterminate form. -/
theorem smallPower (k : ℝ) (hk : 0 < k) :
    Tendsto (fun x : ℝ => x^(k/x)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => log x*(k/x)) (𝓝[>] 0) atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [self_mem_nhdsWithin,rightId.eventually (gt_mem_nhds hk),
      tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (min 0 b))]
      with x (hx : 0 < x) (h : x < k) hb
    have e : 1 ≤ k/x := (le_div_iff₀ hx).mpr (by linarith)
    have a : log x ≤ 0 := (le_min_iff.mp hb).1
    have c : log x ≤ b := (le_min_iff.mp hb).2
    exact le_trans (by simpa using mul_le_mul_of_nonpos_left e a) c
  apply (tendsto_exp_atBot.comp h).congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact (rpow_def_of_pos hx _).symm

theorem exercise364 : Tendsto (fun x : ℝ => x^(2/x)) (𝓝[>] 0) (𝓝 0) :=
  smallPower 2 (by norm_num)

/-- The denominator diverges, while the numerator vanishes. -/
theorem exercise365 : Tendsto (fun x : ℝ => x^2/(1/x)) (𝓝[≠] 0) (𝓝 0) := by
  have h := zeroId.pow 3
  rw [zero_pow (by decide : 3 ≠ 0)] at h
  exact h.congr fun x => by rw [one_div,div_inv_eq_mul]; ring

/-- This is already an infinity over infinity quotient. -/
theorem exercise366 : Tendsto (fun x : ℝ => exp x/x) atTop atTop := exercise356

theorem exercise367 : Tendsto (fun x : ℝ => (x^2-9)/(x-3)) (𝓝[≠] 3) (𝓝 6) := by
  have h := slopeLimit ((hasDerivAt_id' (3:ℝ)).pow 2)
  norm_num at h
  exact h

theorem exercise368 : Tendsto (fun x : ℝ => (x^2-9)/(x+3)) (𝓝[≠] 3) (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => x) (𝓝[≠] 3) (𝓝 3) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ((t.pow 2).sub_const 9).div (t.add_const 3) (by norm_num)
  norm_num at h
  exact h

theorem exercise373 (n : ℝ) :
    Tendsto (fun x : ℝ => ((1+x)^n-1)/x) (𝓝[≠] 0) (𝓝 n) := by
  have d : HasDerivAt (fun x : ℝ => (1+x)^n) n 0 := by
    refine (((hasDerivAt_id' (0:ℝ)).const_add 1).rpow_const
      (p:=n) (Or.inl (by norm_num))).congr_deriv ?_
    simp
  simpa using originSlope d

theorem exercise369 :
    Tendsto (fun x : ℝ => ((1+x)^(-2:ℝ)-1)/x) (𝓝[≠] 0) (𝓝 (-2)) :=
  exercise373 (-2)

theorem exercise370 :
    Tendsto (fun x : ℝ => cos x/(π/2-x)) (𝓝[≠] (π/2)) (𝓝 1) := by
  have h := (slopeLimit (hasDerivAt_cos (π/2))).neg
  simp only [sin_pi_div_two,cos_pi_div_two,sub_zero,neg_neg] at h
  exact h.congr fun x => by rw [← div_neg_eq_neg_div,neg_sub]

theorem exercise371 :
    Tendsto (fun x : ℝ => (x-π)/sin x) (𝓝[≠] π) (𝓝 (-1)) := by
  simpa using reciprocalSlope (hasDerivAt_sin π) (by simp)

theorem exercise372 : Tendsto (fun x : ℝ => (x-1)/sin x) (𝓝[≠] 1) (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => x) (𝓝[≠] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := sin_pos_of_pos_of_lt_pi (show (0:ℝ)<1 by norm_num) (by linarith [pi_gt_three])
  have r := (t.sub_const 1).div ((continuous_sin.tendsto 1).comp t) h.ne'
  rw [sub_self,zero_div] at r
  exact r

theorem exercise374 (n : ℝ) :
    Tendsto (fun x : ℝ => ((1+x)^n-1-n*x)/x^2) (𝓝[≠] 0) (𝓝 (n*(n-1)/2)) := by
  refine quadraticLimit (F:=fun x => n*(1+x)^(n-1)-n) (by simp) (by simp) ?_ ?_
  · filter_upwards [lt_mem_nhds (show (-1:ℝ)<0 by norm_num)] with x (hx : -1 < x)
    have h := ((hasDerivAt_id' x).const_add 1).rpow_const (p:=n)
      (Or.inl (by dsimp; linarith))
    exact ((h.sub_const 1).sub ((hasDerivAt_id' x).const_mul n)).congr_deriv (by simp)
  · have h := ((hasDerivAt_id' (0:ℝ)).const_add 1).rpow_const (p:=n-1)
      (Or.inl (by norm_num))
    simpa using (h.const_mul n).sub_const n

theorem exercise375 :
    Tendsto (fun x : ℝ => (sin x-tan x)/x^3) (𝓝[≠] 0) (𝓝 (-1/2)) := by
  have c : Tendsto (fun x : ℝ => (cos x-1)/x^2) (𝓝[≠] 0) (𝓝 (-1/2)) := by
    refine quadraticLimit (F:=fun x => -sin x) (by simp) (by simp) ?_ ?_
    · exact .of_forall fun x => (hasDerivAt_cos x).sub_const 1
    · exact (hasDerivAt_sin 0).neg.congr_deriv (by simp)
  have h := tanRatio.mul c
  rw [one_mul] at h
  apply h.congr'
  have nz : ∀ᶠ x in 𝓝[≠] (0:ℝ), cos x ≠ 0 :=
    (continuous_cos.continuousAt.eventually_ne (by simp : cos 0 ≠ 0)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,nz] with x (hx : x ≠ 0) hcos
  rw [tan_eq_sin_div_cos]
  field_simp
  <;> ring

theorem exercise376 :
    Tendsto (fun x : ℝ => (√(1+x)-√(1-x))/x) (𝓝[≠] 0) (𝓝 1) := by
  have a := ((hasDerivAt_id' (0:ℝ)).const_add 1).sqrt (by norm_num)
  have b := ((hasDerivAt_id' (0:ℝ)).const_sub 1).sqrt (by norm_num)
  have d : HasDerivAt (fun x : ℝ => √(1+x)-√(1-x)) 1 0 := by
    refine (a.sub b).congr_deriv ?_
    norm_num
  simpa using originSlope d

theorem exercise377 :
    Tendsto (fun x : ℝ => (exp x-x-1)/x^2) (𝓝[≠] 0) (𝓝 (1/2)) := by
  refine quadraticLimit (F:=fun x => exp x-1) (by simp) (by simp) ?_ ?_
  · exact .of_forall fun x => ((hasDerivAt_exp x).sub (hasDerivAt_id' x)).sub_const 1
  · simpa using (hasDerivAt_exp 0).sub_const 1

theorem exercise378 : Tendsto (fun x : ℝ => tan x/√x) (𝓝[>] 0) (𝓝 0) := by
  have h := (tanRatio.mono_left (nhdsGT_le_nhdsNE 0)).mul rightId.sqrt
  rw [sqrt_zero,mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have p := sqrt_pos.2 hx
  field_simp
  <;> rw [sq_sqrt hx.le]

theorem exercise379 : Tendsto (fun x : ℝ => (x-1)/log x) (𝓝[≠] 1) (𝓝 1) := by
  simpa using reciprocalSlope (hasDerivAt_log (by norm_num : (1:ℝ) ≠ 0)) (by norm_num)

theorem exercise380 :
    Tendsto (fun x : ℝ => (x+1)^(1/x)) (𝓝[≠] 0) (𝓝 (exp 1)) := by
  apply logPowerLimit
  · filter_upwards [zeroId.eventually (lt_mem_nhds (show (-1:ℝ)<0 by norm_num))]
      with x (hx : -1 < x)
    linarith
  · simpa [div_eq_mul_inv] using originSlope (((hasDerivAt_id' (0:ℝ)).add_const 1).log (by simp))

theorem exercise381 :
    Tendsto (fun x : ℝ => (√x-x^(1/3:ℝ))/(x-1)) (𝓝[≠] 1) (𝓝 (1/6)) := by
  have d : HasDerivAt (fun x : ℝ => √x-x^(1/3:ℝ)) (1/6) 1 := by
    refine (((hasDerivAt_id' (1:ℝ)).sqrt (by norm_num)).sub
      (Real.hasDerivAt_rpow_const (p:=1/3) (Or.inl (by norm_num)))).congr_deriv ?_
    norm_num
  simpa using slopeLimit d

theorem exercise382 : Tendsto (fun x : ℝ => x^(2*x)) (𝓝[>] 0) (𝓝 1) := by
  rw [← exp_zero]
  apply logPowerLimit self_mem_nhdsWithin
  have t := example41.const_mul 2
  rw [mul_zero] at t
  exact t.congr fun x => by ring

theorem exercise383 : Tendsto (fun x : ℝ => x*sin (1/x)) atTop (𝓝 1) := by
  simpa [Function.comp_def,div_eq_mul_inv,mul_comm] using sinRatio.comp inverseLimit

theorem exercise384 :
    Tendsto (fun x : ℝ => (sin x-x)/x^2) (𝓝[≠] 0) (𝓝 0) := example38d

theorem exercise385 : Tendsto (fun x : ℝ => x*log (x^4)) (𝓝[>] 0) (𝓝 0) := by
  have h := example41.const_mul 4
  rw [mul_zero] at h
  exact h.congr fun x => by rw [Real.log_pow]; norm_num; ring

theorem exercise386 : Tendsto (fun x : ℝ => x-exp x) atTop atBot := by
  have h : Tendsto (fun x : ℝ => x/exp x-1) atTop (𝓝 (-1)) := by
    simpa using (exercise356.inv_tendsto_atTop.sub_const 1)
  exact (h.neg_mul_atTop (by norm_num) tendsto_exp_atTop).congr fun x => by
    rw [sub_mul,div_mul_cancel₀ _ (exp_pos x).ne',one_mul]

theorem exercise387 : Tendsto (fun x : ℝ => x^2*exp (-x)) atTop (𝓝 0) := by
  simpa [exp_neg,div_eq_mul_inv] using example45

theorem exercise388 :
    Tendsto (fun x : ℝ => ((3:ℝ)^x-(2:ℝ)^x)/x) (𝓝[≠] 0) (𝓝 (log 3-log 2)) := by
  have a := (hasDerivAt_id' (0:ℝ)).const_rpow (show (0:ℝ)<3 by norm_num)
  have b := (hasDerivAt_id' (0:ℝ)).const_rpow (show (0:ℝ)<2 by norm_num)
  simpa using originSlope (a.sub b)

theorem exercise389 :
    Tendsto (fun x : ℝ => (1+1/x)/(1-1/x)) (𝓝[≠] 0) (𝓝 (-1)) := by
  have h : Tendsto (fun x : ℝ => (x+1)/(x-1)) (𝓝[≠] 0) (𝓝 (-1)) := by
    have r := (zeroId.add_const 1).div (zeroId.sub_const 1) (by norm_num)
    norm_num at r
    exact r
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  have a : 1+1/x=(x+1)/x := by field_simp
  have b : 1-1/x=(x-1)/x := by field_simp
  rw [a,b,div_div_div_cancel_right₀ hx]

/-- Continuity of real powers at (0,1) settles this limit directly. -/
theorem exercise390 :
    Tendsto (fun x : ℝ => (1-tan x)^(1/tan x)) (𝓝[≠] (π/4)) (𝓝 0) := by
  have t : Tendsto tan (𝓝[≠] (π/4)) (𝓝 1) := by
    have d : ContinuousAt tan (π/4) := by
      rw [show tan = (fun x => sin x/cos x) from funext tan_eq_sin_div_cos]
      exact continuous_sin.continuousAt.div continuous_cos.continuousAt
        (by rw [cos_pi_div_four]; positivity)
    simpa [Real.tan_pi_div_four] using (d.continuousWithinAt (s:=({π/4}ᶜ : Set ℝ))).tendsto
  have b : Tendsto (fun x : ℝ => 1-tan x) (𝓝[≠] (π/4)) (𝓝 0) := by
    simpa using t.const_sub 1
  have c : Tendsto (fun x : ℝ => 1/tan x) (𝓝[≠] (π/4)) (𝓝 1) := by
    simpa [one_div] using t.inv₀ (by norm_num)
  simpa using b.rpow c (Or.inr (by norm_num))

theorem exercise391 : Tendsto (fun x : ℝ => x*exp (1/x)) atTop atTop := by
  have h : Tendsto (fun x : ℝ => exp (1/x)) atTop (𝓝 1) := by
    simpa [Function.comp_def,one_div] using (continuous_exp.tendsto 0).comp
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
  exact tendsto_id.atTop_mul_pos (by norm_num) h

theorem exercise392 : Tendsto (fun x : ℝ => x^(1/cos x)) (𝓝[≠] 0) (𝓝 0) := by
  have c : Tendsto (fun x : ℝ => 1/cos x) (𝓝[≠] 0) (𝓝 1) := by
    simpa [one_div] using ((continuous_cos.tendsto 0).comp zeroId).inv₀ (by simp)
  simpa using zeroId.rpow c (Or.inr (by norm_num))

theorem exercise393 : Tendsto (fun x : ℝ => x^(1/x)) (𝓝[>] 0) (𝓝 0) :=
  smallPower 1 (by norm_num)

/-- Near zero, the base 1 - 1/x is positive on the left. -/
theorem exercise394 : Tendsto (fun x : ℝ => (1-1/x)^x) (𝓝[<] 0) (𝓝 1) := by
  rw [show 𝓝 (1:ℝ) = 𝓝 (exp 0) by rw [exp_zero]]
  apply logPowerLimit
  · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    linarith [one_div_neg.mpr hx]
  have z : Tendsto (fun x : ℝ => x) (𝓝[<] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have d := ((z.sub_const 1).log (by norm_num)).mul z
  have h := d.sub tendsto_log_mul_self_nhdsLT_zero
  rw [mul_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
  have hne : x ≠ 0 := hx.ne
  rw [show 1-1/x=(x-1)/x by field_simp <;> ring,
    log_div (by linarith : x-1 ≠ 0) hne,sub_mul]

theorem exercise395 : Tendsto (fun x : ℝ => (1-1/x)^x) atTop (𝓝 (exp (-1))) := by
  apply logPowerLimit
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < x)).mpr (by linarith))
  · have s : Tendsto (fun u : ℝ => log (1-u)/u) (𝓝[≠] 0) (𝓝 (-1)) := by
      simpa using originSlope (((hasDerivAt_id' (0:ℝ)).const_sub 1).log (by norm_num))
    simpa [Function.comp_def,div_eq_mul_inv] using s.comp inverseLimit

theorem exercise397 : Tendsto (fun x : ℝ => x*sin (1/x)) (𝓝[≠] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝 0) := by simpa using zeroId.abs
  have b (x : ℝ) : -|x| ≤ x*sin (1/x) ∧ x*sin (1/x) ≤ |x| := by
    apply abs_le.mp
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  have lo : Tendsto (fun x : ℝ => -|x|) (𝓝[≠] 0) (𝓝 0) := by simpa using h.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo h
    (fun x => (b x).1) (fun x => (b x).2)

theorem exercise398 :
    Tendsto (fun x : ℝ => (x-1)/(1-cos (π*x))) (𝓝[≠] 1) (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => x) (𝓝[≠] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have c := (continuous_cos.tendsto (π*1)).comp (t.const_mul π)
  have r := (t.sub_const 1).div (c.const_sub 1) (by norm_num)
  rw [sub_self,zero_div] at r
  exact r

theorem exercise399 :
    Tendsto (fun x : ℝ => (exp (x-1)-1)/(x-1)) (𝓝[≠] 1) (𝓝 1) := by
  simpa using slopeLimit (((hasDerivAt_id' (1:ℝ)).sub_const 1).exp)

theorem exercise400 : Tendsto (fun x : ℝ => (x-1)^2/log x) (𝓝[≠] 1) (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => x) (𝓝[≠] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (t.sub_const 1).mul exercise379
  rw [sub_self,zero_mul] at h
  exact h.congr fun x => by ring

theorem exercise401 :
    Tendsto (fun x : ℝ => (1+cos x)/sin x) (𝓝[≠] π) (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => (1+cos x)/(x-π)) (𝓝[≠] π) (𝓝 0) := by
    simpa [add_comm] using slopeLimit (hasDerivAt_cos π)
  have h := t.mul exercise371
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ π)
  have e := sub_ne_zero.mpr hx
  rw [div_mul_div_comm,mul_comm (x-π),mul_div_mul_right _ _ e]

theorem exercise402 :
    Tendsto (fun x : ℝ => 1/sin x-1/x) (𝓝[≠] 0) (𝓝 0) := by
  have h := example38d.div sinRatio (by norm_num)
  have t := h.neg
  rw [zero_div,neg_zero] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin,
    sinRatio.eventually (lt_mem_nhds (show (0:ℝ)<1 by norm_num))] with x (hx : x ≠ 0)
      (hp : 0 < sin x/x)
  have hs : sin x ≠ 0 := fun h => by rw [h,zero_div] at hp; exact lt_irrefl _ hp
  change -(((sin x-x)/x^2)/(sin x/x)) = 1/sin x-1/x
  field_simp
  <;> ring

theorem exercise403 : Tendsto (fun x : ℝ => tan (x^x)) (𝓝[>] 0) (𝓝 (tan 1)) := by
  have h : 0 < cos 1 := cos_pos_of_mem_Ioo
    ⟨by linarith [pi_gt_three],by linarith [pi_gt_three]⟩
  rw [show tan = (fun x => sin x/cos x) from funext tan_eq_sin_div_cos]
  exact ((continuous_sin.tendsto 1).comp checkpoint43).div
    ((continuous_cos.tendsto 1).comp checkpoint43) h.ne'

theorem exercise404 : Tendsto (fun x : ℝ => log x/sin x) (𝓝[>] 0) atBot := by
  apply tendsto_atBot.2
  intro b
  filter_upwards [self_mem_nhdsWithin,rightId.eventually (gt_mem_nhds pi_pos),
    tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (min 0 b))]
    with x (hx : 0 < x) (h : x < π) hb
  have p := sin_pos_of_pos_of_lt_pi hx h
  have a : log x ≤ 0 := (le_min_iff.mp hb).1
  have c : log x ≤ b := (le_min_iff.mp hb).2
  rw [div_le_iff₀ p]
  nlinarith [mul_le_mul_of_nonneg_right c p.le,
    mul_le_mul_of_nonpos_left (sin_le_one x) a]

theorem exercise405 :
    Tendsto (fun x : ℝ => (exp x-exp (-x))/x) (𝓝[≠] 0) (𝓝 2) := by
  have d : HasDerivAt (fun x : ℝ => exp x-exp (-x)) 2 0 := by
    refine ((hasDerivAt_exp 0).sub (hasDerivAt_id' (0:ℝ)).neg.exp).congr_deriv ?_
    norm_num
  simpa using originSlope d

/-! ### Feasibility and attainment of the bounds in Section 4.7 -/

theorem example34Attained :
    ∃ x ∈ Set.Icc (0:ℝ) 6, x/8+√((6-x)^2+4)/3=(18+2*√55)/24 := by
  have p : 0 < √55 := by positivity
  have q : (√55)^2=55 := sq_sqrt (by norm_num)
  refine ⟨6-6/√55,⟨?_,?_⟩,?_⟩
  · have a : 6/√55 ≤ 6 := (div_le_iff₀ p).mpr (by nlinarith)
    linarith
  · exact sub_le_self _ (by positivity)
  · have e : (6-(6-6/√55))^2+4=(16/√55)^2 := by
      rw [sub_sub_cancel]
      field_simp
      nlinarith
    rw [e,sqrt_sq (by positivity)]
    field_simp
    nlinarith

theorem example37Attained :
    ∃ t : ℝ, 0 < t ∧ t^2*(t/2)=216 ∧
      ∀ x y : ℝ, 0 < x → x^2*y=216 → 3*t^2 ≤ x^2+4*x*y := by
  have c : Continuous (fun t : ℝ => t^3) := continuous_id.pow 3
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (show (7:ℝ) ≤ 8 by norm_num)
    c.continuousOn (show (432:ℝ) ∈ Set.Icc (7^3) (8^3) by constructor <;> norm_num)
  have p : 0 < t := by linarith [ht.1]
  refine ⟨t,p,by nlinarith,fun x y hx v => (example37 x y t hx p v eq).2⟩

/-- The positive cube root of 6 determines the optimal orientation. -/
theorem exercise323Attained :
    ∃ L a b : ℝ, 0 < L ∧ 0 < a ∧ 0 < b ∧ a^2+b^2=1 ∧ 8/a+6/b=L ∧
      ∀ u v : ℝ, 0 < u → 0 < v → u^2+v^2=1 → L ≤ 8/u+6/v := by
  have c : Continuous (fun t : ℝ => t^3) := continuous_id.pow 3
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num)
    c.continuousOn (show (6:ℝ) ∈ Set.Icc (1^3) (2^3) by constructor <;> norm_num)
  have tp : 0 < t := by linarith [ht.1]
  let r := √(4+t^2)
  have rp : 0 < r := by unfold r; positivity
  have rs : r^2=4+t^2 := sq_sqrt (by positivity)
  have a : 0 < 2/r := by positivity
  have b : 0 < t/r := by positivity
  have h : (2/r)^2+(t/r)^2=1 := by field_simp; linarith
  have p : r^3*(2/r)^3=8 := by field_simp <;> norm_num
  have q : r^3*(t/r)^3=6 := by field_simp <;> linarith
  have pos : 0 < r^3 := by positivity
  refine ⟨r^3,2/r,t/r,pos,a,b,h,(exercise323 _ _ _ _ _ a b a b pos h h p q).1,?_⟩
  exact fun u v hu hv uv => (exercise323 _ _ u v _ a b hu hv pos h uv p q).2

theorem exercise326Attained :
    ∃ x ∈ Set.Icc (0:ℝ) 4, x/6+√((4-x)^2+1)/3=(4+√3)/6 := by
  have p : 0 < √3 := by positivity
  have q : (√3)^2=3 := sq_sqrt (by norm_num)
  refine ⟨4-1/√3,⟨?_,?_⟩,?_⟩
  · have a : 1/√3 ≤ 4 := (div_le_iff₀ p).mpr (by nlinarith)
    linarith
  · exact sub_le_self _ (by positivity)
  · have e : (4-(4-1/√3))^2+1=(2/√3)^2 := by
      rw [sub_sub_cancel]
      field_simp
      nlinarith
    rw [e,sqrt_sq (by positivity)]
    field_simp
    nlinarith

theorem exercise331Speed :
    ∃ t ∈ Set.Ioo (0:ℝ) 60, t=144-24*√21 ∧
      ∀ v ∈ Set.Ioo (0:ℝ) 60, 15/t+(35/4)/(60-t) ≤ 15/v+(35/4)/(60-v) := by
  have q : (√21)^2=21 := sq_sqrt (by norm_num)
  have p := sqrt_nonneg (21:ℝ)
  have a : 0 < 144-24*√21 := by nlinarith
  have b : 144-24*√21 < 60 := by nlinarith
  refine ⟨_,⟨a,b⟩,rfl,fun v hv => exercise331 v _ hv.1 hv.2 a b ?_⟩
  nlinarith

/-- The positive root lies between 0.83 and 0.84. -/
theorem exercise349Attained :
    ∃ t ∈ Set.Icc (0.83:ℝ) 0.84, ∀ x : ℝ, (t-2)^2+(t^2)^2 ≤ (x-2)^2+(x^2)^2 := by
  have c : Continuous (fun t : ℝ => 2*t^3+t) := by fun_prop
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (show (0.83:ℝ) ≤ 0.84 by norm_num)
    c.continuousOn (show (2:ℝ) ∈ Set.Icc (2*0.83^3+0.83) (2*0.84^3+0.84)
      by constructor <;> norm_num)
  exact ⟨t,ht,fun x => exercise349 x t eq⟩

theorem exercise350BothMinima (x : ℝ) :
    11/4 ≤ x^2+(x^2-3)^2 ∧
    (x^2+(x^2-3)^2=11/4 ↔ x=√(5/2) ∨ x= -√(5/2)) := by
  have s : (√(5/2))^2=5/2 := sq_sqrt (by norm_num)
  rw [exercise350]
  refine ⟨by linarith [sq_nonneg (x^2-5/2)],?_⟩
  constructor
  · intro h
    have e := sq_eq_zero_iff.mp (show (x^2-5/2)^2=0 by linarith)
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
  · rintro (rfl|rfl) <;> simp only [neg_sq,s,sub_self] <;> norm_num

end PhysicsDegree.Applications.Optimization
end
