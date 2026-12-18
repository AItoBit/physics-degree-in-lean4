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

open Filter Topology
open scoped Real
noncomputable section
namespace PhysicsDegree.Applications.Newton

open Real

/-- The guarded Newton step records an undefined tangent intersection. -/
def step (f d : ℝ → ℝ) (x : ℝ) := x-f x/d x
def guarded (f d : ℝ → ℝ) (x : ℝ) : Option ℝ :=
  if d x = 0 then none else some (step f d x)

theorem tangentIntercept (f d : ℝ → ℝ) (x z : ℝ) (h : d x ≠ 0) :
    f x+d x*(z-x) = 0 ↔ z = step f d x := by
  unfold step
  constructor
  · intro e
    field_simp
    linarith
  · intro e
    rw [e]
    field_simp
    <;> ring

def cubic (x : ℝ) := x^3-3*x+1
def cubeStep := step cubic (fun x => 3*x^2-3)
def rootStep (a : ℝ) := step (fun x => x^2-a) (fun x => 2*x)
def cycleStep := step (fun x => x^3-2*x+2) (fun x => 3*x^2-2)

theorem example46 :
    cubeStep (2) = 5/3 ∧
    cubeStep (5/3) = 223/144 ∧
    cubeStep (223/144) = 9596575/6262488 ∧
    cubeStep (9596575/6262488) = 760985899545469910239/496698236728969345092 ∧
    cubeStep (760985899545469910239/496698236728969345092) = 379416586839357405059324174134857455566600143675586055146472575/247646589076833365261905919311988050429914485326454610771212166 := by
  norm_num [cubeStep,step,cubic]

theorem checkpoint45 :
    cubeStep (0) = 1/3 ∧
    cubeStep (1/3) = 25/72 := by
  norm_num [cubeStep,step,cubic]

theorem example47 :
    rootStep 2 (2) = 3/2 ∧
    rootStep 2 (3/2) = 17/12 ∧
    rootStep 2 (17/12) = 577/408 ∧
    rootStep 2 (577/408) = 665857/470832 ∧
    rootStep 2 (665857/470832) = 886731088897/627013566048 := by
  norm_num [rootStep,step]

theorem checkpoint46 :
    rootStep 3 (3) = 2 ∧
    rootStep 3 (2) = 7/4 := by
  norm_num [rootStep,step]

theorem checkpoint47 :
    cycleStep (-3/2) = -35/19 ∧
    cycleStep (-35/19) = -99468/56107 := by
  norm_num [cycleStep,step]

theorem example46Bracket : ∃ x ∈ Set.Ioo (1.53208:ℝ) 1.53209, cubic x = 0 := by
  apply intermediate_value_Ioo (a := 1.53208) (b := 1.53209) (f := cubic)
    (by norm_num) (by unfold cubic; fun_prop)
  constructor <;> norm_num [cubic]

theorem example47Bracket : (1.4142135619:ℝ) < √2 ∧ √2 < 1.4142135624 := by
  constructor <;> nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

def orbit (F : ℝ → ℝ) (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n+1 => F (orbit F a n)

theorem alternating (F : ℝ → ℝ) (a b : ℝ) (u : F a = b) (v : F b = a) (n : ℕ) :
    orbit F a (2*n) = a ∧ orbit F a (2*n+1) = b := by
  induction n with
  | zero => simp [orbit,u]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, orbit,ih.2,v,orbit,orbit,ih.2,v,u]
    exact ⟨rfl,rfl⟩

theorem noCycleLimit (F : ℝ → ℝ) (a b : ℝ) (u : F a = b) (v : F b = a) (hne : a ≠ b) :
    ¬ ∃ x : ℝ, Tendsto (orbit F a) atTop (𝓝 x) := by
  rintro ⟨x,h⟩
  have t : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have s : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n+1 by omega) tendsto_id
  have l : Tendsto (fun _ : ℕ => a) atTop (𝓝 x) :=
    (h.comp t).congr' (Eventually.of_forall fun n => (alternating F a b u v n).1)
  have r : Tendsto (fun _ : ℕ => b) atTop (𝓝 x) :=
    (h.comp s).congr' (Eventually.of_forall fun n => (alternating F a b u v n).2)
  exact hne ((tendsto_nhds_unique tendsto_const_nhds l).trans (tendsto_nhds_unique r tendsto_const_nhds))

theorem example48 : ¬ ∃ x, Tendsto (orbit cycleStep 0) atTop (𝓝 x) :=
  noCycleLimit _ 0 1 (by norm_num [cycleStep,step]) (by norm_num [cycleStep,step]) zero_ne_one

theorem affineOrbit (q L : ℝ) (n : ℕ) :
    orbit (fun x => q*x+(1-q)*L) 0 n = L-L*q^n := by
  induction n with
  | zero => simp [orbit]
  | succ n ih => rw [orbit,ih,pow_succ]; ring

theorem affineLimit (q L : ℝ) (h : 0 ≤ q) (u : q < 1) :
    Tendsto (orbit (fun x => q*x+(1-q)*L) 0) atTop (𝓝 L) := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one h u
  have z : Tendsto (fun n : ℕ => L-L*q^n) atTop (𝓝 L) := by
    simpa using (t.const_mul L).const_sub L
  exact z.congr' (Eventually.of_forall fun n => (affineOrbit q L n).symm)

theorem example49 :
    Tendsto (orbit (fun x => 1/2*x+4) 0) atTop (𝓝 8) ∧
    [1,2,3,4,5].map (orbit (fun x => 1/2*x+4) 0) = [4,6,7,7.5,7.75] := by
  constructor
  · have t := affineLimit (1/2) 8 (by norm_num) (by norm_num)
    norm_num at t
    exact t
  · norm_num [orbit]

theorem checkpoint48 :
    Tendsto (orbit (fun x => 1/3*x+6) 0) atTop (𝓝 9) ∧
    [1,2,3,4,5].map (orbit (fun x => 1/3*x+6) 0) = [6,8,26/3,80/9,242/27] := by
  constructor
  · have t := affineLimit (1/3) 9 (by norm_num) (by norm_num)
    norm_num at t
    exact t
  · norm_num [orbit]

def logistic (r x : ℝ) := r*x*(1-x)

theorem logisticInvariant (r x : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 4) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    logistic r x ∈ Set.Icc (0:ℝ) 1 := by
  unfold logistic
  have p := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  constructor
  · rw [mul_assoc]; exact mul_nonneg hr.1 p
  · nlinarith [mul_le_mul_of_nonneg_right hr.2 p,sq_nonneg (2*x-1)]

theorem project1 : Tendsto (orbit (logistic 0.5) 0.2) atTop (𝓝 0) := by
  have h (n : ℕ) : orbit (logistic 0.5) 0.2 n ∈ Set.Icc (0:ℝ) 1 := by
    induction n with
    | zero => norm_num [orbit,Set.mem_Icc]
    | succ n ih => rw [orbit]; exact logisticInvariant _ _ (by norm_num [Set.mem_Icc]) ih
  have b (n : ℕ) : orbit (logistic 0.5) 0.2 n ≤ (0.5:ℝ)^n := by
    induction n with
    | zero => norm_num [orbit]
    | succ n ih =>
      rw [orbit,logistic,pow_succ]
      nlinarith [sq_nonneg (orbit (logistic 0.5) 0.2 n)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) (fun n => (h n).1) b

theorem project2 (n : ℕ) : 1-2*orbit (logistic 2) 0.2 n = (0.6:ℝ)^(2^n:ℕ) := by
  induction n with
  | zero => norm_num [orbit]
  | succ n ih =>
    rw [orbit,logistic,pow_succ, pow_mul,← ih]
    ring

theorem project3 (x r : ℝ) :
    logistic r (logistic r x)-x =
      -x*(r*x-r+1)*(r^2*x^2-r*(r+1)*x+r+1) := by unfold logistic; ring

theorem project4 (n : ℕ) : orbit (logistic 4) 0.2 n ∈ Set.Icc (0:ℝ) 1 := by
  induction n with
  | zero => norm_num [orbit,Set.mem_Icc]
  | succ n ih => rw [orbit]; exact logisticInvariant _ _ (by norm_num [Set.mem_Icc]) ih

theorem project5 : logistic 4 0.201-logistic 4 0.2 > 2*(0.201-0.2) := by norm_num [logistic]
theorem exercise406Slope (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((t ^ 2) + 1))
      (2*x) x := by
  convert (((hasDerivAt_id' x).pow 2).add (hasDerivAt_const x (1 : ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise406 (x : ℝ) :
    step (fun t => ((t ^ 2) + 1)) (deriv (fun t : ℝ => ((t ^ 2) + 1))) x =
      x-((x ^ 2) + 1)/(2*x) := by
  unfold step
  rw [(exercise406Slope x).deriv]

theorem exercise407Slope (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((t ^ 3) + (2 * t)) + 1))
      (3*x^2+2) x := by
  convert ((((hasDerivAt_id' x).pow 3).add ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x))).add (hasDerivAt_const x (1 : ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise407 (x : ℝ) :
    step (fun t => (((t ^ 3) + (2 * t)) + 1)) (deriv (fun t : ℝ => (((t ^ 3) + (2 * t)) + 1))) x =
      x-(((x ^ 3) + (2 * x)) + 1)/(3*x^2+2) := by
  unfold step
  rw [(exercise407Slope x).deriv]

theorem exercise408Slope (x : ℝ) :
    HasDerivAt (fun t : ℝ => (sin t))
      (cos x) x := by
  convert ((hasDerivAt_id' x).sin) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise408 (x : ℝ) :
    step (fun t => (sin t)) (deriv (fun t : ℝ => (sin t))) x =
      x-(sin x)/(cos x) := by
  unfold step
  rw [(exercise408Slope x).deriv]

theorem exercise409Slope (x : ℝ) :
    HasDerivAt (fun t : ℝ => (exp t))
      (exp x) x := by
  convert ((hasDerivAt_id' x).exp) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise409 (x : ℝ) :
    step (fun t => (exp t)) (deriv (fun t : ℝ => (exp t))) x =
      x-(exp x)/(exp x) := by
  unfold step
  rw [(exercise409Slope x).deriv]

theorem exercise410Slope (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((t ^ 3) + ((3 * t) * (exp t))))
      (3*x^2+3*exp x+3*x*exp x) x := by
  convert (((hasDerivAt_id' x).pow 3).add (((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x)).mul ((hasDerivAt_id' x).exp))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise410 (x : ℝ) :
    step (fun t => ((t ^ 3) + ((3 * t) * (exp t)))) (deriv (fun t : ℝ => ((t ^ 3) + ((3 * t) * (exp t))))) x =
      x-((x ^ 3) + ((3 * x) * (exp x)))/(3*x^2+3*exp x+3*x*exp x) := by
  unfold step
  rw [(exercise410Slope x).deriv]


def relax (f : ℝ → ℝ) (c x : ℝ) := x-c*f x

theorem exercise411 :
    relax (fun x => x^2-4) (1/2) 0 = 2 ∧ (2:ℝ)^2-4=0 ∧
    ¬ ∃ x, Tendsto (orbit (relax (fun t => t^2-4) (1/√2)) 0) atTop (𝓝 x) := by
  refine ⟨by norm_num [relax],by norm_num,?_⟩
  apply noCycleLimit _ 0 (4/√2) (by unfold relax; ring) _ (by norm_num; positivity)
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold relax
  field_simp
  <;> nlinarith

theorem exercise412 :
    relax (fun x => x^2-4*x+3) 1 2 = 3 ∧ (3:ℝ)^2-4*3+3=0 ∧
    ¬ ∃ x, Tendsto (orbit (relax (fun t => t^2-4*t+3) (√2)) 2) atTop (𝓝 x) := by
  refine ⟨by norm_num [relax],by norm_num,?_⟩
  apply noCycleLimit _ 2 (2+√2) (by unfold relax; ring) _ (by have := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2); linarith)
  simp only [relax]
  rw [show (2+√2)^2-4*(2+√2)+3 = 1 by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]]
  ring

theorem exercise413 (f : ℝ → ℝ) (x : ℝ) :
    step f (deriv f) x = relax f (1/deriv f x) x := by unfold step relax; ring

theorem exercise414 :
    let F := fun x : ℝ => x^2-1/2
    F 0.6 = -0.14 ∧ F (F 0.6) = -0.4804 ∧ F 2 = 3.5 ∧ F (F 2) = 11.75 := by
  norm_num

theorem exercise415 :
    let F := fun x : ℝ => 2*x*(1-x)
    F 0.6 = 0.48 ∧ F (F 0.6) = 0.4992 ∧ F 2 = -4 ∧ F (F 2) = -40 := by
  norm_num

theorem exercise416 :
    let F := fun x : ℝ => √x
    F 0.6 = √0.6 ∧ F (F 0.6) = √(√0.6) ∧ F 2 = √2 ∧ F (F 2) = √(√2) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem exercise417 :
    let F := fun x : ℝ => 1/√x
    F 0.6 = 1/√0.6 ∧ F (F 0.6) = 1/√(1/√0.6) ∧ F 2 = 1/√2 ∧ F (F 2) = 1/√(1/√2) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem exercise418 :
    let F := fun x : ℝ => 3*x*(1-x)
    F 0.6 = 0.72 ∧ F (F 0.6) = 0.6048 ∧ F 2 = -6 ∧ F (F 2) = -126 := by
  norm_num

theorem exercise419 :
    let F := fun x : ℝ => x^2+x-2
    F 0.6 = -1.04 ∧ F (F 0.6) = -1.9584 ∧ F 2 = 4 ∧ F (F 2) = 18 := by
  norm_num

theorem exercise420 :
    let F := fun x : ℝ => 1/2*x-1
    F 0.6 = -0.7 ∧ F (F 0.6) = -1.35 ∧ F 2 = 0 ∧ F (F 2) = -1 := by
  norm_num

theorem exercise421 :
    let F := fun x : ℝ => |x|
    F 0.6 = 0.6 ∧ F (F 0.6) = 0.6 ∧ F 2 = 2 ∧ F (F 2) = 2 := by
  norm_num

theorem exercise422 : (√10)^2-10=0 ∧ (3.16225:ℝ) < √10 ∧ √10 < 3.16235 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)
  refine ⟨by linarith,?_,?_⟩ <;> nlinarith [Real.sqrt_nonneg 10]

theorem exercise423 : (√10)^4-100=0 ∧ (3.16225:ℝ) < √10 ∧ √10 < 3.16235 := by
  refine ⟨?_,exercise422.2⟩
  rw [show (√10)^4 = ((√10)^2)^2 by ring,Real.sq_sqrt (by norm_num)]
  norm_num

theorem exercise424 (x : ℝ) : x^2-x = 0 ↔ x=0 ∨ x=1 := by
  rw [show x^2-x = x*(x-1) by ring,mul_eq_zero,sub_eq_zero]

theorem exercise425 (x : ℝ) : x^3-x = 0 ↔ x=0 ∨ x=1 ∨ x= -1 := by
  rw [show x^3-x = x*((x-1)*(x+1)) by ring,mul_eq_zero,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg]

theorem exercise426 : ∃ x ∈ Set.Ioo (π/2) π, x+5*cos x = 0 := by
  apply intermediate_value_Ioo' (a := π/2) (b := π) (f := fun x => x+5*cos x)
    (by linarith [Real.pi_pos]) (by fun_prop)
  constructor <;> simp <;> linarith [Real.pi_lt_four,Real.pi_pos]

theorem exercise427 : (0:ℝ)+tan 0 = 0 ∧ (0:ℝ) ∈ Set.Ioo (-π/2) (π/2) := by
  simp [Set.mem_Ioo,Real.pi_pos] <;> linarith [Real.pi_pos]

theorem exercise428 : 1/(1-(1/2:ℝ))=2 := by norm_num

theorem exercise429 : ∃ x ∈ Set.Ioo (0.51875:ℝ) (0.51885), 1+x+x^2+x^3+x^4 = 2 := by
  apply intermediate_value_Ioo (a := 0.51875) (b := 0.51885) (f := fun x : ℝ => 1+x+x^2+x^3+x^4)
    (by norm_num) (by fun_prop)
  constructor <;> norm_num

theorem exercise430 : ∃ x ∈ Set.Ioo (7.40545:ℝ) (7.40555), x^3+(x+1)^3 = 1000 := by
  apply intermediate_value_Ioo (a := 7.40545) (b := 7.40555) (f := fun x : ℝ => x^3+(x+1)^3)
    (by norm_num) (by fun_prop)
  constructor <;> norm_num

theorem exercise442 : ∃ x ∈ Set.Ioo (-5.8055:ℝ) (-5.8045), 3*x^2+20*x+15 = 0 := by
  apply intermediate_value_Ioo' (a := -5.8055) (b := -5.8045) (f := fun x : ℝ => 3*x^2+20*x+15)
    (by norm_num) (by fun_prop)
  constructor <;> norm_num

theorem exercise444 : ∃ x ∈ Set.Ioo (-π:ℝ) (-π/2), 2*x*sin x+x^2*cos x = 0 := by
  apply intermediate_value_Ioo (a := -π) (b := -π/2) (f := fun x : ℝ => 2*x*sin x+x^2*cos x)
    (by linarith [Real.pi_pos]) (by fun_prop)
  constructor <;> simp [show -π/2 = -(π/2) by ring] <;> nlinarith [Real.pi_pos]

theorem exercise445 : ∃ x ∈ Set.Ioo (-1.3265:ℝ) (-1.3255), 4*x^3+3*x^2+6*x+12 = 0 := by
  apply intermediate_value_Ioo (a := -1.3265) (b := -1.3255) (f := fun x : ℝ => 4*x^3+3*x^2+6*x+12)
    (by norm_num) (by fun_prop)
  constructor <;> norm_num

theorem exercise450 : ∃ x ∈ Set.Ioo (2.3025:ℝ) (2.3035), x^2-x-3 = 0 := by
  apply intermediate_value_Ioo (a := 2.3025) (b := 2.3035) (f := fun x : ℝ => x^2-x-3)
    (by norm_num) (by fun_prop)
  constructor <;> norm_num

theorem exercise459 : ∃ x ∈ Set.Ioo (-1.17951:ℝ) (-1.17950), x^3+2*x+4 = 0 := by
  apply intermediate_value_Ioo (a := -1.17951) (b := -1.17950) (f := fun x : ℝ => x^3+2*x+4)
    (by norm_num) (by fun_prop)
  constructor <;> norm_num

set_option maxHeartbeats 1500000 in
theorem exercise462 : ∃ x ∈ Set.Ioo (0.0449243:ℝ) (0.0449244), (1+x)^25 = 3 := by
  have hc : Continuous (fun x : ℝ => (1+x)^25) :=
    ((show Continuous (fun _ : ℝ => (1:ℝ)) from continuous_const).add
      (show Continuous (fun x : ℝ => x) from continuous_id)).pow 25
  have h : (0.0449243:ℝ) ≤ 0.0449244 := by norm_num
  have bounds : (3:ℝ) ∈ Set.Ioo ((1+0.0449243)^25) ((1+0.0449244)^25) := by
    constructor <;> norm_num
  exact intermediate_value_Ioo (f := fun x : ℝ => (1+x)^25) h hc.continuousOn bounds

theorem exercise464 : ∃ x ∈ Set.Ioo (5.0208:ℝ) (5.021), 8*x^3-x^2/2 = 1000 := by
  apply intermediate_value_Ioo (a := 5.0208) (b := 5.021) (f := fun x : ℝ => 8*x^3-x^2/2)
    (by norm_num) (by fun_prop)
  constructor <;> norm_num

theorem exercise431 : (0:ℝ) = sin 0 ^ 2 := by simp

theorem exercise432 (x : ℝ) : sin x ≠ π := by linarith [Real.sin_le_one x,Real.pi_gt_three]

theorem exercise433 : tan (arctan π + π) = π ∧ arctan π + π ∈ Set.Ioo (π/2) (3*π/2) := by
  refine ⟨by rw [Real.tan_add_pi,Real.tan_arctan],?_,?_⟩
  · linarith [Real.neg_pi_div_two_lt_arctan π]
  · linarith [Real.arctan_lt_pi_div_two π]

theorem exercise434 : exp (log (π+2))-2 = π := by rw [Real.exp_log (by positivity)]; ring
theorem exercise435 : log (exp (π-2))+2 = π := by rw [Real.log_exp]; ring

theorem exercise436 (f : ℝ → ℝ) (x : ℝ) :
    step (deriv f) (deriv (deriv f)) x = x-deriv f x/deriv (deriv f) x := rfl

theorem exercise437 (f : ℝ → ℝ) (x : ℝ) :
    guarded (deriv f) (deriv (deriv f)) x = none ↔ deriv (deriv f) x = 0 := by
  simp [guarded]

theorem exercise438 (x : ℝ) : 3 ≤ x^2+2*x+4 ∧ ((-1:ℝ)^2+2*(-1)+4) = 3 :=
  ⟨by nlinarith [sq_nonneg (x+1)],by norm_num⟩

theorem exercise439 (x : ℝ) (h : -2/3 ≤ x) : -16 ≤ 3*x^3+2*x^2-16 := by
  nlinarith [mul_nonneg (show 0 ≤ 3*x+2 by linarith) (sq_nonneg x)]

theorem exercise440 (x : ℝ) : 0 ≤ x^2*exp x ∧ (0:ℝ)^2*exp 0 = 0 := ⟨by positivity,by simp⟩

theorem exercise441 (x : ℝ) (h : x < 0) : x+1/x ≤ -2 ∧ (-1:ℝ)+1/(-1) = -2 := by
  refine ⟨?_,by norm_num⟩
  rw [← le_sub_iff_add_le',div_le_iff_of_neg h]
  nlinarith [sq_nonneg (x+1)]

/-- Put u = x^(-1/6). The objective becomes u³-u⁴ for x > 0. -/
theorem exercise443 (u : ℝ) :
    u^3-u^4 ≤ (3/4:ℝ)^3-(3/4:ℝ)^4 ∧ (5.6185:ℝ) < (4/3:ℝ)^6 ∧ (4/3:ℝ)^6 < 5.6195 := by
  have h := mul_nonneg (sq_nonneg (u-3/4)) (show 0 ≤ u^2+u/2+3/16 by nlinarith [sq_nonneg (u+1/4)])
  exact ⟨by nlinarith,by norm_num,by norm_num⟩

theorem exercise446 (x : ℝ) : x^2+2 ≠ 0 := by positivity

theorem exercise447 (x : ℝ) : exp x ≠ 0 ∧ step exp exp x = x-1 := by
  simp [step,Real.exp_ne_zero]

theorem exercise448 :
    guarded (fun x => 1+x^2) (fun x => 2*x) 0 = none ∧ (∀ x : ℝ, 1+x^2 ≠ 0) := by
  exact ⟨by norm_num [guarded], fun x => by positivity⟩

theorem exercise449 : ¬ ∃ x, Tendsto (orbit (fun t => -t^3) (-1)) atTop (𝓝 x) :=
  noCycleLimit _ (-1) 1 (by norm_num) (by norm_num) (by norm_num)

def secant (f : ℝ → ℝ) (u v : ℝ) := v-f v*(v-u)/(f v-f u)

theorem exercise451 : sin 0 + 3*0 = 0 := by simp
theorem exercise452 : exp (log 2)-2=0 := by rw [Real.exp_log (by norm_num)]; ring
theorem exercise453 : log (exp (1/2)-2+2) = 1/2 := by rw [sub_add_cancel, Real.log_exp]

theorem exercise454 (f : ℝ → ℝ) (u v : ℝ) (h : f v ≠ f u) :
    (secant f u v-v)*(f v-f u) + f v*(v-u) = 0 := by
  unfold secant
  have hn := sub_ne_zero.mpr h
  field_simp
  <;> ring

theorem exercise455 (x : ℝ) (hx : x+1 ≠ 0) :
    step (fun t => t^2+2*t+1) (fun t => 2*t+2) x + 1 = (x+1)/2 := by
  have h : 2*x+2 ≠ 0 := by intro e; apply hx; linarith
  unfold step
  field_simp
  <;> ring

theorem exercise456 (x : ℝ) (hx : x ≠ 0) :
    step (fun t => t^2) (fun t => 2*t) x = x/2 := by
  unfold step
  field_simp
  <;> ring

theorem exercise457 : step sin cos 1 = 1-tan 1 ∧ sin 0 = 0 := by
  simp [step, Real.tan_eq_sin_div_cos]

theorem exercise458 : step (fun x => exp x-1) exp 2 = 1+1/exp 2 ∧ exp 0-1=0 := by
  refine ⟨?_,by simp⟩
  have hp := Real.exp_pos 2
  unfold step
  field_simp
  <;> ring

theorem exercise459First :
    step (fun t => t^3+2*t+4) (fun t => 3*t^2+2) 0 = -2 ∧
    secant (fun t => t^3+2*t+4) 0 (-0.1) = -400/201 := by norm_num [step,secant]

def kepler (e M t : ℝ) := t-e*sin t-M

theorem keplerDerivative (e M x : ℝ) (he : e ∈ Set.Ico (0:ℝ) 1) :
    HasDerivAt (kepler e M) (1-e*cos x) x ∧ 0 < 1-e*cos x := by
  refine ⟨((hasDerivAt_id' x).sub ((Real.hasDerivAt_sin x).const_mul e)).sub_const M,?_⟩
  linarith [he.2,mul_le_mul_of_nonneg_left (Real.cos_le_one x) he.1]

theorem exercise460 : ∃ t ∈ Set.Ioo (π/3) (π/2), kepler 0.25 (π/3) t = 0 := by
  apply intermediate_value_Ioo (a := π/3) (b := π/2) (f := kepler 0.25 (π/3))
    (by linarith [Real.pi_pos]) (by unfold kepler; fun_prop)
  constructor
  · unfold kepler
    linarith [Real.sin_pos_of_pos_of_lt_pi (show 0 < π/3 by positivity) (by linarith [Real.pi_pos])]
  · unfold kepler
    rw [Real.sin_pi_div_two]
    linarith [Real.pi_gt_three]

theorem exercise461 : ∃ t ∈ Set.Ioo π (3*π/2), kepler 0.8 (3*π/2) t = 0 := by
  apply intermediate_value_Ioo (a := π) (b := 3*π/2) (f := kepler 0.8 (3*π/2))
    (by linarith [Real.pi_pos]) (by unfold kepler; fun_prop)
  constructor <;> unfold kepler
  · rw [Real.sin_pi]
    linarith [Real.pi_pos]
  · rw [show 3*π/2 = π/2+π by ring,Real.sin_add_pi,Real.sin_pi_div_two]
    linarith

theorem exercise463 : 10000*exp (25*(log 3/25)) = 30000 := by
  rw [show 25*(log 3/25) = log 3 by ring,Real.exp_log (by norm_num)]
  norm_num

theorem exercise464Books (u : ℝ) (h : u ∈ Set.Ioo (5.0208:ℝ) 5.021)
    (e : 8*u^3-u^2/2=1000) :
    1000+12*u^3+u^2/2=20*u^3 ∧ 126 < u^3 ∧ u^3 < 127 := by
  have l := h.1
  have r := h.2
  have a : (5.0208:ℝ)^3 ≤ u^3 := by gcongr
  have b : u^3 ≤ (5.021:ℝ)^3 := by
    have : 0 ≤ u := by linarith
    gcongr
  exact ⟨by linarith, by linarith, by linarith⟩

theorem exercise442Maximum :
    ∃ a ∈ Set.Ioo (-5.8055:ℝ) (-5.8045),
      IsLocalMax (fun x : ℝ => x^3+10*x^2+15*x-2) a := by
  obtain ⟨a,ha,da⟩ := exercise442
  refine ⟨a,ha,?_⟩
  filter_upwards [Iio_mem_nhds (show a < 0 by linarith [ha.2])] with x hx
  have u : x < 0 := hx
  have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x-a))
    (show x+2*a+10 ≤ 0 by linarith [ha.2])
  change x^3+10*x^2+15*x-2 ≤ a^3+10*a^2+15*a-2
  nlinarith only [h, congrArg (fun z : ℝ => (x-a)*z) da]

theorem exercise445Minimum :
    ∃ a ∈ Set.Ioo (-1.3265:ℝ) (-1.3255), ∀ x : ℝ,
      a^4+a^3+3*a^2+12*a+6 ≤ x^4+x^3+3*x^2+12*x+6 := by
  obtain ⟨a,ha,da⟩ := exercise445
  refine ⟨a,ha,?_⟩
  intro x
  have q : 0 ≤ x^2+(2*a+1)*x+3*a^2+2*a+3 := by
    nlinarith [sq_nonneg (x+a+1/2),sq_nonneg (a+1/4)]
  nlinarith only [mul_nonneg (sq_nonneg (x-a)) q, congrArg (fun z : ℝ => (x-a)*z) da]

end PhysicsDegree.Applications.Newton
end
