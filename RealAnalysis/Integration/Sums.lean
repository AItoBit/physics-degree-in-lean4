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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open Filter Topology
open scoped Real
noncomputable section
namespace PhysicsDegree.Integration.Sums

/-! ### 5.1 Sigma notation, uniform partitions and endpoint estimates -/

open MeasureTheory

def sigma (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, f ((i:ℝ)+1)

theorem sumLinear (n : ℕ) : sigma n (fun x => x) = n*((n:ℝ)+1)/2 := by
  induction n with
  | zero => simp [sigma]
  | succ n ih =>
    unfold sigma at *
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

theorem sumSquares (n : ℕ) : sigma n (fun x => x^2) = n*((n:ℝ)+1)*(2*n+1)/6 := by
  induction n with
  | zero => simp [sigma]
  | succ n ih =>
    unfold sigma at *
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

theorem sumCubes (n : ℕ) : sigma n (fun x => x^3) = (n:ℝ)^2*(n+1)^2/4 := by
  induction n with
  | zero => simp [sigma]
  | succ n ih =>
    unfold sigma at *
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

theorem sumQuartics (n : ℕ) :
    sigma n (fun x => x^4) = (n:ℝ)*(n+1)*(2*n+1)*(3*n^2+3*n-1)/30 := by
  induction n with
  | zero => simp [sigma]
  | succ n ih =>
    unfold sigma at *
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

theorem polynomialSum (n : ℕ) (f : ℝ → ℝ) (a b c d e : ℝ)
    (h : ∀ x, f x = a*x^4+b*x^3+c*x^2+d*x+e) :
    sigma n f = a*((n:ℝ)*(n+1)*(2*n+1)*(3*n^2+3*n-1)/30) +
      b*((n:ℝ)^2*(n+1)^2/4) + c*(n*((n:ℝ)+1)*(2*n+1)/6) + d*(n*((n:ℝ)+1)/2) + n*e := by
  rw [← sumQuartics,← sumCubes,← sumSquares,← sumLinear]
  unfold sigma
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

theorem sigmaSplit (m n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range (m+n), f i) =
      (∑ i ∈ Finset.range m, f i) + ∑ j ∈ Finset.range n, f (m+j) :=
  Finset.sum_range_add f m n

theorem expand1 (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range 1, f i) = f 0 := by
  rw [Finset.sum_range_succ f 0, Finset.sum_range_zero, zero_add]

theorem expand4 (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range 4, f i) = f 0 + f 1 + f 2 + f 3 := by
  rw [Finset.sum_range_succ f 3,
      Finset.sum_range_succ f 2,
      Finset.sum_range_succ f 1,
      Finset.sum_range_succ f 0, Finset.sum_range_zero, zero_add]

theorem expand5 (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range 5, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Finset.sum_range_succ f 4,
      Finset.sum_range_succ f 3,
      Finset.sum_range_succ f 2,
      Finset.sum_range_succ f 1,
      Finset.sum_range_succ f 0, Finset.sum_range_zero, zero_add]

theorem expand6 (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range 6, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Finset.sum_range_succ f 5,
      Finset.sum_range_succ f 4,
      Finset.sum_range_succ f 3,
      Finset.sum_range_succ f 2,
      Finset.sum_range_succ f 1,
      Finset.sum_range_succ f 0, Finset.sum_range_zero, zero_add]

theorem expand8 (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range 8, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [Finset.sum_range_succ f 7,
      Finset.sum_range_succ f 6,
      Finset.sum_range_succ f 5,
      Finset.sum_range_succ f 4,
      Finset.sum_range_succ f 3,
      Finset.sum_range_succ f 2,
      Finset.sum_range_succ f 1,
      Finset.sum_range_succ f 0, Finset.sum_range_zero, zero_add]

theorem expand10 (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range 10, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Finset.sum_range_succ f 9,
      Finset.sum_range_succ f 8,
      Finset.sum_range_succ f 7,
      Finset.sum_range_succ f 6,
      Finset.sum_range_succ f 5,
      Finset.sum_range_succ f 4,
      Finset.sum_range_succ f 3,
      Finset.sum_range_succ f 2,
      Finset.sum_range_succ f 1,
      Finset.sum_range_succ f 0, Finset.sum_range_zero, zero_add]

theorem example1 : (∑ i ∈ Finset.range 5, (3:ℝ)^(i+1)) = 363 ∧ sigma 5 (fun x => 1/x^2) = 1+1/4+1/9+1/16+1/25 := by
  norm_num [sigma,expand5]

theorem checkpoint1 : (∑ i ∈ Finset.range 4, (2:ℝ)^(i+3)) = 120 := by
  norm_num [expand4]

theorem example2 : sigma 200 (fun x => (x-3)^2) = 2567900 ∧ sigma 6 (fun x => x^3-x^2) = 350 := by
  rw [polynomialSum 200 (fun x => (x-3)^2) 0 0 1 (-6) 9 (by intro; ring)]
  norm_num [sigma,expand6]

theorem checkpoint2 : sigma 100 (fun x => 4+3*x) = 15550 := by
  rw [polynomialSum 100 (fun x => 4+3*x) 0 0 0 3 4 (by intro; ring)]
  norm_num

theorem example3 : sigma 10 (fun x => x^3) = 3025 := by
  rw [sumCubes]; norm_num

theorem checkpoint3 : sigma 20 (fun x => 2*x+1) = 440 := by
  rw [polynomialSum 20 (fun x => 2*x+1) 0 0 0 2 1 (by intro; ring)]
  norm_num

def mesh (a b : ℝ) (n : ℕ) : ℝ := (b-a)/n
def node (a b : ℝ) (n i : ℕ) : ℝ := a + i*mesh a b n

def tagged (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) (p : ℕ → ℝ) :=
  ∑ i ∈ Finset.range n, f (p i)*mesh a b n

def leftSum (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) := tagged f a b n (node a b n)
def rightSum (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) := tagged f a b n (fun i => node a b n (i+1))

theorem nodeZero (a b : ℝ) (n : ℕ) : node a b n 0 = a := by simp [node]

theorem nodeLast (a b : ℝ) {n : ℕ} (hn : 0 < n) : node a b n n = b := by
  unfold node mesh
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

theorem nodeStep (a b : ℝ) (n i : ℕ) :
    node a b n (i+1) - node a b n i = mesh a b n := by
  simp only [node,Nat.cast_add,Nat.cast_one]
  ring

theorem nodeMono {a b : ℝ} (hab : a ≤ b) (n : ℕ) : Monotone (node a b n) := by
  intro i j hij
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij)
    (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg n))) _

theorem endpointGap (f : ℝ → ℝ) (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    rightSum f a b n - leftSum f a b n = (b-a)*(f b-f a)/n := by
  unfold rightSum leftSum tagged
  rw [← Finset.sum_sub_distrib]
  have h := Finset.sum_range_sub (fun i => f (node a b n i)*mesh a b n) n
  rw [h,nodeLast a b hn,nodeZero]
  unfold mesh
  ring

theorem example4 : leftSum (fun x => x^2) 0 2 4 = 7/4 ∧ rightSum (fun x => x^2) 0 2 4 = 15/4 := by
  norm_num [leftSum,rightSum,tagged,expand4,node,mesh]

theorem checkpoint4 : leftSum (fun x => 1/x) 1 2 4 = 319/420 ∧ rightSum (fun x => 1/x) 1 2 4 = 533/840 := by
  norm_num [leftSum,rightSum,tagged,expand4,node,mesh]

theorem example5 : rightSum (fun x => 10-x^2) 1 2 4 = 233/32 := by
  norm_num [rightSum,tagged,expand4,node,mesh]

theorem checkpoint5 : leftSum (fun x => 10-x^2) 1 2 4 = 257/32 := by
  norm_num [leftSum,tagged,expand4,node,mesh]

theorem example6 : leftSum Real.sin 0 (π/2) 6 = π/12*(Real.sin (π/12)+Real.sin (π/6)+Real.sin (π/4)+Real.sin (π/3)+Real.sin (5*π/12)) := by
  unfold leftSum tagged
  rw [expand6]
  simp only [node,mesh,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,zero_mul,zero_add,sub_zero,Real.sin_zero]
  ring_nf

theorem checkpoint6 : rightSum Real.sin 0 (π/2) 6 = leftSum Real.sin 0 (π/2) 6 + π/12 := by
  have h := endpointGap Real.sin 0 (π/2) (n:=6) (by decide)
  rw [Real.sin_pi_div_two,Real.sin_zero] at h
  push_cast at h
  linarith

theorem exercise1 : sigma 10 (fun i => i) = sigma 10 (fun k => k) ∧ sigma 10 (fun i => i) = sigma 10 (fun i => (i+5)-5) ∧ sigma 10 (fun i => i*(i-1)) = (∑ j ∈ Finset.range 10, ((j:ℝ)+1)*j) ∧ sigma 10 (fun i => i*(i-1)) = sigma 10 (fun k => k^2-k) := by
  norm_num [sigma,expand10]

theorem exercise2 : sigma 6 (fun i => i+4) = 45 := by
  norm_num [sigma,expand6]

theorem exercise3 : sigma 6 (fun i => (i+4)^2) = 355 := by
  norm_num [sigma,expand6]

theorem exercise4 (a b : ℕ → ℝ) (ha : (∑ i ∈ Finset.range 100, a i) = 15) (hb : (∑ i ∈ Finset.range 100, b i) = -12) : (∑ i ∈ Finset.range 100, (a i + b i)) = 3 := by
  norm_num [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,ha,hb]

theorem exercise5 (a b : ℕ → ℝ) (ha : (∑ i ∈ Finset.range 100, a i) = 15) (hb : (∑ i ∈ Finset.range 100, b i) = -12) : (∑ i ∈ Finset.range 100, (a i - b i)) = 27 := by
  norm_num [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,ha,hb]

theorem exercise6 (a b : ℕ → ℝ) (ha : (∑ i ∈ Finset.range 100, a i) = 15) (hb : (∑ i ∈ Finset.range 100, b i) = -12) : (∑ i ∈ Finset.range 100, (3*a i - 4*b i)) = 93 := by
  norm_num [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,ha,hb]

theorem exercise7 (a b : ℕ → ℝ) (ha : (∑ i ∈ Finset.range 100, a i) = 15) (hb : (∑ i ∈ Finset.range 100, b i) = -12) : (∑ i ∈ Finset.range 100, (5*a i + 4*b i)) = 27 := by
  norm_num [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,ha,hb]

theorem exercise8 : sigma 20 (fun x => 100*(x^2-5*x+1)) = 184000 := by
  rw [polynomialSum 20 (fun x => 100*(x^2-5*x+1)) 0 0 100 (-500) 100 (by intro; ring)]
  norm_num

theorem exercise9 : sigma 50 (fun x => x^2-2*x) = 40375 := by
  rw [polynomialSum 50 (fun x => x^2-2*x) 0 0 1 (-2) 0 (by intro; ring)]
  norm_num

theorem exercise10 : sigma 10 (fun x => (x+10)^2-10*(x+10)) = 935 := by
  rw [polynomialSum 10 (fun x => (x+10)^2-10*(x+10)) 0 0 1 10 0 (by intro; ring)]
  norm_num

theorem exercise11 : sigma 25 (fun x => (2*x)^2-100*x) = -10400 := by
  rw [polynomialSum 25 (fun x => (2*x)^2-100*x) 0 0 4 (-100) 0 (by intro; ring)]
  norm_num

theorem exercise12 : leftSum (fun x => 1/(x-1)) 2 3 4 = 319/420 := by
  norm_num [leftSum,rightSum,tagged,expand4,node,mesh]

theorem exercise14 : leftSum (fun x => 1/(x*(x-1))) 2 5 6 = 43/72 := by
  norm_num [leftSum,rightSum,tagged,expand6,node,mesh]

theorem exercise15 : rightSum (fun x => 1/(x*(x-1))) 2 5 6 = 67/180 := by
  norm_num [leftSum,rightSum,tagged,expand6,node,mesh]

theorem exercise16 : rightSum (fun x => 1/(x^2+1)) (-2) 2 4 = 11/5 := by
  norm_num [leftSum,rightSum,tagged,expand4,node,mesh]

theorem exercise17 : leftSum (fun x => 1/(x^2+1)) (-2) 2 4 = 11/5 := by
  norm_num [leftSum,rightSum,tagged,expand4,node,mesh]

theorem exercise18 : rightSum (fun x => x^2-2*x+1) 0 2 4 = 3/4 := by
  norm_num [leftSum,rightSum,tagged,expand4,node,mesh]

theorem exercise19 : leftSum (fun x => x^2-2*x+1) 0 2 8 = 11/16 := by
  norm_num [leftSum,rightSum,tagged,expand8,node,mesh]

theorem exercise20 : leftSum (fun x => 2-|x|) (-2) 2 4 = 4 ∧ rightSum (fun x => 2-|x|) (-2) 2 4 = 4 := by
  norm_num [leftSum,rightSum,tagged,expand4,node,mesh]

theorem exercise21 : leftSum (fun x => 3-|3-x|) 0 6 6 = 9 ∧ rightSum (fun x => 3-|3-x|) 0 6 6 = 9 := by
  norm_num [leftSum,rightSum,tagged,expand6,node,mesh]

theorem exercise22 : leftSum (fun x => 4-x^2) (-2) 2 4 = 10 ∧ rightSum (fun x => 4-x^2) (-2) 2 4 = 10 := by
  norm_num [leftSum,rightSum,tagged,expand4,node,mesh]

theorem exercise23 : leftSum (fun x => 9-(x-3)^2) 0 6 6 = 35 ∧ rightSum (fun x => 9-(x-3)^2) 0 6 6 = 35 := by
  norm_num [leftSum,rightSum,tagged,expand6,node,mesh]

theorem exercise24 : leftSum (fun x => x^2) 1 2 30 = ∑ i ∈ Finset.range 30, (fun x : ℝ => x^2) (1 + (i:ℝ)*((2-1)/30))* ((2-1)/30) := by
  simp only [leftSum,tagged,node,mesh,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]

theorem exercise25 : leftSum (fun x => 4-x^2) (-2) 2 10 = ∑ i ∈ Finset.range 10, (fun x : ℝ => 4-x^2) ((-2) + (i:ℝ)*((2-(-2))/10))* ((2-(-2))/10) := by
  simp only [leftSum,tagged,node,mesh,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]

theorem exercise26 : rightSum (fun x => Real.sin x) 0 π 20 = ∑ i ∈ Finset.range 20, (fun x : ℝ => Real.sin x) (0 + ((i:ℝ)+1)*((π-0)/20))* ((π-0)/20) := by
  simp only [rightSum,tagged,node,mesh,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]

theorem exercise27 : rightSum (fun x => Real.log x) 1 (Real.exp 1) 100 = ∑ i ∈ Finset.range 100, (fun x : ℝ => Real.log x) (1 + ((i:ℝ)+1)*(((Real.exp 1)-1)/100))* (((Real.exp 1)-1)/100) := by
  simp only [rightSum,tagged,node,mesh,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]

/-- Each cell lies in the original interval. -/
theorem cellBounds {a b : ℝ} (hab : a ≤ b) {n i : ℕ} (hi : i < n) :
    a ≤ node a b n i ∧ node a b n i ≤ node a b n (i+1) ∧ node a b n (i+1) ≤ b := by
  have hm := nodeMono hab n
  have hl := hm (Nat.zero_le i)
  have hr := hm (show i+1 ≤ n from hi)
  rw [nodeZero] at hl
  rw [nodeLast a b (Nat.zero_lt_of_lt hi)] at hr
  exact ⟨hl, hm (Nat.le_succ i), hr⟩

theorem law1 {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ContinuousOn f (Set.Icc a b)) :
    IntervalIntegrable f volume a b := h.intervalIntegrable_of_Icc hab

theorem law2 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ x ∈ Set.Icc a b, f x ≤ g x) :
    (∫ x in a..b, f x) ≤ ∫ x in a..b, g x :=
  intervalIntegral.integral_mono_on hab hf hg h

theorem law2Bounds {f : ℝ → ℝ} {a b m M : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (h : ∀ x ∈ Set.Icc a b, m ≤ f x ∧ f x ≤ M) :
    m*(b-a) ≤ (∫ x in a..b, f x) ∧ (∫ x in a..b, f x) ≤ M*(b-a) := by
  have hl := law2 hab (intervalIntegrable_const (c:=m)) hf (fun x hx => (h x hx).1)
  have hu := law2 hab hf (intervalIntegrable_const (c:=M)) (fun x hx => (h x hx).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hl hu
  constructor <;> linarith

theorem cellSums {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} (hab : a ≤ b) (hn : 0 < n)
    (hf : ContinuousOn f (Set.Icc a b)) (l u : ℕ → ℝ)
    (h : ∀ i < n, ∀ x ∈ Set.Icc (node a b n i) (node a b n (i+1)), l i ≤ f x ∧ f x ≤ u i) :
    (∑ i ∈ Finset.range n, l i*mesh a b n) ≤ (∫ x in a..b, f x) ∧
    (∫ x in a..b, f x) ≤ (∑ i ∈ Finset.range n, u i*mesh a b n) := by
  have hint (i : ℕ) (hi : i < n) : IntervalIntegrable f volume (node a b n i) (node a b n (i+1)) := by
    obtain ⟨h1,h2,h3⟩ := cellBounds hab hi
    exact law1 h2 (hf.mono (Set.Icc_subset_Icc h1 h3))
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a:=node a b n) hint
  rw [nodeZero,nodeLast a b hn] at hs
  have hcell (i : ℕ) (hi : i < n) := law2Bounds (cellBounds hab hi).2.1 (hint i hi) (h i hi)
  rw [← hs]
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    simpa only [nodeStep] using (hcell i (Finset.mem_range.mp hi)).1
  · apply Finset.sum_le_sum
    intro i hi
    simpa only [nodeStep] using (hcell i (Finset.mem_range.mp hi)).2

theorem increasingBounds {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} (hab : a ≤ b) (hn : 0 < n)
    (hf : ContinuousOn f (Set.Icc a b)) (hm : MonotoneOn f (Set.Icc a b)) :
    leftSum f a b n ≤ (∫ x in a..b, f x) ∧ (∫ x in a..b, f x) ≤ rightSum f a b n := by
  apply cellSums hab hn hf (fun i => f (node a b n i)) (fun i => f (node a b n (i+1)))
  intro i hi x hx
  obtain ⟨h1,h2,h3⟩ := cellBounds hab hi
  have hx' := Set.Icc_subset_Icc h1 h3 hx
  exact ⟨hm ⟨h1,h2.trans h3⟩ hx' hx.1, hm hx' ⟨h1.trans h2,h3⟩ hx.2⟩

theorem decreasingBounds {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} (hab : a ≤ b) (hn : 0 < n)
    (hf : ContinuousOn f (Set.Icc a b)) (hm : AntitoneOn f (Set.Icc a b)) :
    rightSum f a b n ≤ (∫ x in a..b, f x) ∧ (∫ x in a..b, f x) ≤ leftSum f a b n := by
  apply cellSums hab hn hf (fun i => f (node a b n (i+1))) (fun i => f (node a b n i))
  intro i hi x hx
  obtain ⟨h1,h2,h3⟩ := cellBounds hab hi
  have hx' := Set.Icc_subset_Icc h1 h3 hx
  exact ⟨hm hx' ⟨h1.trans h2,h3⟩ hx.2, hm ⟨h1,h2.trans h3⟩ hx' hx.1⟩

/-- Uniform continuity makes the bound independent of the choice of tags. -/
theorem taggedLimit {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (p : ℕ → ℕ → ℝ)
    (hp : ∀ n i, i < n → p n i ∈ Set.Icc (node a b n i) (node a b n (i+1))) :
    Tendsto (fun n => tagged f a b n (p n)) atTop (𝓝 (∫ x in a..b, f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := ε/(2*(b-a))
  have hba := sub_pos.mpr hab
  have he : 0 < e := by unfold e; positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) e he
  have hlim : Tendsto (fun n : ℕ => mesh a b n) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (gt_mem_nhds hδ)] with n hn hmesh
  have hem : (n:ℝ)*(e*mesh a b n) = ε/2 := by
    unfold mesh e
    have hnr : (n:ℝ) ≠ 0 := by positivity
    field_simp
    <;> ring
  have bound := cellSums hab.le hn hf (fun i => f (p n i)-e) (fun i => f (p n i)+e)
    (by
      intro i hi x hx
      obtain ⟨h1,h2,h3⟩ := cellBounds hab.le hi
      have hsub := Set.Icc_subset_Icc h1 h3
      have hpi := hp n i hi
      have hdist : dist (p n i) x < δ := by
        rw [Real.dist_eq,abs_lt]
        constructor <;> linarith [hpi.1,hpi.2,hx.1,hx.2,nodeStep a b n i]
      have hval := hd (p n i) (hsub hpi) x (hsub hx) hdist
      rw [Real.dist_eq,abs_lt] at hval
      constructor <;> linarith)
  simp only [sub_mul,add_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,hem] at bound
  rw [Real.dist_eq,abs_lt]
  unfold tagged
  constructor <;> linarith [bound.1,bound.2]

theorem leftLimit {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto (leftSum f a b) atTop (𝓝 (∫ x in a..b, f x)) :=
  taggedLimit hab hf (node a b) (fun n i hi => ⟨le_rfl,(cellBounds hab.le hi).2.1⟩)

theorem rightLimit {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto (rightSum f a b) atTop (𝓝 (∫ x in a..b, f x)) :=
  taggedLimit hab hf (fun n i => node a b n (i+1))
    (fun n i hi => ⟨(cellBounds hab.le hi).2.1,le_rfl⟩)

theorem rightPolynomial (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) (u v w y z : ℝ)
    (h : ∀ x : ℝ, f (a+x*mesh a b n)*mesh a b n = u*x^4+v*x^3+w*x^2+y*x+z) :
    rightSum f a b n = u*((n:ℝ)*(n+1)*(2*n+1)*(3*n^2+3*n-1)/30) +
      v*((n:ℝ)^2*(n+1)^2/4) + w*(n*((n:ℝ)+1)*(2*n+1)/6) + y*(n*((n:ℝ)+1)/2) + n*z := by
  simpa only [sigma,rightSum,tagged,node,Nat.cast_add,Nat.cast_one] using
    polynomialSum n (fun x => f (a+x*mesh a b n)*mesh a b n) u v w y z h

theorem exercise28 : leftSum (fun x : ℝ => x^2-3*x+1) (-1) 1 100 = 6817/2500 ∧ rightSum (fun x : ℝ => x^2-3*x+1) (-1) 1 100 = 6517/2500 := by
  have hr := rightPolynomial (fun x : ℝ => x^2-3*x+1) (-1) 1 100 (0) (0) (1/125000) (-1/500) (1/10) (by intro x; norm_num [mesh] <;> ring)
  have hg := endpointGap (fun x : ℝ => x^2-3*x+1) (-1) 1 (n:=100) (by decide)
  norm_num at hr hg
  constructor <;> linarith

theorem exercise29 : leftSum (fun x : ℝ => x^2) 0 1 100 = 6567/20000 ∧ rightSum (fun x : ℝ => x^2) 0 1 100 = 6767/20000 := by
  have hr := rightPolynomial (fun x : ℝ => x^2) 0 1 100 (0) (0) (1/1000000) (0) (0) (by intro x; norm_num [mesh] <;> ring)
  have hg := endpointGap (fun x : ℝ => x^2) 0 1 (n:=100) (by decide)
  norm_num at hr hg
  constructor <;> linarith

theorem exercise31 : leftSum (fun x : ℝ => x^3) (-1) 1 100 = -1/50 ∧ rightSum (fun x : ℝ => x^3) (-1) 1 100 = 1/50 := by
  have hr := rightPolynomial (fun x : ℝ => x^3) (-1) 1 100 (0) (1/6250000) (-3/125000) (3/2500) (-1/50) (by intro x; norm_num [mesh] <;> ring)
  have hg := endpointGap (fun x : ℝ => x^3) (-1) 1 (n:=100) (by decide)
  norm_num at hr hg
  constructor <;> linarith

theorem exercise30 : rightSum (fun x => (x+1)/(x^2-1)) 2 4 50 ≤ (∫ x in (2:ℝ)..4, (x+1)/(x^2-1)) ∧ (∫ x in (2:ℝ)..4, (x+1)/(x^2-1)) ≤ leftSum (fun x => (x+1)/(x^2-1)) 2 4 50 := by
  apply decreasingBounds (by norm_num) (by decide)
  · exact (continuousOn_id.add continuousOn_const).div ((continuousOn_id.pow 2).sub continuousOn_const) (by intro x hx; change x^2-1 ≠ 0; nlinarith [hx.1])
  · intro x hx y hy h
    apply (div_le_div_iff₀ (by nlinarith [hy.1]) (by nlinarith [hx.1])).2
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (x+1)*(y+1) by apply mul_nonneg <;> linarith [hx.1,hy.1])]

theorem tanBounds (n : ℕ) (hn : 0 < n) :
    leftSum Real.tan 0 (π/4) n ≤ (∫ x in (0:ℝ)..π/4, Real.tan x) ∧
    (∫ x in (0:ℝ)..π/4, Real.tan x) ≤ rightSum Real.tan 0 (π/4) n := by
  have hs : Set.Icc (0:ℝ) (π/4) ⊆ Set.Ioo (-(π/2)) (π/2) := by
    intro x hx
    constructor <;> linarith [hx.1,hx.2,Real.pi_pos]
  apply increasingBounds (by positivity) hn
  · intro x hx
    exact (Real.hasDerivAt_tan_of_mem_Ioo (hs hx)).continuousAt.continuousWithinAt
  · exact Real.strictMonoOn_tan.monotoneOn.mono hs

theorem exercise32 : leftSum Real.tan 0 (π/4) 50 ≤ (∫ x in (0:ℝ)..π/4, Real.tan x) ∧ (∫ x in (0:ℝ)..π/4, Real.tan x) ≤ rightSum Real.tan 0 (π/4) 50 := by
  exact tanBounds 50 (by decide)

theorem exercise33 : leftSum (fun x => Real.exp (2*x)) (-1) 1 100 ≤ (∫ x in (-1:ℝ)..1, Real.exp (2*x)) ∧ (∫ x in (-1:ℝ)..1, Real.exp (2*x)) ≤ rightSum (fun x => Real.exp (2*x)) (-1) 1 100 := by
  apply increasingBounds (by norm_num) (by decide) (by fun_prop)
  intro x _ y _ h
  exact Real.exp_le_exp.mpr (by linarith)

theorem exercise34 (t : ℕ → ℝ) : (∑ i ∈ Finset.range 21, t (i+1)) = (∑ i ∈ Finset.range 20, t (i+1)) + t 21 := by
  exact Finset.sum_range_succ _ _

theorem exercise35 (r : ℕ → ℝ) : (∑ i ∈ Finset.range 31, r (i+1)) = (∑ i ∈ Finset.range 30, r (i+1)) + r 31 := by
  exact Finset.sum_range_succ _ _

theorem exercise36 (d : ℕ → ℝ) : d 1 + (∑ i ∈ Finset.range 364, (d (i+1+1)-d (i+1))) = d 365 := by
  rw [Finset.sum_range_sub (fun i => d (i+1)) 364]
  norm_num

theorem exercise37 : sigma 25 (fun w => 7*(1+(w-1)/10)) = 385 := by
  rw [polynomialSum 25 (fun w => 7*(1+(w-1)/10)) 0 0 0 (7/10) (63/10) (by intro; ring)]
  norm_num

theorem exercise38 : (10:ℝ)*(1.07+1.34+1.40+1.87+2.07) = 77.5 := by
  norm_num <;> ring

theorem exercise39 : (0.3:ℝ)+1.5+0.2+2.8+0.7+1.1+1.5 = 8.1 := by
  norm_num <;> ring

theorem exercise40 : (2.60:ℝ)-(0.03+0.05+0.86-0.03+0.29+1.12) = 0.28 := by
  norm_num <;> ring

theorem exercise41 : |(281421906:ℝ)*1.0112*1.0099*1.0093*1.0086*1.0093*1.0093*1.0097*1.0096*1.0095*1.0088 - 309389957| < 1/2 := by
  norm_num <;> ring

theorem exercise42 : (1:ℝ)+2+3+4+5+4+3+2 = 24 := by
  norm_num <;> ring

theorem exercise43 : (3:ℝ)+2+1+2+3+4+5+4 = 24 := by
  norm_num <;> ring

theorem exercise44 : (0:ℝ)+1+2+1+3+2+4+5 = 18 := by
  norm_num <;> ring

theorem exercise45 : (3:ℝ)+5+7+6+8+6+5+4 = 44 := by
  norm_num <;> ring

/-- Pair the samples equidistant from the midpoint on a symmetric grid. -/
theorem evenGrid (f : ℝ → ℝ) (he : ∀ x, f (-x) = f x) (m : ℕ) (hm : 0 < m) :
    leftSum f (-1) 1 (m+m) = (f (-1)+f 0+2*∑ i ∈ Finset.range (m-1), f (((i:ℝ)+1)/m))/m := by
  let g (i : ℕ) := f (node (-1) 1 (m+m) i)
  have hn : (m:ℝ) ≠ 0 := by positivity
  have hw : mesh (-1) 1 (m+m) = 1/(m:ℝ) := by
    unfold mesh
    push_cast
    field_simp
    <;> ring
  have hs : (∑ i ∈ Finset.range (m+m), g i) =
      (∑ i ∈ Finset.range m, g i) + ∑ i ∈ Finset.range m, g (m+i) := Finset.sum_range_add _ _ _
  let s := ∑ i ∈ Finset.range (m-1), f (((i:ℝ)+1)/m)
  have h1 : (∑ i ∈ Finset.range m, g i) = f (-1)+s := by
    rw [show Finset.range m = Finset.range (m-1+1) by rw [Nat.sub_add_cancel hm]]
    rw [Finset.sum_range_succ',add_comm]
    have hz : g 0 = f (-1) := by simp [g,node]
    rw [hz]
    congr 1
    rw [← Finset.sum_range_reflect (fun i => g (i+1))]
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    unfold g
    rw [← he (((i:ℝ)+1)/m)]
    congr 1
    unfold node
    rw [hw]
    push_cast [Nat.cast_sub (show i ≤ m-1-1 by omega),Nat.cast_sub (show 1 ≤ m-1 by omega),
      Nat.cast_sub (show 1 ≤ m by omega)]
    field_simp
    <;> ring
  have h2 : (∑ i ∈ Finset.range m, g (m+i)) = f 0+s := by
    rw [show Finset.range m = Finset.range (m-1+1) by rw [Nat.sub_add_cancel hm]]
    rw [Finset.sum_range_succ',add_comm]
    have hz : g (m+0) = f 0 := by
      unfold g node
      rw [hw,Nat.add_zero]
      congr 1
      field_simp
      <;> ring
    rw [hz]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    unfold g node
    rw [hw]
    congr 1
    push_cast
    field_simp
    <;> ring
  unfold leftSum tagged
  rw [← Finset.sum_mul,hw]
  change (∑ i ∈ Finset.range (m+m), g i)*(1/(m:ℝ)) = _
  rw [hs,h1,h2]
  unfold s
  ring

theorem exercise46 (m : ℕ) (hm : m = 5 ∨ m = 15 ∨ m = 25) :
    leftSum (fun x => Real.sqrt (1-x^2)) (-1) 1 (m+m) =
      (1+2*∑ i ∈ Finset.range (m-1), Real.sqrt (1-(((i:ℝ)+1)/m)^2))/m := by
  rw [evenGrid (fun x => Real.sqrt (1-x^2)) (by intro x; simp) m (by omega)]
  norm_num

theorem exercise47 (m : ℕ) (hm : m = 5 ∨ m = 15 ∨ m = 25) :
    leftSum (fun x => 1/Real.sqrt (1+x^2)) (-1) 1 (m+m) =
      (1/Real.sqrt 2+1+2*∑ i ∈ Finset.range (m-1), 1/Real.sqrt (1+(((i:ℝ)+1)/m)^2))/m := by
  rw [evenGrid (fun x => 1/Real.sqrt (1+x^2)) (by intro x; simp) m (by omega)]
  norm_num

theorem exercise48 (n : ℕ) (hn : 2 < n) :
    leftSum (fun x => Real.sin x ^ 2) 0 (2*π) n = π := by
  let d := 2*π/(n:ℝ)
  have hn' : 2 < (n:ℝ) := by exact_mod_cast hn
  have hdn : (n:ℝ)*d = 2*π := by unfold d; field_simp
  have hd : 0 < Real.sin d := by
    apply Real.sin_pos_of_pos_of_lt_pi (by unfold d; positivity)
    apply (div_lt_iff₀ (by linarith : 0 < (n:ℝ))).2
    nlinarith [Real.pi_pos]
  let g (i : ℕ) := Real.sin (2*(i:ℝ)*d-d)
  have he (i : ℕ) : g (i+1)-g i = 2*Real.sin d*(1-2*Real.sin ((i:ℝ)*d)^2) := by
    unfold g
    push_cast
    rw [show 2*((i:ℝ)+1)*d-d = 2*((i:ℝ)*d)+d by ring,mul_assoc (2:ℝ) (i:ℝ) d,
      Real.sin_add,Real.sin_sub,Real.cos_two_mul]
    nlinarith [congrArg (fun z => z*Real.sin d) (Real.sin_sq_add_cos_sq ((i:ℝ)*d))]
  have hg : g n = g 0 := by
    unfold g
    rw [mul_assoc,hdn,show 2*(2*π)-d = -d+2*π+2*π by ring,Real.sin_add_two_pi,Real.sin_add_two_pi]
    simp
  have ht := Finset.sum_range_sub g n
  simp only [he,hg,sub_self,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at ht
  have hz := (mul_eq_zero.mp ht).resolve_left (by positivity)
  unfold leftSum tagged node mesh
  simp only [zero_add,sub_zero,← Finset.sum_mul]
  change (∑ i ∈ Finset.range n, Real.sin ((i:ℝ)*d)^2)*d = π
  linarith [congrArg (fun z => z*d) hz]

theorem exercise49 (n : ℕ) (hn : 0 < n) :
    leftSum (fun x => Real.cos (π*x)) 0 1 n = 1/n ∧
    rightSum (fun x => Real.cos (π*x)) 0 1 n = -1/n := by
  have hg := endpointGap (fun x => Real.cos (π*x)) 0 1 hn
  simp only [mul_zero,mul_one,Real.cos_zero,Real.cos_pi,sub_zero] at hg
  have hr : rightSum (fun x => Real.cos (π*x)) 0 1 n =
      -leftSum (fun x => Real.cos (π*x)) 0 1 n := by
    unfold rightSum leftSum tagged
    rw [← Finset.sum_range_reflect, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    have ha : π*node 0 1 n (n-1-i+1) = π-π*node 0 1 n i := by
      unfold node mesh
      push_cast [Nat.cast_sub (show i ≤ n-1 by omega),Nat.cast_sub (show 1 ≤ n by omega)]
      field_simp
      <;> ring
    change Real.cos (π*node 0 1 n (n-1-i+1))*mesh 0 1 n = -(Real.cos (π*node 0 1 n i)*mesh 0 1 n)
    rw [ha,Real.cos_pi_sub,neg_mul]
  rw [hr] at hg ⊢
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp at hg
  constructor <;> field_simp <;> linarith

theorem exercise13 : rightSum (fun x => Real.cos (π*x)) 0 1 4 = -1/4 := by
  simpa using (exercise49 4 (by decide)).2

theorem exercise50 (n : ℕ) (hn : 0 < n) :
    leftSum (fun x => 3*x+2) 3 5 n = 28-6/n ∧
    rightSum (fun x => 3*x+2) 3 5 n = 28+6/n := by
  have hr := rightPolynomial (fun x => 3*x+2) 3 5 n 0 0 0 (12/(n:ℝ)^2) (22/n)
    (by intro x; unfold mesh; ring)
  have hg := endpointGap (fun x => 3*x+2) 3 5 hn
  have hnr : (n:ℝ) ≠ 0 := by positivity
  rw [hr] at hg ⊢
  constructor <;> field_simp at * <;> linarith

theorem exercise51 (n : ℕ) (hn : 0 < n) :
    leftSum (fun x => x^4-5*x^2+4) (-2) 2 n = 32/15+32/(n:ℝ)^2-512/(15*(n:ℝ)^4) ∧
    rightSum (fun x => x^4-5*x^2+4) (-2) 2 n = 32/15+32/(n:ℝ)^2-512/(15*(n:ℝ)^4) := by
  have hr := rightPolynomial (fun x => x^4-5*x^2+4) (-2) 2 n
    (1024/(n:ℝ)^5) (-2048/(n:ℝ)^4) (1216/(n:ℝ)^3) (-192/(n:ℝ)^2) 0
    (by intro x; unfold mesh; ring)
  have hg := endpointGap (fun x => x^4-5*x^2+4) (-2) 2 hn
  norm_num at hg
  have hnr : (n:ℝ) ≠ 0 := by positivity
  have he : rightSum (fun x => x^4-5*x^2+4) (-2) 2 n = leftSum (fun x => x^4-5*x^2+4) (-2) 2 n := by linarith
  rw [← he,hr]
  constructor <;> field_simp <;> ring

theorem logBounds {b : ℝ} (hb : 1 ≤ b) {n : ℕ} (hn : 0 < n) :
    leftSum Real.log 1 b n ≤ (∫ x in (1:ℝ)..b, Real.log x) ∧
    (∫ x in (1:ℝ)..b, Real.log x) ≤ rightSum Real.log 1 b n := by
  apply increasingBounds hb hn
  · intro x hx
    exact (Real.continuousAt_log (by linarith [hx.1] : x ≠ 0)).continuousWithinAt
  · intro x hx y _ h
    exact Real.log_le_log (by linarith [hx.1]) h

theorem exercise52 (n : ℕ) (hn : 0 < n) :
    leftSum Real.log 1 2 n ≤ (∫ x in (1:ℝ)..2, Real.log x) ∧
    (∫ x in (1:ℝ)..2, Real.log x) ≤ rightSum Real.log 1 2 n :=
  logBounds (by norm_num) hn

theorem exercise53 {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} (hab : a ≤ b) (hn : 0 < n)
    (hf : ContinuousOn f (Set.Icc a b)) (hm : MonotoneOn f (Set.Icc a b)) :
    leftSum f a b n ≤ (∫ x in a..b, f x) := (increasingBounds hab hn hf hm).1

theorem exercise54 {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} (hab : a ≤ b) (hn : 0 < n)
    (hf : ContinuousOn f (Set.Icc a b)) (hm : AntitoneOn f (Set.Icc a b)) :
    (∫ x in a..b, f x) ≤ leftSum f a b n := (decreasingBounds hab hn hf hm).2

theorem exercise55 (f : ℝ → ℝ) (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    rightSum f a b n - leftSum f a b n = (b-a)*(f b-f a)/n := endpointGap f a b hn

theorem exercise56 {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} (hab : a ≤ b) (hn : 0 < n)
    (hf : ContinuousOn f (Set.Icc a b)) (hm : MonotoneOn f (Set.Icc a b)) :
    |leftSum f a b n - (∫ x in a..b, f x)| ≤ (b-a)*(f b-f a)/n ∧
    |rightSum f a b n - (∫ x in a..b, f x)| ≤ (b-a)*(f b-f a)/n := by
  obtain ⟨hl,hr⟩ := increasingBounds hab hn hf hm
  rw [← endpointGap f a b hn]
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

/-- Per-quadrant counts from the three sampled grids, using rotational symmetry. -/
theorem exercise57 :
    (4:ℝ)*0 ≤ 4*5 ∧ (4:ℝ)*9/4 = 9 ∧ (4:ℝ)*20/4 = 20 ∧
    (4:ℝ)*44/16 = 11 ∧ (4:ℝ)*64/16 = 16 := by norm_num

theorem exercise58 (l u l' u' : ℝ) (hl : 4*l ≤ l') (hu : u' ≤ 4*u) (s : ℝ) :
    l*s^2 ≤ l'*(s/2)^2 ∧ u'*(s/2)^2 ≤ u*s^2 := by
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg s),
    mul_le_mul_of_nonneg_right hu (sq_nonneg s)]

/-- The area is squeezed between the inscribed and circumscribed regular polygons. -/
theorem exercise59 (A : ℝ)
    (h : ∀ t : ℝ, 0 < t → t < π/2 → π*Real.cos t ≤ A ∧ A ≤ π/Real.cos t) :
    A = π := by
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, π*Real.cos t ≤ A ∧ A ≤ π/Real.cos t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ) < π/2 by positivity))] with t ht ht'
    exact h t ht ht'
  have hc : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) := by
    have h0 : ContinuousAt Real.cos 0 := Real.continuous_cos.continuousAt
    simpa using (h0.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ))))
  have hπ : Tendsto (fun _ : ℝ => π) (𝓝[>] 0) (𝓝 π) := tendsto_const_nhds
  have hl := le_of_tendsto (hπ.mul hc) (he.mono fun _ k => k.1)
  have hu := ge_of_tendsto (hπ.div hc one_ne_zero) (he.mono fun _ k => k.2)
  simpa using le_antisymm (by simpa using hu : A ≤ π) (by simpa using hl : π ≤ A)

/-! ### 5.2 Definite integrals and average values -/

def average (f : ℝ → ℝ) (a b : ℝ) := (∫ x in a..b, f x)/(b-a)

theorem affineIntegral (m c a b : ℝ) :
    (∫ x in a..b, m*x+c) = m*((b^2-a^2)/2)+c*(b-a) := by
  rw [intervalIntegral.integral_add (by exact (continuous_const.mul continuous_id).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul,integral_id,
    intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem unitQuarter : (∫ x in (0:ℝ)..1, Real.sqrt (1-x^2)) = π/4 := by
  let f : ℝ → ℝ := fun x => Real.sqrt (1-x^2)
  have hc : Continuous f := by unfold f; fun_prop
  have he := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=1) f
  simp only [f,neg_sq,neg_zero] at he
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1) (μ:=volume)
  unfold f at hs
  rw [integral_sqrt_one_sub_sq,← he] at hs
  linarith

theorem scaledCircle (r a b : ℝ) (hr : 0 < r) :
    (∫ x in a..b, Real.sqrt (r^2-x^2)) = r^2*(∫ x in a/r..b/r, Real.sqrt (1-x^2)) := by
  have e (x : ℝ) : Real.sqrt (r^2-x^2) = r*Real.sqrt (1-(x/r)^2) := by
    rw [show r^2-x^2 = r^2*(1-(x/r)^2) by field_simp <;> ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun y : ℝ => Real.sqrt (1-y^2)) hr.ne',smul_eq_mul]
  ring

theorem absoluteIntegral {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∫ x in a..b, |x|) = (a^2+b^2)/2 := by
  have hc : Continuous (fun x : ℝ => |x|) := continuous_id.abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a 0) (hc.intervalIntegrable 0 b)]
  have l : (∫ x in a..0, |x|) = ∫ x in a..0, -x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ha]
    exact fun x hx => abs_of_nonpos hx.2
  have r : (∫ x in (0:ℝ)..b, |x|) = ∫ x in (0:ℝ)..b, x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hb]
    exact fun x hx => abs_of_nonneg hx.1
  rw [l,r,intervalIntegral.integral_neg,integral_id,integral_id]
  ring

theorem example7 : Tendsto (rightSum (fun x => x^2) 0 2) atTop (𝓝 (8/3)) := by
  have h := rightLimit (f:=fun x : ℝ => x^2) (a:=0) (b:=2) (by norm_num) (by fun_prop)
  norm_num [integral_pow] at h ⊢
  exact h

theorem checkpoint7 : Tendsto (rightSum (fun x => 2*x-1) 0 3) atTop (𝓝 6) := by
  have h := rightLimit (f:=fun x : ℝ => 2*x+(-1)) (a:=0) (b:=3) (by norm_num) (by fun_prop)
  rw [affineIntegral] at h
  norm_num [sub_eq_add_neg] at h ⊢
  exact h

theorem example8 : (∫ x in (3:ℝ)..6, Real.sqrt (9-(x-3)^2)) = 9*π/4 := by
  rw [intervalIntegral.integral_comp_sub_right (fun y : ℝ => Real.sqrt (9-y^2)) 3]
  have h := scaledCircle 3 0 3 (by norm_num)
  norm_num [unitQuarter] at h ⊢
  linarith

theorem checkpoint8 : (∫ x in (2:ℝ)..4, 2*x+3) = 18 := by
  rw [affineIntegral]
  norm_num

theorem example9 : (∫ x in (-3:ℝ)..3, 2*x) = 0 := by
  rw [intervalIntegral.integral_const_mul,integral_id]
  norm_num

theorem checkpoint9 : (∫ x in (0:ℝ)..6, x-2) = 6 := by
  simpa [sub_eq_add_neg] using (show (∫ x in (0:ℝ)..6, 1*x+(-2)) = 6 by rw [affineIntegral]; norm_num)

theorem example10 : (∫ x in (0:ℝ)..6, |x-2|) = 10 := by
  rw [intervalIntegral.integral_comp_sub_right (fun y : ℝ => |y|) 2,
    absoluteIntegral (by norm_num) (by norm_num)]
  norm_num

theorem checkpoint10 : (∫ x in (-3:ℝ)..3, |2*x|) = 18 := by
  simp_rw [abs_mul]
  rw [intervalIntegral.integral_const_mul,absoluteIntegral (by norm_num) (by norm_num)]
  norm_num

theorem example11 : (∫ x in (-2:ℝ)..1, -3*x^3+2*x+2) =
    -3*(∫ x in (-2:ℝ)..1, x^3)+2*(∫ x in (-2:ℝ)..1, x)+(∫ _ in (-2:ℝ)..1, (2:ℝ)) := by
  rw [intervalIntegral.integral_add,intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  all_goals apply Continuous.intervalIntegrable <;> fun_prop

theorem checkpoint11 : (∫ x in (1:ℝ)..3, 6*x^3-4*x^2+2*x-3) =
    6*(∫ x in (1:ℝ)..3, x^3)-4*(∫ x in (1:ℝ)..3, x^2)+2*(∫ x in (1:ℝ)..3, x)-(∫ _ in (1:ℝ)..3, (3:ℝ)) := by
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_add,intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  all_goals apply Continuous.intervalIntegrable <;> fun_prop

theorem example12 (f : ℝ → ℝ) (h1 : IntervalIntegrable f volume 0 5)
    (h2 : IntervalIntegrable f volume 5 8) (h : (∫ x in (0:ℝ)..8, f x) = 10)
    (k : (∫ x in (0:ℝ)..5, f x) = 5) : (∫ x in (5:ℝ)..8, f x) = 5 := by
  linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]

theorem checkpoint12 (f : ℝ → ℝ) (h1 : IntervalIntegrable f volume 1 2)
    (h2 : IntervalIntegrable f volume 2 5) (h : (∫ x in (1:ℝ)..5, f x) = -3)
    (k : (∫ x in (2:ℝ)..5, f x) = 4) : (∫ x in (1:ℝ)..2, f x) = -7 := by
  linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]

theorem example13 : (∫ x in (0:ℝ)..1, 1+x^2) ≤ ∫ x in (0:ℝ)..1, 1+x := by
  apply law2 (by norm_num) (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro x hx
  nlinarith [hx.1,hx.2]

theorem example14 : average (fun x => x+1) 0 5 = 7/2 := by
  have h := affineIntegral 1 1 0 5
  simp only [one_mul] at h
  unfold average
  rw [h]
  norm_num

theorem checkpoint13 : average (fun x => 6-2*x) 0 3 = 3 := by
  have h := affineIntegral (-2) 6 0 3
  rw [show (fun x : ℝ => 6-2*x) = (fun x => -2*x+6) by funext; ring,average,h]
  norm_num

theorem exercise60 (p : ℕ → ℕ → ℝ) (hp : ∀ n i, i < n → p n i ∈ Set.Icc (node 1 3 n i) (node 1 3 n (i+1))) : Tendsto (fun n => tagged (fun x => x) 1 3 n (p n)) atTop (𝓝 (∫ x in (1:ℝ)..3, x))  := by
  exact taggedLimit (by norm_num) (by fun_prop) p hp

theorem exercise61 (p : ℕ → ℕ → ℝ) (hp : ∀ n i, i < n → p n i ∈ Set.Icc (node 0 2 n i) (node 0 2 n (i+1))) : Tendsto (fun n => tagged (fun x => 5*x^2-3*x^3) 0 2 n (p n)) atTop (𝓝 (∫ x in (0:ℝ)..2, 5*x^2-3*x^3))  := by
  exact taggedLimit (by norm_num) (by fun_prop) p hp

theorem exercise62 (p : ℕ → ℕ → ℝ) (hp : ∀ n i, i < n → p n i ∈ Set.Icc (node 0 1 n i) (node 0 1 n (i+1))) : Tendsto (fun n => tagged (fun x => Real.sin (2*π*x)^2) 0 1 n (p n)) atTop (𝓝 (∫ x in (0:ℝ)..1, Real.sin (2*π*x)^2))  := by
  exact taggedLimit (by norm_num) (by fun_prop) p hp

theorem exercise63 (p : ℕ → ℕ → ℝ) (hp : ∀ n i, i < n → p n i ∈ Set.Icc (node 0 1 n i) (node 0 1 n (i+1))) : Tendsto (fun n => tagged (fun x => Real.cos (2*π*x)^2) 0 1 n (p n)) atTop (𝓝 (∫ x in (0:ℝ)..1, Real.cos (2*π*x)^2))  := by
  exact taggedLimit (by norm_num) (by fun_prop) p hp

theorem exercise64 : Tendsto (leftSum (fun x => x) 0 1) atTop (𝓝 (∫ x in (0:ℝ)..1, x)) := by
  apply leftLimit (by norm_num <;> positivity)
  fun_prop

theorem exercise65 : Tendsto (rightSum (fun x => x) 0 1) atTop (𝓝 (∫ x in (0:ℝ)..1, x)) := by
  apply rightLimit (by norm_num <;> positivity)
  fun_prop

theorem exercise66 : Tendsto (leftSum (fun x => x) 1 3) atTop (𝓝 (∫ x in (1:ℝ)..3, x)) := by
  apply leftLimit (by norm_num <;> positivity)
  fun_prop

theorem exercise67 : Tendsto (rightSum (fun x => x) 3 6) atTop (𝓝 (∫ x in (3:ℝ)..6, x)) := by
  apply rightLimit (by norm_num <;> positivity)
  fun_prop

theorem exercise68 : Tendsto (leftSum (fun x => x*Real.cos x) 0 (2*π)) atTop (𝓝 (∫ x in (0:ℝ)..(2*π), x*Real.cos x)) := by
  apply leftLimit (by norm_num <;> positivity)
  fun_prop

theorem exercise69 : Tendsto (rightSum (fun x => x*Real.log (x^2)) 1 2) atTop (𝓝 (∫ x in (1:ℝ)..2, x*Real.log (x^2))) := by
  apply rightLimit (by norm_num <;> positivity)
  apply continuousOn_id.mul
  apply (continuousOn_id.pow 2).log
  intro x hx
  change x^2 ≠ 0
  exact pow_ne_zero 2 (show x ≠ 0 by linarith [hx.1])

def semicircle (r : ℝ) := π*r^2/2
def triangle (r : ℝ) := 2*r*r/2

theorem exercise70 : semicircle 1+semicircle 2+semicircle 3 = 7*π := by
  unfold semicircle; ring

theorem exercise71 : triangle 1+triangle 2+triangle 3 = 14 := by
  norm_num [triangle]

theorem exercise72 : semicircle 1-triangle 2+semicircle 3 = 5*π-4 := by
  unfold triangle semicircle; ring

theorem exercise73 : triangle 1-triangle 2+triangle 3 = 6 := by
  norm_num [triangle]

theorem exercise74 : semicircle 1-semicircle 2+semicircle 3 = 3*π := by
  unfold semicircle; ring

theorem exercise75 : triangle 1-semicircle 2+triangle 3 = 10-2*π := by
  unfold triangle semicircle; ring

theorem tent (c a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∫ x in a..b, c-|x|) = (b-a)*c-(a^2+b^2)/2 := by
  have hi : IntervalIntegrable (fun x : ℝ => |x|) volume a b := continuous_id.abs.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    absoluteIntegral ha hb, intervalIntegral.integral_const,smul_eq_mul]

theorem decreasingLine (a b : ℝ) : (∫ x in a..b, 3-x) = 3*(b-a)-(b^2-a^2)/2 := by
  have hi : IntervalIntegrable (fun x : ℝ => x) volume a b := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    integral_id,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem exercise76 : (∫ x in (0:ℝ)..3, 3-x) = 9/2 := by
  rw [decreasingLine]; norm_num

theorem exercise77 : (∫ x in (2:ℝ)..3, 3-x) = 1/2 := by
  rw [decreasingLine]; norm_num

theorem exercise78 : (∫ x in (-3:ℝ)..3, 3-|x|) = 9 := by
  rw [tent _ _ _ (by norm_num) (by norm_num)]; norm_num

theorem exercise79 : (∫ x in (0:ℝ)..6, 3-|x-3|) = 9 := by
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => 3-|x|) 3]
  norm_num [exercise78]

theorem exercise80 : (∫ x in (-2:ℝ)..2, Real.sqrt (4-x^2)) = 2*π := by
  have h := scaledCircle 2 (-2) 2 (by norm_num)
  norm_num [integral_sqrt_one_sub_sq] at h
  linarith

theorem exercise81 : (∫ x in (1:ℝ)..5, Real.sqrt (4-(x-3)^2)) = 2*π := by
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => Real.sqrt (4-x^2)) 3]
  norm_num [exercise80]

theorem exercise82 : (∫ x in (0:ℝ)..12, Real.sqrt (36-(x-6)^2)) = 18*π := by
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => Real.sqrt (36-x^2)) 6]
  have h := scaledCircle 6 (-6) 6 (by norm_num)
  norm_num [integral_sqrt_one_sub_sq] at h ⊢
  linarith

theorem exercise83 : (∫ x in (-2:ℝ)..3, 3-|x|) = 17/2 := by
  rw [tent _ _ _ (by norm_num) (by norm_num)]; norm_num

def strip (a u b v : ℝ) := (b-a)*(u+v)/2

theorem stripExact (m c a b : ℝ) :
    (∫ x in a..b, m*x+c) = strip a (m*a+c) b (m*b+c) := by
  rw [affineIntegral,strip]
  ring

theorem exercise84 : strip (0) (0) (2) (1)+strip (2) (1) (4) (3)+strip (4) (3) (5) (0)+strip (5) (0) (6) (0)+strip (6) (0) (8) (3) = 9.5 := by
  norm_num [strip]

theorem exercise85 : strip (0) (2) (1) (0)+strip (1) (0) (3) (5)+strip (3) (5) (5) (5)+strip (5) (5) (6) (2)+strip (6) (2) (8) (0) = 21.5 := by
  norm_num [strip]

theorem exercise86 : strip (-4) (-4) (-2) (0)+strip (-2) (0) (0) (-2)+strip (0) (-2) (3) (3)+strip (3) (3) (4) (3) = -1.5 := by
  norm_num [strip]

theorem exercise87 : strip (-4) (0) (-2) (2)+strip (-2) (2) (0) (0)+strip (0) (0) (1) (2)+strip (1) (2) (3) (2)+strip (3) (2) (4) (0) = 10 := by
  norm_num [strip]

structure IntegralData (f g : ℝ → ℝ) : Prop where
  f₀ : IntervalIntegrable f volume 0 2
  f₂ : IntervalIntegrable f volume 2 4
  g₀ : IntervalIntegrable g volume 0 2
  g₂ : IntervalIntegrable g volume 2 4
  F : (∫ x in (0:ℝ)..4, f x) = 5
  G : (∫ x in (0:ℝ)..4, g x) = -1
  F₀ : (∫ x in (0:ℝ)..2, f x) = -3
  G₀ : (∫ x in (0:ℝ)..2, g x) = 2

theorem otherHalf {f g : ℝ → ℝ} (h : IntegralData f g) :
    (∫ x in (2:ℝ)..4, f x) = 8 ∧ (∫ x in (2:ℝ)..4, g x) = -3 := by
  constructor <;> linarith [intervalIntegral.integral_add_adjacent_intervals h.f₀ h.f₂,
    intervalIntegral.integral_add_adjacent_intervals h.g₀ h.g₂,h.F,h.G,h.F₀,h.G₀]

theorem exercise88 {f g : ℝ → ℝ} (h : IntegralData f g) : (∫ x in (0:ℝ)..4, f x + g x) = 4 := by
  rw [intervalIntegral.integral_add (h.f₀.trans h.f₂) (h.g₀.trans h.g₂)]
  linarith [h.F,h.G,h.F₀,h.G₀,(otherHalf h).1,(otherHalf h).2]

theorem exercise89 {f g : ℝ → ℝ} (h : IntegralData f g) : (∫ x in (2:ℝ)..4, f x + g x) = 5 := by
  rw [intervalIntegral.integral_add h.f₂ h.g₂]
  linarith [h.F,h.G,h.F₀,h.G₀,(otherHalf h).1,(otherHalf h).2]

theorem exercise90 {f g : ℝ → ℝ} (h : IntegralData f g) : (∫ x in (0:ℝ)..2, f x - g x) = -5 := by
  rw [intervalIntegral.integral_sub h.f₀ h.g₀]
  linarith [h.F,h.G,h.F₀,h.G₀,(otherHalf h).1,(otherHalf h).2]

theorem exercise91 {f g : ℝ → ℝ} (h : IntegralData f g) : (∫ x in (2:ℝ)..4, f x - g x) = 11 := by
  rw [intervalIntegral.integral_sub h.f₂ h.g₂]
  linarith [h.F,h.G,h.F₀,h.G₀,(otherHalf h).1,(otherHalf h).2]

theorem exercise92 {f g : ℝ → ℝ} (h : IntegralData f g) : (∫ x in (0:ℝ)..2, 3*f x - 4*g x) = -17 := by
  rw [intervalIntegral.integral_sub (h.f₀.const_mul 3) (h.g₀.const_mul 4), intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  linarith [h.F,h.G,h.F₀,h.G₀,(otherHalf h).1,(otherHalf h).2]

theorem exercise93 {f g : ℝ → ℝ} (h : IntegralData f g) : (∫ x in (2:ℝ)..4, 4*f x - 3*g x) = 41 := by
  rw [intervalIntegral.integral_sub (h.f₂.const_mul 4) (h.g₂.const_mul 3), intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  linarith [h.F,h.G,h.F₀,h.G₀,(otherHalf h).1,(otherHalf h).2]

theorem oddIntegral (f : ℝ → ℝ) (a : ℝ) (h : ∀ t, f (-t) = -f t) :
    (∫ t in -a..a, f t) = 0 := by
  have e := intervalIntegral.integral_comp_neg (a:=-a) (b:=a) f
  simp only [h,intervalIntegral.integral_neg,neg_neg] at e
  linarith

theorem exercise94 : (∫ t in -π..π, Real.sin t/(1+t^2)) = 0 := by
  apply oddIntegral
  intro t
  simp [neg_div]

/-- Symmetry for all oriented intervals centered at zero. -/
theorem exercise95 (a : ℝ) : (∫ t in -a..a, t/(1+Real.cos t)) = 0 := by
  apply oddIntegral
  intro t
  simp [neg_div]

theorem exercise95Domain :
    IntervalIntegrable (fun t : ℝ => t/(1+Real.cos t)) volume (-Real.sqrt π) (Real.sqrt π) ∧
    (∫ t in (-Real.sqrt π)..Real.sqrt π, t/(1+Real.cos t)) = 0 := by
  refine ⟨?_,exercise95 _⟩
  have hc : ContinuousOn (fun t : ℝ => t/(1+Real.cos t)) (Set.uIcc (-Real.sqrt π) (Real.sqrt π)) := by
    apply continuousOn_id.div (continuousOn_const.add Real.continuous_cos.continuousOn)
    intro t ht
    rw [Set.uIcc_of_le (neg_le_self (Real.sqrt_nonneg π))] at ht
    have hu : Real.sqrt π < π := by nlinarith [Real.sq_sqrt Real.pi_pos.le,Real.pi_gt_three]
    have hp : 0 < Real.cos (t/2) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [ht.1],by linarith [ht.2]⟩
    change 1+Real.cos t ≠ 0
    rw [show t = 2*(t/2) by ring,Real.cos_two_mul]
    nlinarith [sq_pos_of_pos hp]
  exact hc.intervalIntegrable

theorem integrateCubic (f : ℝ → ℝ) (a b c d l r : ℝ)
    (h : ∀ x, f x = a*x^3+b*x^2+c*x+d) :
    (∫ x in l..r, f x) = a*(r^4-l^4)/4+b*(r^3-l^3)/3+c*(r^2-l^2)/2+d*(r-l) := by
  simp_rw [h]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_add,intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_pow,integral_pow,integral_id,intervalIntegral.integral_const,smul_eq_mul]
  · norm_num <;> ring
  all_goals apply Continuous.intervalIntegrable <;> fun_prop

theorem exercise96 : (∫ x in (1:ℝ)..3, 2-x) = 0 := by
  rw [integrateCubic (fun x => 2-x) 0 0 (-1) 2 1 3 (by intro; ring)]
  norm_num

theorem exercise97 : (∫ x in (2:ℝ)..4, (x-3)^3) = 0 := by
  rw [integrateCubic (fun x => (x-3)^3) 1 (-9) 27 (-27) 2 4 (by intro; ring)]
  norm_num

theorem exercise98 : (∫ x in (0:ℝ)..1, 1+x+x^2+x^3) = 25/12 := by
  rw [integrateCubic (fun x => 1+x+x^2+x^3) 1 1 1 1 0 1 (by intro; ring)]
  norm_num

theorem exercise99 : (∫ x in (0:ℝ)..1, 1-x+x^2-x^3) = 7/12 := by
  rw [integrateCubic (fun x => 1-x+x^2-x^3) (-1) 1 (-1) 1 0 1 (by intro; ring)]
  norm_num

theorem exercise100 : (∫ x in (0:ℝ)..1, (1-x)^2) = 1/3 := by
  rw [integrateCubic (fun x => (1-x)^2) 0 1 (-2) 1 0 1 (by intro; ring)]
  norm_num

theorem exercise101 : (∫ x in (0:ℝ)..1, (1-2*x)^3) = 0 := by
  rw [integrateCubic (fun x => (1-2*x)^3) (-8) 12 (-6) 1 0 1 (by intro; ring)]
  norm_num

theorem exercise102 : (∫ x in (0:ℝ)..1, 6*x-4/3*x^2) = 23/9 := by
  rw [integrateCubic (fun x => 6*x-4/3*x^2) 0 (-4/3) 6 0 0 1 (by intro; ring)]
  norm_num

theorem exercise103 : (∫ x in (0:ℝ)..1, 7-5*x^3) = 23/4 := by
  rw [integrateCubic (fun x => 7-5*x^3) (-5) 0 0 7 0 1 (by intro; ring)]
  norm_num

theorem exercise104 : (∫ x in (0:ℝ)..3, x^2-6*x+9) ≥ 0 := by
  rw [integrateCubic (fun x => x^2-6*x+9) 0 1 (-6) 9 0 3 (by intro; ring)]
  norm_num

theorem exercise105 : (∫ x in ((-2):ℝ)..3, (x-3)*(x+2)) ≤ 0 := by
  rw [integrateCubic (fun x => (x-3)*(x+2)) 0 1 (-1) (-6) (-2) 3 (by intro; ring)]
  norm_num

theorem exercise106 : (∫ x in (0:ℝ)..1, Real.sqrt (1+x^3)) ≤ ∫ x in (0:ℝ)..1, Real.sqrt (1+x^2) := by
  apply law2 (by norm_num) (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)
  intro x hx
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul_of_nonneg_left hx.2 (sq_nonneg x)]

theorem exercise107 : (∫ x in (1:ℝ)..2, Real.sqrt (1+x)) ≤ ∫ x in (1:ℝ)..2, Real.sqrt (1+x^2) := by
  apply law2 (by norm_num) (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)
  intro x hx
  apply Real.sqrt_le_sqrt
  nlinarith [hx.1]

theorem exercise108 : π/4 ≤ (∫ t in (0:ℝ)..π/2, Real.sin t) := by
  rw [integral_sin,Real.cos_zero,Real.cos_pi_div_two]
  linarith [Real.pi_lt_four]

theorem exercise109 : π*Real.sqrt 2/4 ≤ (∫ t in -(π/4)..π/4, Real.cos t) := by
  rw [integral_cos,Real.sin_neg,Real.sin_pi_div_four]
  nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (sub_nonneg.mpr Real.pi_lt_four.le)]

theorem exercise110 : average (fun x => x^2) (-1) 1 = 1/3 ∧ Real.sqrt (1/3) ^ 2 = 1/3 := by
  rw [average,integral_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem exercise111 : average (fun x => x^5) (-1) 1 = 0 ∧ (0:ℝ)^5 = 0 := by
  rw [average,integral_pow]; norm_num

theorem exercise112 : average (fun x => Real.sqrt (4-x^2)) 0 2 = π/2 ∧ Real.sqrt (4-Real.sqrt (4-(π/2)^2)^2) = π/2 := by
  have h := scaledCircle 2 0 2 (by norm_num)
  norm_num [unitQuarter] at h
  rw [average,h,Real.sq_sqrt (by nlinarith [Real.pi_pos,Real.pi_lt_four] : 0 ≤ 4-(π/2)^2),sub_sub_cancel,Real.sqrt_sq (by positivity)]
  constructor <;> ring

theorem exercise113 : average (fun x => 3-|x|) (-3) 3 = 3/2 ∧ (3:ℝ)-|3/2| = 3/2 := by
  rw [average,exercise78]; norm_num

theorem exercise114 : average Real.sin 0 (2*π) = 0 ∧ Real.sin π = 0 := by
  rw [average,integral_sin,Real.cos_zero,Real.cos_two_pi,Real.sin_pi]; simp

theorem exercise115 : average Real.cos 0 (2*π) = 0 ∧ Real.cos (π/2) = 0 := by
  rw [average,integral_cos,Real.sin_zero,Real.sin_two_pi,Real.cos_pi_div_two]; simp

theorem meanBracket {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (n : ℕ)
    (h : leftSum f a b n ≤ (∫ x in a..b, f x) ∧ (∫ x in a..b, f x) ≤ rightSum f a b n) :
    leftSum f a b n/(b-a) ≤ average f a b ∧ average f a b ≤ rightSum f a b n/(b-a) :=
  ⟨div_le_div_of_nonneg_right h.1 (sub_nonneg.mpr hab.le),
    div_le_div_of_nonneg_right h.2 (sub_nonneg.mpr hab.le)⟩

theorem exercise116 : leftSum Real.log 1 4 100/(4-1) ≤ average Real.log 1 4 ∧ average Real.log 1 4 ≤ rightSum Real.log 1 4 100/(4-1) := by
  apply meanBracket (by norm_num <;> positivity)
  exact logBounds (by norm_num) (by decide)

theorem exercise117 : leftSum (fun x => Real.exp (x/2)) 0 1 100/(1-0) ≤ average (fun x => Real.exp (x/2)) 0 1 ∧ average (fun x => Real.exp (x/2)) 0 1 ≤ rightSum (fun x => Real.exp (x/2)) 0 1 100/(1-0) := by
  apply meanBracket (by norm_num <;> positivity)
  apply increasingBounds (by norm_num) (by decide) (by fun_prop)
  intro x _ y _ h
  exact Real.exp_le_exp.mpr (by linarith)

theorem exercise118 : leftSum Real.tan 0 (π/4) 100/((π/4)-0) ≤ average Real.tan 0 (π/4) ∧ average Real.tan 0 (π/4) ≤ rightSum Real.tan 0 (π/4) 100/((π/4)-0) := by
  apply meanBracket (by norm_num <;> positivity)
  exact tanBounds _ (by decide)

theorem exercise119 : leftSum (fun x => (x+1)/Real.sqrt (4-x^2)) (-1) 1 100/(1-(-1)) ≤ average (fun x => (x+1)/Real.sqrt (4-x^2)) (-1) 1 ∧ average (fun x => (x+1)/Real.sqrt (4-x^2)) (-1) 1 ≤ rightSum (fun x => (x+1)/Real.sqrt (4-x^2)) (-1) 1 100/(1-(-1)) := by
  apply meanBracket (by norm_num <;> positivity)
  have hp (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) : 0 < 4-x^2 := by nlinarith [hx.1,hx.2]
  apply increasingBounds (by norm_num) (by decide)
  · have hc : ContinuousOn (fun x : ℝ => x+1) (Set.Icc (-1) 1) :=
      continuousOn_id.add continuousOn_const
    have hd : ContinuousOn (fun x : ℝ => Real.sqrt (4-x^2)) (Set.Icc (-1) 1) := by fun_prop
    apply hc.div hd
    exact fun x hx => (Real.sqrt_pos.mpr (hp x hx)).ne'
  · intro x hx y hy h
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr (hp x hx)) (Real.sqrt_pos.mpr (hp y hy))).2
    have h1 : 0 ≤ x+1 := by linarith [hx.1]
    have h2 : 0 ≤ y+1 := by linarith [hy.1]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (hp y hy).le,Real.sq_sqrt (hp x hx).le]
    have he : 0 ≤ 2*x*y + 5*x + 5*y + 8 := by nlinarith [mul_nonneg h1 h2,hx.1,hy.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) he]

theorem exercise120 (n : ℕ) (hn : 0 < n) : leftSum (fun x => x^2-4) 0 2 n/2 = -8/3-2/n+2/(3*(n:ℝ)^2) := by
  have hr := rightPolynomial (fun x => x^2-4) 0 2 n 0 0 (8/(n:ℝ)^3) 0 (-8/n) (by intro; unfold mesh; ring)
  have hg := endpointGap (fun x => x^2-4) 0 2 hn
  rw [hr] at hg
  have hp : (n:ℝ) ≠ 0 := by positivity
  field_simp at hg ⊢
  linarith

theorem exercise121 (n : ℕ) (hn : 0 < n) : leftSum (fun x => x*Real.exp (x^2)) 0 2 n/2 ≤ average (fun x => x*Real.exp (x^2)) 0 2 := by
  unfold average
  rw [sub_zero]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply exercise53 (by norm_num) hn (by fun_prop)
  intro x hx y hy h
  exact mul_le_mul h (Real.exp_le_exp.mpr (by nlinarith [hx.1])) (Real.exp_pos _).le hy.1

theorem exercise122 (n : ℕ) (hn : 0 < n) : average (fun x => (1/2:ℝ)^x) 0 4 ≤ leftSum (fun x => (1/2:ℝ)^x) 0 4 n/4 := by
  unfold average
  rw [sub_zero]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply exercise54 (by norm_num) hn (by fun_prop (disch := norm_num))
  intro x _ y _ h
  exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h

theorem exercise123 : Tendsto (fun n => leftSum (fun x => x*Real.sin (x^2)) (-π) 0 n/π) atTop (𝓝 ((Real.cos (π^2)-1)/(2*π))) := by
  have h := leftLimit (f:=fun x : ℝ => x*Real.sin (x^2)) (a:=-π) (b:=0) (by linarith [Real.pi_pos]) (by fun_prop)
  have hi : (∫ x in -π..0, x*Real.sin (x^2)) = -Real.cos ((0:ℝ)^2)/2 - -Real.cos ((-π)^2)/2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t : ℝ => -Real.cos (t^2)/2)
    · intro t _; apply (((hasDerivAt_pow 2 t).cos.neg).div_const 2).congr_deriv; ring
    · apply Continuous.intervalIntegrable; fun_prop
  rw [hi] at h
  convert h.div_const π using 2
  norm_num <;> ring

theorem exercise124 : (∫ t in (0:ℝ)..2*π, Real.sin t ^ 2) + (∫ t in (0:ℝ)..2*π, Real.cos t ^ 2) = 2*π ∧ (∫ t in (0:ℝ)..2*π, Real.sin t ^ 2) = (∫ t in (0:ℝ)..2*π, Real.cos t ^ 2) := by
  rw [integral_sin_sq,integral_cos_sq,Real.sin_two_pi,Real.sin_zero]
  constructor <;> ring

theorem exercise125 : (∫ t in -(π/4)..π/4, 1/Real.cos t ^ 2) -
    (∫ t in -(π/4)..π/4, Real.tan t ^ 2) = π/2 := by
  have hp (x : ℝ) (hx : x ∈ Set.Icc (-(π/4)) (π/4)) : Real.cos x ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1,Real.pi_pos],by linarith [hx.2,Real.pi_pos]⟩).ne'
  have hab : -(π/4) ≤ π/4 := by linarith [Real.pi_pos]
  have hc : ContinuousOn (fun t => Real.tan t ^ 2) (Set.Icc (-(π/4)) (π/4)) := by
    intro x hx
    exact ((Real.hasDerivAt_tan (hp x hx)).continuousAt.pow 2).continuousWithinAt
  have e : (∫ t in -(π/4)..π/4, 1/Real.cos t ^ 2) =
      ∫ t in -(π/4)..π/4, Real.tan t ^ 2 + 1 := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hab]
    intro x hx
    have h := hp x hx
    change 1/Real.cos x ^ 2 = Real.tan x ^ 2 + 1
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq x]
  rw [e,intervalIntegral.integral_add (law1 hab hc) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem exercise126 : average (fun x => Real.sin x ^ 2) 0 (2*π) = 1/2 ∧ average (fun x => Real.sin x ^ 2) 0 π = 1/2 := by
  unfold average
  rw [integral_sin_sq,integral_sin_sq,Real.sin_two_pi,Real.sin_zero,Real.sin_pi]
  constructor <;> field_simp <;> ring

theorem exercise127 : average (fun x => Real.cos x ^ 2) 0 (2*π) = 1/2 ∧ average (fun x => Real.cos x ^ 2) 0 π = 1/2 := by
  unfold average
  rw [integral_cos_sq,integral_cos_sq,Real.sin_two_pi,Real.sin_zero,Real.sin_pi]
  constructor <;> field_simp <;> ring

/-- Factored difference p - ℓ after the two intersections are known. -/
theorem exercise128 (a b c d k : ℝ) (h : k < 0) (ha : a ≤ c) (hc : c < d) (hb : d ≤ b) :
    (∀ x : ℝ, k*(x-a)*(x-b) = 0 ↔ x = a ∨ x = b) ∧
    0 < (∫ x in c..d, k*(x-a)*(x-b)) := by
  constructor
  · intro x
    simp [mul_eq_zero,h.ne,sub_eq_zero]
  · have hh := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f:=fun _ => (0:ℝ)) (g:=fun x => k*(x-a)*(x-b)) hc continuousOn_const (by fun_prop)
      (by
        intro x hx
        exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg h.le (by linarith [hx.1])) (by linarith [hx.2]))
      ⟨(c+d)/2,⟨by linarith,by linarith⟩,mul_pos_of_neg_of_neg
        (mul_neg_of_neg_of_pos h (by linarith)) (by linarith)⟩
    simpa using hh

/-- A downward parabola is nonnegative exactly between its two roots. -/
theorem exercise129 (k a b x : ℝ) (hk : k < 0) (hab : a ≤ b) :
    0 ≤ k*(x-a)*(x-b) ↔ x ∈ Set.Icc a b := by
  constructor
  · intro h
    constructor
    · by_contra! h1
      exact (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hk (sub_neg.mpr h1))
        (show x-b < 0 by linarith)).not_ge h
    · by_contra! h1
      exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hk (show 0 < x-a by linarith))
        (sub_pos.mpr h1)).not_ge h
  · intro h
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hk.le
      (sub_nonneg.mpr h.1)) (sub_nonpos.mpr h.2)

theorem exercise130 (f : ℝ → ℝ) (a : ℕ → ℝ) (n : ℕ) (ha : a 0 ≤ a n)
    (hi : ∀ i < n, IntervalIntegrable f volume (a i) (a (i+1))) :
    (∑ i ∈ Finset.range n, ∫ t in a i..a (i+1), f t) = (∫ t in a 0..a n, f t) ∧
    |∫ t in a 0..a n, f t| ≤ (∫ t in a 0..a n, |f t|) :=
  ⟨intervalIntegral.sum_integral_adjacent_intervals hi,intervalIntegral.abs_integral_le_integral_abs ha⟩

theorem exercise131 {f g : ℝ → ℝ} {a b : ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ c d, a ≤ c → c < d → d ≤ b → (∫ x in c..d, f x) ≤ ∫ x in c..d, g x)
    (hab : a < b) (x : ℝ) (hx : a ≤ x) (hy : x ≤ b) : f x ≤ g x := by
  by_contra! he
  obtain ⟨u,v,⟨hu,hv⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (show {y | g y < f y} ∈ 𝓝 x from (isOpen_lt hg hf).mem_nhds he)
  let c := max a ((u+x)/2)
  let d := min b ((x+v)/2)
  have hc : c ≤ x := max_le hx (by linarith)
  have hd : x ≤ d := le_min hy (by linarith)
  have hcd : c < d := max_lt (lt_min hab (by linarith)) (lt_min (by linarith) (by linarith))
  have hdv : d < v := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have huc : u < c := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hcd hg.continuousOn hf.continuousOn
    (fun y hy' => le_of_lt (hs (show y ∈ Set.Ioo u v from ⟨huc.trans hy'.1,hy'.2.trans_lt hdv⟩)))
    ⟨x,⟨hc,hd⟩,he⟩
  exact hi.not_ge (h c d (le_max_left _ _) hcd (min_le_left _ _))

theorem exercise132 (f : ℝ → ℝ) (a b c : ℝ) (h : a < c) (k : c < b)
    (hi : IntervalIntegrable f volume a b) (hj : IntervalIntegrable f volume b c)
    (ha : average f a b = 1) (hb : average f b c = 1) : average f a c = 1 := by
  unfold average at *
  rw [div_eq_iff (by linarith : b-a ≠ 0)] at ha
  rw [div_eq_iff (by linarith : c-b ≠ 0)] at hb
  rw [div_eq_iff (by linarith : c-a ≠ 0)]
  linarith [intervalIntegral.integral_add_adjacent_intervals hi hj]

theorem exercise133 (f : ℝ → ℝ) (a : ℕ → ℝ) (n : ℕ) (ha : StrictMono a) (hn : 0 < n)
    (hi : ∀ i < n, IntervalIntegrable f volume (a i) (a (i+1)))
    (h : ∀ i < n, average f (a i) (a (i+1)) = 1) : average f (a 0) (a n) = 1 := by
  unfold average at *
  rw [div_eq_iff (sub_ne_zero.mpr (ha hn).ne'),one_mul,
    ← intervalIntegral.sum_integral_adjacent_intervals hi,← Finset.sum_range_sub a n]
  apply Finset.sum_congr rfl
  intro i hi'
  have e := h i (Finset.mem_range.mp hi')
  rw [div_eq_iff (sub_ne_zero.mpr (ha (Nat.lt_succ_self i)).ne'),one_mul] at e
  exact e

theorem exercise134 (f : ℝ → ℝ) (n : ℕ)
    (hi : ∀ i : ℕ, i < n → IntervalIntegrable f volume i (↑(i+1:ℕ)))
    (h : ∀ i : ℕ, i < n → (∫ x in (i:ℝ)..(↑(i+1:ℕ)), f x) = ((i:ℝ)+1)) :
    (∫ x in (0:ℝ)..n, f x) = (n:ℝ)*(n+1)/2 := by
  have he := intervalIntegral.sum_integral_adjacent_intervals (a:=fun i => (i:ℝ)) hi
  rw [Nat.cast_zero] at he
  rw [← he,← sumLinear]
  exact Finset.sum_congr rfl (fun i hi' => h i (Finset.mem_range.mp hi'))

theorem exercise135 (f : ℝ → ℝ) (n : ℕ)
    (hi : ∀ i : ℕ, i < n → IntervalIntegrable f volume i (↑(i+1:ℕ)))
    (h : ∀ i : ℕ, i < n → (∫ x in (i:ℝ)..(↑(i+1:ℕ)), f x) = ((i:ℝ)+1)^2) :
    (∫ x in (0:ℝ)..n, f x) = (n:ℝ)*(n+1)*(2*n+1)/6 := by
  have he := intervalIntegral.sum_integral_adjacent_intervals (a:=fun i => (i:ℝ)) hi
  rw [Nat.cast_zero] at he
  rw [← he,← sumSquares]
  exact Finset.sum_congr rfl (fun i hi' => h i (Finset.mem_range.mp hi'))

theorem exercise136 : leftSum (fun x => x^2) 0 1 10 = 0.285 ∧ rightSum (fun x => x^2) 0 1 10 = 0.385 ∧ |((0.285:ℝ)+0.385)/2-1/3| = 1/600 := by
  norm_num [leftSum,rightSum,tagged,expand10,node,mesh]

theorem exercise137 : leftSum (fun x => 4-x^2) 1 2 10 = 1.815 ∧ rightSum (fun x => 4-x^2) 1 2 10 = 1.515 ∧ |((1.815:ℝ)+1.515)/2-5/3| = 1/600 := by
  norm_num [leftSum,rightSum,tagged,expand10,node,mesh]

theorem exercise138 : (∫ t in (1:ℝ)..5, Real.sqrt (1+t^4)) = ∫ u in (1:ℝ)..5, Real.sqrt (1+u^4) := by
  rfl

theorem exercise139 : leftSum (fun t => t) 0 1 1 = 0 ∧ rightSum (fun t => t) 0 1 1 = 1 ∧ (∫ t in (0:ℝ)..1, t) = (0+1)/2 := by
  norm_num [leftSum,rightSum,tagged,expand1,node,mesh,integral_id]

theorem exercise140 : tagged (fun t => t) 0 1 1 (fun _ => 1/2) = ∫ t in (0:ℝ)..1, t := by
  norm_num [tagged,expand1,mesh,integral_id]

theorem exercise141 (a : ℝ) : (∫ t in a..a+1, Real.sin (2*π*t)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left Real.sin (by positivity : 2*π ≠ 0),
    integral_sin,mul_add,mul_one,Real.cos_add_two_pi,sub_self,smul_zero]

theorem exercise142 (f : ℝ → ℝ) (hp : Function.Periodic f 1) (ho : ∀ t, f (-t) = -f t) :
    (∫ t in (0:ℝ)..1, f t) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1) f 1
  have he (t : ℝ) : f (1-t) = -f t := by rw [sub_eq_neg_add,hp (-t),ho]
  simp only [he,intervalIntegral.integral_neg,sub_self,sub_zero] at h
  linarith

theorem exercise143 (f : ℝ → ℝ) (hp : Function.Periodic f 1) (a A : ℝ)
    (h : (∫ x in (0:ℝ)..1, f x) = A) : (∫ x in a..1+a, f x) = A := by
  rw [add_comm,hp.intervalIntegral_add_eq a 0,zero_add,h]

/-- Centering an interval removes the first loss term. Matching its length
to the distance between the roots removes the second loss term. -/
theorem exercise129Optimal (k a b c d : ℝ) (hk : k < 0) (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ x in c..d, k*(x-a)*(x-b)) ≤ ∫ x in a..b, k*(x-a)*(x-b) := by
  have formula (u v : ℝ) := integrateCubic (fun x => k*(x-a)*(x-b))
    0 k (-k*(a+b)) (k*a*b) u v (by intro x; ring)
  rw [formula,formula]
  have hw : 0 ≤ b-a := sub_nonneg.mpr hab
  have hl : 0 ≤ d-c := sub_nonneg.mpr hcd
  have hp := neg_pos.mpr hk
  apply sub_nonneg.mp
  convert (show 0 ≤ (-k)*(d-c)*(c+d-a-b)^2/4 +
      (-k)*((d-c)-(b-a))^2*((d-c)+2*(b-a))/12 by positivity) using 1
  <;> ring

theorem exercise129Vertex (k a b : ℝ) (hk : k < 0) :
    -(-k*(a+b))/(2*k) = (a+b)/2 := by
  have := hk.ne
  field_simp
  <;> ring

end PhysicsDegree.Integration.Sums
end
