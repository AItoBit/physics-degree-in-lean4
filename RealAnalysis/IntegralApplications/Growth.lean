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
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Filter Topology
open scoped Real
noncomputable section
namespace PhysicsDegree.IntegralApplications.Growth

open Real

def model (initial rate time : ℝ) : ℝ := initial * exp (rate*time)

def arrival (initial target rate : ℝ) : ℝ := log (target/initial) / rate

theorem solve (a b k : ℝ) (ha : 0 < a) (hb : 0 < b) (hk : k ≠ 0) :
    model a k (arrival a b k) = b := by
  unfold model arrival
  rw [show k*(log (b/a)/k) = log (b/a) by field_simp, Real.exp_log (div_pos hb ha)]
  field_simp

theorem uniqueTime (a b k t : ℝ) (ha : 0 < a) (hb : 0 < b) (hk : k ≠ 0) :
    model a k t = b ↔ t = arrival a b k := by
  constructor
  · intro h
    have e : exp (k*t) = b/a := (eq_div_iff ha.ne').mpr (by rw [mul_comm]; exact h)
    unfold arrival
    rw [← e,Real.log_exp]
    field_simp
  · rintro rfl
    exact solve a b k ha hb hk

theorem modelDerivative (a k t : ℝ) :
    HasDerivAt (model a k) (k*model a k t) t := by
  unfold model
  apply (((hasDerivAt_id' t).const_mul k).exp.const_mul a).congr_deriv
  ring

theorem example42 :
    model 200 0.02 300 = 200*exp 6 ∧ model 200 0.02 (log 500/0.02) = 100000 := by
  constructor
  · norm_num [model]
  · simpa only [arrival,show (100000:ℝ)/200 = 500 by norm_num] using
      solve 200 100000 0.02 (by norm_num) (by norm_num) (by norm_num)

theorem checkpoint42 :
    model 500 0.05 240 = 500*exp 12 ∧ model 500 0.05 (log 200000/0.05) = 100000000 := by
  constructor
  · norm_num [model]
  · simpa only [arrival,show (100000000:ℝ)/500 = 200000 by norm_num] using
      solve 500 100000000 0.05 (by norm_num) (by norm_num) (by norm_num)

theorem presentValue (b k t : ℝ) : model (b*exp (-(k*t))) k t = b := by
  rw [model,mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

theorem example43 :
    model (1000000*exp (-(0.05*40))) 0.05 40 = 1000000 ∧
    model (1000000*exp (-(0.06*40))) 0.06 40 = 1000000 :=
  ⟨presentValue _ _ _,presentValue _ _ _⟩

theorem checkpoint43 :
    model (1000000*exp (-(0.05*30))) 0.05 30 = 1000000 ∧
    model (1000000*exp (-(0.06*30))) 0.06 30 = 1000000 :=
  ⟨presentValue _ _ _,presentValue _ _ _⟩

theorem exercise348 (c : ℝ) (hc : 0 < c) (t : ℝ) :
    exp (c*t) = 2 ↔ t = log 2 / c := by
  simpa [model,arrival] using uniqueTime 1 2 c t one_pos (by norm_num) hc.ne'

theorem exercise348Counterexample : exp (1*(log 2/log 1)) ≠ 2 := by norm_num

theorem exercise349 : (500:ℝ)*exp 0.025 < 500*1.03 := by
  have h := Real.add_one_le_exp (-0.025)
  rw [Real.exp_neg] at h
  have h' := (le_inv_comm₀ (by norm_num : (0:ℝ) < -0.025+1) (Real.exp_pos _)).mp h
  linarith

theorem exercise350 :
    5+50*log (95/65) < 50*log (75/45) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (95/65)/(75/45))
  rw [Real.log_div (by norm_num) (by norm_num)] at h
  linarith

theorem exercise351 (t : ℝ) (ht : 0 < t) (k : ℝ) :
    exp (k*t) = 1/2 ↔ k = log (1/2)/t := by
  rw [mul_comm]
  simpa [model,arrival] using uniqueTime 1 (1/2) t k one_pos (by norm_num) ht.ne'

theorem example44 (t : ℝ) :
    model 500 (log 2/6) t = 10000 ↔ t = arrival 500 (10000) (log 2/6) := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have q := Real.log_pos (by norm_num : (1:ℝ) < 10)
  have r := Real.log_neg (by norm_num : (0:ℝ) < 2/5) (by norm_num)
  exact uniqueTime _ _ _ _ (by norm_num) (by norm_num) (by linarith)

theorem checkpoint44 (t : ℝ) :
    model 500 (log 2/9) t = 10000 ↔ t = arrival 500 (10000) (log 2/9) := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have q := Real.log_pos (by norm_num : (1:ℝ) < 10)
  have r := Real.log_neg (by norm_num : (0:ℝ) < 2/5) (by norm_num)
  exact uniqueTime _ _ _ _ (by norm_num) (by norm_num) (by linarith)

theorem example46 (t : ℝ) :
    model 100 (-(log 2/5730)) t = 10 ↔ t = arrival 100 (10) (-(log 2/5730)) := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have q := Real.log_pos (by norm_num : (1:ℝ) < 10)
  have r := Real.log_neg (by norm_num : (0:ℝ) < 2/5) (by norm_num)
  exact uniqueTime _ _ _ _ (by norm_num) (by norm_num) (by linarith)

theorem checkpoint46 (t : ℝ) :
    model 100 (-(log 2/5730)) t = 20 ↔ t = arrival 100 (20) (-(log 2/5730)) := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have q := Real.log_pos (by norm_num : (1:ℝ) < 10)
  have r := Real.log_neg (by norm_num : (0:ℝ) < 2/5) (by norm_num)
  exact uniqueTime _ _ _ _ (by norm_num) (by norm_num) (by linarith)

theorem exercise352 (t : ℝ) :
    model 1 (log 2/3) t = 10 ↔ t = arrival 1 (10) (log 2/3) := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have q := Real.log_pos (by norm_num : (1:ℝ) < 10)
  have r := Real.log_neg (by norm_num : (0:ℝ) < 2/5) (by norm_num)
  exact uniqueTime _ _ _ _ (by norm_num) (by norm_num) (by linarith)

theorem exercise353 (t : ℝ) :
    model 1 (log 10/10) t = 100 ↔ t = arrival 1 (100) (log 10/10) := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have q := Real.log_pos (by norm_num : (1:ℝ) < 10)
  have r := Real.log_neg (by norm_num : (0:ℝ) < 2/5) (by norm_num)
  exact uniqueTime _ _ _ _ (by norm_num) (by norm_num) (by linarith)

theorem exercise354 (t : ℝ) :
    model 1 (-(log 2/5730)) t = 1/5 ↔ t = arrival 1 (1/5) (-(log 2/5730)) := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have q := Real.log_pos (by norm_num : (1:ℝ) < 10)
  have r := Real.log_neg (by norm_num : (0:ℝ) < 2/5) (by norm_num)
  exact uniqueTime _ _ _ _ (by norm_num) (by norm_num) (by linarith)

theorem exercise355 (t : ℝ) :
    model 1 (-(log 2/5730)) t = 0.9 ↔ t = arrival 1 (0.9) (-(log 2/5730)) := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have q := Real.log_pos (by norm_num : (1:ℝ) < 10)
  have r := Real.log_neg (by norm_num : (0:ℝ) < 2/5) (by norm_num)
  exact uniqueTime _ _ _ _ (by norm_num) (by norm_num) (by linarith)

theorem exercise356 (t : ℝ) :
    model 5 (log 2/20) t = 8 ↔ t = arrival 5 (8) (log 2/20) := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have q := Real.log_pos (by norm_num : (1:ℝ) < 10)
  have r := Real.log_neg (by norm_num : (0:ℝ) < 2/5) (by norm_num)
  exact uniqueTime _ _ _ _ (by norm_num) (by norm_num) (by linarith)

theorem exercise358 (t : ℝ) :
    model 250 (-0.02) t = 1 ↔ t = arrival 250 (1) (-0.02) := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have q := Real.log_pos (by norm_num : (1:ℝ) < 10)
  have r := Real.log_neg (by norm_num : (0:ℝ) < 2/5) (by norm_num)
  exact uniqueTime _ _ _ _ (by norm_num) (by norm_num) (by linarith)

theorem exercise359 (t : ℝ) :
    model 100 (log (2/5)/3) t = 20 ↔ t = arrival 100 (20) (log (2/5)/3) := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have q := Real.log_pos (by norm_num : (1:ℝ) < 10)
  have r := Real.log_neg (by norm_num : (0:ℝ) < 2/5) (by norm_num)
  exact uniqueTime _ _ _ _ (by norm_num) (by norm_num) (by linarith)

theorem exercise368 (t : ℝ) :
    model 1 (-(log 2/5730)) t = 0.00000001 ↔ t = arrival 1 (0.00000001) (-(log 2/5730)) := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have q := Real.log_pos (by norm_num : (1:ℝ) < 10)
  have r := Real.log_neg (by norm_num : (0:ℝ) < 2/5) (by norm_num)
  exact uniqueTime _ _ _ _ (by norm_num) (by norm_num) (by linarith)

theorem exercise369 (t : ℝ) :
    model 10000 (-(log 2/24000)) t = 10 ↔ t = arrival 10000 (10) (-(log 2/24000)) := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have q := Real.log_pos (by norm_num : (1:ℝ) < 10)
  have r := Real.log_neg (by norm_num : (0:ℝ) < 2/5) (by norm_num)
  exact uniqueTime _ _ _ _ (by norm_num) (by norm_num) (by linarith)

theorem exercise373 (t : ℝ) :
    model 2686 (0.01604) t = 10000 ↔ t = arrival 2686 (10000) (0.01604) := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have q := Real.log_pos (by norm_num : (1:ℝ) < 10)
  have r := Real.log_neg (by norm_num : (0:ℝ) < 2/5) (by norm_num)
  exact uniqueTime _ _ _ _ (by norm_num) (by norm_num) (by linarith)

theorem example46Remaining : model 100 (-(log 2/5730)) 50 = 100*exp (-5*log 2/573) := by
  unfold model
  ring_nf

theorem checkpoint46Remaining : model 100 (-(log 2/5730)) 500 = 100*exp (-50*log 2/573) := by
  unfold model
  ring_nf

def temperature (ambient initial k t : ℝ) := ambient + model (initial-ambient) k t

theorem cooling (a b c k t : ℝ) (hb : a < b) (hc : a < c) (hk : k ≠ 0) :
    temperature a b k t = c ↔ t = arrival (b-a) (c-a) k := by
  unfold temperature
  rw [← uniqueTime _ _ _ _ (sub_pos.mpr hb) (sub_pos.mpr hc) hk]
  constructor <;> intro h <;> linarith

theorem example45 (t : ℝ) :
    (temperature 70 200 (log (11/13)/2) t = 180 ↔ t = arrival (200-70) (180-70) (log (11/13)/2)) ∧
    (temperature 70 200 (log (11/13)/2) t = 175 ↔ t = arrival (200-70) (175-70) (log (11/13)/2)) ∧
    (temperature 70 200 (log (11/13)/2) t = 155 ↔ t = arrival (200-70) (155-70) (log (11/13)/2)) := by
  have h : (log (11/13)/2 : ℝ) ≠ 0 := by exact div_ne_zero (Real.log_neg (by norm_num) (by norm_num)).ne (by norm_num)
  exact ⟨cooling _ _ _ _ _ (by norm_num) (by norm_num) h,cooling _ _ _ _ _ (by norm_num) (by norm_num) h,cooling _ _ _ _ _ (by norm_num) (by norm_num) h⟩

theorem checkpoint45 (t : ℝ) :
    (temperature 75 200 (log (22/25)/2) t = 185 ↔ t = arrival (200-75) (185-75) (log (22/25)/2)) ∧
    (temperature 75 200 (log (22/25)/2) t = 175 ↔ t = arrival (200-75) (175-75) (log (22/25)/2)) ∧
    (temperature 75 200 (log (22/25)/2) t = 155 ↔ t = arrival (200-75) (155-75) (log (22/25)/2)) := by
  have h : (log (22/25)/2 : ℝ) ≠ 0 := by exact div_ne_zero (Real.log_neg (by norm_num) (by norm_num)).ne (by norm_num)
  exact ⟨cooling _ _ _ _ _ (by norm_num) (by norm_num) h,cooling _ _ _ _ _ (by norm_num) (by norm_num) h,cooling _ _ _ _ _ (by norm_num) (by norm_num) h⟩

theorem exercise350Room (t : ℝ) :
    (temperature 25 100 (-0.02) t = 70 ↔ t = arrival (100-25) (70-25) (-0.02)) := by
  have h : (-0.02 : ℝ) ≠ 0 := by norm_num
  exact cooling _ _ _ _ _ (by norm_num) (by norm_num) h

theorem exercise350Cold (t : ℝ) :
    (temperature 5 100 (-0.02) t = 70 ↔ t = arrival (100-5) (70-5) (-0.02)) := by
  have h : (-0.02 : ℝ) ≠ 0 := by norm_num
  exact cooling _ _ _ _ _ (by norm_num) (by norm_num) h

theorem exercise457 (t : ℝ) :
    (temperature 45 98 (-0.00824) t = 78 ↔ t = arrival (98-45) (78-45) (-0.00824)) := by
  have h : (-0.00824 : ℝ) ≠ 0 := by norm_num
  exact cooling _ _ _ _ _ (by norm_num) (by norm_num) h

theorem exercise357 (t : ℝ) :
    model 8 0.01 t = model 6 0.014 t ↔ t = log (8/6)/0.004 := by
  have h : exp (0.004*t) = 8/6 ↔ t = log (8/6)/0.004 := by
    simpa [model,arrival] using uniqueTime 1 (8/6) 0.004 t one_pos (by norm_num) (by norm_num)
  rw [← h,model,model,show (0.014:ℝ)*t = 0.004*t+0.01*t by ring,Real.exp_add,← mul_assoc]
  constructor
  · intro k
    have e : (8 - 6*exp (0.004*t))*exp (0.01*t) = 0 := by rw [sub_mul, k, sub_self]
    have z := (mul_eq_zero.mp e).resolve_right (Real.exp_pos _).ne'
    linarith
  · intro k
    rw [k]
    ring

theorem exercise360 (p k : ℝ) (a : model p k 3 = 1000) (b : model p k 4 = 3000) :
    p = 1000/27 := by
  unfold model at a b
  rw [show k*4 = k*3+k by ring,Real.exp_add,← mul_assoc,a] at b
  have he : exp k = 3 := by linarith
  rw [show k*3 = k+k+k by ring,Real.exp_add,Real.exp_add,he] at a
  linarith

theorem exercise361 (p k : ℝ) (a : model p k 4 = 100) (b : model p k 8 = 10) :
    model p k 12 = 1 := by
  unfold model at *
  rw [show k*12 = k*8+k*4 by ring,Real.exp_add,← mul_assoc,b]
  rw [show k*8 = k*4+k*4 by ring,Real.exp_add,← mul_assoc,a] at b
  linarith

theorem exercise362 : (1.075:ℝ) < exp 0.0725 := by
  have h := Real.add_one_le_exp (0.0725/32)
  have e : exp (0.0725/32)^32 = exp 0.0725 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [← e]
  exact lt_of_lt_of_le (by norm_num : (1.075:ℝ) < (0.0725/32+1)^32)
    (pow_le_pow_left₀ (by norm_num) h 32)

theorem exercise363 : exp (log 1.09) = 1.09 := Real.exp_log (by norm_num)

def balance (n : ℕ) : ℝ := 6250-1250*(1.08:ℝ)^n

theorem exercise364Schedule : balance 0 = 5000 ∧ ∀ n, balance (n+1) = 1.08*balance n-500 := by
  constructor
  · norm_num [balance]
  · intro n
    simp only [balance,pow_succ]
    ring

theorem exercise364 (n : ℕ) : 0 ≤ balance n ↔ n ≤ 20 := by
  unfold balance
  constructor
  · intro h
    by_contra hn
    have hu : (1.08:ℝ)^21 ≤ 1.08^n := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at hu
    linarith
  · intro hn
    have hu : (1.08:ℝ)^n ≤ 1.08^20 := pow_le_pow_right₀ (by norm_num) hn
    norm_num at hu
    linarith

theorem exercise365 : model (50000*exp (-(0.1*20))) 0.1 20 = 50000 := presentValue _ _ _

theorem exercise366 (k : ℝ) (h : temperature 70 165 k 10 = 155) :
    temperature 70 165 k 20 = 70+85^2/95 := by
  unfold temperature model at *
  rw [show k*20 = k*10+k*10 by ring,Real.exp_add]
  have e : exp (k*10) = 85/95 := by linarith
  rw [e]
  norm_num

theorem exercise367 (t : ℝ) :
    (temperature 44 1 (log (32/43)/2) 2 = 12) ∧
    (temperature 44 1 (log (32/43)/2) t = 33 ↔ t = log (11/43)/(log (32/43)/2)) := by
  unfold temperature model
  have hn := Real.log_neg (by norm_num : (0:ℝ)<32/43) (by norm_num)
  constructor
  · rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.exp_log (by norm_num)]
    norm_num
  · have h := uniqueTime 1 (11/43) (log (32/43)/2) t one_pos (by norm_num) (by linarith)
    simp only [model,arrival,one_mul,div_one] at h
    rw [← h]
    constructor <;> intro e <;> linarith

theorem exercise368Age : arrival 1 0.00000001 (-(log 2/5730)) < 65000000 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
  rw [one_div,Real.log_inv] at h
  have k := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)
  have z : log 0.00000001 = -(8*log 10) := by
    rw [show (0.00000001:ℝ) = (10^8)⁻¹ by norm_num,Real.log_inv,Real.log_pow]
    norm_num
  unfold arrival
  rw [div_one,z,div_lt_iff_of_neg (by linarith)]
  linarith

theorem increasingModel (a k : ℝ) (ha : 0 < a) (hk : 0 < k) : StrictMono (model a k) :=
  fun _ _ h => mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h hk)) ha

theorem successiveRates (a k : ℝ) (ha : 0 < a) (hk : 0 < k) :
    deriv (model a k) = model (k*a) k ∧
    deriv (deriv (model a k)) = model (k*(k*a)) k ∧
    StrictMono (deriv (model a k)) ∧ StrictMono (deriv (deriv (model a k))) := by
  have e (b : ℝ) : deriv (model b k) = model (k*b) k := by
    funext x
    rw [(modelDerivative b k x).deriv,model,model,mul_assoc]
  rw [e,e]
  exact ⟨rfl,rfl,increasingModel _ _ (by positivity) hk,increasingModel _ _ (by positivity) hk⟩

theorem exercise370 : StrictMono (model 2686 0.01604) :=
  increasingModel _ _ (by norm_num) (by norm_num)

theorem exercise371 :
    deriv (model 2686 0.01604) = model (0.01604*2686) 0.01604 ∧
    StrictMono (deriv (model 2686 0.01604)) ∧
    ∀ t, ∃ u, deriv (model 2686 0.01604) t < deriv (model 2686 0.01604) u := by
  obtain ⟨h,_,p,_⟩ := successiveRates 2686 0.01604 (by norm_num) (by norm_num)
  exact ⟨h,p,fun t => ⟨t+1,p (by linarith)⟩⟩

theorem exercise372 :
    deriv (deriv (model 2686 0.01604)) = model (0.01604*(0.01604*2686)) 0.01604 ∧
    StrictMono (deriv (deriv (model 2686 0.01604))) := by
  obtain ⟨_,h,_,p⟩ := successiveRates 2686 0.01604 (by norm_num) (by norm_num)
  exact ⟨h,p⟩

theorem exercise374 : StrictMono (model 35.26 0.06407) :=
  increasingModel _ _ (by norm_num) (by norm_num)

theorem exercise375 :
    deriv (model 35.26 0.06407) = model (0.06407*35.26) 0.06407 ∧
    StrictMono (deriv (model 35.26 0.06407)) ∧
    ∀ t, ∃ u, deriv (model 35.26 0.06407) t < deriv (model 35.26 0.06407) u := by
  obtain ⟨h,_,p,_⟩ := successiveRates 35.26 0.06407 (by norm_num) (by norm_num)
  exact ⟨h,p,fun t => ⟨t+1,p (by linarith)⟩⟩

theorem exercise376 :
    deriv (deriv (model 35.26 0.06407)) = model (0.06407*(0.06407*35.26)) 0.06407 ∧
    StrictMono (deriv (deriv (model 35.26 0.06407))) := by
  obtain ⟨_,h,_,p⟩ := successiveRates 35.26 0.06407 (by norm_num) (by norm_num)
  exact ⟨h,p⟩

theorem exercise458 (x : ℝ) :
    HasDerivAt (fun t : ℝ => 40.71+(1.224:ℝ)^t) (1.224^x*log 1.224) x ∧
    HasDerivAt (fun t : ℝ => (1.224:ℝ)^t*log 1.224) (1.224^x*log 1.224^2) x := by
  have hd : HasDerivAt (fun t : ℝ => (1.224:ℝ)^t) (1.224^x*log 1.224) x := by
    simp_rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<1.224)]
    apply ((hasDerivAt_id' x).const_mul (log 1.224)).exp.congr_deriv
    ring
  refine ⟨hd.const_add _,?_⟩
  apply (hd.mul_const _).congr_deriv
  ring

end PhysicsDegree.IntegralApplications.Growth
end
