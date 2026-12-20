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
import IntegralApplications.Areas

open Filter Topology
open scoped Real
noncomputable section
namespace PhysicsDegree.IntegralApplications.Review

open Real Set

/-- A vertical cylinder of unit weight per unit height with outlet at height 2. -/
theorem exercise435 : (∫ x : ℝ in 0..1, 2-x) ≠ (∫ x : ℝ in 0..2, 2-x)/2 := by
  have e (b : ℝ) : (∫ x : ℝ in 0..b, 2-x) = 2*b-b^2/2 := by
    rw [intervalIntegral.integral_sub ((show Continuous (fun _ : ℝ => (2:ℝ)) from continuous_const).intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul,integral_id]
    ring
  rw [e,e]
  norm_num

theorem exercise436 (a b F : ℝ) : (∫ _x in a..b, F) = F*(b-a) := by
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]

theorem exercise437 (R r : ℝ) :
    π*(R^2-r^2) = π*R^2-π*r^2 ∧ (0 < r → π*(R^2-r^2) < π*R^2) := by
  rw [mul_sub]
  exact ⟨rfl,fun hr => sub_lt_self _ (by positivity)⟩

theorem exercise438 : exp (-(log 2/360)*360) = 1/2 := by
  rw [show -(log 2/360)*360 = -log 2 by ring,Real.exp_neg,Real.exp_log (by norm_num),one_div]

theorem exercise439Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((4 * (sqrt 3)) * (t - ((t ^ 3) / 27))))
      (4*√3*(1-x^2/9)) x := by
  convert (((hasDerivAt_const x (4 : ℝ)).mul ((hasDerivAt_const x (3 : ℝ)).sqrt (by norm_num))).mul ((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div (hasDerivAt_const x (27 : ℝ)) (by norm_num)))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise439 : (∫ x : ℝ in (-3)..3, 4*√3*(1-x^2/9)) = 16*√3 := by
  have hd : ∀ x ∈ uIcc ((-3):ℝ) (3), HasDerivAt (fun t : ℝ => ((4 * (sqrt 3)) * (t - ((t ^ 3) / 27)))) (4*√3*(1-x^2/9)) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise439Primitive x
  have hc : ContinuousOn (fun x : ℝ => 4*√3*(1-x^2/9)) (uIcc (-3) 3) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

theorem exercise440Primitive (x : ℝ) (hp : 0 < (1 + (4 * x))) :
    HasDerivAt (fun t : ℝ => ((((31 * t) / 2) - ((t ^ 2) / 2)) - (((sqrt (1 + (4 * t))) ^ 3) / 12)))
      (16-((1+√(1+4*x))/2)^2) x := by
  have h2 := hp.ne'
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  convert (((((hasDerivAt_const x (31 : ℝ)).mul (hasDerivAt_id' x)).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)).sub (((hasDerivAt_id' x).pow 2).div (hasDerivAt_const x (2 : ℝ)) (by norm_num))).sub (((((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_const x (4 : ℝ)).mul (hasDerivAt_id' x))).sqrt h2).pow 3).div (hasDerivAt_const x (12 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> nlinarith [congrArg (fun z : ℝ => z*√(1+4*x)) he])

theorem exercise440 : (∫ x : ℝ in 0..12, 16-((1+√(1+4*x))/2)^2) = 171/2 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) (12), HasDerivAt (fun t : ℝ => ((((31 * t) / 2) - ((t ^ 2) / 2)) - (((sqrt (1 + (4 * t))) ^ 3) / 12))) (16-((1+√(1+4*x))/2)^2) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise440Primitive x (by positivity)
  have hc : ContinuousOn (fun x : ℝ => 16-((1+√(1+4*x))/2)^2) (uIcc 0 12) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have he : √(49:ℝ) = 7 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [he]

theorem exercise441Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((3 * (t ^ 3)) - ((t ^ 5) / 5)))
      ((3*x)^2-(x^2)^2) x := by
  convert (((hasDerivAt_const x (3 : ℝ)).mul ((hasDerivAt_id' x).pow 3)).sub (((hasDerivAt_id' x).pow 5).div (hasDerivAt_const x (5 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise441 : (∫ x : ℝ in 0..3, (3*x)^2-(x^2)^2) = 162/5 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) (3), HasDerivAt (fun t : ℝ => ((3 * (t ^ 3)) - ((t ^ 5) / 5))) ((3*x)^2-(x^2)^2) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise441Primitive x
  have hc : ContinuousOn (fun x : ℝ => (3*x)^2-(x^2)^2) (uIcc 0 3) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

theorem exercise442Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((t ^ 4) - ((2 * (t ^ 5)) / 5)))
      (2*x*(2*x^2-x^3)) x := by
  convert (((hasDerivAt_id' x).pow 4).sub (((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).pow 5)).div (hasDerivAt_const x (5 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise442 : (∫ x : ℝ in 0..2, 2*x*(2*x^2-x^3)) = 16/5 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) (2), HasDerivAt (fun t : ℝ => ((t ^ 4) - ((2 * (t ^ 5)) / 5))) (2*x*(2*x^2-x^3)) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise442Primitive x
  have hc : ContinuousOn (fun x : ℝ => 2*x*(2*x^2-x^3)) (uIcc 0 2) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

theorem exercise443AreaPrimitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((t ^ 4) / 4))
      (x^3) x := by
  convert (((hasDerivAt_id' x).pow 4).div (hasDerivAt_const x (4 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise443Area : (∫ x : ℝ in 0..2, x^3) = 4 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) (2), HasDerivAt (fun t : ℝ => ((t ^ 4) / 4)) (x^3) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise443AreaPrimitive x
  have hc : ContinuousOn (fun x : ℝ => x^3) (uIcc 0 2) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

theorem exercise443DisksPrimitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((t ^ 7) / 7))
      ((x^3)^2) x := by
  convert (((hasDerivAt_id' x).pow 7).div (hasDerivAt_const x (7 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise443Disks : (∫ x : ℝ in 0..2, (x^3)^2) = 128/7 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) (2), HasDerivAt (fun t : ℝ => ((t ^ 7) / 7)) ((x^3)^2) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise443DisksPrimitive x
  have hc : ContinuousOn (fun x : ℝ => (x^3)^2) (uIcc 0 2) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

theorem exercise443ShellsPrimitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((2 * (t ^ 5)) / 5))
      (2*x*x^3) x := by
  convert (((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).pow 5)).div (hasDerivAt_const x (5 : ℝ)) (by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise443Shells : (∫ x : ℝ in 0..2, 2*x*x^3) = 64/5 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) (2), HasDerivAt (fun t : ℝ => ((2 * (t ^ 5)) / 5)) (2*x*x^3) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise443ShellsPrimitive x
  have hc : ContinuousOn (fun x : ℝ => 2*x*x^3) (uIcc 0 2) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

theorem exercise444AreaPrimitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((t ^ 2) / 2) - ((t ^ 3) / 3)))
      (x-x^2) x := by
  convert ((((hasDerivAt_id' x).pow 2).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)).sub (((hasDerivAt_id' x).pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise444Area : (∫ x : ℝ in 0..1, x-x^2) = 1/6 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) (1), HasDerivAt (fun t : ℝ => (((t ^ 2) / 2) - ((t ^ 3) / 3))) (x-x^2) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise444AreaPrimitive x
  have hc : ContinuousOn (fun x : ℝ => x-x^2) (uIcc 0 1) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

theorem exercise444DisksPrimitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((t ^ 5) / 5) - ((t ^ 4) / 2)) + ((t ^ 3) / 3)))
      ((x^2-x)^2) x := by
  convert (((((hasDerivAt_id' x).pow 5).div (hasDerivAt_const x (5 : ℝ)) (by norm_num)).sub (((hasDerivAt_id' x).pow 4).div (hasDerivAt_const x (2 : ℝ)) (by norm_num))).add (((hasDerivAt_id' x).pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise444Disks : (∫ x : ℝ in 0..1, (x^2-x)^2) = 1/30 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) (1), HasDerivAt (fun t : ℝ => ((((t ^ 5) / 5) - ((t ^ 4) / 2)) + ((t ^ 3) / 3))) ((x^2-x)^2) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise444DisksPrimitive x
  have hc : ContinuousOn (fun x : ℝ => (x^2-x)^2) (uIcc 0 1) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

theorem exercise444ShellsPrimitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((2 * (t ^ 3)) / 3) - ((t ^ 4) / 2)))
      (2*x*(x-x^2)) x := by
  convert ((((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).pow 3)).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)).sub (((hasDerivAt_id' x).pow 4).div (hasDerivAt_const x (2 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise444Shells : (∫ x : ℝ in 0..1, 2*x*(x-x^2)) = 1/6 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) (1), HasDerivAt (fun t : ℝ => (((2 * (t ^ 3)) / 3) - ((t ^ 4) / 2))) (2*x*(x-x^2)) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise444ShellsPrimitive x
  have hc : ContinuousOn (fun x : ℝ => 2*x*(x-x^2)) (uIcc 0 1) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

theorem exercise446DisksPrimitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((t ^ 2) / 2) - ((t ^ 5) / 5)))
      (x-x^4) x := by
  convert ((((hasDerivAt_id' x).pow 2).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)).sub (((hasDerivAt_id' x).pow 5).div (hasDerivAt_const x (5 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise446Disks : (∫ x : ℝ in 0..1, x-x^4) = 3/10 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) (1), HasDerivAt (fun t : ℝ => (((t ^ 2) / 2) - ((t ^ 5) / 5))) (x-x^4) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise446DisksPrimitive x
  have hc : ContinuousOn (fun x : ℝ => x-x^4) (uIcc 0 1) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

theorem exercise447AreaPrimitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((5 * t) + ((t ^ 2) / 2)) - ((t ^ 3) / 3)))
      (5+x-x^2) x := by
  convert ((((hasDerivAt_const x (5 : ℝ)).mul (hasDerivAt_id' x)).add (((hasDerivAt_id' x).pow 2).div (hasDerivAt_const x (2 : ℝ)) (by norm_num))).sub (((hasDerivAt_id' x).pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise447Area : (∫ x : ℝ in 0..1, 5+x-x^2) = 31/6 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) (1), HasDerivAt (fun t : ℝ => (((5 * t) + ((t ^ 2) / 2)) - ((t ^ 3) / 3))) (5+x-x^2) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise447AreaPrimitive x
  have hc : ContinuousOn (fun x : ℝ => 5+x-x^2) (uIcc 0 1) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

theorem exercise447WashersPrimitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((25 * t) + (5 * (t ^ 2))) + ((t ^ 3) / 3)) - ((t ^ 5) / 5)))
      ((5+x)^2-x^4) x := by
  convert (((((hasDerivAt_const x (25 : ℝ)).mul (hasDerivAt_id' x)).add ((hasDerivAt_const x (5 : ℝ)).mul ((hasDerivAt_id' x).pow 2))).add (((hasDerivAt_id' x).pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num))).sub (((hasDerivAt_id' x).pow 5).div (hasDerivAt_const x (5 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise447Washers : (∫ x : ℝ in 0..1, (5+x)^2-x^4) = 452/15 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) (1), HasDerivAt (fun t : ℝ => ((((25 * t) + (5 * (t ^ 2))) + ((t ^ 3) / 3)) - ((t ^ 5) / 5))) ((5+x)^2-x^4) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise447WashersPrimitive x
  have hc : ContinuousOn (fun x : ℝ => (5+x)^2-x^4) (uIcc 0 1) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

theorem exercise447ShellsPrimitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((5 * (t ^ 2)) + ((2 * (t ^ 3)) / 3)) - ((t ^ 4) / 2)))
      (2*x*(5+x-x^2)) x := by
  convert ((((hasDerivAt_const x (5 : ℝ)).mul ((hasDerivAt_id' x).pow 2)).add (((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).pow 3)).div (hasDerivAt_const x (3 : ℝ)) (by norm_num))).sub (((hasDerivAt_id' x).pow 4).div (hasDerivAt_const x (2 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise447Shells : (∫ x : ℝ in 0..1, 2*x*(5+x-x^2)) = 31/6 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) (1), HasDerivAt (fun t : ℝ => (((5 * (t ^ 2)) + ((2 * (t ^ 3)) / 3)) - ((t ^ 4) / 2))) (2*x*(5+x-x^2)) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise447ShellsPrimitive x
  have hc : ContinuousOn (fun x : ℝ => 2*x*(5+x-x^2)) (uIcc 0 1) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

theorem exercise448WashersPrimitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((((t - ((t ^ 3) / 3)) - t) + (t ^ 2)) - ((t ^ 3) / 3)))
      (1-x^2-(1-x)^2) x := by
  convert (((((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num))).sub (hasDerivAt_id' x)).add ((hasDerivAt_id' x).pow 2)).sub (((hasDerivAt_id' x).pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise448Washers : (∫ x : ℝ in 0..1, 1-x^2-(1-x)^2) = 1/3 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) (1), HasDerivAt (fun t : ℝ => ((((t - ((t ^ 3) / 3)) - t) + (t ^ 2)) - ((t ^ 3) / 3))) (1-x^2-(1-x)^2) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise448WashersPrimitive x
  have hc : ContinuousOn (fun x : ℝ => 1-x^2-(1-x)^2) (uIcc 0 1) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

theorem exercise449RadialPrimitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((-2) * (t + 1)) * (exp (-t))))
      (2*x*exp (-x)) x := by
  convert ((((hasDerivAt_const x (2 : ℝ)).neg).mul ((hasDerivAt_id' x).add (hasDerivAt_const x (1 : ℝ)))).mul (((hasDerivAt_id' x).neg).exp)) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise449Radial : (∫ x : ℝ in 0..4, 2*x*exp (-x)) = 2-10*exp (-4) := by
  have hd : ∀ x ∈ uIcc (0:ℝ) (4), HasDerivAt (fun t : ℝ => (((-2) * (t + 1)) * (exp (-t)))) (2*x*exp (-x)) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise449RadialPrimitive x
  have hc : ContinuousOn (fun x : ℝ => 2*x*exp (-x)) (uIcc 0 4) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

theorem exercise451MomentPrimitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((t ^ 2) / 4) - ((t ^ 11) / 22)))
      ((x-x^10)/2) x := by
  convert ((((hasDerivAt_id' x).pow 2).div (hasDerivAt_const x (4 : ℝ)) (by norm_num)).sub (((hasDerivAt_id' x).pow 11).div (hasDerivAt_const x (22 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise451Moment : (∫ x : ℝ in 0..1, (x-x^10)/2) = 9/44 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) (1), HasDerivAt (fun t : ℝ => (((t ^ 2) / 4) - ((t ^ 11) / 22))) ((x-x^10)/2) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise451MomentPrimitive x
  have hc : ContinuousOn (fun x : ℝ => (x-x^10)/2) (uIcc 0 1) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

theorem exercise454ShellsPrimitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((t ^ 2) + ((4 * (t ^ 3)) / 3)))
      (2*x*((4+x)-(3-x))) x := by
  convert (((hasDerivAt_id' x).pow 2).add (((hasDerivAt_const x (4 : ℝ)).mul ((hasDerivAt_id' x).pow 3)).div (hasDerivAt_const x (3 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise454Shells : (∫ x : ℝ in 0..2, 2*x*((4+x)-(3-x))) = 44/3 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) (2), HasDerivAt (fun t : ℝ => ((t ^ 2) + ((4 * (t ^ 3)) / 3))) (2*x*((4+x)-(3-x))) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise454ShellsPrimitive x
  have hc : ContinuousOn (fun x : ℝ => 2*x*((4+x)-(3-x))) (uIcc 0 2) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

theorem exercise455VolumePrimitive (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((-1) / t))
      (1/x^2) x := by
  convert (((hasDerivAt_const x (1 : ℝ)).neg).div (hasDerivAt_id' x) h1) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise455Volume : (∫ x : ℝ in 1..4, 1/x^2) = 3/4 := by
  have hd : ∀ x ∈ uIcc (1:ℝ) (4), HasDerivAt (fun t : ℝ => ((-1) / t)) (1/x^2) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise455VolumePrimitive x (by positivity)
  have hc : ContinuousOn (fun x : ℝ => 1/x^2) (uIcc 1 4) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

theorem exercise456Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((9800 * 388) / 205) * ((90 * (t ^ 2)) - ((t ^ 3) / 3))))
      (9800*(180-x)*(388*x/205)) x := by
  convert ((((hasDerivAt_const x (9800 : ℝ)).mul (hasDerivAt_const x (388 : ℝ))).div (hasDerivAt_const x (205 : ℝ)) (by norm_num)).mul (((hasDerivAt_const x (90 : ℝ)).mul ((hasDerivAt_id' x).pow 2)).sub (((hasDerivAt_id' x).pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num)))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise456 : (∫ x : ℝ in 0..180, 9800*(180-x)*(388*x/205)) = 9800*388*180^3/(205*6) := by
  have hd : ∀ x ∈ uIcc (0:ℝ) (180), HasDerivAt (fun t : ℝ => (((9800 * 388) / 205) * ((90 * (t ^ 2)) - ((t ^ 3) / 3)))) (9800*(180-x)*(388*x/205)) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    exact exercise456Primitive x
  have hc : ContinuousOn (fun x : ℝ => 9800*(180-x)*(388*x/205)) (uIcc 0 180) := by
    intro x hx
    rw [uIcc_of_le (by norm_num <;> linarith [Real.pi_pos])] at hx
    have hl := hx.1
    have hu := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num <;> ring

/-- The printed pair x = 0, y = x² − x meets only at the origin.
The three evaluations above additionally close the region along y = 0. -/
theorem exercise444Printed (x y : ℝ) (hx : x = 0) (hy : y = x^2-x) : y = 0 := by
  rw [hy,hx]
  norm_num

theorem exercise445Crossings :
    (∃ x ∈ Ioo (exp (-2)) 1, log x+2 = x) ∧ (∃ x ∈ Ioo (1:ℝ) 6, log x+2 = x) := by
  have h (a b : ℝ) (ha : 0 < a) : ContinuousOn (fun x => log x+2-x) (Icc a b) := by
    intro x hx
    have hu : 0 < x := ha.trans_le hx.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have he : exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hl : log 6 < 4 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
    rw [show (6:ℝ) = 2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith
  constructor
  · obtain ⟨x,hx,hf⟩ := intermediate_value_Ioo he (h _ _ (Real.exp_pos _))
      (show (0:ℝ) ∈ Ioo (log (exp (-2))+2-exp (-2)) (log 1+2-1) by
        rw [Real.log_exp,Real.log_one]; constructor <;> linarith [Real.exp_pos (-2)])
    exact ⟨x,hx,sub_eq_zero.mp hf⟩
  · obtain ⟨x,hx,hf⟩ := intermediate_value_Ioo' (by norm_num : (1:ℝ) ≤ 6) (h _ _ one_pos)
      (show (0:ℝ) ∈ Ioo (log 6+2-6) (log 1+2-1) by rw [Real.log_one]; constructor <;> linarith)
    exact ⟨x,hx,sub_eq_zero.mp hf⟩

theorem exercise445Area (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => (((t * (log t)) + t) - ((t ^ 2) / 2)))
      (log x+2-x) x := by
  convert ((((hasDerivAt_id' x).mul ((hasDerivAt_id' x).log h1)).add (hasDerivAt_id' x)).sub (((hasDerivAt_id' x).pow 2).div (hasDerivAt_const x (2 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise445Washers (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((t * ((((log t) ^ 2) + (2 * (log t))) + 2)) - ((t ^ 3) / 3)))
      ((log x+2)^2-x^2) x := by
  convert (((hasDerivAt_id' x).mul (((((hasDerivAt_id' x).log h1).pow 2).add ((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).log h1))).add (hasDerivAt_const x (2 : ℝ)))).sub (((hasDerivAt_id' x).pow 3).div (hasDerivAt_const x (3 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem exercise445Shells (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((((t ^ 2) * (log t)) + ((3 * (t ^ 2)) / 2)) - ((2 * (t ^ 3)) / 3)))
      (2*x*(log x+2-x)) x := by
  convert (((((hasDerivAt_id' x).pow 2).mul ((hasDerivAt_id' x).log h1)).add (((hasDerivAt_const x (3 : ℝ)).mul ((hasDerivAt_id' x).pow 2)).div (hasDerivAt_const x (2 : ℝ)) (by norm_num))).sub (((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).pow 3)).div (hasDerivAt_const x (3 : ℝ)) (by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> field_simp <;> ring)

theorem powerUnit (r : ℝ) (h : 0 < r) : (∫ x : ℝ in 0..1, x^r) = 1/(r+1) := by
  rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow,Real.zero_rpow (by linarith),sub_zero]

theorem rootDifference (n : ℕ) :
    (∫ x : ℝ in 0..1, √x-x^n) = 2/3-1/((n:ℝ)+1) := by
  rw [intervalIntegral.integral_sub (Real.continuous_sqrt.intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => x^n) by fun_prop).intervalIntegrable _ _)]
  simp_rw [Real.sqrt_eq_rpow]
  rw [powerUnit _ (by norm_num),integral_pow]
  simp
  <;> ring

theorem rootMoment (n : ℕ) :
    (∫ x : ℝ in 0..1, x*(√x-x^n)) = 2/5-1/((n:ℝ)+2) := by
  have h : (∫ x : ℝ in 0..1, x*√x) = 2/5 := by
    have e : (∫ x : ℝ in 0..1, x*√x) = ∫ x : ℝ in 0..1, x^(3/2:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro x hx
      dsimp only
      rw [Real.sqrt_eq_rpow,show (3:ℝ)/2 = 1+1/2 by norm_num,
        Real.rpow_add_of_nonneg hx.1 (by norm_num) (by norm_num),Real.rpow_one]
    rw [e,powerUnit _ (by norm_num)]
    norm_num
  simp_rw [mul_sub,show ∀ x : ℝ, x*x^n = x^(n+1) by intro x; ring]
  rw [intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => x*√x) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => x^(n+1)) by fun_prop).intervalIntegrable _ _),h,integral_pow]
  simp
  <;> ring

theorem exercise446 : (∫ x : ℝ in 0..1, √x-x^2) = 1/3 ∧
    2*π*(∫ x : ℝ in 0..1, x*(√x-x^2)) = 3*π/10 := by
  rw [rootDifference,rootMoment]
  norm_num <;> ring

theorem exercise448Area :
    (∫ x : ℝ in 0..1, √(1-x^2)-(1-x)) = π/4-1/2 := by
  rw [intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => √(1-x^2)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => 1-x) by fun_prop).intervalIntegrable _ _),
    Areas.circleIntegral (by norm_num) (by norm_num) (by norm_num),
    intervalIntegral.integral_sub ((show Continuous (fun _ : ℝ => (1:ℝ)) from continuous_const).intervalIntegrable _ _) ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
    integral_id,intervalIntegral.integral_const,smul_eq_mul]
  norm_num [Areas.circlePrimitive] <;> ring

theorem exercise450 : (∫ x : ℝ in (-(π/4))..π/4, x*tan x^2) = 0 := by
  have e := intervalIntegral.integral_comp_neg (a := -(π/4)) (b := π/4) (fun x => x*tan x^2)
  simp only [Real.tan_neg,neg_sq,neg_mul,neg_neg,intervalIntegral.integral_neg] at e
  linarith

theorem exercise451 :
    (∫ x : ℝ in 0..1, √x-x^5) = 1/2 ∧
    (∫ x : ℝ in 0..1, x*(√x-x^5))/(1/2) = 18/35 ∧
    (∫ x : ℝ in 0..1, (x-x^10)/2)/(1/2) = 9/22 := by
  rw [rootDifference,rootMoment,exercise451Moment]
  norm_num

theorem exercise453Primitive (x : ℝ) :
    HasDerivAt (fun t : ℝ => t*√(1+4*t^2)/2+arsinh (2*t)/4) (√(1+4*x^2)) x := by
  have h : 0 < 1+4*x^2 := by positivity
  have d := ((((hasDerivAt_pow 2 x).const_mul 4).const_add 1).sqrt h.ne')
  apply ((((hasDerivAt_id' x).mul d).div_const 2).add
    (((hasDerivAt_id' x).const_mul 2).arsinh.div_const 4)).congr_deriv
  simp only [smul_eq_mul,show (2*x)^2 = 4*x^2 by ring]
  have hp := Real.sqrt_pos.mpr h
  norm_num <;> field_simp <;> nlinarith [Real.sq_sqrt h.le]

theorem exercise453 :
    (∫ x : ℝ in 0..2, √(1+4*x^2)) = √17+arsinh 4/4 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => exercise453Primitive t)
    ((show Continuous (fun t : ℝ => √(1+4*t^2)) by fun_prop).intervalIntegrable _ _)]
  norm_num <;> ring

theorem exercise454Surface :
    2*(∫ x : ℝ in 0..2, 2*π*x*√2) + 2*π*2*(6-1) = 8*π*√2+20*π := by
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_id]
  ring

theorem exercise455Surface (x : ℝ) (hx : 0 < x) :
    2*π*(1/x)*√(1+(-1/x^2)^2) = 2*π*√(x^4+1)/x^3 := by
  rw [show 1+(-1/x^2)^2 = (x^4+1)/(x^2)^2 by field_simp <;> ring,
    Real.sqrt_div (by positivity),Real.sqrt_sq (sq_nonneg _)]
  field_simp

end PhysicsDegree.IntegralApplications.Review
end
