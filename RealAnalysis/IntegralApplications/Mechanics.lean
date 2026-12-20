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
namespace PhysicsDegree.IntegralApplications.Mechanics

/-! ### 6.5 Physical applications

Integrals are oriented from the initial coordinate to the final one.
In an English-unit tank model ρ denotes weight per volume. In an SI
model a mass density must first be multiplied by g. -/

open Real MeasureTheory

theorem primitiveIntegral (f F : ℝ → ℝ) (a b : ℝ)
    (d : ∀ x, HasDerivAt F (f x) x) (c : Continuous f) :
    (∫ x in a..b, f x) = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (c.intervalIntegrable _ _)

theorem primitiveOn (f F : ℝ → ℝ) {a b : ℝ} (h : a ≤ b)
    (d : ∀ x ∈ Set.Ioo a b, HasDerivAt F (f x) x)
    (c : ContinuousOn f (Set.Icc a b)) (C : ContinuousOn F (Set.Icc a b)) :
    (∫ x in a..b, f x) = F b - F a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h C d ?_
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le h]; exact c

/-- Law 6.7. A cumulative mass function with local rate ρ gives the
mass of any subrod, and adjacent subrods add without overlap. -/
theorem law7 (ρ M : ℝ → ℝ) (a b c : ℝ) (hc : Continuous ρ)
    (d : ∀ x, HasDerivAt M (ρ x) x) :
    (∫ x in a..b, ρ x) = M b-M a ∧
    (∫ x in a..b, ρ x)+(∫ x in b..c, ρ x)=(∫ x in a..c, ρ x) :=
  ⟨primitiveIntegral ρ M a b d hc,intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)⟩

def diskMass (ρ : ℝ → ℝ) (r : ℝ) := ∫ x in (0:ℝ)..r, 2*π*x*ρ x

/-- Law 6.8. The derivative of the area of a disk is its circumference.
Weighting this rate by radial density gives the mass of each annulus. -/
theorem law8 (ρ : ℝ → ℝ) (a b : ℝ) (c : Continuous ρ) :
    HasDerivAt (fun r : ℝ => π*r^2) (2*π*a) a ∧
    diskMass ρ b-diskMass ρ a = ∫ x in a..b, 2*π*x*ρ x := by
  constructor
  · refine (((hasDerivAt_id' a).pow 2).const_mul π).congr_deriv ?_
    norm_num <;> ring
  · have h : Continuous (fun x => 2*π*x*ρ x) := by fun_prop
    unfold diskMass
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (h.intervalIntegrable 0 a) (h.intervalIntegrable a b)]
    ring

theorem constantWork (F a b : ℝ) : (∫ _ in a..b, F) = F*(b-a) := by
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]

theorem springWork (k a b : ℝ) : (∫ x in a..b, k*x) = k*(b^2-a^2)/2 := by
  rw [intervalIntegral.integral_const_mul,integral_id]; ring

theorem example23 : (∫ x in π/2..π, sin x)=1 := by
  rw [integral_sin,cos_pi_div_two,cos_pi]; norm_num

theorem checkpoint23 :
    (∫ t in (1:ℝ)..3, 2*t^2+3) = 70/3 := by
  rw [primitiveIntegral (fun t => 2*t^2+3)
    (fun t => (3)*t/1 + (2)*t^3/3) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((hasDerivAt_id' x).const_mul (3)).div_const 1).add ((((hasDerivAt_id' x).pow 3).const_mul (2)).div_const 3)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem rootMass (a b : ℝ) (ha : 0 ≤ a) (ab : a ≤ b) :
    (∫ x in a..b, √x) = 2*b*√b/3-2*a*√a/3 := by
  refine primitiveOn (fun x => √x) (fun x => 2*x*√x/3) ab ?_ (by fun_prop) (by fun_prop)
  intro x hx
  have p := ha.trans_lt hx.1
  have d := hasDerivAt_id' x
  refine (((d.const_mul 2).mul (d.sqrt p.ne')).div_const 3).congr_deriv ?_
  field_simp <;> nlinarith [sq_sqrt p.le]

theorem rootMoment (a b : ℝ) (ha : 0 ≤ a) (ab : a ≤ b) :
    (∫ x in a..b, x*√x) = 2*b^2*√b/5-2*a^2*√a/5 := by
  refine primitiveOn (fun x => x*√x) (fun x => 2*x^2*√x/5) ab ?_ (by fun_prop) (by fun_prop)
  intro x hx
  have p := ha.trans_lt hx.1
  have d := hasDerivAt_id' x
  refine ((((d.pow 2).const_mul 2).mul (d.sqrt p.ne')).div_const 5).congr_deriv ?_
  norm_num <;> field_simp <;> nlinarith [sq_sqrt p.le,
    congrArg (fun z : ℝ => z*x) (sq_sqrt p.le)]

theorem diskFactor (ρ : ℝ → ℝ) (r : ℝ) :
    diskMass ρ r = 2*π*(∫ x in (0:ℝ)..r, x*ρ x) := by
  unfold diskMass
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  exact mul_assoc _ _ _

theorem example24 : diskMass Real.sqrt 4 = 128*π/5 := by
  rw [diskFactor,rootMoment _ _ le_rfl (by norm_num),
    show √4=2 from (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
  norm_num <;> ring

theorem checkpoint24 :
    (∫ t in (0:ℝ)..2, 2*π*t*(3*t+2)) = 24*π := by
  rw [primitiveIntegral (fun t => 2*π*t*(3*t+2))
    (fun t => (4*π)*t^2/2 + (6*π)*t^3/3) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((((hasDerivAt_id' x).pow 2).const_mul (4*π)).div_const 2).add ((((hasDerivAt_id' x).pow 3).const_mul (6*π)).div_const 3)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem example25 (k : ℝ) (h : k*(-0.2)= -10) :
    k=50 ∧ (∫ x in (0:ℝ)..0.5, k*x)=6.25 := by
  have q : k=50 := by linarith
  rw [q,springWork]; norm_num

theorem checkpoint25 (k : ℝ) (h : k*(6/12)=8) :
    k=16 ∧ (∫ x in (0:ℝ)..1, k*x)=8 := by
  have q : k=16 := by linarith
  rw [q,springWork]; norm_num

/-- The factor ρ is weight per unit volume. Depth is measured from the outlet. -/
theorem cylinderPump (ρ A a b : ℝ) :
    (∫ x in a..b, ρ*A*x)=ρ*A*(b^2-a^2)/2 := springWork _ _ _

theorem cylindricalTank :
    (∫ x in (2:ℝ)..10, 9800*(π*4^2)*x)=7526400*π := by
  rw [cylinderPump]; ring

theorem conePump (ρ r s a b : ℝ) :
    (∫ t in a..b, ρ*π*t*(r-s*t)^2) = ρ*π*(r^2*(b^2-a^2)/2-2*r*s*(b^3-a^3)/3+s^2*(b^4-a^4)/4) := by
  rw [primitiveIntegral (fun t => ρ*π*t*(r-s*t)^2)
    (fun t => (ρ*π*r^2)*t^2/2 + (-2*ρ*π*r*s)*t^3/3 + (ρ*π*s^2)*t^4/4) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((((hasDerivAt_id' x).pow 2).const_mul (ρ*π*r^2)).div_const 2).add ((((hasDerivAt_id' x).pow 3).const_mul (-2*ρ*π*r*s)).div_const 3)).add ((((hasDerivAt_id' x).pow 4).const_mul (ρ*π*s^2)).div_const 4)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem example26 :
    (∫ x in (0:ℝ)..8, 62.4*π*x*(4-x/3)^2)=10649.6*π := by
  have e := conePump 62.4 4 (1/3) 0 8
  simp only [one_div,inv_mul_eq_div] at e
  rw [e]; ring

theorem checkpoint26 :
    (∫ x in (2:ℝ)..7, 62.4*π*x*(6-(3/5)*x)^2)=344214*π/25 := by
  rw [conePump]; ring

theorem hydrostaticForce (ρ w s a b : ℝ) :
    (∫ t in a..b, ρ*(w-s*t)*(t-a)) = ρ*((w-s*a)*(b-a)^2/2-s*(b-a)^3/3) := by
  rw [primitiveIntegral (fun t => ρ*(w-s*t)*(t-a))
    (fun t => (-ρ*w*a)*t/1 + (ρ*(w+s*a))*t^2/2 + (-ρ*s)*t^3/3) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((((hasDerivAt_id' x).const_mul (-ρ*w*a)).div_const 1).add ((((hasDerivAt_id' x).pow 2).const_mul (ρ*(w+s*a))).div_const 2)).add ((((hasDerivAt_id' x).pow 3).const_mul (-ρ*s)).div_const 3)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem example27 :
    (∫ x in (0:ℝ)..3, 62.4*(8-(8/3)*x)*(x-0))=748.8 := by
  rw [hydrostaticForce]; norm_num

theorem checkpoint27 :
    (∫ x in (0:ℝ)..4, 9800*(6-(6/4)*x)*(x-0))=156800 := by
  rw [hydrostaticForce]; norm_num

def damForce (d : ℝ) := ∫ x in d..540, 62.4*(1250-(2/3)*x)*(x-d)

/-- Original and drought water levels, in pounds-force. -/
theorem example28 :
    damForce 10=26496735200/3 ∧ damForce 135=5015228400 := by
  unfold damForce
  constructor <;> rw [hydrostaticForce] <;> norm_num

theorem checkpoint28 : damForce (10+50)=7164518400 := by
  unfold damForce; rw [hydrostaticForce]; norm_num

/-! ### Exercises 218–253 -/

theorem exercise218 : (∫ _ in (0.9:ℝ)..1.1, (12:ℝ))=2.4 := by
  rw [constantWork]; norm_num

theorem exercise219 : (∫ _ in (0:ℝ)..3, (50:ℝ))=150 := by
  rw [constantWork]; norm_num

theorem exercise220 : (∫ _ in (0:ℝ)..2, (20*9.8:ℝ))=392 := by
  rw [constantWork]; norm_num

theorem exercise221 : (∫ _ in (0:ℝ)..2, (100:ℝ))=200 := by
  rw [constantWork]; norm_num

theorem inverseSquare (c a b : ℝ) (ha : 0 < a) (ab : a ≤ b) :
    (∫ x in a..b, c/x^2)=c/a-c/b := by
  refine (primitiveOn (fun x => c/x^2) (fun x => -(c/x)) ab ?_ ?_ ?_).trans ?_
  · intro x hx
    refine ((hasDerivAt_const x c).div (hasDerivAt_id' x) (ha.trans hx.1).ne').neg.congr_deriv ?_
    ring
  · intro x hx
    have p := ha.trans_le hx.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · intro x hx
    have p := ha.trans_le hx.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · ring

theorem exercise222 : (∫ x in (1:ℝ)..2, 12/x^2)=6 := by
  rw [inverseSquare _ _ _ one_pos (by norm_num)]; norm_num

theorem exercise223 :
    (∫ t in (0:ℝ)..1, 3*t^2) = 1 := by
  rw [primitiveIntegral (fun t => 3*t^2)
    (fun t => (3)*t^3/3) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((hasDerivAt_id' x).pow 3).const_mul (3)).div_const 3).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise224 :
    (∫ t in (0:ℝ)..2, t^2+2*t) = 20/3 := by
  rw [primitiveIntegral (fun t => t^2+2*t)
    (fun t => (2)*t^2/2 + (1)*t^3/3) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((((hasDerivAt_id' x).pow 2).const_mul (2)).div_const 2).add ((((hasDerivAt_id' x).pow 3).const_mul (1)).div_const 3)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise225 :
    (∫ t in (0:ℝ)..3, 3*t+2) = 39/2 := by
  rw [primitiveIntegral (fun t => 3*t+2)
    (fun t => (2)*t/1 + (3)*t^2/2) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((hasDerivAt_id' x).const_mul (2)).div_const 1).add ((((hasDerivAt_id' x).pow 2).const_mul (3)).div_const 2)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

/-- The printed exponent 1/2 x is read as x/2. -/
theorem exercise226 : (∫ x in (0:ℝ)..8, exp (x/2))=2*(exp 4-1) := by
  rw [primitiveIntegral (fun x => exp (x/2)) (fun x => 2*exp (x/2)) _ _
    (fun x => (((hasDerivAt_id' x).div_const 2).exp.const_mul 2).congr_deriv (by ring))
    (by fun_prop)]
  norm_num <;> ring

theorem exercise227 : (∫ x in (2:ℝ)..6, 5/x)=5*log 3 := by
  have e : (fun x : ℝ => 5/x)=(fun x => 5*(1/x)) := by funext x; ring
  rw [e,intervalIntegral.integral_const_mul,integral_one_div_of_pos (by norm_num) (by norm_num)]
  norm_num

theorem exercise228 :
    (∫ x in (5:ℝ)..17, log x+(1/2)*x^2) = 17*log 17-5*log 5+786 := by
  have l : IntervalIntegrable log volume 5 17 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (5:ℝ)≤17)]
    intro x hx
    exact (continuousAt_log (by linarith [hx.1])).continuousWithinAt
  have c : Continuous (fun x : ℝ => (1/2)*x^2) := by fun_prop
  rw [intervalIntegral.integral_add l (c.intervalIntegrable _ _),integral_log,
    intervalIntegral.integral_const_mul,integral_pow]
  norm_num <;> ring

theorem exercise229 :
    (∫ t in (0:ℝ)..2, 2*π*t*(t^3-2*t+5)) = 332*π/15 := by
  rw [primitiveIntegral (fun t => 2*π*t*(t^3-2*t+5))
    (fun t => (10*π)*t^2/2 + (-4*π)*t^3/3 + (2*π)*t^5/5) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((((hasDerivAt_id' x).pow 2).const_mul (10*π)).div_const 2).add ((((hasDerivAt_id' x).pow 3).const_mul (-4*π)).div_const 3)).add ((((hasDerivAt_id' x).pow 5).const_mul (2*π)).div_const 5)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem firstDecayMoment (a b : ℝ) :
    (∫ x in a..b, x*exp (-x)) = (a+1)*exp (-a)-(b+1)*exp (-b) := by
  rw [primitiveIntegral (fun x => x*exp (-x)) (fun x => -((x+1)*exp (-x))) _ _
    ?_ (by fun_prop)]
  · ring
  · intro x
    have d := hasDerivAt_id' x
    refine ((d.add_const 1).mul d.neg.exp).neg.congr_deriv ?_
    simp only [Pi.neg_apply]
    ring

theorem exercise230 : diskMass (fun x => exp (-x)) 6 = 2*π*(1-7*exp (-6)) := by
  rw [diskFactor,firstDecayMoment]; norm_num <;> ring

theorem exercise231 : diskMass (fun x => 1+cos (π*x)) 10 = 100*π := by
  have p := pi_pos
  have d (x : ℝ) : HasDerivAt (fun t => t^2/2+t*sin (π*t)/π+cos (π*t)/π^2)
      (x*(1+cos (π*x))) x := by
    have i := hasDerivAt_id' x
    have j := i.const_mul π
    refine ((((i.pow 2).div_const 2).add ((i.mul j.sin).div_const π)).add
      (j.cos.div_const (π^2))).congr_deriv ?_
    norm_num <;> field_simp <;> ring
  have s : sin (π*10)=0 := by
    have e := sin_nat_mul_pi 10
    norm_num at e
    simpa [mul_comm] using e
  have c : cos (π*10)=1 := by
    have e := cos_nat_mul_pi 10
    norm_num at e
    simpa [mul_comm] using e
  rw [diskFactor,primitiveIntegral (fun x => x*(1+cos (π*x))) _ _ _ d (by fun_prop)]
  simp only [s,c,mul_zero,sin_zero,cos_zero]
  ring

theorem exercise232 : diskMass (fun x => log (x+1)) 3 = 2*π*(4*log 4-3/4) := by
  rw [diskFactor]
  have e : (∫ x in (0:ℝ)..3, x*log (x+1)) = 4*log 4-3/4 := by
    refine (primitiveOn (fun x => x*log (x+1))
      (fun x => (x^2-1)*log (x+1)/2-x^2/4+x/2) (by norm_num : (0:ℝ) ≤ 3) ?_ ?_ ?_).trans ?_
    · intro x hx
      have p : 0 < x+1 := by linarith [hx.1]
      have i := hasDerivAt_id' x
      have j := ((i.pow 2).sub_const 1).mul ((i.add_const 1).log p.ne')
      refine (((j.div_const 2).sub ((i.pow 2).div_const 4)).add (i.div_const 2)).congr_deriv ?_
      norm_num <;> field_simp <;> ring
    · intro x hx
      have p := hx.1
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := positivity)
    · intro x hx
      have p := hx.1
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := positivity)
    · norm_num <;> ring
  rw [e]

theorem exercise233 : diskMass (fun x => √(3*x)) 5 = 20*π*√15 := by
  rw [diskFactor]
  have e : (fun x : ℝ => x*√(3*x)) = (fun x => √3*(x*√x)) := by
    funext x
    rw [sqrt_mul (by norm_num : (0:ℝ)≤3)]
    ring
  rw [e,intervalIntegral.integral_const_mul,rootMoment _ _ le_rfl (by norm_num),
    show (15:ℝ)=3*5 by norm_num,sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
  simp only [sqrt_zero]
  ring

/-- Spring stiffness in pounds-force per inch. -/
theorem exercise234 (k : ℝ) (force : k*(15-12)=75) : k=25 := by linarith

/-- The extra work beyond 15 cm is six joules. -/
theorem exercise235 (k : ℝ) (h : (∫ x in (0:ℝ)..0.05, k*x)=2) :
    k=1600 ∧ (∫ x in (0.05:ℝ)..0.1, k*x)=6 := by
  rw [springWork] at h
  rw [springWork]
  constructor <;> linarith

theorem exercise236 (k : ℝ) (h : (∫ x in (0:ℝ)..0.1, k*x)=10) :
    k=2000 ∧ (∫ x in (0:ℝ)..0.2, k*x)=40 := by
  rw [springWork] at h
  rw [springWork]
  constructor <;> linarith

/-- Lengths in cm, stiffness in J/cm². -/
theorem exercise237 (k L : ℝ) (h : (∫ x in (8-L)..(12-L), k*x)=5)
    (j : (∫ x in (12-L)..(14-L), k*x)=4) : k=1/4 ∧ L=5 := by
  rw [springWork] at h j
  have e : k=1/4 := by linarith
  rw [e] at h
  exact ⟨e,by linarith⟩

/-- The chapter's U.S. short ton is 2000 lb. -/
theorem exercise238 (k : ℝ) (h : k*(1/12)=2000) : k=24000 := by linarith

theorem exercise239 :
    (∫ t in (0:ℝ)..2, 20*t-t^3) = 36 := by
  rw [primitiveIntegral (fun t => 20*t-t^3)
    (fun t => (20)*t^2/2 + (-1)*t^4/4) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((((hasDerivAt_id' x).pow 2).const_mul (20)).div_const 2).add ((((hasDerivAt_id' x).pow 4).const_mul (-1)).div_const 4)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

/-- Each increment of winding raises the entire hanging portion. -/
theorem cable (w L d : ℝ) :
    (∫ x in (0:ℝ)..d, w*(L-x))=w*(L*d-d^2/2) := by
  rw [primitiveIntegral (fun x => w*(L-x)) (fun x => w*(L*x-x^2/2)) _ _ ?_ (by fun_prop)]
  · ring
  · intro x
    have i := hasDerivAt_id' x
    refine (((i.const_mul L).sub ((i.pow 2).div_const 2)).const_mul w).congr_deriv ?_
    norm_num <;> ring

theorem exercise240 : (∫ x in (0:ℝ)..100, 5*(100-x))=25000 := by
  rw [cable]; norm_num

theorem exercise241 : (∫ x in (0:ℝ)..50, 5*(100-x))=18750 := by
  rw [cable]; norm_num

theorem exercise242 : (∫ _ in (0:ℝ)..50, (200:ℝ))=10000 ∧
    (∫ _ in (0:ℝ)..100, (200:ℝ))=20000 := by
  constructor <;> rw [constantWork] <;> norm_num

def pyramidSection (h : ℝ) := (800*(1-h/500))^2

theorem exercise243Section (h w : ℝ) (s : w/800=(500-h)/500) :
    w^2=pyramidSection h := by
  unfold pyramidSection
  rw [show w=800*(1-h/500) by linarith]

theorem exercise243 :
    (∫ t in (0:ℝ)..500, 100*t*(800*(1-t/500))^2) = 4000000000000/3 := by
  rw [primitiveIntegral (fun t => 100*t*(800*(1-t/500))^2)
    (fun t => (64000000)*t^2/2 + (-256000)*t^3/3 + (256)*t^4/4) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((((hasDerivAt_id' x).pow 2).const_mul (64000000)).div_const 2).add ((((hasDerivAt_id' x).pow 3).const_mul (-256000)).div_const 3)).add ((((hasDerivAt_id' x).pow 4).const_mul (256)).div_const 4)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

/-- Idealized constant productivity gives 266 and two-thirds years. -/
theorem exercise244 (years : ℝ)
    (h : years*(1000*10*5*50)*(10*100*2) = ∫ t in (0:ℝ)..500, 100*t*pyramidSection t) :
    years=800/3 := by
  unfold pyramidSection at h
  rw [exercise243] at h
  linarith

/-- With distance in km, the printed G is in N km²/kg². The factor 1000
converts the displacement to metres. The applied force opposes gravity. -/
def rocketScale : ℝ := 1000*(6/10^17)*(6*10^24)*1000

theorem exercise245 :
    (∫ x in (6400:ℝ)..6500, rocketScale/x^2)=11250000000/13 := by
  rw [inverseSquare _ _ _ (by norm_num) (by norm_num)]
  norm_num [rocketScale]

theorem exercise246 :
    Tendsto (fun b : ℝ => ∫ x in (6400:ℝ)..b, rocketScale/x^2)
      atTop (𝓝 56250000000) := by
  have d : Tendsto (fun b : ℝ => rocketScale/b) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop _
  have h := d.const_sub (rocketScale/6400)
  rw [sub_zero,show rocketScale/6400=56250000000 by norm_num [rocketScale]] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (6400:ℝ)] with x hx
  rw [inverseSquare _ _ _ (by norm_num) hx,
    show rocketScale/6400=56250000000 by norm_num [rocketScale]]

theorem exercise247 :
    (∫ x in (0:ℝ)..40, 62.4*60*x)=2995200 ∧
    (∫ x in (0:ℝ)..20, 62.4*60*x)=748800 := by
  constructor <;> rw [springWork] <;> norm_num

theorem exercise248 :
    (∫ x in (0:ℝ)..200, 62*(π*5^2)*x)=31000000*π := by rw [cylinderPump]; ring

theorem exercise249 :
    (∫ x in (100:ℝ)..200, 62*(π*5^2)*x)=23250000*π := by rw [cylinderPump]; ring

theorem exercise250 :
    (∫ x in (1:ℝ)..5, 62*800*x)=595200 := by rw [cylinderPump]; norm_num

theorem exercise251 (ρ A H : ℝ) :
    (∫ x in (0:ℝ)..H, ρ*A*x)=ρ*A*H^2/2 := by rw [cylinderPump]; ring

theorem exercise252 (ρ A H : ℝ) :
    (∫ x in (H/2)..H, ρ*A*x)=3*ρ*A*H^2/8 := by rw [cylinderPump]; ring

/-- The area at depth h scales as (h/H)² by similarity. -/
theorem exercise253 (ρ r H : ℝ) (hH : 0 < H) :
    (∫ t in (0:ℝ)..H, ρ*(π*r^2*t^2/H^2)*t) =
      (∫ t in (0:ℝ)..H, ρ*(π*r^2)*t)/2 := by
  rw [exercise251,primitiveIntegral (fun t => ρ*(π*r^2*t^2/H^2)*t)
    (fun t => ρ*π*r^2/H^2*t^4/4) _ _ ?_ (by fun_prop)]
  · field_simp <;> ring
  · intro x
    refine ((((hasDerivAt_id' x).pow 4).const_mul (ρ*π*r^2/H^2)).div_const 4).congr_deriv ?_
    norm_num <;> ring

/-- The H³ denominator printed on PDF page 80 introduces an extra factor
of 1/H. At H=2 that would predict one quarter of the cylindrical work. -/
theorem exercise253Printed (ρ r H : ℝ) (hH : 0 < H) :
    (∫ t in (0:ℝ)..H, ρ*(π*r^2*t^2/H^3)*t) =
      (∫ t in (0:ℝ)..H, ρ*(π*r^2)*t)/(2*H) := by
  rw [exercise251,primitiveIntegral (fun t => ρ*(π*r^2*t^2/H^3)*t)
    (fun t => ρ*π*r^2/H^3*t^4/4) _ _ ?_ (by fun_prop)]
  · field_simp <;> ring
  · intro x
    refine ((((hasDerivAt_id' x).pow 4).const_mul (ρ*π*r^2/H^3)).div_const 4).congr_deriv ?_
    norm_num <;> ring

/-! ### 6.6 Moments and centers of mass -/

/-- Each pair records a mass and its signed coordinate. -/
def total (P : List (ℝ × ℝ)) := (P.map Prod.fst).sum

def moment (P : List (ℝ × ℝ)) := (P.map (fun p => p.1*p.2)).sum

def torque (P : List (ℝ × ℝ)) (c : ℝ) :=
  (P.map (fun p => p.1*(p.2-c))).sum

def balance (P : List (ℝ × ℝ)) := moment P/total P

theorem shiftOrigin (P : List (ℝ × ℝ)) (c : ℝ) :
    torque P c=moment P-c*total P := by
  induction P with
  | nil => simp [torque,moment,total]
  | cons p P ih =>
    simp only [torque,moment,total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

/-- Law 6.9. The quotient of moment by mass is the unique fulcrum. -/
theorem law9 (P : List (ℝ × ℝ)) (h : total P ≠ 0) (c : ℝ) :
    torque P c=0 ↔ c=balance P := by
  rw [shiftOrigin,sub_eq_zero,balance,eq_div_iff h,eq_comm]

def horizontal (S : List (ℝ × ℝ × ℝ)) := S.map (fun p => (p.1,p.2.1))
def vertical (S : List (ℝ × ℝ × ℝ)) := S.map (fun p => (p.1,p.2.2))

def pointCenter (S : List (ℝ × ℝ × ℝ)) :=
  (balance (horizontal S),balance (vertical S))

/-- Law 6.10. Both projected torques vanish precisely at the planar center. -/
theorem law10 (S : List (ℝ × ℝ × ℝ)) (h : total (horizontal S) ≠ 0) (x y : ℝ) :
    torque (horizontal S) x=0 ∧ torque (vertical S) y=0 ↔ (x,y)=pointCenter S := by
  have v : total (vertical S) ≠ 0 := by
    simpa [total,horizontal,vertical,List.map_map,Function.comp_def] using h
  rw [law9 _ h,law9 _ v,pointCenter,Prod.mk.injEq]

theorem example29 :
    moment [(30,-2),(5,3),(10,6),(15,-3)]= -30 ∧
    balance [(30,-2),(5,3),(10,6),(15,-3)]= -1/2 := by
  norm_num [balance,moment,total]

theorem checkpoint29 :
    moment [(12,-4),(12,4),(30,2),(6,-6)]=24 ∧
    balance [(12,-4),(12,4),(30,2),(6,-6)]=2/5 := by
  norm_num [balance,moment,total]

theorem example30 :
    pointCenter [(2,-1,3),(6,1,1),(4,2,-2)]=(1,1/3) := by
  norm_num [pointCenter,horizontal,vertical,balance,moment,total]

theorem checkpoint30 :
    pointCenter [(5,-2,-3),(3,2,3),(2,-3,-2)]=(-1,-1) := by
  norm_num [pointCenter,horizontal,vertical,balance,moment,total]

theorem exercise254 : balance [(2,1),(4,2)]=5/3 := by
  norm_num [balance,moment,total]

theorem exercise255 : balance [(1,-1),(3,2)]=5/4 := by
  norm_num [balance,moment,total]

theorem exercise256 : balance [(3,0),(3,1),(3,2),(3,6)]=9/4 := by
  norm_num [balance,moment,total]

theorem exercise257 : pointCenter [(1,1,0),(1,0,1),(1,1,1)]=(2/3,2/3) := by
  norm_num [pointCenter,horizontal,vertical,balance,moment,total]

theorem exercise258 : pointCenter [(1,1,0),(4,0,1)]=(1/5,4/5) := by
  norm_num [pointCenter,horizontal,vertical,balance,moment,total]

theorem exercise259 : pointCenter [(1,1,0),(3,2,2)]=(7/4,3/2) := by
  norm_num [pointCenter,horizontal,vertical,balance,moment,total]

def linearCenter (ρ : ℝ → ℝ) (a b : ℝ) :=
  (∫ t in a..b, t*ρ t)/(∫ t in a..b, ρ t)

/-- Law 6.11. In a coordinate normal to a symmetry line x=c, the
reflected strips have equal masses. Their signed moments cancel. -/
theorem law11 (ρ : ℝ → ℝ) (c r : ℝ) (cont : Continuous ρ)
    (sym : ∀ t, ρ (2*c-t)=ρ t) (nz : (∫ t in (c-r)..(c+r), ρ t) ≠ 0) :
    linearCenter ρ (c-r) (c+r)=c := by
  have e := intervalIntegral.integral_comp_sub_left
    (a:=c-r) (b:=c+r) (fun t => t*ρ t) (2*c)
  rw [show 2*c-(c+r)=c-r by ring,show 2*c-(c-r)=c+r by ring] at e
  have j : (fun t => (2*c-t)*ρ (2*c-t))=(fun t => 2*c*ρ t-t*ρ t) := by
    funext t
    rw [sym]; ring
  have i : Continuous (fun t => 2*c*ρ t) := by fun_prop
  have m : Continuous (fun t => t*ρ t) := by fun_prop
  rw [j,intervalIntegral.integral_sub (i.intervalIntegrable _ _) (m.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at e
  rw [linearCenter,div_eq_iff nz]
  linarith

/-- The order of the stored moments matches the coordinate they determine.
The first moment uses distance to the y-axis. -/
def plateArea (f g : ℝ → ℝ) (a b : ℝ) := ∫ x in a..b, f x-g x
def firstX (f g : ℝ → ℝ) (a b : ℝ) := ∫ x in a..b, x*(f x-g x)
def firstY (f g : ℝ → ℝ) (a b : ℝ) := ∫ x in a..b, ((f x)^2-(g x)^2)/2

def centerFrom (m u v : ℝ) := (u/m,v/m)

def centroid (f g : ℝ → ℝ) (a b : ℝ) :=
  centerFrom (plateArea f g a b) (firstX f g a b) (firstY f g a b)

theorem centroidValues (f g : ℝ → ℝ) (a b A X Y : ℝ)
    (area : (∫ x in a..b, f x-g x)=A)
    (mx : (∫ x in a..b, x*(f x-g x))=X)
    (my : (∫ x in a..b, ((f x)^2-(g x)^2)/2)=Y) :
    plateArea f g a b=A ∧ centroid f g a b = (X/A,Y/A) := by
  unfold centroid centerFrom plateArea firstX firstY
  rw [area,mx,my]
  exact ⟨rfl,rfl⟩

/-- Law 6.13. Slice mass and first moments from the midpoint rule
applied exactly across each vertical segment. -/
theorem law13 (f g : ℝ → ℝ) (a b ρ : ℝ) (hρ : ρ ≠ 0) :
    (∫ x in a..b, ρ*(f x-g x))=ρ*plateArea f g a b ∧
    (∫ x in a..b, ρ*(x*(f x-g x)))=ρ*firstX f g a b ∧
    (∫ x in a..b, ρ*((f x+g x)/2*(f x-g x)))=ρ*firstY f g a b ∧
    centerFrom (ρ*plateArea f g a b) (ρ*firstX f g a b) (ρ*firstY f g a b) =
      centroid f g a b := by
  have e : (fun x => (f x+g x)/2*(f x-g x))=(fun x => ((f x)^2-(g x)^2)/2) := by
    funext x; ring
  unfold centroid centerFrom plateArea firstX firstY
  simp only [intervalIntegral.integral_const_mul,e,mul_div_mul_left _ _ hρ]
  <;> simp

/-- Law 6.12. The lower graph is identically zero. -/
theorem law12 (f : ℝ → ℝ) (a b ρ : ℝ) (hρ : ρ ≠ 0) :
    centerFrom (ρ*(∫ x in a..b, f x)) (ρ*(∫ x in a..b, x*f x))
      (ρ*(∫ x in a..b, (f x)^2/2)) = centroid f (fun _ => 0) a b := by
  simpa [plateArea,firstX,firstY] using (law13 f (fun _ => 0) a b ρ hρ).2.2.2

def pappus (A d : ℝ) := A*(2*π*d)

/-- Law 6.14, for nonnegative radii measured from the y-axis. The shell
integral equals area times the length of the centroid's circular path. -/
theorem law14 (f g : ℝ → ℝ) (a b : ℝ) (h : plateArea f g a b ≠ 0) :
    (∫ x in a..b, 2*π*(x*(f x-g x))) =
      pappus (plateArea f g a b) (centroid f g a b).1 := by
  rw [intervalIntegral.integral_const_mul]
  change 2*π*firstX f g a b=plateArea f g a b*(2*π*(firstX f g a b/plateArea f g a b))
  field_simp <;> ring

theorem example34 : pappus (π*2^2) 4=32*π^2 := by unfold pappus; ring

theorem checkpoint34 : pappus (π*1^2) 3=6*π^2 := by unfold pappus; ring

/-- Example 31. Area and first moments for a square-root graph. -/
theorem example31 :
    plateArea Real.sqrt (fun _ => 0) 0 4 = 16/3 ∧
    centroid Real.sqrt (fun _ => 0) 0 4 = (12/5,3/4) := by
  have s : √4=2 := (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have a : (∫ x in (0:ℝ)..4, √x-0)=16/3 := by
    simp only [sub_zero]
    rw [rootMass _ _ le_rfl (by norm_num),s]; norm_num
  have b : (∫ x in (0:ℝ)..4, x*(√x-0))=64/5 := by
    simp only [sub_zero]
    rw [rootMoment _ _ le_rfl (by norm_num),s]; norm_num
  have c : (∫ x in (0:ℝ)..4, ((√x)^2-0^2)/2)=4 := by
    have e : (∫ x in (0:ℝ)..4, ((√x)^2-0^2)/2)=(∫ x in (0:ℝ)..4, x/2) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 4)]
      intro x hx
      simp only [sq_sqrt hx.1,zero_pow (by decide : 2 ≠ 0),sub_zero]
    rw [e,intervalIntegral.integral_div,integral_id]; norm_num
  have h := centroidValues Real.sqrt (fun _ => 0) 0 4 _ _ _ a b c
  norm_num at h ⊢
  exact h

theorem checkpoint31Area :
    (∫ t in (0:ℝ)..2, (t^2)-(0)) = 8/3 := by
  rw [primitiveIntegral (fun t => (t^2)-(0))
    (fun t => (1)*t^3/3) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((hasDerivAt_id' x).pow 3).const_mul (1)).div_const 3).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem checkpoint31FirstX :
    (∫ t in (0:ℝ)..2, t*((t^2)-(0))) = 4 := by
  rw [primitiveIntegral (fun t => t*((t^2)-(0)))
    (fun t => (1)*t^4/4) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((hasDerivAt_id' x).pow 4).const_mul (1)).div_const 4).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem checkpoint31FirstY :
    (∫ t in (0:ℝ)..2, ((t^2)^2-(0)^2)/2) = 16/5 := by
  rw [primitiveIntegral (fun t => ((t^2)^2-(0)^2)/2)
    (fun t => (1/2)*t^5/5) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((hasDerivAt_id' x).pow 5).const_mul (1/2)).div_const 5).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem checkpoint31 :
    plateArea (fun t : ℝ => t^2) (fun t : ℝ => 0) (0) 2 = 8/3 ∧
    centroid (fun t : ℝ => t^2) (fun t : ℝ => 0) (0) 2 = (3/2,6/5) := by
  have h := centroidValues (fun t : ℝ => t^2) (fun t : ℝ => 0) (0) 2 _ _ _
    checkpoint31Area checkpoint31FirstX checkpoint31FirstY
  norm_num at h ⊢
  exact h

theorem example32Area :
    (∫ t in (-2:ℝ)..1, (1-t^2)-(t-1)) = 9/2 := by
  rw [primitiveIntegral (fun t => (1-t^2)-(t-1))
    (fun t => (2)*t/1 + (-1)*t^2/2 + (-1)*t^3/3) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((((hasDerivAt_id' x).const_mul (2)).div_const 1).add ((((hasDerivAt_id' x).pow 2).const_mul (-1)).div_const 2)).add ((((hasDerivAt_id' x).pow 3).const_mul (-1)).div_const 3)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem example32FirstX :
    (∫ t in (-2:ℝ)..1, t*((1-t^2)-(t-1))) = -9/4 := by
  rw [primitiveIntegral (fun t => t*((1-t^2)-(t-1)))
    (fun t => (2)*t^2/2 + (-1)*t^3/3 + (-1)*t^4/4) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((((hasDerivAt_id' x).pow 2).const_mul (2)).div_const 2).add ((((hasDerivAt_id' x).pow 3).const_mul (-1)).div_const 3)).add ((((hasDerivAt_id' x).pow 4).const_mul (-1)).div_const 4)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem example32FirstY :
    (∫ t in (-2:ℝ)..1, ((1-t^2)^2-(t-1)^2)/2) = -27/10 := by
  rw [primitiveIntegral (fun t => ((1-t^2)^2-(t-1)^2)/2)
    (fun t => (1)*t^2/2 + (-3/2)*t^3/3 + (1/2)*t^5/5) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((((hasDerivAt_id' x).pow 2).const_mul (1)).div_const 2).add ((((hasDerivAt_id' x).pow 3).const_mul (-3/2)).div_const 3)).add ((((hasDerivAt_id' x).pow 5).const_mul (1/2)).div_const 5)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem example32 :
    plateArea (fun t : ℝ => 1-t^2) (fun t : ℝ => t-1) (-2) 1 = 9/2 ∧
    centroid (fun t : ℝ => 1-t^2) (fun t : ℝ => t-1) (-2) 1 = (-1/2,-3/5) := by
  have h := centroidValues (fun t : ℝ => 1-t^2) (fun t : ℝ => t-1) (-2) 1 _ _ _
    example32Area example32FirstX example32FirstY
  norm_num at h ⊢
  exact h

theorem checkpoint32Area :
    (∫ t in (-1:ℝ)..3, (6-t^2)-(3-2*t)) = 32/3 := by
  rw [primitiveIntegral (fun t => (6-t^2)-(3-2*t))
    (fun t => (3)*t/1 + (2)*t^2/2 + (-1)*t^3/3) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((((hasDerivAt_id' x).const_mul (3)).div_const 1).add ((((hasDerivAt_id' x).pow 2).const_mul (2)).div_const 2)).add ((((hasDerivAt_id' x).pow 3).const_mul (-1)).div_const 3)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem checkpoint32FirstX :
    (∫ t in (-1:ℝ)..3, t*((6-t^2)-(3-2*t))) = 32/3 := by
  rw [primitiveIntegral (fun t => t*((6-t^2)-(3-2*t)))
    (fun t => (3)*t^2/2 + (2)*t^3/3 + (-1)*t^4/4) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((((hasDerivAt_id' x).pow 2).const_mul (3)).div_const 2).add ((((hasDerivAt_id' x).pow 3).const_mul (2)).div_const 3)).add ((((hasDerivAt_id' x).pow 4).const_mul (-1)).div_const 4)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem checkpoint32FirstY :
    (∫ t in (-1:ℝ)..3, ((6-t^2)^2-(3-2*t)^2)/2) = 416/15 := by
  rw [primitiveIntegral (fun t => ((6-t^2)^2-(3-2*t)^2)/2)
    (fun t => (27/2)*t/1 + (6)*t^2/2 + (-8)*t^3/3 + (1/2)*t^5/5) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((((hasDerivAt_id' x).const_mul (27/2)).div_const 1).add ((((hasDerivAt_id' x).pow 2).const_mul (6)).div_const 2)).add ((((hasDerivAt_id' x).pow 3).const_mul (-8)).div_const 3)).add ((((hasDerivAt_id' x).pow 5).const_mul (1/2)).div_const 5)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem checkpoint32 :
    plateArea (fun t : ℝ => 6-t^2) (fun t : ℝ => 3-2*t) (-1) 3 = 32/3 ∧
    centroid (fun t : ℝ => 6-t^2) (fun t : ℝ => 3-2*t) (-1) 3 = (1,13/5) := by
  have h := centroidValues (fun t : ℝ => 6-t^2) (fun t : ℝ => 3-2*t) (-1) 3 _ _ _
    checkpoint32Area checkpoint32FirstX checkpoint32FirstY
  norm_num at h ⊢
  exact h

theorem example33Area :
    (∫ t in (-2:ℝ)..2, (4-t^2)-(0)) = 32/3 := by
  rw [primitiveIntegral (fun t => (4-t^2)-(0))
    (fun t => (4)*t/1 + (-1)*t^3/3) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((hasDerivAt_id' x).const_mul (4)).div_const 1).add ((((hasDerivAt_id' x).pow 3).const_mul (-1)).div_const 3)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem example33FirstX :
    (∫ t in (-2:ℝ)..2, t*((4-t^2)-(0))) = 0 := by
  rw [primitiveIntegral (fun t => t*((4-t^2)-(0)))
    (fun t => (4)*t^2/2 + (-1)*t^4/4) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((((hasDerivAt_id' x).pow 2).const_mul (4)).div_const 2).add ((((hasDerivAt_id' x).pow 4).const_mul (-1)).div_const 4)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem example33FirstY :
    (∫ t in (-2:ℝ)..2, ((4-t^2)^2-(0)^2)/2) = 256/15 := by
  rw [primitiveIntegral (fun t => ((4-t^2)^2-(0)^2)/2)
    (fun t => (8)*t/1 + (-4)*t^3/3 + (1/2)*t^5/5) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((((hasDerivAt_id' x).const_mul (8)).div_const 1).add ((((hasDerivAt_id' x).pow 3).const_mul (-4)).div_const 3)).add ((((hasDerivAt_id' x).pow 5).const_mul (1/2)).div_const 5)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem example33 :
    plateArea (fun t : ℝ => 4-t^2) (fun t : ℝ => 0) (-2) 2 = 32/3 ∧
    centroid (fun t : ℝ => 4-t^2) (fun t : ℝ => 0) (-2) 2 = (0,8/5) := by
  have h := centroidValues (fun t : ℝ => 4-t^2) (fun t : ℝ => 0) (-2) 2 _ _ _
    example33Area example33FirstX example33FirstY
  norm_num at h ⊢
  exact h

theorem checkpoint33Area :
    (∫ t in (-1:ℝ)..1, (1-t^2)-(0)) = 4/3 := by
  rw [primitiveIntegral (fun t => (1-t^2)-(0))
    (fun t => (1)*t/1 + (-1)*t^3/3) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((hasDerivAt_id' x).const_mul (1)).div_const 1).add ((((hasDerivAt_id' x).pow 3).const_mul (-1)).div_const 3)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem checkpoint33FirstX :
    (∫ t in (-1:ℝ)..1, t*((1-t^2)-(0))) = 0 := by
  rw [primitiveIntegral (fun t => t*((1-t^2)-(0)))
    (fun t => (1)*t^2/2 + (-1)*t^4/4) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((((hasDerivAt_id' x).pow 2).const_mul (1)).div_const 2).add ((((hasDerivAt_id' x).pow 4).const_mul (-1)).div_const 4)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem checkpoint33FirstY :
    (∫ t in (-1:ℝ)..1, ((1-t^2)^2-(0)^2)/2) = 8/15 := by
  rw [primitiveIntegral (fun t => ((1-t^2)^2-(0)^2)/2)
    (fun t => (1/2)*t/1 + (-1)*t^3/3 + (1/2)*t^5/5) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((((hasDerivAt_id' x).const_mul (1/2)).div_const 1).add ((((hasDerivAt_id' x).pow 3).const_mul (-1)).div_const 3)).add ((((hasDerivAt_id' x).pow 5).const_mul (1/2)).div_const 5)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem checkpoint33 :
    plateArea (fun t : ℝ => 1-t^2) (fun t : ℝ => 0) (-1) 1 = 4/3 ∧
    centroid (fun t : ℝ => 1-t^2) (fun t : ℝ => 0) (-1) 1 = (0,2/5) := by
  have h := centroidValues (fun t : ℝ => 1-t^2) (fun t : ℝ => 0) (-1) 1 _ _ _
    checkpoint33Area checkpoint33FirstX checkpoint33FirstY
  norm_num at h ⊢
  exact h

/-! ### Centers of continuously distributed mass -/

theorem exercise260 : linearCenter (fun _ => 1) (-1) 3=1 := by
  unfold linearCenter
  simp only [mul_one]
  rw [integral_id,intervalIntegral.integral_const,smul_eq_mul]; norm_num

theorem exercise261 (L : ℝ) (p : 0 < L) :
    linearCenter (fun t => t^2) 0 L=3*L/4 := by
  unfold linearCenter
  rw [show (fun x : ℝ => x*x^2)=(fun x => x^3) by funext x; ring,
    integral_pow,integral_pow]
  norm_num <;> field_simp <;> ring

/-- Adding the masses and first moments of the two unit subrods. -/
theorem exercise262 :
    ((∫ t in (0:ℝ)..1, 1*t)+(∫ t in (1:ℝ)..2, 2*t)) /
      ((∫ _ in (0:ℝ)..1, (1:ℝ))+(∫ _ in (1:ℝ)..2, (2:ℝ)))=7/6 := by
  rw [springWork,springWork,constantWork,constantWork]; norm_num

theorem firstSineMoment (a b : ℝ) :
    (∫ x in a..b, x*sin x)=(sin b-b*cos b)-(sin a-a*cos a) := by
  refine primitiveIntegral (fun x => x*sin x) (fun x => sin x-x*cos x) a b ?_ (by fun_prop)
  intro x
  refine ((hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (hasDerivAt_cos x))).congr_deriv ?_
  ring

theorem firstCosineMoment (a b : ℝ) :
    (∫ x in a..b, x*cos x)=(b*sin b+cos b)-(a*sin a+cos a) := by
  refine primitiveIntegral (fun x => x*cos x) (fun x => x*sin x+cos x) a b ?_ (by fun_prop)
  intro x
  refine (((hasDerivAt_id' x).mul (hasDerivAt_sin x)).add (hasDerivAt_cos x)).congr_deriv ?_
  ring

theorem exercise263 : linearCenter sin 0 π=π/2 := by
  unfold linearCenter
  rw [firstSineMoment,integral_sin,sin_pi,sin_zero,cos_pi,cos_zero]
  ring

theorem exercise264 : linearCenter cos 0 (π/2)=π/2-1 := by
  unfold linearCenter
  rw [firstCosineMoment,integral_cos,sin_pi_div_two,cos_pi_div_two,sin_zero,cos_zero]
  ring

theorem exercise265 : linearCenter exp 0 2=(exp 2+1)/(exp 2-1) := by
  have e : (∫ x in (0:ℝ)..2, x*exp x)=exp 2+1 := by
    rw [primitiveIntegral (fun t => t*exp t) (fun t => (t-1)*exp t) _ _ ?_ (by fun_prop)]
    · rw [exp_zero]; ring
    · intro x
      exact (((hasDerivAt_id' x).sub_const 1).mul (hasDerivAt_exp x)).congr_deriv (by ring)
  unfold linearCenter
  rw [e,integral_exp,exp_zero]

theorem exercise266 :
    linearCenter (fun x => x^3+x*exp (-x)) 0 1=
      (11/5-5*exp (-1))/(5/4-2*exp (-1)) := by
  have e : (∫ t in (0:ℝ)..1, t*(t^3+t*exp (-t)))=11/5-5*exp (-1) := by
    rw [primitiveIntegral (fun t => t*(t^3+t*exp (-t)))
      (fun t => t^5/5-(t^2+2*t+2)*exp (-t)) _ _ ?_ (by fun_prop)]
    · norm_num <;> ring
    · intro x
      have i := hasDerivAt_id' x
      have j := (((i.pow 2).add (i.const_mul 2)).add_const 2).mul i.neg.exp
      refine (((i.pow 5).div_const 5).sub j).congr_deriv ?_
      norm_num [Pi.add_apply,Pi.pow_apply,Pi.neg_apply] <;> ring
  have m : (∫ t in (0:ℝ)..1, t^3+t*exp (-t))=5/4-2*exp (-1) := by
    have a : Continuous (fun t : ℝ => t^3) := by fun_prop
    have b : Continuous (fun t : ℝ => t*exp (-t)) := by fun_prop
    rw [intervalIntegral.integral_add (a.intervalIntegrable _ _) (b.intervalIntegrable _ _),
      integral_pow,firstDecayMoment]
    norm_num <;> ring
  unfold linearCenter; rw [e,m]

theorem exercise267 :
    linearCenter (fun x => x*sin x) 0 π=(π^2-4)/π := by
  have e : (∫ t in (0:ℝ)..π, t*(t*sin t))=π^2-4 := by
    rw [primitiveIntegral (fun t => t*(t*sin t))
      (fun t => (2-t^2)*cos t+2*t*sin t) _ _ ?_ (by fun_prop)]
    · rw [cos_pi,cos_zero,sin_pi,sin_zero]; ring
    · intro x
      have i := hasDerivAt_id' x
      have j := ((i.pow 2).const_sub 2).mul (hasDerivAt_cos x)
      refine (j.add ((i.const_mul 2).mul (hasDerivAt_sin x))).congr_deriv ?_
      norm_num [Pi.pow_apply] <;> ring
  have m : (∫ t in (0:ℝ)..π, t*sin t)=π := by
    rw [firstSineMoment,cos_pi,cos_zero,sin_pi,sin_zero]; ring
  unfold linearCenter; rw [e,m]

theorem exercise268 : linearCenter Real.sqrt 1 4=93/35 := by
  unfold linearCenter
  rw [rootMoment _ _ zero_le_one (by norm_num),rootMass _ _ zero_le_one (by norm_num),
    show √4=2 from (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
  norm_num

theorem firstLogMoment (b : ℝ) (p : 1 ≤ b) :
    (∫ x in (1:ℝ)..b, x*log x) = b^2*log b/2-b^2/4+1/4 := by
  refine (primitiveOn (fun x => x*log x) (fun x => x^2*log x/2-x^2/4) p ?_ ?_ ?_).trans ?_
  · intro x hx
    have q := one_pos.trans hx.1
    have d := (hasDerivAt_id' x).pow 2
    refine (((d.mul (hasDerivAt_log q.ne')).div_const 2).sub (d.div_const 4)).congr_deriv ?_
    norm_num [Pi.pow_apply] <;> field_simp <;> ring
  · intro x hx
    have q := one_pos.trans_le hx.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · intro x hx
    have q := one_pos.trans_le hx.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · rw [log_one]; ring

theorem exercise269 : linearCenter log 1 (exp 1)=((exp 1)^2+1)/4 := by
  unfold linearCenter
  have m : (∫ t in (1:ℝ)..exp 1, log t)=1 := by
    rw [integral_log,log_exp,log_one]; ring
  rw [firstLogMoment _ (one_le_exp (by norm_num)),m,log_exp]
  ring

theorem exercise270PlateArea :
    (∫ t in (0:ℝ)..1, (1:ℝ)-0) = 1 := by
  rw [primitiveIntegral (fun t => (1)-(0))
    (fun t => (1)*t/1) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((hasDerivAt_id' x).const_mul (1)).div_const 1).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise270PlateFirstX :
    (∫ t in (0:ℝ)..1, t*((1)-(0))) = 1/2 := by
  rw [primitiveIntegral (fun t => t*((1)-(0)))
    (fun t => (1)*t^2/2) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((hasDerivAt_id' x).pow 2).const_mul (1)).div_const 2).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise270PlateFirstY :
    (∫ t in (0:ℝ)..1, ((1:ℝ)^2-0^2)/2) = 1/2 := by
  rw [primitiveIntegral (fun t => ((1)^2-(0)^2)/2)
    (fun t => (1/2)*t/1) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((hasDerivAt_id' x).const_mul (1/2)).div_const 1).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise270Plate :
    plateArea (fun t : ℝ => 1) (fun t : ℝ => 0) (0) 1 = 1 ∧
    centroid (fun t : ℝ => 1) (fun t : ℝ => 0) (0) 1 = (1/2,1/2) := by
  have h := centroidValues (fun t : ℝ => 1) (fun t : ℝ => 0) (0) 1 _ _ _
    exercise270PlateArea exercise270PlateFirstX exercise270PlateFirstY
  norm_num at h ⊢
  exact h

theorem exercise270 :
    centerFrom (7*plateArea (fun _ => 1) (fun _ => 0) 0 1)
      (7*firstX (fun _ => 1) (fun _ => 0) 0 1)
      (7*firstY (fun _ => 1) (fun _ => 0) 0 1)=(1/2,1/2) := by
  exact (law13 (fun _ => 1) (fun _ => 0) 0 1 7 (by norm_num)).2.2.2.trans exercise270Plate.2

/-! ### Rescaling a region without recomputing its three integrals -/

/-- The area and both first moments of the region from the axis to f. -/
def HasMoments (f : ℝ → ℝ) (l r A X Y : ℝ) : Prop :=
  (∫ x in l..r, f x)=A ∧ (∫ x in l..r, x*f x)=X ∧
  (∫ x in l..r, (f x)^2/2)=Y

theorem HasMoments.center {f : ℝ → ℝ} {l r A X Y : ℝ} (h : HasMoments f l r A X Y) :
    plateArea f (fun _ => 0) l r=A ∧ centroid f (fun _ => 0) l r=(X/A,Y/A) := by
  apply centroidValues f (fun _ => 0) l r A X Y
  · simpa using h.1
  · simpa using h.2.1
  · simpa using h.2.2

theorem stretchIntegral (f : ℝ → ℝ) (l r a : ℝ) (p : 0 < a) :
    (∫ x in a*l..a*r, f (x/a))=a*(∫ x in l..r, f x) := by
  rw [intervalIntegral.integral_comp_div f p.ne',smul_eq_mul,
    show a*l/a=l by field_simp,show a*r/a=r by field_simp]

theorem HasMoments.stretch {f : ℝ → ℝ} {l r A X Y : ℝ}
    (h : HasMoments f l r A X Y) (a b : ℝ) (p : 0 < a) :
    HasMoments (fun x => b*f (x/a)) (a*l) (a*r) (a*b*A) (a^2*b*X) (a*b^2*Y) := by
  unfold HasMoments
  refine ⟨?_,?_,?_⟩
  · rw [intervalIntegral.integral_const_mul,stretchIntegral f l r a p,h.1]; ring
  · have e : (fun x => x*(b*f (x/a)))=(fun x => (a*b)*(x/a*f (x/a))) := by
      funext x; field_simp <;> ring
    rw [e,intervalIntegral.integral_const_mul,
      stretchIntegral (fun t => t*f t) l r a p,h.2.1]
    ring
  · have e : (fun x => (b*f (x/a))^2/2)=(fun x => b^2*((f (x/a))^2/2)) := by
      funext x; ring
    rw [e,intervalIntegral.integral_const_mul,
      stretchIntegral (fun t => (f t)^2/2) l r a p,h.2.2]
    ring

theorem unitTriangle : HasMoments (fun x => 1-x) 0 1 (1/2) (1/6) (1/6) := by
  unfold HasMoments
  refine ⟨?_,?_,?_⟩
  · rw [primitiveIntegral (fun x => 1-x) (fun x => x-x^2/2) _ _ ?_ (by fun_prop)]
    · norm_num
    · intro x
      have i := hasDerivAt_id' x
      refine (i.sub ((i.pow 2).div_const 2)).congr_deriv ?_
      norm_num <;> ring
  · rw [primitiveIntegral (fun x => x*(1-x)) (fun x => x^2/2-x^3/3) _ _ ?_ (by fun_prop)]
    · norm_num
    · intro x
      have i := hasDerivAt_id' x
      refine (((i.pow 2).div_const 2).sub ((i.pow 3).div_const 3)).congr_deriv ?_
      norm_num <;> ring
  · rw [primitiveIntegral (fun x => (1-x)^2/2) (fun x => -(1-x)^3/6) _ _ ?_ (by fun_prop)]
    · norm_num
    · intro x
      refine ((((hasDerivAt_id' x).const_sub 1).pow 3).neg.div_const 6).congr_deriv ?_
      norm_num <;> ring_nf <;> simp

theorem exercise271 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    3*plateArea (fun t => b*(1-t/a)) (fun _ => 0) 0 a=3*a*b/2 ∧
    centroid (fun t => b*(1-t/a)) (fun _ => 0) 0 a=(a/3,b/3) := by
  have h := (unitTriangle.stretch a b ha).center
  rw [mul_zero,mul_one] at h
  constructor
  · rw [h.1]; ring
  · rw [h.2]
    apply Prod.ext <;> dsimp <;> field_simp <;> ring

theorem oddCosineMoment :
    (∫ x in (-(π/2))..π/2, x*cos x)=0 := by
  rw [firstCosineMoment,sin_neg,cos_neg]; ring

theorem exercise272 :
    2*plateArea cos (fun t => -cos t) (-(π/2)) (π/2)=8 ∧
    centroid cos (fun t => -cos t) (-(π/2)) (π/2)=(0,0) := by
  have h : (fun t => cos t- -cos t)=(fun t => 2*cos t) := by funext t; ring
  have a : plateArea cos (fun t => -cos t) (-(π/2)) (π/2)=4 := by
    unfold plateArea
    rw [h,intervalIntegral.integral_const_mul,integral_cos,sin_neg,sin_pi_div_two]; ring
  have u : firstX cos (fun t => -cos t) (-(π/2)) (π/2)=0 := by
    unfold firstX
    rw [show (fun t => t*(cos t- -cos t))=(fun t => 2*(t*cos t)) by funext t; ring,
      intervalIntegral.integral_const_mul,oddCosineMoment,mul_zero]
  have v : firstY cos (fun t => -cos t) (-(π/2)) (π/2)=0 := by simp [firstY]
  unfold centroid centerFrom
  rw [a,u,v]
  norm_num

theorem exercise273 :
    plateArea (fun x => cos (2*x)) (fun _ => 0) (-π/4) (π/4)=1 ∧
    centroid (fun x => cos (2*x)) (fun _ => 0) (-π/4) (π/4)=(0,π/8) := by
  have h : HasMoments cos (-(π/2)) (π/2) 2 0 (π/4) := by
    refine ⟨?_,oddCosineMoment,?_⟩
    · rw [integral_cos,sin_neg,sin_pi_div_two]; ring
    · rw [intervalIntegral.integral_div,integral_cos_sq,cos_neg,cos_pi_div_two]; ring
  have e := (h.stretch (1/2) 1 (by norm_num)).center
  rw [show (1/2:ℝ)*(-(π/2))= -π/4 by ring,
    show (1/2:ℝ)*(π/2)=π/4 by ring,
    show (fun x : ℝ => 1*cos (x/(1/2)))=(fun x => cos (2*x)) by
      funext x; rw [one_mul]; congr 1; ring] at e
  constructor
  · rw [e.1]; norm_num
  · rw [e.2]; apply Prod.ext <;> dsimp <;> field_simp <;> ring

theorem exercise274Area :
    (∫ t in (0:ℝ)..1, (2*t^2)-(0)) = 2/3 := by
  rw [primitiveIntegral (fun t => (2*t^2)-(0))
    (fun t => (2)*t^3/3) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((hasDerivAt_id' x).pow 3).const_mul (2)).div_const 3).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise274FirstX :
    (∫ t in (0:ℝ)..1, t*((2*t^2)-(0))) = 1/2 := by
  rw [primitiveIntegral (fun t => t*((2*t^2)-(0)))
    (fun t => (2)*t^4/4) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((hasDerivAt_id' x).pow 4).const_mul (2)).div_const 4).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise274FirstY :
    (∫ t in (0:ℝ)..1, ((2*t^2)^2-(0)^2)/2) = 2/5 := by
  rw [primitiveIntegral (fun t => ((2*t^2)^2-(0)^2)/2)
    (fun t => (2)*t^5/5) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((hasDerivAt_id' x).pow 5).const_mul (2)).div_const 5).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise274 :
    plateArea (fun t : ℝ => 2*t^2) (fun t : ℝ => 0) (0) 1 = 2/3 ∧
    centroid (fun t : ℝ => 2*t^2) (fun t : ℝ => 0) (0) 1 = (3/4,3/5) := by
  have h := centroidValues (fun t : ℝ => 2*t^2) (fun t : ℝ => 0) (0) 1 _ _ _
    exercise274Area exercise274FirstX exercise274FirstY
  norm_num at h ⊢
  exact h

theorem exercise275Area :
    (∫ t in (-2:ℝ)..2, (5)-(5/4*t^2)) = 40/3 := by
  rw [primitiveIntegral (fun t => (5)-(5/4*t^2))
    (fun t => (5)*t/1 + (-5/4)*t^3/3) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((hasDerivAt_id' x).const_mul (5)).div_const 1).add ((((hasDerivAt_id' x).pow 3).const_mul (-5/4)).div_const 3)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise275FirstX :
    (∫ t in (-2:ℝ)..2, t*((5)-(5/4*t^2))) = 0 := by
  rw [primitiveIntegral (fun t => t*((5)-(5/4*t^2)))
    (fun t => (5)*t^2/2 + (-5/4)*t^4/4) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((((hasDerivAt_id' x).pow 2).const_mul (5)).div_const 2).add ((((hasDerivAt_id' x).pow 4).const_mul (-5/4)).div_const 4)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise275FirstY :
    (∫ t in (-2:ℝ)..2, ((5)^2-(5/4*t^2)^2)/2) = 40 := by
  rw [primitiveIntegral (fun t => ((5)^2-(5/4*t^2)^2)/2)
    (fun t => (25/2)*t/1 + (-25/32)*t^5/5) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((hasDerivAt_id' x).const_mul (25/2)).div_const 1).add ((((hasDerivAt_id' x).pow 5).const_mul (-25/32)).div_const 5)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise275 :
    plateArea (fun t : ℝ => 5) (fun t : ℝ => 5/4*t^2) (-2) 2 = 40/3 ∧
    centroid (fun t : ℝ => 5) (fun t : ℝ => 5/4*t^2) (-2) 2 = (0,3) := by
  have h := centroidValues (fun t : ℝ => 5) (fun t : ℝ => 5/4*t^2) (-2) 2 _ _ _
    exercise275Area exercise275FirstX exercise275FirstY
  norm_num at h ⊢
  exact h

theorem logSquareArea :
    (∫ x in (1:ℝ)..4, (log x)^2)=4*(log 4)^2-8*log 4+6 := by
  refine (primitiveOn (fun t => (log t)^2)
    (fun t => t*((log t)^2-2*log t+2)) (by norm_num : (1:ℝ) ≤ 4) ?_ ?_ ?_).trans ?_
  · intro x hx
    have p := one_pos.trans hx.1
    have d := hasDerivAt_log p.ne'
    refine ((hasDerivAt_id' x).mul (((d.pow 2).sub (d.const_mul 2)).add_const 2)).congr_deriv ?_
    norm_num [Pi.sub_apply,Pi.pow_apply] <;> field_simp <;> ring
  · intro x hx
    have p := one_pos.trans_le hx.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · intro x hx
    have p := one_pos.trans_le hx.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · rw [log_one]; ring

theorem exercise276 :
    plateArea Real.sqrt log 1 4=23/3-4*log 4 ∧
    centroid Real.sqrt log 1 4=
      ((323/20-8*log 4)/(23/3-4*log 4),
       (3/4+4*log 4-2*(log 4)^2)/(23/3-4*log 4)) := by
  have h : ContinuousOn log (Set.uIcc (1:ℝ) 4) := by
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 4)]
    intro x hx
    exact (continuousAt_log (one_pos.trans_le hx.1).ne').continuousWithinAt
  have s : √4=2 := (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  apply centroidValues Real.sqrt log 1 4 _ _ _
  · rw [intervalIntegral.integral_sub (continuous_sqrt.intervalIntegrable _ _)
      h.intervalIntegrable,rootMass _ _ zero_le_one (by norm_num),integral_log,s,sqrt_one,log_one]
    ring
  · rw [show (fun x : ℝ => x*(√x-log x))=(fun x => x*√x-x*log x) by funext x; ring,
      intervalIntegral.integral_sub (f:=fun t : ℝ => t*√t) (g:=fun t => t*log t)
        ((continuous_id.mul continuous_sqrt).intervalIntegrable _ _)
        (continuousOn_id.mul h).intervalIntegrable,
      firstLogMoment _ (by norm_num),rootMoment _ _ zero_le_one (by norm_num),s,sqrt_one]
    ring
  · have e : (∫ x in (1:ℝ)..4, ((√x)^2-(log x)^2)/2)=
        ∫ x in (1:ℝ)..4, (x-(log x)^2)/2 := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 4)]
      intro x hx
      simp only [sq_sqrt (zero_le_one.trans hx.1)]
    rw [e,intervalIntegral.integral_div,
      intervalIntegral.integral_sub (f:=fun t : ℝ => t) (g:=fun t => (log t)^2)
        (continuous_id.intervalIntegrable _ _)
        (h.pow 2).intervalIntegrable,integral_id,logSquareArea]
    ring

/-! ### Ellipses, disks and annuli -/

def cap (x : ℝ) := √(1-x^2)

theorem capEven (x : ℝ) : cap (-x)=cap x := by unfold cap; rw [neg_sq]

theorem quarterArea : (∫ x in (0:ℝ)..1, cap x)=π/4 := by
  have c : Continuous cap := by unfold cap; fun_prop
  have s := intervalIntegral.integral_comp_neg (a:=0) (b:=1) cap
  simp only [capEven,neg_zero] at s
  have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (c.intervalIntegrable (-1) 0) (c.intervalIntegrable 0 1)
  have f : (∫ x in (-1:ℝ)..1, cap x)=π/2 := integral_sqrt_one_sub_sq
  linarith

theorem capFirst (a : ℝ) (ha : -1 ≤ a) (hb : a ≤ 1) :
    (∫ x in a..1, x*cap x)=(cap a)^3/3 := by
  refine (primitiveOn (fun t => t*cap t) (fun t => -((cap t)^3)/3) hb ?_
    (by unfold cap; fun_prop) (by unfold cap; fun_prop)).trans ?_
  · intro x hx
    have q : 0 < 1-x^2 := by
      nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr (ha.trans_lt hx.1))]
    have d := (((hasDerivAt_id' x).pow 2).const_sub 1).sqrt (by exact q.ne')
    unfold cap
    refine ((d.pow 3).neg.div_const 3).congr_deriv ?_
    norm_num [Pi.pow_apply] <;> field_simp <;> ring
  · have h : cap 1=0 := by norm_num [cap]
    rw [h]; ring

theorem capSecond (a : ℝ) (ha : -1 ≤ a) (hb : a ≤ 1) :
    (∫ x in a..1, (cap x)^2/2)=1/3-a/2+a^3/6 := by
  have e : (∫ x in a..1, (cap x)^2/2)=(∫ x in a..1, (1-x^2)/2) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hb]
    intro x hx
    have p : 0 ≤ 1-x^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr (ha.trans hx.1))]
    simp only [cap,sq_sqrt p]
  rw [e,primitiveIntegral (fun x => (1-x^2)/2) (fun x => x/2-x^3/6) _ _ ?_ (by fun_prop)]
  · ring
  · intro x
    have i := hasDerivAt_id' x
    refine ((i.div_const 2).sub ((i.pow 3).div_const 6)).congr_deriv ?_
    norm_num <;> ring

theorem unitQuarter : HasMoments cap 0 1 (π/4) (1/3) (1/3) := by
  refine ⟨quarterArea,?_,?_⟩
  · rw [capFirst _ (by norm_num) (by norm_num)]
    norm_num [cap]
  · rw [capSecond _ (by norm_num) (by norm_num)]; norm_num

theorem unitHalf : HasMoments cap (-1) 1 (π/2) 0 (2/3) := by
  refine ⟨integral_sqrt_one_sub_sq,?_,?_⟩
  · rw [capFirst _ (by norm_num) (by norm_num)]
    norm_num [cap]
  · rw [capSecond _ (by norm_num) (by norm_num)]; norm_num

theorem halfDisk (r : ℝ) (hr : 0 < r) :
    HasMoments (fun t => r*cap (t/r)) (-r) r (π*r^2/2) 0 (2*r^3/3) := by
  have h := unitHalf.stretch r r hr
  rw [mul_neg_one,mul_one,show r*r*(π/2)=π*r^2/2 by ring,mul_zero,
    show r*r^2*(2/3)=2*r^3/3 by ring] at h
  exact h

theorem exercise277 :
    plateArea (fun t => 3*cap (t/2)) (fun _ => 0) (-2) 2=3*π ∧
    centroid (fun t => 3*cap (t/2)) (fun _ => 0) (-2) 2=(0,4/π) := by
  have h := (unitHalf.stretch 2 3 (by norm_num)).center
  rw [mul_neg_one,mul_one] at h
  constructor
  · rw [h.1]; ring
  · rw [h.2]; apply Prod.ext <;> dsimp <;> field_simp <;> ring

theorem exercise278 :
    plateArea (fun t => 3*cap (t/2)) (fun _ => 0) 0 2=3*π/2 ∧
    centroid (fun t => 3*cap (t/2)) (fun _ => 0) 0 2=(8/(3*π),4/π) := by
  have h := (unitQuarter.stretch 2 3 (by norm_num)).center
  rw [mul_zero,mul_one] at h
  constructor
  · rw [h.1]; ring
  · rw [h.2]; apply Prod.ext <;> dsimp <;> field_simp <;> ring

theorem exercise279Area :
    (∫ t in (0:ℝ)..1, (t^2)-(t^4)) = 2/15 := by
  rw [primitiveIntegral (fun t => (t^2)-(t^4))
    (fun t => (1)*t^3/3 + (-1)*t^5/5) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((((hasDerivAt_id' x).pow 3).const_mul (1)).div_const 3).add ((((hasDerivAt_id' x).pow 5).const_mul (-1)).div_const 5)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise279FirstX :
    (∫ t in (0:ℝ)..1, t*((t^2)-(t^4))) = 1/12 := by
  rw [primitiveIntegral (fun t => t*((t^2)-(t^4)))
    (fun t => (1)*t^4/4 + (-1)*t^6/6) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((((hasDerivAt_id' x).pow 4).const_mul (1)).div_const 4).add ((((hasDerivAt_id' x).pow 6).const_mul (-1)).div_const 6)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise279FirstY :
    (∫ t in (0:ℝ)..1, ((t^2)^2-(t^4)^2)/2) = 2/45 := by
  rw [primitiveIntegral (fun t => ((t^2)^2-(t^4)^2)/2)
    (fun t => (1/2)*t^5/5 + (-1/2)*t^9/9) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((((hasDerivAt_id' x).pow 5).const_mul (1/2)).div_const 5).add ((((hasDerivAt_id' x).pow 9).const_mul (-1/2)).div_const 9)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise279 :
    plateArea (fun t : ℝ => t^2) (fun t : ℝ => t^4) (0) 1 = 2/15 ∧
    centroid (fun t : ℝ => t^2) (fun t : ℝ => t^4) (0) 1 = (5/8,1/3) := by
  have h := centroidValues (fun t : ℝ => t^2) (fun t : ℝ => t^4) (0) 1 _ _ _
    exercise279Area exercise279FirstX exercise279FirstY
  norm_num at h ⊢
  exact h

theorem exercise285 :
    plateArea cap (fun _ => 0) 0 1=π/4 ∧
    centroid cap (fun _ => 0) 0 1=(4/(3*π),4/(3*π)) := by
  refine ⟨unitQuarter.center.1,?_⟩
  rw [unitQuarter.center.2]
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

/-- Two congruent triangles joined at the vertical line x=1. -/
theorem exercise286LeftArea :
    (∫ t in (0:ℝ)..1, (t)-(0)) = 1/2 := by
  rw [primitiveIntegral (fun t => (t)-(0))
    (fun t => (1)*t^2/2) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((hasDerivAt_id' x).pow 2).const_mul (1)).div_const 2).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise286LeftFirstX :
    (∫ t in (0:ℝ)..1, t*((t)-(0))) = 1/3 := by
  rw [primitiveIntegral (fun t => t*((t)-(0)))
    (fun t => (1)*t^3/3) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((hasDerivAt_id' x).pow 3).const_mul (1)).div_const 3).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise286LeftFirstY :
    (∫ t in (0:ℝ)..1, ((t)^2-(0)^2)/2) = 1/6 := by
  rw [primitiveIntegral (fun t => ((t)^2-(0)^2)/2)
    (fun t => (1/2)*t^3/3) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((hasDerivAt_id' x).pow 3).const_mul (1/2)).div_const 3).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise286Left :
    plateArea (fun t : ℝ => t) (fun t : ℝ => 0) (0) 1 = 1/2 ∧
    centroid (fun t : ℝ => t) (fun t : ℝ => 0) (0) 1 = (2/3,1/3) := by
  have h := centroidValues (fun t : ℝ => t) (fun t : ℝ => 0) (0) 1 _ _ _
    exercise286LeftArea exercise286LeftFirstX exercise286LeftFirstY
  norm_num at h ⊢
  exact h

theorem exercise286RightArea :
    (∫ t in (1:ℝ)..2, (2-t)-(0)) = 1/2 := by
  rw [primitiveIntegral (fun t => (2-t)-(0))
    (fun t => (2)*t/1 + (-1)*t^2/2) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((hasDerivAt_id' x).const_mul (2)).div_const 1).add ((((hasDerivAt_id' x).pow 2).const_mul (-1)).div_const 2)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise286RightFirstX :
    (∫ t in (1:ℝ)..2, t*((2-t)-(0))) = 2/3 := by
  rw [primitiveIntegral (fun t => t*((2-t)-(0)))
    (fun t => (2)*t^2/2 + (-1)*t^3/3) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((((hasDerivAt_id' x).pow 2).const_mul (2)).div_const 2).add ((((hasDerivAt_id' x).pow 3).const_mul (-1)).div_const 3)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise286RightFirstY :
    (∫ t in (1:ℝ)..2, ((2-t)^2-(0)^2)/2) = 1/6 := by
  rw [primitiveIntegral (fun t => ((2-t)^2-(0)^2)/2)
    (fun t => (2)*t/1 + (-2)*t^2/2 + (1/2)*t^3/3) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((((hasDerivAt_id' x).const_mul (2)).div_const 1).add ((((hasDerivAt_id' x).pow 2).const_mul (-2)).div_const 2)).add ((((hasDerivAt_id' x).pow 3).const_mul (1/2)).div_const 3)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise286Right :
    plateArea (fun t : ℝ => 2-t) (fun t : ℝ => 0) (1) 2 = 1/2 ∧
    centroid (fun t : ℝ => 2-t) (fun t : ℝ => 0) (1) 2 = (4/3,1/3) := by
  have h := centroidValues (fun t : ℝ => 2-t) (fun t : ℝ => 0) (1) 2 _ _ _
    exercise286RightArea exercise286RightFirstX exercise286RightFirstY
  norm_num at h ⊢
  exact h

theorem exercise286 :
    plateArea (fun t => t) (fun _ => 0) 0 1+
      plateArea (fun t => 2-t) (fun _ => 0) 1 2=1 ∧
    pointCenter [(1/2,2/3,1/3),(1/2,4/3,1/3)]=(1,1/3) := by
  rw [exercise286Left.1,exercise286Right.1]
  norm_num [pointCenter,horizontal,vertical,balance,moment,total]

theorem exercise287Area :
    (∫ t in (0:ℝ)..1, (t)-(t^2)) = 1/6 := by
  rw [primitiveIntegral (fun t => (t)-(t^2))
    (fun t => (1)*t^2/2 + (-1)*t^3/3) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((((hasDerivAt_id' x).pow 2).const_mul (1)).div_const 2).add ((((hasDerivAt_id' x).pow 3).const_mul (-1)).div_const 3)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise287FirstX :
    (∫ t in (0:ℝ)..1, t*((t)-(t^2))) = 1/12 := by
  rw [primitiveIntegral (fun t => t*((t)-(t^2)))
    (fun t => (1)*t^3/3 + (-1)*t^4/4) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((((hasDerivAt_id' x).pow 3).const_mul (1)).div_const 3).add ((((hasDerivAt_id' x).pow 4).const_mul (-1)).div_const 4)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise287FirstY :
    (∫ t in (0:ℝ)..1, ((t)^2-(t^2)^2)/2) = 1/15 := by
  rw [primitiveIntegral (fun t => ((t)^2-(t^2)^2)/2)
    (fun t => (1/2)*t^3/3 + (-1/2)*t^5/5) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((((hasDerivAt_id' x).pow 3).const_mul (1/2)).div_const 3).add ((((hasDerivAt_id' x).pow 5).const_mul (-1/2)).div_const 5)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise287 :
    plateArea (fun t : ℝ => t) (fun t : ℝ => t^2) (0) 1 = 1/6 ∧
    centroid (fun t : ℝ => t) (fun t : ℝ => t^2) (0) 1 = (1/2,2/5) := by
  have h := centroidValues (fun t : ℝ => t) (fun t : ℝ => t^2) (0) 1 _ _ _
    exercise287Area exercise287FirstX exercise287FirstY
  norm_num at h ⊢
  exact h

/-- The area and signed vertical moment after removing the inner half-disk. -/
def halfRingArea (R r : ℝ) := π*R^2/2-π*r^2/2
def halfRingMoment (R r : ℝ) := 2*R^3/3-2*r^3/3

theorem halfRingSubtraction (R r : ℝ) (hR : 0 < R) (hr : 0 < r) :
    plateArea (fun x => R*cap (x/R)) (fun _ => 0) (-R) R -
      plateArea (fun x => r*cap (x/r)) (fun _ => 0) (-r) r = halfRingArea R r ∧
    firstY (fun x => R*cap (x/R)) (fun _ => 0) (-R) R -
      firstY (fun x => r*cap (x/r)) (fun _ => 0) (-r) r = halfRingMoment R r := by
  constructor
  · rw [(halfDisk R hR).center.1,(halfDisk r hr).center.1] <;> rfl
  · simp only [firstY,zero_pow (by decide : 2 ≠ 0),sub_zero,
      (halfDisk R hR).2.2,(halfDisk r hr).2.2,halfRingMoment]

theorem exercise288 :
    2*halfRingArea 2 1=3*π ∧
    centerFrom (2*halfRingArea 2 1) 0 (halfRingMoment 2 1- halfRingMoment 2 1)=(0,0) := by
  constructor
  · unfold halfRingArea; ring
  · simp [centerFrom]

theorem exercise289 :
    halfRingArea 2 1=3*π/2 ∧
    centerFrom (halfRingArea 2 1) 0 (halfRingMoment 2 1)=(0,28/(9*π)) := by
  unfold halfRingArea halfRingMoment centerFrom
  constructor
  · ring
  · apply Prod.ext <;> dsimp <;> field_simp <;> ring

/-! ### Pappus volumes and generalized centroids -/

theorem ramp (m : ℝ) (hm : 0 < m) :
    plateArea (fun x => m*x) (fun _ => 0) 0 1=m/2 ∧
    centroid (fun x => m*x) (fun _ => 0) 0 1=(2/3,m/3) := by
  have a : (∫ t in (0:ℝ)..1, m*t-0)=m/2 := by
    simp only [sub_zero]
    rw [springWork]; ring
  have u : (∫ t in (0:ℝ)..1, t*(m*t-0))=m/3 := by
    rw [show (fun t => t*(m*t-0))=(fun t => m*t^2) by funext t; ring,
      intervalIntegral.integral_const_mul,integral_pow]
    norm_num <;> ring
  have v : (∫ t in (0:ℝ)..1, ((m*t)^2-0^2)/2)=m^2/6 := by
    simp only [sub_zero,zero_pow (by decide : 2 ≠ 0),mul_pow]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_pow]
    norm_num <;> ring
  have d := centroidValues (fun x => m*x) (fun _ => 0) 0 1 _ _ _ a u v
  refine ⟨d.1,?_⟩
  rw [d.2]
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

theorem exercise280 (m : ℝ) (hm : 0 < m) :
    pappus (plateArea (fun x => m*x) (fun _ => 0) 0 1)
      (centroid (fun x => m*x) (fun _ => 0) 0 1).2=π*m^2/3 := by
  rw [(ramp m hm).1,(ramp m hm).2]; unfold pappus; dsimp; ring

theorem exercise281 (m : ℝ) (hm : 0 < m) :
    pappus (plateArea (fun x => m*x) (fun _ => 0) 0 1)
      (centroid (fun x => m*x) (fun _ => 0) 0 1).1=2*π*m/3 := by
  rw [(ramp m hm).1,(ramp m hm).2]; unfold pappus; dsimp; ring

theorem exercise282 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    pappus (plateArea (fun t => b*(1-t/a)) (fun _ => 0) 0 a)
      (centroid (fun t => b*(1-t/a)) (fun _ => 0) 0 a).1=π*a^2*b/3 := by
  obtain ⟨h,c⟩ := exercise271 a b ha hb
  have e : plateArea (fun t => b*(1-t/a)) (fun _ => 0) 0 a=a*b/2 := by linarith
  rw [c,e]; unfold pappus; dsimp; ring

theorem exercise283 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    centroid (fun _ => b) (fun _ => 0) 0 a=(a/2,b/2) ∧
    pappus (a*b) (a/2)=π*a^2*b := by
  constructor
  · have d : HasMoments (fun _ => 1) 0 1 1 (1/2) (1/2) :=
      ⟨by simpa using exercise270PlateArea,by simpa using exercise270PlateFirstX,
        by simpa using exercise270PlateFirstY⟩
    have h := (d.stretch a b ha).center.2
    simp only [mul_zero,mul_one] at h
    rw [h]; apply Prod.ext <;> dsimp <;> field_simp <;> ring
  · unfold pappus; ring

theorem exercise284 (r : ℝ) (hr : 0 < r) :
    (centroid (fun x => r*cap (x/r)) (fun _ => 0) (-r) r).2=4*r/(3*π) ∧
    pappus (π*r^2/2) (4*r/(3*π))=4*π*r^3/3 := by
  have p := pi_pos
  constructor
  · rw [(halfDisk r hr).center.2]
    dsimp; field_simp <;> ring
  · unfold pappus; field_simp <;> ring

theorem unitPowerIntegral (a : ℝ) (ha : 0 ≤ a) :
    (∫ t in (0:ℝ)..1, t^a)=1/(a+1) := by
  rw [integral_rpow (Or.inl (by linarith : -1 < a)),one_rpow,
    zero_rpow (by linarith : a+1 ≠ 0),sub_zero]

theorem powerMoments (a : ℝ) (ha : 0 ≤ a) :
    HasMoments (fun x : ℝ => x^a) 0 1 (1/(a+1)) (1/(a+2)) (1/(2*(2*a+1))) := by
  refine ⟨unitPowerIntegral a ha,?_,?_⟩
  · have e : (∫ t in (0:ℝ)..1, t*t^a)=(∫ t in (0:ℝ)..1, t^(a+1)) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le zero_le_one]
      intro t ht
      change t*t^a=t^(a+1)
      rw [rpow_add_of_nonneg ht.1 ha zero_le_one,rpow_one,mul_comm]
    rw [e,unitPowerIntegral _ (by positivity),show a+1+1=a+2 by ring]
  · have e : (∫ t in (0:ℝ)..1, (t^a)^2)=(∫ t in (0:ℝ)..1, t^(2*a)) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le zero_le_one]
      intro t ht
      change (t^a)^2=t^(2*a)
      rw [two_mul,rpow_add_of_nonneg ht.1 ha ha,pow_two]
    rw [intervalIntegral.integral_div,e,unitPowerIntegral _ (by positivity)]
    field_simp <;> ring

/-- On [0,1] the smaller nonnegative exponent is the upper graph. -/
theorem exercise290 (a b : ℝ) (hb : 0 ≤ b) (h : b < a) :
    plateArea (fun x => x^b) (fun x => x^a) 0 1=(a-b)/((b+1)*(a+1)) ∧
    centroid (fun x => x^b) (fun x => x^a) 0 1 =
      ((a+1)*(b+1)/((a+2)*(b+2)),(a+1)*(b+1)/((2*a+1)*(2*b+1))) ∧
    pappus (plateArea (fun x => x^b) (fun x => x^a) 0 1)
      (centroid (fun x => x^b) (fun x => x^a) 0 1).1 =
      2*π*(a-b)/((a+2)*(b+2)) := by
  have ha := hb.trans_lt h
  have p := sub_pos.mpr h
  have A := powerMoments a ha.le
  have B := powerMoments b hb
  have ca := Real.continuous_rpow_const ha.le
  have cb := Real.continuous_rpow_const hb
  have m : plateArea (fun x => x^b) (fun x => x^a) 0 1=(a-b)/((b+1)*(a+1)) := by
    unfold plateArea
    rw [intervalIntegral.integral_sub (cb.intervalIntegrable _ _) (ca.intervalIntegrable _ _),B.1,A.1]
    field_simp <;> ring
  have u : firstX (fun x => x^b) (fun x => x^a) 0 1=(a-b)/((b+2)*(a+2)) := by
    unfold firstX
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub (f:=fun t : ℝ => t*t^b) (g:=fun t => t*t^a)
      ((continuous_id.mul cb).intervalIntegrable _ _)
      ((continuous_id.mul ca).intervalIntegrable _ _),B.2.1,A.2.1]
    field_simp <;> ring
  have v : firstY (fun x => x^b) (fun x => x^a) 0 1=(a-b)/((2*a+1)*(2*b+1)) := by
    unfold firstY
    simp only [sub_div]
    rw [intervalIntegral.integral_sub (f:=fun t : ℝ => (t^b)^2/2) (g:=fun t => (t^a)^2/2)
      (((cb.pow 2).div_const 2).intervalIntegrable _ _)
      (((ca.pow 2).div_const 2).intervalIntegrable _ _),B.2.2,A.2.2]
    field_simp <;> ring
  refine ⟨m,?_,?_⟩
  · unfold centroid centerFrom
    rw [m,u,v]
    apply Prod.ext <;> dsimp <;> field_simp <;> ring
  · unfold centroid centerFrom pappus
    rw [m,u]
    dsimp; field_simp <;> ring

theorem exercise291UnitArea :
    (∫ t in (0:ℝ)..1, (1-t^2)-(0)) = 2/3 := by
  rw [primitiveIntegral (fun t => (1-t^2)-(0))
    (fun t => (1)*t/1 + (-1)*t^3/3) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine ((((hasDerivAt_id' x).const_mul (1)).div_const 1).add ((((hasDerivAt_id' x).pow 3).const_mul (-1)).div_const 3)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise291UnitFirstX :
    (∫ t in (0:ℝ)..1, t*((1-t^2)-(0))) = 1/4 := by
  rw [primitiveIntegral (fun t => t*((1-t^2)-(0)))
    (fun t => (1)*t^2/2 + (-1)*t^4/4) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((((hasDerivAt_id' x).pow 2).const_mul (1)).div_const 2).add ((((hasDerivAt_id' x).pow 4).const_mul (-1)).div_const 4)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise291UnitFirstY :
    (∫ t in (0:ℝ)..1, ((1-t^2)^2-(0)^2)/2) = 4/15 := by
  rw [primitiveIntegral (fun t => ((1-t^2)^2-(0)^2)/2)
    (fun t => (1/2)*t/1 + (-1)*t^3/3 + (1/2)*t^5/5) _ _ ?_ (by fun_prop)]
  · norm_num <;> ring
  · intro x
    refine (((((hasDerivAt_id' x).const_mul (1/2)).div_const 1).add ((((hasDerivAt_id' x).pow 3).const_mul (-1)).div_const 3)).add ((((hasDerivAt_id' x).pow 5).const_mul (1/2)).div_const 5)).congr_deriv ?_
    norm_num <;> ring_nf <;> simp

theorem exercise291Unit :
    plateArea (fun t : ℝ => 1-t^2) (fun t : ℝ => 0) (0) 1 = 2/3 ∧
    centroid (fun t : ℝ => 1-t^2) (fun t : ℝ => 0) (0) 1 = (3/8,2/5) := by
  have h := centroidValues (fun t : ℝ => 1-t^2) (fun t : ℝ => 0) (0) 1 _ _ _
    exercise291UnitArea exercise291UnitFirstX exercise291UnitFirstY
  norm_num at h ⊢
  exact h

theorem exercise291 (a : ℝ) (ha : 0 < a) :
    centroid (fun x => a^2-x^2) (fun _ => 0) 0 a=(3*a/8,2*a^2/5) ∧
    pappus (plateArea (fun x => a^2-x^2) (fun _ => 0) 0 a) (3*a/8)=π*a^4/2 := by
  have u : HasMoments (fun t => 1-t^2) 0 1 (2/3) (1/4) (4/15) :=
    ⟨by simpa using exercise291UnitArea,by simpa using exercise291UnitFirstX,
      by simpa using exercise291UnitFirstY⟩
  have h := (u.stretch a (a^2) ha).center
  rw [mul_zero,mul_one,show (fun t : ℝ => a^2*(1-(t/a)^2))=(fun t => a^2-t^2) by
    funext t; field_simp <;> ring] at h
  constructor
  · rw [h.2]; apply Prod.ext <;> dsimp <;> field_simp <;> ring
  · rw [h.1]; unfold pappus; ring

theorem exercise292 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    centroid (fun x => b*sin (a*x)) (fun _ => 0) 0 (π/a)=(π/(2*a),π*b/8) ∧
    pappus (plateArea (fun x => b*sin (a*x)) (fun _ => 0) 0 (π/a)) (π/(2*a)) =
      2*π^2*b/a^2 := by
  have u : HasMoments sin 0 π 2 π (π/4) := by
    refine ⟨?_,?_,?_⟩
    · rw [integral_sin,cos_zero,cos_pi]; ring
    · rw [firstSineMoment,sin_pi,sin_zero,cos_zero,cos_pi]; ring
    · rw [intervalIntegral.integral_div,integral_sin_sq,sin_zero,sin_pi]; ring
  have e := (u.stretch (1/a) b (by positivity)).center
  rw [mul_zero,show 1/a*π=π/a by ring,
    show (fun t => b*sin (t/(1/a)))=(fun t => b*sin (a*t)) by
      funext t; rw [one_div,div_inv_eq_mul,mul_comm t a]] at e
  constructor
  · rw [e.2]; apply Prod.ext <;> dsimp <;> field_simp <;> ring
  · rw [e.1]; unfold pappus; field_simp <;> ring

theorem exercise293 (a b : ℝ) :
    pappus (π*a^2) (b+a)=2*π^2*a^2*(b+a) := by unfold pappus; ring

/-- Unit-speed parameterization (cos θ, sin θ) of the upper wire.
The normalization by π makes its total mass one. -/
theorem exercise294 :
    (∫ _ in (0:ℝ)..π, 1/π)=1 ∧
    (∫ t in (0:ℝ)..π, cos t/π)=0 ∧
    (∫ t in (0:ℝ)..π, sin t/π)=2/π ∧
    pappus π (2/π)=4*π := by
  have p := pi_pos
  rw [constantWork,intervalIntegral.integral_div,intervalIntegral.integral_div,
    integral_cos,integral_sin,sin_pi,sin_zero,cos_zero,cos_pi]
  unfold pappus
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

/-! ### Geometry checks for the planar models -/

/-- The scaled cap describes the upper half of the stated ellipse.
Restricting to nonnegative x gives the quarter used in Exercise 278. -/
theorem exercise277Boundary (x : ℝ) (hx : x ∈ Set.Icc (-2:ℝ) 2) :
    0 ≤ 3*cap (x/2) ∧ x^2/4+(3*cap (x/2))^2/9=1 := by
  have p : 0 ≤ 1-(x/2)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]
  unfold cap
  constructor
  · positivity
  · rw [mul_pow,sq_sqrt p]; ring

theorem exercise279Boundary (x : ℝ) (hx : 0 ≤ x) :
    (x^4 ≤ x^2 ↔ x ≤ 1) ∧ (x^4=x^2 ↔ x=0 ∨ x=1) := by
  have e : x^4-x^2=x^2*(x-1)*(x+1) := by ring
  constructor
  · constructor
    · intro h
      by_contra hl
      have g := lt_of_not_ge hl
      have p := mul_pos (mul_pos (sq_pos_of_pos (zero_lt_one.trans g)) (sub_pos.mpr g))
        (show 0 < x+1 by linarith)
      linarith
    · intro h
      have p := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (sub_nonpos.mpr h))
        (show 0 ≤ x+1 by linarith)
      linarith
  · constructor
    · intro h
      have p : x^2*(x-1)*(x+1)=0 := by linarith
      rcases mul_eq_zero.mp p with q|q
      · rcases mul_eq_zero.mp q with t|t
        · exact Or.inl (sq_eq_zero_iff.mp t)
        · exact Or.inr (by linarith)
      · exfalso; linarith
    · rintro (rfl|rfl) <;> norm_num

theorem exercise287Boundary (x : ℝ) : x^2 ≤ x ↔ x ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · intro h
    exact ⟨le_trans (sq_nonneg x) h,by nlinarith [sq_nonneg (x-1)]⟩
  · rintro ⟨l,u⟩
    nlinarith [mul_nonneg l (sub_nonneg.mpr u)]

theorem exercise290Order (a b x : ℝ) (h : b < a) (hx : x ∈ Set.Icc (0:ℝ) 1) (p : 0 < x) :
    x^a ≤ x^b := by
  rw [rpow_def_of_pos p,rpow_def_of_pos p]
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left h.le (log_nonpos hx.1 hx.2))

/-- The same argument as Law 6.14, for washers around the x-axis. -/
theorem pappusWashers (f g : ℝ → ℝ) (a b : ℝ) (h : plateArea f g a b ≠ 0) :
    (∫ x in a..b, π*((f x)^2-(g x)^2))=
      pappus (plateArea f g a b) (centroid f g a b).2 := by
  unfold pappus centroid centerFrom firstY
  dsimp only
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_div]
  field_simp <;> ring

/-- Torus radii follow from the inner edge and disk radius. -/
theorem exercise293Radii (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (b+a)-a=b ∧ (b+a)+a=b+2*a ∧ a < b+a ∧
    π*(((b+a)+a)^2-((b+a)-a)^2)=4*π*a*(a+b) := by
  exact ⟨by ring,by ring,by linarith,by ring⟩

/-! ### Chapter project. The Grand Canyon Skywalk

The coordinate origin is the center of the annulus. The canyon wall is
at y = -35 ft. The platform is symmetric about x = 0. Areas are in ft²,
masses in slugs and vertical coordinates in feet. -/

def deckArea := 300*π+1660
def deckDensity := (1200000/32)/deckArea
def deckMass (A : ℝ) := deckDensity*A

theorem deckAreaPos : 0 < deckArea := by unfold deckArea; positivity

theorem project1 :
    halfRingArea 35 25=300*π ∧
    941.5 < halfRingArea 35 25 ∧ halfRingArea 35 25 < 942.5 ∧
    (2*10*35:ℝ)=700 ∧ (2*10*48:ℝ)=960 ∧
    halfRingArea 35 25+2*10*35+2*10*48=deckArea := by
  unfold halfRingArea deckArea
  refine ⟨by ring,by linarith [pi_gt_d4],by linarith [pi_lt_d4],by norm_num,by norm_num,by ring⟩

theorem project2 :
    deckMass (300*π)+deckMass 700+deckMass 960=37500 ∧
    deckMass (300*π) ∈ Set.Ioo (13580:ℝ) 13581 ∧
    deckMass 700 ∈ Set.Ioo (10086:ℝ) 10087 ∧
    deckMass 960 ∈ Set.Ioo (13832:ℝ) 13833 := by
  have p := deckAreaPos
  unfold deckMass deckDensity
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> field_simp <;>
    unfold deckArea <;> linarith [pi_gt_d6,pi_lt_d6]

/-- Two strips of width 10 have combined width 20. -/
theorem legCenter (a b : ℝ) (ab : a < b) :
    (∫ y in a..b, 20*y)/(∫ _ in a..b, (20:ℝ))=(a+b)/2 := by
  have h := sub_pos.mpr ab
  rw [springWork,constantWork]
  field_simp <;> ring

theorem project3 :
    centerFrom (halfRingArea 35 25) 0 (halfRingMoment 35 25)=(0,545/(9*π)) ∧
    (∫ y in (-35:ℝ)..0, 20*y)/(∫ _ in (-35:ℝ)..0, (20:ℝ))= -35/2 ∧
    (∫ y in (-83:ℝ)..(-35), 20*y)/(∫ _ in (-83:ℝ)..(-35), (20:ℝ))= -59 := by
  rw [project1.1,legCenter _ _ (by norm_num : (-35:ℝ)<0),
    legCenter _ _ (by norm_num : (-83:ℝ)< -35)]
  unfold centerFrom halfRingMoment
  refine ⟨?_,by norm_num,by norm_num⟩
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

def platformY := -152170/(3*deckArea)

theorem project4 :
    pointCenter [(deckMass (300*π),0,545/(9*π)),(deckMass 700,0,-35/2),(deckMass 960,0,-59)] =
      (0,platformY) ∧ platformY ∈ Set.Ioo (-19.50:ℝ) (-19.49) := by
  have p := deckAreaPos
  have q := pi_pos
  constructor
  · have m : deckMass (300*π)+(deckMass 700+deckMass 960)=37500 := by
      rw [← add_assoc,project2.1]
    simp only [pointCenter,horizontal,vertical,List.map_cons,List.map_nil,balance,moment,total,
      List.sum_cons,List.sum_nil,add_zero,mul_zero,zero_div,m]
    unfold deckMass deckDensity platformY
    apply Prod.ext <;> dsimp <;> field_simp <;> ring
  · unfold platformY
    constructor <;> field_simp <;> unfold deckArea <;> linarith [pi_gt_d6,pi_lt_d6]

def buildingY := (37500*platformY+68750*(-59))/(37500+68750)

theorem project5 :
    (2200000/32:ℝ)=68750 ∧
    pointCenter [(37500,0,platformY),(68750,0,-59)]=(0,buildingY) ∧
    buildingY ∈ Set.Ioo (-45.06:ℝ) (-45.05) ∧ buildingY < platformY := by
  obtain ⟨l,u⟩ := project4.2
  refine ⟨by norm_num,?_,⟨?_,?_⟩,?_⟩
  · norm_num [pointCenter,horizontal,vertical,balance,moment,total,buildingY] <;> ring
  all_goals unfold buildingY; linarith

def loadedY := (106250*buildingY+5000*35)/(106250+5000)

theorem project6 :
    (800*200/32:ℝ)=5000 ∧
    pointCenter [(106250,0,buildingY),(5000,0,35)]=(0,loadedY) ∧
    loadedY ∈ Set.Ioo (-41.47:ℝ) (-41.45) ∧
    buildingY < loadedY ∧ loadedY < -35 := by
  obtain ⟨l,u⟩ := project5.2.2.1
  refine ⟨by norm_num,?_,⟨?_,?_⟩,?_,?_⟩
  · norm_num [pointCenter,horizontal,vertical,balance,moment,total,loadedY] <;> ring
  all_goals unfold loadedY; linarith

end PhysicsDegree.IntegralApplications.Mechanics
end
