import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Real analysis for calculus and mechanics

All derivatives below are ordinary two-sided derivatives on the real line.
Integrals are oriented, so the endpoint order is unrestricted.
Sections refer to Calculus Volume 1 unless a different book is named.
-/

open Filter Topology
open scoped Interval
noncomputable section
namespace PhysicsDegree.RealAnalysis

/-! ## Sections 1.1–1.5. Functions and inverses -/

def affine (m c x : ℝ) : ℝ := m*x+c

theorem affineInjective (m c : ℝ) (hm : m ≠ 0) : Function.Injective (affine m c) := by
  intro x y h
  unfold affine at h
  exact mul_left_cancel₀ hm (add_right_cancel h)

theorem affineSurjective (m c : ℝ) (hm : m ≠ 0) : Function.Surjective (affine m c) := by
  intro y
  refine ⟨(y-c)/m, ?_⟩
  unfold affine
  field_simp
  <;> ring

theorem affineBijective (m c : ℝ) (hm : m ≠ 0) : Function.Bijective (affine m c) :=
  ⟨affineInjective m c hm, affineSurjective m c hm⟩

theorem affineComposition (a b c d : ℝ) :
    affine a b ∘ affine c d = affine (a*c) (a*d+b) := by
  funext x
  simp only [Function.comp_apply, affine]
  ring

theorem exponentialInverse (x : ℝ) : Real.log (Real.exp x) = x :=
  Real.log_exp x

theorem logarithmInverse (x : ℝ) (hx : 0 < x) : Real.exp (Real.log x) = x :=
  Real.exp_log hx

theorem unitCircle (x : ℝ) : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := by
  rw [add_comm, Real.sin_sq_add_cos_sq]

/-! ## Sections 2.2–2.5. Limits and continuity -/

theorem limitAffine (a m c : ℝ) : Tendsto (affine m c) (𝓝 a) (𝓝 (m*a+c)) :=
  (show Continuous (affine m c) from (continuous_const.mul continuous_id).add continuous_const).continuousAt

theorem limitQuotient (f g : ℝ → ℝ) (a u v : ℝ)
    (hf : Tendsto f (𝓝 a) (𝓝 u)) (hg : Tendsto g (𝓝 a) (𝓝 v)) (hv : v ≠ 0) :
    Tendsto (fun x => f x / g x) (𝓝 a) (𝓝 (u/v)) :=
  hf.div hg hv

theorem continuousQuadratic (a b c : ℝ) :
    Continuous (fun x : ℝ => a*x^2+b*x+c) :=
  ((continuous_const.mul (continuous_id.pow 2)).add
    (continuous_const.mul continuous_id)).add continuous_const

theorem limitQuadratic (a b c x : ℝ) :
    Tendsto (fun y : ℝ => a*y^2+b*y+c) (𝓝 x) (𝓝 (a*x^2+b*x+c)) :=
  (continuousQuadratic a b c).continuousAt

theorem limitUnique (f : ℝ → ℝ) (x u v : ℝ)
    (hu : Tendsto f (𝓝 x) (𝓝 u)) (hv : Tendsto f (𝓝 x) (𝓝 v)) : u = v :=
  tendsto_nhds_unique hu hv

/-! ## Sections 3.1–3.9. Differentiation laws -/

theorem slopeAffine (m c x : ℝ) : HasDerivAt (affine m c) m x := by
  change HasDerivAt (fun y : ℝ => m*y+c) m x
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul m).add_const c

theorem quadraticDerivative (a b c x : ℝ) :
    HasDerivAt (fun y : ℝ => a*y^2+b*y+c) (2*a*x+b) x := by
  have h := ((((hasDerivAt_id' x).pow 2).const_mul a).add
    ((hasDerivAt_id' x).const_mul b)).add_const c
  convert h using 1 <;> norm_num <;> ring

theorem derivativeUnique (f : ℝ → ℝ) (x u v : ℝ)
    (hu : HasDerivAt f u x) (hv : HasDerivAt f v x) : u = v :=
  hu.unique hv

theorem derivativeImpliesLimit (f : ℝ → ℝ) (x u : ℝ) (h : HasDerivAt f u x) :
    Tendsto f (𝓝 x) (𝓝 (f x)) := h.continuousAt

theorem productRule (f g : ℝ → ℝ) (x u v : ℝ)
    (hf : HasDerivAt f u x) (hg : HasDerivAt g v x) :
    HasDerivAt (fun y => f y*g y) (u*g x+f x*v) x := hf.mul hg

theorem quotientRule (f g : ℝ → ℝ) (x u v : ℝ)
    (hf : HasDerivAt f u x) (hg : HasDerivAt g v x) (hne : g x ≠ 0) :
    HasDerivAt (fun y => f y/g y) ((u*g x-f x*v)/g x^2) x := hf.div hg hne

theorem chainRule (f g : ℝ → ℝ) (x u v : ℝ)
    (hf : HasDerivAt f u (g x)) (hg : HasDerivAt g v x) :
    HasDerivAt (fun y => f (g y)) (u*v) x := hf.comp x hg

theorem exponentialGrowth (k x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (k*t)) (Real.exp (k*x)*k) x := by
  simpa using ((hasDerivAt_id' x).const_mul k).exp

theorem oscillatoryDerivative (w x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (w*t)) (Real.cos (w*x)*w) x := by
  simpa using ((hasDerivAt_id' x).const_mul w).sin

/-! ## Sections 4.3 and 4.7. Global extrema -/

theorem completedSquare (a b c x : ℝ) :
    4*a*(a*x^2+b*x+c) = (2*a*x+b)^2 + (4*a*c-b^2) := by ring

theorem quadraticMinimum (a b c x : ℝ) (ha : 0 < a) :
    a*(-b/(2*a))^2 + b*(-b/(2*a)) + c ≤ a*x^2+b*x+c := by
  have hv : 2*a*(-b/(2*a))+b=0 := by field_simp <;> ring
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4*a by linarith)
  rw [completedSquare, completedSquare, hv]
  nlinarith [sq_nonneg (2*a*x+b)]

theorem rectangleOptimum (a b : ℝ) : a*b ≤ ((a+b)/2)^2 := by
  nlinarith [sq_nonneg (a-b)]

theorem rectangleEquality (a b : ℝ) : a*b = ((a+b)/2)^2 ↔ a=b := by
  constructor
  · intro h
    have hh : (a-b)^2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
  · rintro rfl
    ring

/-! ## Chapters 5 and 6. Oriented integrals and applications -/

theorem integratePower (a b : ℝ) (n : ℕ) :
    (∫ x in a..b, x^n) = (b^(n+1)-a^(n+1))/(n+1) := by
  exact integral_pow n

theorem integrateIdentity (a b : ℝ) :
    (∫ x in a..b, x) = (b^2-a^2)/2 := integral_id

theorem integrateExp (a b : ℝ) :
    (∫ x in a..b, Real.exp x) = Real.exp b - Real.exp a := integral_exp

theorem integrateSine (a b : ℝ) :
    (∫ x in a..b, Real.sin x) = Real.cos a - Real.cos b := integral_sin

theorem integrateCosine (a b : ℝ) :
    (∫ x in a..b, Real.cos x) = Real.sin b - Real.sin a := integral_cos

theorem springWork (k a b : ℝ) :
    (∫ x in a..b, (-k)*x) = k*a^2/2-k*b^2/2 := by
  rw [intervalIntegral.integral_const_mul, integrateIdentity]
  ring

theorem springWorkAdditive (k a b c : ℝ) :
    (∫ x in a..b, (-k)*x) + (∫ x in b..c, (-k)*x) = (∫ x in a..c, (-k)*x) := by
  rw [springWork, springWork, springWork]
  ring

/-! ## University Physics Volume 1, §§3.4 and 7.3 -/

def position (s u a t : ℝ) := s + u*t + a*t^2/2
def velocity (u a t : ℝ) := u + a*t

theorem positionDerivative (s u a t : ℝ) :
    HasDerivAt (position s u a) (velocity u a t) t := by
  have eq : position s u a = fun x => (a/2)*x^2+u*x+s := by
    funext x
    unfold position
    ring
  rw [eq]
  convert quadraticDerivative (a/2) u s t using 1
  unfold velocity
  ring

theorem velocityDerivative (u a t : ℝ) :
    HasDerivAt (velocity u a) a t := by
  have h : velocity u a = affine a u := by
    funext x
    exact add_comm u (a*x)
  rw [h]
  exact slopeAffine a u t

theorem velocitySquared (s u a t : ℝ) :
    (velocity u a t)^2-u^2 = 2*a*(position s u a t-s) := by
  unfold velocity position
  ring

theorem workEnergy (m s u a t : ℝ) :
    (m*a)*(position s u a t-s) = m*(velocity u a t)^2/2-m*u^2/2 := by
  have h := velocitySquared s u a t
  calc
    _ = m/2 * (2*a*(position s u a t-s)) := by ring
    _ = _ := by rw [← h]; ring


/-! ## University Physics Volume 1, §§15.1–15.3 and §15.5

The model is Newtonian motion in one spatial dimension, with time in ℝ and
quantities expressed in fixed compatible units. The force law is a hypothesis.
These are continuous-time results; no discretization is used.
-/

noncomputable def oscillatorPosition (ω A B t : ℝ) : ℝ :=
  A * Real.cos (ω*t) + B * Real.sin (ω*t)

noncomputable def oscillatorVelocity (ω A B t : ℝ) : ℝ :=
  -(A*ω) * Real.sin (ω*t) + (B*ω) * Real.cos (ω*t)

theorem oscillatorPositionDerivative (ω A B t : ℝ) :
    HasDerivAt (oscillatorPosition ω A B) (oscillatorVelocity ω A B t) t := by
  have ht := (hasDerivAt_id' t).const_mul ω
  convert (ht.cos.const_mul A).add (ht.sin.const_mul B) using 1 <;>
    simp only [oscillatorPosition, oscillatorVelocity, id_eq] <;> ring

theorem oscillatorVelocityDerivative (ω A B t : ℝ) :
    HasDerivAt (oscillatorVelocity ω A B)
      (-(ω^2) * oscillatorPosition ω A B t) t := by
  have ht := (hasDerivAt_id' t).const_mul ω
  convert (ht.sin.const_mul (-(A*ω))).add (ht.cos.const_mul (B*ω)) using 1 <;>
    simp only [oscillatorPosition, oscillatorVelocity, id_eq] <;> ring

/-- §15.1: existence of a motion with arbitrary prescribed position and velocity at time zero. -/
theorem springSolution (m k ω x₀ v₀ : ℝ) (hm : 0 < m) (hk : k = m * ω^2)
    (hω : ω ≠ 0) :
    let x := oscillatorPosition ω x₀ (v₀/ω)
    let v := oscillatorVelocity ω x₀ (v₀/ω)
    x 0 = x₀ ∧ v 0 = v₀ ∧ ∀ t,
      HasDerivAt x (v t) t ∧ HasDerivAt v (-(k/m) * x t) t := by
  dsimp only
  refine ⟨?_, ?_, fun t => ⟨oscillatorPositionDerivative _ _ _ _, ?_⟩⟩
  · simp [oscillatorPosition]
  · simp [oscillatorVelocity, div_mul_cancel₀ _ hω]
  · have hkm : k/m = ω^2 := by rw [hk, mul_comm, mul_div_cancel_right₀ _ hm.ne']
    rw [hkm]
    exact oscillatorVelocityDerivative _ _ _ _

/-- §15.1: one full positive cycle is a period of the constructed trajectory. -/
theorem oscillatorPeriod (ω A B : ℝ) (hω : 0 < ω) :
    Function.Periodic (oscillatorPosition ω A B) (2 * Real.pi / ω) := by
  intro t
  have h : ω * (t + 2 * Real.pi / ω) = ω*t + 2*Real.pi := by
    rw [mul_add, mul_comm ω (2 * Real.pi / ω), div_mul_cancel₀ _ hω.ne']
  simp [oscillatorPosition, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

noncomputable def oscillatorEnergy (m k x v : ℝ) : ℝ :=
  (m*v^2 + k*x^2)/2

/-- §§15.2, 15.5–15.6: power balance for any differentiable trajectory satisfying
the linear spring law with damping and external forcing. -/
theorem oscillatorEnergyDerivative (m k b : ℝ) (x v : ℝ → ℝ)
    (t F a : ℝ) (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v a t)
    (hforce : m*a = -(k*x t) - b*v t + F) :
    HasDerivAt (fun s => oscillatorEnergy m k (x s) (v s))
      (F*v t - b*(v t)^2) t := by
  have hd := (((hv.pow 2).const_mul m).add ((hx.pow 2).const_mul k)).div_const 2
  convert hd using 1 <;> try rfl
  calc
    _ = (-(k*x t) - b*v t + F)*v t + k*x t*v t := by ring
    _ = (m*a)*v t + k*x t*v t := by rw [hforce]
    _ = _ := by ring

/-- §15.2: an unforced and undamped oscillator has zero energy derivative
at every time for which it satisfies Newton's equation. -/
theorem undampedEnergyDerivative (m k : ℝ) (x v : ℝ → ℝ)
    (t a : ℝ) (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v a t)
    (hforce : m*a = -(k*x t)) :
    HasDerivAt (fun s => oscillatorEnergy m k (x s) (v s)) 0 t := by
  simpa using oscillatorEnergyDerivative m k 0 x v t 0 a hx hv (by simpa using hforce)

/-- §15.2: the undamped oscillator's mechanical energy is constant on ℝ. -/
theorem undampedEnergyConserved (m k : ℝ) (x v a : ℝ → ℝ)
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hforce : ∀ t, m*a t = -(k*x t)) (s t : ℝ) :
    oscillatorEnergy m k (x s) (v s) = oscillatorEnergy m k (x t) (v t) := by
  have h : ∀ u, HasDerivAt (fun z => oscillatorEnergy m k (x z) (v z)) 0 u :=
    fun u => undampedEnergyDerivative m k x v u (a u) (hx u) (hv u) (hforce u)
  exact (is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt)
    (fun u => (h u).deriv)) s t

/-- §15.1: two undamped trajectories with the same initial conditions
coincide. The argument uses the conserved energy of their difference. -/
theorem springUnique (m k : ℝ) (hm : 0 < m) (hk : 0 < k)
    (x₁ v₁ a₁ x₂ v₂ a₂ : ℝ → ℝ)
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hv₁ : ∀ t, HasDerivAt v₁ (a₁ t) t)
    (hf₁ : ∀ t, m*a₁ t = -(k*x₁ t))
    (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (a₂ t) t)
    (hf₂ : ∀ t, m*a₂ t = -(k*x₂ t))
    (hx0 : x₁ 0 = x₂ 0) (hv0 : v₁ 0 = v₂ 0) (t : ℝ) :
    x₁ t = x₂ t ∧ v₁ t = v₂ t := by
  have hf (s : ℝ) : m*(a₁ s-a₂ s) = -(k*(x₁ s-x₂ s)) := by
    rw [mul_sub, hf₁, hf₂]
    ring
  have h := undampedEnergyConserved m k (fun s => x₁ s-x₂ s)
    (fun s => v₁ s-v₂ s) (fun s => a₁ s-a₂ s)
    (fun s => (hx₁ s).sub (hx₂ s)) (fun s => (hv₁ s).sub (hv₂ s)) hf t 0
  simp [oscillatorEnergy, hx0, hv0] at h
  have hp := mul_nonneg hm.le (sq_nonneg (v₁ t-v₂ t))
  have hq := mul_nonneg hk.le (sq_nonneg (x₁ t-x₂ t))
  have hp₀ : m*(v₁ t-v₂ t)^2 = 0 := by linarith
  have hq₀ : k*(x₁ t-x₂ t)^2 = 0 := by linarith
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hq₀).resolve_left hk.ne')),
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hp₀).resolve_left hm.ne'))⟩

end PhysicsDegree.RealAnalysis

end
