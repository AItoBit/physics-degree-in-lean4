import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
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
  ring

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
  convert h using 1; norm_num; ring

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
  have hv : 2*a*(-b/(2*a))+b=0 := by field_simp; ring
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

/-! ## University Physics Volume 1, §§15.1–15.3 (chapter PDF pp. 8–21)

The mass and stiffness are positive. Position and velocity are functions of
time, and the differential equation is required at every real time.
-/

def angularFrequency (m k : ℝ) := Real.sqrt (k/m)
def period (w : ℝ) := 2*Real.pi/w
def frequency (w : ℝ) := w/(2*Real.pi)

theorem angularFrequencyPos {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    0 < angularFrequency m k :=
  Real.sqrt_pos.2 (div_pos hk hm)

theorem springFrequencyLaw {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    m*(angularFrequency m k)^2 = k := by
  rw [angularFrequency, Real.sq_sqrt (div_pos hk hm).le]
  field_simp

theorem periodPositive {w : ℝ} (hw : 0 < w) : 0 < period w :=
  div_pos (mul_pos (by norm_num) Real.pi_pos) hw

theorem frequencyTimesPeriod {w : ℝ} (hw : 0 < w) :
    frequency w * period w = 1 := by
  have hp := Real.pi_pos
  unfold frequency period
  field_simp

def displacement (A w φ t : ℝ) := A * Real.cos (w*t+φ)
def speedComponent (A w φ t : ℝ) := -(A*w) * Real.sin (w*t+φ)

theorem displacementSlope (A w φ t : ℝ) :
    HasDerivAt (displacement A w φ) (speedComponent A w φ t) t := by
  have h := ((slopeAffine w φ t).cos).const_mul A
  change HasDerivAt (displacement A w φ) (A * (-Real.sin (w*t+φ)*w)) t at h
  convert h using 1
  unfold speedComponent
  ring

theorem velocitySlope (A w φ t : ℝ) :
    HasDerivAt (speedComponent A w φ) (-(w^2)*displacement A w φ t) t := by
  have h := ((slopeAffine w φ t).sin).const_mul (-(A*w))
  change HasDerivAt (speedComponent A w φ) (-(A*w)*(Real.cos (w*t+φ)*w)) t at h
  convert h using 1
  unfold displacement
  ring

theorem phaseAdvance {w : ℝ} (hw : 0 < w) (t φ : ℝ) :
    w*(t+period w)+φ = w*t+φ+2*Real.pi := by
  unfold period
  field_simp
  ring

theorem displacementPeriodic (A φ : ℝ) {w : ℝ} (hw : 0 < w) :
    Function.Periodic (displacement A w φ) (period w) := by
  intro t
  unfold displacement
  rw [phaseAdvance hw, Real.cos_add_two_pi]

theorem speedPeriodic (A φ : ℝ) {w : ℝ} (hw : 0 < w) :
    Function.Periodic (speedComponent A w φ) (period w) := by
  intro t
  unfold speedComponent
  rw [phaseAdvance hw, Real.sin_add_two_pi]

theorem displacementBound (A φ w t : ℝ) :
    |displacement A w φ t| ≤ |A| := by
  rw [displacement, abs_mul]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (w*t+φ)) (abs_nonneg A)

theorem speedBound (A φ w t : ℝ) :
    |speedComponent A w φ t| ≤ |A*w| := by
  rw [speedComponent, abs_mul, abs_neg]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (w*t+φ)) (abs_nonneg (A*w))

theorem phaseCircle (A φ w t : ℝ) :
    (speedComponent A w φ t)^2+w^2*(displacement A w φ t)^2=(A*w)^2 := by
  unfold speedComponent displacement
  calc
    _ = (A*w)^2 * (Real.cos (w*t+φ)^2 + Real.sin (w*t+φ)^2) := by ring
    _ = _ := by rw [unitCircle, mul_one]

def Oscillator (w : ℝ) (x v : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (-(w^2)*x t) t

theorem phaseSolution (A w φ : ℝ) :
    Oscillator w (displacement A w φ) (speedComponent A w φ) :=
  fun t => ⟨displacementSlope A w φ t, velocitySlope A w φ t⟩

theorem newtonHooke {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (x v : ℝ → ℝ) (h : Oscillator (angularFrequency m k) x v) (t : ℝ) :
    m * deriv v t = -k*x t := by
  rw [(h t).2.deriv]
  calc
    _ = -(m*(angularFrequency m k)^2)*x t := by ring
    _ = _ := by rw [springFrequencyLaw hm hk]

def mechanicalEnergy (m k : ℝ) (x v : ℝ → ℝ) (t : ℝ) :=
  m*(v t)^2/2 + k*(x t)^2/2

/-- Power balance for arbitrary differentiable position and velocity. -/
theorem mechanicalPower (m k : ℝ) (x v : ℝ → ℝ) (t a : ℝ)
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v a t) :
    HasDerivAt (mechanicalEnergy m k x v) ((m*a+k*x t)*v t) t := by
  have h := (((hv.pow 2).const_mul m).div_const 2).add
    (((hx.pow 2).const_mul k).div_const 2)
  convert h using 1
  · funext y
    simp [mechanicalEnergy]
  · norm_num
    ring

theorem zeroPowerConservation (E : ℝ → ℝ) (h : ∀ t, HasDerivAt E 0 t)
    (s t : ℝ) : E s = E t := by
  have hd : Differentiable ℝ E := fun u => (h u).differentiableAt
  have hz : Set.EqOn (deriv E) 0 Set.univ := fun u _ => (h u).deriv
  exact isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ hd.differentiableOn hz
    (Set.mem_univ s) (Set.mem_univ t)

theorem conservedEnergy (w : ℝ) (x v : ℝ → ℝ) (h : Oscillator w x v)
    (s t : ℝ) : mechanicalEnergy 1 (w^2) x v s = mechanicalEnergy 1 (w^2) x v t := by
  apply zeroPowerConservation
  intro u
  have hp := mechanicalPower 1 (w^2) x v u _ (h u).1 (h u).2
  rw [show (1*(-(w^2)*x u)+w^2*x u)*v u=0 by ring] at hp
  exact hp

/-- The continuous spring oscillator conserves its physical energy for any
positive mass and stiffness, not just for unit mass. -/
theorem springEnergyConserved {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (x v : ℝ → ℝ) (h : Oscillator (angularFrequency m k) x v)
    (s t : ℝ) : mechanicalEnergy m k x v s = mechanicalEnergy m k x v t := by
  apply zeroPowerConservation
  intro u
  have hp := mechanicalPower m k x v u _ (h u).1 (h u).2
  have force : m * (-(angularFrequency m k)^2 * x u) + k*x u = 0 := by
    calc
      _ = (k - m*(angularFrequency m k)^2)*x u := by ring
      _ = 0 := by rw [springFrequencyLaw hm hk, sub_self, zero_mul]
  rw [force, zero_mul] at hp
  exact hp

theorem differenceSolution (w : ℝ) (x v y u : ℝ → ℝ)
    (h : Oscillator w x v) (g : Oscillator w y u) :
    Oscillator w (fun t => x t-y t) (fun t => v t-u t) := by
  intro t
  refine ⟨(h t).1.sub (g t).1, ?_⟩
  rw [mul_sub]
  exact (h t).2.sub (g t).2

/-- Energy applied to a difference gives uniqueness for every nonzero frequency. -/
theorem oscillatorUnique {w : ℝ} (hw : w ≠ 0) (x v y u : ℝ → ℝ)
    (h : Oscillator w x v) (g : Oscillator w y u)
    (hx : x 0 = y 0) (hv : v 0 = u 0) : x = y ∧ v = u := by
  have eq (t : ℝ) : x t = y t ∧ v t = u t := by
    have e := conservedEnergy w _ _ (differenceSolution w x v y u h g) t 0
    simp [mechanicalEnergy, hx, hv] at e
    have h₁ : (w*(x t-y t))^2 = 0 := by
      nlinarith [sq_nonneg (w*(x t-y t)), sq_nonneg (v t-u t)]
    have h₂ : (v t-u t)^2 = 0 := by
      nlinarith [sq_nonneg (w*(x t-y t)), sq_nonneg (v t-u t)]
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp h₁)).resolve_left hw),
      sub_eq_zero.mp (sq_eq_zero_iff.mp h₂)⟩
  exact ⟨funext (fun t => (eq t).1), funext (fun t => (eq t).2)⟩

/-- Arbitrary initial displacement and velocity, including the equilibrium state. -/
def initialPosition (w x₀ v₀ t : ℝ) := x₀*Real.cos (w*t)+(v₀/w)*Real.sin (w*t)
def initialVelocity (w x₀ v₀ t : ℝ) := -(x₀*w)*Real.sin (w*t)+v₀*Real.cos (w*t)

theorem initialValues (w x₀ v₀ : ℝ) :
    initialPosition w x₀ v₀ 0 = x₀ ∧ initialVelocity w x₀ v₀ 0 = v₀ := by
  simp [initialPosition, initialVelocity]

theorem initialSolution {w : ℝ} (hw : w ≠ 0) (x₀ v₀ : ℝ) :
    Oscillator w (initialPosition w x₀ v₀) (initialVelocity w x₀ v₀) := by
  intro t
  have h : HasDerivAt (fun s : ℝ => w*s) w t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul w
  constructor
  · have g := (h.cos.const_mul x₀).add (h.sin.const_mul (v₀/w))
    convert g using 1
    · funext y
      simp [initialPosition]
    unfold initialVelocity
    field_simp

  · have g := (h.sin.const_mul (-(x₀*w))).add (h.cos.const_mul v₀)
    convert g using 1
    · funext y
      simp [initialVelocity]
    unfold initialPosition
    field_simp
    ring

theorem solutionFormula {w : ℝ} (hw : w ≠ 0) (x v : ℝ → ℝ) (h : Oscillator w x v) :
    x = initialPosition w (x 0) (v 0) ∧ v = initialVelocity w (x 0) (v 0) := by
  have init := initialValues w (x 0) (v 0)
  exact oscillatorUnique hw x v _ _ h (initialSolution hw _ _) init.1.symm init.2.symm

theorem verticalEquilibrium (m g k equilibrium x : ℝ) (h : k*equilibrium=m*g) :
    m*g-k*x = -k*(x-equilibrium) := by rw [← h]; ring

/-! ## Sections 15.4–15.6. Pendulum linearization, damping and forcing -/

theorem pendulumLinearFrequency {g l : ℝ} (hg : 0 < g) (hl : 0 < l) :
    (angularFrequency l g)^2 = g/l := Real.sq_sqrt (div_pos hg hl).le

theorem dampedEnergyRate (m k b : ℝ) (x v : ℝ → ℝ) (t a : ℝ)
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v a t)
    (law : m*a+b*v t+k*x t=0) :
    HasDerivAt (mechanicalEnergy m k x v) (-b*(v t)^2) t := by
  have h := mechanicalPower m k x v t a hx hv
  rw [show m*a+k*x t= -b*v t by linarith, mul_assoc, ← pow_two] at h
  exact h

theorem forcedEnergyRate (m k b F : ℝ) (x v : ℝ → ℝ) (t a : ℝ)
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v a t)
    (law : m*a+b*v t+k*x t=F) :
    HasDerivAt (mechanicalEnergy m k x v) (F*v t-b*(v t)^2) t := by
  have h := mechanicalPower m k x v t a hx hv
  rw [show m*a+k*x t= F-b*v t by linarith] at h
  convert h using 1
  ring

/-! ## More on pendulums, damping and forcing

The pendulum acceleration error is an instantaneous bound. It does not
claim a uniform bound on the difference of the two trajectories.
-/

theorem pendulumTorque (m l g θ a : ℝ) (hm : 0 < m) (hl : 0 < l)
    (balance : m*l^2*a = -(m*g*l)*Real.sin θ) :
    a = -(g/l)*Real.sin θ := by
  apply mul_left_cancel₀ (show m*l^2 ≠ 0 from mul_ne_zero hm.ne' (pow_ne_zero _ hl.ne'))
  rw [balance]
  field_simp


theorem smallAngleError (g l θ : ℝ) :
    |-(g/l)*Real.sin θ - (-(g/l)*θ)| ≤ |g/l| * (|θ|^3/6) := by
  rw [show -(g/l)*Real.sin θ - (-(g/l)*θ) = (g/l)*(θ-Real.sin θ) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left (Real.abs_sub_sin_le θ) (abs_nonneg _)

theorem pendulumLinearSolution (A φ g l : ℝ) (hg : 0 < g) (hl : 0 < l) (t : ℝ) :
    HasDerivAt (speedComponent A (angularFrequency l g) φ)
      (-(g/l)*displacement A (angularFrequency l g) φ t) t := by
  have h := velocitySlope A (angularFrequency l g) φ t
  rw [pendulumLinearFrequency hg hl] at h
  exact h

theorem springPeriodSquared {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    period (angularFrequency m k)^2 = 4*Real.pi^2*m/k := by
  rw [period, div_pow, angularFrequency, Real.sq_sqrt (div_pos hk hm).le]
  field_simp
  ring

theorem pendulumPeriodSquared {g l : ℝ} (hg : 0 < g) (hl : 0 < l) :
    period (angularFrequency l g)^2 = 4*Real.pi^2*l/g :=
  springPeriodSquared hl hg

theorem physicalPendulumPeriod {I m g d : ℝ}
    (hi : 0 < I) (hm : 0 < m) (hg : 0 < g) (hd : 0 < d) :
    period (angularFrequency I (m*g*d))^2 = 4*Real.pi^2*I/(m*g*d) :=
  springPeriodSquared hi (mul_pos (mul_pos hm hg) hd)

theorem torsionPeriod {I κ : ℝ} (hi : 0 < I) (hk : 0 < κ) :
    period (angularFrequency I κ)^2 = 4*Real.pi^2*I/κ :=
  springPeriodSquared hi hk

/-- An equation with an externally prescribed drive. -/
def Driven (m b k : ℝ) (force x v : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt x (v t) t ∧
    ∃ a : ℝ, HasDerivAt v a t ∧ m*a+b*v t+k*x t=force t

theorem powerForDriven (m b k : ℝ) (force x v : ℝ → ℝ) (h : Driven m b k force x v)
    (t : ℝ) : HasDerivAt (mechanicalEnergy m k x v)
      (force t*v t-b*(v t)^2) t := by
  obtain ⟨hx,a,hv,law⟩ := h t
  exact forcedEnergyRate m k b (force t) x v t a hx hv law

theorem dampedNonpositivePower (m b k : ℝ) (hb : 0 ≤ b) (x v : ℝ → ℝ)
    (h : Driven m b k (fun _ => 0) x v) (t : ℝ) :
    deriv (mechanicalEnergy m k x v) t ≤ 0 := by
  rw [(powerForDriven _ _ _ _ _ _ h t).deriv, zero_mul, zero_sub]
  exact neg_nonpos.mpr (mul_nonneg hb (sq_nonneg _))

/-- Real characteristic roots give pure exponential modes. -/
theorem exponentialMode (m b k r : ℝ) (root : m*r^2+b*r+k=0) :
    Driven m b k (fun _ => 0) (fun t => Real.exp (r*t))
      (fun t => Real.exp (r*t)*r) := by
  intro t
  refine ⟨exponentialGrowth r t, _, (exponentialGrowth r t).mul_const r, ?_⟩
  calc
    _ = Real.exp (r*t) * (m*r^2+b*r+k) := by ring
    _ = _ := by rw [root, mul_zero]

theorem drivenSuperposition (m b k c : ℝ) (F G x v y u : ℝ → ℝ)
    (h : Driven m b k F x v) (g : Driven m b k G y u) :
    Driven m b k (fun t => F t+c*G t) (fun t => x t+c*y t) (fun t => v t+c*u t) := by
  intro t
  obtain ⟨hx,a,hv,eq⟩ := h t
  obtain ⟨hy,d,hu,eq'⟩ := g t
  refine ⟨hx.add (hy.const_mul c), a+c*d, hv.add (hu.const_mul c), ?_⟩
  dsimp only
  rw [← eq, ← eq']
  ring

/-- Removing the exponential envelope turns a damped oscillator into
    an undamped one. Substituting b=2*m*γ and k=m*(γ²+w²) recovers
    the underdamped frequency relation (15.26). -/
theorem dampedEnvelope (m γ w : ℝ) (x v : ℝ → ℝ) (h : Oscillator w x v) :
    Driven m (2*m*γ) (m*(γ^2+w^2)) (fun _ => 0)
      (fun t => Real.exp (-γ*t)*x t)
      (fun t => Real.exp (-γ*t)*(-γ)*x t+Real.exp (-γ*t)*v t) := by
  intro t
  have he := exponentialGrowth (-γ) t
  have hx := (h t).1
  have hv := (h t).2
  refine ⟨he.mul hx, _, ((he.mul_const (-γ)).mul hx).add (he.mul hv), ?_⟩
  ring

theorem dampedCosine (m γ w A φ : ℝ) :
    Driven m (2*m*γ) (m*(γ^2+w^2)) (fun _ => 0)
      (fun t => Real.exp (-γ*t)*displacement A w φ t)
      (fun t => Real.exp (-γ*t)*(-γ)*displacement A w φ t+
        Real.exp (-γ*t)*speedComponent A w φ t) :=
  dampedEnvelope m γ w _ _ (phaseSolution A w φ)

theorem criticalMode (m γ : ℝ) :
    Driven m (2*m*γ) (m*γ^2) (fun _ => 0)
      (fun t => t*Real.exp (-γ*t))
      (fun t => 1*Real.exp (-γ*t)+t*(Real.exp (-γ*t)*(-γ))) := by
  intro t
  have h := hasDerivAt_id' t
  have e := exponentialGrowth (-γ) t
  refine ⟨h.mul e, _, (e.const_mul 1).add (h.mul (e.mul_const (-γ))), ?_⟩
  ring

theorem overdampedMode (m γ d : ℝ) :
    Driven m (2*m*γ) (m*(γ^2-d^2)) (fun _ => 0)
      (fun t => Real.exp ((-γ+d)*t)) (fun t => Real.exp ((-γ+d)*t)*(-γ+d)) :=
  exponentialMode _ _ _ _ (by ring)

/-- Forced steady response in sine and cosine coordinates. The linear
    equations on the two coefficients encode amplitude and phase. -/
theorem forcedHarmonic (m b k F w u v : ℝ)
    (hs : (k-m*w^2)*u-b*w*v=F) (hc : (k-m*w^2)*v+b*w*u=0) :
    Driven m b k (fun t => F*Real.sin (w*t))
      (fun t => u*Real.sin (w*t)+v*Real.cos (w*t))
      (fun t => u*(Real.cos (w*t)*w)+v*(-Real.sin (w*t)*w)) := by
  intro t
  have h : HasDerivAt (fun s : ℝ => w*s) w t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul w
  have ds := h.sin
  have dc := h.cos
  refine ⟨(ds.const_mul u).add (dc.const_mul v), _,
    ((dc.mul_const w).const_mul u).add ((ds.neg.mul_const w).const_mul v), ?_⟩
  calc
    _ = ((k-m*w^2)*u-b*w*v)*Real.sin (w*t) +
        ((k-m*w^2)*v+b*w*u)*Real.cos (w*t) := by ring
    _ = _ := by rw [hs, hc, zero_mul, add_zero]

theorem forcedAmplitude (m b k F w u v : ℝ)
    (hs : (k-m*w^2)*u-b*w*v=F) (hc : (k-m*w^2)*v+b*w*u=0) :
    ((k-m*w^2)^2+(b*w)^2)*(u^2+v^2)=F^2 := by
  calc
    _ = ((k-m*w^2)*u-b*w*v)^2+((k-m*w^2)*v+b*w*u)^2 := by ring
    _ = _ := by rw [hs, hc]; ring

/-- Completion of the square in squared frequency identifies the location
    of the amplitude peak whenever the indicated frequency exists. -/
def responseDenominator (m b k w : ℝ) := (k-m*w^2)^2 + (b*w)^2

theorem peakDifference (m b k w r : ℝ) (hr : 2*m^2*r^2=2*m*k-b^2) :
    responseDenominator m b k w - responseDenominator m b k r =
      (m*(w^2-r^2))^2 := by
  unfold responseDenominator
  have h : b^2=2*m*k-2*m^2*r^2 := by linarith
  calc
    _ = (w^2-r^2)*(m^2*(w^2+r^2)-2*m*k+b^2) := by ring
    _ = _ := by rw [h]; ring

theorem peakMinimum (m b k w r : ℝ) (hr : 2*m^2*r^2=2*m*k-b^2) :
    responseDenominator m b k r ≤ responseDenominator m b k w := by
  apply sub_nonneg.mp
  rw [peakDifference m b k w r hr]
  exact sq_nonneg _


theorem phaseAtTime (w φ θ : ℝ) (hw : 0 < w) :
    w*((θ-φ)/w)+φ=θ := by
  field_simp
  ring

theorem amplitudeAttained (A w φ : ℝ) (hw : 0 < w) :
    ∃ t, displacement A w φ t = A ∧ speedComponent A w φ t = 0 := by
  refine ⟨(0-φ)/w, ?_⟩
  simp only [displacement, speedComponent, phaseAtTime w φ 0 hw]
  simp

theorem speedAttained (A w φ : ℝ) (hw : 0 < w) :
    ∃ t, displacement A w φ t = 0 ∧ |speedComponent A w φ t| = |A*w| := by
  refine ⟨(Real.pi/2-φ)/w, ?_⟩
  simp only [displacement, speedComponent, phaseAtTime w φ (Real.pi/2) hw]
  simp

/-- §15.2, equation 15.12: the continuous sinusoidal spring trajectory
has total energy equal to its potential energy at a turning point. -/
theorem springPhaseEnergy {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (A φ t : ℝ) :
    mechanicalEnergy m k (displacement A (angularFrequency m k) φ)
      (speedComponent A (angularFrequency m k) φ) t = k*A^2/2 := by
  obtain ⟨s, hsx, hsv⟩ := amplitudeAttained A (angularFrequency m k) φ
    (angularFrequencyPos hm hk)
  rw [springEnergyConserved hm hk _ _ (phaseSolution A (angularFrequency m k) φ) t s]
  simp [mechanicalEnergy, hsx, hsv]

/-- §15.2, equation 15.13: speed expressed in terms of displacement. -/
theorem springSpeedFromEnergy {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (A φ t : ℝ) :
    |speedComponent A (angularFrequency m k) φ t| =
      Real.sqrt (k/m * (A^2 - (displacement A (angularFrequency m k) φ t)^2)) := by
  have h := springPhaseEnergy hm hk A φ t
  unfold mechanicalEnergy at h
  have hsq : (speedComponent A (angularFrequency m k) φ t)^2 =
      k/m * (A^2 - (displacement A (angularFrequency m k) φ t)^2) := by
    rw [div_mul_eq_mul_div₀]
    apply (eq_div_iff hm.ne').2
    nlinarith only [h]
  rw [← hsq, Real.sqrt_sq_eq_abs]

theorem leastPositivePeriod {A w φ T : ℝ} (hA : A ≠ 0) (hw : 0 < w)
    (ht : 0 < T) (h : Function.Periodic (displacement A w φ) T) : period w ≤ T := by
  have eq := h ((0-φ)/w)
  unfold displacement at eq
  have hz := phaseAtTime w φ 0 hw
  have hs : w*((0-φ)/w+T)+φ=w*T := by linarith
  rw [hs, hz, Real.cos_zero] at eq
  have hc : Real.cos (w*T) = 1 := mul_left_cancel₀ hA eq
  by_contra! hsmall
  have upper : w*T < 2*Real.pi := by
    rw [mul_comm]
    exact (lt_div_iff₀ hw).mp hsmall
  have lower := mul_pos hw ht
  have hp := Real.pi_pos
  exact lower.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) upper).mp hc)

theorem equilibriumAllPeriods (w φ T : ℝ) :
    Function.Periodic (displacement 0 w φ) T := by
  intro t
  simp [displacement]

theorem equilibriumHasNoLeastPeriod (w φ T : ℝ) (ht : 0 < T) :
    ∃ S, 0 < S ∧ S < T ∧ Function.Periodic (displacement 0 w φ) S :=
  ⟨T/2, by linarith, by linarith, equilibriumAllPeriods w φ _⟩

def circularPoint (A w φ t : ℝ) : ℝ × ℝ :=
  (A*Real.cos (w*t+φ), A*Real.sin (w*t+φ))

theorem circularRadius (A w φ t : ℝ) :
    (circularPoint A w φ t).1^2 + (circularPoint A w φ t).2^2 = A^2 := by
  simp only [circularPoint, mul_pow, ← mul_add, unitCircle, mul_one]

theorem circularProjection (A w φ : ℝ) :
    Oscillator w (fun t => (circularPoint A w φ t).1) (speedComponent A w φ) :=
  phaseSolution A w φ

theorem circularTangent (A w φ t : ℝ) :
    HasDerivAt (fun s => (circularPoint A w φ s).2) (w*(circularPoint A w φ t).1) t := by
  have h := (slopeAffine w φ t).sin.const_mul A
  change HasDerivAt (fun s => (circularPoint A w φ s).2)
    (A*(Real.cos (w*t+φ)*w)) t at h
  convert h using 1
  simp only [circularPoint]
  ring

theorem responsePositive {m b k w : ℝ} (hb : 0 < b) (hw : 0 < w) :
    0 < responseDenominator m b k w :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos hb hw))

theorem forcedCoefficients (m b k F w : ℝ) (hb : 0 < b) (hw : 0 < w) :
    ∃ u v : ℝ, (k-m*w^2)*u-b*w*v=F ∧ (k-m*w^2)*v+b*w*u=0 := by
  have hd : responseDenominator m b k w ≠ 0 := (responsePositive hb hw).ne'
  refine ⟨(k-m*w^2)*F/responseDenominator m b k w,
    -(b*w)*F/responseDenominator m b k w, ?_, ?_⟩
  · field_simp
    unfold responseDenominator
    ring
  · field_simp
    ring

theorem undampedResonance (m w F : ℝ) (hf : F ≠ 0) :
    ¬ ∃ u v : ℝ, (m*w^2-m*w^2)*u-0*w*v=F := by
  rintro ⟨u,v,h⟩
  have : F = 0 := by rw [← h]; ring
  exact hf this

/-- At undamped resonance the particular solution has a secular term.
    The drive here is written with magnitude 2*m*w*C to avoid division. -/
theorem secularResponse (m w C : ℝ) :
    Driven m 0 (m*w^2) (fun t => 2*m*w*C*Real.sin (w*t))
      (fun t => (-C)*t*Real.cos (w*t))
      (fun t => (-C)*Real.cos (w*t)+(-C)*t*(-Real.sin (w*t)*w)) := by
  intro t
  have h : HasDerivAt (fun s : ℝ => w*s) w t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul w
  have g : HasDerivAt (fun s : ℝ => (-C)*s) (-C) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-C)
  refine ⟨g.mul h.cos, _, (h.cos.const_mul (-C)).add (g.mul (h.sin.neg.mul_const w)), ?_⟩
  ring

/-! ## Worked examples, University Physics Volume 1, chapter 15

SI numerical values are exact inputs of the idealized models. Expressions
in π are kept exact. The source's rounded values are not used as identities.
-/

/-- Example 15.1, PDF p. 3. Period in seconds and frequency in hertz. -/
theorem ultrasoundFrequency :
    1 / ((0.400 : ℝ) * (1/1000000)) = 2500000 := by norm_num

/-- Example 15.2, PDF p. 8. Infer angular frequency from stiffness and mass,
    without treating the quoted 1.57 seconds as an exact period. -/
theorem blockFrequency : angularFrequency 2 32 = 4 := by
  have h := springFrequencyLaw (m := 2) (k := 32) (by norm_num) (by norm_num)
  have g := angularFrequencyPos (m := 2) (k := 32) (by norm_num) (by norm_num)
  nlinarith

theorem blockPeriod : period (angularFrequency 2 32) = Real.pi / 2 := by
  rw [blockFrequency, period]
  ring

theorem blockInitialState :
    displacement 0.02 4 0 0 = 0.02 ∧ speedComponent 0.02 4 0 0 = 0 := by
  simp [displacement, speedComponent]

theorem blockTrajectory (t : ℝ) :
    HasDerivAt (fun s : ℝ => 0.02 * Real.cos (4*s)) (-0.08*Real.sin (4*t)) t ∧
    HasDerivAt (fun s : ℝ => -0.08 * Real.sin (4*s)) (-0.32*Real.cos (4*t)) t := by
  have h : HasDerivAt (fun s : ℝ => 4*s) 4 t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul 4
  constructor
  · convert h.cos.const_mul (0.02 : ℝ) using 1; ring
  · convert h.sin.const_mul (-0.08 : ℝ) using 1; ring

/-- In SI units the energy for the initial displacement is 0.0064 joule. -/
theorem blockEnergy (t : ℝ) :
    mechanicalEnergy 2 32 (displacement 0.02 4 0) (speedComponent 0.02 4 0) t = 0.0064 := by
  have h := phaseCircle 0.02 0 4 t
  unfold mechanicalEnergy
  nlinarith

/-- Inverse period measurement in the linear pendulum model. -/
theorem recoverGravity (g l T : ℝ) (hg : 0 < g) (hl : 0 < l)
    (ht : T = period (angularFrequency l g)) : g = 4*Real.pi^2*l/T^2 := by
  have htpos : 0 < T := by rw [ht]; exact periodPositive (angularFrequencyPos hl hg)
  have eq := pendulumPeriodSquared hg hl
  rw [← ht] at eq
  apply (eq_div_iff (pow_ne_zero 2 htpos.ne')).2
  rw [eq]
  field_simp

/-- Example 15.3, PDF pp. 23–24. Length converted from 75 cm to 3/4 m. -/
theorem pendulumMeasurement (g : ℝ) (hg : 0 < g)
    (ht : 1.7357 = period (angularFrequency (3/4) g)) :
    g = 300000000*Real.pi^2/301265449 := by
  rw [recoverGravity g (3/4) 1.7357 hg (by norm_num) ht]
  ring

/-- Uniform rod, obtained by integration against the constant mass density. -/
theorem rodInertia (M L : ℝ) (hl : 0 < L) :
    (∫ x in (-L/2)..(L/2), (M/L)*x^2) = M*L^2/12 := by
  rw [intervalIntegral.integral_const_mul, integratePower]
  norm_num
  field_simp
  ring

/-- Example 15.4, PDF pp. 26–27. Shift the pivot from center to end. -/
theorem rodEndInertia (M L : ℝ) : M*L^2/12 + M*(L/2)^2 = M*L^2/3 := by ring

theorem tunedBeam (M L g : ℝ) (hm : 0 < M) (hl : 0 < L)
    (h : (M*L^2/3)*(2*Real.pi*0.50)^2 = M*g*(L/2)) :
    L = 3*g/(2*Real.pi^2) := by
  have hp := Real.pi_pos
  apply (eq_div_iff (show 2*Real.pi^2 ≠ 0 from (mul_pos (by norm_num) (sq_pos_of_pos hp)).ne')).2
  apply mul_left_cancel₀ (mul_ne_zero hm.ne' hl.ne')
  calc
    _ = 6*((M*L^2/3)*(2*Real.pi*0.50)^2) := by ring
    _ = _ := by rw [h]; ring

/-- Example 15.5, PDF p. 28. Torsional stiffness in newton metres per radian. -/
theorem torsionMeasurement (κ : ℝ) (hk : 0 < κ)
    (ht : 0.5 = period (angularFrequency (4*0.30^2/12) κ)) :
    κ = 12*Real.pi^2/25 := by
  rw [recoverGravity κ (4*0.30^2/12) 0.5 hk (by norm_num) ht]
  ring

/-! ## Chapter 15, conceptual questions 1–20

These results make the assumptions behind the mechanical explanations explicit.
See the companion discussion for empirical and qualitative aspects.
-/

/-- Q1. Linear restoring acceleration specifies a solution in phase space. -/
theorem hookeInitialData (m k : ℝ) (hm : 0 < m) (hk : 0 < k)
    (x v : ℝ → ℝ) (dx : ∀ t, HasDerivAt x (v t) t)
    (dv : ∀ t, HasDerivAt v (-(k/m)*x t) t) :
    x = initialPosition (angularFrequency m k) (x 0) (v 0) := by
  apply (fun h => (solutionFormula (angularFrequencyPos hm hk).ne' x v h).1)
  intro t
  refine ⟨dx t, ?_⟩
  rw [pendulumLinearFrequency hk hm]
  exact dv t

/-- Q2–3. Two nonzero-amplitude motions with common frequency have the
same least positive period regardless of phase. -/
theorem commonPeriod {A B w φ ψ : ℝ} (ha : A ≠ 0) (hb : B ≠ 0) (hw : 0 < w) :
    ∀ T > 0, Function.Periodic (displacement A w φ) T ∨
      Function.Periodic (displacement B w ψ) T → period w ≤ T := by
  intro T ht h
  rcases h with h | h
  · exact leastPositivePeriod ha hw ht h
  · exact leastPositivePeriod hb hw ht h

/-- Q4. At fixed mass, larger positive stiffness raises angular frequency. -/
theorem stifferFaster (m k l : ℝ) (hm : 0 < m) (hk : 0 < k) (h : k < l) :
    angularFrequency m k < angularFrequency m l := by
  have ha := angularFrequencyPos hm hk
  have hb := angularFrequencyPos hm (hk.trans h)
  have he := div_lt_div_of_pos_right h hm
  rw [← pendulumLinearFrequency hk hm, ← pendulumLinearFrequency (hk.trans h) hm] at he
  nlinarith

/-- Q5. Frequency falls with increased mass only under fixed stiffness. -/
theorem heavierSlower (m n k : ℝ) (hm : 0 < m) (hk : 0 < k) (h : m < n) :
    angularFrequency n k < angularFrequency m k := by
  have hn := hm.trans h
  have ha := angularFrequencyPos hm hk
  have hb := angularFrequencyPos hn hk
  have he : k/n < k/m := (div_lt_div_iff₀ hn hm).2 (mul_lt_mul_of_pos_left h hk)
  rw [← pendulumLinearFrequency hk hn, ← pendulumLinearFrequency hk hm] at he
  nlinarith

/-- Q6. Static deflection decreases under fixed positive load. -/
theorem reducedSag (F k l : ℝ) (hf : 0 < F) (hk : 0 < k) (h : k < l) :
    F/l < F/k :=
  (div_lt_div_iff₀ (hk.trans h) hk).2 (mul_lt_mul_of_pos_left h hf)

/-- Q7. The equilibrium of a positive-stiffness spring is the strict
minimum of the elastic potential. -/
theorem springPotentialPositive (k x : ℝ) (hk : 0 < k) (hx : x ≠ 0) :
    0 < k*x^2/2 := div_pos (mul_pos hk (sq_pos_of_ne_zero hx)) (by norm_num)

/-- Q8. Instantaneous replacement of dissipated power forces zero energy derivative. -/
theorem compensatedLoss (m b k : ℝ) (F x v : ℝ → ℝ)
    (h : Driven m b k F x v) (balance : ∀ t, F t*v t = b*(v t)^2) (s t : ℝ) :
    mechanicalEnergy m k x v s = mechanicalEnergy m k x v t := by
  apply zeroPowerConservation
  intro u
  have hp := powerForDriven _ _ _ _ _ _ h u
  rw [balance, sub_self] at hp
  exact hp

/-- Q10. A translated equilibrium changes neither velocity nor restoring displacement. -/
theorem verticalProjection (A w φ z t : ℝ) :
    HasDerivAt (fun s => displacement A w φ s + z) (speedComponent A w φ t) t :=
  (displacementSlope A w φ t).add_const z

/-- Q11. The disk radius sets the speed amplitude at fixed angular frequency. -/
theorem largerRadiusFaster (A B w : ℝ) (hw : 0 < w) (h : A < B) :
    A*w < B*w := mul_lt_mul_of_pos_right h hw

/-- Q12. Equal periods require equal ratios of pendulum length to gravity. -/
theorem retunePendulum (g h l r : ℝ) (hg : 0 < g) (hh : 0 < h) (hl : 0 < l)
    (hr : 0 < r) (same : period (angularFrequency l g) = period (angularFrequency r h)) :
    l/g = r/h := by
  have e := pendulumPeriodSquared hg hl
  rw [same, pendulumPeriodSquared hh hr] at e
  have hp := Real.pi_pos
  apply mul_left_cancel₀ (show 4*Real.pi^2 ≠ 0 from (mul_pos (by norm_num) (sq_pos_of_pos hp)).ne')
  rw [← mul_div_assoc, ← mul_div_assoc, e]

/-- Q13. A longer pendulum has a larger positive period. -/
theorem longerPeriod (g l r : ℝ) (hg : 0 < g) (hl : 0 < l) (h : l < r) :
    period (angularFrequency l g) < period (angularFrequency r g) := by
  have h₁ := angularFrequencyPos hl hg
  have h₂ := angularFrequencyPos (hl.trans h) hg
  exact (div_lt_div_iff₀ h₁ h₂).2
    (mul_lt_mul_of_pos_left (heavierSlower l r g hl hg h) (mul_pos (by norm_num) Real.pi_pos))

/-- Q14. Zero-phase cosine begins at an extreme and zero-phase sine at the origin. -/
theorem phaseConventions (A w : ℝ) :
    displacement A w 0 0 = A ∧ speedComponent A w 0 0 = 0 ∧
    HasDerivAt (fun t => A*Real.sin (w*t)) (A*w) 0 := by
  refine ⟨by simp [displacement], by simp [speedComponent], ?_⟩
  simpa using (oscillatoryDerivative w 0).const_mul A

/-- Q15–17. Positive viscous damping dissipates energy strictly whenever
the instantaneous velocity is nonzero. -/
theorem strictDissipation (m b k : ℝ) (hb : 0 < b) (x v : ℝ → ℝ)
    (h : Driven m b k (fun _ => 0) x v) (t : ℝ) (ht : v t ≠ 0) :
    deriv (mechanicalEnergy m k x v) t < 0 := by
  rw [(powerForDriven _ _ _ _ _ _ h t).deriv, zero_mul, zero_sub]
  exact neg_neg_of_pos (mul_pos hb (sq_pos_of_ne_zero ht))

/-- Q18. Opposite-phase loads cancel exactly, unlike coherent loads. -/
theorem oppositeLoads (F w t : ℝ) :
    F*Real.sin (w*t)+F*Real.sin (w*t+Real.pi)=0 := by
  rw [Real.sin_add_pi]
  ring

/-- Q20. For fixed mass and drive frequency a change in stiffness detunes
a previously resonant undamped model. -/
theorem detune (k l m w : ℝ) (h : k=m*w^2) (hne : l ≠ k) :
    0 < responseDenominator m 0 l w := by
  have hd : l-m*w^2 ≠ 0 := sub_ne_zero.mpr (h ▸ hne)
  simpa [responseDenominator] using sq_pos_of_ne_zero hd

/-! ## University Physics Volume 1, chapter 15, problems 21–39
PDF pages 41–42 (printed pages 801–802). All quantities below use SI units
except the explicitly named kilometre and minute conversions. We take
g = 9.80 m/s² for terrestrial weight calculations and ideal lossless springs.
-/

/-- 21. The sine trajectory is a phase-shifted cosine and has the same
    least positive period. With zero phase cosine starts at rest at amplitude. -/
theorem exercise21 (A w φ : ℝ) (ha : A ≠ 0) (hw : 0 < w) :
    let x := fun t => A*Real.sin (w*t+φ)
    Function.Periodic x (period w) ∧
    (∀ T : ℝ, 0 < T → Function.Periodic x T → period w ≤ T) ∧
    displacement A w 0 0 = A ∧ speedComponent A w 0 0 = 0 := by
  have shift : (fun t => A*Real.sin (w*t+φ)) =
      displacement A w (φ-Real.pi/2) := by
    funext t
    rw [displacement, ← add_sub_assoc, Real.cos_sub]
    simp
  dsimp only
  rw [shift]
  refine ⟨displacementPeriodic _ _ hw, fun T ht h => leastPositivePeriod ha hw ht h,
    ?_, ?_⟩ <;> simp [displacement, speedComponent]

/-- 22. Electrical period in seconds. -/
theorem exercise22 : ∀ T : ℝ, 60*T = 1 → T = 1/60 := by intro T h; linarith

/-- 23. Seconds per heartbeat, using 60 seconds per minute. -/
theorem exercise23 : (60 : ℝ)/150 = 0.4 := by norm_num

/-- 24. Tuning fork frequency in hertz. -/
theorem exercise24 : 1 / ((2.50 : ℝ)/1000) = 400 := by norm_num

/-- 25. Stroboscope flashes per second. -/
theorem exercise25 : 1 / ((8.00 : ℝ)/100000) = 12500 := by norm_num

/-- 26. One pulse per tread spacing, frequency in hertz. -/
theorem exercise26 : (30 : ℝ)/(2/100) = 1500 := by norm_num

/-- 27. Eight evenly staggered cylinders, each firing every two revolutions.
    The answers are kilometres per hour and revolutions per minute. -/
theorem exercise27 : (750 : ℝ)/(8/2)/2000*3600 = 337.5 ∧
    (750 : ℝ)/(8/2)*60 = 11250 := by norm_num

/-- 28. Clock spring stiffness in N/m inferred from the measured period. -/
theorem exercise28 (k : ℝ) (hk : 0 < k)
    (ht : 0.500 = period (angularFrequency 0.0150 k)) :
    k = 6*Real.pi^2/25 := by
  rw [recoverGravity k 0.0150 0.500 hk (by norm_num) ht]
  ring

/-- 29. Multiplying the mass by nine divides the frequency by three. -/
theorem exercise29 (m k : ℝ) (hm : 0 < m) (hk : 0 < k) :
    frequency (angularFrequency (9*m) k) = frequency (angularFrequency m k)/3 := by
  have h9 : 0 < 9*m := mul_pos (by norm_num) hm
  have hsq : 9*(angularFrequency (9*m) k)^2 = (angularFrequency m k)^2 := by
    apply mul_left_cancel₀ hm.ne'
    rw [springFrequencyLaw hm hk, ← mul_assoc, mul_comm m 9, springFrequencyLaw h9 hk]
  have hw : 3*angularFrequency (9*m) k = angularFrequency m k := by
    nlinarith [angularFrequencyPos h9 hk, angularFrequencyPos hm hk]
  unfold frequency
  rw [← hw]
  ring

/-- 30. The calibrated spring gives total mass in kg as a function of seconds. -/
theorem exercise30Calibration (k M T : ℝ) (hk : 0 < k) (hm : 0 < M)
    (h₀ : 1.50 = period (angularFrequency 0.500 k))
    (h : T = period (angularFrequency M k)) : M = 2*T^2/9 := by
  have a := springPeriodSquared (m := 0.500) (by norm_num) hk
  have b := springPeriodSquared hm hk
  rw [← h₀] at a
  rw [← h] at b
  have hc : 4*Real.pi^2/k = 9/2 := by
    rw [show 4*Real.pi^2*0.500/k = (4*Real.pi^2/k)*0.500 by ring] at a
    linarith
  rw [show 4*Real.pi^2*M/k = (4*Real.pi^2/k)*M by ring, hc] at b
  linarith

/-- 30. Added mass, in kg, for a two-second period. -/
theorem exercise30 (k M : ℝ) (hk : 0 < k) (hm : 0 < M)
    (h₀ : 1.50 = period (angularFrequency 0.500 k))
    (h : 2 = period (angularFrequency M k)) : M-0.500 = 7/18 := by
  rw [exercise30Calibration k M 2 hk hm h₀ h]
  norm_num

/-- 31. Exact asymmetric leeway in kg and percent relative to the target
    total mass of 8/9 kg, with inclusive time limits. -/

theorem exercise31 (k M T : ℝ) (hk : 0 < k) (hm : 0 < M)
    (h₀ : 1.50 = period (angularFrequency 0.500 k))
    (h : T = period (angularFrequency M k)) :
    ((1.99 ≤ T ∧ T ≤ 2.01) ↔
      (-399/45000 ≤ M-8/9 ∧ M-8/9 ≤ 401/45000)) ∧
    ((-399/45000 ≤ M-8/9 ∧ M-8/9 ≤ 401/45000) ↔
      (-0.9975 ≤ 100*(M-8/9)/(8/9) ∧ 100*(M-8/9)/(8/9) ≤ 1.0025)) := by
  have ht : 0 < T := by rw [h]; exact periodPositive (angularFrequencyPos hm hk)
  have hc := exercise30Calibration k M T hk hm h₀ h
  constructor
  · constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> nlinarith
  · constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

/-- 32. Fish scale stiffness (N/m), inferred mass (kg), and mark spacing (m). -/
theorem exercise32 (k m spacing : ℝ)
    (h₁ : k*0.080 = 10*9.8) (h₂ : k*0.055 = m*9.8) (h₃ : k*spacing = 0.5*9.8) :
    k = 1225 ∧ m = 6.875 ∧ spacing = 0.004 := by
  have hk : k = 1225 := by linarith
  subst k
  exact ⟨rfl, by linarith, by linarith⟩

/-- 33. Rugby scale stiffness (N/m) and eligibility by the strict mass limit (kg). -/
theorem exercise33 (k m : ℝ)
    (h₁ : k*0.0075 = 120*9.8) (h₂ : k*0.0048 = m*9.8) :
    k = 156800 ∧ m = 76.8 ∧ m < 85 := by
  exact ⟨by linarith, by linarith, by linarith⟩

/-- 34. Ideal transfer from spring energy to plunger kinetic energy.
    Results are stiffness in N/m and final compression force in N. -/
theorem exercise34 (k : ℝ) (h : k*0.150^2/2 = 0.0500*20^2/2) :
    k = 8000/9 ∧ k*0.150 = 400/3 := by
  constructor <;> linarith

/-- 35. Static stiffness (N/m). During contact, positive upward acceleration
    of the rider requires greater compression (m) than at rest. -/
theorem exercise35 (k : ℝ) (h : k*0.120 = 80*9.8) :
    k = 19600/3 ∧ ∀ x a : ℝ, 0 < a → k*x-80*9.8=80*a → 0.120 < x := by
  have hk : k = 19600/3 := by linarith
  refine ⟨hk, ?_⟩
  intro x a ha hx
  rw [hk] at hx
  linarith

/-- 36. Two loaded lengths determine stiffness (N/m) and unloaded length (m). -/
theorem exercise36 (k L : ℝ)
    (ha : k*(0.200-L) = 0.300*9.8) (hb : k*(0.750-L) = 1.95*9.8) :
    k = 29.4 ∧ L = 0.100 := by
  have hk : k = 29.4 := by linarith
  rw [hk] at ha
  exact ⟨hk, by linarith⟩

/-- 37. Nonnegative turning-point stretch after a two-metre free fall.
    The gravitational work includes both the free fall and subsequent stretch. -/
theorem exercise37Stretch (k x : ℝ) (hk : 0 < k) (hx : 0 ≤ x)
    (he : k*x^2/2 = 90*9.8*(2+x)) :
    x = (882 + Real.sqrt (882^2 + 3528*k))/k := by
  have hs : (k*x-882)^2 = 882^2+3528*k := by
    have hc := congrArg (fun y : ℝ => k*y) he

    linarith
  have hp : 0 ≤ k*x-882 := by
    by_contra! h
    have hn := mul_nonneg hk.le hx
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hn h.le]
  rw [← hs, Real.sqrt_sq hp]
  exact (eq_div_iff hk.ne').mpr (by ring)

/-- 37. Frequency (Hz) and maximum extension (m) at each rope length.
    Twice the uniform length halves stiffness, with the same initial slack. -/
theorem exercise37 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : 14000*x^2/2 = 90*9.8*(2+x))
    (h₂ : 7000*y^2/2 = 90*9.8*(2+y)) :
    frequency (angularFrequency 90 14000) = Real.sqrt (1400/9)/(2*Real.pi) ∧
    x = (882 + Real.sqrt (882^2 + 3528*14000))/14000 ∧
    frequency (angularFrequency 90 7000) = Real.sqrt (700/9)/(2*Real.pi) ∧
    y = (882 + Real.sqrt (882^2 + 3528*7000))/7000 := by
  refine ⟨?_, exercise37Stretch 14000 x (by norm_num) hx h₁, ?_,
    exercise37Stretch 7000 y (by norm_num) hy h₂⟩ <;>
    norm_num [frequency, angularFrequency]

/-- 38. The rising vertical shadow starts at zero. The oscillator predicate
    includes both derivatives, so acceleration is minus ω² times position. -/
theorem exercise38 (A w : ℝ) (ha : 0 < A) (hw : 0 < w) :
    Oscillator w (fun t => A*Real.sin (w*t)) (fun t => A*w*Real.cos (w*t)) ∧
    A*Real.sin (w*0) = 0 ∧ 0 < A*w*Real.cos (w*0) := by
  refine ⟨?_, by simp, by simpa using mul_pos ha hw⟩
  intro t
  have h : HasDerivAt (fun s : ℝ => w*s) w t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul w
  constructor
  · convert h.sin.const_mul A using 1; ring
  · convert h.cos.const_mul (A*w) using 1; ring

/-- 39. Peak speed (m/s) attained in every phase and kinetic energy (J). -/
theorem exercise39 (φ : ℝ) :
    let w := angularFrequency 0.0100 1.25
    (∀ t, |speedComponent 0.030 w φ t| ≤ 0.030*Real.sqrt 125) ∧
    (∃ t, |speedComponent 0.030 w φ t| = 0.030*Real.sqrt 125) ∧
    0.0100*(0.030*Real.sqrt 125)^2/2 = 0.0005625 := by
  have hw : 0 < angularFrequency 0.0100 1.25 :=
    angularFrequencyPos (by norm_num) (by norm_num)
  have he : |0.030*angularFrequency 0.0100 1.25| = 0.030*Real.sqrt 125 := by
    rw [abs_of_pos (mul_pos (by norm_num) hw)]
    norm_num [angularFrequency]
  obtain ⟨t, _, ht⟩ := speedAttained 0.030 _ φ hw
  refine ⟨fun s => (speedBound 0.030 φ _ s).trans_eq he, ⟨t, ht.trans he⟩, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 125)]
  norm_num

/-- Problem 40, PDF p. 42. Ideal scotch yoke, radius 0.03 m, frequency
60 Hz. The sharp upper bound for blade speed is 3.6π m/s. -/
theorem problem40 (φ : ℝ) :
    (∀ t, |speedComponent 0.03 (2*Real.pi*60) φ t| ≤ 3.6*Real.pi) ∧
    ∃ t, |speedComponent 0.03 (2*Real.pi*60) φ t| = 3.6*Real.pi := by
  have hw : 0 < 2*Real.pi*60 := by positivity
  have hs : |(0.03 : ℝ)*(2*Real.pi*60)| = 3.6*Real.pi := by
    rw [abs_of_pos (by positivity)]
    ring
  obtain ⟨t, _, ht⟩ := speedAttained 0.03 (2*Real.pi*60) φ hw
  exact ⟨fun s => (speedBound 0.03 φ (2*Real.pi*60) s).trans_eq hs, t, ht.trans hs⟩

/-- Problem 41, PDF p. 42. Parallel rays and a centered projection.
At five revolutions per minute the radius-2 m shadow has the indicated
position in m and velocity in m/s for arbitrary initial phase. -/
theorem problem41 (φ t : ℝ) :
    2*Real.pi*(5/60) = Real.pi/6 ∧
    HasDerivAt (fun s : ℝ => 2*Real.cos (Real.pi/6*s+φ))
      (-(Real.pi/3)*Real.sin (Real.pi/6*t+φ)) t := by
  constructor
  · ring
  · have h := displacementSlope 2 (Real.pi/6) φ t
    unfold displacement speedComponent at h
    rw [show 2*(Real.pi/6) = Real.pi/3 by ring] at h
    exact h

/-- Problem 42, PDF p. 42. Length in m at 0.500 s, using the small-angle
model with g = 9.80 m/s². -/
theorem problem42 (l : ℝ) (hl : 0 < l)
    (ht : 0.5 = period (angularFrequency l 9.8)) :
    l = 0.6125 / Real.pi^2 := by
  have h := recoverGravity 9.8 l 0.5 (by norm_num) hl ht
  apply (eq_div_iff (by positivity : Real.pi^2 ≠ 0)).2
  rw [mul_comm l]
  field_simp at h
  linarith

/-- Problem 43, PDF p. 43. Length in m for a one-second small-angle
pendulum at g = 9.80 m/s². -/
theorem problem43 (l : ℝ) (hl : 0 < l)
    (ht : 1 = period (angularFrequency l 9.8)) :
    l = 2.45 / Real.pi^2 := by
  have h := recoverGravity 9.8 l 1 (by norm_num) hl ht
  apply (eq_div_iff (by positivity : Real.pi^2 ≠ 0)).2
  rw [mul_comm l]
  linarith

/-- Problem 44, PDF p. 43. Small-angle period in s for 1 m and g = 9.80 m/s². -/
theorem problem44 :
    period (angularFrequency 1 9.8) = 2*Real.pi / Real.sqrt 9.8 := by
  simp [period, angularFrequency]

/-- Problem 45, PDF p. 43. Treat the child as a point mass 4 m below
the pivot. One full small-angle cycle in seconds, g = 9.80 m/s². -/
theorem problem45 :
    period (angularFrequency 4 9.8) = 2*Real.pi / Real.sqrt 2.45 := by
  unfold period angularFrequency
  rw [show (9.8 : ℝ)/4 = 2.45 by norm_num]

/-- Problem 46, PDF p. 43. Small-angle frequency in Hz for 5 cm
at g = 9.80 m/s². -/
theorem problem46 : frequency (angularFrequency 0.05 9.8) = 7/Real.pi := by
  have h := springFrequencyLaw (m := 0.05) (k := 9.8) (by norm_num) (by norm_num)
  have hp := angularFrequencyPos (m := 0.05) (k := 9.8) (by norm_num) (by norm_num)
  have hw : angularFrequency 0.05 9.8 = 14 := by nlinarith
  rw [frequency, hw]
  have hpi := Real.pi_pos
  field_simp; ring

/-- Problem 47, PDF p. 43. Replace both birds by a point mass at
the combined center, 0.1 m from the pivot. Frequency in Hz at g = 9.80 m/s². -/
theorem problem47 :
    frequency (angularFrequency 0.1 9.8) = Real.sqrt 98 / (2*Real.pi) := by
  unfold frequency angularFrequency
  rw [show (9.8 : ℝ)/0.1 = 98 by norm_num]

/-- Problem 48, PDF p. 43. Same small-angle pendulum, g in m/s².
The new period in seconds differs by less than five milliseconds,
illustrating the precision needed to detect the change. -/
theorem problem48 (l : ℝ) (hl : 0 < l)
    (ht : 3 = period (angularFrequency l 9.79)) :
    let T := period (angularFrequency l 9.82)
    T = Real.sqrt (9*9.79/9.82) ∧ 2.995 < T ∧ T < 2.996 := by
  let T := period (angularFrequency l 9.82)
  have hp : 0 < T := periodPositive (angularFrequencyPos hl (by norm_num))
  have h := pendulumPeriodSquared (g := 9.79) (by norm_num) hl
  rw [← ht] at h
  have e : T^2 = 9*9.79/9.82 := by
    unfold T
    rw [pendulumPeriodSquared (by norm_num) hl]
    field_simp at h ⊢
    linarith
  change T = Real.sqrt (9*9.79/9.82) ∧ 2.995 < T ∧ T < 2.996
  refine ⟨?_, ?_, ?_⟩
  · rw [← e, Real.sqrt_sq hp.le]
  · nlinarith
  · nlinarith

/-- Problem 49, PDF p. 43. Gravity in m/s² from the two periods in s,
keeping the small-angle pendulum length fixed. -/
theorem problem49 (l g : ℝ) (hl : 0 < l) (hg : 0 < g)
    (first : 2 = period (angularFrequency l 9.8))
    (second : 1.99796 = period (angularFrequency l g)) :
    g = 39.2 / 1.99796^2 := by
  have h := recoverGravity 9.8 l 2 (by norm_num) hl first
  rw [recoverGravity g l 1.99796 hg hl second]
  rw [show 4*Real.pi^2*l = 39.2 by linarith]

/-- Problem 50, PDF p. 43. Period multipliers at fixed gravity for
doubling the length and reducing it by 5%, respectively. -/

theorem problem50 (l g : ℝ) (hl : 0 < l) (hg : 0 < g) :
    period (angularFrequency (2*l) g) = Real.sqrt 2 * period (angularFrequency l g) ∧
    period (angularFrequency (0.95*l) g) = Real.sqrt 0.95 * period (angularFrequency l g) := by
  have scale (r : ℝ) (hr : 0 < r) :
      period (angularFrequency (r*l) g) = Real.sqrt r * period (angularFrequency l g) := by
    have a := periodPositive (angularFrequencyPos (mul_pos hr hl) hg)
    have b := periodPositive (angularFrequencyPos hl hg)
    have c := mul_pos (Real.sqrt_pos.2 hr) b
    have eq : period (angularFrequency (r*l) g)^2 =
        (Real.sqrt r * period (angularFrequency l g))^2 := by
      rw [mul_pow, Real.sq_sqrt hr.le, pendulumPeriodSquared hg (mul_pos hr hl),
        pendulumPeriodSquared hg hl]
      ring
    exact (Real.sqrt_sq a.le).symm.trans ((congrArg Real.sqrt eq).trans (Real.sqrt_sq c.le))
  exact ⟨scale 2 (by norm_num), scale 0.95 (by norm_num)⟩

/-- Problem 51, PDF p. 43. Turning-point energies in J for fixed
stiffness in N/m and amplitude in m. The loss is 5.91% per cycle. -/
theorem problem51 (k A : ℝ) :
    k*A^2/2 - k*((1-3/100)*A)^2/2 = (5.91/100)*(k*A^2/2) := by ring

/-- Problem 52, PDF p. 43. Dissipated energy in J for the 1200 kg
car returning to equilibrium at rest from 0.800 m/s. -/
theorem problem52 : (1200 : ℝ)*0.800^2/2 = 384 := by norm_num

/-- Problem 53, PDF p. 43. Energy in J removed from a 50000 N/m spring
initially displaced by 0.075 m, starting and ending at rest. -/
theorem problem53 : (50000 : ℝ)*0.075^2/2 = 140.625 := by norm_num

/-- Problem 54, PDF p. 43. Equilibrium extension x in m, gravitational
energy loss and elastic energy in J. Half the lost energy must leave
the mechanical system during settling, e.g. through damping. -/
theorem problem54 (x : ℝ) (balance : 40*x = 0.5*9.8) :
    x = 0.1225 ∧ 0.5*9.8*x = 0.60025 ∧ 40*x^2/2 = 0.300125 ∧
    0.5*9.8*x - 40*x^2/2 = 40*x^2/2 := by
  have hx : x = 0.1225 := by linarith
  rw [hx]
  norm_num

/-- Problem 55(a), PDF p. 43. Static friction criterion for extensions
in m at g = 9.80 m/s². -/
theorem problem55a (x : ℝ) :
    150*x ≤ 0.1*0.75*9.8 ↔ x ≤ 0.0049 := by constructor <;> intro h <;> linarith

/-- Problem 55(b), PDF p. 43. Start at twice the threshold. For the first
positive sliding distance d in m ending at rest, work against kinetic
friction equals the spring energy drop. The residual displacement is
within the sticking interval, so this is also the total distance. -/
theorem problem55b (d : ℝ) (hd : 0 < d)
    (work : 150*(2*0.0049)^2/2 - 150*(2*0.0049-d)^2/2 = 0.085*0.75*9.8*d) :
    d = 0.01127 ∧ 150*|2*0.0049-d| ≤ 0.1*0.75*9.8 := by
  have h : d*(d-0.01127) = 0 := by linarith
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd.ne')
  rw [eq]
  norm_num

/-- Problem 56(a), PDF p. 44. The amplitude equals the static extension
a in m. At the bottom the upward Hooke force in N is twice the weight. -/
theorem problem56a (k m g a : ℝ) (balance : k*a = m*g) :
    k*(a+a) = 2*m*g := by rw [mul_add, balance]; ring

/-- Problem 56(b–d), PDF p. 44. Downward coordinate in m from the unloaded
end, g = 9.80 m/s². Interpret the printed M/m as N/m and use the vertical
configuration. Equilibrium extension and amplitude are both 0.245 m.
The sharp speed bound in m/s holds for any choice of time origin. -/
theorem problem56bcd (a φ : ℝ) (balance : 10*a = 0.25*9.8) :
    a = 0.245 ∧
    (∀ t, |speedComponent a (angularFrequency 0.25 10) φ t| ≤ 0.245*Real.sqrt 40) ∧
    ∃ t, |speedComponent a (angularFrequency 0.25 10) φ t| = 0.245*Real.sqrt 40 := by
  have ha : a = 0.245 := by linarith
  have hw : angularFrequency 0.25 10 = Real.sqrt 40 := by
    unfold angularFrequency
    rw [show (10 : ℝ)/0.25 = 40 by norm_num]
  rw [ha, hw]
  have hs : |(0.245 : ℝ)*Real.sqrt 40| = 0.245*Real.sqrt 40 := abs_of_pos (by positivity)
  obtain ⟨t, _, ht⟩ := speedAttained 0.245 (Real.sqrt 40) φ (by positivity)
  exact ⟨rfl, fun s => (speedBound 0.245 φ (Real.sqrt 40) s).trans_eq hs, t, ht.trans hs⟩

/-- Problem 57, PDF p. 44. With negligible board mass and the same
positive stiffness, infer the second diver's mass in kg from periods in s. -/
theorem problem57 (m k : ℝ) (hm : 0 < m) (hk : 0 < k)
    (first : 0.8 = period (angularFrequency 55 k))
    (second : 1.05 = period (angularFrequency m k)) : m = 24255/256 := by
  have h₁ := recoverGravity k 55 0.8 hk (by norm_num) first
  have h₂ := recoverGravity k m 1.05 hk hm second
  apply mul_left_cancel₀ (by positivity : Real.pi^2 ≠ 0)
  field_simp at h₁ h₂
  linarith

/-! ## University Physics Volume 1, chapter 15, PDF pp. 44–45

Use SI units and the conventional classroom value g = 9.80 m/s² on Earth.
Pendulum calculations use the small-angle model. -/

/-- Problem 58. The same board stiffness gives a loaded frequency
of √(32/17) Hz. The diver moves with the board. -/
theorem problem58 (f : ℝ) (hf : 0 < f)
    (same : (10+75)*f^2 = 10*4^2) : f = Real.sqrt (32/17) := by
  have eq : f^2 = 32/17 := by linarith
  rw [← eq, Real.sqrt_sq hf.le]

/-- Problem 59. Static stiffness in N/m, bounce period in s, and
peak speed in m/s for a 0.200 m amplitude. -/
theorem problem59 (k : ℝ) (balance : k*0.250 = 8*9.8) :
    k = 313.6 ∧ period (angularFrequency 8 k) = 2*Real.pi/Real.sqrt 39.2 ∧
    0.2 * angularFrequency 8 k = Real.sqrt 39.2/5 := by
  have hk : k = 313.6 := by linarith
  have hw : angularFrequency 8 k = Real.sqrt 39.2 := by
    unfold angularFrequency
    rw [hk]
    congr 1
    norm_num
  rw [hw, period]
  exact ⟨hk, rfl, by ring⟩

/-- Problem 60. The cosine trajectory starts from rest at 4 cm.
At 3 s the displacement, velocity and acceleration are in m, m/s and m/s². -/
theorem problem60 :
    let w := angularFrequency 5 100
    let x := displacement 0.04 w 0
    let v := speedComponent 0.04 w 0
    Oscillator w x v ∧ x 0 = 0.04 ∧ v 0 = 0 ∧
    x 3 = 0.04*Real.cos (w*3) ∧ v 3 = -(0.04*w)*Real.sin (w*3) ∧
    HasDerivAt v (-0.8*Real.cos (w*3)) 3 := by
  dsimp only
  refine ⟨phaseSolution _ _ _, by simp [displacement], by simp [speedComponent],
    by simp [displacement], by simp [speedComponent], ?_⟩
  have hw : (angularFrequency 5 100)^2 = 20 := by
    linarith [springFrequencyLaw (m := 5) (k := 100) (by norm_num) (by norm_num)]
  have h := velocitySlope 0.04 (angularFrequency 5 100) 0 3
  rw [hw, displacement, add_zero] at h
  convert h using 1; ring

/-- Problem 61. At fixed length the squared Moon/Earth period ratio
is the inverse gravity ratio. The positive root gives the period ratio. -/
theorem problem61 (ratio : ℝ) (hp : 0 < ratio) (law : 1.63*ratio^2 = 9.8) :
    ratio = Real.sqrt (980/163) := by
  have eq : ratio^2 = 980/163 := by linarith
  rw [← eq, Real.sqrt_sq hp.le]

/-- Problem 62. One revolution takes twelve Earth-clock hours multiplied
by the period ratio. The result is in elapsed hours on the Moon. -/
theorem problem62 (ratio hours : ℝ) (hp : 0 < ratio) (law : 1.63*ratio^2 = 9.8)
    (turn : hours = 12*ratio) : hours = 12*Real.sqrt (980/163) := by
  rw [turn, problem61 ratio hp law]

/-- Problem 63. The fast clock registers 86405 s during 86400 s.
The length must increase by the following fraction of its old value. -/
theorem problem63 (fraction : ℝ)
    (lengthLaw : 1+fraction = ((86400+5)/86400 : ℝ)^2) :
    fraction = 34561/298598400 := by linarith

/-- Problem 64. One-dimensional elastic impact at the lowest point,
using relative speed reversal. The subsequent arc displacement is in m
for a linearized pendulum of length 1 m. -/
theorem problem64 (u v : ℝ) (momentum : 0.1*20 = 0.1*u+2*v)
    (elastic : v-u = 20) (x dx : ℝ → ℝ)
    (motion : Oscillator (angularFrequency 1 9.8) x dx)
    (start : x 0 = 0) (launch : dx 0 = v) :
    v = 40/21 ∧ x = initialPosition (angularFrequency 1 9.8) 0 (40/21) := by
  have hv : v = 40/21 := by linarith
  have hw := angularFrequencyPos (m := 1) (k := 9.8) (by norm_num) (by norm_num)
  exact ⟨hv, by rw [(solutionFormula hw.ne' x dx motion).1, start, launch, hv]⟩

/-- Problem 65. Sticking impact at the lowest point, then the
small-angle arc displacement in m of the combined mass. -/
theorem problem65 (v : ℝ) (momentum : 0.1*20 = (0.1+2)*v)
    (x dx : ℝ → ℝ) (motion : Oscillator (angularFrequency 1 9.8) x dx)
    (start : x 0 = 0) (launch : dx 0 = v) :
    v = 20/21 ∧ x = initialPosition (angularFrequency 1 9.8) 0 (20/21) := by
  have hv : v = 20/21 := by linarith
  have hw := angularFrequencyPos (m := 1) (k := 9.8) (by norm_num) (by norm_num)
  exact ⟨hv, by rw [(solutionFormula hw.ne' x dx motion).1, start, launch, hv]⟩

/-- Problem 66. For a uniform rod pivoted at one end, T² scales
with length. The result is the exact percentage increase for 10 °C. -/
theorem problem66 (ratio : ℝ) (hp : 0 < ratio)
    (rod : ratio^2 = 1 + 18/1000000*10) :
    100*(ratio-1) = 100*(Real.sqrt 1.00018 - 1) := by
  have eq : ratio^2 = 1.00018 := by linarith
  rw [← eq, Real.sqrt_sq hp.le]

/-- Problem 67. Period in seconds and sharp static-friction bound
on a nonnegative amplitude in metres. -/
theorem problem67 (A : ℝ) :
    period (angularFrequency (2+0.5) 100) = 2*Real.pi/Real.sqrt 40 ∧
    (0.5*(100/(2+0.5))*A ≤ 0.45*0.5*9.8 ↔ A ≤ 0.11025) := by
  constructor
  · have eq : (100 : ℝ)/(2+0.5) = 40 := by norm_num
    rw [period, angularFrequency, eq]
  · constructor <;> intro h <;> linarith

/-- Problem 68. Energy in joules and elapsed time in seconds under
constant net power input with no losses. -/
theorem problem68 (t : ℝ)
    (energy : 10^8*0.1^2/2 + 10^4*t = 10^8*0.5^2/2) :
    (10 : ℝ)^8*0.1^2/2 = 500000 ∧ t = 1200 := by
  exact ⟨by norm_num, by linarith⟩

/-- Problem 69. The 2 s tuned absorber has stiffness in N/m and
stores this energy in J at a 2 m displacement. -/
theorem problem69 (k : ℝ) (tuning : k = 4*10^5*(2*Real.pi/2)^2) :
    k = 400000*Real.pi^2 ∧ k*2^2/2 = 800000*Real.pi^2 := by
  rw [tuning]
  constructor <;> ring

/-- Problem 70. Real cosine mode of the stable air parcel, with N in
rad/s and initial displacement in m. This verifies the real mode only,
rather than the complex exponential representation. -/
theorem problem70 (N g density gradient z t : ℝ)
    (stable : g/density*gradient = -(N^2)) :
    HasDerivAt (displacement z N 0) (speedComponent z N 0 t) t ∧
    HasDerivAt (speedComponent z N 0)
      (g/density*gradient*displacement z N 0 t) t := by
  rw [stable]
  exact phaseSolution z N 0 t

/-- Problem 71. Molecular force in N, with U in J and lengths in m. -/
def molecularForce (U R r : ℝ) := 12*U*((R/r)^12-(R/r)^6)/r

/-- Problem 71(a). The force equals the negative potential gradient. -/
theorem problem71 (U R r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => U*((R/x)^12-2*(R/x)^6))
      (-molecularForce U R r) r := by
  have h := (hasDerivAt_const r R).div (hasDerivAt_id' r) hr.ne'
  have d := ((h.pow 12).sub ((h.pow 6).const_mul 2)).const_mul U
  convert d using 1
  unfold molecularForce
  norm_num [Pi.div_apply]
  field_simp
  ring

/-- Problem 71(b). The tangent law at equilibrium has Hooke stiffness
72 U/R² in N/m. This uses differentiation in place of a series expansion. -/
theorem problem71Hooke (U R : ℝ) (hR : 0 < R) :
    molecularForce U R R = 0 ∧
    HasDerivAt (molecularForce U R) (-(72*U/R^2)) R := by
  constructor
  · simp [molecularForce, div_self hR.ne']
  · have h := (hasDerivAt_const R R).div (hasDerivAt_id' R) hR.ne'
    have d := (((h.pow 12).sub (h.pow 6)).const_mul (12*U)).div
      (hasDerivAt_id' R) hR.ne'
    unfold molecularForce
    convert d using 1
    norm_num [Pi.sub_apply, Pi.div_apply, Pi.pow_apply, div_self hR.ne']
    field_simp
    ring

/-- Higher-order coefficients of the sixth-power binomial expansion. -/
def molecularBinomialSix (e : ℝ) : ℝ := 15 + 20*e + 15*e^2 + 6*e^3 + e^4

/-- The nonconstant terms of the thirteenth-power binomial expansion divided by e. -/
def molecularBinomialThirteen (e : ℝ) : ℝ :=
  13 + 78*e + 286*e^2 + 715*e^3 + 1287*e^4 + 1716*e^5 + 1716*e^6 +
  1287*e^7 + 715*e^8 + 286*e^9 + 78*e^10 + 13*e^11 + e^12

/-- Coefficient of e² in the error of the linear force law. -/
def molecularHookeRemainder (U R e : ℝ) : ℝ :=
  (12*U/R) * (6*molecularBinomialThirteen e - molecularBinomialSix e) / (1 + e)^13

/-- Problem 71, binomial approach: e is the relative displacement (r − R)/R. -/
theorem problem71Binomial (U R e : ℝ) (hR : 0 < R) (he : -1 < e) :
    molecularForce U R (R*(1 + e)) =
      -(72*U/R)*e + e^2*molecularHookeRemainder U R e := by
  have hs : 1 + e ≠ 0 := ne_of_gt (by linarith)
  have hratio : R / (R*(1 + e)) = 1 / (1 + e) := by
    field_simp [hR.ne', hs]
  have h6 : (1 + e)^6 - 1 = 6*e + e^2*molecularBinomialSix e := by
    unfold molecularBinomialSix
    ring
  have h13 : (1 + e)^13 = 1 + e*molecularBinomialThirteen e := by
    unfold molecularBinomialThirteen
    ring
  have hnum :
      6*e*(1 + e)^13 - ((1 + e)^6 - 1) =
        e^2*(6*molecularBinomialThirteen e - molecularBinomialSix e) := by
    rw [h13, h6]
    ring
  calc
    molecularForce U R (R*(1 + e)) =
        -(12*U/R)*((1 + e)^6 - 1)/(1 + e)^13 := by
      unfold molecularForce
      rw [hratio]
      field_simp [hR.ne', hs]
      ring
    _ = -(72*U/R)*e + (12*U/R) *
        (6*e*(1 + e)^13 - ((1 + e)^6 - 1))/(1 + e)^13 := by
      field_simp [hR.ne', hs]
      ring
    _ = _ := by
      rw [hnum]
      unfold molecularHookeRemainder
      ring

/-- The factor left after dividing the error by e² is regular at equilibrium. -/
theorem problem71RemainderContinuous (U R : ℝ) :
    ContinuousAt (molecularHookeRemainder U R) 0 := by
  have hSix : Continuous molecularBinomialSix := by
    unfold molecularBinomialSix
    exact (Continuous.add
      (Continuous.add
      (Continuous.add
      (Continuous.add
      (continuous_const : Continuous (fun _ : ℝ => (15 : ℝ)))
      (continuous_id.const_mul 20))
      ((continuous_id.pow 2).const_mul 15))
      ((continuous_id.pow 3).const_mul 6))
      (continuous_id.pow 4))
  have hThirteen : Continuous molecularBinomialThirteen := by
    unfold molecularBinomialThirteen
    exact (Continuous.add
      (Continuous.add
      (Continuous.add
      (Continuous.add
      (Continuous.add
      (Continuous.add
      (Continuous.add
      (Continuous.add
      (Continuous.add
      (Continuous.add
      (Continuous.add
      (Continuous.add
      (continuous_const : Continuous (fun _ : ℝ => (13 : ℝ)))
      (continuous_id.const_mul 78))
      ((continuous_id.pow 2).const_mul 286))
      ((continuous_id.pow 3).const_mul 715))
      ((continuous_id.pow 4).const_mul 1287))
      ((continuous_id.pow 5).const_mul 1716))
      ((continuous_id.pow 6).const_mul 1716))
      ((continuous_id.pow 7).const_mul 1287))
      ((continuous_id.pow 8).const_mul 715))
      ((continuous_id.pow 9).const_mul 286))
      ((continuous_id.pow 10).const_mul 78))
      ((continuous_id.pow 11).const_mul 13))
      (continuous_id.pow 12))
  have hDen : Continuous (fun e : ℝ => (1 + e)^13) :=
    (continuous_const.add continuous_id).pow 13
  exact (((hThirteen.const_mul 6).sub hSix).const_mul (12*U/R)).continuousAt.div
    hDen.continuousAt (by norm_num)

/-- A local quadratic error bound in the dimensionless displacement. -/
theorem problem71QuadraticError (U R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∃ η : ℝ, 0 < η ∧ ∀ e : ℝ, |e| < η →
      |molecularForce U R (R*(1 + e)) + (72*U/R)*e| ≤ C*e^2 := by
  obtain ⟨δ, hδ, hlocal⟩ :=
    Metric.continuousAt_iff.mp (problem71RemainderContinuous U R) 1 zero_lt_one
  refine ⟨|molecularHookeRemainder U R 0| + 1, by positivity,
    min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro e he
  have hsmall : |e| < 1 := he.trans_le (min_le_right _ _)
  have hbelow : -1 < e := (abs_lt.mp hsmall).1
  have hclose := hlocal (show dist e 0 < δ by
    simpa only [Real.dist_eq, sub_zero] using he.trans_le (min_le_left δ 1))
  rw [Real.dist_eq] at hclose
  have hbound : |molecularHookeRemainder U R e| ≤ |molecularHookeRemainder U R 0| + 1 := by
    calc
      _ = |(molecularHookeRemainder U R e - molecularHookeRemainder U R 0) +
             molecularHookeRemainder U R 0| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  rw [problem71Binomial U R e hR hbelow]
  have hexact : -(72*U/R)*e + e^2*molecularHookeRemainder U R e + (72*U/R)*e =
      e^2*molecularHookeRemainder U R e := by ring
  rw [hexact, abs_mul, abs_of_nonneg (sq_nonneg e), mul_comm (e^2)]
  exact mul_le_mul_of_nonneg_right hbound (sq_nonneg e)

/-- Problem 72. Hours indicated since noon, with four-significant-digit
rounding certified for both lengthening (23.88) and shortening (24.12).
The hypotheses are the squared clock-rate laws for 24 actual hours. -/
theorem problem72 (slow fast : ℝ) (hs : 0 < slow) (hf : 0 < fast)
    (longer : 1.01*slow^2 = 24^2) (shorter : 0.99*fast^2 = 24^2) :
    (23.875 < slow ∧ slow < 23.885) ∧ (24.115 < fast ∧ fast < 24.125) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hs.le]
  · by_contra! h
    nlinarith [sq_nonneg (slow-23.885)]
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hf.le]
  · by_contra! h
    nlinarith [sq_nonneg (fast-24.125)]

/-- Problem 73. Static compression in metres and the stiffness of each
identical parallel spring in N/m. -/
theorem problem73 (x k : ℝ) (balance : 130000*x = 1000*9.8)
    (parallel : 4*k = 130000) : x = 49/650 ∧ k = 32500 := by
  constructor <;> linarith

/-- Q9. A daily signal can solve either a stable or an unstable forced
linear equation. Observing the signal alone cannot determine the sign of
the stiffness. The input below is allowed to vary with the model. -/
theorem drivenAmbiguity (A w φ k : ℝ) :
    Driven 1 0 k (fun t => (k-w^2)*displacement A w φ t)
      (displacement A w φ) (speedComponent A w φ) := by
  intro t
  obtain ⟨hx,hv⟩ := phaseSolution A w φ t
  refine ⟨hx, _, hv, ?_⟩
  ring

/-- Q14. Initial accelerations for zero-phase cosine and sine. -/
theorem phaseAccelerations (A w : ℝ) :
    HasDerivAt (speedComponent A w 0) (-(w^2)*A) 0 ∧
    HasDerivAt (fun t : ℝ => A*(Real.cos (w*t)*w)) 0 0 := by
  constructor
  · simpa [displacement] using (phaseSolution A w 0 0).2
  · simpa using ((((hasDerivAt_id' (0 : ℝ)).const_mul w).cos).mul_const w).const_mul A

/-- Q19. At fixed stiffness and mass, free viscous motion with nonzero
velocity cannot conserve energy at all times. -/
theorem energyCannotBeConstant (m b k : ℝ) (hb : 0 < b) (x v : ℝ → ℝ)
    (h : Driven m b k (fun _ => 0) x v) (t : ℝ) (ht : v t ≠ 0) :
    ¬ ∃ c : ℝ, ∀ s, mechanicalEnergy m k x v s = c := by
  rintro ⟨c,hc⟩
  have hn := strictDissipation m b k hb x v h t ht
  have he : mechanicalEnergy m k x v = (fun _ => c) := funext hc
  rw [he, (hasDerivAt_const t c).deriv] at hn
  exact lt_irrefl _ hn

/-- Problem 70. The exponential mode for either characteristic root,
analytically continued to complex time. -/
theorem problem70Exponential (z r N t : ℂ) (root : r^2 = -(N^2)) :
    HasDerivAt (fun s : ℂ => z*Complex.exp (r*s)) (z*Complex.exp (r*t)*r) t ∧
    HasDerivAt (fun s : ℂ => z*Complex.exp (r*s)*r)
      (-(N^2)*(z*Complex.exp (r*t))) t := by
  have h : HasDerivAt (fun s : ℂ => z*Complex.exp (r*s)) (z*Complex.exp (r*t)*r) t := by
    simpa [mul_assoc] using (((hasDerivAt_id' t).const_mul r).cexp.const_mul z)
  refine ⟨h, ?_⟩
  rw [← root]
  convert h.mul_const r using 1
  ring

theorem buoyancyRoot (N : ℂ) : (Complex.I*N)^2 = -(N^2) := by
  rw [mul_pow, Complex.I_sq, neg_one_mul]

/-! ## Long-time behavior of the three free damping modes -/

/-- A quadratic lower bound, sufficient even for the repeated root. -/
theorem exponentialLowerBound (u : ℝ) (hu : 0 ≤ u) :
    u^2/4 ≤ Real.exp u := by
  have h : u/2 ≤ Real.exp (u/2) := by linarith [Real.add_one_le_exp (u/2)]
  have he : Real.exp (u/2)*Real.exp (u/2) = Real.exp u := by
    rw [← Real.exp_add, show u/2+u/2=u by ring]
  nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ u/2) h]

/-- Every envelope growing at most linearly is suppressed by positive
exponential damping. The proof gives an explicit sufficient waiting time. -/
theorem linearEnvelopeDecay (γ C : ℝ) (hγ : 0 < γ) (f : ℝ → ℝ)
    (bound : ∀ t ≥ 1, |f t| ≤ C*t) :
    Tendsto (fun t => Real.exp (-γ*t)*f t) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_gt_atTop (4*C/(ε*γ^2))] with t ht ht'
  have ht0 : 0 < t := by linarith
  have h₁ := (div_lt_iff₀ (by positivity : 0 < ε*γ^2)).mp ht'
  have h₂ := mul_lt_mul_of_pos_right h₁ ht0
  have h₃ := mul_le_mul_of_nonneg_left
    (exponentialLowerBound (γ*t) (mul_pos hγ ht0).le) hε.le
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _),
    neg_mul, Real.exp_neg, inv_mul_eq_div]
  apply (div_lt_iff₀ (Real.exp_pos _)).mpr
  exact lt_of_le_of_lt (bound t ht) (by linarith only [h₂,h₃])

theorem underdampedDecay (γ A w φ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t => Real.exp (-γ*t)*displacement A w φ t) atTop (𝓝 0) := by
  apply linearEnvelopeDecay γ |A| hγ
  intro t ht
  exact (displacementBound A φ w t).trans (le_mul_of_one_le_right (abs_nonneg _) ht)

theorem criticalDecay (γ a b : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t => Real.exp (-γ*t)*(a+b*t)) atTop (𝓝 0) := by
  apply linearEnvelopeDecay γ (|a|+|b|) hγ
  intro t ht
  refine (abs_add_le a (b*t)).trans ?_
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ t), add_mul]
  exact add_le_add (le_mul_of_one_le_right (abs_nonneg a) ht) le_rfl

theorem decayingMode (r a : ℝ) (hr : r < 0) :
    Tendsto (fun t => Real.exp (r*t)*a) atTop (𝓝 0) := by
  simpa only [neg_neg] using
    linearEnvelopeDecay (-r) |a| (neg_pos.mpr hr) (fun _ => a)
      (fun _ ht => le_mul_of_one_le_right (abs_nonneg a) ht)

theorem overdampedDecay (γ d a b : ℝ) (hd : 0 < d) (hγ : d < γ) :
    Tendsto (fun t => Real.exp ((-γ+d)*t)*a + Real.exp ((-γ-d)*t)*b)
      atTop (𝓝 0) := by
  simpa only [zero_add] using
    (decayingMode (-γ+d) a (by linarith)).add (decayingMode (-γ-d) b (by linarith))

/-! ## Dynamics and Relativity, Chapter 3. Dimensional analysis

Logarithms turn positive multiplicative unit changes into translations.
The three coordinates below are the mass, length and time exponents.
Dimension vectors can have fractional entries. -/

structure Dimension where
  mass : ℝ
  length : ℝ
  time : ℝ

def dimProduct (d e : Dimension) : Dimension :=
  ⟨d.mass+e.mass, d.length+e.length, d.time+e.time⟩

def dimPower (d : Dimension) (p : ℝ) : Dimension :=
  ⟨p*d.mass, p*d.length, p*d.time⟩

def dimMonomial (x y z : Dimension) (a b c : ℝ) : Dimension :=
  dimProduct (dimProduct (dimPower x a) (dimPower y b)) (dimPower z c)

def massDim : Dimension := ⟨1,0,0⟩
def lengthDim : Dimension := ⟨0,1,0⟩
def timeDim : Dimension := ⟨0,0,1⟩
def speedDim := dimProduct lengthDim (dimPower timeDim (-1))
def accelDim := dimProduct speedDim (dimPower timeDim (-1))
def forceDim := dimProduct massDim accelDim
def energyDim := dimProduct massDim (dimPower speedDim 2)
def gravityDim := dimMonomial forceDim lengthDim massDim 1 2 (-2)
def actionDim := dimProduct energyDim timeDim

theorem mechanicsDimensions :
    dimPower lengthDim 2 = ⟨0,2,0⟩ ∧ speedDim = ⟨0,1,-1⟩ ∧
    accelDim = ⟨0,1,-2⟩ ∧ forceDim = ⟨1,1,-2⟩ ∧
    energyDim = ⟨1,2,-2⟩ ∧ gravityDim = ⟨-1,3,-2⟩ ∧ actionDim = ⟨1,2,-1⟩ := by
  norm_num [dimPower, dimProduct, dimMonomial, gravityDim, actionDim,
    energyDim, forceDim, accelDim, speedDim, lengthDim, massDim, timeDim]

/-- Equality of the dimensions of the linear and quadratic terms already
forces a dimensionless Taylor argument. -/
theorem dimensionlessArgument (d : Dimension) (h : dimPower d 2 = d) :
    d = ⟨0,0,0⟩ := by
  cases d
  simp only [dimPower, Dimension.mk.injEq] at h ⊢
  obtain ⟨hm,hl,ht⟩ := h
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Buckingham's count for any finite list of variables. Columns of D are
their dimension vectors. Independent dimensionless monomials form a basis
of the kernel. The relevant k is the actual rank, including deficient cases. -/
theorem buckinghamCount {n k : ℕ} (D : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ)) :
    Module.finrank ℝ (LinearMap.ker D) = n - Module.finrank ℝ (LinearMap.range D) := by
  have h := D.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at h
  omega

/-- Every solution of a dimension equation is a fixed particular solution
plus a dimensionless combination. -/
theorem dimensionSolutions {n k : ℕ} (D : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (p q : Fin n → ℝ) : D q = D p ↔ q-p ∈ LinearMap.ker D := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]

/-- Bridgman scaling for a positive output in log coordinates. S maps
unit changes to changes of input logs, B chooses a normalizing change.
No continuity or power-series assumption on the unknown function is needed. -/
theorem bridgmanScaling {n k : ℕ}
    (S : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (B : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (weight : (Fin k → ℝ) →ₗ[ℝ] ℝ) (f : (Fin n → ℝ) → ℝ)
    (cov : ∀ x u, f (x + S u) = f x + weight u) (x : Fin n → ℝ) :
    Real.exp (f x) = Real.exp (f (x - S (B x))) * Real.exp (weight (B x)) := by
  rw [← Real.exp_add, ← cov, sub_add_cancel]

theorem normalizedInputsInvariant {n k : ℕ}
    (S : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (B : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (left : ∀ u, B (S u) = u) (x : Fin n → ℝ) (u : Fin k → ℝ) :
    x + S u - S (B (x + S u)) = x - S (B x) := by
  rw [map_add, left, map_add, add_sub_add_right_eq_sub]

theorem independentScaling {n : ℕ}
    (S : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (weight : (Fin n → ℝ) →ₗ[ℝ] ℝ) (f : (Fin n → ℝ) → ℝ)
    (cov : ∀ x u, f (x + S u) = f x + weight u) (x : Fin n → ℝ) :
    f x = f 0 + weight (S.symm x) := by
  simpa using cov 0 (S.symm x)

/-- Equation 3.1. The initial angle remains an unrestricted dimensionless input. -/
theorem pendulumDimensionLaw (a b c : ℝ) :
    dimMonomial accelDim massDim lengthDim a b c = timeDim ↔
      a = -1/2 ∧ b = 0 ∧ c = 1/2 := by
  simp only [dimMonomial, dimPower, dimProduct, accelDim, speedDim,
    massDim, lengthDim, timeDim, Dimension.mk.injEq]
  constructor <;> rintro ⟨h,i,j⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem equalAngleRatio (C g l r : ℝ) (hc : 0 < C) (hg : 0 < g)
    (hl : 0 < l) (hr : 0 < r) :
    (C*Real.sqrt (l/g))/(C*Real.sqrt (r/g)) = Real.sqrt (l/r) := by
  rw [mul_div_mul_left _ _ hc.ne', ← Real.sqrt_div (div_pos hl hg).le]
  congr 1
  field_simp

theorem dragTimeDimension :
    dimMonomial (dimProduct forceDim (dimPower speedDim (-1)))
      timeDim massDim 1 1 (-1) = ⟨0,0,0⟩ := by
  norm_num [dimMonomial, dimProduct, dimPower, forceDim, accelDim,
    speedDim, lengthDim, massDim, timeDim]

/-- Page 6. With density, radius and time as the only inputs, all
dimension equations have unique solutions, including the zero target. -/
theorem similarityExponents (a b c M L T : ℝ) :
    dimMonomial ⟨1,-3,0⟩ lengthDim timeDim a b c = ⟨M,L,T⟩ ↔
      a = M ∧ b = L+3*M ∧ c = T := by
  simp only [dimMonomial, dimProduct, dimPower, lengthDim, timeDim, Dimension.mk.injEq]
  constructor <;> rintro ⟨h,i,j⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- Page 7. Normalize speed, area, power and rower count by their
single-rower values. Geometric similarity gives A³=N². -/
theorem rowingSpeedLaw (v A N : ℝ) (hn : 0 < N)
    (area : A^3=N^2) (power : v^3*A=N) : v^9=N := by
  apply mul_right_cancel₀ (show N^2 ≠ 0 by positivity)
  calc
    v^9*N^2 = (v^3*A)^3 := by rw [mul_pow, area]; ring
    _ = N*N^2 := by rw [power]; ring

/-- Unique powers of G, c and reduced Planck's constant for any target. -/
theorem naturalUnitExponents (a b c M L T : ℝ) :
    dimMonomial gravityDim speedDim actionDim a b c = ⟨M,L,T⟩ ↔
    a = (L+T-M)/2 ∧ b = (M-3*L-5*T)/2 ∧ c = (L+T+M)/2 := by
  simp only [dimMonomial, dimProduct, dimPower, gravityDim, speedDim,
    actionDim, forceDim, accelDim, energyDim, lengthDim, timeDim, massDim, Dimension.mk.injEq]
  constructor <;> rintro ⟨h,i,j⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem planckDimensions :
    dimMonomial gravityDim speedDim actionDim (1/2) (-3/2) (1/2) = lengthDim ∧
    dimMonomial gravityDim speedDim actionDim (1/2) (-5/2) (1/2) = timeDim ∧
    dimMonomial gravityDim speedDim actionDim (-1/2) (1/2) (1/2) = massDim ∧
    dimMonomial gravityDim speedDim actionDim (-1/2) (5/2) (1/2) = ⟨1,2,-2⟩ := by
  norm_num [lengthDim, timeDim, massDim, naturalUnitExponents]

/-! ## Free damped motion with arbitrary prescribed position and velocity
Section 15.5. We prescribe the state at time zero. The initial-value formulas
use γ = b/(2m) and the sign of k/m − γ². They are defined on the whole real
line, with positive mass required only to convert physical coefficients.
-/

def FreeInitialState (m b k X V : ℝ) (x v : ℝ → ℝ) : Prop :=
  Driven m b k (fun _ => 0) x v ∧ x 0 = X ∧ v 0 = V

/-- Linear combination of free modes, with no restriction on either weight. -/
theorem freeModeCombination {m b k : ℝ} {x v y u : ℝ → ℝ}
    (h : Driven m b k (fun _ => 0) x v)
    (g : Driven m b k (fun _ => 0) y u) (A B : ℝ) :
    Driven m b k (fun _ => 0) (fun t => A*x t+B*y t) (fun t => A*v t+B*u t) := by
  intro t
  obtain ⟨hx,a,hv,ha⟩ := h t
  obtain ⟨hy,c,hu,hc⟩ := g t
  refine ⟨(hx.const_mul A).add (hy.const_mul B), A*a+B*c,
    (hv.const_mul A).add (hu.const_mul B), ?_⟩
  calc
    _ = A*(m*a+b*v t+k*x t)+B*(m*c+b*u t+k*y t) := by ring
    _ = _ := by rw [ha, hc]; ring

/-- The two quadratures of the undamped oscillator. -/
theorem sineCosineMode (w A B : ℝ) :
    Oscillator w (fun t => A*Real.cos (w*t)+B*Real.sin (w*t))
      (fun t => A*(-Real.sin (w*t)*w)+B*(Real.cos (w*t)*w)) := by
  intro t
  have ht : HasDerivAt (fun s : ℝ => w*s) w t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul w
  refine ⟨(ht.cos.const_mul A).add (ht.sin.const_mul B), ?_⟩
  have hv := (ht.sin.neg.mul_const w).const_mul A
  convert hv.add ((ht.cos.mul_const w).const_mul B) using 1; ring

def underPosition (γ w X V t : ℝ) : ℝ :=
  Real.exp (-γ*t)*(X*Real.cos (w*t)+((V+γ*X)/w)*Real.sin (w*t))

def underVelocity (γ w X V t : ℝ) : ℝ :=
  Real.exp (-γ*t)*(-γ)*(X*Real.cos (w*t)+((V+γ*X)/w)*Real.sin (w*t))+
    Real.exp (-γ*t)*(X*(-Real.sin (w*t)*w)+((V+γ*X)/w)*(Real.cos (w*t)*w))

/-- The sine coefficient corrects for the initial slope of the envelope. -/
theorem underdampedInitial (m γ w X V : ℝ) (hw : 0 < w) :
    FreeInitialState m (2*m*γ) (m*(γ^2+w^2)) X V
      (underPosition γ w X V) (underVelocity γ w X V) := by
  refine ⟨dampedEnvelope m γ w _ _ (sineCosineMode w X ((V+γ*X)/w)), ?_, ?_⟩
  · simp [underPosition]
  · simp only [underVelocity, mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero,
      neg_zero, zero_mul, one_mul, add_zero, zero_add, mul_one, div_mul_cancel₀ _ hw.ne']
    ring

def criticalPosition (γ X V t : ℝ) : ℝ :=
  X*Real.exp (-γ*t)+(V+γ*X)*(t*Real.exp (-γ*t))

def criticalVelocity (γ X V t : ℝ) : ℝ :=
  X*(Real.exp (-γ*t)*(-γ))+(V+γ*X)*(1*Real.exp (-γ*t)+t*(Real.exp (-γ*t)*(-γ)))

/-- At the double root the second independent mode is t exp(-γt). -/
theorem criticalInitial (m γ X V : ℝ) :
    FreeInitialState m (2*m*γ) (m*γ^2) X V
      (criticalPosition γ X V) (criticalVelocity γ X V) := by
  have h := exponentialMode m (2*m*γ) (m*γ^2) (-γ) (by ring)
  refine ⟨freeModeCombination h (criticalMode m γ) X (V+γ*X), ?_, ?_⟩
  · simp [criticalPosition]
  · simp [criticalVelocity]; ring

/-- Coefficients of the slow and fast real modes, respectively. -/
def slowWeight (γ d X V : ℝ) := (V+(γ+d)*X)/(2*d)

def fastWeight (γ d X V : ℝ) := X - slowWeight γ d X V

def overPosition (γ d X V t : ℝ) : ℝ :=
  slowWeight γ d X V * Real.exp ((-γ+d)*t) +
  fastWeight γ d X V * Real.exp ((-γ-d)*t)

def overVelocity (γ d X V t : ℝ) : ℝ :=
  slowWeight γ d X V * (Real.exp ((-γ+d)*t)*(-γ+d)) +
  fastWeight γ d X V * (Real.exp ((-γ-d)*t)*(-γ-d))

/-- The real roots are separated by 2d. The velocity constraint determines
the slow coefficient after eliminating the fast one by the position constraint. -/
theorem overdampedInitial (m γ d X V : ℝ) (hd : 0 < d) :
    FreeInitialState m (2*m*γ) (m*(γ^2-d^2)) X V
      (overPosition γ d X V) (overVelocity γ d X V) := by
  have h := exponentialMode m (2*m*γ) (m*(γ^2-d^2)) (-γ-d) (by ring)
  refine ⟨freeModeCombination (overdampedMode m γ d) h
    (slowWeight γ d X V) (fastWeight γ d X V), ?_, ?_⟩
  · simp [overPosition, fastWeight]
  · simp only [overVelocity, fastWeight, slowWeight, mul_zero, Real.exp_zero, one_mul]
    field_simp; ring

/-- After release from positive displacement and zero velocity, the
underdamped car model passes beyond equilibrium and then returns past it. -/
theorem suspensionUnderdampedSigns (γ w X : ℝ) (hw : 0 < w) (hX : 0 < X) :
    0 < underPosition γ w X 0 0 ∧
    underPosition γ w X 0 (Real.pi/w) < 0 ∧
    0 < underPosition γ w X 0 (2*Real.pi/w) := by
  have hp : w*(Real.pi/w) = Real.pi := by field_simp
  have h2p : w*(2*Real.pi/w) = 2*Real.pi := by field_simp
  have hneg : Real.exp (-γ*(Real.pi/w)) * (X * (-1)) < 0 :=
    mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · simpa [underPosition] using hX
  · simpa [underPosition, hp, Real.cos_pi, Real.sin_pi] using hneg
  · simpa [underPosition, h2p, Real.cos_two_pi, Real.sin_two_pi] using
      (mul_pos (Real.exp_pos (-γ*(2*Real.pi/w))) hX)

/-- Critical release from rest stays on the initial side of equilibrium
and has strictly negative velocity at each positive time. -/
theorem suspensionCriticalSigns (γ X t : ℝ) (hγ : 0 < γ) (hX : 0 < X)
    (ht : 0 < t) :
    0 < criticalPosition γ X 0 t ∧ criticalVelocity γ X 0 t < 0 := by
  have hpos : criticalPosition γ X 0 t =
      X * (1 + γ*t) * Real.exp (-γ*t) := by unfold criticalPosition; ring
  have hvel : criticalVelocity γ X 0 t =
      -(X*γ^2*t*Real.exp (-γ*t)) := by unfold criticalVelocity; ring
  rw [hpos, hvel]
  exact ⟨by positivity, neg_neg_of_pos (by positivity)⟩

/-- Overdamped release from rest also stays on the initial side of
equilibrium and has strictly negative velocity at each positive time. -/
theorem suspensionOverdampedSigns (γ d X t : ℝ) (hd : 0 < d)
    (hγ : d < γ) (hX : 0 < X) (ht : 0 < t) :
    0 < overPosition γ d X 0 t ∧ overVelocity γ d X 0 t < 0 := by
  let a := Real.exp ((-γ+d)*t)
  let b := Real.exp ((-γ-d)*t)
  have hb : 0 < b := Real.exp_pos _
  have hab : b < a := Real.exp_lt_exp.mpr (by nlinarith [mul_pos hd ht])
  have hpos : overPosition γ d X 0 t =
      (X/(2*d))*((γ+d)*(a-b) + 2*d*b) := by
    unfold overPosition slowWeight fastWeight
    change ((0+(γ+d)*X)/(2*d))*a + (X-(0+(γ+d)*X)/(2*d))*b = _
    field_simp
    ring
  have hvel : overVelocity γ d X 0 t =
      -((X/(2*d)) * (γ^2-d^2) * (a-b)) := by
    unfold overVelocity slowWeight fastWeight
    change ((0+(γ+d)*X)/(2*d))*(a*(-γ+d)) +
      (X-(0+(γ+d)*X)/(2*d))*(b*(-γ-d)) = _
    field_simp
    ring
  have hgap := sub_pos.mpr hab
  have hrate : 0 < γ+d := by linarith
  have hk : 0 < γ^2-d^2 := by
    nlinarith [mul_pos (sub_pos.mpr hγ) hrate]
  rw [hpos, hvel]
  exact ⟨by positivity, neg_neg_of_pos (by positivity)⟩

/-- Both quadratures are bounded, so the underdamped position tends to zero
for arbitrary initial data when damping is positive. -/
theorem underPositionDecay (γ w X V : ℝ) (hγ : 0 < γ) :
    Tendsto (underPosition γ w X V) atTop (𝓝 0) := by
  unfold underPosition
  apply linearEnvelopeDecay γ (|X|+|(V+γ*X)/w|) hγ
  intro t ht
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((Real.abs_cos_le_one _).trans ht) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ((Real.abs_sin_le_one _).trans ht) (abs_nonneg _))

theorem criticalPositionDecay (γ X V : ℝ) (hγ : 0 < γ) :
    Tendsto (criticalPosition γ X V) atTop (𝓝 0) := by
  have he : criticalPosition γ X V = (fun t => Real.exp (-γ*t)*(X+(V+γ*X)*t)) := by
    funext t
    unfold criticalPosition
    ring
  rw [he]
  exact criticalDecay γ X (V+γ*X) hγ

theorem overPositionDecay (γ d X V : ℝ) (hd : 0 < d) (hγ : d < γ) :
    Tendsto (overPosition γ d X V) atTop (𝓝 0) := by
  have he : overPosition γ d X V = (fun t =>
      Real.exp ((-γ+d)*t)*slowWeight γ d X V +
      Real.exp ((-γ-d)*t)*fastWeight γ d X V) := by
    funext t
    unfold overPosition
    ring
  rw [he]
  exact overdampedDecay γ d _ _ hd hγ

/-- All three regimes in physical parameters. Positive mass, damping and
stiffness suffice for a solution with the prescribed data converging to rest
in position. The overdamped case uses k > 0 to show both roots are negative. -/
theorem dampedInitialExistence (m b k X V : ℝ)
    (hm : 0 < m) (hb : 0 < b) (hk : 0 < k) :
    ∃ x v : ℝ → ℝ, FreeInitialState m b k X V x v ∧ Tendsto x atTop (𝓝 0) := by
  let γ := b/(2*m)
  have hγ : 0 < γ := div_pos hb (mul_pos (by norm_num) hm)
  have hcoef : 2*m*γ = b := by
    unfold γ
    field_simp
  have hratio : 0 < k/m := div_pos hk hm
  have hprod : m*(k/m) = k := by field_simp
  rcases lt_trichotomy (k/m) (γ^2) with h | h | h
  · let d := Real.sqrt (γ^2-k/m)
    have hd : 0 < d := Real.sqrt_pos.mpr (sub_pos.mpr h)
    have hs : d^2 = γ^2-k/m := Real.sq_sqrt (sub_pos.mpr h).le
    have hlt : d < γ := by nlinarith
    have hk' : m*(γ^2-d^2) = k := by
      rw [hs, sub_sub_cancel, hprod]
    have sol := overdampedInitial m γ d X V hd
    rw [hcoef, hk'] at sol
    exact ⟨_, _, sol, overPositionDecay γ d X V hd hlt⟩
  · have hk' : m*γ^2 = k := by rw [← h, hprod]
    have sol := criticalInitial m γ X V
    rw [hcoef, hk'] at sol
    exact ⟨_, _, sol, criticalPositionDecay γ X V hγ⟩
  · let w := Real.sqrt (k/m-γ^2)
    have hw : 0 < w := Real.sqrt_pos.mpr (sub_pos.mpr h)
    have hs : w^2 = k/m-γ^2 := Real.sq_sqrt (sub_pos.mpr h).le
    have hk' : m*(γ^2+w^2) = k := by
      rw [hs, show γ^2+(k/m-γ^2) = k/m by ring, hprod]
    have sol := underdampedInitial m γ w X V hw
    rw [hcoef, hk'] at sol
    exact ⟨_, _, sol, underPositionDecay γ w X V hγ⟩

/-! ## Uniqueness for the damped and externally driven equation -/

/-- Energy is nonincreasing forward in time for a free oscillator. -/
theorem freeEnergyAntitone (m b k : ℝ) (hb : 0 ≤ b) (x v : ℝ → ℝ)
    (h : Driven m b k (fun _ => 0) x v) :
    Antitone (mechanicalEnergy m k x v) := by
  apply antitone_of_deriv_nonpos
  · intro t
    exact (powerForDriven _ _ _ _ _ _ h t).differentiableAt
  · exact dampedNonpositivePower m b k hb x v h

/-- An integrating factor gives the reverse estimate needed before the initial time. -/
theorem weightedEnergyMonotone (m b k : ℝ) (hm : 0 < m) (hb : 0 ≤ b)
    (hk : 0 < k) (x v : ℝ → ℝ) (h : Driven m b k (fun _ => 0) x v) :
    Monotone (fun t => Real.exp (2*b/m*t)*mechanicalEnergy m k x v t) := by
  have hd := fun t => (exponentialGrowth (2*b/m) t).mul (powerForDriven _ _ _ _ _ _ h t)
  apply monotone_of_deriv_nonneg
  · intro t
    exact (hd t).differentiableAt
  · intro t
    change 0 ≤ deriv ((fun s : ℝ => Real.exp (2*b/m*s)) * mechanicalEnergy m k x v) t
    rw [(hd t).deriv]
    simp only [mechanicalEnergy, zero_mul, zero_sub]
    have eq : Real.exp (2*b/m*t)*(2*b/m)*(m*(v t)^2/2+k*(x t)^2/2) +
        Real.exp (2*b/m*t)*(-(b*(v t)^2)) = Real.exp (2*b/m*t)*b*k*(x t)^2/m := by
      field_simp
      ring
    rw [eq]
    positivity

theorem freeZeroState (m b k : ℝ) (hm : 0 < m) (hb : 0 ≤ b) (hk : 0 < k)
    (x v : ℝ → ℝ) (h : FreeInitialState m b k 0 0 x v) (t : ℝ) :
    x t = 0 ∧ v t = 0 := by
  obtain ⟨sol,hx,hv⟩ := h
  have h₀ : mechanicalEnergy m k x v 0 = 0 := by simp [mechanicalEnergy, hx, hv]
  have he : mechanicalEnergy m k x v t ≤ 0 := by
    rcases le_total 0 t with ht|ht
    · exact (freeEnergyAntitone m b k hb x v sol ht).trans h₀.le
    · have hle := weightedEnergyMonotone m b k hm hb hk x v sol ht
      simp only [h₀, mul_zero] at hle
      exact nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
  unfold mechanicalEnergy at he
  constructor
  · by_contra hn
    linarith [mul_pos hk (sq_pos_of_ne_zero hn), mul_nonneg hm.le (sq_nonneg (v t))]
  · by_contra hn
    linarith [mul_pos hm (sq_pos_of_ne_zero hn), mul_nonneg hk.le (sq_nonneg (x t))]

/-- An arbitrary common drive cancels in the difference. Initial position
and velocity determine the entire trajectory in both time directions. -/
theorem drivenUnique (m b k : ℝ) (hm : 0 < m) (hb : 0 ≤ b) (hk : 0 < k)
    (F x v y u : ℝ → ℝ) (h : Driven m b k F x v) (g : Driven m b k F y u)
    (hx : x 0 = y 0) (hv : v 0 = u 0) : x = y ∧ v = u := by
  have sol := drivenSuperposition m b k (-1) F F x v y u h g
  have diff : FreeInitialState m b k 0 0 (fun t => x t-y t) (fun t => v t-u t) := by
    refine ⟨?_, sub_eq_zero.mpr hx, sub_eq_zero.mpr hv⟩
    simpa [sub_eq_add_neg] using sol
  have eq := freeZeroState m b k hm hb hk _ _ diff
  exact ⟨funext (fun t => sub_eq_zero.mp (eq t).1), funext (fun t => sub_eq_zero.mp (eq t).2)⟩

/-- Every solution, irrespective of how it was obtained, converges in position. -/
theorem allFreePositionsDecay (m b k : ℝ) (hm : 0 < m) (hb : 0 < b) (hk : 0 < k)
    (x v : ℝ → ℝ) (h : Driven m b k (fun _ => 0) x v) : Tendsto x atTop (𝓝 0) := by
  obtain ⟨y,u,⟨g,hx,hv⟩,lim⟩ := dampedInitialExistence m b k (x 0) (v 0) hm hb hk
  rw [(drivenUnique m b k hm hb.le hk _ x v y u h g hx.symm hv.symm).1]
  exact lim

/-! ## University Physics Volume 1, chapter 7. Work and kinetic energy

All coordinates, forces, energies and powers are in SI units. Numerical
examples retain exact values for the stated inputs before rounding.
-/

/-- Section 7.1, PDF pp. 2–5. Work by a constant planar force in joules. -/
def planarWork (fx fy dx dy : ℝ) : ℝ := fx*dx + fy*dy

/-- Section 7.1. A constant force gives the same work through any waypoint. -/
theorem planarWaypoint (fx fy x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) :
    planarWork fx fy (x₁-x₀) (y₁-y₀) + planarWork fx fy (x₂-x₁) (y₂-y₁) =
      planarWork fx fy (x₂-x₀) (y₂-y₀) := by
  unfold planarWork
  ring

/-- Section 7.1. Work along a parametrized planar path. The functions
fx and fy are the force components evaluated along that path. -/
def pathWork (fx fy vx vy : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, planarWork (fx t) (fy t) (vx t) (vy t)

/-- Example 7.1, PDF p. 5. Lawn mower on level ground, 35 degrees below
horizontal. The downward component contributes zero work. -/
theorem mowerWork :
    planarWork (75*Real.cos (35*Real.pi/180)) (-75*Real.sin (35*Real.pi/180)) 25 0 =
      1875*Real.cos (7*Real.pi/36) := by
  rw [show 35*Real.pi/180 = 7*Real.pi/36 by ring]
  unfold planarWork
  ring

/-- Example 7.2, PDF p. 6. Work by friction outbound and work against
friction for the entire trip with a diagonal return. -/
theorem couchWork :
    -(0.6 : ℝ)*1000*(3+1) = -2400 ∧
    0.6*1000*(3+1+Real.sqrt (3^2+1^2)) = 2400+600*Real.sqrt 10 := by
  rw [show (3 : ℝ)^2+1^2 = 10 by norm_num]
  constructor <;> ring

/-- Example 7.3, PDF p. 7. Gravity does 20 J on the way down and zero
net work after returning the book to the shelf. -/
theorem bookGravityWork :
    planarWork 0 (-20) 0 (-1) + planarWork 0 (-20) 3 0 = 20 ∧
    planarWork 0 (-20) 0 (-1) + planarWork 0 (-20) 3 0 +
      planarWork 0 (-20) (-3) 1 = 0 := by norm_num [planarWork]

/-- Example 7.4, PDF pp. 8–9. Path slopes for the parabola and the
cubic in the follow-up exercise, both parametrized by x. -/
theorem curvedPathSlopes (t : ℝ) :
    HasDerivAt (fun x : ℝ => 0.5*x^2) t t ∧
    HasDerivAt (fun x : ℝ => 0.25*x^3) (0.75*t^2) t := by
  constructor
  · convert ((hasDerivAt_id' t).pow 2).const_mul (0.5 : ℝ) using 1; norm_num; ring
  · convert ((hasDerivAt_id' t).pow 3).const_mul (0.25 : ℝ) using 1; norm_num; ring

/-- Example 7.4, PDF p. 8. Work by F = (5y,10x) along y = x²/2. -/
theorem parabolicWork :
    pathWork (fun t => 5*(0.5*t^2)) (fun t => 10*t)
      (fun _ => 1) (fun t => t) 0 2 = 100/3 := by
  have eq : (fun t : ℝ => planarWork (5*(0.5*t^2)) (10*t) 1 t) =
      (fun t : ℝ => 12.5*t^2) := by funext t; unfold planarWork; ring
  unfold pathWork
  rw [eq, intervalIntegral.integral_const_mul, integratePower]
  norm_num

/-- Section 7.1, PDF p. 9. The cubic connecting the same endpoints
gives 35 J, so the work differs by 5/3 J. -/
theorem cubicWork :
    pathWork (fun t => 5*(0.25*t^3)) (fun t => 10*t)
      (fun _ => 1) (fun t => 0.75*t^2) 0 2 = 35 := by
  have eq : (fun t : ℝ => planarWork (5*(0.25*t^3)) (10*t) 1 (0.75*t^2)) =
      (fun t : ℝ => 8.75*t^3) := by funext t; unfold planarWork; ring
  unfold pathWork
  rw [eq, intervalIntegral.integral_const_mul, integratePower]
  norm_num

/-- Example 7.5, PDF p. 11. Infer stiffness in N/m from external work
and integrate the opposing spring force over the second extension. -/
theorem additionalSpringWork (k : ℝ)
    (first : -(∫ x in (0 : ℝ)..0.06, (-k)*x) = 0.54) :
    k = 300 ∧ -(∫ x in (0.06 : ℝ)..0.12, (-k)*x) = 1.62 := by
  rw [springWork] at first
  rw [springWork]
  constructor <;> linarith

/-- Section 7.2, PDF p. 12. Translational kinetic energy in one dimension. -/
def translationalEnergy (m v : ℝ) : ℝ := m*v^2/2

theorem translationalNonnegative (m v : ℝ) (hm : 0 ≤ m) :
    0 ≤ translationalEnergy m v := by
  unfold translationalEnergy
  positivity

theorem momentumEnergy (m v p : ℝ) (hm : 0 < m) (hp : p = m*v) :
    translationalEnergy m v = p^2/(2*m) := by
  rw [hp, translationalEnergy]
  field_simp

/-- Section 7.2. Energy change under a Galilean velocity shift u. -/
theorem energyFrameShift (m v u : ℝ) :
    translationalEnergy m (v+u) = translationalEnergy m v + m*v*u +
      translationalEnergy m u := by unfold translationalEnergy; ring

/-- Example 7.6, PDF pp. 12–13. Athlete energy, inferred asteroid mass
in kg, and neutron energy using the chapter's approximate neutron mass. -/
theorem athleteAsteroidNeutron (m : ℝ) (impact : translationalEnergy m 22000 = 4.2*10^23) :
    translationalEnergy 80 10 = 4000 ∧ m = 210*10^15/121 ∧
    translationalEnergy (1.68/10^27) 2200 = 4.0656/10^21 := by
  unfold translationalEnergy at *
  refine ⟨by norm_num, ?_, by norm_num⟩
  linarith

/-- Example 7.7, PDF pp. 13–14. Subway passenger in the train frame,
the two walking directions in the track frame, and the passenger frame. -/
theorem subwayEnergies :
    translationalEnergy 75 1.5 = 84.375 ∧
    translationalEnergy 75 (15-1.5) = 6834.375 ∧
    translationalEnergy 75 (15+1.5) = 10209.375 ∧
    translationalEnergy 75 0 = 0 := by norm_num [translationalEnergy]

/-- Example 7.8, PDF pp. 14–15. The chapter's representative-speed
approximation for the air uses 500 m/s for every molecule. -/
theorem basketballEnergies :
    translationalEnergy 0.624 (15/2) = 17.55 ∧
    (3*10^23)*translationalEnergy (29*1.66/10^27) 500 = 1805.25 ∧
    translationalEnergy 0.624 (Real.sqrt (2*1805.25/0.624)) = 1805.25 := by
  unfold translationalEnergy
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2*1805.25/0.624)]
  norm_num

/-- Section 7.3, PDF pp. 15–16. Local work-energy theorem from Newton's
law with a possibly time-dependent acceleration. -/
theorem kineticPower (m : ℝ) (v a F : ℝ → ℝ) (t : ℝ)
    (hv : HasDerivAt v (a t) t) (law : F t = m*a t) :
    HasDerivAt (fun s => translationalEnergy m (v s)) (F t*v t) t := by
  rw [law]
  unfold translationalEnergy
  convert ((hv.pow 2).const_mul m).div_const 2 using 1; norm_num; ring

/-- Section 7.3. Integrating power gives the change in kinetic energy
even when the force varies. The hypothesis covers the entire closed
interval and the integral is oriented. -/
theorem variableForceWorkEnergy (m : ℝ) (v a F : ℝ → ℝ) (s t : ℝ)
    (hv : ∀ u, HasDerivAt v (a u) u) (law : ∀ u, F u = m*a u)
    (hc : Continuous F) :
    (∫ u in s..t, F u*v u) =
      translationalEnergy m (v t) - translationalEnergy m (v s) := by
  have cv : Continuous v := continuous_iff_continuousAt.2 (fun u => (hv u).continuousAt)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => translationalEnergy m (v u))
    (fun u _ => kineticPower m v a F u (hv u) (law u))
    ((hc.mul cv).intervalIntegrable s t)

/-- Example 7.9, PDF pp. 17–18. At the top of a frictionless loop
the minimum contact condition v² ≥ gR is equivalent to release from
height at least 5R/2. Energy is divided by the positive vehicle mass. -/
theorem loopContact (g R h v : ℝ) (hg : 0 < g)
    (balance : g*(h-2*R) = v^2/2) :
    g*R ≤ v^2 ↔ 5*R/2 ≤ h := by
  have scale : g*(5*R/2) ≤ g*h ↔ 5*R/2 ≤ h := mul_le_mul_iff_right₀ hg
  rw [← scale]
  constructor <;> intro hyp <;> linarith

/-- Example 7.10, PDF pp. 18–19. Magnitude of the average resisting
force in N using the rounded 0.152 m thickness in the solution. -/
theorem stoppingForce (F : ℝ) (work : -F*0.152 = -translationalEnergy 0.0026 335) :
    F = 291785/304 := by
  unfold translationalEnergy at work
  linarith

/-- Section 7.4, PDF pp. 19–21. For a constant force the derivative
of accumulated work is the scalar product of force and velocity. -/
theorem planarPower (fx fy x₀ y₀ vx vy t : ℝ) (x y : ℝ → ℝ)
    (hx : HasDerivAt x vx t) (hy : HasDerivAt y vy t) :
    HasDerivAt (fun s => planarWork fx fy (x s-x₀) (y s-y₀))
      (planarWork fx fy vx vy) t :=
  ((hx.sub_const x₀).const_mul fx).add ((hy.sub_const y₀).const_mul fy)

/-- Example 7.11, PDF pp. 20–21. Average power in watts using the
text's sum of work magnitudes on ascent and descent, moving 90% of
the mass through 0.60 m each way. Net signed work per cycle is zero. -/
theorem pullUpPower :
    (10 : ℝ)*2*(0.9*80)*9.8*0.6/10 = 846.72 ∧
    (0.9 : ℝ)*80*9.8*0.6 + 0.9*80*9.8*(-0.6) = 0 := by norm_num

/-- Example 7.12, PDF pp. 21–22. For a 15% grade, a rise of 3 m
per 20 horizontal metres gives slope length √409 m. The car travels
at 90 km/h with 25% of engine output lost. P is in watts. -/
theorem uphillPower (P : ℝ)
    (balance : 0.75*P = 1200*9.8*(90/3.6)*(3/Real.sqrt 409)) :
    P = 1176000/Real.sqrt 409 := by
  calc
    _ = (1200*9.8*(90/3.6)*(3/Real.sqrt 409))/0.75 := by rw [← balance]; ring
    _ = _ := by ring

/-! ## University Physics Volume 1, Chapter 7, PDF pp. 25–32

Use SI units, g = 9.80 m/s², 746 W per horsepower, and 365 days
per year. Numerical results are exact for the stated idealizations.
Forces opposing motion are given as magnitudes unless signed explicitly.
-/

/-- Problem 23. Horizontal work on the soup can in J. -/
theorem workProblem23 :
    (5*0.6 : ℝ) = 3 := by norm_num

/-- Problem 24. Gain of gravitational potential energy in J. -/
theorem workProblem24 :
    (75*9.8*2.5 : ℝ) = 3675/2 := by norm_num

/-- Problem 25. Cable, gravity and net work in J for the steady lift. -/
theorem workProblem25 :
    ((1500*9.8+100)*40 : ℝ) = 592000 ∧
    (-1500*9.8*40 : ℝ) = -588000 ∧
    ((1500*9.8+100)*40-1500*9.8*40-100*40 : ℝ) = 0 := by norm_num

/-- Problem 26. Required force in N and fuel in gallons for the same trip with linear drag. -/
theorem workProblem26 :
    (0.30*2*140*10^6/108000 : ℝ) = 7000/9 ∧
    (2*28/30 : ℝ) = 28/15 := by norm_num

/-- Problem 27. Work in J on the crate and on the climbing man together. -/
theorem workProblem27 :
    500*4+85*9.8*4*Real.sin (20*Real.pi/180) = 2000+3332*Real.sin (20*Real.pi/180) := by ring

/-- Problem 29. Friction, gravity, applied and net work in J for steady shopping-cart motion. -/
theorem workProblem29 (F : ℝ)
    (steady : F*Real.cos (25*Real.pi/180) = 35) :
    (-35*20 : ℝ) = -700 ∧ (0*20 : ℝ) = 0 ∧
    F*Real.cos (25*Real.pi/180)*20 = 700 ∧
    F*Real.cos (25*Real.pi/180)*20-35*20 = 0 := by
  rw [steady]
  norm_num

/-- Problem 30. Signed friction, gravity and rope work in J, with rope parallel to slope. -/
theorem workProblem30 (rope : ℝ)
    (balance : rope - 0.1*90*9.8*(1/2)*30 + 90*9.8*(Real.sqrt 3/2)*30 = 0) :
    (-0.1*90*9.8*(1/2)*30 : ℝ) = -1323 ∧
    90*9.8*(Real.sqrt 3/2)*30 = 13230*Real.sqrt 3 ∧
    rope = 1323 - 13230*Real.sqrt 3 := by
  exact ⟨by norm_num, by ring, by linarith⟩

/-- Problem 31. Collinear work in J. -/
theorem workProblem31 :
    (20*5 : ℝ) = 100 := by norm_num

/-- Problem 32. Projected work in J for the 37 degree pull. -/
theorem workProblem32 :
    20*Real.cos (37*Real.pi/180)*6 = 120*Real.cos (37*Real.pi/180) := by ring

/-- Problem 33. Applied, frictional and net work in J for 10 cm of sliding. -/
theorem workProblem33 :
    (0.5*5*9.8*0.1 : ℝ) = 49/20 ∧
    (-0.5*5*9.8*0.1 : ℝ) = -49/20 ∧
    ((0.5*5*9.8-0.5*5*9.8)*0.1 : ℝ) = 0 := by norm_num

/-- Problem 37. Work against gravity on the briefcase in J. -/
theorem workProblem37 :
    (5*9.8*380 : ℝ) = 18620 := by norm_num

/-- Problem 38. Spring stiffness in N/m from compression work. -/
theorem workProblem38 (k : ℝ)
    (energy : k*0.1^2/2 = 500) : k = 100000 := by linarith

/-- Problem 39. Continuous piecewise linear tension in N and area under its graph in J. -/
theorem workProblem39 :
    (204*4.88+111*(16.7-4.88) : ℝ) = 115377/50 ∧
    (204*4.88^2/2+204*4.88*(16.7-4.88)+111*(16.7-4.88)^2/2 : ℝ) = 109750767/5000 := by norm_num

/-- Problem 40. Nonlinear elastic work in J evaluated from the polynomial primitive. -/
theorem workProblem40 :
    (204*16.7^2/2-0.233*16.7^4/4 : ℝ) = 956644657207/40000000 := by norm_num

/-- Problem 41. Force scale in N from the integrated force profile. -/
theorem workProblem41 :
    (22000/(((16.7+9)^2-9^2)/18+81/(16.7+9)-9) : ℝ) = 10177200000/12187493 := by norm_num

/-- Problem 42. Work in J from the radial primitive −50/r at radii 5 and 10 m. -/
theorem workProblem42 :
    (-50/10+50/5 : ℝ) = 5 := by norm_num

/-- Problem 44. Ratio of orbital astronaut kinetic energy to truck kinetic energy. -/
theorem workProblem44 :
    ((80*27500^2)/(20000*110^2) : ℝ) = 250 := by norm_num

/-- Problem 45. Part (a). Elephant speed in m/s at equal energy. -/
theorem workProblem45 (v : ℝ) (hv : 0 ≤ v)
    (energy : 3000*v^2/2 = 65*10^2/2) : v = Real.sqrt (13/6) := by
  have eq : v^2 = 13/6 := by linarith
  rw [← eq, Real.sqrt_sq hv]

/-- Problem 46. Carrier energy in J assuming metric tonnes and 1852 m per nautical mile. -/
theorem workProblem46 :
    (90000*1000*(30*1852/3600)^2/2 : ℝ) = 10718450000 := by norm_num

/-- Problem 47. Classical energies of automobile, runner and electron in J. -/
theorem workProblem47 :
    (2000*(100/3.6)^2/2 : ℝ) = 62500000/81 ∧
    (80*10^2/2 : ℝ) = 4000 ∧
    ((9.1/10^31)*(2*10^7)^2/2 : ℝ) = 91/500000000000000000 := by norm_num

/-- Problem 48. Speed ratio of the 5 kg body to the 8 kg body. -/
theorem workProblem48 (v : ℝ) (hv : 0 ≤ v)
    (energy : 5*v^2 = 3*8) : v = Real.sqrt (24/5) := by
  have eq : v^2 = 24/5 := by linarith
  rw [← eq, Real.sqrt_sq hv]

/-- Problem 49. Bullet energies in J before and after halving speed. -/
theorem workProblem49 :
    (0.008*800^2/2 : ℝ) = 2560 ∧
    (0.008*(800/2)^2/2 : ℝ) = 640 := by norm_num

/-- Problem 50. Mean opposing forces in N for braking and impact, then their ratio. -/
theorem workProblem50 :
    (950*(90/3.6)^2/(2*120) : ℝ) = 59375/24 ∧
    (950*(90/3.6)^2/(2*2) : ℝ) = 296875/2 ∧
    (120/2 : ℝ) = 60 := by norm_num

/-- Problem 51. Average force in N using the supplied rounded speed in m/s. -/
theorem workProblem51 :
    (900*1.1^2/(2*0.2) : ℝ) = 5445/2 := by norm_num

/-- Problem 52. Parts (a,b). Mean stopping forces in N with and without gloves. -/
theorem workProblem52 :
    (7*10^2/(2*0.075) : ℝ) = 14000/3 ∧
    (7*10^2/(2*0.02) : ℝ) = 17500 := by norm_num

/-- Problem 53. Mean horizontal force in N including the headwind. -/
theorem workProblem53 :
    (60*(8^2-2^2)/(2*25)+30 : ℝ) = 102 := by norm_num

/-- Problem 54. Applied work, frictional work, total work and kinetic energy change in J. -/
theorem workProblem54 :
    ((5*2+0.5*5*9.8)*0.1 : ℝ) = 69/20 ∧
    (-0.5*5*9.8*0.1 : ℝ) = -49/20 ∧
    (5*2*0.1 : ℝ) = 1 ∧
    (3.45-2.45 : ℝ) = 1 := by norm_num

/-- Problem 55. Final cart speed in m/s on the frictionless floor. -/
theorem workProblem55 (v : ℝ) (hv : 0 ≤ v)
    (energy : 20*v^2/2 = 10*8) : v = Real.sqrt (8) := by
  have eq : v^2 = 8 := by linarith
  rw [← eq, Real.sqrt_sq hv]

/-- Problem 56. Cart speed in m/s for the downward 45 degree push. -/
theorem workProblem56 (v : ℝ) (hv : 0 ≤ v)
    (energy : 20*v^2/2 = 10*8*(Real.sqrt 2/2)) : v = Real.sqrt (4*Real.sqrt 2) := by
  have eq : v^2 = 4*Real.sqrt 2 := by linarith
  rw [← eq, Real.sqrt_sq hv]

/-- Problem 57. Signed stopping work in J for the crate and bullet. -/
theorem workProblem57 :
    (-100*1^2/2 : ℝ) = -50 ∧
    (-0.008*500^2/2 : ℝ) = -1000 := by norm_num

/-- Problem 58. Bottom speed in m/s neglecting the initial push. -/
theorem workProblem58 (v : ℝ) (hv : 0 ≤ v)
    (energy : v^2/2 = 9.8*100*Real.sin (10*Real.pi/180)) : v = Real.sqrt (1960*Real.sin (10*Real.pi/180)) := by
  have eq : v^2 = 1960*Real.sin (10*Real.pi/180) := by linarith
  rw [← eq, Real.sqrt_sq hv]

/-- Problem 59. Signed mean force of the wood on the bullet in N. -/
theorem workProblem59 :
    (-0.008*800^2/(2*0.2) : ℝ) = -12800 := by norm_num

/-- Problem 61. Sliding friction coefficient from dissipation of stored energy. -/
theorem workProblem61 :
    (4500*0.08^2/(2*3*9.8*2) : ℝ) = 12/49 := by norm_num

/-- Problem 62. Part (b). Friction coefficient along the horizontal segment. -/
theorem workProblem62 :
    (8^2/(2*9.8*10) : ℝ) = 16/49 := by norm_num

/-- Problem 63. Uniform stopping on level ground after a lossless descent.
Speed in m/s, acceleration in m/s² and starting height in m. -/
theorem workProblem63 (v a h : ℝ)
    (distance : v*5/2 = 60) (stop : v+a*5 = 0) (drop : 9.8*h = v^2/2) :
    v = 24 ∧ a = -4.8 ∧ h = 1440/49 := by
  have hv : v = 24 := by linarith
  rw [hv] at drop
  exact ⟨hv, by linarith, by linarith⟩

/-- Problem 67. Ideal worker counts for dryer and generator at 100 W per person. -/
theorem workProblem67 :
    (4000/100 : ℝ) = 40 ∧
    (800*10^6/100 : ℝ) = 8000000 := by norm_num

/-- Problem 68. Annual electricity charge in dollars before rounding. -/
theorem workProblem68 :
    (3/1000*24*365*0.09 : ℝ) = 5913/2500 := by norm_num

/-- Problem 69. Monthly cooling charge in dollars. -/
theorem workProblem69 :
    (15*3*30*0.11 : ℝ) = 297/2 := by norm_num

/-- Problem 70. Average power in W and annual energy in J. -/
theorem workProblem70 :
    (5*1000/24 : ℝ) = 625/3 ∧
    (5*1000*3600*365 : ℝ) = 6570000000 := by norm_num

/-- Problem 71. Useful power in W and lifting time in s. -/
theorem workProblem71 :
    (6*10^6/(8*3600) : ℝ) = 625/3 ∧
    (2000*9.8*1.5/(6*10^6/(8*3600)) : ℝ) = 3528/25 := by norm_num

/-- Problem 72. Mean mechanical output in W and hp including friction. -/
theorem workProblem72 :
    ((500*110^2/2+1200*400)/7.3 : ℝ) = 35050000/73 ∧
    ((500*110^2/2+1200*400)/(7.3*746) : ℝ) = 17525000/27229 := by norm_num

/-- Problem 73. Ideal acceleration times in s on the level and with a 3 m climb. -/
theorem workProblem73 :
    (850*15^2/(2*40*746) : ℝ) = 19125/5968 ∧
    ((850*15^2/2+850*9.8*3)/(40*746) : ℝ) = 24123/5968 := by norm_num

/-- Problem 74. Useful power in W and cost in dollars assuming lossless operation. -/
theorem workProblem74 :
    ((2500*9.8*35+10000*4^2/2)/12 : ℝ) = 78125 ∧
    ((2500*9.8*35+10000*4^2/2)*0.09/(1000*3600) : ℝ) = 3/128 := by norm_num

/-- Problem 75. Lossless time in s, useful power in W for 900 s, and mean drag in N
for a 1200 s run with constant acceleration at that power budget. -/
theorem workProblem75 :
    ((150000*250^2/2+150000*9.8*12000)/10^8 : ℝ) = 8931/40 ∧
    ((150000*250^2/2+150000*9.8*12000)/900 : ℝ) = 74425000/3 ∧
    (((150000*250^2/2+150000*9.8*12000)/900*1200-(150000*250^2/2+150000*9.8*12000))/(250*1200/2) : ℝ) = 148850/3 := by norm_num

/-- Problem 76. Steady uphill power in W. -/
theorem workProblem76 :
    (950*9.8*Real.sin (2*Real.pi/180)+600)*30 = 279300*Real.sin (2*Real.pi/180)+18000 := by ring

/-- Problem 77. Useful and metabolic power in W on the stairs. -/
theorem workProblem77 :
    (80*9.8*20/10 : ℝ) = 1568 ∧
    (80*9.8*20/(10*0.25) : ℝ) = 6272 := by norm_num

/-- Problem 78. Daily mean metabolic power in W and ratio of stair expenditure to mean. -/
theorem workProblem78 :
    (1.05*10^7/(24*3600) : ℝ) = 4375/36 ∧
    (6272/(1.05*10^7/(24*3600)) : ℝ) = 32256/625 := by norm_num

/-- Problem 80. Coal throughput in kg per minute for the lossless lift. -/
theorem workProblem80 :
    (500*60/(9.8*50) : ℝ) = 3000/49 := by norm_num

/-- Problem 83. Metabolic power in W at unchanged efficiency and friction. -/
theorem workProblem83 :
    (850*0.25+70*9.8*(13/3.6)*Real.sin (5*Real.pi/180))/0.25 = 850+89180/9*Real.sin (5*Real.pi/180) := by ring

/-- Problem 85. Horizontal segment work in J. -/
theorem workProblem85 :
    (3*5+4*0 : ℝ) = 15 := by norm_num

/-- Problem 86. Two perpendicular segments give this total work in J. -/
theorem workProblem86 :
    ((3*5+4*0)+(3*0+4*6) : ℝ) = 39 := by norm_num

/-- Problem 87. Direct path work in J from the constant-force dot product. -/
theorem workProblem87 :
    (3*5+4*6 : ℝ) = 39 := by norm_num

/-- Problem 88. The tangential force vanishes on the x-axis, giving zero work in J. -/
theorem workProblem88 :
    (∫ x in (0 : ℝ)..5, (2*0 + 3*x*0)) = 0 := by simp

/-- Problem 89. Work in J from the inclined and horizontal pulls. -/
theorem workProblem89 :
    20*12*Real.cos (Real.pi/6) = 120*Real.sqrt 3 ∧ (20*12 : ℝ) = 240 := by
  rw [Real.cos_pi_div_six]
  exact ⟨by ring, by norm_num⟩

/-- Problem 91. Signed friction work in J using the exact mean of each affine segment. -/
theorem workProblem91 :
    (-0.17*9.8*2*(0.1+0.05*(0+2)/2) : ℝ) = -2499/5000 ∧
    (-0.17*9.8*2*(0.1+0.05*(2+4)/2) : ℝ) = -833/1000 := by norm_num

/-- Problem 92. Gravity, normal and horizontal applied work in J at constant speed. -/
theorem workProblem92 :
    (-5*9.8*3 : ℝ) = -147 ∧
    (0*3 : ℝ) = 0 ∧
    (5*9.8*3 : ℝ) = 147 := by norm_num

/-- Problem 93. Initial kinetic energy and spring work in J, then stiffness in N/m. -/
theorem workProblem93 :
    (7*1.7^2/2 : ℝ) = 2023/200 ∧
    (-7*1.7^2/2 : ℝ) = -2023/200 ∧
    (7*1.7^2/0.23^2 : ℝ) = 202300/529 := by norm_num

/-- Problem 94. In the level-road constant-friction model, speed exceeds 13.4 m/s. -/
theorem workProblem94 (v : ℝ)
    (hv : 0 ≤ v) (skid : v^2/2 = 0.55*9.8*30.5) : 13.4 < v := by
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hv]

/-- Problem 95. Mean energy removal rate in W over the stopping interval. -/
theorem workProblem95 :
    (50*8^2/(2*10) : ℝ) = 160 := by norm_num

/-- Problem 96. Applied power and balancing dissipative power in W at steady speed. -/
theorem workProblem96 :
    (20*8 : ℝ) = 160 ∧
    (-20*8 : ℝ) = -160 := by norm_num

/-- Problem 97. Horizontal momentum flux in N and motor power in W. -/
theorem workProblem97 :
    (10*2 : ℝ) = 20 ∧
    (10*2*2 : ℝ) = 40 := by norm_num

/-- Problem 98. Climbing power in W with rolling resistance and drag neglected. -/
theorem workProblem98 :
    80*9.8*8*Real.sin (5*Real.pi/180) = 6272*Real.sin (5*Real.pi/180) := by ring

/-- Problem 100. The change in friction work equals the final kinetic energy in J. -/
theorem workProblem100 (applied old newWork gravity : ℝ)
    (steady : applied + old + gravity = 0)
    (accelerated : applied + newWork + gravity = 40*5^2/2) :
    newWork = old + 500 := by linarith

/-! ## University Physics Volume 1, chapter 7, conceptual questions

PDF pp. 24–25. The statements isolate the mechanical claims in the
examples. Energy changes are in joules and elapsed times in seconds.
-/

/-- Question 1. Holding a suitcase fixed transfers no mechanical work to it.
In a simplified energy budget the holder can still convert chemical energy
into heat, even with no change in the energy of the load. -/
theorem workQuestion01 (weight chemicalLoss heat : ℝ)
    (loss : 0 < chemicalLoss)
    (budget : chemicalLoss = heat + planarWork 0 weight 0 0) :
    planarWork 0 weight 0 0 = 0 ∧ heat = chemicalLoss ∧ 0 < heat := by
  simp [planarWork] at budget
  exact ⟨by simp [planarWork], budget.symm, budget ▸ loss⟩

/-- Question 2. A nonzero normal force on a cart moving horizontally
is perpendicular to its nonzero displacement. -/
theorem workQuestion02 (normal distance : ℝ) (hn : 0 < normal) (hd : 0 < distance) :
    normal ≠ 0 ∧ distance ≠ 0 ∧ planarWork 0 normal distance 0 = 0 :=
  ⟨hn.ne', hd.ne', by simp [planarWork]⟩

/-- Question 3. A static support can act for an arbitrary interval.
Even varying the force on a motionless object gives zero integrated power. -/
theorem workQuestion03 (support : ℝ → ℝ) (start finish : ℝ) :
    pathWork (fun _ => 0) support (fun _ => 0) (fun _ => 0) start finish = 0 := by
  simp [pathWork, planarWork]

/-- Question 4. In uniform circular motion a radial force does zero work
on every arc. The tangent components are the angular speed times the
radius vector rotated through a right angle. -/
theorem workQuestion04 (x y : ℝ → ℝ) (k w a b : ℝ) :
    pathWork (fun t => -k*x t) (fun t => -k*y t)
      (fun t => -w*y t) (fun t => w*x t) a b = 0 := by
  have zero : (fun t => planarWork (-k*x t) (-k*y t) (-w*y t) (w*x t)) =
      (fun _ : ℝ => (0 : ℝ)) := by
    funext t
    unfold planarWork
    ring
  unfold pathWork
  rw [zero]
  simp

/-- Question 5. Gravity's work on ascent is canceled by its work on
descent to the release height, even for a horizontal offset. -/
theorem workQuestion05 (m g h dx dy : ℝ) :
    planarWork 0 (-(m*g)) dx h + planarWork 0 (-(m*g)) dy (-h) = 0 := by
  unfold planarWork
  ring

/-- Question 6. Model a slant-board sit-up with the same final center
of mass height but a lower starting point. The extra lift costs positive
work when the upper body's weight is positive. -/
theorem workQuestion06 (weight start finish extra : ℝ)
    (hw : 0 < weight) (he : 0 < extra) :
    planarWork 0 weight 0 (finish-start) <
      planarWork 0 weight 0 (finish-(start-extra)) := by
  unfold planarWork
  linarith [mul_pos hw he]

/-- Question 7. A longer ascent can reduce average tangential effort
at equal net work. This comparison assumes equal changes of kinetic
energy and negligible extra losses. -/
theorem workQuestion07 (weight height distance effort : ℝ)
    (hw : 0 < weight) (hh : 0 < height) (longer : height < distance)
    (sameWork : effort*distance = weight*height) :
    effort < weight := by
  by_contra! h
  have more := mul_lt_mul_of_pos_left longer hw
  have comp := mul_le_mul_of_nonneg_right h (hh.trans longer).le
  linarith

/-- Question 8. Kinetic energy is a scalar. Its three component
contributions sum to half the mass times the squared speed. -/
theorem workQuestion08 (m vx vy vz speed : ℝ)
    (norm : speed^2 = vx^2 + vy^2 + vz^2) :
    translationalEnergy m speed =
      translationalEnergy m vx + translationalEnergy m vy + translationalEnergy m vz := by
  unfold translationalEnergy
  rw [norm]
  ring

/-- Question 9. Doubling speed quadruples energy at fixed mass, so the
faster particle here has twice the energy of the heavier particle. -/
theorem workQuestion09 (m v : ℝ) :
    translationalEnergy m (2*v) = 2*translationalEnergy (2*m) v := by
  unfold translationalEnergy
  ring

/-- Question 10. For drops from rest with negligible drag, equal impact
energies from heights h and 2h imply the first mass is twice the second. -/
theorem workQuestion10 (m₁ m₂ g h K : ℝ) (hg : 0 < g) (hh : 0 < h)
    (first : m₁*g*h = K) (second : m₂*g*(2*h) = K) :
    m₁ = 2*m₂ := by
  apply mul_right_cancel₀ (mul_pos hg hh).ne'
  linarith

/-- Question 11. For positive horizontal travel the pusher transfers
energy to the mower exactly when the horizontal force points forwards.
Pushing against its travel extracts energy. Other forces can affect net work. -/
theorem workQuestion11 (fx fy distance : ℝ) (hd : 0 < distance) :
    (0 < planarWork fx fy distance 0 ↔ 0 < fx) ∧
    (planarWork fx fy distance 0 < 0 ↔ fx < 0) := by
  simp only [planarWork, mul_zero, add_zero]
  constructor
  · constructor
    · intro h
      by_contra! hn
      exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg hn hd.le)
    · exact fun h => mul_pos h hd
  · constructor
    · intro h
      by_contra! hn
      exact h.not_ge (mul_nonneg hn hd.le)
    · exact fun h => mul_neg_of_neg_of_pos h hd

/-- Question 12. At a shared moving contact, a piston receiving work
from expanding gas gains the energy transferred out of the gas by work. -/
theorem workQuestion12 (force travel : ℝ) (hf : 0 < force) (ht : 0 < travel) :
    0 < planarWork force 0 travel 0 ∧
    planarWork (-force) 0 travel 0 = -planarWork force 0 travel 0 := by
  simp only [planarWork, mul_zero, add_zero]
  exact ⟨mul_pos hf ht, neg_mul _ _⟩

/-- Question 13. Both marbles start at rest and fall without drag.
The heavier marble gains twice as much kinetic energy. -/
theorem workQuestion13 (m g h v u : ℝ)
    (light : translationalEnergy m v = m*g*h)
    (heavy : translationalEnergy (2*m) u = (2*m)*g*h) :
    translationalEnergy (2*m) u = 2*translationalEnergy m v := by
  rw [light, heavy]
  ring

/-- Question 14. For a 2000 kg car with negligible losses, the later
10 km/h increase takes 11/7 times the work of the earlier one. -/
theorem workQuestion14 :
    translationalEnergy 2000 (60/3.6) - translationalEnergy 2000 (50/3.6) =
      11/7 * (translationalEnergy 2000 (40/3.6) -
        translationalEnergy 2000 (30/3.6)) := by
  norm_num [translationalEnergy]

/-- Question 15. Constant center-of-mass velocity implies no change of
translational kinetic energy. Air resistance can still remove energy
while the jogger transfers energy to the air. Model the horizontal
forces by equal and opposite thrust and drag on a translating particle. -/
theorem workQuestion15 (drag distance : ℝ) (hf : 0 < drag) (hd : 0 < distance) :
    planarWork (-drag) 0 distance 0 < 0 ∧
    planarWork drag 0 distance 0 + planarWork (-drag) 0 distance 0 = 0 := by
  simp only [planarWork, mul_zero, add_zero]
  exact ⟨mul_neg_of_neg_of_pos (neg_lt_zero.mpr hf) hd, by ring⟩

/-- Question 16. The increase from 1 J to 4 J requires 3 J in total.
The other force therefore extracts 1 J. -/
theorem workQuestion16 (m v other : ℝ) (start : translationalEnergy m v = 1)
    (balance : 4 + other = translationalEnergy m (2*v) - translationalEnergy m v) :
    other = -1 := by
  unfold translationalEnergy at start balance
  linarith

/-- Question 17. A constant on-state rating P is recovered from energy
divided by any positive operating duration. Off-state energy is zero. -/
theorem workQuestion17 (P t : ℝ) (ht : 0 < t) :
    P*t/t = P ∧ 0*t = 0 := by
  exact ⟨by field_simp, zero_mul _⟩

/-- Question 18. One kilowatt-hour is the energy delivered at 1000 J/s
for 3600 s. Multiplying the meter reading by 3600000 gives joules. -/
theorem workQuestion18 (kilowatts hours : ℝ) :
    (1000*kilowatts)*(3600*hours) = 3600000*(kilowatts*hours) := by ring

/-- Question 19. A sufficiently brief pulse transfers less than any
specified positive energy budget even at high mean power. This bounds
energy alone and makes no medical claim about an electrical discharge. -/
theorem workQuestion19 (power budget : ℝ) (hp : 0 < power) (hb : 0 < budget) :
    ∃ duration : ℝ, 0 < duration ∧ power*duration < budget := by
  refine ⟨(budget/2)/power, div_pos (half_pos hb) hp, ?_⟩
  have eq : power*((budget/2)/power) = budget/2 := by field_simp
  rw [eq]
  linarith

/-- Question 20. At equal endpoint speeds and without losses, lifting
through a fixed height costs weight times height. Halving the time
doubles the average power for this same work. -/
theorem workQuestion20 (weight height t : ℝ) (ht : 0 < t) :
    planarWork 0 weight 0 height = weight*height ∧
    weight*height/(t/2) = 2*(weight*height/t) := by
  constructor
  · simp [planarWork]
  · field_simp

/-- Question 21. A braking force has negative instantaneous power
whenever the vehicle moves forwards and the force points backwards. -/
theorem workQuestion21 (resistance speed : ℝ) (hr : 0 < resistance) (hs : 0 < speed) :
    planarWork (-resistance) 0 speed 0 < 0 := by
  simp only [planarWork, mul_zero, add_zero]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) hs

/-- Question 22. In the same time units, a 50 W bulb consumes more
energy exactly when its operating time exceeds twenty oven runtimes. -/
theorem workQuestion22 (bulbTime ovenTime : ℝ) :
    50*bulbTime > 1000*ovenTime ↔ bulbTime > 20*ovenTime := by
  constructor <;> intro h <;> linarith

/-- Problem 28, PDF p. 26. The horizontal displacement eliminates
the vertical component of the pictured 50 N pull. -/
theorem workProblem28 :
    planarWork (50*Real.cos (Real.pi/6)) (50*Real.sin (Real.pi/6)) 30 0 =
      750*Real.sqrt 3 := by
  rw [Real.cos_pi_div_six]
  unfold planarWork
  ring

/-- Problem 34, PDF p. 26. For a horizontal effort H in N the upward
component is H times the slope t = tan(25°). Work values are in J. -/
theorem workProblem34 (H : ℝ)
    (t : ℝ) (angle : t = Real.tan (25*Real.pi/180))
    (nz : 1+0.2*t ≠ 0) (balance : H = 0.2*(50*9.8-H*t)) :
    H*20 = 1960/(1+0.2*Real.tan (25*Real.pi/180)) ∧
    -0.2*(50*9.8-H*t)*20 = -(H*20) ∧ H*20-0.2*(50*9.8-H*t)*20 = 0 := by
  rw [← angle]
  refine ⟨(eq_div_iff nz).2 ?_, ?_, ?_⟩ <;> linarith

/-- Problem 35, PDF p. 27. Downward push increases normal load.
The three outputs are applied work, frictional work and net work in J. -/
theorem workProblem35 (H t : ℝ) (angle : t = Real.tan (Real.pi/6))
    (nz : 1-0.2*t ≠ 0) (balance : H = 0.2*(50*9.8+H*t)) :
    H*20 = 1960/(1-0.2*Real.tan (Real.pi/6)) ∧
    -0.2*(50*9.8+H*t)*20 = -(H*20) ∧ H*20-0.2*(50*9.8+H*t)*20 = 0 := by
  rw [← angle]
  refine ⟨(eq_div_iff nz).2 ?_, ?_, ?_⟩ <;> linarith

/-- Problem 36, PDF p. 27. Work in J for the inverse-distance force
on the positive interval [2,5]. -/
theorem workProblem36 :
    (∫ x in (2 : ℝ)..5, (-2 : ℝ)/x) = -2*(Real.log 5 - Real.log 2) := by
  have pos : ∀ x ∈ Set.uIcc (2 : ℝ) 5, x ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 5)] at hx
    exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hx.1).ne'
  have cont : ContinuousOn (fun x : ℝ => (-2 : ℝ)/x) (Set.uIcc 2 5) :=
    continuousOn_const.div continuousOn_id pos
  have der : ∀ x ∈ Set.uIcc (2 : ℝ) 5,
      HasDerivAt (fun y => -2*Real.log y) ((-2 : ℝ)/x) x := by
    intro x hx
    simpa only [div_eq_mul_inv] using (Real.hasDerivAt_log (pos x hx)).const_mul (-2 : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der cont.intervalIntegrable]
  ring

/-- Problem 43, PDF p. 27. Reduced integral after u = cos(x/10).
The semicircular segment consists of a triangle of area 1 and two
sectors of angle π/4 and radius √2. Conditional on this area decomposition. -/
theorem workProblem43 (work : ℝ)
    (substitution : work = 100*(∫ u in (-1 : ℝ)..1, Real.sqrt (2-u^2)))
    (geometry : (∫ u in (-1 : ℝ)..1, Real.sqrt (2-u^2)) =
      1+2*(Real.sqrt 2)^2*(Real.pi/4)/2) :
    work = 100+50*Real.pi := by
  rw [substitution, geometry, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Problem 60, PDF p. 28. Distances in m and return speed in m/s.
The two energy balances use the 2 kg mass and g = 9.8 m/s². -/
theorem workProblem60 (d v s c : ℝ)
    (hs : s = Real.sin (37*Real.pi/180)) (hc : c = Real.cos (37*Real.pi/180))
    (nz : s+0.3*c ≠ 0) (hv : 0 ≤ v)
    (up : 2*9.8*d*(s+0.3*c) = translationalEnergy 2 10)
    (down : translationalEnergy 2 v = 2*9.8*d*(s-0.3*c)) :
    d = 100/(19.6*(s+0.3*c)) ∧
    v = Real.sqrt (100*(Real.sin (37*Real.pi/180)-0.3*Real.cos (37*Real.pi/180))/(s+0.3*c)) := by
  unfold translationalEnergy at *
  constructor
  · apply (eq_div_iff (mul_ne_zero (by norm_num : (19.6 : ℝ) ≠ 0) nz)).2
    linarith
  · rw [← hs, ← hc]
    have e : v^2 = 100*(s-0.3*c)/(s+0.3*c) := by
      apply (eq_div_iff nz).2
      have u := congrArg (fun z : ℝ => z*(s-0.3*c)) up
      have w := congrArg (fun z : ℝ => z*(s+0.3*c)) down
      linarith
    rw [← e, Real.sqrt_sq hv]

/-- Problem 64, PDF p. 29. Frictional work in J for the pictured 2 m drop. -/
theorem workProblem64 (W : ℝ)
    (balance : W+0.1*9.8*2 = translationalEnergy 0.1 4) :
    W = -1.16 := by unfold translationalEnergy at balance; linarith

/-- Problem 65, PDF p. 29. Assume the same energy loss per identical
board as the mean over the eight boards in Example 7.10. Speed in m/s. -/
theorem workProblem65 (v : ℝ) (hv : 0 ≤ v)
    (balance : translationalEnergy 0.0026 v = (1-1/8)*translationalEnergy 0.0026 335) :
    v = Real.sqrt (335^2*7/8) := by
  unfold translationalEnergy at balance
  rw [show (335 : ℝ)^2*7/8 = v^2 by linarith, Real.sqrt_sq hv]

/-- Problem 66, PDF p. 29. Per-unit-mass balance for the 75 m slide. -/
theorem workProblem66 (μ : ℝ)
    (nz : Real.cos (22*Real.pi/180) ≠ 0)
    (h : 9.8*75*(Real.sin (22*Real.pi/180)-μ*Real.cos (22*Real.pi/180)) = 14^2/2) :
    μ = (Real.sin (22*Real.pi/180)-2/15)/Real.cos (22*Real.pi/180) := by
  apply (eq_div_iff nz).2
  linarith

/-- Problem 79, PDF p. 29. Nonrelativistic model with electron mass
m in kg as a parameter. Power in W after 0.01 m of uniform acceleration. -/
theorem workProblem79 (m a v : ℝ) (hv : 0 ≤ v)
    (finalSpeed : (84000000 : ℝ)^2 = 2*a*0.025)
    (localSpeed : v^2 = 2*a*0.01) :
    m*a*v = m*141120000000000000*Real.sqrt (84000000^2*0.4) := by
  have ha : a = 141120000000000000 := by linarith
  have hs : (84000000 : ℝ)^2*0.4 = v^2 := by linarith
  rw [ha, hs, Real.sqrt_sq hv]

/-- Problem 81, PDF p. 30. Constant horizontal acceleration from rest.
Work in J and instantaneous power in W coincide numerically at 2 s. -/
theorem workProblem81 (F a : ℝ) (pull : F = 10*Real.cos (37*Real.pi/180))
    (law : 15*a = F) :
    F*position 0 0 a 2 = 40/3*Real.cos (37*Real.pi/180)^2 ∧
    F*velocity 0 a 2 = 40/3*Real.cos (37*Real.pi/180)^2 := by
  have ha : a = 2/3*Real.cos (37*Real.pi/180) := by linarith
  rw [ha, pull, position, velocity]
  constructor <;> ring

/-- Problem 82, PDF p. 30. Slope sine from wheel power at 50 km/h
with 746 W/hp. The parameter η is 0.25 if the rating is before losses
and 1 if 140 hp already denotes usable output. Grade is rise over run. -/
theorem workProblem82 (η s c : ℝ) (positive : 0 < c)
    (angle : c^2+s^2 = 1)
    (balance : η*140*746 = (1000*9.8*s+300)*(50/3.6)) :
    s = (η*140*746*3.6/50-300)/9800 ∧ s/c = s/Real.sqrt (1-s^2) := by
  constructor
  · linarith
  · rw [show 1-s^2 = c^2 by linarith, Real.sqrt_sq positive.le]

/-- Problem 84, PDF p. 30. Applied, gravitational, both normal and
both rolling resistance contributions in J, with positive drag magnitudes. -/
theorem workProblem84 (F θ D W N₁ N₂ r₁ r₂ : ℝ) :
    planarWork (F*Real.cos θ) (F*Real.sin θ) D 0 = F*D*Real.cos θ ∧
    planarWork 0 (-W) D 0 = 0 ∧ planarWork 0 N₁ D 0 = 0 ∧
    planarWork 0 N₂ D 0 = 0 ∧ planarWork (-r₁) 0 D 0 = -r₁*D ∧
    planarWork (-r₂) 0 D 0 = -r₂*D := by
  simp [planarWork]
  ring

/-- Problem 90, PDF p. 31. Workers' energy in J excludes elevator work.
Route AFE uses 30 m upstairs, ABCDE uses 40 m below and 10 m above. -/
theorem workProblem90 :
    (0.3 : ℝ)*200*9.8*30 = 17640 ∧
    (0.1 : ℝ)*200*9.8*(30+10)+0.3*200*9.8*10 = 13720 := by norm_num

/-- Problem 99, PDF p. 32. Horizontal push F in N with c = cos 30°.
The applied, frictional, gravitational and net work are in J. -/
theorem workProblem99 (F c : ℝ) (hc : c = Real.cos (Real.pi/6))
    (nz : c-0.2 ≠ 0) (balance : F*c = 392*0.5+0.4*(392*c+F*0.5)) :
    F*c*8 = (8*c*(196+156.8*c))/(c-0.2) ∧
    -0.4*(392*c+F*0.5)*8 = 1568-F*c*8 ∧
    -(392 : ℝ)*Real.sin (Real.pi/6)*8 = -1568 ∧
    F*Real.cos (Real.pi/6)*8-0.4*(392*c+F*0.5)*8-1568 = 0 := by
  rw [← hc, Real.sin_pi_div_six]
  refine ⟨(eq_div_iff nz).2 ?_, ?_, ?_, ?_⟩
  · have h := congrArg (fun z : ℝ => z*(8*c)) balance
    linarith
  · linarith
  · norm_num
  · linarith

/-- Problem 101, PDF p. 32. Signed trapezoid areas for the graph on
[1,2], [2,4] and [4,5]. The jump at x = 4 contributes no area. -/
theorem workProblem101 :
    ((1 : ℝ)+5)/2*(2-1)+(5+1)/2*(4-2)+(0-2)/2*(5-4) = 8 := by norm_num

/-- Problem 106, PDF p. 32. For t > 0 the proposed distance has the
speed required by the constant-power kinetic energy balance. -/
theorem workProblem106 (P m t : ℝ) (hp : 0 ≤ P) (hm : 0 < m) (ht : 0 < t) :
    let C := Real.sqrt (8*P/(9*m))
    HasDerivAt (fun u : ℝ => C*u*Real.sqrt u) (3*C*Real.sqrt t/2) t ∧
      translationalEnergy m (3*C*Real.sqrt t/2) = P*t := by
  let C := Real.sqrt (8*P/(9*m))
  have hs := Real.sq_sqrt ht.le
  have hn := Real.sqrt_pos.2 ht
  constructor
  · have h := ((hasDerivAt_id' t).const_mul C).mul (Real.hasDerivAt_sqrt ht.ne')
    convert h using 1
    field_simp
    nlinarith [congrArg (fun z : ℝ => C*z) hs]
  · have hc : C^2 = 8*P/(9*m) := Real.sq_sqrt (by positivity)
    change translationalEnergy m (3*C*Real.sqrt t/2) = P*t
    rw [translationalEnergy, div_pow, mul_pow, mul_pow, hc, hs]
    field_simp; ring

/-- Problem 107, PDF p. 32. Doubling speed doubles wheel power under
constant drag and quadruples it under linear drag. Fuel energies for
10 km in J use 25% efficiency. Linear drag doubles the energy per trip. -/
theorem workProblem107 :
    (20 : ℝ)*30/15 = 40 ∧ (20 : ℝ)*(30/15)^2 = 80 ∧
    (20 : ℝ)*746*(10000/15)/0.25 = 119360000/3 ∧
    (40 : ℝ)*746*(10000/30)/0.25 = 119360000/3 ∧
    (80 : ℝ)*746*(10000/30)/0.25 = 238720000/3 := by norm_num

/-- Problem 108, PDF p. 32. Uniform linear mass density M/L and
a linear velocity profile from zero to v give effective mass M/3. -/
theorem workProblem108 (M L v : ℝ) (hl : 0 < L) :
    (∫ x in (0 : ℝ)..L, translationalEnergy (M/L) (v*x/L)) = M*v^2/6 := by
  have eq : (fun x : ℝ => translationalEnergy (M/L) (v*x/L)) =
      (fun x : ℝ => (M*v^2/(2*L^3))*x^2) := by
    funext x
    unfold translationalEnergy
    field_simp
  rw [eq, intervalIntegral.integral_const_mul, integratePower]
  norm_num
  field_simp; ring

/-- Problem 45(b). At a common speed and acceleration time a greater
mass needs more mean mechanical power. Metabolic efficiency is separate. -/
theorem workProblem45Power (m M v t : ℝ) (hm : m < M) (hv : v ≠ 0) (ht : 0 < t) :
    translationalEnergy m v / t < translationalEnergy M v / t :=
  div_lt_div_of_pos_right (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right hm (sq_pos_of_ne_zero hv)) (by norm_num)) ht

/-- Problem 52(c). The work model predicts a reduction in mean force,
without a biological injury threshold. -/
theorem workProblem52Ratio (E : ℝ) (h : 0 < E) :
    E/0.075 < E/0.020 ∧ E/0.075 = (4/15)*(E/0.020) := by
  constructor
  · exact (div_lt_div_iff₀ (by norm_num) (by norm_num)).mpr (by linarith)
  · ring

/-- Problem 62(a). The 4 m drop is read from the diagram on PDF p. 28. -/
theorem workProblem62Curve (W : ℝ)
    (balance : W + 0.2*9.8*4 = translationalEnergy 0.2 8) :
    W = -1.44 := by
  unfold translationalEnergy at balance
  linarith

/-! ### Problems 102–105. Two circular arcs
The angle runs from zero to π/2. Parametrizing the Cartesian differentials
avoids a singular slope at one endpoint. The second arc exchanges x and y.
-/

theorem workArcGeometry (t : ℝ) :
    (2*Real.sin t)^2 + ((2-2*Real.cos t)-2)^2 = 4 ∧
    HasDerivAt (fun s => 2*Real.sin s) (2*Real.cos t) t ∧
    HasDerivAt (fun s => 2-2*Real.cos s) (2*Real.sin t) t := by
  refine ⟨by nlinarith [Real.sin_sq_add_cos_sq t], (Real.hasDerivAt_sin t).const_mul 2, ?_⟩
  convert ((Real.hasDerivAt_cos t).const_mul (2 : ℝ)).const_sub 2 using 1
  ring

/-- The polar integral for both orientations. -/
theorem workArcIntegral (a b : ℝ) :
    (∫ t in (0 : ℝ)..Real.pi/2, a*Real.cos t + b - 30*Real.cos (2*t)) =
      a + b*Real.pi/2 := by
  let f := fun t : ℝ => a*Real.sin t + b*t - 15*Real.sin (2*t)
  have hd : ∀ t, HasDerivAt f (a*Real.cos t+b-30*Real.cos (2*t)) t := by
    intro t
    have d := ((Real.hasDerivAt_sin t).const_mul a).add ((hasDerivAt_id' t).const_mul b)
    unfold f
    convert d.sub ((oscillatoryDerivative 2 t).const_mul 15) using 1
    ring
  have hc : Continuous (fun t : ℝ => a*Real.cos t + b - 30*Real.cos (2*t)) :=
    ((Real.continuous_cos.const_mul a).add continuous_const).sub
      ((Real.continuous_cos.comp (continuous_id.const_mul 2)).const_mul 30)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := f) (fun u _ => hd u) (hc.intervalIntegrable _ _)]
  simp [f, show 2*(Real.pi/2) = Real.pi by ring]
  ring

theorem workProblem103 :
    (∫ t in (0 : ℝ)..Real.pi/2, 20*Real.cos t+10-30*Real.cos (2*t)) =
      20 + 5*Real.pi := by rw [workArcIntegral]; ring

theorem workProblem105 :
    (∫ t in (0 : ℝ)..Real.pi/2, 40*Real.cos t+(-10)-30*Real.cos (2*t)) =
      40 - 5*Real.pi := by rw [workArcIntegral]; ring

/-- Cartesian work 5y dx + 10x dy, center (0,2). -/
theorem workProblem102 :
    pathWork (fun t => 5*(2-2*Real.cos t)) (fun t => 10*(2*Real.sin t))
      (fun t => 2*Real.cos t) (fun t => 2*Real.sin t) 0 (Real.pi/2) =
      20 + 5*Real.pi := by
  unfold pathWork planarWork
  rw [← workProblem103]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- Cartesian work 5y dx + 10x dy, center (2,0). -/
theorem workProblem104 :
    pathWork (fun t => 5*(2*Real.sin t)) (fun t => 10*(2-2*Real.cos t))
      (fun t => 2*Real.sin t) (fun t => 2*Real.cos t) 0 (Real.pi/2) =
      40 - 5*Real.pi := by
  unfold pathWork planarWork
  rw [← workProblem105]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- Problem 43. A primitive on the whole substitution interval, including
both endpoints. The square root stays at least one. -/
def arcPrimitive (x : ℝ) :=
  x*Real.sqrt (2-x^2)/2 + Real.arctan (x/Real.sqrt (2-x^2))

theorem derivativeValue {f : ℝ → ℝ} {a b x : ℝ} (h : HasDerivAt f a x)
    (e : b = a) : HasDerivAt f b x := e.symm ▸ h

theorem arcPrimitiveSlope (u : ℝ) (hu : u^2 ≤ 1) :
    HasDerivAt arcPrimitive (Real.sqrt (2-u^2)) u := by
  have hp : 0 < 2-u^2 := by linarith
  have hs : 0 < Real.sqrt (2-u^2) := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  have h : HasDerivAt (fun x : ℝ => 2-x^2) (-2*u) u := by
    convert ((hasDerivAt_id' u).pow 2).const_sub (2 : ℝ) using 1
    norm_num
  have d := (Real.hasDerivAt_sqrt hp.ne').comp u h
  have q := (hasDerivAt_id' u).div d hs.ne'
  have r := (Real.hasDerivAt_arctan (u/Real.sqrt (2-u^2))).comp u q
  have eq : 1 + (u/Real.sqrt (2-u^2))^2 = 2/(Real.sqrt (2-u^2))^2 := by
    rw [div_pow, he]
    field_simp
    ring
  unfold arcPrimitive
  refine derivativeValue ((((hasDerivAt_id' u).mul d).div_const 2).add r) ?_
  simp only [Function.comp_apply]
  rw [eq]
  field_simp
  nlinarith

set_option maxHeartbeats 800000 in
theorem workProblem43Exact :
    (∫ x in (0 : ℝ)..10*Real.pi,
      10*Real.sin (x/10)*Real.sqrt (1+Real.sin (x/10)^2)) = 100+50*Real.pi := by
  let f := fun x : ℝ => -100*arcPrimitive (Real.cos (x/10))
  let p := fun x : ℝ => 10*Real.sin (x/10)*Real.sqrt (1+Real.sin (x/10)^2)
  have hd : ∀ x, HasDerivAt f (p x) x := by
    intro x
    have hc := ((hasDerivAt_id' x).div_const (10 : ℝ)).cos
    have trig := Real.sin_sq_add_cos_sq (x/10)
    have h := arcPrimitiveSlope (Real.cos (x/10)) (by nlinarith [sq_nonneg (Real.sin (x/10))])
    unfold f p
    refine derivativeValue ((h.comp x hc).const_mul (-100 : ℝ)) ?_
    rw [show 2-Real.cos (x/10)^2 = 1+Real.sin (x/10)^2 by linarith]
    ring
  have hc : Continuous p := by
    have hs : Continuous (fun t : ℝ => Real.sin (t/10)) := Real.continuous_sin.comp (continuous_id.div_const (10 : ℝ))
    exact (hs.const_mul 10).mul (continuous_const.add (hs.pow 2)).sqrt
  change (∫ x in (0 : ℝ)..10*Real.pi, p x) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := f) (fun u _ => hd u) (hc.intervalIntegrable _ _)]
  unfold f arcPrimitive
  rw [show 10*Real.pi/10 = Real.pi by ring]
  norm_num [Real.arctan_neg, Real.arctan_one]
  ring

/-- A trajectory continuous at launch is determined by its forward speed.
No differentiability at the instant of launch is required. -/
theorem launchUnique (x y : ℝ → ℝ) (cx : Continuous x) (cy : Continuous y)
    (start : x 0 = y 0) (v : ℝ → ℝ)
    (dx : ∀ u > 0, HasDerivAt x (v u) u) (dy : ∀ u > 0, HasDerivAt y (v u) u)
    (t : ℝ) (ht : 0 ≤ t) : x t = y t := by
  rcases ht.eq_or_lt with he|hp
  · rw [← he]; exact start
  let f := fun u => x u - y u
  have hd : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt f 0 u := by
    intro u hu
    have h := (dx u hu).sub (dy u hu)
    rw [sub_self] at h
    exact h
  have diff : DifferentiableOn ℝ f (Set.Ioi 0) :=
    fun u hu => (hd u hu).differentiableAt.differentiableWithinAt
  have hz : Set.EqOn (deriv f) 0 (Set.Ioi 0) := fun u hu => (hd u hu).deriv
  have eq : Set.EqOn f (fun _ => f t) (Set.Ioi 0) := fun u hu =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi diff hz hu hp
  have bound : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
    rw [closure_Ioi, Set.mem_Ici]
  have h : f 0 = f t := eq.closure (cx.sub cy) continuous_const bound
  unfold f at h
  exact sub_eq_zero.mp (h.symm.trans (sub_eq_zero.mpr start))

/-- Problem 106. Every forward motion satisfying the integrated power
balance from rest has the claimed distance, including at the origin. -/
theorem workProblem106Distance (P m : ℝ) (hp : 0 ≤ P) (hm : 0 < m)
    (x v : ℝ → ℝ) (cx : Continuous x) (start : x 0 = 0)
    (forward : ∀ u > 0, 0 ≤ v u) (dx : ∀ u > 0, HasDerivAt x (v u) u)
    (energy : ∀ u > 0, translationalEnergy m (v u) = P*u)
    (t : ℝ) (ht : 0 ≤ t) :
    x t = Real.sqrt (8*P/(9*m))*t*Real.sqrt t := by
  let C := Real.sqrt (8*P/(9*m))
  apply launchUnique x (fun u => C*u*Real.sqrt u) cx
    ((continuous_id.const_mul C).mul Real.continuous_sqrt) (by simp [start]) v dx _ t ht
  intro u hu
  obtain ⟨hd,he⟩ := workProblem106 P m u hp hm hu
  have eq := (energy u hu).trans he.symm
  unfold translationalEnergy at eq
  have sq : (v u)^2 = (3*C*Real.sqrt u/2)^2 := by
    apply mul_left_cancel₀ hm.ne'
    change m*(v u)^2/2 = m*(3*C*Real.sqrt u/2)^2/2 at eq
    linarith
  have hv : v u = 3*C*Real.sqrt u/2 := by
    have root := congrArg Real.sqrt sq
    rw [Real.sqrt_sq (forward u hu), Real.sqrt_sq (by positivity)] at root
    exact root
  rw [hv]
  exact hd


end PhysicsDegree.RealAnalysis

end
