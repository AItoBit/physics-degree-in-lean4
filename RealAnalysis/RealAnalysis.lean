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
    <;> ring
  · have g := (h.sin.const_mul (-(x₀*w))).add (h.cos.const_mul v₀)
    convert g using 1
    · funext y
      simp [initialVelocity]
    unfold initialPosition
    field_simp
    <;> ring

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
  <;> ring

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
  <;> ring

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
  <;> ring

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
    <;> ring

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
  · convert h.cos.const_mul (0.02 : ℝ) using 1 <;> ring
  · convert h.sin.const_mul (-0.08 : ℝ) using 1 <;> ring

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
  <;> ring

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

end PhysicsDegree.RealAnalysis

end
