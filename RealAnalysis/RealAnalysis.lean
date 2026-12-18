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
  exact mul_le_of_le_one_right₀ (abs_nonneg A) (Real.abs_cos_le_one _)

theorem speedBound (A φ w t : ℝ) :
    |speedComponent A w φ t| ≤ |A*w| := by
  rw [speedComponent, abs_mul, abs_neg]
  exact mul_le_of_le_one_right₀ (abs_nonneg _) (Real.abs_sin_le_one _)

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
  convert h using 1 <;> norm_num <;> ring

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
    unfold initialVelocity
    field_simp
    <;> ring
  · have g := (h.sin.const_mul (-(x₀*w))).add (h.cos.const_mul v₀)
    convert g using 1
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

end PhysicsDegree.RealAnalysis

end
