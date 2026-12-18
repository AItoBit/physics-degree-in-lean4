import Std

/-! # Introduction -/

namespace PhysicsDegree.YearFour.FluidMechanics.Chapter01

/-- Local continuity with zero velocity divergence reduces to material conservation. -/
theorem incompressibleDensity (rate density divergence : Rat)
    (h : rate + density*divergence = 0) (hd : divergence = 0) : rate = 0 := by grind

/-- Equal density flux through two sections implies equal speeds
if the cross sections are equal and the density-area product is nonzero. -/
theorem constantSection (rho area u v : Rat) (ha : rho*area ≠ 0)
    (flux : rho*area*u = rho*area*v) : u = v := by
  have hz : (rho*area)*(u-v) = 0 := by grind
  have hd := (Rat.mul_eq_zero.mp hz).resolve_left ha
  grind

/-! ## Conservative finite-volume transport

Cell i has a left face i and a right face i+1. A flux sample is
the signed mass crossing a face over one whole time step. -/

def massIn (m : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => massIn m n + m n

def transport (m flux : Nat → Rat) (i : Nat) : Rat :=
  m i + flux i - flux (i+1)

/-- Internal fluxes cancel for an arbitrary number of adjacent cells. -/
theorem massBalance (m flux : Nat → Rat) (n : Nat) :
    massIn (transport m flux) n = massIn m n + flux 0 - flux n := by
  induction n with
  | zero => simp [massIn]; grind
  | succ n ih =>
    simp only [massIn, ih, transport]
    grind

/-- Periodic or impermeable boundaries preserve total mass. -/
theorem closedMass (m flux : Nat → Rat) (n : Nat) (h : flux 0 = flux n) :
    massIn (transport m flux) n = massIn m n := by
  rw [massBalance, h]
  grind

/-- In a stationary cell the two face fluxes agree. -/
theorem steadyCell (m flux : Nat → Rat) (i : Nat) :
    transport m flux i = m i ↔ flux i = flux (i+1) := by
  unfold transport
  grind

/-- Steady transport imposes a uniform through-flow throughout the pipe. -/
theorem steadyFlow (m flux : Nat → Rat) (steady : ∀ i, transport m flux i = m i)
    (n : Nat) : flux 0 = flux n := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans ((steadyCell m flux n).mp (steady n))

/-- The mesh balance recovers the flux at each face given the inlet flux. -/
theorem inferFlux (m flux : Nat → Rat) (n : Nat) :
    flux n = flux 0 + massIn m n - massIn (transport m flux) n := by
  rw [massBalance]
  grind

/-- The mass update determines all fluxes uniquely once the inlet is fixed. -/
theorem fluxUnique (m f g : Nat → Rat) (inlet : f 0 = g 0)
    (same : transport m f = transport m g) : f = g := by
  funext n
  calc
    f n = _ := inferFlux m f n
    _ = g n := by rw [inlet, same]; exact (inferFlux m g n).symm

/-- Without an inlet constraint the uniform flux offset is invisible. -/
theorem fluxOffset (m f : Nat → Rat) (c : Rat) :
    transport m (fun i => f i + c) = transport m f := by
  funext i
  unfold transport
  grind

/-- Repeated updates conserve total mass even with time-dependent fluxes. -/
theorem conservationInTime (m flux : Nat → Nat → Rat) (n : Nat)
    (evolve : ∀ t, m (t+1) = transport (m t) (flux t))
    (closed : ∀ t, flux t 0 = flux t n) (t : Nat) :
    massIn (m t) n = massIn (m 0) n := by
  induction t with
  | zero => rfl
  | succ t ih => rw [evolve, closedMass _ _ n (closed t), ih]

end PhysicsDegree.YearFour.FluidMechanics.Chapter01
