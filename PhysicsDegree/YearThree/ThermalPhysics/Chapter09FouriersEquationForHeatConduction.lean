import Std

/-! # Fouriers equation for heat conduction -/

namespace PhysicsDegree.YearThree.ThermalPhysics.Chapter09

/-- An affine temperature profile is stationary for the discrete heat equation. -/
theorem affineSteadyState (slope offset x h : Rat) :
    (slope*(x+h)+offset) - 2*(slope*x+offset) + (slope*(x-h)+offset) = 0 := by grind

/-- An isolated two-cell discretization of conduction conserves total
energy for equal heat capacities (chapter PDF p. 1). -/
theorem conservativeExchange (a b k capacity : Rat) :
    capacity*(a+k*(b-a)) + capacity*(b+k*(a-b)) = capacity*(a+b) := by grind

/-- Temperatures in two isolated cells of equal heat capacity. -/
structure Cells where
  left : Rat
  right : Rat

def total (c : Cells) : Rat := c.left + c.right
def contrast (c : Cells) : Rat := c.left - c.right

/-- One explicit heat step. The dimensionless coefficient k includes
the time increment and the diffusivity. -/
def heatStep (k : Rat) (c : Cells) : Cells :=
  ⟨c.left + k*(c.right-c.left), c.right + k*(c.left-c.right)⟩

def evolve (k : Rat) (initial : Cells) : Nat → Cells
  | 0 => initial
  | n+1 => heatStep k (evolve k initial n)

def attenuation (k : Rat) : Nat → Rat
  | 0 => 1
  | n+1 => (1-2*k)*attenuation k n

theorem heatStepTotal (k : Rat) (c : Cells) : total (heatStep k c) = total c := by
  simp only [total, heatStep]
  grind

theorem heatStepContrast (k : Rat) (c : Cells) :
    contrast (heatStep k c) = (1-2*k)*contrast c := by
  simp only [contrast, heatStep]
  grind

theorem conservedTotal (k : Rat) (c : Cells) (n : Nat) :
    total (evolve k c n) = total c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [evolve, heatStepTotal, ih]

theorem decayingMode (k : Rat) (c : Cells) (n : Nat) :
    contrast (evolve k c n) = attenuation k n * contrast c := by
  induction n with
  | zero => simp only [evolve, attenuation]; grind
  | succ n ih =>
    rw [evolve, heatStepContrast, ih, attenuation]
    grind

theorem recoverLeft (c : Cells) : 2*c.left = total c + contrast c := by
  simp only [total, contrast]
  grind

theorem recoverRight (c : Cells) : 2*c.right = total c - contrast c := by
  simp only [total, contrast]
  grind

/-- Exact solution of the two-cell recurrence, with denominators cleared. -/
theorem temperatureSolution (k : Rat) (c : Cells) (n : Nat) :
    2*(evolve k c n).left = total c + attenuation k n * contrast c ∧
    2*(evolve k c n).right = total c - attenuation k n * contrast c := by
  constructor
  · rw [recoverLeft, conservedTotal, decayingMode]
  · rw [recoverRight, conservedTotal, decayingMode]

theorem equilibriumPreserved (k : Rat) (c : Cells) (eq : c.left = c.right)
    (n : Nat) : evolve k c n = c := by
  have fixed : heatStep k c = c := by
    cases c
    simp only [heatStep, Cells.mk.injEq] at *
    grind
  induction n with
  | zero => rfl
  | succ n ih => rw [evolve, ih, fixed]

/-- At the averaging coefficient the contrast vanishes in a single step. -/
theorem instantEquilibrium (k : Rat) (half : 2*k = 1) (c : Cells) (n : Nat) :
    (evolve k c (n+1)).left = (evolve k c (n+1)).right := by
  have h : contrast (evolve k c (n+1)) = 0 := by
    rw [evolve, heatStepContrast, half]
    grind
  unfold contrast at h
  grind

theorem dissipationIdentity (k : Rat) (c : Cells) :
    (contrast c)^2 - (contrast (heatStep k c))^2 = 4*k*(1-k)*(contrast c)^2 := by
  rw [heatStepContrast]
  grind

end PhysicsDegree.YearThree.ThermalPhysics.Chapter09
