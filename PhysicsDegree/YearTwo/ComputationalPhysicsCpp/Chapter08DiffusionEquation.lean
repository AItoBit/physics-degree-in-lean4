import Std

/-! # Diffusion Equation -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter08

/-- The explicit heat stencil leaves a spatially constant profile invariant. -/
theorem constantProfile (u r : Rat) :
    u+r*(u-2*u+u)=u := by grind

/-- The three-cell periodic explicit diffusion update conserves total mass. (Topic reference, chapter PDF p. 2.) -/
theorem periodicMass (a b c r : Rat) :
    (a+r*(b+c-2*a))+(b+r*(a+c-2*b))+(c+r*(a+b-2*c))=a+b+c := by grind

/-- Three cells with periodic boundary conditions, represented as a triple. -/
abbrev Grid := Rat × Rat × Rat

def mass (u : Grid) : Rat := u.1 + u.2.1 + u.2.2

def diffuse (r : Rat) (u : Grid) : Grid :=
  let (x,y,z) := u
  (x+r*(y+z-2*x), y+r*(z+x-2*y), z+r*(x+y-2*z))

def simulation (r : Rat) (u : Grid) : Nat → Grid
  | 0 => u
  | n+1 => diffuse r (simulation r u n)

theorem diffuseMass (r : Rat) (u : Grid) :
    mass (diffuse r u) = mass u := by
  simp only [diffuse, mass]
  grind

theorem simulationMass (r : Rat) (u : Grid) (n : Nat) :
    mass (simulation r u n) = mass u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [simulation, diffuseMass, ih]

theorem constantSimulation (r x : Rat) (n : Nat) :
    simulation r (x,x,x) n = (x,x,x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [simulation, ih]
    simp only [diffuse, Prod.mk.injEq]
    grind

/-- A centered first coordinate scaled by three to avoid division. -/
def contrast (u : Grid) : Rat := 3*u.1 - mass u

theorem diffuseContrast (u : Grid) (r : Rat) :
    contrast (diffuse r u) = (1-3*r)*contrast u := by
  unfold contrast
  rw [diffuseMass]
  simp only [diffuse, mass]
  grind

theorem simulationContrast (r : Rat) (u : Grid) (n : Nat) :
    contrast (simulation r u n) = (1-3*r)^n * contrast u := by
  induction n with
  | zero => simp [simulation]
  | succ n ih =>
    rw [simulation, diffuseContrast, ih, Rat.pow_succ]
    grind

/-- This particular Courant number mixes the three cells in one time step. -/
theorem oneStepMixing (u : Grid) (r : Rat) (hr : 3*r=1) :
    3*(diffuse r u).1 = mass u := by
  have hc := diffuseContrast u r
  unfold contrast at hc
  rw [diffuseMass, hr] at hc
  grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter08
