import Std

/-! # Oscillations -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter15

/-- Opposite displacements give equal elastic energy. -/
theorem springSymmetry (k x : Rat) :
    k*(-x)^2=k*x^2 := by grind

/-- The work of a linear spring is the negative change in elastic potential energy. -/
theorem restoringForce (k x y : Rat)
    : (-k*x-k*y)*(y-x)=k*x^2-k*y^2 := by grind

/-- For a unit harmonic oscillator, a rotation update preserves twice the
energy. The hypothesis states exactly that its two coefficients lie on the
unit circle. -/
theorem rotationPreservesEnergy (a b x v : Rat) (h : a^2 + b^2 = 1) :
    (a*x + b*v)^2 + (a*v - b*x)^2 = x^2 + v^2 := by
  calc
    _ = (a^2 + b^2)*(x^2 + v^2) := by grind
    _ = _ := by rw [h]; simp

/-- The numerators of the implicit midpoint rotation satisfy the unit-circle
identity before division by the common denominator. Here `q` is half a time step. -/
theorem midpointCoefficientIdentity (q : Rat) :
    (1-q^2)^2 + (2*q)^2 = (1+q^2)^2 := by grind

/-- A normalized pair acts on the displacement and velocity of the unit oscillator. -/
structure Rotation where
  a : Rat
  b : Rat
  norm : a^2+b^2=1

def midpoint (q : Rat) : Rotation where
  a := (1-q^2)/(1+q^2)
  b := (2*q)/(1+q^2)
  norm := by
    have sq : 0 ≤ q^2 := by
      rcases Rat.nonneg_total q with h | h
      · exact Rat.pow_nonneg h
      · rw [show q^2=(-q)^2 by grind]
        exact Rat.pow_nonneg h
    have ne : 1+q^2 ≠ 0 := by grind
    have eq := midpointCoefficientIdentity q
    let a := (1-q^2)/(1+q^2)
    let b := (2*q)/(1+q^2)
    have ha : a*(1+q^2)=1-q^2 := Rat.div_mul_cancel ne
    have hb : b*(1+q^2)=2*q := Rat.div_mul_cancel ne
    have hz : (a^2+b^2-1)*(1+q^2)*(1+q^2)=0 := by
      calc
        _ = (a*(1+q^2))^2 + (b*(1+q^2))^2 - (1+q^2)^2 := by grind
        _ = 0 := by rw [ha,hb,eq]; grind
    have h₁ := (Rat.mul_eq_zero.mp hz).resolve_right ne
    have h₂ := (Rat.mul_eq_zero.mp h₁).resolve_right ne
    change a^2+b^2=1
    grind

def turn (g : Rotation) (p : Rat × Rat) : Rat × Rat :=
  (g.a*p.1+g.b*p.2,g.a*p.2-g.b*p.1)

def energyTwice (p : Rat × Rat) := p.1^2+p.2^2

def integrateSteps (p : Rat × Rat) : List Rat → Rat × Rat
  | [] => p
  | q :: qs => integrateSteps (turn (midpoint q) p) qs

theorem turnEnergy (g : Rotation) (p : Rat × Rat) :
    energyTwice (turn g p) = energyTwice p :=
  rotationPreservesEnergy g.a g.b p.1 p.2 g.norm

/-- Energy is conserved even if the rational time step changes at every iteration. -/
theorem midpointEnergy (p : Rat × Rat) (steps : List Rat) :
    energyTwice (integrateSteps p steps) = energyTwice p := by
  induction steps generalizing p with
  | nil => rfl
  | cons q qs ih => rw [integrateSteps, ih, turnEnergy]

theorem integrateAppend (p : Rat × Rat) (xs ys : List Rat) :
    integrateSteps p (xs ++ ys) = integrateSteps (integrateSteps p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons q qs ih => exact ih (turn (midpoint q) p)

theorem turnDistance (g : Rotation) (p q : Rat × Rat) :
    energyTwice ((turn g p).1-(turn g q).1, (turn g p).2-(turn g q).2) =
      energyTwice (p.1-q.1,p.2-q.2) := by
  have eq : ((turn g p).1-(turn g q).1, (turn g p).2-(turn g q).2) =
      turn g (p.1-q.1,p.2-q.2) := by
    apply Prod.ext <;> simp only [turn] <;> grind
  rw [eq, turnEnergy]

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter15
