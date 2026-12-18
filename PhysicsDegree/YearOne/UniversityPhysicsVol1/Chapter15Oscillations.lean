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

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter15
