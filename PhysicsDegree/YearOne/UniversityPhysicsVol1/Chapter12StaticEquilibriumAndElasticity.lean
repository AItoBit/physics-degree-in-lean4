import Std

/-! # Static Equilibrium and Elasticity -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter12

/-- Shifting the pivot preserves torque when two forces balance. -/
theorem torqueOrigin (x y a f g : Rat) (h : f+g=0) : (x-a)*f+(y-a)*g=x*f+y*g := by grind

/-- A supported beam in static equilibrium has the stated reaction moment. -/
theorem leverBalance (l r w x y f : Rat)
    (h : l*f=w*x+y*r) : (l-y)*f=w*(x-y) + y*(w+r-f) := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter12
