import Std

/-! # Static Equilibrium and Elasticity -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter12

/-- Shifting the pivot preserves torque when two forces balance. -/
theorem torqueOrigin (x y a f g : Rat) (h : f+g=0) : (x-a)*f+(y-a)*g=x*f+y*g := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter12
