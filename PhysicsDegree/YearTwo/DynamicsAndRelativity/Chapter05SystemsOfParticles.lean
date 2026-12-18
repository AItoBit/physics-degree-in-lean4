import Std

/-! # Systems of Particles -/

namespace PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter05

/-- Internal action and reaction leave the net external force. -/
theorem internalForces (f g h : Rat) :
    (f+h)+(g-h)=f+g := by grind

/-- The two-body kinetic energy splits into center-of-mass and relative terms after clearing total mass. (Topic reference, chapter PDF p. 1.) -/
theorem kineticDecomposition (m n u v : Rat) :
    (m+n)*(m*u^2+n*v^2)=(m*u+n*v)^2+m*n*(u-v)^2 := by grind

end PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter05
