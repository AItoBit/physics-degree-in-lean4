import Std

/-! # Non Inertial Frames -/

namespace PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter06

/-- The planar Coriolis force does no instantaneous work. -/
theorem coriolisPower (m w x y : Rat) :
    x*(2*m*w*y)+y*(-2*m*w*x)=0 := by grind

/-- The transverse gradient of the centrifugal potential contributes no axial torque. (Topic reference, chapter PDF p. 3.) -/
theorem centrifugalPotential (w x y : Rat) :
    x*(w^2*y)-y*(w^2*x)=0 := by grind

end PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter06
