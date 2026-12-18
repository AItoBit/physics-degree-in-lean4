import Std

/-! # Classical Gases -/

namespace PhysicsDegree.YearFour.StatisticalPhysics.Chapter02

/-- The ideal gas pressure-volume product is unchanged at fixed N and T. -/
theorem isothermal (p v q w n k t : Rat)
    (h : p*v = n*k*t) (h' : q*w = n*k*t) : p*v = q*w := h.trans h'.symm

end PhysicsDegree.YearFour.StatisticalPhysics.Chapter02
