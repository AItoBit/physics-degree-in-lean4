import Std

/-! # Classical Gases -/

namespace PhysicsDegree.YearFour.StatisticalPhysics.Chapter02

/-- The ideal gas pressure-volume product is unchanged at fixed N and T. -/
theorem isothermal (p v q w n k t : Rat)
    (h : p*v = n*k*t) (h' : q*w = n*k*t) : p*v = q*w := h.trans h'.symm

/-- Equipartition and the ideal gas law fix the translational energy. -/
theorem gasEnergy (p v n k t u : Rat)
    (gas : p*v = n*k*t) (equipartition : 2*u = 3*(n*k*t)) :
    2*u = 3*(p*v) := by rw [gas, equipartition]

end PhysicsDegree.YearFour.StatisticalPhysics.Chapter02
