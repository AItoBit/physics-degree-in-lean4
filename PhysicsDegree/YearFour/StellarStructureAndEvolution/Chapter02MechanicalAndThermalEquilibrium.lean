import Std

/-! # Mechanical and Thermal Equilibrium -/

namespace PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter02

/-- Hydrostatic balance with inverse-square gravity, with the denominator cleared. -/
theorem hydrostaticBalance (gradient density g r gravityConstant mass : Rat)
    (h : gradient = -density*g) (hg : g*r^2 = gravityConstant*mass) :
    gradient*r^2 = -density*(gravityConstant*mass) := by
  rw [h, Rat.mul_assoc, hg]

end PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter02
