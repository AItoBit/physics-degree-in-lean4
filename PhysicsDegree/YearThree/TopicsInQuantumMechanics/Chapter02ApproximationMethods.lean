import Std

/-! # Approximation Methods -/

namespace PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter02

/-- In a first-order energy model, symmetric perturbations cancel the linear correction. -/
theorem symmetricPerturbation (energy shift coupling : Rat) :
    (energy+coupling*shift) + (energy+(-coupling)*shift) = 2*energy := by grind

/-- Symmetric differences isolate the linear perturbation even with
a quadratic correction (chapter PDF p. 1). -/
theorem perturbationDifference (e a b g : Rat) :
    (e+a*g+b*g*g) - (e+a*(-g)+b*(-g)*(-g)) = 2*a*g := by grind

end PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter02
