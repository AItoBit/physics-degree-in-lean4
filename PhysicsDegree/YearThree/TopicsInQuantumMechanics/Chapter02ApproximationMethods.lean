import Std

/-! # Approximation Methods -/

namespace PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter02

/-- In a first-order energy model, symmetric perturbations cancel the linear correction. -/
theorem symmetricPerturbation (energy shift coupling : Rat) :
    (energy+coupling*shift) + (energy+(-coupling)*shift) = 2*energy := by grind

end PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter02
