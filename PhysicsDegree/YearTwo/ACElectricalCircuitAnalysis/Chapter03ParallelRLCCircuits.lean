import Std

/-! # Parallel RLC Circuits -/

namespace PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter03

/-- Opposite branch susceptances cancel in parallel. -/
theorem parallelCancellation (g b : Rat) :
    g + b + (-b) = g := by grind

/-- An inverse phasor gives unit product of squared magnitudes. (Topic reference, chapter PDF p. 2.) -/
theorem reciprocalAdmittance (r x g b : Rat) :
    r*g-x*b=1 → r*b+x*g=0 → (r^2+x^2)*(g^2+b^2)=1 := by grind

end PhysicsDegree.YearTwo.ACElectricalCircuitAnalysis.Chapter03
