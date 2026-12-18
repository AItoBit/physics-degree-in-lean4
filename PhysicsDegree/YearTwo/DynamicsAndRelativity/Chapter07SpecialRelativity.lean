import Std

/-! # Special Relativity -/

namespace PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter07

/-- Factorization of the interval under an unnormalized boost in units with light speed one. -/
theorem boostFactor (t x v : Rat) :
    (t-v*x)^2-(x-v*t)^2=(1-v^2)*(t^2-x^2) := by grind

/-- The normalized Lorentz boost preserves the spacetime interval. (Topic reference, chapter PDF p. 2.) -/
theorem lorentzInterval (g v x t : Rat) :
    g^2*(1-v^2)=1 → (g*(t-v*x))^2-(g*(x-v*t))^2=t^2-x^2 := by grind

end PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter07
