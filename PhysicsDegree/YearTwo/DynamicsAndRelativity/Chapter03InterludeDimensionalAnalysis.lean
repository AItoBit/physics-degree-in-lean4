import Std

/-! # Interlude Dimensional Analysis -/

namespace PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter03

/-- Length exponents in mass times acceleration and kinetic energy differ by one. -/
theorem lengthExponent :
    ∀ (m l t : Int), m+2*(l-t) = (m+l-2*t)+l := by omega

/-- Matching length and time exponents fixes the powers for the square of a pendulum period. (Topic reference, chapter PDF p. 1.) -/
theorem pendulumExponents :
    ∀ a b : Int, a+b=0 → -2*b=2 → a=1 ∧ b= -1 := by omega

end PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter03
