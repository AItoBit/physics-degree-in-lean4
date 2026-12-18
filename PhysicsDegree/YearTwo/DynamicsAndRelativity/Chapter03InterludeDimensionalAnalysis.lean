import Std

/-! # Interlude Dimensional Analysis -/

namespace PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter03

/-- Length exponents in mass times acceleration and kinetic energy differ by one. -/
theorem lengthExponent :
    ∀ (m l t : Int), m+2*(l-t) = (m+l-2*t)+l := by omega

end PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter03
