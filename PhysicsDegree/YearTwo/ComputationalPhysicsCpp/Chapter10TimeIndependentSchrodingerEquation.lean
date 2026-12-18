import Std

/-! # Time Independent Schrodinger Equation -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter10

/-- Rearrange the centered stationary wave equation into a shooting step. -/
theorem shootingStep (l u r k : Rat) :
    (r-2*u+l=k*u) → r=(2+k)*u-l := by grind

/-- Two solutions of a common centered shooting recurrence preserve their determinant. (Topic reference, chapter PDF p. 1.) -/
theorem discreteWronskian (a b c d k : Rat) :
    b*(k*d-c)-d*(k*b-a)=a*d-b*c := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter10
