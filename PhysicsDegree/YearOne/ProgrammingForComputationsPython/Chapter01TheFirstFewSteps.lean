import Std

/-! # The First Few Steps -/

namespace PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter01

/-- A vertical launch returns to its initial height when gravity times time equals twice the launch speed. -/
theorem ballHeight (v g t : Rat) (h : g*t=2*v) : 2*v*t-g*t^2=0 := by grind

/-- Completing the square relates the launch energy to height at time t. -/
theorem apexGain (g v t : Rat)
    : g*(2*v*t-g*t^2)+(v-g*t)^2=v^2 := by grind

end PhysicsDegree.YearOne.ProgrammingForComputationsPython.Chapter01
