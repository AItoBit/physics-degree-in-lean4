import Std

/-! # Frequency Limits -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter17

/-- Adjacent bandwidths add when the upper and lower cutoffs meet. -/
theorem bandwidth (low mid high : Rat) :
    (mid-low)+(high-mid)=high-low := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter17
