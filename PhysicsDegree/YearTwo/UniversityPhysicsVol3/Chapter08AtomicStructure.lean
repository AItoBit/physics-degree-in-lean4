import Std

/-! # Atomic Structure -/

namespace PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter08

/-- A two-step radiative cascade releases the total level difference. -/
theorem cascadeEnergy (a b c : Rat) :
    (a-b)+(b-c)=a-c := by grind

/-- Hydrogenic energies obey the cleared transition formula with squared quantum numbers a and b. (Topic reference, chapter PDF p. 1.) -/
theorem hydrogenGap (r a b x y : Rat) :
    a*x= -r → b*y= -r → a*b*(y-x)=r*(b-a) := by grind

end PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter08
