import Std

/-! # Nuclear Physics -/

namespace PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter10

/-- Mass defect energy for a proton-neutron bound state. -/
theorem bindingEnergy (p n m c : Rat) :
    p*c^2+n*c^2-m*c^2=(p+n-m)*c^2 := by grind

/-- With conserved constituent rest energy, reaction energy equals the increase in binding energy. (Topic reference, chapter PDF p. 1.) -/
theorem reactionEnergy (a b c d k : Rat) :
    (k-c-d)-(k-a-b)=a+b-c-d := by grind

end PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter10
