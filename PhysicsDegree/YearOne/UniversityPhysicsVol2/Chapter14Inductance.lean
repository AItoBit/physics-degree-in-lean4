import Std

/-! # Inductance -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter14

/-- Doubling current quadruples the stored magnetic energy. -/
theorem inductorEnergy (l i : Rat) :
    l*(2*i)^2=4*(l*i^2) := by grind

/-- Reversing one winding current changes the doubled energy by four times the mutual term. -/
theorem mutualEnergy (a b m x y : Rat)
    : (a*x^2+b*y^2+2*m*x*y)-(a*x^2+b*y^2-2*m*x*y)=4*m*x*y := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter14
