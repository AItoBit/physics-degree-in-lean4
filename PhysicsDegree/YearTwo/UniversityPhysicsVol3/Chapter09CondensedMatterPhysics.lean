import Std

/-! # Condensed Matter Physics -/

namespace PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter09

/-- Two adjacent lattice translations compose to a lattice translation in integer units. -/
theorem latticeTranslation :
    ∀ (x n m a : Int), (x+n*a)+m*a=x+(n+m)*a := by grind

end PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter09
