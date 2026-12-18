import Std

/-! # Condensed Matter Physics -/

namespace PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter09

/-- Two adjacent lattice translations compose to a lattice translation in integer units. -/
theorem latticeTranslation :
    ∀ (x n m a : Int), (x+n*a)+m*a=x+(n+m)*a := by grind

/-- Energy of an excited electron and hole includes the band gap and both excess energies. (Topic reference, chapter PDF p. 1.) -/
theorem bandGap (c v p h : Rat) :
    (c+p)-(v-h)=(c-v)+p+h := by grind

end PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter09
