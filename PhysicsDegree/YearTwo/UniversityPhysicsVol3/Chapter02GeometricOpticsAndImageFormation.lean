import Std

/-! # Geometric Optics and Image Formation -/

namespace PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter02

/-- Object and image at twice the focal length satisfy the cleared thin-lens equation. -/
theorem symmetricImaging (f : Rat) :
    (2*f)*(2*f)=f*(2*f+2*f) := by grind

/-- The cleared thin-lens equation yields Newton's conjugate-distance formula. (Topic reference, chapter PDF p. 1.) -/
theorem newtonLens (f u v : Rat) :
    u*v=f*(u+v) → (u-f)*(v-f)=f^2 := by grind

end PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter02
