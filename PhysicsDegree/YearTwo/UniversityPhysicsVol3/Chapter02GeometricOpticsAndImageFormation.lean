import Std

/-! # Geometric Optics and Image Formation -/

namespace PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter02

/-- Object and image at twice the focal length satisfy the cleared thin-lens equation. -/
theorem symmetricImaging (f : Rat) :
    (2*f)*(2*f)=f*(2*f+2*f) := by grind

end PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter02
