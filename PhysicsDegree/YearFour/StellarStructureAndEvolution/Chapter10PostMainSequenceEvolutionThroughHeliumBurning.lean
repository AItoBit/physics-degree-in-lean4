import Std

/-! # Post Main Sequence Evolution Through Helium Burning -/

namespace PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter10

/-- The triple-alpha reaction conserves baryon number for any batch size. -/
theorem tripleAlpha (reactions : Nat) : 4*(3*reactions) = 12*reactions := by omega

end PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter10
