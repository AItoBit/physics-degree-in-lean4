import Std

/-! # Post Main Sequence Evolution Through Helium Burning -/

namespace PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter10

/-- The triple-alpha reaction conserves baryon number for any batch size. -/
theorem tripleAlpha (reactions : Nat) : 4*(3*reactions) = 12*reactions := by omega

/-- Triple-alpha burning followed by one alpha capture on each carbon
nucleus conserves baryon number through oxygen formation. -/
theorem oxygenProduction (carbon oxygen : Nat) :
    4*(3*(carbon+oxygen)+oxygen) = 12*carbon+16*oxygen := by omega

end PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter10
