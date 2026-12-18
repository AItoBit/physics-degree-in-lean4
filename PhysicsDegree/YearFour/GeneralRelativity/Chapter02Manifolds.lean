import Std

/-! # Manifolds -/

namespace PhysicsDegree.YearFour.GeneralRelativity.Chapter02

/-- Chart transitions compose at a point in the triple overlap. -/
theorem transitionComposition {M A B C : Type} (a : A → M) (b : M → B)
    (binv : B → M) (c : M → C) (x : A) (h : binv (b (a x)) = a x) :
    c (binv (b (a x))) = c (a x) := congrArg c h

end PhysicsDegree.YearFour.GeneralRelativity.Chapter02
