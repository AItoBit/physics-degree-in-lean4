import Std

/-! # Manifolds -/

namespace PhysicsDegree.YearFour.GeneralRelativity.Chapter02

/-- Chart transitions compose at a point in the triple overlap. -/
theorem transitionComposition {M A B C : Type} (a : A → M) (b : M → B)
    (binv : B → M) (c : M → C) (x : A) (h : binv (b (a x)) = a x) :
    c (binv (b (a x))) = c (a x) := congrArg c h

/-- A chart with a left inverse separates points on its domain. -/
theorem chartInjective {M A : Type} (chart : M → A) (back : A → M)
    (h : ∀ x, back (chart x) = x) (x y : M) (eq : chart x = chart y) : x = y := by
  calc
    x = back (chart x) := (h x).symm
    _ = back (chart y) := congrArg back eq
    _ = y := h y

end PhysicsDegree.YearFour.GeneralRelativity.Chapter02
