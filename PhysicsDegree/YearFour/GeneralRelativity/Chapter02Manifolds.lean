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

/-! ## Coordinate changes on a fixed common overlap

Here M is the overlap itself and each coordinate type is the image
of that overlap. Smoothness is independent of the following inverse laws. -/

structure Coordinates (M A : Type) where
  readPoint : M → A
  recover : A → M
  pointLaw : ∀ p, recover (readPoint p) = p
  coordinateLaw : ∀ x, readPoint (recover x) = x

variable {M A B C : Type}

def transition (u : Coordinates M A) (v : Coordinates M B) (x : A) : B :=
  v.readPoint (u.recover x)

/-- Conversion of the coordinates of a specified point. -/
theorem transitionPoint (u : Coordinates M A) (v : Coordinates M B) (p : M) :
    transition u v (u.readPoint p) = v.readPoint p := by
  unfold transition
  rw [u.pointLaw]

/-- Changing coordinates preserves the underlying point. -/
theorem recoverTransition (u : Coordinates M A) (v : Coordinates M B) (x : A) :
    v.recover (transition u v x) = u.recover x :=
  v.pointLaw _

/-- An unchanged chart induces the identity map on its image. -/
theorem selfTransition (u : Coordinates M A) (x : A) : transition u u x = x :=
  u.coordinateLaw x

/-- A change through any intermediate chart agrees with the direct map. -/
theorem cocycle (u : Coordinates M A) (v : Coordinates M B)
    (w : Coordinates M C) (x : A) :
    transition v w (transition u v x) = transition u w x := by
  unfold transition
  rw [v.pointLaw]

/-- Swapping the two charts gives the inverse coordinate map. -/
theorem roundTrip (u : Coordinates M A) (v : Coordinates M B) (x : A) :
    transition v u (transition u v x) = x := by
  rw [cocycle, selfTransition]

/-- The transition map is bijective on the common overlap. -/
theorem transitionBijective (u : Coordinates M A) (v : Coordinates M B) :
    Function.Injective (transition u v) ∧ (∀ y, ∃ x, transition u v x = y) := by
  constructor
  · intro x y h
    have eq := congrArg (transition v u) h
    rw [roundTrip, roundTrip] at eq
    exact eq
  · intro y
    exact ⟨transition v u y, roundTrip v u y⟩

/-- A scalar field represented in local coordinates. -/
def scalarIn (u : Coordinates M A) (f : M → Rat) (x : A) : Rat :=
  f (u.recover x)

/-- Scalar values are independent of the coordinates used to evaluate them. -/
theorem scalarInvariant (u : Coordinates M A) (v : Coordinates M B)
    (f : M → Rat) (x : A) :
    scalarIn v f (transition u v x) = scalarIn u f x := by
  unfold scalarIn
  rw [recoverTransition]

/-- Coordinate expressions agreeing under transition define one scalar field. -/
theorem compatibleScalars (u : Coordinates M A) (v : Coordinates M B)
    (f : A → Rat) (g : B → Rat) (agree : ∀ x, g (transition u v x) = f x) :
    ∃ field : M → Rat, scalarIn u field = f ∧ scalarIn v field = g := by
  refine ⟨fun p => g (v.readPoint p), ?_, ?_⟩
  · funext x
    exact agree x
  · funext y
    change g (v.readPoint (v.recover y)) = g y
    rw [v.coordinateLaw]

end PhysicsDegree.YearFour.GeneralRelativity.Chapter02
