import Std

/-! # Motion Along a Straight Line -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter03

/-- Eliminating elapsed time gives the squared-speed law for constant acceleration. -/
theorem constantAcceleration (u v a t s : Rat) (hv : v=u+a*t) (hs : 2*s=2*u*t+a*t^2) : v^2=u^2+2*a*s := by grind

/-- Displacement equals time times the average of initial and final speed components. -/
theorem meanVelocity (u a t : Rat)
    : 2*u*t+a*t^2=(u+(u+a*t))*t := by grind

/-- Section 3.4. Store twice the position to keep the update polynomial.
    The second coordinate is velocity. -/
def advance (a t : Rat) (state : Rat × Rat) : Rat × Rat :=
  (state.1 + 2*state.2*t + a*t^2, state.2 + a*t)

theorem advanceComposition (a s t : Rat) (state : Rat × Rat) :
    advance a t (advance a s state) = advance a (s+t) state := by
  apply Prod.ext <;> simp only [advance] <;> grind

theorem reverseMotion (a t : Rat) (state : Rat × Rat) :
    advance a (-t) (advance a t state) = state := by
  rw [advanceComposition]
  apply Prod.ext <;> simp only [advance] <;> grind

/-- The squared velocity minus twice acceleration times position is conserved. -/
theorem kinematicInvariant (a t : Rat) (state : Rat × Rat) :
    (advance a t state).2^2 - a*(advance a t state).1 =
      state.2^2 - a*state.1 := by
  simp only [advance]
  grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter03
