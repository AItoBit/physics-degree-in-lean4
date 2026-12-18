import Std

/-! # Newtons Laws of Motion -/

namespace PhysicsDegree.YearThree.ClassicalDynamics.Chapter01

/-- Equal and opposite internal forces leave the total momentum unchanged. -/
theorem internalImpulse (p q force dt : Rat) :
    (p + force*dt) + (q - force*dt) = p + q := by grind

/-- Central impulses leave the planar angular momentum unchanged
(momentum notation, chapter PDF p. 2). -/
theorem centralImpulse (x y px py k : Rat) :
    x*(py+k*y)-y*(px+k*x) = x*py-y*px := by grind

/-- Position and canonical momentum of a particle in the plane. -/
structure PhasePoint where
  x : Rat
  y : Rat
  px : Rat
  py : Rat

def angularMomentum (s : PhasePoint) : Rat := s.x*s.py - s.y*s.px

/-- During free drift the coefficient is elapsed time divided by mass. -/
def drift (d : Rat) (s : PhasePoint) : PhasePoint :=
  { s with x := s.x + d*s.px, y := s.y + d*s.py }

/-- Radial impulse with signed strength k. -/
def kick (k : Rat) (s : PhasePoint) : PhasePoint :=
  { s with px := s.px + k*s.x, py := s.py + k*s.y }

def leapfrog (halfDrift : Rat) (strength : PhasePoint → Rat) (s : PhasePoint) :
    PhasePoint :=
  let mid := drift halfDrift s
  drift halfDrift (kick (strength mid) mid)

def trajectory (h : Rat) (force : PhasePoint → Rat) (initial : PhasePoint) :
    Nat → PhasePoint
  | 0 => initial
  | n+1 => leapfrog h force (trajectory h force initial n)

theorem driftConserves (d : Rat) (s : PhasePoint) :
    angularMomentum (drift d s) = angularMomentum s := by
  simp only [drift, angularMomentum]
  grind

theorem kickConserves (k : Rat) (s : PhasePoint) :
    angularMomentum (kick k s) = angularMomentum s :=
  centralImpulse s.x s.y s.px s.py k

theorem leapfrogConserves (h : Rat) (f : PhasePoint → Rat) (s : PhasePoint) :
    angularMomentum (leapfrog h f s) = angularMomentum s := by
  simp only [leapfrog, driftConserves, kickConserves]

/-- Exact angular momentum conservation for any number of steps,
including state-dependent radial kicks. -/
theorem trajectoryConserves (h : Rat) (f : PhasePoint → Rat)
    (initial : PhasePoint) (n : Nat) :
    angularMomentum (trajectory h f initial n) = angularMomentum initial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [trajectory, leapfrogConserves, ih]

theorem undoDrift (d : Rat) (s : PhasePoint) : drift (-d) (drift d s) = s := by
  cases s
  simp only [drift, PhasePoint.mk.injEq]
  grind

theorem undoKick (k : Rat) (s : PhasePoint) : kick (-k) (kick k s) = s := by
  cases s
  simp only [kick, PhasePoint.mk.injEq]
  grind

/-- If the kick strength depends only on position, negating both time
and impulse reverses a whole integration step. -/
theorem reverseLeapfrog (h : Rat) (f : Rat → Rat → Rat) (s : PhasePoint) :
    leapfrog (-h) (fun z => -(f z.x z.y))
      (leapfrog h (fun z => f z.x z.y) s) = s := by
  simp only [leapfrog, undoDrift]
  change drift (-h)
    (kick (-(f (drift h s).x (drift h s).y))
      (kick (f (drift h s).x (drift h s).y) (drift h s))) = s
  rw [undoKick, undoDrift]

theorem trajectoryAdd (h : Rat) (f : PhasePoint → Rat) (s : PhasePoint)
    (n m : Nat) : trajectory h f s (n+m) = trajectory h f (trajectory h f s n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ, trajectory, ih, trajectory h f _ (m+1)]

end PhysicsDegree.YearThree.ClassicalDynamics.Chapter01
