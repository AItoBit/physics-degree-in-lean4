import Std

/-! # Random Walks -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter12

/-- Linear functions satisfy the symmetric random walk harmonic equation. -/
theorem harmonicFunction (a b x : Rat) :
    (a*(x-1)+b)+(a*(x+1)+b)=2*(a*x+b) := by grind

/-- A geometric profile satisfies the interior gambler's ruin recurrence when p times its ratio equals q. (Topic reference, chapter PDF p. 16.) -/
theorem ruinRecurrence (p q r x : Rat) :
    p+q=1 → p*r=q → p*(x*r*r)+q*x=x*r := by grind

/-- Unnormalized expectation over all words of n fair left/right steps. -/
def pathSum (payoff : Rat → Rat) : Nat → Rat → Rat
  | 0, x => payoff x
  | n+1, x => pathSum payoff n (x-1) + pathSum payoff n (x+1)

theorem pathCount (n : Nat) (x : Rat) :
    pathSum (fun _ => 1) n x = 2^n := by
  induction n generalizing x with
  | zero => simp [pathSum]
  | succ n ih =>
    rw [pathSum, ih, ih, Rat.pow_succ]
    grind

theorem linearExpectation (f g : Rat → Rat) (a b : Rat) (n : Nat) (x : Rat) :
    pathSum (fun y => a*f y + b*g y) n x =
      a*pathSum f n x + b*pathSum g n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [pathSum, ih]
    grind

theorem harmonicExpectation (f : Rat → Rat)
    (hf : ∀ x, f (x-1)+f (x+1)=2*f x) (n : Nat) (x : Rat) :
    pathSum f n x = 2^n*f x := by
  induction n generalizing x with
  | zero => simp [pathSum]
  | succ n ih =>
    rw [pathSum, ih, ih, Rat.pow_succ]
    have h := hf x
    grind

theorem walkMean (n : Nat) (x : Rat) :
    pathSum (fun y => y) n x = 2^n*x :=
  harmonicExpectation (fun y => y) (by intro y; grind) n x

/-- Each fair step contributes exactly one to the normalized second moment. -/
theorem secondMoment (n : Nat) (x : Rat) :
    pathSum (fun y => y^2) n x = 2^n*(x^2 + (n : Rat)) := by
  induction n generalizing x with
  | zero => simp [pathSum]
  | succ n ih =>
    rw [pathSum, ih, ih, Rat.pow_succ]
    grind

theorem centeredMoment (n : Nat) (x : Rat) :
    pathSum (fun y => (y-x)^2) n x = 2^n*(n : Rat) := by
  have shift (k : Nat) (z : Rat) :
      pathSum (fun y => (y-x)^2) k z = pathSum (fun y => y^2) k (z-x) := by
    induction k generalizing z with
    | zero => rfl
    | succ k ih =>
      rw [pathSum, pathSum (fun y => y^2) (k+1), ih, ih]
      rw [show z-1-x = z-x-1 by grind, show z+1-x = z-x+1 by grind]
  rw [shift, secondMoment]
  grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter12
