import Std

/-! # Markov Chains -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter11

/-- A two-state stochastic transition preserves normalized mass. -/
theorem markovMass (x p q : Rat) :
    (x*p+(1-x)*q)+(x*(1-p)+(1-x)*(1-q))=1 := by grind

/-- Distribution after n steps of a fixed two-state chain, stored as both masses. -/
def evolve (p q : Rat) (start : Rat × Rat) : Nat → Rat × Rat
  | 0 => start
  | n+1 =>
    let (a,b) := evolve p q start n
    (a*p + b*q, a*(1-p) + b*(1-q))

theorem totalMass (p q : Rat) (start : Rat × Rat) (n : Nat) :
    (evolve p q start n).1 + (evolve p q start n).2 = start.1 + start.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [evolve]
    simp only
    grind

/-- Unnormalized stationary weights for a two-state chain with off-diagonal entries p and q. (Topic reference, chapter PDF p. 2.) -/
theorem stationaryWeights (p q : Rat) :
    q*(1-p)+p*q=q ∧ q*p+p*(1-q)=p := by grind

/-- Definition 11.6, chapter PDF p. 31. A stationary distribution remains
    unchanged at every time, including step zero. -/
theorem stationaryAtAllTimes (p q x y : Rat)
    (hx : x*p+y*q=x) (hy : x*(1-p)+y*(1-q)=y) (n : Nat) :
    evolve p q (x,y) n = (x,y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [evolve, ih]
    simp only [hx, hy]

/-- Difference from a stationary first coordinate evolves geometrically. -/
theorem stationaryDeviation (p q x y z : Rat) (hs : x*p+y*q=x)
    (n : Nat) :
    (evolve p q (z,x+y-z) n).1 - x = (p-q)^n*(z-x) := by
  induction n with
  | zero => simp [evolve]
  | succ n ih =>
    have hm := totalMass p q (z,x+y-z) n
    simp only at hm
    rw [evolve, Rat.pow_succ]
    simp only
    calc
      _ = ((evolve p q (z,x+y-z) n).1 - x)*(p-q) := by grind
      _ = _ := by rw [ih]; grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter11
