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

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter11
