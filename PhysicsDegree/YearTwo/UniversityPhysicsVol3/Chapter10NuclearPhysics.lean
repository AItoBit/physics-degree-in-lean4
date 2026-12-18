import Std

/-! # Nuclear Physics -/

namespace PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter10

/-- Mass defect energy for a proton-neutron bound state. -/
theorem bindingEnergy (p n m c : Rat) :
    p*c^2+n*c^2-m*c^2=(p+n-m)*c^2 := by grind

/-- With conserved constituent rest energy, reaction energy equals the increase in binding energy. (Topic reference, chapter PDF p. 1.) -/
theorem reactionEnergy (a b c d k : Rat) :
    (k-c-d)-(k-a-b)=a+b-c-d := by grind

/-- Expected population in a discrete decay model with survival fraction p. -/
def remaining (p population : Rat) : Nat → Rat
  | 0 => population
  | n+1 => remaining p population n * p

def decays (p population : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => decays p population n + remaining p population n * (1-p)

theorem decayLaw (p population : Rat) (n : Nat) :
    remaining p population n = population*p^n := by
  induction n with
  | zero => simp [remaining]
  | succ n ih =>
    rw [remaining, ih, Rat.pow_succ]
    grind

theorem populationBalance (p population : Rat) (n : Nat) :
    remaining p population n + decays p population n = population := by
  induction n with
  | zero => simp [remaining, decays]
  | succ n ih =>
    rw [remaining, decays]
    grind

theorem cumulativeDecays (p population : Rat) (n : Nat) :
    decays p population n = population*(1-p^n) := by
  have hb := populationBalance p population n
  rw [decayLaw] at hb
  grind

theorem restartDecay (p population : Rat) (m n : Nat) :
    remaining p population (m+n) = remaining p (remaining p population m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, remaining, ih, remaining p (remaining p population m) (n+1)]

theorem decayInWindow (p population : Rat) (m n : Nat) :
    decays p population (m+n) - decays p population m =
      decays p (remaining p population m) n := by
  have ht := populationBalance p population (m+n)
  have hm := populationBalance p population m
  have hn := populationBalance p (remaining p population m) n
  rw [restartDecay] at ht
  grind

theorem halfLife (p population : Rat) (period : Nat)
    (hp : 2*p^period=1) (m : Nat) :
    2*remaining p population (m+period) = remaining p population m := by
  rw [restartDecay, decayLaw p (remaining p population m)]
  grind

theorem repeatedHalfLives (p population : Rat) (period : Nat)
    (hp : 2*p^period=1) (k : Nat) :
    2^k * remaining p population (period*k) = population := by
  induction k with
  | zero => simp [remaining]
  | succ k ih =>
    rw [Nat.mul_succ, Rat.pow_succ]
    have hh := halfLife p population period hp (period*k)
    calc
      _ = 2^k*(2*remaining p population (period*k+period)) := by grind
      _ = _ := by rw [hh, ih]

end PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter10
