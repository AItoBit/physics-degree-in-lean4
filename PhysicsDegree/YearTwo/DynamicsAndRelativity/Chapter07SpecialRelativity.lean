import Std

/-! # Special Relativity -/

namespace PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter07

/-- Factorization of the interval under an unnormalized boost in units with light speed one. -/
theorem boostFactor (t x v : Rat) :
    (t-v*x)^2-(x-v*t)^2=(1-v^2)*(t^2-x^2) := by grind

/-- The normalized Lorentz boost preserves the spacetime interval. (Topic reference, chapter PDF p. 2.) -/
theorem lorentzInterval (g v x t : Rat) :
    g^2*(1-v^2)=1 → (g*(t-v*x))^2-(g*(x-v*t))^2=t^2-x^2 := by grind

/-- Each boost stores its Lorentz factor, velocity and normalization witness. -/
structure Boost where
  gamma : Rat
  speed : Rat
  normalized : gamma^2*(1-speed^2) = 1

def transform (b : Boost) (p : Rat × Rat) : Rat × Rat :=
  (b.gamma*(p.1-b.speed*p.2), b.gamma*(p.2-b.speed*p.1))

def interval (p : Rat × Rat) : Rat := p.1^2-p.2^2

def reverseBoost (b : Boost) : Boost where
  gamma := b.gamma
  speed := -b.speed
  normalized := by
    have hn := b.normalized
    grind

theorem preservesInterval (b : Boost) (p : Rat × Rat) :
    interval (transform b p) = interval p :=
  lorentzInterval b.gamma b.speed p.2 p.1 b.normalized

theorem undoBoost (b : Boost) (p : Rat × Rat) :
    transform (reverseBoost b) (transform b p) = p := by
  have hn := b.normalized
  apply Prod.ext <;> simp only [transform, reverseBoost] <;> grind

/-- Apply the head boost first and continue in the new frame. -/
def follow : List Boost → Rat × Rat → Rat × Rat
  | [], p => p
  | b::bs, p => follow bs (transform b p)

theorem followAppend (bs cs : List Boost) (p : Rat × Rat) :
    follow (bs ++ cs) p = follow cs (follow bs p) := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, follow, ih]

theorem invariantAlongPath (bs : List Boost) (p : Rat × Rat) :
    interval (follow bs p) = interval p := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => rw [follow, ih, preservesInterval]

def returnPath : List Boost → List Boost
  | [] => []
  | b::bs => returnPath bs ++ [reverseBoost b]

theorem roundTrip (bs : List Boost) (p : Rat × Rat) :
    follow (returnPath bs) (follow bs p) = p := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    rw [returnPath, followAppend]
    simp only [follow, ih]
    exact undoBoost b p

end PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter07
