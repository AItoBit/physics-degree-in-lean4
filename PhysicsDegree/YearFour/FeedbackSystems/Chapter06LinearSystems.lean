import Std

/-! # Linear Systems -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter06

/-- Superposition for a scalar linear state update with input. -/
theorem superposition (a b x y u v : Rat) :
    a * (x + y) + b * (u + v) = (a*x + b*u) + (a*y + b*v) := by grind

/-- Two steps of a linear scalar system separate the initial-state
response from the two input samples. -/
theorem twoStepResponse (a b x u v : Rat) :
    a*(a*x+b*u)+b*v = a^2*x + b*(a*u+v) := by grind

/-! ## Discrete scalar state trajectories

Each time index denotes the state before reading that input sample.
The input includes the actuator gain. -/

/-- State of the discrete plant at a finite horizon. -/
def response (a x : Rat) (u : Nat → Rat) : Nat → Rat
  | 0 => x
  | n+1 => a * response a x u n + u n

/-- Recurrence specifications determine the entire trajectory. -/
theorem responseUnique (a x : Rat) (u y : Nat → Rat)
    (start : y 0 = x) (step : ∀ n, y (n+1) = a*y n + u n) :
    ∀ n, y n = response a x u n := by
  intro n
  induction n with
  | zero => exact start
  | succ n ih => rw [step, ih, response]

/-- At time n all earlier samples suffice to reconstruct the state. -/
theorem responseCausal (a x : Rat) (u v : Nat → Rat) (n : Nat)
    (agree : ∀ j, j < n → u j = v j) :
    response a x u n = response a x v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih (fun j hj => agree j (by omega))
    rw [response, response a x v, prev, agree n (by omega)]

/-- Superposition holds simultaneously for initial states and inputs. -/
theorem responseAdd (a x y : Rat) (u v : Nat → Rat) (n : Nat) :
    response a (x+y) (fun j => u j + v j) n =
    response a x u n + response a y v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [response, response a x u, response a y v, ih]
    grind

/-- Homogeneity of input and initial state at any fixed horizon. -/
theorem responseScale (a x k : Rat) (u : Nat → Rat) (n : Nat) :
    response a (k*x) (fun j => k*u j) n = k * response a x u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [response, response a x u, ih]
    grind

/-- The state at a cut time is sufficient to restart the trajectory. -/
theorem responseRestart (a x : Rat) (u : Nat → Rat) (m n : Nat) :
    response a x u (m+n) =
    response a (response a x u m) (fun j => u (m+j)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, response, ih, response a (response a x u m)]

/-- The same forcing cancels from the difference of two trajectories. -/
theorem initialStateInfluence (a x y : Rat) (u : Nat → Rat) (n : Nat) :
    response a x u n - response a y u n = a^n * (x-y) := by
  induction n with
  | zero => simp [response]
  | succ n ih =>
    calc
      _ = a * (response a x u n - response a y u n) := by
        rw [response, response a y u]; grind
      _ = _ := by rw [ih, Rat.pow_succ]; grind

/-- Split the response into an autonomous term and a zero-state term. -/
theorem responseSplit (a x : Rat) (u : Nat → Rat) (n : Nat) :
    response a x u n = a^n*x + response a 0 u n := by
  have h := initialStateInfluence a x 0 u n
  grind

/-- A zero pole erases any uncertainty about the initial state in one step. -/
theorem zeroPoleMemory (x y : Rat) (u : Nat → Rat) (n : Nat) :
    response 0 x u (n+1) = response 0 y u (n+1) := by
  simp [response]

end PhysicsDegree.YearFour.FeedbackSystems.Chapter06
