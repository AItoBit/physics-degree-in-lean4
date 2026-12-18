import Std

/-! # Junior Lab Preliminary Experiments -/

namespace PhysicsDegree.YearTwo.MITJuniorLabIntroduction.Lab01

/-- Subtracting photoelectric energy balances eliminates the common work function. -/
theorem photoelectricDifference (h f g w : Rat) :
    ((h*f-w)-(h*g-w))=h*(f-g) := by grind

/-- Eliminating the common slope and intercept from three photoelectric measurements tests linearity. (Topic reference, chapter PDF p. 1.) -/
theorem slopeConsistency (h f g k w : Rat) :
    ((h*f-w)-(h*g-w))*(g-k)=((h*g-w)-(h*k-w))*(f-g) := by grind

/-- A measurement records frequency and stopping energy in compatible units. -/
structure Reading where
  frequency : Rat
  energy : Rat

def fits (h work : Rat) (r : Reading) : Prop :=
  r.energy = h*r.frequency-work

def residual (h work : Rat) (r : Reading) : Rat :=
  r.energy-(h*r.frequency-work)

theorem exactReading (h work : Rat) (r : Reading) :
    fits h work r ↔ residual h work r = 0 := by
  unfold fits residual
  grind

/-- Two distinct frequencies determine the slope and work function uniquely. -/
theorem uniqueCalibration (r s : Reading) (h w k v : Rat)
    (hr : fits h w r) (hs : fits h w s)
    (kr : fits k v r) (ks : fits k v s)
    (sep : r.frequency ≠ s.frequency) : h=k ∧ w=v := by
  unfold fits at *
  have hp : (h-k)*(r.frequency-s.frequency)=0 := by grind
  have he : h=k := by grind
  grind

def residualSum (h w : Rat) : List Reading → Rat
  | [] => 0
  | r::rs => residual h w r + residualSum h w rs

def squaredError (h w : Rat) : List Reading → Rat
  | [] => 0
  | r::rs => (residual h w r)^2 + squaredError h w rs

theorem perfectFit (h w : Rat) (rs : List Reading)
    (good : ∀ r ∈ rs, fits h w r) : squaredError h w rs = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hzero := (exactReading h w r).mp (good r (by simp))
    have ht := ih (fun s hs => good s (by simp [hs]))
    rw [squaredError, hzero, ht]
    grind

theorem shiftedResidual (h w d : Rat) (r : Reading) :
    residual h (w+d) r = residual h w r + d := by
  unfold residual
  grind

/-- Exact error change when varying the intercept with fixed slope. -/
theorem interceptVariation (h w d : Rat) (rs : List Reading) :
    squaredError h (w+d) rs =
      squaredError h w rs + 2*d*residualSum h w rs + rs.length*d^2 := by
  induction rs with
  | nil => simp [squaredError, residualSum]; grind
  | cons r rs ih =>
    simp only [squaredError, shiftedResidual, ih, residualSum, List.length_cons]
    grind

theorem interceptPenalty (h w d : Rat) (rs : List Reading)
    (hzero : residualSum h w rs = 0) :
    squaredError h (w+d) rs - squaredError h w rs = rs.length*d^2 := by
  rw [interceptVariation, hzero]
  grind

end PhysicsDegree.YearTwo.MITJuniorLabIntroduction.Lab01
