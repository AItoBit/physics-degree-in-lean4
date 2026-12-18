import Std

/-! # Electrodynamics -/

namespace PhysicsDegree.YearTwo.Electromagnetism.Chapter04

/-- Signed flux changes telescope in the integrated induction law. -/
theorem inducedImpulse (a b c : Rat) :
    -(b-a)-(c-b)=-(c-a) := by grind

/-- Two adjacent volume balances cancel the shared current. (Topic reference, chapter PDF p. 15.) -/
theorem chargeBalance (a b i j k : Rat) :
    a=i-j → b=j-k → a+b=i-k := by grind

/-- Integrated currents across successive faces of a chain of control volumes.
Each cell has one incoming and one outgoing face. -/
def netAccumulation (incoming : Rat) : List Rat → Rat
  | [] => 0
  | out::rest => (incoming-out) + netAccumulation out rest

def finalCurrent (incoming : Rat) : List Rat → Rat
  | [] => incoming
  | out::rest => finalCurrent out rest

theorem globalContinuity (incoming : Rat) (faces : List Rat) :
    netAccumulation incoming faces = incoming - finalCurrent incoming faces := by
  induction faces generalizing incoming with
  | nil => simp only [netAccumulation, finalCurrent]; grind
  | cons out rest ih =>
    rw [netAccumulation, finalCurrent, ih]
    grind

theorem splitVolumes (incoming : Rat) (a b : List Rat) :
    netAccumulation incoming (a ++ b) =
      netAccumulation incoming a + netAccumulation (finalCurrent incoming a) b := by
  induction a generalizing incoming with
  | nil => simp only [List.nil_append, netAccumulation, finalCurrent]; grind
  | cons x xs ih =>
    simp only [List.cons_append, netAccumulation, finalCurrent, ih]
    grind

theorem closedVolume (incoming : Rat) (faces : List Rat)
    (h : finalCurrent incoming faces = incoming) :
    netAccumulation incoming faces = 0 := by
  rw [globalContinuity, h]
  grind

/-- Interior changes do not affect total charge when the boundary is fixed. -/
theorem equalBoundaryData (incoming : Rat) (a b : List Rat)
    (h : finalCurrent incoming a = finalCurrent incoming b) :
    netAccumulation incoming a = netAccumulation incoming b := by
  rw [globalContinuity, globalContinuity, h]

theorem commonOffset (incoming c : Rat) (faces : List Rat) :
    netAccumulation (incoming+c) (faces.map (fun x => x+c)) =
      netAccumulation incoming faces := by
  induction faces generalizing incoming with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, netAccumulation, ih]
    grind

end PhysicsDegree.YearTwo.Electromagnetism.Chapter04
