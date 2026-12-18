import Std

/-! # Late Evolution of Low and Intermediate Mass Stars -/

namespace PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter11

/-- Shell burning transfers envelope mass into the core while wind removes mass. -/
theorem envelopeLoss (core envelope burnt wind : Rat) :
    (core+burnt) + (envelope-burnt-wind) = core+envelope-wind := by grind

/-- Repeated shell burning cancels from the total mass budget,
leaving only the accumulated winds. -/
theorem twoWindEpisodes (c e a b u v : Rat) :
    (c+a+b)+(e-a-u-b-v) = c+e-(u+v) := by grind

/-! ## A finite history of shell burning and mass loss

Masses are in integer units of a chosen mass resolution. Each episode
must fit within the envelope still available at its start. -/

structure Episode where
  burnt : Nat
  wind : Nat

def consumed : List Episode → Nat
  | [] => 0
  | e :: history => e.burnt + e.wind + consumed history

def coreGrowth : List Episode → Nat
  | [] => 0
  | e :: history => e.burnt + coreGrowth history

def ejected : List Episode → Nat
  | [] => 0
  | e :: history => e.wind + ejected history

/-- A local feasibility check with explicit subtraction guards. -/
def feasible (envelope : Nat) : List Episode → Prop
  | [] => True
  | e :: history =>
    e.burnt + e.wind ≤ envelope ∧ feasible (envelope - (e.burnt + e.wind)) history

/-- The sum of the two channels equals total mass removed from the envelope. -/
theorem budgetChannels (xs : List Episode) :
    consumed xs = coreGrowth xs + ejected xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rw [consumed, coreGrowth, ejected, ih]
    omega

/-- Local feasibility is equivalent to one cumulative budget constraint. -/
theorem feasibleIff (xs : List Episode) (m : Nat) :
    feasible m xs ↔ consumed xs ≤ m := by
  induction xs generalizing m with
  | nil => simp [feasible, consumed]
  | cons e xs ih =>
    rw [feasible, consumed, ih]
    omega

theorem consumedAppend (xs ys : List Episode) :
    consumed (xs ++ ys) = consumed xs + consumed ys := by
  induction xs with
  | nil => simp [consumed]
  | cons e xs ih =>
    rw [List.cons_append, consumed, consumed, ih]
    omega

/-- Splitting an evolution at any episode preserves the feasibility test. -/
theorem feasibleAppend (xs ys : List Episode) (m : Nat) :
    feasible m (xs ++ ys) ↔ feasible m xs ∧ feasible (m - consumed xs) ys := by
  rw [feasibleIff, feasibleIff, feasibleIff, consumedAppend]
  omega

/-- A feasible evolution can always be stopped early. -/
theorem feasiblePrefix (xs ys : List Episode) (m : Nat)
    (h : feasible m (xs ++ ys)) : feasible m xs :=
  ((feasibleAppend xs ys m).mp h).1

/-- Additional initial envelope mass cannot invalidate an evolution. -/
theorem feasibleLarger (xs : List Episode) (m n : Nat)
    (h : feasible m xs) (le : m ≤ n) : feasible n xs :=
  (feasibleIff xs n).mpr (Nat.le_trans ((feasibleIff xs m).mp h) le)

/-- The remaining star plus the wind equals the original stellar mass. -/
theorem stellarMassLedger (xs : List Episode) (core envelope : Nat)
    (h : feasible envelope xs) :
    core + coreGrowth xs + (envelope - consumed xs) + ejected xs = core + envelope := by
  have limit := (feasibleIff xs envelope).mp h
  have budget := budgetChannels xs
  omega

/-- Complete stripping determines the final core mass from the wind history. -/
theorem strippedCore (xs : List Episode) (core envelope : Nat)
    (stripped : consumed xs = envelope) :
    core + coreGrowth xs = core + envelope - ejected xs := by
  have budget := budgetChannels xs
  omega

end PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter11
