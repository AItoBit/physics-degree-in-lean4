import Std

/-! # Direct Current Circuits -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter10

/-- Voltage drops in a series pair add at fixed current. -/
theorem seriesResistance (i a b : Rat) :
    i*a+i*b=i*(a+b) := by grind

/-- Combining a shared voltage and current conservation eliminates the branch currents. -/
theorem parallelResistance (a b x y v : Rat)
    (h : a*x=v) (k : b*y=v) : a*b*(x+y)=(a+b)*v := by grind

/-- A path of resistors carrying the same signed current. Section 10.2. -/
def resistance : List Rat → Rat
  | [] => 0
  | r :: rs => r + resistance rs

def voltageDrop (i : Rat) : List Rat → Rat
  | [] => 0
  | r :: rs => i*r + voltageDrop i rs

def dissipatedPower (i : Rat) : List Rat → Rat
  | [] => 0
  | r :: rs => i^2*r + dissipatedPower i rs

theorem seriesLaw (i : Rat) (rs : List Rat) :
    voltageDrop i rs = i * resistance rs := by
  induction rs with
  | nil => simp only [voltageDrop,resistance]; grind
  | cons r rs ih => rw [voltageDrop,resistance,ih,seriesResistance]

theorem seriesPower (i : Rat) (rs : List Rat) :
    dissipatedPower i rs = i * voltageDrop i rs := by
  induction rs with
  | nil => simp only [dissipatedPower,voltageDrop]; grind
  | cons r rs ih => rw [dissipatedPower,voltageDrop,ih]; grind

theorem concatenateSeries (rs ss : List Rat) :
    resistance (rs ++ ss) = resistance rs + resistance ss := by
  induction rs with
  | nil => simp only [List.nil_append,resistance]; grind
  | cons r rs ih => rw [List.cons_append,resistance,ih,resistance]; grind

theorem seriesCurrent (v : Rat) (rs : List Rat) (h : resistance rs ≠ 0) :
    voltageDrop (v / resistance rs) rs = v := by
  rw [seriesLaw, Rat.div_mul_cancel h]

theorem seriesCurrentUnique (i j : Rat) (rs : List Rat) (hr : resistance rs ≠ 0)
    (h : voltageDrop i rs = voltageDrop j rs) : i = j := by
  rw [seriesLaw,seriesLaw] at h
  have he : (i-j)*resistance rs = 0 := by grind
  have hz := (Rat.mul_eq_zero.mp he).resolve_right hr
  grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter10
