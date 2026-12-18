import Std

/-! # Law of Large Numbers -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter08

/-- Expansion used in the variance estimate for a two-sample mean. -/
theorem meanSquare (x y m : Rat) :
    ((x-m)+(y-m))^2=(x-m)^2+(y-m)^2+2*(x-m)*(y-m) := by grind

/-- Two atoms whose squared deviations exceed a threshold contribute at least the threshold times their mass. (Topic reference, chapter PDF p. 1.) -/
theorem chebyshevTwoAtoms (p q a b e : Rat) :
    0 ≤ p → 0 ≤ q → e^2 ≤ a^2 → e^2 ≤ b^2 → (p+q)*e^2 ≤ p*a^2+q*b^2 := by
  intro hp hq ha hb
  have h₁ := Rat.mul_le_mul_of_nonneg_left ha hp
  have h₂ := Rat.mul_le_mul_of_nonneg_left hb hq
  rw [Rat.add_mul]
  exact Rat.le_trans (Rat.add_le_add_right.mpr h₁) (Rat.add_le_add_left.mpr h₂)

/-- A finite distribution represented by masses and centered observations.
    Normalization is unnecessary for the homogeneous Chebyshev bound (PDF p. 1). -/
structure Atom where
  mass : Rat
  deviation : Rat
  valid : 0 ≤ mass

def secondMoment : List Atom → Rat
  | [] => 0
  | x :: xs => x.mass*x.deviation^2 + secondMoment xs

def tailMass (e : Rat) : List Atom → Rat
  | [] => 0
  | x :: xs => (if e^2 ≤ x.deviation^2 then x.mass else 0) + tailMass e xs

theorem squareNonnegative (x : Rat) : 0 ≤ x^2 := by
  rcases Rat.nonneg_total x with h | h
  · exact Rat.pow_nonneg h
  · rw [show x^2 = (-x)^2 by grind]
    exact Rat.pow_nonneg h

/-- Chebyshev's inequality, multiplied through by the squared threshold. -/
theorem finiteChebyshev (e : Rat) (xs : List Atom) :
    tailMass e xs * e^2 ≤ secondMoment xs := by
  induction xs with
  | nil => simp only [tailMass, secondMoment]; grind
  | cons x rest ih =>
    simp only [tailMass, secondMoment]
    by_cases h : e^2 ≤ x.deviation^2
    · rw [ite_eq_left h]
      have hle := Rat.mul_le_mul_of_nonneg_left h x.valid
      rw [Rat.add_mul]
      exact Rat.le_trans (Rat.add_le_add_right.mpr hle) (Rat.add_le_add_left.mpr ih)
    · rw [ite_eq_right h, Rat.zero_add]
      have hpos := Rat.mul_nonneg x.valid (squareNonnegative x.deviation)
      grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter08
