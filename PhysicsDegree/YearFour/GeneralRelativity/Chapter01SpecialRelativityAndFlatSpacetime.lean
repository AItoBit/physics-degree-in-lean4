import Std

/-! # Special Relativity and Flat Spacetime -/

namespace PhysicsDegree.YearFour.GeneralRelativity.Chapter01

/-- In 1+1 dimensions a boost in rapidity coordinates preserves the interval. -/
theorem boostInterval (c s t x : Rat) (h : c^2 - s^2 = 1) :
    (c*x - s*t)^2 - (c*t - s*x)^2 = x^2 - t^2 := by
  calc
    _ = (c^2 - s^2)*(x^2 - t^2) := by grind
    _ = _ := by rw [h]; simp

/-- The two coefficients of a normalized boost in one spatial dimension. -/
structure Boost where
  c : Rat
  s : Rat
  normalized : c^2 - s^2 = 1

def Boost.act (b : Boost) (p : Rat × Rat) : Rat × Rat :=
  (b.c*p.1 - b.s*p.2, b.c*p.2 - b.s*p.1)

def Boost.compose (a b : Boost) : Boost where
  c := a.c*b.c + a.s*b.s
  s := a.c*b.s + a.s*b.c
  normalized := by
    calc
      _ = (a.c^2-a.s^2)*(b.c^2-b.s^2) := by grind
      _ = 1 := by rw [a.normalized, b.normalized]; simp

theorem composeActs (a b : Boost) (p : Rat × Rat) :
    (a.compose b).act p = a.act (b.act p) := by
  apply Prod.ext <;> simp only [Boost.compose, Boost.act] <;> grind

theorem composedInterval (a b : Boost) (p : Rat × Rat) :
    (a.act (b.act p)).2^2 - (a.act (b.act p)).1^2 = p.2^2 - p.1^2 := by
  rw [← composeActs]
  exact boostInterval _ _ p.1 p.2 (a.compose b).normalized

/-- Chapter PDF p. 5. Boosts in one direction compose by the
hyperbolic addition law, retaining unit Minkowski norm. -/
theorem boostComposition (c s d t : Rat) (h₁ : c^2-s^2 = 1) (h₂ : d^2-t^2 = 1) :
    (c*d+s*t)^2 - (c*t+s*d)^2 = 1 := by
  calc
    _ = (c^2-s^2)*(d^2-t^2) := by grind
    _ = 1 := by rw [h₁, h₂]; simp

/-- Inverse Lorentz transformation, chapter PDF p. 10. -/
def Boost.inverse (b : Boost) : Boost where
  c := b.c
  s := -b.s
  normalized := by
    rw [show (-b.s)^2 = b.s^2 by grind]
    exact b.normalized

theorem undoBoost (b : Boost) (p : Rat × Rat) :
    b.inverse.act (b.act p) = p := by
  have hn := b.normalized
  apply Prod.ext <;> simp only [Boost.inverse, Boost.act] <;> grind

theorem boostInjective (b : Boost) (x y : Rat × Rat)
    (h : b.act x = b.act y) : x = y := by
  calc
    x = b.inverse.act (b.act x) := (undoBoost b x).symm
    _ = b.inverse.act (b.act y) := by rw [h]
    _ = y := undoBoost b y

end PhysicsDegree.YearFour.GeneralRelativity.Chapter01
