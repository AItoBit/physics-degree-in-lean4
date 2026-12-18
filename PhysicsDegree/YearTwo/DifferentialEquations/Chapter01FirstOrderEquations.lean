import Std

/-! # First order equations -/

namespace PhysicsDegree.YearTwo.DifferentialEquations.Chapter01

/-- Euler step at a logistic equilibrium. -/
theorem equilibriumStep (r h k : Rat) :
    k+h*r*k*(k-k)=k := by grind

/-- Two half Euler steps versus one full step for linear growth. (Topic reference, chapter PDF p. 37.) -/
theorem stepDoubling (h k y : Rat) :
    (1+h*k)*((1+h*k)*y)-(1+2*h*k)*y=(h*k)^2*y := by grind

/-- Explicit Euler for an autonomous scalar affine equation y' = a y + b. -/
def euler (h a b y : Rat) : Nat → Rat
  | 0 => y
  | n+1 =>
    let u := euler h a b y n
    u + h*(a*u+b)

theorem restart (h a b y : Rat) (m n : Nat) :
    euler h a b y (m+n) = euler h a b (euler h a b y m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, euler, euler h a b (euler h a b y m) (n+1), ih]

theorem equilibrium (h a b y : Rat) (hy : a*y+b=0) (n : Nat) :
    euler h a b y n = y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [euler, ih, hy]
    grind

theorem perturbation (h a b x y : Rat) (n : Nat) :
    euler h a b x n - euler h a b y n = (1+h*a)^n*(x-y) := by
  induction n with
  | zero => simp [euler]
  | succ n ih =>
    simp only [euler, Rat.pow_succ]
    calc
      _ = (1+h*a)*(euler h a b x n - euler h a b y n) := by grind
      _ = _ := by rw [ih]; grind

theorem equilibriumFormula (h a b x y : Rat) (hy : a*y+b=0) (n : Nat) :
    euler h a b x n = y + (1+h*a)^n*(x-y) := by
  have hd := perturbation h a b x y n
  rw [equilibrium h a b y hy n] at hd
  grind

/-- At the stability boundary the signed error alternates. -/
theorem periodTwo (h a b x : Rat) (ha : h*a = -2) (n : Nat) :
    euler h a b x (n+2) = euler h a b x n := by
  have step (u : Rat) : u+h*(a*u+b) = h*b-u := by grind
  rw [restart]
  simp only [euler, step]
  grind

end PhysicsDegree.YearTwo.DifferentialEquations.Chapter01
