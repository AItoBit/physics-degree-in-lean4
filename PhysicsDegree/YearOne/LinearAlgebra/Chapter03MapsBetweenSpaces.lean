import PhysicsDegree.YearOne.LinearAlgebra.Chapter01LinearSystems

/-! # Maps Between Spaces -/

namespace PhysicsDegree.YearOne.LinearAlgebra.Chapter03

/-- A row map preserves scalar multiplication. -/
theorem linearCombination (a b x y t : Rat) :
    a*(t*x)+b*(t*y)=t*(a*x+b*y) := by grind

/-- Evaluating a composite linear map agrees with its matrix product. -/
theorem compositionRow (a b c d e f x y : Rat)
    : a*(c*x+d*y)+b*(e*x+f*y)=(a*c+b*e)*x+(a*d+b*f)*y := by grind

open PhysicsDegree.YearOne.LinearAlgebra.Chapter01

def identityMatrix : Matrix := ⟨1,0,0,1⟩

def multiply (m n : Matrix) : Matrix :=
  ⟨m.a*n.a + m.b*n.c, m.a*n.b + m.b*n.d,
   m.c*n.a + m.d*n.c, m.c*n.b + m.d*n.d⟩

theorem identityAction (p : Point) : identityMatrix.act p = p := by
  apply Prod.ext <;> simp only [Matrix.act, identityMatrix] <;> grind

theorem productAction (m n : Matrix) (p : Point) :
    (multiply m n).act p = m.act (n.act p) := by
  apply Prod.ext <;> simp only [multiply, Matrix.act] <;> grind

theorem matricesEqual (m n : Matrix) (h : ∀ p : Point, m.act p = n.act p) : m = n := by
  have e := h (1,0)
  have f := h (0,1)
  cases m
  cases n
  simp only [Matrix.act, Prod.mk.injEq] at e f
  congr 1 <;> grind

theorem multiplyAssoc (a b c : Matrix) :
    multiply (multiply a b) c = multiply a (multiply b c) := by
  apply matricesEqual
  intro p
  rw [productAction, productAction, productAction, productAction]

theorem identityLeft (a : Matrix) : multiply identityMatrix a = a := by
  apply matricesEqual
  intro p
  rw [productAction, identityAction]

theorem identityRight (a : Matrix) : multiply a identityMatrix = a := by
  apply matricesEqual
  intro p
  rw [productAction, identityAction]

def power (m : Matrix) : Nat → Matrix
  | 0 => identityMatrix
  | n+1 => multiply m (power m n)

theorem powerAdd (m : Matrix) (i j : Nat) :
    power m (i+j) = multiply (power m i) (power m j) := by
  induction i with
  | zero => rw [Nat.zero_add, power, identityLeft]
  | succ i ih => rw [Nat.succ_add, power, ih, power, multiplyAssoc]

end PhysicsDegree.YearOne.LinearAlgebra.Chapter03
