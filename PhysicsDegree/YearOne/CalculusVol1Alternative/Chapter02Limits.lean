import Std

/-! # Limits

The rational results below use Std. The companion real analysis library contains
the [chapter modules](../../../RealAnalysis/Limits.lean) and a
[page-by-page proof index](../../../docs/coverage/Limits.md).
-/

namespace PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter02

/-- Factorization underlying the removable singularity of the difference quotient. -/
theorem removableFactor (x a : Rat) :
    x^2 - a^2 = (x - a) * (x + a) := by grind

/-- Punctured two-sided limit on the rational line, with open interval bounds. -/
def HasLimitAt (f : Rat → Rat) (a L : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧
    ∀ x : Rat, x ≠ a → a - δ < x → x < a + δ → L - ε < f x ∧ f x < L + ε

theorem translationLimit (a b : Rat) : HasLimitAt (fun x => x + b) a (a + b) := by
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro x _ hl hr
  constructor <;> grind

/-- A constant has the same limit at every point of the rational line. -/
theorem constantLimit (a c : Rat)
    : HasLimitAt (fun _ => c) a c := by
  intro ε he
  refine ⟨ε, he, ?_⟩
  intro x _ _ _
  constructor <;> grind

end PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter02
