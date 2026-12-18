import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

open Filter Topology
open scoped Real
noncomputable section
namespace PhysicsDegree.Derivatives.Inverse

open Real

/-- A local inverse through (a,b) is continuous there and undoes f nearby. -/
def Branch (f g : ℝ → ℝ) (a b : ℝ) :=
  ContinuousAt g a ∧ g a = b ∧ ∀ᶠ t in 𝓝 a, f (g t) = t

theorem law11 {f g : ℝ → ℝ} {a b d : ℝ} (br : Branch f g a b)
    (h : HasDerivAt f d b) (hd : d ≠ 0) : HasDerivAt g d⁻¹ a := by
  apply HasDerivAt.of_local_left_inverse br.1 _ hd br.2.2
  rw [br.2.1]
  exact h

theorem law12 (x : ℝ) (hx : 0 < x) (m : ℤ) (n : ℕ) (hn : 0 < n) :
    HasDerivAt (fun t : ℝ => t^((m:ℝ)/n)) ((m:ℝ)/n*x^((m:ℝ)/n-1)) x := by
  simpa using (hasDerivAt_id' x).rpow_const (p := (m:ℝ)/n) (Or.inl hx.ne')

theorem law13 (x : ℝ) (l : -1 < x) (u : x < 1) :
    HasDerivAt arcsin (1/√(1-x^2)) x ∧ HasDerivAt arccos (-(1/√(1-x^2))) x ∧
    HasDerivAt arctan (1/(1+x^2)) x :=
  ⟨Real.hasDerivAt_arcsin l.ne' u.ne,Real.hasDerivAt_arccos l.ne' u.ne,Real.hasDerivAt_arctan x⟩

theorem example60 (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => ((t + 2) / t))
      (-2/x^2) x := by
  convert (((hasDerivAt_id' x).add (hasDerivAt_const x (2 : ℝ))).div (hasDerivAt_id' x) h1) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem checkpoint42 (x : ℝ) (h1 : (x + 2) ≠ 0) :
    HasDerivAt (fun t : ℝ => (1 / (t + 2)))
      (-1/(x+2)^2) x := by
  convert ((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id' x).add (hasDerivAt_const x (2 : ℝ))) h1) using 1 <;>
    first | rfl | (norm_num <;> ring)


theorem example60Inverse (x : ℝ) (h : x ≠ 0) :
    2/((x+2)/x-1) = x ∧ (-2/(((x+2)/x-1)^2))⁻¹ = -2/x^2 := by
  rw [show (x+2)/x-1 = 2/x by field_simp; ring]
  constructor <;> field_simp <;> ring

theorem checkpoint42Inverse (x : ℝ) (h : x+2 ≠ 0) :
    1/(1/(x+2))-2 = x := by simp

theorem example61 (g : ℝ → ℝ) (a b : ℝ) (hb : b ≠ 0)
    (br : Branch (fun t => t^3) g a b) :
    HasDerivAt g (3*b^2)⁻¹ a := by
  apply law11 br _ (by positivity)
  convert (hasDerivAt_id' b).pow 3 using 1 <;> first | rfl | norm_num

theorem checkpoint43 (g : ℝ → ℝ) (a b : ℝ) (hb : b ≠ 0)
    (br : Branch (fun t => t^5) g a b) :
    HasDerivAt g (5*b^4)⁻¹ a := by
  apply law11 br _ (by positivity)
  convert (hasDerivAt_id' b).pow 5 using 1 <;> first | rfl | norm_num

theorem example62 :
    HasDerivAt (fun t : ℝ => t^((2:ℝ)/3)) (1/3) 8 ∧
    (8:ℝ)^((2:ℝ)/3) = 4 ∧ ∀ t : ℝ, 4+(1/3)*(t-8) = t/3+4/3 := by
  have v : (8:ℝ)^((2:ℝ)/3) = 4 := by
    rw [show (8:ℝ) = 2^3 by norm_num, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  refine ⟨?_,v,by intro t; ring⟩
  have h := (hasDerivAt_id' (8:ℝ)).rpow_const (p := (2:ℝ)/3) (Or.inl (by norm_num))
  change HasDerivAt (fun t : ℝ => t^((2:ℝ)/3)) (1*((2:ℝ)/3)*(8:ℝ)^((2:ℝ)/3-1)) 8 at h
  rw [Real.rpow_sub_one (by norm_num : (8:ℝ) ≠ 0),v] at h
  norm_num at h
  exact h

theorem checkpoint44 (x : ℝ) (h1 : ((2 * x) + 1) ≠ 0) :
    HasDerivAt (fun t : ℝ => (sqrt ((2 * t) + 1)))
      (2/(2*√(2*x+1))) x := by
  convert ((((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)).add (hasDerivAt_const x (1 : ℝ))).sqrt h1) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem example63 (x : ℝ) (h1 : x ≠ -1) (h2 : x ≠ 1) :
    HasDerivAt (fun t : ℝ => (arcsin t))
      (1/√(1-x^2)) x := by
  convert ((Real.hasDerivAt_arcsin (x := x) h1 h2).comp x (hasDerivAt_id' x)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem example64 (x : ℝ) (h1 : (2 * (x ^ 3)) ≠ -1) (h2 : (2 * (x ^ 3)) ≠ 1) :
    HasDerivAt (fun t : ℝ => (arcsin (2 * (t ^ 3))))
      (1/√(1-(2*x^3)^2)*(6*x^2)) x := by
  convert ((Real.hasDerivAt_arcsin (x := (2 * (x ^ 3))) h1 h2).comp x ((hasDerivAt_const x (2 : ℝ)).mul ((hasDerivAt_id' x).pow 3))) using 1 <;>
    first | rfl | (norm_num <;> ring <;> simp)

theorem checkpoint45 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (arctan t))
      (1/(1+x^2)) x := by
  convert ((hasDerivAt_id' x).arctan) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem example65 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (arctan (t ^ 2)))
      (1/(1+(x^2)^2)*(2*x)) x := by
  convert (((hasDerivAt_id' x).pow 2).arctan) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem example66 (x : ℝ) (h1 : x ≠ -1) (h2 : x ≠ 1) :
    HasDerivAt (fun t : ℝ => ((t ^ 2) * (arcsin t)))
      (2*x*arcsin x + x^2*(1/√(1-x^2))) x := by
  convert (((hasDerivAt_id' x).pow 2).mul ((Real.hasDerivAt_arcsin (x := x) h1 h2).comp x (hasDerivAt_id' x))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem checkpoint46 (x : ℝ) (h1 : ((3 * x) - 1) ≠ -1) (h2 : ((3 * x) - 1) ≠ 1) :
    HasDerivAt (fun t : ℝ => (arccos ((3 * t) - 1)))
      (-(1/√(1-(3*x-1)^2))*3) x := by
  convert ((Real.hasDerivAt_arccos (x := ((3 * x) - 1)) h1 h2).comp x (((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id' x)).sub (hasDerivAt_const x (1 : ℝ)))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem example67 :
    HasDerivAt (fun t : ℝ => (arctan (1 / t)))
      (-1/2) (1:ℝ) := by
  convert (((hasDerivAt_const (1:ℝ) (1 : ℝ)).div (hasDerivAt_id' (1:ℝ)) (show (1:ℝ) ≠ 0 by norm_num)).arctan) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem checkpoint47 :
    HasDerivAt (fun t : ℝ => (arcsin t))
      (1) (0:ℝ) := by
  convert ((Real.hasDerivAt_arcsin (x := (0:ℝ)) (by norm_num) (show (0:ℝ) ≠ 1 by norm_num)).comp (0:ℝ) (hasDerivAt_id' (0:ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise260 :
    HasDerivAt (fun t : ℝ => ((t + 3) / 2))
      (1/2) (1:ℝ) := by
  convert (((hasDerivAt_id' (1:ℝ)).add (hasDerivAt_const (1:ℝ) (3 : ℝ))).div (hasDerivAt_const (1:ℝ) (2 : ℝ)) (show 2 ≠ 0 by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise261 :
    HasDerivAt (fun t : ℝ => ((t ^ 2) - 2))
      (2) (1:ℝ) := by
  convert (((hasDerivAt_id' (1:ℝ)).pow 2).sub (hasDerivAt_const (1:ℝ) (2 : ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise262 :
    HasDerivAt (fun t : ℝ => ((4 / (t + 1)) - 2))
      (-1) (1:ℝ) := by
  convert (((hasDerivAt_const (1:ℝ) (4 : ℝ)).div ((hasDerivAt_id' (1:ℝ)).add (hasDerivAt_const (1:ℝ) (1 : ℝ))) (show ((1:ℝ) + 1) ≠ 0 by norm_num)).sub (hasDerivAt_const (1:ℝ) (2 : ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise263 :
    HasDerivAt (fun t : ℝ => (sqrt (16 - (t ^ 2))))
      (-2/(2*√15)) (1:ℝ) := by
  convert (((hasDerivAt_const (1:ℝ) (16 : ℝ)).sub ((hasDerivAt_id' (1:ℝ)).pow 2)).sqrt (show (16 - ((1:ℝ) ^ 2)) ≠ 0 by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> ring)

/-- The function in graph 262 is represented by 4/(x+2)-1. -/
theorem exercise262Reflection (x : ℝ) (h : x+1 ≠ 0) :
    4/((4/(x+1)-2)+2)-1 = x := by
  rw [sub_add_cancel]
  field_simp
  <;> ring

theorem exercise264Forward :
    HasDerivAt (fun t : ℝ => ((6 * t) - 1))
      (6) (-2:ℝ) := by
  convert (((hasDerivAt_const (-2:ℝ) (6 : ℝ)).mul (hasDerivAt_id' (-2:ℝ))).sub (hasDerivAt_const (-2:ℝ) (1 : ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise264 (g : ℝ → ℝ) (br : Branch (fun t : ℝ => ((6 * t) - 1)) g (-13) (-2)) :
    (fun t : ℝ => ((6 * t) - 1)) (-2) = -13 ∧ HasDerivAt g (6:ℝ)⁻¹ (-13) := by
  have h := law11 br exercise264Forward (by norm_num)
  exact ⟨by norm_num, h⟩

theorem exercise265Forward :
    HasDerivAt (fun t : ℝ => ((2 * (t ^ 3)) - 3))
      (6) (1:ℝ) := by
  convert (((hasDerivAt_const (1:ℝ) (2 : ℝ)).mul ((hasDerivAt_id' (1:ℝ)).pow 3)).sub (hasDerivAt_const (1:ℝ) (3 : ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise265 (g : ℝ → ℝ) (br : Branch (fun t : ℝ => ((2 * (t ^ 3)) - 3)) g (-1) (1)) :
    (fun t : ℝ => ((2 * (t ^ 3)) - 3)) (1) = -1 ∧ HasDerivAt g (6:ℝ)⁻¹ (-1) := by
  have h := law11 br exercise265Forward (by norm_num)
  exact ⟨by norm_num, h⟩

theorem exercise266Forward :
    HasDerivAt (fun t : ℝ => (9 - (t ^ 2)))
      (-4) (2:ℝ) := by
  convert ((hasDerivAt_const (2:ℝ) (9 : ℝ)).sub ((hasDerivAt_id' (2:ℝ)).pow 2)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise266 (g : ℝ → ℝ) (br : Branch (fun t : ℝ => (9 - (t ^ 2))) g (5) (2)) :
    (fun t : ℝ => (9 - (t ^ 2))) (2) = 5 ∧ HasDerivAt g (-4:ℝ)⁻¹ (5) := by
  have h := law11 br exercise266Forward (by norm_num)
  exact ⟨by norm_num, h⟩

theorem exercise267Forward :
    HasDerivAt (fun t : ℝ => (sin t))
      (1) (0:ℝ) := by
  convert ((hasDerivAt_id' (0:ℝ)).sin) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise267 (g : ℝ → ℝ) (br : Branch (fun t : ℝ => (sin t)) g (0) (0)) :
    (fun t : ℝ => (sin t)) (0) = 0 ∧ HasDerivAt g (1:ℝ)⁻¹ (0) := by
  have h := law11 br exercise267Forward (by norm_num)
  exact ⟨by norm_num, h⟩

theorem exercise268Forward :
    HasDerivAt (fun t : ℝ => (((t ^ 2) + (3 * t)) + 2))
      (3) (0:ℝ) := by
  convert ((((hasDerivAt_id' (0:ℝ)).pow 2).add ((hasDerivAt_const (0:ℝ) (3 : ℝ)).mul (hasDerivAt_id' (0:ℝ)))).add (hasDerivAt_const (0:ℝ) (2 : ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise268 (g : ℝ → ℝ) (br : Branch (fun t : ℝ => (((t ^ 2) + (3 * t)) + 2)) g (2) (0)) :
    (fun t : ℝ => (((t ^ 2) + (3 * t)) + 2)) (0) = 2 ∧ HasDerivAt g (3:ℝ)⁻¹ (2) := by
  have h := law11 br exercise268Forward (by norm_num)
  exact ⟨by norm_num, h⟩

theorem exercise269Forward :
    HasDerivAt (fun t : ℝ => (((t ^ 3) + (2 * t)) + 3))
      (5) (-1:ℝ) := by
  convert ((((hasDerivAt_id' (-1:ℝ)).pow 3).add ((hasDerivAt_const (-1:ℝ) (2 : ℝ)).mul (hasDerivAt_id' (-1:ℝ)))).add (hasDerivAt_const (-1:ℝ) (3 : ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise269 (g : ℝ → ℝ) (br : Branch (fun t : ℝ => (((t ^ 3) + (2 * t)) + 3)) g (0) (-1)) :
    (fun t : ℝ => (((t ^ 3) + (2 * t)) + 3)) (-1) = 0 ∧ HasDerivAt g (5:ℝ)⁻¹ (0) := by
  have h := law11 br exercise269Forward (by norm_num)
  exact ⟨by norm_num, h⟩

theorem exercise270Forward :
    HasDerivAt (fun t : ℝ => (t + (sqrt t)))
      (3/2) (1:ℝ) := by
  convert ((hasDerivAt_id' (1:ℝ)).add ((hasDerivAt_id' (1:ℝ)).sqrt (show (1:ℝ) ≠ 0 by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise270 (g : ℝ → ℝ) (br : Branch (fun t : ℝ => (t + (sqrt t))) g (2) (1)) :
    (fun t : ℝ => (t + (sqrt t))) (1) = 2 ∧ HasDerivAt g (3/2:ℝ)⁻¹ (2) := by
  have h := law11 br exercise270Forward (by norm_num)
  exact ⟨by norm_num, h⟩

theorem exercise271Forward :
    HasDerivAt (fun t : ℝ => (t - (2 / t)))
      (3) (-1:ℝ) := by
  convert ((hasDerivAt_id' (-1:ℝ)).sub ((hasDerivAt_const (-1:ℝ) (2 : ℝ)).div (hasDerivAt_id' (-1:ℝ)) (show (-1:ℝ) ≠ 0 by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise271 (g : ℝ → ℝ) (br : Branch (fun t : ℝ => (t - (2 / t))) g (1) (-1)) :
    (fun t : ℝ => (t - (2 / t))) (-1) = 1 ∧ HasDerivAt g (3:ℝ)⁻¹ (1) := by
  have h := law11 br exercise271Forward (by norm_num)
  exact ⟨by norm_num, h⟩

theorem exercise272Forward :
    HasDerivAt (fun t : ℝ => (t + (sin t)))
      (2) (0:ℝ) := by
  convert ((hasDerivAt_id' (0:ℝ)).add ((hasDerivAt_id' (0:ℝ)).sin)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise272 (g : ℝ → ℝ) (br : Branch (fun t : ℝ => (t + (sin t))) g (0) (0)) :
    (fun t : ℝ => (t + (sin t))) (0) = 0 ∧ HasDerivAt g (2:ℝ)⁻¹ (0) := by
  have h := law11 br exercise272Forward (by norm_num)
  exact ⟨by norm_num, h⟩

theorem exercise273Forward :
    HasDerivAt (fun t : ℝ => ((tan t) + (3 * (t ^ 2))))
      (1) (0:ℝ) := by
  convert (((Real.hasDerivAt_tan (x := (0:ℝ)) (show cos (0:ℝ) ≠ 0 by norm_num)).comp (0:ℝ) (hasDerivAt_id' (0:ℝ))).add ((hasDerivAt_const (0:ℝ) (3 : ℝ)).mul ((hasDerivAt_id' (0:ℝ)).pow 2))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise273 (g : ℝ → ℝ) (br : Branch (fun t : ℝ => ((tan t) + (3 * (t ^ 2)))) g (0) (0)) :
    (fun t : ℝ => ((tan t) + (3 * (t ^ 2)))) (0) = 0 ∧ HasDerivAt g (1:ℝ)⁻¹ (0) := by
  have h := law11 br exercise273Forward (by norm_num)
  exact ⟨by norm_num, h⟩

theorem exercise274Forward :
    HasDerivAt (fun t : ℝ => (4 / (1 + (t ^ 2))))
      (-2) (1:ℝ) := by
  convert ((hasDerivAt_const (1:ℝ) (4 : ℝ)).div ((hasDerivAt_const (1:ℝ) (1 : ℝ)).add ((hasDerivAt_id' (1:ℝ)).pow 2)) (show (1 + ((1:ℝ) ^ 2)) ≠ 0 by norm_num)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise274 (g : ℝ → ℝ) (br : Branch (fun t : ℝ => (4 / (1 + (t ^ 2)))) g (2) (1)) :
    (fun t : ℝ => (4 / (1 + (t ^ 2)))) (1) = 2 ∧ HasDerivAt g (-2:ℝ)⁻¹ (2) ∧
    ∀ x : ℝ, g (2) + deriv g (2)*(x-(2)) = (1) + (-2:ℝ)⁻¹*(x-(2)) := by
  have h := law11 br exercise274Forward (by norm_num)
  exact ⟨by norm_num, h, by intro x; rw [br.2.1,h.deriv]⟩

theorem exercise275Forward :
    HasDerivAt (fun t : ℝ => (sqrt (t - 4)))
      (1/4) (8:ℝ) := by
  convert (((hasDerivAt_id' (8:ℝ)).sub (hasDerivAt_const (8:ℝ) (4 : ℝ))).sqrt (show ((8:ℝ) - 4) ≠ 0 by norm_num)) using 1 <;>
    first | rfl | (norm_num [show √(4:ℝ) = 2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]] <;> ring)

theorem exercise275 (g : ℝ → ℝ) (br : Branch (fun t : ℝ => (sqrt (t - 4))) g (2) (8)) :
    (fun t : ℝ => (sqrt (t - 4))) (8) = 2 ∧ HasDerivAt g (1/4:ℝ)⁻¹ (2) ∧
    ∀ x : ℝ, g (2) + deriv g (2)*(x-(2)) = (8) + (1/4:ℝ)⁻¹*(x-(2)) := by
  have h := law11 br exercise275Forward (by norm_num)
  exact ⟨by norm_num [show √(4:ℝ) = 2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]], h, by intro x; rw [br.2.1,h.deriv]⟩

theorem exercise276Forward :
    HasDerivAt (fun t : ℝ => (((t ^ 3) + 1) ^ 4))
      (96) (1:ℝ) := by
  convert ((((hasDerivAt_id' (1:ℝ)).pow 3).add (hasDerivAt_const (1:ℝ) (1 : ℝ))).pow 4) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise276 (g : ℝ → ℝ) (br : Branch (fun t : ℝ => (((t ^ 3) + 1) ^ 4)) g (16) (1)) :
    (fun t : ℝ => (((t ^ 3) + 1) ^ 4)) (1) = 16 ∧ HasDerivAt g (96:ℝ)⁻¹ (16) ∧
    ∀ x : ℝ, g (16) + deriv g (16)*(x-(16)) = (1) + (96:ℝ)⁻¹*(x-(16)) := by
  have h := law11 br exercise276Forward (by norm_num)
  exact ⟨by norm_num, h, by intro x; rw [br.2.1,h.deriv]⟩

theorem exercise277Forward :
    HasDerivAt (fun t : ℝ => (((-(t ^ 3)) - t) + 2))
      (-13) (2:ℝ) := by
  convert (((((hasDerivAt_id' (2:ℝ)).pow 3).neg).sub (hasDerivAt_id' (2:ℝ))).add (hasDerivAt_const (2:ℝ) (2 : ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise277 (g : ℝ → ℝ) (br : Branch (fun t : ℝ => (((-(t ^ 3)) - t) + 2)) g (-8) (2)) :
    (fun t : ℝ => (((-(t ^ 3)) - t) + 2)) (2) = -8 ∧ HasDerivAt g (-13:ℝ)⁻¹ (-8) ∧
    ∀ x : ℝ, g (-8) + deriv g (-8)*(x-(-8)) = (2) + (-13:ℝ)⁻¹*(x-(-8)) := by
  have h := law11 br exercise277Forward (by norm_num)
  exact ⟨by norm_num, h, by intro x; rw [br.2.1,h.deriv]⟩

theorem exercise278Forward :
    HasDerivAt (fun t : ℝ => ((((t ^ 5) + (3 * (t ^ 3))) - (4 * t)) - 8))
      (10) (1:ℝ) := by
  convert (((((hasDerivAt_id' (1:ℝ)).pow 5).add ((hasDerivAt_const (1:ℝ) (3 : ℝ)).mul ((hasDerivAt_id' (1:ℝ)).pow 3))).sub ((hasDerivAt_const (1:ℝ) (4 : ℝ)).mul (hasDerivAt_id' (1:ℝ)))).sub (hasDerivAt_const (1:ℝ) (8 : ℝ))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise278 (g : ℝ → ℝ) (br : Branch (fun t : ℝ => ((((t ^ 5) + (3 * (t ^ 3))) - (4 * t)) - 8)) g (-8) (1)) :
    (fun t : ℝ => ((((t ^ 5) + (3 * (t ^ 3))) - (4 * t)) - 8)) (1) = -8 ∧ HasDerivAt g (10:ℝ)⁻¹ (-8) ∧
    ∀ x : ℝ, g (-8) + deriv g (-8)*(x-(-8)) = (1) + (10:ℝ)⁻¹*(x-(-8)) := by
  have h := law11 br exercise278Forward (by norm_num)
  exact ⟨by norm_num, h, by intro x; rw [br.2.1,h.deriv]⟩

theorem exercise264Formula (y : ℝ) : 6*((y+1)/6)-1 = y := by ring
theorem exercise265Formula (x y : ℝ) : 2*x^3-3 = y ↔ x^3 = (y+3)/2 := by constructor <;> intro h <;> linarith
theorem exercise266Formula (x : ℝ) (h : 0 ≤ x) : √(9-(9-x^2)) = x := by
  rw [sub_sub_cancel, Real.sqrt_sq h]
theorem exercise267Formula (y : ℝ) (l : -1 ≤ y) (u : y ≤ 1) :
    sin (arcsin y) = y := Real.sin_arcsin l u

theorem exercise279 (x : ℝ) (h1 : (x ^ 2) ≠ -1) (h2 : (x ^ 2) ≠ 1) :
    HasDerivAt (fun t : ℝ => (arcsin (t ^ 2)))
      ((1/√(1-(x ^ 2)^2) * (2 * x^1 * 1))) x := by
  convert ((Real.hasDerivAt_arcsin (x := (x ^ 2)) h1 h2).comp x ((hasDerivAt_id' x).pow 2)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise280 (x : ℝ) (h1 : x ≠ 0) (h2 : (sqrt x) ≠ -1) (h3 : (sqrt x) ≠ 1) :
    HasDerivAt (fun t : ℝ => (arccos (sqrt t)))
      ((-(1/√(1-(sqrt x)^2)) * (1 / (2 * √(x))))) x := by
  convert ((Real.hasDerivAt_arccos (x := (sqrt x)) h2 h3).comp x ((hasDerivAt_id' x).sqrt h1)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise281 (x : ℝ) (h1 : x ≠ 0) (h2 : (1 / x) ≠ 0) (h3 : (1 / (1 / x)) ≠ -1) (h4 : (1 / (1 / x)) ≠ 1) :
    HasDerivAt (fun t : ℝ => (arccos (1 / (1 / t))))
      ((-(1/√(1-(1 / (1 / x))^2)) * ((0 * (1 / x) - 1 * ((0 * x - 1 * 1) / x^2)) / (1 / x)^2))) x := by
  convert ((Real.hasDerivAt_arccos (x := (1 / (1 / x))) h3 h4).comp x ((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id' x) h1) h2)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise282 (x : ℝ) (h1 : x ≠ 0) (h2 : (1 / x) ≠ -1) (h3 : (1 / x) ≠ 1) (h4 : (arcsin (1 / x)) ≠ 0) :
    HasDerivAt (fun t : ℝ => (sqrt (arcsin (1 / t))))
      (((1/√(1-(1 / x)^2) * ((0 * x - 1 * 1) / x^2)) / (2 * √((arcsin (1 / x)))))) x := by
  convert (((Real.hasDerivAt_arcsin (x := (1 / x)) h2 h3).comp x ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id' x) h1)).sqrt h4) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise283 (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((1 + (arctan t)) ^ 3))
      ((3 * (1 + (arctan x))^2 * (0 + (1/(1+x^2) * 1)))) x := by
  convert (((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id' x).arctan)).pow 3) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise284 (x : ℝ) (h1 : (2 * x) ≠ -1) (h2 : (2 * x) ≠ 1) :
    HasDerivAt (fun t : ℝ => ((arccos (2 * t)) * (arcsin (2 * t))))
      (((-(1/√(1-(2 * x)^2)) * (0 * x + 2 * 1)) * (arcsin (2 * x)) + (arccos (2 * x)) * (1/√(1-(2 * x)^2) * (0 * x + 2 * 1)))) x := by
  convert (((Real.hasDerivAt_arccos (x := (2 * x)) h1 h2).comp x ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x))).mul ((Real.hasDerivAt_arcsin (x := (2 * x)) h1 h2).comp x ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id' x)))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise285 (x : ℝ) (h1 : (arctan x) ≠ 0) :
    HasDerivAt (fun t : ℝ => (1 / (arctan t)))
      (((0 * (arctan x) - 1 * (1/(1+x^2) * 1)) / (arctan x)^2)) x := by
  convert ((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id' x).arctan) h1) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise286 (x : ℝ) (h1 : (-x) ≠ 0) (h2 : (1 / (-x)) ≠ -1) (h3 : (1 / (-x)) ≠ 1) :
    HasDerivAt (fun t : ℝ => (arccos (1 / (-t))))
      ((-(1/√(1-(1 / (-x))^2)) * ((0 * (-x) - 1 * (-1)) / (-x)^2))) x := by
  convert ((Real.hasDerivAt_arccos (x := (1 / (-x))) h2 h3).comp x ((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id' x).neg) h1)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise287 (x : ℝ) (h2 : (4 - (x ^ 2)) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((π / 2) - (arctan (sqrt (4 - (t ^ 2))))))
      ((((0 * 2 - π * 0) / 2^2) - (1/(1+(sqrt (4 - (x ^ 2)))^2) * ((0 - (2 * x^1 * 1)) / (2 * √((4 - (x ^ 2)))))))) x := by
  convert (((hasDerivAt_const x (π : ℝ)).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)).sub ((((hasDerivAt_const x (4 : ℝ)).sub ((hasDerivAt_id' x).pow 2)).sqrt h2).arctan)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise288 (x : ℝ) (h1 : x ≠ 0) (h2 : (1 / x) ≠ -1) (h3 : (1 / x) ≠ 1) :
    HasDerivAt (fun t : ℝ => (t * (arcsin (1 / t))))
      ((1 * (arcsin (1 / x)) + x * (1/√(1-(1 / x)^2) * ((0 * x - 1 * 1) / x^2)))) x := by
  convert ((hasDerivAt_id' x).mul ((Real.hasDerivAt_arcsin (x := (1 / x)) h2 h3).comp x ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id' x) h1))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise289 (f g : ℝ → ℝ) (br : Branch f g (0) (π))
    (h : HasDerivAt f (-1) (π)) : HasDerivAt g (-1:ℝ)⁻¹ (0) :=
  law11 br h (by norm_num)

theorem exercise290 (f g : ℝ → ℝ) (br : Branch f g (2) (6))
    (h : HasDerivAt f (1/3) (6)) : HasDerivAt g (1/3:ℝ)⁻¹ (2) :=
  law11 br h (by norm_num)

theorem exercise291 (f g : ℝ → ℝ) (br : Branch f g (-8) (1/3))
    (h : HasDerivAt f (2) (1/3)) : HasDerivAt g (2:ℝ)⁻¹ (-8) :=
  law11 br h (by norm_num)

theorem exercise292 (f g : ℝ → ℝ) (br : Branch f g (1/2) (√3))
    (h : HasDerivAt f (2/3) (√3)) : HasDerivAt g (2/3:ℝ)⁻¹ (1/2) :=
  law11 br h (by norm_num)

theorem exercise293 (f g : ℝ → ℝ) (br : Branch f g (-3) (1))
    (h : HasDerivAt f (10) (1)) : HasDerivAt g (10:ℝ)⁻¹ (-3) :=
  law11 br h (by norm_num)

theorem exercise294 (f g : ℝ → ℝ) (br : Branch f g (0) (1))
    (h : HasDerivAt f (-2) (1)) : HasDerivAt g (-2:ℝ)⁻¹ (0) :=
  law11 br h (by norm_num)

theorem exercise295 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (arctan t))
      (1/(1+x^2)) x := by
  convert ((hasDerivAt_id' x).arctan) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise295Acceleration (x : ℝ) (h1 : (1 + (x ^ 2)) ≠ 0) :
    HasDerivAt (fun t : ℝ => (1 / (1 + (t ^ 2))))
      (-2*x/(1+x^2)^2) x := by
  convert ((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id' x).pow 2)) h1) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise296 (x : ℝ) (h1 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => (arctan (225 / t)))
      ((1/(1+(225 / x)^2) * ((0 * x - 225 * 1) / x^2))) x := by
  convert (((hasDerivAt_const x (225 : ℝ)).div (hasDerivAt_id' x) h1).arctan) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise297 (x : ℝ) (h1 : x ≠ 0) (h2 : (75 / x) ≠ -1) (h3 : (75 / x) ≠ 1) :
    HasDerivAt (fun t : ℝ => (arcsin (75 / t)))
      ((1/√(1-(75 / x)^2) * ((0 * x - 75 * 1) / x^2))) x := by
  convert ((Real.hasDerivAt_arcsin (x := (75 / x)) h2 h3).comp x ((hasDerivAt_const x (75 : ℝ)).div (hasDerivAt_id' x) h1)) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise298 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (arctan (t / 2000)))
      ((1/(1+(x / 2000)^2) * ((1 * 2000 - x * 0) / 2000^2))) x := by
  convert (((hasDerivAt_id' x).div (hasDerivAt_const x (2000 : ℝ)) (by norm_num)).arctan) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise299 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((π / 2) - (arctan (t / 40))) - ((π / 2) - (arctan (t / 10)))))
      (((((0 * 2 - π * 0) / 2^2) - (1/(1+(x / 40)^2) * ((1 * 40 - x * 0) / 40^2))) - (((0 * 2 - π * 0) / 2^2) - (1/(1+(x / 10)^2) * ((1 * 10 - x * 0) / 10^2))))) x := by
  convert ((((hasDerivAt_const x (π : ℝ)).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)).sub (((hasDerivAt_id' x).div (hasDerivAt_const x (40 : ℝ)) (by norm_num)).arctan)).sub (((hasDerivAt_const x (π : ℝ)).div (hasDerivAt_const x (2 : ℝ)) (by norm_num)).sub (((hasDerivAt_id' x).div (hasDerivAt_const x (10 : ℝ)) (by norm_num)).arctan))) using 1 <;>
    first | rfl | (norm_num <;> ring)


theorem exercise295Times :
    (1/(1+2^2):ℝ) = 1/5 ∧ (1/(1+4^2):ℝ) = 1/17 ∧ (1/(1+6^2):ℝ) = 1/37 ∧
    (-2*2/(1+2^2)^2:ℝ) = -4/25 ∧ (-2*4/(1+4^2)^2:ℝ) = -8/289 ∧
    (-2*6/(1+6^2)^2:ℝ) = -12/1369 := by norm_num

theorem exercise296Rate :
    HasDerivAt (fun t : ℝ => (arctan (225 / t)))
      (-225/(272^2+225^2)) (272:ℝ) := by
  convert (((hasDerivAt_const (272:ℝ) (225 : ℝ)).div (hasDerivAt_id' (272:ℝ)) (show (272:ℝ) ≠ 0 by norm_num)).arctan) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise297Rate :
    HasDerivAt (fun t : ℝ => (arcsin (75 / t)))
      (1/√(1-(75/90:ℝ)^2)*(-75/90^2)) (90:ℝ) := by
  convert ((Real.hasDerivAt_arcsin (x := (75 / (90:ℝ))) (by norm_num) (show (75 / (90:ℝ)) ≠ 1 by norm_num)).comp (90:ℝ) ((hasDerivAt_const (90:ℝ) (75 : ℝ)).div (hasDerivAt_id' (90:ℝ)) (show (90:ℝ) ≠ 0 by norm_num))) using 1 <;>
    first | rfl | (norm_num <;> ring)

theorem exercise298Rate (x : ℝ) (distance : x^2+2000^2=5000^2) :
    HasDerivAt (fun t : ℝ => arctan (t/2000)) (1/12500) x := by
  convert exercise298 x using 1
  rw [show (x/2000)^2 = x^2/4000000 by ring, show x^2 = 21000000 by linarith]
  norm_num

def viewingRate (x : ℝ) := 10/(100+x^2)-40/(1600+x^2)

theorem exercise299Rate (x : ℝ) :
    HasDerivAt (fun t : ℝ => (π/2-arctan (t/40))-(π/2-arctan (t/10))) (viewingRate x) x := by
  convert exercise299 x using 1
  unfold viewingRate
  field_simp
  <;> ring

theorem exercise299Samples :
    viewingRate 5 = 11250/203125 ∧
    viewingRate 10 = 9000/340000 ∧
    viewingRate 15 = 5250/593125 ∧
    viewingRate 20 = 0/1000000 ∧
    viewingRate 25 = -6750/1613125 ∧
    viewingRate 30 = -15000/2500000 ∧
    viewingRate 35 = -24750/3743125 ∧
    viewingRate 40 = -36000/5440000 := by norm_num [viewingRate]

theorem exercise299Signs (x : ℝ) (hp : 0 < x) :
    (0 < viewingRate x ↔ x < 20) ∧ (viewingRate x = 0 ↔ x = 20) ∧
    (viewingRate x < 0 ↔ 20 < x) := by
  unfold viewingRate
  rw [sub_pos, sub_eq_zero, sub_neg, div_lt_div_iff₀ (by positivity) (by positivity),
    div_eq_div_iff (by positivity) (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  refine ⟨?_,?_,?_⟩ <;> constructor <;> intro h <;> nlinarith

end PhysicsDegree.Derivatives.Inverse
end
