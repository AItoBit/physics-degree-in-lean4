import Std

/-! # The Fundamentals of Statistical Mechanics -/

namespace PhysicsDegree.YearFour.StatisticalPhysics.Chapter01

/-- Two independent binary systems have a factorized partition sum. -/
theorem partitionProduct (a b c d : Rat) :
    a*c + a*d + b*c + b*d = (a+b)*(c+d) := by grind

/-- For two normalized weights the variance reduces to the product
of probabilities times the squared energy gap. -/
theorem binaryVariance (p x y : Rat) :
    p*x^2+(1-p)*y^2-(p*x+(1-p)*y)^2 = p*(1-p)*(x-y)^2 := by grind

/-! ## Independent two-level sites

The two rational weights of each site are supplied directly.
The identities apply to arbitrary weights and require no normalization. -/

structure Site where
  low : Rat
  high : Rat

def siteSum (s : Site) : Rat := s.low + s.high

/-- Sum over the two branches at each successive site. -/
def partition : List Site → Rat
  | [] => 1
  | s :: sites => s.low * partition sites + s.high * partition sites

/-- A single site's weight sum factors out of the full configuration sum. -/
theorem removeSite (s : Site) (sites : List Site) :
    partition (s :: sites) = siteSum s * partition sites := by
  rw [partition]
  unfold siteSum
  grind

/-- Combining arbitrary independent samples multiplies partition sums. -/
theorem joinSamples (xs ys : List Site) :
    partition (xs ++ ys) = partition xs * partition ys := by
  induction xs with
  | nil => simp [partition]
  | cons s xs ih =>
    rw [List.cons_append, removeSite, removeSite s xs, ih, Rat.mul_assoc]

/-- Every sample of individually normalized sites has unit mass. -/
theorem normalizedSample (xs : List Site) (h : ∀ s ∈ xs, siteSum s = 1) :
    partition xs = 1 := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    have ht : ∀ a ∈ xs, siteSum a = 1 := fun a ha => h a (by simp [ha])
    rw [removeSite, h s (by simp), ih ht, Rat.one_mul]

theorem identicalSites (s : Site) (n : Nat) :
    partition (List.replicate n s) = (siteSum s)^n := by
  induction n with
  | zero => simp [partition]
  | succ n ih =>
    rw [List.replicate_succ, removeSite, ih, Rat.pow_succ]
    grind

/-- A zero partition sum requires at least one zero site sum. -/
theorem vanishingPartition (xs : List Site) (h : partition xs = 0) :
    ∃ s ∈ xs, siteSum s = 0 := by
  induction xs with
  | nil => simp [partition] at h
  | cons s xs ih =>
    rw [removeSite] at h
    rcases Rat.mul_eq_zero.mp h with hs | hx
    · exact ⟨s, by simp, hs⟩
    · obtain ⟨t, ht, hz⟩ := ih hx
      exact ⟨t, by simp [ht], hz⟩

/-- Swap a pair of adjacent independent sites anywhere in a sample. -/
theorem exchangeSites (xs ys : List Site) (a b : Site) :
    partition (xs ++ (a :: b :: ys)) = partition (xs ++ (b :: a :: ys)) := by
  rw [joinSamples, joinSamples]
  simp only [removeSite]
  grind

/-- The unnormalized probability mass of a selected high state. -/
def selectedHigh (xs : List Site) (s : Site) (ys : List Site) : Rat :=
  partition xs * s.high * partition ys

/-- The selected site's marginal is independent of every other site.
The division-free statement also covers vanishing partition sums. -/
theorem highMarginal (xs ys : List Site) (s : Site) :
    selectedHigh xs s ys * siteSum s = s.high * partition (xs ++ (s :: ys)) := by
  rw [joinSamples, removeSite]
  unfold selectedHigh
  grind

end PhysicsDegree.YearFour.StatisticalPhysics.Chapter01
