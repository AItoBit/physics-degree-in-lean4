import Std

/-! # Geometrical Optics -/

namespace PhysicsDegree.YearThree.BScOptics.Chapter02

/-- Snell's law implies equal angle sines across an index-matched interface. -/
theorem matchedIndex (n incident transmitted : Rat) (hn : n ≠ 0)
    (h : n * incident = n * transmitted) : incident = transmitted := by
  have prod : (incident-transmitted)*n = 0 := by grind
  have hz := (Rat.mul_eq_zero.mp prod).resolve_right hn
  grind

/-- Two successive Snell relations for parallel interfaces eliminate the middle
index, regardless of its value (chapter PDF p. 1). -/
theorem parallelInterfaces (n₁ n₂ n₃ s₁ s₂ s₃ : Rat)
    (first : n₁*s₁ = n₂*s₂) (second : n₂*s₂ = n₃*s₃) :
    n₁*s₁ = n₃*s₃ := first.trans second

/-- Paraxial ray in a uniform medium, represented by height and signed slope. -/
structure Ray where
  height : Rat
  slope : Rat

/-- Two elementary operations of a paraxial optical system. Lens power
is the reciprocal of focal length with its optical sign. -/
inductive Element where
  | gap (distance : Rat)
  | lens (power : Rat)

def propagate : Element → Ray → Ray
  | .gap d, r => ⟨r.height + d*r.slope, r.slope⟩
  | .lens p, r => ⟨r.height, r.slope - p*r.height⟩

def traceRay : List Element → Ray → Ray
  | [], r => r
  | e :: es, r => traceRay es (propagate e r)

def invertElement : Element → Element
  | .gap d => .gap (-d)
  | .lens p => .lens (-p)

def reverseSystem (es : List Element) : List Element :=
  es.reverse.map invertElement

/-- Signed area of the two columns in the height-slope diagram. -/
def rayArea (r s : Ray) : Rat :=
  r.height*s.slope - s.height*r.slope

theorem traceAppend (xs ys : List Element) (r : Ray) :
    traceRay (xs ++ ys) r = traceRay ys (traceRay xs r) := by
  induction xs generalizing r with
  | nil => rfl
  | cons e es ih => exact ih (propagate e r)

theorem elementReversible (e : Element) (r : Ray) :
    propagate (invertElement e) (propagate e r) = r := by
  cases r
  cases e <;> simp only [propagate, invertElement, Ray.mk.injEq] <;> grind

/-- Traversing the inverse elements in reverse order reconstructs an
incident ray for an arbitrary finite system. -/
theorem retrace (es : List Element) (r : Ray) :
    traceRay (reverseSystem es) (traceRay es r) = r := by
  induction es generalizing r with
  | nil => rfl
  | cons e es ih =>
    have step : reverseSystem (e :: es) = reverseSystem es ++ [invertElement e] := by
      simp [reverseSystem]
    rw [step, traceAppend]
    simp only [traceRay, ih]
    exact elementReversible e r

theorem traceInjective (es : List Element) (r s : Ray)
    (same : traceRay es r = traceRay es s) : r = s := by
  calc
    r = traceRay (reverseSystem es) (traceRay es r) := (retrace es r).symm
    _ = traceRay (reverseSystem es) (traceRay es s) := by rw [same]
    _ = s := retrace es s

theorem elementPreservesArea (e : Element) (r s : Ray) :
    rayArea (propagate e r) (propagate e s) = rayArea r s := by
  cases e <;> simp only [rayArea, propagate] <;> grind

/-- The paraxial optical invariant survives every finite train of thin
lenses and gaps in the same medium. -/
theorem tracePreservesArea (es : List Element) (r s : Ray) :
    rayArea (traceRay es r) (traceRay es s) = rayArea r s := by
  induction es generalizing r s with
  | nil => rfl
  | cons e es ih =>
    rw [traceRay, traceRay, ih, elementPreservesArea]

/-- At the back focal plane all incident parallel rays of a given
slope converge to the same height. -/
theorem backFocalPlane (f p : Rat) (inv : f*p = 1) (r : Ray) :
    (traceRay [.lens p, .gap f] r).height = f*r.slope := by
  simp only [traceRay, propagate]
  calc
    _ = (1-f*p)*r.height + f*r.slope := by grind
    _ = _ := by rw [inv]; grind

theorem parallelFocus (f p : Rat) (inv : f*p = 1) (r s : Ray)
    (parallel : r.slope = s.slope) :
    (traceRay [.lens p, .gap f] r).height =
      (traceRay [.lens p, .gap f] s).height := by
  rw [backFocalPlane f p inv, backFocalPlane f p inv, parallel]

end PhysicsDegree.YearThree.BScOptics.Chapter02
