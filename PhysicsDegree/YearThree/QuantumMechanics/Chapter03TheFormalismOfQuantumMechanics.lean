import Std

/-! # The Formalism of Quantum Mechanics -/

namespace PhysicsDegree.YearThree.QuantumMechanics.Chapter03

/-- Commuting operators preserve each other's eigenvectors up to a possible
zero image, provided the second operator respects scalar multiplication. -/
theorem invariantEigenspace {V : Type} (A B scale : V → V)
    (commute : ∀ x, A (B x) = B (A x))
    (linear : ∀ x, B (scale x) = scale (B x))
    (v : V) (eigen : A v = scale v) :
    A (B v) = scale (B v) := by rw [commute, eigen, linear]

/-- Distinct eigenvalues of a symmetric operator force the inner product
of their eigenvectors to vanish, using the two matrix elements
(eigenstates, chapter PDF p. 6). -/
theorem distinctEigenvalues (a b overlap left right : Rat)
    (symmetry : left = right) (ha : left = a*overlap)
    (hb : right = b*overlap) (distinct : a ≠ b) : overlap = 0 := by
  have prod : (a-b)*overlap = 0 := by grind
  have nonzero : a-b ≠ 0 := by grind
  exact (Rat.mul_eq_zero.mp prod).resolve_left nonzero

/-- Real two-level amplitudes, a rational submodel of a qubit. -/
structure State where
  up : Rat
  down : Rat

def overlapOf (u v : State) : Rat := u.up*v.up + u.down*v.down

def normalized (u : State) : Prop := overlapOf u u = 1

structure Gate where
  cosine : Rat
  sine : Rat
  unitCircle : cosine*cosine + sine*sine = 1

def act (g : Gate) (u : State) : State :=
  ⟨g.cosine*u.up - g.sine*u.down, g.sine*u.up + g.cosine*u.down⟩

def circuit : List Gate → State → State
  | [], u => u
  | g :: gs, u => circuit gs (act g u)

def inverseGate (g : Gate) : Gate :=
  ⟨g.cosine, -g.sine, by
    have h := g.unitCircle
    grind⟩

theorem gateOverlap (g : Gate) (u v : State) :
    overlapOf (act g u) (act g v) = overlapOf u v := by
  calc
    _ = (g.cosine*g.cosine + g.sine*g.sine)*overlapOf u v := by
      simp only [act, overlapOf]
      grind
    _ = _ := by rw [g.unitCircle]; grind

theorem circuitOverlap (gs : List Gate) (u v : State) :
    overlapOf (circuit gs u) (circuit gs v) = overlapOf u v := by
  induction gs generalizing u v with
  | nil => rfl
  | cons g gs ih => rw [circuit, circuit, ih, gateOverlap]

theorem circuitNormalized (gs : List Gate) (u : State) (h : normalized u) :
    normalized (circuit gs u) := by
  unfold normalized
  rw [circuitOverlap]
  exact h

theorem circuitOrthogonal (gs : List Gate) (u v : State) (orth : overlapOf u v = 0) :
    overlapOf (circuit gs u) (circuit gs v) = 0 := by rw [circuitOverlap, orth]

theorem inverseAction (g : Gate) (u : State) : act (inverseGate g) (act g u) = u := by
  cases u with
  | mk x y =>
    simp only [act, inverseGate, State.mk.injEq]
    constructor
    · calc
        _ = (g.cosine*g.cosine + g.sine*g.sine)*x := by grind
        _ = _ := by rw [g.unitCircle]; grind
    · calc
        _ = (g.cosine*g.cosine + g.sine*g.sine)*y := by grind
        _ = _ := by rw [g.unitCircle]; grind

theorem circuitAppend (gs hs : List Gate) (u : State) :
    circuit (gs ++ hs) u = circuit hs (circuit gs u) := by
  induction gs generalizing u with
  | nil => rfl
  | cons g gs ih => exact ih (act g u)

theorem undoCircuit (gs : List Gate) (u : State) :
    circuit (gs.reverse.map inverseGate) (circuit gs u) = u := by
  induction gs generalizing u with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, List.map_append, circuitAppend, circuit, ih]
    exact inverseAction g u

/-- No sequence of these gates can merge distinct input states. -/
theorem circuitInjective (gs : List Gate) (u v : State)
    (eq : circuit gs u = circuit gs v) : u = v := by
  calc
    u = circuit (gs.reverse.map inverseGate) (circuit gs u) := (undoCircuit gs u).symm
    _ = circuit (gs.reverse.map inverseGate) (circuit gs v) := by rw [eq]
    _ = v := undoCircuit gs v

end PhysicsDegree.YearThree.QuantumMechanics.Chapter03
