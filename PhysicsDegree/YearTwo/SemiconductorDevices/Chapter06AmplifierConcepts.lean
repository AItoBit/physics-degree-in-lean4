import Std

/-! # Amplifier Concepts -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter06

/-- Voltage gains multiply in an unloaded cascade. -/
theorem cascadeGain (a b v : Rat) :
    b*(a*v)=(b*a)*v := by grind

/-- Power gain factors into voltage and current gains. (Topic reference, chapter PDF p. 1.) -/
theorem powerGain (a b v i : Rat) :
    (a*v)*(b*i)=(a*b)*(v*i) := by grind

/-- Affine small-signal stage including its operating-point offset. -/
structure Stage where
  gain : Rat
  bias : Rat

def output (s : Stage) (v : Rat) : Rat := s.gain*v+s.bias

def connect (first second : Stage) : Stage :=
  ⟨second.gain*first.gain, second.gain*first.bias + second.bias⟩

theorem connectedOutput (a b : Stage) (x : Rat) :
    output (connect a b) x = output b (output a x) := by
  simp only [output, connect]
  grind

def network : List Stage → Stage
  | [] => ⟨1,0⟩
  | s::ss => connect s (network ss)

def propagate : List Stage → Rat → Rat
  | [], v => v
  | s::ss, v => propagate ss (output s v)

theorem equivalentStage (ss : List Stage) (x : Rat) :
    propagate ss x = output (network ss) x := by
  induction ss generalizing x with
  | nil => simp only [propagate, network, output]; grind
  | cons s ss ih => rw [propagate, ih, network, connectedOutput]

theorem cascadeConnection (a b : List Stage) (x : Rat) :
    propagate (a++b) x = propagate b (propagate a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, propagate, ih]

theorem smallSignalGain (ss : List Stage) (x delta : Rat) :
    propagate ss (x+delta) - propagate ss x = (network ss).gain*delta := by
  rw [equivalentStage, equivalentStage]
  unfold output
  grind

/-- Repeated stages yield a geometric voltage gain regardless of bias. -/
theorem repeatedGain (s : Stage) (n : Nat) :
    (network (List.replicate n s)).gain = s.gain^n := by
  induction n with
  | zero => simp [network]
  | succ n ih =>
    simp only [List.replicate_succ, network, connect, ih, Rat.pow_succ]

theorem repeatedSignal (s : Stage) (n : Nat) (x delta : Rat) :
    propagate (List.replicate n s) (x+delta) -
      propagate (List.replicate n s) x = s.gain^n*delta := by
  rw [smallSignalGain, repeatedGain]

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter06
