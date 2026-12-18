import Std

/-! # Forces -/

namespace PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter02

/-- Work of the average spring force equals the decrease in elastic energy, doubled. -/
theorem springWork (k x y : Rat) :
    (-k*x-k*y)*(y-x)=k*x^2-k*y^2 := by grind

/-- Two consecutive spring displacements give the same total work as the net displacement, doubled. (Topic reference, chapter PDF p. 1.) -/
theorem potentialTelescoping (x y z k : Rat) :
    (-k*x-k*y)*(y-x)+(-k*y-k*z)*(z-y)=k*x^2-k*z^2 := by grind

end PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter02
