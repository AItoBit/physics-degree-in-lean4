import Std

/-! # Forces -/

namespace PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter02

/-- Work of the average spring force equals the decrease in elastic energy, doubled. -/
theorem springWork (k x y : Rat) :
    (-k*x-k*y)*(y-x)=k*x^2-k*y^2 := by grind

end PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter02
