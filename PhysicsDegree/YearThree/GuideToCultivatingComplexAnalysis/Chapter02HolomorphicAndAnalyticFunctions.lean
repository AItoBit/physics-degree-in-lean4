import Std

/-! # Holomorphic and Analytic Functions -/

namespace PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter02

/-- Under the Cauchy–Riemann equations the real Jacobian equals the squared
modulus of the complex derivative. -/
theorem cauchyRiemannJacobian (ux uy vx vy : Rat)
    (h : ux = vy) (k : uy = -vx) :
    ux*vy - uy*vx = ux*ux + vx*vx := by grind

end PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter02
