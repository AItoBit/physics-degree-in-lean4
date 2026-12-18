import Std

/-! # Holomorphic and Analytic Functions -/

namespace PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter02

/-- Under the Cauchy–Riemann equations the real Jacobian equals the squared
modulus of the complex derivative. -/
theorem cauchyRiemannJacobian (ux uy vx vy : Rat)
    (h : ux = vy) (k : uy = -vx) :
    ux*vy - uy*vx = ux*ux + vx*vx := by grind

/-- The Cauchy–Riemann equations force perpendicular Jacobian columns
of equal length (chapter PDF p. 2). -/
theorem conformalColumns (ux uy vx vy : Rat) (h : ux = vy) (k : uy = -vx) :
    ux*uy+vx*vy = 0 ∧ ux^2+vx^2 = uy^2+vy^2 := by grind

end PhysicsDegree.YearThree.GuideToCultivatingComplexAnalysis.Chapter02
