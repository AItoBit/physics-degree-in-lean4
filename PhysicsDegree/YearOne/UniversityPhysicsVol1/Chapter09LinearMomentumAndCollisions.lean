import Std

/-! # Linear Momentum and Collisions -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter09

/-- Equal and opposite impulses conserve total momentum. -/
theorem collisionImpulse (p q j : Rat) :
    (p+j)+(q-j)=p+q := by grind

/-- For a sticking collision the loss in doubled kinetic energy times total mass is the reduced relative-speed expression. -/
theorem inelasticLoss (a b u v w : Rat)
    (h : (a+b)*w=a*u+b*v) : (a+b)*(a*u^2+b*v^2-(a+b)*w^2)=a*b*(u-v)^2 := by
  calc
    _ = (a+b)*(a*u^2+b*v^2)-((a+b)*w)^2 := by grind
    _ = _ := by rw [h]; grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter09
