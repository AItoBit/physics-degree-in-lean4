# Chapter 15 · Oscillations · coverage ledger

Source: [OpenStax University Physics Volume 1, chapter 15](https://openstax.org/books/university-physics-volume-1/pages/15-introduction). Use the exact edition in `Sources.csv` for the final equation, example and exercise concordance; the web headings identify the sections. **Status: partial.** The current rational midpoint demonstration is an optional numerical supplement, not a proof of the continuous model in the book.

| Source section | Obligation | Evidence at the start of the chapter pass |
| --- | --- | --- |
| [§15.1](https://openstax.org/books/university-physics-volume-1/pages/15-1-simple-harmonic-motion) | Define period, frequency, amplitude and phase; derive frequency/period conversions. Distinguish a period from the least positive period of a nonconstant solution. | Pending |
| §15.1 | From Hooke's law and Newton's second law, derive the ODE with positive mass and stiffness and prove its real-valued solution, velocity, acceleration, and arbitrary initial conditions. | Pending |
| §15.1 | Derive the spring frequency/period from mass and stiffness; show uniqueness and treat zero amplitudes separately. | Pending |
| [§15.2](https://openstax.org/books/university-physics-volume-1/pages/15-2-energy-in-simple-harmonic-motion) | Evaluate oriented spring work and identify the change in potential energy. | Real integral: `PhysicsDegree.RealAnalysis.springWork`. Rational `restoringForce` is a related identity, not the integral. The interpretation and edition cross-check still need audit. |
| §15.2 | Prove conservation for continuous trajectories from Newton's equation; derive turning-point energy and maximum speed for the nondegenerate oscillator. | Pending. A discrete normalized rotation preserves squared norm; do not count it here. |
| §15.2 | Shift a vertical spring to its gravitational equilibrium and derive the same effective spring law. | Pending |
| [§15.3](https://openstax.org/books/university-physics-volume-1/pages/15-3-comparing-simple-harmonic-motion-and-circular-motion) | Define uniform circular motion, prove that a coordinate projection solves the oscillator ODE, and recover velocity and acceleration with their signs. | Pending |
| [§15.4](https://openstax.org/books/university-physics-volume-1/pages/15-4-pendulums) | Derive the exact simple-pendulum equation and separate it from the linearized equation; state a proved small-angle error bound, not an exact equality of sine and angle. | Pending |
| §15.4 | Obtain small-amplitude periods of the simple, physical and torsional pendulums with the required mass, length, inertia and stiffness hypotheses. | Pending |
| [§15.5](https://openstax.org/books/university-physics-volume-1/pages/15-5-damped-oscillations) | Derive the linear viscous equation and energy dissipation; distinguish underdamped, critical and overdamped cases, prove each solution and its decay in the stated regime. | Pending |
| [§15.6](https://openstax.org/books/university-physics-volume-1/pages/15-6-forced-oscillations) | Derive the sinusoidally forced equation; exhibit the steady response amplitude and phase for positive damping. | Pending |
| §15.6 | Distinguish natural frequency from the displacement-amplitude peak with damping; treat the undamped resonance separately. | Pending |
| [Conceptual questions](https://openstax.org/books/university-physics-volume-1/pages/15-conceptual-questions), [problems](https://openstax.org/books/university-physics-volume-1/pages/15-problems), worked examples | Build an item-level concordance. Prove quantitative exercises with units and rounding specified; document the hypotheses of qualitative claims. | Pending |

## Closing a section

The ledger above is an obligation map, not a finished line-by-line concordance. Expand it with equation, definition, example, and exercise identifiers before closing the section. Each substantive claim gets a faithful declaration or a checked reference to an equivalent imported result. Make domains, dimensions, idealizations, and approximations explicit. Formalize derivations and applicable worked examples, not just the final formula. Qualitative or empirical claims get an explicit model or a separately labelled evidence note, not a Lean theorem that pretends to validate a measurement. Compilation is necessary, not sufficient: compare the type and hypotheses to the source, then verify the exact proofs and audit dependencies. Keep a section partial when any substantive item lacks that evidence.
