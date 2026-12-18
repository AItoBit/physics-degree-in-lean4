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

## Continuous model and worked examples

This pass uses the chapter PDF with the SHA-256 digest recorded in Sources.csv. Page numbers below are local to the chapter. The [real analysis module](../../RealAnalysis/RealAnalysis.lean) contains the declarations in namespace `PhysicsDegree.RealAnalysis`. Use the matching commit's analysis job to check their proof status.

| PDF pages | Book material | Lean declarations and limits |
| --- | --- | --- |
| 2–9 | Frequency, period and phase, equations 15.1–15.11 | `frequencyTimesPeriod`, `springFrequencyLaw`, `displacementSlope`, `velocitySlope`, `leastPositivePeriod`, `equilibriumHasNoLeastPeriod`, `amplitudeAttained`, `speedAttained` |
| 8–11 | Harmonic initial value problem | `initialSolution`, `oscillatorUnique`, `solutionFormula`, `verticalEquilibrium`. Initial data are arbitrary and the frequency is nonzero. |
| 12–17 | Work and energy | `springWork`, `mechanicalPower`, `conservedEnergy`, `phaseCircle`. The conservation theorem uses unit mass and squared angular frequency as stiffness. |
| 18–21 | Circular projection | `circularRadius`, `circularProjection`, `circularTangent` |
| 22–28 | Pendulums | `pendulumTorque`, `smallAngleError`, `pendulumLinearSolution`, `physicalPendulumPeriod`, `torsionPeriod`. The error bound controls acceleration at one angle. The linear periods do not assert exact nonlinear periodicity. |
| 29–31 | Damping, equations 15.23–15.26 | `dampedNonpositivePower`, `dampedEnvelope`, `criticalMode`, `overdampedMode`. `linearEnvelopeDecay`, `underdampedDecay`, `criticalDecay` and `overdampedDecay` give displacement limits for the three forms. `dampedInitialExistence` constructs a solution for arbitrary position and velocity. `drivenUnique` uses forward and backward energy bounds for the difference between two solutions. `allFreePositionsDecay` proves decay for every free solution with positive coefficients. A settling-time comparison remains open. |
| 32–36 | Forced response, equations 15.27–15.29 | `forcedCoefficients`, `forcedHarmonic`, `forcedAmplitude`, `peakMinimum`, `secularResponse`. The coefficients specify phase implicitly. |
| 3 | Example 15.1 | `ultrasoundFrequency` |
| 8–9 | Example 15.2 | `blockFrequency`, `blockPeriod`, `blockInitialState`, `blockTrajectory`, `blockEnergy` |
| 23–24 | Example 15.3 | `recoverGravity`, `pendulumMeasurement` |
| 26–27 | Example 15.4 | `rodInertia`, `rodEndInertia`, `tunedBeam` |
| 28 | Example 15.5 | `torsionMeasurement` |
| 40–41 | Questions 1–3 | `hookeInitialData`, `commonPeriod`, `leastPositivePeriod`. With fixed linear dynamics, changing amplitude preserves the period. A large-angle pendulum lies outside this model. |
| 40 | 4–6 | `stifferFaster`, `heavierSlower`, `reducedSag`. Hold the remaining parameters fixed. Slow bouncing alone cannot identify truck mass if stiffness is unknown. |
| 40 | 7–8 | `springPotentialPositive`, `strictDissipation`, `compensatedLoss`. Instantaneous compensation is stronger than balance averaged over a clock cycle. |
| 40 | 9 | `drivenAmbiguity`. The same daily variation is compatible with either sign of stiffness under different external forcing. A stability diagnosis requires a perturbation model. |
| 41 | 10–11 | `verticalProjection`, `verticalEquilibrium`, `largerRadiusFaster`. A zero-phase cosine suits release from rest. Increasing radius at fixed angular speed increases peak speed. |
| 41 | 12–14 | `retunePendulum`, `longerPeriod`, `phaseConventions`, `phaseAccelerations`. Increase length with gravity. Thermal expansion slows the clock and contraction speeds it up. |
| 41 | 15, 17 | `dampedCosine`, `strictDissipation`, `allFreePositionsDecay`. In the viscous model the damper removes mechanical energy; convergence does not mean exact rest at a finite time. |
| 41 | 16(a–c) | `suspensionOverdampedSigns`, `suspensionUnderdampedSigns`, `suspensionCriticalSigns`, `dampedInitialExistence`. Release from positive displacement with zero initial velocity models the motion after the bump. The first and third regimes remain above equilibrium and have negative velocity; the underdamped motion alternates signs. Comparison of threshold-crossing times remains open. |
| 41 | 18 | `oppositeLoads`. Perfect phase cancellation illustrates why reducing synchronization reduces coherent forcing. Actual walking loads are more general. |
| 41 | 19 | `energyCannotBeConstant`, `conservedEnergy`. Five ideal models and corresponding losses are a spring with internal friction, a pendulum with air drag, a torsion fiber with hysteresis, an LC circuit with resistance and a tuning fork with acoustic radiation. Whether a loss is detectable requires measurement. |
| 41 | 20 | `detune`. Changing effective stiffness moves an undamped part away from resonance at a fixed engine frequency. |
| 41–42 | 21–39 | `exercise21` through `exercise39`, with `exercise30Calibration` and `exercise37Stretch`. |
| 42–44 | 40–57 | `problem40` through `problem57`, splitting 55 into a and b and 56 into a and bcd. |
| 44–45 | 58–69 | `problem58` through `problem69`. Some theorems assume the applicable physical balance or period law. |
| 45 | 70 | `problem70`, `problem70Exponential`, `buoyancyRoot`. Real trajectory and complex mode with characteristic root iN. |
| 45 | 71, force | `problem71` obtains the force as the negative spatial derivative of the potential. |
| 45 | 71, small displacement | `problem71Binomial` uses finite binomial expansions and gives the exact residual after subtracting the Hooke term. `problem71RemainderContinuous` and `problem71QuadraticError` make the local approximation quantitative. `problem71Hooke` is the independent derivative proof. |
| 45 | 72–73 | `problem72`, `problem73`. Clock rounding intervals and static compression of parallel springs. |

Use 9.80 m/s² for unspecified terrestrial gravity in numerical models. In 55(b) sticking at the first turning point can leave elastic energy. In 56 interpret the printed spring constant unit as N/m and use downward-positive displacement for a vertical spring. Each entry identifies mathematical evidence. A row can cover only part of a multi-part question.

Quantities here are real numerical values in compatible SI units. The example derivations retain exact expressions involving π. Explicit rounding certificates and a dimensional type system remain pending.

## Verified checkpoint

[Verify Lean run 50234847841](https://github.com/AItoBit/physics-degree-in-lean4/actions/runs/50234847841) checked the [pinned source](https://github.com/AItoBit/physics-degree-in-lean4/blob/7ec50ad886732fe81a12ab2d8a49223117fc96b5/RealAnalysis/RealAnalysis.lean) with both jobs passing: 247 standard-library modules, 708 theorems in that package, and 106 real-analysis theorems. In particular, this checkpoint includes the continuous initial-value problem, uniqueness, energy conservation, period minimality for nonzero amplitude, the small-angle error bound, the secular resonant response, and mathematical models of Examples 15.1–15.5. It does not certify declarations added in later commits or imply that the chapter is complete.

## Subpart audit pilot

The chapter-local page numbers below refer to the 46-page PDF pinned in [Sources.csv](../../Sources.csv) (SHA-256 `1ede09515b0ec0f53b571bd9b78317ff29effab10646f921e84627c3382993de`). The linked web sections identify the source items; the entries here do not certify a new comparison of every PDF page. The verification links identify the exact code checked, not the completeness of the chapter.

| Source ID and location | Required result or method | Lean evidence and dependencies | Status and remaining obligation |
| --- | --- | --- | --- |
| [71, force](https://openstax.org/books/university-physics-volume-1/pages/15-challenge-problems), p. 45 | Derive the radial force as the negative potential gradient. | `problem71` differentiates the two powers of the ratio using the quotient and power rules. It proves the derivative at every positive separation. [CI 50241580328](https://github.com/AItoBit/physics-degree-in-lean4/actions/runs/50241580328). | Force derivation proved. The location of the potential minimum, given in the exercise, is not asserted by this derivative theorem. |
| [71, small displacement](https://openstax.org/books/university-physics-volume-1/pages/15-challenge-problems), p. 45 | Use the binomial expansion, not just differentiation, to derive the linear restoring force. | `problem71Binomial`, `problem71RemainderContinuous`, `problem71QuadraticError`: expand the sixth and thirteenth powers and control the remainder near zero. For positive equilibrium separation `R`, the dimensionless displacement `e` gives the leading force `-(72*U/R)*e`, i.e. stiffness `72*U/R²` in physical displacement. [CI 50241580328](https://github.com/AItoBit/physics-degree-in-lean4/actions/runs/50241580328). | Binomial derivation and a local quadratic error bound proved. The model uses compatible SI numerical values, not a dimension-typed API. |
| [§15.5, return to equilibrium](https://openstax.org/books/university-physics-volume-1/pages/15-5-damped-oscillations), pp. 29–31 | Distinguish the motion regimes and quantify a comparison only after defining the initial data and what counts as settling. | `allFreePositionsDecay` proves a limit for positive mass, damping and stiffness; `suspensionCriticalSigns` and `suspensionOverdampedSigns` give positive position and negative velocity for positive-time release from rest. [CI 50256384585](https://github.com/AItoBit/physics-degree-in-lean4/actions/runs/50256384585). | **Partial.** For fixed mass and stiffness and identical positive-displacement, zero-velocity data, a strict ordering of first crossings of each positive threshold below the initial displacement is still to be proved. Measured settling is not implied. |

## Closing a section

The ledger above is an obligation map, not a finished line-by-line concordance. Expand it with equation, definition, example, and exercise identifiers before closing the section. Each substantive claim gets a faithful declaration or a checked reference to an equivalent imported result. Make domains, dimensions, idealizations, and approximations explicit. Formalize derivations and applicable worked examples, not just the final formula. Qualitative or empirical claims get an explicit model or a separately labelled evidence note, not a Lean theorem that pretends to validate a measurement. Compilation is necessary, not sufficient: compare the type and hypotheses to the source, then verify the exact proofs and audit dependencies. Keep a section partial when any substantive item lacks that evidence.
