# Dynamics and Relativity, chapter 3 · Dimensional analysis

The chapter spans PDF pages 1–8 (printed pages 40–47). It has worked applications and no separate exercise set. See the [Lean source](../../RealAnalysis/RealAnalysis.lean) and [input digests](../../Sources.csv).

| Pages | Mathematical claim | Declarations |
| --- | --- | --- |
| 1 | Mass, length and time exponents add in products and scale in powers. Newtonian force, kinetic energy, gravitation and action have the displayed dimensions. | `Dimension`, `dimProduct`, `dimPower`, `mechanicsDimensions` |
| 2 | A Taylor expression including first and second powers with dimensionless coefficients needs a dimensionless argument. | `dimensionlessArgument` |
| 2–3 | Covariance under unit changes reduces the output to a scale factor and a function of normalized inputs. | `bridgmanScaling`, `normalizedInputsInvariant`, `independentScaling` |
| 3–4 | Pendulum exponents and the period ratio for fixed initial angle and gravity | `pendulumDimensionLaw`, `equalAngleRatio` |
| 4–5 | Dimensionless monomials form a kernel. The dimension is the number of variables minus the rank. Every other representation differs by a kernel element. | `buckinghamCount`, `dimensionSolutions` |
| 5 | Time relative to the linear drag scale | `dragTimeDimension` |
| 6 | Uniqueness of the density, radius and time powers for any target dimension | `similarityExponents` |
| 7 | Rowing under geometric similarity, equal power per rower and negligible hull mass | `rowingSpeedLaw` |
| 7–8 | Natural units of length, time, mass and energy | `naturalUnitExponents`, `planckDimensions` |

The scaling statements use log coordinates for positive quantities. The finrank statement counts independent exponent vectors. It does not assert statistical independence. The normalizing map in the invariance result is a left inverse. The source's numerical estimates, empirical rowing comparison, historical comments and physical interpretation of Planck scales are outside these proofs. The general dimensional algebra does not enforce units on the separate numerical mechanics examples.
