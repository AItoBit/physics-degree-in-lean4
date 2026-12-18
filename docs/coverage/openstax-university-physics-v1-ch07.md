# University Physics Volume 1, chapter 7 · Work and kinetic energy

Source pages refer to the 32-page PDF identified in [Sources.csv](../../Sources.csv). Search the [Lean source](../../RealAnalysis/RealAnalysis.lean) for each declaration. The [audit](../../RealAnalysis/Audit.lean) checks their dependencies.

## Sections and examples

| Pages | Examples | Evidence |
| --- | --- | --- |
| 2–11 | 7.1–7.5 | `planarWaypoint`, `mowerWork`, `couchWork`, `bookGravityWork`, `curvedPathSlopes`, `parabolicWork`, `cubicWork`, `additionalSpringWork` |
| 12–15 | 7.6–7.8 | `translationalNonnegative`, `momentumEnergy`, `energyFrameShift`, `athleteAsteroidNeutron`, `subwayEnergies`, `basketballEnergies` |
| 15–19 | 7.9–7.10 | `kineticPower`, `variableForceWorkEnergy`, `loopContact`, `stoppingForce` |
| 19–22 | 7.11–7.12 | `planarPower`, `pullUpPower`, `uphillPower` |

The variable-force theorem assumes a differentiable one-dimensional velocity and a continuous force related to acceleration by Newton's law. The path examples integrate the planar scalar product. Example 7.11 distinguishes the sum of work magnitudes from signed net work.

## End-of-chapter items

* Questions 1–22 use `workQuestion01` through `workQuestion22`. Empirical and interpretive questions have mathematical models with hypotheses in the comments.
* Problems 23–108 use `workProblem23` through `workProblem108`. Suffixes distinguish extra parts. For example, `workProblem62Curve` uses the 4 m height from the diagram and `workProblem62` treats the horizontal segment.
* We use SI values, 9.80 m/s² for unspecified terrestrial gravity, 746 W per horsepower, metric tonnes in problem 46 and 365 days per year. Problem 79 leaves electron mass as a parameter. Problem 82 distinguishes rated input from usable output.
* For 102–105 the two Cartesian differentials are parametrized by the angle along each circle. The proof reduces the work density to a trigonometric expression and integrates it. This shares a parametrization across both methods. A separate derivation integrating a Cartesian graph with a vertical tangent is still open.
* Problem 43 has both a conditional area computation and a direct integral proof in `workProblem43Exact`. Problem 106 checks a differentiable candidate for positive times. `launchUnique` and `workProblem106Distance` then give the distance for any continuous trajectory with nonnegative velocity satisfying the energy balance, including the initial endpoint. Problems 45 and 52 establish mechanical comparisons. A metabolic or injury prediction would need additional models.

Coverage remains partial. The index establishes a correspondence by number. Many numerical proofs start after the physical reduction, some graph areas are read by hand, and the chapter still needs a clause-by-clause review including intermediate checks and rounding.
