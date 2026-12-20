# Physics Degree in Lean 4

An undergraduate physics curriculum organized by year, book and chapter. Start with the [chapter index](Chapters.md) or browse [Year One](PhysicsDegree/YearOne), [Year Two](PhysicsDegree/YearTwo), [Year Three](PhysicsDegree/YearThree) and [Year Four](PhysicsDegree/YearFour).

| Year | Books or guides | Chapter modules | Lab modules |
| --- | ---: | ---: | ---: |
| One | 7 | 67 | 0 |
| Two | 9 | 86 | 1 |
| Three | 6 | 41 | 0 |
| Four | 6 | 52 | 0 |
| Total | 28 | 246 | 1 |

**Coverage is partial throughout.** Every module starts with a result related to its topic. Some are elementary identities used in a derivation. Others prove a special case, a discrete model or a consequence of stated assumptions. No chapter is claimed complete. The [source inventory](Sources.csv) also records 27 front matter files, 77 supplements and one chapter file containing a bibliography. These have no assigned proof obligations. Original PDFs stay outside Git.

The [section map](CalculusAndPhysicsSections.csv) covers the numbered outlines of the three Calculus and three University Physics volumes. In that initial mapping of 401 sections, 100 have a related lemma and 301 have no mapped result. These topic links predate the continuous models. See the [oscillations ledger](docs/coverage/openstax-university-physics-v1-ch15.md) for updated examples, exercises and remaining gaps. The other 22 books and guides currently have chapter-level tracking.

The [University Physics exercise index](docs/coverage/UniversityPhysicsExercises.csv) records 4,647 end-of-chapter item numbers in 44 chapters. Page numbers start at one in each chapter PDF. The 181 nonempty rows in the last column link to related proofs for volume 1 chapters 7 and 15. Empty cells indicate no mapping yet. Subparts are grouped under the printed number. These links do not certify every subpart.

## Calculus Volume 1 · Applications of Integration

The [chapter guide](docs/coverage/IntegralApplications.md) links the [seven modules](RealAnalysis/IntegralApplications.lean) to the source by page. From `RealAnalysis`, run `python3 check_integral_applications.py generate` to refresh links and the [axiom audit](RealAnalysis/IntegralApplicationsAudit.lean).

## Calculus Volume 1 · Integration

The [numbered guide](docs/coverage/Integration.md) links the [five analysis modules](RealAnalysis/Integration.lean) to the PDF. Run `python3 check_integration.py generate` from `RealAnalysis` after changing the proofs to regenerate the links and the [axiom audit](RealAnalysis/IntegrationAudit.lean).

## Calculus Volume 1 · Applications of Derivatives

The [chapter guide](docs/coverage/Applications.md) links the [Lean library](RealAnalysis/Applications.lean) to the source by page. Run `python3 check_applications.py generate` from `RealAnalysis` to regenerate the coverage links and [axiom audit](RealAnalysis/ApplicationsAudit.lean).

## Calculus Volume 1 · Derivatives

The [chapter guide](docs/coverage/Derivatives.md) maps examples, checkpoints, theorems and exercises to the [Lean library](RealAnalysis/Derivatives.lean). Run `python3 check_derivatives.py generate` from `RealAnalysis` to regenerate the coverage links and [axiom audit](RealAnalysis/DerivativesAudit.lean).

## Calculus Volume 1 · Limits

The [chapter guide](docs/coverage/Limits.md) maps numbered material to the [Lean library](RealAnalysis/Limits.lean). Run `python3 check_limits.py generate` from `RealAnalysis` to regenerate the coverage links and [axiom audit](RealAnalysis/LimitsAudit.lean).

## Calculus Volume 1 · Functions and Graphs

The [chapter guide](docs/coverage/FunctionsAndGraphs.md) links all 41 examples, 35 checkpoints and 336 exercises to Lean declarations. See its source notes for graph interpretations and remaining checks. The [chapter library](RealAnalysis/FunctionsAndGraphs.lean) builds alongside the real analysis package. After editing a chapter module, run `python3 check_functions.py generate` from `RealAnalysis` to refresh links and audit targets.

## Verification status

The [Linux verification workflow](https://github.com/AItoBit/physics-degree-in-lean4/actions/workflows/verify.yml) runs on pushes and pull requests. Check the run for the specific commit you use. Each run builds the library and checks axiom reports for the 708 core declarations and 360 real analysis theorems. A separate [chapter audit](RealAnalysis/FunctionsAudit.lean) covers Functions and Graphs. The [coverage table](Coverage.csv) lists the core results by module. The [analysis audit](RealAnalysis/Audit.lean) lists the additional theorems. The coverage table’s status column describes how much of the source is represented, independently of compilation.

Run `pwsh -File Verify.ps1 -InventoryOnly` to check the inventory separately. This checks names and source structure only.

## Build and inspect

Use the Lean version in [lean-toolchain](lean-toolchain). The core uses only the bundled standard library. From the repository root run

```sh
lake build
lake env lean Audit.lean
```

With PowerShell 7, `pwsh -File Verify.ps1` also checks the inventory and the audit targets, writes `.lake/Audit.log` and checks reported axioms against `propext`, `Quot.sound` and `Classical.choice`. The library root imports every chapter. The audit imports that root and requests the type and axiom dependencies of each theorem.

## Real analysis and continuous mechanics

The [companion Lean package](RealAnalysis/RealAnalysis.lean) pins Lean and Mathlib v4.37.0. It covers derivatives, real limits, oriented integrals, Newtonian motion, uniqueness of harmonic oscillator trajectories and mechanical power balance. The second CI job builds it separately from the Lean 4.37.1 core.

```sh
cd RealAnalysis
lake update
lake exe cache get Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics Mathlib.Analysis.Calculus.LocalExtr.Basic Mathlib.Analysis.Calculus.Deriv.Abs Mathlib.Analysis.Calculus.MeanValue Mathlib.Analysis.Calculus.Deriv.MeanValue Mathlib.Analysis.Calculus.LHopital Mathlib.Analysis.Calculus.Deriv.ZPow Mathlib.Analysis.Calculus.Deriv.Inverse Mathlib.Analysis.SpecialFunctions.Pow.Deriv Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv Mathlib.Analysis.SpecialFunctions.Sqrt Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc Mathlib.Topology.Algebra.Polynomial Mathlib.NumberTheory.Real.Irrational Mathlib.Tactic.FunProp Mathlib.Analysis.SpecialFunctions.Pow.Continuity Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Topology.Algebra.Order.Field Mathlib.Analysis.Calculus.Deriv.Slope Mathlib.Algebra.Polynomial.Degree.Operations Mathlib.Analysis.Complex.ExponentialBounds Mathlib.Analysis.SpecialFunctions.Log.Base Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse Mathlib.Analysis.Real.Pi.Bounds Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan Mathlib.Tactic.Positivity Mathlib.Tactic.NormNum Mathlib.LinearAlgebra.FiniteDimensional.Lemmas Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds Mathlib.Analysis.SpecialFunctions.Integrals.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.FieldSimp
lake build
lake env lean Audit.lean > audit.log
python3 verify.py
lake env lean FunctionsAudit.lean > functions.log
python3 check_functions.py verify
lake env lean LimitsAudit.lean > limits.log
python3 check_limits.py verify
python3 limits_tables.py verify
lake env lean DerivativesAudit.lean > derivatives.log
python3 check_derivatives.py verify
python3 derivative_applications.py verify
lake env lean ApplicationsAudit.lean > applications.log
python3 check_applications.py verify
python3 iterations.py verify
lake env lean IntegrationAudit.lean > integration.log
python3 check_integration.py verify
python3 integration_estimates.py verify
lake env lean IntegralApplicationsAudit.lean > integral_applications.log
python3 check_integral_applications.py verify
python3 integral_models.py verify
```

## Reading the mathematics

Exact rational arithmetic keeps the algebra explicit. It does not provide completeness of the real line, physical dimensions, experimental validity, or a theory of integration. A variable representing a physical quantity is a numerical coordinate in fixed compatible units. Hypotheses encode the laws being used. Algebraic identities can hold for inputs outside their intended physical range.

| Example | What is proved | Source location |
| --- | --- | --- |
| [Limits](PhysicsDegree/YearOne/CalculusVol1Alternative/Chapter02Limits.lean) and [derivatives](PhysicsDegree/YearOne/CalculusVol1Alternative/Chapter03Derivatives.lean) | A punctured rational limit gives the derivative of the square at every rational point. | Calculus Vol. 1, ch. 2, PDF pp. 84–85 for limit exercises, ch. 3, p. 36 for the square rule |
| [Geometric sums](PhysicsDegree/YearOne/CalculusVol2/Chapter05SequencesAndSeries.lean) | An induction covers every finite length, including zero, without dividing by one minus the ratio. Infinite convergence remains open here. | Calculus Vol. 2, ch. 5, PDF p. 30 |
| [Work and energy](PhysicsDegree/YearOne/UniversityPhysicsVol1/Chapter07WorkAndKineticEnergy.lean) | The one-dimensional constant-acceleration equations imply twice the work equals the change in twice the kinetic energy. | University Physics Vol. 1, §§3.4 and 7.3, ch. 7 PDF p. 16 |
| [Markov chains](PhysicsDegree/YearTwo/IntroductionToProbability/Chapter11MarkovChains.lean) | A two-state transition preserves total mass for every iteration. Nonnegativity is a separate question. | Introduction to Probability, ch. 11, PDF pp. 2–3 |
| [Quantum foundations](PhysicsDegree/YearThree/TopicsInQuantumMechanics/Chapter05QuantumFoundations.lean) | A deterministic binary assignment scores ±2. Summing yields both bounds for any finite list of assignments. | Topics in Quantum Mechanics, §5.1.3, PDF p. 8 |
| [Special relativity](PhysicsDegree/YearFour/GeneralRelativity/Chapter01SpecialRelativityAndFlatSpacetime.lean) | Normalized rational boosts in one spatial dimension compose and preserve the interval. | General Relativity, ch. 1, PDF pp. 5–6 |

Page numbers refer to the supplied chapter PDFs, counting from one. The table identifies starting points for comparison. The exact statements and proofs are in the linked modules. Additional page pointers in module comments locate the topic. Unless explicitly stated, a result may specialize a model or supply an intermediate lemma.

Detailed comparisons cover [dimensional analysis](docs/coverage/dynamics-and-relativity-ch03.md), [work and kinetic energy](docs/coverage/openstax-university-physics-v1-ch07.md) and [oscillations](docs/coverage/openstax-university-physics-v1-ch15.md).

## Longer proof chains

- [Integration](PhysicsDegree/YearOne/CalculusVol1Alternative/Chapter05Integration.lean) proves linearity and exactness of trapezoidal sums on affine functions for arbitrary finite partitions.
- [Straight-line motion](PhysicsDegree/YearOne/UniversityPhysicsVol1/Chapter03MotionAlongAStraightLine.lean) proves composition, reversibility and conservation for constant acceleration.
- [Probability](PhysicsDegree/YearTwo/IntroductionToProbability/Chapter08LawOfLargeNumbers.lean) derives a finite Chebyshev bound for arbitrary nonnegative atomic weights. The Markov chapter studies stationary distributions over all time steps.
- [Quantum foundations](PhysicsDegree/YearThree/TopicsInQuantumMechanics/Chapter05QuantumFoundations.lean) excludes deterministic local ensembles with a specified CHSH violation.
- [Relativity](PhysicsDegree/YearFour/GeneralRelativity/Chapter01SpecialRelativityAndFlatSpacetime.lean) constructs an inverse boost and derives injectivity.

## Extending a chapter

1. Locate the file using the English title and SHA-256 digest in the inventory. Check the source assumptions, conventions, domain and boundary cases.
2. Add definitions and theorems inside the existing namespace. Import earlier chapters directly when using their results. Record the section and any model restrictions.
3. Run `pwsh -File UpdateIndex.ps1` to regenerate [Audit.lean](Audit.lean) and the coverage table, then run verification. The inventory names the initial theorem of each module.
4. Prioritize real analysis and dimensional quantities for the next layer. Use the Mathlib package for statements that require the continuum.
