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

## Verification status

The inventory check covers 247 modules and 255 theorem declarations. The Lean build and axiom audit are pending. The initial Windows environment blocked the native toolchain. A GitHub Actions workflow is included for a Linux build when the repository is hosted. Run `pwsh -File Verify.ps1 -InventoryOnly` to check the inventory separately.

## Build and inspect

Use the Lean version in [lean-toolchain](lean-toolchain). Only the bundled standard library is needed. From the repository root run

```sh
lake build
lake env lean Audit.lean
```

With PowerShell 7, `pwsh -File Verify.ps1` also checks the inventory and the audit targets, writes `.lake/Audit.log` and checks reported axioms against `propext`, `Quot.sound` and `Classical.choice`. The library root imports every chapter. The audit imports that root and requests the type and axiom dependencies of each theorem.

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

Page numbers refer to the supplied chapter PDFs, counting from one. The table identifies starting points for comparison. The exact statements and proofs are in the linked modules. Other entries in the index establish topic correspondence only.

## Extending a chapter

1. Locate the file using the English title and SHA-256 digest in the inventory. Check the source assumptions, conventions, domain and boundary cases.
2. Add definitions and theorems inside the existing namespace. Import earlier chapters directly when using their results. Record the section and any model restrictions.
3. Add a `#check` and `#print axioms` pair to [Audit.lean](Audit.lean) and run verification. The inventory names the initial theorem of each module.
4. Prioritize real analysis and dimensional quantities for the next layer. Introduce a pinned compatible Mathlib dependency when extending beyond the current standard-library models.
