# Calculus Volume 1 · Chapter 1 · Functions and Graphs

This index follows the 116-page chapter PDF in [Sources.csv](../../Sources.csv), SHA-256 `756de41814fa40cf5a5acb1bbfb405a970347b47e9bddb6f21d00a5500b73628`. Page numbers are counted from the first PDF page. The printed number is six greater. All chapter modules live under `PhysicsDegree.Calculus`. The two rational starter lemmas in the separate standard-library package are excluded from the counts here.

[Lean entry point](../../RealAnalysis/FunctionsAndGraphs.lean) · [Axiom inspection](../../RealAnalysis/FunctionsAudit.lean) · [Machine-readable index](FunctionsAndGraphs.csv)

## How to read the statements

A declaration can have several conclusions joined by ∧. A biconditional gives both directions of a solution set. A hypothesis before the colon states a restriction on the conclusion. In particular, division, logarithms and square roots in Lean have total implementations. When reading a theorem about a partial function, inspect its domain hypothesis as well as its formula.

| PDF | Section | Main proof techniques |
| --- | --- | --- |
| 1–29 | [1.1 Review](../../RealAnalysis/FunctionsAndGraphs/Review.lean) | Vertical line criterion, domain and range witnesses, table lookups, graph reconstruction and partial function operations |
| 30–55 | [1.2 Basic classes](../../RealAnalysis/FunctionsAndGraphs/Classes.lean) | Line equations, polynomial ends, piecewise and transformed graphs, economic models |
| 56–71 | [1.3 Trigonometry](../../RealAnalysis/FunctionsAndGraphs/Trig.lean) | Unit circle, period and amplitude certificates, identities on explicit domains, trigonometric solution sets |
| 72–89 | [1.4 Inverses](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean) | Inverse existence, domain and range exchange, graph reflection, signed cube roots, principal angles and numerical bounds |
| 90–106 | [1.5 Exponentials](../../RealAnalysis/FunctionsAndGraphs/Exponential.lean) | Base changes, compounding limits, inverse hyperbolic functions |
| 107–110 | [1.5 Exercises](../../RealAnalysis/FunctionsAndGraphs/Logs.lean) | Logarithmic equations, growth, decay and calculator precision |
| 111–116 | [Chapter review](../../RealAnalysis/FunctionsAndGraphs/Summary.lean) | Counterexamples, polynomial degrees, restricted inverses, population and radiocarbon models |

The unnumbered maximum project on pages 84–85 uses `signalPeriod`, `signalCircle`, `signalBound`, `signalPeak`, `projectFirst`, `projectTable` and `projectSine`. These give the upper bound for arbitrary real coefficients, exhibit a maximizing angle for positive cosine coefficient, and treat pure sine separately.

## Source decisions and open checks

* In Example 1.15 the given model returns 141.44 thousand dollars at a price of 17 dollars. This is $141,440. The dollar conversion printed on PDF page 40 is inconsistent with the model.
* Graphs are represented by equations, point sets, tables, monotonicity and extrema. Where no equation is supplied, especially exercises 28–35 and 183–198, a model is chosen from the visible landmarks. The proofs concern that model. The drawings do not uniquely determine a continuous formula.
* Example 1.18 and exercise 100 classify the operations in expressions. Proving transcendence over the rational function field would be a stronger problem.
* Exercise 223 uses the actual lengths of June and August for the fractional-month conversion. Exercise 225 interprets distance traveled from the initial position. Exercise 309 distinguishes the amplitude model in the text from an additional hypothesis relating magnitude to energy.
* In exercise 321 the printed equals sign is taken literally. The proof distinguishes an equation from an identity. Numerical annotations in comments are illustrative unless accompanied by an explicit Lean bound.
* Every numbered item has a target. This checks coverage by number and proof dependencies. A separate review of every subpart, the fidelity of graphical models and the remaining decimal annotations is still needed before treating the chapter as fully audited.

## Numbered items

Click a declaration to open the corresponding proof. Suffixes mark additional results for the same source item.

<!-- generated links -->

### Examples

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 5 | [example1](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L37) |
| 2 | 5 | [example2](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L63) |
| 3 | 10 | [example3](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L105) |
| 4 | 11 | [example4](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L112) |
| 5 | 12 | [example5](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L126) |
| 6 | 15 | [example6](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L140) |
| 7 | 16 | [example7](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L152) |
| 8 | 18 | [example8](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L191) |
| 9 | 19 | [example9](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L197) |
| 10 | 20 | [example10](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L204) |
| 11 | 22 | [example11](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L218) |
| 12 | 32 | [example12](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L50) |
| 13 | 33 | [example13](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L66) |
| 14 | 37 | [example14](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L91), [example14b](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L106), [example14aEnds](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L616), [example14bEnds](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L622) |
| 15 | 39 | [example15](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L125) |
| 16 | 42 | [example16](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L173), [example16b](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L183) |
| 17 | 43 | [example17](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L227) |
| 18 | 44 | [example18](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L268) |
| 19 | 45 | [example19](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L284) |
| 20 | 45 | [example20](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L302), [example20Unique](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L310) |
| 21 | 51 | [example21](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L346) |
| 22 | 57 | [example22](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L33) |
| 23 | 59 | [example23](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L58) |
| 24 | 61 | [example24](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L72) |
| 25 | 62 | [example25](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L109), [example25b](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L120), [example25bDomain](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L974) |
| 26 | 64 | [example26](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L143) |
| 27 | 66 | [example27](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L202) |
| 28 | 73 | [example28](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L67) |
| 29 | 76 | [example29](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L82) |
| 30 | 77 | [example30](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L124) |
| 31 | 79 | [example31](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L133) |
| 32 | 82 | [example32](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L343) |
| 33 | 91 | [example33](../../RealAnalysis/FunctionsAndGraphs/Exponential.lean#L117) |
| 34 | 93 | [example34](../../RealAnalysis/FunctionsAndGraphs/Exponential.lean#L146) |
| 35 | 95 | [example35](../../RealAnalysis/FunctionsAndGraphs/Exponential.lean#L189) |
| 36 | 97 | [example36](../../RealAnalysis/FunctionsAndGraphs/Exponential.lean#L232) |
| 37 | 98 | [example37](../../RealAnalysis/FunctionsAndGraphs/Exponential.lean#L258) |
| 38 | 100 | [example38](../../RealAnalysis/FunctionsAndGraphs/Exponential.lean#L288) |
| 39 | 100 | [example39](../../RealAnalysis/FunctionsAndGraphs/Exponential.lean#L298) |
| 40 | 105 | [example40](../../RealAnalysis/FunctionsAndGraphs/Exponential.lean#L378), [example40b](../../RealAnalysis/FunctionsAndGraphs/Exponential.lean#L385) |
| 41 | 106 | [example41](../../RealAnalysis/FunctionsAndGraphs/Exponential.lean#L455) |

### Checkpoints

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 5 | [checkpoint1](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L45) |
| 2 | 7 | [checkpoint2](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L84) |
| 3 | 12 | [checkpoint3](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L121) |
| 4 | 15 | [checkpoint4](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L147) |
| 5 | 18 | [checkpoint5](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L176) |
| 6 | 19 | [checkpoint6](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L199) |
| 7 | 21 | [checkpoint7](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L216) |
| 8 | 22 | [checkpoint8](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L225) |
| 9 | 33 | [checkpoint9](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L58) |
| 10 | 38 | [checkpoint10](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L114) |
| 11 | 42 | [checkpoint11](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L200) |
| 12 | 44 | [checkpoint12](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L239) |
| 13 | 44 | [checkpoint13](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L275) |
| 14 | 45 | [checkpoint14](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L289) |
| 15 | 46 | [checkpoint15](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L329) |
| 16 | 52 | [checkpoint16](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L351) |
| 17 | 57 | [checkpoint17](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L38) |
| 18 | 61 | [checkpoint18](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L66) |
| 19 | 62 | [checkpoint19](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L78) |
| 20 | 64 | [checkpoint20](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L131), [checkpoint20angles](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L949) |
| 21 | 64 | [checkpoint21](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L149) |
| 22 | 67 | [checkpoint22](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L211) |
| 23 | 75 | [checkpoint23](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L77) |
| 24 | 77 | [checkpoint24](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L86) |
| 25 | 78 | [checkpoint25](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L129) |
| 26 | 80 | [checkpoint26](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L142) |
| 27 | 92 | [checkpoint27](../../RealAnalysis/FunctionsAndGraphs/Exponential.lean#L138) |
| 28 | 93 | [checkpoint28](../../RealAnalysis/FunctionsAndGraphs/Exponential.lean#L160) |
| 29 | 95 | [checkpoint29](../../RealAnalysis/FunctionsAndGraphs/Exponential.lean#L193) |
| 30 | 98 | [checkpoint30](../../RealAnalysis/FunctionsAndGraphs/Exponential.lean#L250) |
| 31 | 99 | [checkpoint31](../../RealAnalysis/FunctionsAndGraphs/Exponential.lean#L281) |
| 32 | 100 | [checkpoint32](../../RealAnalysis/FunctionsAndGraphs/Exponential.lean#L292) |
| 33 | 101 | [checkpoint33](../../RealAnalysis/FunctionsAndGraphs/Exponential.lean#L306) |
| 34 | 105 | [checkpoint34](../../RealAnalysis/FunctionsAndGraphs/Exponential.lean#L392) |
| 35 | 106 | [checkpoint35](../../RealAnalysis/FunctionsAndGraphs/Exponential.lean#L463) |

### Exercises

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 23 | [exercise1](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L243) |
| 2 | 23 | [exercise2](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L249) |
| 3 | 23 | [exercise3](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L255) |
| 4 | 23 | [exercise4](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L261) |
| 5 | 23 | [exercise5](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L267) |
| 6 | 23 | [exercise6](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L273) |
| 7 | 23 | [exercise7](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L281) |
| 8 | 24 | [exercise8](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L286) |
| 9 | 24 | [exercise9](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L292) |
| 10 | 24 | [exercise10](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L299) |
| 11 | 24 | [exercise11](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L307) |
| 12 | 24 | [exercise12](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L316) |
| 13 | 24 | [exercise13](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L329) |
| 14 | 24 | [exercise14](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L334) |
| 15 | 24 | [exercise15](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L355) |
| 16 | 24 | [exercise16](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L370) |
| 17 | 24 | [exercise17](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L383) |
| 18 | 24 | [exercise18](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L401), [exercise18NoIntercept](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L870) |
| 19 | 24 | [exercise19](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L413) |
| 20 | 24 | [exercise20](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L417) |
| 21 | 24 | [exercise21](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L430), [exercise21NoIntercept](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L874) |
| 22 | 24 | [exercise22](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L450) |
| 23 | 24 | [exercise23](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L453) |
| 24 | 24 | [exercise24](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L456) |
| 25 | 24 | [exercise25](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L459) |
| 26 | 25 | [exercise26](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L462) |
| 27 | 25 | [exercise27](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L465) |
| 28 | 25 | [exercise28](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L474) |
| 29 | 25 | [exercise29](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L481), [exercise29Intervals](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L497) |
| 30 | 25 | [exercise30](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L515) |
| 31 | 26 | [exercise31](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L542) |
| 32 | 26 | [exercise32](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L563) |
| 33 | 26 | [exercise33](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L570), [exercise33Intervals](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L878) |
| 34 | 26 | [exercise34](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L587), [exercise34Intervals](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L887) |
| 35 | 26 | [exercise35](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L602), [exercise35Parity](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L894) |
| 36 | 26 | [exercise36](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L632) |
| 37 | 26 | [exercise37](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L637) |
| 38 | 26 | [exercise38](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L642) |
| 39 | 26 | [exercise39](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L648) |
| 40 | 26 | [exercise40](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L658) |
| 41 | 26 | [exercise41](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L663) |
| 42 | 27 | [exercise42](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L673) |
| 43 | 27 | [exercise43](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L677) |
| 44 | 27 | [exercise44](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L681) |
| 45 | 27 | [exercise45](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L685) |
| 46 | 27 | [exercise46](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L689) |
| 47 | 27 | [exercise47](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L697) |
| 48 | 27 | [exercise48](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L712) |
| 49 | 27 | [exercise49](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L728) |
| 50 | 27 | [exercise50](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L732) |
| 51 | 28 | [exercise51](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L739) |
| 52 | 28 | [exercise52](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L743) |
| 53 | 28 | [exercise53](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L748) |
| 54 | 28 | [exercise54](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L758) |
| 55 | 28 | [exercise55](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L763) |
| 56 | 28 | [exercise56](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L772) |
| 57 | 28 | [exercise57](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L778) |
| 58 | 29 | [exercise58](../../RealAnalysis/FunctionsAndGraphs/Review.lean#L784) |
| 59 | 53 | [exercise59](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L355) |
| 60 | 53 | [exercise60](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L359) |
| 61 | 53 | [exercise61](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L363) |
| 62 | 53 | [exercise62](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L367) |
| 63 | 53 | [exercise63](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L371) |
| 64 | 53 | [exercise64](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L375) |
| 65 | 53 | [exercise65](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L379) |
| 66 | 53 | [exercise66](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L383) |
| 67 | 53 | [exercise67](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L387) |
| 68 | 53 | [exercise68](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L392) |
| 69 | 53 | [exercise69](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L397) |
| 70 | 53 | [exercise70](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L402) |
| 71 | 53 | [exercise71](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L407) |
| 72 | 53 | [exercise72](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L412) |
| 73 | 53 | [exercise73](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L417) |
| 74 | 53 | [exercise74](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L422) |
| 75 | 53 | [exercise75](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L427) |
| 76 | 53 | [exercise76](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L433) |
| 77 | 53 | [exercise77](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L439) |
| 78 | 53 | [exercise78](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L445) |
| 79 | 53 | [exercise79](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L451) |
| 80 | 53 | [exercise80](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L458) |
| 81 | 53 | [exercise81](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L462) |
| 82 | 53 | [exercise82](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L468) |
| 83 | 53 | [exercise83](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L511), [exercise83Ends](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L581) |
| 84 | 53 | [exercise84](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L528), [exercise84Ends](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L588) |
| 85 | 53 | [exercise85](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L545), [exercise85Ends](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L595) |
| 86 | 53 | [exercise86](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L558), [exercise86Ends](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L602) |
| 87 | 53 | [exercise87](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L571), [exercise87Ends](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L609) |
| 88 | 53 | [exercise88](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L631) |
| 89 | 53 | [exercise89](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L634) |
| 90 | 53 | [exercise90](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L637) |
| 91 | 53 | [exercise91](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L641) |
| 92 | 54 | [exercise92](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L650) |
| 93 | 54 | [exercise93](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L663) |
| 94 | 54 | [exercise94](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L681) |
| 95 | 54 | [exercise95](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L687) |
| 96 | 54 | [exercise96](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L693) |
| 97 | 54 | [exercise97](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L700) |
| 98 | 54 | [exercise98](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L708) |
| 99 | 54 | [exercise99](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L715) |
| 100 | 54 | [exercise100](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L721) |
| 101 | 54 | [exercise101](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L726) |
| 102 | 54 | [exercise102](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L731) |
| 103 | 54 | [exercise103](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L742) |
| 104 | 54 | [exercise104](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L753) |
| 105 | 54 | [exercise105](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L762) |
| 106 | 54 | [exercise106](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L766) |
| 107 | 54 | [exercise107](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L772) |
| 108 | 54 | [exercise108](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L779) |
| 109 | 54 | [exercise109](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L782) |
| 110 | 55 | [exercise110](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L785) |
| 111 | 55 | [exercise111](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L792) |
| 112 | 55 | [exercise112](../../RealAnalysis/FunctionsAndGraphs/Classes.lean#L796) |
| 113 | 68 | [exercise113](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L220) |
| 114 | 68 | [exercise114](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L222) |
| 115 | 68 | [exercise115](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L224) |
| 116 | 68 | [exercise116](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L226) |
| 117 | 68 | [exercise117](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L228) |
| 118 | 68 | [exercise118](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L230) |
| 119 | 68 | [exercise119](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L235) |
| 120 | 68 | [exercise120](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L240) |
| 121 | 68 | [exercise121](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L245) |
| 122 | 68 | [exercise122](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L250) |
| 123 | 68 | [exercise123](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L255) |
| 124 | 68 | [exercise124](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L258) |
| 125 | 68 | [exercise125](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L262) |
| 126 | 68 | [exercise126](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L265) |
| 127 | 68 | [exercise127](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L271) |
| 128 | 68 | [exercise128](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L276) |
| 129 | 68 | [exercise129](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L284), [exercise129rounded](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L877) |
| 130 | 68 | [exercise130](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L295), [exercise130rounded](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L897) |
| 131 | 68 | [exercise131](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L306), [exercise131rounded](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L903) |
| 132 | 68 | [exercise132](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L317), [exercise132rounded](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L923) |
| 133 | 68 | [exercise133](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L328), [exercise133rounded](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L929) |
| 134 | 68 | [exercise134](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L339), [exercise134rounded](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L935) |
| 135 | 68 | [exercise135](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L350) |
| 136 | 68 | [exercise136](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L361) |
| 137 | 68 | [exercise137](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L372) |
| 138 | 68 | [exercise138](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L388) |
| 139 | 68 | [exercise139](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L402) |
| 140 | 68 | [exercise140](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L406) |
| 141 | 68 | [exercise141](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L410) |
| 142 | 68 | [exercise142](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L415) |
| 143 | 68 | [exercise143](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L420) |
| 144 | 69 | [exercise144](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L424) |
| 145 | 69 | [exercise145](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L428) |
| 146 | 69 | [exercise146](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L432) |
| 147 | 69 | [exercise147](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L437) |
| 148 | 69 | [exercise148](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L442) |
| 149 | 69 | [exercise149](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L447) |
| 150 | 69 | [exercise150](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L451) |
| 151 | 69 | [exercise151](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L455) |
| 152 | 69 | [exercise152](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L460) |
| 153 | 69 | [exercise153](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L464) |
| 154 | 69 | [exercise154](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L468) |
| 155 | 69 | [exercise155](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L503) |
| 156 | 69 | [exercise156](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L522) |
| 157 | 69 | [exercise157](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L548), [exercise157domain](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L993) |
| 158 | 69 | [exercise158](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L531) |
| 159 | 69 | [exercise159](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L555), [exercise159domain](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L1007) |
| 160 | 69 | [exercise160](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L581), [exercise160domain](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L1020) |
| 161 | 69 | [exercise161](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L596) |
| 162 | 69 | [exercise162](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L608), [exercise162domain](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L1034) |
| 163 | 69 | [exercise163](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L632) |
| 164 | 69 | [exercise164](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L641) |
| 165 | 69 | [exercise165](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L650) |
| 166 | 70 | [exercise166](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L659) |
| 167 | 70 | [exercise167](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L668) |
| 168 | 70 | [exercise168](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L677) |
| 169 | 70 | [exercise169](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L686) |
| 170 | 70 | [exercise170](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L695) |
| 171 | 70 | [exercise171](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L704) |
| 172 | 70 | [exercise172](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L717) |
| 173 | 70 | [exercise173](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L729) |
| 174 | 70 | [exercise174](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L735) |
| 175 | 70 | [exercise175](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L745) |
| 176 | 70 | [exercise176](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L754) |
| 177 | 70 | [exercise177](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L762) |
| 178 | 70 | [exercise178](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L767) |
| 179 | 70 | [exercise179](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L777), [exercise179b](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L787) |
| 180 | 70 | [exercise180](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L794), [exercise180values](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L803) |
| 181 | 71 | [exercise181](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L814), [exercise181values](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L823), [exercise181unique](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L830) |
| 182 | 71 | [exercise182](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L841), [exercise182height](../../RealAnalysis/FunctionsAndGraphs/Trig.lean#L851) |
| 183 | 86 | [exercise183](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L157) |
| 184 | 86 | [exercise184](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L162) |
| 185 | 86 | [exercise185](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L166) |
| 186 | 86 | [exercise186](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L172) |
| 187 | 86 | [exercise187](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L200) |
| 188 | 86 | [exercise188](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L204) |
| 189 | 86 | [exercise189](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L209) |
| 190 | 86 | [exercise190](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L213) |
| 191 | 86 | [exercise191](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L217) |
| 192 | 86 | [exercise192](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L221) |
| 193 | 87 | [exercise193](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L234) |
| 194 | 87 | [exercise194](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L239) |
| 195 | 87 | [exercise195](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L252) |
| 196 | 87 | [exercise196](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L257) |
| 197 | 87 | [exercise197](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L274) |
| 198 | 87 | [exercise198](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L283) |
| 199 | 87 | [exercise199](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L294) |
| 200 | 87 | [exercise200](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L298) |
| 201 | 87 | [exercise201](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L302) |
| 202 | 87 | [exercise202](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L307) |
| 203 | 87 | [exercise203](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L312) |
| 204 | 87 | [exercise204](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L324) |
| 205 | 87 | [exercise205](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L327) |
| 206 | 87 | [exercise206](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L333) |
| 207 | 87 | [exercise207](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L356) |
| 208 | 87 | [exercise208](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L363) |
| 209 | 87 | [exercise209](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L369) |
| 210 | 87 | [exercise210](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L371) |
| 211 | 87 | [exercise211](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L373) |
| 212 | 88 | [exercise212](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L377) |
| 213 | 88 | [exercise213](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L381) |
| 214 | 88 | [exercise214](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L385) |
| 215 | 88 | [exercise215](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L388) |
| 216 | 88 | [exercise216](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L392) |
| 217 | 88 | [exercise217](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L397), [exercise217Values](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L406) |
| 218 | 88 | [exercise218](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L410) |
| 219 | 88 | [exercise219](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L417) |
| 220 | 88 | [exercise220](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L425) |
| 221 | 88 | [exercise221](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L491) |
| 222 | 88 | [exercise222](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L509) |
| 223 | 88 | [exercise223](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L517), [exercise223Interval](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L629), [exercise223Dates](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L657) |
| 224 | 88 | [exercise224](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L528), [exercise224First](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L665) |
| 225 | 88 | [exercise225](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L538) |
| 226 | 89 | [exercise226](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L555) |
| 227 | 89 | [exercise227](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L559) |
| 228 | 89 | [exercise228](../../RealAnalysis/FunctionsAndGraphs/Inverse.lean#L568) |
| 229 | 107 | [exercise229](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L39), [exercise229Rounded](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L928) |
| 230 | 107 | [exercise230](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L45), [exercise230Rounded](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L901) |
| 231 | 107 | [exercise231](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L54), [exercise231Rounded](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L912) |
| 232 | 107 | [exercise232](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L63), [exercise232Rounded](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L949) |
| 233 | 107 | [exercise233](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L76) |
| 234 | 107 | [exercise234](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L82) |
| 235 | 107 | [exercise235](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L88) |
| 236 | 108 | [exercise236](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L94) |
| 237 | 108 | [exercise237](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L100) |
| 238 | 108 | [exercise238](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L106) |
| 239 | 108 | [exercise239](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L139) |
| 240 | 108 | [exercise240](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L147) |
| 241 | 108 | [exercise241](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L156) |
| 242 | 108 | [exercise242](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L165) |
| 243 | 108 | [exercise243](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L174) |
| 244 | 108 | [exercise244](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L183) |
| 245 | 108 | [exercise245](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L192) |
| 246 | 108 | [exercise246](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L211) |
| 247 | 108 | [exercise247](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L213) |
| 248 | 108 | [exercise248](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L218) |
| 249 | 108 | [exercise249](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L220) |
| 250 | 108 | [exercise250](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L222) |
| 251 | 108 | [exercise251](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L224) |
| 252 | 108 | [exercise252](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L226) |
| 253 | 108 | [exercise253](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L232) |
| 254 | 108 | [exercise254](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L234) |
| 255 | 108 | [exercise255](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L239) |
| 256 | 108 | [exercise256](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L244) |
| 257 | 108 | [exercise257](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L249) |
| 258 | 108 | [exercise258](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L254) |
| 259 | 109 | [exercise259](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L259) |
| 260 | 109 | [exercise260](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L267) |
| 261 | 109 | [exercise261](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L270) |
| 262 | 109 | [exercise262](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L273) |
| 263 | 109 | [exercise263](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L277) |
| 264 | 109 | [exercise264](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L309) |
| 265 | 109 | [exercise265](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L317) |
| 266 | 109 | [exercise266](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L325) |
| 267 | 109 | [exercise267](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L333) |
| 268 | 109 | [exercise268](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L341) |
| 269 | 109 | [exercise269](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L350) |
| 270 | 109 | [exercise270](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L360) |
| 271 | 109 | [exercise271](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L365) |
| 272 | 109 | [exercise272](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L374) |
| 273 | 109 | [exercise273](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L379) |
| 274 | 109 | [exercise274](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L389) |
| 275 | 109 | [exercise275](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L398) |
| 276 | 109 | [exercise276](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L403) |
| 277 | 109 | [exercise277](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L408) |
| 278 | 109 | [exercise278](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L412) |
| 279 | 109 | [exercise279](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L419) |
| 280 | 109 | [exercise280](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L427) |
| 281 | 109 | [exercise281](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L431) |
| 282 | 109 | [exercise282](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L434) |
| 283 | 109 | [exercise283](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L441) |
| 284 | 109 | [exercise284](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L446) |
| 285 | 109 | [exercise285](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L451) |
| 286 | 109 | [exercise286](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L456) |
| 287 | 109 | [exercise287](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L461) |
| 288 | 109 | [exercise288](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L466) |
| 289 | 109 | [exercise289](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L478) |
| 290 | 109 | [exercise290](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L493) |
| 291 | 109 | [exercise291](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L503) |
| 292 | 109 | [exercise292](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L521), [exercise292Rounded](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L758) |
| 293 | 109 | [exercise293](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L528), [exercise293Rounded](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L782) |
| 294 | 109 | [exercise294](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L535), [exercise294Rounded](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L806) |
| 295 | 109 | [exercise295](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L542), [exercise295Rounded](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L830) |
| 296 | 109 | [exercise296](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L549), [exercise296Rounded](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L854) |
| 297 | 109 | [exercise297](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L556), [exercise297Rounded](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L878) |
| 298 | 109 | [exercise298](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L562) |
| 299 | 110 | [exercise299](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L577) |
| 300 | 110 | [exercise300](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L599), [exercise300Endpoints](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L1011) |
| 301 | 110 | [exercise301](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L606), [exercise301Rounded](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L970) |
| 302 | 110 | [exercise302](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L613), [exercise302Rounded](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L1033) |
| 303 | 110 | [exercise303](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L639), [exercise303Rounded](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L991) |
| 304 | 110 | [exercise304](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L646), [exercise304Rounded](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L1001) |
| 305 | 110 | [exercise305](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L653), [exercise305Rounded](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L1051) |
| 306 | 110 | [exercise306](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L665), [exercise306Rounded](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L1064) |
| 307 | 110 | [exercise307](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L675), [exercise307Rounded](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L1079) |
| 308 | 110 | [exercise308](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L690), [exercise308Rounded](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L1093) |
| 309 | 110 | [exercise309](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L709), [exercise309Rounded](../../RealAnalysis/FunctionsAndGraphs/Logs.lean#L1120) |
| 310 | 114 | [exercise310](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L22) |
| 311 | 114 | [exercise311](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L27) |
| 312 | 114 | [exercise312](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L41) |
| 313 | 114 | [exercise313](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L53) |
| 314 | 114 | [exercise314](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L63) |
| 315 | 114 | [exercise315](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L76) |
| 316 | 114 | [exercise316](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L81) |
| 317 | 114 | [exercise317](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L100) |
| 318 | 114 | [exercise318](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L118), [exercise318Degree](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L403) |
| 319 | 115 | [exercise319](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L130), [exercise319Degree](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L414) |
| 320 | 115 | [exercise320](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L141) |
| 321 | 115 | [exercise321](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L150) |
| 322 | 115 | [exercise322](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L182) |
| 323 | 115 | [exercise323](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L204) |
| 324 | 115 | [exercise324](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L221) |
| 325 | 115 | [exercise325](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L232) |
| 326 | 115 | [exercise326](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L246) |
| 327 | 115 | [exercise327](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L251) |
| 328 | 115 | [exercise328](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L260), [exercise328Maximal](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L427) |
| 329 | 115 | [exercise329](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L270), [exercise329Maximal](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L449), [exercise329Range](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L485) |
| 330 | 115 | [exercise330](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L290) |
| 331 | 115 | [exercise331](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L295) |
| 332 | 115 | [exercise332](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L303) |
| 333 | 115 | [exercise333](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L310) |
| 334 | 115 | [exercise334](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L346) |
| 335 | 115 | [exercise335](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L383), [exercise335Rounded](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L504) |
| 336 | 115 | [exercise336](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L388), [exercise336Rounded](../../RealAnalysis/FunctionsAndGraphs/Summary.lean#L513) |
