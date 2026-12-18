# Calculus Volume 1 · Chapter 3 · Derivatives

OpenStax, Calculus Volume 1, G. Strang and E. Herman. Page numbers refer to the supplied chapter extract, printed pages 213–340. SHA-256 838ffdb91bcd9fffd0abc8cf27215c302a4d87d1341283801dfb9d85a55cbf8f.

The index checks that each source number has a corresponding declaration. The audit checks its dependencies. The translation of each subpart, graph and modeling assumption needs separate review.

## Conventions and source notes

- The derivative of an inverse depends on its local branch. The Branch predicate records continuity, the chosen preimage and the inverse identity near the evaluation point. Graphs without formulas use compatible local models.
- Implicit differentiation starts from a differentiable branch satisfying the stated equation in a neighborhood. Some answers retain a linear equation for the slope to avoid dividing by a possibly zero coefficient. For 323 and 324 we use the positive-domain polynomial forms after raising the production constraints to integer powers.
- In 325 the printed point has volume 256π/3, different from 85π. The derivative at that point refers to the level set through it.
- Logarithms and square roots in Lean are total functions. Apply each result on the textbook domain. Inverse secant and cosecant use arccosine and arcsine of the reciprocal. The inverse cotangent convention is π/2 minus arctangent. For 352 the two formulas cover positive and negative radicands separately.
- Exact expressions can replace rounded calculator displays. Numeric estimates from tables are secants and need a model to identify them with instantaneous rates.

## Numerical work and sketches

The [application tables](DerivativeApplications.md) were evaluated independently at 50 and 75 decimal digits. The results are numerical supplements. Lean verifies the symbolic model, including the least-squares objective in log space. For exercise 104 both signs of the cubic term are compared. For 174 a particular type III response improves on the competing families without a claim of optimality within type III.

Some sketches use local reconstructions. In particular, the slopes in 78 and the parabolic branches in 159 depend on graph readings. The plots below sample the selected curves and use separate axis scales. In the first panel filled dots show heights and open dots show velocity estimates. Red lines distinguish slopes, inverses, tangents and normals from the original graphs.

![Regression fits](DerivativesFits.svg)
![Inverses and contact lines](DerivativesInverse.svg)
![Implicit curves and tangents](DerivativesImplicit.svg)

![Rates and graphical derivatives](DerivativesReview.svg)

The exercise 386 curve is a smooth polynomial interpolation of the drawing. Its stationary points illustrate the sign changes and the horizontal inflection. For 387 the open circles refer to the derivative. The function itself includes the origin.

<!-- generated links -->

### Examples

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 6 | [example1](../../RealAnalysis/Derivatives/Definition.lean#L105) |
| 2 | 6 | [example2](../../RealAnalysis/Derivatives/Definition.lean#L108) |
| 3 | 7 | [example3](../../RealAnalysis/Derivatives/Definition.lean#L111) |
| 4 | 8 | [example4](../../RealAnalysis/Derivatives/Definition.lean#L118) |
| 5 | 9 | [example5](../../RealAnalysis/Derivatives/Definition.lean#L128) |
| 6 | 10 | [example6](../../RealAnalysis/Derivatives/Definition.lean#L134) |
| 7 | 11 | [example7](../../RealAnalysis/Derivatives/Definition.lean#L142) |
| 8 | 13 | [example8](../../RealAnalysis/Derivatives/Definition.lean#L157) |
| 9 | 14 | [example9](../../RealAnalysis/Derivatives/Definition.lean#L164) |
| 10 | 15 | [example10](../../RealAnalysis/Derivatives/Definition.lean#L170) |
| 11 | 20 | [example11](../../RealAnalysis/Derivatives/Definition.lean#L592), [example11Vertical](../../RealAnalysis/Derivatives/Definition.lean#L596) |
| 12 | 21 | [example12](../../RealAnalysis/Derivatives/Definition.lean#L610) |
| 13 | 23 | [example13](../../RealAnalysis/Derivatives/Definition.lean#L623) |
| 14 | 27 | [example14](../../RealAnalysis/Derivatives/Definition.lean#L668), [example14Coefficients](../../RealAnalysis/Derivatives/Definition.lean#L673) |
| 15 | 29 | [example15](../../RealAnalysis/Derivatives/Definition.lean#L695) |
| 16 | 30 | [example16](../../RealAnalysis/Derivatives/Definition.lean#L705) |
| 17 | 35 | [example17](../../RealAnalysis/Derivatives/Rules.lean#L96) |
| 18 | 36 | [example18](../../RealAnalysis/Derivatives/Rules.lean#L99) |
| 19 | 38 | [example19](../../RealAnalysis/Derivatives/Rules.lean#L105) |
| 20 | 39 | [example20](../../RealAnalysis/Derivatives/Rules.lean#L111) |
| 21 | 40 | [example21](../../RealAnalysis/Derivatives/Rules.lean#L118) |
| 22 | 40 | [example22](../../RealAnalysis/Derivatives/Rules.lean#L128) |
| 23 | 42 | [example23](../../RealAnalysis/Derivatives/Rules.lean#L140) |
| 24 | 42 | [example24](../../RealAnalysis/Derivatives/Rules.lean#L145), [example24Check](../../RealAnalysis/Derivatives/Rules.lean#L150) |
| 25 | 43 | [example25](../../RealAnalysis/Derivatives/Rules.lean#L160) |
| 26 | 44 | [example26](../../RealAnalysis/Derivatives/Rules.lean#L170) |
| 27 | 45 | [example27](../../RealAnalysis/Derivatives/Rules.lean#L175) |
| 28 | 45 | [example28](../../RealAnalysis/Derivatives/Rules.lean#L185) |
| 29 | 46 | [example29](../../RealAnalysis/Derivatives/Rules.lean#L190) |
| 30 | 46 | [example30](../../RealAnalysis/Derivatives/Rules.lean#L195) |
| 31 | 47 | [example31Derivative](../../RealAnalysis/Derivatives/Rules.lean#L205), [example31](../../RealAnalysis/Derivatives/Rules.lean#L220) |
| 32 | 47 | [example32](../../RealAnalysis/Derivatives/Rules.lean#L210), [example32Initial](../../RealAnalysis/Derivatives/Rules.lean#L230) |
| 33 | 55 | [example33](../../RealAnalysis/Derivatives/Rules.lean#L690) |
| 34 | 56 | [example34](../../RealAnalysis/Derivatives/Rules.lean#L693), [example34Impact](../../RealAnalysis/Derivatives/Rules.lean#L728) |
| 35 | 56 | [example35](../../RealAnalysis/Derivatives/Rules.lean#L698), [example35Acceleration](../../RealAnalysis/Derivatives/Rules.lean#L703), [example35AtOne](../../RealAnalysis/Derivatives/Rules.lean#L736) |
| 36 | 57 | [example36](../../RealAnalysis/Derivatives/Rules.lean#L708), [example36Motion](../../RealAnalysis/Derivatives/Rules.lean#L738), [example36Positions](../../RealAnalysis/Derivatives/Rules.lean#L752) |
| 37 | 58 | [example37](../../RealAnalysis/Derivatives/Rules.lean#L757) |
| 38 | 59 | [example38](../../RealAnalysis/Derivatives/Rules.lean#L718), [example38Comparison](../../RealAnalysis/Derivatives/Rules.lean#L760) |
| 39 | 67 | [example39](../../RealAnalysis/Derivatives/Chain.lean#L163) |
| 40 | 67 | [example40](../../RealAnalysis/Derivatives/Chain.lean#L175) |
| 41 | 68 | [example41](../../RealAnalysis/Derivatives/Chain.lean#L187), [example41rest](../../RealAnalysis/Derivatives/Chain.lean#L237) |
| 42 | 69 | [example42](../../RealAnalysis/Derivatives/Chain.lean#L51) |
| 43 | 69 | [example43](../../RealAnalysis/Derivatives/Chain.lean#L250), [example43line](../../RealAnalysis/Derivatives/Chain.lean#L261) |
| 44 | 70 | [example44](../../RealAnalysis/Derivatives/Chain.lean#L199) |
| 45 | 71 | [example45](../../RealAnalysis/Derivatives/Chain.lean#L274) |
| 46 | 71 | [example46](../../RealAnalysis/Derivatives/Chain.lean#L314) |
| 47 | 72 | [example47](../../RealAnalysis/Derivatives/Chain.lean#L211), [example47motion](../../RealAnalysis/Derivatives/Chain.lean#L321) |
| 48 | 77 | [example48](../../RealAnalysis/Derivatives/Chain.lean#L901) |
| 49 | 77 | [example49](../../RealAnalysis/Derivatives/Chain.lean#L913) |
| 50 | 78 | [example50slope](../../RealAnalysis/Derivatives/Chain.lean#L919), [example50](../../RealAnalysis/Derivatives/Chain.lean#L1009) |
| 51 | 78 | [example51](../../RealAnalysis/Derivatives/Chain.lean#L1015) |
| 52 | 79 | [example52](../../RealAnalysis/Derivatives/Chain.lean#L931) |
| 53 | 79 | [example53](../../RealAnalysis/Derivatives/Chain.lean#L937) |
| 54 | 80 | [example54](../../RealAnalysis/Derivatives/Chain.lean#L949) |
| 55 | 81 | [example55](../../RealAnalysis/Derivatives/Chain.lean#L961) |
| 56 | 81 | [example56rate](../../RealAnalysis/Derivatives/Chain.lean#L973), [example56](../../RealAnalysis/Derivatives/Chain.lean#L1018) |
| 57 | 83 | [example57](../../RealAnalysis/Derivatives/Chain.lean#L1028) |
| 58 | 83 | [example58](../../RealAnalysis/Derivatives/Chain.lean#L991) |
| 59 | 84 | [example59](../../RealAnalysis/Derivatives/Chain.lean#L997) |
| 60 | 88 | [example60](../../RealAnalysis/Derivatives/Inverse.lean#L54), [example60Inverse](../../RealAnalysis/Derivatives/Inverse.lean#L67) |
| 61 | 88 | [example61](../../RealAnalysis/Derivatives/Inverse.lean#L75) |
| 62 | 90 | [example62](../../RealAnalysis/Derivatives/Inverse.lean#L87) |
| 63 | 90 | [example63](../../RealAnalysis/Derivatives/Inverse.lean#L106) |
| 64 | 91 | [example64](../../RealAnalysis/Derivatives/Inverse.lean#L112) |
| 65 | 92 | [example65](../../RealAnalysis/Derivatives/Inverse.lean#L124) |
| 66 | 93 | [example66](../../RealAnalysis/Derivatives/Inverse.lean#L130) |
| 67 | 93 | [example67](../../RealAnalysis/Derivatives/Inverse.lean#L142) |
| 68 | 99 | [example68](../../RealAnalysis/Derivatives/Implicit.lean#L40) |
| 69 | 100 | [example69](../../RealAnalysis/Derivatives/Implicit.lean#L50) |
| 70 | 100 | [example70](../../RealAnalysis/Derivatives/Implicit.lean#L394) |
| 71 | 101 | [example71](../../RealAnalysis/Derivatives/Implicit.lean#L404) |
| 72 | 102 | [example72](../../RealAnalysis/Derivatives/Implicit.lean#L70), [example72Line](../../RealAnalysis/Derivatives/Implicit.lean#L409) |
| 73 | 103 | [example73](../../RealAnalysis/Derivatives/Implicit.lean#L80), [example73Line](../../RealAnalysis/Derivatives/Implicit.lean#L414), [example73Intercept](../../RealAnalysis/Derivatives/Implicit.lean#L469) |
| 74 | 111 | [example74](../../RealAnalysis/Derivatives/Exponential.lean#L51) |
| 75 | 111 | [example75](../../RealAnalysis/Derivatives/Exponential.lean#L57) |
| 76 | 112 | [example76](../../RealAnalysis/Derivatives/Exponential.lean#L69), [example76Ratio](../../RealAnalysis/Derivatives/Exponential.lean#L136) |
| 77 | 113 | [example77](../../RealAnalysis/Derivatives/Exponential.lean#L81) |
| 78 | 114 | [example78](../../RealAnalysis/Derivatives/Exponential.lean#L87) |
| 79 | 115 | [example79](../../RealAnalysis/Derivatives/Exponential.lean#L99) |
| 80 | 115 | [example80](../../RealAnalysis/Derivatives/Exponential.lean#L143) |
| 81 | 116 | [example81](../../RealAnalysis/Derivatives/Exponential.lean#L111) |
| 82 | 117 | [example82](../../RealAnalysis/Derivatives/Exponential.lean#L117) |
| 83 | 117 | [example83](../../RealAnalysis/Derivatives/Exponential.lean#L149) |

### Checkpoints

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 8 | [checkpoint1](../../RealAnalysis/Derivatives/Definition.lean#L115) |
| 2 | 9 | [checkpoint2](../../RealAnalysis/Derivatives/Definition.lean#L124) |
| 3 | 10 | [checkpoint3](../../RealAnalysis/Derivatives/Definition.lean#L138) |
| 4 | 12 | [checkpoint4](../../RealAnalysis/Derivatives/Definition.lean#L149) |
| 5 | 15 | [checkpoint5](../../RealAnalysis/Derivatives/Definition.lean#L176) |
| 6 | 21 | [checkpoint6](../../RealAnalysis/Derivatives/Definition.lean#L618) |
| 7 | 24 | [checkpoint7](../../RealAnalysis/Derivatives/Definition.lean#L641) |
| 8 | 28 | [checkpoint8](../../RealAnalysis/Derivatives/Definition.lean#L676) |
| 9 | 30 | [checkpoint9](../../RealAnalysis/Derivatives/Definition.lean#L701) |
| 10 | 30 | [checkpoint10](../../RealAnalysis/Derivatives/Definition.lean#L711) |
| 11 | 36 | [checkpoint11](../../RealAnalysis/Derivatives/Rules.lean#L97) |
| 12 | 37 | [checkpoint12](../../RealAnalysis/Derivatives/Rules.lean#L102) |
| 13 | 38 | [checkpoint13](../../RealAnalysis/Derivatives/Rules.lean#L108) |
| 14 | 40 | [checkpoint14](../../RealAnalysis/Derivatives/Rules.lean#L123) |
| 15 | 41 | [checkpoint15](../../RealAnalysis/Derivatives/Rules.lean#L134) |
| 16 | 43 | [checkpoint16](../../RealAnalysis/Derivatives/Rules.lean#L155) |
| 17 | 44 | [checkpoint17](../../RealAnalysis/Derivatives/Rules.lean#L165) |
| 18 | 45 | [checkpoint18](../../RealAnalysis/Derivatives/Rules.lean#L180) |
| 19 | 47 | [checkpoint19](../../RealAnalysis/Derivatives/Rules.lean#L200) |
| 20 | 48 | [checkpoint20Derivative](../../RealAnalysis/Derivatives/Rules.lean#L215), [checkpoint20](../../RealAnalysis/Derivatives/Rules.lean#L233) |
| 21 | 55 | [checkpoint21](../../RealAnalysis/Derivatives/Rules.lean#L691) |
| 22 | 58 | [checkpoint22](../../RealAnalysis/Derivatives/Rules.lean#L713) |
| 23 | 59 | [checkpoint23](../../RealAnalysis/Derivatives/Rules.lean#L758) |
| 24 | 60 | [checkpoint24](../../RealAnalysis/Derivatives/Rules.lean#L723) |
| 25 | 67 | [checkpoint25](../../RealAnalysis/Derivatives/Chain.lean#L169) |
| 26 | 68 | [checkpoint26](../../RealAnalysis/Derivatives/Chain.lean#L181) |
| 27 | 68 | [checkpoint27](../../RealAnalysis/Derivatives/Chain.lean#L193), [checkpoint27moving](../../RealAnalysis/Derivatives/Chain.lean#L245) |
| 28 | 69 | [checkpoint28](../../RealAnalysis/Derivatives/Chain.lean#L60) |
| 29 | 70 | [checkpoint29](../../RealAnalysis/Derivatives/Chain.lean#L205) |
| 30 | 71 | [checkpoint30](../../RealAnalysis/Derivatives/Chain.lean#L263) |
| 31 | 71 | [checkpoint31](../../RealAnalysis/Derivatives/Chain.lean#L307) |
| 32 | 72 | [checkpoint32](../../RealAnalysis/Derivatives/Chain.lean#L317) |
| 33 | 72 | [checkpoint33](../../RealAnalysis/Derivatives/Chain.lean#L217), [checkpoint33motion](../../RealAnalysis/Derivatives/Chain.lean#L330) |
| 34 | 77 | [checkpoint34](../../RealAnalysis/Derivatives/Chain.lean#L907) |
| 35 | 78 | [checkpoint35slope](../../RealAnalysis/Derivatives/Chain.lean#L925), [checkpoint35](../../RealAnalysis/Derivatives/Chain.lean#L1012) |
| 36 | 79 | [checkpoint36](../../RealAnalysis/Derivatives/Chain.lean#L943) |
| 37 | 80 | [checkpoint37](../../RealAnalysis/Derivatives/Chain.lean#L955) |
| 38 | 81 | [checkpoint38](../../RealAnalysis/Derivatives/Chain.lean#L967) |
| 39 | 82 | [checkpoint39rate](../../RealAnalysis/Derivatives/Chain.lean#L979), [checkpoint39accel](../../RealAnalysis/Derivatives/Chain.lean#L985), [checkpoint39](../../RealAnalysis/Derivatives/Chain.lean#L1024) |
| 40 | 83 | [checkpoint40](../../RealAnalysis/Derivatives/Chain.lean#L1033) |
| 41 | 84 | [checkpoint41](../../RealAnalysis/Derivatives/Chain.lean#L1003) |
| 42 | 88 | [checkpoint42](../../RealAnalysis/Derivatives/Inverse.lean#L60), [checkpoint42Inverse](../../RealAnalysis/Derivatives/Inverse.lean#L72) |
| 43 | 89 | [checkpoint43](../../RealAnalysis/Derivatives/Inverse.lean#L81) |
| 44 | 90 | [checkpoint44](../../RealAnalysis/Derivatives/Inverse.lean#L100) |
| 45 | 92 | [checkpoint45](../../RealAnalysis/Derivatives/Inverse.lean#L118) |
| 46 | 93 | [checkpoint46](../../RealAnalysis/Derivatives/Inverse.lean#L136) |
| 47 | 93 | [checkpoint47](../../RealAnalysis/Derivatives/Inverse.lean#L148) |
| 48 | 101 | [checkpoint48](../../RealAnalysis/Derivatives/Implicit.lean#L60) |
| 49 | 104 | [checkpoint49](../../RealAnalysis/Derivatives/Implicit.lean#L419) |
| 50 | 112 | [checkpoint50](../../RealAnalysis/Derivatives/Exponential.lean#L63) |
| 51 | 112 | [checkpoint51](../../RealAnalysis/Derivatives/Exponential.lean#L75) |
| 52 | 114 | [checkpoint52](../../RealAnalysis/Derivatives/Exponential.lean#L93) |
| 53 | 116 | [checkpoint53](../../RealAnalysis/Derivatives/Exponential.lean#L105) |
| 54 | 118 | [checkpoint54](../../RealAnalysis/Derivatives/Exponential.lean#L123) |
| 55 | 118 | [checkpoint55](../../RealAnalysis/Derivatives/Exponential.lean#L129) |

### Laws

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 25 | [law1](../../RealAnalysis/Derivatives/Definition.lean#L64) |
| 2 | 35 | [law2](../../RealAnalysis/Derivatives/Rules.lean#L41) |
| 3 | 37 | [law3](../../RealAnalysis/Derivatives/Rules.lean#L44) |
| 4 | 38 | [law4](../../RealAnalysis/Derivatives/Rules.lean#L67) |
| 5 | 41 | [law5](../../RealAnalysis/Derivatives/Rules.lean#L72) |
| 6 | 43 | [law6](../../RealAnalysis/Derivatives/Rules.lean#L76) |
| 7 | 44 | [law7](../../RealAnalysis/Derivatives/Rules.lean#L83) |
| 8 | 66 | [law8](../../RealAnalysis/Derivatives/Chain.lean#L46) |
| 9 | 69 | [law9](../../RealAnalysis/Derivatives/Chain.lean#L84) |
| 10 | 80 | [law10](../../RealAnalysis/Derivatives/Chain.lean#L107) |
| 11 | 88 | [law11](../../RealAnalysis/Derivatives/Inverse.lean#L39) |
| 12 | 89 | [law12](../../RealAnalysis/Derivatives/Inverse.lean#L45) |
| 13 | 92 | [law13](../../RealAnalysis/Derivatives/Inverse.lean#L49) |
| 14 | 111 | [law14](../../RealAnalysis/Derivatives/Exponential.lean#L35), [law14Chain](../../RealAnalysis/Derivatives/Exponential.lean#L37) |
| 15 | 112 | [law15](../../RealAnalysis/Derivatives/Exponential.lean#L40) |
| 16 | 114 | [law16](../../RealAnalysis/Derivatives/Exponential.lean#L43), [law16Log](../../RealAnalysis/Derivatives/Exponential.lean#L47) |

### Project steps

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 50 | [project1](../../RealAnalysis/Derivatives/Rules.lean#L251) |
| 2 | 50 | [project2](../../RealAnalysis/Derivatives/Rules.lean#L261) |
| 3 | 50 | [project3](../../RealAnalysis/Derivatives/Rules.lean#L264) |
| 4 | 50 | [project4](../../RealAnalysis/Derivatives/Rules.lean#L267) |
| 5 | 50 | [project5](../../RealAnalysis/Derivatives/Rules.lean#L270) |
| 6 | 50 | [project6](../../RealAnalysis/Derivatives/Rules.lean#L276) |

### Exercises

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 16 | [exercise1](../../RealAnalysis/Derivatives/Definition.lean#L185) |
| 2 | 16 | [exercise2](../../RealAnalysis/Derivatives/Definition.lean#L188) |
| 3 | 16 | [exercise3](../../RealAnalysis/Derivatives/Definition.lean#L191) |
| 4 | 16 | [exercise4](../../RealAnalysis/Derivatives/Definition.lean#L194) |
| 5 | 16 | [exercise5](../../RealAnalysis/Derivatives/Definition.lean#L197) |
| 6 | 16 | [exercise6](../../RealAnalysis/Derivatives/Definition.lean#L200) |
| 7 | 16 | [exercise7](../../RealAnalysis/Derivatives/Definition.lean#L203) |
| 8 | 16 | [exercise8](../../RealAnalysis/Derivatives/Definition.lean#L206) |
| 9 | 16 | [exercise9](../../RealAnalysis/Derivatives/Definition.lean#L213) |
| 10 | 16 | [exercise10](../../RealAnalysis/Derivatives/Definition.lean#L221) |
| 11 | 16 | [exercise11](../../RealAnalysis/Derivatives/Definition.lean#L229) |
| 12 | 16 | [exercise12](../../RealAnalysis/Derivatives/Definition.lean#L233) |
| 13 | 16 | [exercise13](../../RealAnalysis/Derivatives/Definition.lean#L237) |
| 14 | 16 | [exercise14](../../RealAnalysis/Derivatives/Definition.lean#L241) |
| 15 | 16 | [exercise15](../../RealAnalysis/Derivatives/Definition.lean#L245) |
| 16 | 16 | [exercise16](../../RealAnalysis/Derivatives/Definition.lean#L249) |
| 17 | 16 | [exercise17](../../RealAnalysis/Derivatives/Definition.lean#L253) |
| 18 | 16 | [exercise18](../../RealAnalysis/Derivatives/Definition.lean#L257) |
| 19 | 16 | [exercise19](../../RealAnalysis/Derivatives/Definition.lean#L261) |
| 20 | 16 | [exercise20](../../RealAnalysis/Derivatives/Definition.lean#L265) |
| 21 | 16 | [exercise21](../../RealAnalysis/Derivatives/Definition.lean#L269) |
| 22 | 16 | [exercise22](../../RealAnalysis/Derivatives/Definition.lean#L273) |
| 23 | 16 | [exercise23](../../RealAnalysis/Derivatives/Definition.lean#L277) |
| 24 | 16 | [exercise24](../../RealAnalysis/Derivatives/Definition.lean#L281) |
| 25 | 16 | [exercise25](../../RealAnalysis/Derivatives/Definition.lean#L285) |
| 26 | 16 | [exercise26](../../RealAnalysis/Derivatives/Definition.lean#L289) |
| 27 | 16 | [exercise27](../../RealAnalysis/Derivatives/Definition.lean#L293) |
| 28 | 16 | [exercise28](../../RealAnalysis/Derivatives/Definition.lean#L297) |
| 29 | 16 | [exercise29](../../RealAnalysis/Derivatives/Definition.lean#L301) |
| 30 | 16 | [exercise30](../../RealAnalysis/Derivatives/Definition.lean#L305) |
| 31 | 17 | [exercise31](../../RealAnalysis/Derivatives/Definition.lean#L312) |
| 32 | 17 | [exercise32](../../RealAnalysis/Derivatives/Definition.lean#L322) |
| 33 | 17 | [exercise33](../../RealAnalysis/Derivatives/Definition.lean#L333) |
| 34 | 17 | [exercise34](../../RealAnalysis/Derivatives/Definition.lean#L347) |
| 35 | 18 | [exercise35](../../RealAnalysis/Derivatives/Definition.lean#L374) |
| 36 | 18 | [exercise36](../../RealAnalysis/Derivatives/Definition.lean#L379) |
| 37 | 18 | [exercise37](../../RealAnalysis/Derivatives/Definition.lean#L384) |
| 38 | 18 | [exercise38](../../RealAnalysis/Derivatives/Definition.lean#L389) |
| 39 | 18 | [exercise39](../../RealAnalysis/Derivatives/Definition.lean#L441) |
| 40 | 18 | [exercise40](../../RealAnalysis/Derivatives/Definition.lean#L448) |
| 41 | 18 | [exercise41](../../RealAnalysis/Derivatives/Definition.lean#L488) |
| 42 | 18 | [exercise42](../../RealAnalysis/Derivatives/Definition.lean#L492) |
| 43 | 18 | [exercise43](../../RealAnalysis/Derivatives/Definition.lean#L497) |
| 44 | 18 | [exercise44](../../RealAnalysis/Derivatives/Definition.lean#L500) |
| 45 | 18 | [exercise45](../../RealAnalysis/Derivatives/Definition.lean#L512) |
| 46 | 18 | [exercise46](../../RealAnalysis/Derivatives/Definition.lean#L519) |
| 47 | 18 | [exercise47](../../RealAnalysis/Derivatives/Definition.lean#L525) |
| 48 | 19 | [exercise48](../../RealAnalysis/Derivatives/Definition.lean#L536) |
| 49 | 19 | [exercise49](../../RealAnalysis/Derivatives/Definition.lean#L544) |
| 50 | 19 | [exercise50](../../RealAnalysis/Derivatives/Definition.lean#L559) |
| 51 | 19 | [exercise51](../../RealAnalysis/Derivatives/Definition.lean#L570) |
| 52 | 19 | [exercise52](../../RealAnalysis/Derivatives/Definition.lean#L575) |
| 53 | 19 | [exercise53](../../RealAnalysis/Derivatives/Definition.lean#L583) |
| 54 | 31 | [exercise54](../../RealAnalysis/Derivatives/Definition.lean#L717) |
| 55 | 31 | [exercise55](../../RealAnalysis/Derivatives/Definition.lean#L720) |
| 56 | 31 | [exercise56](../../RealAnalysis/Derivatives/Definition.lean#L725) |
| 57 | 31 | [exercise57](../../RealAnalysis/Derivatives/Definition.lean#L730) |
| 58 | 31 | [exercise58](../../RealAnalysis/Derivatives/Definition.lean#L735) |
| 59 | 31 | [exercise59](../../RealAnalysis/Derivatives/Definition.lean#L740) |
| 60 | 31 | [exercise60](../../RealAnalysis/Derivatives/Definition.lean#L746) |
| 61 | 31 | [exercise61](../../RealAnalysis/Derivatives/Definition.lean#L751) |
| 62 | 31 | [exercise62](../../RealAnalysis/Derivatives/Definition.lean#L755) |
| 63 | 31 | [exercise63](../../RealAnalysis/Derivatives/Definition.lean#L760) |
| 64 | 31 | [exercise64](../../RealAnalysis/Derivatives/Definition.lean#L769) |
| 65 | 31 | [exercise65](../../RealAnalysis/Derivatives/Definition.lean#L774) |
| 66 | 31 | [exercise66](../../RealAnalysis/Derivatives/Definition.lean#L778) |
| 67 | 32 | [exercise67](../../RealAnalysis/Derivatives/Definition.lean#L782) |
| 68 | 32 | [exercise68](../../RealAnalysis/Derivatives/Definition.lean#L786) |
| 69 | 32 | [exercise69](../../RealAnalysis/Derivatives/Definition.lean#L793) |
| 70 | 32 | [exercise70](../../RealAnalysis/Derivatives/Definition.lean#L799) |
| 71 | 32 | [exercise71](../../RealAnalysis/Derivatives/Definition.lean#L804) |
| 72 | 32 | [exercise72](../../RealAnalysis/Derivatives/Definition.lean#L809) |
| 73 | 32 | [exercise73](../../RealAnalysis/Derivatives/Definition.lean#L816) |
| 74 | 32 | [exercise74](../../RealAnalysis/Derivatives/Definition.lean#L822) |
| 75 | 32 | [exercise75](../../RealAnalysis/Derivatives/Definition.lean#L827) |
| 76 | 32 | [exercise76](../../RealAnalysis/Derivatives/Definition.lean#L832) |
| 77 | 32 | [exercise77](../../RealAnalysis/Derivatives/Definition.lean#L837) |
| 78 | 32 | [exercise78](../../RealAnalysis/Derivatives/Definition.lean#L861) |
| 79 | 32 | [exercise79](../../RealAnalysis/Derivatives/Definition.lean#L871) |
| 80 | 33 | [exercise80](../../RealAnalysis/Derivatives/Definition.lean#L893) |
| 81 | 33 | [exercise81](../../RealAnalysis/Derivatives/Definition.lean#L912) |
| 82 | 33 | [exercise82](../../RealAnalysis/Derivatives/Definition.lean#L915) |
| 83 | 33 | [exercise83](../../RealAnalysis/Derivatives/Definition.lean#L919) |
| 84 | 33 | [exercise84](../../RealAnalysis/Derivatives/Definition.lean#L925) |
| 85 | 33 | [exercise85](../../RealAnalysis/Derivatives/Definition.lean#L929) |
| 86 | 33 | [exercise86](../../RealAnalysis/Derivatives/Definition.lean#L933) |
| 87 | 33 | [exercise87](../../RealAnalysis/Derivatives/Definition.lean#L937) |
| 88 | 33 | [exercise88](../../RealAnalysis/Derivatives/Definition.lean#L942) |
| 89 | 33 | [exercise89](../../RealAnalysis/Derivatives/Definition.lean#L947) |
| 90 | 33 | [exercise90](../../RealAnalysis/Derivatives/Definition.lean#L962) |
| 91 | 33 | [exercise91](../../RealAnalysis/Derivatives/Definition.lean#L967) |
| 92 | 33 | [exercise92](../../RealAnalysis/Derivatives/Definition.lean#L972) |
| 93 | 33 | [exercise93](../../RealAnalysis/Derivatives/Definition.lean#L977) |
| 94 | 33 | [exercise94](../../RealAnalysis/Derivatives/Definition.lean#L982) |
| 95 | 33 | [exercise95](../../RealAnalysis/Derivatives/Definition.lean#L987) |
| 96 | 33 | [exercise96](../../RealAnalysis/Derivatives/Definition.lean#L1006) |
| 97 | 33 | [exercise97](../../RealAnalysis/Derivatives/Definition.lean#L1043) |
| 98 | 33 | [exercise98](../../RealAnalysis/Derivatives/Definition.lean#L1050) |
| 99 | 34 | [exercise99](../../RealAnalysis/Derivatives/Definition.lean#L1063) |
| 100 | 34 | [exercise100](../../RealAnalysis/Derivatives/Definition.lean#L1092) |
| 101 | 34 | [exercise101](../../RealAnalysis/Derivatives/Definition.lean#L1102) |
| 102 | 34 | [exercise102](../../RealAnalysis/Derivatives/Definition.lean#L1109) |
| 103 | 34 | [exercise103](../../RealAnalysis/Derivatives/Definition.lean#L1112) |
| 104 | 34 | [exercise104](../../RealAnalysis/Derivatives/Definition.lean#L1121), [exercise104Comparison](../../RealAnalysis/Derivatives/Definition.lean#L1130) |
| 105 | 34 | [exercise105](../../RealAnalysis/Derivatives/Definition.lean#L1137) |
| 106 | 51 | [exercise106](../../RealAnalysis/Derivatives/Rules.lean#L283) |
| 107 | 51 | [exercise107](../../RealAnalysis/Derivatives/Rules.lean#L288) |
| 108 | 51 | [exercise108](../../RealAnalysis/Derivatives/Rules.lean#L293) |
| 109 | 51 | [exercise109](../../RealAnalysis/Derivatives/Rules.lean#L298) |
| 110 | 51 | [exercise110](../../RealAnalysis/Derivatives/Rules.lean#L303) |
| 111 | 51 | [exercise111](../../RealAnalysis/Derivatives/Rules.lean#L308) |
| 112 | 51 | [exercise112](../../RealAnalysis/Derivatives/Rules.lean#L313) |
| 113 | 51 | [exercise113](../../RealAnalysis/Derivatives/Rules.lean#L318) |
| 114 | 51 | [exercise114](../../RealAnalysis/Derivatives/Rules.lean#L323) |
| 115 | 51 | [exercise115](../../RealAnalysis/Derivatives/Rules.lean#L328) |
| 116 | 51 | [exercise116](../../RealAnalysis/Derivatives/Rules.lean#L333) |
| 117 | 51 | [exercise117](../../RealAnalysis/Derivatives/Rules.lean#L338) |
| 118 | 51 | [exercise118](../../RealAnalysis/Derivatives/Rules.lean#L343) |
| 119 | 51 | [exercise119](../../RealAnalysis/Derivatives/Rules.lean#L349) |
| 120 | 51 | [exercise120](../../RealAnalysis/Derivatives/Rules.lean#L356) |
| 121 | 51 | [exercise121](../../RealAnalysis/Derivatives/Rules.lean#L362) |
| 122 | 51 | [exercise122](../../RealAnalysis/Derivatives/Rules.lean#L368) |
| 123 | 51 | [exercise123](../../RealAnalysis/Derivatives/Rules.lean#L373) |
| 124 | 51 | [exercise124](../../RealAnalysis/Derivatives/Rules.lean#L378) |
| 125 | 51 | [exercise125](../../RealAnalysis/Derivatives/Rules.lean#L383) |
| 126 | 51 | [exercise126](../../RealAnalysis/Derivatives/Rules.lean#L390) |
| 127 | 51 | [exercise127](../../RealAnalysis/Derivatives/Rules.lean#L395) |
| 128 | 51 | [exercise128](../../RealAnalysis/Derivatives/Rules.lean#L400) |
| 129 | 51 | [exercise129](../../RealAnalysis/Derivatives/Rules.lean#L407) |
| 130 | 52 | [exercise130](../../RealAnalysis/Derivatives/Rules.lean#L457) |
| 131 | 52 | [exercise131](../../RealAnalysis/Derivatives/Rules.lean#L469) |
| 132 | 52 | [exercise132](../../RealAnalysis/Derivatives/Rules.lean#L484) |
| 133 | 52 | [exercise133](../../RealAnalysis/Derivatives/Rules.lean#L502) |
| 134 | 52 | [exercise134](../../RealAnalysis/Derivatives/Rules.lean#L508) |
| 135 | 52 | [exercise135](../../RealAnalysis/Derivatives/Rules.lean#L514) |
| 136 | 52 | [exercise136](../../RealAnalysis/Derivatives/Rules.lean#L552) |
| 137 | 52 | [exercise137](../../RealAnalysis/Derivatives/Rules.lean#L520) |
| 138 | 52 | [exercise138](../../RealAnalysis/Derivatives/Rules.lean#L526) |
| 139 | 52 | [exercise139](../../RealAnalysis/Derivatives/Rules.lean#L532) |
| 140 | 52 | [exercise140](../../RealAnalysis/Derivatives/Rules.lean#L538), [exercise140Unique](../../RealAnalysis/Derivatives/Rules.lean#L562) |
| 141 | 52 | [exercise141](../../RealAnalysis/Derivatives/Rules.lean#L544), [exercise141Unique](../../RealAnalysis/Derivatives/Rules.lean#L567) |
| 142 | 52 | [exercise142](../../RealAnalysis/Derivatives/Rules.lean#L572), [exercise142Points](../../RealAnalysis/Derivatives/Rules.lean#L577) |
| 143 | 52 | [exercise143](../../RealAnalysis/Derivatives/Rules.lean#L597), [exercise143Second](../../RealAnalysis/Derivatives/Rules.lean#L602), [exercise143Data](../../RealAnalysis/Derivatives/Rules.lean#L642) |
| 144 | 52 | [exercise144](../../RealAnalysis/Derivatives/Rules.lean#L607), [exercise144Acceleration](../../RealAnalysis/Derivatives/Rules.lean#L612), [exercise144Stops](../../RealAnalysis/Derivatives/Rules.lean#L645) |
| 145 | 52 | [exercise145](../../RealAnalysis/Derivatives/Rules.lean#L617) |
| 146 | 52 | [exercise146](../../RealAnalysis/Derivatives/Rules.lean#L622), [exercise146Initial](../../RealAnalysis/Derivatives/Rules.lean#L652) |
| 147 | 52 | [exercise147](../../RealAnalysis/Derivatives/Rules.lean#L627), [exercise147Samples](../../RealAnalysis/Derivatives/Rules.lean#L658) |
| 148 | 52 | [exercise148](../../RealAnalysis/Derivatives/Rules.lean#L632) |
| 149 | 53 | [exercise149](../../RealAnalysis/Derivatives/Rules.lean#L637), [exercise149Numeric](../../RealAnalysis/Derivatives/Rules.lean#L668) |
| 150 | 61 | [exercise150](../../RealAnalysis/Derivatives/Rules.lean#L774), [exercise150Acceleration](../../RealAnalysis/Derivatives/Rules.lean#L779), [exercise150Intervals](../../RealAnalysis/Derivatives/Rules.lean#L863) |
| 151 | 61 | [exercise151](../../RealAnalysis/Derivatives/Rules.lean#L784), [exercise151Acceleration](../../RealAnalysis/Derivatives/Rules.lean#L789), [exercise151Intervals](../../RealAnalysis/Derivatives/Rules.lean#L873) |
| 152 | 61 | [exercise152](../../RealAnalysis/Derivatives/Rules.lean#L794), [exercise152Acceleration](../../RealAnalysis/Derivatives/Rules.lean#L799), [exercise152Intervals](../../RealAnalysis/Derivatives/Rules.lean#L884) |
| 153 | 61 | [exercise153](../../RealAnalysis/Derivatives/Rules.lean#L805), [exercise153Acceleration](../../RealAnalysis/Derivatives/Rules.lean#L810), [exercise153AtThree](../../RealAnalysis/Derivatives/Rules.lean#L898) |
| 154 | 61 | [exercise154](../../RealAnalysis/Derivatives/Rules.lean#L815), [exercise154Impact](../../RealAnalysis/Derivatives/Rules.lean#L903) |
| 155 | 61 | [exercise155](../../RealAnalysis/Derivatives/Rules.lean#L820), [exercise155Crossings](../../RealAnalysis/Derivatives/Rules.lean#L917) |
| 156 | 61 | [exercise156](../../RealAnalysis/Derivatives/Rules.lean#L825), [exercise156Acceleration](../../RealAnalysis/Derivatives/Rules.lean#L830), [exercise156Values](../../RealAnalysis/Derivatives/Rules.lean#L932) |
| 157 | 61 | [exercise157](../../RealAnalysis/Derivatives/Rules.lean#L835), [exercise157Acceleration](../../RealAnalysis/Derivatives/Rules.lean#L840), [exercise157Values](../../RealAnalysis/Derivatives/Rules.lean#L942), [exercise157Peak](../../RealAnalysis/Derivatives/Rules.lean#L948), [exercise157Impact](../../RealAnalysis/Derivatives/Rules.lean#L959) |
| 158 | 61 | [exercise158](../../RealAnalysis/Derivatives/Rules.lean#L845), [exercise158Acceleration](../../RealAnalysis/Derivatives/Rules.lean#L850), [exercise158Directions](../../RealAnalysis/Derivatives/Rules.lean#L975) |
| 159 | 61 | [exercise159](../../RealAnalysis/Derivatives/Rules.lean#L1016), [exercise159Signs](../../RealAnalysis/Derivatives/Rules.lean#L1034) |
| 160 | 62 | [exercise160](../../RealAnalysis/Derivatives/Rules.lean#L1043), [exercise160Costs](../../RealAnalysis/Derivatives/Rules.lean#L1099) |
| 161 | 62 | [exercise161](../../RealAnalysis/Derivatives/Rules.lean#L1048), [exercise161Marginal](../../RealAnalysis/Derivatives/Rules.lean#L1103) |
| 162 | 62 | [exercise162](../../RealAnalysis/Derivatives/Rules.lean#L1053), [exercise162Comparison](../../RealAnalysis/Derivatives/Rules.lean#L1106) |
| 163 | 62 | [exercise163Cost](../../RealAnalysis/Derivatives/Rules.lean#L1058), [exercise163](../../RealAnalysis/Derivatives/Rules.lean#L1063), [exercise163Profit](../../RealAnalysis/Derivatives/Rules.lean#L1068), [exercise163Rates](../../RealAnalysis/Derivatives/Rules.lean#L1111) |
| 164 | 62 | [exercise164](../../RealAnalysis/Derivatives/Rules.lean#L1073), [exercise164Second](../../RealAnalysis/Derivatives/Rules.lean#L1078), [exercise164Rates](../../RealAnalysis/Derivatives/Rules.lean#L1116) |
| 165 | 62 | [exercise165](../../RealAnalysis/Derivatives/Rules.lean#L1083), [exercise165Second](../../RealAnalysis/Derivatives/Rules.lean#L1088), [exercise165Rates](../../RealAnalysis/Derivatives/Rules.lean#L1124) |
| 166 | 62 | [exercise166](../../RealAnalysis/Derivatives/Rules.lean#L1094), [exercise166Numeric](../../RealAnalysis/Derivatives/Rules.lean#L1130) |
| 167 | 63 | [exercise167](../../RealAnalysis/Derivatives/Rules.lean#L1195), [exercise167Rate](../../RealAnalysis/Derivatives/Rules.lean#L1205), [exercise167Second](../../RealAnalysis/Derivatives/Rules.lean#L1210) |
| 168 | 63 | [exercise168](../../RealAnalysis/Derivatives/Rules.lean#L1217), [exercise168Rate](../../RealAnalysis/Derivatives/Rules.lean#L1227), [exercise168Second](../../RealAnalysis/Derivatives/Rules.lean#L1232) |
| 169 | 63 | [exercise169](../../RealAnalysis/Derivatives/Rules.lean#L1240), [exercise169Rate](../../RealAnalysis/Derivatives/Rules.lean#L1250), [exercise169Second](../../RealAnalysis/Derivatives/Rules.lean#L1255) |
| 170 | 63 | [exercise170](../../RealAnalysis/Derivatives/Rules.lean#L1263), [exercise170Rate](../../RealAnalysis/Derivatives/Rules.lean#L1273), [exercise170Second](../../RealAnalysis/Derivatives/Rules.lean#L1278), [exercise170Comparison](../../RealAnalysis/Derivatives/Rules.lean#L1288) |
| 171 | 63 | [exercise171](../../RealAnalysis/Derivatives/Rules.lean#L1303), [exercise171Second](../../RealAnalysis/Derivatives/Rules.lean#L1308), [exercise171Unbounded](../../RealAnalysis/Derivatives/Rules.lean#L1336) |
| 172 | 64 | [exercise172](../../RealAnalysis/Derivatives/Rules.lean#L1313), [exercise172Second](../../RealAnalysis/Derivatives/Rules.lean#L1318), [exercise172Half](../../RealAnalysis/Derivatives/Rules.lean#L1342), [exercise172Shape](../../RealAnalysis/Derivatives/Rules.lean#L1349) |
| 173 | 64 | [exercise173](../../RealAnalysis/Derivatives/Rules.lean#L1324), [exercise173Second](../../RealAnalysis/Derivatives/Rules.lean#L1329), [exercise173Shape](../../RealAnalysis/Derivatives/Rules.lean#L1363), [exercise173Graphs](../../RealAnalysis/Derivatives/Rules.lean#L1371) |
| 174 | 64 | [exercise174Linear](../../RealAnalysis/Derivatives/Rules.lean#L1383), [exercise174Saturating](../../RealAnalysis/Derivatives/Rules.lean#L1403), [exercise174](../../RealAnalysis/Derivatives/Rules.lean#L1412) |
| 175 | 73 | [exercise175](../../RealAnalysis/Derivatives/Chain.lean#L344) |
| 176 | 73 | [exercise176](../../RealAnalysis/Derivatives/Chain.lean#L350) |
| 177 | 73 | [exercise177](../../RealAnalysis/Derivatives/Chain.lean#L356) |
| 178 | 73 | [exercise178](../../RealAnalysis/Derivatives/Chain.lean#L362) |
| 179 | 73 | [exercise179](../../RealAnalysis/Derivatives/Chain.lean#L368) |
| 180 | 73 | [exercise180](../../RealAnalysis/Derivatives/Chain.lean#L374) |
| 181 | 73 | [exercise181](../../RealAnalysis/Derivatives/Chain.lean#L380) |
| 182 | 73 | [exercise182](../../RealAnalysis/Derivatives/Chain.lean#L386) |
| 183 | 73 | [exercise183](../../RealAnalysis/Derivatives/Chain.lean#L392) |
| 184 | 73 | [exercise184](../../RealAnalysis/Derivatives/Chain.lean#L398) |
| 185 | 73 | [exercise185](../../RealAnalysis/Derivatives/Chain.lean#L406) |
| 186 | 73 | [exercise186](../../RealAnalysis/Derivatives/Chain.lean#L410) |
| 187 | 73 | [exercise187](../../RealAnalysis/Derivatives/Chain.lean#L414) |
| 188 | 73 | [exercise188](../../RealAnalysis/Derivatives/Chain.lean#L419) |
| 189 | 73 | [exercise189](../../RealAnalysis/Derivatives/Chain.lean#L429) |
| 190 | 73 | [exercise190](../../RealAnalysis/Derivatives/Chain.lean#L434) |
| 191 | 73 | [exercise191first](../../RealAnalysis/Derivatives/Chain.lean#L453), [exercise191second](../../RealAnalysis/Derivatives/Chain.lean#L459), [exercise191](../../RealAnalysis/Derivatives/Chain.lean#L519) |
| 192 | 73 | [exercise192second](../../RealAnalysis/Derivatives/Chain.lean#L465), [exercise192](../../RealAnalysis/Derivatives/Chain.lean#L524) |
| 193 | 73 | [exercise193first](../../RealAnalysis/Derivatives/Chain.lean#L471), [exercise193second](../../RealAnalysis/Derivatives/Chain.lean#L477), [exercise193](../../RealAnalysis/Derivatives/Chain.lean#L529) |
| 194 | 73 | [exercise194first](../../RealAnalysis/Derivatives/Chain.lean#L483), [exercise194second](../../RealAnalysis/Derivatives/Chain.lean#L489), [exercise194](../../RealAnalysis/Derivatives/Chain.lean#L534) |
| 195 | 73 | [exercise195first](../../RealAnalysis/Derivatives/Chain.lean#L495), [exercise195second](../../RealAnalysis/Derivatives/Chain.lean#L501), [exercise195](../../RealAnalysis/Derivatives/Chain.lean#L541) |
| 196 | 73 | [exercise196first](../../RealAnalysis/Derivatives/Chain.lean#L507), [exercise196second](../../RealAnalysis/Derivatives/Chain.lean#L513), [exercise196](../../RealAnalysis/Derivatives/Chain.lean#L547) |
| 197 | 73 | [exercise197slope](../../RealAnalysis/Derivatives/Chain.lean#L553), [exercise197](../../RealAnalysis/Derivatives/Chain.lean#L602) |
| 198 | 73 | [exercise198slope](../../RealAnalysis/Derivatives/Chain.lean#L559), [exercise198](../../RealAnalysis/Derivatives/Chain.lean#L618) |
| 199 | 73 | [exercise199](../../RealAnalysis/Derivatives/Chain.lean#L638), [exercise199ordinates](../../RealAnalysis/Derivatives/Chain.lean#L657) |
| 200 | 73 | [exercise200](../../RealAnalysis/Derivatives/Chain.lean#L565), [exercise200value](../../RealAnalysis/Derivatives/Chain.lean#L668) |
| 201 | 73 | [exercise201slope](../../RealAnalysis/Derivatives/Chain.lean#L571), [exercise201](../../RealAnalysis/Derivatives/Chain.lean#L671) |
| 202 | 73 | [exercise202velocity](../../RealAnalysis/Derivatives/Chain.lean#L577), [exercise202acceleration](../../RealAnalysis/Derivatives/Chain.lean#L583), [exercise202](../../RealAnalysis/Derivatives/Chain.lean#L679), [exercise202samples](../../RealAnalysis/Derivatives/Chain.lean#L1480), [exercise202bounds](../../RealAnalysis/Derivatives/Chain.lean#L1487), [exercise202period](../../RealAnalysis/Derivatives/Chain.lean#L1494) |
| 203 | 74 | [exercise203rate](../../RealAnalysis/Derivatives/Chain.lean#L589), [exercise203](../../RealAnalysis/Derivatives/Chain.lean#L705) |
| 204 | 74 | [exercise204rate](../../RealAnalysis/Derivatives/Chain.lean#L595), [exercise204](../../RealAnalysis/Derivatives/Chain.lean#L735) |
| 205 | 74 | [exercise205](../../RealAnalysis/Derivatives/Chain.lean#L68) |
| 206 | 74 | [exercise206](../../RealAnalysis/Derivatives/Chain.lean#L71) |
| 207 | 74 | [exercise207](../../RealAnalysis/Derivatives/Chain.lean#L78) |
| 208 | 74 | [exercise208](../../RealAnalysis/Derivatives/Chain.lean#L765) |
| 209 | 74 | [exercise209first](../../RealAnalysis/Derivatives/Chain.lean#L778), [exercise209second](../../RealAnalysis/Derivatives/Chain.lean#L784), [exercise209third](../../RealAnalysis/Derivatives/Chain.lean#L790), [exercise209](../../RealAnalysis/Derivatives/Chain.lean#L862) |
| 210 | 74 | [exercise210first](../../RealAnalysis/Derivatives/Chain.lean#L796), [exercise210second](../../RealAnalysis/Derivatives/Chain.lean#L802), [exercise210](../../RealAnalysis/Derivatives/Chain.lean#L868) |
| 211 | 74 | [exercise211first](../../RealAnalysis/Derivatives/Chain.lean#L808), [exercise211second](../../RealAnalysis/Derivatives/Chain.lean#L814), [exercise211third](../../RealAnalysis/Derivatives/Chain.lean#L820), [exercise211fourth](../../RealAnalysis/Derivatives/Chain.lean#L826), [exercise211](../../RealAnalysis/Derivatives/Chain.lean#L873) |
| 212 | 74 | [exercise212first](../../RealAnalysis/Derivatives/Chain.lean#L832), [exercise212second](../../RealAnalysis/Derivatives/Chain.lean#L838), [exercise212](../../RealAnalysis/Derivatives/Chain.lean#L882) |
| 213 | 74 | [exercise213first](../../RealAnalysis/Derivatives/Chain.lean#L844), [exercise213second](../../RealAnalysis/Derivatives/Chain.lean#L850), [exercise213third](../../RealAnalysis/Derivatives/Chain.lean#L856), [exercise213](../../RealAnalysis/Derivatives/Chain.lean#L890) |
| 214 | 85 | [exercise214](../../RealAnalysis/Derivatives/Chain.lean#L1042) |
| 215 | 85 | [exercise215](../../RealAnalysis/Derivatives/Chain.lean#L1048) |
| 216 | 85 | [exercise216](../../RealAnalysis/Derivatives/Chain.lean#L1054) |
| 217 | 85 | [exercise217](../../RealAnalysis/Derivatives/Chain.lean#L1060) |
| 218 | 85 | [exercise218](../../RealAnalysis/Derivatives/Chain.lean#L1066) |
| 219 | 85 | [exercise219](../../RealAnalysis/Derivatives/Chain.lean#L1072) |
| 220 | 85 | [exercise220parts](../../RealAnalysis/Derivatives/Chain.lean#L1084), [exercise220](../../RealAnalysis/Derivatives/Chain.lean#L1108) |
| 221 | 85 | [exercise221parts](../../RealAnalysis/Derivatives/Chain.lean#L1087), [exercise221](../../RealAnalysis/Derivatives/Chain.lean#L1114) |
| 222 | 85 | [exercise222parts](../../RealAnalysis/Derivatives/Chain.lean#L1090), [exercise222](../../RealAnalysis/Derivatives/Chain.lean#L1120) |
| 223 | 85 | [exercise223parts](../../RealAnalysis/Derivatives/Chain.lean#L1093), [exercise223](../../RealAnalysis/Derivatives/Chain.lean#L1126) |
| 224 | 85 | [exercise224parts](../../RealAnalysis/Derivatives/Chain.lean#L1096), [exercise224](../../RealAnalysis/Derivatives/Chain.lean#L1132) |
| 225 | 85 | [exercise225parts](../../RealAnalysis/Derivatives/Chain.lean#L1099), [exercise225](../../RealAnalysis/Derivatives/Chain.lean#L1138) |
| 226 | 85 | [exercise226parts](../../RealAnalysis/Derivatives/Chain.lean#L1102), [exercise226](../../RealAnalysis/Derivatives/Chain.lean#L1144) |
| 227 | 85 | [exercise227parts](../../RealAnalysis/Derivatives/Chain.lean#L1105), [exercise227](../../RealAnalysis/Derivatives/Chain.lean#L1150) |
| 228 | 85 | [exercise228](../../RealAnalysis/Derivatives/Chain.lean#L1156) |
| 229 | 85 | [exercise229](../../RealAnalysis/Derivatives/Chain.lean#L1162) |
| 230 | 85 | [exercise230](../../RealAnalysis/Derivatives/Chain.lean#L1168) |
| 231 | 85 | [exercise231](../../RealAnalysis/Derivatives/Chain.lean#L1174) |
| 232 | 85 | [exercise232](../../RealAnalysis/Derivatives/Chain.lean#L1180) |
| 233 | 85 | [exercise233](../../RealAnalysis/Derivatives/Chain.lean#L1186) |
| 234 | 85 | [exercise234](../../RealAnalysis/Derivatives/Chain.lean#L1192) |
| 235 | 85 | [exercise235](../../RealAnalysis/Derivatives/Chain.lean#L1198) |
| 236 | 85 | [exercise236](../../RealAnalysis/Derivatives/Chain.lean#L1204) |
| 237 | 85 | [exercise237](../../RealAnalysis/Derivatives/Chain.lean#L1210) |
| 238 | 85 | [exercise238](../../RealAnalysis/Derivatives/Chain.lean#L1219) |
| 239 | 85 | [exercise239](../../RealAnalysis/Derivatives/Chain.lean#L1230) |
| 240 | 85 | [exercise240](../../RealAnalysis/Derivatives/Chain.lean#L1239) |
| 241 | 85 | [exercise241](../../RealAnalysis/Derivatives/Chain.lean#L1253) |
| 242 | 85 | [exercise242](../../RealAnalysis/Derivatives/Chain.lean#L1257) |
| 243 | 85 | [exercise243](../../RealAnalysis/Derivatives/Chain.lean#L1263) |
| 244 | 85 | [exercise244](../../RealAnalysis/Derivatives/Chain.lean#L1294) |
| 245 | 86 | [exercise245](../../RealAnalysis/Derivatives/Chain.lean#L1311) |
| 246 | 86 | [exercise246](../../RealAnalysis/Derivatives/Chain.lean#L1316) |
| 247 | 86 | [exercise247](../../RealAnalysis/Derivatives/Chain.lean#L1321) |
| 248 | 86 | [exercise248](../../RealAnalysis/Derivatives/Chain.lean#L1328) |
| 249 | 86 | [exercise249](../../RealAnalysis/Derivatives/Chain.lean#L1334) |
| 250 | 86 | [exercise250](../../RealAnalysis/Derivatives/Chain.lean#L1339) |
| 251 | 86 | [exercise251](../../RealAnalysis/Derivatives/Chain.lean#L1344) |
| 252 | 86 | [exercise252](../../RealAnalysis/Derivatives/Chain.lean#L1352) |
| 253 | 86 | [exercise253velocity](../../RealAnalysis/Derivatives/Chain.lean#L1360), [exercise253acceleration](../../RealAnalysis/Derivatives/Chain.lean#L1366), [exercise253](../../RealAnalysis/Derivatives/Chain.lean#L1410) |
| 254 | 86 | [exercise254velocity](../../RealAnalysis/Derivatives/Chain.lean#L1372), [exercise254](../../RealAnalysis/Derivatives/Chain.lean#L1423) |
| 255 | 86 | [exercise255marginal](../../RealAnalysis/Derivatives/Chain.lean#L1378), [exercise255](../../RealAnalysis/Derivatives/Chain.lean#L1438), [exercise255value](../../RealAnalysis/Derivatives/Chain.lean#L1447) |
| 256 | 86 | [exercise256](../../RealAnalysis/Derivatives/Chain.lean#L1384), [exercise256value](../../RealAnalysis/Derivatives/Chain.lean#L1452) |
| 257 | 86 | [exercise257](../../RealAnalysis/Derivatives/Chain.lean#L1390), [exercise257value](../../RealAnalysis/Derivatives/Chain.lean#L1457) |
| 258 | 86 | [exercise258rate](../../RealAnalysis/Derivatives/Chain.lean#L1396), [exercise258](../../RealAnalysis/Derivatives/Chain.lean#L1462) |
| 259 | 86 | [exercise259rate](../../RealAnalysis/Derivatives/Chain.lean#L1402), [exercise259](../../RealAnalysis/Derivatives/Chain.lean#L1469) |
| 260 | 94 | [exercise260](../../RealAnalysis/Derivatives/Inverse.lean#L154) |
| 261 | 94 | [exercise261](../../RealAnalysis/Derivatives/Inverse.lean#L160) |
| 262 | 94 | [exercise262](../../RealAnalysis/Derivatives/Inverse.lean#L166), [exercise262Reflection](../../RealAnalysis/Derivatives/Inverse.lean#L179) |
| 263 | 94 | [exercise263](../../RealAnalysis/Derivatives/Inverse.lean#L172) |
| 264 | 94 | [exercise264Forward](../../RealAnalysis/Derivatives/Inverse.lean#L185), [exercise264](../../RealAnalysis/Derivatives/Inverse.lean#L191), [exercise264Formula](../../RealAnalysis/Derivatives/Inverse.lean#L355) |
| 265 | 94 | [exercise265Forward](../../RealAnalysis/Derivatives/Inverse.lean#L196), [exercise265](../../RealAnalysis/Derivatives/Inverse.lean#L202), [exercise265Formula](../../RealAnalysis/Derivatives/Inverse.lean#L356) |
| 266 | 94 | [exercise266Forward](../../RealAnalysis/Derivatives/Inverse.lean#L207), [exercise266](../../RealAnalysis/Derivatives/Inverse.lean#L213), [exercise266Formula](../../RealAnalysis/Derivatives/Inverse.lean#L357) |
| 267 | 94 | [exercise267Forward](../../RealAnalysis/Derivatives/Inverse.lean#L218), [exercise267](../../RealAnalysis/Derivatives/Inverse.lean#L224), [exercise267Formula](../../RealAnalysis/Derivatives/Inverse.lean#L359) |
| 268 | 94 | [exercise268Forward](../../RealAnalysis/Derivatives/Inverse.lean#L229), [exercise268](../../RealAnalysis/Derivatives/Inverse.lean#L235) |
| 269 | 94 | [exercise269Forward](../../RealAnalysis/Derivatives/Inverse.lean#L240), [exercise269](../../RealAnalysis/Derivatives/Inverse.lean#L246) |
| 270 | 94 | [exercise270Forward](../../RealAnalysis/Derivatives/Inverse.lean#L251), [exercise270](../../RealAnalysis/Derivatives/Inverse.lean#L257) |
| 271 | 94 | [exercise271Forward](../../RealAnalysis/Derivatives/Inverse.lean#L262), [exercise271](../../RealAnalysis/Derivatives/Inverse.lean#L268) |
| 272 | 94 | [exercise272Forward](../../RealAnalysis/Derivatives/Inverse.lean#L273), [exercise272](../../RealAnalysis/Derivatives/Inverse.lean#L279) |
| 273 | 94 | [exercise273Forward](../../RealAnalysis/Derivatives/Inverse.lean#L284), [exercise273](../../RealAnalysis/Derivatives/Inverse.lean#L290) |
| 274 | 95 | [exercise274Forward](../../RealAnalysis/Derivatives/Inverse.lean#L295), [exercise274](../../RealAnalysis/Derivatives/Inverse.lean#L301) |
| 275 | 95 | [exercise275Forward](../../RealAnalysis/Derivatives/Inverse.lean#L307), [exercise275](../../RealAnalysis/Derivatives/Inverse.lean#L313) |
| 276 | 95 | [exercise276Forward](../../RealAnalysis/Derivatives/Inverse.lean#L319), [exercise276](../../RealAnalysis/Derivatives/Inverse.lean#L325) |
| 277 | 95 | [exercise277Forward](../../RealAnalysis/Derivatives/Inverse.lean#L331), [exercise277](../../RealAnalysis/Derivatives/Inverse.lean#L337) |
| 278 | 95 | [exercise278Forward](../../RealAnalysis/Derivatives/Inverse.lean#L343), [exercise278](../../RealAnalysis/Derivatives/Inverse.lean#L349) |
| 279 | 95 | [exercise279](../../RealAnalysis/Derivatives/Inverse.lean#L362) |
| 280 | 95 | [exercise280](../../RealAnalysis/Derivatives/Inverse.lean#L368) |
| 281 | 95 | [exercise281](../../RealAnalysis/Derivatives/Inverse.lean#L374) |
| 282 | 95 | [exercise282](../../RealAnalysis/Derivatives/Inverse.lean#L380) |
| 283 | 95 | [exercise283](../../RealAnalysis/Derivatives/Inverse.lean#L386) |
| 284 | 95 | [exercise284](../../RealAnalysis/Derivatives/Inverse.lean#L392) |
| 285 | 95 | [exercise285](../../RealAnalysis/Derivatives/Inverse.lean#L398) |
| 286 | 95 | [exercise286](../../RealAnalysis/Derivatives/Inverse.lean#L404) |
| 287 | 95 | [exercise287](../../RealAnalysis/Derivatives/Inverse.lean#L410) |
| 288 | 95 | [exercise288](../../RealAnalysis/Derivatives/Inverse.lean#L416) |
| 289 | 95 | [exercise289](../../RealAnalysis/Derivatives/Inverse.lean#L422) |
| 290 | 95 | [exercise290](../../RealAnalysis/Derivatives/Inverse.lean#L426) |
| 291 | 95 | [exercise291](../../RealAnalysis/Derivatives/Inverse.lean#L430) |
| 292 | 95 | [exercise292](../../RealAnalysis/Derivatives/Inverse.lean#L434) |
| 293 | 95 | [exercise293](../../RealAnalysis/Derivatives/Inverse.lean#L438) |
| 294 | 95 | [exercise294](../../RealAnalysis/Derivatives/Inverse.lean#L442) |
| 295 | 95 | [exercise295](../../RealAnalysis/Derivatives/Inverse.lean#L446), [exercise295Acceleration](../../RealAnalysis/Derivatives/Inverse.lean#L452), [exercise295Times](../../RealAnalysis/Derivatives/Inverse.lean#L483) |
| 296 | 95 | [exercise296](../../RealAnalysis/Derivatives/Inverse.lean#L458), [exercise296Rate](../../RealAnalysis/Derivatives/Inverse.lean#L488) |
| 297 | 95 | [exercise297](../../RealAnalysis/Derivatives/Inverse.lean#L464), [exercise297Rate](../../RealAnalysis/Derivatives/Inverse.lean#L494) |
| 298 | 96 | [exercise298](../../RealAnalysis/Derivatives/Inverse.lean#L470), [exercise298Rate](../../RealAnalysis/Derivatives/Inverse.lean#L500) |
| 299 | 96 | [exercise299](../../RealAnalysis/Derivatives/Inverse.lean#L476), [exercise299Rate](../../RealAnalysis/Derivatives/Inverse.lean#L508), [exercise299Samples](../../RealAnalysis/Derivatives/Inverse.lean#L515), [exercise299Signs](../../RealAnalysis/Derivatives/Inverse.lean#L525) |
| 300 | 105 | [exercise300](../../RealAnalysis/Derivatives/Implicit.lean#L90) |
| 301 | 105 | [exercise301](../../RealAnalysis/Derivatives/Implicit.lean#L100) |
| 302 | 105 | [exercise302](../../RealAnalysis/Derivatives/Implicit.lean#L110) |
| 303 | 105 | [exercise303](../../RealAnalysis/Derivatives/Implicit.lean#L120) |
| 304 | 105 | [exercise304](../../RealAnalysis/Derivatives/Implicit.lean#L130) |
| 305 | 105 | [exercise305](../../RealAnalysis/Derivatives/Implicit.lean#L140) |
| 306 | 105 | [exercise306](../../RealAnalysis/Derivatives/Implicit.lean#L150) |
| 307 | 105 | [exercise307](../../RealAnalysis/Derivatives/Implicit.lean#L160) |
| 308 | 105 | [exercise308](../../RealAnalysis/Derivatives/Implicit.lean#L170) |
| 309 | 105 | [exercise309](../../RealAnalysis/Derivatives/Implicit.lean#L180) |
| 310 | 105 | [exercise310](../../RealAnalysis/Derivatives/Implicit.lean#L190), [exercise310Line](../../RealAnalysis/Derivatives/Implicit.lean#L424), [exercise310Contact](../../RealAnalysis/Derivatives/Implicit.lean#L544) |
| 311 | 105 | [exercise311](../../RealAnalysis/Derivatives/Implicit.lean#L200), [exercise311Line](../../RealAnalysis/Derivatives/Implicit.lean#L429), [exercise311Contact](../../RealAnalysis/Derivatives/Implicit.lean#L552) |
| 312 | 105 | [exercise312](../../RealAnalysis/Derivatives/Implicit.lean#L210), [exercise312Line](../../RealAnalysis/Derivatives/Implicit.lean#L471), [exercise312Contact](../../RealAnalysis/Derivatives/Implicit.lean#L616) |
| 313 | 105 | [exercise313](../../RealAnalysis/Derivatives/Implicit.lean#L220), [exercise313Line](../../RealAnalysis/Derivatives/Implicit.lean#L475), [exercise313Contact](../../RealAnalysis/Derivatives/Implicit.lean#L627) |
| 314 | 105 | [exercise314](../../RealAnalysis/Derivatives/Implicit.lean#L230), [exercise314Line](../../RealAnalysis/Derivatives/Implicit.lean#L434), [exercise314Contact](../../RealAnalysis/Derivatives/Implicit.lean#L560) |
| 315 | 105 | [exercise315](../../RealAnalysis/Derivatives/Implicit.lean#L240), [exercise315Line](../../RealAnalysis/Derivatives/Implicit.lean#L479), [exercise315Contact](../../RealAnalysis/Derivatives/Implicit.lean#L635) |
| 316 | 105 | [exercise316](../../RealAnalysis/Derivatives/Implicit.lean#L250), [exercise316Line](../../RealAnalysis/Derivatives/Implicit.lean#L439), [exercise316Normal](../../RealAnalysis/Derivatives/Implicit.lean#L483), [exercise316Contact](../../RealAnalysis/Derivatives/Implicit.lean#L568) |
| 317 | 105 | [exercise317](../../RealAnalysis/Derivatives/Implicit.lean#L260), [exercise317Line](../../RealAnalysis/Derivatives/Implicit.lean#L444), [exercise317Intersection](../../RealAnalysis/Derivatives/Implicit.lean#L488), [exercise317Contact](../../RealAnalysis/Derivatives/Implicit.lean#L576) |
| 318 | 105 | [exercise318](../../RealAnalysis/Derivatives/Implicit.lean#L270), [exercise318Vertical](../../RealAnalysis/Derivatives/Implicit.lean#L495) |
| 319 | 105 | [exercise319](../../RealAnalysis/Derivatives/Implicit.lean#L280), [exercise319Intercepts](../../RealAnalysis/Derivatives/Implicit.lean#L511) |
| 320 | 105 | [exercise320](../../RealAnalysis/Derivatives/Implicit.lean#L290), [exercise320Line](../../RealAnalysis/Derivatives/Implicit.lean#L518) |
| 321 | 105 | [exercise321](../../RealAnalysis/Derivatives/Implicit.lean#L300), [exercise321Line](../../RealAnalysis/Derivatives/Implicit.lean#L449), [exercise321Contact](../../RealAnalysis/Derivatives/Implicit.lean#L584) |
| 322 | 105 | [exercise322](../../RealAnalysis/Derivatives/Implicit.lean#L310), [exercise322Second](../../RealAnalysis/Derivatives/Implicit.lean#L524) |
| 323 | 106 | [exercise323](../../RealAnalysis/Derivatives/Implicit.lean#L320), [exercise323Rate](../../RealAnalysis/Derivatives/Implicit.lean#L454), [exercise323Contact](../../RealAnalysis/Derivatives/Implicit.lean#L592), [exercise323Production](../../RealAnalysis/Derivatives/Implicit.lean#L642) |
| 324 | 106 | [exercise324](../../RealAnalysis/Derivatives/Implicit.lean#L330), [exercise324Rate](../../RealAnalysis/Derivatives/Implicit.lean#L459), [exercise324Contact](../../RealAnalysis/Derivatives/Implicit.lean#L600), [exercise324Production](../../RealAnalysis/Derivatives/Implicit.lean#L650) |
| 325 | 106 | [exercise325](../../RealAnalysis/Derivatives/Implicit.lean#L340), [exercise325Data](../../RealAnalysis/Derivatives/Implicit.lean#L534), [exercise325Compatible](../../RealAnalysis/Derivatives/Implicit.lean#L658) |
| 326 | 106 | [exercise326](../../RealAnalysis/Derivatives/Implicit.lean#L539) |
| 327 | 106 | [exercise327](../../RealAnalysis/Derivatives/Implicit.lean#L350), [exercise327Rate](../../RealAnalysis/Derivatives/Implicit.lean#L464), [exercise327Contact](../../RealAnalysis/Derivatives/Implicit.lean#L608) |
| 328 | 106 | [exercise328](../../RealAnalysis/Derivatives/Implicit.lean#L360) |
| 329 | 106 | [exercise329](../../RealAnalysis/Derivatives/Implicit.lean#L370) |
| 330 | 106 | [exercise330](../../RealAnalysis/Derivatives/Implicit.lean#L380) |
| 331 | 119 | [exercise331](../../RealAnalysis/Derivatives/Exponential.lean#L153) |
| 332 | 119 | [exercise332](../../RealAnalysis/Derivatives/Exponential.lean#L159) |
| 333 | 119 | [exercise333](../../RealAnalysis/Derivatives/Exponential.lean#L165) |
| 334 | 119 | [exercise334](../../RealAnalysis/Derivatives/Exponential.lean#L171) |
| 335 | 119 | [exercise335](../../RealAnalysis/Derivatives/Exponential.lean#L177) |
| 336 | 119 | [exercise336](../../RealAnalysis/Derivatives/Exponential.lean#L183) |
| 337 | 119 | [exercise337](../../RealAnalysis/Derivatives/Exponential.lean#L189) |
| 338 | 119 | [exercise338](../../RealAnalysis/Derivatives/Exponential.lean#L195) |
| 339 | 119 | [exercise339](../../RealAnalysis/Derivatives/Exponential.lean#L201) |
| 340 | 119 | [exercise340](../../RealAnalysis/Derivatives/Exponential.lean#L207) |
| 341 | 119 | [exercise341](../../RealAnalysis/Derivatives/Exponential.lean#L213) |
| 342 | 119 | [exercise342](../../RealAnalysis/Derivatives/Exponential.lean#L219) |
| 343 | 119 | [exercise343](../../RealAnalysis/Derivatives/Exponential.lean#L225) |
| 344 | 119 | [exercise344](../../RealAnalysis/Derivatives/Exponential.lean#L231) |
| 345 | 119 | [exercise345](../../RealAnalysis/Derivatives/Exponential.lean#L237) |
| 346 | 119 | [exercise346](../../RealAnalysis/Derivatives/Exponential.lean#L243) |
| 347 | 119 | [exercise347](../../RealAnalysis/Derivatives/Exponential.lean#L249) |
| 348 | 119 | [exercise348](../../RealAnalysis/Derivatives/Exponential.lean#L255) |
| 349 | 119 | [exercise349](../../RealAnalysis/Derivatives/Exponential.lean#L261) |
| 350 | 119 | [exercise350](../../RealAnalysis/Derivatives/Exponential.lean#L267) |
| 351 | 119 | [exercise351](../../RealAnalysis/Derivatives/Exponential.lean#L273) |
| 352 | 119 | [exercise352](../../RealAnalysis/Derivatives/Exponential.lean#L279), [exercise352Negative](../../RealAnalysis/Derivatives/Exponential.lean#L498) |
| 353 | 119 | [exercise353](../../RealAnalysis/Derivatives/Exponential.lean#L285) |
| 354 | 119 | [exercise354](../../RealAnalysis/Derivatives/Exponential.lean#L291), [exercise354Line](../../RealAnalysis/Derivatives/Exponential.lean#L303) |
| 355 | 119 | [exercise355](../../RealAnalysis/Derivatives/Exponential.lean#L297), [exercise355Normal](../../RealAnalysis/Derivatives/Exponential.lean#L306) |
| 356 | 119 | [exercise356](../../RealAnalysis/Derivatives/Exponential.lean#L319), [exercise356Line](../../RealAnalysis/Derivatives/Exponential.lean#L328) |
| 357 | 119 | [exercise357](../../RealAnalysis/Derivatives/Exponential.lean#L334), [exercise357Signs](../../RealAnalysis/Derivatives/Exponential.lean#L344) |
| 358 | 120 | [exercise358](../../RealAnalysis/Derivatives/Exponential.lean#L368), [exercise358Table](../../RealAnalysis/Derivatives/Exponential.lean#L376), [exercise358Horizontal](../../RealAnalysis/Derivatives/Exponential.lean#L388) |
| 359 | 120 | [exercise359](../../RealAnalysis/Derivatives/Exponential.lean#L394), [exercise359Ten](../../RealAnalysis/Derivatives/Exponential.lean#L400) |
| 360 | 120 | [exercise360](../../RealAnalysis/Derivatives/Exponential.lean#L406), [exercise360Four](../../RealAnalysis/Derivatives/Exponential.lean#L412) |
| 361 | 120 | [exercise361](../../RealAnalysis/Derivatives/Exponential.lean#L418), [exercise361Values](../../RealAnalysis/Derivatives/Exponential.lean#L424) |
| 362 | 120 | [exercise362](../../RealAnalysis/Derivatives/Exponential.lean#L433), [exercise362Value](../../RealAnalysis/Derivatives/Exponential.lean#L442) |
| 363 | 121 | [exercise363](../../RealAnalysis/Derivatives/Exponential.lean#L464), [exercise363Model](../../RealAnalysis/Derivatives/Exponential.lean#L473) |
| 364 | 121 | [exercise364](../../RealAnalysis/Derivatives/Exponential.lean#L480) |
| 365 | 121 | [exercise365](../../RealAnalysis/Derivatives/Exponential.lean#L484) |
| 366 | 121 | [exercise366](../../RealAnalysis/Derivatives/Exponential.lean#L488), [exercise366Extrapolation](../../RealAnalysis/Derivatives/Exponential.lean#L493) |
| 367 | 127 | [exercise367](../../RealAnalysis/Derivatives/Review.lean#L42) |
| 368 | 127 | [exercise368](../../RealAnalysis/Derivatives/Review.lean#L50) |
| 369 | 127 | [exercise369](../../RealAnalysis/Derivatives/Review.lean#L54) |
| 370 | 127 | [exercise370](../../RealAnalysis/Derivatives/Review.lean#L57) |
| 371 | 127 | [exercise371Derivative](../../RealAnalysis/Derivatives/Review.lean#L59), [exercise371](../../RealAnalysis/Derivatives/Review.lean#L71) |
| 372 | 127 | [exercise372Derivative](../../RealAnalysis/Derivatives/Review.lean#L65), [exercise372](../../RealAnalysis/Derivatives/Review.lean#L75) |
| 373 | 127 | [exercise373](../../RealAnalysis/Derivatives/Review.lean#L79) |
| 374 | 127 | [exercise374](../../RealAnalysis/Derivatives/Review.lean#L85) |
| 375 | 127 | [exercise375](../../RealAnalysis/Derivatives/Review.lean#L91) |
| 376 | 127 | [exercise376](../../RealAnalysis/Derivatives/Review.lean#L97) |
| 377 | 127 | [exercise377](../../RealAnalysis/Derivatives/Review.lean#L103) |
| 378 | 127 | [exercise378](../../RealAnalysis/Derivatives/Review.lean#L109) |
| 379 | 127 | [exercise379](../../RealAnalysis/Derivatives/Review.lean#L115) |
| 380 | 127 | [exercise380](../../RealAnalysis/Derivatives/Review.lean#L169) |
| 381 | 127 | [exercise381](../../RealAnalysis/Derivatives/Review.lean#L121) |
| 382 | 127 | [exercise382](../../RealAnalysis/Derivatives/Review.lean#L127), [exercise382Second](../../RealAnalysis/Derivatives/Review.lean#L133), [exercise382Third](../../RealAnalysis/Derivatives/Review.lean#L178) |
| 383 | 127 | [exercise383](../../RealAnalysis/Derivatives/Review.lean#L139), [exercise383Second](../../RealAnalysis/Derivatives/Review.lean#L145) |
| 384 | 127 | [exercise384](../../RealAnalysis/Derivatives/Review.lean#L151), [exercise384Line](../../RealAnalysis/Derivatives/Review.lean#L181) |
| 385 | 127 | [exercise385](../../RealAnalysis/Derivatives/Review.lean#L157), [exercise385Line](../../RealAnalysis/Derivatives/Review.lean#L182) |
| 386 | 127 | [exercise386](../../RealAnalysis/Derivatives/Review.lean#L186), [exercise386Sketch](../../RealAnalysis/Derivatives/Review.lean#L250), [exercise386Zeros](../../RealAnalysis/Derivatives/Review.lean#L257) |
| 387 | 127 | [exercise387](../../RealAnalysis/Derivatives/Review.lean#L203), [exercise387Corner](../../RealAnalysis/Derivatives/Review.lean#L219) |
| 388 | 127 | [exercise388](../../RealAnalysis/Derivatives/Review.lean#L163) |
| 389 | 128 | [exercise389](../../RealAnalysis/Derivatives/Review.lean#L237) |
| 390 | 128 | [exercise390](../../RealAnalysis/Derivatives/Review.lean#L244) |
| 391 | 128 | [exercise391](../../RealAnalysis/Derivatives/Review.lean#L245) |
