# Calculus Volume 1 · Chapter 5 · Integration

OpenStax, Calculus Volume 1, G. Strang and E. Herman. The supplied extract spans printed pages 507–622. The PDF page numbers below are one-based. SHA-256 e8b1709aebf2f79238784c040e663862c5c20267529170cca0db99cd8bc80264.

Each link points to a Lean declaration. Number coverage checks that every item has a target. The axiom audit checks the transitive dependencies of the proofs. Neither check guarantees that a target captures every part of its question.

For indefinite integrals the certificate is a derivative on the indicated domain. Adding an arbitrary constant preserves the derivative. Definite integrals use oriented intervals. Exercises 288–291 distinguish signed integrals from geometric area. For 299 the primitive oscillates at the left endpoint, so no finite additive constant can normalize it there. Exercise 304 treats both the printed factor h(x) and the chain-rule factor h′(x). Exercises 318–319 use the estimated models 2 sin(3t) + sin(2t) and 2 cos(3t) − cos(2t). The graph fitting is a visual estimate.

## Numerical and graphical supplements

- [Rectangle estimates](IntegrationEstimates.csv) include [the six curves in 28–33](IntegrationRectangles.svg), trapezoid estimates in 164–169, 50 rectangles in 288–291 and four in 443–446. The geometric area for 165 is estimated with 200,000 trapezoids.
- [Convergence and absolute errors](IntegrationAccuracy.csv) compare endpoint approximations for 46–52 and average values for 116–123.
- [Integrands and primitives](IntegrationSubstitution.svg) show the integrand in teal and the primitive with zero integration constant in red. Panel titles give the correction needed to set the primitive to zero at the left endpoint. Panel 299 omits the singular end.
- [Trigonometric models](IntegrationModels.svg) illustrate the fits used for 318 and 319.

Run `python3 integration_estimates.py` from RealAnalysis to regenerate the plots and table. The numerical comparisons are separate from the Lean proofs.

<!-- generated links -->

### Examples

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 3 | [example1](../../RealAnalysis/Integration/Sums.lean#L146) |
| 2 | 4 | [example2](../../RealAnalysis/Integration/Sums.lean#L152) |
| 3 | 5 | [example3](../../RealAnalysis/Integration/Sums.lean#L160) |
| 4 | 9 | [example4](../../RealAnalysis/Integration/Sums.lean#L203) |
| 5 | 14 | [example5](../../RealAnalysis/Integration/Sums.lean#L209) |
| 6 | 15 | [example6](../../RealAnalysis/Integration/Sums.lean#L215) |
| 7 | 24 | [example7](../../RealAnalysis/Integration/Sums.lean#L761) |
| 8 | 25 | [example8](../../RealAnalysis/Integration/Sums.lean#L772) |
| 9 | 27 | [example9](../../RealAnalysis/Integration/Sums.lean#L782) |
| 10 | 30 | [example10](../../RealAnalysis/Integration/Sums.lean#L789) |
| 11 | 32 | [example11](../../RealAnalysis/Integration/Sums.lean#L799) |
| 12 | 33 | [example12](../../RealAnalysis/Integration/Sums.lean#L811) |
| 13 | 34 | [example13](../../RealAnalysis/Integration/Sums.lean#L821) |
| 14 | 36 | [example14](../../RealAnalysis/Integration/Sums.lean#L827) |
| 15 | 44 | [example15IntegralPrimitive](../../RealAnalysis/Integration/Fundamental.lean#L202), [example15Integral](../../RealAnalysis/Integration/Fundamental.lean#L207), [example15](../../RealAnalysis/Integration/Fundamental.lean#L513) |
| 16 | 45 | [example16IntegralPrimitive](../../RealAnalysis/Integration/Fundamental.lean#L222), [example16Integral](../../RealAnalysis/Integration/Fundamental.lean#L227), [example16](../../RealAnalysis/Integration/Fundamental.lean#L523) |
| 17 | 47 | [example17](../../RealAnalysis/Integration/Fundamental.lean#L563) |
| 18 | 48 | [example18](../../RealAnalysis/Integration/Fundamental.lean#L583) |
| 19 | 48 | [example19](../../RealAnalysis/Integration/Fundamental.lean#L595) |
| 20 | 50 | [example20Primitive](../../RealAnalysis/Integration/Fundamental.lean#L242), [example20](../../RealAnalysis/Integration/Fundamental.lean#L247) |
| 21 | 51 | [example21](../../RealAnalysis/Integration/Fundamental.lean#L805) |
| 22 | 52 | [example22JamesPrimitive](../../RealAnalysis/Integration/Fundamental.lean#L252), [example22James](../../RealAnalysis/Integration/Fundamental.lean#L257), [example22](../../RealAnalysis/Integration/Fundamental.lean#L1491) |
| 23 | 60 | [example23](../../RealAnalysis/Integration/Fundamental.lean#L820) |
| 24 | 62 | [example24Primitive](../../RealAnalysis/Integration/Fundamental.lean#L282), [example24](../../RealAnalysis/Integration/Fundamental.lean#L287) |
| 25 | 63 | [example25SignedPrimitive](../../RealAnalysis/Integration/Fundamental.lean#L1057), [example25Signed](../../RealAnalysis/Integration/Fundamental.lean#L1062), [example25](../../RealAnalysis/Integration/Fundamental.lean#L1120) |
| 26 | 64 | [example26Primitive](../../RealAnalysis/Integration/Fundamental.lean#L292), [example26](../../RealAnalysis/Integration/Fundamental.lean#L297) |
| 27 | 65 | [example27](../../RealAnalysis/Integration/Fundamental.lean#L1378) |
| 28 | 67 | [example28Primitive](../../RealAnalysis/Integration/Fundamental.lean#L302), [example28](../../RealAnalysis/Integration/Fundamental.lean#L307), [example28Symmetry](../../RealAnalysis/Integration/Fundamental.lean#L1203) |
| 29 | 68 | [example29](../../RealAnalysis/Integration/Fundamental.lean#L1207) |
| 30 | 79 | [example30](../../RealAnalysis/Integration/Substitution.lean#L66) |
| 31 | 80 | [example31](../../RealAnalysis/Integration/Substitution.lean#L78) |
| 32 | 81 | [example32](../../RealAnalysis/Integration/Substitution.lean#L92) |
| 33 | 82 | [example33](../../RealAnalysis/Integration/Substitution.lean#L105) |
| 34 | 83 | [example34Primitive](../../RealAnalysis/Integration/Substitution.lean#L119), [example34](../../RealAnalysis/Integration/Substitution.lean#L343) |
| 35 | 84 | [example35Primitive](../../RealAnalysis/Integration/Substitution.lean#L131), [example35](../../RealAnalysis/Integration/Substitution.lean#L351) |
| 36 | 84 | [example36](../../RealAnalysis/Integration/Substitution.lean#L360) |
| 37 | 89 | [example37](../../RealAnalysis/Integration/Special.lean#L88) |
| 38 | 90 | [example38](../../RealAnalysis/Integration/Special.lean#L96) |
| 39 | 90 | [example39](../../RealAnalysis/Integration/Special.lean#L108) |
| 40 | 91 | [example40](../../RealAnalysis/Integration/Special.lean#L121) |
| 41 | 92 | [example41](../../RealAnalysis/Integration/Special.lean#L130) |
| 42 | 93 | [example42](../../RealAnalysis/Integration/Special.lean#L150) |
| 43 | 94 | [example43](../../RealAnalysis/Integration/Special.lean#L158) |
| 44 | 94 | [example44](../../RealAnalysis/Integration/Special.lean#L170) |
| 45 | 95 | [example45](../../RealAnalysis/Integration/Special.lean#L194) |
| 46 | 96 | [example46](../../RealAnalysis/Integration/Special.lean#L203) |
| 47 | 97 | [example47](../../RealAnalysis/Integration/Special.lean#L213) |
| 48 | 97 | [example48](../../RealAnalysis/Integration/Special.lean#L219) |
| 49 | 103 | [example49](../../RealAnalysis/Integration/Special.lean#L876) |
| 50 | 103 | [example50](../../RealAnalysis/Integration/Special.lean#L894) |
| 51 | 104 | [example51](../../RealAnalysis/Integration/Special.lean#L904) |
| 52 | 105 | [example52](../../RealAnalysis/Integration/Special.lean#L915) |
| 53 | 105 | [example53](../../RealAnalysis/Integration/Special.lean#L927) |
| 54 | 105 | [example54](../../RealAnalysis/Integration/Special.lean#L951) |

### Checkpoints

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 4 | [checkpoint1](../../RealAnalysis/Integration/Sums.lean#L149) |
| 2 | 5 | [checkpoint2](../../RealAnalysis/Integration/Sums.lean#L156) |
| 3 | 6 | [checkpoint3](../../RealAnalysis/Integration/Sums.lean#L163) |
| 4 | 10 | [checkpoint4](../../RealAnalysis/Integration/Sums.lean#L206) |
| 5 | 15 | [checkpoint5](../../RealAnalysis/Integration/Sums.lean#L212) |
| 6 | 16 | [checkpoint6](../../RealAnalysis/Integration/Sums.lean#L221) |
| 7 | 25 | [checkpoint7](../../RealAnalysis/Integration/Sums.lean#L766) |
| 8 | 26 | [checkpoint8](../../RealAnalysis/Integration/Sums.lean#L778) |
| 9 | 28 | [checkpoint9](../../RealAnalysis/Integration/Sums.lean#L786) |
| 10 | 31 | [checkpoint10](../../RealAnalysis/Integration/Sums.lean#L794) |
| 11 | 33 | [checkpoint11](../../RealAnalysis/Integration/Sums.lean#L805) |
| 12 | 33 | [checkpoint12](../../RealAnalysis/Integration/Sums.lean#L816) |
| 13 | 37 | [checkpoint13](../../RealAnalysis/Integration/Sums.lean#L834) |
| 14 | 45 | [checkpoint14IntegralPrimitive](../../RealAnalysis/Integration/Fundamental.lean#L212), [checkpoint14Integral](../../RealAnalysis/Integration/Fundamental.lean#L217), [checkpoint14](../../RealAnalysis/Integration/Fundamental.lean#L518) |
| 15 | 46 | [checkpoint15IntegralPrimitive](../../RealAnalysis/Integration/Fundamental.lean#L232), [checkpoint15Integral](../../RealAnalysis/Integration/Fundamental.lean#L237), [checkpoint15](../../RealAnalysis/Integration/Fundamental.lean#L529) |
| 16 | 48 | [checkpoint16](../../RealAnalysis/Integration/Fundamental.lean#L579) |
| 17 | 48 | [checkpoint17](../../RealAnalysis/Integration/Fundamental.lean#L589) |
| 18 | 49 | [checkpoint18](../../RealAnalysis/Integration/Fundamental.lean#L601) |
| 19 | 52 | [checkpoint19](../../RealAnalysis/Integration/Fundamental.lean#L705) |
| 20 | 53 | [checkpoint20JamesPrimitive](../../RealAnalysis/Integration/Fundamental.lean#L262), [checkpoint20James](../../RealAnalysis/Integration/Fundamental.lean#L267), [checkpoint20](../../RealAnalysis/Integration/Fundamental.lean#L1495) |
| 21 | 60 | [checkpoint21Primitive](../../RealAnalysis/Integration/Fundamental.lean#L272), [checkpoint21](../../RealAnalysis/Integration/Fundamental.lean#L277) |
| 22 | 64 | [checkpoint22SignedPrimitive](../../RealAnalysis/Integration/Fundamental.lean#L1111), [checkpoint22Signed](../../RealAnalysis/Integration/Fundamental.lean#L1116), [checkpoint22](../../RealAnalysis/Integration/Fundamental.lean#L1127), [checkpoint22Distance](../../RealAnalysis/Integration/Fundamental.lean#L1132) |
| 23 | 66 | [checkpoint23](../../RealAnalysis/Integration/Fundamental.lean#L1383) |
| 24 | 68 | [checkpoint24Primitive](../../RealAnalysis/Integration/Fundamental.lean#L312), [checkpoint24](../../RealAnalysis/Integration/Fundamental.lean#L317) |
| 25 | 80 | [checkpoint25](../../RealAnalysis/Integration/Substitution.lean#L72) |
| 26 | 81 | [checkpoint26](../../RealAnalysis/Integration/Substitution.lean#L86) |
| 27 | 82 | [checkpoint27](../../RealAnalysis/Integration/Substitution.lean#L99) |
| 28 | 82 | [checkpoint28](../../RealAnalysis/Integration/Substitution.lean#L113) |
| 29 | 84 | [checkpoint29Primitive](../../RealAnalysis/Integration/Substitution.lean#L125), [checkpoint29](../../RealAnalysis/Integration/Substitution.lean#L347) |
| 30 | 84 | [checkpoint30Primitive](../../RealAnalysis/Integration/Substitution.lean#L137), [checkpoint30](../../RealAnalysis/Integration/Substitution.lean#L356) |
| 31 | 89 | [checkpoint31](../../RealAnalysis/Integration/Special.lean#L91) |
| 32 | 90 | [checkpoint32](../../RealAnalysis/Integration/Special.lean#L103) |
| 33 | 91 | [checkpoint33](../../RealAnalysis/Integration/Special.lean#L113) |
| 34 | 93 | [checkpoint34](../../RealAnalysis/Integration/Special.lean#L135) |
| 35 | 93 | [checkpoint35](../../RealAnalysis/Integration/Special.lean#L154) |
| 36 | 94 | [checkpoint36](../../RealAnalysis/Integration/Special.lean#L164) |
| 37 | 95 | [checkpoint37](../../RealAnalysis/Integration/Special.lean#L181) |
| 38 | 96 | [checkpoint38](../../RealAnalysis/Integration/Special.lean#L199) |
| 39 | 97 | [checkpoint39](../../RealAnalysis/Integration/Special.lean#L216) |
| 40 | 103 | [checkpoint40](../../RealAnalysis/Integration/Special.lean#L889) |
| 41 | 104 | [checkpoint41](../../RealAnalysis/Integration/Special.lean#L899) |
| 42 | 105 | [checkpoint42](../../RealAnalysis/Integration/Special.lean#L921) |
| 43 | 105 | [checkpoint43](../../RealAnalysis/Integration/Special.lean#L933) |
| 44 | 106 | [checkpoint44Rate](../../RealAnalysis/Integration/Special.lean#L939), [checkpoint44](../../RealAnalysis/Integration/Special.lean#L959) |

### Laws

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 24 | [law1](../../RealAnalysis/Integration/Sums.lean#L319) |
| 2 | 34 | [law2](../../RealAnalysis/Integration/Sums.lean#L322), [law2Bounds](../../RealAnalysis/Integration/Sums.lean#L328) |
| 3 | 43 | [law3](../../RealAnalysis/Integration/Fundamental.lean#L80) |
| 4 | 46 | [law4](../../RealAnalysis/Integration/Fundamental.lean#L108) |
| 5 | 49 | [law5](../../RealAnalysis/Integration/Fundamental.lean#L113) |
| 6 | 61 | [law6](../../RealAnalysis/Integration/Fundamental.lean#L119) |
| 7 | 78 | [law7](../../RealAnalysis/Integration/Substitution.lean#L43) |
| 8 | 83 | [law8](../../RealAnalysis/Integration/Substitution.lean#L47) |

### Project steps

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 54 | [project1](../../RealAnalysis/Integration/Fundamental.lean#L1005) |
| 2 | 54 | [project2](../../RealAnalysis/Integration/Fundamental.lean#L1008) |
| 3 | 54 | [project3](../../RealAnalysis/Integration/Fundamental.lean#L1010) |
| 4 | 54 | [project4](../../RealAnalysis/Integration/Fundamental.lean#L1014) |
| 5 | 55 | [project5](../../RealAnalysis/Integration/Fundamental.lean#L1019) |
| 6 | 55 | [project6](../../RealAnalysis/Integration/Fundamental.lean#L1022) |
| 7 | 55 | [project7](../../RealAnalysis/Integration/Fundamental.lean#L1026) |

### Exercises

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 17 | [exercise1](../../RealAnalysis/Integration/Sums.lean#L227) |
| 2 | 17 | [exercise2](../../RealAnalysis/Integration/Sums.lean#L230) |
| 3 | 17 | [exercise3](../../RealAnalysis/Integration/Sums.lean#L233) |
| 4 | 17 | [exercise4](../../RealAnalysis/Integration/Sums.lean#L236) |
| 5 | 17 | [exercise5](../../RealAnalysis/Integration/Sums.lean#L239) |
| 6 | 17 | [exercise6](../../RealAnalysis/Integration/Sums.lean#L242) |
| 7 | 17 | [exercise7](../../RealAnalysis/Integration/Sums.lean#L245) |
| 8 | 17 | [exercise8](../../RealAnalysis/Integration/Sums.lean#L248) |
| 9 | 17 | [exercise9](../../RealAnalysis/Integration/Sums.lean#L252) |
| 10 | 17 | [exercise10](../../RealAnalysis/Integration/Sums.lean#L256) |
| 11 | 17 | [exercise11](../../RealAnalysis/Integration/Sums.lean#L260) |
| 12 | 17 | [exercise12](../../RealAnalysis/Integration/Sums.lean#L264) |
| 13 | 17 | [exercise13](../../RealAnalysis/Integration/Sums.lean#L629) |
| 14 | 17 | [exercise14](../../RealAnalysis/Integration/Sums.lean#L267) |
| 15 | 17 | [exercise15](../../RealAnalysis/Integration/Sums.lean#L270) |
| 16 | 17 | [exercise16](../../RealAnalysis/Integration/Sums.lean#L273) |
| 17 | 17 | [exercise17](../../RealAnalysis/Integration/Sums.lean#L276) |
| 18 | 17 | [exercise18](../../RealAnalysis/Integration/Sums.lean#L279) |
| 19 | 17 | [exercise19](../../RealAnalysis/Integration/Sums.lean#L282) |
| 20 | 17 | [exercise20](../../RealAnalysis/Integration/Sums.lean#L285) |
| 21 | 17 | [exercise21](../../RealAnalysis/Integration/Sums.lean#L288) |
| 22 | 17 | [exercise22](../../RealAnalysis/Integration/Sums.lean#L291) |
| 23 | 17 | [exercise23](../../RealAnalysis/Integration/Sums.lean#L294) |
| 24 | 18 | [exercise24](../../RealAnalysis/Integration/Sums.lean#L297) |
| 25 | 18 | [exercise25](../../RealAnalysis/Integration/Sums.lean#L300) |
| 26 | 18 | [exercise26](../../RealAnalysis/Integration/Sums.lean#L303) |
| 27 | 18 | [exercise27](../../RealAnalysis/Integration/Sums.lean#L306) |
| 28 | 18 | [exercise28](../../RealAnalysis/Integration/Sums.lean#L428) |
| 29 | 18 | [exercise29](../../RealAnalysis/Integration/Sums.lean#L434) |
| 30 | 18 | [exercise30](../../RealAnalysis/Integration/Sums.lean#L446) |
| 31 | 18 | [exercise31](../../RealAnalysis/Integration/Sums.lean#L440) |
| 32 | 18 | [exercise32](../../RealAnalysis/Integration/Sums.lean#L464) |
| 33 | 18 | [exercise33](../../RealAnalysis/Integration/Sums.lean#L467) |
| 34 | 18 | [exercise34](../../RealAnalysis/Integration/Sums.lean#L472) |
| 35 | 18 | [exercise35](../../RealAnalysis/Integration/Sums.lean#L475) |
| 36 | 18 | [exercise36](../../RealAnalysis/Integration/Sums.lean#L478) |
| 37 | 18 | [exercise37](../../RealAnalysis/Integration/Sums.lean#L482) |
| 38 | 18 | [exercise38](../../RealAnalysis/Integration/Sums.lean#L486) |
| 39 | 19 | [exercise39](../../RealAnalysis/Integration/Sums.lean#L489) |
| 40 | 19 | [exercise40](../../RealAnalysis/Integration/Sums.lean#L492) |
| 41 | 20 | [exercise41](../../RealAnalysis/Integration/Sums.lean#L495) |
| 42 | 20 | [exercise42](../../RealAnalysis/Integration/Sums.lean#L498) |
| 43 | 20 | [exercise43](../../RealAnalysis/Integration/Sums.lean#L501) |
| 44 | 20 | [exercise44](../../RealAnalysis/Integration/Sums.lean#L504) |
| 45 | 20 | [exercise45](../../RealAnalysis/Integration/Sums.lean#L507) |
| 46 | 20 | [exercise46](../../RealAnalysis/Integration/Sums.lean#L568) |
| 47 | 20 | [exercise47](../../RealAnalysis/Integration/Sums.lean#L574) |
| 48 | 21 | [exercise48](../../RealAnalysis/Integration/Sums.lean#L580) |
| 49 | 21 | [exercise49](../../RealAnalysis/Integration/Sums.lean#L609) |
| 50 | 21 | [exercise50](../../RealAnalysis/Integration/Sums.lean#L632) |
| 51 | 21 | [exercise51](../../RealAnalysis/Integration/Sums.lean#L642) |
| 52 | 21 | [exercise52](../../RealAnalysis/Integration/Sums.lean#L664) |
| 53 | 21 | [exercise53](../../RealAnalysis/Integration/Sums.lean#L669) |
| 54 | 21 | [exercise54](../../RealAnalysis/Integration/Sums.lean#L673) |
| 55 | 21 | [exercise55](../../RealAnalysis/Integration/Sums.lean#L677) |
| 56 | 21 | [exercise56](../../RealAnalysis/Integration/Sums.lean#L680) |
| 57 | 21 | [exercise57](../../RealAnalysis/Integration/Sums.lean#L689) |
| 58 | 21 | [exercise58](../../RealAnalysis/Integration/Sums.lean#L693) |
| 59 | 22 | [exercise59](../../RealAnalysis/Integration/Sums.lean#L699) |
| 60 | 38 | [exercise60](../../RealAnalysis/Integration/Sums.lean#L839) |
| 61 | 38 | [exercise61](../../RealAnalysis/Integration/Sums.lean#L842) |
| 62 | 38 | [exercise62](../../RealAnalysis/Integration/Sums.lean#L845) |
| 63 | 38 | [exercise63](../../RealAnalysis/Integration/Sums.lean#L848) |
| 64 | 38 | [exercise64](../../RealAnalysis/Integration/Sums.lean#L851) |
| 65 | 38 | [exercise65](../../RealAnalysis/Integration/Sums.lean#L855) |
| 66 | 38 | [exercise66](../../RealAnalysis/Integration/Sums.lean#L859) |
| 67 | 38 | [exercise67](../../RealAnalysis/Integration/Sums.lean#L863) |
| 68 | 38 | [exercise68](../../RealAnalysis/Integration/Sums.lean#L867) |
| 69 | 38 | [exercise69](../../RealAnalysis/Integration/Sums.lean#L871) |
| 70 | 38 | [exercise70](../../RealAnalysis/Integration/Sums.lean#L879) |
| 71 | 38 | [exercise71](../../RealAnalysis/Integration/Sums.lean#L882) |
| 72 | 38 | [exercise72](../../RealAnalysis/Integration/Sums.lean#L885) |
| 73 | 38 | [exercise73](../../RealAnalysis/Integration/Sums.lean#L888) |
| 74 | 39 | [exercise74](../../RealAnalysis/Integration/Sums.lean#L891) |
| 75 | 39 | [exercise75](../../RealAnalysis/Integration/Sums.lean#L894) |
| 76 | 39 | [exercise76](../../RealAnalysis/Integration/Sums.lean#L907) |
| 77 | 39 | [exercise77](../../RealAnalysis/Integration/Sums.lean#L910) |
| 78 | 39 | [exercise78](../../RealAnalysis/Integration/Sums.lean#L913) |
| 79 | 39 | [exercise79](../../RealAnalysis/Integration/Sums.lean#L916) |
| 80 | 39 | [exercise80](../../RealAnalysis/Integration/Sums.lean#L920) |
| 81 | 39 | [exercise81](../../RealAnalysis/Integration/Sums.lean#L925) |
| 82 | 39 | [exercise82](../../RealAnalysis/Integration/Sums.lean#L929) |
| 83 | 39 | [exercise83](../../RealAnalysis/Integration/Sums.lean#L935) |
| 84 | 39 | [exercise84](../../RealAnalysis/Integration/Sums.lean#L945) |
| 85 | 39 | [exercise85](../../RealAnalysis/Integration/Sums.lean#L948) |
| 86 | 39 | [exercise86](../../RealAnalysis/Integration/Sums.lean#L951) |
| 87 | 39 | [exercise87](../../RealAnalysis/Integration/Sums.lean#L954) |
| 88 | 39 | [exercise88](../../RealAnalysis/Integration/Sums.lean#L972) |
| 89 | 39 | [exercise89](../../RealAnalysis/Integration/Sums.lean#L976) |
| 90 | 39 | [exercise90](../../RealAnalysis/Integration/Sums.lean#L980) |
| 91 | 39 | [exercise91](../../RealAnalysis/Integration/Sums.lean#L984) |
| 92 | 39 | [exercise92](../../RealAnalysis/Integration/Sums.lean#L988) |
| 93 | 39 | [exercise93](../../RealAnalysis/Integration/Sums.lean#L992) |
| 94 | 39 | [exercise94](../../RealAnalysis/Integration/Sums.lean#L1002) |
| 95 | 40 | [exercise95](../../RealAnalysis/Integration/Sums.lean#L1008), [exercise95Domain](../../RealAnalysis/Integration/Sums.lean#L1013) |
| 96 | 40 | [exercise96](../../RealAnalysis/Integration/Sums.lean#L1039) |
| 97 | 40 | [exercise97](../../RealAnalysis/Integration/Sums.lean#L1043) |
| 98 | 40 | [exercise98](../../RealAnalysis/Integration/Sums.lean#L1047) |
| 99 | 40 | [exercise99](../../RealAnalysis/Integration/Sums.lean#L1051) |
| 100 | 40 | [exercise100](../../RealAnalysis/Integration/Sums.lean#L1055) |
| 101 | 40 | [exercise101](../../RealAnalysis/Integration/Sums.lean#L1059) |
| 102 | 40 | [exercise102](../../RealAnalysis/Integration/Sums.lean#L1063) |
| 103 | 40 | [exercise103](../../RealAnalysis/Integration/Sums.lean#L1067) |
| 104 | 40 | [exercise104](../../RealAnalysis/Integration/Sums.lean#L1071) |
| 105 | 40 | [exercise105](../../RealAnalysis/Integration/Sums.lean#L1075) |
| 106 | 40 | [exercise106](../../RealAnalysis/Integration/Sums.lean#L1079) |
| 107 | 40 | [exercise107](../../RealAnalysis/Integration/Sums.lean#L1085) |
| 108 | 40 | [exercise108](../../RealAnalysis/Integration/Sums.lean#L1091) |
| 109 | 40 | [exercise109](../../RealAnalysis/Integration/Sums.lean#L1095) |
| 110 | 40 | [exercise110](../../RealAnalysis/Integration/Sums.lean#L1099) |
| 111 | 40 | [exercise111](../../RealAnalysis/Integration/Sums.lean#L1103) |
| 112 | 40 | [exercise112](../../RealAnalysis/Integration/Sums.lean#L1106) |
| 113 | 40 | [exercise113](../../RealAnalysis/Integration/Sums.lean#L1112) |
| 114 | 40 | [exercise114](../../RealAnalysis/Integration/Sums.lean#L1115) |
| 115 | 40 | [exercise115](../../RealAnalysis/Integration/Sums.lean#L1118) |
| 116 | 40 | [exercise116](../../RealAnalysis/Integration/Sums.lean#L1127) |
| 117 | 40 | [exercise117](../../RealAnalysis/Integration/Sums.lean#L1131) |
| 118 | 40 | [exercise118](../../RealAnalysis/Integration/Sums.lean#L1137) |
| 119 | 40 | [exercise119](../../RealAnalysis/Integration/Sums.lean#L1141) |
| 120 | 40 | [exercise120](../../RealAnalysis/Integration/Sums.lean#L1156) |
| 121 | 40 | [exercise121](../../RealAnalysis/Integration/Sums.lean#L1164) |
| 122 | 41 | [exercise122](../../RealAnalysis/Integration/Sums.lean#L1172) |
| 123 | 41 | [exercise123](../../RealAnalysis/Integration/Sums.lean#L1180) |
| 124 | 41 | [exercise124](../../RealAnalysis/Integration/Sums.lean#L1190) |
| 125 | 41 | [exercise125](../../RealAnalysis/Integration/Sums.lean#L1194) |
| 126 | 41 | [exercise126](../../RealAnalysis/Integration/Sums.lean#L1216) |
| 127 | 41 | [exercise127](../../RealAnalysis/Integration/Sums.lean#L1221) |
| 128 | 41 | [exercise128](../../RealAnalysis/Integration/Sums.lean#L1227) |
| 129 | 41 | [exercise129](../../RealAnalysis/Integration/Sums.lean#L1242), [exercise129Optimal](../../RealAnalysis/Integration/Sums.lean#L1353), [exercise129Vertex](../../RealAnalysis/Integration/Sums.lean#L1366) |
| 130 | 41 | [exercise130](../../RealAnalysis/Integration/Sums.lean#L1257) |
| 131 | 41 | [exercise131](../../RealAnalysis/Integration/Sums.lean#L1263) |
| 132 | 41 | [exercise132](../../RealAnalysis/Integration/Sums.lean#L1282) |
| 133 | 41 | [exercise133](../../RealAnalysis/Integration/Sums.lean#L1291) |
| 134 | 41 | [exercise134](../../RealAnalysis/Integration/Sums.lean#L1303) |
| 135 | 41 | [exercise135](../../RealAnalysis/Integration/Sums.lean#L1312) |
| 136 | 41 | [exercise136](../../RealAnalysis/Integration/Sums.lean#L1321) |
| 137 | 42 | [exercise137](../../RealAnalysis/Integration/Sums.lean#L1324) |
| 138 | 42 | [exercise138](../../RealAnalysis/Integration/Sums.lean#L1327) |
| 139 | 42 | [exercise139](../../RealAnalysis/Integration/Sums.lean#L1330) |
| 140 | 42 | [exercise140](../../RealAnalysis/Integration/Sums.lean#L1333) |
| 141 | 42 | [exercise141](../../RealAnalysis/Integration/Sums.lean#L1336) |
| 142 | 42 | [exercise142](../../RealAnalysis/Integration/Sums.lean#L1340) |
| 143 | 42 | [exercise143](../../RealAnalysis/Integration/Sums.lean#L1347) |
| 144 | 56 | [exercise144](../../RealAnalysis/Integration/Fundamental.lean#L1031) |
| 145 | 56 | [exercise145](../../RealAnalysis/Integration/Fundamental.lean#L1041) |
| 146 | 56 | [exercise146](../../RealAnalysis/Integration/Fundamental.lean#L1046) |
| 147 | 56 | [exercise147IntegralPrimitive](../../RealAnalysis/Integration/Fundamental.lean#L322), [exercise147Integral](../../RealAnalysis/Integration/Fundamental.lean#L327), [exercise147](../../RealAnalysis/Integration/Fundamental.lean#L533) |
| 148 | 56 | [exercise148](../../RealAnalysis/Integration/Fundamental.lean#L607) |
| 149 | 56 | [exercise149](../../RealAnalysis/Integration/Fundamental.lean#L611) |
| 150 | 56 | [exercise150](../../RealAnalysis/Integration/Fundamental.lean#L616) |
| 151 | 56 | [exercise151](../../RealAnalysis/Integration/Fundamental.lean#L622) |
| 152 | 56 | [exercise152](../../RealAnalysis/Integration/Fundamental.lean#L633) |
| 153 | 56 | [exercise153](../../RealAnalysis/Integration/Fundamental.lean#L639) |
| 154 | 56 | [exercise154](../../RealAnalysis/Integration/Fundamental.lean#L645) |
| 155 | 56 | [exercise155](../../RealAnalysis/Integration/Fundamental.lean#L650) |
| 156 | 56 | [exercise156](../../RealAnalysis/Integration/Fundamental.lean#L656) |
| 157 | 56 | [exercise157](../../RealAnalysis/Integration/Fundamental.lean#L663) |
| 158 | 56 | [exercise158](../../RealAnalysis/Integration/Fundamental.lean#L680) |
| 159 | 56 | [exercise159](../../RealAnalysis/Integration/Fundamental.lean#L686) |
| 160 | 56 | [exercise160](../../RealAnalysis/Integration/Fundamental.lean#L1768) |
| 161 | 56 | [exercise161](../../RealAnalysis/Integration/Fundamental.lean#L1780) |
| 162 | 57 | [exercise162](../../RealAnalysis/Integration/Fundamental.lean#L1798), [exercise162Changes](../../RealAnalysis/Integration/Fundamental.lean#L1810) |
| 163 | 57 | [exercise163](../../RealAnalysis/Integration/Fundamental.lean#L1821) |
| 164 | 57 | [exercise164Primitive](../../RealAnalysis/Integration/Fundamental.lean#L332), [exercise164](../../RealAnalysis/Integration/Fundamental.lean#L337), [exercise164Estimate](../../RealAnalysis/Integration/Fundamental.lean#L1849) |
| 165 | 57 | [exercise165Primitive](../../RealAnalysis/Integration/Fundamental.lean#L342), [exercise165](../../RealAnalysis/Integration/Fundamental.lean#L347), [exercise165Estimate](../../RealAnalysis/Integration/Fundamental.lean#L1852) |
| 166 | 57 | [exercise166](../../RealAnalysis/Integration/Fundamental.lean#L851), [exercise166Estimate](../../RealAnalysis/Integration/Fundamental.lean#L1865) |
| 167 | 57 | [exercise167](../../RealAnalysis/Integration/Fundamental.lean#L791), [exercise167Estimate](../../RealAnalysis/Integration/Fundamental.lean#L1881) |
| 168 | 57 | [exercise168](../../RealAnalysis/Integration/Fundamental.lean#L1210), [exercise168Estimate](../../RealAnalysis/Integration/Fundamental.lean#L1896) |
| 169 | 57 | [exercise169](../../RealAnalysis/Integration/Fundamental.lean#L717), [exercise169Estimate](../../RealAnalysis/Integration/Fundamental.lean#L1855) |
| 170 | 57 | [exercise170Primitive](../../RealAnalysis/Integration/Fundamental.lean#L352), [exercise170](../../RealAnalysis/Integration/Fundamental.lean#L357) |
| 171 | 57 | [exercise171Primitive](../../RealAnalysis/Integration/Fundamental.lean#L362), [exercise171](../../RealAnalysis/Integration/Fundamental.lean#L367) |
| 172 | 57 | [exercise172Primitive](../../RealAnalysis/Integration/Fundamental.lean#L372), [exercise172](../../RealAnalysis/Integration/Fundamental.lean#L377) |
| 173 | 57 | [exercise173Primitive](../../RealAnalysis/Integration/Fundamental.lean#L382), [exercise173](../../RealAnalysis/Integration/Fundamental.lean#L387) |
| 174 | 57 | [exercise174Primitive](../../RealAnalysis/Integration/Fundamental.lean#L392), [exercise174](../../RealAnalysis/Integration/Fundamental.lean#L397) |
| 175 | 57 | [exercise175Primitive](../../RealAnalysis/Integration/Fundamental.lean#L402), [exercise175](../../RealAnalysis/Integration/Fundamental.lean#L407) |
| 176 | 57 | [exercise176](../../RealAnalysis/Integration/Fundamental.lean#L868) |
| 177 | 57 | [exercise177](../../RealAnalysis/Integration/Fundamental.lean#L729) |
| 178 | 57 | [exercise178](../../RealAnalysis/Integration/Fundamental.lean#L741) |
| 179 | 57 | [exercise179](../../RealAnalysis/Integration/Fundamental.lean#L753) |
| 180 | 57 | [exercise180](../../RealAnalysis/Integration/Fundamental.lean#L835) |
| 181 | 57 | [exercise181](../../RealAnalysis/Integration/Fundamental.lean#L890) |
| 182 | 57 | [exercise182](../../RealAnalysis/Integration/Fundamental.lean#L907) |
| 183 | 57 | [exercise183](../../RealAnalysis/Integration/Fundamental.lean#L911) |
| 184 | 58 | [exercise184](../../RealAnalysis/Integration/Fundamental.lean#L915) |
| 185 | 58 | [exercise185](../../RealAnalysis/Integration/Fundamental.lean#L926) |
| 186 | 58 | [exercise186Reversed](../../RealAnalysis/Integration/Fundamental.lean#L944), [exercise186](../../RealAnalysis/Integration/Fundamental.lean#L976) |
| 187 | 58 | [exercise187](../../RealAnalysis/Integration/Fundamental.lean#L958) |
| 188 | 58 | [exercise188](../../RealAnalysis/Integration/Fundamental.lean#L767) |
| 189 | 58 | [exercise189](../../RealAnalysis/Integration/Fundamental.lean#L779) |
| 190 | 58 | [exercise190](../../RealAnalysis/Integration/Fundamental.lean#L981) |
| 191 | 58 | [exercise191](../../RealAnalysis/Integration/Fundamental.lean#L985) |
| 192 | 58 | [exercise192](../../RealAnalysis/Integration/Fundamental.lean#L987) |
| 193 | 58 | [exercise193](../../RealAnalysis/Integration/Fundamental.lean#L990) |
| 194 | 58 | [exercise194](../../RealAnalysis/Integration/Fundamental.lean#L1148) |
| 195 | 58 | [exercise195SignedPrimitive](../../RealAnalysis/Integration/Fundamental.lean#L1066), [exercise195Signed](../../RealAnalysis/Integration/Fundamental.lean#L1071), [exercise195](../../RealAnalysis/Integration/Fundamental.lean#L1155) |
| 196 | 58 | [exercise196](../../RealAnalysis/Integration/Fundamental.lean#L1167) |
| 197 | 58 | [exercise197](../../RealAnalysis/Integration/Fundamental.lean#L1176) |
| 198 | 58 | [exercise198](../../RealAnalysis/Integration/Fundamental.lean#L1524), [exercise198Complement](../../RealAnalysis/Integration/Fundamental.lean#L1537) |
| 199 | 58 | [exercise199](../../RealAnalysis/Integration/Fundamental.lean#L1549) |
| 200 | 58 | [exercise200](../../RealAnalysis/Integration/Fundamental.lean#L176) |
| 201 | 58 | [exercise201](../../RealAnalysis/Integration/Fundamental.lean#L179) |
| 202 | 59 | [exercise202](../../RealAnalysis/Integration/Fundamental.lean#L1564) |
| 203 | 59 | [exercise203](../../RealAnalysis/Integration/Fundamental.lean#L1570), [exercise203Average](../../RealAnalysis/Integration/Fundamental.lean#L1578) |
| 204 | 59 | [exercise204](../../RealAnalysis/Integration/Fundamental.lean#L1585) |
| 205 | 59 | [exercise205](../../RealAnalysis/Integration/Fundamental.lean#L1591) |
| 206 | 59 | [exercise206](../../RealAnalysis/Integration/Fundamental.lean#L1601), [exercise206Magnitudes](../../RealAnalysis/Integration/Fundamental.lean#L1942) |
| 207 | 69 | [exercise207](../../RealAnalysis/Integration/Fundamental.lean#L1226) |
| 208 | 69 | [exercise208](../../RealAnalysis/Integration/Fundamental.lean#L1235) |
| 209 | 69 | [exercise209](../../RealAnalysis/Integration/Fundamental.lean#L1244) |
| 210 | 69 | [exercise210](../../RealAnalysis/Integration/Fundamental.lean#L1249) |
| 211 | 69 | [exercise211](../../RealAnalysis/Integration/Fundamental.lean#L1215) |
| 212 | 69 | [exercise212](../../RealAnalysis/Integration/Fundamental.lean#L1220) |
| 213 | 69 | [exercise213Primitive](../../RealAnalysis/Integration/Fundamental.lean#L412), [exercise213](../../RealAnalysis/Integration/Fundamental.lean#L417) |
| 214 | 69 | [exercise214Primitive](../../RealAnalysis/Integration/Fundamental.lean#L1309), [exercise214](../../RealAnalysis/Integration/Fundamental.lean#L1314) |
| 215 | 69 | [exercise215](../../RealAnalysis/Integration/Fundamental.lean#L1388) |
| 216 | 69 | [exercise216](../../RealAnalysis/Integration/Fundamental.lean#L1395) |
| 217 | 69 | [exercise217](../../RealAnalysis/Integration/Fundamental.lean#L1400) |
| 218 | 69 | [exercise218](../../RealAnalysis/Integration/Fundamental.lean#L1404) |
| 219 | 69 | [exercise219Primitive](../../RealAnalysis/Integration/Fundamental.lean#L1328), [exercise219](../../RealAnalysis/Integration/Fundamental.lean#L1333) |
| 220 | 69 | [exercise220Primitive](../../RealAnalysis/Integration/Fundamental.lean#L1338), [exercise220](../../RealAnalysis/Integration/Fundamental.lean#L1343) |
| 221 | 69 | [exercise221Primitive](../../RealAnalysis/Integration/Fundamental.lean#L1348), [exercise221](../../RealAnalysis/Integration/Fundamental.lean#L1353) |
| 222 | 69 | [exercise222Primitive](../../RealAnalysis/Integration/Fundamental.lean#L1358), [exercise222](../../RealAnalysis/Integration/Fundamental.lean#L1363) |
| 223 | 69 | [exercise223SignedPrimitive](../../RealAnalysis/Integration/Fundamental.lean#L1075), [exercise223Signed](../../RealAnalysis/Integration/Fundamental.lean#L1080), [exercise223](../../RealAnalysis/Integration/Fundamental.lean#L1408) |
| 224 | 69 | [exercise224SignedPrimitive](../../RealAnalysis/Integration/Fundamental.lean#L1084), [exercise224Signed](../../RealAnalysis/Integration/Fundamental.lean#L1089), [exercise224](../../RealAnalysis/Integration/Fundamental.lean#L1415) |
| 225 | 69 | [exercise225SignedPrimitive](../../RealAnalysis/Integration/Fundamental.lean#L1093), [exercise225Signed](../../RealAnalysis/Integration/Fundamental.lean#L1098), [exercise225](../../RealAnalysis/Integration/Fundamental.lean#L1423), [exercise225Distance](../../RealAnalysis/Integration/Fundamental.lean#L1435) |
| 226 | 69 | [exercise226SignedPrimitive](../../RealAnalysis/Integration/Fundamental.lean#L1102), [exercise226Signed](../../RealAnalysis/Integration/Fundamental.lean#L1107), [exercise226Velocity](../../RealAnalysis/Integration/Fundamental.lean#L1254), [exercise226](../../RealAnalysis/Integration/Fundamental.lean#L1439) |
| 227 | 69 | [exercise227](../../RealAnalysis/Integration/Fundamental.lean#L1259), [exercise227Acceleration](../../RealAnalysis/Integration/Fundamental.lean#L1264), [exercise227Initial](../../RealAnalysis/Integration/Fundamental.lean#L1618) |
| 228 | 69 | [exercise228](../../RealAnalysis/Integration/Fundamental.lean#L1269), [exercise228Acceleration](../../RealAnalysis/Integration/Fundamental.lean#L1274), [exercise228Initial](../../RealAnalysis/Integration/Fundamental.lean#L1621) |
| 229 | 69 | [exercise229](../../RealAnalysis/Integration/Fundamental.lean#L1624) |
| 230 | 70 | [exercise230](../../RealAnalysis/Integration/Fundamental.lean#L1639) |
| 231 | 70 | [exercise231](../../RealAnalysis/Integration/Fundamental.lean#L1646) |
| 232 | 70 | [exercise232Primitive](../../RealAnalysis/Integration/Fundamental.lean#L422), [exercise232](../../RealAnalysis/Integration/Fundamental.lean#L427), [exercise232Rate](../../RealAnalysis/Integration/Fundamental.lean#L1653), [exercise232Minutes](../../RealAnalysis/Integration/Fundamental.lean#L1660) |
| 233 | 70 | [exercise233](../../RealAnalysis/Integration/Fundamental.lean#L1666) |
| 234 | 71 | [exercise234](../../RealAnalysis/Integration/Fundamental.lean#L1669) |
| 235 | 71 | [exercise235](../../RealAnalysis/Integration/Fundamental.lean#L1674) |
| 236 | 72 | [exercise236](../../RealAnalysis/Integration/Fundamental.lean#L1679) |
| 237 | 72 | [exercise237](../../RealAnalysis/Integration/Fundamental.lean#L1682), [exercise237Shape](../../RealAnalysis/Integration/Fundamental.lean#L1686) |
| 238 | 73 | [exercise238](../../RealAnalysis/Integration/Fundamental.lean#L1696), [exercise238Joules](../../RealAnalysis/Integration/Fundamental.lean#L1710) |
| 239 | 73 | [exercise239](../../RealAnalysis/Integration/Fundamental.lean#L1725) |
| 240 | 73 | [exercise240Primitive](../../RealAnalysis/Integration/Fundamental.lean#L432), [exercise240](../../RealAnalysis/Integration/Fundamental.lean#L437) |
| 241 | 73 | [exercise241Primitive](../../RealAnalysis/Integration/Fundamental.lean#L442), [exercise241](../../RealAnalysis/Integration/Fundamental.lean#L447) |
| 242 | 74 | [exercise242](../../RealAnalysis/Integration/Fundamental.lean#L1734) |
| 243 | 74 | [exercise243](../../RealAnalysis/Integration/Fundamental.lean#L1740) |
| 244 | 74 | [exercise244](../../RealAnalysis/Integration/Fundamental.lean#L1745) |
| 245 | 74 | [exercise245](../../RealAnalysis/Integration/Fundamental.lean#L1751) |
| 246 | 75 | [exercise246IntegralPrimitive](../../RealAnalysis/Integration/Fundamental.lean#L452), [exercise246Integral](../../RealAnalysis/Integration/Fundamental.lean#L457), [exercise246](../../RealAnalysis/Integration/Fundamental.lean#L541) |
| 247 | 75 | [exercise247IntegralPrimitive](../../RealAnalysis/Integration/Fundamental.lean#L462), [exercise247Integral](../../RealAnalysis/Integration/Fundamental.lean#L467), [exercise247](../../RealAnalysis/Integration/Fundamental.lean#L545) |
| 248 | 75 | [exercise248Primitive](../../RealAnalysis/Integration/Fundamental.lean#L472), [exercise248](../../RealAnalysis/Integration/Fundamental.lean#L477) |
| 249 | 76 | [exercise249IntegralPrimitive](../../RealAnalysis/Integration/Fundamental.lean#L482), [exercise249Integral](../../RealAnalysis/Integration/Fundamental.lean#L487), [exercise249](../../RealAnalysis/Integration/Fundamental.lean#L549) |
| 250 | 76 | [exercise250](../../RealAnalysis/Integration/Fundamental.lean#L1279) |
| 251 | 76 | [exercise251Velocity](../../RealAnalysis/Integration/Fundamental.lean#L1284), [exercise251Primitive](../../RealAnalysis/Integration/Fundamental.lean#L1368), [exercise251](../../RealAnalysis/Integration/Fundamental.lean#L1373) |
| 252 | 76 | [exercise252IntegralPrimitive](../../RealAnalysis/Integration/Fundamental.lean#L492), [exercise252Integral](../../RealAnalysis/Integration/Fundamental.lean#L497), [exercise252](../../RealAnalysis/Integration/Fundamental.lean#L553) |
| 253 | 77 | [exercise253IntegralPrimitive](../../RealAnalysis/Integration/Fundamental.lean#L502), [exercise253Integral](../../RealAnalysis/Integration/Fundamental.lean#L507), [exercise253](../../RealAnalysis/Integration/Fundamental.lean#L557) |
| 254 | 86 | [exercise254](../../RealAnalysis/Integration/Substitution.lean#L57) |
| 255 | 86 | [exercise255](../../RealAnalysis/Integration/Substitution.lean#L61) |
| 256 | 86 | [exercise256](../../RealAnalysis/Integration/Substitution.lean#L143), [exercise256Substitution](../../RealAnalysis/Integration/Substitution.lean#L889) |
| 257 | 86 | [exercise257](../../RealAnalysis/Integration/Substitution.lean#L151), [exercise257Substitution](../../RealAnalysis/Integration/Substitution.lean#L892) |
| 258 | 86 | [exercise258](../../RealAnalysis/Integration/Substitution.lean#L159), [exercise258Substitution](../../RealAnalysis/Integration/Substitution.lean#L895) |
| 259 | 86 | [exercise259](../../RealAnalysis/Integration/Substitution.lean#L167), [exercise259Substitution](../../RealAnalysis/Integration/Substitution.lean#L898) |
| 260 | 86 | [exercise260](../../RealAnalysis/Integration/Substitution.lean#L175), [exercise260Substitution](../../RealAnalysis/Integration/Substitution.lean#L901) |
| 261 | 86 | [exercise261](../../RealAnalysis/Integration/Substitution.lean#L181) |
| 262 | 86 | [exercise262](../../RealAnalysis/Integration/Substitution.lean#L187) |
| 263 | 86 | [exercise263](../../RealAnalysis/Integration/Substitution.lean#L193) |
| 264 | 86 | [exercise264](../../RealAnalysis/Integration/Substitution.lean#L200) |
| 265 | 86 | [exercise265](../../RealAnalysis/Integration/Substitution.lean#L207) |
| 266 | 86 | [exercise266](../../RealAnalysis/Integration/Substitution.lean#L215) |
| 267 | 86 | [exercise267](../../RealAnalysis/Integration/Substitution.lean#L223) |
| 268 | 86 | [exercise268](../../RealAnalysis/Integration/Substitution.lean#L229) |
| 269 | 86 | [exercise269](../../RealAnalysis/Integration/Substitution.lean#L235) |
| 270 | 86 | [exercise270](../../RealAnalysis/Integration/Substitution.lean#L241) |
| 271 | 86 | [exercise271](../../RealAnalysis/Integration/Substitution.lean#L372) |
| 272 | 86 | [exercise272](../../RealAnalysis/Integration/Substitution.lean#L247) |
| 273 | 86 | [exercise273](../../RealAnalysis/Integration/Substitution.lean#L253) |
| 274 | 86 | [exercise274](../../RealAnalysis/Integration/Substitution.lean#L260) |
| 275 | 86 | [exercise275](../../RealAnalysis/Integration/Substitution.lean#L266) |
| 276 | 86 | [exercise276](../../RealAnalysis/Integration/Substitution.lean#L272) |
| 277 | 86 | [exercise277](../../RealAnalysis/Integration/Substitution.lean#L278) |
| 278 | 86 | [exercise278](../../RealAnalysis/Integration/Substitution.lean#L284) |
| 279 | 86 | [exercise279](../../RealAnalysis/Integration/Substitution.lean#L290) |
| 280 | 86 | [exercise280](../../RealAnalysis/Integration/Substitution.lean#L296) |
| 281 | 86 | [exercise281](../../RealAnalysis/Integration/Substitution.lean#L302) |
| 282 | 86 | [exercise282](../../RealAnalysis/Integration/Substitution.lean#L309) |
| 283 | 87 | [exercise283](../../RealAnalysis/Integration/Substitution.lean#L317) |
| 284 | 87 | [exercise284](../../RealAnalysis/Integration/Substitution.lean#L379) |
| 285 | 87 | [exercise285](../../RealAnalysis/Integration/Substitution.lean#L325) |
| 286 | 87 | [exercise286](../../RealAnalysis/Integration/Substitution.lean#L331) |
| 287 | 87 | [exercise287](../../RealAnalysis/Integration/Substitution.lean#L337) |
| 288 | 87 | [exercise288Primitive](../../RealAnalysis/Integration/Substitution.lean#L385), [exercise288](../../RealAnalysis/Integration/Substitution.lean#L391) |
| 289 | 87 | [exercise289Primitive](../../RealAnalysis/Integration/Substitution.lean#L396), [exercise289](../../RealAnalysis/Integration/Substitution.lean#L402), [exercise289Area](../../RealAnalysis/Integration/Substitution.lean#L811), [exercise289Signs](../../RealAnalysis/Integration/Substitution.lean#L818) |
| 290 | 87 | [exercise290Primitive](../../RealAnalysis/Integration/Substitution.lean#L407), [exercise290](../../RealAnalysis/Integration/Substitution.lean#L413) |
| 291 | 87 | [exercise291Primitive](../../RealAnalysis/Integration/Substitution.lean#L418), [exercise291](../../RealAnalysis/Integration/Substitution.lean#L424), [exercise291Area](../../RealAnalysis/Integration/Substitution.lean#L831), [exercise291Signs](../../RealAnalysis/Integration/Substitution.lean#L837) |
| 292 | 87 | [exercise292Primitive](../../RealAnalysis/Integration/Substitution.lean#L429), [exercise292](../../RealAnalysis/Integration/Substitution.lean#L583) |
| 293 | 87 | [exercise293Primitive](../../RealAnalysis/Integration/Substitution.lean#L437), [exercise293](../../RealAnalysis/Integration/Substitution.lean#L445) |
| 294 | 87 | [exercise294Primitive](../../RealAnalysis/Integration/Substitution.lean#L450), [exercise294](../../RealAnalysis/Integration/Substitution.lean#L458) |
| 295 | 87 | [exercise295Primitive](../../RealAnalysis/Integration/Substitution.lean#L464), [exercise295](../../RealAnalysis/Integration/Substitution.lean#L600) |
| 296 | 87 | [exercise296Primitive](../../RealAnalysis/Integration/Substitution.lean#L472), [exercise296](../../RealAnalysis/Integration/Substitution.lean#L613) |
| 297 | 87 | [exercise297Primitive](../../RealAnalysis/Integration/Substitution.lean#L478), [exercise297](../../RealAnalysis/Integration/Substitution.lean#L622) |
| 298 | 87 | [exercise298](../../RealAnalysis/Integration/Substitution.lean#L485), [exercise298Constant](../../RealAnalysis/Integration/Substitution.lean#L633) |
| 299 | 87 | [exercise299](../../RealAnalysis/Integration/Substitution.lean#L491), [exercise299Oscillation](../../RealAnalysis/Integration/Substitution.lean#L635), [exercise299NoLimit](../../RealAnalysis/Integration/Substitution.lean#L917) |
| 300 | 87 | [exercise300](../../RealAnalysis/Integration/Substitution.lean#L498), [exercise300Constant](../../RealAnalysis/Integration/Substitution.lean#L643) |
| 301 | 87 | [exercise301](../../RealAnalysis/Integration/Substitution.lean#L504), [exercise301Constant](../../RealAnalysis/Integration/Substitution.lean#L644) |
| 302 | 87 | [exercise302](../../RealAnalysis/Integration/Substitution.lean#L511), [exercise302Constant](../../RealAnalysis/Integration/Substitution.lean#L647) |
| 303 | 87 | [exercise303](../../RealAnalysis/Integration/Substitution.lean#L517), [exercise303Constant](../../RealAnalysis/Integration/Substitution.lean#L650) |
| 304 | 87 | [exercise304](../../RealAnalysis/Integration/Substitution.lean#L653), [exercise304Chain](../../RealAnalysis/Integration/Substitution.lean#L659) |
| 305 | 87 | [exercise305](../../RealAnalysis/Integration/Substitution.lean#L665), [exercise305Divergence](../../RealAnalysis/Integration/Substitution.lean#L926) |
| 306 | 87 | [exercise306Primitive](../../RealAnalysis/Integration/Substitution.lean#L525), [exercise306](../../RealAnalysis/Integration/Substitution.lean#L531) |
| 307 | 87 | [exercise307Primitive](../../RealAnalysis/Integration/Substitution.lean#L537), [exercise307](../../RealAnalysis/Integration/Substitution.lean#L543) |
| 308 | 87 | [exercise308Primitive](../../RealAnalysis/Integration/Substitution.lean#L549), [exercise308](../../RealAnalysis/Integration/Substitution.lean#L555) |
| 309 | 88 | [exercise309Primitive](../../RealAnalysis/Integration/Substitution.lean#L560), [exercise309](../../RealAnalysis/Integration/Substitution.lean#L566) |
| 310 | 88 | [exercise310](../../RealAnalysis/Integration/Substitution.lean#L674) |
| 311 | 88 | [exercise311](../../RealAnalysis/Integration/Substitution.lean#L681) |
| 312 | 88 | [exercise312Primitive](../../RealAnalysis/Integration/Substitution.lean#L571), [exercise312](../../RealAnalysis/Integration/Substitution.lean#L577) |
| 313 | 88 | [exercise313](../../RealAnalysis/Integration/Substitution.lean#L687) |
| 314 | 88 | [exercise314](../../RealAnalysis/Integration/Substitution.lean#L718), [exercise314Converges](../../RealAnalysis/Integration/Substitution.lean#L744), [exercise314Diverges](../../RealAnalysis/Integration/Substitution.lean#L840) |
| 315 | 88 | [exercise315](../../RealAnalysis/Integration/Substitution.lean#L722), [exercise315Log](../../RealAnalysis/Integration/Substitution.lean#L730), [exercise315Converges](../../RealAnalysis/Integration/Substitution.lean#L759), [exercise315Diverges](../../RealAnalysis/Integration/Substitution.lean#L865), [exercise315LogDiverges](../../RealAnalysis/Integration/Substitution.lean#L877) |
| 316 | 88 | [exercise316](../../RealAnalysis/Integration/Substitution.lean#L788) |
| 317 | 88 | [exercise317](../../RealAnalysis/Integration/Substitution.lean#L771) |
| 318 | 88 | [exercise318Primitive](../../RealAnalysis/Integration/Substitution.lean#L791), [exercise318](../../RealAnalysis/Integration/Substitution.lean#L803) |
| 319 | 88 | [exercise319Primitive](../../RealAnalysis/Integration/Substitution.lean#L797), [exercise319](../../RealAnalysis/Integration/Substitution.lean#L807) |
| 320 | 99 | [exercise320](../../RealAnalysis/Integration/Special.lean#L234) |
| 321 | 99 | [exercise321](../../RealAnalysis/Integration/Special.lean#L239) |
| 322 | 99 | [exercise322](../../RealAnalysis/Integration/Special.lean#L244) |
| 323 | 99 | [exercise323](../../RealAnalysis/Integration/Special.lean#L247) |
| 324 | 99 | [exercise324](../../RealAnalysis/Integration/Special.lean#L251) |
| 325 | 99 | [exercise325](../../RealAnalysis/Integration/Special.lean#L256) |
| 326 | 99 | [exercise326](../../RealAnalysis/Integration/Special.lean#L261) |
| 327 | 99 | [exercise327](../../RealAnalysis/Integration/Special.lean#L266) |
| 328 | 99 | [exercise328](../../RealAnalysis/Integration/Special.lean#L271) |
| 329 | 99 | [exercise329](../../RealAnalysis/Integration/Special.lean#L276) |
| 330 | 99 | [exercise330](../../RealAnalysis/Integration/Special.lean#L281) |
| 331 | 99 | [exercise331](../../RealAnalysis/Integration/Special.lean#L286) |
| 332 | 99 | [exercise332](../../RealAnalysis/Integration/Special.lean#L291) |
| 333 | 99 | [exercise333](../../RealAnalysis/Integration/Special.lean#L296) |
| 334 | 99 | [exercise334](../../RealAnalysis/Integration/Special.lean#L301) |
| 335 | 99 | [exercise335](../../RealAnalysis/Integration/Special.lean#L307) |
| 336 | 99 | [exercise336](../../RealAnalysis/Integration/Special.lean#L313) |
| 337 | 99 | [exercise337](../../RealAnalysis/Integration/Special.lean#L318) |
| 338 | 99 | [exercise338](../../RealAnalysis/Integration/Special.lean#L323) |
| 339 | 99 | [exercise339](../../RealAnalysis/Integration/Special.lean#L328) |
| 340 | 99 | [exercise340](../../RealAnalysis/Integration/Special.lean#L333) |
| 341 | 99 | [exercise341](../../RealAnalysis/Integration/Special.lean#L338) |
| 342 | 99 | [exercise342](../../RealAnalysis/Integration/Special.lean#L343) |
| 343 | 99 | [exercise343](../../RealAnalysis/Integration/Special.lean#L346) |
| 344 | 99 | [exercise344](../../RealAnalysis/Integration/Special.lean#L351) |
| 345 | 99 | [exercise345](../../RealAnalysis/Integration/Special.lean#L356) |
| 346 | 99 | [exercise346](../../RealAnalysis/Integration/Special.lean#L362) |
| 347 | 99 | [exercise347](../../RealAnalysis/Integration/Special.lean#L365) |
| 348 | 99 | [exercise348](../../RealAnalysis/Integration/Special.lean#L368) |
| 349 | 99 | [exercise349](../../RealAnalysis/Integration/Special.lean#L373) |
| 350 | 99 | [exercise350](../../RealAnalysis/Integration/Special.lean#L378) |
| 351 | 99 | [exercise351](../../RealAnalysis/Integration/Special.lean#L396) |
| 352 | 100 | [exercise352](../../RealAnalysis/Integration/Special.lean#L401) |
| 353 | 100 | [exercise353](../../RealAnalysis/Integration/Special.lean#L404) |
| 354 | 100 | [exercise354](../../RealAnalysis/Integration/Special.lean#L409) |
| 355 | 100 | [exercise355](../../RealAnalysis/Integration/Special.lean#L414) |
| 356 | 100 | [exercise356](../../RealAnalysis/Integration/Special.lean#L428) |
| 357 | 100 | [exercise357](../../RealAnalysis/Integration/Special.lean#L436) |
| 358 | 100 | [exercise358](../../RealAnalysis/Integration/Special.lean#L451) |
| 359 | 100 | [exercise359](../../RealAnalysis/Integration/Special.lean#L462) |
| 360 | 100 | [exercise360](../../RealAnalysis/Integration/Special.lean#L471) |
| 361 | 100 | [exercise361](../../RealAnalysis/Integration/Special.lean#L476) |
| 362 | 100 | [exercise362](../../RealAnalysis/Integration/Special.lean#L481) |
| 363 | 100 | [exercise363](../../RealAnalysis/Integration/Special.lean#L486) |
| 364 | 100 | [exercise364](../../RealAnalysis/Integration/Special.lean#L491) |
| 365 | 100 | [exercise365](../../RealAnalysis/Integration/Special.lean#L496) |
| 366 | 100 | [exercise366](../../RealAnalysis/Integration/Special.lean#L543) |
| 367 | 100 | [exercise367](../../RealAnalysis/Integration/Special.lean#L551) |
| 368 | 100 | [exercise368](../../RealAnalysis/Integration/Special.lean#L562) |
| 369 | 100 | [exercise369](../../RealAnalysis/Integration/Special.lean#L574) |
| 370 | 100 | [exercise370](../../RealAnalysis/Integration/Special.lean#L598) |
| 371 | 100 | [exercise371](../../RealAnalysis/Integration/Special.lean#L614) |
| 372 | 100 | [exercise372](../../RealAnalysis/Integration/Special.lean#L643) |
| 373 | 100 | [exercise373](../../RealAnalysis/Integration/Special.lean#L649) |
| 374 | 100 | [exercise374](../../RealAnalysis/Integration/Special.lean#L662) |
| 375 | 100 | [exercise375](../../RealAnalysis/Integration/Special.lean#L666) |
| 376 | 100 | [exercise376](../../RealAnalysis/Integration/Special.lean#L675) |
| 377 | 100 | [exercise377](../../RealAnalysis/Integration/Special.lean#L678), [exercise377Bound](../../RealAnalysis/Integration/Special.lean#L684), [exercise377Least](../../RealAnalysis/Integration/Special.lean#L1436) |
| 378 | 100 | [exercise378](../../RealAnalysis/Integration/Special.lean#L694), [exercise378Moving](../../RealAnalysis/Integration/Special.lean#L699) |
| 379 | 100 | [exercise379](../../RealAnalysis/Integration/Special.lean#L715) |
| 380 | 100 | [exercise380](../../RealAnalysis/Integration/Special.lean#L721) |
| 381 | 100 | [exercise381](../../RealAnalysis/Integration/Special.lean#L731) |
| 382 | 100 | [exercise382](../../RealAnalysis/Integration/Special.lean#L743) |
| 383 | 101 | [exercise383](../../RealAnalysis/Integration/Special.lean#L754) |
| 384 | 101 | [exercise384](../../RealAnalysis/Integration/Special.lean#L760) |
| 385 | 101 | [exercise385](../../RealAnalysis/Integration/Special.lean#L773) |
| 386 | 101 | [exercise386](../../RealAnalysis/Integration/Special.lean#L785) |
| 387 | 101 | [exercise387](../../RealAnalysis/Integration/Special.lean#L792) |
| 388 | 101 | [exercise388](../../RealAnalysis/Integration/Special.lean#L802), [exercise388Difference](../../RealAnalysis/Integration/Special.lean#L1402) |
| 389 | 101 | [exercise389](../../RealAnalysis/Integration/Special.lean#L840) |
| 390 | 101 | [exercise390](../../RealAnalysis/Integration/Special.lean#L849) |
| 391 | 107 | [exercise391](../../RealAnalysis/Integration/Special.lean#L964) |
| 392 | 107 | [exercise392](../../RealAnalysis/Integration/Special.lean#L966) |
| 393 | 107 | [exercise393](../../RealAnalysis/Integration/Special.lean#L972) |
| 394 | 107 | [exercise394](../../RealAnalysis/Integration/Special.lean#L975) |
| 395 | 107 | [exercise395](../../RealAnalysis/Integration/Special.lean#L1004) |
| 396 | 107 | [exercise396](../../RealAnalysis/Integration/Special.lean#L1012) |
| 397 | 107 | [exercise397](../../RealAnalysis/Integration/Special.lean#L1020) |
| 398 | 107 | [exercise398](../../RealAnalysis/Integration/Special.lean#L1023) |
| 399 | 107 | [exercise399](../../RealAnalysis/Integration/Special.lean#L1026) |
| 400 | 107 | [exercise400](../../RealAnalysis/Integration/Special.lean#L945) |
| 401 | 107 | [exercise401](../../RealAnalysis/Integration/Special.lean#L1029) |
| 402 | 107 | [exercise402](../../RealAnalysis/Integration/Special.lean#L1034) |
| 403 | 107 | [exercise403](../../RealAnalysis/Integration/Special.lean#L1040) |
| 404 | 107 | [exercise404](../../RealAnalysis/Integration/Special.lean#L1045) |
| 405 | 107 | [exercise405](../../RealAnalysis/Integration/Special.lean#L1050) |
| 406 | 107 | [exercise406](../../RealAnalysis/Integration/Special.lean#L1052) |
| 407 | 107 | [exercise407](../../RealAnalysis/Integration/Special.lean#L1057) |
| 408 | 107 | [exercise408](../../RealAnalysis/Integration/Special.lean#L1065) |
| 409 | 107 | [exercise409](../../RealAnalysis/Integration/Special.lean#L1073) |
| 410 | 107 | [exercise410](../../RealAnalysis/Integration/Special.lean#L1090) |
| 411 | 107 | [exercise411](../../RealAnalysis/Integration/Special.lean#L1097) |
| 412 | 107 | [exercise412](../../RealAnalysis/Integration/Special.lean#L1102) |
| 413 | 108 | [exercise413](../../RealAnalysis/Integration/Special.lean#L1107) |
| 414 | 108 | [exercise414](../../RealAnalysis/Integration/Special.lean#L1112) |
| 415 | 108 | [exercise415](../../RealAnalysis/Integration/Special.lean#L1117) |
| 416 | 108 | [exercise416](../../RealAnalysis/Integration/Special.lean#L1122) |
| 417 | 108 | [exercise417](../../RealAnalysis/Integration/Special.lean#L1128) |
| 418 | 108 | [exercise418](../../RealAnalysis/Integration/Special.lean#L1143) |
| 419 | 108 | [exercise419](../../RealAnalysis/Integration/Special.lean#L1155) |
| 420 | 108 | [exercise420](../../RealAnalysis/Integration/Special.lean#L1165) |
| 421 | 108 | [exercise421](../../RealAnalysis/Integration/Special.lean#L1181) |
| 422 | 108 | [exercise422](../../RealAnalysis/Integration/Special.lean#L1200) |
| 423 | 108 | [exercise423](../../RealAnalysis/Integration/Special.lean#L1205) |
| 424 | 108 | [exercise424](../../RealAnalysis/Integration/Special.lean#L1085) |
| 425 | 108 | [exercise425](../../RealAnalysis/Integration/Special.lean#L1210) |
| 426 | 108 | [exercise426](../../RealAnalysis/Integration/Special.lean#L1176) |
| 427 | 108 | [exercise427](../../RealAnalysis/Integration/Special.lean#L1214) |
| 428 | 108 | [exercise428](../../RealAnalysis/Integration/Special.lean#L1220) |
| 429 | 108 | [exercise429](../../RealAnalysis/Integration/Special.lean#L1227) |
| 430 | 108 | [exercise430](../../RealAnalysis/Integration/Special.lean#L1243) |
| 431 | 108 | [exercise431](../../RealAnalysis/Integration/Special.lean#L1261) |
| 432 | 108 | [exercise432](../../RealAnalysis/Integration/Special.lean#L1269) |
| 433 | 108 | [exercise433](../../RealAnalysis/Integration/Special.lean#L1277) |
| 434 | 108 | [exercise434](../../RealAnalysis/Integration/Special.lean#L1287), [exercise434Limit](../../RealAnalysis/Integration/Special.lean#L1303) |
| 435 | 108 | [exercise435](../../RealAnalysis/Integration/Special.lean#L1312) |
| 436 | 109 | [exercise436](../../RealAnalysis/Integration/Special.lean#L1325), [exercise436Area](../../RealAnalysis/Integration/Special.lean#L1343), [exercise436Bounds](../../RealAnalysis/Integration/Special.lean#L1383) |
| 437 | 109 | [exercise437](../../RealAnalysis/Integration/Special.lean#L1364) |
| 438 | 109 | [exercise438](../../RealAnalysis/Integration/Special.lean#L1368) |
| 439 | 114 | [exercise439](../../RealAnalysis/Integration/Review.lean#L52) |
| 440 | 114 | [exercise440](../../RealAnalysis/Integration/Review.lean#L61) |
| 441 | 114 | [exercise441](../../RealAnalysis/Integration/Review.lean#L65) |
| 442 | 114 | [exercise442](../../RealAnalysis/Integration/Review.lean#L70) |
| 443 | 114 | [exercise443Primitive](../../RealAnalysis/Integration/Review.lean#L87), [exercise443](../../RealAnalysis/Integration/Review.lean#L174) |
| 444 | 114 | [exercise444Primitive](../../RealAnalysis/Integration/Review.lean#L93), [exercise444](../../RealAnalysis/Integration/Review.lean#L182) |
| 445 | 114 | [exercise445Primitive](../../RealAnalysis/Integration/Review.lean#L99), [exercise445](../../RealAnalysis/Integration/Review.lean#L198) |
| 446 | 114 | [exercise446Primitive](../../RealAnalysis/Integration/Review.lean#L105), [exercise446](../../RealAnalysis/Integration/Review.lean#L215) |
| 447 | 114 | [exercise447Primitive](../../RealAnalysis/Integration/Review.lean#L113), [exercise447](../../RealAnalysis/Integration/Review.lean#L237) |
| 448 | 114 | [exercise448Primitive](../../RealAnalysis/Integration/Review.lean#L119), [exercise448](../../RealAnalysis/Integration/Review.lean#L241) |
| 449 | 114 | [exercise449Primitive](../../RealAnalysis/Integration/Review.lean#L127), [exercise449](../../RealAnalysis/Integration/Review.lean#L246) |
| 450 | 114 | [exercise450Primitive](../../RealAnalysis/Integration/Review.lean#L134), [exercise450](../../RealAnalysis/Integration/Review.lean#L263) |
| 451 | 114 | [exercise451](../../RealAnalysis/Integration/Review.lean#L140) |
| 452 | 114 | [exercise452](../../RealAnalysis/Integration/Review.lean#L147) |
| 453 | 114 | [exercise453](../../RealAnalysis/Integration/Review.lean#L154) |
| 454 | 114 | [exercise454](../../RealAnalysis/Integration/Review.lean#L161) |
| 455 | 114 | [exercise455](../../RealAnalysis/Integration/Review.lean#L269) |
| 456 | 115 | [exercise456](../../RealAnalysis/Integration/Review.lean#L273) |
| 457 | 115 | [exercise457](../../RealAnalysis/Integration/Review.lean#L279) |
| 458 | 115 | [exercise458](../../RealAnalysis/Integration/Review.lean#L286) |
| 459 | 115 | [exercise459](../../RealAnalysis/Integration/Review.lean#L292) |
| 460 | 115 | [exercise460](../../RealAnalysis/Integration/Review.lean#L311) |
| 461 | 115 | [exercise461](../../RealAnalysis/Integration/Review.lean#L315) |
| 462 | 115 | [exercise462Primitive](../../RealAnalysis/Integration/Review.lean#L168), [exercise462Positive](../../RealAnalysis/Integration/Review.lean#L319), [exercise462](../../RealAnalysis/Integration/Review.lean#L322) |
| 463 | 115 | [exercise463](../../RealAnalysis/Integration/Review.lean#L326) |
