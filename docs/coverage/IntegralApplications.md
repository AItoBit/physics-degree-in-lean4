# Calculus Volume 1 · Chapter 6 · Applications of Integration

OpenStax, Calculus Volume 1, G. Strang and E. Herman. The supplied extract spans printed pages 623–762. PDF pages below are one-based. SHA-256 3ee75a39715f4729c29efaac65762c578cbfdde13afb00d74fcbe63d8762bd7c.

The source index checks for a declaration for each item. The Lean audit checks transitive dependencies separately. A verified declaration can cover one part of a multipart problem. In particular a cross-section formula, an integral with symbolic bounds or a numerical comparison need not certify the full geometric construction.

## Reading the models

- Positive radii, lengths, densities and durations are interpreted in the units of the exercise. Some formulas factor out constant multipliers such as π in disk and washer volumes.
- The derivative of an antiderivative is checked on its stated domain. Lean uses total functions, so the real textbook domain still applies. In particular logarithms of negative arguments in antiderivative formulas represent logarithms of absolute values.
- The exponential model uses a signed continuous rate. Exercise 358 interprets the 2% decline as a continuous rate. Exercise 364 credits annual interest before the withdrawal.
- In 444 the printed vertical line and parabola have just one common point. The additional evaluations close the region along the horizontal axis. In 449 the radial model measures distance from the center. In 456 the coordinate starts at the narrow bottom of the triangular dam and gravitational acceleration is 9.8 m/s².
- The two integrals for 459 and 460 give the volume and curved surface area of the catenoid, excluding end caps.

## Numerical work and figures

[Estimates](ChapterSixEstimates.csv) include both interpretations of exercise 449. The [script](../../RealAnalysis/integral_models.py) bisects sign changes and compares Simpson sums at 2048 and 8192 subdivisions per interval. Agreement is a consistency check. It does not certify the rounding or isolate every possible root. The decimal results and illustrations are separate from the Lean proofs.

- [Regions for exercises 150–157](ChapterSixRegions.svg). For 156 and 157 the horizontal coordinate is y.
- [Logarithmic functions and derivatives](ChapterSixLog.svg) and [hyperbolic functions and derivatives](ChapterSixHyperbolic.svg). Teal shows the function and orange shows its derivative on a sample interval.
- [Population models with first and second derivatives](ChapterSixGrowth.svg). Time is in years since 1950 and 1850 respectively. Orange dots mark the data. Both exponential models predict unbounded increases in the growth rate. The finite data do not establish that the same rate law holds indefinitely.

<!-- generated links -->

### Examples

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 3 | [example1](../../RealAnalysis/IntegralApplications/Areas.lean#L115) |
| 2 | 4 | [example2](../../RealAnalysis/IntegralApplications/Areas.lean#L123) |
| 3 | 6 | [example3](../../RealAnalysis/IntegralApplications/Areas.lean#L131) |
| 4 | 7 | [example4](../../RealAnalysis/IntegralApplications/Areas.lean#L139) |
| 5 | 9 | [example5](../../RealAnalysis/IntegralApplications/Areas.lean#L147) |
| 6 | 16 | [example6](../../RealAnalysis/IntegralApplications/Areas.lean#L637) |
| 7 | 19 | [example7](../../RealAnalysis/IntegralApplications/Areas.lean#L747) |
| 8 | 22 | [example8](../../RealAnalysis/IntegralApplications/Areas.lean#L659) |
| 9 | 23 | [example9](../../RealAnalysis/IntegralApplications/Areas.lean#L668) |
| 10 | 27 | [example10](../../RealAnalysis/IntegralApplications/Areas.lean#L690) |
| 11 | 28 | [example11](../../RealAnalysis/IntegralApplications/Areas.lean#L751) |
| 12 | 37 | [example12](../../RealAnalysis/IntegralApplications/Solids.lean#L765) |
| 13 | 38 | [example13Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L171), [example13](../../RealAnalysis/IntegralApplications/Solids.lean#L176) |
| 14 | 39 | [example14IntegralPrimitive](../../RealAnalysis/IntegralApplications/Solids.lean#L583), [example14Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L588), [example14](../../RealAnalysis/IntegralApplications/Solids.lean#L693) |
| 15 | 40 | [example15Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L191), [example15](../../RealAnalysis/IntegralApplications/Solids.lean#L196) |
| 16 | 41 | [example16IntegralPrimitive](../../RealAnalysis/IntegralApplications/Solids.lean#L652), [example16Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L657), [example16](../../RealAnalysis/IntegralApplications/Solids.lean#L781) |
| 17 | 43 | [example17Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L221), [example17](../../RealAnalysis/IntegralApplications/Solids.lean#L226), [example17BPrimitive](../../RealAnalysis/IntegralApplications/Solids.lean#L231), [example17B](../../RealAnalysis/IntegralApplications/Solids.lean#L236) |
| 18 | 50 | [example18](../../RealAnalysis/IntegralApplications/Solids.lean#L1737) |
| 19 | 51 | [example19Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1195), [example19](../../RealAnalysis/IntegralApplications/Solids.lean#L1200) |
| 20 | 52 | [example20Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1219), [example20](../../RealAnalysis/IntegralApplications/Solids.lean#L1224) |
| 21 | 57 | [example21](../../RealAnalysis/IntegralApplications/Solids.lean#L1808) |
| 22 | 58 | [example22IntegralDerivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1243), [example22Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L1248), [example22](../../RealAnalysis/IntegralApplications/Solids.lean#L1913) |
| 23 | 64 | [example23](../../RealAnalysis/IntegralApplications/Mechanics.lean#L97) |
| 24 | 66 | [example24](../../RealAnalysis/IntegralApplications/Mechanics.lean#L136) |
| 25 | 67 | [example25](../../RealAnalysis/IntegralApplications/Mechanics.lean#L150) |
| 26 | 70 | [example26](../../RealAnalysis/IntegralApplications/Mechanics.lean#L177) |
| 27 | 74 | [example27](../../RealAnalysis/IntegralApplications/Mechanics.lean#L196) |
| 28 | 76 | [example28](../../RealAnalysis/IntegralApplications/Mechanics.lean#L207) |
| 29 | 82 | [example29](../../RealAnalysis/IntegralApplications/Mechanics.lean#L559) |
| 30 | 84 | [example30](../../RealAnalysis/IntegralApplications/Mechanics.lean#L569) |
| 31 | 87 | [example31](../../RealAnalysis/IntegralApplications/Mechanics.lean#L672) |
| 32 | 89 | [example32Area](../../RealAnalysis/IntegralApplications/Mechanics.lean#L728), [example32FirstX](../../RealAnalysis/IntegralApplications/Mechanics.lean#L737), [example32FirstY](../../RealAnalysis/IntegralApplications/Mechanics.lean#L746), [example32](../../RealAnalysis/IntegralApplications/Mechanics.lean#L755) |
| 33 | 91 | [example33Area](../../RealAnalysis/IntegralApplications/Mechanics.lean#L798), [example33FirstX](../../RealAnalysis/IntegralApplications/Mechanics.lean#L807), [example33FirstY](../../RealAnalysis/IntegralApplications/Mechanics.lean#L816), [example33](../../RealAnalysis/IntegralApplications/Mechanics.lean#L825) |
| 34 | 95 | [example34](../../RealAnalysis/IntegralApplications/Mechanics.lean#L667) |
| 35 | 101 | [example35A](../../RealAnalysis/IntegralApplications/Logarithms.lean#L84), [example35B](../../RealAnalysis/IntegralApplications/Logarithms.lean#L90) |
| 36 | 102 | [example36](../../RealAnalysis/IntegralApplications/Logarithms.lean#L110) |
| 37 | 103 | [example37](../../RealAnalysis/IntegralApplications/Logarithms.lean#L171) |
| 38 | 106 | [example38A](../../RealAnalysis/IntegralApplications/Logarithms.lean#L122), [example38B](../../RealAnalysis/IntegralApplications/Logarithms.lean#L128) |
| 39 | 106 | [example39](../../RealAnalysis/IntegralApplications/Logarithms.lean#L146) |
| 40 | 108 | [example40B](../../RealAnalysis/IntegralApplications/Logarithms.lean#L158), [example40A](../../RealAnalysis/IntegralApplications/Logarithms.lean#L180) |
| 41 | 108 | [example41](../../RealAnalysis/IntegralApplications/Logarithms.lean#L192) |
| 42 | 114 | [example42](../../RealAnalysis/IntegralApplications/Growth.lean#L73) |
| 43 | 115 | [example43](../../RealAnalysis/IntegralApplications/Growth.lean#L90) |
| 44 | 116 | [example44](../../RealAnalysis/IntegralApplications/Growth.lean#L123) |
| 45 | 117 | [example45](../../RealAnalysis/IntegralApplications/Growth.lean#L237) |
| 46 | 119 | [example46](../../RealAnalysis/IntegralApplications/Growth.lean#L137), [example46Remaining](../../RealAnalysis/IntegralApplications/Growth.lean#L221) |
| 47 | 124 | [example47A](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L82), [example47B](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L88) |
| 48 | 125 | [example48A](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L116), [example48B](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L122) |
| 49 | 128 | [example49A](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L318), [example49B](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L325) |
| 50 | 129 | [example50A](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L343), [example50B](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L349) |
| 51 | 131 | [example51](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L514) |

### Checkpoints

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 4 | [checkpoint1](../../RealAnalysis/IntegralApplications/Areas.lean#L119) |
| 2 | 5 | [checkpoint2](../../RealAnalysis/IntegralApplications/Areas.lean#L127) |
| 3 | 7 | [checkpoint3](../../RealAnalysis/IntegralApplications/Areas.lean#L135) |
| 4 | 8 | [checkpoint4](../../RealAnalysis/IntegralApplications/Areas.lean#L143) |
| 5 | 10 | [checkpoint5](../../RealAnalysis/IntegralApplications/Areas.lean#L151) |
| 6 | 17 | [checkpoint6](../../RealAnalysis/IntegralApplications/Areas.lean#L644) |
| 7 | 20 | [checkpoint7](../../RealAnalysis/IntegralApplications/Areas.lean#L671) |
| 8 | 23 | [checkpoint8](../../RealAnalysis/IntegralApplications/Areas.lean#L663) |
| 9 | 25 | [checkpoint9](../../RealAnalysis/IntegralApplications/Areas.lean#L669) |
| 10 | 27 | [checkpoint10](../../RealAnalysis/IntegralApplications/Areas.lean#L694) |
| 11 | 29 | [checkpoint11](../../RealAnalysis/IntegralApplications/Areas.lean#L755) |
| 12 | 37 | [checkpoint12Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L161), [checkpoint12](../../RealAnalysis/IntegralApplications/Solids.lean#L166) |
| 13 | 38 | [checkpoint13Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L181), [checkpoint13](../../RealAnalysis/IntegralApplications/Solids.lean#L186) |
| 14 | 39 | [checkpoint14](../../RealAnalysis/IntegralApplications/Solids.lean#L769) |
| 15 | 41 | [checkpoint15Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L201), [checkpoint15](../../RealAnalysis/IntegralApplications/Solids.lean#L206) |
| 16 | 42 | [checkpoint16Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L211), [checkpoint16](../../RealAnalysis/IntegralApplications/Solids.lean#L216) |
| 17 | 45 | [checkpoint17Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L241), [checkpoint17](../../RealAnalysis/IntegralApplications/Solids.lean#L246) |
| 18 | 51 | [checkpoint18](../../RealAnalysis/IntegralApplications/Solids.lean#L1743) |
| 19 | 51 | [checkpoint19Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1207), [checkpoint19](../../RealAnalysis/IntegralApplications/Solids.lean#L1212) |
| 20 | 53 | [checkpoint20Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1231), [checkpoint20](../../RealAnalysis/IntegralApplications/Solids.lean#L1236) |
| 21 | 58 | [checkpoint21](../../RealAnalysis/IntegralApplications/Solids.lean#L1824) |
| 22 | 59 | [checkpoint22](../../RealAnalysis/IntegralApplications/Solids.lean#L1855) |
| 23 | 64 | [checkpoint23](../../RealAnalysis/IntegralApplications/Mechanics.lean#L100) |
| 24 | 66 | [checkpoint24](../../RealAnalysis/IntegralApplications/Mechanics.lean#L141) |
| 25 | 68 | [checkpoint25](../../RealAnalysis/IntegralApplications/Mechanics.lean#L155) |
| 26 | 72 | [checkpoint26](../../RealAnalysis/IntegralApplications/Mechanics.lean#L183) |
| 27 | 75 | [checkpoint27](../../RealAnalysis/IntegralApplications/Mechanics.lean#L200) |
| 28 | 78 | [checkpoint28](../../RealAnalysis/IntegralApplications/Mechanics.lean#L212) |
| 29 | 83 | [checkpoint29](../../RealAnalysis/IntegralApplications/Mechanics.lean#L564) |
| 30 | 85 | [checkpoint30](../../RealAnalysis/IntegralApplications/Mechanics.lean#L573) |
| 31 | 88 | [checkpoint31Area](../../RealAnalysis/IntegralApplications/Mechanics.lean#L693), [checkpoint31FirstX](../../RealAnalysis/IntegralApplications/Mechanics.lean#L702), [checkpoint31FirstY](../../RealAnalysis/IntegralApplications/Mechanics.lean#L711), [checkpoint31](../../RealAnalysis/IntegralApplications/Mechanics.lean#L720) |
| 32 | 91 | [checkpoint32Area](../../RealAnalysis/IntegralApplications/Mechanics.lean#L763), [checkpoint32FirstX](../../RealAnalysis/IntegralApplications/Mechanics.lean#L772), [checkpoint32FirstY](../../RealAnalysis/IntegralApplications/Mechanics.lean#L781), [checkpoint32](../../RealAnalysis/IntegralApplications/Mechanics.lean#L790) |
| 33 | 92 | [checkpoint33Area](../../RealAnalysis/IntegralApplications/Mechanics.lean#L833), [checkpoint33FirstX](../../RealAnalysis/IntegralApplications/Mechanics.lean#L842), [checkpoint33FirstY](../../RealAnalysis/IntegralApplications/Mechanics.lean#L851), [checkpoint33](../../RealAnalysis/IntegralApplications/Mechanics.lean#L860) |
| 34 | 96 | [checkpoint34](../../RealAnalysis/IntegralApplications/Mechanics.lean#L669) |
| 35 | 101 | [checkpoint35A](../../RealAnalysis/IntegralApplications/Logarithms.lean#L97), [checkpoint35B](../../RealAnalysis/IntegralApplications/Logarithms.lean#L103) |
| 36 | 102 | [checkpoint36](../../RealAnalysis/IntegralApplications/Logarithms.lean#L116) |
| 37 | 103 | [checkpoint37](../../RealAnalysis/IntegralApplications/Logarithms.lean#L176) |
| 38 | 106 | [checkpoint38A](../../RealAnalysis/IntegralApplications/Logarithms.lean#L134), [checkpoint38B](../../RealAnalysis/IntegralApplications/Logarithms.lean#L140) |
| 39 | 107 | [checkpoint39](../../RealAnalysis/IntegralApplications/Logarithms.lean#L152) |
| 40 | 108 | [checkpoint40B](../../RealAnalysis/IntegralApplications/Logarithms.lean#L164), [checkpoint40A](../../RealAnalysis/IntegralApplications/Logarithms.lean#L186) |
| 41 | 109 | [checkpoint41](../../RealAnalysis/IntegralApplications/Logarithms.lean#L202) |
| 42 | 114 | [checkpoint42](../../RealAnalysis/IntegralApplications/Growth.lean#L80) |
| 43 | 115 | [checkpoint43](../../RealAnalysis/IntegralApplications/Growth.lean#L95) |
| 44 | 116 | [checkpoint44](../../RealAnalysis/IntegralApplications/Growth.lean#L130) |
| 45 | 118 | [checkpoint45](../../RealAnalysis/IntegralApplications/Growth.lean#L244) |
| 46 | 120 | [checkpoint46](../../RealAnalysis/IntegralApplications/Growth.lean#L144), [checkpoint46Remaining](../../RealAnalysis/IntegralApplications/Growth.lean#L225) |
| 47 | 125 | [checkpoint47A](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L99), [checkpoint47B](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L109) |
| 48 | 126 | [checkpoint48A](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L129), [checkpoint48B](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L135) |
| 49 | 129 | [checkpoint49A](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L330), [checkpoint49B](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L336) |
| 50 | 129 | [checkpoint50A](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L356), [checkpoint50B](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L365) |
| 51 | 131 | [checkpoint51](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L518) |

### Laws

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 3 | [law1](../../RealAnalysis/IntegralApplications/Areas.lean#L53) |
| 2 | 6 | [law2](../../RealAnalysis/IntegralApplications/Areas.lean#L60) |
| 3 | 9 | [law3](../../RealAnalysis/IntegralApplications/Areas.lean#L76) |
| 4 | 50 | [law4](../../RealAnalysis/IntegralApplications/Solids.lean#L1166) |
| 5 | 52 | [law5](../../RealAnalysis/IntegralApplications/Solids.lean#L1176) |
| 6 | 57 | [law6](../../RealAnalysis/IntegralApplications/Solids.lean#L1184) |
| 7 | 64 | [law7](../../RealAnalysis/IntegralApplications/Mechanics.lean#L68) |
| 8 | 65 | [law8](../../RealAnalysis/IntegralApplications/Mechanics.lean#L79) |
| 9 | 82 | [law9](../../RealAnalysis/IntegralApplications/Mechanics.lean#L542) |
| 10 | 84 | [law10](../../RealAnalysis/IntegralApplications/Mechanics.lean#L553) |
| 11 | 85 | [law11](../../RealAnalysis/IntegralApplications/Mechanics.lean#L600) |
| 12 | 86 | [law12](../../RealAnalysis/IntegralApplications/Mechanics.lean#L651) |
| 13 | 89 | [law13](../../RealAnalysis/IntegralApplications/Mechanics.lean#L638) |
| 14 | 95 | [law14](../../RealAnalysis/IntegralApplications/Mechanics.lean#L660) |
| 15 | 100 | [law15](../../RealAnalysis/IntegralApplications/Logarithms.lean#L46) |
| 16 | 100 | [law16](../../RealAnalysis/IntegralApplications/Logarithms.lean#L49) |
| 17 | 101 | [law17](../../RealAnalysis/IntegralApplications/Logarithms.lean#L52) |
| 18 | 102 | [law18](../../RealAnalysis/IntegralApplications/Logarithms.lean#L56) |
| 19 | 105 | [law19](../../RealAnalysis/IntegralApplications/Logarithms.lean#L61) |
| 20 | 107 | [law20](../../RealAnalysis/IntegralApplications/Logarithms.lean#L67), [law20Primitive](../../RealAnalysis/IntegralApplications/Logarithms.lean#L73) |
| 21 | 108 | [law21](../../RealAnalysis/IntegralApplications/Logarithms.lean#L78) |

### Project steps

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 94 | [project1](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1800) |
| 2 | 94 | [project2](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1808) |
| 3 | 94 | [project3](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1825) |
| 4 | 94 | [project4](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1837) |
| 5 | 94 | [project5](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1854) |
| 6 | 94 | [project6](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1865) |

### Exercises

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 11 | [exercise1](../../RealAnalysis/IntegralApplications/Areas.lean#L195) |
| 2 | 11 | [exercise2](../../RealAnalysis/IntegralApplications/Areas.lean#L199) |
| 3 | 11 | [exercise3](../../RealAnalysis/IntegralApplications/Areas.lean#L245) |
| 4 | 11 | [exercise4](../../RealAnalysis/IntegralApplications/Areas.lean#L251) |
| 5 | 11 | [exercise5](../../RealAnalysis/IntegralApplications/Areas.lean#L203) |
| 6 | 11 | [exercise6](../../RealAnalysis/IntegralApplications/Areas.lean#L207) |
| 7 | 11 | [exercise7](../../RealAnalysis/IntegralApplications/Areas.lean#L211) |
| 8 | 11 | [exercise8](../../RealAnalysis/IntegralApplications/Areas.lean#L256) |
| 9 | 11 | [exercise9](../../RealAnalysis/IntegralApplications/Areas.lean#L265) |
| 10 | 11 | [exercise10](../../RealAnalysis/IntegralApplications/Areas.lean#L269) |
| 11 | 11 | [exercise11](../../RealAnalysis/IntegralApplications/Areas.lean#L278) |
| 12 | 12 | [exercise12](../../RealAnalysis/IntegralApplications/Areas.lean#L282) |
| 13 | 12 | [exercise13](../../RealAnalysis/IntegralApplications/Areas.lean#L286) |
| 14 | 12 | [exercise14](../../RealAnalysis/IntegralApplications/Areas.lean#L289) |
| 15 | 12 | [exercise15](../../RealAnalysis/IntegralApplications/Areas.lean#L216) |
| 16 | 12 | [exercise16](../../RealAnalysis/IntegralApplications/Areas.lean#L293) |
| 17 | 12 | [exercise17](../../RealAnalysis/IntegralApplications/Areas.lean#L297) |
| 18 | 12 | [exercise18](../../RealAnalysis/IntegralApplications/Areas.lean#L302) |
| 19 | 12 | [exercise19](../../RealAnalysis/IntegralApplications/Areas.lean#L308) |
| 20 | 12 | [exercise20](../../RealAnalysis/IntegralApplications/Areas.lean#L220) |
| 21 | 12 | [exercise21](../../RealAnalysis/IntegralApplications/Areas.lean#L312) |
| 22 | 12 | [exercise22](../../RealAnalysis/IntegralApplications/Areas.lean#L224) |
| 23 | 12 | [exercise23](../../RealAnalysis/IntegralApplications/Areas.lean#L228) |
| 24 | 12 | [exercise24](../../RealAnalysis/IntegralApplications/Areas.lean#L317) |
| 25 | 12 | [exercise25](../../RealAnalysis/IntegralApplications/Areas.lean#L322) |
| 26 | 12 | [exercise26](../../RealAnalysis/IntegralApplications/Areas.lean#L326) |
| 27 | 12 | [exercise27](../../RealAnalysis/IntegralApplications/Areas.lean#L330) |
| 28 | 12 | [exercise28](../../RealAnalysis/IntegralApplications/Areas.lean#L335) |
| 29 | 12 | [exercise29](../../RealAnalysis/IntegralApplications/Areas.lean#L232) |
| 30 | 12 | [exercise30](../../RealAnalysis/IntegralApplications/Areas.lean#L339) |
| 31 | 12 | [exercise31](../../RealAnalysis/IntegralApplications/Areas.lean#L344) |
| 32 | 12 | [exercise32](../../RealAnalysis/IntegralApplications/Areas.lean#L348) |
| 33 | 12 | [exercise33](../../RealAnalysis/IntegralApplications/Areas.lean#L352) |
| 34 | 12 | [exercise34](../../RealAnalysis/IntegralApplications/Areas.lean#L356) |
| 35 | 12 | [exercise35](../../RealAnalysis/IntegralApplications/Areas.lean#L363) |
| 36 | 12 | [exercise36](../../RealAnalysis/IntegralApplications/Areas.lean#L367) |
| 37 | 12 | [exercise37](../../RealAnalysis/IntegralApplications/Areas.lean#L405) |
| 38 | 12 | [exercise38](../../RealAnalysis/IntegralApplications/Areas.lean#L427) |
| 39 | 12 | [exercise39](../../RealAnalysis/IntegralApplications/Areas.lean#L433) |
| 40 | 12 | [exercise40](../../RealAnalysis/IntegralApplications/Areas.lean#L444) |
| 41 | 12 | [exercise41](../../RealAnalysis/IntegralApplications/Areas.lean#L452), [exercise41Branches](../../RealAnalysis/IntegralApplications/Areas.lean#L463) |
| 42 | 12 | [exercise42](../../RealAnalysis/IntegralApplications/Areas.lean#L465) |
| 43 | 12 | [exercise43](../../RealAnalysis/IntegralApplications/Areas.lean#L502) |
| 44 | 12 | [exercise44](../../RealAnalysis/IntegralApplications/Areas.lean#L509) |
| 45 | 12 | [exercise45](../../RealAnalysis/IntegralApplications/Areas.lean#L522) |
| 46 | 12 | [exercise46](../../RealAnalysis/IntegralApplications/Areas.lean#L528) |
| 47 | 12 | [exercise47](../../RealAnalysis/IntegralApplications/Areas.lean#L535) |
| 48 | 13 | [exercise48](../../RealAnalysis/IntegralApplications/Areas.lean#L543) |
| 49 | 13 | [exercise49](../../RealAnalysis/IntegralApplications/Areas.lean#L237) |
| 50 | 13 | [exercise50](../../RealAnalysis/IntegralApplications/Areas.lean#L547) |
| 51 | 13 | [exercise51](../../RealAnalysis/IntegralApplications/Areas.lean#L580) |
| 52 | 13 | [exercise52](../../RealAnalysis/IntegralApplications/Areas.lean#L587) |
| 53 | 13 | [exercise53](../../RealAnalysis/IntegralApplications/Areas.lean#L241) |
| 54 | 13 | [exercise54](../../RealAnalysis/IntegralApplications/Areas.lean#L596) |
| 55 | 13 | [exercise55](../../RealAnalysis/IntegralApplications/Areas.lean#L609) |
| 56 | 13 | [exercise56](../../RealAnalysis/IntegralApplications/Areas.lean#L615) |
| 57 | 13 | [exercise57](../../RealAnalysis/IntegralApplications/Areas.lean#L620) |
| 58 | 30 | [exercise58](../../RealAnalysis/IntegralApplications/Areas.lean#L759) |
| 59 | 30 | [exercise59](../../RealAnalysis/IntegralApplications/Areas.lean#L698) |
| 60 | 30 | [exercise60](../../RealAnalysis/IntegralApplications/Areas.lean#L701) |
| 61 | 30 | [exercise61](../../RealAnalysis/IntegralApplications/Areas.lean#L711) |
| 62 | 30 | [exercise62](../../RealAnalysis/IntegralApplications/Areas.lean#L719) |
| 63 | 30 | [exercise63](../../RealAnalysis/IntegralApplications/Areas.lean#L723) |
| 64 | 30 | [exercise64](../../RealAnalysis/IntegralApplications/Areas.lean#L727) |
| 65 | 30 | [exercise65](../../RealAnalysis/IntegralApplications/Areas.lean#L731) |
| 66 | 30 | [exercise66](../../RealAnalysis/IntegralApplications/Areas.lean#L736) |
| 67 | 30 | [exercise67](../../RealAnalysis/IntegralApplications/Areas.lean#L741) |
| 68 | 30 | [exercise68](../../RealAnalysis/IntegralApplications/Areas.lean#L763) |
| 69 | 30 | [exercise69](../../RealAnalysis/IntegralApplications/Areas.lean#L767) |
| 70 | 30 | [exercise70](../../RealAnalysis/IntegralApplications/Areas.lean#L771) |
| 71 | 30 | [exercise71](../../RealAnalysis/IntegralApplications/Areas.lean#L775) |
| 72 | 31 | [exercise72](../../RealAnalysis/IntegralApplications/Areas.lean#L780) |
| 73 | 31 | [exercise73](../../RealAnalysis/IntegralApplications/Areas.lean#L784) |
| 74 | 31 | [exercise74](../../RealAnalysis/IntegralApplications/Areas.lean#L788) |
| 75 | 31 | [exercise75](../../RealAnalysis/IntegralApplications/Areas.lean#L792) |
| 76 | 31 | [exercise76](../../RealAnalysis/IntegralApplications/Areas.lean#L862) |
| 77 | 31 | [exercise77](../../RealAnalysis/IntegralApplications/Areas.lean#L875) |
| 78 | 31 | [exercise78](../../RealAnalysis/IntegralApplications/Areas.lean#L883) |
| 79 | 31 | [exercise79](../../RealAnalysis/IntegralApplications/Areas.lean#L887) |
| 80 | 31 | [exercise80](../../RealAnalysis/IntegralApplications/Areas.lean#L894) |
| 81 | 31 | [exercise81](../../RealAnalysis/IntegralApplications/Areas.lean#L905) |
| 82 | 31 | [exercise82](../../RealAnalysis/IntegralApplications/Areas.lean#L796) |
| 83 | 31 | [exercise83](../../RealAnalysis/IntegralApplications/Areas.lean#L911) |
| 84 | 31 | [exercise84](../../RealAnalysis/IntegralApplications/Areas.lean#L800) |
| 85 | 31 | [exercise85](../../RealAnalysis/IntegralApplications/Areas.lean#L804) |
| 86 | 31 | [exercise86](../../RealAnalysis/IntegralApplications/Areas.lean#L921) |
| 87 | 31 | [exercise87](../../RealAnalysis/IntegralApplications/Areas.lean#L943) |
| 88 | 31 | [exercise88](../../RealAnalysis/IntegralApplications/Areas.lean#L956) |
| 89 | 31 | [exercise89](../../RealAnalysis/IntegralApplications/Areas.lean#L977) |
| 90 | 31 | [exercise90](../../RealAnalysis/IntegralApplications/Areas.lean#L808) |
| 91 | 31 | [exercise91](../../RealAnalysis/IntegralApplications/Areas.lean#L812) |
| 92 | 31 | [exercise92](../../RealAnalysis/IntegralApplications/Areas.lean#L989) |
| 93 | 31 | [exercise93](../../RealAnalysis/IntegralApplications/Areas.lean#L816) |
| 94 | 31 | [exercise94](../../RealAnalysis/IntegralApplications/Areas.lean#L993) |
| 95 | 31 | [exercise95](../../RealAnalysis/IntegralApplications/Areas.lean#L820) |
| 96 | 31 | [exercise96](../../RealAnalysis/IntegralApplications/Areas.lean#L1006) |
| 97 | 31 | [exercise97](../../RealAnalysis/IntegralApplications/Areas.lean#L1014) |
| 98 | 31 | [exercise98](../../RealAnalysis/IntegralApplications/Areas.lean#L824) |
| 99 | 31 | [exercise99](../../RealAnalysis/IntegralApplications/Areas.lean#L1020) |
| 100 | 31 | [exercise100](../../RealAnalysis/IntegralApplications/Areas.lean#L1028) |
| 101 | 31 | [exercise101](../../RealAnalysis/IntegralApplications/Areas.lean#L1032) |
| 102 | 31 | [exercise102](../../RealAnalysis/IntegralApplications/Areas.lean#L1060), [exercise102Crossing](../../RealAnalysis/IntegralApplications/Areas.lean#L1067) |
| 103 | 32 | [exercise103](../../RealAnalysis/IntegralApplications/Areas.lean#L828) |
| 104 | 32 | [exercise104](../../RealAnalysis/IntegralApplications/Areas.lean#L832) |
| 105 | 32 | [exercise105](../../RealAnalysis/IntegralApplications/Areas.lean#L836) |
| 106 | 32 | [exercise106](../../RealAnalysis/IntegralApplications/Areas.lean#L1079) |
| 107 | 32 | [exercise107](../../RealAnalysis/IntegralApplications/Areas.lean#L1084) |
| 108 | 33 | [exercise108](../../RealAnalysis/IntegralApplications/Areas.lean#L1094) |
| 109 | 33 | [exercise109](../../RealAnalysis/IntegralApplications/Areas.lean#L840) |
| 110 | 33 | [exercise110](../../RealAnalysis/IntegralApplications/Areas.lean#L845) |
| 111 | 33 | [exercise111](../../RealAnalysis/IntegralApplications/Areas.lean#L849) |
| 112 | 33 | [exercise112](../../RealAnalysis/IntegralApplications/Areas.lean#L854) |
| 113 | 33 | [exercise113](../../RealAnalysis/IntegralApplications/Areas.lean#L858) |
| 114 | 46 | [exercise114Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L251), [exercise114](../../RealAnalysis/IntegralApplications/Solids.lean#L256), [exercise114WashersPrimitive](../../RealAnalysis/IntegralApplications/Solids.lean#L261), [exercise114Washers](../../RealAnalysis/IntegralApplications/Solids.lean#L266) |
| 115 | 46 | [exercise115Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L271), [exercise115](../../RealAnalysis/IntegralApplications/Solids.lean#L276), [exercise115WashersPrimitive](../../RealAnalysis/IntegralApplications/Solids.lean#L281), [exercise115Washers](../../RealAnalysis/IntegralApplications/Solids.lean#L286) |
| 116 | 46 | [exercise116Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L291), [exercise116](../../RealAnalysis/IntegralApplications/Solids.lean#L296), [exercise116WashersPrimitive](../../RealAnalysis/IntegralApplications/Solids.lean#L301), [exercise116Washers](../../RealAnalysis/IntegralApplications/Solids.lean#L306) |
| 117 | 46 | [exercise117Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L311), [exercise117](../../RealAnalysis/IntegralApplications/Solids.lean#L316), [exercise117WashersPrimitive](../../RealAnalysis/IntegralApplications/Solids.lean#L321), [exercise117Washers](../../RealAnalysis/IntegralApplications/Solids.lean#L326) |
| 118 | 46 | [exercise118Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L331), [exercise118](../../RealAnalysis/IntegralApplications/Solids.lean#L336), [exercise118IntegralPrimitive](../../RealAnalysis/IntegralApplications/Solids.lean#L563), [exercise118Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L568), [exercise118Washers](../../RealAnalysis/IntegralApplications/Solids.lean#L672) |
| 119 | 46 | [exercise119WashersPrimitive](../../RealAnalysis/IntegralApplications/Solids.lean#L341), [exercise119Washers](../../RealAnalysis/IntegralApplications/Solids.lean#L346), [exercise119IntegralPrimitive](../../RealAnalysis/IntegralApplications/Solids.lean#L573), [exercise119Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L578), [exercise119](../../RealAnalysis/IntegralApplications/Solids.lean#L683) |
| 120 | 46 | [exercise120Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L351), [exercise120](../../RealAnalysis/IntegralApplications/Solids.lean#L356) |
| 121 | 46 | [exercise121Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L361), [exercise121](../../RealAnalysis/IntegralApplications/Solids.lean#L366) |
| 122 | 46 | [exercise122](../../RealAnalysis/IntegralApplications/Solids.lean#L773) |
| 123 | 46 | [exercise123](../../RealAnalysis/IntegralApplications/Solids.lean#L872) |
| 124 | 46 | [exercise124](../../RealAnalysis/IntegralApplications/Solids.lean#L927) |
| 125 | 46 | [exercise125](../../RealAnalysis/IntegralApplications/Solids.lean#L937) |
| 126 | 46 | [exercise126](../../RealAnalysis/IntegralApplications/Solids.lean#L946) |
| 127 | 46 | [exercise127IntegralPrimitive](../../RealAnalysis/IntegralApplications/Solids.lean#L593), [exercise127Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L598), [exercise127](../../RealAnalysis/IntegralApplications/Solids.lean#L700) |
| 128 | 46 | [exercise128Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L371), [exercise128](../../RealAnalysis/IntegralApplications/Solids.lean#L376) |
| 129 | 46 | [exercise129Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L381), [exercise129](../../RealAnalysis/IntegralApplications/Solids.lean#L386) |
| 130 | 46 | [exercise130](../../RealAnalysis/IntegralApplications/Solids.lean#L880) |
| 131 | 46 | [exercise131IntegralPrimitive](../../RealAnalysis/IntegralApplications/Solids.lean#L603), [exercise131Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L608), [exercise131](../../RealAnalysis/IntegralApplications/Solids.lean#L707) |
| 132 | 46 | [exercise132LowerPrimitive](../../RealAnalysis/IntegralApplications/Solids.lean#L961), [exercise132Lower](../../RealAnalysis/IntegralApplications/Solids.lean#L966), [exercise132Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L971), [exercise132](../../RealAnalysis/IntegralApplications/Solids.lean#L976) |
| 133 | 46 | [exercise133CorePrimitive](../../RealAnalysis/IntegralApplications/Solids.lean#L988), [exercise133Core](../../RealAnalysis/IntegralApplications/Solids.lean#L993), [exercise133](../../RealAnalysis/IntegralApplications/Solids.lean#L998) |
| 134 | 46 | [exercise134](../../RealAnalysis/IntegralApplications/Solids.lean#L932) |
| 135 | 46 | [exercise135](../../RealAnalysis/IntegralApplications/Solids.lean#L796) |
| 136 | 46 | [exercise136](../../RealAnalysis/IntegralApplications/Solids.lean#L1012) |
| 137 | 46 | [exercise137PositivePrimitive](../../RealAnalysis/IntegralApplications/Solids.lean#L391), [exercise137Positive](../../RealAnalysis/IntegralApplications/Solids.lean#L396), [exercise137](../../RealAnalysis/IntegralApplications/Solids.lean#L1042) |
| 138 | 46 | [exercise138](../../RealAnalysis/IntegralApplications/Solids.lean#L1057) |
| 139 | 46 | [exercise139](../../RealAnalysis/IntegralApplications/Solids.lean#L1072) |
| 140 | 46 | [exercise140Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L401), [exercise140](../../RealAnalysis/IntegralApplications/Solids.lean#L406) |
| 141 | 46 | [exercise141Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L411), [exercise141](../../RealAnalysis/IntegralApplications/Solids.lean#L416) |
| 142 | 46 | [exercise142Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L421), [exercise142](../../RealAnalysis/IntegralApplications/Solids.lean#L426) |
| 143 | 46 | [exercise143IntegralPrimitive](../../RealAnalysis/IntegralApplications/Solids.lean#L613), [exercise143Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L618), [exercise143](../../RealAnalysis/IntegralApplications/Solids.lean#L714) |
| 144 | 46 | [exercise144](../../RealAnalysis/IntegralApplications/Solids.lean#L777) |
| 145 | 46 | [exercise145IntegralPrimitive](../../RealAnalysis/IntegralApplications/Solids.lean#L623), [exercise145Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L628), [exercise145](../../RealAnalysis/IntegralApplications/Solids.lean#L721) |
| 146 | 46 | [exercise146IntegralPrimitive](../../RealAnalysis/IntegralApplications/Solids.lean#L633), [exercise146Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L638), [exercise146](../../RealAnalysis/IntegralApplications/Solids.lean#L734) |
| 147 | 47 | [exercise147IntegralPrimitive](../../RealAnalysis/IntegralApplications/Solids.lean#L662), [exercise147Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L667), [exercise147](../../RealAnalysis/IntegralApplications/Solids.lean#L807) |
| 148 | 47 | [exercise148Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L431), [exercise148](../../RealAnalysis/IntegralApplications/Solids.lean#L436) |
| 149 | 47 | [exercise149Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1082), [exercise149](../../RealAnalysis/IntegralApplications/Solids.lean#L1088) |
| 150 | 47 | [exercise150Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L441), [exercise150](../../RealAnalysis/IntegralApplications/Solids.lean#L446) |
| 151 | 47 | [exercise151Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1094), [exercise151](../../RealAnalysis/IntegralApplications/Solids.lean#L1099) |
| 152 | 47 | [exercise152Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L451), [exercise152](../../RealAnalysis/IntegralApplications/Solids.lean#L456) |
| 153 | 47 | [exercise153Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L461), [exercise153](../../RealAnalysis/IntegralApplications/Solids.lean#L466) |
| 154 | 47 | [exercise154Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L471), [exercise154](../../RealAnalysis/IntegralApplications/Solids.lean#L476) |
| 155 | 47 | [exercise155Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L481), [exercise155](../../RealAnalysis/IntegralApplications/Solids.lean#L486) |
| 156 | 47 | [exercise156Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1107), [exercise156](../../RealAnalysis/IntegralApplications/Solids.lean#L1114) |
| 157 | 47 | [exercise157IntegralPrimitive](../../RealAnalysis/IntegralApplications/Solids.lean#L643), [exercise157Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L648), [exercise157](../../RealAnalysis/IntegralApplications/Solids.lean#L747) |
| 158 | 47 | [exercise158](../../RealAnalysis/IntegralApplications/Solids.lean#L883) |
| 159 | 47 | [exercise159](../../RealAnalysis/IntegralApplications/Solids.lean#L893) |
| 160 | 47 | [exercise160](../../RealAnalysis/IntegralApplications/Solids.lean#L901) |
| 161 | 47 | [exercise161Primitive](../../RealAnalysis/IntegralApplications/Solids.lean#L491), [exercise161](../../RealAnalysis/IntegralApplications/Solids.lean#L496) |
| 162 | 47 | [exercise162](../../RealAnalysis/IntegralApplications/Solids.lean#L1147) |
| 163 | 47 | [exercise163BasePrimitive](../../RealAnalysis/IntegralApplications/Solids.lean#L501), [exercise163Base](../../RealAnalysis/IntegralApplications/Solids.lean#L506), [exercise163](../../RealAnalysis/IntegralApplications/Solids.lean#L813) |
| 164 | 48 | [exercise164](../../RealAnalysis/IntegralApplications/Solids.lean#L133) |
| 165 | 60 | [exercise165IntegralDerivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1255), [exercise165Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L1260), [exercise165](../../RealAnalysis/IntegralApplications/Solids.lean#L1767) |
| 166 | 60 | [exercise166IntegralDerivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1267), [exercise166Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L1272), [exercise166](../../RealAnalysis/IntegralApplications/Solids.lean#L1772) |
| 167 | 60 | [exercise167IntegralDerivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1279), [exercise167Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L1284), [exercise167](../../RealAnalysis/IntegralApplications/Solids.lean#L1777) |
| 168 | 60 | [exercise168](../../RealAnalysis/IntegralApplications/Solids.lean#L1712) |
| 169 | 60 | [exercise169](../../RealAnalysis/IntegralApplications/Solids.lean#L1814) |
| 170 | 60 | [exercise170IntegralDerivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1291), [exercise170Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L1296), [exercise170](../../RealAnalysis/IntegralApplications/Solids.lean#L1951) |
| 171 | 60 | [exercise171](../../RealAnalysis/IntegralApplications/Solids.lean#L1749) |
| 172 | 60 | [exercise172](../../RealAnalysis/IntegralApplications/Solids.lean#L1755) |
| 173 | 60 | [exercise173](../../RealAnalysis/IntegralApplications/Solids.lean#L2020) |
| 174 | 60 | [exercise174](../../RealAnalysis/IntegralApplications/Solids.lean#L2045) |
| 175 | 60 | [exercise175Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1303), [exercise175](../../RealAnalysis/IntegralApplications/Solids.lean#L1308) |
| 176 | 60 | [exercise176IntegralDerivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1315), [exercise176Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L1320), [exercise176](../../RealAnalysis/IntegralApplications/Solids.lean#L2115) |
| 177 | 60 | [exercise177IntegralDerivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1327), [exercise177Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L1332), [exercise177](../../RealAnalysis/IntegralApplications/Solids.lean#L2138) |
| 178 | 60 | [exercise178IntegralDerivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1339), [exercise178Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L1344), [exercise178](../../RealAnalysis/IntegralApplications/Solids.lean#L2161) |
| 179 | 60 | [exercise179](../../RealAnalysis/IntegralApplications/Solids.lean#L2070) |
| 180 | 60 | [exercise180Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1351), [exercise180](../../RealAnalysis/IntegralApplications/Solids.lean#L1356) |
| 181 | 60 | [exercise181IntegralDerivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1363), [exercise181Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L1368), [exercise181](../../RealAnalysis/IntegralApplications/Solids.lean#L1782) |
| 182 | 60 | [exercise182IntegralDerivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1375), [exercise182Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L1380), [exercise182](../../RealAnalysis/IntegralApplications/Solids.lean#L2179) |
| 183 | 60 | [exercise183](../../RealAnalysis/IntegralApplications/Solids.lean#L1761) |
| 184 | 60 | [exercise184Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1387), [exercise184](../../RealAnalysis/IntegralApplications/Solids.lean#L1392) |
| 185 | 60 | [exercise185Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1399), [exercise185](../../RealAnalysis/IntegralApplications/Solids.lean#L1404) |
| 186 | 60 | [exercise186](../../RealAnalysis/IntegralApplications/Solids.lean#L2095) |
| 187 | 60 | [exercise187Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1411), [exercise187](../../RealAnalysis/IntegralApplications/Solids.lean#L1416) |
| 188 | 60 | [exercise188Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1423), [exercise188](../../RealAnalysis/IntegralApplications/Solids.lean#L1428) |
| 189 | 61 | [exercise189Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1435), [exercise189](../../RealAnalysis/IntegralApplications/Solids.lean#L1440) |
| 190 | 61 | [exercise190Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1447), [exercise190](../../RealAnalysis/IntegralApplications/Solids.lean#L1452) |
| 191 | 61 | [exercise191](../../RealAnalysis/IntegralApplications/Solids.lean#L1818) |
| 192 | 61 | [exercise192IntegralDerivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1459), [exercise192Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L1464), [exercise192](../../RealAnalysis/IntegralApplications/Solids.lean#L1934) |
| 193 | 61 | [exercise193IntegralDerivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1471), [exercise193Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L1476), [exercise193](../../RealAnalysis/IntegralApplications/Solids.lean#L1986) |
| 194 | 61 | [exercise194Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1483), [exercise194](../../RealAnalysis/IntegralApplications/Solids.lean#L1488) |
| 195 | 61 | [exercise195](../../RealAnalysis/IntegralApplications/Solids.lean#L1862) |
| 196 | 61 | [exercise196](../../RealAnalysis/IntegralApplications/Solids.lean#L1869) |
| 197 | 61 | [exercise197IntegralDerivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1495), [exercise197Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L1500), [exercise197](../../RealAnalysis/IntegralApplications/Solids.lean#L1980) |
| 198 | 61 | [exercise198Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1507), [exercise198](../../RealAnalysis/IntegralApplications/Solids.lean#L1512) |
| 199 | 61 | [exercise199IntegralDerivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1519), [exercise199Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L1524), [exercise199](../../RealAnalysis/IntegralApplications/Solids.lean#L1959) |
| 200 | 61 | [exercise200IntegralDerivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1531), [exercise200Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L1536), [exercise200](../../RealAnalysis/IntegralApplications/Solids.lean#L1967) |
| 201 | 61 | [exercise201IntegralDerivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1543), [exercise201Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L1548), [exercise201](../../RealAnalysis/IntegralApplications/Solids.lean#L1975) |
| 202 | 61 | [exercise202Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1555), [exercise202](../../RealAnalysis/IntegralApplications/Solids.lean#L1560) |
| 203 | 61 | [exercise203IntegralDerivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1567), [exercise203Integral](../../RealAnalysis/IntegralApplications/Solids.lean#L1572), [exercise203](../../RealAnalysis/IntegralApplications/Solids.lean#L1940) |
| 204 | 61 | [exercise204Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1579), [exercise204](../../RealAnalysis/IntegralApplications/Solids.lean#L1584) |
| 205 | 61 | [exercise205Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1591), [exercise205](../../RealAnalysis/IntegralApplications/Solids.lean#L1596) |
| 206 | 61 | [exercise206Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1603), [exercise206](../../RealAnalysis/IntegralApplications/Solids.lean#L1608) |
| 207 | 61 | [exercise207](../../RealAnalysis/IntegralApplications/Solids.lean#L1884) |
| 208 | 61 | [exercise208](../../RealAnalysis/IntegralApplications/Solids.lean#L1876) |
| 209 | 61 | [exercise209Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1615), [exercise209](../../RealAnalysis/IntegralApplications/Solids.lean#L1620) |
| 210 | 61 | [exercise210Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1627), [exercise210](../../RealAnalysis/IntegralApplications/Solids.lean#L1632), [exercise210Depth](../../RealAnalysis/IntegralApplications/Solids.lean#L2197) |
| 211 | 62 | [exercise211](../../RealAnalysis/IntegralApplications/Solids.lean#L2204), [exercise211Period](../../RealAnalysis/IntegralApplications/Solids.lean#L2214) |
| 212 | 62 | [exercise212](../../RealAnalysis/IntegralApplications/Solids.lean#L2223) |
| 213 | 62 | [exercise213SquareDerivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1639), [exercise213Square](../../RealAnalysis/IntegralApplications/Solids.lean#L1644), [exercise213SixthDerivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1651), [exercise213Sixth](../../RealAnalysis/IntegralApplications/Solids.lean#L1656), [exercise213Derivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1663), [exercise213](../../RealAnalysis/IntegralApplications/Solids.lean#L1668), [exercise213Ordering](../../RealAnalysis/IntegralApplications/Solids.lean#L2433) |
| 214 | 62 | [exercise214](../../RealAnalysis/IntegralApplications/Solids.lean#L2297) |
| 215 | 62 | [exercise215HalfDerivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1675), [exercise215Half](../../RealAnalysis/IntegralApplications/Solids.lean#L1680), [exercise215](../../RealAnalysis/IntegralApplications/Solids.lean#L1993) |
| 216 | 62 | [exercise216HyperbolaDerivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1687), [exercise216Hyperbola](../../RealAnalysis/IntegralApplications/Solids.lean#L1692), [exercise216LineDerivative](../../RealAnalysis/IntegralApplications/Solids.lean#L1699), [exercise216Line](../../RealAnalysis/IntegralApplications/Solids.lean#L1704), [exercise216](../../RealAnalysis/IntegralApplications/Solids.lean#L2318) |
| 217 | 62 | [exercise217Volume](../../RealAnalysis/IntegralApplications/Solids.lean#L2329), [exercise217Area](../../RealAnalysis/IntegralApplications/Solids.lean#L2338), [exercise217](../../RealAnalysis/IntegralApplications/Solids.lean#L2358) |
| 218 | 79 | [exercise218](../../RealAnalysis/IntegralApplications/Mechanics.lean#L217) |
| 219 | 79 | [exercise219](../../RealAnalysis/IntegralApplications/Mechanics.lean#L220) |
| 220 | 79 | [exercise220](../../RealAnalysis/IntegralApplications/Mechanics.lean#L223) |
| 221 | 79 | [exercise221](../../RealAnalysis/IntegralApplications/Mechanics.lean#L226) |
| 222 | 79 | [exercise222](../../RealAnalysis/IntegralApplications/Mechanics.lean#L245) |
| 223 | 79 | [exercise223](../../RealAnalysis/IntegralApplications/Mechanics.lean#L248) |
| 224 | 79 | [exercise224](../../RealAnalysis/IntegralApplications/Mechanics.lean#L257) |
| 225 | 79 | [exercise225](../../RealAnalysis/IntegralApplications/Mechanics.lean#L266) |
| 226 | 79 | [exercise226](../../RealAnalysis/IntegralApplications/Mechanics.lean#L276) |
| 227 | 79 | [exercise227](../../RealAnalysis/IntegralApplications/Mechanics.lean#L282) |
| 228 | 79 | [exercise228](../../RealAnalysis/IntegralApplications/Mechanics.lean#L287) |
| 229 | 79 | [exercise229](../../RealAnalysis/IntegralApplications/Mechanics.lean#L299) |
| 230 | 79 | [exercise230](../../RealAnalysis/IntegralApplications/Mechanics.lean#L319) |
| 231 | 79 | [exercise231](../../RealAnalysis/IntegralApplications/Mechanics.lean#L322) |
| 232 | 79 | [exercise232](../../RealAnalysis/IntegralApplications/Mechanics.lean#L343) |
| 233 | 79 | [exercise233](../../RealAnalysis/IntegralApplications/Mechanics.lean#L365) |
| 234 | 79 | [exercise234](../../RealAnalysis/IntegralApplications/Mechanics.lean#L377) |
| 235 | 79 | [exercise235](../../RealAnalysis/IntegralApplications/Mechanics.lean#L380) |
| 236 | 79 | [exercise236](../../RealAnalysis/IntegralApplications/Mechanics.lean#L386) |
| 237 | 79 | [exercise237](../../RealAnalysis/IntegralApplications/Mechanics.lean#L393) |
| 238 | 79 | [exercise238](../../RealAnalysis/IntegralApplications/Mechanics.lean#L401) |
| 239 | 79 | [exercise239](../../RealAnalysis/IntegralApplications/Mechanics.lean#L403) |
| 240 | 79 | [exercise240](../../RealAnalysis/IntegralApplications/Mechanics.lean#L422) |
| 241 | 79 | [exercise241](../../RealAnalysis/IntegralApplications/Mechanics.lean#L425) |
| 242 | 79 | [exercise242](../../RealAnalysis/IntegralApplications/Mechanics.lean#L428) |
| 243 | 79 | [exercise243Section](../../RealAnalysis/IntegralApplications/Mechanics.lean#L434), [exercise243](../../RealAnalysis/IntegralApplications/Mechanics.lean#L439) |
| 244 | 80 | [exercise244](../../RealAnalysis/IntegralApplications/Mechanics.lean#L449) |
| 245 | 80 | [exercise245](../../RealAnalysis/IntegralApplications/Mechanics.lean#L460) |
| 246 | 80 | [exercise246](../../RealAnalysis/IntegralApplications/Mechanics.lean#L465) |
| 247 | 80 | [exercise247](../../RealAnalysis/IntegralApplications/Mechanics.lean#L477) |
| 248 | 80 | [exercise248](../../RealAnalysis/IntegralApplications/Mechanics.lean#L482) |
| 249 | 80 | [exercise249](../../RealAnalysis/IntegralApplications/Mechanics.lean#L485) |
| 250 | 80 | [exercise250](../../RealAnalysis/IntegralApplications/Mechanics.lean#L488) |
| 251 | 80 | [exercise251](../../RealAnalysis/IntegralApplications/Mechanics.lean#L491) |
| 252 | 80 | [exercise252](../../RealAnalysis/IntegralApplications/Mechanics.lean#L494) |
| 253 | 80 | [exercise253](../../RealAnalysis/IntegralApplications/Mechanics.lean#L498), [exercise253Printed](../../RealAnalysis/IntegralApplications/Mechanics.lean#L510) |
| 254 | 97 | [exercise254](../../RealAnalysis/IntegralApplications/Mechanics.lean#L577) |
| 255 | 97 | [exercise255](../../RealAnalysis/IntegralApplications/Mechanics.lean#L580) |
| 256 | 97 | [exercise256](../../RealAnalysis/IntegralApplications/Mechanics.lean#L583) |
| 257 | 97 | [exercise257](../../RealAnalysis/IntegralApplications/Mechanics.lean#L586) |
| 258 | 97 | [exercise258](../../RealAnalysis/IntegralApplications/Mechanics.lean#L589) |
| 259 | 97 | [exercise259](../../RealAnalysis/IntegralApplications/Mechanics.lean#L592) |
| 260 | 97 | [exercise260](../../RealAnalysis/IntegralApplications/Mechanics.lean#L870) |
| 261 | 97 | [exercise261](../../RealAnalysis/IntegralApplications/Mechanics.lean#L875) |
| 262 | 97 | [exercise262](../../RealAnalysis/IntegralApplications/Mechanics.lean#L883) |
| 263 | 97 | [exercise263](../../RealAnalysis/IntegralApplications/Mechanics.lean#L902) |
| 264 | 97 | [exercise264](../../RealAnalysis/IntegralApplications/Mechanics.lean#L907) |
| 265 | 97 | [exercise265](../../RealAnalysis/IntegralApplications/Mechanics.lean#L912) |
| 266 | 97 | [exercise266](../../RealAnalysis/IntegralApplications/Mechanics.lean#L921) |
| 267 | 97 | [exercise267](../../RealAnalysis/IntegralApplications/Mechanics.lean#L941) |
| 268 | 97 | [exercise268](../../RealAnalysis/IntegralApplications/Mechanics.lean#L956) |
| 269 | 97 | [exercise269](../../RealAnalysis/IntegralApplications/Mechanics.lean#L980) |
| 270 | 97 | [exercise270PlateArea](../../RealAnalysis/IntegralApplications/Mechanics.lean#L987), [exercise270PlateFirstX](../../RealAnalysis/IntegralApplications/Mechanics.lean#L996), [exercise270PlateFirstY](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1005), [exercise270Plate](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1014), [exercise270](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1022) |
| 271 | 97 | [exercise271](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1085) |
| 272 | 97 | [exercise272](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1099) |
| 273 | 97 | [exercise273](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1115) |
| 274 | 97 | [exercise274Area](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1131), [exercise274FirstX](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1140), [exercise274FirstY](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1149), [exercise274](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1158) |
| 275 | 97 | [exercise275Area](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1166), [exercise275FirstX](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1175), [exercise275FirstY](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1184), [exercise275](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1193) |
| 276 | 97 | [exercise276](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1220) |
| 277 | 97 | [exercise277](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1316), [exercise277Boundary](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1726) |
| 278 | 97 | [exercise278](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1325) |
| 279 | 97 | [exercise279Area](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1334), [exercise279FirstX](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1343), [exercise279FirstY](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1352), [exercise279](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1361), [exercise279Boundary](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1735) |
| 280 | 97 | [exercise280](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1539) |
| 281 | 97 | [exercise281](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1544) |
| 282 | 97 | [exercise282](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1549) |
| 283 | 97 | [exercise283](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1556) |
| 284 | 97 | [exercise284](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1568) |
| 285 | 98 | [exercise285](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1369) |
| 286 | 98 | [exercise286LeftArea](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1377), [exercise286LeftFirstX](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1386), [exercise286LeftFirstY](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1395), [exercise286Left](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1404), [exercise286RightArea](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1412), [exercise286RightFirstX](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1421), [exercise286RightFirstY](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1430), [exercise286Right](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1439), [exercise286](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1447) |
| 287 | 98 | [exercise287Area](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1454), [exercise287FirstX](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1463), [exercise287FirstY](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1472), [exercise287](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1481), [exercise287Boundary](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1761) |
| 288 | 98 | [exercise288](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1503) |
| 289 | 98 | [exercise289](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1510) |
| 290 | 98 | [exercise290](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1602), [exercise290Order](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1768) |
| 291 | 98 | [exercise291UnitArea](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1641), [exercise291UnitFirstX](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1650), [exercise291UnitFirstY](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1659), [exercise291Unit](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1668), [exercise291](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1676) |
| 292 | 98 | [exercise292](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1689) |
| 293 | 98 | [exercise293](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1706), [exercise293Radii](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1783) |
| 294 | 98 | [exercise294](../../RealAnalysis/IntegralApplications/Mechanics.lean#L1711) |
| 295 | 110 | [exercise295](../../RealAnalysis/IntegralApplications/Logarithms.lean#L209) |
| 296 | 110 | [exercise296](../../RealAnalysis/IntegralApplications/Logarithms.lean#L216) |
| 297 | 110 | [exercise297](../../RealAnalysis/IntegralApplications/Logarithms.lean#L222) |
| 298 | 110 | [exercise298](../../RealAnalysis/IntegralApplications/Logarithms.lean#L228) |
| 299 | 110 | [exercise299](../../RealAnalysis/IntegralApplications/Logarithms.lean#L234) |
| 300 | 110 | [exercise300](../../RealAnalysis/IntegralApplications/Logarithms.lean#L240) |
| 301 | 110 | [exercise301](../../RealAnalysis/IntegralApplications/Logarithms.lean#L246) |
| 302 | 110 | [exercise302](../../RealAnalysis/IntegralApplications/Logarithms.lean#L252) |
| 303 | 110 | [exercise303](../../RealAnalysis/IntegralApplications/Logarithms.lean#L258) |
| 304 | 110 | [exercise304](../../RealAnalysis/IntegralApplications/Logarithms.lean#L264) |
| 305 | 110 | [exercise305](../../RealAnalysis/IntegralApplications/Logarithms.lean#L270) |
| 306 | 110 | [exercise306](../../RealAnalysis/IntegralApplications/Logarithms.lean#L277) |
| 307 | 110 | [exercise307](../../RealAnalysis/IntegralApplications/Logarithms.lean#L284) |
| 308 | 110 | [exercise308](../../RealAnalysis/IntegralApplications/Logarithms.lean#L290) |
| 309 | 110 | [exercise309](../../RealAnalysis/IntegralApplications/Logarithms.lean#L296) |
| 310 | 110 | [exercise310Primitive](../../RealAnalysis/IntegralApplications/Logarithms.lean#L357), [exercise310](../../RealAnalysis/IntegralApplications/Logarithms.lean#L363) |
| 311 | 110 | [exercise311Primitive](../../RealAnalysis/IntegralApplications/Logarithms.lean#L380), [exercise311](../../RealAnalysis/IntegralApplications/Logarithms.lean#L386) |
| 312 | 110 | [exercise312Primitive](../../RealAnalysis/IntegralApplications/Logarithms.lean#L403), [exercise312](../../RealAnalysis/IntegralApplications/Logarithms.lean#L409) |
| 313 | 110 | [exercise313Primitive](../../RealAnalysis/IntegralApplications/Logarithms.lean#L426), [exercise313](../../RealAnalysis/IntegralApplications/Logarithms.lean#L432) |
| 314 | 110 | [exercise314](../../RealAnalysis/IntegralApplications/Logarithms.lean#L449) |
| 315 | 110 | [exercise315](../../RealAnalysis/IntegralApplications/Logarithms.lean#L454) |
| 316 | 110 | [exercise316](../../RealAnalysis/IntegralApplications/Logarithms.lean#L303) |
| 317 | 110 | [exercise317](../../RealAnalysis/IntegralApplications/Logarithms.lean#L459) |
| 318 | 110 | [exercise318](../../RealAnalysis/IntegralApplications/Logarithms.lean#L309) |
| 319 | 110 | [exercise319](../../RealAnalysis/IntegralApplications/Logarithms.lean#L315) |
| 320 | 110 | [exercise320](../../RealAnalysis/IntegralApplications/Logarithms.lean#L321) |
| 321 | 110 | [exercise321](../../RealAnalysis/IntegralApplications/Logarithms.lean#L327) |
| 322 | 110 | [exercise322](../../RealAnalysis/IntegralApplications/Logarithms.lean#L333) |
| 323 | 110 | [exercise323](../../RealAnalysis/IntegralApplications/Logarithms.lean#L485) |
| 324 | 110 | [exercise324](../../RealAnalysis/IntegralApplications/Logarithms.lean#L339) |
| 325 | 110 | [exercise325](../../RealAnalysis/IntegralApplications/Logarithms.lean#L491) |
| 326 | 110 | [exercise326](../../RealAnalysis/IntegralApplications/Logarithms.lean#L495) |
| 327 | 110 | [exercise327](../../RealAnalysis/IntegralApplications/Logarithms.lean#L500) |
| 328 | 110 | [exercise328](../../RealAnalysis/IntegralApplications/Logarithms.lean#L507) |
| 329 | 110 | [exercise329](../../RealAnalysis/IntegralApplications/Logarithms.lean#L345) |
| 330 | 111 | [exercise330](../../RealAnalysis/IntegralApplications/Logarithms.lean#L513) |
| 331 | 111 | [exercise331](../../RealAnalysis/IntegralApplications/Logarithms.lean#L522) |
| 332 | 111 | [exercise332](../../RealAnalysis/IntegralApplications/Logarithms.lean#L527) |
| 333 | 111 | [exercise333](../../RealAnalysis/IntegralApplications/Logarithms.lean#L536) |
| 334 | 111 | [exercise334](../../RealAnalysis/IntegralApplications/Logarithms.lean#L542) |
| 335 | 111 | [exercise335](../../RealAnalysis/IntegralApplications/Logarithms.lean#L556) |
| 336 | 111 | [exercise336](../../RealAnalysis/IntegralApplications/Logarithms.lean#L626) |
| 337 | 111 | [exercise337](../../RealAnalysis/IntegralApplications/Logarithms.lean#L564) |
| 338 | 111 | [exercise338](../../RealAnalysis/IntegralApplications/Logarithms.lean#L568) |
| 339 | 111 | [exercise339](../../RealAnalysis/IntegralApplications/Logarithms.lean#L631) |
| 340 | 111 | [exercise340](../../RealAnalysis/IntegralApplications/Logarithms.lean#L584) |
| 341 | 111 | [exercise341](../../RealAnalysis/IntegralApplications/Logarithms.lean#L639) |
| 342 | 111 | [exercise342](../../RealAnalysis/IntegralApplications/Logarithms.lean#L592) |
| 343 | 111 | [exercise343](../../RealAnalysis/IntegralApplications/Logarithms.lean#L595) |
| 344 | 111 | [exercise344](../../RealAnalysis/IntegralApplications/Logarithms.lean#L599) |
| 345 | 111 | [exercise345](../../RealAnalysis/IntegralApplications/Logarithms.lean#L613) |
| 346 | 111 | [exercise346](../../RealAnalysis/IntegralApplications/Logarithms.lean#L607) |
| 347 | 111 | [exercise347](../../RealAnalysis/IntegralApplications/Logarithms.lean#L351) |
| 348 | 121 | [exercise348](../../RealAnalysis/IntegralApplications/Growth.lean#L100), [exercise348Counterexample](../../RealAnalysis/IntegralApplications/Growth.lean#L104) |
| 349 | 121 | [exercise349](../../RealAnalysis/IntegralApplications/Growth.lean#L106) |
| 350 | 121 | [exercise350](../../RealAnalysis/IntegralApplications/Growth.lean#L112), [exercise350Room](../../RealAnalysis/IntegralApplications/Growth.lean#L251), [exercise350Cold](../../RealAnalysis/IntegralApplications/Growth.lean#L256) |
| 351 | 121 | [exercise351](../../RealAnalysis/IntegralApplications/Growth.lean#L118) |
| 352 | 121 | [exercise352](../../RealAnalysis/IntegralApplications/Growth.lean#L151) |
| 353 | 121 | [exercise353](../../RealAnalysis/IntegralApplications/Growth.lean#L158) |
| 354 | 121 | [exercise354](../../RealAnalysis/IntegralApplications/Growth.lean#L165) |
| 355 | 121 | [exercise355](../../RealAnalysis/IntegralApplications/Growth.lean#L172) |
| 356 | 121 | [exercise356](../../RealAnalysis/IntegralApplications/Growth.lean#L179) |
| 357 | 121 | [exercise357](../../RealAnalysis/IntegralApplications/Growth.lean#L266) |
| 358 | 121 | [exercise358](../../RealAnalysis/IntegralApplications/Growth.lean#L186) |
| 359 | 121 | [exercise359](../../RealAnalysis/IntegralApplications/Growth.lean#L193) |
| 360 | 121 | [exercise360](../../RealAnalysis/IntegralApplications/Growth.lean#L280) |
| 361 | 121 | [exercise361](../../RealAnalysis/IntegralApplications/Growth.lean#L288) |
| 362 | 121 | [exercise362](../../RealAnalysis/IntegralApplications/Growth.lean#L295) |
| 363 | 121 | [exercise363](../../RealAnalysis/IntegralApplications/Growth.lean#L304) |
| 364 | 121 | [exercise364Schedule](../../RealAnalysis/IntegralApplications/Growth.lean#L308), [exercise364](../../RealAnalysis/IntegralApplications/Growth.lean#L315) |
| 365 | 121 | [exercise365](../../RealAnalysis/IntegralApplications/Growth.lean#L328) |
| 366 | 121 | [exercise366](../../RealAnalysis/IntegralApplications/Growth.lean#L330) |
| 367 | 121 | [exercise367](../../RealAnalysis/IntegralApplications/Growth.lean#L338) |
| 368 | 121 | [exercise368](../../RealAnalysis/IntegralApplications/Growth.lean#L200), [exercise368Age](../../RealAnalysis/IntegralApplications/Growth.lean#L351) |
| 369 | 121 | [exercise369](../../RealAnalysis/IntegralApplications/Growth.lean#L207) |
| 370 | 122 | [exercise370](../../RealAnalysis/IntegralApplications/Growth.lean#L375) |
| 371 | 122 | [exercise371](../../RealAnalysis/IntegralApplications/Growth.lean#L378) |
| 372 | 122 | [exercise372](../../RealAnalysis/IntegralApplications/Growth.lean#L385) |
| 373 | 122 | [exercise373](../../RealAnalysis/IntegralApplications/Growth.lean#L214) |
| 374 | 122 | [exercise374](../../RealAnalysis/IntegralApplications/Growth.lean#L391) |
| 375 | 122 | [exercise375](../../RealAnalysis/IntegralApplications/Growth.lean#L394) |
| 376 | 122 | [exercise376](../../RealAnalysis/IntegralApplications/Growth.lean#L401) |
| 377 | 132 | [exercise377](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L46) |
| 378 | 132 | [exercise378](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L51) |
| 379 | 132 | [exercise379](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L54) |
| 380 | 132 | [exercise380](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L64) |
| 381 | 132 | [exercise381](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L67) |
| 382 | 132 | [exercise382](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L71) |
| 383 | 132 | [exercise383](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L75) |
| 384 | 132 | [exercise384](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L79) |
| 385 | 132 | [exercise385](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L141) |
| 386 | 132 | [exercise386](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L147) |
| 387 | 132 | [exercise387](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L153) |
| 388 | 132 | [exercise388](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L159) |
| 389 | 132 | [exercise389](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L165) |
| 390 | 132 | [exercise390](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L171) |
| 391 | 132 | [exercise391](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L178) |
| 392 | 132 | [exercise392](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L188) |
| 393 | 132 | [exercise393](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L196) |
| 394 | 132 | [exercise394](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L202) |
| 395 | 132 | [exercise395](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L208) |
| 396 | 132 | [exercise396](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L214) |
| 397 | 132 | [exercise397](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L221) |
| 398 | 132 | [exercise398](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L227) |
| 399 | 132 | [exercise399](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L234) |
| 400 | 132 | [exercise400](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L240) |
| 401 | 132 | [exercise401](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L246) |
| 402 | 132 | [exercise402](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L252) |
| 403 | 132 | [exercise403](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L258) |
| 404 | 132 | [exercise404](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L274) |
| 405 | 132 | [exercise405](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L372) |
| 406 | 132 | [exercise406](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L378) |
| 407 | 132 | [exercise407](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L384) |
| 408 | 132 | [exercise408](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L390) |
| 409 | 132 | [exercise409](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L396) |
| 410 | 132 | [exercise410](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L402) |
| 411 | 132 | [exercise411](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L406) |
| 412 | 132 | [exercise412](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L419) |
| 413 | 132 | [exercise413](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L411) |
| 414 | 133 | [exercise414](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L425) |
| 415 | 133 | [exercise415](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L264) |
| 416 | 133 | [exercise416](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L429) |
| 417 | 133 | [exercise417](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L432) |
| 418 | 133 | [exercise418](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L439) |
| 419 | 133 | [exercise419](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L447) |
| 420 | 133 | [exercise420](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L456) |
| 421 | 133 | [exercise421](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L469) |
| 422 | 133 | [exercise422](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L485) |
| 423 | 133 | [exercise423](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L491) |
| 424 | 133 | [exercise424](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L497) |
| 425 | 133 | [exercise425](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L522) |
| 426 | 133 | [exercise426](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L526) |
| 427 | 133 | [exercise427](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L541) |
| 428 | 133 | [exercise428](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L530) |
| 429 | 133 | [exercise429](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L281) |
| 430 | 133 | [exercise430](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L285) |
| 431 | 133 | [exercise431](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L289) |
| 432 | 133 | [exercise432](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L270) |
| 433 | 133 | [exercise433](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L299) |
| 434 | 133 | [exercise434](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L300) |
| 435 | 138 | [exercise435](../../RealAnalysis/IntegralApplications/Review.lean#L48) |
| 436 | 138 | [exercise436](../../RealAnalysis/IntegralApplications/Review.lean#L56) |
| 437 | 138 | [exercise437](../../RealAnalysis/IntegralApplications/Review.lean#L59) |
| 438 | 138 | [exercise438](../../RealAnalysis/IntegralApplications/Review.lean#L64) |
| 439 | 138 | [exercise439Primitive](../../RealAnalysis/IntegralApplications/Review.lean#L67), [exercise439](../../RealAnalysis/IntegralApplications/Review.lean#L73) |
| 440 | 138 | [exercise440Primitive](../../RealAnalysis/IntegralApplications/Review.lean#L90), [exercise440](../../RealAnalysis/IntegralApplications/Review.lean#L99) |
| 441 | 138 | [exercise441Primitive](../../RealAnalysis/IntegralApplications/Review.lean#L117), [exercise441](../../RealAnalysis/IntegralApplications/Review.lean#L123) |
| 442 | 138 | [exercise442Primitive](../../RealAnalysis/IntegralApplications/Review.lean#L140), [exercise442](../../RealAnalysis/IntegralApplications/Review.lean#L146) |
| 443 | 138 | [exercise443AreaPrimitive](../../RealAnalysis/IntegralApplications/Review.lean#L163), [exercise443Area](../../RealAnalysis/IntegralApplications/Review.lean#L169), [exercise443DisksPrimitive](../../RealAnalysis/IntegralApplications/Review.lean#L186), [exercise443Disks](../../RealAnalysis/IntegralApplications/Review.lean#L192), [exercise443ShellsPrimitive](../../RealAnalysis/IntegralApplications/Review.lean#L209), [exercise443Shells](../../RealAnalysis/IntegralApplications/Review.lean#L215) |
| 444 | 138 | [exercise444AreaPrimitive](../../RealAnalysis/IntegralApplications/Review.lean#L232), [exercise444Area](../../RealAnalysis/IntegralApplications/Review.lean#L238), [exercise444DisksPrimitive](../../RealAnalysis/IntegralApplications/Review.lean#L255), [exercise444Disks](../../RealAnalysis/IntegralApplications/Review.lean#L261), [exercise444ShellsPrimitive](../../RealAnalysis/IntegralApplications/Review.lean#L278), [exercise444Shells](../../RealAnalysis/IntegralApplications/Review.lean#L284), [exercise444Printed](../../RealAnalysis/IntegralApplications/Review.lean#L533) |
| 445 | 138 | [exercise445Crossings](../../RealAnalysis/IntegralApplications/Review.lean#L537), [exercise445Area](../../RealAnalysis/IntegralApplications/Review.lean#L559), [exercise445Washers](../../RealAnalysis/IntegralApplications/Review.lean#L565), [exercise445Shells](../../RealAnalysis/IntegralApplications/Review.lean#L571) |
| 446 | 138 | [exercise446DisksPrimitive](../../RealAnalysis/IntegralApplications/Review.lean#L301), [exercise446Disks](../../RealAnalysis/IntegralApplications/Review.lean#L307), [exercise446](../../RealAnalysis/IntegralApplications/Review.lean#L607) |
| 447 | 138 | [exercise447AreaPrimitive](../../RealAnalysis/IntegralApplications/Review.lean#L324), [exercise447Area](../../RealAnalysis/IntegralApplications/Review.lean#L330), [exercise447WashersPrimitive](../../RealAnalysis/IntegralApplications/Review.lean#L347), [exercise447Washers](../../RealAnalysis/IntegralApplications/Review.lean#L353), [exercise447ShellsPrimitive](../../RealAnalysis/IntegralApplications/Review.lean#L370), [exercise447Shells](../../RealAnalysis/IntegralApplications/Review.lean#L376) |
| 448 | 139 | [exercise448WashersPrimitive](../../RealAnalysis/IntegralApplications/Review.lean#L393), [exercise448Washers](../../RealAnalysis/IntegralApplications/Review.lean#L399), [exercise448Area](../../RealAnalysis/IntegralApplications/Review.lean#L612) |
| 449 | 139 | [exercise449RadialPrimitive](../../RealAnalysis/IntegralApplications/Review.lean#L416), [exercise449Radial](../../RealAnalysis/IntegralApplications/Review.lean#L422) |
| 450 | 139 | [exercise450](../../RealAnalysis/IntegralApplications/Review.lean#L621) |
| 451 | 139 | [exercise451MomentPrimitive](../../RealAnalysis/IntegralApplications/Review.lean#L439), [exercise451Moment](../../RealAnalysis/IntegralApplications/Review.lean#L445), [exercise451](../../RealAnalysis/IntegralApplications/Review.lean#L626) |
| 452 | 139 | [exercise452](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L545) |
| 453 | 139 | [exercise453Primitive](../../RealAnalysis/IntegralApplications/Review.lean#L633), [exercise453](../../RealAnalysis/IntegralApplications/Review.lean#L643) |
| 454 | 139 | [exercise454ShellsPrimitive](../../RealAnalysis/IntegralApplications/Review.lean#L462), [exercise454Shells](../../RealAnalysis/IntegralApplications/Review.lean#L468), [exercise454Surface](../../RealAnalysis/IntegralApplications/Review.lean#L649) |
| 455 | 139 | [exercise455VolumePrimitive](../../RealAnalysis/IntegralApplications/Review.lean#L485), [exercise455Volume](../../RealAnalysis/IntegralApplications/Review.lean#L491), [exercise455Surface](../../RealAnalysis/IntegralApplications/Review.lean#L654) |
| 456 | 139 | [exercise456Primitive](../../RealAnalysis/IntegralApplications/Review.lean#L508), [exercise456](../../RealAnalysis/IntegralApplications/Review.lean#L514) |
| 457 | 139 | [exercise457](../../RealAnalysis/IntegralApplications/Growth.lean#L261) |
| 458 | 139 | [exercise458](../../RealAnalysis/IntegralApplications/Growth.lean#L407) |
| 459 | 139 | [exercise459](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L559) |
| 460 | 139 | [exercise460](../../RealAnalysis/IntegralApplications/Hyperbolic.lean#L562) |
