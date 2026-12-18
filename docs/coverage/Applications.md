# Calculus Volume 1 · Chapter 4 · Applications of Derivatives

OpenStax, Calculus Volume 1, G. Strang and E. Herman. Page numbers refer to the supplied chapter extract, printed pages 341–506. SHA-256 36dd507d981a00200505f6ac6071246db99c061ba58924a52505b329e4ad9f50.

Numbering checks establish that each indexed item has a theorem. The Lean audit checks dependencies. Neither test establishes that each statement captures every subpart or that a drawing determines a unique function.

## Iteration tables and interpretation

The [root and stationary point table](Newton.csv) gives initial guesses, updates, residuals and rounded estimates. For 432 the requested value is outside the sine range. For 438–445 the residual is the first derivative. For 455–459 the second secant input is the initial value minus 0.1. Counts measure updates after initialization until the rounded iterate agrees with the target at three decimal places. At a multiple root, the residual alone can be misleading. The [numerical companion](../../RealAnalysis/iterations.py) compares results at two precisions. This is separate from Lean's proofs of selected exact iterates and root brackets.

The [logistic table](Logistic.csv) contains 100 updates and the starting point for each parameter choice. The cobweb diagrams are numerical experiments. Finite samples cannot prove chaos or asymptotic periodicity.

For 549 the side length changes at −0.25 m/s. In 552 no passenger-dependent costs are specified, so the objective is revenue, equivalent to profit under a fixed flight cost.

## Figures and scope

[Logistic cobwebs](ApplicationsCobweb.svg) follow the diagonal and the quadratic map for 100 updates. [Antiderivative plots](ApplicationsPrimitives.svg) use the component containing zero and the prescribed initial value. [Review sketches](ApplicationsReview.svg) use a positive rescaling of the derivative in 529 and a representative polynomial in 530. Regenerate these figures with `python3 application_plots.py` from RealAnalysis.

- Exercise 31 uses volumetric flow. Exercise 86 treats the thickness as the change in both dimensions.
- Graph readings, including 100–103, are explicit inputs or models. Their agreement with the printed artwork is a visual judgment.
- Several curve studies prove derivative equations or signs without enumerating every interval or root. Some optimization questions have bounds without a full classification of local and global extrema.
- Theorem 4.13 specializes the infinite case to a positive denominator derivative, denominator tending to positive infinity and finite derivative quotient limit. Exercises 364, 378 and 393 use a positive domain. Exercise 394 uses the left domain.

<!-- generated links -->

### Examples

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 2 | [example1](../../RealAnalysis/Applications/Rates.lean#L87) |
| 2 | 4 | [example2](../../RealAnalysis/Applications/Rates.lean#L97) |
| 3 | 5 | [example3](../../RealAnalysis/Applications/Rates.lean#L107) |
| 4 | 8 | [example4](../../RealAnalysis/Applications/Rates.lean#L113) |
| 5 | 15 | [example5](../../RealAnalysis/Applications/Rates.lean#L316) |
| 6 | 16 | [example6](../../RealAnalysis/Applications/Rates.lean#L330) |
| 7 | 17 | [example7](../../RealAnalysis/Applications/Rates.lean#L338), [example7Estimate](../../RealAnalysis/Applications/Rates.lean#L345) |
| 8 | 19 | [example8](../../RealAnalysis/Applications/Rates.lean#L353), [example8Values](../../RealAnalysis/Applications/Rates.lean#L360) |
| 9 | 20 | [example9](../../RealAnalysis/Applications/Rates.lean#L372) |
| 10 | 21 | [example10](../../RealAnalysis/Applications/Rates.lean#L382) |
| 11 | 22 | [example11](../../RealAnalysis/Applications/Rates.lean#L398) |
| 12 | 30 | [example12](../../RealAnalysis/Applications/Rates.lean#L680), [example12b](../../RealAnalysis/Applications/Rates.lean#L695), [example12c](../../RealAnalysis/Applications/Rates.lean#L703) |
| 13 | 33 | [example13](../../RealAnalysis/Applications/Rates.lean#L722), [example13b](../../RealAnalysis/Applications/Rates.lean#L726) |
| 14 | 40 | [example14](../../RealAnalysis/Applications/Shape.lean#L147), [example14B](../../RealAnalysis/Applications/Shape.lean#L152), [example14Roots](../../RealAnalysis/Applications/Shape.lean#L172) |
| 15 | 43 | [example15](../../RealAnalysis/Applications/Shape.lean#L181) |
| 16 | 44 | [example16](../../RealAnalysis/Applications/Shape.lean#L162), [example16Time](../../RealAnalysis/Applications/Shape.lean#L189) |
| 17 | 52 | [example17](../../RealAnalysis/Applications/Shape.lean#L569), [example17Second](../../RealAnalysis/Applications/Shape.lean#L574), [example17Turning1](../../RealAnalysis/Applications/Shape.lean#L2241), [example17Turning2](../../RealAnalysis/Applications/Shape.lean#L2256) |
| 18 | 54 | [example18](../../RealAnalysis/Applications/Shape.lean#L589), [example18Second](../../RealAnalysis/Applications/Shape.lean#L594), [example18Turning1](../../RealAnalysis/Applications/Shape.lean#L2301), [example18Turning2](../../RealAnalysis/Applications/Shape.lean#L2316) |
| 19 | 57 | [example19](../../RealAnalysis/Applications/Shape.lean#L599), [example19Second](../../RealAnalysis/Applications/Shape.lean#L604), [example19Inflection](../../RealAnalysis/Applications/Shape.lean#L638), [example19Turning1](../../RealAnalysis/Applications/Shape.lean#L2331), [example19Turning2](../../RealAnalysis/Applications/Shape.lean#L2346) |
| 20 | 60 | [example20](../../RealAnalysis/Applications/Shape.lean#L609), [example20Second](../../RealAnalysis/Applications/Shape.lean#L614), [example20Critical](../../RealAnalysis/Applications/Shape.lean#L647) |
| 21 | 69 | [example21](../../RealAnalysis/Applications/Shape.lean#L1262), [example21B](../../RealAnalysis/Applications/Shape.lean#L1268), [example21C](../../RealAnalysis/Applications/Shape.lean#L1280) |
| 22 | 74 | [example22](../../RealAnalysis/Applications/Shape.lean#L1291) |
| 23 | 75 | [example23](../../RealAnalysis/Applications/Shape.lean#L1302) |
| 24 | 77 | [example24](../../RealAnalysis/Applications/Shape.lean#L1322), [example24Left](../../RealAnalysis/Applications/Shape.lean#L1332), [example24B](../../RealAnalysis/Applications/Shape.lean#L1342), [example24BLeft](../../RealAnalysis/Applications/Shape.lean#L1352) |
| 25 | 78 | [example25](../../RealAnalysis/Applications/Shape.lean#L1387), [example25B](../../RealAnalysis/Applications/Shape.lean#L1394), [example25CResidual](../../RealAnalysis/Applications/Shape.lean#L1401), [example25C](../../RealAnalysis/Applications/Shape.lean#L1616) |
| 26 | 82 | [example26](../../RealAnalysis/Applications/Shape.lean#L1536), [example26Left](../../RealAnalysis/Applications/Shape.lean#L1546) |
| 27 | 85 | [example27](../../RealAnalysis/Applications/Shape.lean#L1644), [example27Left](../../RealAnalysis/Applications/Shape.lean#L1656) |
| 28 | 86 | [example28](../../RealAnalysis/Applications/Shape.lean#L1700), [example28Second](../../RealAnalysis/Applications/Shape.lean#L1705), [example28Turning1](../../RealAnalysis/Applications/Shape.lean#L2590), [example28Turning2](../../RealAnalysis/Applications/Shape.lean#L2606) |
| 29 | 88 | [example29Limit](../../RealAnalysis/Applications/Shape.lean#L1415), [example29](../../RealAnalysis/Applications/Shape.lean#L1720), [example29Second](../../RealAnalysis/Applications/Shape.lean#L1725) |
| 30 | 91 | [example30Asymptote](../../RealAnalysis/Applications/Shape.lean#L1682), [example30](../../RealAnalysis/Applications/Shape.lean#L1740), [example30Second](../../RealAnalysis/Applications/Shape.lean#L1745) |
| 31 | 93 | [example31](../../RealAnalysis/Applications/Shape.lean#L1686) |
| 32 | 99 | [example32](../../RealAnalysis/Applications/Optimization.lean#L52) |
| 33 | 101 | [example33](../../RealAnalysis/Applications/Optimization.lean#L81) |
| 34 | 103 | [example34](../../RealAnalysis/Applications/Optimization.lean#L109), [example34Attained](../../RealAnalysis/Applications/Optimization.lean#L1066) |
| 35 | 105 | [example35](../../RealAnalysis/Applications/Optimization.lean#L120) |
| 36 | 106 | [example36](../../RealAnalysis/Applications/Optimization.lean#L126) |
| 37 | 109 | [example37](../../RealAnalysis/Applications/Optimization.lean#L142), [example37Attained](../../RealAnalysis/Applications/Optimization.lean#L1082) |
| 38 | 116 | [example38](../../RealAnalysis/Applications/Optimization.lean#L561), [example38b](../../RealAnalysis/Applications/Optimization.lean#L564), [example38c](../../RealAnalysis/Applications/Optimization.lean#L585), [example38d](../../RealAnalysis/Applications/Optimization.lean#L589) |
| 39 | 118 | [example39](../../RealAnalysis/Applications/Optimization.lean#L598), [example39b](../../RealAnalysis/Applications/Optimization.lean#L611) |
| 40 | 119 | [example40](../../RealAnalysis/Applications/Optimization.lean#L630) |
| 41 | 120 | [example41](../../RealAnalysis/Applications/Optimization.lean#L608) |
| 42 | 121 | [example42](../../RealAnalysis/Applications/Optimization.lean#L647) |
| 43 | 123 | [example43](../../RealAnalysis/Applications/Optimization.lean#L675) |
| 44 | 123 | [example44](../../RealAnalysis/Applications/Optimization.lean#L691) |
| 45 | 126 | [example45](../../RealAnalysis/Applications/Optimization.lean#L704), [example45b](../../RealAnalysis/Applications/Optimization.lean#L707) |
| 46 | 134 | [example46](../../RealAnalysis/Applications/Newton.lean#L62), [example46Bracket](../../RealAnalysis/Applications/Newton.lean#L93) |
| 47 | 135 | [example47](../../RealAnalysis/Applications/Newton.lean#L75), [example47Bracket](../../RealAnalysis/Applications/Newton.lean#L98) |
| 48 | 137 | [example48](../../RealAnalysis/Applications/Newton.lean#L126) |
| 49 | 138 | [example49](../../RealAnalysis/Applications/Newton.lean#L142) |
| 50 | 146 | [example50A](../../RealAnalysis/Applications/Antiderivatives.lean#L65), [example50B](../../RealAnalysis/Applications/Antiderivatives.lean#L71), [example50C](../../RealAnalysis/Applications/Antiderivatives.lean#L77), [example50D](../../RealAnalysis/Applications/Antiderivatives.lean#L83) |
| 51 | 150 | [example51A](../../RealAnalysis/Applications/Antiderivatives.lean#L95), [example51B](../../RealAnalysis/Applications/Antiderivatives.lean#L101) |
| 52 | 151 | [example52A](../../RealAnalysis/Applications/Antiderivatives.lean#L113), [example52C](../../RealAnalysis/Applications/Antiderivatives.lean#L119), [example52D](../../RealAnalysis/Applications/Antiderivatives.lean#L125), [example52B](../../RealAnalysis/Applications/Antiderivatives.lean#L365) |
| 53 | 154 | [example53](../../RealAnalysis/Applications/Antiderivatives.lean#L137) |
| 54 | 155 | [example54](../../RealAnalysis/Applications/Antiderivatives.lean#L554) |

### Checkpoints

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 3 | [checkpoint1](../../RealAnalysis/Applications/Rates.lean#L92) |
| 2 | 5 | [checkpoint2](../../RealAnalysis/Applications/Rates.lean#L102) |
| 3 | 8 | [checkpoint3](../../RealAnalysis/Applications/Rates.lean#L110) |
| 4 | 9 | [checkpoint4](../../RealAnalysis/Applications/Rates.lean#L118) |
| 5 | 16 | [checkpoint5](../../RealAnalysis/Applications/Rates.lean#L322) |
| 6 | 17 | [checkpoint6](../../RealAnalysis/Applications/Rates.lean#L334) |
| 7 | 18 | [checkpoint7](../../RealAnalysis/Applications/Rates.lean#L349) |
| 8 | 19 | [checkpoint8](../../RealAnalysis/Applications/Rates.lean#L365) |
| 9 | 20 | [checkpoint9](../../RealAnalysis/Applications/Rates.lean#L377) |
| 10 | 22 | [checkpoint10](../../RealAnalysis/Applications/Rates.lean#L387) |
| 11 | 23 | [checkpoint11](../../RealAnalysis/Applications/Rates.lean#L403) |
| 12 | 32 | [checkpoint12](../../RealAnalysis/Applications/Rates.lean#L713) |
| 13 | 35 | [checkpoint13](../../RealAnalysis/Applications/Rates.lean#L742) |
| 14 | 41 | [checkpoint14](../../RealAnalysis/Applications/Shape.lean#L157) |
| 15 | 45 | [checkpoint15](../../RealAnalysis/Applications/Shape.lean#L167), [checkpoint15Time](../../RealAnalysis/Applications/Shape.lean#L195) |
| 16 | 54 | [checkpoint16](../../RealAnalysis/Applications/Shape.lean#L579), [checkpoint16Second](../../RealAnalysis/Applications/Shape.lean#L584), [checkpoint16Turning1](../../RealAnalysis/Applications/Shape.lean#L2271), [checkpoint16Turning2](../../RealAnalysis/Applications/Shape.lean#L2286) |
| 17 | 55 | [checkpoint17](../../RealAnalysis/Applications/Shape.lean#L629) |
| 18 | 58 | [checkpoint18](../../RealAnalysis/Applications/Shape.lean#L643) |
| 19 | 62 | [checkpoint19](../../RealAnalysis/Applications/Shape.lean#L619), [checkpoint19Second](../../RealAnalysis/Applications/Shape.lean#L624), [checkpoint19Test](../../RealAnalysis/Applications/Shape.lean#L651), [checkpoint19Turning1](../../RealAnalysis/Applications/Shape.lean#L2362), [checkpoint19Turning2](../../RealAnalysis/Applications/Shape.lean#L2377) |
| 20 | 72 | [checkpoint20](../../RealAnalysis/Applications/Shape.lean#L1285) |
| 21 | 74 | [checkpoint21](../../RealAnalysis/Applications/Shape.lean#L1296) |
| 22 | 75 | [checkpoint22](../../RealAnalysis/Applications/Shape.lean#L1312) |
| 23 | 77 | [checkpoint23](../../RealAnalysis/Applications/Shape.lean#L1362) |
| 24 | 81 | [checkpoint24](../../RealAnalysis/Applications/Shape.lean#L1408) |
| 25 | 83 | [checkpoint25](../../RealAnalysis/Applications/Shape.lean#L1556) |
| 26 | 85 | [checkpoint26](../../RealAnalysis/Applications/Shape.lean#L1662), [checkpoint26Left](../../RealAnalysis/Applications/Shape.lean#L1674) |
| 27 | 88 | [checkpoint27](../../RealAnalysis/Applications/Shape.lean#L1710), [checkpoint27Second](../../RealAnalysis/Applications/Shape.lean#L1715), [checkpoint27Turning1](../../RealAnalysis/Applications/Shape.lean#L2621) |
| 28 | 91 | [checkpoint28Limit](../../RealAnalysis/Applications/Shape.lean#L1422), [checkpoint28](../../RealAnalysis/Applications/Shape.lean#L1730), [checkpoint28Second](../../RealAnalysis/Applications/Shape.lean#L1735) |
| 29 | 93 | [checkpoint29Residual](../../RealAnalysis/Applications/Shape.lean#L1429), [checkpoint29](../../RealAnalysis/Applications/Shape.lean#L1621) |
| 30 | 95 | [checkpoint30](../../RealAnalysis/Applications/Shape.lean#L1690) |
| 31 | 101 | [checkpoint31](../../RealAnalysis/Applications/Optimization.lean#L64) |
| 32 | 103 | [checkpoint32](../../RealAnalysis/Applications/Optimization.lean#L91) |
| 33 | 105 | [checkpoint33](../../RealAnalysis/Applications/Optimization.lean#L116) |
| 34 | 106 | [checkpoint34](../../RealAnalysis/Applications/Optimization.lean#L123) |
| 35 | 108 | [checkpoint35](../../RealAnalysis/Applications/Optimization.lean#L131) |
| 36 | 110 | [checkpoint36](../../RealAnalysis/Applications/Optimization.lean#L146) |
| 37 | 117 | [checkpoint37](../../RealAnalysis/Applications/Optimization.lean#L595) |
| 38 | 119 | [checkpoint38](../../RealAnalysis/Applications/Optimization.lean#L623) |
| 39 | 119 | [checkpoint39](../../RealAnalysis/Applications/Optimization.lean#L639) |
| 40 | 121 | [checkpoint40](../../RealAnalysis/Applications/Optimization.lean#L644) |
| 41 | 122 | [checkpoint41](../../RealAnalysis/Applications/Optimization.lean#L664) |
| 42 | 123 | [checkpoint42](../../RealAnalysis/Applications/Optimization.lean#L678) |
| 43 | 124 | [checkpoint43](../../RealAnalysis/Applications/Optimization.lean#L700) |
| 44 | 128 | [checkpoint44](../../RealAnalysis/Applications/Optimization.lean#L710) |
| 45 | 135 | [checkpoint45](../../RealAnalysis/Applications/Newton.lean#L70) |
| 46 | 136 | [checkpoint46](../../RealAnalysis/Applications/Newton.lean#L83) |
| 47 | 138 | [checkpoint47](../../RealAnalysis/Applications/Newton.lean#L88) |
| 48 | 140 | [checkpoint48](../../RealAnalysis/Applications/Newton.lean#L151) |
| 49 | 147 | [checkpoint49](../../RealAnalysis/Applications/Antiderivatives.lean#L89) |
| 50 | 151 | [checkpoint50](../../RealAnalysis/Applications/Antiderivatives.lean#L107) |
| 51 | 153 | [checkpoint51](../../RealAnalysis/Applications/Antiderivatives.lean#L131) |
| 52 | 154 | [checkpoint52](../../RealAnalysis/Applications/Antiderivatives.lean#L143) |
| 53 | 156 | [checkpoint53](../../RealAnalysis/Applications/Antiderivatives.lean#L557) |

### Laws

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 27 | [law1](../../RealAnalysis/Applications/Rates.lean#L661) |
| 2 | 29 | [law2](../../RealAnalysis/Applications/Rates.lean#L667) |
| 3 | 32 | [law3](../../RealAnalysis/Applications/Rates.lean#L670) |
| 4 | 39 | [law4](../../RealAnalysis/Applications/Shape.lean#L69) |
| 5 | 42 | [law5](../../RealAnalysis/Applications/Shape.lean#L73) |
| 6 | 46 | [law6](../../RealAnalysis/Applications/Shape.lean#L78) |
| 7 | 46 | [law7](../../RealAnalysis/Applications/Shape.lean#L85) |
| 8 | 47 | [law8](../../RealAnalysis/Applications/Shape.lean#L93) |
| 9 | 52 | [law9](../../RealAnalysis/Applications/Shape.lean#L98), [law9Min](../../RealAnalysis/Applications/Shape.lean#L109) |
| 10 | 56 | [law10](../../RealAnalysis/Applications/Shape.lean#L120) |
| 11 | 60 | [law11](../../RealAnalysis/Applications/Shape.lean#L125) |
| 12 | 115 | [law12](../../RealAnalysis/Applications/Optimization.lean#L451) |
| 13 | 117 | [law13](../../RealAnalysis/Applications/Optimization.lean#L490) |
| 14 | 146 | [law14](../../RealAnalysis/Applications/Antiderivatives.lean#L41), [law14Add](../../RealAnalysis/Applications/Antiderivatives.lean#L51) |
| 15 | 148 | [law15](../../RealAnalysis/Applications/Antiderivatives.lean#L54) |
| 16 | 151 | [law16](../../RealAnalysis/Applications/Antiderivatives.lean#L60) |

### Project steps

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 142 | [project1](../../RealAnalysis/Applications/Newton.lean#L170) |
| 2 | 142 | [project2](../../RealAnalysis/Applications/Newton.lean#L184) |
| 3 | 142 | [project3](../../RealAnalysis/Applications/Newton.lean#L191) |
| 4 | 142 | [project4](../../RealAnalysis/Applications/Newton.lean#L195) |
| 5 | 142 | [project5](../../RealAnalysis/Applications/Newton.lean#L200) |

### Exercises

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 10 | [exercise1](../../RealAnalysis/Applications/Rates.lean#L123) |
| 2 | 10 | [exercise2](../../RealAnalysis/Applications/Rates.lean#L126) |
| 3 | 10 | [exercise3](../../RealAnalysis/Applications/Rates.lean#L130) |
| 4 | 10 | [exercise4](../../RealAnalysis/Applications/Rates.lean#L134) |
| 5 | 10 | [exercise5](../../RealAnalysis/Applications/Rates.lean#L139) |
| 6 | 10 | [exercise6](../../RealAnalysis/Applications/Rates.lean#L142) |
| 7 | 10 | [exercise7](../../RealAnalysis/Applications/Rates.lean#L145) |
| 8 | 10 | [exercise8](../../RealAnalysis/Applications/Rates.lean#L150) |
| 9 | 10 | [exercise9](../../RealAnalysis/Applications/Rates.lean#L155) |
| 10 | 10 | [exercise10](../../RealAnalysis/Applications/Rates.lean#L160) |
| 11 | 10 | [exercise11](../../RealAnalysis/Applications/Rates.lean#L163) |
| 12 | 11 | [exercise12](../../RealAnalysis/Applications/Rates.lean#L166) |
| 13 | 11 | [exercise13](../../RealAnalysis/Applications/Rates.lean#L169) |
| 14 | 11 | [exercise14](../../RealAnalysis/Applications/Rates.lean#L172) |
| 15 | 11 | [exercise15](../../RealAnalysis/Applications/Rates.lean#L178) |
| 16 | 11 | [exercise16](../../RealAnalysis/Applications/Rates.lean#L181) |
| 17 | 11 | [exercise17](../../RealAnalysis/Applications/Rates.lean#L184) |
| 18 | 11 | [exercise18](../../RealAnalysis/Applications/Rates.lean#L188) |
| 19 | 11 | [exercise19](../../RealAnalysis/Applications/Rates.lean#L192) |
| 20 | 11 | [exercise20](../../RealAnalysis/Applications/Rates.lean#L196) |
| 21 | 11 | [exercise21](../../RealAnalysis/Applications/Rates.lean#L200) |
| 22 | 11 | [exercise22](../../RealAnalysis/Applications/Rates.lean#L206) |
| 23 | 11 | [exercise23](../../RealAnalysis/Applications/Rates.lean#L209) |
| 24 | 11 | [exercise24](../../RealAnalysis/Applications/Rates.lean#L213) |
| 25 | 11 | [exercise25](../../RealAnalysis/Applications/Rates.lean#L216) |
| 26 | 11 | [exercise26](../../RealAnalysis/Applications/Rates.lean#L221) |
| 27 | 11 | [exercise27](../../RealAnalysis/Applications/Rates.lean#L226) |
| 28 | 11 | [exercise28](../../RealAnalysis/Applications/Rates.lean#L230) |
| 29 | 11 | [exercise29](../../RealAnalysis/Applications/Rates.lean#L234) |
| 30 | 11 | [exercise30](../../RealAnalysis/Applications/Rates.lean#L237) |
| 31 | 12 | [exercise31](../../RealAnalysis/Applications/Rates.lean#L241) |
| 32 | 12 | [exercise32](../../RealAnalysis/Applications/Rates.lean#L245) |
| 33 | 12 | [exercise33](../../RealAnalysis/Applications/Rates.lean#L250) |
| 34 | 12 | [exercise34](../../RealAnalysis/Applications/Rates.lean#L255) |
| 35 | 12 | [exercise35](../../RealAnalysis/Applications/Rates.lean#L259) |
| 36 | 12 | [exercise36](../../RealAnalysis/Applications/Rates.lean#L264) |
| 37 | 12 | [exercise37](../../RealAnalysis/Applications/Rates.lean#L268) |
| 38 | 12 | [exercise38](../../RealAnalysis/Applications/Rates.lean#L271) |
| 39 | 12 | [exercise39](../../RealAnalysis/Applications/Rates.lean#L274) |
| 40 | 12 | [exercise40](../../RealAnalysis/Applications/Rates.lean#L278) |
| 41 | 12 | [exercise41](../../RealAnalysis/Applications/Rates.lean#L282) |
| 42 | 13 | [exercise42](../../RealAnalysis/Applications/Rates.lean#L285) |
| 43 | 13 | [exercise43](../../RealAnalysis/Applications/Rates.lean#L291) |
| 44 | 13 | [exercise44](../../RealAnalysis/Applications/Rates.lean#L297) |
| 45 | 13 | [exercise45](../../RealAnalysis/Applications/Rates.lean#L300) |
| 46 | 24 | [exercise46](../../RealAnalysis/Applications/Rates.lean#L408) |
| 47 | 24 | [exercise47](../../RealAnalysis/Applications/Rates.lean#L412) |
| 48 | 24 | [exercise48](../../RealAnalysis/Applications/Rates.lean#L422) |
| 49 | 24 | [exercise49](../../RealAnalysis/Applications/Rates.lean#L429) |
| 50 | 24 | [exercise50](../../RealAnalysis/Applications/Rates.lean#L439) |
| 51 | 24 | [exercise51](../../RealAnalysis/Applications/Rates.lean#L443) |
| 52 | 24 | [exercise52](../../RealAnalysis/Applications/Rates.lean#L447) |
| 53 | 24 | [exercise53](../../RealAnalysis/Applications/Rates.lean#L452) |
| 54 | 24 | [exercise54](../../RealAnalysis/Applications/Rates.lean#L456) |
| 55 | 24 | [exercise55](../../RealAnalysis/Applications/Rates.lean#L460) |
| 56 | 24 | [exercise56](../../RealAnalysis/Applications/Rates.lean#L464) |
| 57 | 24 | [exercise57](../../RealAnalysis/Applications/Rates.lean#L468) |
| 58 | 24 | [exercise58](../../RealAnalysis/Applications/Rates.lean#L472) |
| 59 | 24 | [exercise59](../../RealAnalysis/Applications/Rates.lean#L476) |
| 60 | 24 | [exercise60](../../RealAnalysis/Applications/Rates.lean#L482) |
| 61 | 24 | [exercise61](../../RealAnalysis/Applications/Rates.lean#L486) |
| 62 | 24 | [exercise62](../../RealAnalysis/Applications/Rates.lean#L490) |
| 63 | 24 | [exercise63](../../RealAnalysis/Applications/Rates.lean#L494) |
| 64 | 24 | [exercise64](../../RealAnalysis/Applications/Rates.lean#L498) |
| 65 | 24 | [exercise65](../../RealAnalysis/Applications/Rates.lean#L501) |
| 66 | 24 | [exercise66](../../RealAnalysis/Applications/Rates.lean#L505) |
| 67 | 24 | [exercise67](../../RealAnalysis/Applications/Rates.lean#L509) |
| 68 | 24 | [exercise68](../../RealAnalysis/Applications/Rates.lean#L517) |
| 69 | 24 | [exercise69](../../RealAnalysis/Applications/Rates.lean#L524) |
| 70 | 24 | [exercise70](../../RealAnalysis/Applications/Rates.lean#L531) |
| 71 | 24 | [exercise71](../../RealAnalysis/Applications/Rates.lean#L538) |
| 72 | 24 | [exercise72](../../RealAnalysis/Applications/Rates.lean#L545), [exercise72Value](../../RealAnalysis/Applications/Rates.lean#L552) |
| 73 | 24 | [exercise73](../../RealAnalysis/Applications/Rates.lean#L556), [exercise73Value](../../RealAnalysis/Applications/Rates.lean#L563) |
| 74 | 24 | [exercise74](../../RealAnalysis/Applications/Rates.lean#L567), [exercise74Value](../../RealAnalysis/Applications/Rates.lean#L574) |
| 75 | 24 | [exercise75](../../RealAnalysis/Applications/Rates.lean#L578), [exercise75Value](../../RealAnalysis/Applications/Rates.lean#L585) |
| 76 | 24 | [exercise76](../../RealAnalysis/Applications/Rates.lean#L589), [exercise76Value](../../RealAnalysis/Applications/Rates.lean#L596) |
| 77 | 24 | [exercise77](../../RealAnalysis/Applications/Rates.lean#L600), [exercise77Value](../../RealAnalysis/Applications/Rates.lean#L607) |
| 78 | 24 | [exercise78](../../RealAnalysis/Applications/Rates.lean#L611) |
| 79 | 24 | [exercise79](../../RealAnalysis/Applications/Rates.lean#L615) |
| 80 | 24 | [exercise80](../../RealAnalysis/Applications/Rates.lean#L619) |
| 81 | 25 | [exercise81](../../RealAnalysis/Applications/Rates.lean#L623) |
| 82 | 25 | [exercise82](../../RealAnalysis/Applications/Rates.lean#L626) |
| 83 | 25 | [exercise83](../../RealAnalysis/Applications/Rates.lean#L630) |
| 84 | 25 | [exercise84](../../RealAnalysis/Applications/Rates.lean#L634) |
| 85 | 25 | [exercise85](../../RealAnalysis/Applications/Rates.lean#L638) |
| 86 | 25 | [exercise86](../../RealAnalysis/Applications/Rates.lean#L642) |
| 87 | 25 | [exercise87](../../RealAnalysis/Applications/Rates.lean#L647) |
| 88 | 25 | [exercise88](../../RealAnalysis/Applications/Rates.lean#L651) |
| 89 | 25 | [exercise89](../../RealAnalysis/Applications/Rates.lean#L655) |
| 90 | 36 | [exercise90](../../RealAnalysis/Applications/Rates.lean#L746) |
| 91 | 36 | [exercise91](../../RealAnalysis/Applications/Rates.lean#L755) |
| 92 | 36 | [exercise92](../../RealAnalysis/Applications/Rates.lean#L759) |
| 93 | 36 | [exercise93](../../RealAnalysis/Applications/Rates.lean#L764) |
| 94 | 36 | [exercise94](../../RealAnalysis/Applications/Rates.lean#L774) |
| 95 | 36 | [exercise95](../../RealAnalysis/Applications/Rates.lean#L781) |
| 96 | 36 | [exercise96](../../RealAnalysis/Applications/Rates.lean#L801) |
| 97 | 36 | [exercise97](../../RealAnalysis/Applications/Rates.lean#L836) |
| 98 | 36 | [exercise98](../../RealAnalysis/Applications/Rates.lean#L840) |
| 99 | 36 | [exercise99](../../RealAnalysis/Applications/Rates.lean#L843) |
| 100 | 36 | [exercise100](../../RealAnalysis/Applications/Rates.lean#L859) |
| 101 | 36 | [exercise101](../../RealAnalysis/Applications/Rates.lean#L866) |
| 102 | 36 | [exercise102](../../RealAnalysis/Applications/Rates.lean#L874) |
| 103 | 36 | [exercise103](../../RealAnalysis/Applications/Rates.lean#L882) |
| 104 | 37 | [exercise104](../../RealAnalysis/Applications/Rates.lean#L895) |
| 105 | 37 | [exercise105](../../RealAnalysis/Applications/Rates.lean#L902) |
| 106 | 37 | [exercise106](../../RealAnalysis/Applications/Rates.lean#L908), [exercise106Stationary](../../RealAnalysis/Applications/Rates.lean#L926) |
| 107 | 37 | [exercise107](../../RealAnalysis/Applications/Rates.lean#L938) |
| 108 | 37 | [exercise108](../../RealAnalysis/Applications/Rates.lean#L948) |
| 109 | 37 | [exercise109](../../RealAnalysis/Applications/Rates.lean#L959) |
| 110 | 37 | [exercise110](../../RealAnalysis/Applications/Rates.lean#L974) |
| 111 | 37 | [exercise111](../../RealAnalysis/Applications/Rates.lean#L982) |
| 112 | 37 | [exercise112](../../RealAnalysis/Applications/Rates.lean#L990) |
| 113 | 37 | [exercise113](../../RealAnalysis/Applications/Rates.lean#L998) |
| 114 | 37 | [exercise114](../../RealAnalysis/Applications/Rates.lean#L1007) |
| 115 | 37 | [exercise115](../../RealAnalysis/Applications/Rates.lean#L1019) |
| 116 | 37 | [exercise116](../../RealAnalysis/Applications/Rates.lean#L1028) |
| 117 | 37 | [exercise117](../../RealAnalysis/Applications/Rates.lean#L1036) |
| 118 | 37 | [exercise118](../../RealAnalysis/Applications/Rates.lean#L1045) |
| 119 | 37 | [exercise119](../../RealAnalysis/Applications/Rates.lean#L1048) |
| 120 | 37 | [exercise120](../../RealAnalysis/Applications/Rates.lean#L1051) |
| 121 | 37 | [exercise121](../../RealAnalysis/Applications/Rates.lean#L1060) |
| 122 | 37 | [exercise122](../../RealAnalysis/Applications/Rates.lean#L1069) |
| 123 | 37 | [exercise123](../../RealAnalysis/Applications/Rates.lean#L1072) |
| 124 | 37 | [exercise124](../../RealAnalysis/Applications/Rates.lean#L1077) |
| 125 | 37 | [exercise125](../../RealAnalysis/Applications/Rates.lean#L1081) |
| 126 | 37 | [exercise126](../../RealAnalysis/Applications/Rates.lean#L1085), [exercise126Lower](../../RealAnalysis/Applications/Rates.lean#L1218), [exercise126Attainment](../../RealAnalysis/Applications/Rates.lean#L1225) |
| 127 | 37 | [exercise127](../../RealAnalysis/Applications/Rates.lean#L1095), [exercise127Lower](../../RealAnalysis/Applications/Rates.lean#L1237) |
| 128 | 37 | [exercise128](../../RealAnalysis/Applications/Rates.lean#L1100), [exercise128Lower](../../RealAnalysis/Applications/Rates.lean#L1246) |
| 129 | 37 | [exercise129](../../RealAnalysis/Applications/Rates.lean#L1112) |
| 130 | 37 | [exercise130](../../RealAnalysis/Applications/Rates.lean#L1117), [exercise130Extrema](../../RealAnalysis/Applications/Rates.lean#L1259) |
| 131 | 37 | [exercise131](../../RealAnalysis/Applications/Rates.lean#L1122), [exercise131Extrema](../../RealAnalysis/Applications/Rates.lean#L1267) |
| 132 | 37 | [exercise132](../../RealAnalysis/Applications/Rates.lean#L1128), [exercise132Extrema](../../RealAnalysis/Applications/Rates.lean#L1279) |
| 133 | 37 | [exercise133](../../RealAnalysis/Applications/Rates.lean#L1134), [exercise133Attainment](../../RealAnalysis/Applications/Rates.lean#L1291) |
| 134 | 37 | [exercise134](../../RealAnalysis/Applications/Rates.lean#L1140) |
| 135 | 37 | [exercise135](../../RealAnalysis/Applications/Rates.lean#L1144) |
| 136 | 37 | [exercise136](../../RealAnalysis/Applications/Rates.lean#L1148) |
| 137 | 37 | [exercise137](../../RealAnalysis/Applications/Rates.lean#L1153), [exercise137Extrema](../../RealAnalysis/Applications/Rates.lean#L1302) |
| 138 | 37 | [exercise138](../../RealAnalysis/Applications/Rates.lean#L1157) |
| 139 | 37 | [exercise139](../../RealAnalysis/Applications/Rates.lean#L1161) |
| 140 | 37 | [exercise140](../../RealAnalysis/Applications/Rates.lean#L1166) |
| 141 | 38 | [exercise141](../../RealAnalysis/Applications/Rates.lean#L1169) |
| 142 | 38 | [exercise142](../../RealAnalysis/Applications/Rates.lean#L1174) |
| 143 | 38 | [exercise143](../../RealAnalysis/Applications/Rates.lean#L1184) |
| 144 | 38 | [exercise144](../../RealAnalysis/Applications/Rates.lean#L1192) |
| 145 | 38 | [exercise145](../../RealAnalysis/Applications/Rates.lean#L1197) |
| 146 | 38 | [exercise146](../../RealAnalysis/Applications/Rates.lean#L1202) |
| 147 | 38 | [exercise147](../../RealAnalysis/Applications/Rates.lean#L1207) |
| 148 | 48 | [exercise148](../../RealAnalysis/Applications/Shape.lean#L212) |
| 149 | 48 | [exercise149](../../RealAnalysis/Applications/Shape.lean#L222) |
| 150 | 48 | [exercise150](../../RealAnalysis/Applications/Shape.lean#L225) |
| 151 | 48 | [exercise151](../../RealAnalysis/Applications/Shape.lean#L229) |
| 152 | 48 | [exercise152](../../RealAnalysis/Applications/Shape.lean#L239) |
| 153 | 48 | [exercise153](../../RealAnalysis/Applications/Shape.lean#L244) |
| 154 | 48 | [exercise154](../../RealAnalysis/Applications/Shape.lean#L251) |
| 155 | 48 | [exercise155](../../RealAnalysis/Applications/Shape.lean#L258) |
| 156 | 48 | [exercise156](../../RealAnalysis/Applications/Shape.lean#L265) |
| 157 | 48 | [exercise157](../../RealAnalysis/Applications/Shape.lean#L271), [exercise157Slope](../../RealAnalysis/Applications/Shape.lean#L316) |
| 158 | 48 | [exercise158](../../RealAnalysis/Applications/Shape.lean#L321) |
| 159 | 48 | [exercise159](../../RealAnalysis/Applications/Shape.lean#L276) |
| 160 | 48 | [exercise160](../../RealAnalysis/Applications/Shape.lean#L281) |
| 161 | 48 | [exercise161](../../RealAnalysis/Applications/Shape.lean#L286), [exercise161Slope](../../RealAnalysis/Applications/Shape.lean#L326) |
| 162 | 48 | [exercise162](../../RealAnalysis/Applications/Shape.lean#L291), [exercise162Roots](../../RealAnalysis/Applications/Shape.lean#L331) |
| 163 | 48 | [exercise163](../../RealAnalysis/Applications/Shape.lean#L296) |
| 164 | 48 | [exercise164](../../RealAnalysis/Applications/Shape.lean#L301), [exercise164Slope](../../RealAnalysis/Applications/Shape.lean#L338) |
| 165 | 48 | [exercise165](../../RealAnalysis/Applications/Shape.lean#L306), [exercise165Slope](../../RealAnalysis/Applications/Shape.lean#L343) |
| 166 | 48 | [exercise166](../../RealAnalysis/Applications/Shape.lean#L311), [exercise166Slope](../../RealAnalysis/Applications/Shape.lean#L348) |
| 167 | 48 | [exercise167](../../RealAnalysis/Applications/Shape.lean#L353) |
| 168 | 48 | [exercise168](../../RealAnalysis/Applications/Shape.lean#L368), [exercise168Slope](../../RealAnalysis/Applications/Shape.lean#L373) |
| 169 | 48 | [exercise169](../../RealAnalysis/Applications/Shape.lean#L378) |
| 170 | 48 | [exercise170](../../RealAnalysis/Applications/Shape.lean#L385) |
| 171 | 48 | [exercise171](../../RealAnalysis/Applications/Shape.lean#L402) |
| 172 | 48 | [exercise172](../../RealAnalysis/Applications/Shape.lean#L405) |
| 173 | 48 | [exercise173](../../RealAnalysis/Applications/Shape.lean#L407) |
| 174 | 48 | [exercise174](../../RealAnalysis/Applications/Shape.lean#L412) |
| 175 | 48 | [exercise175](../../RealAnalysis/Applications/Shape.lean#L418) |
| 176 | 48 | [exercise176](../../RealAnalysis/Applications/Shape.lean#L424) |
| 177 | 48 | [exercise177](../../RealAnalysis/Applications/Shape.lean#L429) |
| 178 | 48 | [exercise178](../../RealAnalysis/Applications/Shape.lean#L432) |
| 179 | 48 | [exercise179](../../RealAnalysis/Applications/Shape.lean#L440) |
| 180 | 48 | [exercise180](../../RealAnalysis/Applications/Shape.lean#L445) |
| 181 | 49 | [exercise181](../../RealAnalysis/Applications/Shape.lean#L450) |
| 182 | 49 | [exercise182](../../RealAnalysis/Applications/Shape.lean#L456) |
| 183 | 49 | [exercise183](../../RealAnalysis/Applications/Shape.lean#L466) |
| 184 | 49 | [exercise184](../../RealAnalysis/Applications/Shape.lean#L477) |
| 185 | 49 | [exercise185](../../RealAnalysis/Applications/Shape.lean#L488) |
| 186 | 49 | [exercise186](../../RealAnalysis/Applications/Shape.lean#L493) |
| 187 | 49 | [exercise187](../../RealAnalysis/Applications/Shape.lean#L498) |
| 188 | 49 | [exercise188](../../RealAnalysis/Applications/Shape.lean#L512), [exercise188Slope](../../RealAnalysis/Applications/Shape.lean#L517) |
| 189 | 49 | [exercise189](../../RealAnalysis/Applications/Shape.lean#L527) |
| 190 | 49 | [exercise190](../../RealAnalysis/Applications/Shape.lean#L537) |
| 191 | 49 | [exercise191](../../RealAnalysis/Applications/Shape.lean#L543) |
| 192 | 49 | [exercise192](../../RealAnalysis/Applications/Shape.lean#L552) |
| 193 | 49 | [exercise193](../../RealAnalysis/Applications/Shape.lean#L558) |
| 194 | 63 | [exercise194](../../RealAnalysis/Applications/Shape.lean#L654) |
| 195 | 63 | [exercise195](../../RealAnalysis/Applications/Shape.lean#L668) |
| 196 | 63 | [exercise196](../../RealAnalysis/Applications/Shape.lean#L676) |
| 197 | 63 | [exercise197](../../RealAnalysis/Applications/Shape.lean#L682) |
| 198 | 63 | [exercise198](../../RealAnalysis/Applications/Shape.lean#L691) |
| 199 | 63 | [exercise199](../../RealAnalysis/Applications/Shape.lean#L698) |
| 200 | 63 | [exercise200](../../RealAnalysis/Applications/Shape.lean#L700), [exercise200Second](../../RealAnalysis/Applications/Shape.lean#L705) |
| 201 | 63 | [exercise201](../../RealAnalysis/Applications/Shape.lean#L739) |
| 202 | 63 | [exercise202](../../RealAnalysis/Applications/Shape.lean#L757) |
| 203 | 63 | [exercise203](../../RealAnalysis/Applications/Shape.lean#L775) |
| 204 | 63 | [exercise204](../../RealAnalysis/Applications/Shape.lean#L785) |
| 205 | 64 | [exercise205](../../RealAnalysis/Applications/Shape.lean#L794) |
| 206 | 64 | [exercise206](../../RealAnalysis/Applications/Shape.lean#L808) |
| 207 | 64 | [exercise207](../../RealAnalysis/Applications/Shape.lean#L818) |
| 208 | 64 | [exercise208](../../RealAnalysis/Applications/Shape.lean#L836) |
| 209 | 64 | [exercise209](../../RealAnalysis/Applications/Shape.lean#L842) |
| 210 | 64 | [exercise210](../../RealAnalysis/Applications/Shape.lean#L852) |
| 211 | 64 | [exercise211](../../RealAnalysis/Applications/Shape.lean#L887) |
| 212 | 65 | [exercise212](../../RealAnalysis/Applications/Shape.lean#L892) |
| 213 | 65 | [exercise213](../../RealAnalysis/Applications/Shape.lean#L899) |
| 214 | 65 | [exercise214](../../RealAnalysis/Applications/Shape.lean#L904) |
| 215 | 65 | [exercise215](../../RealAnalysis/Applications/Shape.lean#L913) |
| 216 | 65 | [exercise216](../../RealAnalysis/Applications/Shape.lean#L924) |
| 217 | 65 | [exercise217](../../RealAnalysis/Applications/Shape.lean#L929) |
| 218 | 65 | [exercise218](../../RealAnalysis/Applications/Shape.lean#L935) |
| 219 | 65 | [exercise219](../../RealAnalysis/Applications/Shape.lean#L939) |
| 220 | 65 | [exercise220](../../RealAnalysis/Applications/Shape.lean#L952) |
| 221 | 65 | [exercise221](../../RealAnalysis/Applications/Shape.lean#L968), [exercise221Second](../../RealAnalysis/Applications/Shape.lean#L974) |
| 222 | 65 | [exercise222](../../RealAnalysis/Applications/Shape.lean#L980), [exercise222Second](../../RealAnalysis/Applications/Shape.lean#L985) |
| 223 | 65 | [exercise223](../../RealAnalysis/Applications/Shape.lean#L990), [exercise223Second](../../RealAnalysis/Applications/Shape.lean#L995) |
| 224 | 66 | [exercise224](../../RealAnalysis/Applications/Shape.lean#L1000), [exercise224Second](../../RealAnalysis/Applications/Shape.lean#L1005), [exercise224Turning1](../../RealAnalysis/Applications/Shape.lean#L2392) |
| 225 | 66 | [exercise225](../../RealAnalysis/Applications/Shape.lean#L1010), [exercise225Second](../../RealAnalysis/Applications/Shape.lean#L1015), [exercise225Turning1](../../RealAnalysis/Applications/Shape.lean#L2405), [exercise225Turning2](../../RealAnalysis/Applications/Shape.lean#L2420) |
| 226 | 66 | [exercise226](../../RealAnalysis/Applications/Shape.lean#L1020), [exercise226Second](../../RealAnalysis/Applications/Shape.lean#L1025), [exercise226Turning3](../../RealAnalysis/Applications/Shape.lean#L2435) |
| 227 | 66 | [exercise227](../../RealAnalysis/Applications/Shape.lean#L1030), [exercise227Second](../../RealAnalysis/Applications/Shape.lean#L1035), [exercise227Turning1](../../RealAnalysis/Applications/Shape.lean#L2450), [exercise227Turning2](../../RealAnalysis/Applications/Shape.lean#L2465) |
| 228 | 66 | [exercise228](../../RealAnalysis/Applications/Shape.lean#L1040), [exercise228Second](../../RealAnalysis/Applications/Shape.lean#L1045), [exercise228Turning1](../../RealAnalysis/Applications/Shape.lean#L2481), [exercise228Turning2](../../RealAnalysis/Applications/Shape.lean#L2496) |
| 229 | 66 | [exercise229](../../RealAnalysis/Applications/Shape.lean#L1050), [exercise229Second](../../RealAnalysis/Applications/Shape.lean#L1055), [exercise229Turning1](../../RealAnalysis/Applications/Shape.lean#L2511) |
| 230 | 66 | [exercise230](../../RealAnalysis/Applications/Shape.lean#L1060), [exercise230Second](../../RealAnalysis/Applications/Shape.lean#L1065), [exercise230Turning1](../../RealAnalysis/Applications/Shape.lean#L2524) |
| 231 | 66 | [exercise231](../../RealAnalysis/Applications/Shape.lean#L1071), [exercise231Second](../../RealAnalysis/Applications/Shape.lean#L1076) |
| 232 | 66 | [exercise232](../../RealAnalysis/Applications/Shape.lean#L1081), [exercise232Second](../../RealAnalysis/Applications/Shape.lean#L1086) |
| 233 | 66 | [exercise233](../../RealAnalysis/Applications/Shape.lean#L1091), [exercise233Second](../../RealAnalysis/Applications/Shape.lean#L1096) |
| 234 | 66 | [exercise234](../../RealAnalysis/Applications/Shape.lean#L1101), [exercise234Second](../../RealAnalysis/Applications/Shape.lean#L1106), [exercise234Turning1](../../RealAnalysis/Applications/Shape.lean#L2539), [exercise234Turning2](../../RealAnalysis/Applications/Shape.lean#L2556), [exercise234Turning3](../../RealAnalysis/Applications/Shape.lean#L2573) |
| 235 | 66 | [exercise235](../../RealAnalysis/Applications/Shape.lean#L1111), [exercise235Second](../../RealAnalysis/Applications/Shape.lean#L1116) |
| 236 | 66 | [exercise236](../../RealAnalysis/Applications/Shape.lean#L1121), [exercise236Second](../../RealAnalysis/Applications/Shape.lean#L1126) |
| 237 | 66 | [exercise237](../../RealAnalysis/Applications/Shape.lean#L1131), [exercise237Second](../../RealAnalysis/Applications/Shape.lean#L1136) |
| 238 | 66 | [exercise238](../../RealAnalysis/Applications/Shape.lean#L1141), [exercise238Second](../../RealAnalysis/Applications/Shape.lean#L1146) |
| 239 | 66 | [exercise239](../../RealAnalysis/Applications/Shape.lean#L1151), [exercise239Second](../../RealAnalysis/Applications/Shape.lean#L1156) |
| 240 | 66 | [exercise240](../../RealAnalysis/Applications/Shape.lean#L1161), [exercise240Second](../../RealAnalysis/Applications/Shape.lean#L1166) |
| 241 | 66 | [exercise241](../../RealAnalysis/Applications/Shape.lean#L1172) |
| 242 | 66 | [exercise242](../../RealAnalysis/Applications/Shape.lean#L1175) |
| 243 | 66 | [exercise243](../../RealAnalysis/Applications/Shape.lean#L1185) |
| 244 | 66 | [exercise244](../../RealAnalysis/Applications/Shape.lean#L1192) |
| 245 | 66 | [exercise245](../../RealAnalysis/Applications/Shape.lean#L1195) |
| 246 | 66 | [exercise246](../../RealAnalysis/Applications/Shape.lean#L1199), [exercise246Cubic](../../RealAnalysis/Applications/Shape.lean#L1222), [exercise246CubicSecond](../../RealAnalysis/Applications/Shape.lean#L1227) |
| 247 | 66 | [exercise247](../../RealAnalysis/Applications/Shape.lean#L1202) |
| 248 | 66 | [exercise248](../../RealAnalysis/Applications/Shape.lean#L1208) |
| 249 | 66 | [exercise249](../../RealAnalysis/Applications/Shape.lean#L1210) |
| 250 | 66 | [exercise250](../../RealAnalysis/Applications/Shape.lean#L1217) |
| 251 | 96 | [exercise251](../../RealAnalysis/Applications/Shape.lean#L1778) |
| 252 | 96 | [exercise252](../../RealAnalysis/Applications/Shape.lean#L1784) |
| 253 | 96 | [exercise253](../../RealAnalysis/Applications/Shape.lean#L1795) |
| 254 | 96 | [exercise254](../../RealAnalysis/Applications/Shape.lean#L1806) |
| 255 | 96 | [exercise255](../../RealAnalysis/Applications/Shape.lean#L1821) |
| 256 | 96 | [exercise256](../../RealAnalysis/Applications/Shape.lean#L1909) |
| 257 | 96 | [exercise257](../../RealAnalysis/Applications/Shape.lean#L1827) |
| 258 | 96 | [exercise258](../../RealAnalysis/Applications/Shape.lean#L1919) |
| 259 | 96 | [exercise259](../../RealAnalysis/Applications/Shape.lean#L1925) |
| 260 | 96 | [exercise260](../../RealAnalysis/Applications/Shape.lean#L1930) |
| 261 | 96 | [exercise261](../../RealAnalysis/Applications/Shape.lean#L1436) |
| 262 | 97 | [exercise262](../../RealAnalysis/Applications/Shape.lean#L1443) |
| 263 | 97 | [exercise263](../../RealAnalysis/Applications/Shape.lean#L1627) |
| 264 | 97 | [exercise264](../../RealAnalysis/Applications/Shape.lean#L1634) |
| 265 | 97 | [exercise265](../../RealAnalysis/Applications/Shape.lean#L1450) |
| 266 | 97 | [exercise266](../../RealAnalysis/Applications/Shape.lean#L1566) |
| 267 | 97 | [exercise267](../../RealAnalysis/Applications/Shape.lean#L1576) |
| 268 | 97 | [exercise268](../../RealAnalysis/Applications/Shape.lean#L1586) |
| 269 | 97 | [exercise269](../../RealAnalysis/Applications/Shape.lean#L1596) |
| 270 | 97 | [exercise270](../../RealAnalysis/Applications/Shape.lean#L1606) |
| 271 | 97 | [exercise271Pole](../../RealAnalysis/Applications/Shape.lean#L1834), [exercise271](../../RealAnalysis/Applications/Shape.lean#L1937) |
| 272 | 97 | [exercise272](../../RealAnalysis/Applications/Shape.lean#L1457), [exercise272Poles](../../RealAnalysis/Applications/Shape.lean#L1840) |
| 273 | 97 | [exercise273](../../RealAnalysis/Applications/Shape.lean#L1851), [exercise273Oblique](../../RealAnalysis/Applications/Shape.lean#L1944) |
| 274 | 97 | [exercise274](../../RealAnalysis/Applications/Shape.lean#L1465) |
| 275 | 97 | [exercise275](../../RealAnalysis/Applications/Shape.lean#L1947) |
| 276 | 97 | [exercise276](../../RealAnalysis/Applications/Shape.lean#L1955) |
| 277 | 97 | [exercise277](../../RealAnalysis/Applications/Shape.lean#L1963) |
| 278 | 97 | [exercise278](../../RealAnalysis/Applications/Shape.lean#L1976) |
| 279 | 97 | [exercise279](../../RealAnalysis/Applications/Shape.lean#L1472), [exercise279Poles](../../RealAnalysis/Applications/Shape.lean#L1862) |
| 280 | 97 | [exercise280Pole](../../RealAnalysis/Applications/Shape.lean#L1873), [exercise280](../../RealAnalysis/Applications/Shape.lean#L1981) |
| 281 | 97 | [exercise281](../../RealAnalysis/Applications/Shape.lean#L1479), [exercise281Pole](../../RealAnalysis/Applications/Shape.lean#L1879) |
| 282 | 97 | [exercise282](../../RealAnalysis/Applications/Shape.lean#L1989) |
| 283 | 97 | [exercise283](../../RealAnalysis/Applications/Shape.lean#L2000) |
| 284 | 97 | [exercise284](../../RealAnalysis/Applications/Shape.lean#L2006) |
| 285 | 97 | [exercise285](../../RealAnalysis/Applications/Shape.lean#L2030) |
| 286 | 97 | [exercise286](../../RealAnalysis/Applications/Shape.lean#L2034) |
| 287 | 97 | [exercise287](../../RealAnalysis/Applications/Shape.lean#L2038) |
| 288 | 97 | [exercise288](../../RealAnalysis/Applications/Shape.lean#L2042) |
| 289 | 97 | [exercise289](../../RealAnalysis/Applications/Shape.lean#L1486) |
| 290 | 97 | [exercise290](../../RealAnalysis/Applications/Shape.lean#L1493) |
| 291 | 97 | [exercise291](../../RealAnalysis/Applications/Shape.lean#L1372) |
| 292 | 97 | [exercise292](../../RealAnalysis/Applications/Shape.lean#L1500) |
| 293 | 97 | [exercise293](../../RealAnalysis/Applications/Shape.lean#L1507) |
| 294 | 97 | [exercise294](../../RealAnalysis/Applications/Shape.lean#L2049), [exercise294Second](../../RealAnalysis/Applications/Shape.lean#L2054), [exercise294Turning1](../../RealAnalysis/Applications/Shape.lean#L2636) |
| 295 | 97 | [exercise295](../../RealAnalysis/Applications/Shape.lean#L2059), [exercise295Second](../../RealAnalysis/Applications/Shape.lean#L2064), [exercise295Turning1](../../RealAnalysis/Applications/Shape.lean#L2649), [exercise295Turning2](../../RealAnalysis/Applications/Shape.lean#L2664) |
| 296 | 97 | [exercise296Limit](../../RealAnalysis/Applications/Shape.lean#L1514), [exercise296Poles](../../RealAnalysis/Applications/Shape.lean#L1886), [exercise296](../../RealAnalysis/Applications/Shape.lean#L2069), [exercise296Second](../../RealAnalysis/Applications/Shape.lean#L2074) |
| 297 | 97 | [exercise297Reduced](../../RealAnalysis/Applications/Shape.lean#L2079), [exercise297ReducedSecond](../../RealAnalysis/Applications/Shape.lean#L2084), [exercise297](../../RealAnalysis/Applications/Shape.lean#L2150) |
| 298 | 98 | [exercise298Limit](../../RealAnalysis/Applications/Shape.lean#L1521), [exercise298Poles](../../RealAnalysis/Applications/Shape.lean#L1897), [exercise298](../../RealAnalysis/Applications/Shape.lean#L2089), [exercise298Second](../../RealAnalysis/Applications/Shape.lean#L2094) |
| 299 | 98 | [exercise299Domain](../../RealAnalysis/Applications/Shape.lean#L2155), [exercise299](../../RealAnalysis/Applications/Shape.lean#L2163) |
| 300 | 98 | [exercise300](../../RealAnalysis/Applications/Shape.lean#L2170) |
| 301 | 98 | [exercise301](../../RealAnalysis/Applications/Shape.lean#L2100), [exercise301Second](../../RealAnalysis/Applications/Shape.lean#L2105) |
| 302 | 98 | [exercise302](../../RealAnalysis/Applications/Shape.lean#L2110), [exercise302Second](../../RealAnalysis/Applications/Shape.lean#L2115) |
| 303 | 98 | [exercise303](../../RealAnalysis/Applications/Shape.lean#L2120), [exercise303Second](../../RealAnalysis/Applications/Shape.lean#L2125) |
| 304 | 98 | [exercise304](../../RealAnalysis/Applications/Shape.lean#L2130), [exercise304Second](../../RealAnalysis/Applications/Shape.lean#L2135) |
| 305 | 98 | [exercise305](../../RealAnalysis/Applications/Shape.lean#L2140), [exercise305Second](../../RealAnalysis/Applications/Shape.lean#L2145) |
| 306 | 98 | [exercise306](../../RealAnalysis/Applications/Shape.lean#L2182) |
| 307 | 98 | [exercise307](../../RealAnalysis/Applications/Shape.lean#L2207) |
| 308 | 98 | [exercise308](../../RealAnalysis/Applications/Shape.lean#L2214) |
| 309 | 98 | [exercise309](../../RealAnalysis/Applications/Shape.lean#L2232) |
| 310 | 98 | [exercise310](../../RealAnalysis/Applications/Shape.lean#L2237) |
| 311 | 111 | [exercise311](../../RealAnalysis/Applications/Optimization.lean#L152) |
| 312 | 111 | [exercise312](../../RealAnalysis/Applications/Optimization.lean#L156) |
| 313 | 111 | [exercise313](../../RealAnalysis/Applications/Optimization.lean#L160) |
| 314 | 111 | [exercise314](../../RealAnalysis/Applications/Optimization.lean#L165) |
| 315 | 111 | [exercise315](../../RealAnalysis/Applications/Optimization.lean#L170) |
| 316 | 111 | [exercise316](../../RealAnalysis/Applications/Optimization.lean#L180) |
| 317 | 111 | [exercise317](../../RealAnalysis/Applications/Optimization.lean#L189) |
| 318 | 111 | [exercise318](../../RealAnalysis/Applications/Optimization.lean#L195) |
| 319 | 111 | [exercise319](../../RealAnalysis/Applications/Optimization.lean#L207) |
| 320 | 111 | [exercise320](../../RealAnalysis/Applications/Optimization.lean#L210) |
| 321 | 111 | [exercise321](../../RealAnalysis/Applications/Optimization.lean#L213) |
| 322 | 111 | [exercise322](../../RealAnalysis/Applications/Optimization.lean#L221) |
| 323 | 111 | [exercise323](../../RealAnalysis/Applications/Optimization.lean#L235), [exercise323Attained](../../RealAnalysis/Applications/Optimization.lean#L1092) |
| 324 | 111 | [exercise324](../../RealAnalysis/Applications/Optimization.lean#L251) |
| 325 | 112 | [exercise325](../../RealAnalysis/Applications/Optimization.lean#L254) |
| 326 | 112 | [exercise326](../../RealAnalysis/Applications/Optimization.lean#L258), [exercise326Attained](../../RealAnalysis/Applications/Optimization.lean#L1111) |
| 327 | 112 | [exercise327](../../RealAnalysis/Applications/Optimization.lean#L264) |
| 328 | 112 | [exercise328](../../RealAnalysis/Applications/Optimization.lean#L270) |
| 329 | 112 | [exercise329](../../RealAnalysis/Applications/Optimization.lean#L280) |
| 330 | 112 | [exercise330](../../RealAnalysis/Applications/Optimization.lean#L290) |
| 331 | 112 | [exercise331](../../RealAnalysis/Applications/Optimization.lean#L297), [exercise331Speed](../../RealAnalysis/Applications/Optimization.lean#L1127) |
| 332 | 112 | [exercise332](../../RealAnalysis/Applications/Optimization.lean#L312) |
| 333 | 112 | [exercise333](../../RealAnalysis/Applications/Optimization.lean#L319) |
| 334 | 112 | [exercise334](../../RealAnalysis/Applications/Optimization.lean#L322) |
| 335 | 112 | [exercise335](../../RealAnalysis/Applications/Optimization.lean#L326) |
| 336 | 112 | [exercise336](../../RealAnalysis/Applications/Optimization.lean#L333) |
| 337 | 112 | [exercise337](../../RealAnalysis/Applications/Optimization.lean#L340) |
| 338 | 112 | [exercise338](../../RealAnalysis/Applications/Optimization.lean#L345) |
| 339 | 112 | [exercise339](../../RealAnalysis/Applications/Optimization.lean#L351), [exercise339NoMinimum](../../RealAnalysis/Applications/Optimization.lean#L356) |
| 340 | 112 | [exercise340](../../RealAnalysis/Applications/Optimization.lean#L364) |
| 341 | 112 | [exercise341](../../RealAnalysis/Applications/Optimization.lean#L370) |
| 342 | 112 | [exercise342](../../RealAnalysis/Applications/Optimization.lean#L377) |
| 343 | 112 | [exercise343](../../RealAnalysis/Applications/Optimization.lean#L383) |
| 344 | 112 | [exercise344](../../RealAnalysis/Applications/Optimization.lean#L388) |
| 345 | 112 | [exercise345](../../RealAnalysis/Applications/Optimization.lean#L394) |
| 346 | 112 | [exercise346](../../RealAnalysis/Applications/Optimization.lean#L400) |
| 347 | 113 | [exercise347](../../RealAnalysis/Applications/Optimization.lean#L414) |
| 348 | 113 | [exercise348](../../RealAnalysis/Applications/Optimization.lean#L417) |
| 349 | 113 | [exercise349](../../RealAnalysis/Applications/Optimization.lean#L421), [exercise349Attained](../../RealAnalysis/Applications/Optimization.lean#L1138) |
| 350 | 113 | [exercise350](../../RealAnalysis/Applications/Optimization.lean#L426), [exercise350BothMinima](../../RealAnalysis/Applications/Optimization.lean#L1146) |
| 351 | 113 | [exercise351](../../RealAnalysis/Applications/Optimization.lean#L429) |
| 352 | 113 | [exercise352](../../RealAnalysis/Applications/Optimization.lean#L433) |
| 353 | 113 | [exercise353](../../RealAnalysis/Applications/Optimization.lean#L435) |
| 354 | 113 | [exercise354](../../RealAnalysis/Applications/Optimization.lean#L440) |
| 355 | 113 | [exercise355](../../RealAnalysis/Applications/Optimization.lean#L445) |
| 356 | 130 | [exercise356](../../RealAnalysis/Applications/Optimization.lean#L714) |
| 357 | 130 | [exercise357](../../RealAnalysis/Applications/Optimization.lean#L717) |
| 358 | 130 | [exercise358](../../RealAnalysis/Applications/Optimization.lean#L619) |
| 359 | 130 | [exercise359](../../RealAnalysis/Applications/Optimization.lean#L726) |
| 360 | 130 | [exercise360](../../RealAnalysis/Applications/Optimization.lean#L730) |
| 361 | 130 | [exercise361](../../RealAnalysis/Applications/Optimization.lean#L720) |
| 362 | 130 | [exercise362](../../RealAnalysis/Applications/Optimization.lean#L735) |
| 363 | 130 | [exercise363](../../RealAnalysis/Applications/Optimization.lean#L739) |
| 364 | 130 | [exercise364](../../RealAnalysis/Applications/Optimization.lean#L759) |
| 365 | 130 | [exercise365](../../RealAnalysis/Applications/Optimization.lean#L763) |
| 366 | 130 | [exercise366](../../RealAnalysis/Applications/Optimization.lean#L769) |
| 367 | 130 | [exercise367](../../RealAnalysis/Applications/Optimization.lean#L771) |
| 368 | 130 | [exercise368](../../RealAnalysis/Applications/Optimization.lean#L776) |
| 369 | 130 | [exercise369](../../RealAnalysis/Applications/Optimization.lean#L791) |
| 370 | 130 | [exercise370](../../RealAnalysis/Applications/Optimization.lean#L795) |
| 371 | 130 | [exercise371](../../RealAnalysis/Applications/Optimization.lean#L801) |
| 372 | 130 | [exercise372](../../RealAnalysis/Applications/Optimization.lean#L805) |
| 373 | 130 | [exercise373](../../RealAnalysis/Applications/Optimization.lean#L783) |
| 374 | 130 | [exercise374](../../RealAnalysis/Applications/Optimization.lean#L813) |
| 375 | 130 | [exercise375](../../RealAnalysis/Applications/Optimization.lean#L824) |
| 376 | 130 | [exercise376](../../RealAnalysis/Applications/Optimization.lean#L840) |
| 377 | 130 | [exercise377](../../RealAnalysis/Applications/Optimization.lean#L849) |
| 378 | 130 | [exercise378](../../RealAnalysis/Applications/Optimization.lean#L855) |
| 379 | 130 | [exercise379](../../RealAnalysis/Applications/Optimization.lean#L864) |
| 380 | 130 | [exercise380](../../RealAnalysis/Applications/Optimization.lean#L867) |
| 381 | 130 | [exercise381](../../RealAnalysis/Applications/Optimization.lean#L875) |
| 382 | 130 | [exercise382](../../RealAnalysis/Applications/Optimization.lean#L883) |
| 383 | 130 | [exercise383](../../RealAnalysis/Applications/Optimization.lean#L890) |
| 384 | 130 | [exercise384](../../RealAnalysis/Applications/Optimization.lean#L893) |
| 385 | 130 | [exercise385](../../RealAnalysis/Applications/Optimization.lean#L896) |
| 386 | 130 | [exercise386](../../RealAnalysis/Applications/Optimization.lean#L901) |
| 387 | 130 | [exercise387](../../RealAnalysis/Applications/Optimization.lean#L907) |
| 388 | 130 | [exercise388](../../RealAnalysis/Applications/Optimization.lean#L910) |
| 389 | 130 | [exercise389](../../RealAnalysis/Applications/Optimization.lean#L916) |
| 390 | 130 | [exercise390](../../RealAnalysis/Applications/Optimization.lean#L929) |
| 391 | 131 | [exercise391](../../RealAnalysis/Applications/Optimization.lean#L943) |
| 392 | 131 | [exercise392](../../RealAnalysis/Applications/Optimization.lean#L949) |
| 393 | 131 | [exercise393](../../RealAnalysis/Applications/Optimization.lean#L954) |
| 394 | 131 | [exercise394](../../RealAnalysis/Applications/Optimization.lean#L958) |
| 395 | 131 | [exercise395](../../RealAnalysis/Applications/Optimization.lean#L974) |
| 396 | 131 | [exercise396](../../RealAnalysis/Applications/Optimization.lean#L576) |
| 397 | 131 | [exercise397](../../RealAnalysis/Applications/Optimization.lean#L982) |
| 398 | 131 | [exercise398](../../RealAnalysis/Applications/Optimization.lean#L992) |
| 399 | 131 | [exercise399](../../RealAnalysis/Applications/Optimization.lean#L1001) |
| 400 | 131 | [exercise400](../../RealAnalysis/Applications/Optimization.lean#L1005) |
| 401 | 131 | [exercise401](../../RealAnalysis/Applications/Optimization.lean#L1012) |
| 402 | 131 | [exercise402](../../RealAnalysis/Applications/Optimization.lean#L1023) |
| 403 | 131 | [exercise403](../../RealAnalysis/Applications/Optimization.lean#L1037) |
| 404 | 131 | [exercise404](../../RealAnalysis/Applications/Optimization.lean#L1044) |
| 405 | 131 | [exercise405](../../RealAnalysis/Applications/Optimization.lean#L1057) |
| 406 | 143 | [exercise406Slope](../../RealAnalysis/Applications/Newton.lean#L201), [exercise406](../../RealAnalysis/Applications/Newton.lean#L207) |
| 407 | 143 | [exercise407Slope](../../RealAnalysis/Applications/Newton.lean#L213), [exercise407](../../RealAnalysis/Applications/Newton.lean#L219) |
| 408 | 143 | [exercise408Slope](../../RealAnalysis/Applications/Newton.lean#L225), [exercise408](../../RealAnalysis/Applications/Newton.lean#L231) |
| 409 | 143 | [exercise409Slope](../../RealAnalysis/Applications/Newton.lean#L237), [exercise409](../../RealAnalysis/Applications/Newton.lean#L243) |
| 410 | 143 | [exercise410Slope](../../RealAnalysis/Applications/Newton.lean#L249), [exercise410](../../RealAnalysis/Applications/Newton.lean#L255) |
| 411 | 143 | [exercise411](../../RealAnalysis/Applications/Newton.lean#L264) |
| 412 | 143 | [exercise412](../../RealAnalysis/Applications/Newton.lean#L274) |
| 413 | 143 | [exercise413](../../RealAnalysis/Applications/Newton.lean#L283) |
| 414 | 143 | [exercise414](../../RealAnalysis/Applications/Newton.lean#L286) |
| 415 | 143 | [exercise415](../../RealAnalysis/Applications/Newton.lean#L291) |
| 416 | 143 | [exercise416](../../RealAnalysis/Applications/Newton.lean#L296) |
| 417 | 143 | [exercise417](../../RealAnalysis/Applications/Newton.lean#L301) |
| 418 | 143 | [exercise418](../../RealAnalysis/Applications/Newton.lean#L306) |
| 419 | 143 | [exercise419](../../RealAnalysis/Applications/Newton.lean#L311) |
| 420 | 143 | [exercise420](../../RealAnalysis/Applications/Newton.lean#L316) |
| 421 | 143 | [exercise421](../../RealAnalysis/Applications/Newton.lean#L321) |
| 422 | 143 | [exercise422](../../RealAnalysis/Applications/Newton.lean#L326) |
| 423 | 143 | [exercise423](../../RealAnalysis/Applications/Newton.lean#L330) |
| 424 | 143 | [exercise424](../../RealAnalysis/Applications/Newton.lean#L335) |
| 425 | 143 | [exercise425](../../RealAnalysis/Applications/Newton.lean#L338) |
| 426 | 143 | [exercise426](../../RealAnalysis/Applications/Newton.lean#L341) |
| 427 | 143 | [exercise427](../../RealAnalysis/Applications/Newton.lean#L346) |
| 428 | 143 | [exercise428](../../RealAnalysis/Applications/Newton.lean#L349) |
| 429 | 143 | [exercise429](../../RealAnalysis/Applications/Newton.lean#L351) |
| 430 | 143 | [exercise430](../../RealAnalysis/Applications/Newton.lean#L356) |
| 431 | 143 | [exercise431](../../RealAnalysis/Applications/Newton.lean#L401) |
| 432 | 143 | [exercise432](../../RealAnalysis/Applications/Newton.lean#L403) |
| 433 | 143 | [exercise433](../../RealAnalysis/Applications/Newton.lean#L405) |
| 434 | 143 | [exercise434](../../RealAnalysis/Applications/Newton.lean#L410) |
| 435 | 143 | [exercise435](../../RealAnalysis/Applications/Newton.lean#L411) |
| 436 | 143 | [exercise436](../../RealAnalysis/Applications/Newton.lean#L413) |
| 437 | 143 | [exercise437](../../RealAnalysis/Applications/Newton.lean#L416) |
| 438 | 144 | [exercise438](../../RealAnalysis/Applications/Newton.lean#L420) |
| 439 | 144 | [exercise439](../../RealAnalysis/Applications/Newton.lean#L423) |
| 440 | 144 | [exercise440](../../RealAnalysis/Applications/Newton.lean#L426) |
| 441 | 144 | [exercise441](../../RealAnalysis/Applications/Newton.lean#L428) |
| 442 | 144 | [exercise442](../../RealAnalysis/Applications/Newton.lean#L361), [exercise442Maximum](../../RealAnalysis/Applications/Newton.lean#L532) |
| 443 | 144 | [exercise443](../../RealAnalysis/Applications/Newton.lean#L434) |
| 444 | 144 | [exercise444](../../RealAnalysis/Applications/Newton.lean#L366) |
| 445 | 144 | [exercise445](../../RealAnalysis/Applications/Newton.lean#L371), [exercise445Minimum](../../RealAnalysis/Applications/Newton.lean#L544) |
| 446 | 144 | [exercise446](../../RealAnalysis/Applications/Newton.lean#L439) |
| 447 | 144 | [exercise447](../../RealAnalysis/Applications/Newton.lean#L441) |
| 448 | 144 | [exercise448](../../RealAnalysis/Applications/Newton.lean#L444) |
| 449 | 144 | [exercise449](../../RealAnalysis/Applications/Newton.lean#L448) |
| 450 | 144 | [exercise450](../../RealAnalysis/Applications/Newton.lean#L376) |
| 451 | 144 | [exercise451](../../RealAnalysis/Applications/Newton.lean#L453) |
| 452 | 144 | [exercise452](../../RealAnalysis/Applications/Newton.lean#L454) |
| 453 | 144 | [exercise453](../../RealAnalysis/Applications/Newton.lean#L455) |
| 454 | 144 | [exercise454](../../RealAnalysis/Applications/Newton.lean#L457) |
| 455 | 144 | [exercise455](../../RealAnalysis/Applications/Newton.lean#L464) |
| 456 | 144 | [exercise456](../../RealAnalysis/Applications/Newton.lean#L471) |
| 457 | 144 | [exercise457](../../RealAnalysis/Applications/Newton.lean#L477) |
| 458 | 144 | [exercise458](../../RealAnalysis/Applications/Newton.lean#L480) |
| 459 | 144 | [exercise459](../../RealAnalysis/Applications/Newton.lean#L381), [exercise459First](../../RealAnalysis/Applications/Newton.lean#L487) |
| 460 | 144 | [exercise460](../../RealAnalysis/Applications/Newton.lean#L498) |
| 461 | 144 | [exercise461](../../RealAnalysis/Applications/Newton.lean#L508) |
| 462 | 144 | [exercise462](../../RealAnalysis/Applications/Newton.lean#L387) |
| 463 | 144 | [exercise463](../../RealAnalysis/Applications/Newton.lean#L517) |
| 464 | 144 | [exercise464](../../RealAnalysis/Applications/Newton.lean#L396), [exercise464Books](../../RealAnalysis/Applications/Newton.lean#L521) |
| 465 | 157 | [exercise465](../../RealAnalysis/Applications/Antiderivatives.lean#L149) |
| 466 | 157 | [exercise466](../../RealAnalysis/Applications/Antiderivatives.lean#L155) |
| 467 | 157 | [exercise467](../../RealAnalysis/Applications/Antiderivatives.lean#L161) |
| 468 | 157 | [exercise468](../../RealAnalysis/Applications/Antiderivatives.lean#L167) |
| 469 | 157 | [exercise469](../../RealAnalysis/Applications/Antiderivatives.lean#L173) |
| 470 | 157 | [exercise470](../../RealAnalysis/Applications/Antiderivatives.lean#L179) |
| 471 | 157 | [exercise471](../../RealAnalysis/Applications/Antiderivatives.lean#L185) |
| 472 | 157 | [exercise472](../../RealAnalysis/Applications/Antiderivatives.lean#L191) |
| 473 | 157 | [exercise473](../../RealAnalysis/Applications/Antiderivatives.lean#L197) |
| 474 | 157 | [exercise474](../../RealAnalysis/Applications/Antiderivatives.lean#L203) |
| 475 | 157 | [exercise475](../../RealAnalysis/Applications/Antiderivatives.lean#L209) |
| 476 | 157 | [exercise476](../../RealAnalysis/Applications/Antiderivatives.lean#L376) |
| 477 | 157 | [exercise477](../../RealAnalysis/Applications/Antiderivatives.lean#L381) |
| 478 | 157 | [exercise478](../../RealAnalysis/Applications/Antiderivatives.lean#L386) |
| 479 | 157 | [exercise479](../../RealAnalysis/Applications/Antiderivatives.lean#L393) |
| 480 | 157 | [exercise480](../../RealAnalysis/Applications/Antiderivatives.lean#L215) |
| 481 | 157 | [exercise481](../../RealAnalysis/Applications/Antiderivatives.lean#L221) |
| 482 | 157 | [exercise482](../../RealAnalysis/Applications/Antiderivatives.lean#L227) |
| 483 | 157 | [exercise483](../../RealAnalysis/Applications/Antiderivatives.lean#L233) |
| 484 | 157 | [exercise484](../../RealAnalysis/Applications/Antiderivatives.lean#L239) |
| 485 | 157 | [exercise485](../../RealAnalysis/Applications/Antiderivatives.lean#L398) |
| 486 | 157 | [exercise486](../../RealAnalysis/Applications/Antiderivatives.lean#L245) |
| 487 | 157 | [exercise487](../../RealAnalysis/Applications/Antiderivatives.lean#L251) |
| 488 | 157 | [exercise488](../../RealAnalysis/Applications/Antiderivatives.lean#L257) |
| 489 | 157 | [exercise489](../../RealAnalysis/Applications/Antiderivatives.lean#L263) |
| 490 | 157 | [exercise490](../../RealAnalysis/Applications/Antiderivatives.lean#L269) |
| 491 | 157 | [exercise491](../../RealAnalysis/Applications/Antiderivatives.lean#L275) |
| 492 | 157 | [exercise492](../../RealAnalysis/Applications/Antiderivatives.lean#L413) |
| 493 | 157 | [exercise493](../../RealAnalysis/Applications/Antiderivatives.lean#L281) |
| 494 | 157 | [exercise494](../../RealAnalysis/Applications/Antiderivatives.lean#L287) |
| 495 | 157 | [exercise495](../../RealAnalysis/Applications/Antiderivatives.lean#L418) |
| 496 | 157 | [exercise496](../../RealAnalysis/Applications/Antiderivatives.lean#L423) |
| 497 | 157 | [exercise497](../../RealAnalysis/Applications/Antiderivatives.lean#L293) |
| 498 | 157 | [exercise498](../../RealAnalysis/Applications/Antiderivatives.lean#L299) |
| 499 | 157 | [exercise499](../../RealAnalysis/Applications/Antiderivatives.lean#L305) |
| 500 | 157 | [exercise500](../../RealAnalysis/Applications/Antiderivatives.lean#L428) |
| 501 | 157 | [exercise501](../../RealAnalysis/Applications/Antiderivatives.lean#L311) |
| 502 | 157 | [exercise502](../../RealAnalysis/Applications/Antiderivatives.lean#L317) |
| 503 | 158 | [exercise503](../../RealAnalysis/Applications/Antiderivatives.lean#L323) |
| 504 | 158 | [exercise504First](../../RealAnalysis/Applications/Antiderivatives.lean#L450), [exercise504Second](../../RealAnalysis/Applications/Antiderivatives.lean#L456), [exercise504Alternative](../../RealAnalysis/Applications/Antiderivatives.lean#L462) |
| 505 | 158 | [exercise505First](../../RealAnalysis/Applications/Antiderivatives.lean#L466), [exercise505Second](../../RealAnalysis/Applications/Antiderivatives.lean#L472), [exercise505Alternative](../../RealAnalysis/Applications/Antiderivatives.lean#L478) |
| 506 | 158 | [exercise506First](../../RealAnalysis/Applications/Antiderivatives.lean#L482), [exercise506Second](../../RealAnalysis/Applications/Antiderivatives.lean#L488), [exercise506Alternative](../../RealAnalysis/Applications/Antiderivatives.lean#L494) |
| 507 | 158 | [exercise507First](../../RealAnalysis/Applications/Antiderivatives.lean#L498), [exercise507Second](../../RealAnalysis/Applications/Antiderivatives.lean#L504), [exercise507Third](../../RealAnalysis/Applications/Antiderivatives.lean#L510), [exercise507Alternative](../../RealAnalysis/Applications/Antiderivatives.lean#L516) |
| 508 | 158 | [exercise508First](../../RealAnalysis/Applications/Antiderivatives.lean#L520), [exercise508Second](../../RealAnalysis/Applications/Antiderivatives.lean#L526), [exercise508Third](../../RealAnalysis/Applications/Antiderivatives.lean#L532), [exercise508Alternative](../../RealAnalysis/Applications/Antiderivatives.lean#L538) |
| 509 | 158 | [exercise509](../../RealAnalysis/Applications/Antiderivatives.lean#L562) |
| 510 | 158 | [exercise510](../../RealAnalysis/Applications/Antiderivatives.lean#L566) |
| 511 | 158 | [exercise511](../../RealAnalysis/Applications/Antiderivatives.lean#L569) |
| 512 | 158 | [exercise512](../../RealAnalysis/Applications/Antiderivatives.lean#L573) |
| 513 | 158 | [exercise513](../../RealAnalysis/Applications/Antiderivatives.lean#L575) |
| 514 | 158 | [exercise514](../../RealAnalysis/Applications/Antiderivatives.lean#L579) |
| 515 | 158 | [exercise515](../../RealAnalysis/Applications/Antiderivatives.lean#L329) |
| 516 | 158 | [exercise516](../../RealAnalysis/Applications/Antiderivatives.lean#L433) |
| 517 | 158 | [exercise517](../../RealAnalysis/Applications/Antiderivatives.lean#L335) |
| 518 | 158 | [exercise518](../../RealAnalysis/Applications/Antiderivatives.lean#L341) |
| 519 | 158 | [exercise519](../../RealAnalysis/Applications/Antiderivatives.lean#L347) |
| 520 | 158 | [exercise520](../../RealAnalysis/Applications/Antiderivatives.lean#L353) |
| 521 | 158 | [exercise521](../../RealAnalysis/Applications/Antiderivatives.lean#L589) |
| 522 | 158 | [exercise522](../../RealAnalysis/Applications/Antiderivatives.lean#L592) |
| 523 | 158 | [exercise523](../../RealAnalysis/Applications/Antiderivatives.lean#L599) |
| 524 | 158 | [exercise524](../../RealAnalysis/Applications/Antiderivatives.lean#L605) |
| 525 | 163 | [exercise525](../../RealAnalysis/Applications/Review.lean#L40) |
| 526 | 163 | [exercise526](../../RealAnalysis/Applications/Review.lean#L46) |
| 527 | 163 | [exercise527](../../RealAnalysis/Applications/Review.lean#L57) |
| 528 | 163 | [exercise528](../../RealAnalysis/Applications/Review.lean#L63) |
| 529 | 164 | [exercise529](../../RealAnalysis/Applications/Review.lean#L73) |
| 530 | 164 | [exercise530](../../RealAnalysis/Applications/Review.lean#L94) |
| 531 | 164 | [exercise531](../../RealAnalysis/Applications/Review.lean#L100), [exercise531Line](../../RealAnalysis/Applications/Review.lean#L106) |
| 532 | 164 | [exercise532](../../RealAnalysis/Applications/Review.lean#L113), [exercise532Differential](../../RealAnalysis/Applications/Review.lean#L119) |
| 533 | 164 | [exercise533](../../RealAnalysis/Applications/Review.lean#L121), [exercise533Extrema](../../RealAnalysis/Applications/Review.lean#L127), [exercise533Critical](../../RealAnalysis/Applications/Review.lean#L136) |
| 534 | 164 | [exercise534](../../RealAnalysis/Applications/Review.lean#L139), [exercise534Global](../../RealAnalysis/Applications/Review.lean#L147), [exercise534Local](../../RealAnalysis/Applications/Review.lean#L158) |
| 535 | 164 | [exercise535](../../RealAnalysis/Applications/Review.lean#L166), [exercise535Second](../../RealAnalysis/Applications/Review.lean#L172) |
| 536 | 164 | [exercise536](../../RealAnalysis/Applications/Review.lean#L178), [exercise536Second](../../RealAnalysis/Applications/Review.lean#L184) |
| 537 | 164 | [exercise537](../../RealAnalysis/Applications/Review.lean#L190), [exercise537Minimum](../../RealAnalysis/Applications/Review.lean#L208) |
| 538 | 164 | [exercise538](../../RealAnalysis/Applications/Review.lean#L196), [exercise538Second](../../RealAnalysis/Applications/Review.lean#L202) |
| 539 | 164 | [exercise539](../../RealAnalysis/Applications/Review.lean#L216) |
| 540 | 164 | [exercise540](../../RealAnalysis/Applications/Review.lean#L237) |
| 541 | 164 | [exercise541](../../RealAnalysis/Applications/Review.lean#L242) |
| 542 | 164 | [exercise542](../../RealAnalysis/Applications/Review.lean#L250) |
| 543 | 164 | [exercise543](../../RealAnalysis/Applications/Review.lean#L265) |
| 544 | 164 | [exercise544](../../RealAnalysis/Applications/Review.lean#L269) |
| 545 | 164 | [exercise545](../../RealAnalysis/Applications/Review.lean#L273) |
| 546 | 164 | [exercise546](../../RealAnalysis/Applications/Review.lean#L280), [exercise546Initial](../../RealAnalysis/Applications/Review.lean#L287) |
| 547 | 164 | [exercise547](../../RealAnalysis/Applications/Review.lean#L289), [exercise547Second](../../RealAnalysis/Applications/Review.lean#L297), [exercise547Features](../../RealAnalysis/Applications/Review.lean#L307) |
| 548 | 164 | [exercise548](../../RealAnalysis/Applications/Review.lean#L314), [exercise548Features](../../RealAnalysis/Applications/Review.lean#L322) |
| 549 | 164 | [exercise549](../../RealAnalysis/Applications/Review.lean#L334) |
| 550 | 165 | [exercise550](../../RealAnalysis/Applications/Review.lean#L342) |
| 551 | 165 | [exercise551](../../RealAnalysis/Applications/Review.lean#L361) |
| 552 | 165 | [exercise552](../../RealAnalysis/Applications/Review.lean#L376) |
