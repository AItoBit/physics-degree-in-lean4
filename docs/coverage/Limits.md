# Calculus Volume 1 · Chapter 2 · Limits

Source — OpenStax, Calculus Volume 1, G. Strang and E. Herman, Chapter 2. Page numbers refer to the 90-page chapter extract (printed pages 123–212). SHA-256 93dd5d80da48973ee35b6e493218ee61a81156f2ec6a93091a540d3354e7fd9e.

Each link points to a formal statement. The audit checks numbering, compilation and dependencies. It cannot certify the translation of a diagram or the coverage of every subpart. Graph problems use mathematical models and relations. Tables can use exact expressions in place of rounded decimal displays. The law numbers correspond to the numbered theorems.

## Reading the results

[Decimal tables](LimitsTables.csv) provide the calculator displays for sections 2.1 and 2.2. The companion Python program checks agreement at two precisions. This is a numerical cross-check, not a proof of rounding in Lean. In exercises 44 and 45, sampling only at reciprocals of even integers hides the oscillation. The formal proofs exhibit other approaches to zero.

- In section 2.2, graph exercises use local models matching the branches at the points in question. Exercise 82 includes a model for the runner and a proof that a finite table alone does not determine the limit.
- Section 2.3 includes the Archimedes polygon project in the Laws module. The conclusion concerns convergence of polygon areas. Exercises 118–125 use a parabolic interpolation for part of the second graph.
- Exercise 154 treats the readings of the graph as assumptions and deduces discontinuity. Lean totalizes division and square root, so domain restrictions are significant.
- For exercise 212(d), the graph ends at 2. The horizontal segment gives a left limit of 1. The drawing supplies no right-hand values for a bilateral limit.

## Selected sketches

Open circles denote missing branch values. Filled dots show assigned values, including the zero assigned by Lean to division by zero in the constructed examples. The shaded regions use independent axis scales. The oscillation plots show a finite range of phases and stop short of zero. See the [plot source](../../RealAnalysis/limits_plots.py) for sampling choices.

![Secants, tangents and areas](LimitsPreview.svg)
![Piecewise functions and asymptotes](LimitsSketches.svg)
![Applications and continuity](LimitsApplications.svg)
![Oscillations and joined curves](LimitsReview.svg)

<!-- generated links -->

### Examples

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 5 | [example1](../../RealAnalysis/Limits/Preview.lean#L39) |
| 2 | 6 | [example2](../../RealAnalysis/Limits/Preview.lean#L49) |
| 3 | 8 | [example3](../../RealAnalysis/Limits/Preview.lean#L61) |
| 4 | 15 | [example4](../../RealAnalysis/Limits/FunctionLimit.lean#L97) |
| 5 | 16 | [example5](../../RealAnalysis/Limits/FunctionLimit.lean#L100) |
| 6 | 18 | [example6](../../RealAnalysis/Limits/FunctionLimit.lean#L126) |
| 7 | 20 | [example7](../../RealAnalysis/Limits/FunctionLimit.lean#L174) |
| 8 | 22 | [example8](../../RealAnalysis/Limits/FunctionLimit.lean#L186), [example8Table](../../RealAnalysis/Limits/FunctionLimit.lean#L840) |
| 9 | 25 | [example9](../../RealAnalysis/Limits/FunctionLimit.lean#L235), [example9Table](../../RealAnalysis/Limits/FunctionLimit.lean#L846) |
| 10 | 27 | [example10](../../RealAnalysis/Limits/FunctionLimit.lean#L280) |
| 11 | 28 | [example11](../../RealAnalysis/Limits/FunctionLimit.lean#L309), [example11Jump](../../RealAnalysis/Limits/FunctionLimit.lean#L317), [example11Pole](../../RealAnalysis/Limits/FunctionLimit.lean#L327) |
| 12 | 30 | [example12](../../RealAnalysis/Limits/FunctionLimit.lean#L343), [example12Mass](../../RealAnalysis/Limits/FunctionLimit.lean#L852) |
| 13 | 38 | [example13](../../RealAnalysis/Limits/Laws.lean#L120) |
| 14 | 39 | [example14](../../RealAnalysis/Limits/Laws.lean#L124) |
| 15 | 39 | [example15](../../RealAnalysis/Limits/Laws.lean#L130) |
| 16 | 41 | [example16](../../RealAnalysis/Limits/Laws.lean#L143) |
| 17 | 43 | [example17](../../RealAnalysis/Limits/Laws.lean#L155) |
| 18 | 43 | [example18](../../RealAnalysis/Limits/Laws.lean#L189) |
| 19 | 44 | [example19](../../RealAnalysis/Limits/Laws.lean#L203) |
| 20 | 45 | [example20](../../RealAnalysis/Limits/Laws.lean#L222) |
| 21 | 45 | [example21](../../RealAnalysis/Limits/Laws.lean#L243) |
| 22 | 46 | [example22](../../RealAnalysis/Limits/Laws.lean#L277) |
| 23 | 47 | [example23](../../RealAnalysis/Limits/Laws.lean#L310) |
| 24 | 49 | [example24](../../RealAnalysis/Limits/Laws.lean#L348) |
| 25 | 51 | [example25](../../RealAnalysis/Limits/Laws.lean#L364) |
| 26 | 59 | [example26](../../RealAnalysis/Limits/Continuity.lean#L101) |
| 27 | 60 | [example27](../../RealAnalysis/Limits/Continuity.lean#L117) |
| 28 | 61 | [example28](../../RealAnalysis/Limits/Continuity.lean#L120) |
| 29 | 61 | [example29](../../RealAnalysis/Limits/Continuity.lean#L156) |
| 30 | 63 | [example30](../../RealAnalysis/Limits/Continuity.lean#L166) |
| 31 | 63 | [example31](../../RealAnalysis/Limits/Continuity.lean#L106) |
| 32 | 63 | [example32](../../RealAnalysis/Limits/Continuity.lean#L178) |
| 33 | 64 | [example33](../../RealAnalysis/Limits/Continuity.lean#L198) |
| 34 | 65 | [example34](../../RealAnalysis/Limits/Continuity.lean#L212) |
| 35 | 65 | [example35](../../RealAnalysis/Limits/Continuity.lean#L236) |
| 36 | 67 | [example36](../../RealAnalysis/Limits/Continuity.lean#L265) |
| 37 | 67 | [example37](../../RealAnalysis/Limits/Continuity.lean#L270) |
| 38 | 68 | [example38](../../RealAnalysis/Limits/Continuity.lean#L274) |
| 39 | 73 | [example39](../../RealAnalysis/Limits/Precision.lean#L46) |
| 40 | 76 | [example40](../../RealAnalysis/Limits/Precision.lean#L54) |
| 41 | 76 | [example41](../../RealAnalysis/Limits/Precision.lean#L89) |
| 42 | 78 | [example42](../../RealAnalysis/Limits/Precision.lean#L96) |
| 43 | 80 | [example43](../../RealAnalysis/Limits/Precision.lean#L166) |
| 44 | 82 | [example44](../../RealAnalysis/Limits/Precision.lean#L168) |

### Checkpoints

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 6 | [checkpoint1](../../RealAnalysis/Limits/Preview.lean#L45) |
| 2 | 7 | [checkpoint2](../../RealAnalysis/Limits/Preview.lean#L54) |
| 3 | 9 | [checkpoint3](../../RealAnalysis/Limits/Preview.lean#L62) |
| 4 | 17 | [checkpoint4](../../RealAnalysis/Limits/FunctionLimit.lean#L113) |
| 5 | 19 | [checkpoint5](../../RealAnalysis/Limits/FunctionLimit.lean#L134) |
| 6 | 21 | [checkpoint6](../../RealAnalysis/Limits/FunctionLimit.lean#L210) |
| 7 | 23 | [checkpoint7](../../RealAnalysis/Limits/FunctionLimit.lean#L195) |
| 8 | 26 | [checkpoint8](../../RealAnalysis/Limits/FunctionLimit.lean#L272), [checkpoint8Table](../../RealAnalysis/Limits/FunctionLimit.lean#L849) |
| 9 | 28 | [checkpoint9](../../RealAnalysis/Limits/FunctionLimit.lean#L289) |
| 10 | 29 | [checkpoint10](../../RealAnalysis/Limits/FunctionLimit.lean#L336) |
| 11 | 40 | [checkpoint11](../../RealAnalysis/Limits/Laws.lean#L136) |
| 12 | 41 | [checkpoint12](../../RealAnalysis/Limits/Laws.lean#L149) |
| 13 | 43 | [checkpoint13](../../RealAnalysis/Limits/Laws.lean#L165) |
| 14 | 44 | [checkpoint14](../../RealAnalysis/Limits/Laws.lean#L196) |
| 15 | 45 | [checkpoint15](../../RealAnalysis/Limits/Laws.lean#L212) |
| 16 | 45 | [checkpoint16](../../RealAnalysis/Limits/Laws.lean#L231) |
| 17 | 47 | [checkpoint17](../../RealAnalysis/Limits/Laws.lean#L288) |
| 18 | 48 | [checkpoint18](../../RealAnalysis/Limits/Laws.lean#L328) |
| 19 | 49 | [checkpoint19](../../RealAnalysis/Limits/Laws.lean#L352) |
| 20 | 52 | [checkpoint20](../../RealAnalysis/Limits/Laws.lean#L368) |
| 21 | 61 | [checkpoint21](../../RealAnalysis/Limits/Continuity.lean#L130) |
| 22 | 62 | [checkpoint22](../../RealAnalysis/Limits/Continuity.lean#L164) |
| 23 | 64 | [checkpoint23](../../RealAnalysis/Limits/Continuity.lean#L185) |
| 24 | 65 | [checkpoint24](../../RealAnalysis/Limits/Continuity.lean#L224) |
| 25 | 66 | [checkpoint25](../../RealAnalysis/Limits/Continuity.lean#L241) |
| 26 | 68 | [checkpoint26](../../RealAnalysis/Limits/Continuity.lean#L281) |
| 27 | 76 | [checkpoint27](../../RealAnalysis/Limits/Precision.lean#L62) |
| 28 | 78 | [checkpoint28](../../RealAnalysis/Limits/Precision.lean#L117) |
| 29 | 79 | [checkpoint29](../../RealAnalysis/Limits/Precision.lean#L103) |
| 30 | 82 | [checkpoint30](../../RealAnalysis/Limits/Precision.lean#L175) |

### Laws

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 19 | [law1](../../RealAnalysis/Limits/FunctionLimit.lean#L43) |
| 2 | 23 | [law2](../../RealAnalysis/Limits/FunctionLimit.lean#L48) |
| 3 | 27 | [law3Even](../../RealAnalysis/Limits/FunctionLimit.lean#L248), [law3Odd](../../RealAnalysis/Limits/FunctionLimit.lean#L254), [law3](../../RealAnalysis/Limits/FunctionLimit.lean#L266) |
| 4 | 38 | [law4](../../RealAnalysis/Limits/Laws.lean#L36) |
| 5 | 38 | [law5](../../RealAnalysis/Limits/Laws.lean#L42), [law5Root](../../RealAnalysis/Limits/Laws.lean#L59) |
| 6 | 40 | [law6](../../RealAnalysis/Limits/Laws.lean#L79), [law6Quotient](../../RealAnalysis/Limits/Laws.lean#L87) |
| 7 | 49 | [law7](../../RealAnalysis/Limits/Laws.lean#L93) |
| 8 | 61 | [law8](../../RealAnalysis/Limits/Continuity.lean#L151) |
| 9 | 65 | [law9](../../RealAnalysis/Limits/Continuity.lean#L232) |
| 10 | 66 | [law10](../../RealAnalysis/Limits/Continuity.lean#L246) |
| 11 | 66 | [law11](../../RealAnalysis/Limits/Continuity.lean#L258) |

### Project steps

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 53 | [project1](../../RealAnalysis/Limits/Laws.lean#L387) |
| 2 | 53 | [project2](../../RealAnalysis/Limits/Laws.lean#L394) |
| 3 | 53 | [project3](../../RealAnalysis/Limits/Laws.lean#L400) |
| 4 | 53 | [project4](../../RealAnalysis/Limits/Laws.lean#L404) |
| 5 | 53 | [project5](../../RealAnalysis/Limits/Laws.lean#L411) |

### Exercises

| Number | PDF page | Lean declarations |
| ---: | ---: | --- |
| 1 | 10 | [exercise1](../../RealAnalysis/Limits/Preview.lean#L66) |
| 2 | 10 | [exercise2](../../RealAnalysis/Limits/Preview.lean#L71) |
| 3 | 10 | [exercise3](../../RealAnalysis/Limits/Preview.lean#L75) |
| 4 | 10 | [exercise4](../../RealAnalysis/Limits/Preview.lean#L81) |
| 5 | 10 | [exercise5](../../RealAnalysis/Limits/Preview.lean#L85) |
| 6 | 10 | [exercise6](../../RealAnalysis/Limits/Preview.lean#L89) |
| 7 | 10 | [exercise7](../../RealAnalysis/Limits/Preview.lean#L102) |
| 8 | 10 | [exercise8](../../RealAnalysis/Limits/Preview.lean#L110) |
| 9 | 10 | [exercise9](../../RealAnalysis/Limits/Preview.lean#L115) |
| 10 | 11 | [exercise10](../../RealAnalysis/Limits/Preview.lean#L127) |
| 11 | 11 | [exercise11](../../RealAnalysis/Limits/Preview.lean#L137) |
| 12 | 11 | [exercise12](../../RealAnalysis/Limits/Preview.lean#L144) |
| 13 | 11 | [exercise13](../../RealAnalysis/Limits/Preview.lean#L149) |
| 14 | 11 | [exercise14](../../RealAnalysis/Limits/Preview.lean#L156) |
| 15 | 11 | [exercise15](../../RealAnalysis/Limits/Preview.lean#L160) |
| 16 | 11 | [exercise16](../../RealAnalysis/Limits/Preview.lean#L169) |
| 17 | 11 | [exercise17](../../RealAnalysis/Limits/Preview.lean#L176) |
| 18 | 11 | [exercise18](../../RealAnalysis/Limits/Preview.lean#L181) |
| 19 | 11 | [exercise19](../../RealAnalysis/Limits/Preview.lean#L188) |
| 20 | 11 | [exercise20](../../RealAnalysis/Limits/Preview.lean#L193) |
| 21 | 11 | [exercise21](../../RealAnalysis/Limits/Preview.lean#L200) |
| 22 | 12 | [exercise22](../../RealAnalysis/Limits/Preview.lean#L205) |
| 23 | 12 | [exercise23](../../RealAnalysis/Limits/Preview.lean#L212) |
| 24 | 12 | [exercise24](../../RealAnalysis/Limits/Preview.lean#L217) |
| 25 | 12 | [exercise25](../../RealAnalysis/Limits/Preview.lean#L228) |
| 26 | 12 | [exercise26](../../RealAnalysis/Limits/Preview.lean#L247) |
| 27 | 12 | [exercise27](../../RealAnalysis/Limits/Preview.lean#L256) |
| 28 | 12 | [exercise28](../../RealAnalysis/Limits/Preview.lean#L260) |
| 29 | 12 | [exercise29](../../RealAnalysis/Limits/Preview.lean#L267) |
| 30 | 32 | [exercise30](../../RealAnalysis/Limits/FunctionLimit.lean#L362) |
| 31 | 32 | [exercise31](../../RealAnalysis/Limits/FunctionLimit.lean#L366) |
| 32 | 32 | [exercise32](../../RealAnalysis/Limits/FunctionLimit.lean#L379) |
| 33 | 32 | [exercise33](../../RealAnalysis/Limits/FunctionLimit.lean#L387) |
| 34 | 32 | [exercise34](../../RealAnalysis/Limits/FunctionLimit.lean#L392) |
| 35 | 32 | [exercise35](../../RealAnalysis/Limits/FunctionLimit.lean#L405), [exercise35Table](../../RealAnalysis/Limits/FunctionLimit.lean#L866) |
| 36 | 32 | [exercise36](../../RealAnalysis/Limits/FunctionLimit.lean#L408), [exercise36Table](../../RealAnalysis/Limits/FunctionLimit.lean#L870) |
| 37 | 32 | [exercise37](../../RealAnalysis/Limits/FunctionLimit.lean#L398) |
| 38 | 33 | [exercise38](../../RealAnalysis/Limits/FunctionLimit.lean#L411), [exercise38Table](../../RealAnalysis/Limits/FunctionLimit.lean#L874) |
| 39 | 33 | [exercise39](../../RealAnalysis/Limits/FunctionLimit.lean#L420), [exercise39Table](../../RealAnalysis/Limits/FunctionLimit.lean#L879) |
| 40 | 33 | [exercise40](../../RealAnalysis/Limits/FunctionLimit.lean#L427), [exercise40Table](../../RealAnalysis/Limits/FunctionLimit.lean#L884) |
| 41 | 33 | [exercise41](../../RealAnalysis/Limits/FunctionLimit.lean#L445), [exercise41Table](../../RealAnalysis/Limits/FunctionLimit.lean#L888) |
| 42 | 33 | [exercise42](../../RealAnalysis/Limits/FunctionLimit.lean#L454), [exercise42Table](../../RealAnalysis/Limits/FunctionLimit.lean#L896) |
| 43 | 33 | [exercise43](../../RealAnalysis/Limits/FunctionLimit.lean#L460), [exercise43Table](../../RealAnalysis/Limits/FunctionLimit.lean#L899) |
| 44 | 34 | [exercise44](../../RealAnalysis/Limits/FunctionLimit.lean#L472) |
| 45 | 34 | [exercise45](../../RealAnalysis/Limits/FunctionLimit.lean#L482), [exercise45Table](../../RealAnalysis/Limits/FunctionLimit.lean#L907) |
| 46 | 34 | [exercise46](../../RealAnalysis/Limits/FunctionLimit.lean#L506) |
| 47 | 34 | [exercise47](../../RealAnalysis/Limits/FunctionLimit.lean#L511) |
| 48 | 34 | [exercise48](../../RealAnalysis/Limits/FunctionLimit.lean#L517) |
| 49 | 34 | [exercise49](../../RealAnalysis/Limits/FunctionLimit.lean#L524) |
| 50 | 35 | [exercise50](../../RealAnalysis/Limits/FunctionLimit.lean#L531) |
| 51 | 35 | [exercise51](../../RealAnalysis/Limits/FunctionLimit.lean#L536) |
| 52 | 35 | [exercise52](../../RealAnalysis/Limits/FunctionLimit.lean#L542) |
| 53 | 35 | [exercise53](../../RealAnalysis/Limits/FunctionLimit.lean#L545) |
| 54 | 35 | [exercise54](../../RealAnalysis/Limits/FunctionLimit.lean#L641) |
| 55 | 35 | [exercise55](../../RealAnalysis/Limits/FunctionLimit.lean#L555) |
| 56 | 35 | [exercise56](../../RealAnalysis/Limits/FunctionLimit.lean#L560) |
| 57 | 35 | [exercise57](../../RealAnalysis/Limits/FunctionLimit.lean#L566) |
| 58 | 35 | [exercise58](../../RealAnalysis/Limits/FunctionLimit.lean#L569) |
| 59 | 35 | [exercise59](../../RealAnalysis/Limits/FunctionLimit.lean#L645) |
| 60 | 35 | [exercise60](../../RealAnalysis/Limits/FunctionLimit.lean#L651) |
| 61 | 35 | [exercise61](../../RealAnalysis/Limits/FunctionLimit.lean#L661) |
| 62 | 35 | [exercise62](../../RealAnalysis/Limits/FunctionLimit.lean#L663) |
| 63 | 35 | [exercise63](../../RealAnalysis/Limits/FunctionLimit.lean#L671) |
| 64 | 35 | [exercise64](../../RealAnalysis/Limits/FunctionLimit.lean#L675) |
| 65 | 35 | [exercise65](../../RealAnalysis/Limits/FunctionLimit.lean#L579) |
| 66 | 36 | [exercise66](../../RealAnalysis/Limits/FunctionLimit.lean#L584) |
| 67 | 36 | [exercise67](../../RealAnalysis/Limits/FunctionLimit.lean#L590) |
| 68 | 36 | [exercise68](../../RealAnalysis/Limits/FunctionLimit.lean#L595) |
| 69 | 36 | [exercise69](../../RealAnalysis/Limits/FunctionLimit.lean#L600) |
| 70 | 36 | [exercise70](../../RealAnalysis/Limits/FunctionLimit.lean#L606) |
| 71 | 36 | [exercise71](../../RealAnalysis/Limits/FunctionLimit.lean#L611) |
| 72 | 36 | [exercise72](../../RealAnalysis/Limits/FunctionLimit.lean#L616) |
| 73 | 36 | [exercise73](../../RealAnalysis/Limits/FunctionLimit.lean#L622) |
| 74 | 36 | [exercise74](../../RealAnalysis/Limits/FunctionLimit.lean#L625) |
| 75 | 36 | [exercise75](../../RealAnalysis/Limits/FunctionLimit.lean#L633) |
| 76 | 36 | [exercise76](../../RealAnalysis/Limits/FunctionLimit.lean#L709) |
| 77 | 36 | [exercise77](../../RealAnalysis/Limits/FunctionLimit.lean#L730) |
| 78 | 36 | [exercise78](../../RealAnalysis/Limits/FunctionLimit.lean#L745) |
| 79 | 36 | [exercise79](../../RealAnalysis/Limits/FunctionLimit.lean#L765) |
| 80 | 36 | [exercise80](../../RealAnalysis/Limits/FunctionLimit.lean#L777) |
| 81 | 37 | [exercise81](../../RealAnalysis/Limits/FunctionLimit.lean#L806) |
| 82 | 37 | [exercise82](../../RealAnalysis/Limits/FunctionLimit.lean#L818), [exercise82Ambiguity](../../RealAnalysis/Limits/FunctionLimit.lean#L827) |
| 83 | 54 | [exercise83](../../RealAnalysis/Limits/Laws.lean#L427) |
| 84 | 54 | [exercise84](../../RealAnalysis/Limits/Laws.lean#L433) |
| 85 | 54 | [exercise85](../../RealAnalysis/Limits/Laws.lean#L439) |
| 86 | 54 | [exercise86](../../RealAnalysis/Limits/Laws.lean#L445) |
| 87 | 54 | [exercise87](../../RealAnalysis/Limits/Laws.lean#L451) |
| 88 | 54 | [exercise88](../../RealAnalysis/Limits/Laws.lean#L457) |
| 89 | 54 | [exercise89](../../RealAnalysis/Limits/Laws.lean#L463) |
| 90 | 54 | [exercise90](../../RealAnalysis/Limits/Laws.lean#L469) |
| 91 | 54 | [exercise91](../../RealAnalysis/Limits/Laws.lean#L475) |
| 92 | 54 | [exercise92](../../RealAnalysis/Limits/Laws.lean#L481) |
| 93 | 54 | [exercise93](../../RealAnalysis/Limits/Laws.lean#L490), [exercise93Form](../../RealAnalysis/Limits/Laws.lean#L862) |
| 94 | 54 | [exercise94](../../RealAnalysis/Limits/Laws.lean#L497), [exercise94Form](../../RealAnalysis/Limits/Laws.lean#L865) |
| 95 | 54 | [exercise95](../../RealAnalysis/Limits/Laws.lean#L504), [exercise95Form](../../RealAnalysis/Limits/Laws.lean#L868) |
| 96 | 54 | [exercise96](../../RealAnalysis/Limits/Laws.lean#L511), [exercise96Form](../../RealAnalysis/Limits/Laws.lean#L871) |
| 97 | 54 | [exercise97](../../RealAnalysis/Limits/Laws.lean#L518), [exercise97Form](../../RealAnalysis/Limits/Laws.lean#L874) |
| 98 | 54 | [exercise98](../../RealAnalysis/Limits/Laws.lean#L535), [exercise98Form](../../RealAnalysis/Limits/Laws.lean#L879) |
| 99 | 54 | [exercise99](../../RealAnalysis/Limits/Laws.lean#L547), [exercise99Form](../../RealAnalysis/Limits/Laws.lean#L883) |
| 100 | 54 | [exercise100](../../RealAnalysis/Limits/Laws.lean#L562), [exercise100Form](../../RealAnalysis/Limits/Laws.lean#L886) |
| 101 | 54 | [exercise101](../../RealAnalysis/Limits/Laws.lean#L569), [exercise101Form](../../RealAnalysis/Limits/Laws.lean#L889) |
| 102 | 54 | [exercise102](../../RealAnalysis/Limits/Laws.lean#L576), [exercise102Form](../../RealAnalysis/Limits/Laws.lean#L892) |
| 103 | 54 | [exercise103](../../RealAnalysis/Limits/Laws.lean#L629) |
| 104 | 54 | [exercise104](../../RealAnalysis/Limits/Laws.lean#L633) |
| 105 | 54 | [exercise105](../../RealAnalysis/Limits/Laws.lean#L637) |
| 106 | 54 | [exercise106](../../RealAnalysis/Limits/Laws.lean#L641) |
| 107 | 54 | [exercise107](../../RealAnalysis/Limits/Laws.lean#L647) |
| 108 | 54 | [exercise108](../../RealAnalysis/Limits/Laws.lean#L652) |
| 109 | 54 | [exercise109](../../RealAnalysis/Limits/Laws.lean#L658) |
| 110 | 54 | [exercise110](../../RealAnalysis/Limits/Laws.lean#L664) |
| 111 | 54 | [exercise111](../../RealAnalysis/Limits/Laws.lean#L668) |
| 112 | 54 | [exercise112](../../RealAnalysis/Limits/Laws.lean#L673) |
| 113 | 55 | [exercise113](../../RealAnalysis/Limits/Laws.lean#L677) |
| 114 | 55 | [exercise114](../../RealAnalysis/Limits/Laws.lean#L681) |
| 115 | 55 | [exercise115](../../RealAnalysis/Limits/Laws.lean#L692) |
| 116 | 55 | [exercise116](../../RealAnalysis/Limits/Laws.lean#L696) |
| 117 | 55 | [exercise117](../../RealAnalysis/Limits/Laws.lean#L700) |
| 118 | 55 | [exercise118](../../RealAnalysis/Limits/Laws.lean#L717) |
| 119 | 55 | [exercise119](../../RealAnalysis/Limits/Laws.lean#L723) |
| 120 | 55 | [exercise120](../../RealAnalysis/Limits/Laws.lean#L729) |
| 121 | 55 | [exercise121](../../RealAnalysis/Limits/Laws.lean#L736) |
| 122 | 55 | [exercise122](../../RealAnalysis/Limits/Laws.lean#L743) |
| 123 | 55 | [exercise123](../../RealAnalysis/Limits/Laws.lean#L750) |
| 124 | 55 | [exercise124](../../RealAnalysis/Limits/Laws.lean#L757) |
| 125 | 56 | [exercise125](../../RealAnalysis/Limits/Laws.lean#L764) |
| 126 | 56 | [exercise126](../../RealAnalysis/Limits/Laws.lean#L775) |
| 127 | 56 | [exercise127](../../RealAnalysis/Limits/Laws.lean#L785) |
| 128 | 56 | [exercise128](../../RealAnalysis/Limits/Laws.lean#L794) |
| 129 | 56 | [exercise129](../../RealAnalysis/Limits/Laws.lean#L812), [exercise129Graph](../../RealAnalysis/Limits/Laws.lean#L897) |
| 130 | 56 | [exercise130](../../RealAnalysis/Limits/Laws.lean#L828), [exercise130Graph](../../RealAnalysis/Limits/Laws.lean#L906) |
| 131 | 69 | [exercise131](../../RealAnalysis/Limits/Continuity.lean#L288) |
| 132 | 69 | [exercise132](../../RealAnalysis/Limits/Continuity.lean#L303) |
| 133 | 69 | [exercise133](../../RealAnalysis/Limits/Continuity.lean#L307) |
| 134 | 69 | [exercise134](../../RealAnalysis/Limits/Continuity.lean#L331) |
| 135 | 69 | [exercise135](../../RealAnalysis/Limits/Continuity.lean#L342) |
| 136 | 69 | [exercise136](../../RealAnalysis/Limits/Continuity.lean#L356) |
| 137 | 69 | [exercise137](../../RealAnalysis/Limits/Continuity.lean#L382), [exercise137Angles](../../RealAnalysis/Limits/Continuity.lean#L1041) |
| 138 | 69 | [exercise138](../../RealAnalysis/Limits/Continuity.lean#L403) |
| 139 | 69 | [exercise139](../../RealAnalysis/Limits/Continuity.lean#L434) |
| 140 | 69 | [exercise140](../../RealAnalysis/Limits/Continuity.lean#L444) |
| 141 | 69 | [exercise141](../../RealAnalysis/Limits/Continuity.lean#L458) |
| 142 | 69 | [exercise142](../../RealAnalysis/Limits/Continuity.lean#L474) |
| 143 | 69 | [exercise143](../../RealAnalysis/Limits/Continuity.lean#L526) |
| 144 | 69 | [exercise144](../../RealAnalysis/Limits/Continuity.lean#L531) |
| 145 | 69 | [exercise145](../../RealAnalysis/Limits/Continuity.lean#L539) |
| 146 | 69 | [exercise146](../../RealAnalysis/Limits/Continuity.lean#L544) |
| 147 | 69 | [exercise147](../../RealAnalysis/Limits/Continuity.lean#L551) |
| 148 | 69 | [exercise148](../../RealAnalysis/Limits/Continuity.lean#L576) |
| 149 | 69 | [exercise149](../../RealAnalysis/Limits/Continuity.lean#L588) |
| 150 | 69 | [exercise150](../../RealAnalysis/Limits/Continuity.lean#L612) |
| 151 | 69 | [exercise151](../../RealAnalysis/Limits/Continuity.lean#L632) |
| 152 | 69 | [exercise152](../../RealAnalysis/Limits/Continuity.lean#L639) |
| 153 | 69 | [exercise153](../../RealAnalysis/Limits/Continuity.lean#L657) |
| 154 | 70 | [exercise154](../../RealAnalysis/Limits/Continuity.lean#L703) |
| 155 | 70 | [exercise155](../../RealAnalysis/Limits/Continuity.lean#L718) |
| 156 | 70 | [exercise156](../../RealAnalysis/Limits/Continuity.lean#L729) |
| 157 | 70 | [exercise157](../../RealAnalysis/Limits/Continuity.lean#L758) |
| 158 | 70 | [exercise158](../../RealAnalysis/Limits/Continuity.lean#L809) |
| 159 | 70 | [exercise159](../../RealAnalysis/Limits/Continuity.lean#L848) |
| 160 | 70 | [exercise160](../../RealAnalysis/Limits/Continuity.lean#L867) |
| 161 | 70 | [exercise161](../../RealAnalysis/Limits/Continuity.lean#L893) |
| 162 | 70 | [exercise162](../../RealAnalysis/Limits/Continuity.lean#L902) |
| 163 | 70 | [exercise163](../../RealAnalysis/Limits/Continuity.lean#L914) |
| 164 | 70 | [exercise164](../../RealAnalysis/Limits/Continuity.lean#L917) |
| 165 | 70 | [exercise165](../../RealAnalysis/Limits/Continuity.lean#L932) |
| 166 | 70 | [exercise166](../../RealAnalysis/Limits/Continuity.lean#L938) |
| 167 | 71 | [exercise167](../../RealAnalysis/Limits/Continuity.lean#L944) |
| 168 | 71 | [exercise168](../../RealAnalysis/Limits/Continuity.lean#L975), [exercise168Error](../../RealAnalysis/Limits/Continuity.lean#L1054) |
| 169 | 71 | [exercise169](../../RealAnalysis/Limits/Continuity.lean#L985) |
| 170 | 71 | [exercise170](../../RealAnalysis/Limits/Continuity.lean#L995), [exercise170SI](../../RealAnalysis/Limits/Continuity.lean#L1063) |
| 171 | 71 | [exercise171](../../RealAnalysis/Limits/Continuity.lean#L1000) |
| 172 | 71 | [exercise172](../../RealAnalysis/Limits/Continuity.lean#L1006) |
| 173 | 71 | [exercise173](../../RealAnalysis/Limits/Continuity.lean#L1020) |
| 174 | 71 | [exercise174](../../RealAnalysis/Limits/Continuity.lean#L1022) |
| 175 | 71 | [exercise175](../../RealAnalysis/Limits/Continuity.lean#L1026) |
| 176 | 84 | [exercise176](../../RealAnalysis/Limits/Precision.lean#L182) |
| 177 | 84 | [exercise177](../../RealAnalysis/Limits/Precision.lean#L187) |
| 178 | 84 | [exercise178](../../RealAnalysis/Limits/Precision.lean#L192) |
| 179 | 84 | [exercise179](../../RealAnalysis/Limits/Precision.lean#L197) |
| 180 | 84 | [exercise180](../../RealAnalysis/Limits/Precision.lean#L202) |
| 181 | 84 | [exercise181](../../RealAnalysis/Limits/Precision.lean#L208) |
| 182 | 84 | [exercise182](../../RealAnalysis/Limits/Precision.lean#L214) |
| 183 | 84 | [exercise183](../../RealAnalysis/Limits/Precision.lean#L220) |
| 184 | 84 | [exercise184](../../RealAnalysis/Limits/Precision.lean#L226) |
| 185 | 84 | [exercise185](../../RealAnalysis/Limits/Precision.lean#L232) |
| 186 | 84 | [exercise186](../../RealAnalysis/Limits/Precision.lean#L238) |
| 187 | 85 | [exercise187](../../RealAnalysis/Limits/Precision.lean#L244) |
| 188 | 85 | [exercise188](../../RealAnalysis/Limits/Precision.lean#L70) |
| 189 | 85 | [exercise189](../../RealAnalysis/Limits/Precision.lean#L250) |
| 190 | 85 | [exercise190](../../RealAnalysis/Limits/Precision.lean#L259) |
| 191 | 85 | [exercise191](../../RealAnalysis/Limits/Precision.lean#L269) |
| 192 | 85 | [exercise192](../../RealAnalysis/Limits/Precision.lean#L110) |
| 193 | 85 | [exercise193](../../RealAnalysis/Limits/Precision.lean#L280) |
| 194 | 85 | [exercise194](../../RealAnalysis/Limits/Precision.lean#L287) |
| 195 | 85 | [exercise195](../../RealAnalysis/Limits/Precision.lean#L296) |
| 196 | 85 | [exercise196](../../RealAnalysis/Limits/Precision.lean#L325) |
| 197 | 85 | [exercise197](../../RealAnalysis/Limits/Precision.lean#L328) |
| 198 | 85 | [exercise198](../../RealAnalysis/Limits/Precision.lean#L331) |
| 199 | 85 | [exercise199](../../RealAnalysis/Limits/Precision.lean#L336), [exercise199Tolerance](../../RealAnalysis/Limits/Precision.lean#L342) |
| 200 | 85 | [exercise200](../../RealAnalysis/Limits/Precision.lean#L350) |
| 201 | 85 | [exercise201](../../RealAnalysis/Limits/Precision.lean#L352) |
| 202 | 85 | [exercise202](../../RealAnalysis/Limits/Precision.lean#L389) |
| 203 | 85 | [exercise203](../../RealAnalysis/Limits/Precision.lean#L392) |
| 204 | 85 | [exercise204](../../RealAnalysis/Limits/Precision.lean#L401) |
| 205 | 85 | [exercise205](../../RealAnalysis/Limits/Precision.lean#L406) |
| 206 | 85 | [exercise206](../../RealAnalysis/Limits/Precision.lean#L419) |
| 207 | 85 | [exercise207](../../RealAnalysis/Limits/Precision.lean#L428) |
| 208 | 89 | [exercise208](../../RealAnalysis/Limits/Summary.lean#L40) |
| 209 | 89 | [exercise209](../../RealAnalysis/Limits/Summary.lean#L49) |
| 210 | 89 | [exercise210](../../RealAnalysis/Limits/Summary.lean#L55) |
| 211 | 89 | [exercise211](../../RealAnalysis/Limits/Summary.lean#L76) |
| 212 | 89 | [exercise212A](../../RealAnalysis/Limits/Summary.lean#L87), [exercise212B](../../RealAnalysis/Limits/Summary.lean#L108), [exercise212C](../../RealAnalysis/Limits/Summary.lean#L121), [exercise212D](../../RealAnalysis/Limits/Summary.lean#L130) |
| 213 | 89 | [exercise213](../../RealAnalysis/Limits/Summary.lean#L138) |
| 214 | 89 | [exercise214](../../RealAnalysis/Limits/Summary.lean#L146) |
| 215 | 90 | [exercise215](../../RealAnalysis/Limits/Summary.lean#L149) |
| 216 | 90 | [exercise216](../../RealAnalysis/Limits/Summary.lean#L152) |
| 217 | 90 | [exercise217](../../RealAnalysis/Limits/Summary.lean#L169) |
| 218 | 90 | [exercise218](../../RealAnalysis/Limits/Summary.lean#L177) |
| 219 | 90 | [exercise219](../../RealAnalysis/Limits/Summary.lean#L188) |
| 220 | 90 | [exercise220](../../RealAnalysis/Limits/Summary.lean#L199) |
| 221 | 90 | [exercise221](../../RealAnalysis/Limits/Summary.lean#L217) |
| 222 | 90 | [exercise222](../../RealAnalysis/Limits/Summary.lean#L225) |
| 223 | 90 | [exercise223](../../RealAnalysis/Limits/Summary.lean#L239) |
| 224 | 90 | [exercise224](../../RealAnalysis/Limits/Summary.lean#L243) |
| 225 | 90 | [exercise225](../../RealAnalysis/Limits/Summary.lean#L247) |
| 226 | 90 | [exercise226](../../RealAnalysis/Limits/Summary.lean#L275) |
| 227 | 90 | [exercise227](../../RealAnalysis/Limits/Summary.lean#L284) |
| 228 | 90 | [exercise228](../../RealAnalysis/Limits/Summary.lean#L290) |
| 229 | 90 | [exercise229](../../RealAnalysis/Limits/Summary.lean#L298) |
| 230 | 90 | [exercise230](../../RealAnalysis/Limits/Summary.lean#L307) |
| 231 | 90 | [exercise231](../../RealAnalysis/Limits/Summary.lean#L315) |
| 232 | 90 | [exercise232](../../RealAnalysis/Limits/Summary.lean#L317) |
