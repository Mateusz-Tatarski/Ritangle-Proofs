# From the paper to the Lean proof

This guide follows the 64-page version of *The optimal score for periodic three-radius disc coverings of the square lattice*. All names below are in the `GlobalOptimality` namespace unless another namespace is given.

**Theorem 1.1 has the same hypotheses and conclusions.** The formal proof uses different derivations for parts of the construction, the packing estimates and the finite comparisons. The counts in the tables below describe the witnesses that Lean checks. In particular, the proof replaces the specific 988-row calculation of Proposition 9.4. It makes no claim about every individual row, search log or rounding margin in the accompanying software.

## Where to start reading

1. [DiscFamilies.lean](GlobalOptimality/DiscFamilies.lean) gives the assumptions on a family. [OptimalDensity.lean](GlobalOptimality/OptimalDensity.lean) states the conclusions for those families.
2. [Main.lean](GlobalOptimality/Main.lean) assembles the proof. The only hypothesis of the upper-bound argument beyond admissibility is the temporary contradiction assumption `bound ≤ A.score`. The theorem `global_optimality` takes no arguments.
3. [RadiusResults.lean](GlobalOptimality/RadiusResults.lean) gives the intermediate radius results. These use the estimates for their own stages. They do not appeal to the final impossibility of the hypothetical covering.
4. [PriceReduction.lean](GlobalOptimality/PriceReduction.lean) shows exactly how the final cases cover all the remaining radii. [PriceData.lean](GlobalOptimality/PriceData.lean) proves the required table entries and their coverage.
5. [Audit.lean](tools/Audit.lean) type-checks the conclusions and checks the axiom dependencies of the imported declarations.

## Sections 1–3. The statement, construction and counting conventions

| Paper | Lean | What is checked |
| --- | --- | --- |
| Theorem 1.1 | [`theorem_1_1`, `global_optimality`](GlobalOptimality/Main.lean) | Every score is strictly below the proposed bound. For each smaller real number an admissible score exceeds it. The bound is the least upper bound, equals the supremum and is unattained. |
| Equivalent formulation and decimal | [`family_optimality`, `family_density_optimality`, `bound_decimal`](GlobalOptimality/OptimalDensity.lean) | The same statements for sets of discs, the corresponding infimum for density and the strict interval from 322.233056580283 to 322.233056580284. |
| Proposition 2.1 | [`proposition_2_1`](GlobalOptimality/ConstructionRate.lean) and [Achievability](Achievability/Result.lean) | An admissible sequence tends to the bound with a two-sided error of order $1/m$. |
| §3, real periods | [DiscFamilies](GlobalOptimality/DiscFamilies.lean), [PeriodCell](GlobalOptimality/PeriodCell.lean) and [SquareDensity](GlobalOptimality/SquareDensity.lean) | Quotient by the period lattice, area of the fundamental cell, limits in ordinary Euclidean squares and independence of the chosen periods. |
| §3, packing | [Saturation](GlobalOptimality/Saturation.lean), [SupportFan](GlobalOptimality/SupportFan.lean), [SupportedTriangles](GlobalOptimality/SupportedTriangles.lean), [FaceAggregation](GlobalOptimality/FaceAggregation.lean) and [FlorianVerified](GlobalOptimality/FlorianVerified.lean) | The periodic extension, local support geometry, assembly of area inequalities and the two-radius packing estimate used by the proof. |

A point of the plane is a complex number with Euclidean distance. A disc is a centre and radius. `AdmissibleFamily` uses closed balls and disjoint interiors. Its periods can have arbitrary real coordinates. The orbit count is the cardinality of the actual image in the quotient. Passing to an indexed [arrangement](GlobalOptimality/Basic.lean) and taking all translates recovers the original set by `AdmissibleFamily.discs_recovered`. The equalities `family_scores` and `family_densities` show that the two formulations have the same attainable values.

The construction uses a large radius $B=30(n+1)$ and horizontal period $2B$. The vertical step is $30\lceil\sqrt3(n+1)\rceil$. For the lower estimate on the gap, `ConstructionRate.next` locates an index in each block $[53m,53m+52]$ where the step exceeds $\sqrt3 B$ by at least 27. The proof uses the change in rounding error over four steps. The upper estimate comes from the verified counting bound in the construction.

## Sections 4–8. Reducing the radii

Write $s<r<R$ for the three sizes once they have been proved to exist, and put $q=r^2$.

| Paper | Lean | Key step |
| --- | --- | --- |
| Proposition 4.1 | [`Initial.largest_gt_75`](GlobalOptimality/InitialVerified.lean), [`proposition_4_1`](GlobalOptimality/RadiusResults.lean) | At score at least 322 the largest radius strictly exceeds 75. [InitialCover](GlobalOptimality/InitialCover.lean) includes equality at 75, using integrality of the site count. |
| Proposition 5.1 | [`Arrangement.small_radius`](GlobalOptimality/SixSites.lean), [`proposition_5_1`](GlobalOptimality/RadiusResults.lean) | Any disc of radius at least 75 forces a disc of radius below 1.7, with no score assumption. |
| Lemma 6.1 | [`translated_disc_bounds`, `Critical.lemma_6_1_density`](GlobalOptimality/ExteriorDensity.lean) | The two translated-disc bounds and the lower bound for exterior density, with both estimates valid at 900. |
| Proposition 6.2 | [`Arrangement.three_radii`](GlobalOptimality/Main.lean), [`proposition_6_2`](GlobalOptimality/RadiusResults.lean) | All three radii occur, $s<1.7$ and $q\ge17/2$. |
| Corollary 7.1 | [`Candidate.exclude_two`, `Arrangement.radius_reduction`](GlobalOptimality/Main.lean), [`radius_reduction`](GlobalOptimality/RadiusResults.lean) | The small-disc branch is impossible. The remaining sizes have $75<R<900$, $1/\sqrt2\le s<1.7$ and $\sqrt{17/2}\le r<R$. |
| Proposition 8.1 | [`Critical.proposition_8_1`](GlobalOptimality/CriticalSquares.lean) and [`Critical.critical_margins`](GlobalOptimality/CriticalConsequences.lean) | At most 32 sites, the two critical inequalities, and both numerical margins in the long bands. |

The initial comparison uses [boundary counts](GlobalOptimality/ColumnTariffs.lean), [translated-disc bounds](GlobalOptimality/InitialCapData.lean) and [case trees](GlobalOptimality/InitialTree.lean). There are 16 small-radius ranges and 14 outer ranges. Branches split at a squared middle radius or at a large radius. The [tail argument](GlobalOptimality/InitialTail.lean) treats the remaining middle radii.

For $75\le R\le900$, [PackedBounded](GlobalOptimality/PackedBounded.lean) proves the uniform bound $3.141592R^2+0.54R$. For $R\ge900$, [FourierDiscrepancy](GlobalOptimality/FourierDiscrepancy.lean) proves the bound with coefficient $0.1073$ on the perimeter. [PackedGamma](GlobalOptimality/PackedGamma.lean) supplies the four sharper coefficients used later.

In the critical interval $17/2\le q\le581/64$, the [union estimate](GlobalOptimality/CriticalSending.lean) handles overlapping footprints. Each exterior site reached by at least one middle disc is counted once. [CriticalSamples](GlobalOptimality/CriticalSamples.lean) proves the pair-density limit. The [simultaneous limits](GlobalOptimality/CriticalConsequences.lean) for the other counts are taken along one sequence of squares. Lean proves

$$
 E=U+H_n+H_f,\qquad 2U\le60J+27H_f+9I',\qquad
 I'\le\frac{1+5.24/R}{5.38}\mathcal L .
$$

Here $E$ counts exterior sites, $U$ the ones reached by a middle disc, and $H_n,H_f$ the near and far misses. The remaining symbols are the middle-disc density $J$, pair density $I'$ and large-disc perimeter per unit area $\mathcal L$. [ArcBridge](GlobalOptimality/ArcBridge.lean) converts the packed moving-arc calculation into ordinary inequalities for seven bands of 256 slope bins each. For $250\le R\le900$ the lower bound for $30D$ is $1-Q+0.165\mathcal L$. For $R\ge900$ it is $1-Q+0.7177\mathcal L$. The main proof uses [`Critical.exclude_critical`](GlobalOptimality/CriticalConsequences.lean) directly.

## Section 9. Areas of triangles of middle centres

The notation $D$ here is local to a triangle and means twice its area. [Interior.lean](GlobalOptimality/Interior.lean) defines `Face`, `Charge`, the doubled area, Heron's polynomial and the comparison function. [PaperLemmas.lean](GlobalOptimality/PaperLemmas.lean) collects three statements in the paper's numbering.

| Paper | Lean | Conclusion |
| --- | --- | --- |
| Lemma 9.1 | `Interior.lemma_9_1` | The first angular test and the restrictions in (9.3) on a possible failure, including the bound by $s_1$. |
| Lemma 9.2 | `Interior.lemma_9_2`, `Interior.Charge.excess_of_failure` | The cap on the largest squared side and the excess bound in (9.4). |
| Lemma 9.3 | `Interior.lemma_9_3`, `Interior.difference_lower` | Strict increase in each squared side and the simultaneous lower-endpoint test. |

**How the use of Proposition 9.4 changes.** The paper tabulates 988 weighted rows for four applications. Lean proves the needed weighted face inequalities with its own lists and subdivisions. The corresponding proofs are [`Cells.Cut.paid` and `Cells.marked`](GlobalOptimality/MarkedVerified.lean) for the two-site branch and [`Cells.Cut.paid_price`](GlobalOptimality/CellPriced.lean) with [`Prices.Window.refined`](GlobalOptimality/PriceWeighted.lean) for the subsequent comparisons. This changes the auxiliary finite statements while proving the same global theorem.

- The two-site branch uses [128 direct intervals](GlobalOptimality/GapData.lean) and [195 weighted rows](GlobalOptimality/WeightedData.lean), in addition to the critical and large-radius arguments.
- The later comparisons use 142 refined rows among the 524 rows below. The other rows use a direct count or a uniform ratio bound.
- [CellTrace](GlobalOptimality/CellTrace.lean) checks both children of a split. [CellChart](GlobalOptimality/CellChart.lean) relates the coordinates to the physical triangle. [CellSegment](GlobalOptimality/CellSegment.lean) and [CellPriced](GlobalOptimality/CellPriced.lean) justify the local estimates. [MixedPacking](GlobalOptimality/MixedPacking.lean) handles faces containing other types of vertices.

## Sections 10–13. The last radius comparisons

| Paper | Lean | Conclusion |
| --- | --- | --- |
| §§10–11, Proposition 10.1 | [`proposition_10_1`](GlobalOptimality/RadiusResults.lean), [`Prices.Tables.areas`](GlobalOptimality/PriceReduction.lean) | $110<R<460$, $1/\sqrt2\le s<1$, $\sqrt{25/2}\le r<14$. The area argument already yields $R>200$. |
| §12, Proposition 12.1 | [`proposition_12_1`](GlobalOptimality/RadiusResults.lean), [`Prices.Tables.chord`](GlobalOptimality/PriceReduction.lean) | $200<R<345$. The chord calculation handles $r\le11.5$. The high four-site range handles larger middle radii. |
| §13, Lemma 13.1 | [`ShortFace.lemma_13_1`](GlobalOptimality/PaperLemmas.lean), [`ShortFace.trapped`, `radius_bound`, `size_eq`](GlobalOptimality/Trapped.lean) | A fourth disc meeting the open triangle is wholly inside it and has radius $s$. There is no such disc when $\rho<r+s$. |
| §13, summation and conclusion | [PriceAllocation](GlobalOptimality/PriceAllocation.lean), [PriceIncidences](GlobalOptimality/PriceIncidences.lean), [PricePayments](GlobalOptimality/PricePayments.lean) and [`Prices.Tables.exclude`](GlobalOptimality/PriceReduction.lean) | Charges are paid without reusing a loss. The remaining rectangle gives a contradiction, even at equality in the proposed score. |

[CandidateRanges](GlobalOptimality/CandidateRanges.lean) applies the straight-row estimates. [CollarRatio](GlobalOptimality/CollarRatio.lean) and [RatioCertificates](GlobalOptimality/RatioCertificates.lean) give the ratio reduction. [CollarBound](GlobalOptimality/CollarBound.lean) checks the two-large-disc comparison. The four-chord calculation uses [ChordFrame](GlobalOptimality/ChordFrame.lean) to absorb the quadratic centre terms into one extra coordinate. This leaves affine inequalities with rational bounds. [ChordVerified](GlobalOptimality/ChordVerified.lean) assembles 231 integer-index cases from 689 through 919, with separate checks for open and closed endpoints. [DirectionCertificates](GlobalOptimality/DirectionCertificates.lean) also verifies the earlier list of 270 directional substitutions independently. The main argument uses the 231 integer cases.

### The eight ranges checked in Lean

The column $k$ is an upper bound on the number of sites in one small disc. The third column is a rational lower bound on its radius. Each row below contains a list of intervals of $q$. Each such interval has its own subdivision of $R$, so the last column counts rectangles. The different applications can overlap.

| Field of `Prices.Tables` | $k$ | Lower bound on $s$ | Range of $R$ | Range of $q$ | Intervals of $q$ | Rectangles |
| --- | ---: | ---: | --- | --- | ---: | ---: |
| `fourLow` | 4 | 0.707 | [75, 460) | [9.5, 12.5) | 22 | 48 |
| `fourHigh` | 4 | 0.707 | [75, 460) | [132.25, 196) | 1 | 1 |
| `four` | 4 | 0.707 | [75, 345) | [12.5, 196) | 125 | 341 |
| `five` | 5 | 1 | [75, 235) | [9.5, 900) | 114 | 264 |
| `sixLow` | 6 | 1.118 | [75, 235) | [9.5, 12.5) | 9 | 16 |
| `six` | 6 | 1.118 | [75, 190) | [12.5, 576) | 115 | 260 |
| `seven` | 7 | 1.25 | [75, 135) | [9.5, 289) | 75 | 129 |
| `nine` | 9 | 1.408 | [75, 95) | [9.5, 144) | 63 | 63 |
| **Total** | | | | | **524** | **1,122** |

[CertificateInventory.lean](GlobalOptimality/CertificateInventory.lean) checks these figures against the lists used in the proof. The theorem `Prices.region_inventory` checks all eight ranges. The theorem `Prices.inventory` checks the totals of 524 intervals and 1,122 rectangles, including 376 direct disc counts, 142 refined face estimates and six ratio bounds. The theorem `Cells.WeightedCases.inventory` checks the 128 and 195 counts in the two-site branch. [PriceGrid](GlobalOptimality/PriceGrid.lean) defines the tests. The endpoints of $q$ have denominator 262144 and the price $\mu$ has denominator 3000000. [PriceSelect](GlobalOptimality/PriceSelect.lean) proves that a candidate satisfying the stated bounds lies in a checked window. [PriceRate](GlobalOptimality/PriceRate.lean) turns the rational endpoint tests into the real inequality. The final comparison uses the same four-site table that establishes the lower endpoint in the area stage.

### What Lean trusts

The 898 subdivision trees are stored as hexadecimal blocks of up to 256 bytes in the case modules. [CertificateData](GlobalOptimality/CertificateData.lean) reads the length and value of each tagged record, including records split across blocks. [CellCertificates](GlobalOptimality/CellCertificates.lean) decodes two trees for each of the 195 weighted rows and 142 refined rows. [InitialCertificates](GlobalOptimality/InitialCertificates.lean) decodes the 224 preliminary comparisons. Each decoder requires one complete tree and consumes the entire input. The kernel checks the resulting tree with `Cells.Tree.check` or `Initial.Tree.ok`.

The witnesses are Lean data. Their proofs use exact arithmetic including kernel reduction with `decide +kernel`. A successful computation is connected to real geometry by the soundness proofs. No assertion about the outcome of an external program is an input to `global_optimality`.

The library retains the earlier conditional statements, including [`global_optimality_of_estimates`](GlobalOptimality/Result.lean), [PaperPricing](GlobalOptimality/PaperPricing.lean) and [PaperTriangles](GlobalOptimality/PaperTriangles.lean). These allow comparisons with the separate stages in the paper. The unconditional theorem uses the combined ranges above. Importing [Main.lean](GlobalOptimality/Main.lean) suffices for the score theorem on arrangements. Importing [GlobalOptimality.lean](GlobalOptimality.lean) also gives the other formulations and the auxiliary results.
