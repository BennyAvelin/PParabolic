# PParabolic

[![Source checks](https://github.com/BennyAvelin/PParabolic/actions/workflows/checks.yml/badge.svg?branch=main)](https://github.com/BennyAvelin/PParabolic/actions/workflows/checks.yml)
[![Build and axiom audit](https://github.com/BennyAvelin/PParabolic/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/BennyAvelin/PParabolic/actions/workflows/build.yml)
[![Lean](https://img.shields.io/badge/Lean-v4.33.1-blue)](lean-toolchain)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![arXiv](https://img.shields.io/badge/arXiv-2610.26466v1-b31b1b.svg)](https://arxiv.org/abs/2610.26466v1)
[![arXiv](https://img.shields.io/badge/arXiv-2610.06497-b31b1b.svg)](https://arxiv.org/abs/2610.06497)

PParabolic is a Lean 4 library for the evolutionary p-Laplace equation

```math
u_t = \nabla\cdot(|\nabla u|^{p-2}\nabla u).
```

It also treats equations with measurable coefficients of the form

```math
u_t = \nabla\cdot\mathcal A(x,t,\nabla u).
```

The library develops weak space-time formulations and function spaces,
Cauchy–Dirichlet evolution, comparison and regularity estimates, superparabolic
functions and their Riesz measures, obstacle potentials and capacities, and the
Perron method on open space-time domains.

Start with `import PParabolic`. Smaller imports are available through topic
modules such as `PParabolic.Equation`, `PParabolic.Existence`,
`PParabolic.Regularity`, `PParabolic.Capacity`, `PParabolic.Perron`, and
`PParabolic.Coefficient`. See the [library root](PParabolic.lean) for the public
module organization.

## Authors

- Benny Avelin, Department of Mathematics, Uppsala University, Sweden
- Mikko Parviainen, Department of Mathematics and Statistics, University of
  Jyväskylä, Finland

## Documentation

The [package overview](docs/OVERVIEW.md) introduces the mathematical areas and
their connections. The [main results](docs/THEOREMS.md) collect the Wiener
criteria, Perron resolutivity, geometric applications, soda-can results, and
foundations. The measurable-coefficient results are also summarized below. The
[theorem and definition catalogue by area](docs/theorems/README.md) lists
the public API statements and their release audit status. The
[references](docs/REFERENCES.md) list the manuscript and works cited in the catalogue.

## Citation

The library formalizes results from B. Avelin and M. Parviainen,
[*Wiener’s criterion and resolutivity for the p-parabolic equation*](https://arxiv.org/abs/2610.26466v1) (arXiv:2610.26466v1),
and [*Regularity of soda-can domains for the p-parabolic equation*](https://arxiv.org/abs/2610.06497).

The measurable-coefficient results below belong to the forthcoming revision of
arXiv:2610.26466. A record of deviations will accompany the revised manuscript.

## Wiener criterion

For spatial dimension `n ≥ 2` and exponents
$`p\in(2n/(n+1),2)\cup(2,\infty)`$, the library characterizes Perron
regularity at the origin of a bounded open space-time domain whose boundary
contains the origin. The
potential criterion uses a series of capacitary potentials on prescribed
cylinders. The intrinsic criterion uses capacity at height-dependent scales.
In both criteria, regularity is equivalent to divergence at every positive
obstacle height. The intrinsic certificate also gives a reciprocal-integer
height test with the same reception constants.

- `PParabolic.wienerCriterion` gives the potential criterion in
  [PotentialCriterion.lean](PParabolic/Boundary/API/PotentialCriterion.lean).
- `PParabolic.intrinsicWienerCertificate_exists`,
  `PParabolic.wienerCriterion_intrinsic`, and
  `PParabolic.wienerCriterion_intrinsic_reciprocal` give the intrinsic
  certificate and its two tests in
  [IntrinsicCriterion.lean](PParabolic/Boundary/API/IntrinsicCriterion.lean).

The library also proves Perron resolutivity for continuous data on the full
boundary of a nonempty bounded open domain in positive spatial dimension.
Geometric applications include exterior cones, Lipschitz graphs, power domains,
logarithmic tubes, and the soda-can classification and barrier results. For
example, see `PParabolic.isResolutive` in
[Resolutivity.lean](PParabolic/Perron/API/Resolutivity.lean),
`PParabolic.Examples.exteriorCone_regular` in
[ExteriorCone.lean](PParabolic/Examples/API/ExteriorCone.lean),
`PParabolic.Examples.lipschitzGraph_regular_degenerate` in
[LipschitzGraph.lean](PParabolic/Examples/API/LipschitzGraph.lean),
`PParabolic.Examples.powerDomain_regular_iff_degenerate` in
[PowerDomain.lean](PParabolic/Examples/API/PowerDomain.lean), and
`PParabolic.Examples.logTube_regular` in
[LogTube.lean](PParabolic/Examples/API/LogTube.lean).

## Measurable coefficients

The results use a Carathéodory field $`\mathcal A(x,t,\xi)`$ with coercivity,
$`p`$-growth, strict monotonicity, and oddness in the gradient variable. The
Wiener results also require quantitative monotonicity for $`p\gt 2`$.
Resolutivity assumes a uniform continuity bound in the gradient variable.

### Wiener criteria with measurable coefficients

Theorem 1.3 of the forthcoming revision treats $`n\ge 2`$ and
$`p\in(2n/(n+1),2)\cup(2,\infty)`$. It characterizes Perron regularity at the
origin of a bounded open space-time domain whose boundary contains the origin.
Each form tests divergence at every positive obstacle height. The intrinsic
and capacity-difference forms also admit a reciprocal-integer height test.

`PParabolic.Coefficient.wienerCriterion` uses normalized values of the compact potential on prescribed cylinders. [WienerCriterion.lean](PParabolic/Coefficient/Wiener/Criterion/WienerCriterion.lean#L28)

```lean
theorem wienerCriterion (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) :
    IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
      ∀ (a : ℝ) (ha : 0 < a),
        DivergesWienerSeries (potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha)
```

`PParabolic.Coefficient.wienerCriterion_intrinsic` uses capacities at height-dependent scales, with constants uniform over fields with the same structural bounds. [WienerCriterionIntrinsic.lean](PParabolic/Coefficient/Wiener/Criterion/WienerCriterionIntrinsic.lean#L29)

```lean
theorem wienerCriterion_intrinsic (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar),
      ∀ (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier),
        (IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
          ∀ (a : ℝ) (ha : 0 < a), DivergesWienerSeries
            (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha)) ∧
        (IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
          ∀ (k : ℕ) (hk : 0 < k), DivergesWienerSeries
            (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC
              (1 / (k : ℝ)) (by positivity)))
```

`PParabolic.Coefficient.wienerCriterion_capacityDifference` uses normalized capacity differences obtained by adding a receiving time slice. [WienerCriterionCapacityDifference.lean](PParabolic/Coefficient/Wiener/Criterion/WienerCriterionCapacityDifference.lean#L28)

```lean
theorem wienerCriterion_capacityDifference (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) :
    (IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
      ∀ (a : ℝ) (ha : 0 < a), DivergesWienerSeries
        (capacityDifferenceWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha)) ∧
    (IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
      ∀ (k : ℕ) (hk : 0 < k), DivergesWienerSeries
        (capacityDifferenceWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
          (1 / (k : ℝ)) (by positivity)))
```

### Perron resolutivity with measurable coefficients

Theorem 1.5 of the forthcoming revision gives equality of the upper and lower
Perron envelopes for every continuous datum on the full boundary of a nonempty
bounded open domain, for $`n\ge 1`$ and $`p\gt 1`$.

`PParabolic.Coefficient.isResolutive` takes a field with the global resolutivity structure. [IsResolutive.lean](PParabolic/Coefficient/Resolutivity/IsResolutive.lean#L22)

```lean
theorem isResolutive (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsResolutivityStructure p ν Λ A]
    (Θ : PerronDomain n) (f : C(frontier Θ.carrier, ℝ)) :
    IsResolutive p A Θ f
```

`PParabolic.Coefficient.isResolutive_of_local` requires the structure only on the open domain. [IsResolutiveOfLocal.lean](PParabolic/Coefficient/Resolutivity/IsResolutiveOfLocal.lean#L21)

```lean
theorem isResolutive_of_local (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    (Θ : PerronDomain n) (hA : IsLocalResolutivityStructure p ν Λ Θ.carrier A)
    (f : C(frontier Θ.carrier, ℝ)) : IsResolutive p A Θ f
```

### Compact potentials and parabolic capacity

Under the Wiener structure assumptions, the compact-obstacle balayage has a
unique height-bounded real representative on the continuation cylinder. The
parabolic capacity is a unique finite mass. It is both the Riesz mass of the
potential on the compact set and the supremum of admissible source masses.
These constructions support the coefficient Wiener criteria in Section 7 of
the forthcoming revision.

`PParabolic.Coefficient.existsUnique_compactPotential` establishes existence and uniqueness of the representative. [ExistsUniqueCompactPotential.lean](PParabolic/Coefficient/Capacity/ExistsUniqueCompactPotential.lean#L26)

```lean
theorem existsUnique_compactPotential (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n) :
    ∃! v : continuation d.domain d.bottom → ℝ,
      ∀ z, (v z : EReal) = Internal.continuationReduction p A d z ∧ v z ∈ Icc 0 d.height
```

`PParabolic.Coefficient.compactPotential_characterization` identifies the chosen compact potential by that property. [CompactPotentialCharacterization.lean](PParabolic/Coefficient/Capacity/CompactPotentialCharacterization.lean#L26)

```lean
theorem compactPotential_characterization (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n)
    (v : continuation d.domain d.bottom → ℝ) :
    (∀ z, (v z : EReal) = Internal.continuationReduction p A d z ∧ v z ∈ Icc 0 d.height) ↔
      v = compactPotential hn p hp ν Λ ν₁ A d
```

`PParabolic.Coefficient.existsUnique_parabolicCapacity` establishes existence and uniqueness of the capacity with both mass descriptions. [ExistsUniqueParabolicCapacity.lean](PParabolic/Coefficient/Capacity/ExistsUniqueParabolicCapacity.lean#L26)

```lean
theorem existsUnique_parabolicCapacity (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n) :
    ∃! m : ℝ, IsRealCapacity p A d m ∧
      ENNReal.ofReal m = sSup (admissibleCapacityMasses p A d) ∧
      ∃ (μ : Measure (continuation d.domain d.bottom)) (u : Space n × ℝ → ℝ),
        (∀ z : continuation d.domain d.bottom,
          (u z.val : EReal) = Internal.continuationReduction p A d z ∧ u z.val ∈ Icc 0 d.height) ∧
        IsRieszMeasure p A (continuation d.domain d.bottom) u μ ∧
        HasZeroReferenceValues p d.domain d.bottom u ∧
        μ.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
        ENNReal.ofReal m = μ (Subtype.val ⁻¹' d.compactSet)
```

`PParabolic.Coefficient.parabolicCapacity_characterization` identifies the chosen parabolic capacity by those descriptions. [ParabolicCapacityCharacterization.lean](PParabolic/Coefficient/Capacity/ParabolicCapacityCharacterization.lean#L26)

```lean
theorem parabolicCapacity_characterization (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n) (m : ℝ) :
    (IsRealCapacity p A d m ∧
      ENNReal.ofReal m = sSup (admissibleCapacityMasses p A d) ∧
      ∃ (μ : Measure (continuation d.domain d.bottom)) (u : Space n × ℝ → ℝ),
        (∀ z : continuation d.domain d.bottom,
          (u z.val : EReal) = Internal.continuationReduction p A d z ∧ u z.val ∈ Icc 0 d.height) ∧
        IsRieszMeasure p A (continuation d.domain d.bottom) u μ ∧
        HasZeroReferenceValues p d.domain d.bottom u ∧
        μ.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
        ENNReal.ofReal m = μ (Subtype.val ⁻¹' d.compactSet)) ↔
      m = parabolicCapacity hn p hp ν Λ ν₁ A d
```

## Release audit

The [theorem index](Audit/Release/theorems.json) lists 127 statements. The
comparator covers 114 frozen theorem exports and six headline or API statements.
Seven further statements are included only in the axiom audit. The index gives each
statement's source module and audit category. [Comparator coverage](Audit/COVERAGE.md)
lists all 120 targets across 21 groups and records their reviewed trust and
visibility edges.

## Build and verify

The repository pins Lean to `leanprover/lean4:v4.33.1` and Mathlib to commit
`0df444a360eaa60ab8c11dca51a86af692955474` in
[lake-manifest.json](lake-manifest.json). From a fresh checkout, install Elan
and run:

```sh
lake exe cache get
lake build
```

The first command downloads Mathlib's precompiled artifacts. If they are not
available, Lake builds the required dependencies from source. The source and
release metadata checks run with:

```sh
python3 scripts/ci/check_release.py
```

The dedicated axiom audit checks all 127 indexed results:

```sh
lake -v build Audit.Release.Axioms
```

The source check rejects proof holes outside the comparator Challenges. The
axiom target checks and prints every indexed statement's dependencies. It
fails if any result uses an axiom outside Lean's standard set
`propext`, `Quot.sound`, and `Classical.choice`.

## Local comparator

The comparator is run locally and is not part of continuous integration. It
checks exact elaborated statement equality, the permitted axiom set, and replay
by Lean's kernel and NanoDa. A Challenge's locked import closure can include
library proof modules as well as definition modules. The [import lock](Audit/Release/challenge_imports.lock)
lists the closure contents, and [Comparator coverage](Audit/COVERAGE.md) describes reviewed exceptions. Three challenged results
across two Challenge groups also include their target theorem's own source module:
`PParabolic.GeneralReference.Capacity.CapacitaryMeasureCharacterization`,
`PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded`,
and
`PParabolic.Supersolutions.WeakFormulation.ExistsUniqueRieszMeasureOfIsSuperparabolic`.
These modules are explicit trusted inputs. The coefficient Wiener groups also
use the compact-potential and parabolic-capacity existence theorems through the
respective term definitions. The comparator still checks exact statements,
replays each Solution, and checks its axioms.

The 37 original frozen definitions used by the comparator statements have been
statement-audited. The classification and barrier challenges also use the
public example-domain definition `PParabolic.Examples.cuspDomain`; the barrier
challenges use the separately sealed definition anchor
`PParabolic.IsTraditionalBarrier`. The five additional p-Laplace Wiener
headline definitions, `IsRegularBoundaryPoint`, `upperPerronEnvelope`,
`potentialWienerTerm`, `intrinsicWienerTerm`, and `IsWienerExponent`, have also
been checked against arXiv v1 on the manuscript inputs. They remain outside the
frozen comparator definition set. The coefficient challenges use separately
frozen vocabulary for the Wiener series and the compact potential and capacity.
A Mathlib-only potential-criterion showcase is not included in the comparator
surface.

Run the comparator on Linux as a non-root user with a working systemd user
session. The runner starts each group through `systemd-run --user` with Unix
socket access restricted, following the comparator's documented isolation
requirements. The runner processes groups sequentially and creates a fresh
temporary Lake replay project for each one. Each project gets only that
group's `Audit` sources and starts with an empty Audit build tree. It reuses
the compiled production library and dependency artifacts. The
`Audit/Release/challenge_imports.lock` file records the reviewed comparator
groups and each Challenge's transitive PParabolic imports; the source check
requires the discovered groups and import closures to match this lock. The
challenge sources, their locked production import closures, the Lake
configuration, and the pinned tool builds are trusted inputs; do not compile
a potentially adversarial solution before the comparator run.

In the checkout containing the Challenge sources, run `lake exe cache get`
and `lake build PParabolic` before starting the runner. These commands provide
the dependency and production artifacts reused by each replay project.

Build Comparator with the pinned Lean toolchain, build `lean4export` for that
Lean version, and build Landrun and NanoDa from their pinned source revisions
and documented prerequisites. Set their executable paths before running the
comparator. The runner discovers each `Audit/*/comparator.json`, processes one
group at a time, and writes a log and JSON receipt for each group to the chosen
output directory. Receipts label the source revisions as expected revisions
and record the selected toolchain's Lake and Lean executable paths, SHA-256
identities, and versions separately. They also record the comparator tool
paths and hashes; these identities do not attest to the build provenance of
those executables. GNU time runs inside the transient systemd unit so the
recorded peak memory belongs to the replay process tree.

| Tool | Pinned revision |
| --- | --- |
| [Comparator](https://github.com/leanprover/comparator) | `3927ad383f208ae977c340a91c48ac9b497d2097` |
| [lean4export](https://github.com/leanprover/lean4export) | `15f6055e299ad5b89345e533cc2192f4cc00f659` |
| [Landrun](https://github.com/Zouuup/landrun) | `62823c05e58ec22c1f91b4c8468318c1f97f2d32` |
| [NanoDa](https://github.com/ammkrn/nanoda_lib) | `6ae1f0cd962f081f6c423454c5da729d841236a7` |

Set `COMPARATOR_BIN`, `COMPARATOR_LEAN4EXPORT`, `COMPARATOR_NANODA`,
`LANDRUN_REAL`, and `COMPARATOR_LANDRUN` to the corresponding executable paths
and the checked-in `Audit/landrun-argv-shim.sh`, then run:

```sh
scripts/ci/run_comparator.sh ./comparator-receipts
```

The pinned comparator parses each Solution export from an in-memory string.
The largest observed Solution export was about 2.65 GB, and the highest
expression-record count was about 47 million. The isolated buffered
parse-and-match peaked at 15.3 GiB for `StationaryCylinder`, and several groups
exceeded a 12 GiB limit in that step. With export, streaming statement match,
and kernel replays run separately for the larger groups, both Lean and NanoDa
passed under 12 GiB for all 21 groups. The highest measured peak for
streaming statement matching was about 7.0 GiB. To run the largest groups with
the pinned comparator as is, plan for about 20 GB of memory; this figure is an
estimate, not a measurement.

## License and credits

PParabolic code is released under the Apache License, Version 2.0. It contains
code adapted from the following third-party projects, each licensed under the
Apache License, Version 2.0. The affected files say so in their headers, and
the corresponding license texts are in [licenses/](licenses/).

- CoarseGraining: a Lean 4 formalization of Coarse-Graining Theory for
  Elliptic Equations, by Scott Armstrong, Tuomo Kuusi et al.
  ([repository](https://github.com/scottnarmstrong/CoarseGraining),
  [license](licenses/CoarseGraining-APACHE-2.0.txt)).
- nemytskii-lebesgue, by madvorak
  ([repository](https://github.com/madvorak/nemytskii-lebesgue),
  [license](licenses/NemytskiiLebesgue-APACHE-2.0.txt)).
- utilities-zcu, by madvorak
  ([repository](https://github.com/madvorak/utilities-zcu),
  [license](licenses/UtilitiesZCU-APACHE-2.0.txt)).

Some proofs adapt arguments from [Mathlib](https://github.com/leanprover-community/mathlib4),
also licensed under the Apache License, Version 2.0; those files credit the
original Mathlib authors. See [NOTICE](NOTICE) and [LICENSE](LICENSE).
