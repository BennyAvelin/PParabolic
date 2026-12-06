# PParabolic

[![Source checks](https://github.com/BennyAvelin/PParabolic/actions/workflows/checks.yml/badge.svg?branch=main)](https://github.com/BennyAvelin/PParabolic/actions/workflows/checks.yml)
[![Build and axiom audit](https://github.com/BennyAvelin/PParabolic/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/BennyAvelin/PParabolic/actions/workflows/build.yml)
[![Lean](https://img.shields.io/badge/Lean-v4.33.1-blue)](lean-toolchain)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![arXiv](https://img.shields.io/badge/arXiv-2610.26466-b31b1b.svg)](https://arxiv.org/abs/2610.26466)
[![arXiv](https://img.shields.io/badge/arXiv-2610.06497-b31b1b.svg)](https://arxiv.org/abs/2610.06497)

PParabolic is a Lean 4 library for the evolutionary p-Laplace equation

```math
u_t = \nabla\cdot(|\nabla u|^{p-2}\nabla u).
```

It develops weak space-time formulations and function spaces, Cauchy–Dirichlet
evolution, comparison and regularity estimates, superparabolic functions and
their Riesz measures, obstacle potentials and capacities, and the Perron method
on open space-time domains. The Wiener criterion is a headline result.

Start with `import PParabolic`. Smaller imports are available through topic
modules such as `PParabolic.Equation`, `PParabolic.Existence`,
`PParabolic.Regularity`, `PParabolic.Capacity`, and `PParabolic.Perron`. The
[library root](PParabolic.lean) lists the public module organization.

## Authors

- Benny Avelin, Department of Mathematics, Uppsala University, Sweden
- Mikko Parviainen, Department of Mathematics and Statistics, University of
  Jyväskylä, Finland

## Documentation

The [package overview](docs/OVERVIEW.md) introduces the mathematical areas and
their connections. The [main results](docs/THEOREMS.md) collect the Wiener
criteria, Perron resolutivity, geometric applications, soda-can results, and foundations. The
[theorem and definition catalogue by area](docs/theorems/README.md) lists
the public API statements and their release audit status. The
[references](docs/REFERENCES.md) list the manuscript and works cited in the catalogue.

The library formalizes results from B. Avelin and M. Parviainen,
[*Wiener’s criterion and resolutivity for the p-parabolic equation*](https://arxiv.org/abs/2610.26466),
and [*Regularity of soda-can domains for the p-parabolic equation*](https://arxiv.org/abs/2610.06497).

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

The [theorem index](Audit/Release/theorems.json) lists 118 statements: 107
frozen theorem exports and six headline or API statements in the comparator,
plus five statements included only in the axiom audit. Each entry gives its
source module and audit category. [Comparator coverage](Audit/COVERAGE.md)
lists the 16 comparator groups and records their reviewed trust and visibility
edges.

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

The dedicated axiom audit checks all 118 indexed results:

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
These modules are explicit trusted inputs. Their presence does not bypass exact statement comparison,
Lean kernel replay of each Solution, or the permitted-axiom check.

The 37 frozen definitions used by the comparator statements have been
statement-audited. The classification and barrier challenges also use the
public example-domain definition `PParabolic.Examples.cuspDomain`; the barrier
challenges use the separately sealed definition anchor
`PParabolic.IsTraditionalBarrier`. Several definitions used by the Wiener
headline statements are outside the frozen set:
`IsRegularBoundaryPoint`, `upperPerronEnvelope`, `potentialWienerTerm`,
`intrinsicWienerTerm`, and `IsWienerExponent`. They have not been separately
audited as definitions for this release. A Mathlib-only potential-criterion
showcase is not included in the comparator surface.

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
