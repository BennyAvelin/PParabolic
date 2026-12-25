# PParabolic: package overview

PParabolic formalizes results for the evolutionary $`p`$-Laplace equation

```math
u_t = \nabla\cdot(|\nabla u|^{p-2}\nabla u).
```

The library also treats equations with measurable coefficients of the form

```math
u_t = \nabla\cdot\mathcal A(x,t,\nabla u).
```

The library develops weak space-time formulations, function spaces, solution construction, comparison and regularity estimates, superparabolic functions and their Riesz measures, obstacle potentials, capacities, Perron envelopes, and boundary criteria. See the [main results](THEOREMS.md) for the Wiener criteria, Perron resolutivity, geometric applications, the soda-can classification and barriers, and foundations. The [theorem and definition catalogue by area](theorems/README.md) records the public statements together with their source declarations and release audit status.

The [references](REFERENCES.md) list the works cited in the catalogue. The p-Laplace results are cited from the posted [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1). The coefficient Wiener criteria and Perron resolutivity belong to the forthcoming revision of arXiv:2610.26466.

The project uses Lean v4.37.1 and the Mathlib revision in the [Lake manifest](../lake-manifest.json). See the [build and audit instructions](../README.md#build-and-verify) and the [Palomar entries](../README.md#palomar-entries).

## How the areas fit together

The equation and function-space modules provide the weak formulations and energy classes used in solution construction. Comparison and regularity results control those solutions and their limits. The supersolution and obstacle theories supply potentials and measures from which capacities are defined. Perron theory constructs upper and lower envelopes for boundary data. In dimension at least two and for exponents in the Wiener range, the Wiener criteria characterize regularity at the origin of a bounded open set with the origin on its boundary. The examples include applications of these criteria to explicit space-time domains.

The package root imports the main area modules. A focused import such as `import PParabolic.Capacity` is available when an application needs only one area.

## Areas

### Analysis

Analysis contains the basic exponent ranges and the functional-analytic, measure-theoretic, and geometric tools used throughout the library. The exponent predicates distinguish the energy range from the range used in the Wiener criteria. See [`PParabolic.isEnergyExponent_iff`](theorems/Analysis.md#theorem-pparabolic-isenergyexponent-iff-03cdd58f) and [`PParabolic.isWienerExponent_iff`](theorems/Analysis.md#theorem-pparabolic-iswienerexponent-iff-83170144). Other areas build on these analytic foundations.

### Boundary

Boundary collects regularity statements and the potential and intrinsic Wiener criteria. The potential criterion tests nonsummability of the potential series at every positive height. The intrinsic criteria test nonsummability of the intrinsic series either at every positive height or at every height $`1/k`$ for positive integers $`k`$. Both intrinsic tests use the same data from a certificate whose existence is proved for each admissible dimension and exponent. These results use the Perron boundary predicate and capacity estimates. See [`PParabolic.wienerCriterion`](theorems/Boundary.md#theorem-pparabolic-wienercriterion-64ac8661), [`PParabolic.wienerCriterion_intrinsic`](theorems/Boundary.md#theorem-pparabolic-wienercriterion-intrinsic-1300852b), [`PParabolic.wienerCriterion_intrinsic_reciprocal`](theorems/Boundary.md#theorem-pparabolic-wienercriterion-intrinsic-reciprocal-bedce8c1), and [`PParabolic.intrinsicWienerCertificate_exists`](theorems/Boundary.md#theorem-pparabolic-intrinsicwienercertificate-exists-86ecca71).

### Capacity

Capacity defines finite-cylinder parabolic capacity, capacitary measures, intrinsic Wiener terms, and results about capacitary potentials. Its statements use the exponent range and the reference-domain and potential constructions. See [`PParabolic.parabolicCapacity`](theorems/Capacity.md#theorem-pparabolic-paraboliccapacity-ad8242dd), [`PParabolic.capacitaryPotential_isSuperparabolic`](theorems/Capacity.md#theorem-pparabolic-capacitarypotential-issuperparabolic-58e8726f), and [`PParabolic.capacitaryPotential_finiteUnion_saturation`](theorems/Boundary.md#theorem-pparabolic-capacitarypotential-finiteunion-saturation-5791df7b).

### Coefficient

Coefficient develops the Wiener criteria and Perron resolutivity for measurable coefficients. Under the Wiener structure assumptions, it constructs the unique height-bounded real compact potential and the unique real parabolic capacity. The capacity equals both the Riesz mass on the compact set and the supremum of admissible source masses. The existence and uniqueness theorems and the characterizations of the selected objects are in the [coefficient catalogue](theorems/Coefficient.md).

For $`n\ge 2`$ and $`p\in(2n/(n+1),2)\cup(2,\infty)`$, the coefficient Wiener criteria characterize regularity at the origin by divergence of the potential, intrinsic, or capacity-difference series at every positive height. The last two also have reciprocal-integer height tests. See [`PParabolic.Coefficient.wienerCriterion`](theorems/Coefficient.md#theorem-pparabolic-coefficient-wienercriterion-f9f43b7c), [`PParabolic.Coefficient.wienerCriterion_intrinsic`](theorems/Coefficient.md#theorem-pparabolic-coefficient-wienercriterion-intrinsic-280af29b), and [`PParabolic.Coefficient.wienerCriterion_capacityDifference`](theorems/Coefficient.md#theorem-pparabolic-coefficient-wienercriterion-capacitydifference-f3a70292).

For $`n\ge 1`$ and $`p\gt 1`$, the upper and lower Perron envelopes of continuous full-boundary data agree throughout a nonempty bounded open space-time domain under the resolutivity structure assumptions. The field can satisfy these assumptions globally or just on the domain. See [`PParabolic.Coefficient.isResolutive`](theorems/Coefficient.md#theorem-pparabolic-coefficient-isresolutive-a7c60762) and [`PParabolic.Coefficient.isResolutive_of_local`](theorems/Coefficient.md#theorem-pparabolic-coefficient-isresolutive-of-local-274818f7).

### Comparison

Comparison contains order and difference estimates used to compare weak solutions and supersolutions. These arguments use the equation's weak formulations and the function-space operations on which the estimates are stated. The existence of a negative-part test is stated in [`PParabolic.exists_negative_part_test`](theorems/Comparison.md#theorem-pparabolic-exists-negative-part-test-fc7829f9). The cylinder comparison result is described under [Dirichlet](#dirichlet).

### Dirichlet

Dirichlet covers comparison for the Cauchy–Dirichlet problem on cylinders and its boundary data. For a cylinder over a bounded open Lipschitz domain and $`p\gt 1`$ with $`p\gt 2n/(n+1)`$, a continuous weak subsolution below a continuous weak supersolution on the bottom and lateral boundary stays below it throughout the closed cylinder. Two continuous weak solutions with equal data on that boundary agree throughout the closed cylinder. See [`PParabolic.Supersolutions.Comparison.continuous_local_cylinder_comparison`](theorems/Dirichlet.md#theorem-pparabolic-supersolutions-comparison-continuous-local-cylinder-comparison-bcb80797).

### Elliptic

Elliptic contains stationary $`p`$-harmonic and $`p`$-superharmonic material, elliptic capacity, and elliptic boundary criteria. For $`2\lt p\lt n`$ and a bounded open spatial domain $`D`$ with $`0\in\partial D`$, elliptic regularity at $`0`$ implies parabolic regularity at $`(0,0)`$ in $`D\times(-1,1)`$. The catalogue also records finiteness of the relative elliptic capacity of any compact subset of an open set when $`p\gt 2`$. See [`PParabolic.isRegularBoundaryPoint_stationaryCylinder_of_elliptic`](theorems/Boundary.md#theorem-pparabolic-isregularboundarypoint-stationarycylinder-of-elliptic-f2532600) and [`PParabolic.GeneralReference.ellipticCapacity_lt_top`](theorems/GeneralReference.md#theorem-pparabolic-generalreference-ellipticcapacity-lt-top-c317087c).

### Equation

Equation defines the weak solution and subsolution predicates, the Cauchy–Dirichlet solution class, and results for forcing and reaction terms. It uses the analysis and function-space layers and supplies the formulations used by existence and regularity. See [`PParabolic.IsWeakSolutionWith`](theorems/Equation.md#theorem-pparabolic-isweaksolutionwith-c0edb65c), [`PParabolic.IsCauchyDirichletSolution`](theorems/Equation.md#theorem-pparabolic-iscauchydirichletsolution-7c5dc1a0), and [`PParabolic.Equation.Reaction.exists_measurable_reaction_repair`](theorems/Equation.md#theorem-pparabolic-equation-reaction-exists-measurable-reaction-repair-07c10d61).

### Examples

Examples study specific domains and their boundary regularity, including exterior cones, Lipschitz graphs, power domains, logarithmic tubes, and bottom or terminal slices. They apply the capacity and Wiener results to explicit geometries. See [`PParabolic.Examples.exteriorCone_regular`](theorems/Examples.md#theorem-pparabolic-examples-exteriorcone-regular-849066b8), [`PParabolic.Examples.powerDomain_regular_iff_degenerate`](theorems/Examples.md#theorem-pparabolic-examples-powerdomain-regular-iff-degenerate-7902545b), and [`PParabolic.Examples.logTube_regular`](theorems/Examples.md#theorem-pparabolic-examples-logtube-regular-43c66047).

### Existence

Existence develops weak solutions through approximation and limit arguments, including identifying a distributional time derivative of a limit in the Rothe construction. Its results use the weak formulations, exponent guards, and function spaces. On cylinders over bounded open spatial domains in dimension at least two, the area proves uniqueness of Cauchy–Dirichlet solutions in the energy range with the same initial value and bounded nonincreasing Carathéodory reaction. See [`PParabolic.Existence.Rothe.exists_weak_derivative_of_bounded_limits`](theorems/Existence.md#theorem-pparabolic-existence-rothe-exists-weak-derivative-of-bounded-limits-60ca3633) and [`PParabolic.IsCauchyDirichletSolution.eq`](theorems/Existence.md#theorem-pparabolic-iscauchydirichletsolution-eq-83a1c47d).

### FunctionSpaces

FunctionSpaces defines the Sobolev, Bochner, energy, and Dirichlet classes used by the equation and existence theories. Its API includes embeddings and maps between these spaces. See [`PParabolic.FunctionSpaces.DirichletSpace.toHigherLp`](theorems/FunctionSpaces.md#theorem-pparabolic-functionspaces-dirichletspace-tohigherlp-664dedbb) and [`PParabolic.FunctionSpaces.DirichletSpace.toValueLp`](theorems/FunctionSpaces.md#theorem-pparabolic-functionspaces-dirichletspace-tovaluelp-9a7bacfb).

### GeneralReference

GeneralReference develops capacity data and the associated obstacle, continuation, capacitary potentials, measures, and balayage on reference domains. It brings together the capacity, obstacle, and supersolution interfaces. See [`PParabolic.GeneralReference.existsUnique_capacitaryPotential`](theorems/GeneralReference.md#theorem-pparabolic-generalreference-existsunique-capacitarypotential-539473ab), [`PParabolic.GeneralReference.existsUnique_capacitaryMeasure`](theorems/GeneralReference.md#theorem-pparabolic-generalreference-existsunique-capacitarymeasure-1fc820fd), and [`PParabolic.GeneralReference.balayage_properties`](theorems/GeneralReference.md#theorem-pparabolic-generalreference-balayage-properties-71f05617).

### Manuscript

Manuscript groups source-facing compositions of the main criteria, reception estimates, and geometric applications. Its modules depend on the corresponding theorem areas, including Boundary, GeneralReference, Perron, and Examples. Representative results are [`PParabolic.wienerCriterion`](theorems/Boundary.md#theorem-pparabolic-wienercriterion-64ac8661) and [`PParabolic.Examples.powerDomain_regular_iff_degenerate`](theorems/Examples.md#theorem-pparabolic-examples-powerdomain-regular-iff-degenerate-7902545b). The public root lists the assembled modules in [`PParabolic.lean`](../PParabolic.lean); reusable declarations are catalogued under the area where each result lives.

### Obstacle

Obstacle contains the obstacle problem and certificates for physical and regularized obstacle families. Its results use the weak equation, supersolution, and capacity theories. See [`PParabolic.ShiftedObstaclePhysicalCertificate`](theorems/Obstacle.md#theorem-pparabolic-shiftedobstaclephysicalcertificate-838a6dbc), [`PParabolic.ShiftedObstacleRegularizedCertificate`](theorems/Obstacle.md#theorem-pparabolic-shiftedobstacleregularizedcertificate-e31fab3f), and [`PParabolic.shiftedObstacleSolution`](theorems/Obstacle.md#theorem-pparabolic-shiftedobstaclesolution-2800f3a7).

### Perron

Perron defines regular boundary points through the boundary limit of the upper envelope for every continuous boundary datum. For $`n\ge1`$, $`p\gt 1`$, and a nonempty bounded open space-time set $`\Theta`$, the lower and upper Perron envelopes of every $`f\in C(\partial\Theta;\mathbb R)`$ agree at every point of $`\Theta`$. The upper envelope is monotone in the datum. See [`PParabolic.IsRegularBoundaryPoint`](theorems/Perron.md#theorem-pparabolic-isregularboundarypoint-e1a645d8), [`PParabolic.IsResolutive`](theorems/Analysis.md#theorem-pparabolic-isresolutive-7b4d4455), [`PParabolic.isResolutive`](theorems/Perron.md#theorem-pparabolic-isresolutive-c68f01e4), and [`PParabolic.upperPerronEnvelope_mono`](theorems/Perron.md#theorem-pparabolic-upperperronenvelope-mono-e63d561c).

### Regularity

Regularity contains local energy estimates, smoothing, Harnack inequalities, and properties of solution representatives. It builds on the weak equation, energy spaces, and comparison. See [`PParabolic.weakHarnack_degenerate_ae`](theorems/Regularity.md#theorem-pparabolic-weakharnack-degenerate-ae-ca2bdf0c) and [`PParabolic.singular_initial_smoothing`](theorems/Regularity.md#theorem-pparabolic-singular-initial-smoothing-7d0fcfcb).

### Supersolutions

Supersolutions develops weak supersolutions, superparabolic functions, comparison, and Riesz measures. These are inputs to Perron theory, obstacle constructions, and capacity. See [`PParabolic.IsRieszMeasure`](theorems/Supersolutions.md#theorem-pparabolic-isrieszmeasure-2e585276), [`PParabolic.existsUnique_rieszMeasure_of_isSuperparabolic`](theorems/Supersolutions.md#theorem-pparabolic-existsunique-rieszmeasure-of-issuperparabolic-807d8ad0), and [`PParabolic.superparabolicRieszMeasure_characterization`](theorems/Supersolutions.md#theorem-pparabolic-superparabolicrieszmeasure-characterization-8d10a60c).

### Wiener

Wiener-related constructions define the potential and intrinsic series and prove reception and stationary-cylinder comparison results. Their public criteria are exposed through Boundary; capacity and GeneralReference provide the quantities used in the tests. See [`PParabolic.intrinsicWienerTerm`](theorems/Capacity.md#theorem-pparabolic-intrinsicwienerterm-f949470c), [`PParabolic.GeneralReference.exists_reception_saturation_finite_cumulative`](theorems/Wiener.md#theorem-pparabolic-generalreference-exists-reception-saturation-finite-cumulative-0b9bd892), and [`PParabolic.wienerCriterion`](theorems/Boundary.md#theorem-pparabolic-wienercriterion-64ac8661).

## Importing the library

Use `import PParabolic` for the full public module organization. An application can instead import an area root such as `PParabolic.Equation`, `PParabolic.FunctionSpaces`, `PParabolic.Capacity`, `PParabolic.Perron`, `PParabolic.Boundary`, or `PParabolic.Coefficient`. The root module [`PParabolic.lean`](../PParabolic.lean) lists the assembled imports.
