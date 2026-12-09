# Analysis

[Main results](../THEOREMS.md) · [Catalogue by area](README.md) · [Package overview](../OVERVIEW.md)

## Theorems

<a id="theorem-pparabolic-analysis-embedding-threshold-of-two-lt-3d889dab"></a>
### `PParabolic.Analysis.embedding_threshold_of_two_lt`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/API/EnergyEmbeddingThreshold.lean`](../../PParabolic/Analysis/API/EnergyEmbeddingThreshold.lean#L20)

**Docstring**

Every extended exponent above two exceeds the energy threshold, including infinity.

For $`n\in\mathbb N`$ and an extended exponent $`q\in[0,\infty]`$ with $`q\gt2`$ (including $`q=\infty`$), one has $`\frac{2n}{n+2}\lt q`$.

```lean
theorem embedding_threshold_of_two_lt {n : ℕ} {q : ℝ≥0∞} (hq : 2 < q) :
    ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) + 2)) < q
```

<a id="theorem-pparabolic-analysis-memlp-and-tendsto-elpnorm-superposition-4933704a"></a>
### `PParabolic.Analysis.memLp_and_tendsto_eLpNorm_superposition`

**Audit status:** Comparator group: `RotheReaction`; included in the release axiom audit.

**Source:** [`PParabolic/Analysis/Superposition/MemLpAndTendstoELpNormSuperposition.lean`](../../PParabolic/Analysis/Superposition/MemLpAndTendstoELpNormSuperposition.lean#L22)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 3.6 (monotone evolution for the bounded approximations, Subsection 3.3). The paper invokes [\[Lions\]](../REFERENCES.md#ref-lions) and [\[Showalter, Proposition III.4.1\]](../REFERENCES.md#ref-showalter) for the evolution theorem and [\[Showalter, Proposition III.1.2\]](../REFERENCES.md#ref-showalter) for energy regularity.

**Docstring**

Source (manuscript, `lem:e5-superposition`).

Let $`(X,\mu)`$ be a finite measure space, $`M\in\mathbb R`$, $`q\ge1`$, and $`f:X\times\mathbb R\to\mathbb R`$ such that:
- $`x\mapsto f(x,r)`$ is a.e. strongly measurable for each $`r`$;
- $`r\mapsto f(x,r)`$ is continuous for a.e. $`x`$;
- for a.e. $`x`$, $`|f(x,r)|\le M`$ for all $`r\in\mathbb R`$.

Let $`z_j,z:X\to\mathbb R`$ be a.e. strongly measurable with $`z_j\to z`$ in $`\mu`$-measure. Then $`f(\cdot,z_j(\cdot))\in L^q(\mu)`$ for every $`j`$, $`f(\cdot,z(\cdot))\in L^q(\mu)`$, and $`\|f(\cdot,z_j(\cdot))-f(\cdot,z(\cdot))\|_{L^q(\mu)}\to0`$.

```lean
theorem memLp_and_tendsto_eLpNorm_superposition
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (fun x => f x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (f x))
    (hb : ∀ᵐ x ∂μ, ∀ r, |f x r| ≤ M)
    (zs : ℕ → X → ℝ) (z : X → ℝ)
    (hzs : ∀ j, AEStronglyMeasurable (zs j) μ)
    (hzm : AEStronglyMeasurable z μ)
    (hz : TendstoInMeasure μ zs atTop z) {q : ℝ} (hq : 1 ≤ q) :
    (∀ j, MemLp (fun x => f x (zs j x)) (ENNReal.ofReal q) μ) ∧
    MemLp (fun x => f x (z x)) (ENNReal.ofReal q) μ ∧
    Tendsto (fun j => eLpNorm (fun x => f x (zs j x) - f x (z x))
      (ENNReal.ofReal q) μ) atTop (𝓝 0)
```

<a id="theorem-pparabolic-iswienerexponent-isenergyexponent-ea827196"></a>
### `PParabolic.IsWienerExponent.isEnergyExponent`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/API/ExponentGuards.lean`](../../PParabolic/Analysis/API/ExponentGuards.lean#L80)

**Docstring**

The Wiener exponent range implies the energy exponent range for the
homogeneous evolution estimates.

Let $`n\ge2`$ and let $`p\gt1`$ satisfy $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$. Then $`\frac{2n}{n+2}\lt p`$, i.e. $`p`$ is an energy exponent (`IsEnergyExponent`).

```lean
theorem IsWienerExponent.isEnergyExponent {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) : IsEnergyExponent n p
```

<a id="theorem-pparabolic-iswienerexponent-singular-threshold-and-energy-d1717716"></a>
### `PParabolic.IsWienerExponent.singular_threshold_and_energy`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/API/ExponentGuards.lean`](../../PParabolic/Analysis/API/ExponentGuards.lean#L58)

**Docstring**

The Wiener exponent range provides the threshold and energy bounds used by
finite-horizon source estimates.

Let $`n\ge2`$ and let $`p\gt1`$ satisfy $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$. Then $`\frac{2n}{n+1}\lt p`$ and $`\frac{2n}{n+2}\lt p`$.

```lean
theorem IsWienerExponent.singular_threshold_and_energy {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) :
    2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ IsEnergyExponent n p
```

<a id="theorem-pparabolic-comparisonboundary-eq-parabolicboundary-29bf494e"></a>
### `PParabolic.comparisonBoundary_eq_parabolicBoundary`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/API/Vocabulary.lean`](../../PParabolic/Analysis/API/Vocabulary.lean#L36)

**Docstring**

The comparison boundary is the parabolic boundary of its spatial box.

For $`n\in\mathbb N`$ and $`\ell,h\in\mathbb R^n`$ and $`a,b\in\mathbb R`$, let $`D=\prod_{i=1}^n(\ell_i,h_i)`$. The comparison boundary of this box over $`[a,b]`$ equals $`(\overline D\times\{a\})\cup(\partial D\times[a,b])`$, which is `parabolicBoundary` of $`D`$ over $`[a,b]`$.

```lean
theorem comparisonBoundary_eq_parabolicBoundary {n : ℕ} (lo hi : Space n) (a b : ℝ) :
    Analysis.Comparison.comparisonBoundary lo hi a b =
      parabolicBoundary (Analysis.Comparison.spatialBox lo hi) a b
```

<a id="theorem-pparabolic-energy-exponent-of-two-lt-0f10d7d8"></a>
### `PParabolic.energy_exponent_of_two_lt`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/API/ExponentGuards.lean`](../../PParabolic/Analysis/API/ExponentGuards.lean#L42)

**Docstring**

An ENNReal exponent with real value greater than two lies in the energy range.

For $`n\in\mathbb N`$ and $`q\in[0,\infty]`$ whose real value exceeds $`2`$ (so $`q`$ is finite), $`\frac{2n}{n+2}\lt q`$.

```lean
theorem energy_exponent_of_two_lt {n : ℕ} {q : ℝ≥0∞} (hq : 2 < q.toReal) :
    2 * (n : ℝ) / ((n : ℝ) + 2) < q.toReal
```

<a id="theorem-pparabolic-isenergyexponent-iff-03cdd58f"></a>
### `PParabolic.isEnergyExponent_iff`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/API/ExponentGuards.lean`](../../PParabolic/Analysis/API/ExponentGuards.lean#L33)

**Docstring**

The energy guard is the raw inequality used by the internal declarations.

For $`n\in\mathbb N`$ and $`p\gt1`$, $`p`$ satisfies `IsEnergyExponent` if and only if $`\frac{2n}{n+2}\lt p`$.

```lean
theorem isEnergyExponent_iff (n : ℕ) (p : Exponent) :
    IsEnergyExponent n p ↔ 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val
```

<a id="theorem-pparabolic-iswienerexponent-iff-83170144"></a>
### `PParabolic.isWienerExponent_iff`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/API/ExponentGuards.lean`](../../PParabolic/Analysis/API/ExponentGuards.lean#L37)

**Docstring**

The Wiener guard is the raw disjunction used by the internal declarations.

For $`n\in\mathbb N`$ and $`p\gt1`$, $`p`$ satisfies `IsWienerExponent` if and only if $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$.

```lean
theorem isWienerExponent_iff (n : ℕ) (p : Exponent) :
    IsWienerExponent n p ↔
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val
```

<a id="theorem-pparabolic-old-energy-exponent-bridge-7f706e4a"></a>
### `PParabolic.old_energy_exponent_bridge`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/API/ExponentGuards.lean`](../../PParabolic/Analysis/API/ExponentGuards.lean#L50)

**Docstring**

The old dimension and degenerate-exponent hypotheses imply the energy inequality.

If $`n\ge2`$ and $`p\gt2`$, then $`\frac{2n}{n+2}\lt p`$.

```lean
theorem old_energy_exponent_bridge {n : ℕ} (_hn : 2 ≤ n) {p : Exponent}
    (hp : 2 < p.val) : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val
```

## Definitions

<a id="theorem-pparabolic-analysis-comparison-comparisonboundary-389ffb48"></a>
### `PParabolic.Analysis.Comparison.comparisonBoundary`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/Geometry/ComparisonGeometry.lean`](../../PParabolic/Analysis/Geometry/ComparisonGeometry.lean#L27)

**Docstring**

The literal closure/frontier formula also covers empty spatial boxes.

For $`a,b\in\mathbb R^n`$ and $`s,t\in\mathbb R`$, let $`D=\prod_{i=1}^n(a_i,b_i)`$. The comparison boundary is $`(\overline D\times\{s\})\cup(\partial D\times[s,t])`$.

```lean
@[expose] def _root_.PParabolic.Analysis.Comparison.comparisonBoundary {n : ℕ} (a b : PParabolic.Space n) (s t : ℝ) : Set (PParabolic.Space n × ℝ)
```

<a id="theorem-pparabolic-analysis-comparison-comparisonbox-d081eadd"></a>
### `PParabolic.Analysis.Comparison.comparisonBox`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/Geometry/ComparisonGeometry.lean`](../../PParabolic/Analysis/Geometry/ComparisonGeometry.lean#L20)

**Docstring**

Coordinate spatial box with open time interval.

For $`a,b\in\mathbb R^n`$ and $`s,t\in\mathbb R`$, the comparison box is $`\left(\prod_{i=1}^n(a_i,b_i)\right)\times(s,t)`$.

```lean
@[expose] def _root_.PParabolic.Analysis.Comparison.comparisonBox {n : ℕ} (a b : PParabolic.Space n) (s t : ℝ) : Set (PParabolic.Space n × ℝ)
```

<a id="theorem-pparabolic-analysis-comparison-continuationcylinder-44650982"></a>
### `PParabolic.Analysis.Comparison.continuationCylinder`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/Geometry/ComparisonGeometry.lean`](../../PParabolic/Analysis/Geometry/ComparisonGeometry.lean#L34)

For real $`R`$ and $`b`$, the continuation cylinder is $`B_R(0)\times(b,\infty)`$, where $`B_R(0)=\{x\in\mathbb R^n:|x|\lt R\}`$ is the open Euclidean ball.

```lean
@[expose] def _root_.PParabolic.Analysis.Comparison.continuationCylinder {n : ℕ} (R b : ℝ) : Set (PParabolic.Space n × ℝ)
```

<a id="theorem-pparabolic-analysis-comparison-lowerregularization-7dde07d9"></a>
### `PParabolic.Analysis.Comparison.lowerRegularization`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/Geometry/ComparisonGeometry.lean`](../../PParabolic/Analysis/Geometry/ComparisonGeometry.lean#L46)

Let $`U\subseteq\mathbb R^n\times\mathbb R`$ and let $`u`$ be an extended-real function on the ambient space. Its lower regularization relative to $`U`$ at a point $`z`$ is

```math
\sup_{\substack{r\gt0\\ B_r(z)\subseteq U}}\ \inf_{y\in B_r(z)}u(y),
```

where $`B_r(z)`$ is the open Euclidean ball in space-time. The supremum of an empty family is $`-\infty`$.

```lean
@[expose] def _root_.PParabolic.Analysis.Comparison.lowerRegularization {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → EReal) (z : PParabolic.Space n × ℝ) : EReal
```

<a id="theorem-pparabolic-analysis-comparison-spatialbox-a06eae02"></a>
### `PParabolic.Analysis.Comparison.spatialBox`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/Geometry/ComparisonGeometry.lean`](../../PParabolic/Analysis/Geometry/ComparisonGeometry.lean#L23)

For $`a,b\in\mathbb R^n`$, the spatial box is the set of $`x\in\mathbb R^n`$ with $`a_i\lt x_i\lt b_i`$ for every $`i`$, that is, $`\prod_{i=1}^n(a_i,b_i)`$.

```lean
@[expose] def _root_.PParabolic.Analysis.Comparison.spatialBox {n : ℕ} (a b : PParabolic.Space n) : Set (PParabolic.Space n)
```

<a id="theorem-pparabolic-analysis-haslipschitzboundary-4bbd7e96"></a>
### `PParabolic.Analysis.HasLipschitzBoundary`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/LipschitzBoundary.lean`](../../PParabolic/Analysis/LipschitzBoundary.lean#L36)

**Docstring**

A domain has locally Lipschitz graph boundary, with the interior on one side.
Only the restriction of `g` to the plane perpendicular to `e` is evaluated.
No openness, connectedness, uniform chart data or analytic theorem is included.

A set $`D\subseteq\mathbb R^n`$ has Lipschitz boundary if and only if for every $`x\in\partial D`$ there are a radius $`r\gt0`$, a unit vector $`e`$, a constant $`K\ge0`$, and a $`K`$-Lipschitz function $`g:\mathbb R^n\to\mathbb R`$ with $`g(0)=0`$ such that

```math
y\in D\ \Longleftrightarrow\ g(P_{e^\perp}(y-x))\lt e\cdot(y-x)
\qquad\text{for every }y\in B_r(x).
```

Here $`P_{e^\perp}`$ is orthogonal projection onto the hyperplane perpendicular to $`e`$.

```lean
def _root_.PParabolic.Analysis.HasLipschitzBoundary {n : ℕ} (D : Set (PParabolic.Space n)) : Prop
```

<a id="theorem-pparabolic-analysis-smoothtestsubmodule-9379148c"></a>
### `PParabolic.Analysis.smoothTestSubmodule`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/TestFunctions/SmoothTest.lean`](../../PParabolic/Analysis/TestFunctions/SmoothTest.lean#L25)

**Docstring**

Globally smooth real functions with compact topological support contained in `U`.
For open `U`, these are the zero extensions of the usual `C_c^∞(U)` tests.

For $`U\subseteq\mathbb R^n\times\mathbb R`$, this is the real vector space of globally smooth real-valued functions whose support, the closure of the set where the function is nonzero, is compact and contained in $`U`$.

```lean
def _root_.PParabolic.Analysis.smoothTestSubmodule {n : ℕ} (U : Set (PParabolic.Space n × ℝ)) :
    Submodule ℝ ((PParabolic.Space n × ℝ) → ℝ)
```

<a id="theorem-pparabolic-capacitaryreception-763e3618"></a>
### `PParabolic.CapacitaryReception`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/API/Vocabulary/Core.lean`](../../PParabolic/Analysis/API/Vocabulary/Core.lean#L26)

**Docstring**

Capacity above the stated threshold gives the degenerate and singular reception bounds.

Let $`n\ge2`$, let $`p\gt1`$ satisfy $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, and let $`L,C_*,c_0,\eta\in\mathbb R`$ with $`L\gt4`$. The predicate holds when the following is true for all $`q,R\gt0`$, with $`s=q^{2-p}R^p`$, every compact $`K\subset\overline{B_R\times(-4s,-2s)}`$ and every $`a\gt0`$. First, $`K\subset B_{8LR}\times(-5s,s)`$. Second, let $`\mathcal D`$ be the capacity datum with cylinder $`B_{8LR}\times(-5s,s)`$, height $`a`$ and compact set $`K`$. If $`C_*qR^n\lt\mathrm{cap}(\mathcal D)`$, the real value of its compact capacity, then:
  - if $`p\gt2`$: every $`(x,t)`$ with $`x\in B_{LR}`$ and $`t\in[-s,s/2]`$ lies in the cylinder of $`\mathcal D`$, and the capacitary potential of $`\mathcal D`$ there is at least $`q`$;
  - if $`p\lt2`$: every $`(x,t)`$ with $`x\in B_R`$ and $`t\in[-\eta s,\eta s]`$ lies in that cylinder, and the potential there is at least $`c_0q`$.

  All balls are Euclidean and centred at $`0`$.

```lean
def CapacitaryReception {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (L Cstar c₀ η : ℝ) (hL : 4 < L) : Prop
```

<a id="theorem-pparabolic-examples-terminalcylinder-0dc2b611"></a>
### `PParabolic.Examples.terminalCylinder`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/API/Vocabulary.lean`](../../PParabolic/Analysis/API/Vocabulary.lean#L41)

**Docstring**

The unit spatial cylinder with times strictly between `-1` and `0`.

For $`n\in\mathbb N`$, `terminalCylinder` is $`\{(x,t)\in\mathbb R^n\times\mathbb R:|x|\lt1,\ -1\lt t\lt0\}=B_1(0)\times(-1,0)`$.

```lean
def Examples.terminalCylinder {n : ℕ} : Set (Space n × ℝ)
```

<a id="theorem-pparabolic-exponent-991f4179"></a>
### `PParabolic.Exponent`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/Exponent.lean`](../../PParabolic/Analysis/Exponent.lean#L25)

**Docstring**

A finite real exponent strictly greater than one.

An exponent is a finite real number $`p`$ with $`p\gt 1`$.

```lean
structure _root_.PParabolic.Exponent where
  val : ℝ
  one_lt : 1 < val
```

<a id="theorem-pparabolic-exponent-dual-6486d286"></a>
### `PParabolic.Exponent.dual`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/ConjugateExponent.lean`](../../PParabolic/Analysis/ConjugateExponent.lean#L30)

**Docstring**

The conjugate exponent, with its value given by the literal quotient.

For $`p\in(1,\infty)`$, its Hölder conjugate is the finite real exponent $`p'=p/(p-1)\in(1,\infty)`$.

```lean
noncomputable def _root_.PParabolic.Exponent.dual (p : PParabolic.Exponent) : PParabolic.Exponent
```

<a id="theorem-pparabolic-exponent-q-2dae45e8"></a>
### `PParabolic.Exponent.q`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/Exponent.lean`](../../PParabolic/Analysis/Exponent.lean#L30)

**Docstring**

The same exponent in the ENNReal indexing convention of Mathlib's Lp.

For a finite real exponent $`p\gt 1`$, the index $`q(p)`$ is the same number $`p`$ viewed as an element of the extended nonnegative reals $`[0,\infty]`$ for use as an $`L^p`$ exponent.

```lean
noncomputable def _root_.PParabolic.Exponent.q (p : PParabolic.Exponent) : ℝ≥0∞
```

<a id="theorem-pparabolic-hilbertvec-5ffd81af"></a>
### `PParabolic.HilbertVec`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/Euclidean.lean`](../../PParabolic/Analysis/Euclidean.lean#L24)

**Docstring**

The Euclidean realization of the same finite set of coordinates.

For each dimension $`n`$, `HilbertVec` is the space of $`n`$ real coordinates with the Euclidean inner product $`\langle x,y\rangle=\sum_{i=1}^n x_i y_i`$ and its induced norm.

```lean
abbrev _root_.PParabolic.HilbertVec (n : ℕ)
```

<a id="theorem-pparabolic-hilbertvec-continuouslinearequivvec-69fe38ca"></a>
### `PParabolic.HilbertVec.continuousLinearEquivVec`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/Euclidean.lean`](../../PParabolic/Analysis/Euclidean.lean#L53)

**Docstring**

Finite-dimensional continuity of the coordinate identification.

The continuous linear isomorphism from $`(\mathbb R^n,\|\cdot\|_2)`$ to $`(\mathbb R^n,\|\cdot\|_\infty)`$ sends a vector to its identical coordinate tuple. The inverse takes the same tuple with its Euclidean norm.

```lean
noncomputable def _root_.PParabolic.HilbertVec.continuousLinearEquivVec (n : ℕ) : PParabolic.HilbertVec n ≃L[ℝ] PParabolic.Space n
```

<a id="theorem-pparabolic-hilbertvec-ofvec-39a22e73"></a>
### `PParabolic.HilbertVec.ofVec`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/Euclidean.lean`](../../PParabolic/Analysis/Euclidean.lean#L29)

**Docstring**

Promote coordinates to the Euclidean Hilbert carrier.

The map `HilbertVec.ofVec` sends each $`x\in(\mathbb R^n,\|\cdot\|_\infty)`$ to the vector in $`(\mathbb R^n,\|\cdot\|_2)`$ with coordinates $`x_i`$.

```lean
abbrev _root_.PParabolic.HilbertVec.ofVec {n : ℕ} (x : PParabolic.Space n) : PParabolic.HilbertVec n
```

<a id="theorem-pparabolic-hilbertvec-tovec-7a160361"></a>
### `PParabolic.HilbertVec.toVec`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/Euclidean.lean`](../../PParabolic/Analysis/Euclidean.lean#L32)

**Docstring**

Read the coordinates of a Euclidean vector.

The map `HilbertVec.toVec` sends each Euclidean vector $`v\in(\mathbb R^n,\|\cdot\|_2)`$ to its coordinate tuple $`(v_i)_{i=1}^n`$ in $`(\mathbb R^n,\|\cdot\|_\infty)`$.

```lean
abbrev _root_.PParabolic.HilbertVec.toVec {n : ℕ} (x : PParabolic.HilbertVec n) : PParabolic.Space n
```

<a id="theorem-pparabolic-isenergyexponent-72f54971"></a>
### `PParabolic.IsEnergyExponent`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/API/ExponentGuards.lean`](../../PParabolic/Analysis/API/ExponentGuards.lean#L25)

**Docstring**

The exponent range for the parabolic energy embedding in dimension `n`.

For $`n\in\mathbb N`$ and $`p\gt1`$, `IsEnergyExponent` is the condition $`\frac{2n}{n+2}\lt p`$.

```lean
def IsEnergyExponent (n : ℕ) (p : Exponent) : Prop
```

<a id="theorem-pparabolic-isresolutive-7b4d4455"></a>
### `PParabolic.IsResolutive`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/API/Vocabulary.lean`](../../PParabolic/Analysis/API/Vocabulary.lean#L27)

**Docstring**

A boundary datum is resolutive when its lower and upper Perron envelopes agree on `U`.

For $`n\in\mathbb N`$, $`p\gt1`$, any $`U\subset\mathbb R^n\times\mathbb R`$ and $`f\in C(\partial U;\mathbb R)`$, `IsResolutive` means that the lower and upper Perron envelopes of $`f`$ agree at every point of $`U`$.

```lean
def IsResolutive {n : ℕ} (p : Exponent)
    (U : Set (Space n × ℝ)) (f : C(frontier U, ℝ)) : Prop
```

<a id="theorem-pparabolic-iswienerexponent-3bf4cbda"></a>
### `PParabolic.IsWienerExponent`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/API/ExponentGuards.lean`](../../PParabolic/Analysis/API/ExponentGuards.lean#L29)

**Docstring**

The singular or degenerate exponent range of the Wiener criteria.

For $`n\in\mathbb N`$ and $`p\gt1`$, `IsWienerExponent` is the condition $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$.

```lean
def IsWienerExponent (n : ℕ) (p : Exponent) : Prop
```

<a id="theorem-pparabolic-space-fb0a649d"></a>
### `PParabolic.Space`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/Euclidean.lean`](../../PParabolic/Analysis/Euclidean.lean#L21)

**Docstring**

Spatial coordinates. Their default norm is the maximum norm.

For $`n\in\mathbb N`$, the space of spatial coordinates is $`\mathbb R^n`$ equipped with the maximum norm $`\|x\|_\infty=\max_{1\le i\le n}|x_i|`$, with norm zero on the zero-dimensional space.

```lean
abbrev _root_.PParabolic.Space (n : ℕ)
```

<a id="theorem-pparabolic-essliminf-52395a31"></a>
### `PParabolic.essLiminf`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/EssentialLowerLimit.lean`](../../PParabolic/Analysis/EssentialLowerLimit.lean#L27)

Let $`D\subseteq\mathbb R^n\times\mathbb R`$, let $`V`$ be real-valued on space–time, and let $`z\in D`$. The essential lower limit of $`V`$ at $`z`$ relative to $`D`$ is the extended-real value

```math
\sup_{N\ni z\ \text{a neighborhood}}\ \mathrm{ess\,inf}_{(\lambda|_D)|_N} V,
```

where $`\lambda`$ is space–time Lebesgue measure, first restricted to $`D`$ and then to $`N`$.

```lean
@[expose] def _root_.PParabolic.essLiminf {n : ℕ} (D : Set (PParabolic.Space n × ℝ))
    (V : PParabolic.Space n × ℝ → ℝ) (z : D) : EReal
```

<a id="theorem-pparabolic-euclideanball-50f3122b"></a>
### `PParabolic.euclideanBall`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/Geometry/EuclideanBall.lean`](../../PParabolic/Analysis/Geometry/EuclideanBall.lean#L27)

**Docstring**

The ball uses Euclidean spatial length, rather than the coordinate maximum norm.

For $`r\in\mathbb R`$, the open Euclidean ball of radius $`r`$ about the origin in $`\mathbb R^n`$ is $`B_r(0)=\{x\in\mathbb R^n:(\sum_{i=1}^n x_i^2)^{1/2}\lt r\}`$.

```lean
def _root_.PParabolic.euclideanBall {n : ℕ} (r : ℝ) : Set (PParabolic.Space n)
```

<a id="theorem-pparabolic-parabolicboundary-87a73fa9"></a>
### `PParabolic.parabolicBoundary`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/API/Vocabulary.lean`](../../PParabolic/Analysis/API/Vocabulary.lean#L32)

**Docstring**

The bottom and lateral boundary of a spatial cylinder over `[b, T]`.

For $`n\in\mathbb N`$, $`D\subset\mathbb R^n`$, and $`b,T\in\mathbb R`$, `parabolicBoundary` is the set $`(\overline D\times\{b\})\cup(\partial D\times[b,T])`$.

```lean
def parabolicBoundary {n : ℕ} (D : Set (Space n)) (b T : ℝ) : Set (Space n × ℝ)
```

<a id="theorem-pparabolic-spatiallength-c3f8dc9d"></a>
### `PParabolic.spatialLength`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Analysis/Euclidean.lean`](../../PParabolic/Analysis/Euclidean.lean#L71)

**Docstring**

The Euclidean spatial length used by the PDE flux and energy.

The Euclidean spatial length of $`x=(x_1,\ldots,x_n)\in\mathbb R^n`$ is $`|x|=(\sum_{i=1}^n x_i^2)^{1/2}`$.

```lean
noncomputable def _root_.PParabolic.spatialLength {n : ℕ} (x : PParabolic.Space n) : ℝ
```
