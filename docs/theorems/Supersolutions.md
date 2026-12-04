# Supersolutions

[Main results](../THEOREMS.md) · [Catalogue by area](README.md) · [Package overview](../OVERVIEW.md)

## Theorems

<a id="theorem-pparabolic-issuperparabolic-eq-essliminf-8aeaf5a4"></a>
### `PParabolic.IsSuperparabolic.eq_essLiminf`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Supersolutions/API/EssentialLowerLimitIdentification.lean`](../../PParabolic/Supersolutions/API/EssentialLowerLimitIdentification.lean#L22)

**Reference:** [\[Liao, Theorem 2.3\]](../REFERENCES.md#ref-liao) (full essential lower limit) and [\[Liao, Theorem 3.1\]](../REFERENCES.md#ref-liao) (past essential lower limit), both with time exponent one, as used in [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Subsection 2.2. See also [\[KLpoint, Theorem 5.1\]](../REFERENCES.md#ref-klpoint) (p > 2) and [\[MS, Lemmas 2.4 and 2.13–2.14\]](../REFERENCES.md#ref-ms) (singular range in [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Subsection 3.1) for the past limit.

**Docstring**

A locally bounded superparabolic function equals both essential lower limits.

Let $`n\ge2`$, let $`p\gt1`$ satisfy $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, and let $`U\subset\mathbb R^n\times\mathbb R`$ be open. Let $`u:U\to\mathbb R`$ be superparabolic and locally bounded on $`U`$. Then at every $`z\in U`$, $`u(z)`$ equals both the past essential lower limit `pastEssLiminf` and the essential lower limit `essLiminf` of $`u`$ at $`z`$.

```lean
theorem PParabolic.IsSuperparabolic.eq_essLiminf :
    ∀ {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (hloc : ∀ z ∈ U, ∃ S : Set (PParabolic.Space n × ℝ), S ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ S ∩ U, |u y| ≤ M),
    ∀ (z : PParabolic.Space n × ℝ) (hz : z ∈ U),
      (u z : EReal) = PParabolic.pastEssLiminf U u ⟨z,hz⟩ ∧
      (u z : EReal) = PParabolic.essLiminf U u ⟨z,hz⟩
```

<a id="theorem-pparabolic-issuperparabolic-eq-zero-of-ae-8c73f72c"></a>
### `PParabolic.IsSuperparabolic.eq_zero_of_ae`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Supersolutions/API/EssentialLowerLimitIdentification.lean`](../../PParabolic/Supersolutions/API/EssentialLowerLimitIdentification.lean#L36)

**Reference:** Supporting result for [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Subsection 2.2 (null-set rigidity for the canonical representative). The paper uses [\[Liao, Theorem 2.3\]](../REFERENCES.md#ref-liao) (full essential lower limit) and [\[Liao, Theorem 3.1\]](../REFERENCES.md#ref-liao) (past essential lower limit), both with time exponent one. See also [\[KLpoint, Theorem 5.1\]](../REFERENCES.md#ref-klpoint) for the past limit when p > 2 and [\[MS, Lemmas 2.4 and 2.13–2.14\]](../REFERENCES.md#ref-ms) in the singular range.

**Docstring**

A superparabolic function vanishing almost everywhere on the box vanishes pointwise through its terminal time.

Let $`n\ge2`$, let $`p\gt1`$ satisfy $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, let $`U`$ be open, $`\ell,h\in\mathbb R^n`$, $`a\lt T\lt b`$, and $`Q=\prod_i(\ell_i,h_i)\times(a,b)`$ with $`\overline Q\subset U`$. Let $`v`$ be real-valued, superparabolic and bounded on $`U`$, with $`v\le0`$ on $`Q`$ and $`v=0`$ a.e. on $`\prod_i(\ell_i,h_i)\times(a,T)`$. Then $`v=0`$ at every point of $`\prod_i(\ell_i,h_i)\times(a,T]`$.

```lean
theorem PParabolic.IsSuperparabolic.eq_zero_of_ae :
    ∀ {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (lo hi : PParabolic.Space n) (a T b : ℝ) (_haT : a < T) (hTb : T < b)
    (hOU : closure (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) ⊆ U)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)))
    (M : ℝ) (hbound : ∀ z ∈ U, |v z| ≤ M)
    (hnonpos : ∀ z ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b, v z ≤ 0)
    (hzero : ∀ᵐ z ∂(volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a T)), v z = 0),
    ∀ z ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioc a T, v z = 0
```

<a id="theorem-pparabolic-issuperparabolic-isweaksupersolution-of-locally-bounded-31bc650f"></a>
### `PParabolic.IsSuperparabolic.isWeakSupersolution_of_locally_bounded`

**Audit status:** Comparator group: `RegularityRiesz`; included in the release axiom audit.

**Source:** [`PParabolic/Supersolutions/WeakFormulation/IsWeakSupersolutionOfLocallyBounded.lean`](../../PParabolic/Supersolutions/WeakFormulation/IsWeakSupersolutionOfLocallyBounded.lean#L23)

**Reference:** [\[KLPSh, Theorem 8\]](../REFERENCES.md#ref-klpsh) (p > 2), [\[GKM, Theorem 2.12\]](../REFERENCES.md#ref-gkm) (1 < p < 2), and the classical result for supercaloric functions at p = 2, as used in [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Subsection 2.2.

Let $`n\ge1`$, $`p\gt1`$, and $`U`$ open. If $`u:U\to\mathbb R`$ is superparabolic and locally bounded on $`U`$, then $`u`$ is a weak supersolution on $`U`$.

```lean
theorem IsSuperparabolic.isWeakSupersolution_of_locally_bounded {n : ℕ}
    (hn : 1 ≤ n) (p : Exponent) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (hu : IsSuperparabolic p U (fun z => (u z : EReal)))
    (hloc : ∀ z ∈ U, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M) :
    IsWeakSupersolution p U u
```

<a id="theorem-pparabolic-issuperparabolic-neg-179accfc"></a>
### `PParabolic.IsSuperparabolic.neg`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Supersolutions/API/RieszMeasureAndTruncation.lean`](../../PParabolic/Supersolutions/API/RieszMeasureAndTruncation.lean#L63)

**Docstring**

The negative of a superparabolic function is subparabolic.

For $`n\in\mathbb N`$, $`p\gt1`$, any $`U\subset\mathbb R^n\times\mathbb R`$, and any superparabolic $`u:U\to[-\infty,\infty]`$, the function $`-u`$ is subparabolic on $`U`$.

```lean
theorem IsSuperparabolic.neg {n : ℕ} {p : Exponent} {U : Set (Space n × ℝ)}
    {u : Space n × ℝ → EReal} (hu : IsSuperparabolic p U u) :
    IsSubparabolic p U (fun z => -u z)
```

<a id="theorem-pparabolic-isweaksupersolutionwith-essliminf-min-const-12072a51"></a>
### `PParabolic.IsWeakSupersolutionWith.essLiminf_min_const`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Supersolutions/API/RieszMeasureAndTruncation.lean`](../../PParabolic/Supersolutions/API/RieszMeasureAndTruncation.lean#L69)

**Docstring**

Taking the minimum with a constant commutes with the essential lower limit.

Let $`n\in\mathbb N`$, $`p\gt1`$, $`U\subset\mathbb R^n\times\mathbb R`$ open, and let $`u`$ be a weak supersolution on $`U`$ with weak spatial gradient $`G`$. For every $`k\in\mathbb R`$ and $`z\in U`$, $`\mathrm{ess\,liminf}_{U}(\min\{u,k\})(z)=\min\{\mathrm{ess\,liminf}_{U}u(z),k\}`$.

```lean
theorem IsWeakSupersolutionWith.essLiminf_min_const {n : ℕ} (p : Exponent)
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) (hu : IsWeakSupersolutionWith p U u G)
    (k : ℝ) (z : U) :
    essLiminf U (fun y => min (u y) k) z = min (essLiminf U u z) (k : EReal)
```

<a id="theorem-pparabolic-capacitarypotential-le-of-issuperparabolic-977666fb"></a>
### `PParabolic.capacitaryPotential_le_of_isSuperparabolic`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Supersolutions/API/LocalMajorantComparison.lean`](../../PParabolic/Supersolutions/API/LocalMajorantComparison.lean#L22)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Lemma 4.1, ball case. The proof uses [\[MS, Lemma 2.17\]](../REFERENCES.md#ref-ms) for the boundary behavior of the potential and [\[BBGP, Theorem 2.4\]](../REFERENCES.md#ref-bbgp) for comparison off the obstacle.

**Docstring**

The compact potential lies below any nonnegative superparabolic function majorizing its obstacle.

Let $`n\ge2`$, let $`p\gt1`$ satisfy $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, $`R\gt0`$, $`b\lt c`$, $`a\gt0`$, and $`K\subset B_R\times(b,c)`$ compact. Let $`w:\mathbb R^n\times\mathbb R\to[-\infty,\infty]`$ be superparabolic on $`B_R\times(b,c)`$, with $`w\ge0`$ there and $`w\ge a`$ on $`K`$. Let $`\mathcal D=(R,b,c,a,K)`$ be the capacity datum. Then the capacitary potential of $`\mathcal D`$ is at most $`w`$ at every point of $`B_R\times(b,c)`$.

```lean
theorem _root_.PParabolic.capacitaryPotential_le_of_isSuperparabolic {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ PParabolic.euclideanBall R ×ˢ Ioo b c)
    (w : PParabolic.Space n × ℝ → EReal)
    (hw : PParabolic.IsSuperparabolic p (PParabolic.euclideanBall R ×ˢ Ioo b c) w)
    (hw0 : ∀ z ∈ PParabolic.euclideanBall R ×ˢ Ioo b c, (0 : EReal) ≤ w z)
    (hwa : ∀ z ∈ K, (a : EReal) ≤ w z) :
    let d : PParabolic.CapacityDatum n := ⟨R,b,c,a,K,hR,hbc,ha,hK,hKQ⟩
    ∀ z : PParabolic.Capacity.cylinder d, PParabolic.capacitaryPotential p d z ≤ w z.val
```

<a id="theorem-pparabolic-existsunique-rieszmeasure-of-issuperparabolic-807d8ad0"></a>
### `PParabolic.existsUnique_rieszMeasure_of_isSuperparabolic`

**Audit status:** Comparator group: `RegularityRiesz`; included in the release axiom audit.

**Source:** [`PParabolic/Supersolutions/WeakFormulation/ExistsUniqueRieszMeasureOfIsSuperparabolic.lean`](../../PParabolic/Supersolutions/WeakFormulation/ExistsUniqueRieszMeasureOfIsSuperparabolic.lean#L23)

Let $`n\ge1`$, $`p\gt1`$, and $`U\subset\mathbb R^n\times\mathbb R`$ open. If $`u:U\to\mathbb R`$ is superparabolic and locally bounded on $`U`$, then there is exactly one measure $`\mu`$ on $`U`$ that is a Riesz measure of $`u`$ in the sense of `IsRieszMeasure`.

```lean
theorem existsUnique_rieszMeasure_of_isSuperparabolic {n : ℕ}
    (hn : 1 ≤ n) (p : Exponent) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (hu : IsSuperparabolic p U (fun z => (u z : EReal)))
    (hloc : ∀ z ∈ U, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M) :
    ∃! μ : Measure U, IsRieszMeasure p U u μ
```

<a id="theorem-pparabolic-rieszmeasure-characterization-b9d023ac"></a>
### `PParabolic.rieszMeasure_characterization`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Supersolutions/API/RieszMeasureAndTruncation.lean`](../../PParabolic/Supersolutions/API/RieszMeasureAndTruncation.lean#L56)

**Docstring**

The distributional characterization determines precisely the Riesz measure.

For $`n\in\mathbb N`$, $`p\gt1`$, open $`U\subset\mathbb R^n\times\mathbb R`$, and a weak supersolution $`u`$ on $`U`$, a measure $`\nu`$ on $`U`$ satisfies `IsRieszMeasure` for $`u`$ if and only if it equals `rieszMeasure` associated with $`(p,U,u)`$.

```lean
theorem rieszMeasure_characterization {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ))
    (hU : IsOpen U) (u : Space n × ℝ → ℝ)
    (hu : IsWeakSupersolution p U u) (ν : Measure U) :
    IsRieszMeasure p U u ν ↔ ν = rieszMeasure p U hU u hu
```

<a id="theorem-pparabolic-rieszmeasure-spec-7851a1a4"></a>
### `PParabolic.rieszMeasure_spec`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Supersolutions/API/RieszMeasureAndTruncation.lean`](../../PParabolic/Supersolutions/API/RieszMeasureAndTruncation.lean#L42)

**Docstring**

The Riesz measure satisfies the full distributional characterization.

For $`n\in\mathbb N`$, $`p\gt1`$, open $`U\subset\mathbb R^n\times\mathbb R`$, and a weak supersolution $`u`$ on $`U`$, `rieszMeasure` associated with $`(p,U,u)`$ satisfies `IsRieszMeasure`.

```lean
theorem rieszMeasure_spec {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ))
    (hU : IsOpen U) (u : Space n × ℝ → ℝ)
    (hu : IsWeakSupersolution p U u) :
    IsRieszMeasure p U u (rieszMeasure p U hU u hu)
```

<a id="theorem-pparabolic-rieszmeasure-unique-86cce9b1"></a>
### `PParabolic.rieszMeasure_unique`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Supersolutions/API/RieszMeasureAndTruncation.lean`](../../PParabolic/Supersolutions/API/RieszMeasureAndTruncation.lean#L49)

**Docstring**

Every measure satisfying the characterization equals the Riesz measure.

For $`n\in\mathbb N`$, $`p\gt1`$, open $`U\subset\mathbb R^n\times\mathbb R`$, and a weak supersolution $`u`$ on $`U`$, every measure $`\nu`$ on $`U`$ satisfying `IsRieszMeasure` for $`u`$ equals `rieszMeasure` associated with $`(p,U,u)`$.

```lean
theorem rieszMeasure_unique {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ))
    (hU : IsOpen U) (u : Space n × ℝ → ℝ)
    (hu : IsWeakSupersolution p U u) (ν : Measure U)
    (hν : IsRieszMeasure p U u ν) : ν = rieszMeasure p U hU u hu
```

<a id="theorem-pparabolic-superparabolicrieszmeasure-characterization-8d10a60c"></a>
### `PParabolic.superparabolicRieszMeasure_characterization`

**Audit status:** Comparator group: `RegularityRiesz`; included in the release axiom audit.

**Source:** [`PParabolic/Supersolutions/WeakFormulation/SuperparabolicRieszMeasureCharacterization.lean`](../../PParabolic/Supersolutions/WeakFormulation/SuperparabolicRieszMeasureCharacterization.lean#L22)

Let $`n\ge1`$, $`p\gt1`$, and $`U`$ open. Let $`u:U\to\mathbb R`$ be superparabolic and locally bounded. Then a measure $`\nu`$ on $`U`$ satisfies `IsRieszMeasure` for $`u`$ if and only if $`\nu`$ equals `superparabolicRieszMeasure` of $`u`$.

```lean
theorem superparabolicRieszMeasure_characterization {n : ℕ}
    (hn : 1 ≤ n) (p : Exponent) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (hu : IsSuperparabolic p U (fun z => (u z : EReal)))
    (hloc : ∀ z ∈ U, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M) (ν : Measure U) :
    IsRieszMeasure p U u ν ↔ ν = superparabolicRieszMeasure hn p U hU u hu hloc
```

## Definitions

<a id="theorem-pparabolic-hascomparisoninitialtraceatleast-74d57e22"></a>
### `PParabolic.HasComparisonInitialTraceAtLeast`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Supersolutions/API/HasComparisonInitialTraceAtLeast.lean`](../../PParabolic/Supersolutions/API/HasComparisonInitialTraceAtLeast.lean#L25)

**Docstring**

The initial lower trace for extended-valued data is read after clipping at
b. Under nonnegativity on the cylinder the clipped values are finite.

For $`n\in\mathbb N`$, $`x_0\in\mathbb R^n`$, and $`R,b,s,S\in\mathbb R`$, let $`v:\mathbb R^n\times\mathbb R\to[-\infty,\infty]`$. `HasComparisonInitialTraceAtLeast` means that the real function $`(x,t)\mapsto\mathrm{toReal}(\min\{v(x,t),b\})`$ satisfies `HasInitialTraceAtLeast` with the same $`x_0,R,b,s,S`$. Here `toReal` maps $`-\infty`$ to $`0`$. Thus, after clipping $`v`$ at level $`b`$, it has an initial trace at time $`s`$ that is at least $`b`$ on every ball $`B_r(x_0)`$ with $`0\lt r\lt R`$.

```lean
def HasComparisonInitialTraceAtLeast {n : ℕ} (x0 : Space n) (R b s S : ℝ)
    (v : Space n × ℝ → EReal) : Prop
```

<a id="theorem-pparabolic-hasinitialtraceatleast-4a6dd632"></a>
### `PParabolic.HasInitialTraceAtLeast`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Supersolutions/API/HasInitialTraceAtLeast.lean`](../../PParabolic/Supersolutions/API/HasInitialTraceAtLeast.lean#L24)

**Docstring**

An initial right trace at least b, either locally in L² or a.e. in space
through one common full-measure set of times. No time derivative is assumed.

Let $`n\in\mathbb N`$, $`x_0\in\mathbb R^n`$, $`R,b,s,S\in\mathbb R`$, and $`v:\mathbb R^n\times\mathbb R\to\mathbb R`$. `HasInitialTraceAtLeast` means there is $`v_0:\mathbb R^n\to\mathbb R`$ with $`v_0\ge b`$ a.e. on every ball $`B_r(x_0)`$ with $`0\lt r\lt R`$, and one of two trace conditions holds: either, for every such $`r`$, $`v_0\in L^2(B_r(x_0))`$ and $`v(\cdot,t)\to v_0`$ in $`L^2(B_r(x_0))`$ as $`t\downarrow s`$ through $`(s,S)`$ outside a null set of times; or there is a single full-measure set $`A\subset\mathbb R`$ such that, for every such $`r`$, for a.e. $`x\in B_r(x_0)`$, $`v(x,t)\to v_0(x)`$ as $`t\downarrow s`$ through $`t\in A\cap(s,S)`$. 

```lean
def HasInitialTraceAtLeast {n : ℕ} (x0 : Space n) (R b s S : ℝ)
    (v : Space n × ℝ → ℝ) : Prop
```

<a id="theorem-pparabolic-isrieszmeasure-2e585276"></a>
### `PParabolic.IsRieszMeasure`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Supersolutions/API/RieszMeasureAndTruncation.lean`](../../PParabolic/Supersolutions/API/RieszMeasureAndTruncation.lean#L25)

**Docstring**

The distributional Riesz measure characterization, with no gradient fixed in advance.

For $`n\in\mathbb N`$, $`p\gt1`$, $`U\subset\mathbb R^n\times\mathbb R`$, $`u:U\to\mathbb R`$, and a measure $`\mu`$ on $`U`$, `IsRieszMeasure` means $`\mu`$ is locally finite and regular, and there is an a.e. strongly measurable field $`G`$ that is a weak spatial gradient of $`u`$, with $`u,G\in L^p`$ on every open cylinder whose closure is compact and contained in $`U`$, such that for every smooth compactly supported test function $`\varphi`$ in $`U`$ the integrand is integrable and

```math
\int_U[-u\,\partial_t\varphi+|G|^{p-2}G\cdot\nabla_x\varphi]\,dx\,dt=\int_U\varphi\,d\mu.
```

```lean
def IsRieszMeasure {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (μ : Measure U) : Prop
```

<a id="theorem-pparabolic-issubparabolic-cca466a3"></a>
### `PParabolic.IsSubparabolic`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Supersolutions/Classes.lean`](../../PParabolic/Supersolutions/Classes.lean#L39)

Let $`p\gt1`$ and $`U\subset\mathbb R^n\times\mathbb R`$. An extended-real-valued spacetime function $`v`$ is $`p`$-subparabolic on $`U`$ exactly when $`-v`$ is $`p`$-superparabolic there. Equivalently, $`v`$ is upper semicontinuous on $`U`$, satisfies $`v\lt+\infty`$ at every point of $`U`$, is finite on a dense subset of $`U`$, and has the following comparison property. For each open spatial box $`A=\prod_{i=1}^n(a_i,b_i)`$ with $`a_i\lt b_i`$ and times $`s\lt t`$ for which $`\overline{A\times(s,t)}\subset U`$, every real-valued $`p`$-parabolic function $`h`$ on $`A\times(s,t)`$ that is continuous on its closure and satisfies $`v\le h`$ on $`(\overline A\times\{s\})\cup(\partial A\times[s,t])`$ also satisfies $`v\le h`$ throughout $`A\times(s,t)`$.

```lean
@[expose] def _root_.PParabolic.IsSubparabolic {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → EReal) : Prop
```

<a id="theorem-pparabolic-issuperparabolic-689760bd"></a>
### `PParabolic.IsSuperparabolic`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Supersolutions/Classes.lean`](../../PParabolic/Supersolutions/Classes.lean#L27)

**Docstring**

Literal comparison definition; extended values include +infinity but exclude -infinity.

Let $`p\gt1`$ and $`U\subseteq\mathbb R^n\times\mathbb R`$. An extended-real-valued function $`v`$ is $`p`$-superparabolic on $`U`$ if it is lower semicontinuous on $`U`$, takes values in $`(-\infty,+\infty]`$ there, is finite on a dense subset of $`U`$, and satisfies the following comparison property. For every open coordinate box $`D=\prod_{i=1}^n(a_i,b_i)`$ with $`a_i\lt b_i`$ and every $`s\lt t`$ such that $`\overline{D\times(s,t)}\subseteq U`$, consider any real-valued $`h`$ continuous on $`\overline{D\times(s,t)}`$ and a weak solution of the evolutionary $`p`$-Laplace equation in $`D\times(s,t)`$. If $`h\le v`$ on $`(\overline D\times\{s\})\cup(\partial D\times[s,t])`$, then $`h\le v`$ throughout $`D\times(s,t)`$.

```lean
@[expose] def _root_.PParabolic.IsSuperparabolic {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → EReal) : Prop
```

<a id="theorem-pparabolic-supersolutions-comparison-pointwisereduction-48d76e67"></a>
### `PParabolic.Supersolutions.Comparison.pointwiseReduction`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Supersolutions/Classes.lean`](../../PParabolic/Supersolutions/Classes.lean#L101)

Let $`p\gt1`$, $`U\subseteq\mathbb R^n\times\mathbb R`$, and let $`\psi`$ be a real-valued obstacle on space–time. At each space–time point $`z`$, the pointwise reduction is the extended-real infimum of $`v(z)`$ over all extended-real functions $`v`$ that are $`p`$-superparabolic on $`U`$ and satisfy $`v(y)\ge0`$ and $`v(y)\ge\psi(y)`$ for every $`y\in U`$.

```lean
@[expose] def _root_.PParabolic.Supersolutions.Comparison.pointwiseReduction {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (ψ : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : EReal
```

<a id="theorem-pparabolic-balayage-4810bd73"></a>
### `PParabolic.balayage`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Supersolutions/Classes.lean`](../../PParabolic/Supersolutions/Classes.lean#L107)

Let $`p\gt1`$, $`R,b\in\mathbb R`$, and let $`\psi`$ be a real-valued obstacle on space–time. On the continuation cylinder $`U=B_R(0)\times(b,\infty)`$, with $`B_R(0)=\{x:|x|\lt R\}`$, form the pointwise infimum $`r`$ over all extended-real $`p`$-superparabolic functions on $`U`$ that dominate both $`0`$ and $`\psi`$ on $`U`$. The balayage at a space–time point $`z`$ is the extended-real lower regularization

```math
\sup_{\rho\gt0,\;B_\rho(z)\subseteq U}\ \inf_{y\in B_\rho(z)}r(y),
```

where $`B_\rho(z)`$ is the Euclidean ball in space–time and the empty supremum is $`-\infty`$.

```lean
@[expose] def _root_.PParabolic.balayage {n : ℕ} (p : PParabolic.Exponent)
    (R b : ℝ) (ψ : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : EReal
```

<a id="theorem-pparabolic-rieszmeasure-7f62cc1b"></a>
### `PParabolic.rieszMeasure`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Supersolutions/API/RieszMeasureAndTruncation.lean`](../../PParabolic/Supersolutions/API/RieszMeasureAndTruncation.lean#L36)

**Docstring**

The unique Riesz measure of a weak supersolution on an open set.

For $`n\in\mathbb N`$, $`p\gt1`$, open $`U\subset\mathbb R^n\times\mathbb R`$, and a weak supersolution $`u`$ on $`U`$, `rieszMeasure` is the measure selected by the unique-existence result for the distributional characterization `IsRieszMeasure`.

```lean
def rieszMeasure {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ))
    (hU : IsOpen U) (u : Space n × ℝ → ℝ)
    (hu : IsWeakSupersolution p U u) : Measure U
```

<a id="theorem-pparabolic-superparabolicrieszmeasure-2136baaf"></a>
### `PParabolic.superparabolicRieszMeasure`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Supersolutions/Capacity/SuperparabolicRieszMeasure.lean`](../../PParabolic/Supersolutions/Capacity/SuperparabolicRieszMeasure.lean#L19)

Let $`n\ge1`$, $`p\gt1`$, and let $`U\subseteq\mathbb R^n\times\mathbb R`$ be open. For a real-valued $`p`$-superparabolic function $`u`$ that is locally bounded on $`U`$, its Riesz measure is the unique nonnegative, locally finite, regular Borel measure $`\mu`$ on $`U`$ admitting the following representation. There is a single vector field $`G`$, Lebesgue measurable up to a null set on $`U`$, such that on every $`Q=D\times(b,c)`$ with $`D`$ open, $`b\lt c`$ and $`\overline Q`$ compact and contained in $`U`$, one has $`u,G\in L^p(Q)`$ and $`G(\cdot,t)`$ is the weak spatial gradient of $`u(\cdot,t)`$ on $`D`$ for almost every $`t\in(b,c)`$. For every $`\varphi\in C_c^\infty(U)`$ the integrand on the left is integrable and

```math
\int_U \bigl(-u\,\partial_t\varphi + |G|^{p-2}G\cdot\nabla_x\varphi\bigr)\,dx\,dt
=\int_U\varphi\,d\mu,
```

with the flux taken to be zero where $`G=0`$.

```lean
noncomputable def superparabolicRieszMeasure {n : ℕ}
    (hn : 1 ≤ n) (p : Exponent) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (hu : IsSuperparabolic p U (fun z => (u z : EReal)))
    (hloc : ∀ z ∈ U, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M) : Measure U
```
