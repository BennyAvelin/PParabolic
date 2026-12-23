# Capacity

[Main results](../THEOREMS.md) · [Catalogue by area](README.md) · [Package overview](../OVERVIEW.md)

## Theorems

<a id="theorem-pparabolic-generalreference-capacitarypotential-le-wholespacecompactbalayage-d20bd409"></a>
### `PParabolic.GeneralReference.capacitaryPotential_le_wholeSpaceCompactBalayage`

**Audit status:** Comparator group: `WholeSpaceBalayage`; included in the release axiom audit.

**Source:** [`PParabolic/Capacity/WholeSpace/Balayage/CapacitaryPotentialLeWholeSpaceCompactBalayage.lean`](../../PParabolic/Capacity/WholeSpace/Balayage/CapacitaryPotentialLeWholeSpaceCompactBalayage.lean#L25)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Subsection 3.1 (finite-reference bound for singular whole-space exhaustion). The exhaustion follows [\[KKKP, Remark 5.2(3)\]](../REFERENCES.md#ref-kkkp), with singular reference conventions from [\[MS, Definition 3.1 and Lemma 3.2\]](../REFERENCES.md#ref-ms).

**Docstring**

Restriction of global majorants gives the lower finite-reference bound.

Let $`n\ge2`$, let $`p`$ be in the Wiener range with $`p\lt2`$, and let $`d`$ be a finite-cylinder capacity datum. At every point $`z`$ in its reference cylinder, the finite-cylinder capacitary potential is at most the whole-space compact balayage of the compact set in $`d`$, with the same height as obstacle.

```lean
theorem capacitaryPotential_le_wholeSpaceCompactBalayage {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (d : CapacityDatum n) (z : cylinder d.toReferenceCylinder) :
    (capacitaryPotential hn p hp d z : EReal) ≤
      wholeSpaceCompactBalayage hn p hp hp₂ d.compactSet d.isCompact d.height d.height_pos z.val
```

<a id="theorem-pparabolic-generalreference-existsunique-wholespacecompactbalayage-exhaustion-14681755"></a>
### `PParabolic.GeneralReference.existsUnique_wholeSpaceCompactBalayage_exhaustion`

**Audit status:** Comparator group: `WholeSpaceBalayage`; included in the release axiom audit.

**Source:** [`PParabolic/Capacity/WholeSpace/Balayage/ExistsUniqueWholeSpaceCompactBalayageExhaustion.lean`](../../PParabolic/Capacity/WholeSpace/Balayage/ExistsUniqueWholeSpaceCompactBalayageExhaustion.lean#L24)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Subsection 3.1 (existence and uniqueness for singular whole-space exhaustion). The exhaustion follows [\[KKKP, Remark 5.2(3)\]](../REFERENCES.md#ref-kkkp), with singular reference conventions from [\[MS, Definition 3.1 and Lemma 3.2\]](../REFERENCES.md#ref-ms).

Let $`n\ge2`$, let $`p`$ be in the Wiener range with $`p\lt2`$, let $`K\subset\mathbb R^n\times\mathbb R`$ be compact, and let $`a\gt0`$. There is a unique function $`u:\mathbb R^n\times\mathbb R\to\overline{\mathbb R}`$ that vanishes at every point whose time is no later than all points of $`K`$ and has the following limit property. Whenever $`b_0`$ lies strictly before every point of $`K`$, $`z_t\gt b_0`$, and a sequence of finite-cylinder data has compact set $`K`$, height $`a`$, contains $`z`$ in each reference cylinder, has nested continuation domains, and eventually contains every $`B_R\times(b_0,\infty)`$ in some continuation domain, the corresponding capacitary potentials at $`z`$ converge to $`u(z)`$.

```lean
theorem existsUnique_wholeSpaceCompactBalayage_exhaustion {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a) :
    ∃! u : Space n × ℝ → EReal,
      (∀ z : Space n × ℝ, (∀ y ∈ K, z.2 ≤ y.2) → u z = 0) ∧
      ∀ (z : Space n × ℝ) (b₀ : ℝ), (∀ y ∈ K, b₀ < y.2) → b₀ < z.2 →
      ∀ (D : ℕ → CapacityDatum n),
        (∀ k, (D k).compactSet = K) → (∀ k, (D k).height = a) →
        ∀ (hzD : ∀ k, z ∈ cylinder (D k).toReferenceCylinder),
        (∀ i j : ℕ, i ≤ j →
          continuation (D i).domain (D i).bottom ⊆ continuation (D j).domain (D j).bottom) →
        (∀ R : ℝ, 0 < R → ∃ k,
          (euclideanBall R ×ˢ Ioi b₀ : Set (Space n × ℝ)) ⊆
            continuation (D k).domain (D k).bottom) →
        Filter.Tendsto (fun k => (capacitaryPotential hn p hp (D k) ⟨z, hzD k⟩ : EReal))
          Filter.atTop (nhds (u z))
```

<a id="theorem-pparabolic-generalreference-exists-cofinal-compact-ball-references-e7757d47"></a>
### `PParabolic.GeneralReference.exists_cofinal_compact_ball_references`

**Audit status:** Comparator group: `WholeSpaceBalayage`; included in the release axiom audit.

**Source:** [`PParabolic/Capacity/WholeSpace/Balayage/ExistsCofinalCompactBallReferences.lean`](../../PParabolic/Capacity/WholeSpace/Balayage/ExistsCofinalCompactBallReferences.lean#L25)

**Reference:** Used in [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Subsection 3.1 (reference-ball exhaustion as in [\[KKKP, Remark 5.2(3)\]](../REFERENCES.md#ref-kkkp)).

**Docstring**

Centered ball references with one fixed bottom suffice for the exhaustion.

Let $`K\subset\mathbb R^n\times\mathbb R`$ be compact, let $`a\gt0`$, and take a point $`z=(x,t)`$ and time $`b_0`$ with $`b_0\lt y_t`$ for every $`y\in K`$ and $`b_0\lt t`$. There exists a sequence of ball-based finite-cylinder data with compact set $`K`$, height $`a`$, and bottom time $`b_0`$, such that each reference cylinder contains $`z`$, their continuation domains increase with the index, and for every $`R\gt0`$ some continuation domain contains $`B_R\times(b_0,\infty)`$.

```lean
theorem exists_cofinal_compact_ball_references {n : ℕ}
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a)
    (z : Space n × ℝ) (b₀ : ℝ) (hb₀ : ∀ y ∈ K, b₀ < y.2) (hbz : b₀ < z.2) :
    ∃ D : ℕ → PParabolic.CapacityDatum n,
      (∀ k, (D k).compactSet = K) ∧ (∀ k, (D k).height = a) ∧
      (∀ k, (D k).bottom = b₀) ∧
      (∀ k, z ∈ cylinder (ofBall (D k)).toReferenceCylinder) ∧
      (∀ i j : ℕ, i ≤ j →
        continuation (ofBall (D i)).domain (D i).bottom ⊆
          continuation (ofBall (D j)).domain (D j).bottom) ∧
      (∀ R : ℝ, 0 < R → ∃ k,
        (euclideanBall R ×ˢ Ioi b₀ : Set (Space n × ℝ)) ⊆
          continuation (ofBall (D k)).domain (D k).bottom)
```

<a id="theorem-pparabolic-generalreference-wholespacecompactbalayage-bounds-c9a9c2ca"></a>
### `PParabolic.GeneralReference.wholeSpaceCompactBalayage_bounds`

**Audit status:** Comparator group: `WholeSpaceBalayage`; included in the release axiom audit.

**Source:** [`PParabolic/Capacity/WholeSpace/Balayage/WholeSpaceCompactBalayageBounds.lean`](../../PParabolic/Capacity/WholeSpace/Balayage/WholeSpaceCompactBalayageBounds.lean#L24)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Subsection 3.1 (singular whole-space bounds by exhaustion). The exhaustion follows [\[KKKP, Remark 5.2(3)\]](../REFERENCES.md#ref-kkkp), with singular reference conventions from [\[MS, Definition 3.1 and Lemma 3.2\]](../REFERENCES.md#ref-ms).

**Docstring**

The constant obstacle height bounds the whole-space balayage everywhere.

Let $`n\ge2`$, let $`p`$ be in the Wiener range with $`p\lt2`$, let $`K`$ be compact, and let $`a\gt0`$. At every $`z\in\mathbb R^n\times\mathbb R`$, the whole-space compact balayage of $`K`$ with obstacle height $`a`$ lies between $`0`$ and $`a`$.

```lean
theorem wholeSpaceCompactBalayage_bounds {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a)
    (z : Space n × ℝ) :
    0 ≤ wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z ∧
      wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z ≤ (a : EReal)
```

<a id="theorem-pparabolic-generalreference-wholespacecompactbalayage-eq-zero-of-before-daa12c5a"></a>
### `PParabolic.GeneralReference.wholeSpaceCompactBalayage_eq_zero_of_before`

**Audit status:** Comparator group: `WholeSpaceBalayage`; included in the release axiom audit.

**Source:** [`PParabolic/Capacity/WholeSpace/Balayage/WholeSpaceCompactBalayageEqZeroOfBefore.lean`](../../PParabolic/Capacity/WholeSpace/Balayage/WholeSpaceCompactBalayageEqZeroOfBefore.lean#L24)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Subsection 3.1 (zero values before the source in the singular whole-space exhaustion). The exhaustion follows [\[KKKP, Remark 5.2(3)\]](../REFERENCES.md#ref-kkkp), with singular reference conventions from [\[MS, Definition 3.1 and Lemma 3.2\]](../REFERENCES.md#ref-ms).

**Docstring**

The canonical value is zero at and before every obstacle time.

Let $`n\ge2`$, let $`p`$ be in the Wiener range with $`p\lt2`$, and let $`K`$ be compact with height $`a\gt0`$. If $`z_t\le y_t`$ for every $`y\in K`$, then the whole-space compact balayage of $`K`$ at height $`a`$ vanishes at $`z`$.

```lean
theorem wholeSpaceCompactBalayage_eq_zero_of_before {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a)
    (z : Space n × ℝ) (hz : ∀ y ∈ K, z.2 ≤ y.2) :
    wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z = 0
```

<a id="theorem-pparabolic-generalreference-wholespacecompactbalayage-le-ball-add-a9e1e2d4"></a>
### `PParabolic.GeneralReference.wholeSpaceCompactBalayage_le_ball_add`

**Audit status:** Comparator group: `WholeSpaceBalayage`; included in the release axiom audit.

**Source:** [`PParabolic/Capacity/WholeSpace/Balayage/WholeSpaceCompactBalayageLeBallAdd.lean`](../../PParabolic/Capacity/WholeSpace/Balayage/WholeSpaceCompactBalayageLeBallAdd.lean#L26)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Subsection 3.1 (singular whole-space exhaustion), with the limit used in [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Subsection 5.1. The exhaustion follows [\[KKKP, Remark 5.2(3)\]](../REFERENCES.md#ref-kkkp), with singular reference conventions from [\[MS, Definition 3.1 and Lemma 3.2\]](../REFERENCES.md#ref-ms).

**Docstring**

Sufficiently large reference balls approximate the whole-space value uniformly inside.

Let $`n\ge2`$, let $`p`$ be in the Wiener range with $`p\lt2`$, let $`K`$ be compact, and let $`a,\delta\gt0`$. Suppose $`b_0`$ lies strictly before the time coordinate of every point of $`K`$. There exists $`R_\delta\gt0`$ such that, for every ball reference datum of radius at least $`R_\delta`$, bottom time at most $`b_0`$, compact set $`K`$, and height $`a`$, the whole-space compact balayage at any point of the reference cylinder is at most the finite-cylinder capacitary potential there plus $`\delta`$.

```lean
theorem wholeSpaceCompactBalayage_le_ball_add {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a)
    (b₀ : ℝ) (hb₀ : ∀ y ∈ K, b₀ < y.2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ Rδ : ℝ, 0 < Rδ ∧
      ∀ (d : PParabolic.CapacityDatum n), Rδ ≤ d.radius → d.bottom ≤ b₀ →
        d.compactSet = K → d.height = a →
        ∀ z : cylinder (ofBall d).toReferenceCylinder,
          wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z.val ≤
            ((capacitaryPotential hn p hp (ofBall d) z + δ : ℝ) : EReal)
```

<a id="theorem-pparabolic-generalreference-wholespacecompactbalayage-tendsto-453a2e28"></a>
### `PParabolic.GeneralReference.wholeSpaceCompactBalayage_tendsto`

**Audit status:** Comparator group: `WholeSpaceBalayage`; included in the release axiom audit.

**Source:** [`PParabolic/Capacity/WholeSpace/Balayage/WholeSpaceCompactBalayageTendsto.lean`](../../PParabolic/Capacity/WholeSpace/Balayage/WholeSpaceCompactBalayageTendsto.lean#L26)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Subsection 3.1 (convergence in the singular whole-space exhaustion). The exhaustion follows [\[KKKP, Remark 5.2(3)\]](../REFERENCES.md#ref-kkkp), with singular reference conventions from [\[MS, Definition 3.1 and Lemma 3.2\]](../REFERENCES.md#ref-ms).

**Docstring**

Every nested family cofinal above one early bottom converges to the compact balayage.

Let $`n\ge2`$, let $`p`$ be in the Wiener range with $`p\lt2`$, let $`K`$ be compact, and let $`a\gt0`$. Suppose $`b_0`$ lies strictly before every point of $`K`$ and before $`z`$, and let a sequence of finite-cylinder data have compact set $`K`$, height $`a`$, and reference cylinders containing $`z`$. If the continuation domains are nested and eventually contain every $`B_R\times(b_0,\infty)`$ for some index depending on $`R\gt0`$, then the capacitary potentials at $`z`$ converge to the whole-space compact balayage of $`K`$ at height $`a`$.

```lean
theorem wholeSpaceCompactBalayage_tendsto {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a)
    (z : Space n × ℝ) (b₀ : ℝ) (hb₀ : ∀ y ∈ K, b₀ < y.2) (hbz : b₀ < z.2)
    (D : ℕ → CapacityDatum n)
    (hKD : ∀ k, (D k).compactSet = K) (haD : ∀ k, (D k).height = a)
    (hzD : ∀ k, z ∈ cylinder (D k).toReferenceCylinder)
    (hnested : ∀ i j : ℕ, i ≤ j →
      continuation (D i).domain (D i).bottom ⊆ continuation (D j).domain (D j).bottom)
    (hcofinal : ∀ R : ℝ, 0 < R → ∃ k,
      (euclideanBall R ×ˢ Ioi b₀ : Set (Space n × ℝ)) ⊆
        continuation (D k).domain (D k).bottom) :
    Filter.Tendsto (fun k => (capacitaryPotential hn p hp (D k) ⟨z, hzD k⟩ : EReal))
      Filter.atTop (nhds (wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z))
```

<a id="theorem-pparabolic-capacitarypotential-issuperparabolic-58e8726f"></a>
### `PParabolic.capacitaryPotential_isSuperparabolic`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/API/CapacitaryPotentialSuperparabolicity.lean`](../../PParabolic/Capacity/API/CapacitaryPotentialSuperparabolicity.lean#L22)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Subsection 2.2 and Definition 3.1. The weak-supersolution property uses [\[KLPSh, Theorem 8\]](../REFERENCES.md#ref-klpsh) (p > 2) and [\[GKM, Theorem 2.12\]](../REFERENCES.md#ref-gkm) (1 < p < 2). The full essential lower-limit representative uses [\[Liao, Theorem 2.3\]](../REFERENCES.md#ref-liao) with time exponent one.

**Docstring**

The capacitary potential is superparabolic and admits its canonical weak representative.

Let $`n\ge2`$ and let $`p`$ satisfy $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$. Take a finite reference cylinder $`B_R\times(b,c)`$ with $`R\gt0`$ and $`b\lt c`$, a compact subset $`K`$ of that cylinder, and a height $`a\gt0`$. The balayage of $`a\mathbf{1}_K`$ is superparabolic on the continuation domain $`\Omega=B_R\times(b,\infty)`$. It is lower semicontinuous, takes values in $`(-\infty,\infty]`$, is finite on a dense subset of $`\Omega`$, and satisfies parabolic boundary comparison with continuous $`p`$-parabolic functions on every rectangular space–time box whose closure lies in $`\Omega`$. There is a real-valued weak supersolution $`u`$ on $`\Omega`$ such that both $`u`$ and its essential lower limit relative to $`\Omega`$ agree pointwise with this balayage on $`\Omega`$.

```lean
theorem PParabolic.capacitaryPotential_isSuperparabolic :
    ∀ {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (d : PParabolic.CapacityDatum n),
    PParabolic.IsSuperparabolic p (PParabolic.Capacity.continuation d)
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)) ∧
    ∃ u : PParabolic.Space n × ℝ → ℝ,
      (∀ z : PParabolic.Capacity.continuation d, (u z.val : EReal) = PParabolic.Capacity.reducedContinuation p d z) ∧
      PParabolic.IsWeakSupersolution p (PParabolic.Capacity.continuation d) u ∧
      (∀ z : PParabolic.Capacity.continuation d,
        PParabolic.essLiminf (PParabolic.Capacity.continuation d) u z =
          PParabolic.Capacity.reducedContinuation p d z)
```

<a id="theorem-pparabolic-exists-paraboliccapacity-height-comparison-75c67dcd"></a>
### `PParabolic.exists_parabolicCapacity_height_comparison`

**Audit status:** Comparator group: `CompactHeight`; included in the release axiom audit.

**Source:** [`PParabolic/Capacity/Intrinsic/HeightComparison/ExistsParabolicCapacityHeightComparison.lean`](../../PParabolic/Capacity/Intrinsic/HeightComparison/ExistsParabolicCapacityHeightComparison.lean#L20)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Lemma 3.6, finite-reference case; by time scaling from [\[KKKP, Lemma 6.4\]](../REFERENCES.md#ref-kkkp).

**Docstring**

Same-set height comparison on every centred-ball reference.

Let $`n\ge2`$ and $`p\gt2`$. There is a constant $`C\gt0`$ such that for every finite-cylinder datum $`d`$, if $`a`$ is its height and $`0\lt h\le a`$, then the real-valued finite-cylinder capacity of the same datum at height $`h`$ is at most $`C\bigl[(h/a)^{p-1}+(h/a)^{1/(p-1)}\bigr]`$ times the real-valued capacity of $`d`$. It also satisfies the sharper bound with factor $`C(h/a)^{1/(p-1)}`$.

```lean
theorem PParabolic.exists_parabolicCapacity_height_comparison
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : PParabolic.CapacityDatum n)
      (h : ℝ) (hh : 0 < h), h ≤ d.height →
      let dh : PParabolic.CapacityDatum n := { d with height := h, height_pos := hh }
      (PParabolic.parabolicCapacity hn p (Or.inr hp) dh).toReal ≤
        C*((h/d.height)^(p.val-1)+(h/d.height)^(1/(p.val-1))) *
          (PParabolic.parabolicCapacity hn p (Or.inr hp) d).toReal ∧
      (PParabolic.parabolicCapacity hn p (Or.inr hp) dh).toReal ≤
        C*(h/d.height)^(1/(p.val-1)) *
          (PParabolic.parabolicCapacity hn p (Or.inr hp) d).toReal
```

<a id="theorem-pparabolic-exists-penalty-family-ball-2bb9d6fa"></a>
### `PParabolic.exists_penalty_family_ball`

**Audit status:** Comparator group: `CompactHeight`; included in the release axiom audit.

**Source:** [`PParabolic/Capacity/Compact/Penalty/ExistsPenaltyFamilyBall.lean`](../../PParabolic/Capacity/Compact/Penalty/ExistsPenaltyFamilyBall.lean#L25)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Lemma 3.8, ball case. The proof invokes [\[Lions\]](../REFERENCES.md#ref-lions), [\[Zeidler, Theorem 30.A\]](../REFERENCES.md#ref-zeidler) and [\[Liu, Theorem 1.1 and Remarks 1.1(1) and 1.2(2)\]](../REFERENCES.md#ref-liu) for evolution and [\[DiB86, Theorems 1 and 3\]](../REFERENCES.md#ref-dib86) for continuity when p > 2. The continuity of the limiting potential uses [\[KKKP, Section 4, before Lemma 4.2\]](../REFERENCES.md#ref-kkkp) (p > 2) and [\[GKM, Theorem 2.11\]](../REFERENCES.md#ref-gkm) (singular range). Riesz-measure convergence uses [\[KKKP, Theorem 3.2\]](../REFERENCES.md#ref-kkkp) and [\[MS, Lemma 2.2\]](../REFERENCES.md#ref-ms) in the respective ranges.

**Docstring**

Both exponent ranges, one coherent family, and all ball penalty clauses.
The index `j` represents the positive integer `N = j+1`.

Let $`n\ge2`$ and let $`p`$ satisfy $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$. Fix $`R\gt0`$, $`b\lt c`$, and $`a\ge0`$, and suppose $`\psi:\mathbb R^n\times\mathbb R\to\mathbb R`$ is continuous with compact topological support $`K\subset B_R\times(b,c)`$ and $`0\le\psi\le a`$. If $`p\lt2`$, assume the spatial slices of $`\psi`$ share one Lipschitz constant. Write $`\Omega=B_R\times(b,\infty)`$.

For each $`j=0,1,\ldots`$ and $`T\gt b`$, there is a unique Cauchy–Dirichlet energy solution $`u\in C([b,T];L^2(B_R))`$ on $`B_R\times(b,T)`$ with zero initial and lateral data and reaction $`(j+1)\max(\psi-u,0)`$. There are functions $`u_j`$ continuous on $`\overline{B_R}\times[b,T]`$ for every $`T\gt b`$ that represent the corresponding solutions for almost every time and almost every spatial point. Each $`u_j`$ vanishes on $`\overline{B_R}\times\{b\}`$ and on $`\partial B_R\times[b,\infty)`$. On $`\Omega`$ the $`u_j`$ are nondecreasing in $`j`$ and satisfy $`0\le u_j\le a`$.

Each $`u_j`$ has a coherent spatial weak gradient $`G_j`$, and $`u_j,G_j\in L^p(\Omega)`$. On every $`B_R\times(b,T)`$ with $`T\gt b`$, the two belong to $`L^p`$ for product Lebesgue measure and $`G_j(\cdot,t)`$ is the spatial weak gradient of $`u_j(\cdot,t)`$ for almost every $`t\in(b,T)`$.

The $`u_j`$ converge uniformly on compact subsets of $`\Omega`$ to a function $`U`$ continuous on $`\overline{B_R}\times[b,\infty)`$. On $`\Omega`$, $`U`$ equals the balayage of $`\psi`$ and is a weak supersolution with spatial gradient $`H`$ and a finite regular Riesz measure $`\mu`$ supported in $`K`$. For every $`j`$ let $`f_j=(j+1)\max(\psi-u_j,0)`$, $`M_j=\int_\Omega f_j\,dz`$, and $`d\nu_j=f_j\,dz`$ on $`\Omega`$. Each $`\nu_j`$ is finite, regular, and supported in $`K`$. For every smooth compactly supported test function $`\varphi`$ on $`\Omega`$, the weak integrand $`-v\partial_t\varphi+|F|^{p-2}F\cdot\nabla_x\varphi`$ is integrable and has integral $`\int_\Omega\varphi\,d\sigma`$ for $`(v,F,\sigma)=(U,H,\mu)`$ and for $`(v,F,\sigma)=(u_j,G_j,\nu_j)`$ for every $`j`$. The measures $`\nu_j`$ converge to $`\mu`$ against all continuous compactly supported functions on $`\Omega`$, and $`\nu_j(\Omega)\to\mu(\Omega)`$.

For every $`j`$, $`f_j\in L^1(\Omega)`$, $`\nu_j(\Omega)=M_j`$, and $`\int_\Omega |G_j|^p\,dz\le aM_j`$. There is a $`B\ge0`$ such that $`M_j\le B`$ and $`\int_\Omega |G_j|^p\,dz\le aB`$ for all $`j`$. If $`a\gt0`$, let $`C`$ be the real-valued finite-cylinder capacity of $`K`$ at height $`a`$ in $`B_R\times(b,c)`$. Then $`M_j\le C`$ and $`\int_\Omega |G_j|^p\,dz\le aC`$ for every $`j`$.

```lean
theorem PParabolic.exists_penalty_family_ball
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (R : ℝ) (hR : 0 < R) (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hLip : p.val < 2 → ∃ L : NNReal, ∀ t : ℝ, LipschitzWith L (fun x => ψ (x,t))) :
    let D := PParabolic.euclideanBall (n := n) R
    let Ω := D ×ˢ Ioi b
    ∃ hpE : PParabolic.IsEnergyExponent n p,
    ∃ paths : ℕ → (T : ℝ) → (hT : b < T) → PParabolic.FunctionSpaces.Evolution.HPath D b T,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
    ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ U : PParabolic.Space n × ℝ → ℝ,
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ ν : ℕ → Measure Ω, ∃ μ : Measure Ω, ∃ B : ℝ,
      let f := fun (j : ℕ) (z : PParabolic.Space n × ℝ) =>
        ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0
      let M := fun j => ∫ z, f j z ∂volume.restrict Ω
      (∀ j T (hT : b < T),
        PParabolic.IsCauchyDirichletSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0
          (fun x t s => ((j+1:ℕ):ℝ) * max (ψ (x,t.val)-s) 0) (paths j T hT)) ∧
      (∀ j T (hT : b < T) (w : PParabolic.FunctionSpaces.Evolution.HPath D b T),
        PParabolic.IsCauchyDirichletSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0
          (fun x t s => ((j+1:ℕ):ℝ) * max (ψ (x,t.val)-s) 0) w → w = paths j T hT) ∧
      (∀ j T (hT : b < T),
        ContinuousOn (u j) (closure D ×ˢ Icc b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) ∧
      (∀ j, ∀ z ∈ closure D ×ˢ Ici b,
        (z.2 = b ∨ z.1 ∈ frontier D) → u j z = 0) ∧
      (∀ j, ∀ z ∈ Ω, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ z ∈ Ω, Monotone (fun j => u j z)) ∧
      ContinuousOn U (closure D ×ˢ Ici b) ∧
      (∀ z ∈ Ω, (U z : EReal) = PParabolic.balayage p R b ψ z) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (u j) (G j) ∧
        MemLp (u j) p.q (volume.restrict Ω) ∧ MemLp (G j) p.q (volume.restrict Ω)) ∧
      (∀ j T (hT : b < T),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (u j) (G j)) ∧
      PParabolic.IsWeakSupersolutionWith p Ω U H ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val) (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val z) =
          ∫ z : Ω, φ.val z.val ∂μ) ∧
      (∀ j, IsFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
        ν j = Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
          (volume.withDensity (fun z => ENNReal.ofReal (f j z))) ∧
        (ν j).support ⊆ {z : Ω | z.val ∈ tsupport ψ}) ∧
      IsFiniteMeasure μ ∧ Measure.Regular μ ∧
      μ.support ⊆ {z : Ω | z.val ∈ tsupport ψ} ∧
      (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val) (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val z) =
          ∫ z : Ω, φ.val z.val ∂ν j) ∧
      (∀ φ : Ω → ℝ, Continuous φ → HasCompactSupport φ →
        Tendsto (fun j => ∫ z : Ω, φ z ∂ν j) atTop (𝓝 (∫ z : Ω, φ z ∂μ))) ∧
      Tendsto (fun j => (ν j) Set.univ) atTop (𝓝 (μ Set.univ)) ∧
      (∀ j, Integrable (f j) (volume.restrict Ω) ∧
        ENNReal.ofReal (M j) = (ν j) Set.univ ∧
        (∫⁻ z, ‖G j z‖ₑ^p.val ∂volume.restrict Ω) ≤ ENNReal.ofReal (a*M j)) ∧
      0 ≤ B ∧ (∀ j, M j ≤ B ∧
        (∫⁻ z, ‖G j z‖ₑ^p.val ∂volume.restrict Ω) ≤ ENNReal.ofReal (a*B)) ∧
      (∀ ha' : 0 < a,
        let d : PParabolic.CapacityDatum n :=
          ⟨R,b,c,a,tsupport ψ,hR,hbc,ha',hcψ.isCompact,hsψ⟩
        ∀ j, M j ≤ (PParabolic.parabolicCapacity hn p hp d).toReal ∧
          (∫⁻ z, ‖G j z‖ₑ^p.val ∂volume.restrict Ω) ≤
            ENNReal.ofReal (a*(PParabolic.parabolicCapacity hn p hp d).toReal))
```

<a id="theorem-pparabolic-exists-wholespacecapacity-height-comparison-72a739ed"></a>
### `PParabolic.exists_wholeSpaceCapacity_height_comparison`

**Audit status:** Comparator group: `CompactHeight`; included in the release axiom audit.

**Source:** [`PParabolic/Capacity/Intrinsic/HeightComparison/ExistsWholeSpaceCapacityHeightComparison.lean`](../../PParabolic/Capacity/Intrinsic/HeightComparison/ExistsWholeSpaceCapacityHeightComparison.lean#L20)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Lemma 3.6, whole-space case; by time scaling and exhaustion from [\[KKKP, Lemma 6.4\]](../REFERENCES.md#ref-kkkp).

**Docstring**

Same-set height comparison for compact whole-space sources.

Let $`n\ge2`$ and $`p\gt2`$. There is a constant $`C=C(n,p)\gt0`$ such that for every compact $`K\subset\mathbb R^n\times\mathbb R`$ and every $`0\lt h\le a`$, the whole-space capacity of $`K`$ at height $`h`$ is at most $`C\bigl[(h/a)^{p-1}+(h/a)^{1/(p-1)}\bigr]`$ times its capacity at height $`a`$. The sharper bound with factor $`C(h/a)^{1/(p-1)}`$ also holds.

```lean
theorem PParabolic.exists_wholeSpaceCapacity_height_comparison
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
      (a h : ℝ) (ha : 0 < a) (hh : 0 < h), h ≤ a →
      (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ K h hK hh).toReal ≤
        C*((h/a)^(p.val-1)+(h/a)^(1/(p.val-1))) *
          (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ K a hK ha).toReal ∧
      (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ K h hK hh).toReal ≤
        C*(h/a)^(1/(p.val-1)) *
          (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ K a hK ha).toReal
```

<a id="theorem-pparabolic-paraboliccapacity-mono-height-1acbb717"></a>
### `PParabolic.parabolicCapacity_mono_height`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/API/CapacityHeightMonotonicity.lean`](../../PParabolic/Capacity/API/CapacityHeightMonotonicity.lean#L19)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Subsection 3.1 (height monotonicity of capacity).

**Docstring**

Increasing the positive height of a capacity datum increases its capacity.

Let $`n\ge2`$, let $`p`$ be in the Wiener range, and fix a finite-cylinder datum $`d`$. For any positive heights $`a_1\le a_2`$, the finite-cylinder parabolic capacity with the same radius, time interval, and compact set is nondecreasing in height: its value at $`a_1`$ is at most its value at $`a_2`$.

```lean
theorem parabolicCapacity_mono_height {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) (a₁ a₂ : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha : a₁ ≤ a₂) :
    Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp
        { d with height := a₁, height_pos := ha₁ } ≤
      Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp
        { d with height := a₂, height_pos := ha₂ }
```

<a id="theorem-pparabolic-rieszmeasure-intrinsicscaling-5875f689"></a>
### `PParabolic.rieszMeasure_intrinsicScaling`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/API/IntrinsicRieszMeasureScaling.lean`](../../PParabolic/Capacity/API/IntrinsicRieszMeasureScaling.lean#L22)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Subsection 3.2 (scaling of Riesz mass).

**Docstring**

Intrinsic affine scaling preserves weak equations and rescales their Riesz measures.

Let $`n\ge2`$, let $`p`$ be in the Wiener range, let $`U\subset\mathbb R^n\times\mathbb R`$ be open, and let $`u:U\to\mathbb R`$ be a weak supersolution. Given a capacity datum $`d`$, amplitude $`q\gt0`$, spatial scale $`r\gt0`$, and time shift $`b`$, put $`s=q^{2-p}r^p`$, $`T(x,t)=(rx,b+st)`$, $`V=T^{-1}(U)`$, and $`v=q^{-1}u\circ T`$. The theorem gives the locally finite regular Riesz measures of $`u`$ on $`U`$ and $`v`$ on $`V`$, uniquely characterized by their weak formulations; $`v`$ is a weak supersolution, and if $`u`$ is a weak solution then so is $`v`$. For each measurable $`F\subset V`$, the measures satisfy $`\mu_v(F)=(qr^n)^{-1}\mu_u(T(F))`$, and the time-derivative and spatial-flux weak identities transform with factors $`qr^n`$ and $`q^{p-1}r^{n-p}s`$ (equivalently $`qr^n`$ for the rescaled flux). If $`d`$ has spatial radius $`R`$, time interval $`(t_1,t_2)`$, height $`h`$, and compact set $`K`$, then the theorem gives a datum $`d'`$ with radius $`R/r`$, time interval $`((t_1-b)/s,(t_2-b)/s)`$, height $`h/q`$, and compact set $`T^{-1}(K)`$. Its cylinder and continuation domain are the inverse images under $`T`$ of those for $`d`$, and its balayage is $`q^{-1}`$ times the original balayage after applying $`T`$.

```lean
theorem PParabolic.rieszMeasure_intrinsicScaling :
    ∀ {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (d : PParabolic.CapacityDatum n) (q r b : ℝ) (hq : 0 < q) (hr : 0 < r),
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    let V := T ⁻¹' U
    let v := fun z => q⁻¹ * u (T z)
    ∃ μu : Measure U,
      IsLocallyFiniteMeasure μu ∧ Measure.Regular μu ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict U) ∧
          (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =
            ∫ y : U, φ.val y.val ∂μu) ∧
        (∀ ν : Measure U,
          (IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
            ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u H ∧
              (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
                Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ)
                  (volume.restrict U) ∧
                (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ y) =
                  ∫ y : U, φ.val y.val ∂ν)) → ν = μu) ∧
        PParabolic.IsWeakSupersolution p V v ∧
        (PParabolic.IsWeakSolution p U u →
          PParabolic.IsWeakSolution p V v) ∧
        ∃ μv : Measure V,
          IsLocallyFiniteMeasure μv ∧ Measure.Regular μv ∧
          ∃ Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V v Gv ∧
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ)
                (volume.restrict V) ∧
              (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ y) =
                ∫ y : V, φ.val y.val ∂μv) ∧
            (∀ ν : Measure V,
              (IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
                ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                  PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V v H ∧
                  (∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
                    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ)
                      (volume.restrict V) ∧
                    (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ y) =
                      ∫ y : V, φ.val y.val ∂ν)) → ν = μv) ∧
            (∀ F : Set (PParabolic.Space n × ℝ), MeasurableSet F → F ⊆ V →
              μv (Subtype.val ⁻¹' F) =
                ENNReal.ofReal ((q * r ^ n)⁻¹) *
                  μu (Subtype.val ⁻¹' (T '' F))) ∧
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
              (∫ y in U,
                -u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
                  (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) y) =
                q * r ^ n *
                  (∫ y in V,
                    -(q⁻¹ * u (T y)) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y) ∧
              (∫ y in U,
                inner ℝ (PParabolic.Equation.pFlux p (G y))
                  (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                    (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) y)) =
                q ^ (p.val - 1) * r ^ ((n : ℝ) - p.val) * s *
                  (∫ y in V,
                    inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient
                      (0 : PParabolic.Space n) b r s q G y))
                      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) ∧
              (∫ y in U,
                inner ℝ (PParabolic.Equation.pFlux p (G y))
                  (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                    (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) y)) =
                q * r ^ n *
                  (∫ y in V,
                    inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient
                      (0 : PParabolic.Space n) b r s q G y))
                      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))) ∧
        ∃ d' : PParabolic.CapacityDatum n,
          d'.radius = d.radius / r ∧
          d'.bottom = (d.bottom - b) / s ∧
          d'.top = (d.top - b) / s ∧
          d'.height = d.height / q ∧
          d'.compactSet = T ⁻¹' d.compactSet ∧
          T ⁻¹' PParabolic.Capacity.cylinder d = PParabolic.Capacity.cylinder d' ∧
          T ⁻¹' PParabolic.Capacity.continuation d = PParabolic.Capacity.continuation d' ∧
          (∀ z ∈ PParabolic.Capacity.continuation d',
            PParabolic.balayage p d'.radius d'.bottom
              (PParabolic.Capacity.obstacle d') z =
              ((q⁻¹ : ℝ) : EReal) *
                PParabolic.balayage p d.radius d.bottom
                  (PParabolic.Capacity.obstacle d) (T z))
```

<a id="theorem-pparabolic-tendsto-penalty-reduction-c313beb2"></a>
### `PParabolic.tendsto_penalty_reduction`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/API/PenaltyReductionConvergence.lean`](../../PParabolic/Capacity/API/PenaltyReductionConvergence.lean#L22)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Lemma 3.8, ball case for p > 2 (existence and continuity of the penalizations and their locally uniform convergence to the potential). The proof invokes [\[Lions\]](../REFERENCES.md#ref-lions), [\[Zeidler, Theorem 30.A\]](../REFERENCES.md#ref-zeidler) and [\[Liu, Theorem 1.1 and Remarks 1.1(1) and 1.2(2)\]](../REFERENCES.md#ref-liu) for evolution, [\[DiB86, Theorems 1 and 3\]](../REFERENCES.md#ref-dib86) for continuity, and [\[KKKP, Section 4, before Lemma 4.2\]](../REFERENCES.md#ref-kkkp) for continuity of the limiting potential.

**Docstring**

Continuous obstacle penalties converge locally uniformly to the canonical reduction.

Let $`n\ge2`$, $`p\gt2`$, $`R\gt0`$, $`b\lt c`$, and $`a\ge0`$. Suppose $`\psi`$ is continuous, has compact support contained in $`B_R\times(b,c)`$, and satisfies $`0\le\psi\le a`$. For each $`j`$ and every $`T\gt b`$ there is an evolution solution on $`B_R\times(b,T)`$ with zero initial and lateral boundary data and reaction $`(j+1)\max\left\{\psi-u_+,0\right\}`$, where $`u_+=\max\left\{u,0\right\}`$ is the positive part of the solution. These solutions have representatives $`u_j`$ continuous on $`\overline{B_R}\times[b,T]`$ for every $`T\gt b`$, and $`u_j\to U`$ uniformly on each compact subset of $`\Omega=B_R\times(b,\infty)`$ for some function $`U`$. On $`\Omega`$, $`U`$ equals the lower semicontinuous regularization of the pointwise reduction of $`\psi`$.

```lean
theorem PParabolic.tendsto_penalty_reduction :
    ∀ {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a),
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    ∃ hpE : PParabolic.IsEnergyExponent n p,
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      (∀ j T (hT : b < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
          (paths j T hT)) ∧
      (∀ j T (hT : b < T),
        ContinuousOn (u j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω →
        TendstoUniformlyOn (fun j z => u j z) U atTop K) ∧
      (∀ z ∈ Ω,
        PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ) z =
          (U z : EReal))
```

## Definitions

<a id="theorem-pparabolic-capacity-sufficiency-capc-a-d9008354"></a>
### `PParabolic.Capacity.Sufficiency.capc_a`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/API/IntrinsicWienerMeasure.lean`](../../PParabolic/Capacity/API/IntrinsicWienerMeasure.lean#L39)

**Docstring**

The real-valued intrinsic capacity at a positive increment `q`.

For $`n\ge2`$, $`p`$ in the Wiener range, intrinsic data with domain $`\Theta`$ and spatial scale $`L`$, height $`a\gt0`$, index $`j`$, and increment $`q\gt0`$, `capc_a` is the real number $`\mu(K_{j,q})`$, where $`\mu`$ is the finite-cylinder Riesz measure of the capacitary potential for the associated datum. Here $`K_{j,q}=\Theta^c\cap(\overline{B_{\rho_{j,q}}}\times[-4\cdot2^{-j},-2\cdot2^{-j}])`$, $`\rho_{j,q}=(q^{p-2}2^{-j})^{1/p}`$, and the datum has radius $`8L\rho_{j,q}`$, time interval $`(-5\cdot2^{-j},2^{-j})`$, height $`a`$, and compact set $`K_{j,q}`$.

```lean
def Capacity.Sufficiency.capc_a :
    {n : ℕ} → 2 ≤ n → (p : Exponent) → IsWienerExponent n p →
      IntrinsicData n p → (a : ℝ) → 0 < a → ℕ → (q : ℝ) → 0 < q → ℝ
```

<a id="theorem-pparabolic-capacity-sufficiency-intrinsicadmissibleset-1306ba13"></a>
### `PParabolic.Capacity.Sufficiency.intrinsicAdmissibleSet`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/API/IntrinsicWienerMeasure.lean`](../../PParabolic/Capacity/API/IntrinsicWienerMeasure.lean#L21)

**Docstring**

The admissible increments for the intrinsic capacity test at index `j`.

For $`n\ge2`$, $`p`$ in the Wiener range, intrinsic data $`T`$, height $`a\gt0`$, and index $`j`$, `intrinsicAdmissibleSet` is the set of increments $`q`$ such that $`j\ge1`$, $`0\lt q\le a`$, and `capc_a` at $`(j,q)`$ exceeds $`C_*q\rho_{j,q}^{\,n}`$, where $`C_*`$ is the threshold of $`T`$ and $`\rho_{j,q}=(q^{p-2}2^{-j})^{1/p}`$.

```lean
def Capacity.Sufficiency.intrinsicAdmissibleSet :
    {n : ℕ} → 2 ≤ n → (p : Exponent) → IsWienerExponent n p →
      IntrinsicData n p → (a : ℝ) → 0 < a → ℕ → Set ℝ
```

<a id="theorem-pparabolic-capacity-sufficiency-intrinsiccapacitydata-78b8cb36"></a>
### `PParabolic.Capacity.Sufficiency.intrinsicCapacityData`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/IntrinsicCapacity.lean`](../../PParabolic/Capacity/IntrinsicCapacity.lean#L21)

Let $`p\gt1`$ and let the intrinsic data consist of a bounded open $`\Theta\subseteq\mathbb R^n\times\mathbb R`$ with $`(0,0)\in\partial\Theta`$, a scale $`L\gt4`$, and a threshold $`C_*\gt0`$, with $`L=8`$ if $`p\lt2`$. For height $`a\gt0`$, index $`j\in\mathbb N`$, and $`q\gt0`$, put $`s=2^{-j}`$ and $`\rho=(q^{p-2}s)^{1/p}`$. The capacity datum has height $`a`$, radius $`8L\rho`$, bottom time $`-5s`$, top time $`s`$, and compact set $`K=\Theta^c\cap(\overline{B_\rho(0)}\times[-4s,-2s])`$.

```lean
@[expose] def _root_.PParabolic.Capacity.Sufficiency.intrinsicCapacityData {n : ℕ} {p : PParabolic.Exponent}
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) (q : ℝ)
    (hq : 0 < q) : PParabolic.CapacityDatum n
```

<a id="theorem-pparabolic-capacity-continuation-92457bc4"></a>
### `PParabolic.Capacity.continuation`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/CompactReduction.lean`](../../PParabolic/Capacity/CompactReduction.lean#L38)

For a capacity datum with radius $`R`$ and bottom time $`b`$, the continuation cylinder is $`B_R(0)\times(b,\infty)`$, where $`B_R(0)`$ is the open Euclidean ball.

```lean
@[expose] def _root_.PParabolic.Capacity.continuation {n : ℕ} (d : PParabolic.CapacityDatum n) : Set (PParabolic.Space n × ℝ)
```

<a id="theorem-pparabolic-capacity-cylinder-028531bc"></a>
### `PParabolic.Capacity.cylinder`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/CompactReduction.lean`](../../PParabolic/Capacity/CompactReduction.lean#L35)

For a capacity datum with radius $`R`$, bottom time $`b`$, and top time $`c`$, its cylinder is $`B_R(0)\times(b,c)`$, where $`B_R(0)`$ is the open Euclidean ball.

```lean
@[expose] def _root_.PParabolic.Capacity.cylinder {n : ℕ} (d : PParabolic.CapacityDatum n) : Set (PParabolic.Space n × ℝ)
```

<a id="theorem-pparabolic-capacity-obstacle-99983fb9"></a>
### `PParabolic.Capacity.obstacle`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/CompactReduction.lean`](../../PParabolic/Capacity/CompactReduction.lean#L41)

For a capacity datum of height $`a`$ with compact set $`K`$, the obstacle on $`\mathbb R^n\times\mathbb R`$ is $`\psi(z)=a\mathbf 1_K(z)`$. It equals $`a`$ on $`K`$ and zero elsewhere.

```lean
@[expose] def _root_.PParabolic.Capacity.obstacle {n : ℕ} (d : PParabolic.CapacityDatum n) : PParabolic.Space n × ℝ → ℝ
```

<a id="theorem-pparabolic-capacity-reducedcontinuation-6b801333"></a>
### `PParabolic.Capacity.reducedContinuation`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/CompactReduction.lean`](../../PParabolic/Capacity/CompactReduction.lean#L52)

Let $`p\gt1`$ and let a capacity datum have radius $`R`$, bottom time $`b`$, height $`a`$, and compact set $`K`$. On $`U=B_R(0)\times(b,\infty)`$, take the pointwise infimum $`v`$ of the nonnegative $`p`$-superparabolic functions on $`U`$ that dominate $`a\mathbf 1_K`$ at every point of $`U`$. The reduced continuation at $`z\in U`$ is the extended-real value $`\sup_{r\gt0,\, B_r(z)\subseteq U}\inf_{y\in B_r(z)}v(y)`$, with Euclidean space-time balls $`B_r(z)`$.

```lean
@[expose] def _root_.PParabolic.Capacity.reducedContinuation {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.CapacityDatum n) :
    PParabolic.Capacity.continuation d → EReal
```

<a id="theorem-pparabolic-capacitydatum-e6a7350b"></a>
### `PParabolic.CapacityDatum`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/CompactReduction.lean`](../../PParabolic/Capacity/CompactReduction.lean#L23)

**Docstring**

Exactly the primitive source data a>0, R>0, b<c, compact K compactly
contained in B_R × (b,c). No PDE conclusion is a field.

A capacity datum in dimension $`n`$ consists of a radius $`R\gt0`$, real times $`b\lt c`$, a height $`a\gt0`$, and a compact set $`K\subseteq B_R(0)\times(b,c)`$, where $`B_R(0)`$ is the open Euclidean ball in $`\mathbb R^n`$.

```lean
structure _root_.PParabolic.CapacityDatum (n : ℕ) where
  radius : ℝ
  bottom : ℝ
  top : ℝ
  height : ℝ
  compactSet : Set (PParabolic.Space n × ℝ)
  radius_pos : 0 < radius
  bottom_lt_top : bottom < top
  height_pos : 0 < height
  isCompact : IsCompact compactSet
  subset : compactSet ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall radius) bottom top
```

<a id="theorem-pparabolic-coefficient-capacitydatum-7bed87dd"></a>
### `PParabolic.Coefficient.CapacityDatum`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/Coefficient/Reference.lean`](../../PParabolic/Capacity/Coefficient/Reference.lean#L110)

**Docstring**

A finite reference cylinder, a positive height and a compact subset of that cylinder in `def:parabolic-capacity` (in the forthcoming revision of arXiv:2610.26466).

A capacity datum consists of a smooth reference base, finite times $`b\lt c`$, a height $`a\gt0`$, and a compact subset of the open cylinder between $`b`$ and $`c`$.

```lean
structure CapacityDatum (n : ℕ) extends ReferenceCylinder n where
  height : ℝ
  compactSet : Set (Space n × ℝ)
  height_pos : 0 < height
  isCompact : IsCompact compactSet
  subset : compactSet ⊆ cylinder toReferenceCylinder
```

<a id="theorem-pparabolic-coefficient-haszeroreferencevalues-cee4d357"></a>
### `PParabolic.Coefficient.HasZeroReferenceValues`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/Coefficient/Reference.lean`](../../PParabolic/Capacity/Coefficient/Reference.lean#L155)

**Docstring**

Zero reference data consist of a full-ray zero-lateral profile and the right averaged initial trace in `def:parabolic-capacity` (in the forthcoming revision of arXiv:2610.26466).

On $`D\times(b,\infty)`$ the function is almost everywhere strongly measurable and has an $`L^p`$ time profile in the zero-trace spatial Sobolev space representing its slices almost everywhere. Its right averaged initial square integral tends to zero.

```lean
def HasZeroReferenceValues (p : Exponent) (D : ReferenceDomain n) (b : ℝ)
    (u : Space n × ℝ → ℝ) : Prop
```

<a id="theorem-pparabolic-coefficient-isrealcapacity-fca14f5b"></a>
### `PParabolic.Coefficient.IsRealCapacity`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/Coefficient/Definitions.lean`](../../PParabolic/Capacity/Coefficient/Definitions.lean#L229)

**Docstring**

A nonnegative real mass satisfies the graph through its exact extended nonnegative value in `def:parabolic-capacity` (in the forthcoming revision of arXiv:2610.26466).

The real number $`c`$ is nonnegative, and its exact extended nonnegative value equals the mass on the compact set of a capacitary measure for the finite-cylinder reduction.

```lean
def IsRealCapacity (p : Exponent) (A : StructureOperator n) (d : CapacityDatum n) (c : ℝ) : Prop
```

<a id="theorem-pparabolic-coefficient-isrieszmeasure-613cec71"></a>
### `PParabolic.Coefficient.IsRieszMeasure`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/Coefficient/Measure.lean`](../../PParabolic/Capacity/Coefficient/Measure.lean#L101)

**Docstring**

The Riesz relation with the coherent gradient quantified existentially in `eq:riesz` (in the forthcoming revision of arXiv:2610.26466).

There is one coherent weak gradient such that the regular locally finite measure $`\mu`$ represents the weak residual of $`u`$ on every signed smooth test supported in $`U`$.

```lean
def IsRieszMeasure (p : Exponent) (A : StructureOperator n) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (μ : Measure U) : Prop
```

<a id="theorem-pparabolic-coefficient-admissiblecapacitymasses-cb7b97ce"></a>
### `PParabolic.Coefficient.admissibleCapacityMasses`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/Coefficient/Definitions.lean`](../../PParabolic/Capacity/Coefficient/Definitions.lean#L241)

**Docstring**

The compact masses of admissible sources in `def:parabolic-capacity` (in the forthcoming revision of arXiv:2610.26466).

The set of masses $`\mu(K)`$, for measures on the reference continuation supported in $`K`$ that are Riesz measures of functions with values in $`[0,a]`$ and zero reference data.

```lean
def admissibleCapacityMasses (p : Exponent) (A : StructureOperator n) (d : CapacityDatum n) :
    Set ℝ≥0∞
```

<a id="theorem-pparabolic-coefficient-continuation-d2e0eb5e"></a>
### `PParabolic.Coefficient.continuation`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/Coefficient/Reference.lean`](../../PParabolic/Capacity/Coefficient/Reference.lean#L95)

**Docstring**

The continuation is the spatial base times the open ray from the bottom time in `def:reduction` (in the forthcoming revision of arXiv:2610.26466).

For a reference base $`D`$ and bottom time $`b`$, the continuation is $`D\times(b,\infty)`$.

```lean
def continuation (D : ReferenceDomain n) (b : ℝ) : Set (Space n × ℝ)
```

<a id="theorem-pparabolic-capacitarymeasure-b247c5ac"></a>
### `PParabolic.capacitaryMeasure`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/API/IntrinsicWienerMeasure.lean`](../../PParabolic/Capacity/API/IntrinsicWienerMeasure.lean#L27)

**Docstring**

The finite-cylinder Riesz measure of the compact capacitary potential.

For $`n\ge2`$, $`p`$ in the Wiener range, and finite-cylinder capacity datum $`d`$, `capacitaryMeasure` is the canonical finite-cylinder Riesz measure of the capacitary potential, defined on the reference cylinder of $`d`$.

```lean
def capacitaryMeasure :
    {n : ℕ} → 2 ≤ n → (p : Exponent) → IsWienerExponent n p →
      (d : CapacityDatum n) → MeasureTheory.Measure ↑(Capacity.cylinder d)
```

<a id="theorem-pparabolic-capacitarypotential-75191e1b"></a>
### `PParabolic.capacitaryPotential`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/CompactReduction.lean`](../../PParabolic/Capacity/CompactReduction.lean#L59)

**Docstring**

The source regularizes on the continuation cylinder first and then
restricts to Q. In particular the upper time endpoint is not a boundary
of the regularization domain.

Let $`p\gt1`$, $`R\gt0`$, $`b\lt c`$, $`a\gt0`$, and let $`K`$ be a compact subset of $`Q=B_R(0)\times(b,c)`$, where the spatial ball is Euclidean. Form the balayage of the obstacle $`a\,\mathbf 1_K`$ on $`B_R(0)\times(b,\infty)`$ by taking the lower semicontinuous regularization of the pointwise infimum over nonnegative $`p`$-superparabolic majorants of the obstacle there. The capacitary potential is this extended-real balayage restricted to $`Q`$.

```lean
@[expose] def _root_.PParabolic.capacitaryPotential {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.CapacityDatum n) :
    PParabolic.Capacity.cylinder d → EReal
```

<a id="theorem-pparabolic-intrinsicwienerterm-f949470c"></a>
### `PParabolic.intrinsicWienerTerm`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/API/IntrinsicWienerMeasure.lean`](../../PParabolic/Capacity/API/IntrinsicWienerMeasure.lean#L33)

**Docstring**

The intrinsic Wiener term at a given height and dyadic index.

For $`n\ge2`$, $`p`$ in the Wiener range, intrinsic data $`T`$, height $`a\gt0`$, and index $`j`$, let $`\mathcal A_j(a)`$ be the set of admissible increments `intrinsicAdmissibleSet` at index $`j`$. Then `intrinsicWienerTerm` is $`\omega_j(a)=\sup\bigl(\mathcal A_j(a)\cup\left\{0\right\}\bigr)`$, the least upper bound of the admissible increments together with zero.

```lean
def intrinsicWienerTerm :
    {n : ℕ} → 2 ≤ n → (p : Exponent) → IsWienerExponent n p →
      IntrinsicData n p → (a : ℝ) → 0 < a → ℕ → ℝ
```

<a id="theorem-pparabolic-paraboliccapacity-ad8242dd"></a>
### `PParabolic.parabolicCapacity`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/API/ParabolicCapacity.lean`](../../PParabolic/Capacity/API/ParabolicCapacity.lean#L23)

**Docstring**

The finite-cylinder parabolic capacity of a compact capacity datum.

For $`n\ge2`$, $`p`$ in the Wiener range, and a finite-cylinder capacity datum $`d`$, `parabolicCapacity` is the mass assigned to the compact set in $`d`$ by its finite-cylinder capacitary Riesz measure. It is an extended nonnegative real number.

```lean
def parabolicCapacity :
    {n : ℕ} → 2 ≤ n → (p : Exponent) → IsWienerExponent n p → CapacityDatum n → ℝ≥0∞
```

<a id="theorem-pparabolic-wholespacecapacity-ab111265"></a>
### `PParabolic.wholeSpaceCapacity`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Capacity/WholeSpace/WholeSpaceCapacity.lean`](../../PParabolic/Capacity/WholeSpace/WholeSpaceCapacity.lean#L30)

**Docstring**

The whole-space compact capacity is the Riesz mass of the uniquely defined
stabilized compact potential.

Let $`n\ge2`$, $`p\gt2`$, $`K\subseteq\mathbb R^n\times\mathbb R`$ be compact, and $`a\gt0`$. The whole-space capacity of $`K`$ at height $`a`$ is the unique number in $`[0,\infty]`$ equal to $`\mu(K)`$ for every stabilized whole-space potential family with Riesz measure $`\mu`$ for the obstacle $`a\,\mathbf 1_K`$. Such a family has a starting time $`b`$ strictly before all times of $`K`$ and a function $`u_T`$ on space–time for every real horizon $`T`$, with $`0\le u_T\le a`$, $`u_T=0`$ at times $`t\le b`$, and $`u_{T_1}=u_{T_2}`$ at times $`t\le T_1`$ whenever $`T_1\le T_2`$. Each $`u_T`$ has a single almost-everywhere measurable spatial weak gradient on all compactly contained cylinders, with both $`u_T`$ and that gradient in $`L^p`$ on each such cylinder, and its integrable weak-form pairings with smooth compactly supported tests at times $`t\lt T`$ represent the same locally finite regular measure $`\mu`$, supported on $`K`$ and finite there. For every $`T`$ strictly after all times of $`K`$, there is a radius threshold $`R_0`$ such that whenever $`R\ge R_0`$, $`R\gt0`$, $`c\gt T`$, $`b\lt c`$, and $`K\subseteq B_R(0)\times(b,c)`$, the capacitary potential in that cylinder agrees with $`u_T`$ through time $`T`$ when extended by zero at $`t\le b`$ and outside $`B_R(0)`$, and its Riesz measure pushed forward from the cylinder to space–time is $`\mu`$.

```lean
@[expose] noncomputable def _root_.PParabolic.wholeSpaceCapacity {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (K : Set (PParabolic.Space n × ℝ)) (a : ℝ)
    (hK : IsCompact K) (ha : 0 < a) : ℝ≥0∞
```
