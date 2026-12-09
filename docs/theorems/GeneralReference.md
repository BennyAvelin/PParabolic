# GeneralReference

[Main results](../THEOREMS.md) · [Catalogue by area](README.md) · [Package overview](../OVERVIEW.md)

## Theorems

<a id="theorem-pparabolic-generalreference-balayage-continuouson-da4ec69e"></a>
### `PParabolic.GeneralReference.balayage_continuousOn`

**Audit status:** Comparator group: `ReferenceExistence`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Obstacle/Balayage/BalayageContinuousOn.lean`](../../PParabolic/GeneralReference/Obstacle/Balayage/BalayageContinuousOn.lean#L32)

**Reference:** Continuity of the potential of a continuous obstacle, as used in the proof of [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 3.6, where the paper cites the argument of [\[LP, Theorem 3.2\]](../REFERENCES.md#ref-lp) in both ranges.

For $`n\ge2`$, let $`p`$ satisfy $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$. Let $`D\subset\mathbb R^n`$ be a bounded connected Lipschitz domain, $`b\in\mathbb R`$, and let $`\psi`$ be a nonnegative bounded compactly supported obstacle whose support lies in $`D\times(b,\infty)`$. If $`\psi`$ is continuous, there is a real-valued function $`u`$ on space-time whose extended-real value agrees with the balayage of $`\psi`$ at every point of $`D\times(b,\infty)`$, and $`u`$ is continuous on $`D\times(b,\infty)`$. Here the balayage is the lower regularization of the pointwise reduction of the obstacle.

```lean
theorem balayage_continuousOn {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) (hψ : Continuous ψ.function) :
    ∃ u : Space n × ℝ → ℝ,
      (∀ z : continuation D b, (u z.val : EReal) = balayage p D b ψ z) ∧
      ContinuousOn u (continuation D b)
```

<a id="theorem-pparabolic-generalreference-balayage-lateral-limit-bd46b39f"></a>
### `PParabolic.GeneralReference.balayage_lateral_limit`

**Audit status:** Comparator group: `ReferenceExistence`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Obstacle/Balayage/BalayageLateralLimit.lean`](../../PParabolic/GeneralReference/Obstacle/Balayage/BalayageLateralLimit.lean#L32)

**Reference:** Continuous zero lateral limits of compact-set potentials, as used in the proof of [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 4.3, where the paper cites [\[KKKP, Section 4, before Lemma 4.2\]](../REFERENCES.md#ref-kkkp). For 1 < p < 2 see [\[MS, Lemma 2.17\]](../REFERENCES.md#ref-ms).

For $`n\ge2`$, let $`p`$ satisfy $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$. For every bounded, connected, open set $`D\subset\mathbb R^n`$ with Lipschitz boundary, every $`b\in\mathbb R`$, and every nonnegative bounded compactly supported obstacle $`\psi`$ with support in $`D\times(b,\infty)`$, there is a real-valued function $`u`$ on space-time whose extended-real value agrees with the balayage of $`\psi`$ throughout $`D\times(b,\infty)`$. At every lateral boundary point $`x\in\partial D`$ and every $`t \gt b`$, $`u`$ tends to $`0`$ as points of $`D\times(b,\infty)`$ approach $`(x,t)`$.

```lean
theorem balayage_lateral_limit {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) :
    ∃ u : Space n × ℝ → ℝ,
      (∀ z : continuation D b, (u z.val : EReal) = balayage p D b ψ z) ∧
      (∀ x ∈ frontier D.carrier, ∀ t : ℝ, b < t →
        Tendsto u (𝓝[continuation D b] (x,t)) (𝓝 0))
```

<a id="theorem-pparabolic-generalreference-balayage-ofball-16e51608"></a>
### `PParabolic.GeneralReference.balayage_ofBall`

**Audit status:** Comparator group: `ReferenceIdentification`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Obstacle/Balayage/BalayageOfBall.lean`](../../PParabolic/GeneralReference/Obstacle/Balayage/BalayageOfBall.lean#L32)

For every dimension $`n`$, exponent $`p\gt1`$, and intrinsic ball capacity datum $`d`$ with radius $`R\gt0`$, bottom time $`b`$, top time $`T`$ with $`b\lt T`$, height $`h\gt0`$, and compact $`K\subset B_R(0)\times(b,T)`$, the general-reference balayage for `ofBall d` of the indicator obstacle $`h\mathbf 1_K`$ agrees at every point of its continuation $`B_R(0)\times(b,\infty)`$ with the intrinsic ball balayage of the same obstacle.

```lean
theorem balayage_ofBall {n : ℕ} (p : Exponent) (d : PParabolic.CapacityDatum n)
    (z : continuation (ofBall d).domain d.bottom) :
    balayage p (ofBall d).domain d.bottom (compactObstacle (ofBall d)) z =
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val
```

<a id="theorem-pparabolic-generalreference-balayage-properties-71f05617"></a>
### `PParabolic.GeneralReference.balayage_properties`

**Audit status:** Comparator group: `ReferenceExistence`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Obstacle/Balayage/BalayageProperties.lean`](../../PParabolic/GeneralReference/Obstacle/Balayage/BalayageProperties.lean#L34)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Definition 3.1 (balayage). The listed properties are stated in [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Subsection 3.1. For compact potentials with p > 2, see [\[KKKP, Section 4 and Theorem 5.7\]](../REFERENCES.md#ref-kkkp), with zero energy data as in [\[KKKP, Section 3.1\]](../REFERENCES.md#ref-kkkp). In the singular range, zero initial and lateral values use [\[MS, Definition 3.1 and Lemma 3.2\]](../REFERENCES.md#ref-ms) and the equation off the obstacle uses [\[MS, Lemma 2.17\]](../REFERENCES.md#ref-ms). The weak-supersolution property uses [\[KLPSh, Theorem 8\]](../REFERENCES.md#ref-klpsh) (p > 2) and [\[GKM, Theorem 2.12\]](../REFERENCES.md#ref-gkm) (1 < p < 2).

**Docstring**

Source properties are conclusions, never fields of a reference datum.

For $`n\ge2`$, let $`p`$ satisfy $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$. Let $`D\subset\mathbb R^n`$ be bounded, connected, open, and have Lipschitz boundary; let $`b\in\mathbb R`$; and let $`\psi`$ be a nonnegative bounded compactly supported obstacle whose support lies in $`D\times(b,\infty)`$. There is a real-valued representative $`u`$ of its balayage on $`\Omega=D\times(b,\infty)`$. The function is superparabolic and a weak supersolution there, satisfies $`0\le u`$, and inherits every global upper bound of the obstacle: if $`\psi\le A`$ on space-time, then $`u\le A`$ on $`\Omega`$. It has zero reference values (zero lateral Sobolev trace and vanishing averaged initial energy at $`b`$), and it vanishes on $`D\times(b,b+\varepsilon)`$ for some $`\varepsilon\gt0`$. It is a continuous weak solution on $`\Omega\setminus \mathrm{supp}\,\psi`$, where $`\mathrm{supp}\,\psi`$ denotes the topological support (the closure of the nonzero set) of $`\psi`$.

```lean
theorem balayage_properties {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) :
    ∃ u : Space n × ℝ → ℝ,
      (∀ z : continuation D b, (u z.val : EReal) = balayage p D b ψ z) ∧
      IsSuperparabolic p (continuation D b) (fun z => (u z : EReal)) ∧
      IsWeakSupersolution p (continuation D b) u ∧
      (∀ z ∈ continuation D b, 0 ≤ u z) ∧
      (∀ a : ℝ, (∀ z, ψ.function z ≤ a) → ∀ z ∈ continuation D b, u z ≤ a) ∧
      HasZeroReferenceValues p D b u ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ spaceTimeCylinder D.carrier b (b+ε), u z = 0) ∧
      IsPParabolic p (continuation D b \ tsupport ψ.function) u
```

<a id="theorem-pparabolic-generalreference-capacitarymeasure-characterization-8471102a"></a>
### `PParabolic.GeneralReference.capacitaryMeasure_characterization`

**Audit status:** Comparator group: `ReferenceIdentification`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Capacity/CapacitaryMeasureCharacterization.lean`](../../PParabolic/GeneralReference/Capacity/CapacitaryMeasureCharacterization.lean#L32)

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, and capacity data $`d=(D,b,T,h,K)`$, where $`D\subset\mathbb R^n`$ is bounded, connected, open, and has Lipschitz boundary, $`b\lt T`$, $`h\gt0`$, and $`K`$ is compact with $`K\subset D\times(b,T)`$, let $`\nu`$ be a measure on the open cylinder $`D\times(b,T)`$. Then $`\nu`$ is the distributional Riesz measure of the restriction of the balayage of the indicator obstacle $`h\mathbf 1_K`$ to this cylinder, with a real-valued representative, if and only if $`\nu`$ is the capacitary measure `capacitaryMeasure` associated with $`d`$.

```lean
theorem capacitaryMeasure_characterization {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n)
    (ν : Measure (cylinder d.toReferenceCylinder)) :
    IsPotentialRieszMeasure p (cylinder d.toReferenceCylinder)
      (fun z => balayage p d.domain d.bottom (compactObstacle d)
        ⟨z.val, z.property.1, z.property.2.1⟩) ν ↔ ν = capacitaryMeasure hn p hp d
```

<a id="theorem-pparabolic-generalreference-capacitarymeasure-continuation-a98b6f51"></a>
### `PParabolic.GeneralReference.capacitaryMeasure_continuation`

**Audit status:** Comparator group: `ReferenceCapacity`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Continuation/CapacitaryMeasureContinuation.lean`](../../PParabolic/GeneralReference/Continuation/CapacitaryMeasureContinuation.lean#L36)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Definition 3.1 and Subsection 3.1 (restriction and homogeneous continuation). The continuation convention is as in [\[KKKP, Remark 5.2(2)\]](../REFERENCES.md#ref-kkkp). The singular reference conventions and mass representation use [\[MS, Definition 3.1 and Lemma 3.2\]](../REFERENCES.md#ref-ms).

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, and capacity data $`d=(D,b,T,h,K)`$ (where $`D\subset\mathbb R^n`$ is bounded, connected, open, and has Lipschitz boundary, $`b\lt T`$, $`h\gt0`$, and $`K`$ is compact with $`K\subset D\times(b,T)`$), the capacitary measure on $`D\times(b,T)`$ is the restriction there of the continuation measure on $`\Omega=D\times(b,\infty)`$, after both are viewed as measures in ambient space-time. The support of the continuation measure lies in $`K`$, and its total mass equals both the capacitary measure of $`K`$ and the parabolic capacity of $`d`$. In particular, this parabolic capacity is finite.

```lean
theorem capacitaryMeasure_continuation {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) :
    Measure.map (Subtype.val : cylinder d.toReferenceCylinder → Space n × ℝ)
      (capacitaryMeasure hn p hp d) =
      (Measure.map (Subtype.val : continuation d.domain d.bottom → Space n × ℝ)
        (continuationMeasure hn p hp d)).restrict (cylinder d.toReferenceCylinder) ∧
    (continuationMeasure hn p hp d).support ⊆ Subtype.val ⁻¹' d.compactSet ∧
    (continuationMeasure hn p hp d) univ =
      (capacitaryMeasure hn p hp d) (Subtype.val ⁻¹' d.compactSet) ∧
    parabolicCapacity hn p hp d =
      (continuationMeasure hn p hp d) (Subtype.val ⁻¹' d.compactSet) ∧
    parabolicCapacity hn p hp d < ⊤
```

<a id="theorem-pparabolic-generalreference-capacitarymeasure-ofball-1a7b50ee"></a>
### `PParabolic.GeneralReference.capacitaryMeasure_ofBall`

**Audit status:** Comparator group: `ReferenceIdentification`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Capacity/CapacitaryMeasureOfBall.lean`](../../PParabolic/GeneralReference/Capacity/CapacitaryMeasureOfBall.lean#L33)

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, and any intrinsic ball capacity datum $`d`$ (with radius $`R\gt0`$, bottom time $`b`$, top time $`T`$ with $`b\lt T`$, height $`h\gt0`$, and compact $`K\subset B_R(0)\times(b,T)`$), the capacitary measure for the general-reference datum `ofBall d` and the intrinsic capacitary measure of $`d`$ become equal when each is pushed forward to ambient space-time by inclusion of its cylinder.

```lean
theorem capacitaryMeasure_ofBall {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : PParabolic.CapacityDatum n) :
    Measure.map (Subtype.val : cylinder (ofBall d).toReferenceCylinder → Space n × ℝ)
      (capacitaryMeasure hn p hp (ofBall d)) =
    Measure.map (Subtype.val : PParabolic.Capacity.cylinder d → Space n × ℝ)
      (PParabolic.capacitaryMeasure hn p hp d)
```

<a id="theorem-pparabolic-generalreference-capacitarypotential-characterization-dc344dd9"></a>
### `PParabolic.GeneralReference.capacitaryPotential_characterization`

**Audit status:** Comparator group: `ReferenceIdentification`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Capacity/CapacitaryPotentialCharacterization.lean`](../../PParabolic/GeneralReference/Capacity/CapacitaryPotentialCharacterization.lean#L31)

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, and capacity data $`d=(D,b,T,h,K)`$ (where $`D\subset\mathbb R^n`$ is bounded, connected, open, and has Lipschitz boundary, $`b\lt T`$, $`h\gt0`$, and $`K`$ is compact with $`K\subset D\times(b,T)`$), a real-valued function $`v`$ on $`D\times(b,T)`$ agrees pointwise, after embedding its values in the extended reals, with the restriction to $`D\times(b,T)`$ of the balayage of $`h\mathbf 1_K`$ on $`D\times(b,\infty)`$ if and only if $`v`$ equals the capacitary potential `capacitaryPotential` of $`d`$.

```lean
theorem capacitaryPotential_characterization {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n)
    (v : cylinder d.toReferenceCylinder → ℝ) :
    (∀ z, (v z : EReal) = balayage p d.domain d.bottom (compactObstacle d)
      ⟨z.val, z.property.1, z.property.2.1⟩) ↔ v = capacitaryPotential hn p hp d
```

<a id="theorem-pparabolic-generalreference-capacitarypotential-le-of-issuperparabolic-582667db"></a>
### `PParabolic.GeneralReference.capacitaryPotential_le_of_isSuperparabolic`

**Audit status:** Comparator group: `ReferenceCapacity`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Capacity/CapacitaryPotentialLeOfIsSuperparabolic.lean`](../../PParabolic/GeneralReference/Capacity/CapacitaryPotentialLeOfIsSuperparabolic.lean#L33)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 4.3. The proof is comparison off the obstacle, using the boundary properties of compact-set potentials from [\[KKKP, Section 4, before Lemma 4.2\]](../REFERENCES.md#ref-kkkp).

**Docstring**

C6: a general finite-reference potential lies below every nonnegative local majorant.

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, and capacity data $`d=(D,b,T,h,K)`$ (where $`D\subset\mathbb R^n`$ is bounded, connected, open, and has Lipschitz boundary, $`b\lt T`$, $`h\gt0`$, and $`K`$ is compact with $`K\subset D\times(b,T)`$), let $`w`$ be an extended-real superparabolic function on $`D\times(b,T)`$. If $`w\ge0`$ throughout this cylinder and $`w\ge h`$ on $`K`$, then the capacitary potential of $`d`$ is at most $`w`$ at every point of the cylinder.

```lean
theorem capacitaryPotential_le_of_isSuperparabolic
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : CapacityDatum n) (w : Space n × ℝ → EReal)
    (hw : IsSuperparabolic p (cylinder d.toReferenceCylinder) w)
    (hw0 : ∀ z ∈ cylinder d.toReferenceCylinder, (0 : EReal) ≤ w z)
    (hwa : ∀ z ∈ d.compactSet, (d.height : EReal) ≤ w z) :
    ∀ z : cylinder d.toReferenceCylinder,
      (capacitaryPotential hn p hp d z : EReal) ≤ w z.val
```

<a id="theorem-pparabolic-generalreference-capacitarypotential-ofball-c003a8b6"></a>
### `PParabolic.GeneralReference.capacitaryPotential_ofBall`

**Audit status:** Comparator group: `ReferenceIdentification`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Capacity/CapacitaryPotentialOfBall.lean`](../../PParabolic/GeneralReference/Capacity/CapacitaryPotentialOfBall.lean#L33)

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, and an intrinsic ball capacity datum $`d`$ (with radius $`R\gt0`$, bottom time $`b`$, top time $`T`$ with $`b\lt T`$, height $`h\gt0`$, and compact $`K\subset B_R(0)\times(b,T)`$), the general-reference capacitary potential for `ofBall d` agrees pointwise on its cylinder with the intrinsic capacitary potential of $`d`$.

```lean
theorem capacitaryPotential_ofBall {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : PParabolic.CapacityDatum n)
    (z : cylinder (ofBall d).toReferenceCylinder) :
    (capacitaryPotential hn p hp (ofBall d) z : EReal) =
      PParabolic.capacitaryPotential p d ⟨z.val, z.property⟩
```

<a id="theorem-pparabolic-generalreference-capacitarypotential-restriction-and-continuation-b11aee4c"></a>
### `PParabolic.GeneralReference.capacitaryPotential_restriction_and_continuation`

**Audit status:** Comparator group: `ReferenceCapacity`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Continuation/CapacitaryPotentialRestrictionAndContinuation.lean`](../../PParabolic/GeneralReference/Continuation/CapacitaryPotentialRestrictionAndContinuation.lean#L36)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Definition 3.1 and Subsection 3.1 (restriction and continuation). Zero energy data are as in [\[KKKP, Section 3.1\]](../REFERENCES.md#ref-kkkp) and continuation as in [\[KKKP, Remark 5.2(2)\]](../REFERENCES.md#ref-kkkp). Singular reference values and continuation use [\[MS, Definition 3.1 and Lemma 3.2\]](../REFERENCES.md#ref-ms).

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, and capacity data $`d=(D,b,T,h,K)`$ (where $`D\subset\mathbb R^n`$ is bounded, connected, open, and has Lipschitz boundary, $`b\lt T`$, $`h\gt0`$, and $`K`$ is compact with $`K\subset D\times(b,T)`$), the capacitary potential on $`D\times(b,T)`$ equals the restriction of the continuation potential on $`\Omega=D\times(b,\infty)`$. There is also a real-valued representative $`u`$ of that continuation potential on all of $`\Omega`$ with zero reference values, $`0\le u\le h`$, and which is a continuous weak solution on both $`\Omega\setminus K`$ and $`D\times(T,\infty)`$.

```lean
theorem capacitaryPotential_restriction_and_continuation {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (d : CapacityDatum n) :
    (∀ z : cylinder d.toReferenceCylinder,
      capacitaryPotential hn p hp d z = continuationPotential hn p hp d
        ⟨z.val, z.property.1, z.property.2.1⟩) ∧
    ∃ u : Space n × ℝ → ℝ,
      (∀ z : continuation d.domain d.bottom, u z.val = continuationPotential hn p hp d z) ∧
      HasZeroReferenceValues p d.domain d.bottom u ∧
      (∀ z ∈ continuation d.domain d.bottom, 0 ≤ u z ∧ u z ≤ d.height) ∧
      IsPParabolic p (continuation d.domain d.bottom \ d.compactSet) u ∧
      IsPParabolic p (d.domain.carrier ×ˢ Ioi d.top) u
```

<a id="theorem-pparabolic-generalreference-capacity-added-time-slice-3a016557"></a>
### `PParabolic.GeneralReference.capacity_added_time_slice`

**Audit status:** Comparator group: `ReferenceCapacity`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Capacity/TimeSlice/CapacityAddedTimeSlice.lean`](../../PParabolic/GeneralReference/Capacity/TimeSlice/CapacityAddedTimeSlice.lean#L36)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Proposition 6.6, added-slice identity; [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2) keeps only the special case for K_j and S_j = B̄_{ρ_j}×{0} in Remark 6.2, (6.1), without proof. The v1 proof uses [\[Liu, Theorem 1.1 and Remark 1.2(2)\]](../REFERENCES.md#ref-liu) for homogeneous evolution, [\[GKM, Theorems 2.2–2.3\]](../REFERENCES.md#ref-gkm) for continuous initial-value solvability and, for 2n/(n+1) < p < 2, [\[GKM, Lemma 2.7\]](../REFERENCES.md#ref-gkm) for the truncated majorants. The compact-obstacle limit uses [\[KKKP, Theorem 3.2, Lemma 4.2 and Theorem 5.7\]](../REFERENCES.md#ref-kkkp) and [\[MS, Lemmas 2.2, 2.16–2.17 and 3.2–3.3\]](../REFERENCES.md#ref-ms).

**Docstring**

For the capacity of an added time slice (arXiv:2610.26466v1, `lem:capacity-time-slice`),
the value at `T` is the canonical past value.

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, let $`d=(D,b,T_0,h,K)`$ be capacity data, where $`D`$ is bounded, connected, open, and has Lipschitz boundary, $`b\lt T_0`$, $`h\gt0`$, and $`K`$ is compact in $`D\times(b,T_0)`$, and choose $`T\in(b,T_0)`$ such that $`K\subset D\times(b,T)`$. Let $`F`$ be the closed Euclidean ball in $`\mathbb R^n`$ with center $`x_0`$ and radius $`\rho`$, assumed to lie in $`D`$. Form new capacity data $`e`$ by adding the time slice $`F\times\{T\}`$ to $`K`$, keeping the same domain, time endpoints, and height. Then $`\mathrm{Cap}(e)-\mathrm{Cap}(d)=\int_F\bigl(h-u_d(x,T)\bigr)\,dx`$, where $`u_d`$ is the real-valued capacitary potential, `parabolicCapacity` supplies $`\mathrm{Cap}`$, and the integral is with respect to spatial Lebesgue measure.

```lean
theorem capacity_added_time_slice {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n)
    (T : ℝ) (hT : T ∈ Ioo d.bottom d.top)
    (hbefore : d.compactSet ⊆ spaceTimeCylinder d.domain.carrier d.bottom T)
    (x0 : Space n) (ρ : ℝ) (hF : (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ) ⊆ d.domain.carrier) :
    let F := (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ)
    let S := F ×ˢ ({T} : Set ℝ)
    let e : CapacityDatum n :=
      { d with
        compactSet := d.compactSet ∪ S
        isCompact := d.isCompact.union (((isCompact_closedBall (HilbertVec.ofVec x0) ρ).image
            (HilbertVec.continuousLinearEquivVec n).continuous).prod isCompact_singleton)
        subset := union_subset d.subset (by
          rintro ⟨x,t⟩ ⟨hx,ht⟩
          have ht' : t = T := ht
          subst t
          exact ⟨hF hx, hT⟩) }
    (parabolicCapacity hn p hp e).toReal - (parabolicCapacity hn p hp d).toReal =
      ∫ x : F, (d.height - capacitaryPotential hn p hp d
        ⟨(x.val,T), hF x.property, hT⟩)
        ∂Measure.comap (Subtype.val : F → Space n) (volume.restrict F)
```

<a id="theorem-pparabolic-generalreference-capacity-time-slice-4f3afcd7"></a>
### `PParabolic.GeneralReference.capacity_time_slice`

**Audit status:** Comparator group: `ReferenceCapacity`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Capacity/TimeSlice/CapacityTimeSlice.lean`](../../PParabolic/GeneralReference/Capacity/TimeSlice/CapacityTimeSlice.lean#L34)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Proposition 6.6, pure-slice clause; [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2) states only the special case capc_a(S_j,Q_j) = a|B_{ρ_j}| in Remark 6.2, (6.1). The v1 proof uses [\[Liu, Theorem 1.1 and Remark 1.2(2)\]](../REFERENCES.md#ref-liu) for homogeneous evolution, [\[GKM, Theorems 2.2–2.3\]](../REFERENCES.md#ref-gkm) for continuous initial-value solvability and, for 2n/(n+1) < p < 2, [\[GKM, Lemma 2.7\]](../REFERENCES.md#ref-gkm) for the truncated majorants.

**Docstring**

M:2413. The pure-slice case is split out for direct consumption.

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, let $`Q=D\times(b,T_0)`$ be a reference cylinder, where $`D`$ is bounded, connected, open, and has Lipschitz boundary and $`b\lt T_0`$; choose a height $`a\gt0`$ and a time $`T\in(b,T_0)`$, and let $`F`$ be a closed Euclidean ball contained in $`D`$. For the capacity datum with compact set $`F\times\{T\}`$ and height $`a`$, the parabolic capacity is $`a\,|F|`$, where $`|F|`$ is spatial Lebesgue measure.

```lean
theorem capacity_time_slice {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (Q : ReferenceCylinder n)
    (a : ℝ) (ha : 0 < a) (T : ℝ) (hT : T ∈ Ioo Q.bottom Q.top)
    (x0 : Space n) (ρ : ℝ) (hF : (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ) ⊆ Q.domain.carrier) :
    let F := (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ)
    let d : CapacityDatum n :=
      { Q with
        height := a
        height_pos := ha
        compactSet := F ×ˢ ({T} : Set ℝ)
        isCompact := ((isCompact_closedBall (HilbertVec.ofVec x0) ρ).image
            (HilbertVec.continuousLinearEquivVec n).continuous).prod isCompact_singleton
        subset := by
          rintro ⟨x,t⟩ ⟨hx,ht⟩
          have ht' : t = T := ht
          subst t
          exact ⟨hF hx, hT⟩ }
    (parabolicCapacity hn p hp d).toReal = a * (volume F).toReal
```

<a id="theorem-pparabolic-generalreference-continuationmeasure-characterization-0b8f0bb8"></a>
### `PParabolic.GeneralReference.continuationMeasure_characterization`

**Audit status:** Comparator group: `ReferenceIdentification`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Continuation/ContinuationMeasureCharacterization.lean`](../../PParabolic/GeneralReference/Continuation/ContinuationMeasureCharacterization.lean#L32)

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, and capacity data $`d=(D,b,T,h,K)`$ (where $`D\subset\mathbb R^n`$ is bounded, connected, open, and has Lipschitz boundary, $`b\lt T`$, $`h\gt0`$, and $`K`$ is compact with $`K\subset D\times(b,T)`$), a measure $`\nu`$ on $`\Omega=D\times(b,\infty)`$ is the distributional Riesz measure of the balayage of $`h\mathbf 1_K`$ there, with a real-valued representative, if and only if $`\nu`$ equals the continuation measure `continuationMeasure` of $`d`$.

```lean
theorem continuationMeasure_characterization {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n)
    (ν : Measure (continuation d.domain d.bottom)) :
    IsPotentialRieszMeasure p (continuation d.domain d.bottom)
      (balayage p d.domain d.bottom (compactObstacle d)) ν ↔
      ν = continuationMeasure hn p hp d
```

<a id="theorem-pparabolic-generalreference-continuationpotential-characterization-9076bd43"></a>
### `PParabolic.GeneralReference.continuationPotential_characterization`

**Audit status:** Comparator group: `ReferenceIdentification`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Continuation/ContinuationPotentialCharacterization.lean`](../../PParabolic/GeneralReference/Continuation/ContinuationPotentialCharacterization.lean#L31)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Definition 3.1 and Subsection 3.1 (finite compact potentials). The paper identifies the unit-height capacity with [\[KKKP, Definition 5.1, Remark 5.2 and Theorem 5.7\]](../REFERENCES.md#ref-kkkp) and uses [\[MS, Definition 3.1 and Lemma 3.2\]](../REFERENCES.md#ref-ms) for the singular reference conventions. The continuation convention for p > 2 is as in [\[KKKP, Remark 5.2(2)\]](../REFERENCES.md#ref-kkkp).

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, and capacity data $`d=(D,b,T,h,K)`$ (where $`D\subset\mathbb R^n`$ is bounded, connected, open, and has Lipschitz boundary, $`b\lt T`$, $`h\gt0`$, and $`K`$ is compact with $`K\subset D\times(b,T)`$), a real-valued function $`v`$ on $`\Omega=D\times(b,\infty)`$ agrees pointwise, as an extended-real-valued function, with the balayage of $`h\mathbf 1_K`$ if and only if $`v`$ equals the continuation potential `continuationPotential` of $`d`$.

```lean
theorem continuationPotential_characterization {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n)
    (v : continuation d.domain d.bottom → ℝ) :
    (∀ z, (v z : EReal) = balayage p d.domain d.bottom (compactObstacle d) z) ↔
      v = continuationPotential hn p hp d
```

<a id="theorem-pparabolic-generalreference-continuationpotential-mono-reference-3cdd835d"></a>
### `PParabolic.GeneralReference.continuationPotential_mono_reference`

**Audit status:** Comparator group: `ReferenceCapacity`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Continuation/ContinuationPotentialMonoReference.lean`](../../PParabolic/GeneralReference/Continuation/ContinuationPotentialMonoReference.lean#L32)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Subsection 3.1 (monotonicity in the reference domain).

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, let $`d`$ and $`e`$ be capacity data, each with a bounded, connected, open spatial domain with Lipschitz boundary, bottom time less than top time, positive height, and a compact set contained in its cylinder, and suppose they have the same compact set and the same height. If the continuation for $`d`$ is contained in the continuation for $`e`$, then the continuation potential of $`d`$ is at most the continuation potential of $`e`$ at every point of the former continuation.

```lean
theorem continuationPotential_mono_reference {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d e : CapacityDatum n)
    (hK : d.compactSet = e.compactSet) (ha : d.height = e.height)
    (hU : continuation d.domain d.bottom ⊆ continuation e.domain e.bottom) :
    ∀ z : continuation d.domain d.bottom,
      continuationPotential hn p hp d z ≤
        continuationPotential hn p hp e ⟨z.val, hU z.property⟩
```

<a id="theorem-pparabolic-generalreference-continuationpotential-ofball-6787032d"></a>
### `PParabolic.GeneralReference.continuationPotential_ofBall`

**Audit status:** Comparator group: `ReferenceIdentification`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Continuation/ContinuationPotentialOfBall.lean`](../../PParabolic/GeneralReference/Continuation/ContinuationPotentialOfBall.lean#L31)

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, and an intrinsic ball capacity datum $`d`$ (with radius $`R\gt0`$, bottom time $`b`$, top time $`T`$ with $`b\lt T`$, height $`h\gt0`$, and compact $`K\subset B_R(0)\times(b,T)`$), the general-reference continuation potential for `ofBall d` agrees on its continuation with the intrinsic reduced continuation potential of $`d`$.

```lean
theorem continuationPotential_ofBall {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : PParabolic.CapacityDatum n)
    (z : continuation (ofBall d).domain d.bottom) :
    (continuationPotential hn p hp (ofBall d) z : EReal) =
      PParabolic.Capacity.reducedContinuation p d ⟨z.val, z.property⟩
```

<a id="theorem-pparabolic-generalreference-ellipticcapacity-lt-top-c317087c"></a>
### `PParabolic.GeneralReference.ellipticCapacity_lt_top`

**Audit status:** Comparator group: `ReferenceIdentification`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Capacity/EllipticCapacityLtTop.lean`](../../PParabolic/GeneralReference/Capacity/EllipticCapacityLtTop.lean#L29)

For any dimension $`n`$, exponent $`p\gt2`$, open set $`G\subset\mathbb R^n`$, and compact set $`H\subset G`$, the elliptic $`p`$-capacity of $`H`$ relative to $`G`$ is finite. Here this capacity is the infimum of $`\int_G|\nabla\varphi|^p`$ over smooth compactly supported functions in $`G`$ that are at least $`1`$ on $`H`$.

```lean
theorem ellipticCapacity_lt_top {n : ℕ} (p : Exponent) (hp : 2 < p.val)
    (G : Set (Space n)) (hG : IsOpen G)
    (H : Set (Space n)) (hH : IsCompact H) (hHG : H ⊆ G) :
    ellipticCapacity p hp G hG H hH hHG < ⊤
```

<a id="theorem-pparabolic-generalreference-existsunique-capacitarymeasure-1fc820fd"></a>
### `PParabolic.GeneralReference.existsUnique_capacitaryMeasure`

**Audit status:** Comparator group: `ReferenceExistence`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Capacity/ExistsUniqueCapacitaryMeasure.lean`](../../PParabolic/GeneralReference/Capacity/ExistsUniqueCapacitaryMeasure.lean#L33)

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, and capacity data $`d=(D,b,T,h,K)`$ (where $`D\subset\mathbb R^n`$ is bounded, connected, open, and has Lipschitz boundary, $`b\lt T`$, $`h\gt0`$, and $`K`$ is compact with $`K\subset D\times(b,T)`$), there is exactly one measure on $`D\times(b,T)`$ that is the distributional Riesz measure, with a real-valued representative, of the balayage of $`h\mathbf 1_K`$ restricted to that cylinder.

```lean
theorem existsUnique_capacitaryMeasure {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) :
    ∃! μ : Measure (cylinder d.toReferenceCylinder),
      IsPotentialRieszMeasure p (cylinder d.toReferenceCylinder)
        (fun z => balayage p d.domain d.bottom (compactObstacle d)
          ⟨z.val, z.property.1, z.property.2.1⟩) μ
```

<a id="theorem-pparabolic-generalreference-existsunique-capacitarypotential-539473ab"></a>
### `PParabolic.GeneralReference.existsUnique_capacitaryPotential`

**Audit status:** Comparator group: `ReferenceExistence`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Capacity/ExistsUniqueCapacitaryPotential.lean`](../../PParabolic/GeneralReference/Capacity/ExistsUniqueCapacitaryPotential.lean#L32)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Definition 3.1 and Subsection 3.1 (finite compact potentials). The paper identifies the unit-height capacity with [\[KKKP, Definition 5.1, Remark 5.2 and Theorem 5.7\]](../REFERENCES.md#ref-kkkp) and uses [\[MS, Definition 3.1 and Lemma 3.2\]](../REFERENCES.md#ref-ms) for the singular reference conventions.

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, and capacity data $`d=(D,b,T,h,K)`$ (where $`D\subset\mathbb R^n`$ is bounded, connected, open, and has Lipschitz boundary, $`b\lt T`$, $`h\gt0`$, and $`K`$ is compact with $`K\subset D\times(b,T)`$), there is exactly one real-valued function on $`D\times(b,T)`$ whose extended-real values agree pointwise with the balayage of $`h\mathbf 1_K`$ restricted to that cylinder.

```lean
theorem existsUnique_capacitaryPotential {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) :
    ∃! v : cylinder d.toReferenceCylinder → ℝ,
      ∀ z, (v z : EReal) = balayage p d.domain d.bottom (compactObstacle d)
        ⟨z.val, z.property.1, z.property.2.1⟩
```

<a id="theorem-pparabolic-generalreference-existsunique-continuationmeasure-38dfcb3f"></a>
### `PParabolic.GeneralReference.existsUnique_continuationMeasure`

**Audit status:** Comparator group: `ReferenceExistence`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Continuation/ExistsUniqueContinuationMeasure.lean`](../../PParabolic/GeneralReference/Continuation/ExistsUniqueContinuationMeasure.lean#L33)

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, and capacity data $`d=(D,b,T,h,K)`$ (where $`D\subset\mathbb R^n`$ is bounded, connected, open, and has Lipschitz boundary, $`b\lt T`$, $`h\gt0`$, and $`K`$ is compact with $`K\subset D\times(b,T)`$), there is exactly one measure on $`\Omega=D\times(b,\infty)`$ that is the distributional Riesz measure of the balayage of $`h\mathbf 1_K`$ on $`\Omega`$, with a real-valued representative.

```lean
theorem existsUnique_continuationMeasure {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) :
    ∃! μ : Measure (continuation d.domain d.bottom),
      IsPotentialRieszMeasure p (continuation d.domain d.bottom)
        (balayage p d.domain d.bottom (compactObstacle d)) μ
```

<a id="theorem-pparabolic-generalreference-existsunique-continuationpotential-3769e4bb"></a>
### `PParabolic.GeneralReference.existsUnique_continuationPotential`

**Audit status:** Comparator group: `ReferenceExistence`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Continuation/ExistsUniqueContinuationPotential.lean`](../../PParabolic/GeneralReference/Continuation/ExistsUniqueContinuationPotential.lean#L32)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Definition 3.1 and Subsection 3.1 (finite compact potentials). The paper identifies the unit-height capacity with [\[KKKP, Definition 5.1, Remark 5.2 and Theorem 5.7\]](../REFERENCES.md#ref-kkkp) and uses [\[MS, Definition 3.1 and Lemma 3.2\]](../REFERENCES.md#ref-ms) for the singular reference conventions. The continuation convention for p > 2 is as in [\[KKKP, Remark 5.2(2)\]](../REFERENCES.md#ref-kkkp).

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, and capacity data $`d=(D,b,T,h,K)`$ (where $`D\subset\mathbb R^n`$ is bounded, connected, open, and has Lipschitz boundary, $`b\lt T`$, $`h\gt0`$, and $`K`$ is compact with $`K\subset D\times(b,T)`$), there is exactly one real-valued function on $`\Omega=D\times(b,\infty)`$ whose extended-real values agree pointwise with the balayage of $`h\mathbf 1_K`$ there.

```lean
theorem existsUnique_continuationPotential {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) :
    ∃! v : continuation d.domain d.bottom → ℝ,
      ∀ z, (v z : EReal) = balayage p d.domain d.bottom (compactObstacle d) z
```

<a id="theorem-pparabolic-generalreference-existsunique-obstaclemeasure-36fc3871"></a>
### `PParabolic.GeneralReference.existsUnique_obstacleMeasure`

**Audit status:** Comparator group: `ReferenceExistence`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Obstacle/ExistsUniqueObstacleMeasure.lean`](../../PParabolic/GeneralReference/Obstacle/ExistsUniqueObstacleMeasure.lean#L33)

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, any bounded connected Lipschitz domain $`D\subset\mathbb R^n`$, time $`b`$, and nonnegative bounded compactly supported obstacle $`\psi`$ supported in $`D\times(b,\infty)`$, there is exactly one measure on $`D\times(b,\infty)`$ that is the distributional Riesz measure of the balayage of $`\psi`$, with a real-valued representative.

```lean
theorem existsUnique_obstacleMeasure {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) :
    ∃! μ : Measure (continuation D b),
      IsPotentialRieszMeasure p (continuation D b) (balayage p D b ψ) μ
```

<a id="theorem-pparabolic-generalreference-existsunique-obstaclepotential-6823da8f"></a>
### `PParabolic.GeneralReference.existsUnique_obstaclePotential`

**Audit status:** Comparator group: `ReferenceExistence`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Obstacle/ExistsUniqueObstaclePotential.lean`](../../PParabolic/GeneralReference/Obstacle/ExistsUniqueObstaclePotential.lean#L33)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Definition 3.1 (balayage of a bounded obstacle). The bounded-obstacle truncation is stated in [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Subsection 3.1.

**Docstring**

Real-valued well-definedness of the literal general-obstacle balayage.

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, any bounded connected Lipschitz domain $`D\subset\mathbb R^n`$, time $`b`$, and nonnegative bounded compactly supported obstacle $`\psi`$ supported in $`D\times(b,\infty)`$, there is exactly one real-valued function on $`D\times(b,\infty)`$ whose extended-real values agree pointwise with the balayage of $`\psi`$.

```lean
theorem existsUnique_obstaclePotential {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) :
    ∃! v : continuation D b → ℝ,
      ∀ z, (v z : EReal) = balayage p D b ψ z
```

<a id="theorem-pparabolic-generalreference-exists-capacity-rough-product-lower-bound-ea3aeb7e"></a>
### `PParabolic.GeneralReference.exists_capacity_rough_product_lower_bound`

**Audit status:** Comparator group: `ReferenceCapacity`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Capacity/ExistsCapacityRoughProductLowerBound.lean`](../../PParabolic/GeneralReference/Capacity/ExistsCapacityRoughProductLowerBound.lean#L36)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 8.13. The proof follows Lemma 8.1, which uses [\[AKP, Lemma 5.3 and Theorem 4.9\]](../REFERENCES.md#ref-akp) for 2 <= p < n and [\[MS, Lemma 4.5 and Theorem 1.1\]](../REFERENCES.md#ref-ms) for the comparison of variational and measure capacity, together with the height scaling of the capacity.

**Docstring**

The product-capacity lower bound applies to arbitrary compact spatial sets
as in (manuscript, `lem:g-rough-product`).

For $`n\ge2`$ and $`2 \lt p \lt n`$, there is a constant $`c_0=c_0(n,p)\gt0`$ such that the following holds. Let $`Q=D\times(b,T)`$ be a reference cylinder, where $`D\subset\mathbb R^n`$ is bounded, connected, open, and has Lipschitz boundary, and $`b\lt T`$. Let $`H\subset D`$ be compact, let $`a\gt0`$, and let $`[s,t]\subset(b,T)`$. Form capacity data $`d`$ with height $`a`$ and compact set $`H\times[s,t]`$. Then $`c_0a^{p-1}|[s,t]|\,\mathrm{cap}_p(H;D)\le\mathrm{Cap}(d)`$, where $`\mathrm{cap}_p(H;D)`$ is the elliptic $`p`$-capacity of $`H`$ relative to $`D`$.

```lean
theorem exists_capacity_rough_product_lower_bound {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ (Q : ReferenceCylinder n)
      (H : Set (Space n)) (hH : IsCompact H) (hHG : H ⊆ Q.domain.carrier)
      (a : ℝ) (ha : 0 < a) (s t : ℝ) (hJ : Icc s t ⊆ Ioo Q.bottom Q.top),
      let d : CapacityDatum n :=
        { Q with
          height := a
          height_pos := ha
          compactSet := H ×ˢ Icc s t
          isCompact := hH.prod isCompact_Icc
          subset := by
            rintro ⟨x,τ⟩ ⟨hx,hτ⟩
            exact ⟨hHG hx, hJ hτ⟩ }
      ENNReal.ofReal c0 * ENNReal.ofReal a ^ (p.val-1) * volume (Icc s t) *
        ellipticCapacity p hp Q.domain.carrier Q.domain.geometry.1 H hH hHG ≤
          parabolicCapacity hn p (Or.inr hp) d
```

<a id="theorem-pparabolic-generalreference-exists-eq-ofball-e81507c8"></a>
### `PParabolic.GeneralReference.exists_eq_ofBall`

**Audit status:** Comparator group: `ReferenceIdentification`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Reference/ExistsEqOfBall.lean`](../../PParabolic/GeneralReference/Reference/ExistsEqOfBall.lean#L29)

If capacity data $`d=(D,b,T,h,K)`$ are given with $`D\subset\mathbb R^n`$ bounded, connected, open, and with Lipschitz boundary, $`b\lt T`$, $`h\gt0`$, and compact $`K\subset D\times(b,T)`$, and $`D=B_R(0)`$ for some $`R\gt0`$, then there is an intrinsic ball capacity datum $`d'`$ with radius $`R`$, bottom time $`b`$, top time $`T`$, height $`h`$, and compact set $`K`$, such that $`d`$ is exactly `ofBall d'`.

```lean
theorem exists_eq_ofBall {n : ℕ} (d : CapacityDatum n) (R : ℝ) (hR : 0 < R)
    (hD : d.domain.carrier = euclideanBall R) :
    ∃ d' : PParabolic.CapacityDatum n, d = ofBall d' ∧ d'.radius = R
```

<a id="theorem-pparabolic-generalreference-exists-paraboliccapacity-height-comparison-cb94a140"></a>
### `PParabolic.GeneralReference.exists_parabolicCapacity_height_comparison`

**Audit status:** Comparator group: `ReferenceCapacity`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Capacity/HeightComparison/ExistsParabolicCapacityHeightComparison.lean`](../../PParabolic/GeneralReference/Capacity/HeightComparison/ExistsParabolicCapacityHeightComparison.lean#L33)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 3.4, finite-reference case; by time scaling from [\[KKKP, Lemma 6.4\]](../REFERENCES.md#ref-kkkp).

**Docstring**

Same-set height comparison on every finite reference, for p > 2 (manuscript, `lem:height-capacity`).

For $`n\ge2`$ and $`p\gt2`$, there is a constant $`C=C(n,p)\gt0`$ such that, for every capacity datum $`d`$ of height $`H`$ (with bounded, connected, open spatial domain with Lipschitz boundary, bottom time $`b`$, top time $`T`$ with $`b\lt T`$, and compact set $`K\subset D\times(b,T)`$) and every $`h`$ with $`0\lt h\le H`$, the datum $`d_h`$ obtained by changing the height to $`h`$ satisfies both inequalities: $`\mathrm{Cap}(d_h)\le C\bigl((h/H)^{p-1}+(h/H)^{1/(p-1)}\bigr)\mathrm{Cap}(d)`$ and $`\mathrm{Cap}(d_h)\le C(h/H)^{1/(p-1)}\mathrm{Cap}(d)`$, where capacities are interpreted as nonnegative real numbers via `parabolicCapacity`.

```lean
theorem exists_parabolicCapacity_height_comparison
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : CapacityDatum n)
      (h : ℝ) (hh : 0 < h), h ≤ d.height →
      let dh : CapacityDatum n := {d with height := h, height_pos := hh}
      (parabolicCapacity hn p (Or.inr hp) dh).toReal ≤
        C*((h/d.height)^(p.val-1)+(h/d.height)^(1/(p.val-1))) *
          (parabolicCapacity hn p (Or.inr hp) d).toReal ∧
      (parabolicCapacity hn p (Or.inr hp) dh).toReal ≤
        C*(h/d.height)^(1/(p.val-1)) *
          (parabolicCapacity hn p (Or.inr hp) d).toReal
```

<a id="theorem-pparabolic-generalreference-exists-penalty-family-degenerate-23c2dbd4"></a>
### `PParabolic.GeneralReference.exists_penalty_family_degenerate`

**Audit status:** Comparator group: `ReferenceCapacity`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Obstacle/ExistsPenaltyFamilyDegenerate.lean`](../../PParabolic/GeneralReference/Obstacle/ExistsPenaltyFamilyDegenerate.lean#L40)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 3.6, case p > 2 (general reference domain). Existence uses [\[Lions\]](../REFERENCES.md#ref-lions) and [\[Showalter, Proposition III.4.1\]](../REFERENCES.md#ref-showalter), with energy regularity from [\[Showalter, Proposition III.1.2\]](../REFERENCES.md#ref-showalter), and continuity uses [\[DiB86, Theorems 1 and 3\]](../REFERENCES.md#ref-dib86). The limit is superparabolic by [\[KKP, Proposition 5.1\]](../REFERENCES.md#ref-kkp) (see also [\[LM\]](../REFERENCES.md#ref-lm)), the potential is continuous by the argument of [\[LP, Theorem 3.2\]](../REFERENCES.md#ref-lp), and the Riesz measures converge by [\[KKP, proof of Theorem 5.3 and Corollary 5.7\]](../REFERENCES.md#ref-kkp).

**Docstring**

C4: lem:penalty and s:penalty share this complete p > 2 general-domain family.
The index j denotes the positive integer N = j+1.

Let $`n\ge2`$, $`p\gt2`$, and let $`Q=D\times(b,T)`$ be a reference cylinder, where $`D\subset\mathbb R^n`$ is bounded, connected, open, and has Lipschitz boundary, and $`b\lt T`$. Let $`a\ge0`$, and let $`\psi`$ be a continuous, nonnegative, bounded, compactly supported obstacle whose topological support is contained in $`Q`$ and with $`\psi\le a`$ everywhere. Put $`\Omega=D\times(b,\infty)`$. For each integer $`j\ge0`$ and each horizon $`T'\gt b`$ there is an energy-class path $`w_{j,T'}`$ on $`D\times(b,T')`$ that solves $`\partial_t w-\mathrm{div}(|\nabla w|^{p-2}\nabla w)=(j+1)(\psi-w)_+`$ weakly with zero lateral (Dirichlet energy space) and initial data; it is the only such path in that class. There are continuous representatives $`u_j`$ on each $`\overline D\times[b,T']`$ and spatial gradients $`G_j`$ such that $`u_j`$ agrees with the path for almost every time and almost every spatial point, vanishes on the initial and lateral boundary, has zero reference values, and satisfies $`0\le u_j\le a`$ on $`\Omega`$. For every point of $`\Omega`$, $`u_j`$ is nondecreasing in $`j`$. Their limit $`U`$ is continuous on $`\overline D\times[b,\infty)`$, has zero reference values, agrees with the balayage of $`\psi`$ on $`\Omega`$, and $`u_j\to U`$ uniformly on every compact subset of $`\Omega`$. Each $`u_j`$ has coherent spatial gradient $`G_j`$, both $`u_j`$ and $`G_j`$ belong to $`L^p(\Omega)`$, and $`u_j,G_j\in L^p(D\times(b,T'))`$ for every $`T'\gt b`$, with $`G_j(\cdot,t)`$ the weak spatial gradient of $`u_j(\cdot,t)`$ for a.e. $`t`$. The limit $`U`$ is a weak supersolution with spatial gradient representative $`H`$; its weak integrand against every smooth compactly supported test function is integrable and has integral equal to that test function integrated against a finite regular measure $`\mu`$ on $`\Omega`$. The measures $`\nu_j`$, obtained by weighting space-time volume on $`\Omega`$ by $`f_j=(j+1)(\psi-u_j)_+`$, are finite and regular, supported in the topological support of $`\psi`$; each is the weak Riesz measure of $`u_j`$, and $`\mu`$ is also supported there. The measures $`\nu_j`$ converge to $`\mu`$ against every continuous compactly supported function on $`\Omega`$, and their total masses converge to $`\mu(\Omega)`$. If $`M_j=\int_\Omega f_j`$, then $`f_j`$ is integrable, $`M_j=\nu_j(\Omega)`$, and $`\int_\Omega|G_j|^p\le aM_j`$. There is a bound $`B\ge0`$ with $`M_j\le B`$ and $`\int_\Omega|G_j|^p\le aB`$ for every $`j`$. Finally, if $`a\gt0`$, let $`d`$ be the capacity datum on $`Q`$ with height $`a`$ and compact set the topological support of $`\psi`$; then for every $`j`$, $`M_j\le\mathrm{Cap}(d)`$ and $`\int_\Omega|G_j|^p\le a\,\mathrm{Cap}(d)`$, where $`\mathrm{Cap}(d)`$ is the parabolic capacity.

```lean
theorem exists_penalty_family_degenerate
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hsψ : tsupport ψ.function ⊆ cylinder Q) (hψa : ∀ z, ψ.function z ≤ a) :
    let D := Q.domain.carrier
    let Ω := continuation Q.domain Q.bottom
    ∃ hpE : PParabolic.IsEnergyExponent n p,
    ∃ paths : ℕ → (T : ℝ) → (hT : Q.bottom < T) → PParabolic.FunctionSpaces.Evolution.HPath D Q.bottom T,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
    ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ U : PParabolic.Space n × ℝ → ℝ,
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ ν : ℕ → Measure Ω, ∃ μ : Measure Ω, ∃ B : ℝ,
      let f := fun (j : ℕ) (z : PParabolic.Space n × ℝ) =>
        ((j+1:ℕ):ℝ) * max (ψ.function z-u j z) 0
      let M := fun j => ∫ z, f j z ∂volume.restrict Ω
      (∀ j T (hT : Q.bottom < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p Q.domain.geometry.1
          Q.domain.geometry.2.2.1 hpE hT 0
          (fun x t s => ((j+1:ℕ):ℝ) * max (ψ.function (x,t.val)-s) 0) (paths j T hT)) ∧
      (∀ j T (hT : Q.bottom < T) (w : PParabolic.FunctionSpaces.Evolution.HPath D Q.bottom T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p Q.domain.geometry.1
          Q.domain.geometry.2.2.1 hpE hT 0
          (fun x t s => ((j+1:ℕ):ℝ) * max (ψ.function (x,t.val)-s) 0) w → w = paths j T hT) ∧
      (∀ j T (hT : Q.bottom < T),
        ContinuousOn (u j) (closure D ×ˢ Icc Q.bottom T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure Q.bottom T,
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) ∧
      (∀ j, ∀ z ∈ closure D ×ˢ Ici Q.bottom,
        (z.2 = Q.bottom ∨ z.1 ∈ frontier D) → u j z = 0) ∧
      (∀ j, HasZeroReferenceValues p Q.domain Q.bottom (u j)) ∧
      (∀ j, ∀ z ∈ Ω, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ z ∈ Ω, Monotone (fun j => u j z)) ∧
      ContinuousOn U (closure D ×ˢ Ici Q.bottom) ∧
      HasZeroReferenceValues p Q.domain Q.bottom U ∧
      (∀ (z : Space n × ℝ) (hz : z ∈ Ω),
        (U z : EReal) = balayage p Q.domain Q.bottom ψ ⟨z, hz⟩) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (u j) (G j) ∧
        MemLp (u j) p.q (volume.restrict Ω) ∧ MemLp (G j) p.q (volume.restrict Ω)) ∧
      (∀ j T (hT : Q.bottom < T),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D Q.bottom T (u j) (G j)) ∧
      PParabolic.IsWeakSupersolutionWith p Ω U H ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val) (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val z) =
          ∫ z : Ω, φ.val z.val ∂μ) ∧
      (∀ j, IsFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
        ν j = Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
          (volume.withDensity (fun z => ENNReal.ofReal (f j z))) ∧
        (ν j).support ⊆ {z : Ω | z.val ∈ tsupport ψ.function}) ∧
      IsFiniteMeasure μ ∧ Measure.Regular μ ∧
      μ.support ⊆ {z : Ω | z.val ∈ tsupport ψ.function} ∧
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
        let d : CapacityDatum n :=
          { toReferenceCylinder := Q, height := a, compactSet := tsupport ψ.function,
            height_pos := ha', isCompact := ψ.compactSupport, subset := hsψ }
        ∀ j, M j ≤ (parabolicCapacity hn p (Or.inr hp) d).toReal ∧
          (∫⁻ z, ‖G j z‖ₑ^p.val ∂volume.restrict Ω) ≤
            ENNReal.ofReal (a*(parabolicCapacity hn p (Or.inr hp) d).toReal))
```

<a id="theorem-pparabolic-generalreference-exists-potential-union-sub-le-dca1c005"></a>
### `PParabolic.GeneralReference.exists_potential_union_sub_le`

**Audit status:** Comparator group: `ReferenceCapacity`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Capacity/ExistsPotentialUnionSubLe.lean`](../../PParabolic/GeneralReference/Capacity/ExistsPotentialUnionSubLe.lean#L44)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Theorem 5.5. The outer approximation and capacity continuity follow [\[KKKP, Lemmas 4.2 and 5.8\]](../REFERENCES.md#ref-kkkp).

**Docstring**

Compact and continuous obstacle removal on general finite spatial references.
The slice estimates hold for almost every time in the entire continuation.

For $`n\ge2`$ and $`p\gt2`$, there is a constant $`C=C(n,p)\gt0`$ that works in both settings. First, let $`d=(D,b,T,h,K)`$ be capacity data, where $`D\subset\mathbb R^n`$ is bounded, connected, open, and has Lipschitz boundary, $`b\lt T`$, $`h\gt0`$, and $`K`$ is compact with $`K\subset D\times(b,T)`$. Let $`F`$ be compact and contained in $`D\times(b,T)`$, and suppose $`t_*`$ bounds above the times of all points of $`F`$. Let $`d_F`$ be $`d`$ with $`K`$ replaced by $`F`$, and let $`d_U`$ be $`d`$ with $`K`$ replaced by $`K\cup F`$. Let $`P`$ be the continuation potential of $`d`$ and $`V`$ the continuation potential of $`d_U`$. Then throughout $`D\times(b,\infty)`$, $`0\le P\le V\le h`$; for $`t \gt t_*`$, $`0\le V(x,t)-P(x,t)\le\min\{h,C\,\mathrm{Cap}(d_F)^{p/[n(p-2)+p]}(t-t_*)^{-n/[n(p-2)+p]}\}`$. For almost every $`t \gt b`$, the spatial slice $`V(\cdot,t)-P(\cdot,t)`$ is integrable on $`D`$ and its integral is at most $`\mathrm{Cap}(d_F)`$. Second, let $`Q=D\times(b,T)`$ be a reference cylinder, where $`D`$ is bounded, connected, open, and has Lipschitz boundary and $`b\lt T`$. Let $`h\gt0`$, and let $`\psi,\phi`$ be continuous obstacle data on the continuation, both bounded above by $`h`$. Let $`F`$ be compact in $`Q`$ and contain the topological support of $`\phi`$, and let $`t_*`$ bound the times in that support. If $`P`$ is the obstacle potential of $`\psi`$ and $`V`$ that of the pointwise maximum of $`\psi`$ and $`\phi`$, the same pointwise order, tail estimate, and almost-every-time spatial integral bound hold, using the capacity datum with height $`h`$ and compact set $`F`$.

```lean
theorem exists_potential_union_sub_le
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    -- C8 compact obstacles, continued beyond the displayed finite top.
    (∀ (d : CapacityDatum n) (F : Set (Space n × ℝ))
      (hF : IsCompact F) (hFQ : F ⊆ cylinder d.toReferenceCylinder)
      (tstar : ℝ), (∀ z ∈ F, z.2 ≤ tstar) →
      let dF : CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
      let dU : CapacityDatum n :=
        {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF,
                subset := union_subset d.subset hFQ}
      let P := continuationPotential hn p (Or.inr hp) d
      let V := continuationPotential hn p (Or.inr hp) dU
      (∀ z : continuation d.domain d.bottom, 0 ≤ P z ∧ P z ≤ V z ∧ V z ≤ d.height) ∧
      (∀ z : continuation d.domain d.bottom, tstar < z.val.2 →
        0 ≤ V z-P z ∧ V z-P z ≤ min d.height
          (C*(parabolicCapacity hn p (Or.inr hp) dF).toReal^
            (p.val/((n:ℝ)*(p.val-2)+p.val)) *
            (z.val.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)))) ∧
      (∀ᵐ t ∂(volume.comap (Subtype.val : Ioi d.bottom → ℝ)),
        let w := fun x : d.domain.carrier =>
          V ⟨(x.val,t.val), x.property, t.property⟩ -
          P ⟨(x.val,t.val), x.property, t.property⟩
        Integrable w (volume.comap (Subtype.val : d.domain.carrier → Space n)) ∧
        (∫ x, w x ∂(volume.comap (Subtype.val : d.domain.carrier → Space n))) ≤
          (parabolicCapacity hn p (Or.inr hp) dF).toReal)) ∧
    -- C8 continuous obstacles. The retained support need not lie below Q.top or tstar.
    (∀ (Q : ReferenceCylinder n) (h : ℝ) (hh : 0 < h)
      (ψ φ : ObstacleDatum Q.domain Q.bottom),
      Continuous ψ.function → Continuous φ.function →
      (∀ z, ψ.function z ≤ h) → (∀ z, φ.function z ≤ h) →
      ∀ (F : Set (Space n × ℝ)) (hF : IsCompact F)
        (hFQ : F ⊆ cylinder Q), tsupport φ.function ⊆ F →
      ∀ tstar : ℝ, (∀ z ∈ tsupport φ.function, z.2 ≤ tstar) →
      let dF : CapacityDatum n :=
        { toReferenceCylinder := Q, height := h, height_pos := hh,
          compactSet := F, isCompact := hF, subset := hFQ }
      let P := obstaclePotential hn p (Or.inr hp) Q.domain Q.bottom ψ
      let V := obstaclePotential hn p (Or.inr hp) Q.domain Q.bottom (maxObstacle ψ φ)
      (∀ z : continuation Q.domain Q.bottom, 0 ≤ P z ∧ P z ≤ V z ∧ V z ≤ h) ∧
      (∀ z : continuation Q.domain Q.bottom, tstar < z.val.2 →
        0 ≤ V z-P z ∧ V z-P z ≤ min h
          (C*(parabolicCapacity hn p (Or.inr hp) dF).toReal^
            (p.val/((n:ℝ)*(p.val-2)+p.val)) *
            (z.val.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)))) ∧
      (∀ᵐ t ∂(volume.comap (Subtype.val : Ioi Q.bottom → ℝ)),
        let w := fun x : Q.domain.carrier =>
          V ⟨(x.val,t.val), x.property, t.property⟩ -
          P ⟨(x.val,t.val), x.property, t.property⟩
        Integrable w (volume.comap (Subtype.val : Q.domain.carrier → Space n)) ∧
        (∫ x, w x ∂(volume.comap (Subtype.val : Q.domain.carrier → Space n))) ≤
          (parabolicCapacity hn p (Or.inr hp) dF).toReal))
```

<a id="theorem-pparabolic-generalreference-exists-variationalcapacity-comparison-6b180d4e"></a>
### `PParabolic.GeneralReference.exists_variationalCapacity_comparison`

**Audit status:** Comparator group: `ReferenceCapacity`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Capacity/ExistsVariationalCapacityComparison.lean`](../../PParabolic/GeneralReference/Capacity/ExistsVariationalCapacityComparison.lean#L35)

**Reference:** [\[AKP, Theorem 4.9\]](../REFERENCES.md#ref-akp) (comparison of capacities, p > 2), as used in [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Subsection 3.1.

**Docstring**

The AKP Theorem 4.9 comparison for `p > 2`. It is proved here, not assumed as
a premise of the rough product estimate.

For $`n\ge2`$ and $`p\gt2`$, there is a constant $`C=C(n,p)\gt1`$ such that for every capacity datum $`d`$ of height $`1`$ (with a bounded, connected, open spatial domain with Lipschitz boundary, bottom time $`b`$, top time $`T`$ with $`b\lt T`$, and compact $`K\subset D\times(b,T)`$), the variational capacity of its compact set relative to the infinite-time continuation and the `parabolicCapacity` of $`d`$ satisfy $`\mathrm{Cap}_{\mathrm{var}}(d)\le C\mathrm{Cap}(d)`$ and $`\mathrm{Cap}(d)\le C\mathrm{Cap}_{\mathrm{var}}(d)`$. The variational capacity here is defined by the smooth test-function infimum on the continuation.

```lean
theorem exists_variationalCapacity_comparison {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 1 < C ∧ ∀ (d : CapacityDatum n), d.height = 1 →
      let V := variationalCapacity p hp d.domain d.bottom d.compactSet d.isCompact
        (fun _ hz => ⟨(d.subset hz).1, (d.subset hz).2.1⟩)
      V ≤ ENNReal.ofReal C * parabolicCapacity hn p (Or.inr hp) d ∧
      parabolicCapacity hn p (Or.inr hp) d ≤ ENNReal.ofReal C * V
```

<a id="theorem-pparabolic-generalreference-isreferencedomain-euclideanball-aa5fd534"></a>
### `PParabolic.GeneralReference.isReferenceDomain_euclideanBall`

**Audit status:** Comparator group: `ReferenceExistence`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Geometry/IsReferenceDomainEuclideanBall.lean`](../../PParabolic/GeneralReference/Geometry/IsReferenceDomainEuclideanBall.lean#L29)

In every dimension $`n`$, the open Euclidean ball $`B_R(0)\subset\mathbb R^n`$ is a reference domain whenever $`R\gt0`$; that is, it is open, connected, bounded, and has Lipschitz boundary.

```lean
theorem isReferenceDomain_euclideanBall {n : ℕ} (R : ℝ) (hR : 0 < R) :
    IsReferenceDomain (euclideanBall (n := n) R)
```

<a id="theorem-pparabolic-generalreference-obstaclemeasure-characterization-247b3d56"></a>
### `PParabolic.GeneralReference.obstacleMeasure_characterization`

**Audit status:** Comparator group: `ReferenceIdentification`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Obstacle/ObstacleMeasureCharacterization.lean`](../../PParabolic/GeneralReference/Obstacle/ObstacleMeasureCharacterization.lean#L31)

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, let $`D\subset\mathbb R^n`$ be bounded, connected, open, and have Lipschitz boundary, let $`b\in\mathbb R`$, and let $`\psi`$ be a nonnegative bounded compactly supported obstacle whose topological support lies in $`D\times(b,\infty)`$. A measure $`\nu`$ on $`D\times(b,\infty)`$ is the distributional Riesz measure of the balayage of $`\psi`$, with a real-valued representative, if and only if $`\nu`$ equals the obstacle measure `obstacleMeasure` for these data.

```lean
theorem obstacleMeasure_characterization {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) (ν : Measure (continuation D b)) :
    IsPotentialRieszMeasure p (continuation D b) (balayage p D b ψ) ν ↔
      ν = obstacleMeasure hn p hp D b ψ
```

<a id="theorem-pparabolic-generalreference-obstaclepotential-characterization-97309bd8"></a>
### `PParabolic.GeneralReference.obstaclePotential_characterization`

**Audit status:** Comparator group: `ReferenceIdentification`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Obstacle/ObstaclePotentialCharacterization.lean`](../../PParabolic/GeneralReference/Obstacle/ObstaclePotentialCharacterization.lean#L30)

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, let $`D\subset\mathbb R^n`$ be bounded, connected, open, and have Lipschitz boundary, let $`b\in\mathbb R`$, and let $`\psi`$ be a nonnegative bounded compactly supported obstacle whose topological support lies in $`D\times(b,\infty)`$. A real-valued function $`v`$ on $`D\times(b,\infty)`$ agrees pointwise, as an extended-real-valued function, with the balayage of $`\psi`$ if and only if $`v`$ equals the obstacle potential `obstaclePotential` for these data.

```lean
theorem obstaclePotential_characterization {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) (v : continuation D b → ℝ) :
    (∀ z, (v z : EReal) = balayage p D b ψ z) ↔
      v = obstaclePotential hn p hp D b ψ
```

<a id="theorem-pparabolic-generalreference-paraboliccapacity-eq-sup-a7b804df"></a>
### `PParabolic.GeneralReference.parabolicCapacity_eq_sup`

**Audit status:** Comparator group: `ReferenceCapacity`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Capacity/ParabolicCapacityEqSup.lean`](../../PParabolic/GeneralReference/Capacity/ParabolicCapacityEqSup.lean#L35)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Subsection 3.1 (after Definition 3.2). For 1 < p < 2 the mass representation is that of [\[MS, Definition 3.1 and Lemma 3.2\]](../REFERENCES.md#ref-ms); at unit height the capacity agrees with [\[KKKP, Definition 5.1, Remark 5.2 and Theorem 5.7\]](../REFERENCES.md#ref-kkkp).

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, and capacity data $`d=(D,b,T,h,K)`$ (where $`D\subset\mathbb R^n`$ is bounded, connected, open, and has Lipschitz boundary, $`b\lt T`$, $`h\gt0`$, and $`K`$ is compact with $`K\subset D\times(b,T)`$), the continuation measure `continuationMeasure` is an admissible source. Every admissible source measure $`\nu`$ has mass on $`K`$ at most the parabolic capacity of $`d`$, and this capacity is exactly the supremum of $`\nu(K)`$ over all admissible source measures. Here an admissible source is a measure supported in $`K`$ that is the weak Riesz measure of some weak supersolution on $`D\times(b,\infty)`$ taking values between $`0`$ and $`h`$ and having zero reference values.

```lean
theorem parabolicCapacity_eq_sup {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) :
    continuationMeasure hn p hp d ∈ admissibleSources p d ∧
    (∀ ν ∈ admissibleSources p d,
      ν (Subtype.val ⁻¹' d.compactSet) ≤ parabolicCapacity hn p hp d) ∧
    parabolicCapacity hn p hp d =
      sSup {m : ℝ≥0∞ | ∃ ν ∈ admissibleSources p d,
        m = ν (Subtype.val ⁻¹' d.compactSet)}
```

<a id="theorem-pparabolic-generalreference-paraboliccapacity-ofball-c486124e"></a>
### `PParabolic.GeneralReference.parabolicCapacity_ofBall`

**Audit status:** Comparator group: `ReferenceIdentification`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Capacity/ParabolicCapacityOfBall.lean`](../../PParabolic/GeneralReference/Capacity/ParabolicCapacityOfBall.lean#L33)

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, and any intrinsic ball capacity datum $`d`$ (with radius $`R\gt0`$, bottom time $`b`$, top time $`T`$ with $`b\lt T`$, height $`h\gt0`$, and compact $`K\subset B_R(0)\times(b,T)`$), the parabolic capacity of the general-reference datum `ofBall d` equals the intrinsic parabolic capacity of $`d`$.

```lean
theorem parabolicCapacity_ofBall {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : PParabolic.CapacityDatum n) :
    parabolicCapacity hn p hp (ofBall d) = PParabolic.parabolicCapacity hn p hp d
```

<a id="theorem-pparabolic-generalreference-paraboliccapacity-top-independent-7288307e"></a>
### `PParabolic.GeneralReference.parabolicCapacity_top_independent`

**Audit status:** Comparator group: `ReferenceCapacity`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Capacity/ParabolicCapacityTopIndependent.lean`](../../PParabolic/GeneralReference/Capacity/ParabolicCapacityTopIndependent.lean#L32)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Subsection 3.1 (top-independence). The continuation convention is as in [\[KKKP, Remark 5.2(2)\]](../REFERENCES.md#ref-kkkp), with the singular reference convention from [\[MS, Definition 3.1 and Lemma 3.2\]](../REFERENCES.md#ref-ms).

For $`n\ge2`$, $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, and capacity data $`d=(D,b,T,h,K)`$, where $`D\subset\mathbb R^n`$ is bounded, connected, open, and has Lipschitz boundary, $`b\lt T`$, $`h\gt0`$, and $`K`$ is compact with $`K\subset D\times(b,T)`$, suppose $`c\gt b`$ and $`K\subset D\times(b,c)`$. Replacing the upper endpoint $`T`$ by $`c`$ while keeping the other data fixed does not change the parabolic capacity.

```lean
theorem parabolicCapacity_top_independent {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) (c : ℝ)
    (hbc : d.bottom < c)
    (hK : d.compactSet ⊆ spaceTimeCylinder d.domain.carrier d.bottom c) :
    parabolicCapacity hn p hp {d with top := c, bottom_lt_top := hbc, subset := hK} =
      parabolicCapacity hn p hp d
```

<a id="theorem-pparabolic-generalreference-source-restriction-49a55d9c"></a>
### `PParabolic.GeneralReference.source_restriction`

**Audit status:** Comparator group: `ReferenceCapacity`; included in the release axiom audit.

**Source:** [`PParabolic/GeneralReference/Capacity/SourceRestriction.lean`](../../PParabolic/GeneralReference/Capacity/SourceRestriction.lean#L35)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 5.15. The restricted problem is solved by the monotone evolution theory of Subsection 3.3, where the paper cites [\[Lions\]](../REFERENCES.md#ref-lions) and [\[Showalter, Proposition III.4.1\]](../REFERENCES.md#ref-showalter).

**Docstring**

C5: restriction of a bounded nonnegative source between arbitrary reference cylinders.

For $`n\ge2`$ and $`p`$ in the range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, let $`A=D_A\times(b_A,T_A)`$ be a reference cylinder, where $`D_A\subset\mathbb R^n`$ is bounded, connected, open, and has Lipschitz boundary and $`b_A\lt T_A`$. Let $`d=(D,b,T,h,K)`$ be capacity data, where $`D\subset\mathbb R^n`$ is bounded, connected, open, and has Lipschitz boundary, $`b\lt T`$, $`h\gt0`$, and $`K`$ is compact with $`K\subset D\times(b,T)`$, and suppose $`D\times(b,T)\subset A`$. Suppose $`u,f`$ are real-valued, $`G`$ is vector-valued, with $`u,G\in L^p(A)`$ and $`G(\cdot,t)`$ the weak spatial gradient of $`u(\cdot,t)`$ on $`D_A`$ for almost every $`t\in(b_A,T_A)`$. Assume $`f\in L^\infty(A)`$ and, almost everywhere on $`A`$, $`f\ge0`$ and $`0\le u\le h`$. If for every smooth $`\varphi`$ compactly supported in $`A`$, the integral over $`A`$ of the weak integrand of $`(u,G)`$ against $`\varphi`$ equals $`\int_A f\varphi`$, then $`\int_K f\le\mathrm{Cap}(d)`$, the real-valued parabolic capacity of $`d`$.

```lean
theorem source_restriction
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (A : ReferenceCylinder n) (d : CapacityDatum n)
    (hsub : cylinder d.toReferenceCylinder ⊆ cylinder A)
    (u f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : Equation.LocalEnergy.Weak.HasEnergyOn p A.domain.carrier A.bottom A.top u G)
    (hf : MemLp f ⊤ (volume.restrict (cylinder A)))
    (hf0 : ∀ᵐ z ∂volume.restrict (cylinder A), 0 ≤ f z)
    (hub : ∀ᵐ z ∂volume.restrict (cylinder A), 0 ≤ u z ∧ u z ≤ d.height)
    (heq : ∀ φ : Analysis.smoothTestSubmodule (cylinder A),
      (∫ z in cylinder A, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
        ∫ z in cylinder A, f z * φ.val z) :
    (∫ z in d.compactSet, f z) ≤ (parabolicCapacity hn p hp d).toReal
```

## Definitions

<a id="theorem-pparabolic-generalreference-capacitydatum-ed6251e2"></a>
### `PParabolic.GeneralReference.CapacityDatum`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/CapacityDatum.lean`](../../PParabolic/GeneralReference/CapacityDatum.lean#L27)

A capacity datum consists of a bounded, nonempty, connected open set $`D\subset\mathbb R^n`$ with Lipschitz boundary, real times $`b\lt c`$, a height $`a\gt 0`$, and a compact set $`K\subset D\times(b,c)`$.

```lean
structure CapacityDatum (n : ℕ) extends ReferenceCylinder n where
  height : ℝ
  compactSet : Set (Space n × ℝ)
  height_pos : 0 < height
  isCompact : IsCompact compactSet
  subset : compactSet ⊆ cylinder toReferenceCylinder
```

<a id="theorem-pparabolic-generalreference-haszeroreferencevalues-a40b485c"></a>
### `PParabolic.GeneralReference.HasZeroReferenceValues`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/HasZeroReferenceValues.lean`](../../PParabolic/GeneralReference/HasZeroReferenceValues.lean#L28)

**Docstring**

Global zero lateral energy and the nonnegative averaged initial condition.

Let $`p\gt 1`$, let $`D`$ be a reference domain in $`\mathbb R^n`$, and let $`b\in\mathbb R`$. A real-valued spacetime function $`u`$ has zero reference values exactly when it is almost everywhere strongly measurable on $`D\times(b,\infty)`$ and there is a Bochner $`L^p((b,\infty);W^{1,p}_0(D))`$ profile $`w`$ such that $`w(t)=u(\cdot,t)`$ almost everywhere on $`D`$ for almost every $`t\gt b`$, and the following initial condition holds

```math
\lim_{\delta\downarrow 0}\frac{1}{\delta}
\int_b^{b+\delta}\int_D |u(x,t)|^2\,dx\,dt=0,
```

where the average is taken in $`[0,\infty]`$.

```lean
def HasZeroReferenceValues {n : ℕ} (p : Exponent) (D : ReferenceDomain n) (b : ℝ)
    (u : Space n × ℝ → ℝ) : Prop
```

<a id="theorem-pparabolic-generalreference-ispotentialrieszmeasure-fab59776"></a>
### `PParabolic.GeneralReference.IsPotentialRieszMeasure`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/IsPotentialRieszMeasure.lean`](../../PParabolic/GeneralReference/IsPotentialRieszMeasure.lean#L26)

**Docstring**

The full Radon/distributional property, with an unchosen ambient representative.

Let $`p\gt 1`$, $`U\subset\mathbb R^n\times\mathbb R`$, $`v\colon U\to[-\infty,\infty]`$, and let $`\mu`$ be a Borel measure on $`U`$. The predicate holds exactly when $`U`$ is open, $`\mu`$ is locally finite and regular, and there is a real-valued function $`u`$ on all of spacetime agreeing with $`v`$ at every point of $`U`$. There must be a single spatial vector field $`G`$, almost everywhere strongly measurable on $`U`$, such that on every cylinder $`A\times(s,t)`$ with $`A`$ open, $`s\lt t`$, and compact closure contained in $`U`$, both $`u`$ and $`G`$ are in $`L^p`$ and $`G(\cdot,\tau)`$ is the weak spatial gradient of $`u(\cdot,\tau)`$ on $`A`$ for almost every $`\tau\in(s,t)`$. For every $`\varphi\in C_c^\infty(U)`$ the integrand on the left is integrable and

```math
\int_U\bigl(-u\,\partial_t\varphi+|G|^{p-2}G\cdot\nabla_x\varphi\bigr)\,dx\,dt
=\int_U\varphi\,d\mu.
```

```lean
def IsPotentialRieszMeasure {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ))
    (v : U → EReal) (μ : Measure U) : Prop
```

<a id="theorem-pparabolic-generalreference-isreferencedomain-66637535"></a>
### `PParabolic.GeneralReference.IsReferenceDomain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/IsReferenceDomain.lean`](../../PParabolic/GeneralReference/IsReferenceDomain.lean#L26)

**Docstring**

The geometric reference-domain predicate; it contains no PDE conclusions.

A set $`D\subset\mathbb R^n`$ is a reference domain exactly when it is open, nonempty, connected, and bounded, and has Lipschitz boundary. At every boundary point, the boundary is locally a Lipschitz graph with $`D`$ on its upper side in suitable orthonormal coordinates.

```lean
def IsReferenceDomain {n : ℕ} (D : Set (Space n)) : Prop
```

<a id="theorem-pparabolic-generalreference-obstacledatum-54336d1e"></a>
### `PParabolic.GeneralReference.ObstacleDatum`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/ObstacleDatum.lean`](../../PParabolic/GeneralReference/ObstacleDatum.lean#L27)

For a reference domain $`D\subset\mathbb R^n`$ and $`b\in\mathbb R`$, an obstacle datum is a bounded nonnegative function $`\psi\colon\mathbb R^n\times\mathbb R\to\mathbb R`$ whose topological support is compact and contained in $`D\times(b,\infty)`$.

```lean
structure ObstacleDatum {n : ℕ} (D : ReferenceDomain n) (b : ℝ) where
  function : Space n × ℝ → ℝ
  nonneg : ∀ z, 0 ≤ function z
  bounded : BddAbove (range function)
  compactSupport : HasCompactSupport function
  support_subset : tsupport function ⊆ continuation D b
```

<a id="theorem-pparabolic-generalreference-referencecylinder-238a862f"></a>
### `PParabolic.GeneralReference.ReferenceCylinder`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/ReferenceCylinder.lean`](../../PParabolic/GeneralReference/ReferenceCylinder.lean#L26)

A reference cylinder datum consists of a bounded, nonempty, connected open set $`D\subset\mathbb R^n`$ with Lipschitz boundary and two real times $`b\lt c`$.

```lean
structure ReferenceCylinder (n : ℕ) where
  domain : ReferenceDomain n
  bottom : ℝ
  top : ℝ
  bottom_lt_top : bottom < top
```

<a id="theorem-pparabolic-generalreference-referencedomain-b6519904"></a>
### `PParabolic.GeneralReference.ReferenceDomain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/ReferenceDomain.lean`](../../PParabolic/GeneralReference/ReferenceDomain.lean#L26)

A reference domain in dimension $`n`$ is a bounded, nonempty, connected open set $`D\subset\mathbb R^n`$ with Lipschitz boundary.

```lean
structure ReferenceDomain (n : ℕ) where
  carrier : Set (Space n)
  geometry : IsReferenceDomain carrier
```

<a id="theorem-pparabolic-generalreference-admissiblesources-7fb79070"></a>
### `PParabolic.GeneralReference.admissibleSources`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/AdmissibleSources.lean`](../../PParabolic/GeneralReference/AdmissibleSources.lean#L29)

**Docstring**

Admission means existence of a bounded zero-data solution, not all-Radon solvability.

Let $`p\gt 1`$ and take a capacity datum $`(D,b,c,a,K)`$ with a bounded, nonempty, connected open set $`D\subset\mathbb R^n`$ with Lipschitz boundary, real times $`b\lt c`$, a height $`a\gt 0`$, and a compact set $`K\subset D\times(b,c)`$. Put $`U=D\times(b,\infty)`$. The admissible sources are the locally finite regular Borel measures $`\nu`$ on $`U`$ with support in $`K`$ for which some real-valued spacetime function $`u`$ is a weak supersolution of the evolutionary $`p`$-Laplace equation on $`U`$, satisfies $`0\le u\le a`$ pointwise on $`U`$, and has distributional Riesz measure $`\nu`$ there. The function $`u`$ must also have zero reference values, meaning that it is almost everywhere strongly measurable on $`U`$, there is a Bochner $`L^p((b,\infty);W^{1,p}_0(D))`$ profile $`w`$ such that $`u(\cdot,t)=w(t)`$ almost everywhere on $`D`$ for almost every $`t\gt b`$, and $`\delta^{-1}\int_b^{b+\delta}\int_D|u|^2\,dx\,dt\to0`$ as $`\delta\downarrow0`$.

```lean
def admissibleSources {n : ℕ} (p : Exponent) (d : CapacityDatum n) :
    Set (Measure (continuation d.domain d.bottom))
```

<a id="theorem-pparabolic-generalreference-balayage-eda5c43e"></a>
### `PParabolic.GeneralReference.balayage`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/Balayage.lean`](../../PParabolic/GeneralReference/Balayage.lean#L29)

**Docstring**

Regularization uses the existing Euclidean spacetime-ball formula.

Let $`p\gt 1`$, let $`D`$ be a reference domain in $`\mathbb R^n`$, and set $`U=D\times(b,\infty)`$ for $`b\in\mathbb R`$. For a bounded nonnegative function $`\psi\colon\mathbb R^n\times\mathbb R\to\mathbb R`$ with compact support contained in $`U`$, let $`R_\psi(y)`$ be the pointwise infimum at $`y`$ of all nonnegative $`p`$-superparabolic functions on $`U`$ that dominate $`\psi`$ at every point of $`U`$. Its balayage is the extended-real-valued function on $`U`$ given by

```math
z\longmapsto\sup_{\substack{r\gt0\\ B_r(z)\subset U}}\ \inf_{y\in B_r(z)} R_\psi(y),
```

where $`B_r(z)`$ is a Euclidean spacetime ball.

```lean
def balayage {n : ℕ} (p : Exponent) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) : continuation D b → EReal
```

<a id="theorem-pparabolic-generalreference-capacitarymeasure-b193c95c"></a>
### `PParabolic.GeneralReference.capacitaryMeasure`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/CapacitaryMeasure.lean`](../../PParabolic/GeneralReference/CapacitaryMeasure.lean#L28)

Suppose $`n\ge 2`$ and either $`2n/(n+1)\lt p\lt 2`$ or $`p\gt 2`$, and take a capacity datum $`(D,b,c,a,K)`$ with a bounded, nonempty, connected open set $`D\subset\mathbb R^n`$ with Lipschitz boundary, real times $`b\lt c`$, a height $`a\gt 0`$, and a compact set $`K\subset D\times(b,c)`$. Form the balayage of $`a\mathbf 1_K`$ on $`D\times(b,\infty)`$ and restrict it to $`Q=D\times(b,c)`$. The capacitary measure is the unique Riesz measure on $`Q`$ of this restriction.

```lean
def capacitaryMeasure {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) :
    Measure (cylinder d.toReferenceCylinder)
```

<a id="theorem-pparabolic-generalreference-capacitarypotential-6c70fca1"></a>
### `PParabolic.GeneralReference.capacitaryPotential`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/CapacitaryPotential.lean`](../../PParabolic/GeneralReference/CapacitaryPotential.lean#L28)

Suppose $`n\ge 2`$ and either $`2n/(n+1)\lt p\lt 2`$ or $`p\gt 2`$, and take a capacity datum $`(D,b,c,a,K)`$ with a bounded, nonempty, connected open set $`D\subset\mathbb R^n`$ with Lipschitz boundary, real times $`b\lt c`$, a height $`a\gt 0`$, and a compact set $`K\subset D\times(b,c)`$. The capacitary potential is the unique real-valued function on $`D\times(b,c)`$ that agrees pointwise with the balayage of $`a\mathbf 1_K`$ formed on $`D\times(b,\infty)`$.

```lean
def capacitaryPotential {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) :
    cylinder d.toReferenceCylinder → ℝ
```

<a id="theorem-pparabolic-generalreference-compactobstacle-e9ea5780"></a>
### `PParabolic.GeneralReference.compactObstacle`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/CompactObstacle.lean`](../../PParabolic/GeneralReference/CompactObstacle.lean#L27)

For a capacity datum $`(D,b,c,a,K)`$ with a bounded, nonempty, connected open set $`D\subset\mathbb R^n`$ with Lipschitz boundary, real times $`b\lt c`$, a height $`a\gt 0`$, and a compact set $`K\subset D\times(b,c)`$, the compact obstacle is $`\psi(z)=a\mathbf 1_K(z)`$ on all of $`\mathbb R^n\times\mathbb R`$. It is an obstacle datum for $`D`$ and $`b`$.

```lean
def compactObstacle {n : ℕ} (d : CapacityDatum n) : ObstacleDatum d.domain d.bottom
```

<a id="theorem-pparabolic-generalreference-continuation-f65c913f"></a>
### `PParabolic.GeneralReference.continuation`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/Continuation.lean`](../../PParabolic/GeneralReference/Continuation.lean#L26)

The continuation cylinder of a reference domain $`D\subset\mathbb R^n`$ from a time $`b\in\mathbb R`$ is $`D\times(b,\infty)`$.

```lean
def continuation {n : ℕ} (D : ReferenceDomain n) (b : ℝ) : Set (Space n × ℝ)
```

<a id="theorem-pparabolic-generalreference-continuationmeasure-bc8f42d9"></a>
### `PParabolic.GeneralReference.continuationMeasure`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/ContinuationMeasure.lean`](../../PParabolic/GeneralReference/ContinuationMeasure.lean#L28)

Suppose $`n\ge 2`$ and either $`2n/(n+1)\lt p\lt 2`$ or $`p\gt 2`$, and take a capacity datum $`(D,b,c,a,K)`$ with a bounded, nonempty, connected open set $`D\subset\mathbb R^n`$ with Lipschitz boundary, real times $`b\lt c`$, a height $`a\gt 0`$, and a compact set $`K\subset D\times(b,c)`$. The continuation measure is the unique Riesz measure on $`D\times(b,\infty)`$ of the balayage of $`a\mathbf 1_K`$ on that cylinder.

```lean
def continuationMeasure {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) :
    Measure (continuation d.domain d.bottom)
```

<a id="theorem-pparabolic-generalreference-continuationpotential-ca7f496a"></a>
### `PParabolic.GeneralReference.continuationPotential`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/ContinuationPotential.lean`](../../PParabolic/GeneralReference/ContinuationPotential.lean#L28)

Suppose $`n\ge 2`$ and either $`2n/(n+1)\lt p\lt 2`$ or $`p\gt 2`$, and take a capacity datum $`(D,b,c,a,K)`$ with a bounded, nonempty, connected open set $`D\subset\mathbb R^n`$ with Lipschitz boundary, real times $`b\lt c`$, a height $`a\gt 0`$, and a compact set $`K\subset D\times(b,c)`$. The continuation potential is the unique real-valued function on $`D\times(b,\infty)`$ that agrees pointwise with the balayage of $`a\mathbf 1_K`$ on that cylinder.

```lean
def continuationPotential {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) :
    continuation d.domain d.bottom → ℝ
```

<a id="theorem-pparabolic-generalreference-cylinder-e47fb744"></a>
### `PParabolic.GeneralReference.cylinder`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/Cylinder.lean`](../../PParabolic/GeneralReference/Cylinder.lean#L26)

For a reference domain $`D\subset\mathbb R^n`$ and real times $`b\lt c`$, the associated spacetime cylinder is the open product $`D\times(b,c)`$.

```lean
def cylinder {n : ℕ} (Q : ReferenceCylinder n) : Set (Space n × ℝ)
```

<a id="theorem-pparabolic-generalreference-ellipticcapacity-34651276"></a>
### `PParabolic.GeneralReference.ellipticCapacity`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/EllipticCapacity.lean`](../../PParabolic/GeneralReference/EllipticCapacity.lean#L26)

**Docstring**

Any open reference G is admitted, including the whole space.

Let $`p\gt 2`$, let $`G\subset\mathbb R^n`$ be open, and let $`H\subset G`$ be compact. The relative elliptic $`p`$-capacity of $`H`$ in $`G`$ is the extended nonnegative quantity

```math
\inf_{\substack{\varphi\in C_c^\infty(G)\\ \varphi\ge1\ \text{on }H}}\int_G |\nabla\varphi|^p\,dx .
```

```lean
def ellipticCapacity {n : ℕ} (p : Exponent) (_hp : 2 < p.val)
    (G : Set (Space n)) (_hG : IsOpen G)
    (H : Set (Space n)) (_hH : IsCompact H) (_hHG : H ⊆ G) : ℝ≥0∞
```

<a id="theorem-pparabolic-generalreference-maxobstacle-f3d92c3b"></a>
### `PParabolic.GeneralReference.maxObstacle`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/MaxObstacle.lean`](../../PParabolic/GeneralReference/MaxObstacle.lean#L28)

**Docstring**

The pointwise maximum is the union obstacle on the entire ambient carrier.

Let $`D\subset\mathbb R^n`$ be a reference domain and $`b\in\mathbb R`$. For two bounded nonnegative functions $`\psi,\varphi`$ with compact supports contained in $`D\times(b,\infty)`$, their maximum obstacle is the pointwise maximum $`z\mapsto\max\{\psi(z),\varphi(z)\}`$ on all of $`\mathbb R^n\times\mathbb R`$.

```lean
def maxObstacle {n : ℕ} {D : ReferenceDomain n} {b : ℝ}
    (ψ φ : ObstacleDatum D b) : ObstacleDatum D b
```

<a id="theorem-pparabolic-generalreference-obstaclemeasure-0ad8a086"></a>
### `PParabolic.GeneralReference.obstacleMeasure`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/ObstacleMeasure.lean`](../../PParabolic/GeneralReference/ObstacleMeasure.lean#L29)

Suppose $`n\ge 2`$ and either $`2n/(n+1)\lt p\lt 2`$ or $`p\gt 2`$. Let $`D\subset\mathbb R^n`$ be a reference domain, let $`b\in\mathbb R`$, and set $`U=D\times(b,\infty)`$. For a bounded nonnegative function $`\psi\colon\mathbb R^n\times\mathbb R\to\mathbb R`$ with compact support contained in $`U`$, the obstacle measure is the unique Riesz measure on $`U`$ of the balayage of $`\psi`$ on $`U`$.

```lean
def obstacleMeasure {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) : Measure (continuation D b)
```

<a id="theorem-pparabolic-generalreference-obstaclepotential-1ed7a9d4"></a>
### `PParabolic.GeneralReference.obstaclePotential`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/ObstaclePotential.lean`](../../PParabolic/GeneralReference/ObstaclePotential.lean#L29)

Suppose $`n\ge 2`$ and either $`2n/(n+1)\lt p\lt 2`$ or $`p\gt 2`$. Let $`D\subset\mathbb R^n`$ be a reference domain, let $`b\in\mathbb R`$, and set $`U=D\times(b,\infty)`$. For a bounded nonnegative function $`\psi\colon\mathbb R^n\times\mathbb R\to\mathbb R`$ with compact support contained in $`U`$, the obstacle potential is the unique real-valued function on $`U`$ that agrees pointwise with the balayage of $`\psi`$ on $`U`$.

```lean
def obstaclePotential {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) : continuation D b → ℝ
```

<a id="theorem-pparabolic-generalreference-ofball-94d8e314"></a>
### `PParabolic.GeneralReference.ofBall`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/OfBall.lean`](../../PParabolic/GeneralReference/OfBall.lean#L27)

Let $`R\gt 0`$, let $`b\lt c`$ be real times, let $`a\gt 0`$, and let $`K\subset B_R(0)\times(b,c)`$ be compact, where $`B_R(0)\subset\mathbb R^n`$ is the open Euclidean ball. The conversion from these ball data to reference-domain capacity data is $`(R,b,c,a,K)\mapsto(B_R(0),b,c,a,K)`$.

```lean
def ofBall {n : ℕ} (d : PParabolic.CapacityDatum n) : CapacityDatum n
```

<a id="theorem-pparabolic-generalreference-paraboliccapacity-f94d0358"></a>
### `PParabolic.GeneralReference.parabolicCapacity`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/ParabolicCapacity.lean`](../../PParabolic/GeneralReference/ParabolicCapacity.lean#L27)

Suppose $`n\ge 2`$ and either $`2n/(n+1)\lt p\lt 2`$ or $`p\gt 2`$, and take a capacity datum $`(D,b,c,a,K)`$ with a bounded, nonempty, connected open set $`D\subset\mathbb R^n`$ with Lipschitz boundary, real times $`b\lt c`$, a height $`a\gt 0`$, and a compact set $`K\subset D\times(b,c)`$. The parabolic capacity for these data is the extended nonnegative number $`\mu(K)`$, where $`\mu`$ is the capacitary measure on $`D\times(b,c)`$ obtained from the balayage of $`a\mathbf 1_K`$ on $`D\times(b,\infty)`$.

```lean
def parabolicCapacity {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) : ℝ≥0∞
```

<a id="theorem-pparabolic-generalreference-variationalcapacity-f826ffb6"></a>
### `PParabolic.GeneralReference.variationalCapacity`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/VariationalCapacity.lean`](../../PParabolic/GeneralReference/VariationalCapacity.lean#L30)

**Docstring**

AKP Definition 2.6, infinite-time clause, with the smooth-test formula
for the dual norm from Section 2.3. No finite-time intrinsic normalization.
Competitors may extend before b; dual tests are supported strictly after b.

Let $`p\gt 2`$, let $`D\subset\mathbb R^n`$ be a reference domain, and set $`U=D\times(b,\infty)`$ for $`b\in\mathbb R`$. For a compact set $`K\subset U`$, the variational capacity is the extended nonnegative number

```math
\inf_{\substack{\varphi\in C_c^\infty(D\times\mathbb R)\\ \varphi\ge\mathbf 1_K\ \text{on }U}}
\left\{
\int_U |\nabla_x\varphi|^p\,dx\,dt
+
\left(
\sup_{\substack{\psi\in C_c^\infty(U)\\ \int_U|\nabla_x\psi|^p\,dx\,dt\le 1}}
\left|\int_U\varphi\,\partial_t\psi\,dx\,dt\right|
\right)^{p/(p-1)}
\right\}.
```

```lean
def variationalCapacity {n : ℕ} (p : Exponent) (_hp : 2 < p.val)
    (D : ReferenceDomain n) (b : ℝ) (K : Set (Space n × ℝ))
    (_hK : IsCompact K) (_hKU : K ⊆ continuation D b) : ℝ≥0∞
```

<a id="theorem-pparabolic-generalreference-wholespacecompactbalayage-25d8274b"></a>
### `PParabolic.GeneralReference.wholeSpaceCompactBalayage`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/GeneralReference/WholeSpaceCompactBalayage.lean`](../../PParabolic/GeneralReference/WholeSpaceCompactBalayage.lean#L23)

**Docstring**

The compact balayage on full spacetime in the singular Wiener range.

Let $`n\ge 2`$, $`2n/(n+1)\lt p\lt 2`$, $`K\subset\mathbb R^n\times\mathbb R`$ compact, and $`a\gt0`$. Let $`R(y)`$ be the pointwise infimum at $`y`$ of all nonnegative $`p`$-superparabolic functions on all of spacetime that dominate $`a\mathbf 1_K`$ pointwise. The whole-space compact balayage is the extended-real-valued function

```math
z\longmapsto\sup_{r\gt0}\ \inf_{y\in B_r(z)}R(y),
```

where $`B_r(z)`$ is a Euclidean spacetime ball.

```lean
def wholeSpaceCompactBalayage {n : ℕ} (_hn : 2 ≤ n)
    (p : Exponent) (_hp : IsWienerExponent n p) (_hp₂ : p.val < 2)
    (K : Set (Space n × ℝ)) (_hK : IsCompact K) (a : ℝ) (_ha : 0 < a)
    (z : Space n × ℝ) : EReal
```
