# Coefficient

[Main results](../THEOREMS.md) · [Catalogue by area](README.md) · [Package overview](../OVERVIEW.md)

## Theorems

<a id="theorem-pparabolic-coefficient-compactpotential-characterization-486cf6ec"></a>
### `PParabolic.Coefficient.compactPotential_characterization`

**Audit status:** Axiom-audited; no comparator group is listed.

**Source:** [`PParabolic/Coefficient/Capacity/CompactPotentialCharacterization.lean`](../../PParabolic/Coefficient/Capacity/CompactPotentialCharacterization.lean#L26)

**Reference:** Forthcoming revision of arXiv:2610.26466, Subsection 7.1 (the height-bounded realization of compact-obstacle balayage, using the conventions of Definition 3.1).

**Docstring**

The selected real function is precisely the height-bounded realization of the literal balayage.

Let $`n\ge2`$ and let $`p`$ satisfy $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$. Fix the Wiener structure constants for the field $`\mathcal A`$. For a capacity datum of height $`a`$, a real function $`v`$ on the continuation equals the compact potential exactly when it has the following property. At every point of the continuation, the extended-real value of $`v`$ equals the lower-regularized reduction of the height-$`a`$ compact obstacle and $`0\le v\le a`$.

```lean
theorem compactPotential_characterization (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n)
    (v : continuation d.domain d.bottom → ℝ) :
    (∀ z, (v z : EReal) = Internal.continuationReduction p A d z ∧ v z ∈ Icc 0 d.height) ↔
      v = compactPotential hn p hp ν Λ ν₁ A d
```

<a id="theorem-pparabolic-coefficient-paraboliccapacity-characterization-4899869f"></a>
### `PParabolic.Coefficient.parabolicCapacity_characterization`

**Audit status:** Axiom-audited; no comparator group is listed.

**Source:** [`PParabolic/Coefficient/Capacity/ParabolicCapacityCharacterization.lean`](../../PParabolic/Coefficient/Capacity/ParabolicCapacityCharacterization.lean#L26)

**Reference:** Forthcoming revision of arXiv:2610.26466, Subsection 7.1 (the Riesz-mass and supremum characterizations of the chosen real capacity, with the conventions of Definition 3.2).

**Docstring**

The selected capacity is precisely the real mass satisfying both source descriptions.

Let $`n\ge2`$ and let $`p`$ satisfy $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$. Fix the Wiener structure constants for the field $`\mathcal A`$. For a capacity datum of height $`a`$, a real number equals the selected parabolic capacity exactly when it has the following properties. The real mass satisfies the capacity graph, and its extended nonnegative value is the supremum of admissible source masses. The same value is the mass of the compact set under a Riesz measure supported there, for a real realization of the continued reduction with values in $`[0,a]`$ and zero reference data.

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

<a id="theorem-pparabolic-coefficient-existsunique-compactpotential-c87c7f31"></a>
### `PParabolic.Coefficient.existsUnique_compactPotential`

**Audit status:** Comparator group: `CoefficientCompactCapacity`; included in the release axiom audit.

**Source:** [`PParabolic/Coefficient/Capacity/ExistsUniqueCompactPotential.lean`](../../PParabolic/Coefficient/Capacity/ExistsUniqueCompactPotential.lean#L26)

**Reference:** Forthcoming revision of arXiv:2610.26466, Subsection 7.1 (existence and uniqueness of the height-bounded real compact potential, with the conventions of Definition 3.1).

**Docstring**

The compact-obstacle balayage has a unique height-bounded real representative on the ray.

Let $`n\ge2`$ and let $`p`$ satisfy $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$. Fix the Wiener structure constants for the field $`\mathcal A`$. For each capacity datum of height $`a`$, there is a unique real function $`v`$ on the continuation with the following property. At every point of the continuation, the extended-real value of $`v`$ equals the lower-regularized reduction of the height-$`a`$ compact obstacle and $`0\le v\le a`$.

```lean
theorem existsUnique_compactPotential (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n) :
    ∃! v : continuation d.domain d.bottom → ℝ,
      ∀ z, (v z : EReal) = Internal.continuationReduction p A d z ∧ v z ∈ Icc 0 d.height
```

<a id="theorem-pparabolic-coefficient-existsunique-paraboliccapacity-a1886f39"></a>
### `PParabolic.Coefficient.existsUnique_parabolicCapacity`

**Audit status:** Comparator group: `CoefficientCompactCapacity`; included in the release axiom audit.

**Source:** [`PParabolic/Coefficient/Capacity/ExistsUniqueParabolicCapacity.lean`](../../PParabolic/Coefficient/Capacity/ExistsUniqueParabolicCapacity.lean#L26)

**Reference:** Forthcoming revision of arXiv:2610.26466, Subsection 7.1 (existence and uniqueness of the real capacity given by the compact Riesz mass and by the supremum of admissible masses).

**Docstring**

The finite compact Riesz mass of the balayage is also the supremum of admissible source masses.

Let $`n\ge2`$ and let $`p`$ satisfy $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$. Fix the Wiener structure constants for the field $`\mathcal A`$. For each capacity datum of height $`a`$ there is a unique real mass with the following properties. The real mass satisfies the capacity graph, and its extended nonnegative value is the supremum of admissible source masses. The same value is the mass of the compact set under a Riesz measure supported there, for a real realization of the continued reduction with values in $`[0,a]`$ and zero reference data.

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

<a id="theorem-pparabolic-coefficient-isresolutive-a7c60762"></a>
### `PParabolic.Coefficient.isResolutive`

**Audit status:** Comparator group: `CoefficientResolutivity`; included in the release axiom audit.

**Source:** [`PParabolic/Coefficient/Resolutivity/IsResolutive.lean`](../../PParabolic/Coefficient/Resolutivity/IsResolutive.lean#L22)

**Reference:** Forthcoming revision of arXiv:2610.26466, Theorem 1.5 and Section 10 (global field).

**Docstring**

Theorem 1.5 for a supplied global representative.

Let $`n\ge1`$ and $`p\gt1`$, and suppose the field has the global resolutivity structure. On any nonempty bounded open space-time domain, every continuous real datum on the full boundary is resolutive.

```lean
theorem isResolutive (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsResolutivityStructure p ν Λ A]
    (Θ : PerronDomain n) (f : C(frontier Θ.carrier, ℝ)) :
    IsResolutive p A Θ f
```

<a id="theorem-pparabolic-coefficient-isresolutive-of-local-274818f7"></a>
### `PParabolic.Coefficient.isResolutive_of_local`

**Audit status:** Comparator group: `CoefficientResolutivity`; included in the release axiom audit.

**Source:** [`PParabolic/Coefficient/Resolutivity/IsResolutiveOfLocal.lean`](../../PParabolic/Coefficient/Resolutivity/IsResolutiveOfLocal.lean#L21)

**Reference:** Forthcoming revision of arXiv:2610.26466, Theorem 1.5 and Section 10 (extension of a field initially given on the domain).

**Docstring**

Theorem 1.5 when the field is initially given only on the open set.

Let $`n\ge1`$ and $`p\gt1`$. For any nonempty bounded open space-time domain, the local resolutivity structure on that domain suffices for every continuous real datum on its full boundary to be resolutive.

```lean
theorem isResolutive_of_local (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    (Θ : PerronDomain n) (hA : IsLocalResolutivityStructure p ν Λ Θ.carrier A)
    (f : C(frontier Θ.carrier, ℝ)) : IsResolutive p A Θ f
```

<a id="theorem-pparabolic-coefficient-wienercriterion-f9f43b7c"></a>
### `PParabolic.Coefficient.wienerCriterion`

**Audit status:** Comparator group: `CoefficientPotentialCriterion`; included in the release axiom audit.

**Source:** [`PParabolic/Coefficient/Wiener/Criterion/WienerCriterion.lean`](../../PParabolic/Coefficient/Wiener/Criterion/WienerCriterion.lean#L28)

**Reference:** Forthcoming revision of arXiv:2610.26466, Theorem 1.3 (prescribed-potential form).

**Docstring**

Theorem 1.3, prescribed-potential form.

Let $`n\ge2`$ and let $`p`$ satisfy $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$. Fix the Wiener structure constants for the field $`\mathcal A`$. Let $`\Theta`$ be a nonempty bounded open set with the origin on its boundary. The origin is regular exactly when the potential Wiener series tends to positive infinity for every positive height.

```lean
theorem wienerCriterion (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) :
    IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
      ∀ (a : ℝ) (ha : 0 < a),
        DivergesWienerSeries (potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha)
```

<a id="theorem-pparabolic-coefficient-wienercriterion-capacitydifference-f3a70292"></a>
### `PParabolic.Coefficient.wienerCriterion_capacityDifference`

**Audit status:** Comparator group: `CoefficientCapacityDifferenceCriterion`; included in the release axiom audit.

**Source:** [`PParabolic/Coefficient/Wiener/Criterion/WienerCriterionCapacityDifference.lean`](../../PParabolic/Coefficient/Wiener/Criterion/WienerCriterionCapacityDifference.lean#L28)

**Reference:** Forthcoming revision of arXiv:2610.26466, Theorem 1.3 and Remark 6.2 (capacity-difference form and reciprocal-integer height test).

**Docstring**

Theorem 1.3, capacity-difference form with the reciprocal-height criterion of Remark 6.2.

Let $`n\ge2`$ and let $`p`$ satisfy $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$. Fix the Wiener structure constants for the field $`\mathcal A`$. Let $`\Theta`$ be a nonempty bounded open set with the origin on its boundary. The origin is regular exactly when the capacity-difference Wiener series tends to positive infinity for every positive height. Equivalently, it suffices to use heights $`1/k`$ for all positive integers $`k`$.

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

<a id="theorem-pparabolic-coefficient-wienercriterion-intrinsic-280af29b"></a>
### `PParabolic.Coefficient.wienerCriterion_intrinsic`

**Audit status:** Comparator group: `CoefficientIntrinsicCriterion`; included in the release axiom audit.

**Source:** [`PParabolic/Coefficient/Wiener/Criterion/WienerCriterionIntrinsic.lean`](../../PParabolic/Coefficient/Wiener/Criterion/WienerCriterionIntrinsic.lean#L29)

**Reference:** Forthcoming revision of arXiv:2610.26466, Theorem 1.3 (intrinsic form), with the reciprocal-integer height test of Remark 5.18.

**Docstring**

Theorem 1.3, intrinsic form with constants uniform over fields, domains and heights.

Let $`n\ge2`$ and let $`p`$ satisfy $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$. For the given structure parameters there are constants $`L\gt4`$ and $`C_*\gt0`$ uniform over all fields with that structure and all domains and heights. On each nonempty bounded open domain with the origin on its boundary, the origin is regular exactly when the intrinsic Wiener series tends to positive infinity at every positive height. Equivalently, it suffices to use heights $`1/k`$ for all positive integers $`k`$.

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

## Definitions

<a id="theorem-pparabolic-coefficient-divergeswienerseries-7874cef1"></a>
### `PParabolic.Coefficient.DivergesWienerSeries`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Coefficient/Wiener/Terms/DivergesWienerSeries.lean`](../../PParabolic/Coefficient/Wiener/Terms/DivergesWienerSeries.lean#L25)

**Docstring**

Divergence to positive infinity of the real partial sums starting with paper index one.

The partial sums $`\sum_{j=1}^N f(j)`$ tend to positive infinity as $`N`$ tends to infinity.

```lean
def DivergesWienerSeries (f : {j : ℕ // 0 < j} → ℝ) : Prop
```

<a id="theorem-pparabolic-coefficient-capacitydifferencewienerterm-d914c930"></a>
### `PParabolic.Coefficient.capacityDifferenceWienerTerm`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Coefficient/Wiener/Terms/CapacityDifferenceWienerTerm.lean`](../../PParabolic/Coefficient/Wiener/Terms/CapacityDifferenceWienerTerm.lean#L29)

**Docstring**

The signed difference of the three capacities divided by height times receiving-ball volume.

At a positive index the summand adds the capacities of the prescribed compact test set and receiving slice, subtracts the capacity of their union, and divides by the height times the volume of the receiving ball.

```lean
def capacityDifferenceWienerTerm (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) : ℝ
```

<a id="theorem-pparabolic-coefficient-compactpotential-007de0ca"></a>
### `PParabolic.Coefficient.compactPotential`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Coefficient/Capacity/CompactPotential.lean`](../../PParabolic/Coefficient/Capacity/CompactPotential.lean#L26)

**Docstring**

The real compact-obstacle balayage on the full reference ray.

The real realization of the lower-regularized compact-obstacle reduction on the full reference continuation.

```lean
def compactPotential (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n) :
    continuation d.domain d.bottom → ℝ
```

<a id="theorem-pparabolic-coefficient-intrinsicwienerterm-15c83fc5"></a>
### `PParabolic.Coefficient.intrinsicWienerTerm`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Coefficient/Wiener/Terms/IntrinsicWienerTerm.lean`](../../PParabolic/Coefficient/Wiener/Terms/IntrinsicWienerTerm.lean#L27)

**Docstring**

The supremum of zero and the increments passing the strict intrinsic mass test.

For a positive index and height $`a`$, take the supremum of zero and all increments $`0\lt q\le a`$ for which the capacity of the intrinsic condenser exceeds $`C_*q`$ times its intrinsic radius to the power $`n`$. The condenser uses $`L\gt4`$ and the threshold uses $`C_*\gt0`$.

```lean
def intrinsicWienerTerm (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (L Cstar : ℝ) (hL : 4 < L) (_hC : 0 < Cstar)
    (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) : ℝ
```

<a id="theorem-pparabolic-coefficient-paraboliccapacity-9aa7590b"></a>
### `PParabolic.Coefficient.parabolicCapacity`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Coefficient/Capacity/ParabolicCapacity.lean`](../../PParabolic/Coefficient/Capacity/ParabolicCapacity.lean#L26)

**Docstring**

The finite real capacity of a smooth compact condenser at its prescribed height.

The finite real parabolic capacity of the compact set in the prescribed reference cylinder at the given positive height.

```lean
def parabolicCapacity (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n) : ℝ
```

<a id="theorem-pparabolic-coefficient-potentialwienerterm-2f503c9f"></a>
### `PParabolic.Coefficient.potentialWienerTerm`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Coefficient/Wiener/Terms/PotentialWienerTerm.lean`](../../PParabolic/Coefficient/Wiener/Terms/PotentialWienerTerm.lean#L26)

**Docstring**

The fraction of the prescribed obstacle height received at the origin.

At a positive index the summand is the compact potential of the prescribed condenser evaluated at the origin and divided by its positive obstacle height.

```lean
def potentialWienerTerm (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) : ℝ
```
