# Wiener

[Main results](../THEOREMS.md) · [Catalogue by area](README.md) · [Package overview](../OVERVIEW.md)

## Theorems

<a id="theorem-pparabolic-generalreference-exists-reception-saturation-finite-cumulative-0b9bd892"></a>
### `PParabolic.GeneralReference.exists_reception_saturation_finite_cumulative`

**Audit status:** Comparator group: `ReferenceCapacity`; included in the release axiom audit.

**Source:** [`PParabolic/Wiener/Reception/ExistsReceptionSaturationFiniteCumulative.lean`](../../PParabolic/Wiener/Reception/ExistsReceptionSaturationFiniteCumulative.lean#L41)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Lemma 4.5, Proposition 4.8 and Theorem 5.1 (finite-reference estimate).

**Docstring**

Reception, saturation, and finite-reference cumulative bounds use one choice
of test constants. All constants precede the domain and obstacle data.

For every $`n\ge2`$ and $`p`$ in the Wiener range there are common constants $`L\gt4`$, $`C_*\gt0`$, $`0\lt c_0\le1`$, $`0\lt\eta\lt1/4`$, and $`C\gt0`$, with $`L=8`$ when $`p\lt2`$, satisfying the capacitary reception estimate. For every bounded open $`\Theta\subset\mathbb R^n\times\mathbb R`$ with $`(0,0)\in\partial\Theta`$, let $`T`$ be the intrinsic data formed from $`\Theta`$, $`L`$, and $`C_*`$. Write $`\omega_j(a)`$ for the intrinsic Wiener term of $`T`$ at index $`j`$ and height $`a`$. For every $`a\gt0`$, $`H\gt a`$, and reference cylinder $`Q`$ containing $`(0,0)`$, nonsummability of this intrinsic Wiener series yields, beyond any index $`J_0`$, a nonempty finite collection of indices and positive admissible increments whose intrinsic test sets have compact union $`K\subset\Theta^c\cap\left\{t\lt0\right\}\cap\mathrm{cylinder}(Q)`$. There is an open neighborhood $`O`$ of the origin, contained in that cylinder and disjoint from $`K`$, on which the height-$`H`$ capacitary potential of $`K`$ is continuous and at least $`H-a`$. In the singular range $`p\lt2`$, for every finite block $`1\le N\le m`$ and every $`a,R_0\gt0`$, any finite-cylinder datum with this block's compact set $`K=\bigcup_{j=N}^m\bigl(\Theta^c\cap(\overline B_{R_0}\times[-4\cdot2^{-j},-2\cdot2^{-j}])\bigr)`$, height $`a`$, and containing the origin in its reference cylinder has potential there at most $`\min\left\{a,C\sum_{j=N}^m\omega_j(a)\right\}`$. In the degenerate range $`p\gt2`$, there is also an $`A\gt1`$ for which the same finite-block estimate holds for data of height $`a/A`$, with bound $`\min\left\{a/A,C\sum_{j=N}^m\omega_j(a)\right\}`$.

```lean
theorem exists_reception_saturation_finite_cumulative
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) :
    ∃ (L Cstar c₀ η C : ℝ) (hL : 4 < L) (hCstar : 0 < Cstar)
      (hLs : p.val < 2 → L = 8),
      0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧ 0 < C ∧
      -- The shared constants produce reception; it is not an input premise.
      (∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
        let s := q ^ (2-p.val) * R ^ p.val
        ∀ (K : Set (Space n × ℝ)) (hK : IsCompact K),
          K ⊆ closure (euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
        ∀ (a : ℝ) (ha : 0 < a),
        ∃ hKQ : K ⊆ spaceTimeCylinder (euclideanBall (8*L*R)) (-5*s) s,
        let d : CapacityDatum n :=
          { domain := ⟨euclideanBall (8*L*R),
              isReferenceDomain_euclideanBall (8*L*R) (by positivity)⟩
            bottom := -5*s, top := s,
            bottom_lt_top := by
              have hs : 0 < s := by dsimp [s]; positivity
              linarith
            height := a, height_pos := ha, compactSet := K,
            isCompact := hK, subset := hKQ }
        Cstar * (q*R^n) < (parabolicCapacity hn p hp d).toReal →
        (2 < p.val → ∀ x ∈ euclideanBall (L*R), ∀ t ∈ Icc (-s) (s/2),
          ∃ hz : (x,t) ∈ cylinder d.toReferenceCylinder,
            q ≤ capacitaryPotential hn p hp d ⟨(x,t), hz⟩) ∧
        (p.val < 2 → ∀ x ∈ euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
          ∃ hz : (x,t) ∈ cylinder d.toReferenceCylinder,
            c₀*q ≤ capacitaryPotential hn p hp d ⟨(x,t), hz⟩)) ∧
      -- Every reference cylinder containing zero, in both Wiener ranges.
      (∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
        (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
        let T : IntrinsicData n p := ⟨Θ, L, Cstar, hΘ, hbΘ, hzero, hL, hCstar, hLs⟩
        ∀ (a : ℝ) (ha : 0 < a) (H : ℝ) (hH : a < H),
        ∀ (Q : ReferenceCylinder n), (0 : Space n × ℝ) ∈ cylinder Q →
        ¬ Summable (intrinsicWienerTerm hn p hp T a ha) →
        ∀ J₀ : ℕ, ∃ (I : Finset ℕ) (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
          I.Nonempty ∧
          (∀ j ∈ I, J₀ ≤ j ∧
            q j ∈ PParabolic.Capacity.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j) ∧
          let K := ⋃ j ∈ I, intrinsicTestSet T j (q j) (hq j)
          ∃ (hK : IsCompact K) (hKQ : K ⊆ cylinder Q),
            K ⊆ Θᶜ ∧ K ⊆ {z : Space n × ℝ | z.2 < 0} ∧
            let d : CapacityDatum n :=
              { toReferenceCylinder := Q, height := H, compactSet := K,
                height_pos := lt_trans ha hH, isCompact := hK, subset := hKQ }
            ∃ O : Set (Space n × ℝ),
              IsOpen O ∧ (0 : Space n × ℝ) ∈ O ∧ O ⊆ cylinder Q ∧ Disjoint O K ∧
              (∀ z : cylinder Q, z.val ∈ O → H-a ≤ capacitaryPotential hn p hp d z) ∧
              ContinuousOn (capacitaryPotential hn p hp d) (Subtype.val ⁻¹' O)) ∧
      -- Singular range with finite references and no height reduction.
      (p.val < 2 →
        ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
          (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
        let T : IntrinsicData n p := ⟨Θ, L, Cstar, hΘ, hbΘ, hzero, hL, hCstar, hLs⟩
        ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
        ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
        ∀ (d : CapacityDatum n), d.height = a →
          d.compactSet = (⋃ j ∈ Finset.Icc N m,
            Θᶜ ∩ (closure (euclideanBall R₀) ×ˢ
              Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) →
        ∀ hz : (0 : Space n × ℝ) ∈ cylinder d.toReferenceCylinder,
          capacitaryPotential hn p hp d ⟨0, hz⟩ ≤
            min a (C * ∑ j ∈ Finset.Icc N m, intrinsicWienerTerm hn p hp T a ha j)) ∧
      -- Finite-reference consequence of the degenerate bound.
      (2 < p.val → ∃ A : ℝ, 1 < A ∧
        ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
          (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
        let T : IntrinsicData n p := ⟨Θ, L, Cstar, hΘ, hbΘ, hzero, hL, hCstar, hLs⟩
        ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
        ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
        ∀ (d : CapacityDatum n), d.height = a/A →
          d.compactSet = (⋃ j ∈ Finset.Icc N m,
            Θᶜ ∩ (closure (euclideanBall R₀) ×ˢ
              Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) →
        ∀ hz : (0 : Space n × ℝ) ∈ cylinder d.toReferenceCylinder,
          capacitaryPotential hn p hp d ⟨0, hz⟩ ≤
            min (a/A) (C * ∑ j ∈ Finset.Icc N m, intrinsicWienerTerm hn p hp T a ha j))
```

<a id="theorem-pparabolic-generalreference-exists-reception-wholespacecompactbalayage-le-cumulative-singular-753415e2"></a>
### `PParabolic.GeneralReference.exists_reception_wholeSpaceCompactBalayage_le_cumulative_singular`

**Audit status:** Comparator group: `WholeSpaceBalayage`; included in the release axiom audit.

**Source:** [`PParabolic/Wiener/Reception/ExistsReceptionWholeSpaceCompactBalayageLeCumulativeSingular.lean`](../../PParabolic/Wiener/Reception/ExistsReceptionWholeSpaceCompactBalayageLeCumulativeSingular.lean#L26)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Theorem 5.1, singular whole-space estimate, with Lemma 4.5.

**Docstring**

The singular cumulative upper estimate with its own reception witnesses.

Let $`n\ge2`$ and $`p`$ satisfy $`\frac{2n}{n+1}\lt p\lt2`$. There are constants $`L\gt4`$, $`C_*\gt0`$, $`0\lt c_0\le1`$, $`0\lt\eta\lt1/4`$, with $`L=8`$, and $`C\gt0`$, such that the reception estimate and the following bound hold. For each bounded open $`\Theta\subset\mathbb R^n\times\mathbb R`$ with $`(0,0)\in\partial\Theta`$, let $`T`$ be the intrinsic data formed from $`\Theta`$, $`L`$, and $`C_*`$, and let $`\omega_j(a)`$ be its intrinsic Wiener term at index $`j`$ and height $`a`$. For all $`a,R_0\gt0`$ and integers $`1\le N\le m`$, the whole-space compact balayage at the origin of $`K=\bigcup_{j=N}^m\bigl(\Theta^c\cap(\overline B_{R_0}\times[-4\cdot2^{-j},-2\cdot2^{-j}])\bigr)`$ is at most $`\min\left\{a,C\sum_{j=N}^m\omega_j(a)\right\}`$.

```lean
theorem exists_reception_wholeSpaceCompactBalayage_le_cumulative_singular
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) :
    ∃ (L Cstar c₀ η C : ℝ) (hL : 4 < L) (hCstar : 0 < Cstar)
      (hLs : p.val < 2 → L = 8),
      0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1 / 4 ∧
      CapacitaryReception hn p hp L Cstar c₀ η hL ∧ 0 < C ∧
      ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
        (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
      let T : IntrinsicData n p := ⟨Θ, L, Cstar, hΘ, hbΘ, hzero, hL, hCstar, hLs⟩
      ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
      let K := ⋃ j ∈ Finset.Icc N m,
        Θᶜ ∩ (closure (euclideanBall R₀) ×ˢ Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))
      ∃ hK : IsCompact K,
        wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha 0 ≤
          ((min a (C * ∑ j ∈ Finset.Icc N m, intrinsicWienerTerm hn p hp T a ha j) : ℝ) : EReal)
```

<a id="theorem-pparabolic-generalreference-wholespacecompactbalayage-le-cumulative-singular-b89946d5"></a>
### `PParabolic.GeneralReference.wholeSpaceCompactBalayage_le_cumulative_singular`

**Audit status:** Comparator group: `WholeSpaceBalayage`; included in the release axiom audit.

**Source:** [`PParabolic/Wiener/Reception/WholeSpaceCompactBalayageLeCumulativeSingular.lean`](../../PParabolic/Wiener/Reception/WholeSpaceCompactBalayageLeCumulativeSingular.lean#L27)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Theorem 5.1, singular whole-space estimate.

**Docstring**

The singular cumulative upper estimate at the selected reception constants.

Let $`n\ge2`$ and $`p`$ satisfy $`\frac{2n}{n+1}\lt p\lt2`$. The library fixes constants $`L=8`$ and $`C_*\gt0`$ once for each such $`n,p`$, and there is a constant $`C\gt0`$ such that the following holds. For every bounded open $`\Theta\subset\mathbb R^n\times\mathbb R`$ with $`(0,0)\in\partial\Theta`$, let $`T`$ be the intrinsic data formed from $`\Theta`$, $`L`$, and $`C_*`$, and write $`\omega_j(a)`$ for its intrinsic Wiener term at index $`j`$ and height $`a`$. For every $`a,R_0\gt0`$ and integers $`1\le N\le m`$, the whole-space compact balayage at the origin of $`K=\bigcup_{j=N}^m\bigl(\Theta^c\cap(\overline B_{R_0}\times[-4\cdot2^{-j},-2\cdot2^{-j}])\bigr)`$ is at most $`\min\left\{a,C\sum_{j=N}^m\omega_j(a)\right\}`$.

```lean
theorem wholeSpaceCompactBalayage_le_cumulative_singular
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) :
    let F := PParabolic.Internal.TierC.tc_c79_selected_frame hn p hp
    ∃ C : ℝ, 0 < C ∧
      ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
        (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
      let T : IntrinsicData n p := ⟨Θ, F.L, F.Cstar, hΘ, hbΘ, hzero,
        F.hL, F.hCstar, F.hLsing⟩
      ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
      let K := ⋃ j ∈ Finset.Icc N m,
        Θᶜ ∩ (closure (euclideanBall R₀) ×ˢ Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))
      ∃ hK : IsCompact K,
        wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha 0 ≤
          ((min a (C * ∑ j ∈ Finset.Icc N m, intrinsicWienerTerm hn p hp T a ha j) : ℝ) : EReal)
```

<a id="theorem-pparabolic-not-summable-ellipticwienerdensity-of-intrinsic-stationary-38b4cfe0"></a>
### `PParabolic.not_summable_ellipticWienerDensity_of_intrinsic_stationary`

**Audit status:** Comparator group: `StationaryCylinder`; included in the release axiom audit.

**Source:** [`PParabolic/Wiener/StationaryCylinder/NotSummableEllipticWienerDensityOfIntrinsicStationary.lean`](../../PParabolic/Wiener/StationaryCylinder/NotSummableEllipticWienerDensityOfIntrinsicStationary.lean#L35)

**Docstring**

Divergence of a stationary intrinsic series at a fixed positive height
and fixed admissible constants implies divergence of the elliptic dyadic series.

The reverse transfer uses the intrinsic Wiener terms (the forthcoming revision of arXiv:2610.26466,
`def:wiener`) and stationary-cylinder comparison (the forthcoming revision of arXiv:2610.26466,
`sec:g-rough-sec`), together with the dyadic density (the forthcoming revision of arXiv:2610.26466,
`eq:g-rough-dyadic-density`) and elliptic Wiener series (the forthcoming revision of arXiv:2610.26466,
`eq:g-rough-elliptic-sum`). It applies in particular to divergence supplied
by the criterion (the forthcoming revision of arXiv:2610.26466, `cor:intrinsic-wiener-intro`). The constants are in the range
specified in the geometric examples (the forthcoming revision of arXiv:2610.26466, `sec:g-examples`).

Let $`n\ge2`$, $`2\lt p\lt n`$, and let $`D\subset\mathbb R^n`$ be bounded and open with $`0\in\partial D`$. Fix $`L\gt4`$ and $`C_*\gt0`$, and form the intrinsic data for the stationary cylinder $`D\times(-1,1)`$. If its intrinsic Wiener series is nonsummable at some fixed height $`a\gt0`$, then the elliptic Wiener-density series is nonsummable. Its $`k`$th term is $`\bigl(\mathrm{Cap}_{p,\mathrm{ell}}(D^c\cap\overline B_{2^{-k}})/(2^{-k})^{n-p}\bigr)^{1/(p-1)}`$, where $`\mathrm{Cap}_{p,\mathrm{ell}}`$ is whole-space elliptic capacity.

```lean
theorem not_summable_ellipticWienerDensity_of_intrinsic_stationary
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (D : Set (Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (h0 : (0 : Space n) ∈ frontier D)
    (a : ℝ) (ha : 0 < a)
    (hdiv : ¬ Summable (intrinsicWienerTerm hn p (Or.inr hp)
      (stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0) a ha)) :
    ¬ Summable (Elliptic.wienerDensity p hp D hD)
```

<a id="theorem-pparabolic-not-summable-intrinsicwienerterm-stationary-of-ellipticwienerdivergence-fdd44056"></a>
### `PParabolic.not_summable_intrinsicWienerTerm_stationary_of_ellipticWienerDivergence`

**Audit status:** Comparator group: `StationaryCylinder`; included in the release axiom audit.

**Source:** [`PParabolic/Wiener/StationaryCylinder/NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence.lean`](../../PParabolic/Wiener/StationaryCylinder/NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence.lean#L30)

**Reference:** Step in the proof of [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Proposition 8.11: divergence of the intrinsic series from the elliptic Wiener divergence (8.16), taken as the hypothesis in place of elliptic regularity.

**Docstring**

Divergence of the elliptic dyadic Wiener series implies divergence of the
intrinsic Wiener series on the stationary cylinder at every positive height.

Assumes the elliptic Wiener series diverges (the forthcoming revision of arXiv:2610.26466,
`eq:g-rough-elliptic-sum`) as the premise `hdiv`; this is the geometric step
of (the forthcoming revision of arXiv:2610.26466, `prop:g-rough-divergence`). This differs from the statement of `prop:g-rough-divergence` (in the forthcoming revision of arXiv:2610.26466), whose premise is
elliptic regularity of `0`.

Let $`n\ge2`$, $`2\lt p\lt n`$, and let $`D\subset\mathbb R^n`$ be bounded and open with $`0\in\partial D`$. Fix $`L\gt4`$ and $`C_*\gt0`$. If the elliptic Wiener-density series for $`D`$ is nonsummable, then for the stationary-cylinder intrinsic data with these constants, the intrinsic Wiener series is nonsummable at every height $`a\gt0`$.

```lean
theorem not_summable_intrinsicWienerTerm_stationary_of_ellipticWienerDivergence
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (D : Set (Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (h0 : (0 : Space n) ∈ frontier D)
    (hdiv : ¬ Summable (Elliptic.wienerDensity p hp D hD)) :
    ∀ (a : ℝ) (ha : 0 < a), ¬ Summable (intrinsicWienerTerm hn p (Or.inr hp)
      (stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0) a ha)
```

<a id="theorem-pparabolic-not-summable-intrinsicwienerterm-stationary-of-elliptic-regular-8463ad8c"></a>
### `PParabolic.not_summable_intrinsicWienerTerm_stationary_of_elliptic_regular`

**Audit status:** Comparator group: `StationaryCylinder`; included in the release axiom audit.

**Source:** [`PParabolic/Wiener/StationaryCylinder/NotSummableIntrinsicWienerTermStationaryOfEllipticRegular.lean`](../../PParabolic/Wiener/StationaryCylinder/NotSummableIntrinsicWienerTermStationaryOfEllipticRegular.lean#L32)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Proposition 8.11. The proof derives the elliptic Wiener divergence (8.16) from elliptic regularity of the origin by [\[KM, Theorem 1.1, p. 138\]](../REFERENCES.md#ref-km).

**Docstring**

At an elliptically regular origin, the stationary intrinsic Wiener series
diverges for every positive height at any fixed `L > 4` and `Cstar > 0`.

Source (the forthcoming revision of arXiv:2610.26466, `prop:g-rough-divergence`), in the setting of
(the forthcoming revision of arXiv:2610.26466, `sec:g-rough-sec`), with the terms from (the forthcoming revision of arXiv:2610.26466,
`def:wiener`). The constants are in the range specified in the geometric
examples (the forthcoming revision of arXiv:2610.26466, `sec:g-examples`).

Let $`n\ge2`$, $`2\lt p\lt n`$, and let $`D\subset\mathbb R^n`$ be bounded and open with $`0\in\partial D`$. Fix $`L\gt4`$ and $`C_*\gt0`$. If $`0`$ is elliptically regular for the $`p`$-Laplace problem in $`D`$, then for the stationary-cylinder intrinsic data with these constants, the intrinsic Wiener series is nonsummable at every height $`a\gt0`$.

```lean
theorem not_summable_intrinsicWienerTerm_stationary_of_elliptic_regular
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (D : Set (Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (h0 : (0 : Space n) ∈ frontier D)
    (hreg : Elliptic.IsRegularBoundaryPoint p D hD hDb ⟨0, h0⟩) :
    ∀ (a : ℝ) (ha : 0 < a), ¬ Summable (intrinsicWienerTerm hn p (Or.inr hp)
      (stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0) a ha)
```
