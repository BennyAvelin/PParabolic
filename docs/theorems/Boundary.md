# Boundary

[Main results](../THEOREMS.md) · [Catalogue by area](README.md) · [Package overview](../OVERVIEW.md)

## Theorems

<a id="theorem-pparabolic-boundary-internal-legacy-necessity-intrinsic-wiener-criterion-ae0e5ddd"></a>
### `PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_wiener_criterion`

**Audit status:** Comparator group: `IntrinsicCriterion`; included in the release axiom audit.

**Source:** [`PParabolic/Boundary/Necessity/IntrinsicWienerCriterion.lean`](../../PParabolic/Boundary/Necessity/IntrinsicWienerCriterion.lean#L228)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Theorem 1.2 with Remark 5.18 and Lemma 4.7.

**Corresponding public theorem:** [`PParabolic.wienerCriterion_intrinsic`](Boundary.md#theorem-pparabolic-wienercriterion-intrinsic-1300852b).

Let $`n\ge2`$ and $`p\gt1`$ satisfy $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$. There are common constants $`L\gt4`$, $`C_*\gt0`$, $`0\lt c_0\le1`$, and $`0\lt\eta\lt1/4`$, with $`L=8`$ when $`p\lt2`$, for which the following reception estimate and criteria hold. If $`q,R\gt0`$, $`s=q^{2-p}R^p`$, and a compact set $`K`$ lies in $`\overline{B_R\times(-4s,-2s)}`$, then for every $`a\gt0`$ it lies in the reference cylinder of radius $`8LR`$ and time interval $`(-5s,s)`$; if its finite-cylinder capacity exceeds $`C_*qR^n`$, its capacitary potential is at least $`q`$ on $`B_{LR}\times[-s,s/2]`$ when $`p\gt2`$, and at least $`c_0q`$ on $`B_R\times[-\eta s,\eta s]`$ when $`p\lt2`$. With these same constants, for every bounded open $`\Theta\subset\mathbb R^n\times\mathbb R`$ with $`(0,0)\in\partial\Theta`$, regularity at the origin is equivalent both to divergence of the intrinsic Wiener series at every positive height and to divergence at every reciprocal positive-integer height $`a=1/k`$.

```lean
theorem _root_.PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_wiener_criterion
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val) :
    ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (hLs : p.val < 2 → L = 8),
      0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      (∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
        let s := q ^ (2-p.val) * R ^ p.val
        ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
          K ⊆ closure (PParabolic.euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
        ∀ (a : ℝ) (ha : 0 < a),
        ∃ hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L*R)) (-5*s) s,
        let cd : PParabolic.CapacityDatum n :=
          { radius := 8*L*R, bottom := -5*s, top := s, height := a, compactSet := K,
            radius_pos := by
              have _hLpos : 0 < L := by linarith
              positivity
            bottom_lt_top := by
              have hspos : 0 < s := by dsimp [s]; positivity
              linarith
            height_pos := ha, isCompact := hK, subset := hKQ }
        Cstar * (q*R^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp cd).toReal →
        (2 < p.val → ∀ x ∈ PParabolic.euclideanBall (L*R), ∀ t ∈ Icc (-s) (s/2),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩) ∧
        (p.val < 2 → ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩)) ∧
      ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ↔ (∀ (a : ℝ) (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha))) ∧ (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ↔ (∀ k : ℕ, ∀ hk : 0 < k, PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T (1/(k:ℝ)) (by positivity))))
```

<a id="theorem-pparabolic-boundary-internal-legacy-necessity-potential-wiener-criterion-ff8ad39f"></a>
### `PParabolic.Boundary.Internal.Legacy.Necessity.potential_wiener_criterion`

**Audit status:** Comparator group: `PotentialCriterion`; included in the release axiom audit.

**Source:** [`PParabolic/Boundary/Necessity/PotentialWienerCriterion.lean`](../../PParabolic/Boundary/Necessity/PotentialWienerCriterion.lean#L20)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Theorem 1.1.

**Corresponding public theorem:** [`PParabolic.wienerCriterion`](Boundary.md#theorem-pparabolic-wienercriterion-64ac8661).

Let $`n\ge2`$ and $`p\gt1`$ satisfy $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$. For every bounded open $`\Theta\subset\mathbb R^n\times\mathbb R`$ with $`(0,0)\in\partial\Theta`$, Perron regularity at $`(0,0)`$ is equivalent to divergence of the series of potential Wiener terms for every height $`a\gt0`$. Here divergence means that the nonnegative partial sums are unbounded.

```lean
theorem _root_.PParabolic.Boundary.Internal.Legacy.Necessity.potential_wiener_criterion {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val) :
    ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (_hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ↔
        ∀ (a : ℝ) (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
          (PParabolic.potentialWienerTerm p Θ hΘ a ha)
```

<a id="theorem-pparabolic-intrinsicwienercertificate-exists-86ecca71"></a>
### `PParabolic.intrinsicWienerCertificate_exists`

**Audit status:** Comparator group: `IntrinsicCriterion`; included in the release axiom audit.

**Source:** [`PParabolic/Boundary/API/IntrinsicCriterion.lean`](../../PParabolic/Boundary/API/IntrinsicCriterion.lean#L66)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Theorem 1.2 with Remark 5.18 and Lemma 4.7.

**Docstring**

The intrinsic criterion supplies a certificate uniformly over all admissible domains.

For every integer $`n\ge2`$ and every finite exponent $`p\gt1`$ with either $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, there exists an intrinsic Wiener certificate for $`(n,p)`$. Such a certificate consists of common structural and reception constants and, for every bounded open $`\Theta\subset\mathbb R^n\times\mathbb R`$ with $`(0,0)\in\partial\Theta`$, both intrinsic Wiener criteria on the same data.

```lean
theorem intrinsicWienerCertificate_exists {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) : Nonempty (IntrinsicWienerCertificate hn p hp)
```

<a id="theorem-pparabolic-wienercriterion-64ac8661"></a>
### `PParabolic.wienerCriterion`

**Audit status:** Comparator group: `PotentialCriterion`; included in the release axiom audit.

**Source:** [`PParabolic/Boundary/API/PotentialCriterion.lean`](../../PParabolic/Boundary/API/PotentialCriterion.lean#L27)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Theorem 1.1.

**Docstring**

The origin is regular exactly when the potential Wiener series fails to be summable
at every positive height.

Let $`n\ge2`$, let $`p`$ satisfy $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, and let $`\Theta\subset\mathbb R^n\times\mathbb R`$ be bounded and open with $`(0,0)\in\partial\Theta`$. For each $`a\gt0`$ and $`j=0,1,\ldots`$, put $`s_j=2^{-j}`$, $`r_j=s_j^{1/(2p)}`$, and $`K_j=\Theta^c\cap\overline{B_{r_j}\times(-4s_j,-2s_j)}`$. Let $`w_j(a)`$ be the real value at $`(0,0)`$ of the capacitary potential of $`K_j`$ at height $`a`$ in the reference cylinder $`B_{2r_j}\times(-5s_j,s_j)`$, divided by $`a`$.

Then $`(0,0)`$ is a regular boundary point of $`\Theta`$ if and only if $`\sum_{j=0}^{\infty} w_j(a)`$ diverges for every $`a\gt0`$. Regularity means that for every continuous $`f:\partial\Theta\to\mathbb R`$, the upper Perron envelope for $`f`$ converges to $`f(0,0)`$ as points in $`\Theta`$ approach $`(0,0)`$.

```lean
theorem wienerCriterion {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (_hbΘ : Bornology.IsBounded Θ)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ) :
    IsRegularBoundaryPoint p Θ ⟨0, hzero⟩ ↔
      ∀ (a : ℝ) (ha : 0 < a), ¬ Summable (potentialWienerTerm p Θ hΘ a ha)
```

<a id="theorem-pparabolic-wienercriterion-intrinsic-1300852b"></a>
### `PParabolic.wienerCriterion_intrinsic`

**Audit status:** Comparator group: `IntrinsicCriterion`; included in the release axiom audit.

**Source:** [`PParabolic/Boundary/API/IntrinsicCriterion.lean`](../../PParabolic/Boundary/API/IntrinsicCriterion.lean#L147)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Theorem 1.2.

**Docstring**

Regularity is equivalent to divergence at every positive height for this certificate.

Let $`n\ge2`$, let $`p\gt1`$ be in the Wiener range $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, and fix a certificate for $`(n,p)`$. For any bounded open $`\Theta\subset\mathbb R^n\times\mathbb R`$ with $`(0,0)\in\partial\Theta`$, form intrinsic data $`T`$ from $`\Theta`$ and the certificate's scale and threshold. The origin is regular if and only if the series of intrinsic Wiener terms for $`T`$ is nonsummable at every height $`a\gt0`$.

```lean
theorem wienerCriterion_intrinsic {n : ℕ} {hn : 2 ≤ n}
    {p : Exponent} {hp : IsWienerExponent n p} (c : IntrinsicWienerCertificate hn p hp)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ) :
    let T : IntrinsicData n p := ⟨Θ,c.L,c.Cstar,hΘ,hbΘ,hzero,c.hL,c.hC,c.singular_L⟩
    IsRegularBoundaryPoint p Θ ⟨0,hzero⟩ ↔
      ∀ (a : ℝ) (ha : 0 < a), ¬ Summable (intrinsicWienerTerm hn p hp T a ha)
```

<a id="theorem-pparabolic-wienercriterion-intrinsic-reciprocal-bedce8c1"></a>
### `PParabolic.wienerCriterion_intrinsic_reciprocal`

**Audit status:** Comparator group: `IntrinsicCriterion`; included in the release axiom audit.

**Source:** [`PParabolic/Boundary/API/IntrinsicCriterion.lean`](../../PParabolic/Boundary/API/IntrinsicCriterion.lean#L157)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Theorem 1.2 with Remark 5.18 (countable-height formulation).

**Docstring**

Regularity is equivalent to divergence at reciprocal positive integer heights.

Let $`n\ge2`$, let $`p\gt1`$ be in the Wiener range, and fix a certificate for $`(n,p)`$. For any bounded open $`\Theta\subset\mathbb R^n\times\mathbb R`$ with $`(0,0)\in\partial\Theta`$, form intrinsic data $`T`$ from $`\Theta`$ and the certificate's constants. The origin is regular if and only if the intrinsic Wiener series for $`T`$ is nonsummable at every height $`a=1/k`$ with $`k`$ a positive integer.

```lean
theorem wienerCriterion_intrinsic_reciprocal {n : ℕ} {hn : 2 ≤ n}
    {p : Exponent} {hp : IsWienerExponent n p} (c : IntrinsicWienerCertificate hn p hp)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ) :
    let T : IntrinsicData n p := ⟨Θ,c.L,c.Cstar,hΘ,hbΘ,hzero,c.hL,c.hC,c.singular_L⟩
    IsRegularBoundaryPoint p Θ ⟨0,hzero⟩ ↔
      ∀ k : ℕ, ∀ hk : 0 < k, ¬ Summable (intrinsicWienerTerm hn p hp T (1/(k:ℝ)) (by positivity))
```

<a id="theorem-pparabolic-boundary-necessity-exists-one-step-excess-estimate-with-penalized-applications-6c59a60b"></a>
### `PParabolic.Boundary.Necessity.exists_one_step_excess_estimate_with_penalized_applications`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Boundary/API/PenalizedExcessEstimate.lean`](../../PParabolic/Boundary/API/PenalizedExcessEstimate.lean#L19)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 5.12, applied to the bounded approximations of [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 3.6, as in [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 5.13 and Subsubsection 5.3.4.

**Docstring**

The boundary comparison statement with its original witnesses and hypotheses.

Let $`n\ge2`$, $`\frac{2n}{n+1}\lt p\lt2`$, and $`0\lt\theta\lt1`$. There is a constant $`C=C(n,p,\theta)\gt0`$ such that the following two estimates hold. First, on $`B_R\times(b,b+S)`$, for $`R,S\gt0`$, a nonnegative forced energy solution $`u`$ bounded above by $`H`$, with baseline level $`c\ge0`$, nonnegative integrable source $`f`$, and initial datum $`u_0\in L^2(B_R)`$ agreeing with its initial trace, satisfies the excess estimate on $`B_{\theta R}`$ at time $`b+S`$: the integral of $`(u-c_+)_+`$ is at most the integral of $`f`$ over the cylinder, where $`c_+=c+C\bigl(S^{-n/\lambda}E_0^{p/\lambda}+(S/R^p)^{1/(2-p)}\bigr)`$, $`\lambda=n(p-2)+p`$, and $`E_0=\int_{B_R}(u_0-c)_+`$. The same estimate holds for every continuous representative of the terminal trace. Second, let $`a\gt0`$, $`b\lt c`$, and let $`\psi`$ be continuous with compact support and topological support contained in $`B_R\times(b,c)`$, $`0\le\psi\le a`$, and spatial slices with one common Lipschitz constant. For every $`N\in\mathbb N`$, $`s\ge b`$, $`S\gt0`$, and level $`\ell\ge0`$, put $`H=\max(s+S,c)+1`$. On $`B_R\times(b,H)`$ there is a unique solution $`P`$ of the penalized equation with reaction $`(N+1)\max\left\{\psi-P_+,0\right\}`$, zero initial datum, and zero lateral boundary values. It has a continuous representative $`U`$ and satisfies $`0\le P\le a`$ almost everywhere. On $`[s,s+S]`$ its terminal trace satisfies the same excess estimate at time $`s+S`$, with initial excess $`E_0=\int_{B_R}(P(s)-\ell)_+`$, level $`\ell`$, and source $`(N+1)\max\left\{\psi-U_+,0\right\}`$, where $`P_+=\max\left\{P,0\right\}`$ and $`U_+=\max\left\{U,0\right\}`$.

```lean
theorem _root_.PParabolic.Boundary.Necessity.exists_one_step_excess_estimate_with_penalized_applications
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2)
    (theta : ℝ) (htheta0 : 0 < theta) (htheta1 : theta < 1) :
    ∃ C : ℝ, 0 < C ∧
      (      ∀ (R b S c H : ℝ) (_hR : 0 < R) (hS : 0 < S) (_hc : 0 ≤ c)
        (u0 : PParabolic.Space n → ℝ)
        (_hu0 : MemLp u0 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)))
        (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b (b + S))
        (zu : PParabolic.FunctionSpaces.Evolution.Time b (b + S) → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R))
        (du : PParabolic.FunctionSpaces.Evolution.Time b (b + S) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
          (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R))
        (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b (b + S) → ℝ)
        (_henergy : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p
          (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
          (show PParabolic.IsEnergyExponent n p from by
            have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
            have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
                2 * (n : ℝ) / ((n : ℝ) + 1) :=
              (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
            exact hcmp.trans hp) u zu du)
        (_hequ : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p
          (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
          (show PParabolic.IsEnergyExponent n p from by
            have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
            have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
                2 * (n : ℝ) / ((n : ℝ) + 1) :=
              (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
            exact hcmp.trans hp) f zu du)
        (_hinitial : (u (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right b hS)) : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)] u0)
        (_hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (b + S),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
            0 ≤ u.interior t x ∧ u.interior t x ≤ H)
        (_hf : Integrable f
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b + S)))
        (_hf0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b + S),
          0 ≤ f y),
        let lambda : ℝ := (n : ℝ) * (p.val - 2) + p.val
        let E0 : ℝ := ∫ x in PParabolic.euclideanBall (n := n) R, max (u0 x - c) 0
        let cplus : ℝ := c + C *
          (S ^ (-(n : ℝ) / lambda) * E0 ^ (p.val / lambda) +
            (S / R ^ p.val) ^ (1 / (2 - p.val)))
        ((∫ x in PParabolic.euclideanBall (n := n) (theta * R),
          max (u (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right b hS)) x - cplus) 0) ≤
          ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b + S)) ∧
          ∀ (g : PParabolic.Space n → ℝ), ContinuousOn g (PParabolic.euclideanBall (n := n) R) →
            ((fun x => g x) =ᵐ[
              PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
              fun x => u (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right b hS)) x) →
              (∫ x in PParabolic.euclideanBall (n := n) (theta * R),
                max (g x - cplus) 0) ≤
              ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b + S)) ∧
      (    ∀     (R : ℝ) (_hR : 0 < R) (b c a : ℝ) (_hbc : b < c) (_ha : 0 < a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hcψ : HasCompactSupport ψ)
    (_hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (_hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (Kψ : NNReal) (_hKψ : ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t))),
      ∀ (N : ℕ) (s S level : ℝ) (hbs : b ≤ s) (hS : 0 < S)
        (_hlevel : 0 ≤ level),
        let e : ℝ := s + S
        let H : ℝ := max e c + 1
        ∃ hH : b < H,
        ∃ P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b H,
        ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.ClosedTime b H → ℝ,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
            (PParabolic.Analysis.isBounded_euclideanBall R)
            (show PParabolic.IsEnergyExponent n p from by
              have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
              have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
              have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
              have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
                  2 * (n : ℝ) / ((n : ℝ) + 1) :=
                (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
              exact hcmp.trans hp) hH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ) P ∧
          (∀ Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b H,
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
              (PParabolic.Analysis.isBounded_euclideanBall R)
              (show PParabolic.IsEnergyExponent n p from by
                have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
                have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
                have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
                have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
                    2 * (n : ℝ) / ((n : ℝ) + 1) :=
                  (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
                exact hcmp.trans hp) hH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ) Q → Q=P) ∧
          Continuous U ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b H, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
            U (x,t) = P t x) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b H, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
            0 ≤ P t x ∧ P t x ≤ a) ∧
          let hse : s < e := lt_add_of_pos_right s hS
          let heH : e ≤ H := by
            dsimp [H, e]
            have : e ≤ max e c := le_max_left e c
            linarith
          let hEnd : e ≤ H := heH
          let inc : PParabolic.FunctionSpaces.Evolution.Time s e → PParabolic.FunctionSpaces.Evolution.Time b H := fun t =>
            PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hbs hEnd t
          ∃ Pwindow : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) s e,
          Pwindow = PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hbs hEnd ∧
          let F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s e → ℝ := fun y =>
            ((N+1 : ℕ) : ℝ) * max
              (ψ (y.1, (inc y.2).val) - U (y.1, PParabolic.FunctionSpaces.Evolution.Time.toClosed (inc y.2))) 0
          let lambda : ℝ := (n : ℝ) * (p.val - 2) + p.val
          let E0 : ℝ := ∫ x in PParabolic.euclideanBall (n := n) R,
            max (Pwindow (PParabolic.FunctionSpaces.Evolution.initialTime hse) x - level) 0
          let cplus : ℝ := level + C *
            (S ^ (-(n : ℝ) / lambda) * E0 ^ (p.val / lambda) +
              (S / R ^ p.val) ^ (1 / (2 - p.val)))
          (∫ x in PParabolic.euclideanBall (n := n) (theta * R),
            max (U (x, PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion hbs hEnd
              (PParabolic.FunctionSpaces.Evolution.terminalTime hse)) - cplus) 0) ≤
            ∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) s e)
```

<a id="theorem-pparabolic-capacity-sufficiency-intrinsic-wiener-term-bounds-9b81b273"></a>
### `PParabolic.Capacity.Sufficiency.intrinsic_wiener_term_bounds`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Boundary/API/IntrinsicCriterion.lean`](../../PParabolic/Boundary/API/IntrinsicCriterion.lean#L172)

**Docstring**

(manuscript, `def:wiener`): The literal supremum of zero and the genuine
intrinsic admissible increments is bounded, bounds every admissible increment
from above, vanishes at index zero, and is below every nonnegative common upper
bound for those increments.

For $`n\ge2`$, $`p`$ in the Wiener range, intrinsic data $`T`$, height $`a\gt0`$, and index $`j`$, the intrinsic Wiener term lies in $`[0,a]`$ and vanishes at $`j=0`$. It is the supremum of $`0`$ together with the admissible increments at index $`j`$: every admissible $`q`$ is at most the term, and the term is at most every nonnegative upper bound for all such $`q`$.

```lean
theorem intrinsic_wiener_term_bounds {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p) (T : PParabolic.IntrinsicData n p)
    (a : ℝ) (ha : 0 < a) (j : ℕ) :
    0 ≤ PParabolic.intrinsicWienerTerm hn p hp T a ha j ∧
      PParabolic.intrinsicWienerTerm hn p hp T a ha j ≤ a ∧
      PParabolic.intrinsicWienerTerm hn p hp T a ha 0 = 0 ∧
      (∀ q : ℝ,
        q ∈ PParabolic.Capacity.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j →
          q ≤ PParabolic.intrinsicWienerTerm hn p hp T a ha j) ∧
      (∀ M : ℝ, 0 ≤ M →
        (∀ q : ℝ,
          q ∈ PParabolic.Capacity.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j →
            q ≤ M) →
        PParabolic.intrinsicWienerTerm hn p hp T a ha j ≤ M)
```

<a id="theorem-pparabolic-intrinsicwienercertificate-criteria-on-same-witness-3dcdb800"></a>
### `PParabolic.IntrinsicWienerCertificate.criteria_on_same_witness`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Boundary/API/IntrinsicCriterion.lean`](../../PParabolic/Boundary/API/IntrinsicCriterion.lean#L124)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Theorem 1.2 and Remark 5.18 (criterion fields of the certificate).

**Docstring**

Both height tests characterize regularity for the same intrinsic data.

Fix $`n\ge2`$, $`p`$ in the Wiener range, a certificate, and a bounded open $`\Theta\subset\mathbb R^n\times\mathbb R`$ with $`(0,0)\in\partial\Theta`$. Using the intrinsic data formed from this same certificate, the origin is regular if and only if the intrinsic Wiener series is nonsummable at every positive height; it is also equivalent to nonsummability at every reciprocal positive-integer height.

```lean
theorem IntrinsicWienerCertificate.criteria_on_same_witness {n : ℕ} {hn : 2 ≤ n}
    {p : Exponent} {hp : IsWienerExponent n p} (c : IntrinsicWienerCertificate hn p hp)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ) :
    let T : IntrinsicData n p := ⟨Θ,c.L,c.Cstar,hΘ,hbΘ,hzero,c.hL,c.hC,c.singular_L⟩
    (IsRegularBoundaryPoint p Θ ⟨0,hzero⟩ ↔ ∀ (a : ℝ) (ha : 0 < a), ¬ Summable (intrinsicWienerTerm hn p hp T a ha)) ∧
    (IsRegularBoundaryPoint p Θ ⟨0,hzero⟩ ↔ ∀ k : ℕ, ∀ hk : 0 < k, ¬ Summable (intrinsicWienerTerm hn p hp T (1/(k:ℝ)) (by positivity)))
```

<a id="theorem-pparabolic-intrinsicwienercertificate-reception-on-same-witness-8c4d514f"></a>
### `PParabolic.IntrinsicWienerCertificate.reception_on_same_witness`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Boundary/API/IntrinsicCriterion.lean`](../../PParabolic/Boundary/API/IntrinsicCriterion.lean#L119)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 4.7 (reception field of the certificate).

**Docstring**

The certificate constants satisfy capacitary reception.

For $`n\ge2`$, $`p`$ in the Wiener range, and a certificate, its constants $`L,C_*,c_0,\eta`$ satisfy the following reception estimate. For every $`q,R\gt0`$, put $`s=q^{2-p}R^p`$; if a compact set $`K\subset\overline{B_R\times(-4s,-2s)}`$, then for every $`a\gt0`$ it lies in the reference cylinder $`B_{8LR}\times(-5s,s)`$, and capacity greater than $`C_*qR^n`$ implies potential at least $`q`$ on $`B_{LR}\times[-s,s/2]`$ when $`p\gt2`$ and at least $`c_0q`$ on $`B_R\times[-\eta s,\eta s]`$ when $`p\lt2`$.

```lean
theorem IntrinsicWienerCertificate.reception_on_same_witness {n : ℕ} {hn : 2 ≤ n}
    {p : Exponent} {hp : IsWienerExponent n p} (c : IntrinsicWienerCertificate hn p hp) :
    CapacitaryReception hn p hp c.L c.Cstar c.c₀ c.η c.hL
```

<a id="theorem-pparabolic-intrinsicwienercertificate-reconstruct-joint-452d6c28"></a>
### `PParabolic.IntrinsicWienerCertificate.reconstruct_joint`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Boundary/API/IntrinsicCriterion.lean`](../../PParabolic/Boundary/API/IntrinsicCriterion.lean#L134)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Theorem 1.2 with Remark 5.18 and Lemma 4.7 (certificate unpacking).

**Docstring**

Recombine reception and both criteria using the certificate constants.

Let $`n\ge2`$ and let $`p`$ satisfy $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$. Suppose an intrinsic Wiener certificate for $`(n,p)`$ is given. Then there are constants $`L\gt4`$, $`C_*\gt0`$, $`0\lt c_0\le1`$ and $`0\lt\eta\lt1/4`$, with $`L=8`$ if $`p\lt2`$, for which the capacitary reception estimate holds. For every bounded open $`\Theta\subset\mathbb R^n\times\mathbb R`$ with $`(0,0)\in\partial\Theta`$, the same constants define intrinsic data such that $`(0,0)`$ is regular if and only if the intrinsic Wiener series is nonsummable at every height $`a\gt0`$, and also if and only if it is nonsummable at every height $`1/k`$, where $`k`$ is a positive integer.

```lean
theorem IntrinsicWienerCertificate.reconstruct_joint {n : ℕ} {hn : 2 ≤ n} {p : Exponent} {hp : IsWienerExponent n p}
 (c : IntrinsicWienerCertificate hn p hp) :
 ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (hLs : p.val < 2 → L = 8),
      0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      CapacitaryReception hn p hp L Cstar c₀ η hL ∧
      ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
      let T : IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
      (IsRegularBoundaryPoint p Θ ⟨0,hzero⟩ ↔ (∀ (a : ℝ) (ha : 0 < a), ¬ Summable (intrinsicWienerTerm hn p hp T a ha))) ∧ (IsRegularBoundaryPoint p Θ ⟨0,hzero⟩ ↔ (∀ k : ℕ, ∀ hk : 0 < k, ¬ Summable (intrinsicWienerTerm hn p hp T (1/(k:ℝ)) (by positivity))))
```

<a id="theorem-pparabolic-manuscript-sodacan-exists-traditionalbarrier-9c5fb17b"></a>
### `PParabolic.Manuscript.SodaCan.exists_traditionalBarrier`

**Audit status:** Comparator group: `SodaCanBarriers`; included in the release axiom audit.

**Source:** [`PParabolic/Manuscript/SodaCan/TraditionalBarrier.lean`](../../PParabolic/Manuscript/SodaCan/TraditionalBarrier.lean#L25)

**Reference:** AP26, Theorem 1.2.

**Docstring**

Theorem 1.2 of Avelin and Parviainen.

Source arXiv:2610.06497v1, `thm:traditional-barrier`, main.tex:273-276.

For $`n\ge2`$, $`p\gt2`$, and $`l,\theta\gt0`$, there is a traditional barrier at the origin of the soda-can cusp domain.

```lean
theorem exists_traditionalBarrier {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    let Θ := Examples.cuspDomain (n := n) l θ
    ∃ h0 : (0 : Space n × ℝ) ∈ frontier Θ,
      ∃ w : Space n × ℝ → EReal, IsTraditionalBarrier p Θ ⟨0, h0⟩ w
```

<a id="theorem-pparabolic-capacitarypotential-finiteunion-saturation-5791df7b"></a>
### `PParabolic.capacitaryPotential_finiteUnion_saturation`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Boundary/API/FiniteUnionCapacitySaturation.lean`](../../PParabolic/Boundary/API/FiniteUnionCapacitySaturation.lean#L24)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Proposition 4.10, given Lemma 4.7.

**Docstring**

A finite union away from the origin has potential at least `H - a` nearby.

Let $`n\ge2`$, let $`p`$ be in the Wiener range, and suppose constants $`L,C_*,c_0,\eta`$ satisfy $`L\gt4`$, $`C_*\gt0`$, $`0\lt c_0\le1`$, $`0\lt\eta\lt1/4`$, $`L=8`$ if $`p\lt2`$, and the reception estimate. There is an integer $`m\gt0`$, with $`m\ge3`$ if $`p\gt2`$ and $`5\cdot2^{-m}\lt\eta`$ if $`p\lt2`$, such that the following holds. For every bounded open $`\Theta\subset\mathbb R^n\times\mathbb R`$ with $`(0,0)\in\partial\Theta`$, every $`0\lt a\lt H`$, and every $`D,\tau\gt0`$, if the intrinsic Wiener series at height $`a`$ is nonsummable, then beyond any prescribed index $`J_0`$ one can choose a finite strictly increasing list of indices, all at least $`J_0`$, and positive admissible increments for them, together with a nonempty initial sublist so that their intrinsic test sets have a finite compact union $`K\subset\Theta^c\cap(B_D\times(-\tau,\tau))\cap\left\{t\lt0\right\}`$. There is an open neighborhood $`O`$ of $`(0,0)`$ inside $`B_D\times(-\tau,\tau)`$, disjoint from $`K`$, on which the balayage of $`H\mathbf 1_K`$ in $`B_D\times(-\tau,\infty)`$ is continuous and at least $`H-a`$.

```lean
theorem capacitaryPotential_finiteUnion_saturation :
    ∀ {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
        (hp : IsWienerExponent n p)
        (L Cstar c₀ η : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
        (hLs : p.val < 2 → L = 8) (_hc : 0 < c₀) (_hc1 : c₀ ≤ 1)
        (hη : 0 < η) (hη4 : η < 1/4)
        (_hrec : ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
            let s := q ^ (2-p.val) * R ^ p.val
            ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
              K ⊆ closure (PParabolic.euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
            ∀ (a : ℝ) (ha : 0 < a),
            ∃ hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L*R)) (-5*s) s,
            let cd : PParabolic.CapacityDatum n :=
              { radius := 8*L*R, bottom := -5*s, top := s, height := a, compactSet := K,
                radius_pos := by
                  have _hLpos : 0 < L := by linarith
                  positivity
                bottom_lt_top := by
                  have hspos : 0 < s := by dsimp [s]; positivity
                  linarith
                height_pos := ha, isCompact := hK, subset := hKQ }
            Cstar * (q*R^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp cd).toReal →
            (2 < p.val → ∀ x ∈ PParabolic.euclideanBall (L*R), ∀ t ∈ Icc (-s) (s/2),
              ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
                (q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩) ∧
            (p.val < 2 → ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
              ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
                (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩)),
        ∃ m : ℕ, 0 < m ∧ (2 < p.val → 3 ≤ m) ∧
          (p.val < 2 → 5 * (2 : ℝ)⁻¹ ^ m < η) ∧
          ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
            (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
          let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
          ∀ (a H D τ : ℝ) (ha : 0 < a) (_hH : a < H) (_hD : 0 < D) (_hτ : 0 < τ),
          ¬ Summable (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha) →
          ∀ J₀ : ℕ, ∃ (q : ℕ → ℝ) (N : ℕ) (indices : Fin N → ℕ)
            (hq : ∀ i, 0 < q (indices i)) (nstar : ℕ),
            let data : Fin N → PParabolic.CapacityDatum n := fun i =>
              PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (indices i) (q (indices i)) (hq i)
            let K : Set (PParabolic.Space n × ℝ) := ⋃ i : Fin N, if i.val < nstar then (data i).compactSet else ∅
            StrictMono indices ∧ (∀ i, J₀ ≤ indices i ∧ q (indices i) ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha (indices i)) ∧
            1 ≤ nstar ∧ nstar ≤ N ∧ IsCompact K ∧ K ⊆ Θᶜ ∧
            K ⊆ (PParabolic.euclideanBall (n := n) D ×ˢ Ioo (-τ) τ) ∩ {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
            ∃ O : Set (PParabolic.Space n × ℝ), IsOpen O ∧ (0 : PParabolic.Space n × ℝ) ∈ O ∧
              O ⊆ PParabolic.euclideanBall (n := n) D ×ˢ Ioo (-τ) τ ∧ Disjoint O K ∧
              (∀ z ∈ O, (H-a : EReal) ≤ PParabolic.balayage p D (-τ) (K.indicator (fun _ => H)) z) ∧
              ContinuousOn (fun z => PParabolic.balayage p D (-τ) (K.indicator (fun _ => H)) z) O
```

<a id="theorem-pparabolic-isregularboundarypoint-of-intrinsicwiener-diverges-3b2738a0"></a>
### `PParabolic.isRegularBoundaryPoint_of_intrinsicWiener_diverges`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Boundary/API/DivergentIntrinsicWiener.lean`](../../PParabolic/Boundary/API/DivergentIntrinsicWiener.lean#L25)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Proposition 4.1, given Lemma 4.7. The proof uses [\[BBGP, Lemma 2.9\]](../REFERENCES.md#ref-bbgp) for pasting and [\[BBGP, Theorem 2.6\]](../REFERENCES.md#ref-bbgp) for the Perron comparison.

**Docstring**

Divergence at every height, or at reciprocal positive integers, implies regularity.

Let $`n\ge2`$, let $`p`$ be in the Wiener range, and suppose $`L\gt4`$, $`C_*\gt0`$, $`0\lt c_0\le1`$, $`0\lt\eta\lt1/4`$, and $`L=8`$ if $`p\lt2`$. Assume the reception estimate: for every $`q,R\gt0`$, with $`s=q^{2-p}R^p`$, every compact $`K\subset\overline{B_R\times(-4s,-2s)}`$ lies in the reference cylinder of radius $`8LR`$ and times $`(-5s,s)`$, and capacity greater than $`C_*qR^n`$ implies potential at least $`q`$ on $`B_{LR}\times[-s,s/2]`$ if $`p\gt2`$ and at least $`c_0q`$ on $`B_R\times[-\eta s,\eta s]`$ if $`p\lt2`$. For every bounded open $`\Theta\subset\mathbb R^n\times\mathbb R`$ with $`(0,0)\in\partial\Theta`$, nonsummability of its intrinsic Wiener series at every positive height implies regularity at the origin; nonsummability just at every height $`1/k`$, $`k\ge1`$, also implies regularity.

```lean
theorem isRegularBoundaryPoint_of_intrinsicWiener_diverges :
    ∀ {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
        (hp : IsWienerExponent n p)
        (L Cstar c₀ η : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
        (hLs : p.val < 2 → L = 8) (hc : 0 < c₀) (hc1 : c₀ ≤ 1)
        (hη : 0 < η) (hη4 : η < 1/4)
        (hrec : ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
            let s := q ^ (2-p.val) * R ^ p.val
            ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
              K ⊆ closure (PParabolic.euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
            ∀ (a : ℝ) (ha : 0 < a),
            ∃ hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L*R)) (-5*s) s,
            let cd : PParabolic.CapacityDatum n :=
              { radius := 8*L*R, bottom := -5*s, top := s, height := a, compactSet := K,
                radius_pos := by
                  have _hLpos : 0 < L := by linarith
                  positivity
                bottom_lt_top := by
                  have hspos : 0 < s := by dsimp [s]; positivity
                  linarith
                height_pos := ha, isCompact := hK, subset := hKQ }
            Cstar * (q*R^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp cd).toReal →
            (2 < p.val → ∀ x ∈ PParabolic.euclideanBall (L*R), ∀ t ∈ Icc (-s) (s/2),
              ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
                (q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩) ∧
            (p.val < 2 → ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
              ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
                (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩)),
        ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
            (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
          let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
          ((∀ (a : ℝ) (ha : 0 < a),
            ¬ Summable (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha)) → IsRegularBoundaryPoint p Θ ⟨0,hzero⟩) ∧
          ((∀ k : ℕ, ∀ hk : 0 < k,
            ¬ Summable
              (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T (1/(k:ℝ)) (by positivity))) → IsRegularBoundaryPoint p Θ ⟨0,hzero⟩)
```

<a id="theorem-pparabolic-isregularboundarypoint-stationarycylinder-of-elliptic-f2532600"></a>
### `PParabolic.isRegularBoundaryPoint_stationaryCylinder_of_elliptic`

**Audit status:** Comparator group: `StationaryCylinder`; included in the release axiom audit.

**Source:** [`PParabolic/Boundary/StationaryCylinder/IsRegularBoundaryPointStationaryCylinderOfElliptic.lean`](../../PParabolic/Boundary/StationaryCylinder/IsRegularBoundaryPointStationaryCylinderOfElliptic.lean#L30)

**Reference:** [\[BBGP, Theorem 3.9\]](../REFERENCES.md#ref-bbgp) (forward implication); as recalled in [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Remark 8.15, and also obtained in Proposition 8.14 with Theorem 1.2.

**Docstring**

Elliptic regularity at the spatial origin implies parabolic regularity at
the space–time origin of the stationary cylinder.

Source (manuscript, `sec:g-rough-sec`), the forward direction of BBGP,
Theorem 3.9 (recalled in manuscript, `rem:g-stationary-equivalence`), in the
stationary example's setting.

Let $`n\ge2`$, $`2\lt p\lt n`$, and let $`D\subset\mathbb R^n`$ be bounded and open with $`0\in\partial D`$. If $`0`$ is a regular boundary point for the elliptic $`p`$-Laplace problem in $`D`$, then $`(0,0)`$ is a regular boundary point for the parabolic problem in the stationary cylinder $`D\times(-1,1)`$.

```lean
theorem isRegularBoundaryPoint_stationaryCylinder_of_elliptic
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (h0 : (0 : Space n) ∈ frontier D)
    (hreg : Elliptic.IsRegularBoundaryPoint p D hD hDb ⟨0, h0⟩) :
    IsRegularBoundaryPoint p (D ×ˢ Ioo (-1 : ℝ) 1) ⟨0, by
      rw [frontier_prod_eq]
      exact Or.inr ⟨h0, subset_closure (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)⟩⟩
```

<a id="theorem-pparabolic-not-isregularboundarypoint-of-summable-intrinsicwiener-1d966b16"></a>
### `PParabolic.not_isRegularBoundaryPoint_of_summable_intrinsicWiener`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Boundary/API/SummableIntrinsicWiener.lean`](../../PParabolic/Boundary/API/SummableIntrinsicWiener.lean#L19)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Proposition 5.1. For the past essential lower limit, the proof uses the past-representative identity of Section 2, which cites [\[KLpoint, Theorem 5.1\]](../REFERENCES.md#ref-klpoint) for p > 2.

**Docstring**

The boundary comparison statement with its original witnesses and hypotheses.

Let $`n\ge2`$. For each $`p\gt2`$, the library fixes constants $`L(n,p)`$ and $`C_*(n,p)`$ through `upperMainGrowthScale` and `upperMainGrowthThreshold`. For each $`p`$ with $`\frac{2n}{n+1}\lt p\lt2`$, it fixes these constants through the capacitary reception theorem `exists_capacitaryReception`. For any bounded open $`\Theta\subset\mathbb R^n\times\mathbb R`$ with $`(0,0)\in\partial\Theta`$, form intrinsic data $`T`$ from $`\Theta`$ and the corresponding constants. For every $`a\gt0`$, if the intrinsic Wiener series for $`T`$ is summable, then $`(0,0)`$ is not a regular boundary point of $`\Theta`$. This applies to every $`p\gt2`$, with no upper restriction on $`p`$, and to every $`p`$ in the stated singular range.

```lean
theorem _root_.PParabolic.not_isRegularBoundaryPoint_of_summable_intrinsicWiener {n : ℕ} (hn : 2 ≤ n) :
  (∀ p : {p : PParabolic.Exponent // 2 < p.val},
    let hW := PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p
    let L := PParabolic.Boundary.Necessity.upperMainGrowthScale hn p hW
    let Cstar := PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
    ∀ (a : ℝ) (ha : 0 < a),
    Summable (fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) →
    ¬ PParabolic.IsRegularBoundaryPoint p.val T.theta ⟨((0:PParabolic.Space n),(0:ℝ)),T.zero_mem_frontier⟩) ∧
  (∀ (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2),
    let hrec := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
    let L := Classical.choose hrec
    let Cstar := Classical.choose (Classical.choose_spec hrec)
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a : ℝ) (ha : 0 < a),
    Summable (fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j) →
    ¬ PParabolic.IsRegularBoundaryPoint p T.theta ⟨((0:PParabolic.Space n),(0:ℝ)),T.zero_mem_frontier⟩)
```

<a id="theorem-pparabolic-paraboliccapacity-antitone-domain-3dd92852"></a>
### `PParabolic.parabolicCapacity_antitone_domain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Boundary/API/CapacityDomainAntitonicity.lean`](../../PParabolic/Boundary/API/CapacityDomainAntitonicity.lean#L19)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Subsection 3.1 (domain monotonicity of capacity).

**Docstring**

Capacity decreases when the reference cylinder increases.

Let $`n\ge2`$, let $`p`$ be in the Wiener range, and let $`K\subset\mathbb R^n\times\mathbb R`$ be compact and contained in $`B_{R_0}\times(b_0,c_0)`$, where $`\overline B_{R_0}\subset B_{R_1}`$, $`R_0,R_1\gt0`$, and $`b_1\lt b_0\lt c_0\lt c_1`$. For any height $`a\gt0`$, the finite-cylinder capacity of $`K`$ in the larger reference cylinder $`B_{R_1}\times(b_1,c_1)`$ is at most its capacity in $`B_{R_0}\times(b_0,c_0)`$, both as an extended real number and after taking real values. If also $`p\gt2`$, the whole-space capacity of $`K`$ at height $`a`$ is bounded above by the finite-cylinder capacity in $`B_{R_0}\times(b_0,c_0)`$, again both in the extended-real and real-valued comparisons.

```lean
theorem _root_.PParabolic.parabolicCapacity_antitone_domain {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (R₀ R₁ b₀ c₀ b₁ c₁ a : ℝ) (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (hR : closure (PParabolic.euclideanBall (n := n) R₀) ⊆ PParabolic.euclideanBall R₁)
    (hb : b₁ < b₀) (hbc : b₀ < c₀) (hc : c₀ < c₁) (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R₀) b₀ c₀) :
    let d₀ : PParabolic.CapacityDatum n := ⟨R₀,b₀,c₀,a,K,hR₀,hbc,ha,hK,hKQ⟩
    let d₁ : PParabolic.CapacityDatum n := ⟨R₁,b₁,c₁,a,K,hR₁,hb.trans (hbc.trans hc),ha,hK,
      fun _ hz => ⟨hR (subset_closure (hKQ hz).1),hb.trans (hKQ hz).2.1,(hKQ hz).2.2.trans hc⟩⟩
    PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₁ ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀ ∧
    (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₁).toReal ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀).toReal ∧
    ∀ hp2 : 2 < p.val,
      PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K a hK ha ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀ ∧
      (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K a hK ha).toReal ≤
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀).toReal
```

<a id="theorem-pparabolic-paraboliccapacity-mono-42effc1a"></a>
### `PParabolic.parabolicCapacity_mono`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Boundary/API/CapacitySetMonotonicity.lean`](../../PParabolic/Boundary/API/CapacitySetMonotonicity.lean#L19)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Subsection 3.1 (set and height monotonicity of capacity).

**Docstring**

The boundary comparison statement with its original witnesses and hypotheses.

Let $`n\ge2`$, let $`p`$ be in the Wiener range, and let $`d`$ be a finite-cylinder capacity datum. Replacing its compact set by any compact subset can only decrease the capacity. For any positive heights $`a_1\le a_2`$, keeping the other datum fixed and using height $`a_i`$ gives a capacity at $`a_1`$ at most its capacity at $`a_2`$, both in the extended-real and real-valued comparisons.

```lean
theorem _root_.PParabolic.parabolicCapacity_mono {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (d : PParabolic.CapacityDatum n) (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hsub : K ⊆ d.compactSet) :
    let dK : PParabolic.CapacityDatum n := { d with compactSet := K, isCompact := hK, subset := hsub.trans d.subset }
    PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dK ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d ∧
    ∀ (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂), a₁ ≤ a₂ →
      let dA₁ : PParabolic.CapacityDatum n := { d with height := a₁, height_pos := ha₁ }
      let dA₂ : PParabolic.CapacityDatum n := { d with height := a₂, height_pos := ha₂ }
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₁ ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₂ ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₁).toReal ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₂).toReal
```

## Definitions

<a id="theorem-pparabolic-boundary-necessity-uppermaingrowthscale-7dcc03b7"></a>
### `PParabolic.Boundary.Necessity.upperMainGrowthScale`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Boundary/Necessity/UpperMainRestoreCores.lean`](../../PParabolic/Boundary/Necessity/UpperMainRestoreCores.lean#L565)

**Docstring**

Assuming the waiting-time statement `hW`, the fixed source scale is selected
from its growth-neighborhood estimate.

Let $`n\ge2`$ and $`p\gt2`$, and assume the waiting-time statement `RemainderWaitingStatement` for this dimension and exponent. It supplies a tuple of constants for the entire set of conclusions, including a capacity threshold for reception by a reduced potential, capacity growth bounds on compact neighborhoods of intrinsic remainders, and a whole-space reduction assertion for finite families of obstacles. The growth scale is the first constant $`L\gt4`$ selected by choice from the witnesses to this statement. It sets the spatial radius $`8LR`$ of the reference cylinder $`B_{8LR}(0)\times(-5s,s)`$ and the spatial radius $`LR`$ of the reception region $`B_{LR}(0)\times[-s,s/2]`$, where $`s=q^{2-p}R^p`$ for $`q,R\gt0`$.

```lean
@[expose] def _root_.PParabolic.Boundary.Necessity.upperMainGrowthScale {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (hW : PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement hn p) : ℝ
```

<a id="theorem-pparabolic-boundary-necessity-uppermaingrowththreshold-36923bd2"></a>
### `PParabolic.Boundary.Necessity.upperMainGrowthThreshold`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Boundary/Necessity/UpperMainRestoreCores.lean`](../../PParabolic/Boundary/Necessity/UpperMainRestoreCores.lean#L571)

**Docstring**

Assuming the waiting-time statement `hW`, this is its fixed reception
threshold.

Let $`n\ge2`$ and $`p\gt2`$, and assume the waiting-time statement `RemainderWaitingStatement` for this dimension and exponent. With the first witness $`L\gt4`$ fixed by `upperMainGrowthScale`, the growth threshold is the second witness $`C_*\gt0`$ selected by choice among tuples for that same statement with first entry $`L`$. In the reception estimate, for $`q,R\gt0`$ and $`s=q^{2-p}R^p`$, for every compact $`K\subseteq\overline{B_R(0)}\times[-4s,-2s]`$ and every $`a\gt0`$, consider the capacity datum with radius $`8LR`$, times $`-5s\lt s`$, height $`a`$ and set $`K`$. If its height-$`a`$ capacity `compactCapacity` (the mass on $`K`$ of the Riesz measure of its potential on the finite cylinder $`B_{8LR}(0)\times(-5s,s)`$) exceeds $`C_*qR^n`$, then its capacitary potential is at least $`q`$ throughout $`B_{LR}(0)\times[-s,s/2]`$. That potential is the lower regularization of the reduction of $`a\mathbf 1_K`$ on $`B_{8LR}(0)\times(-5s,\infty)`$.

```lean
@[expose] def _root_.PParabolic.Boundary.Necessity.upperMainGrowthThreshold {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (hW : PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement hn p) : ℝ
```

<a id="theorem-pparabolic-intrinsicwienercertificate-6cbd431f"></a>
### `PParabolic.IntrinsicWienerCertificate`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Boundary/API/IntrinsicCriterion.lean`](../../PParabolic/Boundary/API/IntrinsicCriterion.lean#L26)

**Docstring**

Structural constants, reception, and both intrinsic Wiener criteria on a common witness.

For $`n\ge2`$ and $`p`$ satisfying $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, an intrinsic Wiener certificate is a tuple of constants $`L,C_*,c_0,\eta`$ with $`L\gt4`$, $`C_*\gt0`$, $`0\lt c_0\le1`$, $`0\lt\eta\lt1/4`$, and $`L=8`$ when $`p\lt2`$. It is defined to satisfy the uniform reception estimate: for every $`q,R\gt0`$, with $`s=q^{2-p}R^p`$, a compact set $`K\subset\overline{B_R\times(-4s,-2s)}`$ lies in the reference cylinder $`B_{8LR}\times(-5s,s)`$ for every height $`a\gt0`$, and capacity greater than $`C_*qR^n`$ makes its potential at least $`q`$ on $`B_{LR}\times[-s,s/2]`$ if $`p\gt2`$ and at least $`c_0q`$ on $`B_R\times[-\eta s,\eta s]`$ if $`p\lt2`$. The same constants also give, for every bounded open $`\Theta\subset\mathbb R^n\times\mathbb R`$ with $`(0,0)\in\partial\Theta`$, the equivalence between regularity at the origin and nonsummability of the intrinsic Wiener series at every positive height, and the corresponding equivalence at every height $`1/k`$ for positive integers $`k`$.

```lean
structure IntrinsicWienerCertificate {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) where
  /-- The spatial reception scale. -/
  L : ℝ
  /-- The capacity threshold. -/
  Cstar : ℝ
  /-- The singular reception coefficient. -/
  c₀ : ℝ
  /-- The time reception factor. -/
  η : ℝ
  /-- The reception scale exceeds four. -/
  hL : 4 < L
  /-- The capacity threshold is positive. -/
  hC : 0 < Cstar
  /-- The singular range uses spatial scale eight. -/
  singular_L : p.val < 2 → L = 8
  /-- The singular coefficient is positive. -/
  c₀_pos : 0 < c₀
  /-- The singular coefficient is at most one. -/
  c₀_le_one : c₀ ≤ 1
  /-- The time factor is positive. -/
  η_pos : 0 < η
  /-- The time factor is less than one quarter. -/
  η_lt_quarter : η < 1/4
  /-- Capacitary reception holds with these constants. -/
  reception : CapacitaryReception hn p hp L Cstar c₀ η hL
  /-- The criterion at every positive height, uniformly over admissible domains. -/
  all_heights : ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
    (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
    let T : IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,singular_L⟩
    IsRegularBoundaryPoint p Θ ⟨0,hzero⟩ ↔
      ∀ (a : ℝ) (ha : 0 < a), ¬ Summable (intrinsicWienerTerm hn p hp T a ha)
  /-- The criterion at reciprocal positive integer heights on the same data. -/
  reciprocal_heights : ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
    (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
    let T : IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,singular_L⟩
    IsRegularBoundaryPoint p Θ ⟨0,hzero⟩ ↔
      ∀ k : ℕ, ∀ hk : 0 < k, ¬ Summable (intrinsicWienerTerm hn p hp T (1/(k:ℝ)) (by positivity))
```

<a id="theorem-pparabolic-istraditionalbarrier-c5b8e6cf"></a>
### `PParabolic.IsTraditionalBarrier`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Boundary/API/IsTraditionalBarrier.lean`](../../PParabolic/Boundary/API/IsTraditionalBarrier.lean#L22)

**Docstring**

A positive superparabolic function with zero limit at the given boundary point
and strictly positive lower limit at every other boundary point.

For $`n\in\mathbb N`$, $`p\gt1`$, $`\Theta\subseteq\mathbb R^n\times\mathbb R`$, and $`\zeta\in\partial\Theta`$, an extended-real-valued function $`w`$ is a traditional barrier at $`\zeta`$ if and only if $`w`$ is $`p`$-superparabolic on $`\Theta`$, $`w(z)\gt0`$ for every $`z\in\Theta`$, and $`w(z)\to0`$ as $`z\to\zeta`$ from within $`\Theta`$. It must also satisfy $`\liminf_{\Theta\ni z\to\xi} w(z)\gt0`$ at every $`\xi\in\partial\Theta`$ with $`\xi\ne\zeta`$.

```lean
@[expose] def IsTraditionalBarrier {n : ℕ} (p : Exponent)
    (Θ : Set (Space n × ℝ)) (ζ : frontier Θ)
    (w : Space n × ℝ → EReal) : Prop
```

<a id="theorem-pparabolic-potentialwienerterm-2809267f"></a>
### `PParabolic.potentialWienerTerm`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Boundary/Necessity/PotentialWienerDefinitions/Core.lean`](../../PParabolic/Boundary/Necessity/PotentialWienerDefinitions/Core.lean#L103)

Let $`p\gt1`$, let $`\Theta\subseteq\mathbb R^n\times\mathbb R`$ be open, and fix $`a\gt0`$ and $`j\in\mathbb N`$. Set $`s_j=2^{-j}`$, $`\rho_j=s_j^{1/(2p)}`$, and $`K_j=\Theta^c\cap\overline{B_{\rho_j}(0)\times(-4s_j,-2s_j)}`$, with Euclidean spatial balls. The potential Wiener term is the value at $`(0,0)`$ of the capacitary potential of $`K_j`$ at height $`a`$ in $`B_{2\rho_j}(0)\times(-5s_j,s_j)`$, taken as a real number and divided by $`a`$.

```lean
@[expose] def _root_.PParabolic.potentialWienerTerm {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) (j : ℕ) : ℝ
```

<a id="theorem-pparabolic-stationarycylinderintrinsicdata-909384b5"></a>
### `PParabolic.stationaryCylinderIntrinsicData`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Boundary/StationaryCylinder/IntrinsicData.lean`](../../PParabolic/Boundary/StationaryCylinder/IntrinsicData.lean#L23)

**Docstring**

The intrinsic test data for the stationary cylinder `D ×ˢ Ioo (-1) 1`.

Source (manuscript, `sec:g-rough-sec`) and (manuscript, `def:wiener`),
with the degenerate parameter range specified in the geometric examples
(manuscript, `sec:g-examples`).

Let $`p\gt2`$, $`L\gt4`$, and $`C_*\gt0`$, and let $`D\subseteq\mathbb R^n`$ be bounded and open with $`0\in\partial D`$. The intrinsic data for the stationary cylinder consist of the bounded open set $`\Theta=D\times(-1,1)`$, with $`(0,0)\in\partial\Theta`$, and the prescribed scale $`L`$ and threshold $`C_*`$.

```lean
def stationaryCylinderIntrinsicData {n : ℕ} (p : Exponent) (hp : 2 < p.val)
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (D : Set (Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (h0 : (0 : Space n) ∈ frontier D) :
    IntrinsicData n p
```
