# Main results

These results cover boundary regularity, Perron resolutivity, geometric applications, and foundations for the evolutionary $`p`$-Laplace equation.

[Theorem and definition catalogue by area](theorems/README.md) · [Package overview](OVERVIEW.md) · [References](REFERENCES.md)

The **Reference** line states where the result is proved in the paper or how the paper attributes it.

## Wiener criteria

For $`n\geq 2`$ and $`p`$ in the Wiener exponent range, if the origin lies on the boundary of a bounded open space-time domain, it is regular exactly when the potential series is nonsummable at every positive height, or equivalently when the intrinsic series for a fixed certificate is nonsummable at every positive height. The intrinsic criterion also has a reciprocal-integer height test.

<a id="theorem-pparabolic-wienercriterion-64ac8661"></a>
### `PParabolic.wienerCriterion`

**Audit status:** Comparator group: `PotentialCriterion`; included in the release axiom audit.

**Source:** [`PParabolic/Boundary/API/PotentialCriterion.lean`](../PParabolic/Boundary/API/PotentialCriterion.lean#L27)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Theorem 1.1.

**Area entry:** [`PParabolic.wienerCriterion`](theorems/Boundary.md#theorem-pparabolic-wienercriterion-64ac8661)

**Docstring**

The origin is regular exactly when the potential Wiener series fails to be summable
at every positive height.

**Plain-language statement**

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

**Definitions used:** [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IsRegularBoundaryPoint`](theorems/Perron.md#theorem-pparabolic-isregularboundarypoint-e1a645d8), [`PParabolic.IsWienerExponent`](theorems/Analysis.md#theorem-pparabolic-iswienerexponent-3bf4cbda), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d), [`PParabolic.potentialWienerTerm`](theorems/Boundary.md#theorem-pparabolic-potentialwienerterm-2809267f)

<a id="theorem-pparabolic-wienercriterion-intrinsic-1300852b"></a>
### `PParabolic.wienerCriterion_intrinsic`

**Audit status:** Comparator group: `IntrinsicCriterion`; included in the release axiom audit.

**Source:** [`PParabolic/Boundary/API/IntrinsicCriterion.lean`](../PParabolic/Boundary/API/IntrinsicCriterion.lean#L147)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Theorem 1.2.

**Area entry:** [`PParabolic.wienerCriterion_intrinsic`](theorems/Boundary.md#theorem-pparabolic-wienercriterion-intrinsic-1300852b)

**Docstring**

Regularity is equivalent to divergence at every positive height for this certificate.

**Plain-language statement**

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

**Definitions used:** [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IntrinsicData`](theorems/Equation.md#theorem-pparabolic-intrinsicdata-83889b90), [`PParabolic.IntrinsicWienerCertificate`](theorems/Boundary.md#theorem-pparabolic-intrinsicwienercertificate-6cbd431f), [`PParabolic.IsRegularBoundaryPoint`](theorems/Perron.md#theorem-pparabolic-isregularboundarypoint-e1a645d8), [`PParabolic.IsWienerExponent`](theorems/Analysis.md#theorem-pparabolic-iswienerexponent-3bf4cbda), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d), [`PParabolic.intrinsicWienerTerm`](theorems/Capacity.md#theorem-pparabolic-intrinsicwienerterm-f949470c)

<a id="theorem-pparabolic-wienercriterion-intrinsic-reciprocal-bedce8c1"></a>
### `PParabolic.wienerCriterion_intrinsic_reciprocal`

**Audit status:** Comparator group: `IntrinsicCriterion`; included in the release axiom audit.

**Source:** [`PParabolic/Boundary/API/IntrinsicCriterion.lean`](../PParabolic/Boundary/API/IntrinsicCriterion.lean#L157)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Theorem 1.2 with Remark 5.18 (countable-height formulation).

**Area entry:** [`PParabolic.wienerCriterion_intrinsic_reciprocal`](theorems/Boundary.md#theorem-pparabolic-wienercriterion-intrinsic-reciprocal-bedce8c1)

**Docstring**

Regularity is equivalent to divergence at reciprocal positive integer heights.

**Plain-language statement**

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

**Definitions used:** [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IntrinsicData`](theorems/Equation.md#theorem-pparabolic-intrinsicdata-83889b90), [`PParabolic.IntrinsicWienerCertificate`](theorems/Boundary.md#theorem-pparabolic-intrinsicwienercertificate-6cbd431f), [`PParabolic.IsRegularBoundaryPoint`](theorems/Perron.md#theorem-pparabolic-isregularboundarypoint-e1a645d8), [`PParabolic.IsWienerExponent`](theorems/Analysis.md#theorem-pparabolic-iswienerexponent-3bf4cbda), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d), [`PParabolic.intrinsicWienerTerm`](theorems/Capacity.md#theorem-pparabolic-intrinsicwienerterm-f949470c)

<a id="theorem-pparabolic-intrinsicwienercertificate-exists-86ecca71"></a>
### `PParabolic.intrinsicWienerCertificate_exists`

**Audit status:** Comparator group: `IntrinsicCriterion`; included in the release axiom audit.

**Source:** [`PParabolic/Boundary/API/IntrinsicCriterion.lean`](../PParabolic/Boundary/API/IntrinsicCriterion.lean#L66)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Theorem 1.2 with Remark 5.18 and Lemma 4.7.

**Area entry:** [`PParabolic.intrinsicWienerCertificate_exists`](theorems/Boundary.md#theorem-pparabolic-intrinsicwienercertificate-exists-86ecca71)

**Docstring**

The intrinsic criterion supplies a certificate uniformly over all admissible domains.

**Plain-language statement**

For every integer $`n\ge2`$ and every finite exponent $`p\gt1`$ with either $`\frac{2n}{n+1}\lt p\lt2`$ or $`p\gt2`$, there exists an intrinsic Wiener certificate for $`(n,p)`$. Such a certificate consists of common structural and reception constants and, for every bounded open $`\Theta\subset\mathbb R^n\times\mathbb R`$ with $`(0,0)\in\partial\Theta`$, both intrinsic Wiener criteria on the same data.

```lean
theorem intrinsicWienerCertificate_exists {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) : Nonempty (IntrinsicWienerCertificate hn p hp)
```

**Definitions used:** [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IntrinsicWienerCertificate`](theorems/Boundary.md#theorem-pparabolic-intrinsicwienercertificate-6cbd431f), [`PParabolic.IsWienerExponent`](theorems/Analysis.md#theorem-pparabolic-iswienerexponent-3bf4cbda)

## Perron resolutivity

For $`n\geq 1`$ and $`p\gt 1`$, the upper and lower Perron envelopes of continuous boundary data agree throughout a nonempty bounded open space-time domain.

<a id="theorem-pparabolic-isresolutive-c68f01e4"></a>
### `PParabolic.isResolutive`

**Audit status:** Axiom-audited; no comparator group is listed.

**Source:** [`PParabolic/Perron/API/Resolutivity.lean`](../PParabolic/Perron/API/Resolutivity.lean#L21)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Theorem 1.4.

**Area entry:** [`PParabolic.isResolutive`](theorems/Perron.md#theorem-pparabolic-isresolutive-c68f01e4)

**Docstring**

Every continuous boundary datum on a nonempty bounded open set is resolutive.

**Plain-language statement**

Let $`n\ge1`$, $`p\gt1`$, and $`\Theta\subset\mathbb R^n\times\mathbb R`$ nonempty, open and bounded. Every $`f\in C(\partial\Theta;\mathbb R)`$ is resolutive: its lower and upper Perron envelopes agree at every point of $`\Theta`$.

```lean
theorem isResolutive {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (Θ : Set (Space n × ℝ)) (hne : Θ.Nonempty) (hΘ : IsOpen Θ)
    (hb : Bornology.IsBounded Θ) (f : C(frontier Θ, ℝ)) :
    IsResolutive p Θ f
```

**Definitions used:** [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IsResolutive`](theorems/Analysis.md#theorem-pparabolic-isresolutive-7b4d4455), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d)

## Geometric applications

These results give regularity tests at the origin for exterior cones, Lipschitz graphs, cusps, and tubes, as well as regularity on an initial bottom. The power-domain and critical Lipschitz examples distinguish the singular and degenerate ranges.

<a id="theorem-pparabolic-examples-exteriorcone-regular-849066b8"></a>
### `PParabolic.Examples.exteriorCone_regular`

**Audit status:** Axiom-audited; no comparator group is listed.

**Source:** [`PParabolic/Examples/API/ExteriorCone.lean`](../PParabolic/Examples/API/ExteriorCone.lean#L26)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Remark 8.2 with Theorem 1.2, exterior-cone case. The paper cites [\[BBGP, Lemma 3.10, Theorem 3.9 and Proposition 5.3\]](REFERENCES.md#ref-bbgp) jointly for the examples in the remark.

**Area entry:** [`PParabolic.Examples.exteriorCone_regular`](theorems/Examples.md#theorem-pparabolic-examples-exteriorcone-regular-849066b8)

**Docstring**

An exterior circular cone makes the origin regular for the associated cylinder.

**Plain-language statement**

Let $`n\ge2`$ and let $`p`$ lie in the Wiener range $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$, with $`p\lt n`$ whenever $`p\gt 2`$. Suppose $`D\subset\mathbb R^n`$ is open and bounded, $`0\in\partial D`$, and for some unit vector $`e`$, $`r_0\gt 0`$, and $`0\lt \alpha\le\pi/2`$, every $`x`$ with $`|x|\lt r_0`$ and $`\cos(\alpha)|x|\le\langle x,e\rangle`$ lies outside $`D`$. Set $`\Theta=D\times(-1,1)`$. Every $`\zeta\in\partial\Theta`$ representing the origin is a regular boundary point for the $`p`$-parabolic Perron problem.

```lean
theorem exteriorCone_regular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n)
    (D : Set (Space n)) (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    (hD0 : (0 : Space n) ∈ frontier D)
    (e : Space n) (he : spatialLength e = 1) (α r₀ : ℝ) (hα : 0 < α) (hα2 : α ≤ Real.pi / 2)
    (hr₀ : 0 < r₀)
    (hcone : ∀ x : Space n, spatialLength x < r₀ →
      Real.cos α * spatialLength x ≤ ∑ i, x i * e i → x ∉ D) :
    let Θ : Set (Space n × ℝ) := exteriorConeCylinder D
    ∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 → IsRegularBoundaryPoint p Θ ζ
```

**Definitions used:** [`PParabolic.Examples.exteriorConeCylinder`](theorems/Examples.md#theorem-pparabolic-examples-exteriorconecylinder-e32ca4bc), [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IsRegularBoundaryPoint`](theorems/Perron.md#theorem-pparabolic-isregularboundarypoint-e1a645d8), [`PParabolic.IsWienerExponent`](theorems/Analysis.md#theorem-pparabolic-iswienerexponent-3bf4cbda), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d), [`PParabolic.spatialLength`](theorems/Analysis.md#theorem-pparabolic-spatiallength-c3f8dc9d)

<a id="theorem-pparabolic-examples-lipschitzgraph-regular-degenerate-70d71f90"></a>
### `PParabolic.Examples.lipschitzGraph_regular_degenerate`

**Audit status:** Axiom-audited; no comparator group is listed.

**Source:** [`PParabolic/Examples/API/LipschitzGraph.lean`](../PParabolic/Examples/API/LipschitzGraph.lean#L26)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Proposition 8.8(i) with Theorem 1.2.

**Area entry:** [`PParabolic.Examples.lipschitzGraph_regular_degenerate`](theorems/Examples.md#theorem-pparabolic-examples-lipschitzgraph-regular-degenerate-70d71f90)

**Docstring**

A local Lipschitz graph with time exponent strictly above `1 / p` has a regular origin
in the degenerate range.

**Plain-language statement**

Let $`n\ge2`$ and $`2\lt p\lt n`$. Let $`\Theta\subset\mathbb R^n\times\mathbb R`$ be open and bounded with $`(0,0)\in\partial\Theta`$, and let $`O:\mathbb R^n\to\mathbb R^n`$ be a linear isometry preserving Euclidean length. Let $`\rho,T\gt0`$, $`M\ge0`$, and $`1/p\lt\gamma\le1`$. Suppose $`f:\mathbb R^{n-1}\times\mathbb R\to\mathbb R`$ satisfies $`f(0,0)=0`$ and obeys $`|f(x',t)-f(y',\tau)|\le M(|x'-y'|+|t-\tau|^\gamma)`$ whenever $`|x'|,|y'|\lt\rho`$ and $`|t|,|\tau|\lt T`$. Assume separately that for every $`x\in\mathbb R^n`$ and $`t\in\mathbb R`$ with $`|x|\lt\rho`$ and $`|t|\lt T`$, $`(Ox,t)\in\Theta`$ if and only if $`f(x',t)\lt x_n`$, where $`x'=(x_1,\dots,x_{n-1})`$. Then the origin is a regular boundary point of $`\Theta`$.

```lean
theorem lipschitzGraph_regular_degenerate {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n)
    (Θ : Set (Space n × ℝ)) (hΘo : IsOpen Θ) (hΘb : Bornology.IsBounded Θ)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ)
    (O : Space n ≃ₗ[ℝ] Space n) (hO : ∀ x, spatialLength (O x) = spatialLength x)
    (ρ T M γ : ℝ) (hρ : 0 < ρ) (hT : 0 < T) (hM : 0 ≤ M) (hγ : 1 / p.val < γ) (hγ1 : γ ≤ 1)
    (f : Space (n - 1) → ℝ → ℝ) (hf0 : f 0 0 = 0)
    (hfmod : ∀ x' y' : Space (n - 1), ∀ t τ : ℝ, spatialLength x' < ρ → spatialLength y' < ρ →
      |t| < T → |τ| < T → |f x' t - f y' τ| ≤ M * (spatialLength (x' - y') + |t - τ| ^ γ))
    (hgraph : ∀ (x : Space n) (t : ℝ), spatialLength x < ρ → |t| < T →
      ((O x, t) ∈ Θ ↔ f (fun i => x (Fin.castLE (Nat.sub_le n 1) i)) t < x ⟨n - 1, by omega⟩)) :
    IsRegularBoundaryPoint p Θ ⟨0, hzero⟩
```

**Definitions used:** [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IsRegularBoundaryPoint`](theorems/Perron.md#theorem-pparabolic-isregularboundarypoint-e1a645d8), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d), [`PParabolic.spatialLength`](theorems/Analysis.md#theorem-pparabolic-spatiallength-c3f8dc9d)

<a id="theorem-pparabolic-examples-lipschitzgraph-regular-singular-08c71b6b"></a>
### `PParabolic.Examples.lipschitzGraph_regular_singular`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/LipschitzGraph.lean`](../PParabolic/Examples/API/LipschitzGraph.lean#L43)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Proposition 8.10 with Theorem 1.2.

**Area entry:** [`PParabolic.Examples.lipschitzGraph_regular_singular`](theorems/Examples.md#theorem-pparabolic-examples-lipschitzgraph-regular-singular-08c71b6b)

**Docstring**

A local Lipschitz graph with time exponent at least `1 / p` has a regular origin
in the singular Wiener range.

**Plain-language statement**

Let $`n\ge2`$ and $`2n/(n+1)\lt p\lt2`$. Let $`\Theta\subset\mathbb R^n\times\mathbb R`$ be open and bounded with $`(0,0)\in\partial\Theta`$, and let $`O:\mathbb R^n\to\mathbb R^n`$ be a linear isometry preserving Euclidean length. Let $`\rho,T\gt0`$, $`M\ge0`$, and $`1/p\le\gamma\le1`$. Suppose $`f:\mathbb R^{n-1}\times\mathbb R\to\mathbb R`$ satisfies $`f(0,0)=0`$ and obeys $`|f(x',t)-f(y',\tau)|\le M(|x'-y'|+|t-\tau|^\gamma)`$ whenever $`|x'|,|y'|\lt\rho`$ and $`|t|,|\tau|\lt T`$. Assume separately that for every $`x\in\mathbb R^n`$ and $`t\in\mathbb R`$ with $`|x|\lt\rho`$ and $`|t|\lt T`$, $`(Ox,t)\in\Theta`$ if and only if $`f(x',t)\lt x_n`$, where $`x'=(x_1,\dots,x_{n-1})`$. Then the origin is a regular boundary point of $`\Theta`$.

```lean
theorem lipschitzGraph_regular_singular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (Θ : Set (Space n × ℝ)) (hΘo : IsOpen Θ) (hΘb : Bornology.IsBounded Θ)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ)
    (O : Space n ≃ₗ[ℝ] Space n) (hO : ∀ x, spatialLength (O x) = spatialLength x)
    (ρ T M γ : ℝ) (hρ : 0 < ρ) (hT : 0 < T) (hM : 0 ≤ M) (hγ : 1 / p.val ≤ γ) (hγ1 : γ ≤ 1)
    (f : Space (n - 1) → ℝ → ℝ) (hf0 : f 0 0 = 0)
    (hfmod : ∀ x' y' : Space (n - 1), ∀ t τ : ℝ, spatialLength x' < ρ → spatialLength y' < ρ →
      |t| < T → |τ| < T → |f x' t - f y' τ| ≤ M * (spatialLength (x' - y') + |t - τ| ^ γ))
    (hgraph : ∀ (x : Space n) (t : ℝ), spatialLength x < ρ → |t| < T →
      ((O x, t) ∈ Θ ↔ f (fun i => x (Fin.castLE (Nat.sub_le n 1) i)) t < x ⟨n - 1, by omega⟩)) :
    IsRegularBoundaryPoint p Θ ⟨0, hzero⟩
```

**Definitions used:** [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IsRegularBoundaryPoint`](theorems/Perron.md#theorem-pparabolic-isregularboundarypoint-e1a645d8), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d), [`PParabolic.spatialLength`](theorems/Analysis.md#theorem-pparabolic-spatiallength-c3f8dc9d)

<a id="theorem-pparabolic-examples-powerdomain-regular-iff-degenerate-7902545b"></a>
### `PParabolic.Examples.powerDomain_regular_iff_degenerate`

**Audit status:** Axiom-audited; no comparator group is listed.

**Source:** [`PParabolic/Examples/API/PowerDomain.lean`](../PParabolic/Examples/API/PowerDomain.lean#L51)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Table 1, degenerate row, by Proposition 8.5 with Theorem 1.2; earlier [\[BBG, Theorem 1.1(a)\]](REFERENCES.md#ref-bbg).

**Area entry:** [`PParabolic.Examples.powerDomain_regular_iff_degenerate`](theorems/Examples.md#theorem-pparabolic-examples-powerdomain-regular-iff-degenerate-7902545b)

**Docstring**

The origin of a degenerate power domain is regular exactly above the critical exponent.

**Plain-language statement**

Let $`n\ge2`$ and $`2\lt p\lt n`$, and take $`C,\beta\gt 0`$. For $`\Theta=\{(x,t): -1\lt t\lt 0,\ |x|\lt C(-t)^\beta\}`$, every boundary point representing the origin is regular if and only if $`1/p\lt \beta`$.

```lean
theorem powerDomain_regular_iff_degenerate {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (C β : ℝ) (hC : 0 < C) (hβ : 0 < β) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.powerDomain (n := n) C β)
    ∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 →
        (IsRegularBoundaryPoint p Θ ζ ↔ 1 / p.val < β)
```

**Definitions used:** [`PParabolic.Examples.powerDomain`](theorems/Examples.md#theorem-pparabolic-examples-powerdomain-81ff5dca), [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IsRegularBoundaryPoint`](theorems/Perron.md#theorem-pparabolic-isregularboundarypoint-e1a645d8), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d)

<a id="theorem-pparabolic-examples-powerdomain-regular-iff-singular-7b1273b7"></a>
### `PParabolic.Examples.powerDomain_regular_iff_singular`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/PowerDomain.lean`](../PParabolic/Examples/API/PowerDomain.lean#L87)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Proposition 8.4, regularity conclusion, with Theorem 1.2; earlier [\[BBG, Theorem 1.1(c)\]](REFERENCES.md#ref-bbg) away from the critical exponent.

**Area entry:** [`PParabolic.Examples.powerDomain_regular_iff_singular`](theorems/Examples.md#theorem-pparabolic-examples-powerdomain-regular-iff-singular-7b1273b7)

**Docstring**

The origin of a singular power domain is regular exactly at or above the critical exponent.

**Plain-language statement**

Let $`n\ge2`$, $`2n/(n+1)\lt p\lt 2`$, and $`C,\beta\gt 0`$. For $`\Theta=\{(x,t):-1\lt t\lt 0,\ |x|\lt C(-t)^\beta\}`$, every boundary point representing the origin is regular if and only if $`1/p\le\beta`$.

```lean
theorem powerDomain_regular_iff_singular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (C β : ℝ) (hC : 0 < C)
    (hβ : 0 < β) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.powerDomain (n := n) C β)
    ∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 →
        (IsRegularBoundaryPoint p Θ ζ ↔ 1 / p.val ≤ β)
```

**Definitions used:** [`PParabolic.Examples.powerDomain`](theorems/Examples.md#theorem-pparabolic-examples-powerdomain-81ff5dca), [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IsRegularBoundaryPoint`](theorems/Perron.md#theorem-pparabolic-isregularboundarypoint-e1a645d8), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d)

<a id="theorem-pparabolic-examples-cuspdomain-regular-iff-4e818f08"></a>
### `PParabolic.Examples.cuspDomain_regular_iff`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/Cusp.lean`](../PParabolic/Examples/API/Cusp.lean#L49)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Proposition 8.11, regularity conclusion; earlier [\[AP26, Theorem 1.1 and Theorems 3.1 and 4.1\]](REFERENCES.md#ref-ap26).

**Area entry:** [`PParabolic.Examples.cuspDomain_regular_iff`](theorems/Examples.md#theorem-pparabolic-examples-cuspdomain-regular-iff-4e818f08)

**Docstring**

The origin of the cusp domain is regular exactly when its spatial exponent is at least `p`.

**Plain-language statement**

Let $`n\ge2`$, $`2\lt p\lt n`$, and $`l,\theta\gt 0`$. Set $`\Theta=\{(x,t):0\lt -t\lt \theta|x|^l\lt \theta\}`$. Every boundary point of $`\Theta`$ representing the origin is regular if and only if $`p\le l`$.

```lean
theorem cuspDomain_regular_iff {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.cuspDomain (n := n) l θ)
    ∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 → (IsRegularBoundaryPoint p Θ ζ ↔ p.val ≤ l)
```

**Definitions used:** [`PParabolic.Examples.cuspDomain`](theorems/Examples.md#theorem-pparabolic-examples-cuspdomain-52524d54), [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IsRegularBoundaryPoint`](theorems/Perron.md#theorem-pparabolic-isregularboundarypoint-e1a645d8), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d)

<a id="theorem-pparabolic-examples-logtube-regular-43c66047"></a>
### `PParabolic.Examples.logTube_regular`

**Audit status:** Axiom-audited; no comparator group is listed.

**Source:** [`PParabolic/Examples/API/LogTube.lean`](../PParabolic/Examples/API/LogTube.lean#L26)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Remark 8.7, logarithmic-radius case, with Theorem 1.2; earlier [\[BBG, Theorem 6.1\]](REFERENCES.md#ref-bbg) (p > 2).

**Area entry:** [`PParabolic.Examples.logTube_regular`](theorems/Examples.md#theorem-pparabolic-examples-logtube-regular-43c66047)

**Docstring**

The logarithmically shrinking tube is regular at the origin.

**Plain-language statement**

Let $`n\ge2`$, let $`p`$ lie in the Wiener range $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$, and require $`p\lt n`$ if $`p\gt 2`$. For $`\gamma\gt 0`$, define $`\Theta=\{(x,t): -1\lt t\lt 0,\ |x|\lt (-t)^{1/p}[\log(e/(-t))]^{-\gamma}\}`$. Every boundary point of $`\Theta`$ representing the origin is regular for the $`p`$-parabolic Perron problem.

```lean
theorem logTube_regular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) (γ : ℝ) (hγ : 0 < γ) :
    let Θ : Set (Space n × ℝ) :=
      logarithmicTubeDomain (n := n) p γ
    ∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 → IsRegularBoundaryPoint p Θ ζ
```

**Definitions used:** [`PParabolic.Examples.logarithmicTubeDomain`](theorems/Examples.md#theorem-pparabolic-examples-logarithmictubedomain-75702f25), [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IsRegularBoundaryPoint`](theorems/Perron.md#theorem-pparabolic-isregularboundarypoint-e1a645d8), [`PParabolic.IsWienerExponent`](theorems/Analysis.md#theorem-pparabolic-iswienerexponent-3bf4cbda), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d)

<a id="theorem-pparabolic-examples-initialbottom-regular-b15c42cf"></a>
### `PParabolic.Examples.initialBottom_regular`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/InitialBottom.lean`](../PParabolic/Examples/API/InitialBottom.lean#L26)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Remark 8.2 with Theorem 1.2, initial-boundary case. The paper cites [\[BBGP, Lemma 3.10, Theorem 3.9 and Proposition 5.3\]](REFERENCES.md#ref-bbgp) jointly for the examples in the remark.

**Area entry:** [`PParabolic.Examples.initialBottom_regular`](theorems/Examples.md#theorem-pparabolic-examples-initialbottom-regular-b15c42cf)

**Docstring**

The initial bottom cylinder is regular at the origin.

**Plain-language statement**

Let $`n\ge2`$, let $`p`$ lie in the Wiener range $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$, and require $`p\lt n`$ if $`p\gt 2`$. For the initial-bottom cylinder $`\Theta=\{(x,t):|x|\lt 1,\ 0\lt t\lt 1\}`$, every boundary point representing the origin is regular for the $`p`$-parabolic Perron problem.

```lean
theorem initialBottom_regular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) :
    let Θ : Set (Space n × ℝ) := initialBottomCylinder (n := n)
    ∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 → IsRegularBoundaryPoint p Θ ζ
```

**Definitions used:** [`PParabolic.Examples.initialBottomCylinder`](theorems/Examples.md#theorem-pparabolic-examples-initialbottomcylinder-efdda257), [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IsRegularBoundaryPoint`](theorems/Perron.md#theorem-pparabolic-isregularboundarypoint-e1a645d8), [`PParabolic.IsWienerExponent`](theorems/Analysis.md#theorem-pparabolic-iswienerexponent-3bf4cbda), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d)

<a id="theorem-pparabolic-examples-smalltube-regular-degenerate-924077c7"></a>
### `PParabolic.Examples.smallTube_regular_degenerate`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/SmallTube.lean`](../PParabolic/Examples/API/SmallTube.lean#L25)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Remark 8.7 with Theorem 1.2, degenerate small-radius case; earlier [\[BBG, Theorem 6.1\]](REFERENCES.md#ref-bbg).

**Area entry:** [`PParabolic.Examples.smallTube_regular_degenerate`](theorems/Examples.md#theorem-pparabolic-examples-smalltube-regular-degenerate-924077c7)

**Docstring**

A bounded tube whose radius is below the intrinsic scale is regular at the origin.

**Plain-language statement**

Let $`n\ge2`$ and $`2\lt p\lt n`$. Let $`\zeta:\mathbb R\to\mathbb R`$ be positive and continuous on $`(-1,0)`$, with $`\zeta(t)/(-t)^{1/p}\to0`$ as $`t\to0^-`$, and suppose $`\Theta=\{(x,t):-1\lt t\lt 0,\ |x|\lt \zeta(t)\}`$ is bounded. Every boundary point of $`\Theta`$ representing the origin is regular for the $`p`$-parabolic Perron problem.

```lean
theorem smallTube_regular_degenerate {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (ζ : ℝ → ℝ)
    (hζpos : ∀ t ∈ Set.Ioo (-1 : ℝ) 0, 0 < ζ t) (hζc : ContinuousOn ζ (Set.Ioo (-1) 0))
    (hζo : Tendsto (fun t => ζ t / (-t) ^ (1 / p.val)) (𝓝[<] 0) (𝓝 0))
    (hb : Bornology.IsBounded (smallTubeDomain (n := n) ζ)) :
    let Θ : Set (Space n × ℝ) := smallTubeDomain (n := n) ζ
    ∀ z : frontier Θ, (z : Space n × ℝ) = 0 → IsRegularBoundaryPoint p Θ z
```

**Definitions used:** [`PParabolic.Examples.smallTubeDomain`](theorems/Examples.md#theorem-pparabolic-examples-smalltubedomain-84144d3c), [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IsRegularBoundaryPoint`](theorems/Perron.md#theorem-pparabolic-isregularboundarypoint-e1a645d8), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d)

<a id="theorem-pparabolic-examples-lipschitzcriticaldomain-not-regular-7f60f995"></a>
### `PParabolic.Examples.lipschitzCriticalDomain_not_regular`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/CriticalDomain.lean`](../PParabolic/Examples/API/CriticalDomain.lean#L51)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Proposition 8.9, irregularity conclusion, with Theorem 1.2.

**Area entry:** [`PParabolic.Examples.lipschitzCriticalDomain_not_regular`](theorems/Examples.md#theorem-pparabolic-examples-lipschitzcriticaldomain-not-regular-7f60f995)

**Docstring**

The origin is irregular for the critical Lipschitz domain in the degenerate range.

**Plain-language statement**

Let $`n\ge2`$, $`2\lt p\lt n`$, and $`M\gt 0`$, and set $`\Theta=\{(x,t):|x|\lt 1,\ -1\lt t\lt 1,\ -M|t|^{1/p}\lt x_n\}`$. Every $`\zeta\in\partial\Theta`$ representing the origin is not a regular boundary point for the $`p`$-parabolic Perron problem.

```lean
theorem lipschitzCriticalDomain_not_regular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (M : ℝ) (hM : 0 < M) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.lipschitzCriticalDomain hn p M)
    (∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 → ¬ IsRegularBoundaryPoint p Θ ζ)
```

**Definitions used:** [`PParabolic.Examples.lipschitzCriticalDomain`](theorems/Examples.md#theorem-pparabolic-examples-lipschitzcriticaldomain-a35f9e53), [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IsRegularBoundaryPoint`](theorems/Perron.md#theorem-pparabolic-isregularboundarypoint-e1a645d8), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d)

<a id="theorem-pparabolic-examples-lipschitzcriticaldomain-regular-singular-609409e1"></a>
### `PParabolic.Examples.lipschitzCriticalDomain_regular_singular`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/CriticalDomain.lean`](../PParabolic/Examples/API/CriticalDomain.lean#L111)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Proposition 8.10 with Theorem 1.2, applied to the critical domain (8.12) in the singular range (the sentence following Proposition 8.10).

**Area entry:** [`PParabolic.Examples.lipschitzCriticalDomain_regular_singular`](theorems/Examples.md#theorem-pparabolic-examples-lipschitzcriticaldomain-regular-singular-609409e1)

**Docstring**

The origin is regular for the critical Lipschitz domain in the singular range.

**Plain-language statement**

Let $`n\ge2`$, $`2n/(n+1)\lt p\lt 2`$, and $`M\gt 0`$, and set $`\Theta=\{(x,t):|x|\lt 1,\ -1\lt t\lt 1,\ -M|t|^{1/p}\lt x_n\}`$. Every boundary point of $`\Theta`$ representing the origin is regular for the $`p`$-parabolic Perron problem.

```lean
theorem lipschitzCriticalDomain_regular_singular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (M : ℝ) (hM : 0 < M) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.lipschitzCriticalDomain hn p M)
    ∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 → IsRegularBoundaryPoint p Θ ζ
```

**Definitions used:** [`PParabolic.Examples.lipschitzCriticalDomain`](theorems/Examples.md#theorem-pparabolic-examples-lipschitzcriticaldomain-a35f9e53), [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IsRegularBoundaryPoint`](theorems/Perron.md#theorem-pparabolic-isregularboundarypoint-e1a645d8), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d)

## Soda-can domains

These results classify regularity for soda-can cusps, construct traditional barriers, give irregular examples with barriers, and establish comparison before a prescribed time.

<a id="theorem-pparabolic-manuscript-sodacan-classification-2b87f7eb"></a>
### `PParabolic.Manuscript.SodaCan.classification`

**Audit status:** Comparator group: `SodaCanClassification`; included in the release axiom audit.

**Source:** [`PParabolic/Manuscript/SodaCan/Classification.lean`](../PParabolic/Manuscript/SodaCan/Classification.lean#L25)

**Reference:** AP26, Theorem 1.1.

**Area entry:** [`PParabolic.Manuscript.SodaCan.classification`](theorems/Examples.md#theorem-pparabolic-manuscript-sodacan-classification-2b87f7eb)

**Docstring**

Theorem 1.1 of Avelin and Parviainen.

Source arXiv:2610.06497v1, `thm:classification`, main.tex:253-263.

**Plain-language statement**

Let $`n\ge2`$, let $`p\gt1`$, and let $`l,\theta\gt0`$. For the soda-can cusp domain with parameters $`l,\theta`$, the origin is regular exactly when $`p\lt 2n/(n+1)`$ and $`p\lt l`$, or $`2n/(n+1)\le p\lt n`$ and $`p\le l`$, or $`n\le p`$.

```lean
theorem classification {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    let Θ := Examples.cuspDomain (n := n) l θ
    let pStar : ℝ := 2 * (n : ℝ) / ((n : ℝ) + 1)
    ∃ h0 : (0 : Space n × ℝ) ∈ frontier Θ,
      IsRegularBoundaryPoint p Θ ⟨0, h0⟩ ↔
        (p.val < pStar ∧ p.val < l) ∨
        (pStar ≤ p.val ∧ p.val < (n : ℝ) ∧ p.val ≤ l) ∨
        (n : ℝ) ≤ p.val
```

**Definitions used:** [`PParabolic.Examples.cuspDomain`](theorems/Examples.md#theorem-pparabolic-examples-cuspdomain-52524d54), [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IsRegularBoundaryPoint`](theorems/Perron.md#theorem-pparabolic-isregularboundarypoint-e1a645d8), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d)

<a id="theorem-pparabolic-manuscript-sodacan-exists-traditionalbarrier-9c5fb17b"></a>
### `PParabolic.Manuscript.SodaCan.exists_traditionalBarrier`

**Audit status:** Comparator group: `SodaCanBarriers`; included in the release axiom audit.

**Source:** [`PParabolic/Manuscript/SodaCan/TraditionalBarrier.lean`](../PParabolic/Manuscript/SodaCan/TraditionalBarrier.lean#L25)

**Reference:** AP26, Theorem 1.2.

**Area entry:** [`PParabolic.Manuscript.SodaCan.exists_traditionalBarrier`](theorems/Boundary.md#theorem-pparabolic-manuscript-sodacan-exists-traditionalbarrier-9c5fb17b)

**Docstring**

Theorem 1.2 of Avelin and Parviainen.

Source arXiv:2610.06497v1, `thm:traditional-barrier`, main.tex:273-276.

**Plain-language statement**

For $`n\ge2`$, $`p\gt2`$, and $`l,\theta\gt0`$, there is a traditional barrier at the origin of the soda-can cusp domain.

```lean
theorem exists_traditionalBarrier {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    let Θ := Examples.cuspDomain (n := n) l θ
    ∃ h0 : (0 : Space n × ℝ) ∈ frontier Θ,
      ∃ w : Space n × ℝ → EReal, IsTraditionalBarrier p Θ ⟨0, h0⟩ w
```

**Definitions used:** [`PParabolic.Examples.cuspDomain`](theorems/Examples.md#theorem-pparabolic-examples-cuspdomain-52524d54), [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IsTraditionalBarrier`](theorems/Boundary.md#theorem-pparabolic-istraditionalbarrier-c5b8e6cf), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d)

<a id="theorem-pparabolic-manuscript-sodacan-irregular-and-has-traditionalbarrier-5c7af80c"></a>
### `PParabolic.Manuscript.SodaCan.irregular_and_has_traditionalBarrier`

**Audit status:** Comparator group: `SodaCanBarriers`; included in the release axiom audit.

**Source:** [`PParabolic/Manuscript/SodaCan/OneBarrier.lean`](../PParabolic/Manuscript/SodaCan/OneBarrier.lean#L26)

**Reference:** AP26, Corollary 1.3.

**Area entry:** [`PParabolic.Manuscript.SodaCan.irregular_and_has_traditionalBarrier`](theorems/Examples.md#theorem-pparabolic-manuscript-sodacan-irregular-and-has-traditionalbarrier-5c7af80c)

**Docstring**

Corollary 1.3 of Avelin and Parviainen.

Source arXiv:2610.06497v1, `cor:one-barrier`, main.tex:280-289.

**Plain-language statement**

For $`2\lt p\lt n`$ and $`0\lt l\lt p`$, with $`\theta\gt0`$, the origin of the soda-can cusp domain is irregular and admits a traditional barrier.

```lean
theorem irregular_and_has_traditionalBarrier {n : ℕ} (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) (l θ : ℝ)
    (hl : 0 < l) (hlp : l < p.val) (hθ : 0 < θ) :
    let Θ := Examples.cuspDomain (n := n) l θ
    ∃ h0 : (0 : Space n × ℝ) ∈ frontier Θ,
      ¬ IsRegularBoundaryPoint p Θ ⟨0, h0⟩ ∧
        ∃ w : Space n × ℝ → EReal, IsTraditionalBarrier p Θ ⟨0, h0⟩ w
```

**Definitions used:** [`PParabolic.Examples.cuspDomain`](theorems/Examples.md#theorem-pparabolic-examples-cuspdomain-52524d54), [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IsRegularBoundaryPoint`](theorems/Perron.md#theorem-pparabolic-isregularboundarypoint-e1a645d8), [`PParabolic.IsTraditionalBarrier`](theorems/Boundary.md#theorem-pparabolic-istraditionalbarrier-c5b8e6cf), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d)

<a id="theorem-pparabolic-manuscript-sodacan-exists-irregular-northpole-7ae1063c"></a>
### `PParabolic.Manuscript.SodaCan.exists_irregular_northPole`

**Audit status:** Comparator group: `SodaCanBarriers`; included in the release axiom audit.

**Source:** [`PParabolic/Manuscript/SodaCan/NorthPole.lean`](../PParabolic/Manuscript/SodaCan/NorthPole.lean#L25)

**Reference:** AP26, Corollary 1.4.

**Area entry:** [`PParabolic.Manuscript.SodaCan.exists_irregular_northPole`](theorems/Examples.md#theorem-pparabolic-manuscript-sodacan-exists-irregular-northpole-7ae1063c)

**Docstring**

Corollary 1.4 of Avelin and Parviainen.

Source arXiv:2610.06497v1, `cor:north-pole`, main.tex:293-298.

**Plain-language statement**

For $`2\lt p\lt n`$, there is a bounded, connected open domain with an irregular boundary point at the north pole of a closed Euclidean space-time ball contained in its complement; the point admits a traditional barrier.

```lean
theorem exists_irregular_northPole {n : ℕ} (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ (Θ : Set (Space n × ℝ)) (ζ : frontier Θ),
      IsOpen Θ ∧ IsConnected Θ ∧ Bornology.IsBounded Θ ∧
      ¬ IsRegularBoundaryPoint p Θ ζ ∧
      (∃ w : Space n × ℝ → EReal, IsTraditionalBarrier p Θ ζ w) ∧
      ∃ (c : Space n × ℝ) (r : ℝ),
        0 < r ∧ (ζ : Space n × ℝ) = (c.1, c.2 + r) ∧
        {z : Space n × ℝ | spatialLength (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 ≤ r ^ 2}
          ⊆ Θᶜ
```

**Definitions used:** [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IsRegularBoundaryPoint`](theorems/Perron.md#theorem-pparabolic-isregularboundarypoint-e1a645d8), [`PParabolic.IsTraditionalBarrier`](theorems/Boundary.md#theorem-pparabolic-istraditionalbarrier-c5b8e6cf), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d), [`PParabolic.spatialLength`](theorems/Analysis.md#theorem-pparabolic-spatiallength-c3f8dc9d)

<a id="theorem-pparabolic-manuscript-sodacan-comparison-before-764351d4"></a>
### `PParabolic.Manuscript.SodaCan.comparison_before`

**Audit status:** Comparator group: `SodaCanComparison`; included in the release axiom audit.

**Source:** [`PParabolic/Manuscript/SodaCan/Comparison.lean`](../PParabolic/Manuscript/SodaCan/Comparison.lean#L25)

**Reference:** AP26, Proposition 2.4.

**Area entry:** [`PParabolic.Manuscript.SodaCan.comparison_before`](theorems/Comparison.md#theorem-pparabolic-manuscript-sodacan-comparison-before-764351d4)

**Docstring**

Proposition 2.4 of Avelin and Parviainen.

Source arXiv:2610.06497v1, `prop:comparison`, main.tex:498-509.

**Plain-language statement**

For a bounded, nonempty open domain and a comparison time $`T`$, if the upper boundary limit of a subparabolic function is finite from above and lies below the lower boundary limit of a superparabolic function at every boundary point before $`T`$, and the latter is finite from below, then the subparabolic function lies below the superparabolic function throughout the domain before $`T`$.

```lean
theorem comparison_before {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (Θ : Set (Space n × ℝ)) (hΘopen : IsOpen Θ) (hΘnonempty : Θ.Nonempty)
    (hΘbounded : Bornology.IsBounded Θ) (T : ℝ)
    (u v : Space n × ℝ → EReal)
    (hu : IsSuperparabolic p Θ u) (hv : IsSubparabolic p Θ v)
    (hboundary : ∀ ξ ∈ frontier Θ, ξ.2 < T →
      Filter.limsup v (𝓝[Θ] ξ) ≠ ⊤ ∧
        Filter.limsup v (𝓝[Θ] ξ) ≤ Filter.liminf u (𝓝[Θ] ξ) ∧
        Filter.liminf u (𝓝[Θ] ξ) ≠ ⊥) :
    ∀ z ∈ Θ, z.2 < T → v z ≤ u z
```

**Definitions used:** [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IsSubparabolic`](theorems/Supersolutions.md#theorem-pparabolic-issubparabolic-cca466a3), [`PParabolic.IsSuperparabolic`](theorems/Supersolutions.md#theorem-pparabolic-issuperparabolic-689760bd), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d)

## Foundations

These results establish Cauchy–Dirichlet uniqueness and comparison on cylinders, and identify locally bounded superparabolic functions as weak supersolutions with a unique Riesz measure. The estimates include a degenerate weak Harnack inequality, singular extinction, and singular local smoothing.

<a id="theorem-pparabolic-iscauchydirichletsolution-eq-83a1c47d"></a>
### `PParabolic.IsCauchyDirichletSolution.eq`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Existence/API/CauchyDirichletUniqueness.lean`](../PParabolic/Existence/API/CauchyDirichletUniqueness.lean#L23)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 3.6 (uniqueness of the bounded approximations, Subsection 3.3). The paper invokes [\[Lions\]](REFERENCES.md#ref-lions) and [\[Showalter, Proposition III.4.1\]](REFERENCES.md#ref-showalter).

**Area entry:** [`PParabolic.IsCauchyDirichletSolution.eq`](theorems/Existence.md#theorem-pparabolic-iscauchydirichletsolution-eq-83a1c47d)

**Docstring**

Solutions with the same initial value and bounded nonincreasing reaction agree.

**Plain-language statement**

Let $`n\ge2`$, $`D\subset\mathbb R^n`$ open and bounded, $`p\gt1`$ with $`\frac{2n}{n+2}\lt p`$, $`b\lt T`$, and $`M\in\mathbb R`$. Let $`g:D\times(b,T)\times\mathbb R\to\mathbb R`$ be a Carathéodory reaction. Suppose there is a full-measure set of $`(x,t)\in D\times(b,T)`$ such that, for every $`s\in\mathbb R`$, $`|g(x,t,s)|\le M`$ and $`s\mapsto g(x,t,s)`$ is nonincreasing. Then any two `IsCauchyDirichletSolution` paths in $`C([b,T];L^2(D))`$ with the same initial datum $`q_0\in L^2(D)`$ and reaction $`g`$ are equal.

```lean
theorem IsCauchyDirichletSolution.eq
    {n : ℕ} {hn : 2 ≤ n} {p : Exponent} {D : Set (Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T M : ℝ}
    {g : Space n → Time b T → ℝ → ℝ}
    (hp : IsEnergyExponent n p) (hbt : b < T)
    (hg : Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    {q₀ : ValueLp D} {u₁ u₂ : HPath D b T}
    (h₁ : IsCauchyDirichletSolution hn p ho hb hp hbt q₀ g u₁)
    (h₂ : IsCauchyDirichletSolution hn p ho hb hp hbt q₀ g u₂) :
    u₁ = u₂
```

**Definitions used:** [`PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction`](theorems/Equation.md#theorem-pparabolic-equation-evolution-isboundednonincreasingreaction-53dd1075), [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.FunctionSpaces.Evolution.HPath`](theorems/FunctionSpaces.md#theorem-pparabolic-functionspaces-evolution-hpath-193f7872), [`PParabolic.FunctionSpaces.Evolution.Time`](theorems/FunctionSpaces.md#theorem-pparabolic-functionspaces-evolution-time-2d734e6d), [`PParabolic.FunctionSpaces.ValueLp`](theorems/FunctionSpaces.md#theorem-pparabolic-functionspaces-valuelp-17655c4c), [`PParabolic.IsCauchyDirichletSolution`](theorems/Equation.md#theorem-pparabolic-iscauchydirichletsolution-7c5dc1a0), [`PParabolic.IsEnergyExponent`](theorems/Analysis.md#theorem-pparabolic-isenergyexponent-72f54971), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d)

<a id="theorem-pparabolic-supersolutions-comparison-continuous-local-cylinder-comparison-bcb80797"></a>
### `PParabolic.Supersolutions.Comparison.continuous_local_cylinder_comparison`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Dirichlet/API/ContinuousCylinderComparison.lean`](../PParabolic/Dirichlet/API/ContinuousCylinderComparison.lean#L19)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 4.3 (comparison off the obstacle on a finite cylinder). The comparison principle is [\[BBGP, Theorem 2.4\]](REFERENCES.md#ref-bbgp), which the paper cites in the proof of Lemma 5.17.

**Area entry:** [`PParabolic.Supersolutions.Comparison.continuous_local_cylinder_comparison`](theorems/Dirichlet.md#theorem-pparabolic-supersolutions-comparison-continuous-local-cylinder-comparison-bcb80797)

**Docstring**

Continuous subsolutions lie below supersolutions, with uniqueness for equal boundary data.

**Plain-language statement**

Let $`D\subset\mathbb R^n`$ be open, bounded, and have Lipschitz boundary, let $`p\gt1`$ with $`p\gt2n/(n+1)`$, and let $`a\lt b`$. If $`v,u`$ are continuous on $`\overline D\times[a,b]`$, with $`v`$ a weak subsolution and $`u`$ a weak supersolution on $`D\times(a,b)`$, and $`v\le u`$ on $`(\overline D\times\{a\})\cup(\partial D\times[a,b])`$, then $`v\le u`$ on the whole closed cylinder. If both are weak solutions and agree on that parabolic boundary, they agree throughout the closed cylinder.

```lean
theorem PParabolic.Supersolutions.Comparison.continuous_local_cylinder_comparison {n : ℕ} (p : PParabolic.Exponent)
    (_hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (_hl : PParabolic.Analysis.HasLipschitzBoundary D) (a b : ℝ) (hab : a < b)
    (v u : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (huC : ContinuousOn u (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v)
    (hu : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b) u)
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), v z ≤ u z) :
    (∀ z ∈ closure D ×ˢ Icc a b, v z ≤ u z) ∧
    (PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) v →
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) u →
      (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), v z = u z) →
      ∀ z ∈ closure D ×ˢ Icc a b, v z = u z)
```

**Definitions used:** [`PParabolic.Analysis.HasLipschitzBoundary`](theorems/Analysis.md#theorem-pparabolic-analysis-haslipschitzboundary-4bbd7e96), [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IsWeakSolution`](theorems/Equation.md#theorem-pparabolic-isweaksolution-0a16a29d), [`PParabolic.IsWeakSubsolution`](theorems/Equation.md#theorem-pparabolic-isweaksubsolution-406fd6ec), [`PParabolic.IsWeakSupersolution`](theorems/Equation.md#theorem-pparabolic-isweaksupersolution-9bc3e4fa), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d)

<a id="theorem-pparabolic-existsunique-rieszmeasure-of-issuperparabolic-807d8ad0"></a>
### `PParabolic.existsUnique_rieszMeasure_of_isSuperparabolic`

**Audit status:** Comparator group: `RegularityRiesz`; included in the release axiom audit.

**Source:** [`PParabolic/Supersolutions/WeakFormulation/ExistsUniqueRieszMeasureOfIsSuperparabolic.lean`](../PParabolic/Supersolutions/WeakFormulation/ExistsUniqueRieszMeasureOfIsSuperparabolic.lean#L23)

**Area entry:** [`PParabolic.existsUnique_rieszMeasure_of_isSuperparabolic`](theorems/Supersolutions.md#theorem-pparabolic-existsunique-rieszmeasure-of-issuperparabolic-807d8ad0)

**Plain-language statement**

Let $`n\ge1`$, $`p\gt1`$, and $`U\subset\mathbb R^n\times\mathbb R`$ open. If $`u:U\to\mathbb R`$ is superparabolic and locally bounded on $`U`$, then there is exactly one measure $`\mu`$ on $`U`$ that is a Riesz measure of $`u`$ in the sense of `IsRieszMeasure`.

```lean
theorem existsUnique_rieszMeasure_of_isSuperparabolic {n : ℕ}
    (hn : 1 ≤ n) (p : Exponent) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (hu : IsSuperparabolic p U (fun z => (u z : EReal)))
    (hloc : ∀ z ∈ U, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M) :
    ∃! μ : Measure U, IsRieszMeasure p U u μ
```

**Definitions used:** [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IsRieszMeasure`](theorems/Supersolutions.md#theorem-pparabolic-isrieszmeasure-2e585276), [`PParabolic.IsSuperparabolic`](theorems/Supersolutions.md#theorem-pparabolic-issuperparabolic-689760bd), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d)

<a id="theorem-pparabolic-issuperparabolic-isweaksupersolution-of-locally-bounded-31bc650f"></a>
### `PParabolic.IsSuperparabolic.isWeakSupersolution_of_locally_bounded`

**Audit status:** Comparator group: `RegularityRiesz`; included in the release axiom audit.

**Source:** [`PParabolic/Supersolutions/WeakFormulation/IsWeakSupersolutionOfLocallyBounded.lean`](../PParabolic/Supersolutions/WeakFormulation/IsWeakSupersolutionOfLocallyBounded.lean#L23)

**Reference:** [\[KLPSh, Theorem 8\]](REFERENCES.md#ref-klpsh) (p > 2), [\[GKM, Theorem 2.12\]](REFERENCES.md#ref-gkm) (1 < p < 2), and the classical result for supercaloric functions at p = 2, as used in [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Section 2 (after Definition 2.2).

**Area entry:** [`PParabolic.IsSuperparabolic.isWeakSupersolution_of_locally_bounded`](theorems/Supersolutions.md#theorem-pparabolic-issuperparabolic-isweaksupersolution-of-locally-bounded-31bc650f)

**Plain-language statement**

Let $`n\ge1`$, $`p\gt1`$, and $`U`$ open. If $`u:U\to\mathbb R`$ is superparabolic and locally bounded on $`U`$, then $`u`$ is a weak supersolution on $`U`$.

```lean
theorem IsSuperparabolic.isWeakSupersolution_of_locally_bounded {n : ℕ}
    (hn : 1 ≤ n) (p : Exponent) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (hu : IsSuperparabolic p U (fun z => (u z : EReal)))
    (hloc : ∀ z ∈ U, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M) :
    IsWeakSupersolution p U u
```

**Definitions used:** [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IsSuperparabolic`](theorems/Supersolutions.md#theorem-pparabolic-issuperparabolic-689760bd), [`PParabolic.IsWeakSupersolution`](theorems/Equation.md#theorem-pparabolic-isweaksupersolution-9bc3e4fa), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d)

<a id="theorem-pparabolic-weakharnack-degenerate-ae-ca2bdf0c"></a>
### `PParabolic.weakHarnack_degenerate_ae`

**Audit status:** Comparator group: `RegularityRiesz`; included in the release axiom audit.

**Source:** [`PParabolic/Regularity/Degenerate/WeakHarnack/WeakHarnackDegenerateAe.lean`](../PParabolic/Regularity/Degenerate/WeakHarnack/WeakHarnackDegenerateAe.lean#L23)

**Reference:** [\[KuusiH, Theorem 1.1\]](REFERENCES.md#ref-kuusih); as used in [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Subsection 4.2.

**Area entry:** [`PParabolic.weakHarnack_degenerate_ae`](theorems/Regularity.md#theorem-pparabolic-weakharnack-degenerate-ae-ca2bdf0c)

**Plain-language statement**

Let $`n\ge2`$ and $`p\gt 2`$. There are $`C_1,C_2\gt 0`$, depending only on $`n,p`$, such that for every $`x\in\mathbb R^n`$, $`R,T\gt 0`$, and $`b\in\mathbb R`$, each nonnegative weak supersolution on $`B_{8R}(x)\times(b,b+T)`$ satisfies the following for almost every $`t\in(b,b+T)`$. Set $`S=b+T-t`$ and $`M=|B_R(x)|^{-1}\int_{B_R(x)}u(y,t)\,dy`$; the slice is integrable on $`B_R(x)`$, and either $`M=0`$, or $`M\gt 0`$ and, with $`\theta=\min\{S,C_1R^pM^{2-p}\}`$,

```math
M\le\left(\frac{C_1R^p}{S}\right)^{1/(p-2)}
+C_2\,\mathrm{ess\,inf}_{B_{4R}(x)\times(t+\theta/2,t+\theta)}u.
```

```lean
theorem weakHarnack_degenerate_ae
    (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      ∀ (x : Space n) (R b T : ℝ), 0 < R → 0 < T →
      ∀ u : Space n × ℝ → ℝ,
        IsWeakSupersolution p (Regularity.LocalEnergy.Hot.spatialBall x (8 * R) ×ˢ Ioo b (b + T)) u →
        (∀ᵐ z ∂volume.restrict
          (Regularity.LocalEnergy.Hot.spatialBall x (8 * R) ×ˢ Ioo b (b + T)), 0 ≤ u z) →
        ∀ᵐ t ∂volume.restrict (Ioo b (b + T)),
          let B := Regularity.LocalEnergy.Hot.spatialBall x
          let S := b + T - t
          let M := (volume (B R)).toReal⁻¹ * ∫ y in B R, u (y, t)
          IntegrableOn (fun y => u (y, t)) (B R) ∧
          (M = 0 ∨ (0 < M ∧
            let θ := min S (C1 * R ^ p.val * M ^ (2 - p.val))
            (M : EReal) ≤ (((C1 * R ^ p.val / S) ^ (1 / (p.val - 2)) : ℝ) : EReal) +
              (C2 : EReal) * essInf (fun z => (u z : EReal))
                (volume.restrict (B (4 * R) ×ˢ Ioo (t + θ / 2) (t + θ)))))
```

**Definitions used:** [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.IsWeakSupersolution`](theorems/Equation.md#theorem-pparabolic-isweaksupersolution-9bc3e4fa), [`PParabolic.Regularity.LocalEnergy.Hot.spatialBall`](theorems/Regularity.md#theorem-pparabolic-regularity-localenergy-hot-spatialball-5fc511f4), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d)

<a id="theorem-pparabolic-extinction-singular-098d7e9d"></a>
### `PParabolic.extinction_singular`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Regularity/API/SingularExtinction.lean`](../PParabolic/Regularity/API/SingularExtinction.lean#L22)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 4.5 (quantitative extinction used in the companion proof). The paper derives the lower bound from [\[BIV, Theorems 2.2 and 2.4\]](REFERENCES.md#ref-biv).

**Area entry:** [`PParabolic.extinction_singular`](theorems/Regularity.md#theorem-pparabolic-extinction-singular-098d7e9d)

**Docstring**

A singular zero-Dirichlet solution vanishes after the quantitative extinction time.

**Plain-language statement**

Let $`n\ge2`$ and $`2n/(n+2)\lt p\lt 2`$. The constant $`C_{\mathrm{ext}}(n,p)`$ defined by the singular torsion formula below is positive, and every zero-Dirichlet solution on $`B_{6R}(0)\times(c,T)`$ with $`R\gt 0`$, $`0\le a`$, $`c\lt T`$, and initial value $`0\le u_0\le a`$ almost everywhere satisfies $`u(t)=0`$ in $`L^2(B_{6R}(0))`$, that is, $`u(\cdot,t)=0`$ almost everywhere whenever $`t\in[c,T]`$ and

```math
t\ge c+C_{\mathrm{ext}}(n,p)R^p a^{2-p}.
```

Here, with $`\rho=p/(p-1)`$ and $`k=n\rho^{p-1}`$,

```math
C_{\mathrm{ext}}(n,p)=
\frac{7^\rho}{(7^\rho-6^\rho)^{2-p}(2-p)k}.
```

```lean
theorem _root_.PParabolic.extinction_singular :
  ∀ {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2)
  (hp : PParabolic.IsEnergyExponent n p),
  0 < PParabolic.Regularity.Internal.Legacy.LocalEnergy.Singular.singularExtinctionConstant n hn p hp2 ∧
  ∀ (R a c T : ℝ) (_hR : 0 < R) (_ha : 0 ≤ a) (hcT : c < T),
    let D := PParabolic.euclideanBall (n := n) (6 * R)
    let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (6 * R)
    let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (6 * R)
    ∀ u0 : PParabolic.FunctionSpaces.ValueLp D, ∀ u : PParabolic.FunctionSpaces.Evolution.HPath D c T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hcT u0 (fun _ _ _ => 0) u →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u0 x ∧ u0 x ≤ a) →
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime c T,
        c + PParabolic.Regularity.Internal.Legacy.LocalEnergy.Singular.singularExtinctionConstant n hn p hp2 * R ^ p.val * a ^ (2 - p.val) ≤ t.val →
        u t = 0
```

**Definitions used:** [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.FunctionSpaces.Evolution.ClosedTime`](theorems/FunctionSpaces.md#theorem-pparabolic-functionspaces-evolution-closedtime-638c68e0), [`PParabolic.FunctionSpaces.Evolution.HPath`](theorems/FunctionSpaces.md#theorem-pparabolic-functionspaces-evolution-hpath-193f7872), [`PParabolic.FunctionSpaces.ValueLp`](theorems/FunctionSpaces.md#theorem-pparabolic-functionspaces-valuelp-17655c4c), [`PParabolic.FunctionSpaces.spatialMeasure`](theorems/FunctionSpaces.md#theorem-pparabolic-functionspaces-spatialmeasure-dc4cfdf0), [`PParabolic.IsEnergyExponent`](theorems/Analysis.md#theorem-pparabolic-isenergyexponent-72f54971), [`PParabolic.euclideanBall`](theorems/Analysis.md#theorem-pparabolic-euclideanball-50f3122b)

<a id="theorem-pparabolic-singular-local-smoothing-fcdc89c5"></a>
### `PParabolic.singular_local_smoothing`

**Audit status:** Comparator group: `RegularityRiesz`; included in the release axiom audit.

**Source:** [`PParabolic/Regularity/Singular/Smoothing/SingularLocalSmoothing.lean`](../PParabolic/Regularity/Singular/Smoothing/SingularLocalSmoothing.lean#L31)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 4.4; the paper derives it from [\[DiB, Chapter VII, Lemma 5.1 and Remark 5.1\]](REFERENCES.md#ref-dib). See also [\[BIV, Theorem 2.1\]](REFERENCES.md#ref-biv) with integrability exponent 1 and [\[BIV, Corollary 2.1\]](REFERENCES.md#ref-biv).

**Area entry:** [`PParabolic.singular_local_smoothing`](theorems/Regularity.md#theorem-pparabolic-singular-local-smoothing-fcdc89c5)

**Docstring**

Singular local smoothing estimate with the prescribed initial slice on the
closed time interval.

**Plain-language statement**

Let $`n\ge2`$, $`2n/(n+1)\lt p\lt 2`$, and $`0\lt \theta\lt 1`$, and set $`\lambda=(n+1)p-2n`$. There is $`C=C(n,p,\theta)\gt 0`$ such that for $`R,T\gt 0`$, if $`u`$ is a nonnegative local weak solution on $`B_R(x_0)\times(t_0,t_0+T)`$, continuous on $`B_R(x_0)\times[t_0,t_0+T]`$, with integrable initial slice $`u(\cdot,t_0)`$ and $`u(\cdot,t)\to u(\cdot,t_0)`$ in $`L^1(B_R(x_0))`$ as $`t\downarrow t_0`$, then

```math
u(x,t_0+T)\le C\left[T^{-n/\lambda}\left(\int_{B_R(x_0)}u(y,t_0)\,dy\right)^{p/\lambda}
+\left(\frac{T}{R^p}\right)^{1/(2-p)}\right]\quad(x\in B_{\theta R}(x_0)).
```

```lean
theorem PParabolic.singular_local_smoothing
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hpHigh : p.val < 2)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : PParabolic.Space n) (t₀ R T : ℝ) (_hR : 0 < R) (_hT : 0 < T)
        (z : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        let D := PParabolic.FunctionSpaces.quantitativePhysicalBall x₀ R
        let lam := PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val
        PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D t₀ (t₀ + T) z g →
        (∀ y ∈ D ×ˢ Icc t₀ (t₀ + T), 0 ≤ z y) →
        ContinuousOn z (D ×ˢ Icc t₀ (t₀ + T)) →
        Integrable (fun x => z (x,t₀)) (volume.restrict D) →
        Tendsto (fun t => eLpNorm (fun x => z (x,t) - z (x,t₀)) 1 (volume.restrict D))
          (𝓝[Ioo t₀ (t₀ + T)] t₀) (𝓝 0) →
        ∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x₀ (θ * R),
          z (x,t₀ + T) ≤ C * (T ^ (-(n : ℝ) / lam) *
            (∫ y in D, z (y,t₀)) ^ (p.val / lam) + (T / R ^ p.val) ^ (1 / (2 - p.val)))
```

**Definitions used:** [`PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution`](theorems/Equation.md#theorem-pparabolic-equation-localenergy-weak-islocalweaksolution-64238500), [`PParabolic.Exponent`](theorems/Analysis.md#theorem-pparabolic-exponent-991f4179), [`PParabolic.FunctionSpaces.quantitativePhysicalBall`](theorems/FunctionSpaces.md#theorem-pparabolic-functionspaces-quantitativephysicalball-2c9a3b74), [`PParabolic.HilbertVec`](theorems/Analysis.md#theorem-pparabolic-hilbertvec-5ffd81af), [`PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda`](theorems/Regularity.md#theorem-pparabolic-regularity-localenergy-moser-singular-lambda-b6d91ea0), [`PParabolic.Space`](theorems/Analysis.md#theorem-pparabolic-space-fb0a649d)
