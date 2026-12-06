# Examples

[Main results](../THEOREMS.md) · [Catalogue by area](README.md) · [Package overview](../OVERVIEW.md)

## Theorems

<a id="theorem-pparabolic-examples-exteriorcone-regular-849066b8"></a>
### `PParabolic.Examples.exteriorCone_regular`

**Audit status:** Axiom-audited; no comparator group is listed.

**Source:** [`PParabolic/Examples/API/ExteriorCone.lean`](../../PParabolic/Examples/API/ExteriorCone.lean#L26)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Remark 8.2 with Theorem 6.1, exterior-cone case. The paper cites [\[BBGP, Lemma 3.10, Theorem 3.9 and Proposition 5.3\]](../REFERENCES.md#ref-bbgp) jointly for the examples in the remark.

**Docstring**

An exterior circular cone makes the origin regular for the associated cylinder.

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

<a id="theorem-pparabolic-examples-lipschitzgraph-regular-degenerate-70d71f90"></a>
### `PParabolic.Examples.lipschitzGraph_regular_degenerate`

**Audit status:** Axiom-audited; no comparator group is listed.

**Source:** [`PParabolic/Examples/API/LipschitzGraph.lean`](../../PParabolic/Examples/API/LipschitzGraph.lean#L26)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Proposition 8.8(i) with Theorem 6.1.

**Docstring**

A local Lipschitz graph with time exponent strictly above `1 / p` has a regular origin
in the degenerate range.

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

<a id="theorem-pparabolic-examples-logtube-regular-43c66047"></a>
### `PParabolic.Examples.logTube_regular`

**Audit status:** Axiom-audited; no comparator group is listed.

**Source:** [`PParabolic/Examples/API/LogTube.lean`](../../PParabolic/Examples/API/LogTube.lean#L26)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Remark 8.7, logarithmic-radius case, with Theorem 6.1; earlier [\[BBG, Theorem 6.1\]](../REFERENCES.md#ref-bbg) (p > 2).

**Docstring**

The logarithmically shrinking tube is regular at the origin.

Let $`n\ge2`$, let $`p`$ lie in the Wiener range $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$, and require $`p\lt n`$ if $`p\gt 2`$. For $`\gamma\gt 0`$, define $`\Theta=\{(x,t): -1\lt t\lt 0,\ |x|\lt (-t)^{1/p}[\log(e/(-t))]^{-\gamma}\}`$. Every boundary point of $`\Theta`$ representing the origin is regular for the $`p`$-parabolic Perron problem.

```lean
theorem logTube_regular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) (γ : ℝ) (hγ : 0 < γ) :
    let Θ : Set (Space n × ℝ) :=
      logarithmicTubeDomain (n := n) p γ
    ∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 → IsRegularBoundaryPoint p Θ ζ
```

<a id="theorem-pparabolic-examples-powerdomain-regular-iff-degenerate-7902545b"></a>
### `PParabolic.Examples.powerDomain_regular_iff_degenerate`

**Audit status:** Axiom-audited; no comparator group is listed.

**Source:** [`PParabolic/Examples/API/PowerDomain.lean`](../../PParabolic/Examples/API/PowerDomain.lean#L51)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Table 1, degenerate row, by Proposition 8.5 with Theorem 6.1; earlier [\[BBG, Theorem 1.1(a)\]](../REFERENCES.md#ref-bbg).

**Docstring**

The origin of a degenerate power domain is regular exactly above the critical exponent.

Let $`n\ge2`$ and $`2\lt p\lt n`$, and take $`C,\beta\gt 0`$. For $`\Theta=\{(x,t): -1\lt t\lt 0,\ |x|\lt C(-t)^\beta\}`$, every boundary point representing the origin is regular if and only if $`1/p\lt \beta`$.

```lean
theorem powerDomain_regular_iff_degenerate {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (C β : ℝ) (hC : 0 < C) (hβ : 0 < β) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.powerDomain (n := n) C β)
    ∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 →
        (IsRegularBoundaryPoint p Θ ζ ↔ 1 / p.val < β)
```

<a id="theorem-pparabolic-criticalheightcertificate-eventually-empty-below-0726a2c8"></a>
### `PParabolic.CriticalHeightCertificate.eventually_empty_below`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/PowerDomain.lean`](../../PParabolic/Examples/API/PowerDomain.lean#L230)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Proposition 8.5(iii), small-height emptiness.

**Docstring**

All admissible compact tests eventually become empty below the critical height.

Let $`n\ge2`$, $`2\lt p\lt n`$, and $`C_\ast\gt 0`$, and let $`c`$ be a critical-height certificate with reception factor $`\eta`$. Suppose $`C\gt 0`$ and an intrinsic datum $`T`$ has domain $`\{(x,t):-1\lt t\lt 0,\ |x|\lt C(-t)^{1/p}\}`$ and threshold $`C_\ast`$. For every $`a\gt 0`$ below $`H_p(C)=(2C^p)^{1/(p-2)}`$, there is an index $`j_0`$ such that for all $`j\ge j_0`$ and every $`0\lt q\le a`$, the intrinsic test set `intrinsicTestSet` at $`(T,j,q)`$ is empty. The intrinsic-data package also requires an open bounded domain with the origin on its boundary, a scale greater than four, and a positive threshold.

```lean
theorem CriticalHeightCertificate.eventually_empty_below {n : ℕ} {hn : 2 ≤ n}
    {p : Exponent} {hp : 2 < p.val} {hpn : p.val < n} {Cstar : ℝ} {hCstar : 0 < Cstar}
    (c : CriticalHeightCertificate hn p hp hpn Cstar hCstar)
    (C : ℝ) (hC : 0 < C) (T : IntrinsicData n p)
    (hT : T.theta = PParabolic.Examples.powerDomain (n := n) C (1/p.val))
    (hthreshold : T.threshold = Cstar) (a : ℝ) (ha : 0 < a)
    (hbelow : a < Examples.powerDomainCriticalHeight p C) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ (q : ℝ) (hq : 0 < q), q ≤ a → intrinsicTestSet T j q hq = ∅
```

<a id="theorem-pparabolic-criticalheightcertificate-eventually-zero-below-baf20ace"></a>
### `PParabolic.CriticalHeightCertificate.eventually_zero_below`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/PowerDomain.lean`](../../PParabolic/Examples/API/PowerDomain.lean#L218)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Proposition 8.5(iii), small-height zero tail.

**Docstring**

The intrinsic Wiener terms eventually vanish below the critical height.

Let $`n\ge2`$, $`2\lt p\lt n`$, and $`C_\ast\gt 0`$, and let $`c`$ be a critical-height certificate. Suppose $`C\gt 0`$ and an intrinsic datum $`T`$ has domain $`\{(x,t):-1\lt t\lt 0,\ |x|\lt C(-t)^{1/p}\}`$ and threshold $`C_\ast`$. For every $`a\gt 0`$ below $`H_p(C)=(2C^p)^{1/(p-2)}`$, the intrinsic Wiener term `intrinsicWienerTerm` for $`T`$ and height $`a`$ is eventually zero as the dyadic index tends to infinity. The intrinsic-data package also requires an open bounded domain with the origin on its boundary, a scale greater than four, and a positive threshold.

```lean
theorem CriticalHeightCertificate.eventually_zero_below {n : ℕ} {hn : 2 ≤ n}
    {p : Exponent} {hp : 2 < p.val} {hpn : p.val < n} {Cstar : ℝ} {hCstar : 0 < Cstar}
    (c : CriticalHeightCertificate hn p hp hpn Cstar hCstar)
    (C : ℝ) (hC : 0 < C) (T : IntrinsicData n p)
    (hT : T.theta = PParabolic.Examples.powerDomain (n := n) C (1/p.val))
    (hthreshold : T.threshold = Cstar) (a : ℝ) (ha : 0 < a)
    (hbelow : a < Examples.powerDomainCriticalHeight p C) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, intrinsicWienerTerm hn p (Or.inr hp) T a ha j = 0
```

<a id="theorem-pparabolic-criticalheightcertificate-lower-bound-above-1bc91aeb"></a>
### `PParabolic.CriticalHeightCertificate.lower_bound_above`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/PowerDomain.lean`](../../PParabolic/Examples/API/PowerDomain.lean#L242)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Proposition 8.5(iii), large-height lower bound.

**Docstring**

The intrinsic Wiener terms have a uniform positive lower bound above the stated height.

Let $`n\ge2`$, $`2\lt p\lt n`$, and $`C_\ast\gt 0`$, and let $`c`$ be a critical-height certificate with reception factor $`\eta`$. Suppose $`C\gt 0`$ and an intrinsic datum $`T`$ has domain $`\{(x,t):-1\lt t\lt 0,\ |x|\lt C(-t)^{1/p}\}`$ and threshold $`C_\ast`$. For $`q_s\gt 0`$ satisfying $`4C\,4^{1/p}\le q_s^{(p-2)/p}`$, every $`a\gt 0`$ with $`q_s/\eta\le a`$ and every $`j\ge3`$ satisfy: the intrinsic Wiener term `intrinsicWienerTerm` for $`T,a,j`$ is at least $`q_s`$. The intrinsic-data package also requires an open bounded domain with the origin on its boundary, a scale greater than four, and a positive threshold.

```lean
theorem CriticalHeightCertificate.lower_bound_above {n : ℕ} {hn : 2 ≤ n}
    {p : Exponent} {hp : 2 < p.val} {hpn : p.val < n} {Cstar : ℝ} {hCstar : 0 < Cstar}
    (c : CriticalHeightCertificate hn p hp hpn Cstar hCstar)
    (C : ℝ) (hC : 0 < C) (T : IntrinsicData n p)
    (hT : T.theta = PParabolic.Examples.powerDomain (n := n) C (1/p.val))
    (hthreshold : T.threshold = Cstar) (qs : ℝ) (hqs : 0 < qs)
    (hscale : 4*C*4^(1/p.val) ≤ qs^((p.val-2)/p.val))
    (a : ℝ) (ha : 0 < a) (habove : qs/c.η ≤ a) (j : ℕ) (hj : 3 ≤ j) :
    qs ≤ intrinsicWienerTerm hn p (Or.inr hp) T a ha j
```

<a id="theorem-pparabolic-criticalheightcertificate-reconstruct-joint-d088bd30"></a>
### `PParabolic.CriticalHeightCertificate.reconstruct_joint`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/PowerDomain.lean`](../../PParabolic/Examples/API/PowerDomain.lean#L184)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Proposition 8.5(iii) (certificate unpacking).

**Docstring**

Recombine the small- and large-height conclusions using the same reception factor.

Let $`n\ge2`$, $`2\lt p\lt n`$, and $`C_\ast\gt0`$, and let $`c`$ be a critical-height certificate. There exists $`\eta\in(0,1)`$ such that for every $`C\gt0`$ and every intrinsic datum $`T`$ with domain $`\Theta=\{(x,t)\in\mathbb R^n\times\mathbb R:-1\lt t\lt0,\ |x|\lt C(-t)^{1/p}\}`$ and threshold $`C_\ast`$, both of the following hold. For every $`0\lt a\lt(2C^p)^{1/(p-2)}`$, there is an index $`j_0`$ such that for every $`j\ge j_0`$ and every $`0\lt q\le a`$, the intrinsic test set `intrinsicTestSet` for $`T,j,q`$ is empty and the intrinsic Wiener term `intrinsicWienerTerm` for $`T,a,j`$ is zero; moreover, the sequence of these terms is summable. Also, for every $`q_s\gt0`$ with $`4C\,4^{1/p}\le q_s^{(p-2)/p}`$ and every $`a\gt0`$ with $`q_s/\eta\le a`$, the term `intrinsicWienerTerm` for $`T,a,j`$ is at least $`q_s`$ for every $`j\ge3`$. The intrinsic datum requires an open bounded domain with $`(0,0)\in\partial\Theta`$, a scale greater than four, and a positive threshold.

```lean
theorem CriticalHeightCertificate.reconstruct_joint {n : ℕ} {hn : 2 ≤ n} {p : Exponent} {hp : 2 < p.val}
 {hpn : p.val < n} {Cstar : ℝ} {hCstar : 0 < Cstar}
 (c : CriticalHeightCertificate hn p hp hpn Cstar hCstar) :
 ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ C : ℝ, 0 < C →
        let Θ : Set (Space n × ℝ) :=
          (PParabolic.Examples.powerDomain (n := n) C (1 / p.val))
        ∀ T : IntrinsicData n p, T.theta = Θ → T.threshold = Cstar →
          (∀ (a : ℝ) (ha : 0 < a), a < (2 * C ^ p.val) ^ (1 / (p.val - 2)) →
            (∃ j₀ : ℕ, ∀ j ≥ j₀,
              (∀ (q : ℝ) (hq : 0 < q), q ≤ a → intrinsicTestSet T j q hq = ∅) ∧
              intrinsicWienerTerm hn p (Or.inr hp) T a ha j = 0) ∧
            Summable (intrinsicWienerTerm hn p (Or.inr hp) T a ha)) ∧
          ∀ qs : ℝ, 0 < qs → 4 * C * 4 ^ (1 / p.val) ≤ qs ^ ((p.val - 2) / p.val) →
            ∀ (a : ℝ) (ha : 0 < a), qs / η ≤ a →
              ∀ j : ℕ, 3 ≤ j → qs ≤ intrinsicWienerTerm hn p (Or.inr hp) T a ha j
```

<a id="theorem-pparabolic-criticalheightcertificate-summable-below-3d9306df"></a>
### `PParabolic.CriticalHeightCertificate.summable_below`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/PowerDomain.lean`](../../PParabolic/Examples/API/PowerDomain.lean#L207)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Proposition 8.5(iii), small-height summability.

**Docstring**

The intrinsic Wiener terms are summable below the critical height.

Let $`n\ge2`$, $`2\lt p\lt n`$, and $`C_\ast\gt 0`$, and let $`c`$ be a critical-height certificate. Suppose $`C\gt 0`$ and an intrinsic datum $`T`$ has domain $`\{(x,t):-1\lt t\lt 0,\ |x|\lt C(-t)^{1/p}\}`$ and threshold $`C_\ast`$. For every positive height $`a\lt (2C^p)^{1/(p-2)}`$, the sequence of intrinsic Wiener terms `intrinsicWienerTerm` for $`T`$ and $`a`$ is summable. The intrinsic-data package also requires an open bounded domain with the origin on its boundary, a scale greater than four, and a positive threshold.

```lean
theorem CriticalHeightCertificate.summable_below {n : ℕ} {hn : 2 ≤ n}
    {p : Exponent} {hp : 2 < p.val} {hpn : p.val < n} {Cstar : ℝ} {hCstar : 0 < Cstar}
    (c : CriticalHeightCertificate hn p hp hpn Cstar hCstar)
    (C : ℝ) (hC : 0 < C) (T : IntrinsicData n p)
    (hT : T.theta = PParabolic.Examples.powerDomain (n := n) C (1/p.val))
    (hthreshold : T.threshold = Cstar) (a : ℝ) (ha : 0 < a)
    (hbelow : a < Examples.powerDomainCriticalHeight p C) :
    Summable (intrinsicWienerTerm hn p (Or.inr hp) T a ha)
```

<a id="theorem-pparabolic-examples-cuspdomain-regular-iff-4e818f08"></a>
### `PParabolic.Examples.cuspDomain_regular_iff`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/Cusp.lean`](../../PParabolic/Examples/API/Cusp.lean#L49)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Proposition 8.12, regularity conclusion; earlier [\[AP26, Theorem 1.1 and Theorems 3.1 and 4.1\]](../REFERENCES.md#ref-ap26).

**Docstring**

The origin of the cusp domain is regular exactly when its spatial exponent is at least `p`.

Let $`n\ge2`$, $`2\lt p\lt n`$, and $`l,\theta\gt 0`$. Set $`\Theta=\{(x,t):0\lt -t\lt \theta|x|^l\lt \theta\}`$. Every boundary point of $`\Theta`$ representing the origin is regular if and only if $`p\le l`$.

```lean
theorem cuspDomain_regular_iff {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.cuspDomain (n := n) l θ)
    ∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 → (IsRegularBoundaryPoint p Θ ζ ↔ p.val ≤ l)
```

<a id="theorem-pparabolic-examples-initialbottom-regular-b15c42cf"></a>
### `PParabolic.Examples.initialBottom_regular`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/InitialBottom.lean`](../../PParabolic/Examples/API/InitialBottom.lean#L26)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Remark 8.2 with Theorem 6.1, initial-boundary case. The paper cites [\[BBGP, Lemma 3.10, Theorem 3.9 and Proposition 5.3\]](../REFERENCES.md#ref-bbgp) jointly for the examples in the remark.

**Docstring**

The initial bottom cylinder is regular at the origin.

Let $`n\ge2`$, let $`p`$ lie in the Wiener range $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$, and require $`p\lt n`$ if $`p\gt 2`$. For the initial-bottom cylinder $`\Theta=\{(x,t):|x|\lt 1,\ 0\lt t\lt 1\}`$, every boundary point representing the origin is regular for the $`p`$-parabolic Perron problem.

```lean
theorem initialBottom_regular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) :
    let Θ : Set (Space n × ℝ) := initialBottomCylinder (n := n)
    ∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 → IsRegularBoundaryPoint p Θ ζ
```

<a id="theorem-pparabolic-examples-isbounded-cuspdomain-461144b7"></a>
### `PParabolic.Examples.isBounded_cuspDomain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/Cusp.lean`](../../PParabolic/Examples/API/Cusp.lean#L33)

**Docstring**

The cusp domain is bounded for positive shape parameters.

Let $`n\ge2`$, $`2\lt p\lt n`$, and $`l,\theta\gt 0`$. The cusp domain $`\Theta=\{(x,t):0\lt -t\lt \theta|x|^l\lt \theta\}`$ is bounded.

```lean
theorem isBounded_cuspDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.cuspDomain (n := n) l θ)
    Bornology.IsBounded Θ
```

<a id="theorem-pparabolic-examples-isbounded-exteriorconecylinder-4a862667"></a>
### `PParabolic.Examples.isBounded_exteriorConeCylinder`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/ExteriorCone.lean`](../../PParabolic/Examples/API/ExteriorCone.lean#L56)

**Docstring**

The cylinder associated with an exterior cone domain is bounded.

Let $`n\ge2`$, let $`p`$ lie in the Wiener range $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$, and require $`p\lt n`$ if $`p\gt 2`$. Let $`D\subset\mathbb R^n`$ be open and bounded with $`0\in\partial D`$. Suppose $`e`$ is a unit vector, $`r_0\gt 0`$, $`0\lt \alpha\le\pi/2`$, and every $`x`$ with $`|x|\lt r_0`$ and $`\cos(\alpha)|x|\le\langle x,e\rangle`$ lies outside $`D`$. Then the cylinder $`\Theta=D\times(-1,1)`$ is bounded.

```lean
theorem isBounded_exteriorConeCylinder {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n)
    (D : Set (Space n)) (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    (hD0 : (0 : Space n) ∈ frontier D)
    (e : Space n) (he : spatialLength e = 1) (α r₀ : ℝ) (hα : 0 < α) (hα2 : α ≤ Real.pi / 2)
    (hr₀ : 0 < r₀)
    (hcone : ∀ x : Space n, spatialLength x < r₀ →
      Real.cos α * spatialLength x ≤ ∑ i, x i * e i → x ∉ D) :
    let Θ : Set (Space n × ℝ) := exteriorConeCylinder D
    Bornology.IsBounded Θ
```

<a id="theorem-pparabolic-examples-isbounded-initialbottomcylinder-cce44ef2"></a>
### `PParabolic.Examples.isBounded_initialBottomCylinder`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/InitialBottom.lean`](../../PParabolic/Examples/API/InitialBottom.lean#L42)

**Docstring**

The initial bottom cylinder is bounded.

Let $`n\ge2`$, let $`p`$ lie in the Wiener range $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$, and require $`p\lt n`$ if $`p\gt 2`$. The initial-bottom cylinder $`\Theta=\{(x,t):|x|\lt 1,\ 0\lt t\lt 1\}`$ is bounded.

```lean
theorem isBounded_initialBottomCylinder {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) :
    let Θ : Set (Space n × ℝ) := initialBottomCylinder (n := n)
    Bornology.IsBounded Θ
```

<a id="theorem-pparabolic-examples-isbounded-lipschitzcriticaldomain-cacca25b"></a>
### `PParabolic.Examples.isBounded_lipschitzCriticalDomain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/CriticalDomain.lean`](../../PParabolic/Examples/API/CriticalDomain.lean#L35)

**Docstring**

The critical Lipschitz domain is bounded in the degenerate range.

Let $`n\ge2`$, $`2\lt p\lt n`$, and $`M\gt 0`$. The critical Lipschitz domain $`\Theta=\{(x,t):|x|\lt 1,\ -1\lt t\lt 1,\ -M|t|^{1/p}\lt x_n\}`$ is bounded.

```lean
theorem isBounded_lipschitzCriticalDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (M : ℝ) (hM : 0 < M) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.lipschitzCriticalDomain hn p M)
    Bornology.IsBounded Θ
```

<a id="theorem-pparabolic-examples-isbounded-lipschitzcriticaldomain-singular-3971be39"></a>
### `PParabolic.Examples.isBounded_lipschitzCriticalDomain_singular`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/CriticalDomain.lean`](../../PParabolic/Examples/API/CriticalDomain.lean#L95)

**Docstring**

The critical Lipschitz domain is bounded in the singular range.

Let $`n\ge2`$, $`2n/(n+1)\lt p\lt 2`$, and $`M\gt 0`$. The critical Lipschitz domain $`\Theta=\{(x,t):|x|\lt 1,\ -1\lt t\lt 1,\ -M|t|^{1/p}\lt x_n\}`$ is bounded.

```lean
theorem isBounded_lipschitzCriticalDomain_singular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (M : ℝ) (hM : 0 < M) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.lipschitzCriticalDomain hn p M)
    Bornology.IsBounded Θ
```

<a id="theorem-pparabolic-examples-isbounded-logarithmictubedomain-879ade7d"></a>
### `PParabolic.Examples.isBounded_logarithmicTubeDomain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/LogTube.lean`](../../PParabolic/Examples/API/LogTube.lean#L44)

**Docstring**

The logarithmically shrinking tube is bounded.

Let $`n\ge2`$, let $`p`$ lie in the Wiener range $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$, and require $`p\lt n`$ if $`p\gt 2`$. For $`\gamma\gt 0`$, the logarithmic tube $`\Theta=\{(x,t):-1\lt t\lt 0,\ |x|\lt (-t)^{1/p}[\log(e/(-t))]^{-\gamma}\}`$ is bounded.

```lean
theorem isBounded_logarithmicTubeDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) (γ : ℝ) (hγ : 0 < γ) :
    let Θ : Set (Space n × ℝ) :=
      logarithmicTubeDomain (n := n) p γ
    Bornology.IsBounded Θ
```

<a id="theorem-pparabolic-examples-isbounded-powerdomain-8e21cbfd"></a>
### `PParabolic.Examples.isBounded_powerDomain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/PowerDomain.lean`](../../PParabolic/Examples/API/PowerDomain.lean#L35)

**Docstring**

The power domain is bounded for positive coefficient and exponent in the degenerate range.

Let $`n\ge2`$, $`2\lt p\lt n`$, and $`C,\beta\gt 0`$. The power domain $`\Theta=\{(x,t):-1\lt t\lt 0,\ |x|\lt C(-t)^\beta\}`$ is bounded.

```lean
theorem isBounded_powerDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (C β : ℝ) (hC : 0 < C) (hβ : 0 < β) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.powerDomain (n := n) C β)
    Bornology.IsBounded Θ
```

<a id="theorem-pparabolic-examples-isbounded-powerdomain-singular-ed9529dd"></a>
### `PParabolic.Examples.isBounded_powerDomain_singular`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/PowerDomain.lean`](../../PParabolic/Examples/API/PowerDomain.lean#L69)

**Docstring**

The power domain is bounded for positive coefficient and exponent in the singular range.

Let $`n\ge2`$, $`2n/(n+1)\lt p\lt 2`$, and $`C,\beta\gt 0`$. The power domain $`\Theta=\{(x,t):-1\lt t\lt 0,\ |x|\lt C(-t)^\beta\}`$ is bounded.

```lean
theorem isBounded_powerDomain_singular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (C β : ℝ) (hC : 0 < C)
    (hβ : 0 < β) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.powerDomain (n := n) C β)
    Bornology.IsBounded Θ
```

<a id="theorem-pparabolic-examples-isbounded-terminalcylinder-236a9584"></a>
### `PParabolic.Examples.isBounded_terminalCylinder`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/TerminalSlice.lean`](../../PParabolic/Examples/API/TerminalSlice.lean#L42)

**Docstring**

The terminal cylinder is bounded.

Let $`n\ge2`$, let $`p`$ lie in the Wiener range $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$, and require $`p\lt n`$ if $`p\gt 2`$. The terminal cylinder $`\Theta=\{(x,t):|x|\lt 1,\ -1\lt t\lt 0\}`$ is bounded.

```lean
theorem isBounded_terminalCylinder {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) :
    let Θ : Set (Space n × ℝ) := terminalCylinder (n := n)
    Bornology.IsBounded Θ
```

<a id="theorem-pparabolic-examples-isopen-cuspdomain-b4ea056b"></a>
### `PParabolic.Examples.isOpen_cuspDomain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/Cusp.lean`](../../PParabolic/Examples/API/Cusp.lean#L25)

**Docstring**

The cusp domain is open for positive shape parameters.

Let $`n\ge2`$, $`2\lt p\lt n`$, and $`l,\theta\gt 0`$. The cusp domain $`\Theta=\{(x,t):0\lt -t\lt \theta|x|^l\lt \theta\}`$ is open.

```lean
theorem isOpen_cuspDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.cuspDomain (n := n) l θ)
    IsOpen Θ
```

<a id="theorem-pparabolic-examples-isopen-exteriorconecylinder-9054ef21"></a>
### `PParabolic.Examples.isOpen_exteriorConeCylinder`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/ExteriorCone.lean`](../../PParabolic/Examples/API/ExteriorCone.lean#L41)

**Docstring**

The cylinder associated with an exterior cone domain is open.

Let $`n\ge2`$, let $`p`$ lie in the Wiener range $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$, and require $`p\lt n`$ if $`p\gt 2`$. Let $`D\subset\mathbb R^n`$ be open and bounded with $`0\in\partial D`$. Suppose $`e`$ is a unit vector, $`r_0\gt 0`$, $`0\lt \alpha\le\pi/2`$, and every $`x`$ with $`|x|\lt r_0`$ and $`\cos(\alpha)|x|\le\langle x,e\rangle`$ lies outside $`D`$. Then $`\Theta=D\times(-1,1)`$ is open.

```lean
theorem isOpen_exteriorConeCylinder {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n)
    (D : Set (Space n)) (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    (hD0 : (0 : Space n) ∈ frontier D)
    (e : Space n) (he : spatialLength e = 1) (α r₀ : ℝ) (hα : 0 < α) (hα2 : α ≤ Real.pi / 2)
    (hr₀ : 0 < r₀)
    (hcone : ∀ x : Space n, spatialLength x < r₀ →
      Real.cos α * spatialLength x ≤ ∑ i, x i * e i → x ∉ D) :
    let Θ : Set (Space n × ℝ) := exteriorConeCylinder D
    IsOpen Θ
```

<a id="theorem-pparabolic-examples-isopen-initialbottomcylinder-a967d3e8"></a>
### `PParabolic.Examples.isOpen_initialBottomCylinder`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/InitialBottom.lean`](../../PParabolic/Examples/API/InitialBottom.lean#L34)

**Docstring**

The initial bottom cylinder is open.

Let $`n\ge2`$, let $`p`$ lie in the Wiener range $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$, and require $`p\lt n`$ if $`p\gt 2`$. The initial-bottom cylinder $`\Theta=\{(x,t):|x|\lt 1,\ 0\lt t\lt 1\}`$ is open.

```lean
theorem isOpen_initialBottomCylinder {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) :
    let Θ : Set (Space n × ℝ) := initialBottomCylinder (n := n)
    IsOpen Θ
```

<a id="theorem-pparabolic-examples-isopen-lipschitzcriticaldomain-3b920270"></a>
### `PParabolic.Examples.isOpen_lipschitzCriticalDomain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/CriticalDomain.lean`](../../PParabolic/Examples/API/CriticalDomain.lean#L27)

**Docstring**

The critical Lipschitz domain is open in the degenerate range.

Let $`n\ge2`$, $`2\lt p\lt n`$, and $`M\gt 0`$. The critical Lipschitz domain $`\Theta=\{(x,t):|x|\lt 1,\ -1\lt t\lt 1,\ -M|t|^{1/p}\lt x_n\}`$ is open.

```lean
theorem isOpen_lipschitzCriticalDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (M : ℝ) (hM : 0 < M) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.lipschitzCriticalDomain hn p M)
    IsOpen Θ
```

<a id="theorem-pparabolic-examples-isopen-lipschitzcriticaldomain-singular-856c6f68"></a>
### `PParabolic.Examples.isOpen_lipschitzCriticalDomain_singular`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/CriticalDomain.lean`](../../PParabolic/Examples/API/CriticalDomain.lean#L87)

**Docstring**

The critical Lipschitz domain is open in the singular range.

Let $`n\ge2`$, $`2n/(n+1)\lt p\lt 2`$, and $`M\gt 0`$. The critical Lipschitz domain $`\Theta=\{(x,t):|x|\lt 1,\ -1\lt t\lt 1,\ -M|t|^{1/p}\lt x_n\}`$ is open.

```lean
theorem isOpen_lipschitzCriticalDomain_singular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (M : ℝ) (hM : 0 < M) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.lipschitzCriticalDomain hn p M)
    IsOpen Θ
```

<a id="theorem-pparabolic-examples-isopen-logarithmictubedomain-5b4ebcf2"></a>
### `PParabolic.Examples.isOpen_logarithmicTubeDomain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/LogTube.lean`](../../PParabolic/Examples/API/LogTube.lean#L35)

**Docstring**

The logarithmically shrinking tube is open.

Let $`n\ge2`$, let $`p`$ lie in the Wiener range $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$, and require $`p\lt n`$ if $`p\gt 2`$. For $`\gamma\gt 0`$, the logarithmic tube $`\Theta=\{(x,t):-1\lt t\lt 0,\ |x|\lt (-t)^{1/p}[\log(e/(-t))]^{-\gamma}\}`$ is open.

```lean
theorem isOpen_logarithmicTubeDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) (γ : ℝ) (hγ : 0 < γ) :
    let Θ : Set (Space n × ℝ) :=
      logarithmicTubeDomain (n := n) p γ
    IsOpen Θ
```

<a id="theorem-pparabolic-examples-isopen-powerdomain-803d8e93"></a>
### `PParabolic.Examples.isOpen_powerDomain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/PowerDomain.lean`](../../PParabolic/Examples/API/PowerDomain.lean#L27)

**Docstring**

The power domain is open for positive coefficient and exponent in the degenerate range.

Let $`n\ge2`$, $`2\lt p\lt n`$, and $`C,\beta\gt 0`$. The power domain $`\Theta=\{(x,t):-1\lt t\lt 0,\ |x|\lt C(-t)^\beta\}`$ is open.

```lean
theorem isOpen_powerDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (C β : ℝ) (hC : 0 < C) (hβ : 0 < β) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.powerDomain (n := n) C β)
    IsOpen Θ
```

<a id="theorem-pparabolic-examples-isopen-powerdomain-singular-3a459f32"></a>
### `PParabolic.Examples.isOpen_powerDomain_singular`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/PowerDomain.lean`](../../PParabolic/Examples/API/PowerDomain.lean#L60)

**Docstring**

The power domain is open for positive coefficient and exponent in the singular range.

Let $`n\ge2`$, $`2n/(n+1)\lt p\lt 2`$, and $`C,\beta\gt 0`$. The power domain $`\Theta=\{(x,t):-1\lt t\lt 0,\ |x|\lt C(-t)^\beta\}`$ is open.

```lean
theorem isOpen_powerDomain_singular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (C β : ℝ) (hC : 0 < C)
    (hβ : 0 < β) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.powerDomain (n := n) C β)
    IsOpen Θ
```

<a id="theorem-pparabolic-examples-isopen-smalltubedomain-bbbac5c4"></a>
### `PParabolic.Examples.isOpen_smallTubeDomain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/SmallTube.lean`](../../PParabolic/Examples/API/SmallTube.lean#L36)

**Docstring**

A tube with a continuous positive radius is open.

Let $`n\ge2`$ and $`2\lt p\lt n`$. Let $`\zeta:\mathbb R\to\mathbb R`$ be positive and continuous on $`(-1,0)`$, with $`\zeta(t)/(-t)^{1/p}\to0`$ as $`t\to0^-`$, and suppose $`\Theta=\{(x,t):-1\lt t\lt 0,\ |x|\lt \zeta(t)\}`$ is bounded. Then $`\Theta`$ is open.

```lean
theorem isOpen_smallTubeDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (ζ : ℝ → ℝ)
    (hζpos : ∀ t ∈ Set.Ioo (-1 : ℝ) 0, 0 < ζ t) (hζc : ContinuousOn ζ (Set.Ioo (-1) 0))
    (hζo : Tendsto (fun t => ζ t / (-t) ^ (1 / p.val)) (𝓝[<] 0) (𝓝 0))
    (hb : Bornology.IsBounded (smallTubeDomain (n := n) ζ)) :
    let Θ : Set (Space n × ℝ) := smallTubeDomain (n := n) ζ
    IsOpen Θ
```

<a id="theorem-pparabolic-examples-isopen-terminalcylinder-5998fa65"></a>
### `PParabolic.Examples.isOpen_terminalCylinder`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/TerminalSlice.lean`](../../PParabolic/Examples/API/TerminalSlice.lean#L34)

**Docstring**

The terminal cylinder is open.

Let $`n\ge2`$, let $`p`$ lie in the Wiener range $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$, and require $`p\lt n`$ if $`p\gt 2`$. The terminal cylinder $`\Theta=\{(x,t):|x|\lt 1,\ -1\lt t\lt 0\}`$ is open.

```lean
theorem isOpen_terminalCylinder {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) :
    let Θ : Set (Space n × ℝ) := terminalCylinder (n := n)
    IsOpen Θ
```

<a id="theorem-pparabolic-examples-lipschitzcriticaldomain-not-regular-7f60f995"></a>
### `PParabolic.Examples.lipschitzCriticalDomain_not_regular`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/CriticalDomain.lean`](../../PParabolic/Examples/API/CriticalDomain.lean#L51)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Proposition 8.9, irregularity conclusion, with Theorem 6.1.

**Docstring**

The origin is irregular for the critical Lipschitz domain in the degenerate range.

Let $`n\ge2`$, $`2\lt p\lt n`$, and $`M\gt 0`$, and set $`\Theta=\{(x,t):|x|\lt 1,\ -1\lt t\lt 1,\ -M|t|^{1/p}\lt x_n\}`$. Every $`\zeta\in\partial\Theta`$ representing the origin is not a regular boundary point for the $`p`$-parabolic Perron problem.

```lean
theorem lipschitzCriticalDomain_not_regular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (M : ℝ) (hM : 0 < M) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.lipschitzCriticalDomain hn p M)
    (∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 → ¬ IsRegularBoundaryPoint p Θ ζ)
```

<a id="theorem-pparabolic-examples-lipschitzcriticaldomain-regular-singular-609409e1"></a>
### `PParabolic.Examples.lipschitzCriticalDomain_regular_singular`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/CriticalDomain.lean`](../../PParabolic/Examples/API/CriticalDomain.lean#L111)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Subsection 8.3 with Theorem 6.1, singular critical-domain case.

**Docstring**

The origin is regular for the critical Lipschitz domain in the singular range.

Let $`n\ge2`$, $`2n/(n+1)\lt p\lt 2`$, and $`M\gt 0`$, and set $`\Theta=\{(x,t):|x|\lt 1,\ -1\lt t\lt 1,\ -M|t|^{1/p}\lt x_n\}`$. Every boundary point of $`\Theta`$ representing the origin is regular for the $`p`$-parabolic Perron problem.

```lean
theorem lipschitzCriticalDomain_regular_singular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (M : ℝ) (hM : 0 < M) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.lipschitzCriticalDomain hn p M)
    ∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 → IsRegularBoundaryPoint p Θ ζ
```

<a id="theorem-pparabolic-examples-lipschitzgraph-regular-singular-08c71b6b"></a>
### `PParabolic.Examples.lipschitzGraph_regular_singular`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/LipschitzGraph.lean`](../../PParabolic/Examples/API/LipschitzGraph.lean#L43)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Subsection 8.3 with Theorem 6.1, singular graph case.

**Docstring**

A local Lipschitz graph with time exponent at least `1 / p` has a regular origin
in the singular Wiener range.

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

<a id="theorem-pparabolic-examples-nonintrinsiccapacityseries-diverges-d0f6c490"></a>
### `PParabolic.Examples.nonintrinsicCapacitySeries_diverges`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/Nonintrinsic.lean`](../../PParabolic/Examples/API/Nonintrinsic.lean#L25)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Remark 8.6, series-divergence claim.

**Docstring**

The nonintrinsic capacity series diverges at every positive height and positive power.

Let $`n\ge2`$, $`2\lt p\lt n`$, and $`C\gt 0`$ satisfy $`C4^{1/p}\le1/4`$. Set $`\Theta=\{(x,t):-1\lt t\lt 0,\ |x|\lt C(-t)^{1/p}\}`$. For every intrinsic datum $`T`$ with domain $`\Theta`$, every $`a\gt 0`$, and every $`\theta\gt 0`$, the sequence whose $`j`$th term is zero for $`j\lt 3`$ and $`\left(c_j/[a(2^{-j})^{n/p}]\right)^\theta`$ for $`j\ge3`$ is not summable, where $`c_j`$ is the real-valued intrinsic capacity `capc_a` for $`T`$, height $`a`$, index $`j`$, and increment $`1`$. The intrinsic-data package also requires an open bounded domain with the origin on its boundary, a scale greater than four, and a positive threshold.

```lean
theorem nonintrinsicCapacitySeries_diverges {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (C : ℝ) (hC : 0 < C)
    (hC4 : C * 4 ^ (1 / p.val) ≤ 1 / 4) :
    let Θ : Set (Space n × ℝ) := powerDomain (n := n) C (1 / p.val)
    ∀ T : IntrinsicData n p, T.theta = Θ → ∀ (a : ℝ) (ha : 0 < a) (θ : ℝ), 0 < θ →
      ¬ Summable (fun j => if 3 ≤ j then
        (Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j 1 one_pos /
          (a * intrinsicTime j ^ ((n : ℝ) / p.val))) ^ θ else 0)
```

<a id="theorem-pparabolic-examples-not-isregularboundarypoint-nonintrinsiccapacityseries-diverges-03b4be48"></a>
### `PParabolic.Examples.not_isRegularBoundaryPoint_nonintrinsicCapacitySeries_diverges`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/Nonintrinsic.lean`](../../PParabolic/Examples/API/Nonintrinsic.lean#L52)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Remark 8.6, irregularity claim, by Proposition 8.5(iii) with Theorem 6.1; earlier [\[BBG, Theorem 1.1(a)\]](../REFERENCES.md#ref-bbg).

**Docstring**

The origin of the critical power domain is irregular despite its divergent capacity series.

Let $`n\ge2`$, $`2\lt p\lt n`$, and $`C\gt 0`$ satisfy $`C4^{1/p}\le1/4`$. For $`\Theta=\{(x,t):-1\lt t\lt 0,\ |x|\lt C(-t)^{1/p}\}`$, every boundary point representing the origin is not regular for the $`p`$-parabolic Perron problem.

```lean
theorem not_isRegularBoundaryPoint_nonintrinsicCapacitySeries_diverges {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (hpn : p.val < n)
    (C : ℝ) (hC : 0 < C) (hC4 : C * 4 ^ (1 / p.val) ≤ 1 / 4) :
    let Θ : Set (Space n × ℝ) := powerDomain (n := n) C (1 / p.val)
    ∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 → ¬ IsRegularBoundaryPoint p Θ ζ
```

<a id="theorem-pparabolic-examples-powerdomain-critical-heights-384814d8"></a>
### `PParabolic.Examples.powerDomain_critical_heights`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/PowerDomain.lean`](../../PParabolic/Examples/API/PowerDomain.lean#L254)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Proposition 8.5(iii).

**Docstring**

A power domain admits a certificate for both critical-height regimes.

Let $`n\ge2`$, $`2\lt p\lt n`$, and $`C_\ast\gt 0`$. There exists a critical-height certificate for these parameters, giving a common reception factor for the small- and large-height estimates on the power domain.

```lean
theorem Examples.powerDomain_critical_heights {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (Cstar : ℝ) (hCstar : 0 < Cstar) :
    Nonempty (CriticalHeightCertificate hn p hp hpn Cstar hCstar)
```

<a id="theorem-pparabolic-examples-powerdomain-regular-iff-singular-7b1273b7"></a>
### `PParabolic.Examples.powerDomain_regular_iff_singular`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/PowerDomain.lean`](../../PParabolic/Examples/API/PowerDomain.lean#L87)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Proposition 8.4, regularity conclusion, with Theorem 6.1; earlier [\[BBG, Theorem 1.1(c)\]](../REFERENCES.md#ref-bbg) away from the critical exponent.

**Docstring**

The origin of a singular power domain is regular exactly at or above the critical exponent.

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

<a id="theorem-pparabolic-examples-series-lipschitzcriticaldomain-not-regular-b13fd98d"></a>
### `PParabolic.Examples.series_lipschitzCriticalDomain_not_regular`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/CriticalDomain.lean`](../../PParabolic/Examples/API/CriticalDomain.lean#L59)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Proposition 8.9, series conclusions.

**Docstring**

The intrinsic series converges at small heights and diverges at all sufficiently large heights.

Let $`n\ge2`$, $`2\lt p\lt n`$, and $`M\gt 0`$, and set $`\Theta=\{(x,t):|x|\lt 1,\ -1\lt t\lt 1,\ -M|t|^{1/p}\lt x_n\}`$. For every intrinsic datum $`T`$ with domain $`\Theta`$, the intrinsic Wiener terms are summable at each height $`0\lt a\lt (2M^p)^{1/(p-2)}`$ and are eventually zero there; moreover, there is $`a_0\gt 0`$ such that for every $`a\ge a_0`$ the sequence of intrinsic Wiener terms is not summable. The intrinsic-data package also requires an open bounded domain with the origin on its boundary, a scale greater than four, and a positive threshold.

```lean
theorem series_lipschitzCriticalDomain_not_regular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (M : ℝ) (hM : 0 < M) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.lipschitzCriticalDomain hn p M)
    ∀ T : IntrinsicData n p, T.theta = Θ →
        (∀ (a : ℝ) (ha : 0 < a), a < (2 * M ^ p.val) ^ (1 / (p.val - 2)) →
          (∃ j₀ : ℕ, ∀ j ≥ j₀, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j = 0) ∧
          Summable (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha)) ∧
        ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ (a : ℝ) (ha : 0 < a), a₀ ≤ a →
          ¬ Summable (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha)
```

<a id="theorem-pparabolic-examples-series-terminalslice-not-regular-53e52a30"></a>
### `PParabolic.Examples.series_terminalSlice_not_regular`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/TerminalSlice.lean`](../../PParabolic/Examples/API/TerminalSlice.lean#L58)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Remark 8.3, series-convergence claim; terminal-slice example in [\[BBGP, Section 4\]](../REFERENCES.md#ref-bbgp).

**Docstring**

The intrinsic Wiener series on the terminal cylinder is summable at every positive height.

Let $`n\ge2`$, let $`p`$ lie in the Wiener range $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$, and require $`p\lt n`$ if $`p\gt 2`$. For every intrinsic datum $`T`$ with domain $`\Theta=\{(x,t):|x|\lt 1,\ -1\lt t\lt 0\}`$ and every height $`a\gt 0`$, the sequence of intrinsic Wiener terms `intrinsicWienerTerm` is summable. The intrinsic-data package also requires an open bounded domain with the origin on its boundary and a positive threshold; its scale exceeds four and equals eight in the singular range.

```lean
theorem series_terminalSlice_not_regular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) :
    let Θ : Set (Space n × ℝ) := terminalCylinder (n := n)
    ∀ T : IntrinsicData n p, T.theta = Θ → ∀ (a : ℝ) (ha : 0 < a),
        Summable (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha)
```

<a id="theorem-pparabolic-examples-smalltube-regular-degenerate-924077c7"></a>
### `PParabolic.Examples.smallTube_regular_degenerate`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/SmallTube.lean`](../../PParabolic/Examples/API/SmallTube.lean#L25)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Remark 8.7 with Theorem 6.1, degenerate small-radius case; earlier [\[BBG, Theorem 6.1\]](../REFERENCES.md#ref-bbg).

**Docstring**

A bounded tube whose radius is below the intrinsic scale is regular at the origin.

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

<a id="theorem-pparabolic-examples-terminalslice-not-regular-cba60c69"></a>
### `PParabolic.Examples.terminalSlice_not_regular`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/TerminalSlice.lean`](../../PParabolic/Examples/API/TerminalSlice.lean#L26)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Remark 8.3, irregularity claim, obtained from convergence of the series and Theorem 6.1. The paper discusses this terminal-slice example in [\[BBGP, Section 4\]](../REFERENCES.md#ref-bbgp); its alternative direct Perron argument uses [\[BBGP, Lemma 2.7\]](../REFERENCES.md#ref-bbgp) to place the weak supersolution in the upper class.

**Docstring**

The origin is irregular for the terminal cylinder.

Let $`n\ge2`$, let $`p`$ lie in the Wiener range $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$, and require $`p\lt n`$ if $`p\gt 2`$. For the terminal cylinder $`\Theta=\{(x,t):|x|\lt 1,\ -1\lt t\lt 0\}`$, every boundary point representing the origin is not regular for the $`p`$-parabolic Perron problem.

```lean
theorem terminalSlice_not_regular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) :
    let Θ : Set (Space n × ℝ) := terminalCylinder (n := n)
    (∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 → ¬ IsRegularBoundaryPoint p Θ ζ)
```

<a id="theorem-pparabolic-examples-zero-mem-frontier-cuspdomain-add82393"></a>
### `PParabolic.Examples.zero_mem_frontier_cuspDomain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/Cusp.lean`](../../PParabolic/Examples/API/Cusp.lean#L41)

**Docstring**

The origin lies on the boundary of the cusp domain.

Let $`n\ge2`$, $`2\lt p\lt n`$, and $`l,\theta\gt 0`$. The origin belongs to the boundary of $`\Theta=\{(x,t):0\lt -t\lt \theta|x|^l\lt \theta\}`$.

```lean
theorem zero_mem_frontier_cuspDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.cuspDomain (n := n) l θ)
    (0 : Space n × ℝ) ∈ frontier Θ
```

<a id="theorem-pparabolic-examples-zero-mem-frontier-exteriorconecylinder-779933ca"></a>
### `PParabolic.Examples.zero_mem_frontier_exteriorConeCylinder`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/ExteriorCone.lean`](../../PParabolic/Examples/API/ExteriorCone.lean#L71)

**Docstring**

The origin lies on the boundary of the exterior cone cylinder.

Let $`n\ge2`$, let $`p`$ lie in the Wiener range $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$, and require $`p\lt n`$ if $`p\gt 2`$. Let $`D\subset\mathbb R^n`$ be open and bounded with $`0\in\partial D`$. Suppose $`e`$ is a unit vector, $`r_0\gt 0`$, $`0\lt \alpha\le\pi/2`$, and every $`x`$ with $`|x|\lt r_0`$ and $`\cos(\alpha)|x|\le\langle x,e\rangle`$ lies outside $`D`$. The origin belongs to the boundary of $`\Theta=D\times(-1,1)`$.

```lean
theorem zero_mem_frontier_exteriorConeCylinder {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n)
    (D : Set (Space n)) (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    (hD0 : (0 : Space n) ∈ frontier D)
    (e : Space n) (he : spatialLength e = 1) (α r₀ : ℝ) (hα : 0 < α) (hα2 : α ≤ Real.pi / 2)
    (hr₀ : 0 < r₀)
    (hcone : ∀ x : Space n, spatialLength x < r₀ →
      Real.cos α * spatialLength x ≤ ∑ i, x i * e i → x ∉ D) :
    let Θ : Set (Space n × ℝ) := exteriorConeCylinder D
    (0 : Space n × ℝ) ∈ frontier Θ
```

<a id="theorem-pparabolic-examples-zero-mem-frontier-initialbottomcylinder-028773e1"></a>
### `PParabolic.Examples.zero_mem_frontier_initialBottomCylinder`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/InitialBottom.lean`](../../PParabolic/Examples/API/InitialBottom.lean#L50)

**Docstring**

The origin lies on the boundary of the initial bottom cylinder.

Let $`n\ge2`$, let $`p`$ lie in the Wiener range $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$, and require $`p\lt n`$ if $`p\gt 2`$. The origin belongs to the boundary of the initial-bottom cylinder $`\Theta=\{(x,t):|x|\lt 1,\ 0\lt t\lt 1\}`$.

```lean
theorem zero_mem_frontier_initialBottomCylinder {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) :
    let Θ : Set (Space n × ℝ) := initialBottomCylinder (n := n)
    (0 : Space n × ℝ) ∈ frontier Θ
```

<a id="theorem-pparabolic-examples-zero-mem-frontier-lipschitzcriticaldomain-2a0e0ceb"></a>
### `PParabolic.Examples.zero_mem_frontier_lipschitzCriticalDomain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/CriticalDomain.lean`](../../PParabolic/Examples/API/CriticalDomain.lean#L43)

**Docstring**

The origin lies on the boundary of the critical Lipschitz domain.

Let $`n\ge2`$, $`2\lt p\lt n`$, and $`M\gt 0`$. The origin belongs to the boundary of the critical Lipschitz domain $`\Theta=\{(x,t):|x|\lt 1,\ -1\lt t\lt 1,\ -M|t|^{1/p}\lt x_n\}`$.

```lean
theorem zero_mem_frontier_lipschitzCriticalDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (M : ℝ) (hM : 0 < M) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.lipschitzCriticalDomain hn p M)
    (0 : Space n × ℝ) ∈ frontier Θ
```

<a id="theorem-pparabolic-examples-zero-mem-frontier-lipschitzcriticaldomain-singular-d1e1573c"></a>
### `PParabolic.Examples.zero_mem_frontier_lipschitzCriticalDomain_singular`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/CriticalDomain.lean`](../../PParabolic/Examples/API/CriticalDomain.lean#L103)

**Docstring**

The origin lies on the boundary of the critical Lipschitz domain in the singular range.

Let $`n\ge2`$, $`2n/(n+1)\lt p\lt 2`$, and $`M\gt 0`$. The origin belongs to the boundary of the critical Lipschitz domain $`\Theta=\{(x,t):|x|\lt 1,\ -1\lt t\lt 1,\ -M|t|^{1/p}\lt x_n\}`$.

```lean
theorem zero_mem_frontier_lipschitzCriticalDomain_singular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (M : ℝ) (hM : 0 < M) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.lipschitzCriticalDomain hn p M)
    (0 : Space n × ℝ) ∈ frontier Θ
```

<a id="theorem-pparabolic-examples-zero-mem-frontier-logarithmictubedomain-acd73828"></a>
### `PParabolic.Examples.zero_mem_frontier_logarithmicTubeDomain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/LogTube.lean`](../../PParabolic/Examples/API/LogTube.lean#L53)

**Docstring**

The origin lies on the boundary of the logarithmically shrinking tube.

Let $`n\ge2`$, let $`p`$ lie in the Wiener range $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$, and require $`p\lt n`$ if $`p\gt 2`$. For $`\gamma\gt 0`$, the origin belongs to the boundary of the logarithmic tube $`\Theta=\{(x,t):-1\lt t\lt 0,\ |x|\lt (-t)^{1/p}[\log(e/(-t))]^{-\gamma}\}`$.

```lean
theorem zero_mem_frontier_logarithmicTubeDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) (γ : ℝ) (hγ : 0 < γ) :
    let Θ : Set (Space n × ℝ) :=
      logarithmicTubeDomain (n := n) p γ
    (0 : Space n × ℝ) ∈ frontier Θ
```

<a id="theorem-pparabolic-examples-zero-mem-frontier-powerdomain-d4aa9805"></a>
### `PParabolic.Examples.zero_mem_frontier_powerDomain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/PowerDomain.lean`](../../PParabolic/Examples/API/PowerDomain.lean#L43)

**Docstring**

The origin lies on the frontier of the power domain in the degenerate range.

Let $`n\ge2`$, $`2\lt p\lt n`$, and $`C,\beta\gt 0`$. The origin belongs to the boundary of the power domain $`\Theta=\{(x,t):-1\lt t\lt 0,\ |x|\lt C(-t)^\beta\}`$.

```lean
theorem zero_mem_frontier_powerDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (C β : ℝ) (hC : 0 < C) (hβ : 0 < β) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.powerDomain (n := n) C β)
    (0 : Space n × ℝ) ∈ frontier Θ
```

<a id="theorem-pparabolic-examples-zero-mem-frontier-powerdomain-singular-0425d9a9"></a>
### `PParabolic.Examples.zero_mem_frontier_powerDomain_singular`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/PowerDomain.lean`](../../PParabolic/Examples/API/PowerDomain.lean#L78)

**Docstring**

The origin lies on the frontier of the power domain in the singular range.

Let $`n\ge2`$, $`2n/(n+1)\lt p\lt 2`$, and $`C,\beta\gt 0`$. The origin belongs to the boundary of the power domain $`\Theta=\{(x,t):-1\lt t\lt 0,\ |x|\lt C(-t)^\beta\}`$.

```lean
theorem zero_mem_frontier_powerDomain_singular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (C β : ℝ) (hC : 0 < C)
    (hβ : 0 < β) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.powerDomain (n := n) C β)
    (0 : Space n × ℝ) ∈ frontier Θ
```

<a id="theorem-pparabolic-examples-zero-mem-frontier-smalltubedomain-fd65e075"></a>
### `PParabolic.Examples.zero_mem_frontier_smallTubeDomain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/SmallTube.lean`](../../PParabolic/Examples/API/SmallTube.lean#L47)

**Docstring**

The origin lies on the boundary of a tube whose radius is below the intrinsic scale.

Let $`n\ge2`$ and $`2\lt p\lt n`$. Let $`\zeta:\mathbb R\to\mathbb R`$ be positive and continuous on $`(-1,0)`$, with $`\zeta(t)/(-t)^{1/p}\to0`$ as $`t\to0^-`$, and suppose $`\Theta=\{(x,t):-1\lt t\lt 0,\ |x|\lt \zeta(t)\}`$ is bounded. The origin belongs to the boundary of $`\Theta`$.

```lean
theorem zero_mem_frontier_smallTubeDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (ζ : ℝ → ℝ)
    (hζpos : ∀ t ∈ Set.Ioo (-1 : ℝ) 0, 0 < ζ t) (hζc : ContinuousOn ζ (Set.Ioo (-1) 0))
    (hζo : Tendsto (fun t => ζ t / (-t) ^ (1 / p.val)) (𝓝[<] 0) (𝓝 0))
    (hb : Bornology.IsBounded (smallTubeDomain (n := n) ζ)) :
    let Θ : Set (Space n × ℝ) := smallTubeDomain (n := n) ζ
    (0 : Space n × ℝ) ∈ frontier Θ
```

<a id="theorem-pparabolic-examples-zero-mem-frontier-terminalcylinder-c9cbc3de"></a>
### `PParabolic.Examples.zero_mem_frontier_terminalCylinder`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/TerminalSlice.lean`](../../PParabolic/Examples/API/TerminalSlice.lean#L50)

**Docstring**

The origin lies on the boundary of the terminal cylinder.

Let $`n\ge2`$, let $`p`$ lie in the Wiener range $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$, and require $`p\lt n`$ if $`p\gt 2`$. The origin belongs to the boundary of the terminal cylinder $`\Theta=\{(x,t):|x|\lt 1,\ -1\lt t\lt 0\}`$.

```lean
theorem zero_mem_frontier_terminalCylinder {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) :
    let Θ : Set (Space n × ℝ) := terminalCylinder (n := n)
    (0 : Space n × ℝ) ∈ frontier Θ
```

<a id="theorem-pparabolic-manuscript-sodacan-classification-2b87f7eb"></a>
### `PParabolic.Manuscript.SodaCan.classification`

**Audit status:** Comparator group: `SodaCanClassification`; included in the release axiom audit.

**Source:** [`PParabolic/Manuscript/SodaCan/Classification.lean`](../../PParabolic/Manuscript/SodaCan/Classification.lean#L25)

**Reference:** AP26, Theorem 1.1.

**Docstring**

Theorem 1.1 of Avelin and Parviainen.

Source arXiv:2610.06497v1, `thm:classification`, main.tex:253-263.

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

<a id="theorem-pparabolic-manuscript-sodacan-exists-irregular-northpole-7ae1063c"></a>
### `PParabolic.Manuscript.SodaCan.exists_irregular_northPole`

**Audit status:** Comparator group: `SodaCanBarriers`; included in the release axiom audit.

**Source:** [`PParabolic/Manuscript/SodaCan/NorthPole.lean`](../../PParabolic/Manuscript/SodaCan/NorthPole.lean#L25)

**Reference:** AP26, Corollary 1.4.

**Docstring**

Corollary 1.4 of Avelin and Parviainen.

Source arXiv:2610.06497v1, `cor:north-pole`, main.tex:293-298.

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

<a id="theorem-pparabolic-manuscript-sodacan-irregular-and-has-traditionalbarrier-5c7af80c"></a>
### `PParabolic.Manuscript.SodaCan.irregular_and_has_traditionalBarrier`

**Audit status:** Comparator group: `SodaCanBarriers`; included in the release axiom audit.

**Source:** [`PParabolic/Manuscript/SodaCan/OneBarrier.lean`](../../PParabolic/Manuscript/SodaCan/OneBarrier.lean#L26)

**Reference:** AP26, Corollary 1.3.

**Docstring**

Corollary 1.3 of Avelin and Parviainen.

Source arXiv:2610.06497v1, `cor:one-barrier`, main.tex:280-289.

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

<a id="theorem-pparabolic-criticalheightcertificate-exists-27cddee1"></a>
### `PParabolic.criticalHeightCertificate_exists`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/PowerDomain.lean`](../../PParabolic/Examples/API/PowerDomain.lean#L132)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Proposition 8.5(iii).

**Docstring**

The power-domain critical-height theorem supplies a common reception factor.

For every $`n\ge2`$, $`2\lt p\lt n`$, and $`C_\ast\gt 0`$, there exists a critical-height certificate for the exponent $`p`$ and threshold $`C_\ast`$.

```lean
theorem criticalHeightCertificate_exists {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (Cstar : ℝ) (hCstar : 0 < Cstar) :
    Nonempty (CriticalHeightCertificate hn p hp hpn Cstar hCstar)
```

## Definitions

<a id="theorem-pparabolic-criticalheightcertificate-04e05e41"></a>
### `PParabolic.CriticalHeightCertificate`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/PowerDomain.lean`](../../PParabolic/Examples/API/PowerDomain.lean#L108)

**Docstring**

A reception factor fixed before the domain coefficient and shared by both height bounds.

Fix $`n\ge2`$, $`2\lt p\lt n`$ and $`C_\ast\gt0`$. For $`j\in\mathbb N`$ and $`q\gt0`$ put $`r_j(q)=(q^{p-2}2^{-j})^{1/p}`$. A critical-height certificate consists of a number $`\eta`$ with $`0\lt\eta\lt1`$ such that the following holds for every $`C\gt0`$ and every intrinsic datum $`T`$ with domain $`\Theta=\{(x,t):-1\lt t\lt0,\ |x|\lt C(-t)^{1/p}\}`$ and threshold $`C_\ast`$. Here the intrinsic test set `intrinsicTestSet` at $`(T,j,q)`$ is $`(\mathbb R^{n+1}\setminus\Theta)\cap(\{|x|\le r_j(q)\}\times[-4\cdot2^{-j},-2\cdot2^{-j}])`$. The intrinsic Wiener term `intrinsicWienerTerm` $`\omega_a(j)`$ is $`0`$ for $`j=0`$; for $`j\ge1`$ it is the supremum of $`\{0\}`$ together with all $`0\lt q\le a`$ for which the intrinsic capacity `capc_a` at $`(T,a,j,q)`$ exceeds $`C_\ast\,q\,r_j(q)^n`$. (i) For each $`0\lt a\lt(2C^p)^{1/(p-2)}`$ there is $`j_0`$ such that for all $`j\ge j_0`$ the test set at $`(T,j,q)`$ is empty for every $`0\lt q\le a`$ and $`\omega_a(j)=0`$; moreover $`\sum_j\omega_a(j)`$ converges. (ii) Whenever $`q_s\gt0`$ and $`4C\,4^{1/p}\le q_s^{(p-2)/p}`$, every $`a\gt0`$ with $`q_s/\eta\le a`$ satisfies $`\omega_a(j)\ge q_s`$ for all $`j\ge3`$. The intrinsic-data package also requires an open bounded domain with the origin on its boundary, a scale greater than four, and a positive threshold.

```lean
structure CriticalHeightCertificate {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (Cstar : ℝ) (hCstar : 0 < Cstar) where
  /-- The time reception factor. -/
  η : ℝ
  /-- The time factor is positive. -/
  η_pos : 0 < η
  /-- The time factor is less than one. -/
  η_lt_one : η < 1
  /-- Small heights give empty tests, zero terms, and summability. -/
  below : ∀ (C : ℝ), 0 < C → ∀ T : IntrinsicData n p,
    T.theta = PParabolic.Examples.powerDomain (n := n) C (1/p.val) → T.threshold = Cstar →
    ∀ (a : ℝ) (ha : 0 < a), a < Examples.powerDomainCriticalHeight p C →
      (∃ j₀ : ℕ, ∀ j ≥ j₀,
        (∀ (q : ℝ) (hq : 0 < q), q ≤ a → intrinsicTestSet T j q hq = ∅) ∧
        intrinsicWienerTerm hn p (Or.inr hp) T a ha j = 0) ∧
      Summable (intrinsicWienerTerm hn p (Or.inr hp) T a ha)
  /-- Large heights give a positive lower bound on every term from index three. -/
  above : ∀ (C : ℝ), 0 < C → ∀ T : IntrinsicData n p,
    T.theta = PParabolic.Examples.powerDomain (n := n) C (1/p.val) → T.threshold = Cstar →
    ∀ qs : ℝ, 0 < qs → 4*C*4^(1/p.val) ≤ qs^((p.val-2)/p.val) →
    ∀ (a : ℝ) (ha : 0 < a), qs/η ≤ a → ∀ j : ℕ, 3 ≤ j →
      qs ≤ intrinsicWienerTerm hn p (Or.inr hp) T a ha j
```

<a id="theorem-pparabolic-examples-cuspdomain-52524d54"></a>
### `PParabolic.Examples.cuspDomain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/SodaCan/Irregular.lean`](../../PParabolic/Examples/SodaCan/Irregular.lean#L30)

For $`\ell,\theta\in\mathbb R`$, the cusp is the set of $`(x,t)\in\mathbb R^n\times\mathbb R`$ satisfying $`0\lt -t\lt\theta|x|^\ell\lt\theta`$, where $`|x|`$ is the Euclidean norm. At $`x=0`$, use $`0^0=1`$ and $`0^\ell=0`$ for $`\ell\ne 0`$.

```lean
@[expose] def _root_.PParabolic.Examples.cuspDomain {n : ℕ} (l θ : ℝ) : Set (PParabolic.Space n × ℝ)
```

<a id="theorem-pparabolic-examples-exteriorconecylinder-e32ca4bc"></a>
### `PParabolic.Examples.exteriorConeCylinder`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/Flat/Domains.lean`](../../PParabolic/Examples/Flat/Domains.lean#L20)

For any set $`D\subseteq\mathbb R^n`$, the associated cylinder is $`D\times(-1,1)`$.

```lean
@[expose] def _root_.PParabolic.Examples.exteriorConeCylinder {n : ℕ} (D : Set (PParabolic.Space n)) : Set (PParabolic.Space n × ℝ)
```

<a id="theorem-pparabolic-examples-initialbottomcylinder-efdda257"></a>
### `PParabolic.Examples.initialBottomCylinder`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/Flat/Domains.lean`](../../PParabolic/Examples/Flat/Domains.lean#L23)

The initial-bottom cylinder is $`B_1(0)\times(0,1)`$, where $`B_1(0)`$ is the open Euclidean unit ball in $`\mathbb R^n`$.

```lean
@[expose] def _root_.PParabolic.Examples.initialBottomCylinder {n : ℕ} : Set (PParabolic.Space n × ℝ)
```

<a id="theorem-pparabolic-examples-lipschitzcriticaldomain-a35f9e53"></a>
### `PParabolic.Examples.lipschitzCriticalDomain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/LipschitzCritical/CriticalIrregularity.lean`](../../PParabolic/Examples/LipschitzCritical/CriticalIrregularity.lean#L30)

**Docstring**

The graph domain from equation `g-lipschitz-critical-domain`.
The last coordinate is the coordinate with index `n - 1`.

Let $`n\ge 2`$, $`p\in(1,\infty)`$, and $`M\in\mathbb R`$. This graph domain consists of the points $`(x,t)\in B_1(0)\times(-1,1)`$ for which $`x_n\gt -M|t|^{1/p}`$, where $`x_n`$ is the last spatial coordinate and $`B_1(0)`$ is the open Euclidean unit ball in $`\mathbb R^n`$.

```lean
@[expose] def _root_.PParabolic.Examples.lipschitzCriticalDomain {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (M : ℝ) : Set (PParabolic.Space n × ℝ)
```

<a id="theorem-pparabolic-examples-logarithmictubedomain-75702f25"></a>
### `PParabolic.Examples.logarithmicTubeDomain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/TubeDomains.lean`](../../PParabolic/Examples/API/TubeDomains.lean#L24)

**Docstring**

The tube with a logarithmic correction to the critical parabolic radius.

For a spatial dimension $`n`$, a real exponent $`p\gt1`$, and $`\gamma\in\mathbb R`$, the logarithmic tube is $`\{(x,t)\in\mathbb R^n\times\mathbb R:-1\lt t\lt0,\ |x|\lt(-t)^{1/p}[\log(e/(-t))]^{-\gamma}\}`$.

```lean
def logarithmicTubeDomain {n : ℕ} (p : Exponent) (γ : ℝ) : Set (Space n × ℝ)
```

<a id="theorem-pparabolic-examples-powerdomain-81ff5dca"></a>
### `PParabolic.Examples.powerDomain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/PowerDomain/PowerDomain.lean`](../../PParabolic/Examples/PowerDomain/PowerDomain.lean#L27)

**Docstring**

The power-law domain, definitionally identical to the set-builder in
`power_domain_regularity_degenerate` and `power_domain_critical_heights`.

For $`C,\beta\in\mathbb R`$, the power-law domain consists of the points $`(x,t)\in\mathbb R^n\times(-1,0)`$ satisfying $`|x|\lt C(-t)^\beta`$, where $`|x|`$ is the Euclidean norm.

```lean
@[expose] def _root_.PParabolic.Examples.powerDomain {n : ℕ} (C β : ℝ) : Set (PParabolic.Space n × ℝ)
```

<a id="theorem-pparabolic-examples-powerdomaincriticalheight-bc629b0b"></a>
### `PParabolic.Examples.powerDomainCriticalHeight`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/PowerDomain.lean`](../../PParabolic/Examples/API/PowerDomain.lean#L104)

**Docstring**

The critical height of a power domain with coefficient `C`.

For a real exponent $`p\gt1`$ and $`C\in\mathbb R`$, the critical height is $`H_p(C)=(2C^p)^{1/(p-2)}`$.

```lean
def Examples.powerDomainCriticalHeight (p : Exponent) (C : ℝ) : ℝ
```

<a id="theorem-pparabolic-examples-smalltubedomain-84144d3c"></a>
### `PParabolic.Examples.smallTubeDomain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Examples/API/TubeDomains.lean`](../../PParabolic/Examples/API/TubeDomains.lean#L20)

**Docstring**

The spatial tube with radius `ζ t` between times `-1` and `0`.

For a radius function $`\zeta:\mathbb R\to\mathbb R`$, the small-tube domain is $`\{(x,t):-1\lt t\lt 0,\ |x|\lt \zeta(t)\}`$ in $`\mathbb R^n\times\mathbb R`$.

```lean
def smallTubeDomain {n : ℕ} (ζ : ℝ → ℝ) : Set (Space n × ℝ)
```
