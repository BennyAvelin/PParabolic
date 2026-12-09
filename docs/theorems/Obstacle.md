# Obstacle

[Main results](../THEOREMS.md) · [Catalogue by area](README.md) · [Package overview](../OVERVIEW.md)

## Theorems

<a id="theorem-pparabolic-shiftedobstaclephysicalcertificate-tolegacy-ba40df3b"></a>
### `PParabolic.ShiftedObstaclePhysicalCertificate.toLegacy`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean`](../../PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean#L154)

**Docstring**

Recover the existing physical claims on the same family and constants.

For the same exponent, dimension, constants, and physical family, a `ShiftedObstaclePhysicalCertificate` implies the corresponding physical claims packaged as a nested conjunction.

```lean
theorem ShiftedObstaclePhysicalCertificate.toLegacy {p : PParabolic.Exponent} {n : ℕ} {Cen Cst : ℝ} {F : ShiftedObstacleFamily p n}
    (c : ShiftedObstaclePhysicalCertificate p n Cen Cst F) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F
```

<a id="theorem-pparabolic-shiftedobstacleregularizedcertificate-tolegacy-9f14c826"></a>
### `PParabolic.ShiftedObstacleRegularizedCertificate.toLegacy`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean`](../../PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean#L247)

**Docstring**

Recover the existing regularized claims on the same family.

For the same exponent, dimension, and regularized family, a `ShiftedObstacleRegularizedCertificate` implies the corresponding regularized claims packaged as a nested conjunction.

```lean
theorem ShiftedObstacleRegularizedCertificate.toLegacy {p : PParabolic.Exponent} {n : ℕ} {R : ShiftedObstacleRegularizedFamily p n}
    (c : ShiftedObstacleRegularizedCertificate p n R) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R
```

<a id="theorem-pparabolic-shiftedobstaclesmoothpincertificate-tolegacy-335f1e27"></a>
### `PParabolic.ShiftedObstacleSmoothPinCertificate.toLegacy`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean`](../../PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean#L307)

**Docstring**

Recover the existing smooth-pin claims on the same physical and regularized families.

For the same exponent, dimension, physical family, and regularized family, a `ShiftedObstacleSmoothPinCertificate` implies the corresponding smooth-pin claims packaged as a nested conjunction.

```lean
theorem ShiftedObstacleSmoothPinCertificate.toLegacy {p : PParabolic.Exponent} {n : ℕ} {F : ShiftedObstacleFamily p n} {R : ShiftedObstacleRegularizedFamily p n}
    (c : ShiftedObstacleSmoothPinCertificate p n F R) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R
```

<a id="theorem-pparabolic-exists-bounded-continuous-lower-obstacle-seed-6aaedc3d"></a>
### `PParabolic.exists_bounded_continuous_lower_obstacle_seed`

**Audit status:** Comparator group: `RegularityRiesz`; included in the release axiom audit.

**Source:** [`PParabolic/Obstacle/Approximation/ExistsBoundedContinuousLowerObstacleSeed.lean`](../../PParabolic/Obstacle/Approximation/ExistsBoundedContinuousLowerObstacleSeed.lean#L29)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 4.3 (comparison off the obstacle on a finite cylinder). The comparison principle is [\[BBGP, Theorem 2.4\]](../REFERENCES.md#ref-bbgp), which the paper cites in the proof of Lemma 5.17.

**Docstring**

A bounded continuous weak subsolution below a superparabolic function can
approximate the prescribed lower datum on the parabolic boundary.

Source (manuscript, `full:lower-obstacle-seed`) and
(manuscript, `full:barrier-seed`), in the setting of the subsection
“An initial subsolution”.

Let $`n\ge2`$, let $`p\gt1`$ satisfy either $`2n/(n+1)\lt p\lt2`$ or $`p\gt2`$, and let $`D\subset\mathbb R^n`$ be open, bounded, connected, and have Lipschitz boundary. If $`a\lt b`$, $`U`$ is an open neighborhood of $`\overline D\times[a,b]`$, $`u:U\to[-\infty,\infty]`$ is superparabolic, and $`h`$ is continuous on $`\overline D\times[a,b]`$ with $`h\le u`$ on the bottom and lateral boundary, then for every $`\delta\gt0`$ there is a continuous function $`v_0`$ on the closed cylinder, bounded there, that is a weak subsolution on $`D\times(a,b)`$, satisfies $`v_0\le u`$ throughout the closed cylinder, and satisfies $`v_0\ge h-\delta`$ on that boundary.

```lean
theorem exists_bounded_continuous_lower_obstacle_seed {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDc : IsConnected D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b : ℝ) (hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hKU : closure D ×ˢ Icc a b ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ) (hh : ContinuousOn h (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), (h z : EReal) ≤ u z)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ v₀ : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v₀ (closure D ×ˢ Icc a b) ∧
      (∃ M : ℝ, ∀ z ∈ closure D ×ˢ Icc a b, |v₀ z| ≤ M) ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v₀ ∧
      (∀ z ∈ closure D ×ˢ Icc a b, (v₀ z : EReal) ≤ u z) ∧
      ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), h z - δ ≤ v₀ z
```

<a id="theorem-pparabolic-shiftedobstaclecertificate-exists-ac5c3c18"></a>
### `PParabolic.shiftedObstacleCertificate_exists`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean`](../../PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean#L348)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 9.2, proved in Subsection A.1. The proof uses [\[GMTV, Theorem 2.2\]](../REFERENCES.md#ref-gmtv) for smooth shifts and extends existence to general shifts by approximation.

**Docstring**

A shifted-obstacle certificate exists.

For every exponent $`p\gt1`$ and every dimension parameter $`n\in\mathbb N`$, there exists a `ShiftedObstacleCertificate` with exponent $`p`$ and dimension $`n`$.

```lean
theorem shiftedObstacleCertificate_exists (p : PParabolic.Exponent) (n : ℕ) : Nonempty (ShiftedObstacleCertificate p n)
```

<a id="theorem-pparabolic-shiftedobstaclesolution-eq-115e36ea"></a>
### `PParabolic.shiftedObstacleSolution_eq`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean`](../../PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean#L343)

**Docstring**

Evaluation of a certificate gives exactly its physical family limit.

For every `ShiftedObstacleCertificate` $`c`$, every source ball-cylinder geometry $`g`$, every admissible datum on $`g`$, and every coefficient $`a\in L^p(Q_g;\mathbb R^n)`$, the value assigned by `shiftedObstacleSolution` is exactly the physical limit state supplied by $`c`$'s family at $`(g,\mathrm{data},a)`$.

```lean
theorem shiftedObstacleSolution_eq {p : PParabolic.Exponent} {n : ℕ} (c : ShiftedObstacleCertificate p n)
    (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) : shiftedObstacleSolution c g data a = c.family.limit g data a
```

## Definitions

<a id="theorem-pparabolic-obstacle-evolution-penalty-penaltyhorizonfamily-4d17db60"></a>
### `PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Obstacle/Penalty/NecessityPositivePartContinuation.lean`](../../PParabolic/Obstacle/Penalty/NecessityPositivePartContinuation.lean#L21)

For $`n\in\mathbb N`$ and $`R,b\in\mathbb R`$, a horizon family assigns to each real $`T\gt b`$ a path $`u_T\in C([b,T];L^2(B_R(0)))`$, where $`B_R(0)=\{x\in\mathbb R^n:|x|\lt R\}`$ is the Euclidean ball.

```lean
abbrev _root_.PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily (n : ℕ) (R b : ℝ)
```

<a id="theorem-pparabolic-shiftedobstaclecertificate-bbcafdca"></a>
### `PParabolic.ShiftedObstacleCertificate`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean`](../../PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean#L317)

**Docstring**

Positive constants and compatible physical and regularized families with their full certificates.

For $`p\gt1`$ and $`n\in\mathbb N`$, a `ShiftedObstacleCertificate` consists of positive constants $`C_{\mathrm{en}},C_{\mathrm{st}}`$, a physical solution family and a regularized solution family, a `ShiftedObstaclePhysicalCertificate` for the physical family and those constants, a `ShiftedObstacleRegularizedCertificate` for the regularized family, and a `ShiftedObstacleSmoothPinCertificate` linking the two families.

```lean
structure ShiftedObstacleCertificate (p : PParabolic.Exponent) (n : ℕ) where
  /-- The common energy constant. -/
  Cen : ℝ
  /-- The common degenerate stability constant. -/
  Cst : ℝ
  /-- The energy constant is positive. -/
  Cen_pos : 0 < Cen
  /-- The stability constant is positive. -/
  Cst_pos : 0 < Cst
  /-- The physical solution family. -/
  family : ShiftedObstacleFamily p n
  /-- The regularized solution family. -/
  regularized : ShiftedObstacleRegularizedFamily p n
  /-- The physical claims on the supplied family and constants. -/
  physical : ShiftedObstaclePhysicalCertificate p n Cen Cst family
  /-- Compatibility of the physical and regularized families. -/
  smoothPin : ShiftedObstacleSmoothPinCertificate p n family regularized
  /-- The regularized claims on the supplied family. -/
  regularizedClaims : ShiftedObstacleRegularizedCertificate p n regularized
```

<a id="theorem-pparabolic-shiftedobstacledatum-00b80bc9"></a>
### `PParabolic.ShiftedObstacleDatum`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean`](../../PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean#L36)

**Docstring**

The source and obstacle data on a shifted-obstacle geometry.

On a source cylinder $`Q=B_R(x_0)\times(0,T)`$, a `ShiftedObstacleDatum` consists of a source $`q\in L^\infty(Q)`$ with $`q\le0`$ almost everywhere and a smooth compactly supported obstacle $`\psi\in C_c^\infty(Q)`$ with $`\psi\le0`$ on $`Q`$.

```lean
abbrev ShiftedObstacleDatum {n : ℕ} (g : ShiftedObstacleGeometry n)
```

<a id="theorem-pparabolic-shiftedobstaclefamily-25165f9c"></a>
### `PParabolic.ShiftedObstacleFamily`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean`](../../PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean#L42)

**Docstring**

A family of physical shifted-obstacle states for all admissible data.

A `ShiftedObstacleFamily` assigns to every source ball-cylinder $`g`$ with $`Q=D\times(0,T)`$, admissible datum, and coefficient $`a\in L^p(Q;\mathbb R^n)`$ a physical limit state. For each geometry it also supplies a continuous linear value map from $`L^p((0,T);\mathcal V)`$ to $`L^p(Q)`$, where $`\mathcal V`$ is the space of $`W^{1,p}_0(D)`$ classes paired with their equal almost-everywhere $`L^2(D)`$ values; the map’s spatial sections agree almost everywhere with the profile’s scalar values.

```lean
abbrev ShiftedObstacleFamily (p : PParabolic.Exponent) (n : ℕ)
```

<a id="theorem-pparabolic-shiftedobstaclegeometry-a988ba9d"></a>
### `PParabolic.ShiftedObstacleGeometry`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean`](../../PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean#L33)

**Docstring**

The spatial geometry and time interval of a shifted-obstacle problem.

For $`n\ge1`$, a `ShiftedObstacleGeometry` is specified by a center $`x_0\in\mathbb R^n`$, a radius $`R\gt0`$, and a horizon $`T\gt0`$; it determines the spatial ball $`D=B_R(x_0)`$ and cylinder $`Q=D\times(0,T)`$, with product Lebesgue measure.

```lean
abbrev ShiftedObstacleGeometry (n : ℕ)
```

<a id="theorem-pparabolic-shiftedobstaclephysicalcertificate-838a6dbc"></a>
### `PParabolic.ShiftedObstaclePhysicalCertificate`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean`](../../PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean#L48)

**Docstring**

Physical coherence, approximation, bounds, equations, monotonicity, and stability for one family.

For $`p\gt1`$, $`n\in\mathbb N`$, real constants $`C_{\mathrm{en}},C_{\mathrm{st}}`$, and a physical family $`F`$, this proposition requires the following for every source ball-cylinder $`Q=B_R(x_0)\times(0,T)`$, admissible datum $`(q,\psi)`$, and coefficient $`a\in L^p(Q;\mathbb R^n)`$: write the resulting limit state as $`(u,U,G)`$, where $`u`$ is its profile, $`U`$ its path, and $`G`$ its spatial-gradient map. The map $`G`$ has the prescribed spatial gradient sections, the value map sends $`u`$ to $`U`$ almost everywhere in time, and $`U`$ starts at zero; along every sequence of background fields, each smooth on a neighborhood of the closed cylinder and with $`L^p(Q;\mathbb R^n)`$ classes converging to $`a`$, the corresponding paths converge to this state’s path uniformly on $`[0,T]`$, and their spatial gradients converge to this state’s gradient in $`L^p(Q;\mathbb R^n)`$. Almost everywhere on $`Q`$, its value lies between $`\psi`$ and $`0`$ and is bounded below by $`-t\|q\|_{L^\infty(Q)}`$; moreover, $`\sup_{t\in[0,T]}\|U(t)\|_{L^2(D)}^2+\|G(u)\|_{L^p(Q)}^p\le C_{\mathrm{en}}(\|a\|_{L^p(Q)}^p+T\|q\|_{L^\infty(Q)}^2|Q|)`$, while for $`p\gt2`$ the same estimate holds with the term $`\|a\|_{L^p(Q)}^p`$ omitted. The distribution $`-P(u)\partial_t\phi+\langle\mathcal J_p(a,G(u)),\nabla_x\phi\rangle-q\phi`$, where $`P`$ is the value map and $`\mathcal J_p(a,z)=|a+z|^{p-2}(a+z)-|a|^{p-2}a`$, is nonnegative on nonnegative smooth compactly supported tests in $`Q`$; for every $`M\in\mathbb R`$ with $`T\|q\|_{L^\infty(Q)}\lt M`$, it vanishes on each open region $`O\subset Q`$ where $`\psi=-M`$ when tested by functions supported there, and ordered obstacles with the same source give ordered solutions. In the regime $`p\le2`$, for each geometry and $`K,B\ge0`$ there is $`C\gt0`$ such that all data with $`\|q\|_{L^\infty(Q)}\le K`$ and all coefficients $`a,b`$ with $`\|a\|_{L^p(Q)}+\|b\|_{L^p(Q)}\le B`$ satisfy $`\sup_{t\in[0,T]}\|U_a(t)-U_b(t)\|_{L^2(D)}^2+\|G(u_a)-G(u_b)\|_{L^p(Q)}^2\le C\|\mathcal J_p(a,G(u_b)) - \mathcal J_p(b,G(u_b))\|_{L^{p'}(Q)}^2`$. For $`p\gt2`$, the same left side with the gradient term raised to $`p`$ is bounded by $`C_{\mathrm{st}}\|\mathcal J_p(a,G(u_b))-\mathcal J_p(b,G(u_b))\|_{L^{p'}(Q)}^{p'}`$, where $`p'=p/(p-1)`$.

```lean
structure ShiftedObstaclePhysicalCertificate (p : PParabolic.Exponent) (n : ℕ) (Cen Cst : ℝ) (F : ShiftedObstacleFamily p n) : Prop where
  /-- The gradient map has the required sections. -/
  gradient_sections :
    ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
        let w := F.limit g data a
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g w.G
  /-- The path agrees with the physical state. -/
  path_agreement :
    ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
        let w := F.limit g data a
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g w.u w.U
  /-- The path starts from zero. -/
  initial_zero :
    ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
        let w := F.limit g data a
    w.U (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos) = 0
  /-- Smooth coefficient approximations converge in path and gradient. -/
  smooth_approximation :
    ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
        let w := F.limit g data a
    (∀ seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a,
          (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
              ‖(F.limit g data (seq.fields k).coefficient).U t - w.U t‖ < ε) ∧
          Tendsto (fun k =>
            (F.limit g data (seq.fields k).coefficient).G
              (F.limit g data (seq.fields k).coefficient).u) atTop (𝓝 (w.G w.u)))
  /-- The solution lies between the obstacle, zero, and the source lower bound. -/
  pointwise_bounds :
    ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
        let w := F.limit g data a
    (∀ᵐ y ∂g.μ, data.psi y ≤ F.valueMap g w.u y ∧ F.valueMap g w.u y ≤ 0 ∧
          -(y.2 * ‖data.q‖) ≤ F.valueMap g w.u y)
  /-- The physical energy obeys the uniform bound. -/
  energy_bound :
    ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
        let w := F.limit g data a
    ((⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖w.U t‖ ^ (2 : ℕ)) + ‖w.G w.u‖ ^ p.val ≤
          Cen * (‖a‖ ^ p.val + g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal))
  /-- The degenerate energy bound is independent of the background coefficient. -/
  degenerate_energy_bound :
    ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
        let w := F.limit g data a
    (2 < p.val → (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖w.U t‖ ^ (2 : ℕ)) + ‖w.G w.u‖ ^ p.val ≤
          Cen * (g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal))
  /-- The distribution is nonnegative on nonnegative tests. -/
  distribution_sign :
    ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
        let w := F.limit g data a
    (∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ g.Q → (∀ y, 0 ≤ φ y) →
          0 ≤ ∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a w φ y ∂g.μ)
  /-- The equation holds on the stated inactive region. -/
  inactive_region_equation :
    ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
        let w := F.limit g data a
    (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → O ⊆ g.Q →
          ∀ M : ℝ, g.T * ‖data.q‖ < M → (∀ y ∈ O, data.psi y = -M) →
          ∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ O →
          (∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a w φ y ∂g.μ.restrict O) = 0)
  /-- Ordered obstacles with a common source give ordered solutions. -/
  monotonicity :
    ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data₁ data₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g), data₁.q = data₂.q →
        (∀ y ∈ g.Q, data₁.psi y ≤ data₂.psi y) →
        ∀ a : Lp (PParabolic.HilbertVec n) p.q g.μ, ∀ᵐ y ∂g.μ,
          F.valueMap g (F.limit g data₁ a).u y ≤ F.valueMap g (F.limit g data₂ a).u y
  /-- Singular stability holds uniformly on the stated bounded sets. -/
  singular_stability :
    p.val ≤ 2 → ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (K B : ℝ), 0 ≤ K → 0 ≤ B →
        ∃ C : ℝ, 0 < C ∧ ∀ (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g), ‖data.q‖ ≤ K →
          ∀ a b : Lp (PParabolic.HilbertVec n) p.q g.μ, ‖a‖ + ‖b‖ ≤ B →
          (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
            ‖(F.limit g data a).U t - (F.limit g data b).U t‖ ^ (2 : ℕ)) +
          ‖(F.limit g data a).G (F.limit g data a).u -
            (F.limit g data b).G (F.limit g data b).u‖ ^ (2 : ℕ) ≤
          C * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a ((F.limit g data b).G (F.limit g data b).u) -
            PParabolic.Obstacle.Internal.shiftedFluxLp p b ((F.limit g data b).G (F.limit g data b).u)‖ ^ (2 : ℕ)
  /-- The degenerate stability estimate uses the common constant. -/
  degenerate_stability :
    2 < p.val → ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
        (a b : Lp (PParabolic.HilbertVec n) p.q g.μ),
        (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
          ‖(F.limit g data a).U t - (F.limit g data b).U t‖ ^ (2 : ℕ)) +
        ‖(F.limit g data a).G (F.limit g data a).u -
          (F.limit g data b).G (F.limit g data b).u‖ ^ p.val ≤
        Cst * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a ((F.limit g data b).G (F.limit g data b).u) -
          PParabolic.Obstacle.Internal.shiftedFluxLp p b ((F.limit g data b).G (F.limit g data b).u)‖ ^ p.dual.val
```

<a id="theorem-pparabolic-shiftedobstaclephysicalcertificate-oflegacy-e57c5359"></a>
### `PParabolic.ShiftedObstaclePhysicalCertificate.ofLegacy`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean`](../../PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean#L138)

**Docstring**

Expand the existing physical claims into their twelve named fields.

For the same exponent, dimension, constants, and physical family, the physical claims packaged as a nested conjunction determine a `ShiftedObstaclePhysicalCertificate`.

```lean
def ShiftedObstaclePhysicalCertificate.ofLegacy {p : PParabolic.Exponent} {n : ℕ} {Cen Cst : ℝ} {F : ShiftedObstacleFamily p n}
    (h : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F) : ShiftedObstaclePhysicalCertificate p n Cen Cst F
```

<a id="theorem-pparabolic-shiftedobstacleregularizedcertificate-e31fab3f"></a>
### `PParabolic.ShiftedObstacleRegularizedCertificate`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean`](../../PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean#L163)

**Docstring**

Coherence, obstacle, reaction, equation, and variational properties of one regularized family.

For $`p\gt1`$, $`n\in\mathbb N`$, and a regularized family $`R`$, this proposition requires the following for every source ball-cylinder $`Q=D\times(0,T)`$, admissible datum $`(q,\psi)`$, smooth background coefficient $`A`$ on a neighborhood of the closed cylinder with $`A\in L^p(Q;\mathbb R^n)`$, and admissible regularization parameter $`\delta`$ (with $`0\lt\delta\le1`$ if $`p\le2`$ and $`\delta=0`$ if $`p\gt2`$). Let $`\mathcal V`$ be the spatial graph space of $`W^{1,p}_0(D)`$ classes paired with their equal almost-everywhere $`L^2(D)`$ values. The value and gradient maps have the correct spatial sections; the selected state agrees almost everywhere in time with its continuous $`L^2(D)`$ path, which starts at zero, and the selected dual element is its distributional time derivative. Almost everywhere, the state lies above $`\psi`$, and its reaction $`\rho`$ satisfies $`0\le\rho\le\max\{R_\psi,0\}`$ and $`\rho(Pw-\psi)=0`$, where $`R_\psi=\partial_t\psi-\mathrm{div}_x\big(A_{p,\delta}(A+\nabla\psi)-A_{p,\delta}(A)\big)-q`$, $`A_{p,\delta}(\xi)=(\delta^2+|\xi|^2)^{(p-2)/2}\xi`$ for $`\delta\gt0`$, and $`A_{p,0}(\xi)=|\xi|^{p-2}\xi`$. For every test profile $`v\in L^p((0,T);\mathcal V)`$, the equation is $`\int_0^T\langle\dot w(t),v(t)\rangle\,dt+\int_Q\langle\mathcal J_{p,\delta,A}(\nabla w),\nabla v\rangle=\int_Q(q+\rho)Pv`$, where $`\mathcal J_{p,\delta,A}(z)=A_{p,\delta}(A+z)-A_{p,\delta}(A)`$; every competitor $`v`$ with $`Pv\ge\psi`$ almost everywhere also satisfies $`\int_0^T\langle\dot w(t),(v-w)(t)\rangle\,dt+\int_Q\langle\mathcal J_{p,\delta,A}(\nabla w),\nabla(v-w)\rangle-\int_QqP(v-w)\ge0`$.

```lean
structure ShiftedObstacleRegularizedCertificate (p : PParabolic.Exponent) (n : ℕ) (R : ShiftedObstacleRegularizedFamily p n) : Prop where
  /-- The regularized maps have the required sections. -/
  map_sections :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
     (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
     let z := R.solution g data b δ
     let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
     Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) z.base.maps)
  /-- The regularized path agrees with its state. -/
  path_sections :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
     (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
     let z := R.solution g data b δ
     let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
     Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) z.base.objects.w z.base.objects.U)
  /-- The regularized derivative has the required specification. -/
  derivative_sections :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
     (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
     let z := R.solution g data b δ
     let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
     Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolDerivativeSpec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) z.base.objects.w z.base.objects.derivative)
  /-- The path starts from zero. -/
  initial_zero :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
     (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
     let z := R.solution g data b δ
     let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
     z.base.objects.U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0
  /-- The regularized state lies above the obstacle. -/
  obstacle :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
     (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
     let z := R.solution g data b δ
     let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
     (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ z.base.maps.P z.base.objects.w y)
  /-- The reaction lies between zero and the positive residual. -/
  reaction_bounds :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
     (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
     let z := R.solution g data b δ
     let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
     (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ z.c14.reaction y ∧ z.c14.reaction y ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0)
  /-- The regularized equation holds. -/
  equation :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
     (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
     let z := R.solution g data b δ
     let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
     PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationLhs d z.base.maps.G z.base.objects.w z.base.objects.derivative =
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationRhs d z.base.maps.P z.c14.reaction
  /-- The reaction and obstacle gap are complementary. -/
  complementarity :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
     (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
     let z := R.solution g data b δ
     let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
     (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        z.c14.reaction y * (z.base.maps.P z.base.objects.w y - d.psiExtension y) = 0)
  /-- The regularized state satisfies the variational inequality. -/
  variational_inequality :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
     (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
     let z := R.solution g data b δ
     let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
     (∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ z.base.maps.P v y) →
        0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d z.base.maps.P z.base.maps.G
          z.base.objects.w z.base.objects.derivative v)
```

<a id="theorem-pparabolic-shiftedobstacleregularizedcertificate-oflegacy-402089df"></a>
### `PParabolic.ShiftedObstacleRegularizedCertificate.ofLegacy`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean`](../../PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean#L234)

**Docstring**

Expand the existing regularized claims into their nine named fields.

For the same exponent, dimension, and regularized family, the regularized claims packaged as a nested conjunction determine a `ShiftedObstacleRegularizedCertificate`.

```lean
def ShiftedObstacleRegularizedCertificate.ofLegacy {p : PParabolic.Exponent} {n : ℕ} {R : ShiftedObstacleRegularizedFamily p n}
    (h : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R) : ShiftedObstacleRegularizedCertificate p n R
```

<a id="theorem-pparabolic-shiftedobstacleregularizedfamily-53fcd56b"></a>
### `PParabolic.ShiftedObstacleRegularizedFamily`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean`](../../PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean#L45)

**Docstring**

A family of regularized shifted-obstacle solutions.

A `ShiftedObstacleRegularizedFamily` assigns a regularized obstacle-solution structure to every source ball-cylinder, admissible datum, smooth background coefficient, and admissible regularization parameter.

```lean
abbrev ShiftedObstacleRegularizedFamily (p : PParabolic.Exponent) (n : ℕ)
```

<a id="theorem-pparabolic-shiftedobstaclesmoothpincertificate-7cc5056c"></a>
### `PParabolic.ShiftedObstacleSmoothPinCertificate`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean`](../../PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean#L255)

**Docstring**

Identify the physical path and gradient through regularization in both exponent regimes.

For a physical family $`F`$ and regularized family $`R`$, this proposition requires the following for every source ball-cylinder $`g`$ with $`Q=D\times(0,T)`$, admissible datum, and background coefficient $`A`$ that is smooth on a neighborhood of the closed cylinder and belongs to $`L^p(Q;\mathbb R^n)`$. If $`p\le2`$, every sequence of admissible parameters $`\delta_k\to0`$ has regularized paths converging uniformly on $`[0,T]`$ to the path $`U`$ of the physical state that $`F`$ assigns to $`(g,\mathrm{data},[A])`$, where $`[A]`$ is the $`L^p(Q;\mathbb R^n)`$ class of $`A`$, and gradients converging in $`L^p(Q;\mathbb R^n)`$ to that state’s gradient $`G(u)`$; any pair of a path and gradient that is a limit for every such sequence must equal this physical path-gradient pair. If $`p\gt2`$, the admissible parameter is $`\delta=0`$, and the regularized path and gradient equal the physical path and gradient.

```lean
structure ShiftedObstacleSmoothPinCertificate (p : PParabolic.Exponent) (n : ℕ) (F : ShiftedObstacleFamily p n) (R : ShiftedObstacleRegularizedFamily p n) : Prop where
  /-- Regularized paths converge uniformly in the singular regime. -/
  singular_path :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g),
     let w := F.limit g data b.coefficient
     p.val ≤ 2 →
     ∀ δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p, Tendsto (fun k => (δs k).val) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
          ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
            ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b (δs k) (R.solution g data b (δs k)) t - w.U t‖ < ε)
  /-- Regularized gradients converge in the singular regime. -/
  singular_gradient :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g),
     let w := F.limit g data b.coefficient
     p.val ≤ 2 →
     ∀ δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p, Tendsto (fun k => (δs k).val) atTop (𝓝 0) →
    Tendsto (fun k => (R.solution g data b (δs k)).maps.G
          (R.solution g data b (δs k)).lim.u) atTop (𝓝 (w.G w.u))
  /-- The singular path and gradient limit is unique. -/
  singular_uniqueness :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g),
     let w := F.limit g data b.coefficient
     p.val ≤ 2 → ∀ out : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T × Lp (PParabolic.HilbertVec n) p.q g.μ,
     (∀ δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p, Tendsto (fun k => (δs k).val) atTop (𝓝 0) →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
          ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
            ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b (δs k) (R.solution g data b (δs k)) t - out.1 t‖ < ε) ∧
        Tendsto (fun k => (R.solution g data b (δs k)).maps.G
          (R.solution g data b (δs k)).lim.u) atTop (𝓝 out.2)) → out = (w.U,w.G w.u)
  /-- Every admissible regularized path is the physical path in the degenerate regime. -/
  degenerate_path :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g),
     let w := F.limit g data b.coefficient
     2 < p.val → ∀ δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p,
     PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ (R.solution g data b δ) = w.U
  /-- Every admissible regularized gradient is the physical gradient in the degenerate regime. -/
  degenerate_gradient :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g),
     let w := F.limit g data b.coefficient
     2 < p.val → ∀ δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p,
     (R.solution g data b δ).maps.G (R.solution g data b δ).lim.u = w.G w.u
```

<a id="theorem-pparabolic-shiftedobstaclesmoothpincertificate-oflegacy-7a0f9890"></a>
### `PParabolic.ShiftedObstacleSmoothPinCertificate.ofLegacy`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean`](../../PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean#L298)

**Docstring**

Expand the existing smooth-pin claims into their five named fields.

For the same exponent, dimension, physical family, and regularized family, the smooth-pin claims packaged as a nested conjunction determine a `ShiftedObstacleSmoothPinCertificate`.

```lean
def ShiftedObstacleSmoothPinCertificate.ofLegacy {p : PParabolic.Exponent} {n : ℕ} {F : ShiftedObstacleFamily p n} {R : ShiftedObstacleRegularizedFamily p n}
    (h : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R) : ShiftedObstacleSmoothPinCertificate p n F R
```

<a id="theorem-pparabolic-shiftedobstaclestate-feb783e5"></a>
### `PParabolic.ShiftedObstacleState`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean`](../../PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean#L39)

**Docstring**

A physical shifted-obstacle state with its path and gradient map.

Given a source ball-cylinder geometry with spatial domain $`D`$, horizon $`T`$, and cylinder $`Q=D\times(0,T)`$, a `ShiftedObstacleState` is a triple consisting of a profile $`u\in L^p((0,T);\mathcal V)`$, where $`\mathcal V`$ is the space of $`W^{1,p}_0(D)`$ classes paired with their equal almost-everywhere $`L^2(D)`$ values; a continuous $`L^2(D)`$ path $`U`$ on $`[0,T]`$; and a continuous linear map $`G`$ from $`L^p((0,T);\mathcal V)`$ to $`L^p(Q;\mathbb R^n)`$, intended as the joint spatial-gradient map. That $`G`$ actually has the gradient sections is not part of this structure; it is required separately by `ShiftedObstaclePhysicalCertificate`.

```lean
abbrev ShiftedObstacleState {n : ℕ} (p : PParabolic.Exponent) (g : ShiftedObstacleGeometry n)
```

<a id="theorem-pparabolic-shiftedobstaclesolution-2800f3a7"></a>
### `PParabolic.shiftedObstacleSolution`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean`](../../PParabolic/Obstacle/API/ShiftedObstacleCertificates.lean#L338)

**Docstring**

Evaluate the physical family supplied by a shifted-obstacle certificate.

Given a `ShiftedObstacleCertificate`, source ball-cylinder $`g`$, admissible datum, and coefficient $`a\in L^p(Q_g;\mathbb R^n)`$, `shiftedObstacleSolution` is the physical limit state selected by the certificate's family at $`(g,\mathrm{data},a)`$.

```lean
def shiftedObstacleSolution {p : PParabolic.Exponent} {n : ℕ} (c : ShiftedObstacleCertificate p n)
    (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) : ShiftedObstacleState p g
```
