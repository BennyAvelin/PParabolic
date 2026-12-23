# Elliptic

[Main results](../THEOREMS.md) · [Catalogue by area](README.md) · [Package overview](../OVERVIEW.md)

## Definitions

<a id="theorem-pparabolic-elliptic-isregularboundarypoint-84774f76"></a>
### `PParabolic.Elliptic.IsRegularBoundaryPoint`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Elliptic/IsRegularBoundaryPoint.lean`](../../PParabolic/Elliptic/IsRegularBoundaryPoint.lean#L26)

**Docstring**

Elliptic boundary regularity by attainment of every continuous real datum
by the upper Perron solution.

Source (the forthcoming revision of arXiv:2610.26466, `sec:g-rough-sec`) and
(the forthcoming revision of arXiv:2610.26466, `prop:g-rough-divergence`), using the regularity definition in
Kilpeläinen–Malý, §5.3 (p. 157).

Let $`p\gt1`$, let $`D\subseteq\mathbb R^n`$ be bounded and open, and let $`x\in\partial D`$. The point $`x`$ is elliptically regular if and only if for every continuous $`f:\partial D\to\mathbb R`$ the upper Perron solution $`\overline P_D f(y)`$ tends to $`f(x)`$ as $`y\to x`$ from within $`D`$. Here $`\overline P_D f`$ is the pointwise infimum of the $`p`$-superharmonic functions $`v`$ on $`D`$ that are bounded below and satisfy $`\liminf_{D\ni y\to\xi}v(y)\ge f(\xi)`$ for every $`\xi\in\partial D`$.

```lean
noncomputable def IsRegularBoundaryPoint {n : ℕ} (p : Exponent) (D : Set (Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (x : frontier D) : Prop
```

<a id="theorem-pparabolic-elliptic-localenergy-degenerate-balltorsion-c319e172"></a>
### `PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Elliptic/LocalEnergy/Degenerate/BoundaryControl.lean`](../../PParabolic/Elliptic/LocalEnergy/Degenerate/BoundaryControl.lean#L39)

**Docstring**

Stationary torsion function on a ball.

For $`n\in\mathbb N`$, $`p\gt1`$, $`R,F\in\mathbb R`$, and $`x\in\mathbb R^n`$, the ball torsion profile is

```math
\frac{(1/n)^{1/(p-1)}}{p/(p-1)}\,F^{1/(p-1)}
\left(R^{p/(p-1)}-|x|^{p/(p-1)}\right).
```

Division by zero has value zero, and for a negative base $`s`$ the real power $`s^\alpha`$ is interpreted as $`|s|^\alpha\cos(\pi\alpha)`$.

```lean
@[expose] def _root_.PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion {n : ℕ} (p : PParabolic.Exponent) (R F : ℝ) (x : PParabolic.Space n) : ℝ
```

<a id="theorem-pparabolic-elliptic-wienerdensity-6715f27c"></a>
### `PParabolic.Elliptic.wienerDensity`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Elliptic/WienerDensity.lean`](../../PParabolic/Elliptic/WienerDensity.lean#L22)

**Docstring**

The homogeneous elliptic Wiener density at dyadic radius `2⁻ᵏ`.

Source (the forthcoming revision of arXiv:2610.26466, `eq:g-rough-dyadic-density`), with the capacity
convention (the forthcoming revision of arXiv:2610.26466, `def:elliptic-capacity`).

Let $`p\gt2`$, let $`D\subseteq\mathbb R^n`$ be open, and let $`k\in\mathbb N`$. With $`r=2^{-k}`$ and $`H=D^c\cap\overline{B_r(0)}`$, the elliptic Wiener density is

```math
\left(\frac{\mathrm{cap}_p(H,\mathbb R^n)}{r^{n-p}}\right)^{1/(p-1)}.
```

The whole-space capacity $`\mathrm{cap}_p(H,\mathbb R^n)`$ is the infimum of $`\int_{\mathbb R^n}|\nabla\varphi|^p\,dx`$ over $`\varphi\in C_c^\infty(\mathbb R^n)`$ with $`\varphi\ge1`$ on $`H`$.

```lean
noncomputable def wienerDensity {n : ℕ} (p : Exponent) (hp : 2 < p.val)
    (D : Set (Space n)) (hD : IsOpen D) (k : ℕ) : ℝ
```

<a id="theorem-pparabolic-isresolutivitystructure-66f40180"></a>
### `PParabolic.IsResolutivityStructure`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Elliptic/Equation/Structure.lean`](../../PParabolic/Elliptic/Equation/Structure.lean#L80)

**Docstring**

The structure of resolutivity with measurable coefficients: uniform continuity in the
gradient variable.

A field of basic $`p`$-growth structure satisfies this additional continuity condition. For each $`\varepsilon\gt0`$ there is $`C_\varepsilon`$ such that for almost every $`z`$ and all gradients $`\xi,\eta`$, the norm of the flux difference is bounded by $`\varepsilon(|\xi|+|\eta|)^{p-1}+C_\varepsilon|\xi-\eta|^{p-1}`$.

```lean
class _root_.PParabolic.IsResolutivityStructure (p : PParabolic.Exponent) (ν Λ : ℝ) (𝒜 : PParabolic.StructureOperator n) : Prop
    extends PParabolic.IsPStructure p ν Λ 𝒜 where
  uniformContinuous : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᵐ z, ∀ ξ η,
    ‖𝒜 z ξ - 𝒜 z η‖ ≤ ε * (‖ξ‖ + ‖η‖) ^ (p.val - 1) + C * ‖ξ - η‖ ^ (p.val - 1)
```

<a id="theorem-pparabolic-iswienerstructure-f0ad8b01"></a>
### `PParabolic.IsWienerStructure`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Elliptic/Equation/Structure.lean`](../../PParabolic/Elliptic/Equation/Structure.lean#L72)

**Docstring**

The structure of the Wiener criteria with measurable coefficients: uniform monotonicity
with constant `ν₁` in the degenerate range `p > 2`.

A field of basic $`p`$-growth structure has a positive constant $`\nu_1`$. When $`p\gt2`$, the inner product of the flux difference with the gradient difference is at least $`\nu_1|\xi-\eta|^p`$ for almost every space-time point and all gradients $`\xi,\eta`$.

```lean
class _root_.PParabolic.IsWienerStructure (p : PParabolic.Exponent) (ν Λ ν₁ : ℝ) (𝒜 : PParabolic.StructureOperator n) : Prop
    extends PParabolic.IsPStructure p ν Λ 𝒜 where
  ν₁_pos : 0 < ν₁
  uniformMono : 2 < p.val →
    ∀ᵐ z, ∀ ξ η, ν₁ * ‖ξ - η‖ ^ p.val ≤ inner ℝ (𝒜 z ξ - 𝒜 z η) (ξ - η)
```

<a id="theorem-pparabolic-structureoperator-03c9cedd"></a>
### `PParabolic.StructureOperator`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Elliptic/Equation/Structure.lean`](../../PParabolic/Elliptic/Equation/Structure.lean#L57)

**Docstring**

A field `𝒜(z, ξ)` of a divergence-form parabolic equation, independent of the solution
value.

A function of a space-time point and a spatial gradient vector with values in the spatial vector space.

```lean
abbrev _root_.PParabolic.StructureOperator (n : ℕ)
```
