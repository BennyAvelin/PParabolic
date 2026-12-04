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

Source (manuscript, `sec:g-rough-sec`) and
(manuscript, `prop:g-rough-divergence`), using the regularity definition in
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

Source (manuscript, `eq:g-rough-dyadic-density`), with the capacity
convention (manuscript, `def:elliptic-capacity`).

Let $`p\gt2`$, let $`D\subseteq\mathbb R^n`$ be open, and let $`k\in\mathbb N`$. With $`r=2^{-k}`$ and $`H=D^c\cap\overline{B_r(0)}`$, the elliptic Wiener density is

```math
\left(\frac{\mathrm{cap}_p(H,\mathbb R^n)}{r^{n-p}}\right)^{1/(p-1)}.
```

The whole-space capacity $`\mathrm{cap}_p(H,\mathbb R^n)`$ is the infimum of $`\int_{\mathbb R^n}|\nabla\varphi|^p\,dx`$ over $`\varphi\in C_c^\infty(\mathbb R^n)`$ with $`\varphi\ge1`$ on $`H`$.

```lean
noncomputable def wienerDensity {n : ℕ} (p : Exponent) (hp : 2 < p.val)
    (D : Set (Space n)) (hD : IsOpen D) (k : ℕ) : ℝ
```
