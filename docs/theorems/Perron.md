# Perron

[Main results](../THEOREMS.md) · [Catalogue by area](README.md) · [Package overview](../OVERVIEW.md)

## Theorems

<a id="theorem-pparabolic-isresolutive-c68f01e4"></a>
### `PParabolic.isResolutive`

**Audit status:** Axiom-audited; no comparator group is listed.

**Source:** [`PParabolic/Perron/API/Resolutivity.lean`](../../PParabolic/Perron/API/Resolutivity.lean#L21)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Theorem 1.3.

**Docstring**

Every continuous boundary datum on a nonempty bounded open set is resolutive.

Let $`n\ge1`$, $`p\gt1`$, and $`\Theta\subset\mathbb R^n\times\mathbb R`$ nonempty, open and bounded. Every $`f\in C(\partial\Theta;\mathbb R)`$ is resolutive: its lower and upper Perron envelopes agree at every point of $`\Theta`$.

```lean
theorem isResolutive {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (Θ : Set (Space n × ℝ)) (hne : Θ.Nonempty) (hΘ : IsOpen Θ)
    (hb : Bornology.IsBounded Θ) (f : C(frontier Θ, ℝ)) :
    IsResolutive p Θ f
```

<a id="theorem-pparabolic-lowerperronenvelope-mono-f38a6ad3"></a>
### `PParabolic.lowerPerronEnvelope_mono`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Perron/API/EnvelopeMonotonicity.lean`](../../PParabolic/Perron/API/EnvelopeMonotonicity.lean#L26)

**Docstring**

Increasing the boundary datum increases the lower Perron envelope.

For $`n\in\mathbb N`$, $`p\gt1`$, any $`U\subset\mathbb R^n\times\mathbb R`$, and $`f,g\in C(\partial U;\mathbb R)`$ with $`f\le g`$ on $`\partial U`$: at every $`z\in\mathbb R^n\times\mathbb R`$ the lower Perron envelope of $`f`$ is at most that of $`g`$.

```lean
theorem lowerPerronEnvelope_mono {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ))
    (f g : C(frontier U, ℝ)) (hfg : ∀ ζ, f ζ ≤ g ζ) (z : Space n × ℝ) :
    lowerPerronEnvelope p U f z ≤ lowerPerronEnvelope p U g z
```

<a id="theorem-pparabolic-upperperronenvelope-mono-e63d561c"></a>
### `PParabolic.upperPerronEnvelope_mono`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Perron/API/EnvelopeMonotonicity.lean`](../../PParabolic/Perron/API/EnvelopeMonotonicity.lean#L20)

**Docstring**

Increasing the boundary datum increases the upper Perron envelope.

For $`n\in\mathbb N`$, $`p\gt1`$, any $`U\subset\mathbb R^n\times\mathbb R`$, and $`f,g\in C(\partial U;\mathbb R)`$ with $`f\le g`$ on $`\partial U`$, the upper Perron envelope of $`f`$ is at most that of $`g`$ at every $`z\in\mathbb R^n\times\mathbb R`$.

```lean
theorem upperPerronEnvelope_mono {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ))
    (f g : C(frontier U, ℝ)) (hfg : ∀ ζ, f ζ ≤ g ζ) (z : Space n × ℝ) :
    upperPerronEnvelope p U f z ≤ upperPerronEnvelope p U g z
```

## Definitions

<a id="theorem-pparabolic-coefficient-isregularboundarypoint-2096705f"></a>
### `PParabolic.Coefficient.IsRegularBoundaryPoint`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Perron/Coefficient/Vocabulary.lean`](../../PParabolic/Perron/Coefficient/Vocabulary.lean#L430)

**Docstring**

The upper envelope attains every continuous datum at the point in `def:regularity` (in the forthcoming revision of arXiv:2610.26466).

For every continuous real datum on the full boundary, the upper Perron envelope converges to the datum at the point along the domain.

```lean
def IsRegularBoundaryPoint (ζ : frontier Ω.carrier) : Prop
```

<a id="theorem-pparabolic-coefficient-isresolutive-fb1c3dec"></a>
### `PParabolic.Coefficient.IsResolutive`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Perron/Coefficient/Vocabulary.lean`](../../PParabolic/Perron/Coefficient/Vocabulary.lean#L421)

**Docstring**

The two Perron envelopes agree at every interior point in `def:regularity` (in the forthcoming revision of arXiv:2610.26466).

The lower and upper Perron envelopes for the continuous datum agree at each point of the domain.

```lean
def IsResolutive (f : C(frontier Ω.carrier, ℝ)) : Prop
```

<a id="theorem-pparabolic-coefficient-perrondomain-0fe04346"></a>
### `PParabolic.Coefficient.PerronDomain`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Perron/Coefficient/Vocabulary.lean`](../../PParabolic/Perron/Coefficient/Vocabulary.lean#L394)

**Docstring**

The nonempty bounded open domain of the Perron classes in `def:perron` (in the forthcoming revision of arXiv:2610.26466).

A nonempty bounded open subset of $`\mathbb R^n\times\mathbb R`$.

```lean
structure PerronDomain (n : ℕ) where
  carrier : Set (Space n × ℝ)
  isOpen : IsOpen carrier
  nonempty : carrier.Nonempty
  isBounded : Bornology.IsBounded carrier
```

<a id="theorem-pparabolic-isregularboundarypoint-e1a645d8"></a>
### `PParabolic.IsRegularBoundaryPoint`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Perron/API/IsRegularBoundaryPoint.lean`](../../PParabolic/Perron/API/IsRegularBoundaryPoint.lean#L23)

**Docstring**

Every continuous boundary datum is attained by the upper Perron envelope at this point.

For $`n\in\mathbb N`$, $`p\gt1`$, $`U\subset\mathbb R^n\times\mathbb R`$ and $`\zeta\in\partial U`$, `IsRegularBoundaryPoint` means that for every $`f\in C(\partial U;\mathbb R)`$, the upper Perron envelope of $`f`$ tends to $`f(\zeta)`$ as $`z\to\zeta`$ within $`U`$.

```lean
def IsRegularBoundaryPoint {n : ℕ} (p : Exponent)
    (U : Set (Space n × ℝ)) (ζ : frontier U) : Prop
```

<a id="theorem-pparabolic-lowerperronenvelope-9a17c91b"></a>
### `PParabolic.lowerPerronEnvelope`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Perron/Perron.lean`](../../PParabolic/Perron/Perron.lean#L50)

**Docstring**

The lower Perron envelope: the pointwise supremum over the lower class.

Let $`p\gt1`$, $`U\subseteq\mathbb R^n\times\mathbb R`$, and $`f\in C(\partial U;\mathbb R)`$. At each space–time point $`z`$, the lower Perron envelope of $`f`$ is the extended-real supremum of $`v(z)`$ over all extended-real functions $`v`$ that are bounded above on $`U`$ by a real constant, whose negatives are $`p`$-superparabolic on $`U`$, and that satisfy $`\limsup_{U\ni y\to\zeta}v(y)\le f(\zeta)`$ at every $`\zeta\in\partial U`$, using neighborhoods within $`U`$.

```lean
@[expose] noncomputable def _root_.PParabolic.lowerPerronEnvelope {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : ContinuousMap (frontier U) ℝ)
    (z : PParabolic.Space n × ℝ) : EReal
```

<a id="theorem-pparabolic-upperperronenvelope-33f15320"></a>
### `PParabolic.upperPerronEnvelope`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Perron/Perron.lean`](../../PParabolic/Perron/Perron.lean#L44)

**Docstring**

The upper Perron envelope: the pointwise infimum over the upper class.

Let $`p\gt1`$, $`U\subseteq\mathbb R^n\times\mathbb R`$, and $`f\in C(\partial U;\mathbb R)`$. At each space–time point $`z`$, the upper Perron envelope of $`f`$ is the extended-real infimum of $`v(z)`$ over all extended-real $`p`$-superparabolic functions $`v`$ on $`U`$ that are bounded below there by a real constant and satisfy $`\liminf_{U\ni y\to\zeta}v(y)\ge f(\zeta)`$ at every $`\zeta\in\partial U`$, using neighborhoods within $`U`$.

```lean
@[expose] noncomputable def _root_.PParabolic.upperPerronEnvelope {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : ContinuousMap (frontier U) ℝ)
    (z : PParabolic.Space n × ℝ) : EReal
```
