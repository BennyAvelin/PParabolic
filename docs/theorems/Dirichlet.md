# Dirichlet

[Main results](../THEOREMS.md) · [Catalogue by area](README.md) · [Package overview](../OVERVIEW.md)

## Theorems

<a id="theorem-pparabolic-supersolutions-comparison-continuous-local-cylinder-comparison-bcb80797"></a>
### `PParabolic.Supersolutions.Comparison.continuous_local_cylinder_comparison`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Dirichlet/API/ContinuousCylinderComparison.lean`](../../PParabolic/Dirichlet/API/ContinuousCylinderComparison.lean#L19)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 4.3 (comparison off the obstacle on a finite cylinder). The comparison principle is [\[BBGP, Theorem 2.4\]](../REFERENCES.md#ref-bbgp), which the paper cites in the proof of Lemma 5.17.

**Docstring**

Continuous subsolutions lie below supersolutions, with uniqueness for equal boundary data.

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
