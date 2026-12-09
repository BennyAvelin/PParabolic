# Comparison

[Main results](../THEOREMS.md) · [Catalogue by area](README.md) · [Package overview](../OVERVIEW.md)

## Theorems

<a id="theorem-pparabolic-manuscript-sodacan-comparison-before-764351d4"></a>
### `PParabolic.Manuscript.SodaCan.comparison_before`

**Audit status:** Comparator group: `SodaCanComparison`; included in the release axiom audit.

**Source:** [`PParabolic/Manuscript/SodaCan/Comparison.lean`](../../PParabolic/Manuscript/SodaCan/Comparison.lean#L25)

**Reference:** AP26, Proposition 2.4.

**Docstring**

Proposition 2.4 of Avelin and Parviainen.

Source arXiv:2610.06497v1, `prop:comparison`, main.tex:498-509.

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

<a id="theorem-pparabolic-exists-negative-part-test-fc7829f9"></a>
### `PParabolic.exists_negative_part_test`

**Audit status:** Comparator group: `WeakEquation`; included in the release axiom audit.

**Source:** [`PParabolic/Comparison/Weak/NegativePart/ExistsNegativePartTest.lean`](../../PParabolic/Comparison/Weak/NegativePart/ExistsNegativePartTest.lean#L26)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 5.7 (homogeneous comparison solution). The paper uses [\[KuMiRiesz, Section 2.2, equation (2.5)\]](../REFERENCES.md#ref-kumiriesz) for the construction and [\[Lions\]](../REFERENCES.md#ref-lions) and [\[Showalter, Proposition III.4.1 and p. 126\]](../REFERENCES.md#ref-showalter) for existence.

**Docstring**

Source (manuscript, `bridge:negative-part-membership`).

Let $`n\ge2`$, $`p\gt2`$, $`D\subset\mathbb R^n`$ open and bounded, $`b\lt T`$, $`V`$ the Dirichlet space on $`D`$, and $`H=L^2(D)`$. Let $`U,Z`$ be continuous $`H`$-valued paths on $`[b,T]`$. Let $`u\in L^p((b,T);W^{1,p}(D))`$ and $`z\in L^p((b,T);V)`$. Suppose that for a.e. $`t\in(b,T)`$: $`u(t)=U(t)`$ a.e. in $`D`$, $`z(t)=Z(t)`$ in $`H`$, and $`U(t)\ge0`$ a.e. in $`D`$. Suppose also that $`Z(b)=0`$.

Then there are a continuous $`H`$-path $`W`$ and $`w\in L^p((b,T);V)`$ such that:
- $`W(t)=\big(-(U(t)+Z(t))\big)_+`$ for every $`t\in[b,T]`$, and $`W(b)=0`$;
- $`w(t)=W(t)`$ in $`H`$ for a.e. $`t`$;
- for a.e. $`t`$, $`\nabla w(t)=-\mathbf 1_{\{U(t)+Z(t)\lt0\}}\,(\nabla u(t)+\nabla z(t))`$ a.e. in $`D`$;
- $`\int_b^T\|w(t)\|_V^p\,dt`$ and $`\|w\|_{L^p((b,T);V)}^p`$ are both at most $`\int_b^T\!\int_D|\nabla u+\nabla z|^p\,dx\,dt`$.

```lean
theorem exists_negative_part_test
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp2 : 2 < p.val)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T)
    (U Z : HPath D b T)
    (u : Time b T → Sobolev p ho)
    (z : Time b T → DirichletSpace hn p ho hb)
    (hu : MemLp u p.q (timeMeasure b T))
    (hz : MemLp z p.q (timeMeasure b T))
    (huU : ∀ᵐ t ∂timeMeasure b T,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hzZ : ∀ᵐ t ∂timeMeasure b T,
      DirichletSpace.toValueLp (old_energy_exponent_bridge hn hp2) (z t) = Z.interior t)
    (hU0 : ∀ᵐ t ∂timeMeasure b T, ∀ᵐ x ∂spatialMeasure D, 0 ≤ U.interior t x)
    (hZ0 : Z (initialTime hbt) = 0) :
    ∃ W : HPath D b T,
      (∀ t : ClosedTime b T, W t = Lp.posPart (-(U + Z) t)) ∧
      W (initialTime hbt) = 0 ∧
      ∃ w : Time b T → DirichletSpace hn p ho hb,
        MemLp w p.q (timeMeasure b T) ∧
        (∀ᵐ t ∂timeMeasure b T,
          DirichletSpace.toValueLp (old_energy_exponent_bridge hn hp2) (w t) = W.interior t) ∧
        (∀ᵐ t ∂timeMeasure b T,
          ((w t).gradientLp : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
            (fun x => if (U + Z).interior t x < 0 then
              -((u t).val.snd x + (z t).gradientLp x) else 0)) ∧
        ((∫ t, ‖w t‖ ^ p.val ∂timeMeasure b T) ≤
          ∫ t, ∫ x, ‖(u t).val.snd x + (z t).gradientLp x‖ ^ p.val
            ∂spatialMeasure D ∂timeMeasure b T) ∧
        (eLpNorm w p.q (timeMeasure b T)).toReal ^ p.val ≤
          ∫ t, ∫ x, ‖(u t).val.snd x + (z t).gradientLp x‖ ^ p.val
            ∂spatialMeasure D ∂timeMeasure b T
```

<a id="theorem-pparabolic-nonneg-of-homogeneous-and-nonnegative-lift-5d183fcd"></a>
### `PParabolic.nonneg_of_homogeneous_and_nonnegative_lift`

**Audit status:** Comparator group: `WeakEquation`; included in the release axiom audit.

**Source:** [`PParabolic/Comparison/Weak/NegativePart/NonnegOfHomogeneousAndNonnegativeLift.lean`](../../PParabolic/Comparison/Weak/NegativePart/NonnegOfHomogeneousAndNonnegativeLift.lean#L26)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 5.7 (homogeneous comparison solution). The paper uses [\[KuMiRiesz, Section 2.2, equation (2.5)\]](../REFERENCES.md#ref-kumiriesz) for the construction and [\[Lions\]](../REFERENCES.md#ref-lions) and [\[Showalter, Proposition III.4.1 and p. 126\]](../REFERENCES.md#ref-showalter) for existence.

**Docstring**

Source (manuscript, `bridge:negative-part-membership`).

Let $`n\ge2`$, $`p\gt2`$, $`D\subset\mathbb R^n`$ open and bounded, and $`b\lt T`$. Write $`V=W^{1,p}_0(D)`$ with the gradient norm and $`H=L^2(D)`$. Let $`U,Z\in C([b,T];H)`$, $`u\in L^p((b,T);W^{1,p}(D))`$, and $`z\in L^p((b,T);V)`$. Suppose that for a.e. $`t\in(b,T)`$, $`u(t)=U(t)`$ a.e. in $`D`$, $`z(t)=Z(t)`$ in $`H`$, and $`U(t)\ge0`$ a.e. in $`D`$, and that $`Z(b)=0`$. Let $`d\in L^{p'}((b,T);V^*)`$. Suppose that for every $`\phi\in V`$ and every smooth $`\psi`$ compactly supported in $`(b,T)`$,

```math
\int_b^T\langle U(t)+Z(t),\iota\phi\rangle_{L^2(D)}\,\psi'(t)\,dt=-\int_b^T d(t)(\phi)\,\psi(t)\,dt,
```

and that for every smooth $`\varphi`$ compactly supported in $`D\times(b,T)`$,

```math
\int_b^T\!\int_D\Big[-(U+Z)\,\partial_t\varphi+|\nabla u+\nabla z|^{p-2}(\nabla u+\nabla z)\cdot\nabla_x\varphi\Big]\,dx\,dt=0.
```

Then $`U(t)+Z(t)\ge0`$ a.e. in $`D`$ for every $`t\in[b,T]`$, and $`U+Z\ge0`$ a.e. in $`D\times(b,T)`$.

```lean
theorem nonneg_of_homogeneous_and_nonnegative_lift
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp2 : 2 < p.val)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T)
    (U Z : HPath D b T)
    (u : Time b T → Sobolev p ho)
    (z : Time b T → DirichletSpace hn p ho hb)
    (hu : MemLp u p.q (timeMeasure b T))
    (hz : MemLp z p.q (timeMeasure b T))
    (huU : ∀ᵐ t ∂timeMeasure b T,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hzZ : ∀ᵐ t ∂timeMeasure b T,
      DirichletSpace.toValueLp (old_energy_exponent_bridge hn hp2) (z t) = Z.interior t)
    (hU0 : ∀ᵐ t ∂timeMeasure b T, ∀ᵐ x ∂spatialMeasure D, 0 ≤ U.interior t x)
    (hZ0 : Z (initialTime hbt) = 0)
    (d : Time b T → DirichletDual hn p ho hb)
    (hd : MemLp d p.dual.q (timeMeasure b T))
    (hderiv : ∀ φ : DirichletSpace hn p ho hb, ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo b T →
      (∫ t, inner ℝ ((U + Z).interior t)
        (DirichletSpace.toValueLp (old_energy_exponent_bridge hn hp2) φ) * deriv ψ t.val
        ∂timeMeasure b T) = -(∫ t, d t φ * ψ t.val ∂timeMeasure b T))
    (heq : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ t, ∫ x, -(U + Z).interior t x * deriv (fun s => φ (x,s)) t.val +
        inner ℝ (Equation.pFlux p ((u t).val.snd x + (z t).gradientLp x))
          (smoothSpatialGradient (fun y => φ (y,t.val)) x)
          ∂spatialMeasure D ∂timeMeasure b T) = 0) :
    (∀ t : ClosedTime b T, ∀ᵐ x ∂spatialMeasure D, 0 ≤ (U + Z) t x) ∧
    (∀ᵐ t ∂timeMeasure b T, ∀ᵐ x ∂spatialMeasure D, 0 ≤ (U + Z).interior t x)
```
