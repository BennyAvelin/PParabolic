# Existence

[Main results](../THEOREMS.md) · [Catalogue by area](README.md) · [Package overview](../OVERVIEW.md)

## Theorems

<a id="theorem-pparabolic-existence-rothe-exists-weak-derivative-of-bounded-limits-60ca3633"></a>
### `PParabolic.Existence.Rothe.exists_weak_derivative_of_bounded_limits`

**Audit status:** Comparator group: `RotheReaction`; included in the release axiom audit.

**Source:** [`PParabolic/Existence/Rothe/Limits/ExistsWeakDerivativeOfBoundedLimits.lean`](../../PParabolic/Existence/Rothe/Limits/ExistsWeakDerivativeOfBoundedLimits.lean#L30)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 3.6 (monotone evolution for the bounded approximations, Subsection 3.3). The paper invokes [\[Lions\]](../REFERENCES.md#ref-lions) and [\[Showalter, Proposition III.4.1\]](../REFERENCES.md#ref-showalter) for the evolution theorem and [\[Showalter, Proposition III.1.2\]](../REFERENCES.md#ref-showalter) for energy regularity.

**Docstring**

General supplied-family form; no uniform partition is assumed.

Let $`n\ge2`$, let $`D\subset\mathbb R^n`$ be open and bounded, let $`p\gt1`$ with $`\frac{2n}{n+2}\lt p`$, and let $`b\lt T`$. Write $`V=W^{1,p}_0(D)`$ with the gradient norm, $`H=L^2(D)`$, $`\iota:V\to H`$ for the value embedding, and $`\iota^*:H\to V^*`$ for $`h\mapsto[v\mapsto\langle h,\iota v\rangle_H]`$. Let $`V_j,\widehat V_j,z\in L^p((b,T);V)`$, let $`U_j`$ be continuous $`H`$-valued paths on $`[b,T]`$, and let $`d_j\in L^{p'}((b,T);V^*)`$. Suppose that:
- $`\iota\widehat V_j(t)=U_j(t)`$ for a.e. $`t`$;
- $`U_j`$ has distributional time derivative $`d_j`$;
- one constant $`B`$ bounds $`\|V_j\|_{L^p(V)}`$, $`\|\widehat V_j\|_{L^p(V)}`$, $`\|\iota V_j\|_{L^\infty(H)}`$, $`\|U_j\|_{L^\infty(H)}`$ and $`\|d_j\|_{L^{p'}(V^*)}`$;
- $`\iota^*(U_j-\iota V_j)\to0`$ in $`L^{p'}((b,T);V^*)`$;
- $`V_j\rightharpoonup z`$ weakly in $`L^p((b,T);V)`$;
- $`\iota V_j\to\iota z`$ in $`L^p((b,T);H)`$.

Then there are a strictly increasing $`\sigma`$ and $`d\in L^{p'}((b,T);V^*)`$ such that:
- $`d_{\sigma(j)}\rightharpoonup d`$ weakly;
- $`\|d\|\le\liminf_j\|d_j\|`$;
- $`\iota^*\iota z\in L^{p'}((b,T);V^*)`$;
- $`\int_b^T\phi'\,\iota^*\iota z\,dt=-\int_b^T\phi\,d\,dt`$ in $`V^*`$ for every smooth, compactly supported $`\phi`$ with support in $`(b,T)`$.

```lean
theorem exists_weak_derivative_of_bounded_limits
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T : ℝ} (hbt : b < T)
    (Vbar Vhat : ℕ → Lp V p.q (timeMeasure b T))
    (Uhat : ℕ → HPath D b T)
    (ds : ℕ → Lp Vstar p.dual.q (timeMeasure b T))
    (z : Lp V p.q (timeMeasure b T))
    (hvalues : ∀ j, ∀ᵐ t ∂timeMeasure b T,
      toValueLp hp (Vhat j t) = (Uhat j).interior t)
    (hfinite : ∀ j, HasDistributionalTimeDerivative hn p ho hb hp (Uhat j)
      (fun t => ds j t))
    (hbound : ∃ B : ℝ, ∀ j,
      ‖Vbar j‖ ≤ B ∧ ‖Vhat j‖ ≤ B ∧
      eLpNorm (fun t => toValueLp hp (Vbar j t)) ∞ (timeMeasure b T) ≤ ENNReal.ofReal B ∧
      eLpNorm (Uhat j).interior ∞ (timeMeasure b T) ≤ ENNReal.ofReal B ∧ ‖ds j‖ ≤ B)
    (hgap : Tendsto (fun j => eLpNorm (fun t =>
      hToDual (hn := hn) (ho := ho) (hb := hb) hp
        ((Uhat j).interior t - toValueLp hp (Vbar j t)))
          p.dual.q (timeMeasure b T)) atTop (𝓝 0))
    (hweak : ∀ L : StrongDual ℝ (Lp V p.q (timeMeasure b T)),
      Tendsto (fun j => L (Vbar j)) atTop (𝓝 (L z)))
    (hstrong : Tendsto (fun j => eLpNorm (fun t =>
      toValueLp hp (Vbar j t) - toValueLp hp (z t)) p.q (timeMeasure b T))
        atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (d : Lp Vstar p.dual.q (timeMeasure b T)),
      StrictMono σ ∧
      (∀ L : StrongDual ℝ (Lp Vstar p.dual.q (timeMeasure b T)),
        Tendsto (fun j => L (ds (σ j))) atTop (𝓝 (L d))) ∧
      ‖d‖ ≤ liminf (fun j => ‖ds j‖) atTop ∧
      MemLp (fun t => hToDual (hn := hn) (ho := ho) (hb := hb) hp (toValueLp hp (z t)))
        p.dual.q (timeMeasure b T) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo b T →
        (∫ t : Time b T, deriv φ t.val •
          hToDual (hn := hn) (ho := ho) (hb := hb) hp (toValueLp hp (z t))
            ∂timeMeasure b T) =
        -(∫ t : Time b T, φ t.val • d t ∂timeMeasure b T))
```

<a id="theorem-pparabolic-existence-rothe-exists-weak-derivative-of-euler-limits-697a45b9"></a>
### `PParabolic.Existence.Rothe.exists_weak_derivative_of_euler_limits`

**Audit status:** Comparator group: `RotheReaction`; included in the release axiom audit.

**Source:** [`PParabolic/Existence/Rothe/Limits/ExistsWeakDerivativeOfEulerLimits.lean`](../../PParabolic/Existence/Rothe/Limits/ExistsWeakDerivativeOfEulerLimits.lean#L30)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 3.6 (monotone evolution for the bounded approximations, Subsection 3.3). The paper invokes [\[Lions\]](../REFERENCES.md#ref-lions) and [\[Showalter, Proposition III.4.1\]](../REFERENCES.md#ref-showalter) for the evolution theorem and [\[Showalter, Proposition III.1.2\]](../REFERENCES.md#ref-showalter) for energy regularity.

**Docstring**

Source (manuscript, `supp:lem:weak-derivative`).

Let $`n\ge2`$, let $`D\subset\mathbb R^n`$ be open and bounded, let $`p\gt1`$ with $`\frac{2n}{n+2}\lt p`$, and let $`b\lt T`$. Write $`V`$ for the Dirichlet space on $`D`$ (zero-trace $`W^{1,p}_0(D)`$ with the gradient norm), $`H=L^2(D)`$, $`\iota:V\to H`$ for the value map, and $`\iota^*h`$ for the functional $`v\mapsto\langle h,\iota v\rangle_H`$ in $`V^*`$. For each $`j`$ let $`K_j\ge1`$ and $`a_{j,0},\dots,a_{j,K_j}\in V`$, and let $`z\in L^p((b,T);V)`$. Assume the uniform time steps $`(T-b)/K_j`$ tend to $`0`$. On the uniform partition define:
- $`V_j`$: the piecewise constant profile with values $`a_{j,k+1}`$, and $`U_j=\iota V_j`$;
- $`\widehat V_j`$: the piecewise affine interpolant of the $`a_{j,k}`$, and $`\widehat U_j`$: the affine $`H`$-valued path through the $`\iota a_{j,k}`$;
- $`d_j\in L^{p'}((b,T);V^*)`$: the piecewise constant $`V^*`$-valued derivative of $`\widehat U_j`$.

Suppose that:
- some constant $`B`$ bounds, for all $`j`$, the norms $`\|V_j\|_{L^p(V)}`$, $`\|\widehat V_j\|_{L^p(V)}`$, $`\|U_j\|_{L^\infty(H)}`$, $`\|\widehat U_j\|_{L^\infty(H)}`$ and $`\|d_j\|_{L^{p'}(V^*)}`$;
- $`\iota^*(\widehat U_j-U_j)\to0`$ in $`L^{p'}((b,T);V^*)`$;
- $`V_j\rightharpoonup z`$ weakly in $`L^p((b,T);V)`$;
- $`U_j\to\iota z`$ in $`L^p((b,T);H)`$.

Then there are a strictly increasing $`\sigma:\mathbb N\to\mathbb N`$ and $`d\in L^{p'}((b,T);V^*)`$ such that:
- $`d_{\sigma(j)}\rightharpoonup d`$ weakly;
- $`\|d\|\le\liminf_j\|d_j\|`$;
- $`\iota^*\iota z\in L^{p'}((b,T);V^*)`$;
- $`\int_b^T\phi'(t)\,\iota^*\iota z(t)\,dt=-\int_b^T\phi(t)\,d(t)\,dt`$ in $`V^*`$ for every smooth, compactly supported $`\phi`$ with support in $`(b,T)`$.

```lean
theorem exists_weak_derivative_of_euler_limits
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T : ℝ} (hbt : b < T) (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (a : (j : ℕ) → Fin (K j + 1) → V)
    (z : Lp V p.q (timeMeasure b T))
    (hmesh : Tendsto (fun j => uniformStep b T (K j)) atTop (𝓝 0)) :
    let i := toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp
    let Ubar := fun j => uniformStepProfile hbt (hK j) (fun k => i (a j k.succ))
    let Vbar := fun j => uniformStepProfile hbt (hK j) (fun k => a j k.succ)
    let Vhat := fun j t => affineProfile hbt (hK j) (a j) (Time.toClosed t)
    let Uhat := fun j => affinePath hbt (hK j) (fun k => i (a j k))
    let dLp := fun j => affineDualDerivativeTimeLp hp hbt (hK j) (fun k => i (a j k))
    (∃ B : ℝ, ∀ j,
      eLpNorm (Vbar j) p.q (timeMeasure b T) ≤ ENNReal.ofReal B ∧
      eLpNorm (Vhat j) p.q (timeMeasure b T) ≤ ENNReal.ofReal B ∧
      eLpNorm (Ubar j) ∞ (timeMeasure b T) ≤ ENNReal.ofReal B ∧
      eLpNorm (HPath.interior (Uhat j)) ∞ (timeMeasure b T) ≤ ENNReal.ofReal B ∧
      ‖dLp j‖ ≤ B) →
    Tendsto (fun j => eLpNorm (fun t =>
      hToDual (hn := hn) (ho := ho) (hb := hb) hp (HPath.interior (Uhat j) t - Ubar j t))
        p.dual.q (timeMeasure b T)) atTop (𝓝 0) →
    (∀ L : StrongDual ℝ (Lp V p.q (timeMeasure b T)),
      Tendsto (fun j => L ((memLp_uniformStepProfile hbt (hK j)
        (fun k => a j k.succ) p.q).toLp (Vbar j))) atTop (𝓝 (L z))) →
    Tendsto (fun j => eLpNorm (fun t => Ubar j t - i (z t)) p.q
      (timeMeasure b T)) atTop (𝓝 0) →
    ∃ (σ : ℕ → ℕ) (d : Lp Vstar p.dual.q (timeMeasure b T)),
      StrictMono σ ∧
      (∀ L : StrongDual ℝ (Lp Vstar p.dual.q (timeMeasure b T)),
        Tendsto (fun j => L (dLp (σ j))) atTop (𝓝 (L d))) ∧
      ‖d‖ ≤ liminf (fun j => ‖dLp j‖) atTop ∧
      MemLp (fun t => hToDual (hn := hn) (ho := ho) (hb := hb) hp (i (z t)))
        p.dual.q (timeMeasure b T) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo b T →
        (∫ t : Time b T, deriv φ t.val •
          hToDual (hn := hn) (ho := ho) (hb := hb) hp (i (z t)) ∂timeMeasure b T) =
        -(∫ t : Time b T, φ t.val • d t ∂timeMeasure b T))
```

<a id="theorem-pparabolic-existence-rothe-initial-trace-and-boundary-identity-of-euler-limits-c932dab8"></a>
### `PParabolic.Existence.Rothe.initial_trace_and_boundary_identity_of_euler_limits`

**Audit status:** Comparator group: `RotheReaction`; included in the release axiom audit.

**Source:** [`PParabolic/Existence/Rothe/Limits/InitialTraceAndBoundaryIdentityOfEulerLimits.lean`](../../PParabolic/Existence/Rothe/Limits/InitialTraceAndBoundaryIdentityOfEulerLimits.lean#L30)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 3.6 (monotone evolution for the bounded approximations, Subsection 3.3). The paper invokes [\[Lions\]](../REFERENCES.md#ref-lions) and [\[Showalter, Proposition III.4.1\]](../REFERENCES.md#ref-showalter) for the evolution theorem and [\[Showalter, Proposition III.1.2\]](../REFERENCES.md#ref-showalter) for energy regularity.

**Docstring**

Source (manuscript, `supp:lem:initial-boundary`).

Let $`n\ge2`$, $`D`$ open and bounded, $`p\gt1`$ with $`\frac{2n}{n+2}\lt p`$, and $`b\lt T`$. Let $`V`$ be the Dirichlet space, $`H=L^2(D)`$, $`K_j\ge1`$, $`a_{j,0},\dots,a_{j,K_j}\in H`$, $`u`$ a continuous $`H`$-path on $`[b,T]`$, $`q_0\in H`$, and $`d\in L^{p'}((b,T);V^*)`$. Suppose that:
  - $`a_{j,0}\to q_0`$ in $`H`$;
  - the step profiles with values $`a_{j,k+1}`$ converge to $`u`$ in $`L^p((b,T);H)`$;
  - the affine interpolants minus those step profiles tend to $`0`$ in $`L^2((b,T);H)`$;
  - the $`V^*`$-valued derivatives of the affine interpolants converge weakly to $`d`$ in $`L^{p'}((b,T);V^*)`$;
  - $`u`$ has distributional time derivative $`d`$.

  Then $`u(b)=q_0`$. Moreover, for every $`v\in V`$ and every $`\eta\in C^1([b,T])`$ that vanishes on some $`[T-\varepsilon,T]`$ with $`\varepsilon\gt0`$,

  ```math
  -\int_b^T\langle u(t),\iota v\rangle_{L^2(D)}\,\eta'(t)\,dt=\langle q_0,\iota v\rangle_{L^2(D)}\,\eta(b)+\int_b^T d(t)(v)\,\eta(t)\,dt.
  ```

```lean
theorem initial_trace_and_boundary_identity_of_euler_limits
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T : ℝ} (hbt : b < T) (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (a : (j : ℕ) → Fin (K j + 1) → H)
    (u : HPath D b T) (q0 : H)
    (d : Lp Vstar p.dual.q (timeMeasure b T))
    (hinitial : Tendsto (fun j => a j 0) atTop (𝓝 q0))
    (hstep : Tendsto (fun j => eLpNorm (fun t =>
      uniformStepProfile hbt (hK j) (fun k => a j k.succ) t - u.interior t)
        p.q (timeMeasure b T)) atTop (𝓝 0))
    (hgap : Tendsto (fun j => eLpNorm (fun t =>
      HPath.interior (affinePath hbt (hK j) (a j)) t -
        uniformStepProfile hbt (hK j) (fun k => a j k.succ) t)
          2 (timeMeasure b T)) atTop (𝓝 0))
    (hdual : ∀ L : StrongDual ℝ (Lp Vstar p.dual.q (timeMeasure b T)),
      Tendsto (fun j => L (affineDualDerivativeTimeLp hp hbt (hK j) (a j)))
        atTop (𝓝 (L d)))
    (hweak : HasDistributionalTimeDerivative hn p ho hb hp u (fun t => d t)) :
    u (initialTime hbt) = q0 ∧
    ∀ (v : V) (η : ℝ → ℝ), ContDiffOn ℝ 1 η (Icc b T) →
      (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (T-ε) T, η t = 0) →
      -(∫ t : Time b T, inner ℝ (u.interior t) (toValueLp hp v) *
        derivWithin η (Icc b T) t.val ∂timeMeasure b T) =
      inner ℝ q0 (toValueLp hp v) * η b +
        ∫ t : Time b T, d t v * η t.val ∂timeMeasure b T
```

<a id="theorem-pparabolic-existence-rothe-integral-equation-of-weak-strong-limits-7ff149e1"></a>
### `PParabolic.Existence.Rothe.integral_equation_of_weak_strong_limits`

**Audit status:** Comparator group: `RotheReaction`; included in the release axiom audit.

**Source:** [`PParabolic/Existence/Rothe/Limits/IntegralEquationOfWeakStrongLimits.lean`](../../PParabolic/Existence/Rothe/Limits/IntegralEquationOfWeakStrongLimits.lean#L30)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 3.6 (monotone evolution for the bounded approximations, Subsection 3.3). The paper invokes [\[Lions\]](../REFERENCES.md#ref-lions) and [\[Showalter, Proposition III.4.1\]](../REFERENCES.md#ref-showalter) for the evolution theorem and [\[Showalter, Proposition III.1.2\]](../REFERENCES.md#ref-showalter) for energy regularity.

**Docstring**

Source (manuscript, `supp:lem:test-limit`).

Let $`n\ge2`$, $`D\subset\mathbb R^n`$ open and bounded, $`p\gt1`$, $`b\lt T`$, and $`V`$ the Dirichlet space on $`D`$. For each $`j`$ let $`K_j\ge1`$, and for $`k\lt K_j`$ let $`d_{j,k}\in V^*`$, $`J_{j,k}\in L^{p'}(D;\mathbb R^n)`$ and $`R_{j,k}\in L^{p'}(D)`$ satisfy

```math
d_{j,k}(v)+\int_DJ_{j,k}\cdot\nabla v\,dx=\int_DR_{j,k}\,v\,dx\quad\text{for all }v\in V.
```

Let $`d_j\in L^{p'}((b,T);V^*)`$, $`J_j\in L^{p'}(D\times(b,T);\mathbb R^n)`$ and $`R_j\in L^{p'}(D\times(b,T))`$ agree a.e. with the piecewise constant profiles on the uniform $`K_j`$-partition of $`(b,T)`$. Assume $`d_j\rightharpoonup d`$ and $`J_j\rightharpoonup\Xi`$ weakly, and $`R_j\to r`$ in $`L^{p'}(D\times(b,T))`$.

Then:
- for every $`v\in L^p((b,T);V)`$ the three time integrands below are integrable and

```math
\int_b^Td(t)(v(t))\,dt+\int_b^T\!\int_D\Xi\cdot\nabla v\,dx\,dt=\int_b^T\!\int_Dr\,v\,dx\,dt;
```

- for a.e. $`t\in(b,T)`$ and every $`v\in V`$, the spatial integrands are integrable and $`d(t)(v)+\int_D\Xi(\cdot,t)\cdot\nabla v\,dx=\int_Dr(\cdot,t)\,v\,dx`$.

```lean
theorem integral_equation_of_weak_strong_limits
    {b T : ℝ} (hbt : b < T)
    (ds : ℕ → Lp Vstar p.dual.q (timeMeasure b T))
    (Js : ℕ → Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T))
    (Rs : ℕ → Lp ℝ p.dual.q (spaceTimeMeasure D b T))
    (d : Lp Vstar p.dual.q (timeMeasure b T))
    (Xi : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T))
    (r : Lp ℝ p.dual.q (spaceTimeMeasure D b T))
    (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (dc : (j : ℕ) → Fin (K j) → Vstar)
    (Jc : (j : ℕ) → Fin (K j) → Lp (HilbertVec n) p.dual.q (spatialMeasure D))
    (Rc : (j : ℕ) → Fin (K j) → Lp ℝ p.dual.q (spatialMeasure D))
    (heq : ∀ j k v, dc j k v +
      (∫ x, inner ℝ (Jc j k x) (v.gradientLp x) ∂spatialMeasure D) =
        ∫ x, Rc j k x * v.scalarLp x ∂spatialMeasure D)
    (hds : ∀ j, (fun t => ds j t) =ᵐ[timeMeasure b T]
      uniformStepProfile hbt (hK j) (dc j))
    (hJs : ∀ j, (fun y => Js j y) =ᵐ[spaceTimeMeasure D b T]
      (fun y => uniformStepProfile hbt (hK j) (Jc j) y.2 y.1))
    (hRs : ∀ j, (fun y => Rs j y) =ᵐ[spaceTimeMeasure D b T]
      (fun y => uniformStepProfile hbt (hK j) (Rc j) y.2 y.1))
    (hd : ∀ L : StrongDual ℝ (Lp Vstar p.dual.q (timeMeasure b T)),
      Tendsto (fun j => L (ds j)) atTop (𝓝 (L d)))
    (hJ : ∀ L : StrongDual ℝ (Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T)),
      Tendsto (fun j => L (Js j)) atTop (𝓝 (L Xi)))
    (hR : Tendsto Rs atTop (𝓝 r)) :
    (∀ v : Lp V p.q (timeMeasure b T),
      Integrable (fun t => d t (v t)) (timeMeasure b T) ∧
      Integrable (fun t => ∫ x, inner ℝ (Xi (x,t)) ((v t).gradientLp x)
        ∂spatialMeasure D) (timeMeasure b T) ∧
      Integrable (fun t => ∫ x, r (x,t) * (v t).scalarLp x
        ∂spatialMeasure D) (timeMeasure b T) ∧
      (∫ t, d t (v t) ∂timeMeasure b T) +
        (∫ t, ∫ x, inner ℝ (Xi (x,t)) ((v t).gradientLp x)
          ∂spatialMeasure D ∂timeMeasure b T) =
        ∫ t, ∫ x, r (x,t) * (v t).scalarLp x ∂spatialMeasure D ∂timeMeasure b T) ∧
    (∀ᵐ t ∂timeMeasure b T, ∀ v : V,
      Integrable (fun x => inner ℝ (Xi (x,t)) (v.gradientLp x)) (spatialMeasure D) ∧
      Integrable (fun x => r (x,t) * v.scalarLp x) (spatialMeasure D) ∧
      d t v + (∫ x, inner ℝ (Xi (x,t)) (v.gradientLp x) ∂spatialMeasure D) =
        ∫ x, r (x,t) * v.scalarLp x ∂spatialMeasure D)
```

<a id="theorem-pparabolic-existence-rothe-integral-euler-equation-all-tests-1eebb616"></a>
### `PParabolic.Existence.Rothe.integral_euler_equation_all_tests`

**Audit status:** Comparator group: `RotheReaction`; included in the release axiom audit.

**Source:** [`PParabolic/Existence/Rothe/IntegralEulerEquationAllTests.lean`](../../PParabolic/Existence/Rothe/IntegralEulerEquationAllTests.lean#L30)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 3.6 (monotone evolution for the bounded approximations, Subsection 3.3). The paper invokes [\[Lions\]](../REFERENCES.md#ref-lions) and [\[Showalter, Proposition III.4.1\]](../REFERENCES.md#ref-showalter) for the evolution theorem and [\[Showalter, Proposition III.1.2\]](../REFERENCES.md#ref-showalter) for energy regularity.

**Docstring**

Source (manuscript, `supp:lem:cell-testing`).

Let $`n\ge2`$, $`D`$ open and bounded, $`p\gt1`$, $`b\lt T`$, $`V`$ the Dirichlet space, and $`N\ge1`$. For $`k\lt N`$ let $`d_k\in V^*`$, $`J_k\in L^{p'}(D;\mathbb R^n)`$ and $`R_k\in L^{p'}(D)`$ satisfy $`d_k(v)+\int_DJ_k\cdot\nabla v\,dx=\int_DR_k\,v\,dx`$ for all $`v\in V`$. Let $`d,J,R`$ be the piecewise constant profiles on the $`N`$ equal subintervals of $`(b,T)`$. Then for every $`v\in L^p((b,T);V)`$, the time integrands are integrable and

  ```math
  \int_b^Td(t)(v(t))\,dt+\int_b^T\!\int_DJ\cdot\nabla v\,dx\,dt=\int_b^T\!\int_DR\,v\,dx\,dt.
  ```

```lean
theorem integral_euler_equation_all_tests
    {b T : ℝ} (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (d : Fin N → Vstar)
    (J : Fin N → Lp (HilbertVec n) p.dual.q (spatialMeasure D))
    (R : Fin N → Lp ℝ p.dual.q (spatialMeasure D))
    (heq : ∀ k v, d k v + (∫ x, inner ℝ (J k x) (v.gradientLp x) ∂spatialMeasure D) =
      ∫ x, R k x * v.scalarLp x ∂spatialMeasure D) :
    ∀ v : Lp V p.q (timeMeasure b T),
      let ds := uniformStepProfile hbt hN d
      let Js := uniformStepProfile hbt hN J
      let Rs := uniformStepProfile hbt hN R
      Integrable (fun t => ds t (v t)) (timeMeasure b T) ∧
      Integrable (fun t => ∫ x, inner ℝ (Js t x) ((v t).gradientLp x)
        ∂spatialMeasure D) (timeMeasure b T) ∧
      Integrable (fun t => ∫ x, Rs t x * (v t).scalarLp x
        ∂spatialMeasure D) (timeMeasure b T) ∧
      (∫ t, ds t (v t) ∂timeMeasure b T) +
        (∫ t, ∫ x, inner ℝ (Js t x) ((v t).gradientLp x)
          ∂spatialMeasure D ∂timeMeasure b T) =
        ∫ t, ∫ x, Rs t x * (v t).scalarLp x ∂spatialMeasure D ∂timeMeasure b T
```

<a id="theorem-pparabolic-functionspaces-dirichletspace-exists-initial-euler-approximation-pos-104fc08b"></a>
### `PParabolic.FunctionSpaces.DirichletSpace.exists_initial_euler_approximation_pos`

**Audit status:** Comparator group: `RotheReaction`; included in the release axiom audit.

**Source:** [`PParabolic/Existence/Rothe/Initialization/ExistsInitialEulerApproximationPos.lean`](../../PParabolic/Existence/Rothe/Initialization/ExistsInitialEulerApproximationPos.lean#L31)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 3.6 (monotone evolution for the bounded approximations, Subsection 3.3). The paper invokes [\[Lions\]](../REFERENCES.md#ref-lions) and [\[Showalter, Proposition III.4.1\]](../REFERENCES.md#ref-showalter) for the evolution theorem and [\[Showalter, Proposition III.1.2\]](../REFERENCES.md#ref-showalter) for energy regularity.

**Docstring**

Source (manuscript, `supp:lem:initial-approximation`).

Let $`n\ge2`$, $`D`$ open and bounded, $`p\gt1`$ with $`\frac{2n}{n+2}\lt p`$, and $`q_0\in L^2(D)`$. There is a family $`w(h)`$ in the Dirichlet space $`V`$ such that $`\iota w(h)\to q_0`$ in $`L^2(D)`$ and $`h\|w(h)\|_V^p\to0`$ as $`h\downarrow0`$, and $`\|\iota w(h)\|_{L^2(D)}\le\|q_0\|_{L^2(D)}+1`$ for every $`h\gt0`$.

```lean
theorem exists_initial_euler_approximation_pos
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (q0 : H) :
    ∃ w : ℝ → V,
      Tendsto (fun h => toValueLp hp (w h)) (𝓝[>] (0 : ℝ)) (𝓝 q0) ∧
      Tendsto (fun h => h * ‖w h‖ ^ p.val) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ h : ℝ, 0 < h → ‖toValueLp hp (w h)‖ ≤ ‖q0‖ + 1
```

<a id="theorem-pparabolic-iscauchydirichletsolution-eq-83a1c47d"></a>
### `PParabolic.IsCauchyDirichletSolution.eq`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Existence/API/CauchyDirichletUniqueness.lean`](../../PParabolic/Existence/API/CauchyDirichletUniqueness.lean#L23)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 3.6 (uniqueness of the bounded approximations, Subsection 3.3). The paper invokes [\[Lions\]](../REFERENCES.md#ref-lions) and [\[Showalter, Proposition III.4.1\]](../REFERENCES.md#ref-showalter).

**Docstring**

Solutions with the same initial value and bounded nonincreasing reaction agree.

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

## Definitions

<a id="theorem-pparabolic-existence-energyspacedirichletequiv-5b58185f"></a>
### `PParabolic.Existence.energySpaceDirichletEquiv`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Existence/API/EnergySpaceDirichletEquiv.lean`](../../PParabolic/Existence/API/EnergySpaceDirichletEquiv.lean#L21)

**Docstring**

The energy-space and Dirichlet-space equivalence with the named energy guard.

For $`n\ge2`$, $`D\subset\mathbb R^n`$ open and bounded, and $`p\gt1`$ with $`\frac{2n}{n+2}\lt p`$, `energySpaceDirichletEquiv` is a bijection (type equivalence) from `EnergySpace p D` to the Dirichlet space `DirichletSpace` on $`D`$. `EnergySpace p D` consists of the pairs $`(G,w)\in L^p(D;\mathbb R^n)\times L^2(D)`$ for which some $`W^{1,p}_0(D)`$ function has value $`w`$ and gradient $`G`$ a.e.; `DirichletSpace` is the zero-trace Sobolev space carrying the gradient norm.

```lean
def PParabolic.Existence.energySpaceDirichletEquiv :
    {n : ℕ} →
    (hn : 2 ≤ n) →
    {D : Set (PParabolic.Space n)} →
    (ho : IsOpen D) →
    (hb : Bornology.IsBounded D) →
    (p : PParabolic.Exponent) →
    PParabolic.IsEnergyExponent n p →
    PParabolic.FunctionSpaces.EnergySpace p D ≃ PParabolic.FunctionSpaces.DirichletSpace hn p ho hb
```
