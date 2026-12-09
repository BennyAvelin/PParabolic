# FunctionSpaces

[Main results](../THEOREMS.md) · [Catalogue by area](README.md) · [Package overview](../OVERVIEW.md)

## Theorems

<a id="theorem-pparabolic-functionspaces-evolution-elpnorm-uniformtimeaverageprofile-sub-le-f6b80e00"></a>
### `PParabolic.FunctionSpaces.Evolution.eLpNorm_uniformTimeAverageProfile_sub_le`

**Audit status:** Comparator group: `RotheReaction`; included in the release axiom audit.

**Source:** [`PParabolic/FunctionSpaces/TimeDependent/Averaging/ELpNormUniformTimeAverageProfileSubLe.lean`](../../PParabolic/FunctionSpaces/TimeDependent/Averaging/ELpNormUniformTimeAverageProfileSubLe.lean#L30)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 3.6 (monotone evolution for the bounded approximations, Subsection 3.3). The paper invokes [\[Lions\]](../REFERENCES.md#ref-lions) and [\[Showalter, Proposition III.4.1\]](../REFERENCES.md#ref-showalter) for the evolution theorem and [\[Showalter, Proposition III.1.2\]](../REFERENCES.md#ref-showalter) for energy regularity.

**Docstring**

Source (manuscript, `supp:lem:cell-testing`).

Let $`E`$ be a complete normed real vector space, $`r\gt1`$, $`b\lt T`$, and $`N\ge1`$. Suppose $`v,v'\in L^r((b,T);E)`$ and $`v'`$ is the distributional time derivative of $`v`$, meaning that $`\int_b^T\phi'(t)v(t)\,dt=-\int_b^T\phi(t)v'(t)\,dt`$ for every $`\phi\in C_c^\infty((b,T))`$. If $`\bar v_N`$ is the profile equal on each of the $`N`$ equal subintervals to the time average of $`v`$ there, then $`\|\bar v_N-v\|_{L^r((b,T);E)}\le (T-b)N^{-1}\|v'\|_{L^r((b,T);E)}`$.

```lean
theorem eLpNorm_uniformTimeAverageProfile_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (r : Exponent) {b T : ℝ} (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (v vprime : Time b T → E)
    (hv : MemLp v r.q (timeMeasure b T))
    (hvprime : MemLp vprime r.q (timeMeasure b T))
    (hder : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo b T →
      (∫ t : Time b T, deriv φ t.val • v t ∂timeMeasure b T) =
        -(∫ t : Time b T, φ t.val • vprime t ∂timeMeasure b T)) :
    eLpNorm (fun t => uniformTimeAverageProfile hbt hN v t - v t) r.q
      (timeMeasure b T) ≤ ENNReal.ofReal (uniformStep b T N) *
        eLpNorm vprime r.q (timeMeasure b T)
```

<a id="theorem-pparabolic-integral-inner-interval-average-product-07ab03fd"></a>
### `PParabolic.integral_inner_interval_average_product`

**Audit status:** Comparator group: `WeakEquation`; included in the release axiom audit.

**Source:** [`PParabolic/FunctionSpaces/TimeDependent/Averaging/IntegralInnerIntervalAverageProduct.lean`](../../PParabolic/FunctionSpaces/TimeDependent/Averaging/IntegralInnerIntervalAverageProduct.lean#L25)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 5.7 (homogeneous comparison solution). The paper uses [\[KuMiRiesz, Section 2.2, equation (2.5)\]](../REFERENCES.md#ref-kumiriesz) for the construction and [\[Lions\]](../REFERENCES.md#ref-lions) and [\[Showalter, Proposition III.4.1 and p. 126\]](../REFERENCES.md#ref-showalter) for existence.

**Docstring**

Source (manuscript, `bridge:averaging-pairing`).

Let $`p\gt1`$, let $`D\subset\mathbb R^n`$ be bounded, and let $`b\lt T`$. For a partition $`b=c_0\lt c_1\lt\cdots\lt c_N=T`$ with $`N\ge1`$, define $`I_k=(c_k,c_{k+1}]`$ and $`(\mathcal E f)(x,t)=\sum_{k=0}^{N-1}\mathbf 1_{I_k}(t)(c_{k+1}-c_k)^{-1}\int_{c_k}^{c_{k+1}}f(x,s)\,ds`$. For $`F\in L^{p'}(D\times(b,T);\mathbb R^n)`$ and $`\Phi\in L^p(D\times(b,T);\mathbb R^n)`$, where $`p'=p/(p-1)`$, both averages belong to their respective spaces, both pairings are integrable, and $`\int_{D\times(b,T)}\langle\mathcal EF,\Phi\rangle=\int_{D\times(b,T)}\langle F,\mathcal E\Phi\rangle`$.

```lean
theorem integral_inner_interval_average_product
    {n : ℕ} (p : Exponent) (D : Set (Space n)) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T) (N : ℕ) (hN : 0 < N)
    (c : Fin (N + 1) → ClosedTime b T)
    (hc : StrictMono (fun k => (c k).val))
    (hfirst : (c 0).val = b) (hlast : (c (Fin.last N)).val = T)
    (F Φ : Space n × Time b T → HilbertVec n)
    (hF : MemLp F p.dual.q (spaceTimeMeasure D b T))
    (hΦ : MemLp Φ p.q (spaceTimeMeasure D b T)) :
    let Q := fun k : Fin N => {t : Time b T | (c k.castSucc).val < t.val ∧ t.val ≤ (c k.succ).val}
    let E := fun (f : Space n × Time b T → HilbertVec n) (xt : Space n × Time b T) =>
      ∑ k : Fin N, (Q k).indicator
        (fun _ => ((c k.succ).val - (c k.castSucc).val)⁻¹ •
          ∫ s in Q k, f (xt.1,s) ∂timeMeasure b T) xt.2
    MemLp (E F) p.dual.q (spaceTimeMeasure D b T) ∧
    MemLp (E Φ) p.q (spaceTimeMeasure D b T) ∧
    Integrable (fun xt => inner ℝ (E F xt) (Φ xt)) (spaceTimeMeasure D b T) ∧
    Integrable (fun xt => inner ℝ (F xt) (E Φ xt)) (spaceTimeMeasure D b T) ∧
    (∫ xt, inner ℝ (E F xt) (Φ xt) ∂spaceTimeMeasure D b T) =
      ∫ xt, inner ℝ (F xt) (E Φ xt) ∂spaceTimeMeasure D b T
```

<a id="theorem-pparabolic-interval-average-product-pairing-error-and-weak-limit-iff-7f94e3d8"></a>
### `PParabolic.interval_average_product_pairing_error_and_weak_limit_iff`

**Audit status:** Comparator group: `WeakEquation`; included in the release axiom audit.

**Source:** [`PParabolic/FunctionSpaces/TimeDependent/Averaging/IntervalAverageProductPairingErrorAndWeakLimitIff.lean`](../../PParabolic/FunctionSpaces/TimeDependent/Averaging/IntervalAverageProductPairingErrorAndWeakLimitIff.lean#L25)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 5.7 (homogeneous comparison solution). The paper uses [\[KuMiRiesz, Section 2.2, equation (2.5)\]](../REFERENCES.md#ref-kumiriesz) for the construction and [\[Lions\]](../REFERENCES.md#ref-lions) and [\[Showalter, Proposition III.4.1 and p. 126\]](../REFERENCES.md#ref-showalter) for existence.

**Docstring**

Source (manuscript, `bridge:averaging-pairing`).

Let $`p\gt1`$, let $`D\subset\mathbb R^n`$ be bounded, and let $`b\lt T`$. Let $`\ell`$ be a filter on an index set $`\iota`$. For each $`j\in\iota`$, suppose $`b=c_{j,0}\lt\cdots\lt c_{j,N_j}=T`$ with $`N_j\ge1`$, and the largest cell length tends to zero along $`\ell`$; let $`\mathcal E_j`$ denote the spatially applied time-cell averaging operator for this partition, with each cell $`(c_{j,k},c_{j,k+1}]`$. If $`F_j\in L^{p\prime}(D\times(b,T);\mathbb R^n)`$ and $`\|F_j\|_{L^{p\prime}}\le M`$ for every $`j`$, then $`\mathcal E_jF_j\in L^{p\prime}`$ for every $`j`$, and for every $`\Phi\in L^p(D\times(b,T);\mathbb R^n)`$ the pairings $`\int\langle\mathcal E_jF_j-F_j,\Phi\rangle`$ tend to zero along $`\ell`$. Moreover, for every $`f\in L^{p\prime}(D\times(b,T);\mathbb R^n)`$, the averages $`\mathcal E_jF_j`$ converge weakly to $`f`$ along $`\ell`$ if and only if $`F_j`$ converge weakly to $`f`$ along $`\ell`$.

```lean
theorem interval_average_product_pairing_error_and_weak_limit_iff
    {n : ℕ} (p : Exponent) (D : Set (Space n)) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T) {ι : Type*} (l : Filter ι)
    (N : ι → ℕ) (hN : ∀ j, 0 < N j)
    (c : (j : ι) → Fin (N j + 1) → ClosedTime b T)
    (hc : ∀ j, StrictMono (fun k => (c j k).val))
    (hfirst : ∀ j, (c j 0).val = b)
    (hlast : ∀ j, (c j (Fin.last (N j))).val = T)
    (hmesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, ∀ k : Fin (N j),
      (c j k.succ).val - (c j k.castSucc).val < ε)
    (F : ι → Space n × Time b T → HilbertVec n)
    (hF : ∀ j, MemLp (F j) p.dual.q (spaceTimeMeasure D b T))
    (M : ℝ) (hM : ∀ j, ‖(hF j).toLp (F j)‖ ≤ M) :
    let E := fun (j : ι) (f : Space n × Time b T → HilbertVec n)
      (xt : Space n × Time b T) =>
      ∑ k : Fin (N j),
        {t : Time b T | (c j k.castSucc).val < t.val ∧ t.val ≤ (c j k.succ).val}.indicator
        (fun _ => ((c j k.succ).val - (c j k.castSucc).val)⁻¹ •
          ∫ s : Time b T in {t | (c j k.castSucc).val < t.val ∧ t.val ≤ (c j k.succ).val},
            f (xt.1,s) ∂timeMeasure b T) xt.2
    ∃ hAvg : ∀ j, MemLp (E j (F j)) p.dual.q (spaceTimeMeasure D b T),
      (∀ Φ : Space n × Time b T → HilbertVec n,
        MemLp Φ p.q (spaceTimeMeasure D b T) →
        Tendsto (fun j => ∫ xt, inner ℝ (E j (F j) xt - F j xt) (Φ xt)
          ∂spaceTimeMeasure D b T) l (𝓝 0)) ∧
      ∀ f : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T),
        (∀ L : StrongDual ℝ (Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T)),
          Tendsto (fun j => L ((hAvg j).toLp (E j (F j)))) l (𝓝 (L f))) ↔
        (∀ L : StrongDual ℝ (Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T)),
          Tendsto (fun j => L ((hF j).toLp (F j))) l (𝓝 (L f)))
```

<a id="theorem-pparabolic-tendsto-interval-average-profile-88611ac4"></a>
### `PParabolic.tendsto_interval_average_profile`

**Audit status:** Comparator group: `WeakEquation`; included in the release axiom audit.

**Source:** [`PParabolic/FunctionSpaces/TimeDependent/Averaging/TendstoIntervalAverageProfile.lean`](../../PParabolic/FunctionSpaces/TimeDependent/Averaging/TendstoIntervalAverageProfile.lean#L25)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 5.7 (homogeneous comparison solution). The paper uses [\[KuMiRiesz, Section 2.2, equation (2.5)\]](../REFERENCES.md#ref-kumiriesz) for the construction and [\[Lions\]](../REFERENCES.md#ref-lions) and [\[Showalter, Proposition III.4.1 and p. 126\]](../REFERENCES.md#ref-showalter) for existence.

**Docstring**

Source (manuscript, `bridge:averaging-pairing`).

Let $`X`$ be a complete normed real vector space, $`1\le q\lt\infty`$, and $`b\lt T`$. Along a filter-indexed family of partitions of $`[b,T]`$ with strictly increasing nodes, endpoints $`b,T`$, and mesh tending to zero, let $`\mathcal E_jg`$ be the profile of time-cell averages of $`g`$. For each $`g\in L^q((b,T);X)`$, every $`\mathcal E_jg`$ belongs to $`L^q`$ with $`\|\mathcal E_jg\|_{L^q}\le\|g\|_{L^q}`$, and $`\|\mathcal E_jg-g\|_{L^q((b,T);X)}\to0`$.

```lean
theorem tendsto_interval_average_profile
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (q : ℝ≥0∞) (hq : 1 ≤ q) (hqfin : q ≠ ∞)
    {b T : ℝ} (hbt : b < T) {ι : Type*} (l : Filter ι)
    (N : ι → ℕ) (hN : ∀ j, 0 < N j)
    (c : (j : ι) → Fin (N j + 1) → ClosedTime b T)
    (hc : ∀ j, StrictMono (fun k => (c j k).val))
    (hfirst : ∀ j, (c j 0).val = b)
    (hlast : ∀ j, (c j (Fin.last (N j))).val = T)
    (hmesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, ∀ k : Fin (N j),
      (c j k.succ).val - (c j k.castSucc).val < ε)
    (g : Time b T → X) (hg : MemLp g q (timeMeasure b T)) :
    let E := fun (j : ι) (t : Time b T) => ∑ k : Fin (N j),
      {r : Time b T | (c j k.castSucc).val < r.val ∧ r.val ≤ (c j k.succ).val}.indicator
      (fun _ => ((c j k.succ).val - (c j k.castSucc).val)⁻¹ •
        ∫ s : Time b T in {r | (c j k.castSucc).val < r.val ∧ r.val ≤ (c j k.succ).val},
          g s ∂timeMeasure b T) t
    (∀ j, MemLp (E j) q (timeMeasure b T) ∧
      eLpNorm (E j) q (timeMeasure b T) ≤ eLpNorm g q (timeMeasure b T)) ∧
    Tendsto (fun j => eLpNorm (fun t => E j t - g t) q (timeMeasure b T)) l (𝓝 0)
```

## Definitions

<a id="theorem-pparabolic-functionspaces-dirichletspace-c2954e7a"></a>
### `PParabolic.FunctionSpaces.DirichletSpace`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/Sobolev/Dirichlet/DirichletSpace.lean`](../../PParabolic/FunctionSpaces/Sobolev/Dirichlet/DirichletSpace.lean#L32)

**Docstring**

The source Dirichlet space, retaining exactly the existing zero-trace AE classes.
The dimension and bounded-domain assumptions make the gradient norm a genuine norm.

Let $`n\ge 2`$, let $`D\subseteq\mathbb R^n`$ be bounded and open, and let $`p\in(1,\infty)`$. The Dirichlet space is $`W_0^{1,p}(D)`$ with the norm $`\|u\|=\|\nabla u\|_{L^p(D;\mathbb R^n)}`$, using the Euclidean norm on gradients. Its elements are pairs of almost-everywhere classes $`([u],[\nabla u])`$ represented by a Sobolev function that can be approximated in $`W^{1,p}(D)`$ by functions in $`C_c^\infty(D)`$.

```lean
structure _root_.PParabolic.FunctionSpaces.DirichletSpace {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D) where
  toClass : PParabolic.FunctionSpaces.ZeroTraceClass p ho
```

<a id="theorem-pparabolic-functionspaces-dirichletspace-fluxdensitytodual-232dbbc4"></a>
### `PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/GelfandTriple/SpatialDualOperators.lean`](../../PParabolic/FunctionSpaces/GelfandTriple/SpatialDualOperators.lean#L57)

**Docstring**

The literal flux pairing composed with the original gradient projection.

Let $`n\ge 2`$, let $`D\subseteq\mathbb R^n`$ be bounded and open, and let $`p\in(1,\infty)`$ with $`p'=p/(p-1)`$. Set $`V=W_0^{1,p}(D)`$ with norm $`\|v\|_V=\|\nabla v\|_{L^p(D;\mathbb R^n)}`$. The flux pairing is the continuous linear map from $`L^{p'}(D;\mathbb R^n)`$ to $`V^*`$ that sends $`F`$ to the functional

```math
v\longmapsto \int_D F(x)\cdot\nabla v(x)\,dx,\qquad v\in V.
```

```lean
def _root_.PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
    PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb
```

<a id="theorem-pparabolic-functionspaces-dirichletspace-gradientlp-b4dae00c"></a>
### `PParabolic.FunctionSpaces.DirichletSpace.gradientLp`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/Sobolev/Dirichlet/DirichletSpace.lean`](../../PParabolic/FunctionSpaces/Sobolev/Dirichlet/DirichletSpace.lean#L111)

**Docstring**

The Euclidean-vector Lp weak-gradient class is unchanged.

Let $`n\ge 2`$, let $`D\subseteq\mathbb R^n`$ be bounded and open, and let $`p\in(1,\infty)`$. For $`u`$ in the gradient-norm Dirichlet space $`W_0^{1,p}(D)`$, the gradient projection returns the almost-everywhere class $`[\nabla u]\in L^p(D;\mathbb R^n)`$ of its weak gradient, with the Euclidean norm on the vector values.

```lean
def _root_.PParabolic.FunctionSpaces.DirichletSpace.gradientLp (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : PParabolic.FunctionSpaces.GradientLp p D
```

<a id="theorem-pparabolic-functionspaces-dirichletspace-htodual-df55bbe3"></a>
### `PParabolic.FunctionSpaces.DirichletSpace.hToDual`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/API/DirichletDualMap.lean`](../../PParabolic/FunctionSpaces/API/DirichletDualMap.lean#L19)

**Docstring**

Pull back the real L² inner product to the Dirichlet dual in the energy range.

For $`n\ge2`$, an open bounded $`D\subset\mathbb R^n`$, and $`p\gt2n/(n+2)`$, let $`\mathcal V_p(D)=W^{1,p}_0(D)`$ with its gradient norm and $`J:\mathcal V_p(D)\to L^2(D)`$ be the value map. The map `hToDual` is the continuous linear map from $`L^2(D)`$ to $`\mathcal V_p(D)^*`$ given by $`q\mapsto[v\mapsto\int_D q(x)Jv(x)\,dx]`$.

```lean
noncomputable def PParabolic.FunctionSpaces.DirichletSpace.hToDual :
    {n : ℕ} → {hn : 2 ≤ n} → {p : Exponent} → {D : Set (Space n)} →
      {ho : IsOpen D} → {hb : Bornology.IsBounded D} → IsEnergyExponent n p →
      FunctionSpaces.ValueLp D →L[ℝ] StrongDual ℝ (FunctionSpaces.DirichletSpace hn p ho hb)
```

<a id="theorem-pparabolic-functionspaces-dirichletspace-higherexponent-d5a2f4a9"></a>
### `PParabolic.FunctionSpaces.DirichletSpace.higherExponent`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/API/DirichletHigherEmbedding.lean`](../../PParabolic/FunctionSpaces/API/DirichletHigherEmbedding.lean#L19)

**Docstring**

The higher Sobolev exponent depends only on the dimension and the energy exponent.

For an exponent $`p\gt1`$ with $`p\gt2n/(n+2)`$, `higherExponent` is the real number $`q`$ defined by $`\rho=(\max\{1,2n/(n+2)\}+\min\{p,2\})/2`$ and $`q=(2+(\rho^{-1}-n^{-1})^{-1})/2`$, with $`n`$ viewed as a real number and real inversion interpreted by the total convention $`0^{-1}=0`$. Thus the selected higher Sobolev exponent depends only on $`n`$ and $`p`$.

```lean
noncomputable def PParabolic.FunctionSpaces.DirichletSpace.higherExponent {n : ℕ}
    (p : Exponent) (_hp : IsEnergyExponent n p) : ℝ
```

<a id="theorem-pparabolic-functionspaces-dirichletspace-scalarlp-6aff73c1"></a>
### `PParabolic.FunctionSpaces.DirichletSpace.scalarLp`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/Sobolev/Dirichlet/DirichletSpace.lean`](../../PParabolic/FunctionSpaces/Sobolev/Dirichlet/DirichletSpace.lean#L107)

**Docstring**

The scalar Lp value class is unchanged.

Let $`n\ge 2`$, let $`D\subseteq\mathbb R^n`$ be bounded and open, and let $`p\in(1,\infty)`$. For $`u`$ in the gradient-norm Dirichlet space $`W_0^{1,p}(D)`$, the scalar projection returns the almost-everywhere class $`[u]\in L^p(D)`$ of its values.

```lean
def _root_.PParabolic.FunctionSpaces.DirichletSpace.scalarLp (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)
```

<a id="theorem-pparabolic-functionspaces-dirichletspace-timedifferencelinear-b7fdf974"></a>
### `PParabolic.FunctionSpaces.DirichletSpace.timeDifferenceLinear`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/API/DirichletTimeDifference.lean`](../../PParabolic/FunctionSpaces/API/DirichletTimeDifference.lean#L21)

**Docstring**

The time-difference linear form with the named energy guard.

For $`n\ge2`$, open bounded $`D\subset\mathbb R^n`$, and $`p\gt2n/(n+2)`$, write $`J`$ for the value map from $`\mathcal V_p(D)=W^{1,p}_0(D)`$ with its gradient norm into $`L^2(D)`$. Given $`h\in\mathbb R`$, $`q\in L^2(D)`$, and $`u\in\mathcal V_p(D)`$, `timeDifferenceLinear` is the real-linear functional on $`\mathcal V_p(D)`$ sending $`v`$ to $`h^{-1}\int_D(Ju-q)\,Jv\,dx`$, with the convention $`0^{-1}=0`$, so the functional is zero when $`h=0`$.

```lean
def PParabolic.FunctionSpaces.DirichletSpace.timeDifferenceLinear :
    {n : ℕ} →
    {hn : 2 ≤ n} →
    {p : PParabolic.Exponent} →
    {D : Set (PParabolic.Space n)} →
    {ho : IsOpen D} →
    {hb : Bornology.IsBounded D} →
    PParabolic.IsEnergyExponent n p →
    ℝ →
    ↥(PParabolic.FunctionSpaces.ValueLp D) →
    PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →
    PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →ₗ[ℝ] ℝ
```

<a id="theorem-pparabolic-functionspaces-dirichletspace-tohighercontinuouslinearmap-4e4b23fb"></a>
### `PParabolic.FunctionSpaces.DirichletSpace.toHigherContinuousLinearMap`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/API/DirichletHigherEmbedding.lean`](../../PParabolic/FunctionSpaces/API/DirichletHigherEmbedding.lean#L24)

**Docstring**

The continuous higher-integrability embedding in the energy exponent range.

Let $`n\ge2`$, $`D\subset\mathbb R^n`$ be open and bounded, and $`p\gt2n/(n+2)`$. With $`q`$ the exponent defined by `higherExponent`, `toHigherContinuousLinearMap` is the continuous real-linear map from $`\mathcal V_p(D)=W^{1,p}_0(D)`$, equipped with its gradient norm, to $`L^q(D)`$ that sends each Sobolev class to its scalar-value class. The output is the same almost-everywhere value represented in the higher-integrability space.

```lean
noncomputable def PParabolic.FunctionSpaces.DirichletSpace.toHigherContinuousLinearMap
    {n : ℕ} {hn : 2 ≤ n} {p : Exponent} {D : Set (Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} (hp : IsEnergyExponent n p)
```

<a id="theorem-pparabolic-functionspaces-dirichletspace-tohigherlinear-d3060df9"></a>
### `PParabolic.FunctionSpaces.DirichletSpace.toHigherLinear`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/API/DirichletHigherEmbedding.lean`](../../PParabolic/FunctionSpaces/API/DirichletHigherEmbedding.lean#L41)

**Docstring**

The higher-integrability value map is real linear in the energy exponent range.

Let $`n\ge2`$, $`D\subset\mathbb R^n`$ be open and bounded, and $`p\gt2n/(n+2)`$. With $`q`$ the exponent defined by `higherExponent`, `toHigherLinear` is the real-linear map from $`\mathcal V_p(D)=W^{1,p}_0(D)`$ to $`L^q(D)`$ that sends each element to its scalar-value class, represented by the same function almost everywhere.

```lean
noncomputable def PParabolic.FunctionSpaces.DirichletSpace.toHigherLinear :
    {n : ℕ} → {hn : 2 ≤ n} → {p : Exponent} → {D : Set (Space n)} →
      {ho : IsOpen D} → {hb : Bornology.IsBounded D} → (hp : IsEnergyExponent n p) →
      FunctionSpaces.DirichletSpace hn p ho hb →ₗ[ℝ]
        MeasureTheory.Lp ℝ
          (ENNReal.ofReal (FunctionSpaces.Internal.Legacy.DirichletSpace.higherExponent hn p hp))
          (FunctionSpaces.spatialMeasure D)
```

<a id="theorem-pparabolic-functionspaces-dirichletspace-tohigherlp-664dedbb"></a>
### `PParabolic.FunctionSpaces.DirichletSpace.toHigherLp`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/API/DirichletHigherEmbedding.lean`](../../PParabolic/FunctionSpaces/API/DirichletHigherEmbedding.lean#L31)

**Docstring**

The higher-integrability value retains the scalar almost-everywhere class.

Let $`n\ge2`$, $`D\subset\mathbb R^n`$ be open and bounded, and $`p\gt2n/(n+2)`$. With $`q`$ the exponent defined by `higherExponent`, `toHigherLp` sends an element of $`\mathcal V_p(D)=W^{1,p}_0(D)`$ to its scalar-value equivalence class in $`L^q(D)`$, using the same almost-everywhere representative.

```lean
noncomputable def PParabolic.FunctionSpaces.DirichletSpace.toHigherLp :
    {n : ℕ} → {hn : 2 ≤ n} → {p : Exponent} → {D : Set (Space n)} →
      {ho : IsOpen D} → {hb : Bornology.IsBounded D} → (hp : IsEnergyExponent n p) →
      FunctionSpaces.DirichletSpace hn p ho hb →
        MeasureTheory.Lp ℝ
          (ENNReal.ofReal (FunctionSpaces.Internal.Legacy.DirichletSpace.higherExponent hn p hp))
          (FunctionSpaces.spatialMeasure D)
```

<a id="theorem-pparabolic-functionspaces-dirichletspace-tovaluecontinuouslinearmap-e9057a03"></a>
### `PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/API/DirichletValueEmbedding.lean`](../../PParabolic/FunctionSpaces/API/DirichletValueEmbedding.lean#L19)

**Docstring**

The continuous Dirichlet embedding into real L² in the energy exponent range.

Let $`n\ge2`$, $`D\subset\mathbb R^n`$ be open and bounded, and $`p\gt2n/(n+2)`$. `toValueContinuousLinearMap` is the continuous real-linear value map from $`\mathcal V_p(D)=W^{1,p}_0(D)`$, with its gradient norm, into $`L^2(D)`$; it sends each zero-trace Sobolev class to its scalar-value class.

```lean
noncomputable def PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap :
    {n : ℕ} → {hn : 2 ≤ n} → {p : Exponent} → {D : Set (Space n)} →
      {ho : IsOpen D} → {hb : Bornology.IsBounded D} → IsEnergyExponent n p →
      FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] FunctionSpaces.ValueLp D
```

<a id="theorem-pparabolic-functionspaces-dirichletspace-tovaluelinear-b0fb8b7d"></a>
### `PParabolic.FunctionSpaces.DirichletSpace.toValueLinear`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/API/DirichletValueMaps.lean`](../../PParabolic/FunctionSpaces/API/DirichletValueMaps.lean#L19)

**Docstring**

The Dirichlet value map as a real linear map in the energy exponent range.

Let $`n\ge2`$, $`D\subset\mathbb R^n`$ be open and bounded, and $`p\gt2n/(n+2)`$. `toValueLinear` is the real-linear map from $`\mathcal V_p(D)=W^{1,p}_0(D)`$ to $`L^2(D)`$ that sends each element to its scalar-value equivalence class.

```lean
noncomputable def PParabolic.FunctionSpaces.DirichletSpace.toValueLinear
    : {n : ℕ} →
      {hn : 2 ≤ n} →
      {p : PParabolic.Exponent} →
      {D : Set (PParabolic.Space n)} →
      {ho : IsOpen D} →
      {hb : Bornology.IsBounded D} →
      PParabolic.IsEnergyExponent n p →
      PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →ₗ[ℝ] ↥(PParabolic.FunctionSpaces.ValueLp D)
```

<a id="theorem-pparabolic-functionspaces-dirichletspace-tovaluelp-9a7bacfb"></a>
### `PParabolic.FunctionSpaces.DirichletSpace.toValueLp`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/API/DirichletValueMaps.lean`](../../PParabolic/FunctionSpaces/API/DirichletValueMaps.lean#L31)

**Docstring**

The L² value class of a Dirichlet function in the energy exponent range.

Let $`n\ge2`$, $`D\subset\mathbb R^n`$ be open and bounded, and $`p\gt2n/(n+2)`$. `toValueLp` sends a zero-trace Sobolev class in $`\mathcal V_p(D)=W^{1,p}_0(D)`$ to its scalar-value equivalence class in $`L^2(D)`$.

```lean
noncomputable def PParabolic.FunctionSpaces.DirichletSpace.toValueLp
    : {n : ℕ} →
      {hn : 2 ≤ n} →
      {p : PParabolic.Exponent} →
      {D : Set (PParabolic.Space n)} →
      {ho : IsOpen D} →
      {hb : Bornology.IsBounded D} →
      PParabolic.IsEnergyExponent n p →
      PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →
      ↥(PParabolic.FunctionSpaces.ValueLp D)
```

<a id="theorem-pparabolic-functionspaces-energyspace-ofzerotrace-eb380606"></a>
### `PParabolic.FunctionSpaces.EnergySpace.ofZeroTrace`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/API/ZeroTraceWitnessEnergySpace.lean`](../../PParabolic/FunctionSpaces/API/ZeroTraceWitnessEnergySpace.lean#L19)

**Docstring**

Regard a zero-trace Sobolev witness as an energy-space element.

Let $`n\ge2`$, $`D\subset\mathbb R^n`$ be open and bounded, and $`p\gt2n/(n+2)`$. The map `ofZeroTrace` sends a zero-trace Sobolev witness $`w\in W^{1,p}_0(D)`$ to the energy-space element represented by the pair consisting of its $`L^2(D)`$ value class and its $`L^p(D;\mathbb R^n)`$ weak-gradient class.

```lean
noncomputable def PParabolic.FunctionSpaces.EnergySpace.ofZeroTrace
    : {n : ℕ} →
      2 ≤ n →
      {D : Set (PParabolic.Space n)} →
      IsOpen D →
      Bornology.IsBounded D →
      (p : PParabolic.Exponent) →
      PParabolic.IsEnergyExponent n p →
      PParabolic.FunctionSpaces.W10pFunction D p.q →
      PParabolic.FunctionSpaces.EnergySpace p D
```

<a id="theorem-pparabolic-functionspaces-evolution-closedtime-638c68e0"></a>
### `PParabolic.FunctionSpaces.Evolution.ClosedTime`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/TimeDependent/TimeInterval.lean`](../../PParabolic/FunctionSpaces/TimeDependent/TimeInterval.lean#L30)

**Docstring**

The domain of the source continuous H-valued representative.

For real $`b`$ and $`T`$, the closed time set is $`[b,T]=\{t\in\mathbb R:b\le t\le T\}`$.

```lean
abbrev _root_.PParabolic.FunctionSpaces.Evolution.ClosedTime (b T : ℝ)
```

<a id="theorem-pparabolic-functionspaces-evolution-dirichletdual-f0f47e65"></a>
### `PParabolic.FunctionSpaces.Evolution.DirichletDual`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/TimeDependent/EvolutionSpaces.lean`](../../PParabolic/FunctionSpaces/TimeDependent/EvolutionSpaces.lean#L29)

**Docstring**

The continuous normed dual of the actual source gradient-norm space.

Let $`n\ge 2`$, let $`D\subseteq\mathbb R^n`$ be bounded and open, and let $`p\in(1,\infty)`$. The Dirichlet dual is the space of continuous real linear functionals on $`W_0^{1,p}(D)`$ equipped with the gradient norm $`\|u\|=\|\nabla u\|_{L^p(D;\mathbb R^n)}`$. The dual is equipped with the operator norm.

```lean
abbrev _root_.PParabolic.FunctionSpaces.Evolution.DirichletDual {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
```

<a id="theorem-pparabolic-functionspaces-evolution-hpath-193f7872"></a>
### `PParabolic.FunctionSpaces.Evolution.HPath`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/TimeDependent/TimeInterval.lean`](../../PParabolic/FunctionSpaces/TimeDependent/TimeInterval.lean#L83)

**Docstring**

Actual continuous H-valued paths, including both endpoint values.

For a set $`D\subseteq\mathbb R^n`$ and real $`b,T`$, the path space is $`C([b,T];L^2(\mathbb R^n,\lambda_n\!\restriction_D;\mathbb R))`$. Continuity on the closed interval is with respect to the $`L^2`$ norm, where $`\lambda_n\!\restriction_D`$ is spatial Lebesgue measure restricted to $`D`$.

```lean
abbrev _root_.PParabolic.FunctionSpaces.Evolution.HPath {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ)
```

<a id="theorem-pparabolic-functionspaces-evolution-hpath-interior-59fc2ced"></a>
### `PParabolic.FunctionSpaces.Evolution.HPath.interior`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/TimeDependent/TimeInterval.lean`](../../PParabolic/FunctionSpaces/TimeDependent/TimeInterval.lean#L87)

**Docstring**

The restriction of an H path to the actual interior time carrier.

For a set $`D\subseteq\mathbb R^n`$ and real $`b,T`$, let $`u:[b,T]\to L^2(\mathbb R^n,\lambda_n\!\restriction_D;\mathbb R)`$ be continuous in the $`L^2`$ norm, with spatial Lebesgue measure restricted to $`D`$. Its interior restriction evaluates to the same $`L^2`$ class $`u(t)`$ at each $`t\in(b,T)`$.

```lean
def _root_.PParabolic.FunctionSpaces.Evolution.HPath.interior {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (t : PParabolic.FunctionSpaces.Evolution.Time b T) : PParabolic.FunctionSpaces.ValueLp D
```

<a id="theorem-pparabolic-functionspaces-evolution-haslateralagreement-48a9cb11"></a>
### `PParabolic.FunctionSpaces.Evolution.HasLateralAgreement`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/API/EnergyWitnessAndLateralAgreement.lean`](../../PParabolic/FunctionSpaces/API/EnergyWitnessAndLateralAgreement.lean#L35)

**Docstring**

Lateral agreement of energy paths in the energy exponent range.

Let $`n\ge2`$, $`D\subset\mathbb R^n`$ be open and bounded, and $`p\gt2n/(n+2)`$. Two continuous $`L^2(D)`$ paths $`U_v,U_u`$ have `HasLateralAgreement` exactly when there is a time-dependent $`w\in L^p((b,T);\mathcal V_p(D))`$ whose $`L^2(D)`$ value equals $`U_v(t)-U_u(t)`$ for almost every $`t`$.

```lean
noncomputable def PParabolic.FunctionSpaces.Evolution.HasLateralAgreement
    : {n : ℕ} →
      2 ≤ n →
      (p : PParabolic.Exponent) →
      {D : Set (PParabolic.Space n)} →
      IsOpen D →
      Bornology.IsBounded D →
      PParabolic.IsEnergyExponent n p →
      {b T : ℝ} →
      PParabolic.FunctionSpaces.Evolution.HPath D b T →
      PParabolic.FunctionSpaces.Evolution.HPath D b T →
      Prop
```

<a id="theorem-pparabolic-functionspaces-evolution-isenergywitness-0f76e1a9"></a>
### `PParabolic.FunctionSpaces.Evolution.IsEnergyWitness`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/API/EnergyWitnessAndLateralAgreement.lean`](../../PParabolic/FunctionSpaces/API/EnergyWitnessAndLateralAgreement.lean#L19)

**Docstring**

A full energy witness with the energy exponent range stated explicitly.

Let $`n\ge2`$, $`D\subset\mathbb R^n`$ be open and bounded, and $`p\gt2n/(n+2)`$. A Sobolev profile $`z:(b,T)\to W^{1,p}(D)`$ and a path $`U\in C([b,T];L^2(D))`$, together with a dual-valued profile $`d`$, form an `IsEnergyWitness` when $`z\in L^p((b,T);W^{1,p}(D))`$, $`d\in L^{p'}((b,T);\mathcal V_p(D)^*)`$ with $`p'=p/(p-1)`$, the scalar values of $`z(t)`$ agree almost everywhere in time and space with $`U(t)`$, and $`d`$ is the distributional time derivative of $`U`$.

```lean
noncomputable def PParabolic.FunctionSpaces.Evolution.IsEnergyWitness
    : {n : ℕ} →
      (hn : 2 ≤ n) →
      (p : PParabolic.Exponent) →
      {D : Set (PParabolic.Space n)} →
      (ho : IsOpen D) →
      (hb : Bornology.IsBounded D) →
      PParabolic.IsEnergyExponent n p →
      {b T : ℝ} →
      PParabolic.FunctionSpaces.Evolution.HPath D b T →
      (↑(PParabolic.FunctionSpaces.Evolution.Time b T) → ↥(PParabolic.Sobolev p ho)) →
      (↑(PParabolic.FunctionSpaces.Evolution.Time b T) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) →
      Prop
```

<a id="theorem-pparabolic-functionspaces-evolution-time-2d734e6d"></a>
### `PParabolic.FunctionSpaces.Evolution.Time`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/TimeDependent/TimeInterval.lean`](../../PParabolic/FunctionSpaces/TimeDependent/TimeInterval.lean#L27)

**Docstring**

Interior times of the source interval `(b,T)`.

For real $`b`$ and $`T`$, the interior time set is $`(b,T)=\{t\in\mathbb R:b\lt t\lt T\}`$.

```lean
abbrev _root_.PParabolic.FunctionSpaces.Evolution.Time (b T : ℝ)
```

<a id="theorem-pparabolic-functionspaces-evolution-time-toclosed-02d2ffe5"></a>
### `PParabolic.FunctionSpaces.Evolution.Time.toClosed`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/TimeDependent/TimeInterval.lean`](../../PParabolic/FunctionSpaces/TimeDependent/TimeInterval.lean#L58)

**Docstring**

Literal inclusion of an interior time in the closed interval.

For real $`b`$ and $`T`$, the inclusion $`(b,T)\hookrightarrow[b,T]`$ sends each interior time $`t`$ to the same real number $`t`$ viewed as a point of the closed interval.

```lean
def _root_.PParabolic.FunctionSpaces.Evolution.Time.toClosed {b T : ℝ} (t : PParabolic.FunctionSpaces.Evolution.Time b T) : PParabolic.FunctionSpaces.Evolution.ClosedTime b T
```

<a id="theorem-pparabolic-functionspaces-evolution-initialtime-29fb5230"></a>
### `PParabolic.FunctionSpaces.Evolution.initialTime`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/TimeDependent/TimeInterval.lean`](../../PParabolic/FunctionSpaces/TimeDependent/TimeInterval.lean#L69)

**Docstring**

The initial endpoint, formed from the source nonempty-interval premise.

For real $`b,T`$ with $`b\lt T`$, the initial time is the left endpoint $`b`$ viewed as an element of $`[b,T]`$.

```lean
def _root_.PParabolic.FunctionSpaces.Evolution.initialTime {b T : ℝ} (hbt : b < T) : PParabolic.FunctionSpaces.Evolution.ClosedTime b T
```

<a id="theorem-pparabolic-functionspaces-evolution-spacetimemeasure-5ca4e382"></a>
### `PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/TimeDependent/TimeInterval.lean`](../../PParabolic/FunctionSpaces/TimeDependent/TimeInterval.lean#L53)

**Docstring**

The source space-time measure, with spatial coordinate first.

For a set $`D\subseteq\mathbb R^n`$ and real $`b,T`$, the space-time measure on $`\mathbb R^n\times(b,T)`$ is $`(\lambda_n\!\restriction_D)\otimes\lambda_{(b,T)}`$. The first factor is spatial Lebesgue measure restricted to $`D`$, and the second is Lebesgue measure on the open time interval.

```lean
def _root_.PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ) :
    Measure (PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T)
```

<a id="theorem-pparabolic-functionspaces-evolution-terminaltime-7c793868"></a>
### `PParabolic.FunctionSpaces.Evolution.terminalTime`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/TimeDependent/TimeInterval.lean`](../../PParabolic/FunctionSpaces/TimeDependent/TimeInterval.lean#L73)

**Docstring**

The terminal endpoint, formed from the same source premise.

For real $`b,T`$ with $`b\lt T`$, the terminal time is the right endpoint $`T`$ viewed as an element of $`[b,T]`$.

```lean
def _root_.PParabolic.FunctionSpaces.Evolution.terminalTime {b T : ℝ} (hbt : b < T) : PParabolic.FunctionSpaces.Evolution.ClosedTime b T
```

<a id="theorem-pparabolic-functionspaces-evolution-timemeasure-96e86977"></a>
### `PParabolic.FunctionSpaces.Evolution.timeMeasure`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/TimeDependent/TimeInterval.lean`](../../PParabolic/FunctionSpaces/TimeDependent/TimeInterval.lean#L33)

**Docstring**

Lebesgue measure pulled back to the actual open interval.

For real $`b`$ and $`T`$, the time measure on $`(b,T)`$ is the pullback of Lebesgue measure along the inclusion $`(b,T)\hookrightarrow\mathbb R`$. It assigns each measurable subset of $`(b,T)`$ its ordinary Lebesgue measure.

```lean
def _root_.PParabolic.FunctionSpaces.Evolution.timeMeasure (b T : ℝ) : Measure (PParabolic.FunctionSpaces.Evolution.Time b T)
```

<a id="theorem-pparabolic-functionspaces-evolution-timeslicemeasure-8db1d2c9"></a>
### `PParabolic.FunctionSpaces.Evolution.timeSliceMeasure`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/TimeDependent/TimeInterval.lean`](../../PParabolic/FunctionSpaces/TimeDependent/TimeInterval.lean#L103)

**Docstring**

The time measure on a subinterval, without choosing values outside `(b,T)`.

For real $`b,T`$ and any $`s,t\in[b,T]`$, the time-slice measure is Lebesgue measure on $`(b,T)`$ restricted to $`(s,t]\cap(b,T)`$.

```lean
def _root_.PParabolic.FunctionSpaces.Evolution.timeSliceMeasure {b T : ℝ} (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : Measure (PParabolic.FunctionSpaces.Evolution.Time b T)
```

<a id="theorem-pparabolic-functionspaces-valuelp-17655c4c"></a>
### `PParabolic.FunctionSpaces.ValueLp`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/Sobolev/Energy/Space.lean`](../../PParabolic/FunctionSpaces/Sobolev/Energy/Space.lean#L43)

**Docstring**

The L² value class, also used for arbitrary previous-step data.

For a set $`D\subseteq\mathbb R^n`$, the value space is $`L^2(\mathbb R^n,\lambda_n\!\restriction_D;\mathbb R)`$, the space of square-integrable real-valued functions modulo equality almost everywhere with respect to spatial Lebesgue measure restricted to $`D`$.

```lean
abbrev _root_.PParabolic.FunctionSpaces.ValueLp {n : ℕ} (D : Set (PParabolic.Space n))
```

<a id="theorem-pparabolic-functionspaces-zerotraceclass-toenergyspace-c1fedc1b"></a>
### `PParabolic.FunctionSpaces.ZeroTraceClass.toEnergySpace`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/API/ZeroTraceClassEnergySpace.lean`](../../PParabolic/FunctionSpaces/API/ZeroTraceClassEnergySpace.lean#L19)

**Docstring**

Regard a zero-trace class as an energy-space element in the energy exponent range.

Let $`n\ge2`$, $`D\subset\mathbb R^n`$ be open and bounded, and $`p\gt2n/(n+2)`$. The map `toEnergySpace` sends a zero-trace value-gradient equivalence class, represented by one $`W^{1,p}_0(D)`$ witness, to the energy-space element with that same gradient class and the same value class viewed in $`L^2(D)`$.

```lean
noncomputable def PParabolic.FunctionSpaces.ZeroTraceClass.toEnergySpace
    : {n : ℕ} →
      2 ≤ n →
      {D : Set (PParabolic.Space n)} →
      (hD : IsOpen D) →
      Bornology.IsBounded D →
      (p : PParabolic.Exponent) →
      PParabolic.IsEnergyExponent n p →
      ↥(PParabolic.FunctionSpaces.ZeroTraceClass p hD) →
      PParabolic.FunctionSpaces.EnergySpace p D
```

<a id="theorem-pparabolic-functionspaces-quantitativephysicalball-2c9a3b74"></a>
### `PParabolic.FunctionSpaces.quantitativePhysicalBall`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/Sobolev/QuantitativeSobolev/Balls.lean`](../../PParabolic/FunctionSpaces/Sobolev/QuantitativeSobolev/Balls.lean#L26)

**Docstring**

The translated physical Euclidean ball, in the source coordinate carrier.

For $`x_0\in\mathbb R^n`$ and $`R\in\mathbb R`$, the open Euclidean ball with center $`x_0`$ and radius $`R`$ is $`\{x\in\mathbb R^n: |x-x_0|\lt R\}`$.

```lean
def _root_.PParabolic.FunctionSpaces.quantitativePhysicalBall {n : ℕ} (x0 : PParabolic.Space n) (R : ℝ) : Set (PParabolic.Space n)
```

<a id="theorem-pparabolic-functionspaces-smoothspatialgradient-d347448b"></a>
### `PParabolic.FunctionSpaces.smoothSpatialGradient`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/Sobolev/SupportedSmoothClasses.lean`](../../PParabolic/FunctionSpaces/Sobolev/SupportedSmoothClasses.lean#L24)

**Docstring**

The Euclidean realization of the coordinate classical gradient.

For a function $`\varphi:\mathbb R^n\to\mathbb R`$ and a point $`x\in\mathbb R^n`$, the spatial gradient is the Euclidean vector with $`i`$th component $`D\varphi(x)[e_i]`$, where $`e_i`$ is the $`i`$th coordinate vector. The Fréchet derivative $`D\varphi(x)`$ is taken to be the zero map where differentiability fails.

```lean
def _root_.PParabolic.FunctionSpaces.smoothSpatialGradient {n : ℕ} (φ : PParabolic.Space n → ℝ) (x : PParabolic.Space n) : PParabolic.HilbertVec n
```

<a id="theorem-pparabolic-functionspaces-spatialmeasure-dc4cfdf0"></a>
### `PParabolic.FunctionSpaces.spatialMeasure`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/Sobolev/Energy/Space.lean`](../../PParabolic/FunctionSpaces/Sobolev/Energy/Space.lean#L40)

**Docstring**

Spatial Lebesgue measure restricted to the domain.

For any set $`D\subseteq\mathbb R^n`$, the spatial measure on $`\mathbb R^n`$ is the restriction $`\lambda_n\!\restriction_D`$ of $`n`$-dimensional Lebesgue measure. On a Borel set $`A`$, its value is the Lebesgue outer measure of $`A\cap D`$.

```lean
abbrev _root_.PParabolic.FunctionSpaces.spatialMeasure {n : ℕ} (D : Set (PParabolic.Space n))
```

<a id="theorem-pparabolic-memsobolevzero-683d3822"></a>
### `PParabolic.MemSobolevZero`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/Sobolev/SobolevZero.lean`](../../PParabolic/FunctionSpaces/Sobolev/SobolevZero.lean#L45)

**Docstring**

The function `u` lies in `W₀^{1,p}(D)` with weak gradient `G`: one zero-trace witness
represents both almost everywhere on `D`.

Let $`p\gt1`$ and $`D\subseteq\mathbb R^n`$. The pair $`(u,G)`$ has zero-trace Sobolev membership on $`D`$ if there exist $`w\in L^p(D)`$ and its spatial weak gradient $`H\in L^p(D;\mathbb R^n)`$ with $`u=w`$ and $`G=H`$ almost everywhere on $`D`$. The same pair $`(w,H)`$ must admit a sequence of smooth functions $`w_k`$ on $`\mathbb R^n`$ with compact support in $`D`$ such that $`w_k\to w`$ in $`L^p(D)`$ and $`\nabla w_k\to H`$ in $`L^p(D;\mathbb R^n)`$.

```lean
def _root_.PParabolic.MemSobolevZero (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (u : PParabolic.Space n → ℝ)
    (G : PParabolic.Space n → PParabolic.HilbertVec n) : Prop
```

<a id="theorem-pparabolic-sobolev-50dc3de3"></a>
### `PParabolic.Sobolev`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/Sobolev/SobolevClasses.lean`](../../PParabolic/FunctionSpaces/Sobolev/SobolevClasses.lean#L80)

**Docstring**

A Sobolev element consists of actual AE classes, without chosen raw witnesses.

For an open set $`D\subseteq\mathbb R^n`$ and $`p\gt1`$, the Sobolev space $`W^{1,p}(D)`$ is realized as the subspace of $`L^p(D)\times L^p(D;\mathbb R^n)`$ consisting of pairs of almost-everywhere classes $`(u,G)`$ for which $`G`$ is the spatial distributional gradient of $`u`$ on $`D`$. Its norm is $`(\|u\|_{L^p(D)}^p+\|G\|_{L^p(D;\mathbb R^n)}^p)^{1/p}`$, with Euclidean length in the gradient norm.

```lean
abbrev _root_.PParabolic.Sobolev {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
```

<a id="theorem-pparabolic-sobolevzero-84136aa1"></a>
### `PParabolic.SobolevZero`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/FunctionSpaces/Sobolev/SobolevZero.lean`](../../PParabolic/FunctionSpaces/Sobolev/SobolevZero.lean#L40)

**Docstring**

The Sobolev space `W₀^{1,p}(D)` of zero-trace value/gradient classes on an open set.

For an open set $`D\subseteq\mathbb R^n`$ and $`p\gt1`$, the space $`W_0^{1,p}(D)`$ consists of the pairs of almost-everywhere classes $`(u,G)\in L^p(D)\times L^p(D;\mathbb R^n)`$ for which $`G`$ is the weak gradient of $`u`$ and there are $`\varphi_k\in C_c^\infty(D)`$ with $`\varphi_k\to u`$ in $`L^p(D)`$ and $`\nabla\varphi_k\to G`$ in $`L^p(D;\mathbb R^n)`$. The norm is $`(\|u\|_{L^p(D)}^p+\|G\|_{L^p(D;\mathbb R^n)}^p)^{1/p}`$.

```lean
abbrev _root_.PParabolic.SobolevZero (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
```
