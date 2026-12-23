# Equation

[Main results](../THEOREMS.md) · [Catalogue by area](README.md) · [Package overview](../OVERVIEW.md)

## Theorems

<a id="theorem-pparabolic-equation-reaction-exists-common-spatial-set-cell-averages-7073c35e"></a>
### `PParabolic.Equation.Reaction.exists_common_spatial_set_cell_averages`

**Audit status:** Comparator group: `RotheReaction`; included in the release axiom audit.

**Source:** [`PParabolic/Equation/Reaction/ExistsCommonSpatialSetCellAverages.lean`](../../PParabolic/Equation/Reaction/ExistsCommonSpatialSetCellAverages.lean#L23)

**Reference:** Supporting result for [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Lemma 3.8 (monotone evolution). The paper invokes [\[Lions\]](../REFERENCES.md#ref-lions), [\[Zeidler, Theorem 30.A\]](../REFERENCES.md#ref-zeidler) and [\[Liu, Theorem 1.1 and Remarks 1.1(1) and 1.2(2)\]](../REFERENCES.md#ref-liu) for the evolution theorem.

Let $`(X,\mu)`$ be a finite measure space, let $`b\lt T`$, and let $`g,\widetilde g:X\times(b,T)\to\mathbb R\to\mathbb R`$ and a measurable full-measure set $`E\subset X\times(b,T)`$ satisfy $`\widetilde g(y,r)=g(y,r)`$ and $`|g(y,r)|\le M`$ on $`E`$, with $`\widetilde g`$ jointly measurable and each reaction profile $`r\mapsto\widetilde g(y,r)`$ continuous, nonincreasing, and bounded in absolute value by $`\max(M,0)`$. There is a measurable full-measure set $`D_0\subset X`$ such that for every $`x\in D_0`$ the time slice outside $`E`$ is null and $`\widetilde g(x,t,\cdot)=g(x,t,\cdot)`$ for almost every $`t`$; moreover, for every $`s\lt t`$ in $`[b,T]`$, the normalized time average of $`\widetilde g`$ over $`(s,t]`$ is jointly measurable in $`(x,r)`$, continuous and nonincreasing in $`r`$, bounded by $`\max(M,0)`$ everywhere and by $`M`$ for $`x\in D_0`$, and its primitive from $`0`$ to any $`q`$ equals the time average of the corresponding primitive of $`\widetilde g`$ for all $`x`$, and of $`g`$ for $`x\in D_0`$.

```lean
theorem exists_common_spatial_set_cell_averages
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {b T : ℝ} (hbt : b < T)
    (g gtilde : X × Time b T → ℝ → ℝ) (M : ℝ) (E : Set (X × Time b T))
    (hE : MeasurableSet E) (hnull : (μ.prod (timeMeasure b T)) Eᶜ = 0)
    (heq : ∀ y ∈ E, ∀ r, gtilde y r = g y r ∧ |g y r| ≤ M)
    (hjoint : Measurable (fun yr : (X × Time b T) × ℝ => gtilde yr.1 yr.2))
    (hscalar : ∀ y, Continuous (gtilde y) ∧ Antitone (gtilde y) ∧
      ∀ r, |gtilde y r| ≤ max M 0) :
    ∃ D0 : Set X, MeasurableSet D0 ∧ μ D0ᶜ = 0 ∧
      (∀ x ∈ D0,
        timeMeasure b T {t | (x,t) ∉ E} = 0 ∧
        (∀ᵐ t ∂timeMeasure b T, ∀ r, gtilde (x,t) r = g (x,t) r)) ∧
      ∀ s t : ClosedTime b T, s.val < t.val →
        let avg := fun x r => (∫ τ, gtilde (x,τ) r ∂timeSliceMeasure s t) /
          (t.val-s.val)
        Measurable (fun xr : X × ℝ => avg xr.1 xr.2) ∧
        (∀ x, Continuous (avg x) ∧ Antitone (avg x) ∧
          ∀ r, |avg x r| ≤ max M 0) ∧
        (∀ x ∈ D0, ∀ r, |avg x r| ≤ M) ∧
        (∀ x q, (∫ r in (0 : ℝ)..q, avg x r) =
          (∫ τ, (∫ r in (0 : ℝ)..q, gtilde (x,τ) r) ∂timeSliceMeasure s t) /
            (t.val-s.val)) ∧
        (∀ x ∈ D0, ∀ q, (∫ r in (0 : ℝ)..q, avg x r) =
          (∫ τ, (∫ r in (0 : ℝ)..q, g (x,τ) r) ∂timeSliceMeasure s t) /
            (t.val-s.val))
```

<a id="theorem-pparabolic-equation-reaction-exists-measurable-reaction-repair-07c10d61"></a>
### `PParabolic.Equation.Reaction.exists_measurable_reaction_repair`

**Audit status:** Comparator group: `RotheReaction`; included in the release axiom audit.

**Source:** [`PParabolic/Equation/Reaction/ExistsMeasurableReactionRepair.lean`](../../PParabolic/Equation/Reaction/ExistsMeasurableReactionRepair.lean#L23)

**Reference:** Supporting result for [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Lemma 3.8 (monotone evolution). The paper invokes [\[Lions\]](../REFERENCES.md#ref-lions), [\[Zeidler, Theorem 30.A\]](../REFERENCES.md#ref-zeidler) and [\[Liu, Theorem 1.1 and Remarks 1.1(1) and 1.2(2)\]](../REFERENCES.md#ref-liu) for the evolution theorem.

Let $`(X,\mu)`$ be a finite measure space, let $`g:X\times\mathbb R\to\mathbb R`$, and let $`M\in\mathbb R`$. Assume that for each $`r\in\mathbb R`$, the section $`x\mapsto g(x,r)`$ is a.e.-strongly measurable, and that for almost every $`x`$, the profile $`g(x,\cdot)`$ is continuous and nonincreasing and satisfies $`|g(x,r)|\le M`$ for every $`r`$. Then there are a measurable set $`E\subset X`$ with $`\mu(X\setminus E)=0`$ and a replacement $`\widetilde g:X\times\mathbb R\to\mathbb R`$ such that $`\widetilde g(x,r)=g(x,r)`$ and $`|\widetilde g(x,r)|\le M`$ for every $`x\in E`$ and $`r\in\mathbb R`$, while $`\widetilde g(x,r)=0`$ for $`x\notin E`$. Every profile $`\widetilde g(x,\cdot)`$ is continuous, nonincreasing, and bounded in absolute value by $`\max(M,0)`$; $`\widetilde g`$ is jointly measurable, each section $`x\mapsto\widetilde g(x,r)`$ is measurable, and $`(x,s)\mapsto\int_0^s\widetilde g(x,r)\,dr`$ is jointly measurable. On $`E`$ the primitive agrees with that of $`g`$ for every $`s`$, and for every function $`w:X\to\mathbb R`$, both $`\widetilde g(x,w(x))=g(x,w(x))`$ and the corresponding primitives up to $`w(x)`$ agree for almost every $`x`$. For all $`x,s,r`$, the primitive is Lipschitz in its endpoint with constant $`\max(M,0)`$, its absolute value at $`s`$ is at most $`\max(M,0)|s|`$, and it is concave as a function of $`s`$.

```lean
theorem exists_measurable_reaction_repair
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (g : X → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (fun x => g x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (g x) ∧ Antitone (g x) ∧ ∀ r, |g x r| ≤ M) :
    ∃ (E : Set X) (gtilde : X → ℝ → ℝ),
      MeasurableSet E ∧ μ Eᶜ = 0 ∧
      (∀ x ∈ E, ∀ r, gtilde x r = g x r ∧ |gtilde x r| ≤ M) ∧
      (∀ x, Continuous (gtilde x) ∧ Antitone (gtilde x) ∧
        ∀ r, |gtilde x r| ≤ max M 0) ∧
      (∀ x ∉ E, ∀ r, gtilde x r = 0) ∧
      Measurable (fun xr : X × ℝ => gtilde xr.1 xr.2) ∧
      (∀ r, Measurable (fun x => gtilde x r)) ∧
      Measurable (fun xs : X × ℝ => ∫ r in (0 : ℝ)..xs.2, gtilde xs.1 r) ∧
      (∀ x ∈ E, ∀ s, (∫ r in (0 : ℝ)..s, gtilde x r) =
        ∫ r in (0 : ℝ)..s, g x r) ∧
      (∀ w : X → ℝ,
        (fun x => gtilde x (w x)) =ᵐ[μ] (fun x => g x (w x)) ∧
        (fun x => ∫ r in (0 : ℝ)..w x, gtilde x r) =ᵐ[μ]
          (fun x => ∫ r in (0 : ℝ)..w x, g x r)) ∧
      (∀ x s r, |(∫ a in (0 : ℝ)..s, gtilde x a) -
          (∫ a in (0 : ℝ)..r, gtilde x a)| ≤ max M 0 * |s-r|) ∧
      (∀ x s, |∫ a in (0 : ℝ)..s, gtilde x a| ≤ max M 0 * |s|) ∧
      (∀ x, ConcaveOn ℝ univ (fun s => ∫ r in (0 : ℝ)..s, gtilde x r))
```

<a id="theorem-pparabolic-equation-reaction-tendsto-elpnorm-frozenpartitionaverage-sub-439c4ba9"></a>
### `PParabolic.Equation.Reaction.tendsto_eLpNorm_frozenPartitionAverage_sub`

**Audit status:** Comparator group: `RotheReaction`; included in the release axiom audit.

**Source:** [`PParabolic/Equation/Reaction/PartitionAverageReactionConvergence.lean`](../../PParabolic/Equation/Reaction/PartitionAverageReactionConvergence.lean#L24)

**Reference:** Supporting result for [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Lemma 3.8 (monotone evolution). The paper invokes [\[Lions\]](../REFERENCES.md#ref-lions), [\[Zeidler, Theorem 30.A\]](../REFERENCES.md#ref-zeidler) and [\[Liu, Theorem 1.1 and Remarks 1.1(1) and 1.2(2)\]](../REFERENCES.md#ref-liu) for the evolution theorem.

Let $`(Y,\mu)`$ be a finite measure space and $`b\lt T`$. For each integer $`j\ge0`$, let $`P_j`$ partition $`[b,T]`$ into strictly ordered cells of mesh at most $`h_j`$, where $`h_j\gt0`$ and $`h_j\to0`$; suppose that for every $`r`$, $`f(y,t,r)`$ is a.e.-strongly measurable in $`(y,t)`$ with respect to $`\mu\otimes dt`$, and that for almost every $`(y,t)`$ its profile in $`r`$ is continuous and satisfies $`|f(y,t,r)|\le M`$ for every $`r`$. If the states $`z_j`$ are a.e.-strongly measurable with respect to $`\mu\otimes dt`$ and converge in measure to an a.e.-strongly measurable state $`z`$, then for every $`q\ge1`$ and each $`j`$, `frozenPartitionAverage` evaluated on $`(P_j,f,z_j)`$ and the limit reaction $`f(y,t,z(y,t))`$ belong to $`L^q(\mu\otimes dt)`$, and the $`L^q`$ norm of their difference tends to zero as $`j\to\infty`$.

```lean
theorem tendsto_eLpNorm_frozenPartitionAverage_sub
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {b T : ℝ} (hbt : b < T) (P : ℕ → TimeIntervalPartition b T)
    (h : ℕ → ℝ) (hh : ∀ j, 0 < h j) (hzero : Tendsto h atTop (𝓝 0))
    (hmesh : ∀ j (k : Fin (P j).count),
      (P j).point k.succ - (P j).point k.castSucc ≤ h j)
    (f : Y → Time b T → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (fun y : Y × Time b T => f y.1 y.2 r)
      (μ.prod (timeMeasure b T)))
    (hg : ∀ᵐ y ∂μ.prod (timeMeasure b T),
      Continuous (f y.1 y.2) ∧ ∀ r, |f y.1 y.2 r| ≤ M)
    (zs : ℕ → Y × Time b T → ℝ) (z : Y × Time b T → ℝ)
    (hzs : ∀ j, AEStronglyMeasurable (zs j) (μ.prod (timeMeasure b T)))
    (hzm : AEStronglyMeasurable z (μ.prod (timeMeasure b T)))
    (hz : TendstoInMeasure (μ.prod (timeMeasure b T)) zs atTop z)
    {q : ℝ} (hq : 1 ≤ q) :
    (∀ j, MemLp (frozenPartitionAverage (P j) f (zs j)) (ENNReal.ofReal q)
      (μ.prod (timeMeasure b T))) ∧
    MemLp (fun y => f y.1 y.2 (z y)) (ENNReal.ofReal q) (μ.prod (timeMeasure b T)) ∧
    Tendsto (fun j => eLpNorm (fun y =>
      frozenPartitionAverage (P j) f (zs j) y - f y.1 y.2 (z y))
        (ENNReal.ofReal q) (μ.prod (timeMeasure b T))) atTop (𝓝 0)
```

<a id="theorem-pparabolic-equation-reaction-tendsto-elpnorm-frozenpartitionaverage-sub-pos-62619388"></a>
### `PParabolic.Equation.Reaction.tendsto_eLpNorm_frozenPartitionAverage_sub_pos`

**Audit status:** Comparator group: `RotheReaction`; included in the release axiom audit.

**Source:** [`PParabolic/Equation/Reaction/PositivePartitionAverageReactionConvergence.lean`](../../PParabolic/Equation/Reaction/PositivePartitionAverageReactionConvergence.lean#L24)

**Reference:** Supporting result for [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Lemma 3.8 (monotone evolution). The paper invokes [\[Lions\]](../REFERENCES.md#ref-lions), [\[Zeidler, Theorem 30.A\]](../REFERENCES.md#ref-zeidler) and [\[Liu, Theorem 1.1 and Remarks 1.1(1) and 1.2(2)\]](../REFERENCES.md#ref-liu) for the evolution theorem.

**Docstring**

The literal positive-real-mesh formulation of the second source assertion.

Let $`(Y,\mu)`$ be a finite measure space and $`b\lt T`$. For every $`h\gt0`$, let $`P_h`$ partition $`[b,T]`$ into strictly ordered cells of mesh at most $`h`$; suppose that for each $`r`$, $`f(y,t,r)`$ is a.e.-strongly measurable in $`(y,t)`$ with respect to $`\mu\otimes dt`$, and that for almost every $`(y,t)`$ its profile in $`r`$ is continuous and satisfies $`|f(y,t,r)|\le M`$ for every $`r`$. If each state $`z_h`$ for $`h\gt0`$ is a.e.-strongly measurable with respect to $`\mu\otimes dt`$ and these states converge in measure to an a.e.-strongly measurable state $`z`$ as $`h\downarrow0`$, then for every $`q\ge1`$ and every $`h\gt0`$, `frozenPartitionAverage` evaluated on $`(P_h,f,z_h)`$ and the limit reaction $`f(y,t,z(y,t))`$ belong to $`L^q(\mu\otimes dt)`$, and the $`L^q`$ norm of their difference tends to zero as $`h\downarrow0`$.

```lean
theorem tendsto_eLpNorm_frozenPartitionAverage_sub_pos
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {b T : ℝ} (hbt : b < T) (P : ℝ → TimeIntervalPartition b T)
    (hmesh : ∀ h : ℝ, 0 < h → ∀ k : Fin (P h).count,
      (P h).point k.succ - (P h).point k.castSucc ≤ h)
    (f : Y → Time b T → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (fun y : Y × Time b T => f y.1 y.2 r)
      (μ.prod (timeMeasure b T)))
    (hg : ∀ᵐ y ∂μ.prod (timeMeasure b T),
      Continuous (f y.1 y.2) ∧ ∀ r, |f y.1 y.2 r| ≤ M)
    (zs : ℝ → Y × Time b T → ℝ) (z : Y × Time b T → ℝ)
    (hzs : ∀ h : ℝ, 0 < h → AEStronglyMeasurable (zs h) (μ.prod (timeMeasure b T)))
    (hzm : AEStronglyMeasurable z (μ.prod (timeMeasure b T)))
    (hz : TendstoInMeasure (μ.prod (timeMeasure b T)) zs (𝓝[>] (0 : ℝ)) z)
    {q : ℝ} (hq : 1 ≤ q) :
    (∀ h : ℝ, 0 < h → MemLp (frozenPartitionAverage (P h) f (zs h))
      (ENNReal.ofReal q) (μ.prod (timeMeasure b T))) ∧
    MemLp (fun y => f y.1 y.2 (z y)) (ENNReal.ofReal q) (μ.prod (timeMeasure b T)) ∧
    Tendsto (fun h => eLpNorm (fun y =>
      frozenPartitionAverage (P h) f (zs h) y - f y.1 y.2 (z y))
        (ENNReal.ofReal q) (μ.prod (timeMeasure b T))) (𝓝[>] (0 : ℝ)) (𝓝 0)
```

<a id="theorem-pparabolic-iscauchydirichletsolution-congr-density-ae-f6c6f322"></a>
### `PParabolic.IsCauchyDirichletSolution.congr_density_ae`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/API/ForcingDensityCongruence.lean`](../../PParabolic/Equation/API/ForcingDensityCongruence.lean#L38)

**Docstring**

Changing the source density almost everywhere preserves a Cauchy–Dirichlet solution.

Let $`n\ge2`$, let $`D\subset\mathbb R^n`$ be open and bounded, assume $`2n/(n+2)\lt p`$, and let $`b\lt T`$. If $`f=g`$ almost everywhere on $`D\times(b,T)`$ and a path $`u`$ is a Cauchy–Dirichlet solution with initial value $`u_0`$ and source reaction $`(x,t,r)\mapsto f(x,t)`$, then it is also such a solution with the same initial value and path and with source reaction $`(x,t,r)\mapsto g(x,t)`$.

```lean
theorem IsCauchyDirichletSolution.congr_density_ae
    {n : ℕ} {hn : 2 ≤ n} {p : Exponent} {D : Set (Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    {hp : IsEnergyExponent n p} {hbt : b < T}
    {f g : Space n × Time b T → ℝ} {u₀ : ValueLp D} {P : HPath D b T}
    (h : IsCauchyDirichletSolution hn p ho hb hp hbt u₀ (fun x t _ => f (x,t)) P)
    (hfg : f =ᵐ[spaceTimeMeasure D b T] g) :
    IsCauchyDirichletSolution hn p ho hb hp hbt u₀ (fun x t _ => g (x,t)) P
```

<a id="theorem-pparabolic-iscauchydirichletsolution-neg-f01d25ac"></a>
### `PParabolic.IsCauchyDirichletSolution.neg`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/API/CauchyDirichletNegation.lean`](../../PParabolic/Equation/API/CauchyDirichletNegation.lean#L23)

**Docstring**

Negating a solution negates its initial value and reflects its reaction.

Let $`n\ge2`$, let $`D\subset\mathbb R^n`$ be open and bounded, assume $`2n/(n+2)\lt p`$, and let $`b\lt T`$. If the continuous $`L^2(D)`$-valued path $`u`$ is a Cauchy–Dirichlet solution with initial value $`u_0`$ and reaction $`g(x,t,r)`$, then $`-u`$ is a Cauchy–Dirichlet solution with initial value $`-u_0`$ and reflected reaction $`-g(x,t,-r)`$.

```lean
theorem IsCauchyDirichletSolution.neg
    {n : ℕ} {hn : 2 ≤ n} {p : Exponent} {D : Set (Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    {g : Space n → Time b T → ℝ → ℝ}
    (hp : IsEnergyExponent n p) (hbt : b < T)
    {u0 : ValueLp D} {u : HPath D b T}
    (h : IsCauchyDirichletSolution hn p ho hb hp hbt u0 g u) :
    IsCauchyDirichletSolution hn p ho hb hp hbt (-u0) (fun x t s => -g x t (-s)) (-u)
```

<a id="theorem-pparabolic-isweakforcedsolution-congr-density-ae-cdcecfcf"></a>
### `PParabolic.IsWeakForcedSolution.congr_density_ae`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/API/ForcingDensityCongruence.lean`](../../PParabolic/Equation/API/ForcingDensityCongruence.lean#L26)

**Docstring**

Changing the source density almost everywhere preserves the weak forced equation.

Let $`n\ge2`$, let $`D\subset\mathbb R^n`$ be open and bounded, and assume $`2n/(n+2)\lt p`$. If $`f=g`$ almost everywhere on $`D\times(b,T)`$ and $`(z,d)`$ satisfies the weak forced equation with source $`f`$, then the same profiles $`(z,d)`$ satisfy it with source $`g`$.

```lean
theorem IsWeakForcedSolution.congr_density_ae
    {n : ℕ} {hn : 2 ≤ n} {p : Exponent} {D : Set (Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    {hp : IsEnergyExponent n p}
    {f g : Space n × Time b T → ℝ} {z : Time b T → Sobolev p ho}
    {d : Time b T → DirichletDual hn p ho hb}
    (h : IsWeakForcedSolution hn p ho hb hp f z d)
    (hfg : f =ᵐ[spaceTimeMeasure D b T] g) :
    IsWeakForcedSolution hn p ho hb hp g z d
```

<a id="theorem-pparabolic-isweakforcedsolution-neg-zero-892f4e33"></a>
### `PParabolic.IsWeakForcedSolution.neg_zero`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/API/ZeroForcingNegation.lean`](../../PParabolic/Equation/API/ZeroForcingNegation.lean#L22)

**Docstring**

Negating the profile and its time derivative preserves the zero-forcing equation.

Let $`n\ge2`$, let $`D\subset\mathbb R^n`$ be open and bounded, and assume $`2n/(n+2)\lt p`$. If profiles $`(s,d_u)`$ satisfy the weak forced equation with zero forcing on $`(a,b)`$, then $`(-s,-d_u)`$ also satisfy it with zero forcing on that interval.

```lean
theorem IsWeakForcedSolution.neg_zero
    {n : ℕ} {hn : 2 ≤ n} {p : Exponent} {D : Set (Space n)}
    {hD : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : IsEnergyExponent n p} {a b : ℝ}
    {s : Time a b → Sobolev p hD}
    {du : Time a b → DirichletDual hn p hD hb}
    (h : IsWeakForcedSolution hn p hD hb hp (fun _ => 0) s du) :
    IsWeakForcedSolution hn p hD hb hp (fun _ => 0) (fun t => -s t) (fun t => -du t)
```

<a id="theorem-pparabolic-isweaksolutionwith-of-sub-and-raw-super-09d155ec"></a>
### `PParabolic.IsWeakSolutionWith.of_sub_and_raw_super`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/API/ExplicitGradientWeakSolutions.lean`](../../PParabolic/Equation/API/ExplicitGradientWeakSolutions.lean#L147)

**Docstring**

On an open set, a subsolution and a supersolution with the same gradient is a solution
with that gradient: both signs give a vanishing integral on nonnegative tests, and every
smooth test is a difference of two nonnegative tests.

Let $`p\gt1`$, let $`U\subset\mathbb R^n\times\mathbb R`$ be open, and let $`u`$ and $`G`$ be a scalar field and a vector field on $`U`$. If $`u`$ is a weak subsolution and a weak supersolution with the same specified gradient $`G`$, then $`u`$ is a weak solution with gradient $`G`$.

```lean
theorem IsWeakSolutionWith.of_sub_and_raw_super {n : ℕ} (p : Exponent)
    {U : Set (Space n × ℝ)} (hU : IsOpen U) {u : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n} (hsub : IsWeakSubsolutionWith p U u G)
    (hsuper : PParabolic.IsWeakSupersolutionWith p U u G) :
    IsWeakSolutionWith p U u G
```

<a id="theorem-pparabolic-isweaksolutionwith-to-sub-and-raw-super-56f8f31c"></a>
### `PParabolic.IsWeakSolutionWith.to_sub_and_raw_super`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/API/ExplicitGradientWeakSolutions.lean`](../../PParabolic/Equation/API/ExplicitGradientWeakSolutions.lean#L105)

**Docstring**

The all-tests weak equation implies both nonnegative-test signs with the same gradient.

For any $`p\gt1`$, set $`U\subset\mathbb R^n\times\mathbb R`$, scalar field $`u`$, and vector field $`G`$, if $`u`$ satisfies the all-tests weak equation with gradient $`G`$, then it is both a weak subsolution and a weak supersolution with that same gradient. No openness assumption on $`U`$ is required.

```lean
theorem IsWeakSolutionWith.to_sub_and_raw_super {n : ℕ} (p : Exponent)
    (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) :
    IsWeakSolutionWith p U u G →
      IsWeakSubsolutionWith p U u G ∧
        PParabolic.IsWeakSupersolutionWith p U u G
```

<a id="theorem-pparabolic-isweaksubsolutionwith-iff-neg-raw-1323c5fd"></a>
### `PParabolic.IsWeakSubsolutionWith.iff_neg_raw`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/API/ExplicitGradientWeakSolutions.lean`](../../PParabolic/Equation/API/ExplicitGradientWeakSolutions.lean#L71)

**Docstring**

A fixed-gradient subsolution is a supersolution after negating value and gradient.

For any $`p\gt1`$, set $`U\subset\mathbb R^n\times\mathbb R`$, and fields $`u,G`$, $`u`$ is a weak subsolution with gradient $`G`$ exactly when $`-u`$ is a weak supersolution with gradient $`-G`$.

```lean
theorem iff_neg_raw {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) :
    IsWeakSubsolutionWith p U u G ↔
      PParabolic.IsWeakSupersolutionWith p U (fun y => -u y) (fun y => -G y)
```

<a id="theorem-pparabolic-ae-homogeneous-dual-equation-of-distribution-fdb16836"></a>
### `PParabolic.ae_homogeneous_dual_equation_of_distribution`

**Audit status:** Comparator group: `WeakEquation`; included in the release axiom audit.

**Source:** [`PParabolic/Equation/Weak/Distribution/AeHomogeneousDualEquationOfDistribution.lean`](../../PParabolic/Equation/Weak/Distribution/AeHomogeneousDualEquationOfDistribution.lean#L27)

**Reference:** Supporting result for [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Lemma 5.9 (homogeneous replacement). The paper uses [\[KuMiRiesz, Section 2.2, equation (2.5)\]](../REFERENCES.md#ref-kumiriesz) for the construction and [\[Liu, Theorem 1.1 and Remark 1.2(2)\]](../REFERENCES.md#ref-liu) for existence.

Let $`p\gt 2`$, $`n\ge 2`$, let $`D\subset\mathbb R^n`$ be open and bounded, and let $`\delta\lt\tau`$. Suppose $`U`$ is a continuous $`L^2(D)`$-valued path, $`u\in L^p((\delta,\tau);W^{1,p}(D))`$, and $`d\in L^{p'}((\delta,\tau);(W^{1,p}_0(D))^*)`$, where $`p'=p/(p-1)`$. Assume $`u(t)=U(t)`$ in value for almost every $`t`$ and, for every $`\zeta\in W^{1,p}_0(D)`$ and every $`\psi\in C_c^\infty((\delta,\tau))`$, $`\int_\delta^\tau\left(\int_D U(t,x)\zeta(x)\,dx\right)\psi'(t)\,dt=-\int_\delta^\tau d(t)(\zeta)\psi(t)\,dt`$. Suppose space-time representatives $`v,G`$ are a.e.-strongly measurable, agree with $`u,\nabla u`$ almost everywhere in time, and satisfy $`\int_{D\times(\delta,\tau)}\left[-v\,\partial_t\phi+|G|^{p-2}G\cdot\nabla_x\phi\right]\,dx\,dt=0`$ for every $`\phi\in C_c^\infty(D\times(\delta,\tau))`$. Then for almost every $`t`$, simultaneously for every zero-boundary Dirichlet test $`\varphi`$, $`d(t)(\varphi)+\int_D|\nabla u(t)|^{p-2}\nabla u(t)\cdot\nabla\varphi\,dx=0`$.

```lean
theorem ae_homogeneous_dual_equation_of_distribution
    (p : Exponent) (hp2 : 2 < p.val)
    {n : ℕ} (hn : 2 ≤ n)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (δ τ : ℝ) (hδτ : δ < τ)
    (U : HPath D δ τ) (u : Time δ τ → Sobolev p ho)
    (d : Time δ τ → DirichletDual hn p ho hb)
    (hu : MemLp u p.q (timeMeasure δ τ))
    (hd : MemLp d p.dual.q (timeMeasure δ τ))
    (huU : ∀ᵐ t ∂timeMeasure δ τ,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hderiv : ∀ φ : DirichletSpace hn p ho hb, ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo δ τ →
      (∫ t, inner ℝ (U.interior t)
        (DirichletSpace.toValueLp (old_energy_exponent_bridge hn hp2) φ) * deriv ψ t.val
        ∂timeMeasure δ τ) = -(∫ t, d t φ * ψ t.val ∂timeMeasure δ τ))
    (v : Space n × Time δ τ → ℝ) (G : Space n × Time δ τ → HilbertVec n)
    (hv : AEStronglyMeasurable v (spaceTimeMeasure D δ τ))
    (hG : AEStronglyMeasurable G (spaceTimeMeasure D δ τ))
    (hvu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => v (x,t)) =ᵐ[spatialMeasure D] ((u t).val.fst : Space n → ℝ))
    (hGu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => G (x,t)) =ᵐ[spatialMeasure D] ((u t).val.snd : Space n → HilbertVec n))
    (heq : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo δ τ →
      (∫ xt, -v xt * deriv (fun s => φ (xt.1,s)) xt.2.val +
        inner ℝ (Equation.pFlux p (G xt))
          (smoothSpatialGradient (fun x => φ (x,xt.2.val)) xt.1)
          ∂spaceTimeMeasure D δ τ) = 0)
 :
    ∀ᵐ t ∂timeMeasure δ τ, ∀ φ : DirichletSpace hn p ho hb,
      d t φ + (∫ x, inner ℝ (Equation.pFlux p ((u t).val.snd x))
        (φ.gradientLp x) ∂spatialMeasure D) = 0
```

<a id="theorem-pparabolic-exists-averaged-shifted-flux-bound-67dd6048"></a>
### `PParabolic.exists_averaged_shifted_flux_bound`

**Audit status:** Comparator group: `WeakEquation`; included in the release axiom audit.

**Source:** [`PParabolic/Equation/Weak/FluxBounds/ExistsAveragedShiftedFluxBound.lean`](../../PParabolic/Equation/Weak/FluxBounds/ExistsAveragedShiftedFluxBound.lean#L26)

**Reference:** Supporting result for [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Lemma 5.9 (homogeneous replacement). The paper uses [\[KuMiRiesz, Section 2.2, equation (2.5)\]](../REFERENCES.md#ref-kumiriesz) for the construction and [\[Liu, Theorem 1.1 and Remark 1.2(2)\]](../REFERENCES.md#ref-liu) for existence.

For each $`p\gt2`$ there is a constant $`C(p)\gt0`$ such that the following holds for every $`n\ge2`$, bounded open $`D\subset\mathbb R^n`$, $`b\lt T`$, and finite partition $`b=c_0\lt c_1\lt\cdots\lt c_N=T`$ with $`N\ge1`$. If $`a\in L^p(D\times(b,T);\mathbb R^n)`$ and each $`z_k\in W^{1,p}_0(D)`$, use the Dirichlet norm $`\|z\|=\|\nabla z\|_{L^p(D)}`$ and define $`Z(t)=z_k`$ on $`(c_k,c_{k+1}]`$, $`F=A_p(a+\nabla Z)-A_p(a)`$, where $`A_p(\xi)=|\xi|^{p-2}\xi`$, and $`R=C(\|a\|_{L^p(D\times(b,T))}^{p-1}+\|\nabla Z\|_{L^p(D\times(b,T))}^{p-1})`$. Then $`Z`$ belongs to $`L^p`$ in time with values in this Dirichlet space and $`F\in L^{p'}(D\times(b,T))`$; there is a strongly measurable spatial $`L^{p'}`$ profile $`F_*`$ whose slices equal $`F`$ almost everywhere and which belongs to $`L^{p'}((b,T);L^{p'}(D))`$. For $`F\in L^{p'}(D;\mathbb R^n)`$, define $`K(F)\in(W^{1,p}_0(D))^*`$ by $`K(F)(\varphi)=\int_D F\cdot\nabla\varphi\,dx`$. On each cell $`(c_k,c_{k+1}]`$, set $`B(t)=\frac{1}{c_{k+1}-c_k}\int_{(c_k,c_{k+1}]}K(F_*(s))\,ds`$ for $`t\in(c_k,c_{k+1}]`$. Then $`B\in L^{p'}((b,T);(W^{1,p}_0(D))^*)`$, and the norms of $`B`$, $`F`$, and $`F_*`$ in their stated spaces are all at most $`R`$.

```lean
theorem exists_averaged_shifted_flux_bound (p : Exponent) (hp2 : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n)
      (D : Set (Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
      (b T : ℝ) (hbt : b < T) (N : ℕ) (hN : 0 < N)
      (c : Fin (N + 1) → ClosedTime b T)
      (hc : StrictMono (fun k => (c k).val))
      (hfirst : (c 0).val = b) (hlast : (c (Fin.last N)).val = T)
      (a : Space n × Time b T → HilbertVec n)
      (ha : MemLp a p.q (spaceTimeMeasure D b T))
      (z : Fin N → DirichletSpace hn p ho hb),
    let Q := fun k : Fin N => {t : Time b T | (c k.castSucc).val < t.val ∧ t.val ≤ (c k.succ).val}
    let Z := fun t : Time b T => ∑ k : Fin N, (Q k).indicator (fun _ => z k) t
    let F := fun xt : Space n × Time b T =>
      Equation.pFlux p (a xt + (Z xt.2).gradientLp xt.1) - Equation.pFlux p (a xt)
    let rhs := C * ((eLpNorm a p.q (spaceTimeMeasure D b T)).toReal ^ (p.val - 1) +
      (eLpNorm Z p.q (timeMeasure b T)).toReal ^ (p.val - 1))
    MemLp Z p.q (timeMeasure b T) ∧
    MemLp F p.dual.q (spaceTimeMeasure D b T) ∧
    ∃ Fprofile : Time b T → Lp (HilbertVec n) p.dual.q (spatialMeasure D),
      StronglyMeasurable Fprofile ∧
      MemLp Fprofile p.dual.q (timeMeasure b T) ∧
      (∀ᵐ t ∂timeMeasure b T,
        (Fprofile t : Space n → HilbertVec n) =ᵐ[spatialMeasure D] (fun x => F (x,t))) ∧
      let K := DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
      let B := fun t : Time b T => ∑ k : Fin N, (Q k).indicator
        (fun _ => ((c k.succ).val - (c k.castSucc).val)⁻¹ •
          ∫ s in Q k, K (Fprofile s) ∂timeMeasure b T) t
      AEStronglyMeasurable F (spaceTimeMeasure D b T) ∧
      MemLp B p.dual.q (timeMeasure b T) ∧
      (eLpNorm B p.dual.q (timeMeasure b T)).toReal ≤ rhs ∧
      (eLpNorm F p.dual.q (spaceTimeMeasure D b T)).toReal ≤ rhs ∧
      (eLpNorm Fprofile p.dual.q (timeMeasure b T)).toReal ≤ rhs
```

<a id="theorem-pparabolic-exists-forceddifference-gradient-bound-8b64c740"></a>
### `PParabolic.exists_forcedDifference_gradient_bound`

**Audit status:** Comparator group: `WeakEquation`; included in the release axiom audit.

**Source:** [`PParabolic/Equation/Weak/Energy/ExistsForcedDifferenceGradientBound.lean`](../../PParabolic/Equation/Weak/Energy/ExistsForcedDifferenceGradientBound.lean#L24)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Lemma 5.8. The proof uses the difference-testing argument of [\[KuMi14, Lemma 4.1, equations (4.5) and (4.9)\]](../REFERENCES.md#ref-kumi14).

**Docstring**

Full difference flux; the constant precedes the domain and all data.

For $`n\ge 2`$ and $`p\gt 2`$, there is $`C(n,p)\gt 0`$ such that the following estimate holds whenever $`D\subset\mathbb R^n`$ is open and either bounded or all of $`\mathbb R^n`$, and $`b\lt c`$. Let $`u,v`$ and their weak gradients $`G_u,G_v`$ have $`p`$-energy on the full cylinder $`D\times(b,c)`$; assume $`u,v,G_u,G_v\in L^p`$ there, with $`G_u,G_v`$ the spatial weak gradients almost everywhere in time. Assume also that $`u,v`$ are essentially bounded on this cylinder, their spatial slices lie in $`L^2(D)`$ for almost every time with uniformly bounded sum of squared $`L^2`$ norms, and, when $`D`$ is bounded, for almost every $`t\in(b,c)`$, $`u(\cdot,t)-v(\cdot,t)\in W^{1,p}_0(D)`$ with weak gradient $`G_u(\cdot,t)-G_v(\cdot,t)`$. Suppose $`u\ge v`$ almost everywhere, $`f\in L^\infty(D\times(b,c))`$ is nonnegative, the difference equation $`\int_{D\times(b,c)}\left[-(u-v)\partial_t\phi+(|G_u|^{p-2}G_u-|G_v|^{p-2}G_v)\cdot\nabla_x\phi\right]\,dx\,dt=\int_{D\times(b,c)}f\phi\,dx\,dt`$ holds for every $`\phi\in C_c^\infty(D\times(b,c))`$, and $`\|u(\cdot,t)-v(\cdot,t)\|_{L^2(D)}\to0`$ as $`t\downarrow b`$ in the essential sense, after discarding a Lebesgue-null set of times. With $`\mu`$ Lebesgue measure on $`D\times(b,c)`$, $`M=\int f\,d\mu`$ (possibly infinite), and $`\lambda=n(p-2)+p`$, one has $`\int |G_u-G_v|^{p-1}\,d\mu\le C(n,p)(c-b)^{1/\lambda}M^{1+(p-2)/\lambda}`$ in the extended sense. If $`M\lt\infty`$, then $`f`$ and $`|G_u-G_v|^{p-1}`$ are integrable, the ordinary integral of $`f`$ equals the finite real value of $`M`$, and $`\int |G_u-G_v|^{p-1}\,d\mu\le C(n,p)(c-b)^{1/\lambda}M^{1+(p-2)/\lambda}`$.

```lean
theorem PParabolic.exists_forcedDifference_gradient_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (D : Set (PParabolic.Space n)) (hD : IsOpen D)
      (hDomain : Bornology.IsBounded D ∨ D = Set.univ)
      (b c : ℝ) (hbc : b < c)
      (u v : PParabolic.Space n × ℝ → ℝ)
      (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b c u Gu →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b c v Gv →
      (∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c,
        |u y| ≤ B ∧ |v y| ≤ B) →
      (∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b c),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |u (x,t)|^2) + (∫ x in D, |v (x,t)|^2) ≤ B) →
      (Bornology.IsBounded D → ∀ᵐ t ∂volume.restrict (Ioo b c),
        PParabolic.MemSobolevZero p D (fun x => u (x,t)-v (x,t))
          (fun x => Gu (x,t)-Gv (x,t))) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c, 0 ≤ u y-v y) →
      ∀ (f : PParabolic.Space n × ℝ → ℝ),
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c, 0 ≤ f y) →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b c),
        (∫ y, -(u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
          inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) =
        ∫ y, f y*φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) →
      Tendsto (fun t : ℝ =>
        eLpNorm (fun x => u (x,t)-v (x,t)) 2 (volume.restrict D))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c) (𝓝 (0:ℝ≥0∞)) →
      let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c
      let M := ∫⁻ y, ENNReal.ofReal (f y) ∂μ
      let lam := (n:ℝ)*(p.val-2)+p.val
      (∫⁻ y, ENNReal.ofReal (‖Gu y-Gv y‖^(p.val-1)) ∂μ) ≤
        ENNReal.ofReal (C*(c-b)^(1/lam)) * M^(1+(p.val-2)/lam) ∧
      (M ≠ ⊤ →
        Integrable f μ ∧ M.toReal = (∫ y, f y ∂μ) ∧
        Integrable (fun y => ‖Gu y-Gv y‖^(p.val-1)) μ ∧
        (∫ y, ‖Gu y-Gv y‖^(p.val-1) ∂μ) ≤
          C*(c-b)^(1/lam)*M.toReal^(1+(p.val-2)/lam))
```

<a id="theorem-pparabolic-exists-forced-flux-bound-of-energy-47745891"></a>
### `PParabolic.exists_forced_flux_bound_of_energy`

**Audit status:** Comparator group: `Representatives`; included in the release axiom audit.

**Source:** [`PParabolic/Equation/Weak/Energy/ExistsForcedFluxBoundOfEnergy.lean`](../../PParabolic/Equation/Weak/Energy/ExistsForcedFluxBoundOfEnergy.lean#L23)

**Reference:** [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Lemma 5.9. The paper uses [\[KuMiRiesz, Section 2.2, equation (2.5)\]](../REFERENCES.md#ref-kumiriesz) for the construction and [\[Liu, Theorem 1.1 and Remark 1.2(2)\]](../REFERENCES.md#ref-liu) for existence. The proof uses [\[DiB86, Theorem 1\]](../REFERENCES.md#ref-dib86) for interior continuity of the replacement and the Euclidean form of [\[KP, Theorem 3.1(iii), equation (3.4)\]](../REFERENCES.md#ref-kp) for its flux bound.

**Docstring**

lem:forced-flux (in the forthcoming revision of arXiv:2610.26466), with energy-class data and no scalar continuity input.

For every $`n\ge 2`$ and $`p\gt 2`$, there are constants $`c(n,p),C(n,p)\gt 0`$ such that the following holds. Let $`R\gt 0`$, $`b\lt T`$, $`D=B_{4R}`$, and let $`u:[b,T]\to L^2(D)`$ be a continuous path with $`0\le u\le M`$ almost everywhere on $`D\times(b,T)`$ for some $`M`$. Let $`f\in L^\infty(D\times(b,T))`$ be nonnegative almost everywhere. Suppose there are profiles $`z\in L^p((b,T);W^{1,p}(D))`$ and $`d\in L^{p'}((b,T);(W^{1,p}_0(D))^*)`$ such that $`z(t)=u(t)`$ in value for almost every $`t`$, $`d`$ is the distributional time derivative of $`u`$, and for almost every $`t`$ and every $`\phi\in W^{1,p}_0(D)`$,
$`d(t)(\phi)+\int_D |\nabla z(t)|^{p-2}\nabla z(t)\cdot\nabla\phi\,dx=\int_D f(x,t)\phi(x)\,dx`$.
Set $`S=\mathrm{ess\,sup}_{t\in(b,T)}\int_D u(t,x)\,dx+\int_{D\times(b,T)}f(x,t)\,dx\,dt`$ and $`\lambda=n(p-2)+p`$. If $`(T-b)S^{p-2}\le c(n,p)R^\lambda`$, then there are functions $`A,G_A\in L^p(D\times(b,T))`$ such that $`G_A(\cdot,t)`$ is the weak spatial gradient of $`A(\cdot,t)`$ for almost every $`t`$, and $`A(\cdot,t)=u(t,\cdot)`$ almost everywhere in $`D`$ for almost every $`t`$. Moreover, $`|G_A|^{p-1}`$ is integrable on $`B_{2R}\times(b,T)`$ and $`\int_{B_{2R}\times(b,T)}|G_A|^{p-1}\,dx\,dt\le C(n,p)(T-b)^{1/\lambda}S^{1+(p-2)/\lambda}`$.

```lean
theorem PParabolic.exists_forced_flux_bound_of_energy
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (R : ℝ) (hR : 0 < R) (b T : ℝ) (hbt : b < T),
    let D := PParabolic.euclideanBall (n := n) (4*R)
    let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (4*R)
    let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)
    let hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
    ∀ (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
      (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ),
      (∃ M : ℝ, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          0 ≤ (u.interior t) x ∧ (u.interior t) x ≤ M) →
      MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y) →
      (∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
        ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d ∧
          PParabolic.IsWeakForcedSolution hn p ho hb hp f z d) →
      let S := essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
          ∫ x, (u.interior t) x ∂PParabolic.FunctionSpaces.spatialMeasure D)
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
        ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
      (T-b)*S^(p.val-2) ≤ c*R^((n:ℝ)*(p.val-2)+p.val) →
      ∃ (A : PParabolic.Space n × ℝ → ℝ)
        (Gu : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T A Gu ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => A (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (u.interior t : PParabolic.Space n → ℝ)) ∧
        Integrable (fun y => ‖Gu y‖^(p.val-1))
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) ∧
        (∫ y, ‖Gu y‖^(p.val-1)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) ≤
          C*(T-b)^(1/((n:ℝ)*(p.val-2)+p.val))*
            S^(1+(p.val-2)/((n:ℝ)*(p.val-2)+p.val))
```

<a id="theorem-pparabolic-exists-homogeneous-flux-power-bound-7db77bd2"></a>
### `PParabolic.exists_homogeneous_flux_power_bound`

**Audit status:** Comparator group: `WeakEquation`; included in the release axiom audit.

**Source:** [`PParabolic/Equation/Weak/FluxBounds/ExistsHomogeneousFluxPowerBound.lean`](../../PParabolic/Equation/Weak/FluxBounds/ExistsHomogeneousFluxPowerBound.lean#L28)

**Reference:** Supporting result for [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Subsubsection 5.3.1 (homogeneous flux estimate (5.14)). The paper uses the Euclidean form of [\[KP, Theorem 3.1(iii), equation (3.4)\]](../REFERENCES.md#ref-kp).

For every $`p\gt2`$ there is $`C(p)\gt0`$ such that the following holds for any $`n\ge1`$, bounded open $`D\subset\mathbb R^n`$, and $`0\lt\delta\lt\tau`$. Suppose $`U`$ is a continuous $`L^2(D)`$-valued path, $`u\in L^p((\delta,\tau);W^{1,p}(D))`$, and $`d\in L^{p'}((\delta,\tau);(W^{1,p}_0(D))^*)`$, where $`p'=p/(p-1)`$; assume $`u(t)=U(t)`$ in value almost everywhere in time and, for every $`\zeta\in W^{1,p}_0(D)`$ and $`\psi\in C_c^\infty((\delta,\tau))`$, $`\int_\delta^\tau(\int_D U(t,x)\zeta(x)\,dx)\psi'(t)\,dt=-\int_\delta^\tau d(t)(\zeta)\psi(t)\,dt`$. Suppose measurable representatives $`v,G`$ agree almost everywhere in time with $`u,\nabla u`$ and satisfy $`\int_{D\times(\delta,\tau)}[-v\,\partial_t\phi+A_p(G)\cdot\nabla_x\phi]\,dx\,dt=0`$ for every $`\phi\in C_c^\infty(D\times(\delta,\tau))`$, where $`A_p(\xi)=|\xi|^{p-2}\xi`$. Assume also $`0\le u\le M`$ almost everywhere for some $`M\ge0`$, and let $`\eta\in C_c^\infty(D)`$ satisfy $`0\le\eta\le1`$ and $`\epsilon\gt0`$. Put $`\beta=(p-2)/(2(p-1))`$, $`\gamma=1/(2(p-1))`$, $`P(s)=\int_D(U(s,x)+\epsilon)^{1+\beta}\eta(x)^p\,dx`$, $`L=t^\gamma(v+\epsilon)^{\beta-1}|G|^p\eta^p`$, $`X=t^\gamma(v+\epsilon)^\beta\eta^{p-1}A_p(G)\cdot\nabla\eta`$, $`Y=t^{\gamma-1}(v+\epsilon)^{1+\beta}\eta^p`$, and $`R_*=t^\gamma(v+\epsilon)^{p-1+\beta}|\nabla\eta|^p`$. These four space-time integrands are integrable on $`D\times(\delta,\tau)`$, and $`\int L\le C(p)\int R_*+C(p)\int Y+C(p)\delta^\gamma P(\delta)`$, with the integrals over that cylinder.

```lean
theorem exists_homogeneous_flux_power_bound (p : Exponent) (hp2 : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀
    {n : ℕ} (hn : 1 ≤ n)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (δ τ : ℝ) (hδ : 0 < δ) (hδτ : δ < τ)
    (U : HPath D δ τ) (u : Time δ τ → Sobolev p ho)
    (d : Time δ τ → StrongDual ℝ (SobolevZero p ho))
    (hu : MemLp u p.q (timeMeasure δ τ))
    (hd : MemLp d p.dual.q (timeMeasure δ τ))
    (huU : ∀ᵐ t ∂timeMeasure δ τ,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hderiv : ∀ φ : SobolevZero p ho, ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo δ τ →
      (∫ t, (∫ x, U.interior t x * φ.val.fst x ∂spatialMeasure D) * deriv ψ t.val
        ∂timeMeasure δ τ) = -(∫ t, d t φ * ψ t.val ∂timeMeasure δ τ))
    (v : Space n × Time δ τ → ℝ) (G : Space n × Time δ τ → HilbertVec n)
    (hv : AEStronglyMeasurable v (spaceTimeMeasure D δ τ))
    (hG : AEStronglyMeasurable G (spaceTimeMeasure D δ τ))
    (hvu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => v (x,t)) =ᵐ[spatialMeasure D] ((u t).val.fst : Space n → ℝ))
    (hGu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => G (x,t)) =ᵐ[spatialMeasure D] ((u t).val.snd : Space n → HilbertVec n))
    (heq : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo δ τ →
      (∫ xt, -v xt * deriv (fun s => φ (xt.1,s)) xt.2.val +
        inner ℝ (Equation.pFlux p (G xt))
          (smoothSpatialGradient (fun x => φ (x,xt.2.val)) xt.1)
          ∂spaceTimeMeasure D δ τ) = 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hr : ∀ᵐ t ∂timeMeasure δ τ, ∀ᵐ x ∂spatialMeasure D,
      0 ≤ (u t).val.fst x ∧ (u t).val.fst x ≤ M)
    (η : Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ D)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (ε : ℝ) (hε : 0 < ε),
    let β := (p.val - 2) / (2 * (p.val - 1))
    let γ := 1 / (2 * (p.val - 1))
    let P := fun s : ClosedTime δ τ => ∫ x,
      (U s x + ε) ^ (1 + β) * (η x) ^ p.val ∂spatialMeasure D
    let L := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ (β - 1) *
        ‖G xt‖ ^ p.val * (η xt.1) ^ p.val
    let X := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ β * (η xt.1) ^ (p.val - 1) *
        inner ℝ (Equation.pFlux p (G xt)) (smoothSpatialGradient η xt.1)
    let Y := fun xt : Space n × Time δ τ =>
      xt.2.val ^ (γ - 1) * (v xt + ε) ^ (1 + β) * (η xt.1) ^ p.val
    let R := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ (p.val - 1 + β) *
        ‖smoothSpatialGradient η xt.1‖ ^ p.val
    Integrable L (spaceTimeMeasure D δ τ) ∧
    Integrable X (spaceTimeMeasure D δ τ) ∧
    Integrable Y (spaceTimeMeasure D δ τ) ∧
    Integrable R (spaceTimeMeasure D δ τ) ∧
    (∫ xt, L xt ∂spaceTimeMeasure D δ τ) ≤
      C * (∫ xt, R xt ∂spaceTimeMeasure D δ τ) +
      C * (∫ xt, Y xt ∂spaceTimeMeasure D δ τ) +
      C * δ ^ γ * P (initialTime hδτ)
```

<a id="theorem-pparabolic-exists-weighted-shifted-power-bound-569a3fee"></a>
### `PParabolic.exists_weighted_shifted_power_bound`

**Audit status:** Comparator group: `WeakEquation`; included in the release axiom audit.

**Source:** [`PParabolic/Equation/Weak/Energy/ExistsWeightedShiftedPowerBound.lean`](../../PParabolic/Equation/Weak/Energy/ExistsWeightedShiftedPowerBound.lean#L28)

**Reference:** Supporting result for [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Subsubsection 5.3.1 (homogeneous flux estimate (5.14)). The paper uses the Euclidean form of [\[KP, Theorem 3.1(iii), equation (3.4)\]](../REFERENCES.md#ref-kp).

For $`p\gt2`$ and $`0\lt\beta\lt1`$, there is $`C(p,\beta)\gt0`$ such that, for every $`\gamma\gt0`$, $`n\ge1`$, bounded open $`D\subset\mathbb R^n`$, and $`0\lt\delta\lt\tau`$, the following estimate holds. Assume a continuous $`L^2(D)`$-valued path $`U`$, $`u\in L^p((\delta,\tau);W^{1,p}(D))`$, and $`d\in L^{p'}((\delta,\tau);(W^{1,p}_0(D))^*)`$, where $`p'=p/(p-1)`$; assume $`u(t)=U(t)`$ in value almost everywhere in time and, for every $`\zeta\in W^{1,p}_0(D)`$ and $`\psi\in C_c^\infty((\delta,\tau))`$, $`\int_\delta^\tau(\int_D U(t,x)\zeta(x)\,dx)\psi'(t)\,dt=-\int_\delta^\tau d(t)(\zeta)\psi(t)\,dt`$. Suppose measurable representatives $`v,G`$ agree almost everywhere in time with $`u,\nabla u`$ and satisfy $`\int_{D\times(\delta,\tau)}[-v\,\partial_t\phi+A_p(G)\cdot\nabla_x\phi]\,dx\,dt=0`$ for every $`\phi\in C_c^\infty(D\times(\delta,\tau))`$, where $`A_p(\xi)=|\xi|^{p-2}\xi`$. Also assume $`0\le u\le M`$ almost everywhere for some $`M\ge0`$, choose $`\eta\in C_c^\infty(D)`$ with $`0\le\eta\le1`$, and take $`\epsilon\gt0`$; define $`P,L,X,Y,R_*`$ by $`P(s)=\int_D(U(s,x)+\epsilon)^{1+\beta}\eta(x)^p\,dx`$, $`L=t^\gamma(v+\epsilon)^{\beta-1}|G|^p\eta^p`$, $`X=t^\gamma(v+\epsilon)^\beta\eta^{p-1}A_p(G)\cdot\nabla\eta`$, $`Y=t^{\gamma-1}(v+\epsilon)^{1+\beta}\eta^p`$, and $`R_*=t^\gamma(v+\epsilon)^{p-1+\beta}|\nabla\eta|^p`$. These integrands are integrable on $`D\times(\delta,\tau)`$ and $`\int L\le C(p,\beta)\int R_*+C(p,\beta)\gamma\int Y+C(p,\beta)\delta^\gamma P(\delta)`$, with the integrals over that cylinder.

```lean
theorem exists_weighted_shifted_power_bound
    (p : Exponent) (hp2 : 2 < p.val) (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ) (hγ : 0 < γ)
    {n : ℕ} (hn : 1 ≤ n)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (δ τ : ℝ) (hδ : 0 < δ) (hδτ : δ < τ)
    (U : HPath D δ τ) (u : Time δ τ → Sobolev p ho)
    (d : Time δ τ → StrongDual ℝ (SobolevZero p ho))
    (hu : MemLp u p.q (timeMeasure δ τ))
    (hd : MemLp d p.dual.q (timeMeasure δ τ))
    (huU : ∀ᵐ t ∂timeMeasure δ τ,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hderiv : ∀ φ : SobolevZero p ho, ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo δ τ →
      (∫ t, (∫ x, U.interior t x * φ.val.fst x ∂spatialMeasure D) * deriv ψ t.val
        ∂timeMeasure δ τ) = -(∫ t, d t φ * ψ t.val ∂timeMeasure δ τ))
    (v : Space n × Time δ τ → ℝ) (G : Space n × Time δ τ → HilbertVec n)
    (hv : AEStronglyMeasurable v (spaceTimeMeasure D δ τ))
    (hG : AEStronglyMeasurable G (spaceTimeMeasure D δ τ))
    (hvu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => v (x,t)) =ᵐ[spatialMeasure D] ((u t).val.fst : Space n → ℝ))
    (hGu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => G (x,t)) =ᵐ[spatialMeasure D] ((u t).val.snd : Space n → HilbertVec n))
    (heq : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo δ τ →
      (∫ xt, -v xt * deriv (fun s => φ (xt.1,s)) xt.2.val +
        inner ℝ (Equation.pFlux p (G xt))
          (smoothSpatialGradient (fun x => φ (x,xt.2.val)) xt.1)
          ∂spaceTimeMeasure D δ τ) = 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hr : ∀ᵐ t ∂timeMeasure δ τ, ∀ᵐ x ∂spatialMeasure D,
      0 ≤ (u t).val.fst x ∧ (u t).val.fst x ≤ M)
    (η : Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ D)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (ε : ℝ) (hε : 0 < ε),
    let P := fun s : ClosedTime δ τ => ∫ x,
      (U s x + ε) ^ (1 + β) * (η x) ^ p.val ∂spatialMeasure D
    let L := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ (β - 1) *
        ‖G xt‖ ^ p.val * (η xt.1) ^ p.val
    let X := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ β * (η xt.1) ^ (p.val - 1) *
        inner ℝ (Equation.pFlux p (G xt)) (smoothSpatialGradient η xt.1)
    let Y := fun xt : Space n × Time δ τ =>
      xt.2.val ^ (γ - 1) * (v xt + ε) ^ (1 + β) * (η xt.1) ^ p.val
    let R := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ (p.val - 1 + β) *
        ‖smoothSpatialGradient η xt.1‖ ^ p.val
    Integrable L (spaceTimeMeasure D δ τ) ∧
    Integrable X (spaceTimeMeasure D δ τ) ∧
    Integrable Y (spaceTimeMeasure D δ τ) ∧
    Integrable R (spaceTimeMeasure D δ τ) ∧
    (∫ xt, L xt ∂spaceTimeMeasure D δ τ) ≤
      C * (∫ xt, R xt ∂spaceTimeMeasure D δ τ) +
      C * γ * (∫ xt, Y xt ∂spaceTimeMeasure D δ τ) +
      C * δ ^ γ * P (initialTime hδτ)
```

<a id="theorem-pparabolic-isweaksolutionwith-iff-sub-and-raw-super-d7ee352e"></a>
### `PParabolic.isWeakSolutionWith_iff_sub_and_raw_super`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/API/ExplicitGradientWeakSolutions.lean`](../../PParabolic/Equation/API/ExplicitGradientWeakSolutions.lean#L168)

**Docstring**

On an open set, a solution with gradient `G` is exactly a subsolution and a
supersolution with the same `G`.

Let $`p\gt1`$, let $`U\subset\mathbb R^n\times\mathbb R`$ be open, and let $`u,G`$ be a scalar field and a vector field. Then $`u`$ satisfies the all-tests weak equation with specified gradient $`G`$ if and only if it satisfies both the weak subsolution and weak supersolution inequalities with that same gradient.

```lean
theorem isWeakSolutionWith_iff_sub_and_raw_super {n : ℕ} (p : Exponent)
    {U : Set (Space n × ℝ)} (hU : IsOpen U) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) :
    IsWeakSolutionWith p U u G ↔
      IsWeakSubsolutionWith p U u G ∧ PParabolic.IsWeakSupersolutionWith p U u G
```

<a id="theorem-pparabolic-isweaksolution-iff-existswith-d24a9965"></a>
### `PParabolic.isWeakSolution_iff_existsWith`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/API/ExplicitGradientWeakSolutions.lean`](../../PParabolic/Equation/API/ExplicitGradientWeakSolutions.lean#L205)

**Docstring**

A weak solution has a gradient satisfying the literal all-tests equation.

For any $`p\gt 1`$, set $`U\subset\mathbb R^n\times\mathbb R`$ and scalar function $`u`$. The predicate `IsWeakSolution` holds on $`U`$ if and only if there is a vector field $`G`$ such that `IsWeakSolutionWith` $`p\,U\,u\,G`$ holds.

```lean
theorem isWeakSolution_iff_existsWith {n : ℕ} (p : Exponent)
    (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) :
    (∃ G : Space n × ℝ → HilbertVec n, IsWeakSolutionWith p U u G) ↔
      PParabolic.IsWeakSolution p U u
```

<a id="theorem-pparabolic-isweaksubsolution-iff-existswith-b154baed"></a>
### `PParabolic.isWeakSubsolution_iff_existsWith`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/API/ExplicitGradientWeakSolutions.lean`](../../PParabolic/Equation/API/ExplicitGradientWeakSolutions.lean#L177)

**Docstring**

On an open set, a weak subsolution has a gradient satisfying the literal inequality.

For any $`p\gt 1`$, open $`U\subset\mathbb R^n\times\mathbb R`$, and scalar function $`u`$, the predicate `IsWeakSubsolution` holds on $`U`$ if and only if there is a vector field $`G`$ such that `IsWeakSubsolutionWith` $`p\,U\,u\,G`$ holds.

```lean
theorem isWeakSubsolution_iff_existsWith {n : ℕ} (p : Exponent)
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (u : Space n × ℝ → ℝ) :
    (∃ G : Space n × ℝ → HilbertVec n, IsWeakSubsolutionWith p U u G) ↔
      PParabolic.IsWeakSubsolution p U u
```

<a id="theorem-pparabolic-sol-with-bridge-0462ed12"></a>
### `PParabolic.sol_with_bridge`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/API/ExplicitGradientWeakSolutions.lean`](../../PParabolic/Equation/API/ExplicitGradientWeakSolutions.lean#L50)

**Docstring**

Literal expansion of the fixed-gradient solution predicate.

For $`p\gt1`$, a set $`U\subset\mathbb R^n\times\mathbb R`$, and fields $`u:U\to\mathbb R`$ and $`G:U\to\mathbb R^n`$, the predicate `IsWeakSolutionWith` $`p\,U\,u\,G`$ holds if and only if: $`u`$ and $`G`$ are a.e.-strongly measurable with respect to Lebesgue measure restricted to $`U`$; on every cylinder $`D'\times(a,b)`$ with $`a\lt b`$, $`D'`$ open, $`\overline{D'}`$ compact, and $`\overline{D'}\times[a,b]\subset U`$, $`u`$ and $`G`$ belong to $`L^p`$ and $`G(\cdot,t)`$ is the spatial weak gradient of $`u(\cdot,t)`$ for almost every $`t\in(a,b)`$; and $`\int_U[-u\,\partial_t\phi+A_p(G)\cdot\nabla_x\phi],dx\,dt=0`$ for every smooth compactly supported $`\phi`$ with support contained in $`U`$, where $`A_p(\xi)=|\xi|^{p-2}\xi`$.

```lean
theorem sol_with_bridge {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) : IsWeakSolutionWith p U u G ↔
    (Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G ∧
      ∀ φ : Analysis.smoothTestSubmodule U,
        (∫ y, Equation.LocalEnergy.Weak.weakIntegrand p u G φ y ∂volume.restrict U) = 0)
```

<a id="theorem-pparabolic-sub-with-bridge-326f933b"></a>
### `PParabolic.sub_with_bridge`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/API/ExplicitGradientWeakSolutions.lean`](../../PParabolic/Equation/API/ExplicitGradientWeakSolutions.lean#L43)

**Docstring**

Literal expansion of the fixed-gradient subsolution predicate.

For $`p\gt1`$, a set $`U\subset\mathbb R^n\times\mathbb R`$, and fields $`u:U\to\mathbb R`$ and $`G:U\to\mathbb R^n`$, the predicate `IsWeakSubsolutionWith` $`p\,U\,u\,G`$ holds if and only if: $`u`$ and $`G`$ are a.e.-strongly measurable with respect to Lebesgue measure restricted to $`U`$; on every cylinder $`D'\times(a,b)`$ with $`a\lt b`$, $`D'`$ open, $`\overline{D'}`$ compact, and $`\overline{D'}\times[a,b]\subset U`$, $`u`$ and $`G`$ belong to $`L^p`$ and $`G(\cdot,t)`$ is the spatial weak gradient of $`u(\cdot,t)`$ for almost every $`t\in(a,b)`$; and $`\int_U[-u\,\partial_t\phi+A_p(G)\cdot\nabla_x\phi],dx\,dt\le0`$ for every pointwise nonnegative smooth compactly supported $`\phi`$ with support contained in $`U`$, where $`A_p(\xi)=|\xi|^{p-2}\xi`$.

```lean
theorem sub_with_bridge {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) : IsWeakSubsolutionWith p U u G ↔
    (Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G ∧
      ∀ φ : Analysis.smoothTestSubmodule U, (∀ y, 0 ≤ (φ : Space n × ℝ → ℝ) y) →
        (∫ y, Equation.LocalEnergy.Weak.weakIntegrand p u G φ y ∂volume.restrict U) ≤ 0)
```

<a id="theorem-pparabolic-weighted-shifted-power-balance-bc796a26"></a>
### `PParabolic.weighted_shifted_power_balance`

**Audit status:** Comparator group: `WeakEquation`; included in the release axiom audit.

**Source:** [`PParabolic/Equation/Weak/Energy/WeightedShiftedPowerBalance.lean`](../../PParabolic/Equation/Weak/Energy/WeightedShiftedPowerBalance.lean#L28)

**Reference:** Supporting result for [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Subsubsection 5.3.1 (homogeneous flux estimate (5.14)). The paper uses the Euclidean form of [\[KP, Theorem 3.1(iii), equation (3.4)\]](../REFERENCES.md#ref-kp).

Let $`p\gt2`$, $`0\lt\beta\lt1`$, $`\gamma\gt0`$, $`n\ge1`$, let $`D\subset\mathbb R^n`$ be open and bounded, and let $`0\lt\delta\lt\tau`$. Suppose $`U`$ is a continuous $`L^2(D)`$-valued path and $`u,d`$ are time-dependent Sobolev and dual profiles with $`u\in L^p((\delta,\tau);W^{1,p}(D))`$, $`d\in L^{p'}((\delta,\tau);(W^{1,p}_0(D))^*)`$, $`u=U`$ almost everywhere in time, and, for every zero-boundary spatial test $`\zeta`$ and compactly supported smooth $`\psi`$ in $`(\delta,\tau)`$, $`\int (\int_D U(t,x)\zeta(x)\,dx)\psi'(t)\,dt=-\int d(t)(\zeta)\psi(t)\,dt`$. Suppose measurable representatives $`v,G`$ agree almost everywhere in time with $`u,\nabla u`$, satisfy $`\int_{D\times(\delta,\tau)}[-v\partial_t\phi+A_p(G)\cdot\nabla_x\phi]\,dx\,dt=0`$ for every $`\phi\in C_c^\infty(D\times(\delta,\tau))`$, and $`0\le u\le M`$ almost everywhere for some $`M\ge0`$; let $`\eta\in C_c^\infty(D)`$ with $`0\le\eta\le1`$ and $`\epsilon\gt0`$. Set $`P(s)=\int_D(U(s,x)+\epsilon)^{1+\beta}\eta(x)^p\,dx`$, $`L=t^\gamma(v+\epsilon)^{\beta-1}|G|^p\eta^p`$, $`X=t^\gamma(v+\epsilon)^\beta\eta^{p-1}A_p(G)\cdot\nabla\eta`$, $`Y=t^{\gamma-1}(v+\epsilon)^{1+\beta}\eta^p`$, and $`R_*=t^\gamma(v+\epsilon)^{p-1+\beta}|\nabla\eta|^p`$. All four integrands are integrable on $`D\times(\delta,\tau)`$, and $`\frac{\tau^\gamma}{1+\beta}P(\tau)+\beta\int L=\frac{\delta^\gamma}{1+\beta}P(\delta)+\frac{\gamma}{1+\beta}\int Y-p\int X`$, with the space-time integrals taken over that cylinder.

```lean
theorem weighted_shifted_power_balance
    (p : Exponent) (hp2 : 2 < p.val)
    (β γ : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ)
    {n : ℕ} (hn : 1 ≤ n)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (δ τ : ℝ) (hδ : 0 < δ) (hδτ : δ < τ)
    (U : HPath D δ τ) (u : Time δ τ → Sobolev p ho)
    (d : Time δ τ → StrongDual ℝ (SobolevZero p ho))
    (hu : MemLp u p.q (timeMeasure δ τ))
    (hd : MemLp d p.dual.q (timeMeasure δ τ))
    (huU : ∀ᵐ t ∂timeMeasure δ τ,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hderiv : ∀ φ : SobolevZero p ho, ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo δ τ →
      (∫ t, (∫ x, U.interior t x * φ.val.fst x ∂spatialMeasure D) * deriv ψ t.val
        ∂timeMeasure δ τ) = -(∫ t, d t φ * ψ t.val ∂timeMeasure δ τ))
    (v : Space n × Time δ τ → ℝ) (G : Space n × Time δ τ → HilbertVec n)
    (hv : AEStronglyMeasurable v (spaceTimeMeasure D δ τ))
    (hG : AEStronglyMeasurable G (spaceTimeMeasure D δ τ))
    (hvu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => v (x,t)) =ᵐ[spatialMeasure D] ((u t).val.fst : Space n → ℝ))
    (hGu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => G (x,t)) =ᵐ[spatialMeasure D] ((u t).val.snd : Space n → HilbertVec n))
    (heq : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo δ τ →
      (∫ xt, -v xt * deriv (fun s => φ (xt.1,s)) xt.2.val +
        inner ℝ (Equation.pFlux p (G xt))
          (smoothSpatialGradient (fun x => φ (x,xt.2.val)) xt.1)
          ∂spaceTimeMeasure D δ τ) = 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hr : ∀ᵐ t ∂timeMeasure δ τ, ∀ᵐ x ∂spatialMeasure D,
      0 ≤ (u t).val.fst x ∧ (u t).val.fst x ≤ M)
    (η : Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ D)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    let P := fun s : ClosedTime δ τ => ∫ x,
      (U s x + ε) ^ (1 + β) * (η x) ^ p.val ∂spatialMeasure D
    let L := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ (β - 1) *
        ‖G xt‖ ^ p.val * (η xt.1) ^ p.val
    let X := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ β * (η xt.1) ^ (p.val - 1) *
        inner ℝ (Equation.pFlux p (G xt)) (smoothSpatialGradient η xt.1)
    let Y := fun xt : Space n × Time δ τ =>
      xt.2.val ^ (γ - 1) * (v xt + ε) ^ (1 + β) * (η xt.1) ^ p.val
    let R := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ (p.val - 1 + β) *
        ‖smoothSpatialGradient η xt.1‖ ^ p.val
    Integrable L (spaceTimeMeasure D δ τ) ∧
    Integrable X (spaceTimeMeasure D δ τ) ∧
    Integrable Y (spaceTimeMeasure D δ τ) ∧
    Integrable R (spaceTimeMeasure D δ τ) ∧
    τ ^ γ / (1 + β) * P (terminalTime hδτ) +
      β * (∫ xt, L xt ∂spaceTimeMeasure D δ τ) =
      δ ^ γ / (1 + β) * P (initialTime hδτ) +
      γ / (1 + β) * (∫ xt, Y xt ∂spaceTimeMeasure D δ τ) -
      p.val * (∫ xt, X xt ∂spaceTimeMeasure D δ τ)
```

## Definitions

<a id="theorem-pparabolic-coefficient-islocalresolutivitystructure-af0498ac"></a>
### `PParabolic.Coefficient.IsLocalResolutivityStructure`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Coefficient/Field.lean`](../../PParabolic/Equation/Coefficient/Field.lean#L221)

**Docstring**

The assumptions of `eq:resol-coefficient-growth` and `eq:resol-coefficient-continuity` (in the forthcoming revision of arXiv:2610.26466)
on the given open set, including completed measurability of each section.

The field has positive coercivity and growth constants. Each gradient section is measurable for the completed measure on $`U`$. For almost every space-time point in $`U`$, the field is continuous in the gradient, coercive with $`p`$-growth, bounded by the stated growth estimate, strictly monotone, and odd. For each $`\varepsilon\gt0`$ there is $`C_\varepsilon`$ such that for almost every $`z`$ and all gradients $`\xi,\eta`$, the norm of the flux difference is bounded by $`\varepsilon(|\xi|+|\eta|)^{p-1}+C_\varepsilon|\xi-\eta|^{p-1}`$.

```lean
structure IsLocalResolutivityStructure (p : Exponent) (ν Λ : ℝ)
    (U : Set (Space n × ℝ)) (A : StructureOperator n) : Prop where
  ν_pos : 0 < ν
  Λ_pos : 0 < Λ
  measurable : ∀ ξ, AEMeasurable (fun z => A z ξ) (volume.restrict U)
  continuous : ∀ᵐ z ∂volume.restrict U, Continuous (A z)
  coercive : ∀ᵐ z ∂volume.restrict U, ∀ ξ, ν * ‖ξ‖ ^ p.val ≤ inner ℝ (A z ξ) ξ
  growth : ∀ᵐ z ∂volume.restrict U, ∀ ξ, ‖A z ξ‖ ≤ Λ * ‖ξ‖ ^ (p.val - 1)
  strictMono : ∀ᵐ z ∂volume.restrict U, ∀ ξ η, ξ ≠ η → 0 < inner ℝ (A z ξ - A z η) (ξ - η)
  odd : ∀ᵐ z ∂volume.restrict U, ∀ ξ, A z (-ξ) = -A z ξ
  uniformContinuous : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᵐ z ∂volume.restrict U, ∀ ξ η,
    ‖A z ξ - A z η‖ ≤ ε * (‖ξ‖ + ‖η‖) ^ (p.val - 1) + C * ‖ξ - η‖ ^ (p.val - 1)
```

<a id="theorem-pparabolic-coefficient-wienermonotonicityconstant-1fc07c71"></a>
### `PParabolic.Coefficient.wienerMonotonicityConstant`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Coefficient/Field.lean`](../../PParabolic/Equation/Coefficient/Field.lean#L34)

**Docstring**

The extra constant of `eq:coefficient-monotonicity` (in the forthcoming revision of arXiv:2610.26466) is supplied only when `2 < p.val`.
At the other exponents, the existing Wiener class uses the positive placeholder `1`.

Use the supplied monotonicity constant when $`p\gt2`$, and the positive value $`1`$ otherwise.

```lean
def wienerMonotonicityConstant (p : Exponent) (ν₁ : 2 < p.val → ℝ) : ℝ
```

<a id="theorem-pparabolic-equation-evolution-isboundednonincreasingreaction-53dd1075"></a>
### `PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Evolution/Equation.lean`](../../PParabolic/Equation/Evolution/Equation.lean#L46)

**Docstring**

The all-scalar bound and antimonotonicity on one common full-measure space-time set.

Let $`D\subseteq\mathbb R^n`$, let $`b,T,M\in\mathbb R`$, and let $`g`$ be real-valued on $`\mathbb R^n\times(b,T)\times\mathbb R`$. Use the product of spatial Lebesgue measure restricted to $`D`$ and Lebesgue measure on $`(b,T)`$. The reaction is bounded by $`M`$ and nonincreasing in the scalar argument if and only if each fixed-$`s`$ section $`(x,t)\mapsto g(x,t,s)`$ is measurable for the completed product measure and, for almost every $`(x,t)`$, $`s\mapsto g(x,t,s)`$ is continuous and nonincreasing with $`|g(x,t,s)|\le M`$ for every $`s\in\mathbb R`$.

```lean
def _root_.PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction {n : ℕ} (D : Set (PParabolic.Space n)) (b T M : ℝ)
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) : Prop
```

<a id="theorem-pparabolic-equation-evolution-isevolutionwitness-49fa2cc4"></a>
### `PParabolic.Equation.Evolution.IsEvolutionWitness`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/API/CauchyDirichletSolution.lean`](../../PParabolic/Equation/API/CauchyDirichletSolution.lean#L21)

**Docstring**

A source evolution witness with the named energy exponent guard.

The predicate `IsEvolutionWitness` takes $`n\ge2`$, $`p\gt1`$ with $`2n/(n+2)\lt p`$, a bounded open $`D\subset\mathbb R^n`$, an interval $`(b,T)`$, a continuous $`L^2(D)`$-valued path $`u`$, a reaction $`g(x,t,r)`$, and time profiles $`z,d`$ in the zero-boundary $`W^{1,p}`$ space and its dual. It means $`z\in L^p`$ in time, $`d\in L^{p'}`$ in time, $`z`$ agrees with $`u`$ almost everywhere in time, and $`u`$ has distributional time derivative $`d`$; additionally, for almost every $`t`$ and every zero-boundary test $`\phi`$, $`d(t)(\phi)+\int_D |\nabla z(t)|^{p-2}\nabla z(t)\cdot\nabla\phi\,dx=\int_D g(x,t,u(t,x))\phi(x)\,dx`$.

```lean
def PParabolic.Equation.Evolution.IsEvolutionWitness :
    {n : ℕ} →
    (hn : 2 ≤ n) →
    (p : PParabolic.Exponent) →
    {D : Set (PParabolic.Space n)} →
    (ho : IsOpen D) →
    (hb : Bornology.IsBounded D) →
    PParabolic.IsEnergyExponent n p →
    {b T : ℝ} →
    (PParabolic.Space n → ↑(PParabolic.FunctionSpaces.Evolution.Time b T) → ℝ → ℝ) →
    PParabolic.FunctionSpaces.Evolution.HPath D b T →
    (↑(PParabolic.FunctionSpaces.Evolution.Time b T) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) →
    (↑(PParabolic.FunctionSpaces.Evolution.Time b T) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) →
    Prop
```

<a id="theorem-pparabolic-equation-localenergy-scaling-affinespacetime-ea661b0e"></a>
### `PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Scaling/Geometry.lean`](../../PParabolic/Equation/Scaling/Geometry.lean#L32)

For $`x_0\in\mathbb R^n`$ and real $`t_0,R,T`$, the affine space-time map sends $`(x,t)`$ to $`(x_0+Rx,\ t_0+Tt)`$.

```lean
def _root_.PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime {n : ℕ} (x0 : PParabolic.Space n) (t0 R T : ℝ)
    (z : PParabolic.Space n × ℝ) : PParabolic.Space n × ℝ
```

<a id="theorem-pparabolic-equation-localenergy-scaling-pushedtest-2be9579a"></a>
### `PParabolic.Equation.LocalEnergy.Scaling.pushedTest`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Scaling/Definitions.lean`](../../PParabolic/Equation/Scaling/Definitions.lean#L36)

**Docstring**

A normalized test expressed in the original physical coordinates.

For $`x_0\in\mathbb R^n`$, real $`t_0,R,T`$, and a real-valued function $`\varphi`$ on space-time, the pushed test is the function

```math
(x,t)\longmapsto \varphi\!\left(R^{-1}(x-x_0),\,\frac{t-t_0}{T}\right).
```

The reciprocal of zero and division by zero are taken to be zero.

```lean
@[expose] def _root_.PParabolic.Equation.LocalEnergy.Scaling.pushedTest {n : ℕ} (x0 : PParabolic.Space n) (t0 R T : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : ℝ
```

<a id="theorem-pparabolic-equation-localenergy-scaling-scaledgradient-8de06d37"></a>
### `PParabolic.Equation.LocalEnergy.Scaling.scaledGradient`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Scaling/Definitions.lean`](../../PParabolic/Equation/Scaling/Definitions.lean#L31)

**Docstring**

Physical Euclidean gradient in intrinsic affine coordinates.

For $`x_0\in\mathbb R^n`$, real $`t_0,R,T,K`$, and a vector field $`g:\mathbb R^n\times\mathbb R\to\mathbb R^n`$, its scaled gradient is the vector field

```math
(x,t)\longmapsto \frac{R}{K}\,g(x_0+Rx,\ t_0+Tt),
```

with the factor $`R/K`$ taken to be zero when $`K=0`$.

```lean
@[expose] def _root_.PParabolic.Equation.LocalEnergy.Scaling.scaledGradient {n : ℕ} (x0 : PParabolic.Space n) (t0 R T K : ℝ)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (z : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n
```

<a id="theorem-pparabolic-equation-localenergy-weak-hascoherentspatialgradient-8d294801"></a>
### `PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Weak/OpenDomain.lean`](../../PParabolic/Equation/Weak/OpenDomain.lean#L24)

Let $`p\gt1`$, let $`U\subseteq\mathbb R^n\times\mathbb R`$, and let $`u`$ and $`G`$ be an ambient scalar function and vector field. The field $`G`$ is a coherent spatial gradient for $`u`$ on $`U`$ if and only if it is almost everywhere strongly measurable for space-time Lebesgue measure restricted to $`U`$ and the following condition holds. For every open $`D\subseteq\mathbb R^n`$ and $`b\lt c`$ for which $`D\times(b,c)`$ has compact closure contained in $`U`$, both $`u`$ and $`G`$ belong to $`L^p`$ on that cylinder, and for almost every $`t\in(b,c)`$ the slice $`G(\cdot,t)`$ is the weak gradient of $`u(\cdot,t)`$ on $`D`$.

```lean
@[expose] def _root_.PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : Prop
```

<a id="theorem-pparabolic-equation-localenergy-weak-hasenergyon-2e1081de"></a>
### `PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Weak/Basic/Definitions.lean`](../../PParabolic/Equation/Weak/Basic/Definitions.lean#L54)

**Docstring**

Full raw energy membership on one open cylinder. This is spatial Sobolev
membership and product Lp membership, with no temporal regularity requirement.

Let $`p\gt1`$, $`D\subseteq\mathbb R^n`$, and $`b,T\in\mathbb R`$. A scalar function $`V`$ and a vector field $`G`$ on space-time have energy on $`D\times(b,T)`$ if and only if both belong to $`L^p`$ for the product of spatial Lebesgue measure restricted to $`D`$ and time Lebesgue measure restricted to $`(b,T)`$, and for almost every $`t\in(b,T)`$, $`G(\cdot,t)`$ is the weak spatial gradient of $`V(\cdot,t)`$ on $`D`$. The last condition means that for each coordinate $`i`$ and every globally smooth spatial test $`\psi`$ with compact support contained in $`D`$, $`\int_D V(x,t)\partial_i\psi(x)\,dx=-\int_D G_i(x,t)\psi(x)\,dx`$.

```lean
structure _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (b T : ℝ)
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : Prop where
  value_memLp : MemLp V p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
  gradient_memLp : MemLp G p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
  weakGradient : ∀ᵐ t ∂volume.restrict (Ioo b T),
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => V (x,t)) (fun x i => G (x,t) i)
```

<a id="theorem-pparabolic-equation-localenergy-weak-islocalweaksolution-64238500"></a>
### `PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Weak/Basic/Definitions.lean`](../../PParabolic/Equation/Weak/Basic/Definitions.lean#L74)

**Docstring**

Literal local weak solution: the homogeneous distributional equation is
required for all compact smooth joint tests.

Let $`p\gt1`$, $`D\subseteq\mathbb R^n`$, and $`b,T\in\mathbb R`$. A scalar function $`V`$ and a vector field $`G`$ form a local weak solution on $`D\times(b,T)`$ if and only if both are almost everywhere strongly measurable for the product of Lebesgue measures restricted to $`D`$ and $`(b,T)`$ and the following conditions hold. For every open $`U`$ with compact closure contained in $`D`$ and every $`b\lt a\lt c\lt T`$, both fields are in $`L^p(U\times(a,c))`$ and $`G(\cdot,t)`$ is the weak gradient of $`V(\cdot,t)`$ on $`U`$ for almost every $`t\in(a,c)`$. For every globally smooth real test $`\varphi`$ with compact support contained in $`D\times(b,T)`$,

```math
\int_{D\times(b,T)}\left(-V\,\partial_t\varphi+A_p(G)\cdot\nabla_x\varphi\right)\,dx\,dt=0,
```

where $`A_p(\xi)=|\xi|^{p-2}\xi`$ for $`\xi\ne0`$ and $`A_p(0)=0`$. Here the integral is the Lebesgue (Bochner) integral, with the convention that it is $`0`$ when the integrand is not integrable; when $`D`$ is open the integrand is always integrable.

```lean
structure _root_.PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (b T : ℝ)
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    : Prop extends PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b T V G where
  equation : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = 0
```

<a id="theorem-pparabolic-equation-localenergy-weak-islocalweaksubsolution-3eda8ea6"></a>
### `PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Weak/Basic/Definitions.lean`](../../PParabolic/Equation/Weak/Basic/Definitions.lean#L82)

**Docstring**

Literal local weak subsolution. The sign allows negative atomic time
variation, including spatially constant downward jumps.

Let $`p\gt1`$, $`D\subseteq\mathbb R^n`$, and $`b,T\in\mathbb R`$. A scalar function $`V`$ and a vector field $`G`$ form a local weak subsolution on $`D\times(b,T)`$ if and only if both are almost everywhere strongly measurable for the product of Lebesgue measures restricted to $`D`$ and $`(b,T)`$ and the following conditions hold. For every open $`U`$ with compact closure contained in $`D`$ and every $`b\lt a\lt c\lt T`$, both fields are in $`L^p(U\times(a,c))`$ and $`G(\cdot,t)`$ is the weak gradient of $`V(\cdot,t)`$ on $`U`$ for almost every $`t\in(a,c)`$. For every nonnegative globally smooth real test $`\varphi`$ with compact support contained in $`D\times(b,T)`$,

```math
\int_{D\times(b,T)}\left(-V\,\partial_t\varphi+A_p(G)\cdot\nabla_x\varphi\right)\,dx\,dt\le0,
```

where $`A_p(\xi)=|\xi|^{p-2}\xi`$ for $`\xi\ne0`$ and $`A_p(0)=0`$. Here the integral is the Lebesgue (Bochner) integral, with the convention that it is $`0`$ when the integrand is not integrable; when $`D`$ is open the integrand is always integrable.

```lean
structure _root_.PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (b T : ℝ)
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    : Prop extends PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b T V G where
  inequality : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T), (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0
```

<a id="theorem-pparabolic-equation-localenergy-weak-trace-closedwindowinclusion-b0c05fd9"></a>
### `PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Weak/Trace/Coherence.lean`](../../PParabolic/Equation/Weak/Trace/Coherence.lean#L36)

If $`b\le a`$ and $`c\le T`$, the closed-window inclusion $`[a,c]\to[b,T]`$ sends each time $`t`$ to the same real number $`t`$.

```lean
def _root_.PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion (hba : b ≤ a) (hcT : c ≤ T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) : PParabolic.FunctionSpaces.Evolution.ClosedTime b T
```

<a id="theorem-pparabolic-equation-localenergy-weak-trace-restrictpath-2f3503cd"></a>
### `PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Weak/Trace/Coherence.lean`](../../PParabolic/Equation/Weak/Trace/Coherence.lean#L70)

**Docstring**

Restriction retains the original endpoint values.

Let $`D\subseteq\mathbb R^n`$, let $`b\le a`$ and $`c\le T`$, and let $`P`$ be a continuous path on $`[b,T]`$ with values in $`L^2`$ for spatial Lebesgue measure restricted to $`D`$. Its restriction to $`[a,c]`$ is the continuous path $`t\mapsto P(t)`$ on that closed interval, using the original path values at its endpoints whenever $`a\le c`$.

```lean
def _root_.PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (hba : b ≤ a) (hcT : c ≤ T) : PParabolic.FunctionSpaces.Evolution.HPath D a c
```

<a id="theorem-pparabolic-equation-localenergy-weak-trace-timewindowinclusion-35d4f46b"></a>
### `PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Weak/Trace/Coherence.lean`](../../PParabolic/Equation/Weak/Trace/Coherence.lean#L33)

If $`b\le a`$ and $`c\le T`$, the open-window inclusion $`(a,c)\to(b,T)`$ sends each time $`t`$ to the same real number $`t`$.

```lean
def _root_.PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion (hba : b ≤ a) (hcT : c ≤ T) (t : PParabolic.FunctionSpaces.Evolution.Time a c) : PParabolic.FunctionSpaces.Evolution.Time b T
```

<a id="theorem-pparabolic-equation-localenergy-weak-cylindermeasure-2ccd6dbf"></a>
### `PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Weak/Basic/Definitions.lean`](../../PParabolic/Equation/Weak/Basic/Definitions.lean#L34)

**Docstring**

Product Lebesgue measure on the physical open cylinder.

For $`D\subseteq\mathbb R^n`$ and $`b,T\in\mathbb R`$, the cylinder measure on $`\mathbb R^n\times\mathbb R`$ is the product $`(\lambda_n|_D)\otimes(\lambda_1|_{(b,T)})`$ of the spatial and temporal Lebesgue restrictions.

```lean
def _root_.PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ) : Measure (PParabolic.Space n × ℝ)
```

<a id="theorem-pparabolic-equation-localenergy-weak-initialtracefilter-89f013d2"></a>
### `PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Weak/TraceFilter.lean`](../../PParabolic/Equation/Weak/TraceFilter.lean#L29)

For $`a,b\in\mathbb R`$, the initial trace filter is the intersection in the filter order of the neighborhood filter at $`a`$ within $`(a,b)`$ and the Lebesgue almost-everywhere filter on $`\mathbb R`$. Equivalently, a property holds eventually in this filter if it holds for Lebesgue-almost every $`t\in(a,\min\{b,a+\delta\})`$ for some $`\delta\gt0`$.

```lean
def _root_.PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter (a b : ℝ) : Filter ℝ
```

<a id="theorem-pparabolic-equation-localenergy-weak-testspatialgradient-af55ce7f"></a>
### `PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Weak/Basic/Definitions.lean`](../../PParabolic/Equation/Weak/Basic/Definitions.lean#L42)

**Docstring**

Actual spatial derivative, promoted to the physical Euclidean carrier.

For a function $`\varphi:\mathbb R^n\times\mathbb R\to\mathbb R`$ and a point $`y=(x,t)`$, the spatial test gradient is the Euclidean vector with $`i`$th component $`D\varphi(y)[(e_i,0)]`$, where $`e_i`$ is the $`i`$th spatial coordinate vector. Here $`D\varphi(y)`$ is the joint Fréchet derivative, taken to be the zero map where differentiability fails.

```lean
def _root_.PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient {n : ℕ} (φ : PParabolic.Space n × ℝ → ℝ)
    (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n
```

<a id="theorem-pparabolic-equation-localenergy-weak-testtimederivative-7ccab6b7"></a>
### `PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Weak/Basic/Definitions.lean`](../../PParabolic/Equation/Weak/Basic/Definitions.lean#L38)

**Docstring**

Actual time derivative of a joint scalar test.

For a function $`\varphi:\mathbb R^n\times\mathbb R\to\mathbb R`$ and a point $`y=(x,t)`$, the test time derivative is $`D\varphi(y)[(0,1)]`$. Here $`D\varphi(y)`$ is the joint Fréchet derivative, taken to be the zero map where differentiability fails.

```lean
def _root_.PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative {n : ℕ} (φ : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n × ℝ) : ℝ
```

<a id="theorem-pparabolic-equation-localenergy-weak-weakintegrand-706c4a2d"></a>
### `PParabolic.Equation.LocalEnergy.Weak.weakIntegrand`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Weak/Basic/Definitions.lean`](../../PParabolic/Equation/Weak/Basic/Definitions.lean#L47)

**Docstring**

Literal distributional integrand for `V_t - div(A(G))`.

Let $`p\in(1,\infty)`$, let $`V`$ and $`\varphi`$ be real-valued functions on $`\mathbb R^n\times\mathbb R`$, and let $`G`$ be an $`\mathbb R^n`$-valued field on the same set. The weak integrand at $`(x,t)`$ is

```math
-V(x,t)\,\partial_t\varphi(x,t)
  + A_p(G(x,t))\cdot\nabla_x\varphi(x,t).
```

Here $`A_p(\xi)=|\xi|^{p-2}\xi`$ for $`\xi\ne 0`$ and $`A_p(0)=0`$. Both test derivatives come from the joint Fréchet derivative of $`\varphi`$, taken to be zero where differentiability fails.

```lean
def _root_.PParabolic.Equation.LocalEnergy.Weak.weakIntegrand {n : ℕ} (p : PParabolic.Exponent) (V : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (φ : PParabolic.Space n × ℝ → ℝ)
    (y : PParabolic.Space n × ℝ) : ℝ
```

<a id="theorem-pparabolic-equation-reaction-frozenpartitionaverage-48149b37"></a>
### `PParabolic.Equation.Reaction.frozenPartitionAverage`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/API/FrozenPartitionAverage.lean`](../../PParabolic/Equation/API/FrozenPartitionAverage.lean#L22)

**Docstring**

Freeze the state at the outer time and average only the coefficient time.

For a partition $`b=t_0\lt t_1\lt\cdots\lt t_N=T`$, a coefficient $`f(y,s,r)`$, a state $`z(y)`$, and an outer point $`y=(x,t)`$, `frozenPartitionAverage` is $`\displaystyle\sum_{k=0}^{N-1}\mathbf 1_{(t_k,t_{k+1}]}(t)\frac{1}{t_{k+1}-t_k}\int_{(t_k,t_{k+1}]} f(x,s,z(x,t))\,ds`$. Thus the state is held at its outer-time value while only the coefficient time is averaged over the cell containing $`t`$.

```lean
def frozenPartitionAverage
    {Y : Type*} {b T : ℝ} (P : TimeIntervalPartition b T)
    (f : Y → Time b T → ℝ → ℝ) (z : Y × Time b T → ℝ)
    (y : Y × Time b T) : ℝ
```

<a id="theorem-pparabolic-equation-pflux-a393c194"></a>
### `PParabolic.Equation.pFlux`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Operator/Euler/Equation.lean`](../../PParabolic/Equation/Operator/Euler/Equation.lean#L24)

**Docstring**

The Euclidean p-flux. At the origin the product gives the zero vector.

For $`p\in(1,\infty)`$, the $`p`$-flux is the map $`A_p:\mathbb R^n\to\mathbb R^n`$ defined by $`A_p(\xi)=|\xi|^{p-2}\xi`$ for $`\xi\ne 0`$ and $`A_p(0)=0`$, where $`|\xi|`$ is the Euclidean norm.

```lean
noncomputable def _root_.PParabolic.Equation.pFlux {n : ℕ} (p : PParabolic.Exponent) (x : PParabolic.HilbertVec n) : PParabolic.HilbertVec n
```

<a id="theorem-pparabolic-functionspaces-timeintervalpartition-b009e04a"></a>
### `PParabolic.FunctionSpaces.TimeIntervalPartition`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/API/TimeIntervalPartition.lean`](../../PParabolic/Equation/API/TimeIntervalPartition.lean#L20)

**Docstring**

A finite ordered partition of the actual closed interval.

The structure `TimeIntervalPartition` consists of a positive integer $`N`$ and nodes $`t_0,\ldots,t_N`$ that are strictly increasing from $`t_0=b`$ to $`t_N=T`$; these nodes specify a finite partition of the entire closed interval $`[b,T]`$.

```lean
structure TimeIntervalPartition (b T : ℝ) where
  count : ℕ
  count_pos : 0 < count
  point : Fin (count+1) → ℝ
  strictMono_point : StrictMono point
  first : point 0 = b
  last : point (Fin.last count) = T
```

<a id="theorem-pparabolic-intrinsicdata-83889b90"></a>
### `PParabolic.IntrinsicData`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Scaling/IntrinsicGeometry.lean`](../../PParabolic/Equation/Scaling/IntrinsicGeometry.lean#L22)

**Docstring**

The fixed source geometric data. All fields are explicit source
premises; in the singular range the fixed reception scale is L=8.

For dimension $`n`$ and exponent $`p\gt1`$, intrinsic data consist of a bounded open set $`\Theta\subset\mathbb R^n\times\mathbb R`$ with $`(0,0)\in\partial\Theta`$, a real scale $`L\gt4`$, and a positive real threshold. If $`p\lt2`$, the scale must satisfy $`L=8`$.

```lean
structure _root_.PParabolic.IntrinsicData (n : ℕ) (p : PParabolic.Exponent) where
  theta : Set (PParabolic.Space n × ℝ)
  scale : ℝ
  threshold : ℝ
  isOpen : IsOpen theta
  isBounded : Bornology.IsBounded theta
  zero_mem_frontier : (0 : PParabolic.Space n × ℝ) ∈ frontier theta
  four_lt_scale : 4 < scale
  threshold_pos : 0 < threshold
  singular_scale : p.val < 2 → scale = 8
```

<a id="theorem-pparabolic-iscauchydirichletsolution-7c5dc1a0"></a>
### `PParabolic.IsCauchyDirichletSolution`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/API/CauchyDirichletSolution.lean`](../../PParabolic/Equation/API/CauchyDirichletSolution.lean#L38)

**Docstring**

A Cauchy–Dirichlet solution in the original source solution class.

For $`n\ge 2`$, a bounded open $`D\subset\mathbb R^n`$, an exponent $`p`$ with $`2n/(n+2)\lt p`$, and $`b\lt T`$, the predicate `IsCauchyDirichletSolution` for a continuous $`L^2(D)`$-valued path $`u`$, initial value $`u_0\in L^2(D)`$, and reaction $`g(x,t,r)`$ means that $`u(b)=u_0`$ in $`L^2(D)`$ and there exist profiles $`z\in L^p((b,T);W^{1,p}_0(D))`$ and $`d\in L^{p'}((b,T);(W^{1,p}_0(D))^*)`$, where $`p'=p/(p-1)`$, such that $`z(t)=u(t)`$ in value for almost every $`t`$, $`d`$ is the distributional time derivative of $`u`$, and for almost every $`t`$ and every $`\phi\in W^{1,p}_0(D)`$, $`d(t)(\phi)+\int_D|\nabla z(t)|^{p-2}\nabla z(t)\cdot\nabla\phi\,dx=\int_D g(x,t,u(t,x))\phi(x)\,dx`$.

```lean
def PParabolic.IsCauchyDirichletSolution :
    {n : ℕ} →
    2 ≤ n →
    (p : PParabolic.Exponent) →
    {D : Set (PParabolic.Space n)} →
    IsOpen D →
    Bornology.IsBounded D →
    PParabolic.IsEnergyExponent n p →
    {b T : ℝ} →
    b < T →
    ↥(PParabolic.FunctionSpaces.ValueLp D) →
    (PParabolic.Space n → ↑(PParabolic.FunctionSpaces.Evolution.Time b T) → ℝ → ℝ) →
    PParabolic.FunctionSpaces.Evolution.HPath D b T →
    Prop
```

<a id="theorem-pparabolic-ispparabolic-57793eb2"></a>
### `PParabolic.IsPParabolic`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Weak/OpenDomain.lean`](../../PParabolic/Equation/Weak/OpenDomain.lean#L52)

For $`p\gt 1`$ and $`U\subset\mathbb R^n\times\mathbb R`$, a real-valued spacetime function $`u`$ is $`p`$-parabolic on $`U`$ exactly when it is continuous there and has the following weak solution properties. The function $`u`$ and a single spatial vector field $`G`$ are almost everywhere strongly measurable on $`U`$. On each cylinder $`A\times(s,t)`$ with $`A`$ open, $`s\lt t`$, and compact closure contained in $`U`$, there is a Bochner $`L^p((s,t);W^{1,p}(A))`$ profile agreeing with $`u(\cdot,\tau)`$ almost everywhere on $`A`$ for almost every $`\tau\in(s,t)`$, both $`u`$ and $`G`$ are in $`L^p`$ on the cylinder, and $`G(\cdot,\tau)`$ is the weak spatial gradient of $`u(\cdot,\tau)`$ on $`A`$ for almost every $`\tau\in(s,t)`$. For every smooth spacetime function $`\varphi`$ with compact support contained in $`U`$,

```math
\int_U\bigl(-u\,\partial_t\varphi+|G|^{p-2}G\cdot\nabla_x\varphi\bigr)\,dx\,dt=0.
```

The Bochner integral is assigned zero for a nonintegrable integrand.

```lean
@[expose] def _root_.PParabolic.IsPParabolic {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) : Prop
```

<a id="theorem-pparabolic-isweakforcedsolution-e2bdee8c"></a>
### `PParabolic.IsWeakForcedSolution`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/API/WeakForcedSolution.lean`](../../PParabolic/Equation/API/WeakForcedSolution.lean#L21)

**Docstring**

The weak forced equation with the named energy exponent guard.

For $`n\ge 2`$, a bounded open $`D\subset\mathbb R^n`$, an exponent $`p`$ with $`2n/(n+2)\lt p`$, and real $`b,T`$, take a source $`f(x,t)`$ and given profiles $`z:(b,T)\to W^{1,p}(D)`$ and $`d:(b,T)\to(W^{1,p}_0(D))^*`$. The predicate `IsWeakForcedSolution` holds exactly when, for almost every $`t\in(b,T)`$ and every $`\phi\in W^{1,p}_0(D)`$, $`d(t)(\phi)+\int_D|\nabla z(t)|^{p-2}\nabla z(t)\cdot\nabla\phi\,dx=\int_D f(x,t)\phi(x)\,dx`$.

```lean
def PParabolic.IsWeakForcedSolution :
    {n : ℕ} →
    (hn : 2 ≤ n) →
    (p : PParabolic.Exponent) →
    {D : Set (PParabolic.Space n)} →
    (ho : IsOpen D) →
    (hb : Bornology.IsBounded D) →
    PParabolic.IsEnergyExponent n p →
    {b T : ℝ} →
    (PParabolic.Space n × ↑(PParabolic.FunctionSpaces.Evolution.Time b T) → ℝ) →
    (↑(PParabolic.FunctionSpaces.Evolution.Time b T) → ↥(PParabolic.Sobolev p ho)) →
    (↑(PParabolic.FunctionSpaces.Evolution.Time b T) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) →
    Prop
```

<a id="theorem-pparabolic-isweaksolution-0a16a29d"></a>
### `PParabolic.IsWeakSolution`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Weak/OpenDomain.lean`](../../PParabolic/Equation/Weak/OpenDomain.lean#L46)

Let $`p\gt1`$ and $`U\subseteq\mathbb R^n\times\mathbb R`$. A real-valued function $`u`$ is a weak solution of the evolutionary $`p`$-Laplace equation on $`U`$ if it is Lebesgue measurable up to a null set on $`U`$ and, for every cylinder $`Q=D\times(b,c)`$ with $`D`$ open, $`b\lt c`$ and $`\overline Q`$ compact and contained in $`U`$, there is a Bochner $`L^p((b,c);W^{1,p}(D))`$ profile whose value agrees with $`u(\cdot,t)`$ almost everywhere in $`D`$ for almost every $`t\in(b,c)`$. There must exist a single vector field $`G`$ on space–time, Lebesgue measurable up to a null set on $`U`$, such that $`u,G\in L^p(Q)`$ and $`G(\cdot,t)`$ is the spatial weak gradient of $`u(\cdot,t)`$ on $`D`$ for almost every $`t\in(b,c)`$, for each such $`Q`$. For this same $`G`$ and every smooth real test $`\varphi`$ on space–time with compact support contained in $`U`$, require

```math
\int_U \bigl(-u\,\partial_t\varphi + |G|^{p-2}G\cdot\nabla_x\varphi\bigr)\,dx\,dt = 0.
```

The flux is zero where $`G=0`$, and the integral uses the convention that it is zero for a nonintegrable integrand.

```lean
@[expose] def _root_.PParabolic.IsWeakSolution {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) : Prop
```

<a id="theorem-pparabolic-isweaksolutionwith-c0edb65c"></a>
### `PParabolic.IsWeakSolutionWith`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/API/ExplicitGradientWeakSolutions.lean`](../../PParabolic/Equation/API/ExplicitGradientWeakSolutions.lean#L36)

**Docstring**

Local energy with the weak equation for every smooth test.

For $`p\gt 1`$, a set $`U\subset\mathbb R^n\times\mathbb R`$, and fields $`u:U\to\mathbb R`$, $`G:U\to\mathbb R^n`$, the predicate `IsWeakSolutionWith` requires that $`u,G`$ are a.e.-strongly measurable with respect to Lebesgue measure restricted to $`U`$, and have local $`L^p`$ energy on every cylinder $`D'\times(a,b)`$ with $`a\lt b`$, where $`D'`$ is open with compact closure and $`\overline{D'}\times[a,b]\subset U`$; on each such cylinder, $`G(\cdot,t)`$ is the spatial weak gradient of $`u(\cdot,t)`$ for almost every $`t`$. It also requires $`\int_U[-u\,\partial_t\phi+|G|^{p-2}G\cdot\nabla_x\phi]\,dx\,dt=0`$ for every smooth compactly supported test $`\phi`$ with support contained in $`U`$.

```lean
def IsWeakSolutionWith {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : Prop
```

<a id="theorem-pparabolic-isweaksubsolution-406fd6ec"></a>
### `PParabolic.IsWeakSubsolution`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Weak/OpenDomain.lean`](../../PParabolic/Equation/Weak/OpenDomain.lean#L39)

Let $`p\gt1`$ and $`U\subseteq\mathbb R^n\times\mathbb R`$. A real-valued function $`u`$ is a weak subsolution of the evolutionary $`p`$-Laplace equation on $`U`$ if it is Lebesgue measurable up to a null set on $`U`$ and, for every cylinder $`Q=D\times(b,c)`$ with $`D`$ open, $`b\lt c`$ and $`\overline Q`$ compact and contained in $`U`$, there is a Bochner $`L^p((b,c);W^{1,p}(D))`$ profile whose value agrees with $`u(\cdot,t)`$ almost everywhere in $`D`$ for almost every $`t\in(b,c)`$. There must exist a single vector field $`G`$ on space–time, Lebesgue measurable up to a null set on $`U`$, such that $`u,G\in L^p(Q)`$ and $`G(\cdot,t)`$ is the spatial weak gradient of $`u(\cdot,t)`$ on $`D`$ for almost every $`t\in(b,c)`$, for each such $`Q`$. For this same $`G`$ and every nonnegative smooth real test $`\varphi`$ on space–time with compact support contained in $`U`$, require

```math
\int_U \bigl(-u\,\partial_t\varphi + |G|^{p-2}G\cdot\nabla_x\varphi\bigr)\,dx\,dt \le 0.
```

The flux is zero where $`G=0`$, and the integral uses the convention that it is zero for a nonintegrable integrand.

```lean
@[expose] def _root_.PParabolic.IsWeakSubsolution {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) : Prop
```

<a id="theorem-pparabolic-isweaksubsolutionwith-9e1fbf2d"></a>
### `PParabolic.IsWeakSubsolutionWith`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/API/ExplicitGradientWeakSolutions.lean`](../../PParabolic/Equation/API/ExplicitGradientWeakSolutions.lean#L29)

**Docstring**

Local energy with the subsolution inequality for every nonnegative smooth test.

For $`p\gt 1`$, a set $`U\subset\mathbb R^n\times\mathbb R`$, and fields $`u:U\to\mathbb R`$, $`G:U\to\mathbb R^n`$, the predicate `IsWeakSubsolutionWith` requires that $`u,G`$ are a.e.-strongly measurable with respect to Lebesgue measure restricted to $`U`$, and have local $`L^p`$ energy on every cylinder $`D'\times(a,b)`$ with $`a\lt b`$, where $`D'`$ is open with compact closure and $`\overline{D'}\times[a,b]\subset U`$; on each such cylinder, $`G(\cdot,t)`$ is the spatial weak gradient of $`u(\cdot,t)`$ for almost every $`t`$. It also requires $`\int_U[-u\,\partial_t\phi+|G|^{p-2}G\cdot\nabla_x\phi]\,dx\,dt\le 0`$ for every pointwise nonnegative smooth compactly supported test $`\phi`$ with support contained in $`U`$.

```lean
def IsWeakSubsolutionWith {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : Prop
```

<a id="theorem-pparabolic-isweaksupersolution-9bc3e4fa"></a>
### `PParabolic.IsWeakSupersolution`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Weak/OpenDomain.lean`](../../PParabolic/Equation/Weak/OpenDomain.lean#L32)

Let $`p\gt1`$ and $`U\subseteq\mathbb R^n\times\mathbb R`$. A real-valued function $`u`$ is a weak supersolution of the evolutionary $`p`$-Laplace equation on $`U`$ if it is Lebesgue measurable up to a null set on $`U`$ and, for every cylinder $`Q=D\times(b,c)`$ with $`D`$ open, $`b\lt c`$ and $`\overline Q`$ compact and contained in $`U`$, there is a Bochner $`L^p((b,c);W^{1,p}(D))`$ profile whose value agrees with $`u(\cdot,t)`$ almost everywhere in $`D`$ for almost every $`t\in(b,c)`$. There must exist a single vector field $`G`$ on space–time, Lebesgue measurable up to a null set on $`U`$, such that $`u,G\in L^p(Q)`$ and $`G(\cdot,t)`$ is the spatial weak gradient of $`u(\cdot,t)`$ on $`D`$ for almost every $`t\in(b,c)`$, for each such $`Q`$. For this same $`G`$ and every nonnegative smooth real test $`\varphi`$ on space–time with compact support contained in $`U`$, require

```math
\int_U \bigl(-u\,\partial_t\varphi + |G|^{p-2}G\cdot\nabla_x\varphi\bigr)\,dx\,dt \ge 0.
```

The flux is zero where $`G=0`$, and the integral uses the convention that it is zero for a nonintegrable integrand.

```lean
@[expose] def _root_.PParabolic.IsWeakSupersolution {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) : Prop
```

<a id="theorem-pparabolic-isweaksupersolutionwith-6d3108e2"></a>
### `PParabolic.IsWeakSupersolutionWith`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Weak/RawOpen.lean`](../../PParabolic/Equation/Weak/RawOpen.lean#L40)

**Docstring**

Literal supersolution sign on arbitrary open U.

Let $`p\gt1`$, $`U\subseteq\mathbb R^n\times\mathbb R`$, and let $`u`$ and $`g`$ be a scalar function and a vector field on space–time. A weak supersolution on $`U`$ with specified spatial gradient $`g`$ requires $`u`$ and $`g`$ to be Lebesgue measurable up to null sets on $`U`$. For every open $`D\subseteq\mathbb R^n`$ with compact closure and every $`a\lt b`$ with $`\overline D\times[a,b]\subseteq U`$, require $`u,g\in L^p(D\times(a,b))`$ and $`g(\cdot,t)=\nabla_x u(\cdot,t)`$ in the weak sense on $`D`$ for almost every $`t\in(a,b)`$. For every nonnegative smooth real test $`\varphi`$ on space–time with compact support contained in $`U`$, require

```math
\int_U \bigl(-u\,\partial_t\varphi+|g|^{p-2}g\cdot\nabla_x\varphi\bigr)\,dx\,dt \ge 0.
```

The flux is zero where $`g=0`$, and the integral uses the convention that it is zero for a nonintegrable integrand.

```lean
@[expose] def _root_.PParabolic.IsWeakSupersolutionWith {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : Prop
```

<a id="theorem-pparabolic-intrinsictestset-7ee8b008"></a>
### `PParabolic.intrinsicTestSet`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Scaling/IntrinsicGeometry.lean`](../../PParabolic/Equation/Scaling/IntrinsicGeometry.lean#L39)

Let $`p\gt1`$, and let the intrinsic data consist of a bounded open set $`\Theta\subseteq\mathbb R^n\times\mathbb R`$ with $`(0,0)\in\partial\Theta`$, a scale $`L\gt4`$ with $`L=8`$ if $`p\lt2`$, and a threshold $`C_*\gt0`$. For $`j\in\mathbb N`$ and $`q\gt0`$, set $`s_j=2^{-j}`$ and $`r_j=(q^{p-2}s_j)^{1/p}`$. The intrinsic test set is

```math
\Theta^c\cap\bigl(\overline{B_{r_j}(0)}\times[-4s_j,-2s_j]\bigr),
```

where the spatial ball is Euclidean.

```lean
@[expose] def _root_.PParabolic.intrinsicTestSet {n : ℕ} {p : PParabolic.Exponent} (T : PParabolic.IntrinsicData n p)
    (j : ℕ) (q : ℝ) (hq : 0 < q) : Set (PParabolic.Space n × ℝ)
```

<a id="theorem-pparabolic-intrinsictime-7d4a82d9"></a>
### `PParabolic.intrinsicTime`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Scaling/IntrinsicGeometry.lean`](../../PParabolic/Equation/Scaling/IntrinsicGeometry.lean#L34)

**Docstring**

The formula has its literal meaning also at j=0; source consumers use j≥1.

The intrinsic time scale at index $`j\in\mathbb N`$ is $`s_j=2^{-j}`$.

```lean
@[expose] def _root_.PParabolic.intrinsicTime (j : ℕ) : ℝ
```

<a id="theorem-pparabolic-spacetimecylinder-577af025"></a>
### `PParabolic.spaceTimeCylinder`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Equation/Weak/Basic/Definitions.lean`](../../PParabolic/Equation/Weak/Basic/Definitions.lean#L30)

**Docstring**

Physical open space-time cylinder, with spatial coordinates first.

For $`D\subseteq\mathbb R^n`$ and $`b,T\in\mathbb R`$, the space–time cylinder is $`D\times(b,T)=\{(x,t):x\in D,\ b\lt t\lt T\}`$.

```lean
def _root_.PParabolic.spaceTimeCylinder {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ) : Set (PParabolic.Space n × ℝ)
```
