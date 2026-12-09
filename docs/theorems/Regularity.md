# Regularity

[Main results](../THEOREMS.md) · [Catalogue by area](README.md) · [Package overview](../OVERVIEW.md)

## Theorems

<a id="theorem-pparabolic-ispparabolic-singular-smoothing-of-initial-trace-adf588ac"></a>
### `PParabolic.IsPParabolic.singular_smoothing_of_initial_trace`

**Audit status:** Comparator group: `RegularityRiesz`; included in the release axiom audit.

**Source:** [`PParabolic/Regularity/Singular/Smoothing/SingularSmoothingOfInitialTrace.lean`](../../PParabolic/Regularity/Singular/Smoothing/SingularSmoothingOfInitialTrace.lean#L30)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 4.4; the paper derives it from [\[DiB, Chapter VII, Lemma 5.1 and Remark 5.1\]](../REFERENCES.md#ref-dib). See also [\[BIV, Theorem 2.1\]](../REFERENCES.md#ref-biv) with integrability exponent 1 and [\[BIV, Corollary 2.1\]](../REFERENCES.md#ref-biv).

**Docstring**

Smoothing for an open-time p-parabolic solution with a specified left-limit slice.

Let $`n\ge2`$, $`2n/(n+1)\lt p\lt 2`$, and $`0\lt \theta\lt 1`$, and put $`\lambda=(n+1)p-2n`$. There is $`C=C(n,p,\theta)\gt 0`$ such that, for $`R,T\gt 0`$, on $`B_R(0)\times(t_0,t_0+T)`$, every continuous nonnegative weak $`p`$-parabolic solution $`z`$ with integrable initial datum $`z_0`$, approached in $`L^1(B_R)`$ as $`t\downarrow t_0`$, and pointwise terminal limits $`z_T(x)=\lim_{t\uparrow t_0+T}z(x,t)`$, satisfies

```math
z_T(x)\le C\left[T^{-n/\lambda}\left(\int_{B_R(0)}z_0\,dx\right)^{p/\lambda}
+\left(\frac{T}{R^p}\right)^{1/(2-p)}\right]\quad (x\in B_{\theta R}(0)).
```

```lean
theorem PParabolic.IsPParabolic.singular_smoothing_of_initial_trace
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hpHigh : p.val < 2)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (t₀ R T : ℝ) (_hR : 0 < R) (_hT : 0 < T)
        (z : PParabolic.Space n × ℝ → ℝ) (z₀ zT : PParabolic.Space n → ℝ),
        let D := PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) R
        let lam := PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val
        PParabolic.IsPParabolic p (PParabolic.spaceTimeCylinder D t₀ (t₀ + T)) z →
        (∀ y ∈ PParabolic.spaceTimeCylinder D t₀ (t₀ + T), 0 ≤ z y) →
        Integrable z₀ (volume.restrict D) →
        Tendsto (fun t => eLpNorm (fun x => z (x,t) - z₀ x) 1 (volume.restrict D))
          (𝓝[Ioo t₀ (t₀ + T)] t₀) (𝓝 0) →
        (∀ x ∈ D, Tendsto (fun t => z (x,t)) (𝓝[Ioo t₀ (t₀ + T)] (t₀ + T)) (𝓝 (zT x))) →
        ∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (θ * R),
          zT x ≤ C * (T ^ (-(n : ℝ) / lam) *
            (∫ y in D, z₀ y) ^ (p.val / lam) + (T / R ^ p.val) ^ (1 / (2 - p.val)))
```

<a id="theorem-pparabolic-isweakforcedsolution-continuous-closure-uniform-modulus-beefe2bb"></a>
### `PParabolic.IsWeakForcedSolution.continuous_closure_uniform_modulus`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Regularity/API/ForcedSolutionBoundaryModulus.lean`](../../PParabolic/Regularity/API/ForcedSolutionBoundaryModulus.lean#L19)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 3.6 (bounded-forcing continuity). The paper invokes [\[DiB86, Theorems 1 and 3\]](../REFERENCES.md#ref-dib86).

**Docstring**

Uniform continuity up to the closed cylinder boundary for bounded forced solutions.

Let $`n\ge2`$, $`p\gt 2`$, $`R_0\gt 0`$, and fix $`L,F,M\in\mathbb R`$. For every $`\varepsilon\gt 0`$ there is $`\delta\gt 0`$, depending only on these fixed parameters and $`\varepsilon`$, with the following property for every interval $`(b,T)`$ of length $`L`$. Suppose $`u`$ and its gradient $`G`$ lie in $`L^p(B_{R_0}\times(b,T))`$, with $`G(\cdot,t)`$ the weak gradient of $`u(\cdot,t)`$ for almost every $`t`$. Suppose also that $`f`$ is measurable with $`|f|\le F`$ almost everywhere, $`|u|\le M`$ almost everywhere, and $`u`$ satisfies the forced weak equation with right hand side $`f`$; suppose also that its $`L^2`$-continuous evolution path starts from zero, agrees with $`u`$ on almost every time slice, and has Sobolev profiles and a dual-valued time derivative satisfying the evolution equation $`u_t-\mathrm{div}(|\nabla u|^{p-2}\nabla u)=f`$ with Dirichlet profiles in $`W^{1,p}_0(B_{R_0})`$. Then $`u`$ has a representative $`V`$ continuous on $`\overline{B_{R_0}}\times[b,T]`$, equal to $`u`$ almost everywhere in the open cylinder, with

```math
|V(x,t)|\le\min\!\left\{c_{n,p}F^{1/(p-1)}
\bigl(R_0^{p/(p-1)}-|x|^{p/(p-1)}\bigr),\,F(t-b)\right\},
\quad c_{n,p}=\frac{(1/n)^{1/(p-1)}}{p/(p-1)}.
```

It vanishes on the lateral boundary and at $`t=b`$, the displayed upper envelope tends uniformly to zero near those parts of the boundary, and $`\mathrm{dist}(q,q')\lt \delta`$ implies $`|V(q)-V(q')|\lt \varepsilon`$ throughout the closed cylinder.

```lean
theorem PParabolic.IsWeakForcedSolution.continuous_closure_uniform_modulus
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R0 L F M : ℝ) (hR0 : 0 < R0) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ b T : ℝ, (hTL : T-b=L) → (hbt : b<T) →
    ∀ (u f : PParabolic.Space n×ℝ→ℝ) (G : PParabolic.Space n×ℝ→PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R0) b T u G →
      AEStronglyMeasurable f (volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T)) →
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T), |f z|≤F) →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R0×ˢIoo b T),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
          (volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T)) ∧
        Integrable (fun z=>f z*φ.val z)
          (volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T)) ∧
        (∫ z,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict
            (PParabolic.euclideanBall R0×ˢIoo b T))=
          ∫ z,f z*φ.val z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T)) →
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T), |u z|≤M) →
      (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R0) b T) →
      (a : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R0)
        (PParabolic.Analysis.isBounded_euclideanBall R0)) →
      (du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R0)
        (PParabolic.Analysis.isBounded_euclideanBall R0)) →
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R0)
        (PParabolic.Analysis.isBounded_euclideanBall R0) (PParabolic.Elliptic.LocalEnergy.Degenerate.two_lt_implies_energy_embedding hp)
        (fun x t _=>f (x,t.val)) P a du →
      P (PParabolic.FunctionSpaces.Evolution.initialTime hbt)=0 →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x=>u (x,t.val))=ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R0)]
          (P.interior t : PParabolic.Space n→ℝ)) →
      ∃ V : (closure (PParabolic.euclideanBall (n:=n) R0)×ˢIcc b T)→ℝ,
        Continuous V ∧
        (∀ q, |V q|≤min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1) (F*(q.1.2-b))) ∧
        (∀ q, q.1.1∉PParabolic.euclideanBall R0 ∨ q.1.2=b→V q=0) ∧
        (∀ ε' : ℝ, 0<ε'→∃ δx δt : ℝ, 0<δx∧0<δt∧
          ∀ q : closure (PParabolic.euclideanBall (n:=n) R0)×ˢIcc b T,
            ((∃ y,y∈frontier (PParabolic.euclideanBall (n:=n) R0)∧dist q.1.1 y<δx)∨
              q.1.2-b<δt)→
              |min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1) (F*(q.1.2-b))|<ε') ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T),
          ∀ hz : z∈PParabolic.euclideanBall R0×ˢIoo b T,
            V ⟨z,⟨subset_closure hz.1,⟨hz.2.1.le,hz.2.2.le⟩⟩⟩=u z) ∧
        ∀ q q' : closure (PParabolic.euclideanBall (n:=n) R0)×ˢIcc b T,
          dist q q'<δ→|V q-V q'|<ε
```

<a id="theorem-pparabolic-isweaksubsolution-power-caccioppoli-3a1511b8"></a>
### `PParabolic.IsWeakSubsolution.power_caccioppoli`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Regularity/API/PowerCaccioppoli.lean`](../../PParabolic/Regularity/API/PowerCaccioppoli.lean#L19)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Subsection 4.2 (degenerate local upper bound). The paper invokes [\[KP, Theorem 3.1(i)\]](../REFERENCES.md#ref-kp) for the upper bound.

**Docstring**

Uniform power Caccioppoli estimate for bounded local subsolutions above one.

For every $`n`$ and $`p\gt 2`$, there is $`C=C(n,p)\gt 0`$ such that the following holds. Let $`D\subset\mathbb R^n`$ be open, let $`v`$ be a local weak subsolution on $`D\times(b,T)`$ with spatial gradient $`g`$, and let $`U\Subset D`$ be open. If $`b\lt a\lt c\lt T`$, $`1\le v\le M`$ almost everywhere on the outer cylinder, $`\varepsilon\gt 0`$, and $`0\le\phi\le1`$ is smooth on $`\mathbb R^n\times(a,c)`$, supported spatially in $`U`$ at each time and identically zero on $`U`$ for some initial interval $`(a,\min\{c,d\})`$ with $`d\gt a`$, then

```math
\mathrm{ess\,sup}_{t\in(a,c)}\int_U v^{1+\varepsilon}\phi^p\,dx
+\int_{U\times(a,c)}v^{\varepsilon-1}|g|^p\phi^p\,dx\,dt
\le \frac{C(1+\varepsilon)^p}{\min\{1,\varepsilon\}^p}
\int_{U\times(a,c)}v^{p-1+\varepsilon}
\bigl(|\nabla_x\phi|^p+|\partial_t\phi|\bigr)\,dx\,dt.
```

```lean
theorem PParabolic.IsWeakSubsolution.power_caccioppoli (n : ℕ)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (b T : ℝ)
      (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen D → PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g →
      ∀ U : Set (PParabolic.Space n), IsOpen U → IsCompact (closure U) → closure U ⊆ D →
      ∀ a c : ℝ, b < a → a < c → c < T → ∀ M : ℝ,
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 1 ≤ v y ∧ v y ≤ M) →
      ∀ eps : ℝ, 0 < eps → ∀ phi : PParabolic.Space n × ℝ → ℝ,
      ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c) →
      (∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ phi y ∧ phi y ≤ 1) →
      (∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U) →
      (∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), phi (x,t) = 0) →
      essSup (fun t => ∫⁻ x in U, ENNReal.ofReal
        (v (x,t) ^ (1+eps) * phi (x,t) ^ p.val)) (volume.restrict (Ioo a c)) +
        (∫⁻ y, ENNReal.ofReal (v y ^ (eps-1) * ‖g y‖ ^ p.val * phi y ^ p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ≤
        ENNReal.ofReal (C * (1+eps) ^ p.val / (min 1 eps) ^ p.val) *
          ∫⁻ y, ENNReal.ofReal (v y ^ (p.val-1+eps) *
            (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖ ^ p.val + |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|))
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c
```

<a id="theorem-pparabolic-isweaksupersolutionwith-of-tendsto-ae-bounded-f97cb7ce"></a>
### `PParabolic.IsWeakSupersolutionWith.of_tendsto_ae_bounded`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Regularity/API/BoundedSupersolutionLimits.lean`](../../PParabolic/Regularity/API/BoundedSupersolutionLimits.lean#L20)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 3.6 (limit of the bounded approximations). The paper cites [\[KKP, Proposition 5.1\]](../REFERENCES.md#ref-kkp) for the limit and [\[KKP, proof of Theorem 5.3 and Corollary 5.7\]](../REFERENCES.md#ref-kkp) for convergence of the Riesz measures.

**Docstring**

A bounded almost-everywhere supersolution limit has a gradient, local convergence,
and Riesz measures with convergence on tests and on common compact supports.

Let $`n\ge1`$, $`p\gt 1`$, and $`U\subset\mathbb R^n\times\mathbb R`$ be open. Suppose $`v_j`$ are weak supersolutions on $`U`$ with gradients $`G_j`$, $`0\le v_j\le M`$ almost everywhere, and $`v_j\to u`$ almost everywhere. Then there is a gradient $`H`$ for which $`u`$ is a weak supersolution. On each compact $`K\subset U`$, $`H\in L^p`$, the $`G_j`$ are uniformly bounded in $`L^p`$, $`v_j\to u`$ in $`L^p`$, and $`G_j\to H`$ in $`L^1`$; a subsequence of gradients converges almost everywhere, while $`G_j\to H`$ and the fluxes $`A_p(G_j)\to A_p(H)`$ converge in measure, where $`A_p(\xi)=|\xi|^{p-2}\xi`$, and the latter fluxes converge in $`L^1`$. The fluxes $`A_p(G_j)`$ are uniformly bounded in $`L^{p'}(K)`$, where $`p'=p/(p-1)`$; the limit flux $`A_p(H)`$ belongs to $`L^{p'}(K)`$, and each $`A_p(G_j)`$ belongs to $`L^{p'}(K)`$. For every $`L^p(K)`$ vector field, all these pairings are integrable and their integrals converge; moreover, for each such $`K`$ there is $`C\ge0`$ such that for all $`L,\delta\gt 0`$ some $`c\gt 0`$ satisfies

```math
c\le (A_p(\xi)-A_p(\eta))\mathbin{\cdot}(\xi-\eta)
\quad\text{if }|\xi|,|\eta|\le L,\ |\xi-\eta|\ge\delta,
```

and, for $`0\lt \epsilon\lt 1`$,

```math
\left|\{z\in K:\|G_i(z)-G_j(z)\|\ge \delta\}\right|
\le C L^{-p}+\left|\{z\in K:|v_i(z)-v_j(z)|\ge \epsilon\}\right|+C\epsilon/c.
```

Finally, there are locally finite regular measures $`\mu,\nu_j`$ on $`U`$ such that, for every smooth compactly supported test $`\phi`$, the integral of the weak integrand for $`(u,H,\phi)`$ equals $`\int_U\phi\,d\mu`$, and the corresponding identity holds for each $`(v_j,G_j,\phi)`$ and $`\nu_j`$. The measures are regular and locally finite, and $`\nu_j`$ converge to $`\mu`$ when tested against every smooth compactly supported test. Moreover, for any compact $`K\subset U`$, if every $`\nu_j`$ is supported in $`K`$, then $`\mu`$ is also supported in $`K`$ and $`\nu_j(U)\to\mu(U)`$.

```lean
theorem PParabolic.IsWeakSupersolutionWith.of_tendsto_ae_bounded {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U) (M : ℝ)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (u : PParabolic.Space n × ℝ → ℝ)
    (_hv : ∀ j, PParabolic.IsWeakSupersolutionWith p U (v j) (G j))
    (_hb : ∀ j, ∀ᵐ z ∂volume.restrict U, 0 ≤ v j z ∧ v j z ≤ M)
    (_hlim : ∀ᵐ z ∂volume.restrict U, Tendsto (fun j => v j z) atTop (𝓝 (u z))) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    PParabolic.IsWeakSupersolutionWith p U u H ∧
    (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      MemLp H p.q (volume.restrict K) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ j, eLpNorm (G j) p.q (volume.restrict K) ≤ ENNReal.ofReal C) ∧
      Tendsto (fun j => eLpNorm (fun z => v j z-u z) p.q (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun z => G j z-H z) 1 (volume.restrict K)) atTop (𝓝 0) ∧
      (∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ᵐ z ∂volume.restrict K, Tendsto (fun j => G (σ j) z) atTop (𝓝 (H z))) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ L δ : ℝ, 0 < L → 0 < δ →
        ∃ c : ℝ, 0 < c ∧
        (∀ ξ η : PParabolic.HilbertVec n, ‖ξ‖ ≤ L → ‖η‖ ≤ L → δ ≤ ‖ξ-η‖ →
          c ≤ inner ℝ (PParabolic.Equation.pFlux p ξ-PParabolic.Equation.pFlux p η) (ξ-η)) ∧
        ∀ i j : ℕ, ∀ ε : ℝ, ε ∈ Ioo 0 1 →
          volume (K ∩ {z | δ ≤ ‖G i z-G j z‖}) ≤ ENNReal.ofReal (C/L^p.val) +
            volume (K ∩ {z | ε ≤ |v i z-v j z|}) + ENNReal.ofReal (C*ε/c)) ∧
      TendstoInMeasure (volume.restrict K) G atTop H ∧
      TendstoInMeasure (volume.restrict K) (fun j z => PParabolic.Equation.pFlux p (G j z)) atTop
        (fun z => PParabolic.Equation.pFlux p (H z)) ∧
      Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) 1
        (volume.restrict K)) atTop (𝓝 0) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ j, eLpNorm (fun z => PParabolic.Equation.pFlux p (G j z))
        (ENNReal.ofReal (p.val/(p.val-1))) (volume.restrict K) ≤ ENNReal.ofReal C) ∧
      MemLp (fun z => PParabolic.Equation.pFlux p (H z)) (ENNReal.ofReal (p.val/(p.val-1)))
        (volume.restrict K) ∧
      (∀ j, MemLp (fun z => PParabolic.Equation.pFlux p (G j z))
        (ENNReal.ofReal (p.val/(p.val-1))) (volume.restrict K)) ∧
      ∀ V : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, MemLp V p.q (volume.restrict K) →
        (∀ j, Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G j z)) (V z)) (volume.restrict K)) ∧
        Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (V z)) (volume.restrict K) ∧
        Tendsto (fun j => ∫ z in K, inner ℝ (PParabolic.Equation.pFlux p (G j z)) (V z)) atTop
          (𝓝 (∫ z in K, inner ℝ (PParabolic.Equation.pFlux p (H z)) (V z)))) ∧
    ∃ (μ : Measure U) (ν : ℕ → Measure U),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ) (volume.restrict U) ∧
        Integrable (fun z : U => φ.val z.val) μ ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ z ∂volume.restrict U) = ∫ z : U, φ.val z.val ∂μ) ∧
      (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ) (volume.restrict U) ∧
        Integrable (fun z : U => φ.val z.val) (ν j) ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ z ∂volume.restrict U) =
          ∫ z : U, φ.val z.val ∂ν j) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Tendsto (fun j => ∫ z : U, φ.val z.val ∂ν j) atTop (𝓝 (∫ z : U, φ.val z.val ∂μ))) ∧
      (∀ K : Set U, IsCompact K →
        (∀ j, ν j (Kᶜ) = 0) → μ (Kᶜ) = 0 ∧
        Tendsto (fun j => ν j Set.univ) atTop (𝓝 (μ Set.univ)))
```

<a id="theorem-pparabolic-continuous-representative-eq-hpath-every-slice-d9bd6bcd"></a>
### `PParabolic.continuous_representative_eq_hpath_every_slice`

**Audit status:** Comparator group: `Representatives`; included in the release axiom audit.

**Source:** [`PParabolic/Regularity/Continuity/Representatives/ContinuousRepresentativeEqHilbertPathEverySlice.lean`](../../PParabolic/Regularity/Continuity/Representatives/ContinuousRepresentativeEqHilbertPathEverySlice.lean#L23)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 5.7 (agreement of the continuous representative of the homogeneous comparison solution with its energy path at every slice). The paper uses [\[DiB86, Theorem 1\]](../REFERENCES.md#ref-dib86) for interior continuity of the comparison solution.

**Docstring**

B1 helper: identify every interior slice of the original L2 energy path.

Let $`D\subset\mathbb R^n`$ be bounded and open, $`b\lt T`$, and let $`V`$ be continuous on $`D\times(b,T)`$ with $`|V|\le M`$ there for some $`M\ge0`$. If an $`L^2(D)`$-continuous evolution path agrees almost everywhere in space with $`V(\cdot,t)`$ for almost every $`t\in(b,T)`$, then this agreement holds almost everywhere in space for every $`t\in(b,T)`$.

```lean
theorem PParabolic.continuous_representative_eq_hpath_every_slice
    {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hbD : Bornology.IsBounded D) (b T : ℝ) (hbt : b < T)
    (V : PParabolic.Space n × ℝ → ℝ)
    (hV : ContinuousOn V (PParabolic.spaceTimeCylinder D b T))
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ z ∈ PParabolic.spaceTimeCylinder D b T, |V z| ≤ M)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (u.interior t : PParabolic.Space n → ℝ)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (u.interior t : PParabolic.Space n → ℝ)
```

<a id="theorem-pparabolic-continuous-representative-eq-l1-path-every-slice-97e042f9"></a>
### `PParabolic.continuous_representative_eq_l1_path_every_slice`

**Audit status:** Comparator group: `Representatives`; included in the release axiom audit.

**Source:** [`PParabolic/Regularity/Continuity/Representatives/ContinuousRepresentativeEqL1PathEverySlice.lean`](../../PParabolic/Regularity/Continuity/Representatives/ContinuousRepresentativeEqL1PathEverySlice.lean#L23)

**Reference:** Used in the Lean proof of [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 5.8 (agreement of the continuous representative with the L¹ path at every slice). The representative comes from interior continuity for bounded forcing, [\[DiB86, Theorem 1\]](../REFERENCES.md#ref-dib86) (p > 2), cited in the proof of [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 3.6. The paper obtains time continuity in L² from [\[Lions\]](../REFERENCES.md#ref-lions) and [\[Showalter, Proposition III.1.2\]](../REFERENCES.md#ref-showalter).

**Docstring**

B1 helper: identify the scalar representative with every supplied L1 slice.

Let $`b\lt T`$, let $`V`$ be continuous on $`\mathbb R^n\times(b,T)`$, and let $`Q:[b,T)\to L^1(\mathbb R^n)`$ be continuous. If $`V(\cdot,t)=Q(t)`$ almost everywhere in space for almost every $`t\in(b,T)`$, then this equality holds almost everywhere in space for every $`t\in(b,T)`$.

```lean
theorem PParabolic.continuous_representative_eq_l1_path_every_slice
    {n : ℕ} (b T : ℝ) (hbt : b < T)
    (V : PParabolic.Space n × ℝ → ℝ)
    (hV : ContinuousOn V (PParabolic.spaceTimeCylinder univ b T))
    (Q : C(Ico b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n))))
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[volume]
        (Q ⟨t.val,t.property.1.le,t.property.2⟩ : PParabolic.Space n → ℝ)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      (fun x => V (x,t.val)) =ᵐ[volume]
        (Q ⟨t.val,t.property.1.le,t.property.2⟩ : PParabolic.Space n → ℝ)
```

<a id="theorem-pparabolic-exists-continuous-ball-evolution-representative-ioc-2401b1f4"></a>
### `PParabolic.exists_continuous_ball_evolution_representative_Ioc`

**Audit status:** Comparator group: `Representatives`; included in the release axiom audit.

**Source:** [`PParabolic/Regularity/Continuity/Representatives/ExistsContinuousBallEvolutionRepresentativeIoc.lean`](../../PParabolic/Regularity/Continuity/Representatives/ExistsContinuousBallEvolutionRepresentativeIoc.lean#L22)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 4.5 (continuous representative in the companion proof). The paper derives the lower bound from [\[BIV, Theorems 2.2 and 2.4\]](../REFERENCES.md#ref-biv).

**Docstring**

A positive-time representative including the final slice.

Let $`n\ge2`$, $`2n/(n+1)\lt p\lt2`$, and $`R,T\gt0`$. Suppose $`u`$ is a Cauchy–Dirichlet solution (zero lateral values and forcing $`0`$) on $`B_R(0)\times(0,T)`$ in the sense of `IsCauchyDirichletSolution`, with initial value $`u_0\in L^2(B_R(0))`$ satisfying $`0\le u_0\le M`$ almost everywhere for some $`M\in\mathbb R`$. Then there is a function $`U`$ continuous on $`B_R(0)\times(0,T]`$ such that, for every $`t\in(0,T]`$, $`U(\cdot,t)`$ agrees almost everywhere on $`B_R(0)`$ with the solution slice $`u(t)`$.

```lean
theorem PParabolic.exists_continuous_ball_evolution_representative_Ioc
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T)
    (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R))
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) 0 T)
    (hsol : PParabolic.IsCauchyDirichletSolution hn p
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
      hT u0 (fun _ _ _ => 0) u)
    (M : ℝ)
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      0 ≤ u0 x ∧ u0 x ≤ M) :
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn U (PParabolic.euclideanBall R ×ˢ Ioc 0 T) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val →
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (u t : PParabolic.Space n → ℝ)
```

<a id="theorem-pparabolic-exists-continuous-forced-global-representative-a001467d"></a>
### `PParabolic.exists_continuous_forced_global_representative`

**Audit status:** Comparator group: `Representatives`; included in the release axiom audit.

**Source:** [`PParabolic/Regularity/Continuity/Representatives/ExistsContinuousForcedGlobalRepresentative.lean`](../../PParabolic/Regularity/Continuity/Representatives/ExistsContinuousForcedGlobalRepresentative.lean#L23)

**Reference:** [\[DiB86, Theorem 1\]](../REFERENCES.md#ref-dib86) (interior continuity for bounded forcing, p > 2), invoked in the proof of [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 3.6. This supplies the representative for the vanishing argument in [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 5.9.

**Docstring**

B1 helper: gluing in space and time produces global scalar continuity.

Let $`n\ge2`$ and $`p\gt 2`$. Suppose $`U,f,G`$ satisfy the local energy condition and the forced weak equation on $`\mathbb R^n\times(a,b)`$ for every finite interval $`a\lt b`$, with $`f\in L^\infty`$ on each such cylinder and $`|U|\le M`$ almost everywhere globally for some $`M\ge0`$. Then there is a globally continuous $`V:\mathbb R^n\times\mathbb R\to\mathbb R`$ equal to $`U`$ almost everywhere and satisfying $`|V|\le M`$ everywhere.

```lean
theorem PParabolic.exists_continuous_forced_global_representative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (U f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hlocal : ∀ a b : ℝ, a < b →
      PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p univ a b U G)
    (heq : ∀ a b : ℝ, a < b →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p univ a b U f G)
    (hf : ∀ a b : ℝ, MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a b))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ᵐ z ∂volume, |U z| ≤ M) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      Continuous V ∧ V =ᵐ[volume] U ∧ (∀ z, |V z| ≤ M)
```

<a id="theorem-pparabolic-exists-continuous-forced-slab-representative-a50e250d"></a>
### `PParabolic.exists_continuous_forced_slab_representative`

**Audit status:** Comparator group: `Representatives`; included in the release axiom audit.

**Source:** [`PParabolic/Regularity/Continuity/Representatives/ExistsContinuousForcedSlabRepresentative.lean`](../../PParabolic/Regularity/Continuity/Representatives/ExistsContinuousForcedSlabRepresentative.lean#L23)

**Reference:** [\[DiB86, Theorem 1\]](../REFERENCES.md#ref-dib86) (interior continuity for bounded forcing, p > 2), invoked in the proof of [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 3.6. The slab representative supports the continuity arguments in [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Subsubsection 5.1.3.

**Docstring**

B1 helper: one representative on an entire open whole-space slab.

Let $`n\ge2`$, $`p\gt 2`$, $`b\lt T`$, and $`M\ge0`$. Suppose $`U,f,G`$ have finite local energy on $`\mathbb R^n\times(b,T)`$, satisfy the forced weak equation there, $`f\in L^\infty`$ on that cylinder, and $`|U|\le M`$ almost everywhere. Then there is $`V`$, continuous on $`\mathbb R^n\times(b,T)`$, equal to $`U`$ almost everywhere there and satisfying $`|V|\le M`$ at every point of the open slab.

```lean
theorem PParabolic.exists_continuous_forced_slab_representative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (b T M : ℝ) (hbt : b < T) (hM : 0 ≤ M)
    (U f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hlocal : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p univ b T U G)
    (heq : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p univ b T U f G)
    (hf : MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b T))
    (hbound : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b T, |U z| ≤ M) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V (PParabolic.spaceTimeCylinder univ b T) ∧
      V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b T] U ∧
      (∀ z ∈ PParabolic.spaceTimeCylinder univ b T, |V z| ≤ M)
```

<a id="theorem-pparabolic-exists-forced-waiting-representative-d734522f"></a>
### `PParabolic.exists_forced_waiting_representative`

**Audit status:** Comparator group: `Representatives`; included in the release axiom audit.

**Source:** [`PParabolic/Regularity/Continuity/ShortTime/ExistsForcedWaitingRepresentative.lean`](../../PParabolic/Regularity/Continuity/ShortTime/ExistsForcedWaitingRepresentative.lean#L23)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 5.9, with the continuous representative constructed in the statement. That continuity comes from interior continuity for bounded forcing, [\[DiB86, Theorem 1\]](../REFERENCES.md#ref-dib86) (p > 2), cited in the proof of [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 3.6, where the paper applies it to the bounded approximations.

**Docstring**

lem:forced-waiting, interpreted on the continuous representative it constructs.

Let $`n\ge2`$ and $`p\gt 2`$. There are $`C,\varepsilon_0\gt 0`$, depending only on $`n,p`$, such that for $`0\lt \varepsilon\le\varepsilon_0`$ the following holds. Suppose $`U,f,G`$ have local energy and satisfy the forced weak equation on every finite time interval over $`\mathbb R^n`$; $`f\in L^\infty(\mathbb R^n\times\mathbb R)`$ is nonnegative and vanishes almost everywhere outside a compact set; $`0\le U\le M`$ almost everywhere; and $`U=0`$ almost everywhere before some time $`\tau`$. If, for every $`R\gt 0`$ and $`j\in\mathbb Z`$,

```math
\int_{B_R(0)\times[-4\cdot2^{-j},-2\cdot2^{-j}]}f\,dx\,dt
\le\varepsilon R^\nu(2^{-j})^{-1/(p-2)},\qquad
\nu=n+\frac{p}{p-2},
```

then $`U`$ has a globally continuous representative $`V`$, equal almost everywhere to $`U`$, with $`V\ge0`$, $`V(0,t)=0`$ for every $`t\lt 0`$, and, for every $`t\lt 0`$,

```math
\sup_{r\gt 0}r^{-\nu}\int_{B_r(0)}V(x,t)\,dx\le C\varepsilon(-t)^{-1/(p-2)}.
```

Finally, for every $`\sigma\lt 0`$, if $`f=0`$ almost everywhere for $`t\ge\sigma`$, then $`V(0,0)=0`$.

```lean
theorem PParabolic.exists_forced_waiting_representative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∀ (U f : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ a b : ℝ, a < b →
        PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p univ a b U G) →
      (∀ a b : ℝ, a < b →
        PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p univ a b U f G) →
      MemLp f ⊤ (volume : Measure (PParabolic.Space n × ℝ)) →
      (∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧
        ∀ᵐ z ∂volume, z ∉ K → f z = 0) →
      (∀ᵐ z ∂volume, 0 ≤ f z) →
      (∃ M : ℝ, ∀ᵐ z ∂volume, 0 ≤ U z ∧ U z ≤ M) →
      (∀ R : ℝ, 0 < R → ∀ j : ℤ,
        (∫ z, f z ∂((volume.restrict (PParabolic.euclideanBall R)).prod
          (volume.restrict (Icc (-4*(2:ℝ)^(-(j:ℝ))) (-2*(2:ℝ)^(-(j:ℝ))))))) ≤
          ε*R^((n:ℝ)+p.val/(p.val-2))*((2:ℝ)^(-(j:ℝ)))^(-(1/(p.val-2)))) →
      (∃ τ : ℝ, U =ᵐ[volume.restrict (univ ×ˢ Iio τ)] (fun _ => 0)) →
      ∃ V : PParabolic.Space n × ℝ → ℝ,
        Continuous V ∧ V =ᵐ[volume] U ∧ (∀ z, 0 ≤ V z) ∧
        (∀ t : ℝ, t < 0 →
          let A := Set.range (fun r : {r : ℝ // 0 < r} =>
            r.val^(-((n:ℝ)+p.val/(p.val-2))) *
              ∫ x in PParabolic.euclideanBall r.val, V (x,t))
          BddAbove A ∧ sSup A ≤ C*ε*(-t)^(-(1/(p.val-2)))) ∧
        (∀ t : ℝ, t < 0 → V (0,t) = 0) ∧
        (∀ τ : ℝ, τ < 0 →
          f =ᵐ[volume.restrict (univ ×ˢ Ici τ)] (fun _ => 0) → V (0,0) = 0)
```

<a id="theorem-pparabolic-exists-plateau-loss-2cbdfd34"></a>
### `PParabolic.exists_plateau_loss`

**Audit status:** Comparator group: `Plateau`; included in the release axiom audit.

**Source:** [`PParabolic/Regularity/Degenerate/Plateau/ExistsPlateauLoss.lean`](../../PParabolic/Regularity/Degenerate/Plateau/ExistsPlateauLoss.lean#L27)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 4.6(ii).

**Docstring**

The singular source clause uses every exponent in (1,2), with a closed
inner ball and the canonical lower representative at every interior time.

Let $`n\ge2`$ and $`1\lt p\lt 2`$. There is $`C=C(n,p)\gt 0`$ such that for every center $`x_0`$, $`R,b\gt 0`$, and $`s\lt S`$, a bounded nonnegative weak supersolution $`v`$ on $`B_R(x_0)\times(s,S)`$ whose initial trace is at least $`b`$ satisfies

```math
b-C\left(\frac{t-s}{R^p}\right)^{1/(2-p)}
\le \mathrm{ess\,liminf}_{\mathrm{loc}}v(x,t)
```

at every point $`(x,t)`$ in that cylinder with $`|x-x_0|\le R/2`$.

```lean
theorem exists_plateau_loss {n : ℕ} (_hn : 2 ≤ n)
    (p : Exponent) (_hp : p.val < 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x0 : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
      ∀ v : Space n × ℝ → ℝ,
      IsWeakSupersolution p
        (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v →
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict
        (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S),
        0 ≤ v y ∧ v y ≤ M) →
      HasInitialTraceAtLeast x0 R b s S v →
      ∀ z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
        spatialLength (z.val.1-x0) ≤ R/2 →
        ((b-C*((z.val.2-s)/R^p.val)^(1/(2-p.val)) : ℝ) : EReal) ≤
          essLiminf (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z
```

<a id="theorem-pparabolic-exists-plateau-loss-of-energy-trace-cabf1505"></a>
### `PParabolic.exists_plateau_loss_of_energy_trace`

**Audit status:** Comparator group: `Plateau`; included in the release axiom audit.

**Source:** [`PParabolic/Regularity/Degenerate/Plateau/ExistsPlateauLossOfEnergyTrace.lean`](../../PParabolic/Regularity/Degenerate/Plateau/ExistsPlateauLossOfEnergyTrace.lean#L29)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 4.6(ii), energy-trace case.

**Docstring**

Source (manuscript, `suff:persistence`).

Let $`n\ge2`$ and $`1\lt p\lt2`$. There is $`C=C(n,p)\gt0`$ such that for every center $`x_0`$, $`R,b\gt0`$, and $`s\lt S`$, a bounded nonnegative weak supersolution $`v`$ with gradient $`G`$ on $`B_R(x_0)\times(s,S)`$ satisfies

```math
b-C\left(\frac{t-s}{R^p}\right)^{1/(2-p)}\le \mathrm{ess\,liminf}_{\mathrm{loc}}v(x,t)
```

at every point $`(x,t)`$ in that cylinder with $`|x-x_0|\le R/2`$, provided the translated pair $`v(x_0+\cdot,\cdot),G(x_0+\cdot,\cdot)`$ has local source-energy paths on all smaller balls and there is one full-measure set $`A`$ of times such that, for every $`0\lt r\lt R`$,

```math
\left\|(b-v(x_0+\cdot,t))_+\right\|_{L^2(B_r(0))}\longrightarrow0
```

as $`t\downarrow s`$ through $`A`$.

```lean
theorem exists_plateau_loss_of_energy_trace {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (_hp : p.val < 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x0 : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
      ∀ (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      IsWeakSupersolutionWith p
        (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v G →
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict
        (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S),
        0 ≤ v y ∧ v y ≤ M) →
      Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S
        (fun y => v (x0+y.1,y.2)) (fun y => G (x0+y.1,y.2)) →
      -- Deficit-trace premise (manuscript, `suff:persistence`).
      Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S (fun y => v (x0+y.1,y.2)) →
      ∀ z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
        spatialLength (z.val.1-x0) ≤ R/2 →
        ((b-C*((z.val.2-s)/R^p.val)^(1/(2-p.val)) : ℝ) : EReal) ≤
          essLiminf (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z
```

<a id="theorem-pparabolic-exists-plateau-persistence-335a5b7b"></a>
### `PParabolic.exists_plateau_persistence`

**Audit status:** Comparator group: `Plateau`; included in the release axiom audit.

**Source:** [`PParabolic/Regularity/Degenerate/Plateau/ExistsPlateauPersistence.lean`](../../PParabolic/Regularity/Degenerate/Plateau/ExistsPlateauPersistence.lean#L29)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 4.6(i), for bounded weak supersolutions. The clause for superparabolic functions is [arXiv:2610.26466v1](https://arxiv.org/abs/2610.26466v1), Lemma 4.4(i).

**Docstring**

The two degenerate clauses share the same dimensional intrinsic constant.
The bounded-weak clause (manuscript, `lem:persistence`) uses its canonical
representative; the comparison clause (the superparabolic clause of
arXiv:2610.26466v1, `lem:persistence`) allows +infinity and has no height bound.

Let $`n\ge2`$. For each $`p\gt 2`$ there is $`\kappa=\kappa(n,p)\gt 0`$ with both conclusions below. A bounded nonnegative weak supersolution on $`B_R(x_0)\times(s,S)`$ whose initial trace is at least $`b\gt 0`$ satisfies $`\mathrm{ess\,liminf}_{\mathrm{loc}}v(x,t)\ge b`$ whenever $`|x-x_0|\lt R/2`$ and $`t\lt s+\kappa b^{2-p}R^p`$. Also, a nonnegative extended-real-valued superparabolic function on that cylinder whose truncation $`\min\{v,b\}`$ has initial trace at least $`b`$ in the sense of `HasInitialTraceAtLeast` satisfies $`v(x,t)\ge b`$ at every such point, with no upper bound assumed on $`v`$.

```lean
theorem exists_plateau_persistence {n : ℕ} (_hn : 2 ≤ n)
    (p : Exponent) (_hp : 2 < p.val) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ (x0 : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
        ∀ v : Space n × ℝ → ℝ,
        IsWeakSupersolution p
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v →
        (∃ M : ℝ, ∀ᵐ y ∂volume.restrict
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S),
          0 ≤ v y ∧ v y ≤ M) →
        HasInitialTraceAtLeast x0 R b s S v →
        ∀ z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
          spatialLength (z.val.1-x0) < R/2 →
          z.val.2 < s+κ*b^(2-p.val)*R^p.val →
          (b : EReal) ≤ essLiminf
            (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z) ∧
      (∀ (x0 : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
        ∀ v : Space n × ℝ → EReal,
        IsSuperparabolic p
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v →
        (∀ y ∈ spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
          0 ≤ v y) →
        HasComparisonInitialTraceAtLeast x0 R b s S v →
        ∀ z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
          spatialLength (z.val.1-x0) < R/2 →
          z.val.2 < s+κ*b^(2-p.val)*R^p.val → (b : EReal) ≤ v z.val)
```

<a id="theorem-pparabolic-exists-plateau-persistence-of-energy-trace-eb531a67"></a>
### `PParabolic.exists_plateau_persistence_of_energy_trace`

**Audit status:** Comparator group: `Plateau`; included in the release axiom audit.

**Source:** [`PParabolic/Regularity/Degenerate/Plateau/ExistsPlateauPersistenceOfEnergyTrace.lean`](../../PParabolic/Regularity/Degenerate/Plateau/ExistsPlateauPersistenceOfEnergyTrace.lean#L32)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 4.6(i), energy-trace case.

**Docstring**

The persistence estimate in the explicitly stated energy class, with a
centre and raw initial traces (manuscript, `suff:persistence`). The general
persistence lemma (manuscript, `lem:persistence`) also covers bounded weak
supersolutions with an L² or almost-everywhere initial trace.

Let $`n\ge2`$. For each $`p\gt2`$ there is $`\kappa=\kappa(n,p)\gt0`$ such that a bounded nonnegative weak supersolution $`v`$ with gradient $`G`$ on $`B_R(x_0)\times(s,S)`$ satisfies

```math
\mathrm{ess\,liminf}_{\mathrm{loc}}v(x,t)\ge b
```

whenever $`|x-x_0|\lt R/2`$ and $`t\lt s+\kappa b^{2-p}R^p`$, provided $`b,R\gt0`$, $`s\lt S`$, the translated pair $`v(x_0+\cdot,\cdot),G(x_0+\cdot,\cdot)`$ has local source-energy paths on every smaller ball, and there is one full-measure set $`A`$ of times such that, for every $`0\lt r\lt R`$,

```math
\left\|(b-v(x_0+\cdot,t))_+\right\|_{L^2(B_r(0))}\longrightarrow0
```

as $`t\downarrow s`$ through $`A`$.

```lean
theorem exists_plateau_persistence_of_energy_trace {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (_hp : 2 < p.val) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (x0 : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
      ∀ (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      IsWeakSupersolutionWith p
        (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v G →
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict
        (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S),
        0 ≤ v y ∧ v y ≤ M) →
      Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S
        (fun y => v (x0+y.1,y.2)) (fun y => G (x0+y.1,y.2)) →
      -- Deficit-trace premise (manuscript, `suff:persistence`).
      Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S (fun y => v (x0+y.1,y.2)) →
      ∀ z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
        spatialLength (z.val.1-x0) < R/2 →
        z.val.2 < s+κ*b^(2-p.val)*R^p.val →
        (b : EReal) ≤ essLiminf
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z
```

<a id="theorem-pparabolic-exists-short-time-growth-bound-of-energy-9d0eada1"></a>
### `PParabolic.exists_short_time_growth_bound_of_energy`

**Audit status:** Comparator group: `Representatives`; included in the release axiom audit.

**Source:** [`PParabolic/Regularity/Continuity/ShortTime/ExistsShortTimeGrowthBoundOfEnergy.lean`](../../PParabolic/Regularity/Continuity/ShortTime/ExistsShortTimeGrowthBoundOfEnergy.lean#L23)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 5.8, with a continuous L¹ path supplied as a hypothesis; the paper derives time continuity in L² from [\[Lions\]](../REFERENCES.md#ref-lions) and [\[Showalter, Proposition III.1.2\]](../REFERENCES.md#ref-showalter). The Lean proof uses interior continuity for bounded forcing from [\[DiB86, Theorem 1\]](../REFERENCES.md#ref-dib86), cited in the proof of [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 3.6.

**Docstring**

lem:growth, stated on the supplied finite-mass continuous L1 path.

Let $`n\ge2`$ and $`p\gt 2`$. There are $`c_0,C_0\gt 0`$, depending only on $`n,p`$, with the following property. For $`T\gt 0`$, suppose $`U`$ and its gradient $`G`$ have $`p`$-energy on every ball cylinder $`B_R(0)\times(b,b+T)`$ and satisfy the forced equation with right-hand side $`f`$ on $`\mathbb R^n\times(b,b+T)`$. Assume $`f\in L^\infty`$ on this cylinder, $`f\ge0`$ almost everywhere, and $`f`$ vanishes almost everywhere outside a compact space-time set, and there is $`M\in\mathbb R`$ with $`0\le U\le M`$ almost everywhere. Let $`Q:[b,b+T)\to L^1(\mathbb R^n)`$ be continuous and agree almost everywhere with $`U(\cdot,t)`$ for every $`t\in(b,b+T)`$; put $`\nu=n+p/(p-2)`$,

```math
N_0=\left\{r^{-\nu}\int_{B_r(0)}Q(b)(x)\,dx:r\gt 0\right\},\quad
F_I=\left\{r^{-\nu}\int_{B_r(0)\times(b,b+T)}f\,dx\,dt:r\gt 0\right\},\quad
B=\sup N_0+\sup F_I.
```

If $`N_0,F_I`$ are bounded above and $`TB^{p-2}\le c_0`$, then for every $`t\in(b,b+T)`$ the set $`A_t=\{r^{-\nu}\int_{B_r(0)}Q(t)(x)\,dx:r\gt 0\}`$ is bounded above, every element of $`A_t`$ is at most $`C_0B`$, and $`\sup_{t\in(b,b+T)}\sup A_t\le C_0B`$.

```lean
theorem PParabolic.exists_short_time_growth_bound_of_energy
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
    ∀ (b T : ℝ) (hT : 0 < T)
      (U f : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ R : ℝ, 0 < R → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b (b+T) U G) →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p univ b (b+T) U f G →
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b (b+T)) →
      (∃ Kf : Set (PParabolic.Space n × ℝ), IsCompact Kf ∧
        ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b (b+T),
          y ∉ Kf → f y = 0) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b (b+T), 0 ≤ f y) →
      (∃ M : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b (b+T),
        0 ≤ U y ∧ U y ≤ M) →
    ∀ (Q : C(Ico b (b+T), Lp ℝ 1 (volume : Measure (PParabolic.Space n)))),
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time b (b+T),
        (Q ⟨t.val,t.property.1.le,t.property.2⟩ : PParabolic.Space n → ℝ) =ᵐ[volume]
          (fun x => U (x,t.val))) →
      let ν := (n:ℝ)+p.val/(p.val-2)
      let N₀ := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val^(-ν) * ∫ x in PParabolic.euclideanBall r.val, Q ⟨b,le_rfl,by linarith⟩ x)
      let FI := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val^(-ν) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          (PParabolic.euclideanBall r.val) b (b+T))
      BddAbove N₀ → BddAbove FI →
      let B := sSup N₀+sSup FI
      T*B^(p.val-2) ≤ c₀ →
      let A := fun t : PParabolic.FunctionSpaces.Evolution.Time b (b+T) =>
        Set.range (fun r : {r : ℝ // 0 < r} => r.val^(-ν) *
          ∫ x in PParabolic.euclideanBall r.val, Q ⟨t.val,t.property.1.le,t.property.2⟩ x)
      (∀ t, BddAbove (A t)) ∧
      BddAbove (Set.range (fun t => sSup (A t))) ∧
      (∀ t r, r ∈ A t → r ≤ C₀*B) ∧
      sSup (Set.range (fun t => sSup (A t))) ≤ C₀*B
```

<a id="theorem-pparabolic-exists-singular-lower-bound-843b2e83"></a>
### `PParabolic.exists_singular_lower_bound`

**Audit status:** Comparator group: `Representatives`; included in the release axiom audit.

**Source:** [`PParabolic/Regularity/Singular/LowerBounds/ExistsSingularLowerBound.lean`](../../PParabolic/Regularity/Singular/LowerBounds/ExistsSingularLowerBound.lean#L22)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 4.5. The paper derives the lower bound from [\[BIV, Theorems 2.2 and 2.4\]](../REFERENCES.md#ref-biv).

**Docstring**

Pointwise singular lower estimate through the closed critical-time endpoint.

Let $`n\ge2`$ and $`2n/(n+1)\lt p\lt 2`$. There are $`c_*,c\gt 0`$, depending only on $`n,p`$, such that for $`R,T\gt 0`$, a zero-Dirichlet solution on $`B_{6R}(0)\times(0,T)`$ with initial value $`u_0\in L^2(B_{6R}(0))`$ satisfying $`0\le u_0\le M`$ almost everywhere for some $`M\in\mathbb R`$ and vanishing almost everywhere outside $`B_R(0)`$, and with $`m=\int_{B_R(0)}u_0\,dx\gt 0`$, has a representative $`U`$ continuous on $`B_{6R}(0)\times(0,T]`$ agreeing with every positive-time solution slice almost everywhere. For every $`0\lt t\le T`$ with

```math
t\le c_*R^{p-n(2-p)}m^{2-p},
```

it satisfies

```math
c\left(\frac{t}{R^p}\right)^{1/(2-p)}\le U(x,t)\quad(x\in B_R(0)).
```

```lean
theorem PParabolic.exists_singular_lower_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    ∃ cStar c : ℝ, 0 < cStar ∧ 0 < c ∧
    ∀ (R T M : ℝ) (hR : 0 < R) (hT : 0 < T)
      (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6*R)))
      (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (6*R)) 0 T),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)),
        0 ≤ u0 x ∧ u0 x ≤ M) →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)),
        x ∉ PParabolic.euclideanBall R → u0 x = 0) →
      PParabolic.IsCauchyDirichletSolution hn p
        (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))
        (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
        hT u0 (fun _ _ _ => 0) u →
      0 < (∫ x in PParabolic.euclideanBall R, u0 x) →
      ∃ U : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn U (PParabolic.euclideanBall (6*R) ×ˢ Ioc 0 T) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val →
          (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
            (u t : PParabolic.Space n → ℝ)) ∧
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val →
          t.val ≤ cStar * R^(p.val-(n:ℝ)*(2-p.val)) *
            (∫ x in PParabolic.euclideanBall R, u0 x)^(2-p.val) →
          ∀ x ∈ PParabolic.euclideanBall R,
            c*(t.val/R^p.val)^(1/(2-p.val)) ≤ U (x,t.val)
```

<a id="theorem-pparabolic-extinction-singular-098d7e9d"></a>
### `PParabolic.extinction_singular`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Regularity/API/SingularExtinction.lean`](../../PParabolic/Regularity/API/SingularExtinction.lean#L22)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 4.5 (quantitative extinction used in the companion proof). The paper derives the lower bound from [\[BIV, Theorems 2.2 and 2.4\]](../REFERENCES.md#ref-biv).

**Docstring**

A singular zero-Dirichlet solution vanishes after the quantitative extinction time.

Let $`n\ge2`$ and $`2n/(n+2)\lt p\lt 2`$. The constant $`C_{\mathrm{ext}}(n,p)`$ defined by the singular torsion formula below is positive, and every zero-Dirichlet solution on $`B_{6R}(0)\times(c,T)`$ with $`R\gt 0`$, $`0\le a`$, $`c\lt T`$, and initial value $`0\le u_0\le a`$ almost everywhere satisfies $`u(t)=0`$ in $`L^2(B_{6R}(0))`$, that is, $`u(\cdot,t)=0`$ almost everywhere whenever $`t\in[c,T]`$ and

```math
t\ge c+C_{\mathrm{ext}}(n,p)R^p a^{2-p}.
```

Here, with $`\rho=p/(p-1)`$ and $`k=n\rho^{p-1}`$,

```math
C_{\mathrm{ext}}(n,p)=
\frac{7^\rho}{(7^\rho-6^\rho)^{2-p}(2-p)k}.
```

```lean
theorem _root_.PParabolic.extinction_singular :
  ∀ {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2)
  (hp : PParabolic.IsEnergyExponent n p),
  0 < PParabolic.Regularity.Internal.Legacy.LocalEnergy.Singular.singularExtinctionConstant n hn p hp2 ∧
  ∀ (R a c T : ℝ) (_hR : 0 < R) (_ha : 0 ≤ a) (hcT : c < T),
    let D := PParabolic.euclideanBall (n := n) (6 * R)
    let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (6 * R)
    let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (6 * R)
    ∀ u0 : PParabolic.FunctionSpaces.ValueLp D, ∀ u : PParabolic.FunctionSpaces.Evolution.HPath D c T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hcT u0 (fun _ _ _ => 0) u →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u0 x ∧ u0 x ≤ a) →
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime c T,
        c + PParabolic.Regularity.Internal.Legacy.LocalEnergy.Singular.singularExtinctionConstant n hn p hp2 * R ^ p.val * a ^ (2 - p.val) ≤ t.val →
        u t = 0
```

<a id="theorem-pparabolic-has-initial-trace-at-least-of-continuouson-66a67bea"></a>
### `PParabolic.has_initial_trace_at_least_of_continuousOn`

**Audit status:** Comparator group: `Plateau`; included in the release axiom audit.

**Source:** [`PParabolic/Regularity/Degenerate/Plateau/HasInitialTraceAtLeastOfContinuousOn.lean`](../../PParabolic/Regularity/Degenerate/Plateau/HasInitialTraceAtLeastOfContinuousOn.lean#L29)

**Reference:** Used in [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 4.6(ii) (continuous-trace hypothesis).

**Docstring**

Continuous bottom data imply the source trace alternative.

Let $`R\gt 0`$, $`s\lt S`$, and suppose $`v`$ is continuous on $`B_R(x_0)\times[s,S)`$ with $`v(x,s)\ge b`$ for every $`x\in B_R(x_0)`$. Then the initial trace condition asserting a lower trace $`b`$ on every smaller concentric ball holds: its trace datum is at least $`b`$ almost everywhere there and either convergence to that datum is local in $`L^2`$ as $`t\downarrow s`$, or pointwise almost-everywhere convergence holds through one common full-measure set of times.

```lean
theorem has_initial_trace_at_least_of_continuousOn {n : ℕ}
    (x0 : Space n) (R b s S : ℝ) (_hR : 0 < R) (_hsS : s < S)
    (v : Space n × ℝ → ℝ)
    (_hv : ContinuousOn v
      (FunctionSpaces.quantitativePhysicalBall x0 R ×ˢ Ico s S))
    (_hbottom : ∀ x ∈ FunctionSpaces.quantitativePhysicalBall x0 R, b ≤ v (x,s)) :
    HasInitialTraceAtLeast x0 R b s S v
```

<a id="theorem-pparabolic-has-plateau-deficit-trace-of-initial-trace-at-least-56803845"></a>
### `PParabolic.has_plateau_deficit_trace_of_initial_trace_at_least`

**Audit status:** Comparator group: `Plateau`; included in the release axiom audit.

**Source:** [`PParabolic/Regularity/Degenerate/Plateau/HasPlateauDeficitTraceOfInitialTraceAtLeast.lean`](../../PParabolic/Regularity/Degenerate/Plateau/HasPlateauDeficitTraceOfInitialTraceAtLeast.lean#L29)

**Reference:** Step in the proof of [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 4.6(i).

**Docstring**

A source trace gives the deficit package. This asserts no time regularity.

Let $`p\gt 1`$, $`R,b\gt 0`$, and $`s\lt S`$. If $`v`$ is a weak supersolution with gradient on $`B_R(0)\times(s,S)`$, is nonnegative almost everywhere there, and has initial trace at least $`b`$ on every smaller concentric ball, then its deficit $`(b-v)_+=\max\{b-v,0\}`$ tends to zero in $`L^2(B_r(0))`$ as $`t\downarrow s`$, for every $`r\lt R`$, along one common full-measure set of times.

```lean
theorem has_plateau_deficit_trace_of_initial_trace_at_least {n : ℕ}
    (p : Exponent) (R b s S : ℝ) (_hR : 0 < R) (_hb : 0 < b) (_hsS : s < S)
    (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (_hv : IsWeakSupersolutionWith p (euclideanBall R ×ˢ Ioo s S) v G)
    (_hnonneg : ∀ᵐ y ∂volume.restrict (euclideanBall R ×ˢ Ioo s S), 0 ≤ v y)
    (_htrace : HasInitialTraceAtLeast (0 : Space n) R b s S v) :
    Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v
```

<a id="theorem-pparabolic-has-plateau-source-energy-of-energy-witness-ee281fb8"></a>
### `PParabolic.has_plateau_source_energy_of_energy_witness`

**Audit status:** Comparator group: `Plateau`; included in the release axiom audit.

**Source:** [`PParabolic/Regularity/Degenerate/Plateau/HasPlateauSourceEnergyOfEnergyWitness.lean`](../../PParabolic/Regularity/Degenerate/Plateau/HasPlateauSourceEnergyOfEnergyWitness.lean#L30)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 4.6 (energy-trace hypotheses).

**Docstring**

Actual full-energy data produce the package, independently of any PDE sign.
This is an internal packaging helper, not a claim about arbitrary supersolutions.

Let $`n\ge2`$ and $`p\gt1`$ with $`2n/(n+2)\lt p`$, and let $`R,s,S\in\mathbb R`$. Suppose an $`L^2(B_R(0))`$-continuous path $`P`$ on $`[s,S]`$, a $`W^{1,p}(B_R(0))`$-valued profile $`z`$ in $`L^p`$ of time, and a dual-valued derivative $`d`$ in $`L^{p'}`$ of time form a full energy witness. Suppose the full energy witness has profile values agreeing with $`P(t)`$ in $`L^2(B_R(0))`$ for almost every $`t`$. Suppose also that $`v(\cdot,t)=P(t)`$ and $`G(\cdot,t)=\nabla z(t)`$ almost everywhere in $`B_R(0)`$ for almost every $`t\in(s,S)`$. Then $`(v,G)`$ has the plateau source-energy property `HasPlateauSourceEnergy` on $`B_R(0)`$. Explicitly, for every $`0\lt r\lt R`$ and $`s\lt c\lt S`$ there are an $`L^2(B_r(0))`$-continuous path on $`[s,c]`$, an $`L^p`$-in-time $`W^{1,p}(B_r(0))`$ profile, and an $`L^{p'}`$-in-time derivative in the dual of $`W^{1,p}_0(B_r(0))`$. They agree with $`v`$ and $`G`$ on almost every slice and satisfy

```math
\int_s^c\left(\int_{B_r(0)}v(x,t)w(x)\,dx\right)\theta'(t)\,dt
=-\int_s^c\langle d(t),w\rangle\theta(t)\,dt
```

for every $`w\in W^{1,p}_0(B_r(0))`$ and every smooth $`\theta`$ compactly supported in $`(s,c)`$.

```lean
theorem has_plateau_source_energy_of_energy_witness {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsEnergyExponent n p) (R s S : ℝ)
    (P : FunctionSpaces.Evolution.HPath (euclideanBall (n := n) R) s S)
    (z : FunctionSpaces.Evolution.Time s S → Sobolev p (Analysis.isOpen_euclideanBall R))
    (d : FunctionSpaces.Evolution.Time s S →
      FunctionSpaces.Evolution.DirichletDual hn p (Analysis.isOpen_euclideanBall R)
        (Analysis.isBounded_euclideanBall R))
    (_hfull : FunctionSpaces.Evolution.IsEnergyWitness hn p
      (Analysis.isOpen_euclideanBall R) (Analysis.isBounded_euclideanBall R) hp P z d)
    (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (_hvalue : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure s S,
      (fun x => v (x,t.val)) =ᵐ[FunctionSpaces.spatialMeasure (euclideanBall R)]
        (P.interior t : Space n → ℝ))
    (_hgradient : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure s S,
      (fun x => G (x,t.val)) =ᵐ[FunctionSpaces.spatialMeasure (euclideanBall R)]
        ((z t).val.snd : Space n → HilbertVec n)) :
    Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S v G
```

<a id="theorem-pparabolic-mass-persistence-singular-fcb2ad80"></a>
### `PParabolic.mass_persistence_singular`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Regularity/API/SingularMassPersistence.lean`](../../PParabolic/Regularity/API/SingularMassPersistence.lean#L22)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 4.5 (mass persistence and extinction scale in the companion proof). The paper derives the lower bound from [\[BIV, Theorems 2.2 and 2.4\]](../REFERENCES.md#ref-biv).

**Docstring**

Singular solutions satisfy mass persistence and extinction bounds with common scale constants.

Let $`n\ge2`$ and $`2n/(n+1)\lt p\lt 2`$. There are $`c,C\gt 0`$, depending only on $`n,p`$, such that for every $`R\gt 0`$ there is a smooth cutoff $`\chi`$ supported in $`B_{4R}(0)`$, equal to one on $`B_{7R/2}(0)`$, with $`0\le\chi\le1`$ and $`|\nabla\chi|\le C/R`$. For $`T\gt 0`$, if a zero-Dirichlet solution on $`B_{6R}(0)\times(0,T)`$ has initial value $`0\le u_0\le a`$ almost everywhere, vanishes almost everywhere outside $`B_R(0)`$, and has mass $`m=\int_{B_R(0)}u_0\,dx\gt 0`$, then with $`\sigma=R^{p-n(2-p)}m^{2-p}`$, every $`0\lt t\le T`$ with $`t\le c\sigma`$ satisfies $`\int_{B_{6R}(0)}u(t,x)\chi(x)\,dx\ge m/2`$, while every $`t\le T`$ with $`t\ge C\sigma`$ satisfies $`u(t)=0`$.

```lean
theorem _root_.PParabolic.mass_persistence_singular
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hpHigh : p.val < 2) :
    let hp : PParabolic.IsEnergyExponent n p := by
      have hnum : 0 < 2 * (n : ℝ) := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        positivity
      exact (div_lt_div_of_pos_left hnum (by positivity) (by linarith)).trans hpLow
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (R : ℝ), 0 < R → ∃ χ : PParabolic.Space n → ℝ,
        ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ PParabolic.euclideanBall (4 * R) ∧
        (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
        (∀ x ∈ PParabolic.euclideanBall (7 * R / 2), χ x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖ ≤ C / R) ∧
        ∀ (T : ℝ) (hT : 0 < T) (a : ℝ)
          (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (6 * R)))
          (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (6 * R)) 0 T),
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6 * R)),
            0 ≤ u0 x ∧ u0 x ≤ a) →
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6 * R)),
            x ∉ PParabolic.euclideanBall R → u0 x = 0) →
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (6 * R))
            (PParabolic.Analysis.isBounded_euclideanBall (6 * R)) hp hT u0 (fun _ _ _ => 0) u →
          0 < (∫ x in PParabolic.euclideanBall R, u0 x) →
          let m := ∫ x in PParabolic.euclideanBall R, u0 x
          let scale := R ^ (p.val - (n : ℝ) * (2 - p.val)) * m ^ (2 - p.val)
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val → t.val ≤ c * scale →
            m / 2 ≤ ∫ x in PParabolic.euclideanBall (6 * R), u t x * χ x) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, C * scale ≤ t.val → u t = 0)
```

<a id="theorem-pparabolic-singular-initial-smoothing-7d0fcfcb"></a>
### `PParabolic.singular_initial_smoothing`

**Audit status:** Comparator group: `RegularityRiesz`; included in the release axiom audit.

**Source:** [`PParabolic/Regularity/Singular/Smoothing/SingularInitialSmoothing.lean`](../../PParabolic/Regularity/Singular/Smoothing/SingularInitialSmoothing.lean#L30)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 4.4, initial-mass smoothing estimate; the paper derives it from [\[DiB, Chapter VII, Lemma 5.1 and Remark 5.1\]](../REFERENCES.md#ref-dib). See also [\[BIV, Theorem 2.1\]](../REFERENCES.md#ref-biv) with integrability exponent 1.

**Docstring**

Singular smoothing from initial mass on a ball centred at the origin.

Let $`n\ge2`$, $`2n/(n+1)\lt p\lt 2`$, and $`0\lt \theta\lt 1`$, and set $`\lambda=(n+1)p-2n`$. There is $`C=C(n,p,\theta)\gt 0`$ such that for $`R,T\gt 0`$, if $`u`$ is a nonnegative weak solution on $`B_R(0)\times(0,T)`$, continuous on $`B_R(0)\times(0,T]`$, with integrable initial datum $`u_0`$ approached in $`L^1(B_R)`$ as $`t\downarrow0`$, then

```math
u(x,T)\le C\left[T^{-n/\lambda}\left(\int_{B_R(0)}u_0\,dx\right)^{p/\lambda}
+\left(\frac{T}{R^p}\right)^{1/(2-p)}\right]\quad(x\in B_{\theta R}(0)).
```

```lean
theorem PParabolic.singular_initial_smoothing
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hpHigh : p.val < 2)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R T : ℝ) (_hR : 0 < R) (_hT : 0 < T)
        (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (u₀ : PParabolic.Space n → ℝ),
        let D := PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) R
        let lam := PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val
        PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D 0 T u g →
        (∀ y ∈ D ×ˢ Ioc (0 : ℝ) T, 0 ≤ u y) →
        ContinuousOn u (D ×ˢ Ioc (0 : ℝ) T) →
        Integrable u₀ (volume.restrict D) →
        Tendsto (fun t => eLpNorm (fun x => u (x,t) - u₀ x) 1 (volume.restrict D))
          (𝓝[Ioo (0 : ℝ) T] 0) (𝓝 0) →
        ∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (θ * R),
          u (x,T) ≤ C * (T ^ (-(n : ℝ) / lam) *
            (∫ z in D, u₀ z) ^ (p.val / lam) + (T / R ^ p.val) ^ (1 / (2 - p.val)))
```

<a id="theorem-pparabolic-singular-local-smoothing-fcdc89c5"></a>
### `PParabolic.singular_local_smoothing`

**Audit status:** Comparator group: `RegularityRiesz`; included in the release axiom audit.

**Source:** [`PParabolic/Regularity/Singular/Smoothing/SingularLocalSmoothing.lean`](../../PParabolic/Regularity/Singular/Smoothing/SingularLocalSmoothing.lean#L31)

**Reference:** [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Lemma 4.4; the paper derives it from [\[DiB, Chapter VII, Lemma 5.1 and Remark 5.1\]](../REFERENCES.md#ref-dib). See also [\[BIV, Theorem 2.1\]](../REFERENCES.md#ref-biv) with integrability exponent 1 and [\[BIV, Corollary 2.1\]](../REFERENCES.md#ref-biv).

**Docstring**

Singular local smoothing estimate with the prescribed initial slice on the
closed time interval.

Let $`n\ge2`$, $`2n/(n+1)\lt p\lt 2`$, and $`0\lt \theta\lt 1`$, and set $`\lambda=(n+1)p-2n`$. There is $`C=C(n,p,\theta)\gt 0`$ such that for $`R,T\gt 0`$, if $`u`$ is a nonnegative local weak solution on $`B_R(x_0)\times(t_0,t_0+T)`$, continuous on $`B_R(x_0)\times[t_0,t_0+T]`$, with integrable initial slice $`u(\cdot,t_0)`$ and $`u(\cdot,t)\to u(\cdot,t_0)`$ in $`L^1(B_R(x_0))`$ as $`t\downarrow t_0`$, then

```math
u(x,t_0+T)\le C\left[T^{-n/\lambda}\left(\int_{B_R(x_0)}u(y,t_0)\,dy\right)^{p/\lambda}
+\left(\frac{T}{R^p}\right)^{1/(2-p)}\right]\quad(x\in B_{\theta R}(x_0)).
```

```lean
theorem PParabolic.singular_local_smoothing
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hpHigh : p.val < 2)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : PParabolic.Space n) (t₀ R T : ℝ) (_hR : 0 < R) (_hT : 0 < T)
        (z : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        let D := PParabolic.FunctionSpaces.quantitativePhysicalBall x₀ R
        let lam := PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val
        PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D t₀ (t₀ + T) z g →
        (∀ y ∈ D ×ˢ Icc t₀ (t₀ + T), 0 ≤ z y) →
        ContinuousOn z (D ×ˢ Icc t₀ (t₀ + T)) →
        Integrable (fun x => z (x,t₀)) (volume.restrict D) →
        Tendsto (fun t => eLpNorm (fun x => z (x,t) - z (x,t₀)) 1 (volume.restrict D))
          (𝓝[Ioo t₀ (t₀ + T)] t₀) (𝓝 0) →
        ∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x₀ (θ * R),
          z (x,t₀ + T) ≤ C * (T ^ (-(n : ℝ) / lam) *
            (∫ y in D, z (y,t₀)) ^ (p.val / lam) + (T / R ^ p.val) ^ (1 / (2 - p.val)))
```

<a id="theorem-pparabolic-weakharnack-degenerate-ae-ca2bdf0c"></a>
### `PParabolic.weakHarnack_degenerate_ae`

**Audit status:** Comparator group: `RegularityRiesz`; included in the release axiom audit.

**Source:** [`PParabolic/Regularity/Degenerate/WeakHarnack/WeakHarnackDegenerateAe.lean`](../../PParabolic/Regularity/Degenerate/WeakHarnack/WeakHarnackDegenerateAe.lean#L23)

**Reference:** [\[KuusiH, Theorem 1.1\]](../REFERENCES.md#ref-kuusih); as used in [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Subsection 4.2.

Let $`n\ge2`$ and $`p\gt 2`$. There are $`C_1,C_2\gt 0`$, depending only on $`n,p`$, such that for every $`x\in\mathbb R^n`$, $`R,T\gt 0`$, and $`b\in\mathbb R`$, each nonnegative weak supersolution on $`B_{8R}(x)\times(b,b+T)`$ satisfies the following for almost every $`t\in(b,b+T)`$. Set $`S=b+T-t`$ and $`M=|B_R(x)|^{-1}\int_{B_R(x)}u(y,t)\,dy`$; the slice is integrable on $`B_R(x)`$, and either $`M=0`$, or $`M\gt 0`$ and, with $`\theta=\min\{S,C_1R^pM^{2-p}\}`$,

```math
M\le\left(\frac{C_1R^p}{S}\right)^{1/(p-2)}
+C_2\,\mathrm{ess\,inf}_{B_{4R}(x)\times(t+\theta/2,t+\theta)}u.
```

```lean
theorem weakHarnack_degenerate_ae
    (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      ∀ (x : Space n) (R b T : ℝ), 0 < R → 0 < T →
      ∀ u : Space n × ℝ → ℝ,
        IsWeakSupersolution p (Regularity.LocalEnergy.Hot.spatialBall x (8 * R) ×ˢ Ioo b (b + T)) u →
        (∀ᵐ z ∂volume.restrict
          (Regularity.LocalEnergy.Hot.spatialBall x (8 * R) ×ˢ Ioo b (b + T)), 0 ≤ u z) →
        ∀ᵐ t ∂volume.restrict (Ioo b (b + T)),
          let B := Regularity.LocalEnergy.Hot.spatialBall x
          let S := b + T - t
          let M := (volume (B R)).toReal⁻¹ * ∫ y in B R, u (y, t)
          IntegrableOn (fun y => u (y, t)) (B R) ∧
          (M = 0 ∨ (0 < M ∧
            let θ := min S (C1 * R ^ p.val * M ^ (2 - p.val))
            (M : EReal) ≤ (((C1 * R ^ p.val / S) ^ (1 / (p.val - 2)) : ℝ) : EReal) +
              (C2 : EReal) * essInf (fun z => (u z : EReal))
                (volume.restrict (B (4 * R) ×ˢ Ioo (t + θ / 2) (t + θ)))))
```

<a id="theorem-pparabolic-weakharnack-degenerate-ae-with-energy-constants-a9d4ea2d"></a>
### `PParabolic.weakHarnack_degenerate_ae_with_energy_constants`

**Audit status:** Comparator group: `RegularityRiesz`; included in the release axiom audit.

**Source:** [`PParabolic/Regularity/Degenerate/WeakHarnack/WeakHarnackDegenerateAeWithEnergyConstants.lean`](../../PParabolic/Regularity/Degenerate/WeakHarnack/WeakHarnackDegenerateAeWithEnergyConstants.lean#L25)

**Reference:** [\[KuusiH, Theorem 1.1\]](../REFERENCES.md#ref-kuusih); as used in [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Subsection 4.2.

Let $`n\ge2`$ and $`p\gt 2`$. There are $`C_1,C_2\gt 0`$, depending only on $`n,p`$, for which the following two conclusions hold on $`B_{8R}(x)\times(b,b+T)`$, whenever $`R,T\gt 0`$. First, for a nonnegative bounded weak supersolution with gradient, local source-energy paths, and $`L^2`$-continuous spatial slices on every smaller ball at every interior time, the weak Harnack estimate displayed below holds for every $`t\in(b,b+T)`$, using $`M=|B_R(x)|^{-1}\int_{B_R(x)}u(y,t)\,dy`$, $`S=b+T-t`$, and $`\theta=\min\{S,C_1R^pM^{2-p}\}`$; if $`M=0`$ the zero-mean alternative applies. Under those same bounded-supersolution and path assumptions, suppose in addition that $`f\in L^2(B_r(x))`$ for every $`0\lt r\lt8R`$ and $`u(\cdot,a)\to f`$ in $`L^2(B_r(x))`$ as $`a\downarrow b`$ outside a null set of times for every such $`r`$. Then the estimate also holds at $`t=b`$, with $`S=T`$ and $`M=|B_R(x)|^{-1}\int_{B_R(x)}f(y)\,dy`$. Second, for any nonnegative weak supersolution without these added path and boundedness assumptions, the same slices are integrable and the displayed estimate holds for almost every $`t\in(b,b+T)`$. In each positive-mean case the right side is

```math
\left(\frac{C_1R^p}{S}\right)^{1/(p-2)}
+C_2\,\mathrm{ess\,inf}_{B_{4R}(x)\times(t+\theta/2,t+\theta)}u.
```

```lean
theorem weakHarnack_degenerate_ae_with_energy_constants
    (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    let B := @Regularity.LocalEnergy.Hot.spatialBall n
    let Q := fun x (R b T : ℝ) => B x (8 * R) ×ˢ Ioo b (b + T)
    let estimate := fun (C1 C2 : ℝ) (x : Space n) (R b T t : ℝ)
        (u : Space n × ℝ → ℝ) (f : Space n → ℝ) =>
      let S := b + T - t
      let M := (volume (B x R)).toReal⁻¹ * ∫ y in B x R, f y
      M = 0 ∨ (0 < M ∧
        let θ := min S (C1 * R ^ p.val * M ^ (2 - p.val))
        (M : EReal) ≤ (((C1 * R ^ p.val / S) ^ (1 / (p.val - 2)) : ℝ) : EReal) +
          (C2 : EReal) * essInf (fun z => (u z : EReal))
            (volume.restrict (B x (4 * R) ×ˢ Ioo (t + θ / 2) (t + θ))))
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      (∀ (x : Space n) (R b T : ℝ), 0 < R → 0 < T →
        ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        IsWeakSupersolutionWith p (Q x R b T) u G →
        (∀ᵐ z ∂volume.restrict (Q x R b T), 0 ≤ u z) →
        MemLp u ∞ (volume.restrict (Q x R b T)) →
        Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
          (Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (B x (8 * R)) b (b + T) u G →
        (∀ r : ℝ, 0 < r → r < 8 * R → ∀ t ∈ Ioo b (b + T),
          MemLp (fun y => u (y, t)) 2 (volume.restrict (B x r)) ∧
          Tendsto (fun a : ℝ => eLpNorm (fun y => u (y, a) - u (y, t)) 2 (volume.restrict (B x r)))
            (𝓝[Ioo b (b + T)] t) (𝓝 0)) →
        (∀ t ∈ Ioo b (b + T), estimate C1 C2 x R b T t u (fun y => u (y, t))) ∧
        (∀ f : Space n → ℝ,
          (∀ r : ℝ, 0 < r → r < 8 * R →
            MemLp f 2 (volume.restrict (B x r)) ∧
            Tendsto (fun a : ℝ => eLpNorm (fun y => u (y, a) - f y) 2 (volume.restrict (B x r)))
              (Equation.LocalEnergy.Weak.initialTraceFilter b (b + T)) (𝓝 0)) →
          estimate C1 C2 x R b T b u f)) ∧
      (∀ (x : Space n) (R b T : ℝ), 0 < R → 0 < T →
        ∀ u : Space n × ℝ → ℝ, IsWeakSupersolution p (Q x R b T) u →
        (∀ᵐ z ∂volume.restrict (Q x R b T), 0 ≤ u z) →
        ∀ᵐ t ∂volume.restrict (Ioo b (b + T)),
          IntegrableOn (fun y => u (y, t)) (B x R) ∧
          estimate C1 C2 x R b T t u (fun y => u (y, t)))
```

<a id="theorem-pparabolic-weakharnack-degenerate-initial-db7395b9"></a>
### `PParabolic.weakHarnack_degenerate_initial`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Regularity/API/DegenerateInitialWeakHarnack.lean`](../../PParabolic/Regularity/API/DegenerateInitialWeakHarnack.lean#L19)

**Reference:** Supporting result for [arXiv:2610.26466v2](https://arxiv.org/abs/2610.26466v2), Subsection 4.2. Initial-trace form of the estimate attributed to [\[KuusiH, Theorem 1.1\]](../REFERENCES.md#ref-kuusih).

**Docstring**

Initial-time weak Harnack estimate with the original joint normalization constants.

Let $`n\ge2`$ and $`p\gt 2`$. There are positive constants $`M_c,H,\vartheta,C_1,C_2`$, depending only on $`n,p`$, with $`C_1=H M_c^{p-2}`$ and $`C_2=M_c/\vartheta`$. Suppose $`R,T_0\gt 0`$ and $`u,G`$ form a nonnegative bounded weak supersolution with local source-energy paths on $`B_{8R}(x_0)\times(t_0,t_0+T_0)`$, whose spatial slices are $`L^2`$-continuous in time on every smaller ball; suppose also $`u_0`$ is locally $`L^2`$ on every smaller ball and $`u(\cdot,t)\to u_0`$ locally in $`L^2`$ as $`t\downarrow t_0`$ outside a null set of times. Let $`M=|B_R(x_0)|^{-1}\int_{B_R(x_0)}u_0\,dx`$; then $`M\ge0`$. If $`M\gt 0`$, put $`K=M/M_c`$, $`L=K^{p-2}T_0/R^p`$, and define the normalized solution $`v`$ by $`v(y,0)=K^{-1}u_0(x_0+Ry)`$ and $`v(y,s)=K^{-1}u(x_0+Ry,t_0+K^{2-p}R^p s)`$ for $`s\gt 0`$, with rescaled gradient $`F(y,s)=(R/K)G(x_0+Ry,t_0+K^{2-p}R^p s)`$. The normalized pair $`(v,F)`$ has the bounded-energy condition `HasBoundedEnergyTrace` on $`B_8(0)\times(0,L)`$, the stated identities at time zero and positive times, and unit-ball average $`M_c`$ at time zero; if $`\Theta=\min\{T_0,C_1R^pM^{2-p}\}`$, then $`0\lt \Theta\le T_0`$ and

```math
M\le\left(\frac{C_1R^p}{T_0}\right)^{1/(p-2)}
+C_2\,\mathrm{ess\,inf}_{B_{4R}(x_0)\times(t_0+\Theta/2,t_0+\Theta)}u.
```

If $`H\le L`$, then $`\Theta=HR^pK^{2-p}`$, $`v\ge\vartheta`$ almost everywhere on $`B_4(0)\times(H/2,H)`$, and $`M\le C_2\,\mathrm{ess\,inf}_{B_{4R}(x_0)\times(t_0+\Theta/2,t_0+\Theta)}u`$; if $`L\lt H`$, then $`\Theta=T_0`$ and $`M\lt (C_1R^p/T_0)^{1/(p-2)}`$.

```lean
theorem PParabolic.weakHarnack_degenerate_initial (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ Mc H ϑ C1 C2 : ℝ, 0 < Mc ∧ 0 < H ∧ 0 < ϑ ∧
      C1 = H*Mc^(p.val-2) ∧ C2 = Mc/ϑ ∧ 0 < C1 ∧ 0 < C2 ∧
      ∀ (x0 : PParabolic.Space n) (R t0 T0 : ℝ), 0 < R → 0 < T0 →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo t0 (t0+T0)) u G ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo t0 (t0+T0)), 0 ≤ u z) ∧
        MemLp u ∞ (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo t0 (t0+T0))) ∧
        PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) t0 (t0+T0) u G ∧
        ∀ r : ℝ, 0 < r → r < (8*R) → ∀ τ ∈ Ioo t0 (t0+T0),
          MemLp (fun x => u (x,τ)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
          Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-u (x,τ)) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[Ioo t0 (t0+T0)] τ) (𝓝 0)) →
      ∀ u0 : PParabolic.Space n → ℝ,
      (∀ r : ℝ, 0 < r → r < 8*R →
          MemLp u0 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
          Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-u0 x) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)))
            (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter t0 (t0+T0)) (𝓝 0)) →
      let t := t0
      let f := u0
      let S := t0+T0-t
      let M := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R)).toReal⁻¹ * ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R, f x
      0 ≤ M ∧
      (M = 0 ∨
        (0 < M ∧
        let K := M/Mc
        let L := K^(p.val-2)*S/R^p.val
        let v := fun z : PParabolic.Space n × ℝ =>
          if z.2 = 0 then K⁻¹*f (x0+R • z.1)
          else K⁻¹*u (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)
        let F := fun z : PParabolic.Space n × ℝ => (R/K) • G (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)
        let Θ := min S (C1*R^p.val*M^(2-p.val))
        PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 L v F ∧
        (∀ x : PParabolic.Space n, v (x,0) = K⁻¹*f (x0+R • x)) ∧
        (∀ z : PParabolic.Space n × ℝ, 0 < z.2 →
          v z = K⁻¹*u (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)) ∧
        (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1)).toReal⁻¹*
          (∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1, v (x,0)) = Mc ∧
        0 < Θ ∧ Θ ≤ S ∧
        (H ≤ L → Θ = H*R^p.val*K^(2-p.val) ∧
          (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4 ×ˢ Ioo (H/2) H), ϑ ≤ v z) ∧
          (M : EReal) ≤ (C2 : EReal)*essInf (fun z => (u z : EReal))
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R) ×ˢ Ioo (t+Θ/2) (t+Θ)))) ∧
        (L < H → Θ = S ∧ M < (C1*R^p.val/S)^(1/(p.val-2))) ∧
        (M : EReal) ≤ ((C1*R^p.val/S)^(1/(p.val-2)) : ℝ) +
          (C2 : EReal)*essInf (fun z => (u z : EReal))
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R) ×ˢ Ioo (t+Θ/2) (t+Θ)))))
```

## Definitions

<a id="theorem-pparabolic-regularity-localenergy-degenerate-haslocalenergypaths-2a0e5a13"></a>
### `PParabolic.Regularity.LocalEnergy.Degenerate.HasLocalEnergyPaths`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Regularity/API/LocalEnergyPaths.lean`](../../PParabolic/Regularity/API/LocalEnergyPaths.lean#L19)

**Docstring**

Local Sobolev profiles and full energy paths agree with the given value and gradient.

For $`n\ge2`$ and $`p\gt1`$ with $`2n/(n+2)\lt p`$, this condition on $`A\subset\mathbb R^n`$, real numbers $`b,T`$, and functions $`u,G`$ means that for every bounded open $`D`$ with compact closure contained in $`A`$, and every $`b\lt a\lt c\lt T`$, there are an $`L^2(D)`$-continuous path $`P`$ on $`[a,c]`$, a $`W^{1,p}(D)`$-valued profile in $`L^p`$ of time, and a time derivative in $`L^{p'}`$ of time taking values in the dual of $`W^{1,p}_0(D)`$, forming a full energy witness. For almost every $`t\in(a,c)`$, the profile values agree with $`P(t)`$ almost everywhere in $`D`$, $`u(\cdot,t)=P(t)`$, and $`G(\cdot,t)`$ equals the profile's spatial gradient almost everywhere in $`D`$. Here $`p'=p/(p-1)`$.

```lean
noncomputable def HasLocalEnergyPaths :
    {n : ℕ} → 2 ≤ n → (p : PParabolic.Exponent) → PParabolic.IsEnergyExponent n p →
      Set (PParabolic.Space n) → ℝ → ℝ → (PParabolic.Space n × ℝ → ℝ) →
      (PParabolic.Space n × ℝ → PParabolic.HilbertVec n) → Prop
```

<a id="theorem-pparabolic-regularity-localenergy-hot-hasboundedenergytrace-d1274f59"></a>
### `PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Regularity/Hot/OneStep.lean`](../../PParabolic/Regularity/Hot/OneStep.lean#L61)

Let $`n\ge2`$, $`p\gt1`$, and $`s,T\in\mathbb R`$, and write $`B_R=B_R(0)`$ for the Euclidean ball. The predicate requires that $`u`$ be a weak supersolution on $`B_8\times(s,T)`$ with specified spatial gradient $`G`$ in the sense of `IsWeakSupersolutionWith` and that $`0\le u\le M`$ almost everywhere there for some $`M\in\mathbb R`$. For every bounded open $`D`$ with $`\overline D\subseteq B_8`$ and every $`s\lt a\lt b\lt T`$, there must exist $`d\in L^{p/(p-1)}((a,b);V_D^*)`$, where $`V_D=W_0^{1,p}(D)`$ has the norm $`\|\nabla v\|_{L^p(D)}`$ and $`V_D^*`$ is its continuous dual. For all $`v\in V_D`$ and $`\eta\in C_c^\infty(a,b)`$, this $`d`$ must satisfy

```math
\int_a^b\left(\int_D u(x,t)v(x)\,dx\right)\eta'(t)\,dt
=-\int_a^b d(t)(v)\,\eta(t)\,dt.
```

Finally, for every $`0\lt R\lt 8`$ and every $`t\in[s,T)`$, $`u(\cdot,t)\in L^2(B_R)`$ and $`\|u(\cdot,\tau)-u(\cdot,t)\|_{L^2(B_R)}\to0`$ as $`\tau\to t`$ within $`[s,T)`$.

```lean
@[expose] def _root_.PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (s T : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : Prop
```

<a id="theorem-pparabolic-regularity-localenergy-hot-spatialball-5fc511f4"></a>
### `PParabolic.Regularity.LocalEnergy.Hot.spatialBall`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Regularity/Hot/Delayed.lean`](../../PParabolic/Regularity/Hot/Delayed.lean#L27)

For $`x\in\mathbb R^n`$ and $`r\in\mathbb R`$, the open Euclidean ball centered at $`x`$ is $`B_r(x)=\{y\in\mathbb R^n:|y-x|\lt r\}`$.

```lean
@[expose] def _root_.PParabolic.Regularity.LocalEnergy.Hot.spatialBall {n : ℕ} (x : PParabolic.Space n) (r : ℝ) : Set (PParabolic.Space n)
```

<a id="theorem-pparabolic-regularity-localenergy-moser-singular-lambda-b6d91ea0"></a>
### `PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Regularity/Moser/Singular/Exponents.lean`](../../PParabolic/Regularity/Moser/Singular/Exponents.lean#L31)

**Docstring**

The source singular scaling parameter.

For $`n\in\mathbb N`$ and $`p\in\mathbb R`$, the singular scaling parameter is $`\lambda(n,p)=(n+1)p-2n`$.

```lean
def _root_.PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda (n : ℕ) (p : ℝ) : ℝ
```

<a id="theorem-pparabolic-regularity-localenergy-singular-singularextinctionconstant-f2823098"></a>
### `PParabolic.Regularity.LocalEnergy.Singular.singularExtinctionConstant`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Regularity/API/SingularExtinctionConstant.lean`](../../PParabolic/Regularity/API/SingularExtinctionConstant.lean#L20)

**Docstring**

The structural extinction constant given by the singular torsion formula.

For $`n\in\mathbb N`$ and $`1\lt p\lt2`$, the singular extinction constant is defined by

```math
C_{\mathrm{ext}}(n,p)=\frac{7^\rho}{(7^\rho-6^\rho)^{2-p}(2-p)k},
```

where $`\rho=p/(p-1)`$ and $`k=n\rho^{p-1}`$.

```lean
def singularExtinctionConstant (n : ℕ) (p : PParabolic.Exponent) (_hp : p.val < 2) : ℝ
```

<a id="theorem-pparabolic-pastessliminf-1197866b"></a>
### `PParabolic.pastEssLiminf`

**Audit status:** Not listed in the release axiom audit or comparator index.

**Source:** [`PParabolic/Regularity/Singular/Lower/PastRepresentative.lean`](../../PParabolic/Regularity/Singular/Lower/PastRepresentative.lean#L25)

**Docstring**

Literal essential lower limit over past half-neighborhoods.

Let $`D\subseteq\mathbb R^n\times\mathbb R`$, let $`u`$ be real-valued on space–time, and let $`z=(x,t)\in D`$. The past essential lower limit of $`u`$ at $`z`$ relative to $`D`$ is the extended-real value

```math
\sup_{N\ni z\ \text{a neighborhood}}\ \mathrm{ess\,inf}_{(\lambda|_D)|_{N\cap(\mathbb R^n\times(-\infty,t))}}u,
```

where $`\lambda`$ is space–time Lebesgue measure.

```lean
@[expose] def _root_.PParabolic.pastEssLiminf {n : ℕ} (D : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → ℝ) (z : D) : EReal
```
