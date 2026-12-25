/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Regular.PastRegularityFirstParagraph
public import PParabolic.Boundary.Regular.EarliestPointRegular
import PParabolic.Dirichlet.Comparison.OpenSetComparison
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
namespace Wiener.Comparison
open Set Filter MeasureTheory Wiener Wiener.PotentialTheory
open scoped Topology ENNReal

/-- A small spatial-time product lies in the source Euclidean ball. -/
private theorem spatial_time_product_in_source_ball {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z : PParabolic.Space n × ℝ) (hx : PParabolic.spatialLength z.1 ≤ ρ) (ht : |z.2| ≤ ρ) :
    z ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall ((0 : PParabolic.Space n),0) (4*ρ) := by
  change Real.sqrt (PParabolic.spatialLength (z.1-0)^2+(z.2-0)^2) < 4*ρ
  simp only [sub_zero]
  apply (Real.sqrt_lt (by positivity) (by positivity)).2
  have hx0 : 0 ≤ PParabolic.spatialLength z.1 := by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _
  have ht0 : 0 ≤ |z.2| := abs_nonneg _
  have h1 := sq_nonneg (ρ-PParabolic.spatialLength z.1)
  have h2 := sq_nonneg (ρ-|z.2|)
  have h3 : |z.2|^2 = z.2^2 := sq_abs z.2
  nlinarith

/-- The two smallness conditions used before the future comparison. -/
private theorem past_future_small_cylinder {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hψ0 : ψ ((0 : PParabolic.Space n),0) = 0)
    (w : PParabolic.Space n × ℝ → EReal)
    (hw : Tendsto w (𝓝[U ∩ {z | z.2 = 0}] ((0 : PParabolic.Space n),0)) (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ η : ℝ, 0 < ρ ∧ 0 < η ∧
      (∀ z, PParabolic.spatialLength z.1 ≤ ρ → 0 ≤ z.2 → z.2 ≤ η → ψ z ≤ ε) ∧
      (∀ z ∈ U, z.2 = 0 → PParabolic.spatialLength z.1 ≤ ρ → w z ≤ (ε : EReal)) := by
  have hψev : ∀ᶠ z in 𝓝 ((0 : PParabolic.Space n),0), ψ z < ε := by
    have hh := hψ.continuousAt.tendsto.eventually (Iio_mem_nhds (show ψ ((0 : PParabolic.Space n),0) < ε by simpa [hψ0] using hε))
    exact hh
  have hwEv : ∀ᶠ z in 𝓝[U ∩ {z | z.2 = 0}] ((0 : PParabolic.Space n),0), w z < (ε : EReal) :=
    hw.eventually (Iio_mem_nhds (EReal.coe_pos.mpr hε))
  have hwEv' : ∀ᶠ z in 𝓝 ((0 : PParabolic.Space n),0), z ∈ U ∩ {z | z.2 = 0} → w z < (ε : EReal) :=
    eventually_nhdsWithin_iff.mp hwEv
  obtain ⟨r1,hr1,hr1sub⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small ((0 : PParabolic.Space n),0) hψev
  obtain ⟨r2,hr2,hr2sub⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small ((0 : PParabolic.Space n),0) hwEv'
  let ρ := min r1 r2 / 8
  have hρ : 0 < ρ := div_pos (lt_min hr1 hr2) (by norm_num)
  have hρ1 : 4*ρ ≤ r1 := by dsimp [ρ]; have hh := min_le_left r1 r2; linarith
  have hρ2 : 4*ρ ≤ r2 := by dsimp [ρ]; have hh := min_le_right r1 r2; linarith
  refine ⟨ρ,ρ,hρ,hρ,?_,?_⟩
  · intro z hx ht0 ht
    have htz : |z.2| ≤ ρ := by rwa [abs_of_nonneg ht0]
    have hz := spatial_time_product_in_source_ball ρ hρ z hx htz
    apply le_of_lt
    apply hr1sub
    exact lt_of_lt_of_le hz hρ1
  · intro z hz ht hx
    have htz : |z.2| ≤ ρ := by rw [ht,abs_zero]; exact hρ.le
    have hzBall := spatial_time_product_in_source_ball ρ hρ z hx htz
    have he := hr2sub (lt_of_lt_of_le hzBall hρ2) ⟨hz,ht⟩
    exact he.le

/-- Assuming `hreg` makes the origin Perron-regular for the negative-time part,
the literal datum and its specified lower Perron envelopes have smallness
radii uniformly over the closed spatial slice. -/
private theorem past_regularity_future_source_radii {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hne : U.Nonempty) (hopen : IsOpen U)
    (hbdd : Bornology.IsBounded U) (hξ : ((0 : PParabolic.Space n),0) ∈ frontier U)
    (hξpast : ((0 : PParabolic.Space n),0) ∈ frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U))
    (hreg : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U) ⟨((0 : PParabolic.Space n),0),hξpast⟩) :
    let distE : (PParabolic.Space n × ℝ) × (PParabolic.Space n × ℝ) → ℝ := fun a =>
      Real.sqrt (PParabolic.spatialLength (a.1.1-a.2.1)^2+(a.1.2-a.2.2)^2)
    let L := sSup (distE '' (U ×ˢ U))
    let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
      (j : ℝ)*((p.val-1)/p.val)*PParabolic.spatialLength z.1^(p.val/(p.val-1)) +
        (j : ℝ)^(p.val-1)*((n : ℝ)/(2*L))*z.2^2
    0 < L ∧ ∃ w : ℕ → PParabolic.Space n × ℝ → EReal, ∀ j,
      ∃ g : ContinuousMap (frontier U) ℝ, (∀ ζ, g ζ = ψ j ζ.val) ∧
        w j = PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g ∧
        (∀ z ∈ U, 0 ≤ w j z) ∧
        ∀ ε : ℝ, 0 < ε → ∃ ρ η : ℝ, 0 < ρ ∧ 0 < η ∧
          (∀ z, PParabolic.spatialLength z.1 ≤ ρ → 0 ≤ z.2 → z.2 ≤ η → ψ j z ≤ ε) ∧
          (∀ z ∈ U, z.2 = 0 → PParabolic.spatialLength z.1 ≤ ρ → w j z ≤ (ε : EReal)) := by
  classical
  let distE : (PParabolic.Space n × ℝ) × (PParabolic.Space n × ℝ) → ℝ := fun a =>
      Real.sqrt (PParabolic.spatialLength (a.1.1-a.2.1)^2+(a.1.2-a.2.2)^2)
  let L := sSup (distE '' (U ×ˢ U))
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
      (j : ℝ)*((p.val-1)/p.val)*PParabolic.spatialLength z.1^(p.val/(p.val-1)) +
        (j : ℝ)^(p.val-1)*((n : ℝ)/(2*L))*z.2^2
  obtain ⟨hL,_htime,_hdiv,w,hall⟩ :=
    PParabolic.Boundary.Internal.Comparison.past_regularity_first_paragraph_source hn p hp U hne hopen hbdd hξ hξpast hreg
  refine ⟨hL,w,?_⟩
  intro j
  obtain ⟨hc,_hsub,_hnon,_hflux,_hdivj,_heq,_hineq,g,hg,_hclass,hw,_horder,hwnon,_hcont,_hpara,_hpast,_hslicePoint,hslice⟩ := hall j
  refine ⟨g,hg,hw,hwnon,?_⟩
  intro ε hε
  have hzero : ψ j ((0 : PParabolic.Space n),0) = 0 := by
    have hz : PParabolic.HilbertVec.ofVec (0 : PParabolic.Space n) = 0 := by
      apply PiLp.ext
      intro i
      rfl
    simp [ψ,PParabolic.Analysis.spatialLength_eq_norm,hz,Real.zero_rpow
      (ne_of_gt (lt_trans zero_lt_one (PParabolic.Equation.Internal.Comparison.bottom_power_exponent_one_lt p)))]
  exact past_future_small_cylinder U (ψ j) hc.continuous hzero (w j) hslice ε hε

/-- The source future comparison profile is homogeneous, tends to ε at
the origin, and reaches the prescribed side height. -/
private theorem future_source_homogeneous_barrier {n : ℕ} (p : PParabolic.Exponent)
    (ε ρ M : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ ℓ : ℝ, 0 < ℓ ∧
      let h : PParabolic.Space n × ℝ → ℝ := fun z =>
        ε + ((p.val-1)/p.val)*ℓ*PParabolic.spatialLength z.1^(p.val/(p.val-1)) +
          (n : ℝ)*ℓ^(p.val-1)*z.2
      PParabolic.IsPParabolic p univ h ∧
      (∀ z, PParabolic.spatialLength z.1 = ρ → 0 ≤ z.2 → M ≤ h z) ∧
      Tendsto h (𝓝 ((0 : PParabolic.Space n),0)) (𝓝 ε) := by
  let A := ((p.val-1)/p.val)*ρ^(p.val/(p.val-1))
  have hA : 0 < A := mul_pos (div_pos (sub_pos.mpr p.one_lt) p.pos) (Real.rpow_pos_of_pos hρ _)
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (M/A))
  let ℓ : ℝ := N
  have hℓ : 0 < ℓ := by
    have hh := (le_max_left 1 (M/A)).trans_lt hN
    dsimp [ℓ]
    linarith
  have hside : M < ℓ*A := by
    apply (div_lt_iff₀ hA).mp
    exact (le_max_right 1 (M/A)).trans_lt hN
  let b : PParabolic.Space n × ℝ → ℝ := fun z =>
      ℓ*((p.val-1)/p.val)*PParabolic.spatialLength z.1^(p.val/(p.val-1)) +
        (n : ℝ)*ℓ^(p.val-1)*z.2
  let h : PParabolic.Space n × ℝ → ℝ := fun z => b z + ε
  have hb := PParabolic.Boundary.Internal.Comparison.earliest_power_barrier_homogeneous (n := n) p (0 : PParabolic.Space n) 0 ℓ hℓ.le
  have hbc : ContDiff ℝ 1 b := by simpa [b] using hb.1
  have hc : ContDiff ℝ 1 h := by dsimp [h]; fun_prop
  have hd (z : PParabolic.Space n × ℝ) : fderiv ℝ h z = fderiv ℝ b z :=
    ((hbc.differentiable one_ne_zero z).hasFDerivAt.add_const ε).fderiv
  have ht (z : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative h z = (n : ℝ)*ℓ^(p.val-1) := by
    unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
    rw [hd]
    simpa [b,PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative] using hb.2.1 z
  have hg (z : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient h z = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient b z := by
    apply PiLp.ext
    intro i
    change fderiv ℝ h z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = fderiv ℝ b z (PParabolic.FunctionSpaces.Internal.basisVec i,0)
    rw [hd]
  have hf (z : PParabolic.Space n × ℝ) : PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient h z) =
      ℓ^(p.val-1) • PParabolic.HilbertVec.ofVec z.1 := by
    rw [hg]
    simpa [b] using hb.2.2.1 z
  have hweak : PParabolic.IsWeakSolution p univ h := by
    obtain ⟨hS,hG⟩ := PParabolic.Equation.Internal.Comparison.contDiff_local_energy_carriers p univ hc
    refine ⟨hS,PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient h,hG,?_⟩
    intro η
    rw [Measure.restrict_univ,PParabolic.Equation.Internal.Comparison.integral_weakIntegrand_affine_flux p h _ hc (0 : PParabolic.Space n)
      ((n : ℝ)*ℓ^(p.val-1)) (ℓ^(p.val-1)) ht (by simpa using hf) η.val η.property.1 η.property.2.1]
    simp
  have hzero : h ((0 : PParabolic.Space n),0) = ε := by
    have hz : PParabolic.HilbertVec.ofVec (0 : PParabolic.Space n) = 0 := by
      apply PiLp.ext
      intro i
      rfl
    simp [h,b,PParabolic.Analysis.spatialLength_eq_norm,hz,Real.zero_rpow
      (ne_of_gt (lt_trans zero_lt_one (PParabolic.Equation.Internal.Comparison.bottom_power_exponent_one_lt p)))]
  have hlim : Tendsto h (𝓝 ((0 : PParabolic.Space n),0)) (𝓝 ε) := by
    simpa only [hzero] using hc.continuous.continuousAt.tendsto (x := ((0 : PParabolic.Space n),0))
  have hside' (z : PParabolic.Space n × ℝ) (hx : PParabolic.spatialLength z.1 = ρ) (htime : 0 ≤ z.2) : M ≤ h z := by
    have htn : 0 ≤ (n : ℝ)*ℓ^(p.val-1)*z.2 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg hℓ.le _)) htime
    dsimp [h,b,A] at *
    rw [hx]
    nlinarith
  refine ⟨ℓ,hℓ,?_⟩
  have he : h = fun z : PParabolic.Space n × ℝ => ε + ((p.val-1)/p.val)*ℓ*PParabolic.spatialLength z.1^(p.val/(p.val-1)) +
      (n : ℝ)*ℓ^(p.val-1)*z.2 := by
    funext z
    dsimp [h,b]
    ring
  rw [← he]
  exact ⟨⟨hc.continuous.continuousOn,hweak⟩,hside',hlim⟩

private theorem future_superparabolic_restrict_open {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (hV : IsOpen V) (hVU : V ⊆ U) :
    PParabolic.IsSuperparabolic p V v := by
  refine ⟨hv.1.mono hVU, fun z hz => hv.2.1 z (hVU hz), ?_, ?_⟩
  · intro z hz
    apply mem_closure_iff.mpr
    intro N hN hzN
    obtain ⟨y, hy⟩ := mem_closure_iff.mp (hv.2.2.1 (hVU hz))
      (N ∩ V) (hN.inter hV) ⟨hzN, hz⟩
    exact ⟨y, ⟨hy.1.1, ⟨hy.1.2, hy.2.2⟩⟩⟩
  · intro a b s t hab hst hbox h hcont hpara hbd z hz
    exact hv.2.2.2 a b s t hab hst (hbox.trans hVU) h hcont hpara hbd z hz


/-- The comparison barrier is superparabolic on any open future comparison
domain and satisfies the side bound. -/
private theorem future_source_barrier_superparabolic {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (G : Set (PParabolic.Space n × ℝ)) (hG : IsOpen G)
    (ε ρ M : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ ℓ : ℝ, 0 < ℓ ∧
      let h : PParabolic.Space n × ℝ → ℝ := fun z =>
        ε + ((p.val-1)/p.val)*ℓ*PParabolic.spatialLength z.1^(p.val/(p.val-1)) +
          (n : ℝ)*ℓ^(p.val-1)*z.2
      PParabolic.IsPParabolic p univ h ∧
      PParabolic.IsSuperparabolic p G (fun z => (h z : EReal)) ∧
      (∀ z, PParabolic.spatialLength z.1 = ρ → 0 ≤ z.2 → M ≤ h z) ∧
      Tendsto h (𝓝 ((0 : PParabolic.Space n),0)) (𝓝 ε) := by
  obtain ⟨ℓ,hℓ,hpara,hside,hlim⟩ := future_source_homogeneous_barrier (n := n) p ε ρ M hε hρ
  let h : PParabolic.Space n × ℝ → ℝ := fun z =>
    ε + ((p.val-1)/p.val)*ℓ*PParabolic.spatialLength z.1^(p.val/(p.val-1)) +
      (n : ℝ)*ℓ^(p.val-1)*z.2
  have hweak : PParabolic.IsWeakSupersolution p univ h := by
    rcases hpara.2 with ⟨hloc,H,hH,heq⟩
    exact ⟨hloc,H,hH,fun φ _ => (heq φ).symm.le⟩
  have hsuper := PParabolic.Boundary.Internal.Comparison.continuous_weak_supersolution_is_superparabolic hn p univ isOpen_univ h hpara.1 hweak
  exact ⟨ℓ,hℓ,hpara,future_superparabolic_restrict_open hsuper hG (subset_univ _),hside,hlim⟩

/-- The source maximum on the full closure bounds every lower competitor. -/
private theorem source_data_competitors_maximum {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hne : U.Nonempty) (hopen : IsOpen U)
    (hbdd : Bornology.IsBounded U) (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (g : ContinuousMap (frontier U) ℝ) (hg : ∀ ζ, g ζ = ψ ζ.val) :
    ∃ M : ℝ, (∃ z ∈ closure U, ψ z = M) ∧
      (∀ z ∈ closure U, ψ z ≤ M) ∧
      (fun _ : PParabolic.Space n × ℝ => (M : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U g ∧
      (∀ V, V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U g → ∀ z ∈ U, V z ≤ (M : EReal)) := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨zmax,hzmax,hmax⟩ := hbdd.isCompact_closure.exists_isMaxOn
    ⟨z,subset_closure hz⟩ hψ.continuousOn
  let M := ψ zmax
  have hupper : (fun _ : PParabolic.Space n × ℝ => (M : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U g := by
    refine ⟨PParabolic.IsSuperparabolic.const p U hopen M,⟨M,fun _ _ => le_rfl⟩,?_⟩
    intro ζ
    let : (𝓝[U] ζ.val).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (frontier_subset_closure ζ.property)
    rw [Filter.liminf_const]
    exact EReal.coe_le_coe_iff.mpr (by rw [hg]; exact hmax (frontier_subset_closure ζ.property))
  refine ⟨M,⟨zmax,hzmax,rfl⟩,hmax,hupper,?_⟩
  intro V hV z hz
  exact PParabolic.Perron.Internal.PotentialTheory.perron_order_suffComparison_use_source hn p hp U hopen hbdd g V
    (fun _ => (M : EReal)) hV hupper z hz

/-- Boundary points below the terminal time fall into the source's
original-boundary, bottom or spatial-side cases. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.future_cylinder_boundary_cases {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (hU : IsOpen U) (ρ η : ℝ) (ζ : PParabolic.Space n × ℝ)
    (hζ : ζ ∈ frontier (U ∩ (PParabolic.euclideanBall ρ ×ˢ Ioo 0 η))) (hζη : ζ.2 < η) :
    ζ ∈ closure U ∧ PParabolic.spatialLength ζ.1 ≤ ρ ∧ 0 ≤ ζ.2 ∧
      (ζ ∈ frontier U ∨ (ζ ∈ U ∧ (ζ.2 = 0 ∨ PParabolic.spatialLength ζ.1 = ρ))) := by
  let G := U ∩ (PParabolic.euclideanBall ρ ×ˢ Ioo 0 η)
  have hG : IsOpen G := hU.inter ((PParabolic.Analysis.isOpen_euclideanBall ρ).prod isOpen_Ioo)
  have hζcl : ζ ∈ closure G := frontier_subset_closure hζ
  have hζUcl : ζ ∈ closure U := (closure_mono inter_subset_left) hζcl
  have hlen : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    simp_rw [PParabolic.Analysis.spatialLength_eq_norm]
    fun_prop
  have hlenB : ∀ z ∈ closure G, PParabolic.spatialLength z.1 ≤ ρ := by
    exact closure_minimal (t := (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) ⁻¹' Iic ρ)
      (fun z hz => (show PParabolic.spatialLength z.1 < ρ from hz.2.1).le)
      (isClosed_Iic.preimage hlen)
  have htime : ∀ z ∈ closure G, 0 ≤ z.2 := by
    exact closure_minimal (t := Prod.snd ⁻¹' Ici 0)
      (fun _ hz => hz.2.2.1.le) (isClosed_Ici.preimage continuous_snd)
  have hζnot : ζ ∉ G := by
    rw [hG.frontier_eq] at hζ
    exact hζ.2
  refine ⟨hζUcl,hlenB ζ hζcl,htime ζ hζcl,?_⟩
  by_cases hζU : ζ ∈ U
  · right
    refine ⟨hζU,?_⟩
    by_cases ht : ζ.2 = 0
    · exact Or.inl ht
    · right
      have htp : 0 < ζ.2 := lt_of_le_of_ne (htime ζ hζcl) (Ne.symm ht)
      have hnlt : ¬ PParabolic.spatialLength ζ.1 < ρ := by
        intro hlen'
        apply hζnot
        exact ⟨hζU,hlen',htp,hζη⟩
      exact le_antisymm (hlenB ζ hζcl) (le_of_not_gt hnlt)
  · left
    rw [hU.frontier_eq]
    exact ⟨hζUcl,hζU⟩

/-- Assuming `hV` belongs to the lower Perron class, `hw` is its lower
envelope, and `hVupper`, `hψsmall`, `hwslice`, `hbelow`, and `hside` give the
stated bounds, the boundary limsup of `V` is below the liminf of `h`. -/
private theorem future_cylinder_competitor_boundary {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (g : ContinuousMap (frontier U) ℝ) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hg : ∀ ζ, g ζ = ψ ζ.val) (V : PParabolic.Space n × ℝ → EReal)
    (hV : V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U g)
    (w : PParabolic.Space n × ℝ → EReal) (hw : w = PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g)
    (h : PParabolic.Space n × ℝ → ℝ) (hh : Continuous h)
    (ρ η ε M : ℝ)
    (hVupper : ∀ z ∈ U, V z ≤ (M : EReal))
    (hψsmall : ∀ z, PParabolic.spatialLength z.1 ≤ ρ → 0 ≤ z.2 → z.2 ≤ η → ψ z ≤ ε)
    (hwslice : ∀ z ∈ U, z.2 = 0 → PParabolic.spatialLength z.1 ≤ ρ → w z ≤ (ε : EReal))
    (hbelow : ∀ z, 0 ≤ z.2 → ε ≤ h z)
    (hside : ∀ z, PParabolic.spatialLength z.1 = ρ → 0 ≤ z.2 → M ≤ h z) :
    let G := U ∩ (PParabolic.euclideanBall ρ ×ˢ Ioo 0 η)
    ∀ ζ ∈ frontier G, ζ.2 < η →
      ⊥ < Filter.liminf (fun z => (h z : EReal)) (𝓝[G] ζ) ∧
      Filter.limsup V (𝓝[G] ζ) < ⊤ ∧
      Filter.limsup V (𝓝[G] ζ) ≤ Filter.liminf (fun z => (h z : EReal)) (𝓝[G] ζ) := by
  dsimp only
  let G := U ∩ (PParabolic.euclideanBall ρ ×ˢ Ioo 0 η)
  intro ζ hζ hζη
  let : (𝓝[G] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hζ)
  have hhlim : Filter.liminf (fun z => (h z : EReal)) (𝓝[G] ζ) = (h ζ : EReal) := by
    have hhT : Tendsto (fun z => (h z : EReal)) (𝓝[G] ζ) (𝓝 (h ζ : EReal)) :=
      (continuous_coe_real_ereal.comp hh).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact hhT.liminf_eq
  have hVlim : Filter.limsup V (𝓝[G] ζ) ≤ (M : EReal) :=
    Filter.limsup_le_of_le (h := Filter.eventually_of_mem self_mem_nhdsWithin
      (fun z hz => hVupper z hz.1))
  refine ⟨?_, hVlim.trans_lt (EReal.coe_lt_top M), ?_⟩
  · rw [hhlim]
    exact EReal.bot_lt_coe _
  · rw [hhlim]
    obtain ⟨_hcl,hsp,ht,hcases⟩ := PParabolic.Boundary.Internal.Comparison.future_cylinder_boundary_cases U hU ρ η ζ hζ hζη
    rcases hcases with hfront | ⟨hζU,hbottom | hspSide⟩
    · have hlimV : Filter.limsup V (𝓝[G] ζ) ≤ (g ⟨ζ,hfront⟩ : EReal) := by
        apply (Filter.limsup_le_iff).2
        intro c hc
        exact (((Filter.limsup_le_iff).1 (hV.2.2 ⟨ζ,hfront⟩)) c hc).filter_mono
          (nhdsWithin_mono ζ (show G ⊆ U from inter_subset_left))
      have hsmall : ψ ζ ≤ ε := hψsmall ζ hsp ht hζη.le
      have hcap : ε ≤ h ζ := hbelow ζ ht
      exact hlimV.trans (EReal.coe_le_coe_iff.mpr (by rw [hg]; exact hsmall.trans hcap))
    · have hVusc : UpperSemicontinuousOn V U := by
        have hh' := (continuous_neg : Continuous (fun a : EReal => -a)).comp_lowerSemicontinuousOn_antitone
          hV.1.1 EReal.neg_strictAnti.antitone
        have he : (fun a : EReal => -a) ∘ (fun z => -V z) = V := by
          funext z
          exact neg_neg (V z)
        rw [he] at hh'
        exact hh'
      have hlimU : Filter.limsup V (𝓝[U] ζ) ≤ V ζ :=
        upperSemicontinuousWithinAt_iff_limsup_le.mp (hVusc ζ hζU)
      have hlimG : Filter.limsup V (𝓝[G] ζ) ≤ V ζ := by
        apply (Filter.limsup_le_iff).2
        intro c hc
        exact (((Filter.limsup_le_iff).1 hlimU) c hc).filter_mono
          (nhdsWithin_mono ζ (show G ⊆ U from inter_subset_left))
      have hVw : V ζ ≤ w ζ := by
        rw [hw]
        exact le_iSup (fun v : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U g => v.1 ζ) ⟨V,hV⟩
      exact ((hlimG.trans hVw).trans (hwslice ζ hζU hbottom hsp)).trans
        (EReal.coe_le_coe_iff.mpr (hbelow ζ ht))
    · exact hVlim.trans (EReal.coe_le_coe_iff.mpr (hside ζ hspSide ht))

/-- Assuming `hV` belongs to the lower Perron class, `hw` is its lower
envelope, and `hVupper`, `hψsmall`, `hwslice`, and `hside` give the stated
bounds, the three boundary cases satisfy the displayed limsup inequalities. -/
private theorem future_cylinder_source_boundary_cases {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (g : ContinuousMap (frontier U) ℝ) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hg : ∀ ζ, g ζ = ψ ζ.val) (V : PParabolic.Space n × ℝ → EReal)
    (hV : V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U g)
    (w : PParabolic.Space n × ℝ → EReal) (hw : w = PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g)
    (h : PParabolic.Space n × ℝ → ℝ) (ρ η ε M : ℝ)
    (hVupper : ∀ z ∈ U, V z ≤ (M : EReal))
    (hψsmall : ∀ z, PParabolic.spatialLength z.1 ≤ ρ → 0 ≤ z.2 → z.2 ≤ η → ψ z ≤ ε)
    (hwslice : ∀ z ∈ U, z.2 = 0 → PParabolic.spatialLength z.1 ≤ ρ → w z ≤ (ε : EReal))
    (hside : ∀ z, PParabolic.spatialLength z.1 = ρ → 0 ≤ z.2 → M ≤ h z) :
    let G := U ∩ (PParabolic.euclideanBall ρ ×ˢ Ioo 0 η)
    ∀ ζ ∈ frontier G, ζ.2 < η →
      (ζ ∈ frontier U →
        Filter.limsup V (𝓝[G] ζ) ≤ (ψ ζ : EReal) ∧ ψ ζ ≤ ε) ∧
      (ζ ∈ U → ζ.2 = 0 →
        Filter.limsup V (𝓝[G] ζ) ≤ V ζ ∧ V ζ ≤ w ζ ∧ w ζ ≤ (ε : EReal)) ∧
      (PParabolic.spatialLength ζ.1 = ρ → Filter.limsup V (𝓝[G] ζ) ≤ (M : EReal) ∧ M ≤ h ζ) := by
  dsimp only
  let G := U ∩ (PParabolic.euclideanBall ρ ×ˢ Ioo 0 η)
  intro ζ hζ hζη
  obtain ⟨_hcl,hsp,ht,_hcases⟩ := PParabolic.Boundary.Internal.Comparison.future_cylinder_boundary_cases U hU ρ η ζ hζ hζη
  have hVlim : Filter.limsup V (𝓝[G] ζ) ≤ (M : EReal) :=
    Filter.limsup_le_of_le (h := Filter.eventually_of_mem self_mem_nhdsWithin
      (fun z hz => hVupper z hz.1))
  refine ⟨?_,?_,?_⟩
  · intro hfront
    have hlimV : Filter.limsup V (𝓝[G] ζ) ≤ (g ⟨ζ,hfront⟩ : EReal) := by
      apply (Filter.limsup_le_iff).2
      intro c hc
      exact (((Filter.limsup_le_iff).1 (hV.2.2 ⟨ζ,hfront⟩)) c hc).filter_mono
        (nhdsWithin_mono ζ (show G ⊆ U from inter_subset_left))
    rw [hg] at hlimV
    exact ⟨hlimV,hψsmall ζ hsp ht hζη.le⟩
  · intro hζU hbottom
    have hVusc : UpperSemicontinuousOn V U := by
      have hh' := (continuous_neg : Continuous (fun a : EReal => -a)).comp_lowerSemicontinuousOn_antitone
        hV.1.1 EReal.neg_strictAnti.antitone
      have he : (fun a : EReal => -a) ∘ (fun z => -V z) = V := by
        funext z
        exact neg_neg (V z)
      rw [he] at hh'
      exact hh'
    have hlimU : Filter.limsup V (𝓝[U] ζ) ≤ V ζ :=
      upperSemicontinuousWithinAt_iff_limsup_le.mp (hVusc ζ hζU)
    have hlimG : Filter.limsup V (𝓝[G] ζ) ≤ V ζ := by
      apply (Filter.limsup_le_iff).2
      intro c hc
      exact (((Filter.limsup_le_iff).1 hlimU) c hc).filter_mono
        (nhdsWithin_mono ζ (show G ⊆ U from inter_subset_left))
    have hVw : V ζ ≤ w ζ := by
      rw [hw]
      exact le_iSup (fun v : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U g => v.1 ζ) ⟨V,hV⟩
    exact ⟨hlimG,hVw,hwslice ζ hζU hbottom hsp⟩
  · intro hspSide
    exact ⟨hVlim,hside ζ hspSide ht⟩

/-- Assuming `hreg` makes the origin Perron-regular for the negative-time part,
the literal Perron envelopes admit the stated future-cylinder comparison. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.past_regularity_future_comparison_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hne : U.Nonempty) (hopen : IsOpen U)
    (hbdd : Bornology.IsBounded U) (hξ : ((0 : PParabolic.Space n),0) ∈ frontier U)
    (hξpast : ((0 : PParabolic.Space n),0) ∈ frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U))
    (hreg : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U) ⟨((0 : PParabolic.Space n),0),hξpast⟩) :
    let distE : (PParabolic.Space n × ℝ) × (PParabolic.Space n × ℝ) → ℝ := fun a =>
      Real.sqrt (PParabolic.spatialLength (a.1.1-a.2.1)^2+(a.1.2-a.2.2)^2)
    let L := sSup (distE '' (U ×ˢ U))
    let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
      (j : ℝ)*((p.val-1)/p.val)*PParabolic.spatialLength z.1^(p.val/(p.val-1)) +
        (j : ℝ)^(p.val-1)*((n : ℝ)/(2*L))*z.2^2
    ∃ w : ℕ → PParabolic.Space n × ℝ → EReal, ∀ j,
      ∃ g : ContinuousMap (frontier U) ℝ, (∀ ζ, g ζ = ψ j ζ.val) ∧
        w j = PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g ∧
        ∃ M : ℝ, (∃ z ∈ closure U, ψ j z = M) ∧ (∀ z ∈ closure U, ψ j z ≤ M) ∧
          (∀ V, V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U g → ∀ z ∈ U, V z ≤ (M : EReal)) ∧
          (∀ ε : ℝ, 0 < ε → ∃ ρ η ℓ : ℝ, 0 < ρ ∧ 0 < η ∧ 0 < ℓ ∧
            (∀ z, PParabolic.spatialLength z.1 ≤ ρ → 0 ≤ z.2 → z.2 ≤ η → ψ j z ≤ ε) ∧
            (∀ z ∈ U, z.2 = 0 → PParabolic.spatialLength z.1 ≤ ρ → w j z ≤ (ε : EReal)) ∧
            let G := U ∩ (PParabolic.euclideanBall ρ ×ˢ Ioo 0 η)
            let h : PParabolic.Space n × ℝ → ℝ := fun z =>
              ε + ((p.val-1)/p.val)*ℓ*PParabolic.spatialLength z.1^(p.val/(p.val-1)) +
                (n : ℝ)*ℓ^(p.val-1)*z.2
            PParabolic.IsPParabolic p univ h ∧
            PParabolic.IsSuperparabolic p G (fun z => (h z : EReal)) ∧
            (∀ z, PParabolic.spatialLength z.1 = ρ → 0 ≤ z.2 → M ≤ h z) ∧
            (∀ V, V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U g →
              (∀ ζ ∈ frontier G, ζ.2 < η →
                ⊥ < Filter.liminf (fun z => (h z : EReal)) (𝓝[G] ζ) ∧
                Filter.limsup V (𝓝[G] ζ) < ⊤ ∧
                Filter.limsup V (𝓝[G] ζ) ≤ Filter.liminf (fun z => (h z : EReal)) (𝓝[G] ζ)) ∧
              (∀ ζ ∈ frontier G, ζ.2 < η →
                (ζ ∈ frontier U → Filter.limsup V (𝓝[G] ζ) ≤ (ψ j ζ : EReal) ∧ ψ j ζ ≤ ε) ∧
                (ζ ∈ U → ζ.2 = 0 → Filter.limsup V (𝓝[G] ζ) ≤ V ζ ∧ V ζ ≤ w j ζ ∧ w j ζ ≤ (ε : EReal)) ∧
                (PParabolic.spatialLength ζ.1 = ρ → Filter.limsup V (𝓝[G] ζ) ≤ (M : EReal) ∧ M ≤ h ζ)) ∧
              (∀ z ∈ G, V z ≤ (h z : EReal))) ∧
            (∀ z ∈ G, 0 ≤ w j z ∧ w j z ≤ (h z : EReal)) ∧
            Tendsto h (𝓝 ((0 : PParabolic.Space n),0)) (𝓝 ε) ∧
            Filter.limsup (w j) (𝓝[G] ((0 : PParabolic.Space n),0)) ≤ (ε : EReal)) ∧
          Tendsto (w j) (𝓝[U ∩ {z | 0 < z.2}] ((0 : PParabolic.Space n),0)) (𝓝 0) := by
  classical
  let distE : (PParabolic.Space n × ℝ) × (PParabolic.Space n × ℝ) → ℝ := fun a =>
      Real.sqrt (PParabolic.spatialLength (a.1.1-a.2.1)^2+(a.1.2-a.2.2)^2)
  let L := sSup (distE '' (U ×ˢ U))
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
      (j : ℝ)*((p.val-1)/p.val)*PParabolic.spatialLength z.1^(p.val/(p.val-1)) +
        (j : ℝ)^(p.val-1)*((n : ℝ)/(2*L))*z.2^2
  obtain ⟨_hL,_htime,_hdiv,w,hall⟩ :=
    PParabolic.Boundary.Internal.Comparison.past_regularity_first_paragraph_source hn p hp U hne hopen hbdd hξ hξpast hreg
  refine ⟨w,?_⟩
  intro j
  obtain ⟨hc,_hsub,_hnon,_hflux,_hdivj,_heq,_hineq,g,hg,_hclass,hw,_horder,hwnon,_hcont,_hpara,_hpast,_hslicePoint,hslice⟩ := hall j
  obtain ⟨M,hMatt,hM,hMclass,hVupper⟩ := Wiener.Comparison.source_data_competitors_maximum hn p hp U hne hopen hbdd (ψ j) hc.continuous g hg
  have hψzero : ψ j ((0 : PParabolic.Space n),0) = 0 := by
    have hz : PParabolic.HilbertVec.ofVec (0 : PParabolic.Space n) = 0 := by
      apply PiLp.ext
      intro i
      rfl
    simp [ψ,PParabolic.Analysis.spatialLength_eq_norm,hz,Real.zero_rpow
      (ne_of_gt (lt_trans zero_lt_one (PParabolic.Equation.Internal.Comparison.bottom_power_exponent_one_lt p)))]
  have hεprop : ∀ ε : ℝ, 0 < ε → ∃ ρ η ℓ : ℝ, 0 < ρ ∧ 0 < η ∧ 0 < ℓ ∧
      (∀ z, PParabolic.spatialLength z.1 ≤ ρ → 0 ≤ z.2 → z.2 ≤ η → ψ j z ≤ ε) ∧
      (∀ z ∈ U, z.2 = 0 → PParabolic.spatialLength z.1 ≤ ρ → w j z ≤ (ε : EReal)) ∧
      let G := U ∩ (PParabolic.euclideanBall ρ ×ˢ Ioo 0 η)
      let h : PParabolic.Space n × ℝ → ℝ := fun z =>
        ε + ((p.val-1)/p.val)*ℓ*PParabolic.spatialLength z.1^(p.val/(p.val-1)) +
          (n : ℝ)*ℓ^(p.val-1)*z.2
      PParabolic.IsPParabolic p univ h ∧
      PParabolic.IsSuperparabolic p G (fun z => (h z : EReal)) ∧
      (∀ z, PParabolic.spatialLength z.1 = ρ → 0 ≤ z.2 → M ≤ h z) ∧
      (∀ V, V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U g →
        (∀ ζ ∈ frontier G, ζ.2 < η →
          ⊥ < Filter.liminf (fun z => (h z : EReal)) (𝓝[G] ζ) ∧
          Filter.limsup V (𝓝[G] ζ) < ⊤ ∧
          Filter.limsup V (𝓝[G] ζ) ≤ Filter.liminf (fun z => (h z : EReal)) (𝓝[G] ζ)) ∧
        (∀ ζ ∈ frontier G, ζ.2 < η →
          (ζ ∈ frontier U → Filter.limsup V (𝓝[G] ζ) ≤ (ψ j ζ : EReal) ∧ ψ j ζ ≤ ε) ∧
          (ζ ∈ U → ζ.2 = 0 → Filter.limsup V (𝓝[G] ζ) ≤ V ζ ∧ V ζ ≤ w j ζ ∧ w j ζ ≤ (ε : EReal)) ∧
          (PParabolic.spatialLength ζ.1 = ρ → Filter.limsup V (𝓝[G] ζ) ≤ (M : EReal) ∧ M ≤ h ζ)) ∧
        (∀ z ∈ G, V z ≤ (h z : EReal))) ∧
      (∀ z ∈ G, 0 ≤ w j z ∧ w j z ≤ (h z : EReal)) ∧
      Tendsto h (𝓝 ((0 : PParabolic.Space n),0)) (𝓝 ε) ∧
      Filter.limsup (w j) (𝓝[G] ((0 : PParabolic.Space n),0)) ≤ (ε : EReal) := by
    intro ε hε
    obtain ⟨ρ,η,hρ,hη,hψsmall,hwslice⟩ := Wiener.Comparison.past_future_small_cylinder U (ψ j) hc.continuous hψzero (w j) hslice ε hε
    let G := U ∩ (PParabolic.euclideanBall ρ ×ˢ Ioo 0 η)
    have hG : IsOpen G := hopen.inter ((PParabolic.Analysis.isOpen_euclideanBall ρ).prod isOpen_Ioo)
    obtain ⟨ℓ,hℓ,hpara,hsuper,hside,hlim⟩ := Wiener.Comparison.future_source_barrier_superparabolic hn p G hG ε ρ M hε hρ
    let h : PParabolic.Space n × ℝ → ℝ := fun z =>
      ε + ((p.val-1)/p.val)*ℓ*PParabolic.spatialLength z.1^(p.val/(p.val-1)) +
        (n : ℝ)*ℓ^(p.val-1)*z.2
    have hbelow (z : PParabolic.Space n × ℝ) (hz : 0 ≤ z.2) : ε ≤ h z := by
      have hA : 0 ≤ (p.val-1)/p.val := div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le
      have hx : 0 ≤ PParabolic.spatialLength z.1^(p.val/(p.val-1)) := Real.rpow_nonneg
        (by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _) _
      have ht : 0 ≤ (n : ℝ)*ℓ^(p.val-1)*z.2 :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg hℓ.le _)) hz
      dsimp [h]
      nlinarith [mul_nonneg (mul_nonneg hA hℓ.le) hx]
    have hcmp (V : PParabolic.Space n × ℝ → EReal) (hV : V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U g) :
        (∀ ζ ∈ frontier G, ζ.2 < η →
          ⊥ < Filter.liminf (fun z => (h z : EReal)) (𝓝[G] ζ) ∧
          Filter.limsup V (𝓝[G] ζ) < ⊤ ∧
          Filter.limsup V (𝓝[G] ζ) ≤ Filter.liminf (fun z => (h z : EReal)) (𝓝[G] ζ)) ∧
        (∀ ζ ∈ frontier G, ζ.2 < η →
          (ζ ∈ frontier U → Filter.limsup V (𝓝[G] ζ) ≤ (ψ j ζ : EReal) ∧ ψ j ζ ≤ ε) ∧
          (ζ ∈ U → ζ.2 = 0 → Filter.limsup V (𝓝[G] ζ) ≤ V ζ ∧ V ζ ≤ w j ζ ∧ w j ζ ≤ (ε : EReal)) ∧
          (PParabolic.spatialLength ζ.1 = ρ → Filter.limsup V (𝓝[G] ζ) ≤ (M : EReal) ∧ M ≤ h ζ)) ∧
        ∀ z ∈ G, V z ≤ (h z : EReal) := by
      have hh : Continuous h := continuousOn_univ.mp hpara.1
      have hbd := Wiener.Comparison.future_cylinder_competitor_boundary hn p U hopen g (ψ j) hg V hV (w j) hw h hh
        ρ η ε M (hVupper V hV) hψsmall hwslice hbelow hside
      have hsubG : PParabolic.IsSubparabolic p G V :=
        Wiener.Comparison.future_superparabolic_restrict_open hV.1 hG inter_subset_left
      have hc := PParabolic.Dirichlet.Internal.Comparison.open_set_superparabolic_comparison_source hn p hp G hG
        (hbdd.subset inter_subset_left) (fun z => (h z : EReal)) V hsuper hsubG η hbd
      have hcases := Wiener.Comparison.future_cylinder_source_boundary_cases hn p U hopen g (ψ j) hg V hV (w j) hw h
        ρ η ε M (hVupper V hV) hψsmall hwslice hside
      exact ⟨hbd,hcases,fun z hz => hc z hz hz.2.2.2⟩
    have hwbound (z : PParabolic.Space n × ℝ) (hz : z ∈ G) : w j z ≤ (h z : EReal) := by
      rw [hw]
      change (⨆ v : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U g, v.1 z) ≤ (h z : EReal)
      apply iSup_le
      intro v
      exact (hcmp v.1 v.2).2.2 z hz
    have hbound (z : PParabolic.Space n × ℝ) (hz : z ∈ G) : 0 ≤ w j z ∧ w j z ≤ (h z : EReal) :=
      ⟨hwnon z hz.1,hwbound z hz⟩
    have hlimsup : Filter.limsup (w j) (𝓝[G] ((0 : PParabolic.Space n),0)) ≤ (ε : EReal) := by
      apply (Filter.limsup_le_iff).2
      intro c hc
      have hT : Tendsto (fun z => (h z : EReal)) (𝓝[G] ((0 : PParabolic.Space n),0)) (𝓝 (ε : EReal)) :=
        (continuous_coe_real_ereal.tendsto ε).comp (hlim.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin,hT.eventually (Iio_mem_nhds hc)] with z hz hh
      exact lt_of_le_of_lt (hwbound z hz) hh
    exact ⟨ρ,η,ℓ,hρ,hη,hℓ,hψsmall,hwslice,hpara,hsuper,hside,hcmp,hbound,hlim,hlimsup⟩
  refine ⟨g,hg,hw,M,hMatt,hM,hVupper,hεprop,?_⟩
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact lt_of_lt_of_le hb (hwnon z hz.1)
  · intro b hb
    obtain ⟨δ,hδ0,hδb⟩ := EReal.exists_between_coe_real hb
    have hδ : 0 < δ := EReal.coe_pos.mp hδ0
    let ε := δ/2
    have hε : 0 < ε := half_pos hδ
    obtain ⟨ρ,η,ℓ,hρ,hη,_hℓ,_hψsmall,_hwslice,_hpara,_hsuper,_hside,_hcmp,hbound,hlim,_hlimsup⟩ := hεprop ε hε
    let G := U ∩ (PParabolic.euclideanBall ρ ×ˢ Ioo 0 η)
    let h : PParabolic.Space n × ℝ → ℝ := fun z =>
      ε + ((p.val-1)/p.val)*ℓ*PParabolic.spatialLength z.1^(p.val/(p.val-1)) +
        (n : ℝ)*ℓ^(p.val-1)*z.2
    let N : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall ρ ×ˢ Iio η
    have hNopen : IsOpen N := (PParabolic.Analysis.isOpen_euclideanBall ρ).prod isOpen_Iio
    have hNzero : ((0 : PParabolic.Space n),0) ∈ N := by
      constructor
      · change PParabolic.spatialLength (0 : PParabolic.Space n) < ρ
        have hz : PParabolic.HilbertVec.ofVec (0 : PParabolic.Space n) = 0 := by
          apply PiLp.ext
          intro i
          rfl
        simpa [PParabolic.Analysis.spatialLength_eq_norm,hz] using hρ
      · exact hη
    have hN : N ∈ 𝓝 ((0 : PParabolic.Space n),0) := hNopen.mem_nhds hNzero
    have hGevent : ∀ᶠ z in 𝓝[U ∩ {z | 0 < z.2}] ((0 : PParabolic.Space n),0), z ∈ G := by
      have hNe : ∀ᶠ z in 𝓝[U ∩ {z | 0 < z.2}] ((0 : PParabolic.Space n),0), z ∈ N :=
        (Filter.eventually_of_mem hN (fun _ hz => hz)).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin,hNe] with z hz hNz
      exact ⟨hz.1,hNz.1,hz.2,hNz.2⟩
    have hεδ : ε < δ := by dsimp [ε]; linarith
    have hT : Tendsto (fun z => (h z : EReal)) (𝓝[U ∩ {z | 0 < z.2}] ((0 : PParabolic.Space n),0))
        (𝓝 (ε : EReal)) :=
      (continuous_coe_real_ereal.tendsto ε).comp (hlim.mono_left nhdsWithin_le_nhds)
    have hTev := hT.eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr hεδ))
    filter_upwards [hGevent,hTev] with z hzG hzT
    exact lt_trans (lt_of_le_of_lt (hbound z hzG).2 hzT) hδb

private theorem past_superparabolic_congr_on {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (he : EqOn v w U) : PParabolic.IsSuperparabolic p U w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfin⟩
    exact ⟨hz, he hz ▸ hfin⟩
  · intro a b s t hab hst hcl h hcont hpara hbd z hz
    rw [← he (hcl (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hcl h hcont hpara _ z hz
    intro y hy
    rw [he (hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))]
    exact hbd y hy


/-- Assuming `hreg` makes the origin Perron-regular for the negative-time part,
the Perron envelopes have the all-time zero limit and form a strong barrier
family. -/
private theorem past_regularity_final_paragraph_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hne : U.Nonempty) (hopen : IsOpen U)
    (hbdd : Bornology.IsBounded U) (hξ : ((0 : PParabolic.Space n),0) ∈ frontier U)
    (hξpast : ((0 : PParabolic.Space n),0) ∈ frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U))
    (hreg : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U) ⟨((0 : PParabolic.Space n),0),hξpast⟩) :
    let distE : (PParabolic.Space n × ℝ) × (PParabolic.Space n × ℝ) → ℝ := fun a =>
      Real.sqrt (PParabolic.spatialLength (a.1.1-a.2.1)^2+(a.1.2-a.2.2)^2)
    let L := sSup (distE '' (U ×ˢ U))
    let d : PParabolic.Space n × ℝ → ℝ := fun z =>
      ((p.val-1)/p.val)*PParabolic.spatialLength z.1^(p.val/(p.val-1)) + (n : ℝ)/(2*L)*z.2^2
    let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
      (j : ℝ)*((p.val-1)/p.val)*PParabolic.spatialLength z.1^(p.val/(p.val-1)) +
        (j : ℝ)^(p.val-1)*((n : ℝ)/(2*L))*z.2^2
    0 < L ∧ Continuous d ∧ (∀ z, 0 ≤ d z ∧ (d z = 0 ↔ z = ((0 : PParabolic.Space n),0))) ∧
    ∃ w : ℕ → PParabolic.Space n × ℝ → EReal,
      (∀ j, ∃ g : ContinuousMap (frontier U) ℝ, (∀ ζ, g ζ = ψ (j+1) ζ.val) ∧
        w j = PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g ∧
        Tendsto (w j) (𝓝[U] ((0 : PParabolic.Space n),0)) (𝓝 0) ∧
        (∀ z ∈ U, ((min ((j+1 : ℕ) : ℝ) (((j+1 : ℕ) : ℝ)^(p.val-1))*d z : ℝ) : EReal) ≤
          (ψ (j+1) z : EReal) ∧ (ψ (j+1) z : EReal) ≤ w j z)) ∧
      (∀ k : ℕ, 1 ≤ k → ∃ j, ∀ z ∈ U, ((k : ℝ)*d z : EReal) ≤ w j z) ∧
      PParabolic.Supersolutions.Internal.Comparison.IsStrongBarrierFamily p U ((0 : PParabolic.Space n),0) w ∧
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ⟨((0 : PParabolic.Space n),0),hξ⟩ := by
  classical
  let distE : (PParabolic.Space n × ℝ) × (PParabolic.Space n × ℝ) → ℝ := fun a =>
      Real.sqrt (PParabolic.spatialLength (a.1.1-a.2.1)^2+(a.1.2-a.2.2)^2)
  let L := sSup (distE '' (U ×ˢ U))
  let d : PParabolic.Space n × ℝ → ℝ := fun z =>
      ((p.val-1)/p.val)*PParabolic.spatialLength z.1^(p.val/(p.val-1)) + (n : ℝ)/(2*L)*z.2^2
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
      (j : ℝ)*((p.val-1)/p.val)*PParabolic.spatialLength z.1^(p.val/(p.val-1)) +
        (j : ℝ)^(p.val-1)*((n : ℝ)/(2*L))*z.2^2
  obtain ⟨hL,_htime,_hdiv,w₁,hfirst⟩ :=
    PParabolic.Boundary.Internal.Comparison.past_regularity_first_paragraph_source hn p hp U hne hopen hbdd hξ hξpast hreg
  obtain ⟨w₂,hfuture⟩ := PParabolic.Boundary.Internal.Comparison.past_regularity_future_comparison_source hn p hp U hne hopen hbdd hξ hξpast hreg
  have heq (j : ℕ) : w₁ j = w₂ j := by
    obtain ⟨_hc,_hs,_hn,_hf,_hd,_he,_hi,g₁,hg₁,_hcl,hw₁,_ho,_hnn,_hcont,_hp,_ht,_hsz,_hsl⟩ := hfirst j
    obtain ⟨g₂,hg₂,hw₂,_M,_hatt,_hmax,_hbound,_heps,_hfut⟩ := hfuture j
    have hgg : g₁ = g₂ := by
      apply ContinuousMap.ext
      intro ζ
      rw [hg₁ ζ,hg₂ ζ]
    rw [hw₁,hw₂,hgg]
  let w : ℕ → PParabolic.Space n × ℝ → EReal := fun j => w₂ (j+1)
  have hd : Continuous d ∧ (∀ z, 0 ≤ d z ∧ (d z = 0 ↔ z = ((0 : PParabolic.Space n),0))) := by
    simpa only [sub_zero] using PParabolic.Boundary.Internal.Comparison.barrier_distance_source hn p (0 : PParabolic.Space n) 0 L hL
  have hnot : ((0 : PParabolic.Space n),0) ∉ U := by
    rw [hopen.frontier_eq] at hξ
    exact hξ.2
  have hjoin (j : ℕ) : Tendsto (w j) (𝓝[U] ((0 : PParabolic.Space n),0)) (𝓝 0) := by
    obtain ⟨_hc,_hs,_hn,_hf,_hd,_he,_hi,_g,_hg,_hcl,_hw,_ho,_hnn,_hcont,_hp,hpast,_hsz,hslice⟩ := hfirst (j+1)
    obtain ⟨_g₂,_hg₂,_hw₂,_M,_hatt,_hmax,_hbound,_heps,hfut⟩ := hfuture (j+1)
    rw [heq (j+1)] at hpast hslice
    have hunion : U = (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U ∪ (U ∩ {z | z.2 = 0})) ∪ (U ∩ {z | 0 < z.2}) := by
      ext z
      simp only [mem_union,mem_inter_iff,mem_ofPred_eq,PParabolic.Supersolutions.Internal.Comparison.negativeTimePart]
      constructor
      · intro hz
        rcases lt_trichotomy z.2 0 with hlt | he | hgt
        · exact Or.inl (Or.inl ⟨hz,hlt⟩)
        · exact Or.inl (Or.inr ⟨hz,he⟩)
        · exact Or.inr ⟨hz,hgt⟩
      · rintro ((⟨hz,_⟩ | ⟨hz,_⟩) | ⟨hz,_⟩) <;> exact hz
    rw [hunion,nhdsWithin_union,nhdsWithin_union]
    exact (hpast.sup hslice).sup hfut
  have hbound (j : ℕ) (z : PParabolic.Space n × ℝ) : (ψ (j+1) z : EReal) ≤ w j z := by
    obtain ⟨_hc,_hs,_hn,_hf,_hd,_he,_hi,_g,_hg,_hcl,_hw,horder,_hnn,_hcont,_hp,_ht,_hsz,_hsl⟩ := hfirst (j+1)
    change (ψ (j+1) z : EReal) ≤ w₂ (j+1) z
    rw [← heq (j+1)]
    exact horder z
  have hcont (j : ℕ) : ContinuousOn (w j) U := by
    obtain ⟨_hc,_hs,_hn,_hf,_hd,_he,_hi,_g,_hg,_hcl,_hw,_ho,_hnn,hcont,_hp,_ht,_hsz,_hsl⟩ := hfirst (j+1)
    rw [heq (j+1)] at hcont
    exact hcont
  have hsuper (j : ℕ) : PParabolic.IsSuperparabolic p U (w j) := by
    obtain ⟨_hc,_hs,_hn,_hf,_hd,_he,_hi,_g,_hg,_hcl,_hw,_ho,_hnn,_hcont,⟨H,hH,hident⟩,_ht,_hsz,_hsl⟩ := hfirst (j+1)
    have hweak : PParabolic.IsWeakSupersolution p U H := by
      rcases hH.2 with ⟨hloc,G,hG,he⟩
      exact ⟨hloc,G,hG,fun φ _ => (he φ).symm.le⟩
    have hs := PParabolic.Boundary.Internal.Comparison.continuous_weak_supersolution_is_superparabolic hn p U hopen H hH.1 hweak
    apply past_superparabolic_congr_on hs
    intro z hz
    change (H z : EReal) = w₂ (j+1) z
    rw [← heq (j+1)]
    exact hident z hz
  have hgrowth : ∀ k : ℕ, 1 ≤ k → ∃ j, ∀ z ∈ U, ((k : ℝ)*d z : EReal) ≤ w j z := by
    intro k _hk
    have hlim : Tendsto (fun j : ℕ => min ((j+1 : ℕ) : ℝ)
        (((j+1 : ℕ) : ℝ)^(p.val-1))) atTop atTop :=
      (PParabolic.Boundary.Internal.Comparison.barrier_growth_factor_tendsto_atTop p).comp (tendsto_add_atTop_nat 1)
    obtain ⟨j,hj⟩ := (tendsto_atTop.1 hlim (k : ℝ)).exists
    refine ⟨j,?_⟩
    intro z hz
    have hmul := mul_le_mul_of_nonneg_right hj (hd.2 z).1
    have hψ := PParabolic.Boundary.Internal.Comparison.barrier_data_growth p (0 : PParabolic.Space n) 0 L (j+1 : ℝ) hL z
    have hψ' : min ((j+1 : ℕ) : ℝ) (((j+1 : ℕ) : ℝ)^(p.val-1))*d z ≤ ψ (j+1) z := by
      simpa [d,ψ] using hψ
    exact (EReal.coe_le_coe_iff.mpr (hmul.trans hψ')).trans (hbound j z)
  have hsep := PParabolic.Boundary.Internal.Comparison.strong_growth_boundary_separation U hbdd ((0 : PParabolic.Space n),0) d hd.1 hd.2 w
    (fun k => by
      by_cases hk : 1 ≤ k
      · exact hgrowth k hk
      · have hk0 : k = 0 := by omega
        subst k
        obtain ⟨j,hj⟩ := hgrowth 1 (by omega)
        refine ⟨j,?_⟩
        intro z hz
        have hn : (0 : ℝ) ≤ d z := (hd.2 z).1
        have hh : (d z : EReal) ≤ w j z := by simpa using hj z hz
        simpa using (EReal.coe_nonneg.mpr hn).trans hh)
  have hwpos (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : 0 < w j z := by
    have hneq : z ≠ ((0 : PParabolic.Space n),0) := fun he => hnot (he ▸ hz)
    have hp0 := PParabolic.Boundary.Internal.Comparison.barrier_data_pos hn p (0 : PParabolic.Space n) 0 L (j+1 : ℝ) hL (by positivity) z hneq
    have hpψ : 0 < ψ (j+1) z := by simpa only [ψ,Nat.cast_add,Nat.cast_one,sub_zero] using hp0
    exact (EReal.coe_pos.mpr hpψ).trans_le (hbound j z)
  have hstrong : PParabolic.Supersolutions.Internal.Comparison.IsStrongBarrierFamily p U ((0 : PParabolic.Space n),0) w := by
    refine ⟨⟨?_,hsep⟩,hcont,d,hd.1.continuousOn,?_,hgrowth⟩
    · intro j
      exact ⟨hwpos j,hsuper j,hjoin j⟩
    · intro z _hz
      exact hd.2 z
  have hregular := ((PParabolic.Boundary.Internal.Comparison.barrier_characterization_source hn p hp U hne hopen hbdd ((0 : PParabolic.Space n),0) hξ).2).mpr ⟨w,hstrong⟩
  refine ⟨hL,hd.1,hd.2,w,?_,hgrowth,hstrong,hregular⟩
  intro j
  obtain ⟨g,hg,hw,_M,_hatt,_hmax,_hb,_heps,_hf⟩ := hfuture (j+1)
  refine ⟨g,?_,hw,hjoin j,?_⟩
  · simpa only [ψ] using hg
  · intro z hz
    have hψ := PParabolic.Boundary.Internal.Comparison.barrier_data_growth p (0 : PParabolic.Space n) 0 L (j+1 : ℝ) hL z
    have hψ' : min ((j+1 : ℕ) : ℝ) (((j+1 : ℕ) : ℝ)^(p.val-1))*d z ≤ ψ (j+1) z := by
      simpa [d,ψ] using hψ
    exact ⟨EReal.coe_le_coe_iff.mpr hψ',hbound j z⟩

/-- Regularity for the negative-time part implies regularity for the full domain;
when the point is not on the negative-time boundary, the earliest-point case
also gives regularity for the full domain. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.past_regularity_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hne : U.Nonempty) (hopen : IsOpen U)
    (hbdd : Bornology.IsBounded U) (hξ : ((0 : PParabolic.Space n),0) ∈ frontier U) :
    (∀ hξpast : ((0 : PParabolic.Space n),0) ∈ frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U),
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U) ⟨((0 : PParabolic.Space n),0),hξpast⟩ →
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ⟨((0 : PParabolic.Space n),0),hξ⟩) ∧
    (((0 : PParabolic.Space n),0) ∉ frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U) →
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ⟨((0 : PParabolic.Space n),0),hξ⟩) := by
  constructor
  · intro hξpast hreg
    obtain ⟨_hL,_hdc,_hd,_w,_hpin,_hg,_hs,hregU⟩ :=
      Wiener.Comparison.past_regularity_final_paragraph_source hn p hp U hne hopen hbdd hξ hξpast hreg
    exact hregU
  · intro hnot
    apply (PParabolic.Boundary.Internal.Comparison.earliest_point_regular_source hn p hp U hne hopen hbdd (0 : PParabolic.Space n) 0 hξ).1
    exact hnot

end Wiener.Comparison
