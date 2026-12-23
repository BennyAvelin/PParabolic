/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.IntrinsicOneStepReduction
import PParabolic.Regularity.Degenerate.LogarithmicBandsReceiver
import PParabolic.Regularity.Hot.OneStep
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace Wiener.LocalEnergy.Weak.Raw
/-- Pointwise changes outside the open source leave the original weak data unchanged. -/
private theorem IsWeakSupersolutionOn.congr_on {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u v : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G) (hU : MeasurableSet U)
    (heq : EqOn u v U) : PParabolic.IsWeakSupersolutionWith p U v G := by
  have hae : u =ᵐ[volume.restrict U] v := by
    filter_upwards [ae_restrict_mem hU] with z hz
    exact heq hz
  refine ⟨⟨hu.1.1.congr hae, hu.1.2.1, ?_⟩, ?_⟩
  · intro D hD hc a b hab hQ
    have he := hu.1.2.2 D hD hc a b hab hQ
    apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := he) _ EventuallyEq.rfl)
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)] with z hz
    exact heq (hQ ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)
  · intro φ hφ
    have hi := hu.2 φ hφ
    apply hi.trans_eq
    apply integral_congr_ae
    filter_upwards [hae] with z hz
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Scaling
/-- The exact essential initial-time filter under a positive affine clock. -/
private theorem tendsto_affineTime_initialTrace_horizon (s : ℝ) {τ T : ℝ} (hτ : 0 < τ) :
    Tendsto (PParabolic.Equation.LocalEnergy.Scaling.affineTime s τ) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 T)
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s (s+τ*T)) := by
  have hmaps : MapsTo (PParabolic.Equation.LocalEnergy.Scaling.affineTime s τ) (Ioo (0:ℝ) T) (Ioo s (s+τ*T)) := by
    intro t ht
    exact ⟨lt_add_of_pos_right s (mul_pos hτ ht.1),
      by
        dsimp only [PParabolic.Equation.LocalEnergy.Scaling.affineTime]
        linarith only [mul_lt_mul_of_pos_left ht.2 hτ]⟩
  have hc : Continuous (PParabolic.Equation.LocalEnergy.Scaling.affineTime s τ) := by unfold PParabolic.Equation.LocalEnergy.Scaling.affineTime; fun_prop
  have ht : Tendsto (PParabolic.Equation.LocalEnergy.Scaling.affineTime s τ) (𝓝[Ioo (0:ℝ) T] 0)
      (𝓝[Ioo s (s+τ*T)] s) := by
    simpa only [PParabolic.Equation.LocalEnergy.Scaling.affineTime, mul_zero, add_zero] using
      (hc.continuousAt (x := 0)).continuousWithinAt.tendsto_nhdsWithin hmaps
  have hae := Measure.tendsto_ae_map (PParabolic.Equation.Internal.LocalEnergy.Scaling.measurable_affineTime s τ).aemeasurable
    (μ := (volume : Measure ℝ))
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.map_affineTime_volume s hτ,
    Measure.ae_ennreal_smul_measure_eq (by positivity)] at hae
  exact tendsto_inf.mpr ⟨ht.mono_left (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin 0 T),
    hae.mono_left (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_ae 0 T)⟩
end Wiener.LocalEnergy.Scaling

namespace Wiener.LocalEnergy.Degenerate
/-- Essential convergence at the initial endpoint gives its right Lebesgue average. -/
private theorem right_average_of_essential_initial_trace {T : ℝ} (hT : 0 < T)
    (f : ℝ → ℝ≥0∞) (hf : Tendsto f (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 T) (𝓝 0)) :
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*∫⁻ t in Ioo 0 h, f t)
      (𝓝[>] 0) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have he := ENNReal.tendsto_nhds_zero.mp hf ε hε
  change ∀ᶠ t in 𝓝[Ioo (0:ℝ) T] 0 ⊓ ae volume, f t ≤ ε at he
  obtain ⟨A,hA,B,hB,hsmall⟩ := Filter.eventually_inf.mp he
  obtain ⟨V,hV,hVA⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hA
  obtain ⟨d,hd,hdV⟩ := Metric.mem_nhds_iff.mp hV
  let e := min d T
  have hepos : 0 < e := lt_min hd hT
  filter_upwards [Ioo_mem_nhdsGT hepos] with h hh
  have hsmallAE : ∀ᵐ t ∂volume.restrict (Ioo 0 h), f t ≤ ε := by
    filter_upwards [ae_restrict_of_ae hB, ae_restrict_mem measurableSet_Ioo] with t htB ht
    apply hsmall t ⟨hVA ⟨hdV ?_, ht.1, ?_⟩, htB⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans (hh.2.trans_le (min_le_left d T))
    · exact ht.2.trans (hh.2.trans_le (min_le_right d T))
  calc
    _ ≤ ENNReal.ofReal h⁻¹*∫⁻ _t in Ioo 0 h, ε :=
      mul_le_mul' le_rfl (lintegral_mono_ae hsmallAE)
    _ = ε := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
      calc
        ENNReal.ofReal h⁻¹*(ε*ENNReal.ofReal h) =
            (ENNReal.ofReal h⁻¹*ENNReal.ofReal h)*ε := by ac_rfl
        _ = ε := by
          rw [← ENNReal.ofReal_mul (inv_pos.mpr hh.1).le,
            inv_mul_cancel₀ hh.1.ne', ENNReal.ofReal_one, one_mul]
end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Scaling
/-- The actual L2 trace under a positive spatial and temporal affine change. -/
private theorem initial_trace_affine_l2_horizon {n : ℕ} (y : PParabolic.Space n) (s : ℝ)
    {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) (N T : ℝ)
    (D : Set (PParabolic.Space n)) (u : PParabolic.Space n × ℝ → ℝ) (u0 : PParabolic.Space n → ℝ)
    (ht : Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 2 (volume.restrict D))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s (s+τ*T)) (𝓝 0)) :
    Tendsto (fun t => eLpNorm
      (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u (x,t)-N⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)) 2
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D)))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 T) (𝓝 0) := by
  let B : ℝ≥0∞ := ENNReal.ofReal ((r^n)⁻¹)^(1/(2:ℝ≥0∞).toReal)
  have hB : B ≠ (∞ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg
    (by norm_num : (0:ℝ) ≤ 1/(2:ℝ≥0∞).toReal) ENNReal.ofReal_ne_top
  have heq (t : ℝ) :
      eLpNorm (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u (x,t)-N⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)) 2
        (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D)) =
      ‖N⁻¹‖ₑ*(B*eLpNorm (fun x => u (x,s+τ*t)-u0 x) 2 (volume.restrict D)) := by
    have hfun : (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u (x,t)-N⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)) =
        N⁻¹ • ((fun x => u (x,s+τ*t)-u0 x) ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r) := by
      funext x
      simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, Pi.smul_apply, smul_eq_mul,
        Function.comp_apply, mul_sub]
    rw [hfun, eLpNorm_const_smul, PParabolic.Equation.Internal.LocalEnergy.Scaling.eLpNorm_affineSpace y hr]
  have hlim := ht.comp (tendsto_affineTime_initialTrace_horizon s hτ)
  have h₁ := ENNReal.Tendsto.const_mul hlim
    (Or.inr hB : (0:ℝ≥0∞) ≠ 0 ∨ B ≠ ∞)
  have h₂ := ENNReal.Tendsto.const_mul h₁
    (Or.inr enorm_ne_top : B*(0:ℝ≥0∞) ≠ 0 ∨ ‖N⁻¹‖ₑ ≠ ∞)
  simpa only [heq, Function.comp_apply, PParabolic.Equation.LocalEnergy.Scaling.affineTime, mul_zero] using h₂

/-- Positivity and the original essential bound transport on the exact cylinder. -/
private theorem scaled_nonneg_memLp_on_ball {n : ℕ} (y : PParabolic.Space n) (s : ℝ)
    {r τ N : ℝ} (hr : 0 < r) (hτ : 0 < τ) (hN : 0 < N) (R T : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hnon : ∀ᵐ z ∂volume.restrict
      (PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*R) ×ˢ Ioo s (s+τ*T)), 0 ≤ u z)
    (hbound : MemLp u ∞ (volume.restrict
      (PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*R) ×ˢ Ioo s (s+τ*T)))) :
    (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo 0 T),
      0 ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u z) ∧
    MemLp (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u) ∞
      (volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo 0 T)) := by
  have hi := PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff y s hr hτ (PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*R))
    (Ioo (s+τ*0) (s+τ*T)) (fun z => 0 ≤ u z)
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball y hr, PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo s hτ] at hi
  simp only [mul_zero, add_zero, Measure.prod_restrict, ← Measure.volume_eq_prod] at hi
  have hn := hi.mpr hnon
  have hmem := (PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpaceTime_iff y s hr hτ (PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*R))
    (Ioo (s+τ*0) (s+τ*T)) u ∞).mpr (by
      simpa only [mul_zero, add_zero, Measure.prod_restrict, ← Measure.volume_eq_prod] using hbound)
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball y hr, PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo s hτ] at hmem
  simp only [Measure.prod_restrict, ← Measure.volume_eq_prod] at hmem
  refine ⟨?_, ?_⟩
  · filter_upwards [hn] with z hz
    exact mul_nonneg (inv_pos.mpr hN).le hz
  · change MemLp (N⁻¹ • (u ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ)) ∞ _
    exact hmem.const_smul N⁻¹
end Wiener.LocalEnergy.Scaling

namespace Wiener.LocalEnergy.Degenerate
/-- Assuming the weak supersolution (`hu`), nonnegative bounded data (`hnon`,
`hbound`), source energy paths (`hpaths`), the initial L² trace (`htrace`), and
the mass bound for the initial slice (`hdonor`), the solution has the stated positive lower
bound on a later cylinder. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_initial_trace_quarter_expansion {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∀ α : ℝ, α ∈ Ioo 0 1 → ∃ T μ : ℝ, 2 ≤ T ∧ 0 < μ ∧
    ∀ (N r s : ℝ) (y : PParabolic.Space n), 0 < N → 0 < r →
    let D := T*N^(2-p.val)*r^p.val
    let B := fun ρ : ℝ => {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < ρ}
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U → B (4*r) ×ˢ Ioo s (s+D) ⊆ U →
    ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (u0 : PParabolic.Space n → ℝ),
    PParabolic.IsWeakSupersolutionWith p U u G →
    (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) → MemLp u ∞ (volume.restrict U) →
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
      (B (4*r)) s (s+D) u G →
    (∀ ρ : ℝ, 0 < ρ → ρ < 4*r → MemLp u0 2 (volume.restrict (B ρ)) ∧
      Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 2 (volume.restrict (B ρ)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s (s+D)) (𝓝 0)) →
    ENNReal.ofReal α * volume (B r) ≤ volume {x : PParabolic.Space n | x ∈ B r ∧ N < u0 x} →
    ∀ᵐ z ∂volume.restrict (B (2*r) ×ˢ Ioo (s+D/4) (s+D)), μ*N ≤ u z := by
  obtain ⟨Cn, hCn, hBands⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_band_receiver_and_inverse_clock_chain (n := n) hn
  obtain ⟨J, centers, radii, tops, η, Cvol, cp, Ccut, Cenergy,
      hJ, hη, hCvol, hcp, hCcut, hCenergy, _hgeo, _htops, _hcover,
      _hreceiver, hBandsα⟩ := hBands p hp
  intro α hα
  obtain ⟨C, c, c1, ν, κ, M0, hC, hc, hc1, hν, hκ, hκeq, hM0, hDepth⟩ :=
    hBandsα α hα
  obtain ⟨_hPoincare, hDepth⟩ := hDepth
  obtain ⟨_hTid, hTD, hμ, _hplace4, _hplace2, _hsmallDepth, hForN⟩ :=
    hDepth M0 le_rfl
  let k : ℕ → ℝ := fun j => (2:ℝ)^(-(j:ℝ))
  let Tband : ℝ := 2*(k M0)^(2-p.val)
  let Qκ : ℝ → ℝ := fun t => (Real.exp (κ*(p.val-2)*t)-1)/(κ*(p.val-2))
  let S0 : ℝ := cp*α^(p.val+1)
  let T : ℝ := S0+Qκ (c^(2-p.val)*7*Tband/2)
  let μ : ℝ := c*(2:ℝ)^(-(M0:ℝ)-1)*Real.exp (-κ*c^(2-p.val)*7*Tband/2)
  change 2 ≤ T at hTD
  change 0 < μ at hμ
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) hTD
  refine ⟨T, μ, hTD, hμ, ?_⟩
  intro N r s y hN hr
  dsimp only
  intro U _hU hcontain u G u0 hu hnon hbound _hpaths htrace hdonor
  let τ : ℝ := N^(2-p.val)*r^p.val
  have hτ : 0 < τ := mul_pos (Real.rpow_pos_of_pos hN _) (Real.rpow_pos_of_pos hr _)
  have htime : s+T*N^(2-p.val)*r^p.val = s+τ*T := by dsimp only [τ]; ring
  rw [htime] at hcontain
  have hQopen : IsOpen (PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*4) ×ˢ Ioo s (s+τ*T)) :=
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y (r*4)).prod isOpen_Ioo
  have hQsub : PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*4) ×ˢ Ioo s (s+τ*T) ⊆ U := by
    simpa only [PParabolic.FunctionSpaces.quantitativePhysicalBall, mul_comm r 4] using hcontain
  have hraw := PParabolic.IsWeakSupersolutionWith.restrict_open hu hQsub hQopen
  have hscale : τ*N^(p.val-2)/r^p.val = 1 := by
    dsimp only [τ]
    rw [mul_assoc, mul_comm (r^p.val) _, ← mul_assoc,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.intrinsic_time_amplitude_balance p.val N hN]
    simpa only [one_mul] using div_self (Real.rpow_pos_of_pos hr p.val).ne'
  have hraw' : PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 T)
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u) (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s r τ N G) := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Scaling.raw_supersolution_scaled_ball p y s hr hτ hN hscale
    simpa only [mul_zero, add_zero] using hraw
  have hnonQ := hnon.filter_mono (ae_mono (Measure.restrict_mono hQsub le_rfl))
  have hboundQ := hbound.mono_measure (Measure.restrict_mono hQsub le_rfl)
  obtain ⟨hnonn, hboundn⟩ :=
    Wiener.LocalEnergy.Scaling.scaled_nonneg_memLp_on_ball y s hr hτ hN 4 T u hnonQ hboundQ
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    if z.2=0 then N⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r z.1)
    else PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u z
  have heq : EqOn (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u) v
      (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 T) := by
    intro z hz
    exact (if_neg hz.2.1.ne').symm
  have hae : PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u =ᵐ[volume.restrict
      (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 T)] v := by
    filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall 4).prod isOpen_Ioo).measurableSet]
      with z hz
    exact heq hz
  have hvraw := (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.congr_on (hu := hraw') ((PParabolic.Analysis.isOpen_euclideanBall 4).prod isOpen_Ioo).measurableSet heq)
  have hvnon : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 T), 0 ≤ v z := by
    filter_upwards [hnonn, hae] with z hz he
    rwa [← he]
  have hvbound := hboundn.ae_eq hae
  obtain ⟨hmem0, htr0⟩ := htrace (r*3) (by positivity) (by nlinarith only [hr])
  have hball3 : PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*3) =
      PParabolic.euclideanBall (n := n) 3 := PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball y hr 3
  have htr0' : Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 2
      (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*3))))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s (s+τ*T)) (𝓝 0) := by
    simpa only [PParabolic.FunctionSpaces.quantitativePhysicalBall, htime] using htr0
  have hnormtrace := Wiener.LocalEnergy.Scaling.initial_trace_affine_l2_horizon y s hr hτ N T
    (PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*3)) u u0 htr0'
  rw [hball3] at hnormtrace
  have hvzero (x : PParabolic.Space n) : v (x,0) = N⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x) := if_pos rfl
  have hmemv : MemLp (fun x => v (x,0)) 2 (volume.restrict (PParabolic.euclideanBall (n := n) 3)) := by
    have hm := ((PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff y hr (PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*3)) u0 2).mpr hmem0).const_smul N⁻¹
    rw [hball3] at hm
    change MemLp (fun x => N⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)) 2
      (volume.restrict (PParabolic.euclideanBall (n := n) 3)) at hm
    simpa only [hvzero] using hm
  have hvtrace : Tendsto (fun t => eLpNorm (fun x => v (x,t)-v (x,0)) 2
      (volume.restrict (PParabolic.euclideanBall (n := n) 3)))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 T) (𝓝 0) := by
    apply hnormtrace.congr'
    have ht0 : ∀ᶠ t : ℝ in 𝓝[Ioo (0:ℝ) T] 0, t ∈ Ioo 0 T := self_mem_nhdsWithin
    have ht := ht0.filter_mono (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin 0 T)
    filter_upwards [ht] with t ht
    congr 1
    funext x
    simp only [v, if_neg ht.1.ne', if_pos rfl]
  have hslice : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) v 0 1 := by
    refine ⟨hmemv, ?_⟩
    simpa only [zero_add, one_mul] using
      Wiener.LocalEnergy.Degenerate.right_average_of_essential_initial_trace hT _ hvtrace
  have hdonor' : ENNReal.ofReal α*volume (PParabolic.euclideanBall (n := n) 1) ≤
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ 1 < v (x,0)} := by
    have hd := PParabolic.Regularity.Internal.LocalEnergy.Scaling.initial_donor_affine y s τ α N hr hN
      (fun z : PParabolic.Space n × ℝ => u0 z.1) hdonor
    simpa only [hvzero, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue, PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using hd
  have hUnbox : PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (1^(2-p.val)*T) ⊆
      PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 T := by
    simp only [Real.one_rpow, one_mul, subset_refl]
  have hband := hForN 1 (by norm_num) _ ((PParabolic.Analysis.isOpen_euclideanBall 4).prod isOpen_Ioo)
    hUnbox v (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s r τ N G) hvraw hvnon hvbound hslice hdonor'
  rcases hband with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hquarter⟩
  have hquarter' : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo (T/4) T),
      μ ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ N u z := by
    have hqn : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo (T/4) T), μ ≤ v z := by
      simpa only [Real.one_rpow, one_mul, mul_one] using hquarter
    filter_upwards [hqn, ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall 2).prod isOpen_Ioo).measurableSet]
      with z hz hzQ
    have ht : 0 < z.2 := (div_pos hT (by norm_num)).trans hzQ.2.1
    simpa only [v, if_neg ht.ne'] using hz
  have hback := PParabolic.Regularity.Internal.LocalEnergy.Scaling.receiver_order_affine y s hr hτ hN (T/4) T μ u hquarter'
  have hquartertime : s+τ*(T/4) = s+(T*N^(2-p.val)*r^p.val)/4 := by dsimp only [τ]; ring
  simpa only [PParabolic.FunctionSpaces.quantitativePhysicalBall, mul_comm r 2, hquartertime, ← htime] using hback
end Wiener.LocalEnergy.Degenerate
