/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Degenerate.ColdTailMoment
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
import PParabolic.Regularity.Singular.Necessity.ExcessShiftSmoothing
import PParabolic.Regularity.Singular.GoodBottomComparisonSource
import PParabolic.Equation.Weak.Affine.AddConstant
import PParabolic.Regularity.Moser.Cutoff.Product
import PParabolic.Regularity.Entropy.Calculus.Holder
import PParabolic.Regularity.Degenerate.Cold.NegativeEnergy
import PParabolic.Regularity.Degenerate.PositiveLevelPersistence
import PParabolic.Regularity.Power.Distribution
import PParabolic.Regularity.Degenerate.Cold.ScaledMoments
import PParabolic.Regularity.Degenerate.Cold.Moments
import PParabolic.Regularity.Degenerate.Cold.GradientFactors
import PParabolic.Regularity.Degenerate.Cold.Gradient
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Degenerate

local notation3 "coldTail" => (fun {n : ℕ} (p sigma : ℝ) (u : PParabolic.Space n × ℝ → ℝ) =>
  ∀ k : ℝ, (8 : ℝ)^(1/sigma) ≤ k →
    ∀ᵐ t ∂volume.restrict (Ioo 0 ((2 : ℝ)^p)),
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ 8*k^(1+sigma) < u (x,t)} ≤
        ENNReal.ofReal (8*k^(-sigma))*volume (PParabolic.euclideanBall (n := n) 2))

local notation3 "coldMoment" => (fun {n : ℕ} (v : PParabolic.Space n × ℝ → ℝ) (R S q : ℝ) =>
  ∫ z in PParabolic.euclideanBall R ×ˢ Ioo 0 S, (v z)^q)


local notation3 "coldLocalL2Path" => (fun {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) =>
  ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) → closure E ⊆ D →
    ∀ t ∈ Ico a b,
      MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
      Tendsto (fun tau => eLpNorm (fun x => v (x,tau)-v (x,t)) 2
        (volume.restrict E)) (𝓝[Ico a b] t) (𝓝 0))

-- exponent selection, finite-measure power comparison,
-- literal affine pullback, reverse Holder, affine Jacobian, time restriction.
private theorem cold_mass_test_cutoff (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ eta : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) eta ∧ HasCompactSupport eta ∧
      tsupport eta ⊆ PParabolic.euclideanBall (n := n) (5/4) ∧
      (∀ x, 0 ≤ eta x ∧ eta x ≤ 1) ∧
      (∀ x ∈ PParabolic.euclideanBall (n := n) 1, eta x = 1) ∧
      (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient eta x‖ ≤ C) := by
  obtain ⟨K,hK0,hK⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_transition_derivative_bound
  let eta : PParabolic.Space n → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff 1 (5/4)
  let C : ℝ := 1+32*K
  have hC : 0 < C := by dsimp only [C]; positivity
  have heta : ContDiff ℝ (⊤ : ℕ∞) eta :=
    PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_spatialCutoff n 1 (5/4)
  have hetaCompact : HasCompactSupport eta :=
    PParabolic.Regularity.Internal.LocalEnergy.Moser.hasCompactSupport_spatialCutoff (by norm_num) (by norm_num)
  have hetaSupport : tsupport eta ⊆ PParabolic.euclideanBall (n := n) (5/4) :=
    PParabolic.Regularity.Internal.LocalEnergy.Moser.tsupport_spatialCutoff_subset (by norm_num) (by norm_num)
  have hetaRange : ∀ x, 0 ≤ eta x ∧ eta x ≤ 1 := by
    intro x
    exact PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_bounds 1 (5/4) x
  have hetaPlateau : ∀ x ∈ PParabolic.euclideanBall (n := n) 1, eta x = 1 := by
    intro x hx
    have hball : PParabolic.spatialLength x ≤ 1 := hx.le
    exact PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_one (by norm_num) (by norm_num) hball
  have hetaGrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient eta x‖ ≤ C := by
    intro x
    calc
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient eta x‖ ≤ 8*K/((5/4 : ℝ)-1) :=
        PParabolic.Regularity.Internal.LocalEnergy.Moser.norm_smoothSpatialGradient_spatialCutoff_le hK0 hK
          (by norm_num) (by norm_num) x
      _ = 32*K := by field_simp; ring
      _ ≤ C := by dsimp only [C]; linarith
  exact ⟨C,hC,eta,heta,hetaCompact,hetaSupport,hetaRange,hetaPlateau,hetaGrad⟩

-- genuine finite real flux integrability follows from
-- the Gradient theorem, the p-flux norm identity, and the bounded cutoff
-- gradient; this is used before any shrinking-time integral limit.

private theorem cold_mass_flux_integrable {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (sigma : ℝ) (hsigma : 0 < sigma)
    (eta : PParabolic.Space n → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (Ceta : ℝ) (hetaGrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient eta x‖ ≤ Ceta)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G)
    (htail : coldTail p.val sigma u) :
    let F := fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1)
    IntegrableOn F
      (PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo 0 1) := by
  obtain ⟨Cgrad,_hCgrad,hGradient⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_gradient_constant n hn p hp sigma hsigma
  have hGradientData := hGradient u G hu htail
  let Q0 := PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo (0 : ℝ) 1
  let Q := PParabolic.euclideanBall (n := n) (3/2) ×ˢ Ioo (0 : ℝ) 2
  let F : PParabolic.Space n × ℝ → ℝ := fun z =>
    inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1)
  obtain ⟨hFgradient,_hGradientBound⟩ := hGradientData
  have hQsub : Q0 ⊆ Q := by
    intro z hz
    refine ⟨?_,hz.2.1,by linarith only [hz.2.2]⟩
    have hx : PParabolic.spatialLength z.1 < 5/4 := hz.1
    change PParabolic.spatialLength z.1 < 3/2
    linarith only [hx]
  rcases PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_unscaled_gradient_data hp hu with
    ⟨hraw,_hpaths,_hlocal,_hbound⟩
  have hGsmQ0 : AEStronglyMeasurable G (volume.restrict Q0) :=
    hraw.1.2.1.mono_measure (Measure.restrict_mono hQsub le_rfl)
  have hgradCont : Continuous (PParabolic.FunctionSpaces.smoothSpatialGradient eta) := by
    apply (PParabolic.HilbertVec.ofVecL n).continuous.comp
    exact continuous_pi fun i =>
      (heta.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgradSm : AEStronglyMeasurable
      (fun z : PParabolic.Space n × ℝ => PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1)
      (volume.restrict Q0) :=
    (hgradCont.comp continuous_fst).aestronglyMeasurable
  have hFsm : AEStronglyMeasurable F (volume.restrict Q0) := by
    dsimp only [F]
    exact ((PParabolic.Equation.Internal.continuous_pFlux p).comp_aestronglyMeasurable hGsmQ0).inner hgradSm
  have hmajor : Integrable (fun z => Ceta*‖G z‖^(p.val-1))
      (volume.restrict Q0) := hFgradient.const_mul Ceta
  have hpoint : ∀ z, ‖F z‖ ≤ Ceta*‖G z‖^(p.val-1) := by
    intro z
    rw [Real.norm_eq_abs]
    calc
      |inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1)| ≤
          ‖PParabolic.Equation.pFlux p (G z)‖*‖PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1‖ :=
        abs_real_inner_le_norm _ _
      _ = ‖G z‖^(p.val-1)*‖PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1‖ := by
        rw [PParabolic.Equation.Internal.norm_pFlux]
      _ ≤ ‖G z‖^(p.val-1)*Ceta :=
        mul_le_mul_of_nonneg_left (hetaGrad z.1)
          (Real.rpow_nonneg (norm_nonneg _) _)
      _ = Ceta*‖G z‖^(p.val-1) := by ring
  have hFint : Integrable F (volume.restrict Q0) :=
    hmajor.mono' hFsm (Eventually.of_forall hpoint)
  exact hFint

-- the real flux integral has a uniform absolute bound,
-- so the cutoff and flux constants are fixed before the solution is chosen.

private theorem cold_mass_flux_abs_integral_bound {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (sigma : ℝ) (hsigma : 0 < sigma)
    (eta : PParabolic.Space n → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta) (Ceta : ℝ)
    (hetaGrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient eta x‖ ≤ Ceta)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G)
    (htail : coldTail p.val sigma u) :
    ∃ Cgrad : ℝ, 0 < Cgrad ∧
      (∫ z in PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo (0 : ℝ) 1,
        |inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1)|) ≤ Ceta*Cgrad := by
  obtain ⟨Cgrad,hCgrad,hGradient⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_gradient_constant n hn p hp sigma hsigma
  obtain ⟨hGint,hGbound⟩ := hGradient u G hu htail
  have hCeta : 0 ≤ Ceta :=
    (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient eta (0 : PParabolic.Space n))).trans (hetaGrad 0)
  let Q0 := PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo (0 : ℝ) 1
  let F : PParabolic.Space n × ℝ → ℝ := fun z =>
    inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1)
  have hFint : IntegrableOn F Q0 := by
    simpa only [F,Q0] using cold_mass_flux_integrable hn p hp sigma hsigma
      eta heta Ceta hetaGrad u G hu htail
  have hFabs : IntegrableOn (fun z => |F z|) Q0 := hFint.norm
  have hmajor : IntegrableOn (fun z => Ceta*‖G z‖^(p.val-1)) Q0 :=
    hGint.const_mul Ceta
  have hpoint : ∀ z, |F z| ≤ Ceta*‖G z‖^(p.val-1) := by
    intro z
    calc
      |inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1)| ≤
          ‖PParabolic.Equation.pFlux p (G z)‖*‖PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1‖ :=
        abs_real_inner_le_norm _ _
      _ = ‖G z‖^(p.val-1)*‖PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1‖ := by rw [PParabolic.Equation.Internal.norm_pFlux]
      _ ≤ ‖G z‖^(p.val-1)*Ceta :=
        mul_le_mul_of_nonneg_left (hetaGrad z.1)
          (Real.rpow_nonneg (norm_nonneg _) _)
      _ = Ceta*‖G z‖^(p.val-1) := by ring
  refine ⟨Cgrad,hCgrad,?_⟩
  calc
    _ ≤ ∫ z in Q0, Ceta*‖G z‖^(p.val-1) := by
      apply integral_mono_ae hFabs hmajor
      filter_upwards with z
      simpa only [Real.norm_eq_abs] using hpoint z
    _ = Ceta*(∫ z in Q0, ‖G z‖^(p.val-1)) := by rw [integral_const_mul]
    _ ≤ Ceta*Cgrad := mul_le_mul_of_nonneg_left hGbound hCeta

-- the weighted slice integral converges to the actual
-- initial L2 trace, by the original strong local L2 path and the compact test.

private theorem cold_mass_test_initial_trace {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (eta : PParabolic.Space n → ℝ)
    (heta : ContDiff ℝ (⊤ : ℕ∞) eta) (hetaCompact : HasCompactSupport eta)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G) :
    Tendsto (fun e : ℝ => ∫ x in PParabolic.euclideanBall (n := n) (5/4), u (x,e)*eta x)
      (𝓝[>] 0)
      (𝓝 (∫ x in PParabolic.euclideanBall (n := n) (5/4), u (x,0)*eta x)) := by
  let D := PParabolic.euclideanBall (n := n) (5/4)
  let μ := volume.restrict D
  have hspatial : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hDcompact : IsCompact (closure D) :=
    (PParabolic.Analysis.isBounded_euclideanBall (5/4)).isCompact_closure
  have hclosure : closure D ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ 5/4} :=
    closure_minimal (fun x hx => (show PParabolic.spatialLength x < 5/4 from hx).le)
      (isClosed_le hspatial continuous_const)
  have hD8 : closure D ⊆ PParabolic.euclideanBall (n := n) 8 := by
    intro x hx
    have hx' : PParabolic.spatialLength x ≤ 5/4 := hclosure hx
    change PParabolic.spatialLength x < 8
    exact lt_of_le_of_lt hx' (by norm_num)
  have hT : 0 < (2 : ℝ)^p.val := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨hU0,hTrace⟩ := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := hu) D hDcompact hD8 0
    ⟨le_rfl,hT⟩)
  have hEtaTop : MemLp eta ⊤ volume :=
    heta.continuous.memLp_of_hasCompactSupport hetaCompact
  have hEtaL2 : MemLp eta 2 volume :=
    hEtaTop.mono_exponent_of_measure_support_ne_top
      (fun x hx => image_eq_zero_of_notMem_tsupport hx)
      hetaCompact.isCompact.measure_lt_top.ne le_top
  have hEta : MemLp eta 2 μ := hEtaL2.restrict D
  have hid : Tendsto (fun e : ℝ => e) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hsmall : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < (2 : ℝ)^p.val :=
    hid.eventually (Iio_mem_nhds hT)
  have hwithin : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Ico (0 : ℝ) ((2 : ℝ)^p.val) := by
    filter_upwards [self_mem_nhdsWithin,hsmall] with e he heT
    exact ⟨he.le,heT⟩
  have hId : Tendsto (fun e : ℝ => e) (𝓝[>] (0 : ℝ))
      (𝓝[Ico (0 : ℝ) ((2 : ℝ)^p.val)] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hid,hwithin⟩
  have hUlim : Tendsto
      (fun e : ℝ => eLpNorm (fun x => u (x,e)-u (x,0)) 2 μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := hTrace.comp hId
  have hUE : ∀ᶠ e in 𝓝[>] (0 : ℝ), MemLp (fun x => u (x,e)) 2 μ := by
    filter_upwards [hwithin] with e he
    exact ((PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := hu) D hDcompact hD8 e he)).1
  let p2 : PParabolic.Exponent := ⟨2,by norm_num⟩
  have hEta2 : MemLp eta p2.dual.q μ := by
    convert hEta using 1
    norm_num [p2,PParabolic.Exponent.dual_q,PParabolic.Exponent.dual_val,PParabolic.Exponent.conjugate]
  have hU02 : MemLp (fun x => u (x,0)) p2.q μ := by
    simpa [p2,PParabolic.Exponent.q] using hU0
  have hUE2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), MemLp (fun x => u (x,e)) p2.q μ := by
    filter_upwards [hUE] with e he
    simpa [p2,PParabolic.Exponent.q] using he
  have hUlim2 : Tendsto
      (fun e : ℝ => eLpNorm (fun x => u (x,e)-u (x,0)) p2.q μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [p2,PParabolic.Exponent.q] using hUlim
  have hpair := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_mul_fixed_eventually p2
    hEta2 hU02 hUE2 hUlim2
  simpa only [μ,mul_comm] using hpair

-- the same original strong L2 path gives the actual
-- weighted spatial trace at every time in the closed source window.

private theorem cold_mass_test_slice_pairing_tendsto {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (eta : PParabolic.Space n → ℝ)
    (heta : ContDiff ℝ (⊤ : ℕ∞) eta) (hetaCompact : HasCompactSupport eta)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G)
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) ((2 : ℝ)^p.val)) :
    Tendsto (fun tau : ℝ => ∫ x in PParabolic.euclideanBall (n := n) (5/4), u (x,tau)*eta x)
      (𝓝[Ico (0 : ℝ) ((2 : ℝ)^p.val)] t)
      (𝓝 (∫ x in PParabolic.euclideanBall (n := n) (5/4), u (x,t)*eta x)) := by
  let D := PParabolic.euclideanBall (n := n) (5/4)
  let μ := volume.restrict D
  have hspatial : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hDcompact : IsCompact (closure D) :=
    (PParabolic.Analysis.isBounded_euclideanBall (5/4)).isCompact_closure
  have hclosure : closure D ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ 5/4} :=
    closure_minimal (fun x hx => (show PParabolic.spatialLength x < 5/4 from hx).le)
      (isClosed_le hspatial continuous_const)
  have hD8 : closure D ⊆ PParabolic.euclideanBall (n := n) 8 := by
    intro x hx
    have hx' : PParabolic.spatialLength x ≤ 5/4 := hclosure hx
    change PParabolic.spatialLength x < 8
    exact lt_of_le_of_lt hx' (by norm_num)
  obtain ⟨hU0,hTrace⟩ := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := hu) D hDcompact hD8 t ht)
  have hEtaTop : MemLp eta ⊤ volume :=
    heta.continuous.memLp_of_hasCompactSupport hetaCompact
  have hEtaL2 : MemLp eta 2 volume :=
    hEtaTop.mono_exponent_of_measure_support_ne_top
      (fun x hx => image_eq_zero_of_notMem_tsupport hx)
      hetaCompact.isCompact.measure_lt_top.ne le_top
  have hEta : MemLp eta 2 μ := hEtaL2.restrict D
  have hwithin : ∀ᶠ tau in 𝓝[Ico (0 : ℝ) ((2 : ℝ)^p.val)] t,
      tau ∈ Ico (0 : ℝ) ((2 : ℝ)^p.val) := self_mem_nhdsWithin
  have hUE : ∀ᶠ tau in 𝓝[Ico (0 : ℝ) ((2 : ℝ)^p.val)] t,
      MemLp (fun x => u (x,tau)) 2 μ := by
    filter_upwards [hwithin] with tau htau
    exact ((PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := hu) D hDcompact hD8 tau htau)).1
  have hUlim : Tendsto
      (fun tau : ℝ => eLpNorm (fun x => u (x,tau)-u (x,t)) 2 μ)
      (𝓝[Ico (0 : ℝ) ((2 : ℝ)^p.val)] t) (𝓝 0) := hTrace
  let p2 : PParabolic.Exponent := ⟨2,by norm_num⟩
  have hEta2 : MemLp eta p2.dual.q μ := by
    convert hEta using 1
    norm_num [p2,PParabolic.Exponent.dual_q,PParabolic.Exponent.dual_val,PParabolic.Exponent.conjugate]
  have hU02 : MemLp (fun x => u (x,t)) p2.q μ := by
    simpa [p2,PParabolic.Exponent.q] using hU0
  have hUE2 : ∀ᶠ tau in 𝓝[Ico (0 : ℝ) ((2 : ℝ)^p.val)] t,
      MemLp (fun x => u (x,tau)) p2.q μ := by
    filter_upwards [hUE] with tau hmem
    simpa [p2,PParabolic.Exponent.q] using hmem
  have hUlim2 : Tendsto
      (fun tau : ℝ => eLpNorm (fun x => u (x,tau)-u (x,t)) p2.q μ)
      (𝓝[Ico (0 : ℝ) ((2 : ℝ)^p.val)] t) (𝓝 0) := by
    simpa [p2,PParabolic.Exponent.q] using hUlim
  have hpair := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_mul_fixed_eventually p2
    hEta2 hU02 hUE2 hUlim2
  simpa only [μ,mul_comm] using hpair

-- A scalar trace tending to its endpoint value supplies the normalized
-- averaged absolute trace required by the source endpoint comparison.

private theorem cold_mass_test_average_right {f : ℝ → ℝ} {s c : ℝ}
    (htrace : Tendsto (fun a : ℝ => f (s+a)) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo (0 : ℝ) h, ENNReal.ofReal |f (s+a)-c|)
      (𝓝[>] 0) (𝓝 0) := by
  have hsub : Tendsto (fun a : ℝ => f (s+a)-c) (𝓝[>] 0) (𝓝 0) := by
    simpa using htrace.sub_const c
  have habs : Tendsto (fun a : ℝ => |f (s+a)-c|) (𝓝[>] 0) (𝓝 0) := by
    change Tendsto (abs ∘ (fun a : ℝ => f (s+a)-c)) (𝓝[>] 0) (𝓝 0)
    simpa only [abs_zero] using
      (continuous_abs.continuousAt.tendsto (x := 0)).comp hsub
  have hnn : Tendsto (fun a : ℝ => ENNReal.ofReal |f (s+a)-c|)
      (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (ENNReal.ofReal ∘ (fun a : ℝ => |f (s+a)-c|))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.continuousAt.tendsto (x := 0)).comp habs
    have heq : (fun a : ℝ => ENNReal.ofReal |f (s+a)-c|) =
        ENNReal.ofReal ∘ (fun a : ℝ => |f (s+a)-c|) := by
      funext a
      rfl
    rw [heq]
    exact h
  exact PParabolic.Regularity.Internal.LocalEnergy.Hot.right_average_of_strong_trace _ hnn

private theorem cold_mass_test_average_left {f : ℝ → ℝ} {t c : ℝ}
    (htrace : Tendsto (fun a : ℝ => f (t-a)) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo (0 : ℝ) h, ENNReal.ofReal |f (t-a)-c|)
      (𝓝[>] 0) (𝓝 0) := by
  have hsub : Tendsto (fun a : ℝ => f (t-a)-c) (𝓝[>] 0) (𝓝 0) := by
    simpa using htrace.sub_const c
  have habs : Tendsto (fun a : ℝ => |f (t-a)-c|) (𝓝[>] 0) (𝓝 0) := by
    change Tendsto (abs ∘ (fun a : ℝ => f (t-a)-c)) (𝓝[>] 0) (𝓝 0)
    simpa only [abs_zero] using
      (continuous_abs.continuousAt.tendsto (x := 0)).comp hsub
  have hnn : Tendsto (fun a : ℝ => ENNReal.ofReal |f (t-a)-c|)
      (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (ENNReal.ofReal ∘ (fun a : ℝ => |f (t-a)-c|))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.continuousAt.tendsto (x := 0)).comp habs
    have heq : (fun a : ℝ => ENNReal.ofReal |f (t-a)-c|) =
        ENNReal.ofReal ∘ (fun a : ℝ => |f (t-a)-c|) := by
      funext a
      rfl
    rw [heq]
    exact h
  exact PParabolic.Regularity.Internal.LocalEnergy.Hot.right_average_of_strong_trace _ hnn

-- local L1 integrability of the physical flux makes
-- its integral over (0,e) tend to zero by dominated convergence.

private theorem cold_mass_test_flux_tendsto_zero {n : ℕ} (p : PParabolic.Exponent)
    (eta : PParabolic.Space n → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hFint : IntegrableOn
      (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1))
      (PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo (0 : ℝ) 1)) :
    Tendsto
      (fun e : ℝ => ∫ z in PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo (0 : ℝ) e,
        inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1))
      (𝓝[>] 0) (𝓝 0) := by
  let D := PParabolic.euclideanBall (n := n) (5/4)
  let Q0 := D ×ˢ Ioo (0 : ℝ) 1
  let F : PParabolic.Space n × ℝ → ℝ := fun z =>
    inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1)
  let E : ℝ → Set (PParabolic.Space n × ℝ) := fun e => D ×ˢ Ioo (0 : ℝ) e
  let f0 : PParabolic.Space n × ℝ → ℝ := Q0.indicator F
  let g : ℝ → PParabolic.Space n × ℝ → ℝ := fun e => (E e).indicator f0
  have hQmeas : MeasurableSet Q0 :=
    ((PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo).measurableSet
  have hF0 : Integrable f0 volume :=
    (integrable_indicator_iff hQmeas).mpr hFint
  have hEmeas (e : ℝ) : MeasurableSet (E e) :=
    ((PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo).measurableSet
  have hid : Tendsto (fun e : ℝ => e) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    nhdsWithin_le_nhds
  have hGsm : ∀ᶠ e in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (g e) volume := by
    filter_upwards with e
    exact hF0.aestronglyMeasurable.indicator (hEmeas e)
  have hbound : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂volume, ‖g e z‖ ≤ ‖f0 z‖ := by
    filter_upwards with e
    filter_upwards with z
    by_cases hz : z ∈ E e <;> simp [g,hz]
  have hpoint : ∀ᵐ z ∂volume, Tendsto (fun e : ℝ => g e z)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := Eventually.of_forall fun z => by
    by_cases ht : 0 < z.2
    · have hsmall := hid.eventually (Iio_mem_nhds ht)
      apply tendsto_const_nhds.congr'
      filter_upwards [hsmall] with e he
      have hnot : z ∉ E e := by
        rintro ⟨_hzD,_hz0,hze⟩
        exact (not_lt_of_ge he.le) hze
      simp [g,hnot]
    · have hnon : z.2 ≤ 0 := le_of_not_gt ht
      apply tendsto_const_nhds.congr'
      filter_upwards with e
      have hnot : z ∉ E e := by
        rintro ⟨_hzD,hz0,_hze⟩
        exact (not_lt_of_ge hnon) hz0
      simp [g,hnot]
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖f0 z‖) hGsm hbound hF0.norm hpoint
  have hlim0 : Tendsto (fun e : ℝ => ∫ z, g e z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [integral_zero] using hlim
  have hbelow : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < 1 :=
    hid.eventually (Iio_mem_nhds zero_lt_one)
  have hEq : (fun e : ℝ => ∫ z, g e z) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun e => ∫ z in E e, F z) := by
    filter_upwards [self_mem_nhdsWithin,hbelow] with e he he1
    have hEsub : E e ⊆ Q0 := by
      intro z hz
      exact ⟨hz.1,hz.2.1,lt_trans hz.2.2 he1⟩
    rw [integral_indicator (hEmeas e)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hEmeas e)] with z hz
    have hzQ : z ∈ Q0 := hEsub hz
    simp [f0,hzQ]
  have hlimSet := hlim0.congr' hEq
  simpa only [E,F] using hlimSet

-- every original time slice in (0,1) is locally
-- integrable on B_(5/4), by finite-measure L2-to-L1 restriction.

private theorem cold_mass_slice_integrable {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G)
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) ((2 : ℝ)^p.val)) :
    IntegrableOn (fun x => u (x,t)) (PParabolic.euclideanBall (n := n) (5/4)) := by
  let D := PParabolic.euclideanBall (n := n) (5/4)
  have hspatial : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hDcompact : IsCompact (closure D) :=
    (PParabolic.Analysis.isBounded_euclideanBall (5/4)).isCompact_closure
  have hclosure : closure D ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ 5/4} :=
    closure_minimal (fun x hx => (show PParabolic.spatialLength x < 5/4 from hx).le)
      (isClosed_le hspatial continuous_const)
  have hD8 : closure D ⊆ PParabolic.euclideanBall (n := n) 8 := by
    intro x hx
    have hx' : PParabolic.spatialLength x ≤ 5/4 := hclosure hx
    change PParabolic.spatialLength x < 8
    exact lt_of_le_of_lt hx' (by norm_num)
  obtain ⟨hmem,_hpath⟩ := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := hu) D hDcompact hD8 t ht)
  have hfinite : (volume.restrict D) Set.univ ≠ ∞ := by
    apply ne_of_lt
    simpa only [Measure.restrict_apply_univ] using
      (measure_mono subset_closure).trans_lt hDcompact.measure_lt_top
  have hL1 : MemLp (fun x => u (x,t)) 1 (volume.restrict D) :=
    hmem.mono_exponent_of_measure_support_ne_top
      (fun x hx => (hx (Set.mem_univ x)).elim) hfinite (by norm_num)
  exact memLp_one_iff_integrable.mp hL1



-- both scalar time profiles are genuinely integrable.
-- The mass profile uses the original bounded nonnegative energy path; the
-- flux profile uses the already proved real space-time flux integrability.

private theorem cold_mass_test_scalar_profiles_integrable {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (sigma : ℝ) (hsigma : 0 < sigma)
    (eta : PParabolic.Space n → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (Ceta : ℝ) (hetaGrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient eta x‖ ≤ Ceta)
    (hetaRange : ∀ x, 0 ≤ eta x ∧ eta x ≤ 1)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G)
    (htail : coldTail p.val sigma u) :
    let D := PParabolic.euclideanBall (n := n) (5/4)
    let S : ℝ → ℝ := fun t => ∫ x in D, u (x,t)*eta x
    let F : PParabolic.Space n × ℝ → ℝ := fun z =>
      inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1)
    let f : ℝ → ℝ := fun t => ∫ x in D, F (x,t)
    IntegrableOn S (Ioo (0 : ℝ) 1) ∧ IntegrableOn f (Ioo 0 1) := by
  let D := PParabolic.euclideanBall (n := n) (5/4)
  let Q0 := D ×ˢ Ioo (0 : ℝ) 1
  let U := PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo (0 : ℝ) ((2 : ℝ)^p.val)
  let S : ℝ → ℝ := fun t => ∫ x in D, u (x,t)*eta x
  let H : PParabolic.Space n × ℝ → ℝ := fun z => u z*eta z.1
  let F : PParabolic.Space n × ℝ → ℝ := fun z =>
    inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1)
  let f : ℝ → ℝ := fun t => ∫ x in D, F (x,t)
  have hT : 2 ≤ (2 : ℝ)^p.val := by
    calc
      2 = (2 : ℝ)^1 := by norm_num [Real.rpow_one]
      _ ≤ (2 : ℝ)^p.val := Real.rpow_le_rpow_of_exponent_le
        (by norm_num) (by linarith only [hp])
  have hD8 : D ⊆ PParabolic.euclideanBall (n := n) 8 := by
    intro x hx
    change PParabolic.spatialLength x < 5/4 at hx
    change PParabolic.spatialLength x < 8
    exact lt_trans hx (by norm_num)
  have hQsub : Q0 ⊆ U := by
    intro z hz
    exact ⟨hD8 hz.1,hz.2.1,lt_trans hz.2.2 (by linarith only [hT])⟩
  have hprodEq : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1 = volume.restrict Q0 := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr
    (PParabolic.Analysis.isBounded_euclideanBall (5/4)).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo (0 : ℝ) 1))))
  have hUmeas : AEStronglyMeasurable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1) := by
    rw [hprodEq]
    exact (hu.1.1.1).mono_measure (Measure.restrict_mono hQsub le_rfl)
  have hEtaMeas : AEStronglyMeasurable
      (fun z : PParabolic.Space n × ℝ => eta z.1) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1) := by
    rw [hprodEq]
    exact ((heta.continuous.comp continuous_fst).aestronglyMeasurable)
  have hHmeas : AEStronglyMeasurable H (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1) := by
    exact hUmeas.mul hEtaMeas
  obtain ⟨M,hM⟩ := hu.2.1
  have hMlocal : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1, 0 ≤ u z ∧ u z ≤ M := by
    rw [hprodEq]
    exact hM.filter_mono (ae_mono (Measure.restrict_mono hQsub le_rfl))
  have hHbound : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1, ‖H z‖ ≤ |M| := by
    filter_upwards [hMlocal] with z hz
    have he := hetaRange z.1
    have hM0 : 0 ≤ M := hz.1.trans hz.2
    calc
      ‖H z‖ = |u z*eta z.1| := by
        change |u z*eta z.1| = |u z*eta z.1|
        rfl
      _ = u z*eta z.1 := abs_of_nonneg (mul_nonneg hz.1 he.1)
      _ ≤ u z := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left he.2 hz.1
      _ ≤ M := hz.2
      _ = |M| := (abs_of_nonneg hM0).symm
  have hHintegrable : Integrable H (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1) :=
    (integrable_const |M|).mono' hHmeas hHbound
  have hSint : Integrable S (volume.restrict (Ioo (0 : ℝ) 1)) := by
    change Integrable (fun t => ∫ x, H (x,t) ∂volume.restrict D)
      (volume.restrict (Ioo (0 : ℝ) 1))
    exact hHintegrable.integral_prod_right
  have hFint : IntegrableOn F Q0 := by
    simpa only [F,Q0] using cold_mass_flux_integrable hn p hp sigma hsigma
      eta heta Ceta hetaGrad u G hu htail
  have hFprod : Integrable F (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1) := by
    rw [hprodEq]
    exact hFint
  have hfint : Integrable f (volume.restrict (Ioo (0 : ℝ) 1)) := by
    change Integrable (fun t => ∫ x, F (x,t) ∂volume.restrict D)
      (volume.restrict (Ioo (0 : ℝ) 1))
    exact hFprod.integral_prod_right
  exact ⟨hSint,hfint⟩


-- every nonnegative compact temporal window on a
-- positive interior interval obeys the scalar distribution inequality.

private theorem cold_mass_test_window_weak {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (eta : PParabolic.Space n → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hetaCompact : HasCompactSupport eta)
    (hetaSupport : tsupport eta ⊆ PParabolic.euclideanBall (n := n) (5/4))
    (heta01 : ∀ x, 0 ≤ eta x ∧ eta x ≤ 1)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G)
    (eps t : ℝ) (heps : 0 < eps) (het : eps < t) (htone : t < 1)
    (hf : IntegrableOn
      (fun tau => ∫ x in PParabolic.euclideanBall (n := n) (5/4),
        inner ℝ (PParabolic.Equation.pFlux p (G (x,tau))) (PParabolic.FunctionSpaces.smoothSpatialGradient eta x))
      (Ioo (0 : ℝ) 1)) :
    ∀ rWindow : ℝ, 0 < rWindow → 4*rWindow < t-eps →
      0 ≤ ∫ tau in Ioo eps t,
        (-(∫ x in PParabolic.euclideanBall (n := n) (5/4), u (x,tau)*eta x) -
          (∫ s in eps..tau, ∫ x in PParabolic.euclideanBall (n := n) (5/4),
            inner ℝ (PParabolic.Equation.pFlux p (G (x,s))) (PParabolic.FunctionSpaces.smoothSpatialGradient eta x))) *
          deriv (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow eps (t-2*rWindow) rWindow) tau := by
  let D := PParabolic.euclideanBall (n := n) (5/4)
  let S : ℝ → ℝ := fun tau => ∫ x in D, u (x,tau)*eta x
  let F : PParabolic.Space n × ℝ → ℝ := fun z =>
    inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1)
  let f : ℝ → ℝ := fun tau => ∫ x in D, F (x,tau)
  intro rWindow hrWindow hsmall
  have hT : 2 ≤ (2 : ℝ)^p.val := by
    calc
      2 = (2 : ℝ)^1 := by norm_num [Real.rpow_one]
      _ ≤ (2 : ℝ)^p.val := Real.rpow_le_rpow_of_exponent_le
        (by norm_num) (by linarith only [hp])
  have htT : t < (2 : ℝ)^p.val :=
    lt_of_lt_of_le (lt_trans htone (by norm_num)) hT
  have hgap3 : eps+3*rWindow < t := by linarith only [hsmall,hrWindow]
  have hgap : eps+rWindow ≤ t-2*rWindow := by
    linarith only [hgap3,hrWindow]
  have htop : t-2*rWindow+rWindow < t := by linarith only [hrWindow]
  obtain ⟨_hθC1,hcθ,hsθ,hθ01⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_admissible hrWindow hgap htop
  have hθ : ContDiff ℝ (⊤ : ℕ∞)
      (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow eps (t-2*rWindow) rWindow) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff eps (t-2*rWindow) rWindow
  have hspatial : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hDc : IsCompact (closure D) :=
    (PParabolic.Analysis.isBounded_euclideanBall (5/4)).isCompact_closure
  have hclosure : closure D ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ 5/4} :=
    closure_minimal (fun x hx => (show PParabolic.spatialLength x < 5/4 from hx).le)
      (isClosed_le hspatial continuous_const)
  have hD8 : closure D ⊆ PParabolic.euclideanBall (n := n) 8 := by
    intro x hx
    change PParabolic.spatialLength x < 8
    exact lt_of_le_of_lt (show PParabolic.spatialLength x ≤ 5/4 from hclosure hx) (by norm_num)
  have hSign := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.local_tensor_supersolution_sign (hu := hu) D (PParabolic.Analysis.isOpen_euclideanBall _)
    hDc hD8 eps t heps het htT eta heta hetaCompact hetaSupport
    (fun x => (heta01 x).1)
    (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow eps (t-2*rWindow) rWindow) hθ hcθ hsθ
    (fun tau => (hθ01 tau).1))
  have hDecomp := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.local_tensor_integral_decomposition (hu := hu) D
    (PParabolic.Analysis.isOpen_euclideanBall _) hDc hD8 eps t heps het htT
    eta heta hetaCompact (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow eps (t-2*rWindow) rWindow) hθ hcθ)
  let A : ℝ → ℝ := fun tau => -(S tau)*deriv
    (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow eps (t-2*rWindow) rWindow) tau
  let B : ℝ → ℝ := fun tau =>
    (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow eps (t-2*rWindow) rWindow tau)*f tau
  let P : ℝ → ℝ := fun tau => ∫ s in eps..tau, f s
  let C : ℝ → ℝ := fun tau => P tau*deriv
    (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow eps (t-2*rWindow) rWindow) tau
  have hsignSub : 0 ≤
      (∫ tau : PParabolic.FunctionSpaces.Evolution.Time eps t, A tau.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure eps t)+
      (∫ tau : PParabolic.FunctionSpaces.Evolution.Time eps t, B tau.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure eps t) := by
    rw [hDecomp.2.2] at hSign
    exact hSign.2
  have hsignSet : 0 ≤ (∫ tau in Ioo eps t, A tau) +
      (∫ tau in Ioo eps t, B tau) := by
    simpa only [PParabolic.FunctionSpaces.Evolution.timeMeasure, integral_subtype_comap measurableSet_Ioo] using hsignSub
  have hfloc : IntegrableOn f (Ioo eps t) := hf.mono_set (by
    intro tau ht
    exact ⟨lt_trans heps ht.1,lt_trans ht.2 htone⟩)
  have hfi : IntervalIntegrable f volume eps t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le het.le).mpr hfloc
  have hthetaOne : ContDiff ℝ (⊤ : ℕ∞)
      (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow eps (t-2*rWindow) rWindow) := hθ
  have hparts := PParabolic.Regularity.Internal.LocalEnergy.Power.integral_primitive_mul_deriv het hfloc
    hthetaOne hsθ
  have hAint : IntegrableOn A (Ioo eps t) := by
    apply (integrableOn_iff_comap_subtypeVal measurableSet_Ioo).mpr
    change Integrable (fun tau : PParabolic.FunctionSpaces.Evolution.Time eps t => A tau.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure eps t)
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure]
    apply hDecomp.1.congr
    filter_upwards with tau
    dsimp only [A,S]
  have hBint : IntegrableOn B (Ioo eps t) := by
    apply (integrableOn_iff_comap_subtypeVal measurableSet_Ioo).mpr
    change Integrable (fun tau : PParabolic.FunctionSpaces.Evolution.Time eps t => B tau.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure eps t)
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure]
    apply hDecomp.2.1.congr
    filter_upwards with tau
    dsimp only [B,f,F,PParabolic.FunctionSpaces.spatialMeasure]
  have hPcont : ContinuousOn P (Icc eps t) := by
    simpa only [uIcc_of_le het.le] using
      intervalIntegral.continuousOn_primitive_interval' hfi left_mem_uIcc
  have hCcont : ContinuousOn C (Icc eps t) := by
    have hder : Continuous (deriv (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow eps (t-2*rWindow) rWindow)) := by
      exact (hθ.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact hPcont.mul hder.continuousOn
  have hCint : IntegrableOn C (Ioo eps t) :=
    hCcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hBtoC : (∫ tau in Ioo eps t, B tau) =
      ∫ tau in Ioo eps t, -C tau := by
    calc
      _ = ∫ tau in Ioo eps t, f tau*
          (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow eps (t-2*rWindow) rWindow tau) := by
        apply integral_congr_ae
        exact ae_of_all _ (fun tau => by dsimp only [B]; ring)
      _ = -(∫ tau in Ioo eps t, C tau) := by
        have hp : (∫ tau in Ioo eps t, C tau) =
            -(∫ tau in Ioo eps t, f tau*
              (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow eps (t-2*rWindow) rWindow tau)) := by
          simpa only [C,P] using hparts
        linarith only [hp]
      _ = ∫ tau in Ioo eps t, -C tau := by rw [integral_neg]
  have hcombined :
      (∫ tau in Ioo eps t, A tau)+(∫ tau in Ioo eps t, B tau) =
        ∫ tau in Ioo eps t,
          (-(S tau) - P tau)*deriv
            (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow eps (t-2*rWindow) rWindow) tau := by
    calc
      _ = (∫ tau in Ioo eps t, A tau) +
          (∫ tau in Ioo eps t, -C tau) := by rw [hBtoC]
      _ = ∫ tau in Ioo eps t, A tau + -C tau :=
        (integral_add hAint hCint.neg).symm
      _ = _ := by
        apply integral_congr_ae
        exact ae_of_all _ (fun tau => by
          dsimp only [A,C,P]
          ring)
  exact hsignSet.trans_eq hcombined

-- the compact tensor tests give the scalar endpoint
-- comparison on the original weighted mass profile and integrated flux.

private theorem cold_mass_test_endpoint_comparison {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (sigma : ℝ) (hsigma : 0 < sigma)
    (eta : PParabolic.Space n → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞)
      eta) (hetaCompact : HasCompactSupport eta)
    (hetaSupport : tsupport eta ⊆ PParabolic.euclideanBall (n := n) (5/4))
    (heta01 : ∀ x, 0 ≤ eta x ∧ eta x ≤ 1)
    (Ceta : ℝ) (hetaGrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient eta x‖ ≤ Ceta)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G)
    (htail : coldTail p.val sigma u)
    (eps t : ℝ) (heps : 0 < eps) (het : eps < t) (htone : t < 1) :
    (∫ x in PParabolic.euclideanBall (n := n) (5/4), u (x,eps)*eta x) -
      (∫ s in eps..t, ∫ x in PParabolic.euclideanBall (n := n) (5/4),
        inner ℝ (PParabolic.Equation.pFlux p (G (x,s))) (PParabolic.FunctionSpaces.smoothSpatialGradient eta x)) ≤
      ∫ x in PParabolic.euclideanBall (n := n) (5/4), u (x,t)*eta x := by
  let D := PParabolic.euclideanBall (n := n) (5/4)
  let S : ℝ → ℝ := fun tau => ∫ x in D, u (x,tau)*eta x
  let F : PParabolic.Space n × ℝ → ℝ := fun z =>
    inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1)
  let f : ℝ → ℝ := fun tau => ∫ x in D, F (x,tau)
  let P : ℝ → ℝ := fun tau => ∫ s in eps..tau, f s
  let W : ℝ → ℝ := fun tau => -S tau-P tau
  have hprofiles := cold_mass_test_scalar_profiles_integrable hn p hp sigma hsigma
    eta heta Ceta hetaGrad heta01 u G hu htail
  have hSsource : IntegrableOn S (Ioo (0 : ℝ) 1) := hprofiles.1
  have hfsource : IntegrableOn f (Ioo (0 : ℝ) 1) := by
    simpa only [f,F,D] using hprofiles.2
  have hT : 2 ≤ (2 : ℝ)^p.val := by
    calc
      2 = (2 : ℝ)^1 := by norm_num [Real.rpow_one]
      _ ≤ (2 : ℝ)^p.val := Real.rpow_le_rpow_of_exponent_le
        (by norm_num) (by linarith only [hp])
  have htI : t ∈ Ico (0 : ℝ) ((2 : ℝ)^p.val) :=
    ⟨(lt_trans heps het).le,
      lt_of_lt_of_le (lt_trans htone (by norm_num)) hT⟩
  have hepsI : eps ∈ Ico (0 : ℝ) ((2 : ℝ)^p.val) :=
    ⟨heps.le, lt_of_lt_of_le
      (lt_trans (lt_trans het htone) (by norm_num)) hT⟩
  have hSrightTrace : Tendsto (fun a : ℝ => S (eps+a)) (𝓝[>] 0) (𝓝 (S eps)) := by
    have htrace := cold_mass_test_slice_pairing_tendsto hn p eta heta hetaCompact
      u G hu eps hepsI
    have hid : Tendsto (fun a : ℝ => a) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    have hsmall : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), a < 1-eps :=
      hid.eventually (Iio_mem_nhds (by linarith only [het,htone]))
    have hwithin : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), eps+a ∈ Ico (0 : ℝ) ((2 : ℝ)^p.val) := by
      filter_upwards [self_mem_nhdsWithin,hsmall] with a ha hsmall
      have ha0 : 0 < a := ha
      have hupper : eps+a < 1 := by linarith only [hsmall]
      exact ⟨by linarith only [heps,ha0],
        lt_of_lt_of_le (lt_trans hupper (by norm_num)) hT⟩
    have hmap : Tendsto (fun a : ℝ => eps+a) (𝓝[>] 0)
        (𝓝[Ico (0 : ℝ) ((2 : ℝ)^p.val)] eps) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨by simpa using tendsto_const_nhds.add hid, hwithin⟩
    exact htrace.comp hmap
  have hSleftTrace : Tendsto (fun a : ℝ => S (t-a)) (𝓝[>] 0) (𝓝 (S t)) := by
    have htrace := cold_mass_test_slice_pairing_tendsto hn p eta heta hetaCompact
      u G hu t htI
    have hid : Tendsto (fun a : ℝ => a) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    have hsmall : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), a < t :=
      hid.eventually (Iio_mem_nhds (lt_trans heps het))
    have hwithin : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), t-a ∈ Ico (0 : ℝ) ((2 : ℝ)^p.val) := by
      filter_upwards [self_mem_nhdsWithin,hsmall] with a ha hsmall
      have ha0 : 0 < a := ha
      exact ⟨by linarith only [hsmall],
        lt_of_le_of_lt (by linarith only [ha0]) htI.2⟩
    have hmap : Tendsto (fun a : ℝ => t-a) (𝓝[>] 0)
        (𝓝[Ico (0 : ℝ) ((2 : ℝ)^p.val)] t) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨by simpa using tendsto_const_nhds.sub hid, hwithin⟩
    exact htrace.comp hmap
  have hwindow := cold_mass_test_window_weak hn p hp eta heta hetaCompact
    hetaSupport heta01 u G hu eps t heps het htone hfsource
  have hfloc : IntegrableOn f (Ioo eps t) := hfsource.mono_set (by
    intro tau ht
    exact ⟨lt_trans heps ht.1,lt_trans ht.2 htone⟩)
  have hfi : IntervalIntegrable f volume eps t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le het.le).mpr hfloc
  have hPcont : ContinuousOn P (Icc eps t) := by
    simpa only [uIcc_of_le het.le] using
      intervalIntegral.continuousOn_primitive_interval' hfi left_mem_uIcc
  have hPint : IntegrableOn P (Ioo eps t) :=
    hPcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hSlocal : IntegrableOn S (Ioo eps t) := hSsource.mono_set (by
    intro tau ht
    exact ⟨lt_trans heps ht.1,lt_trans ht.2 htone⟩)
  have hWint : IntegrableOn W (Ioo eps t) := by
    dsimp only [W]
    exact hSlocal.neg.add hPint.neg
  have hPzero : P eps = 0 := by simp only [P, intervalIntegral.integral_same]
  have hPrightTrace : Tendsto (fun a : ℝ => P (eps+a))
      (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun a : ℝ => a) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    have hsmall : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), eps+a ∈ Icc eps t := by
      have hbound : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), a ≤ t-eps :=
        hid.eventually (Iic_mem_nhds (by linarith only [het]))
      filter_upwards [self_mem_nhdsWithin,hbound] with a ha hb
      have ha0 : 0 < a := ha
      exact ⟨by linarith only [ha0],by linarith only [hb]⟩
    have hmap : Tendsto (fun a : ℝ => eps+a) (𝓝[>] 0) (𝓝[Icc eps t] eps) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨by simpa using (tendsto_const_nhds.add hid), hsmall⟩
    simpa only [Function.comp_def,hPzero] using
      (hPcont eps (left_mem_Icc.mpr het.le)).tendsto.comp hmap
  have hPleftTrace : Tendsto (fun a : ℝ => P (t-a))
      (𝓝[>] 0) (𝓝 (P t)) := by
    have hid : Tendsto (fun a : ℝ => a) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    have hbound : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), a ≤ t-eps :=
      hid.eventually (Iic_mem_nhds (by linarith only [het]))
    have hwithin : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), t-a ∈ Icc eps t := by
      filter_upwards [self_mem_nhdsWithin,hbound] with a ha hb
      have ha0 : 0 < a := ha
      exact ⟨by linarith only [hb],by linarith only [ha0]⟩
    have hmap : Tendsto (fun a : ℝ => t-a) (𝓝[>] 0) (𝓝[Icc eps t] t) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨by simpa using (tendsto_const_nhds.sub hid), hwithin⟩
    simpa only [Function.comp_def] using
      (hPcont t (right_mem_Icc.mpr het.le)).tendsto.comp hmap
  have hWright : Tendsto (fun a : ℝ => W (eps+a))
      (𝓝[>] 0) (𝓝 (-S eps)) := by
    simpa only [W,hPzero,sub_zero] using hSrightTrace.neg.sub hPrightTrace
  have hWleft : Tendsto (fun a : ℝ => W (t-a))
      (𝓝[>] 0) (𝓝 (-S t-P t)) := by
    simpa only [W] using hSleftTrace.neg.sub hPleftTrace
  have hright := cold_mass_test_average_right hWright
  have hleft := cold_mass_test_average_left hWleft
  have hcompare := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.endpoint_comparison_of_interior_windows
      (s := eps) (tau := t) (E := 0) het W hWint hright hleft
      (by
        intro e he hsmall
        have htest := hwindow e he hsmall
        simpa only [add_zero,W,S,P,f,F,D] using htest)
  have hcompare' : -S t-P t ≤ -S eps := by
    simpa only [W,hPzero,sub_zero,add_zero] using hcompare
  have hdesired : S eps - P t ≤ S t := by linarith only [hcompare']
  simpa only [S,P,f,F,D] using hdesired

-- product fluxes and the scalar time primitive are
-- identified by genuine Fubini on every compact subinterval of (0,1).

private theorem cold_mass_test_flux_fubini {n : ℕ} (p : PParabolic.Exponent)
    (eta : PParabolic.Space n → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hF : IntegrableOn
      (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1))
      (PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo (0 : ℝ) 1))
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ z in PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo a b,
      inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1)) =
    ∫ s in a..b, ∫ x in PParabolic.euclideanBall (n := n) (5/4),
      inner ℝ (PParabolic.Equation.pFlux p (G (x,s))) (PParabolic.FunctionSpaces.smoothSpatialGradient eta x) := by
  let D := PParabolic.euclideanBall (n := n) (5/4)
  let Q0 := D ×ˢ Ioo (0 : ℝ) 1
  let E := D ×ˢ Ioo a b
  let F : PParabolic.Space n × ℝ → ℝ := fun z =>
    inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1)
  let μx := volume.restrict D
  let μt := volume.restrict (Ioo a b)
  have hsub : E ⊆ Q0 := by
    intro z hz
    exact ⟨hz.1,ha.trans_lt hz.2.1,lt_of_lt_of_le hz.2.2 hb⟩
  have hFsub : IntegrableOn F E := by
    simpa only [F,E] using hF.mono_set hsub
  have hprodEq : μx.prod μt = volume.restrict E := by
    dsimp only [μx,μt]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have hFprod : Integrable F (μx.prod μt) := by
    rw [hprodEq]
    exact hFsub
  calc
    _ = ∫ z, F z ∂(μx.prod μt) := by
      change ∫ z, F z ∂volume.restrict E = _
      rw [← hprodEq]
    _ = ∫ s in Ioo a b, ∫ x in D, F (x,s) := by
      rw [integral_prod_symm F hFprod]
    _ = ∫ s in a..b, ∫ x in D, F (x,s) := by
      rw [intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo]

-- letting the lower interior endpoint decrease to zero
-- uses the actual strong initial trace and the finite real flux limit.

private theorem cold_mass_test_zero_endpoint {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (sigma : ℝ) (hsigma : 0 < sigma)
    (eta : PParabolic.Space n → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hetaCompact : HasCompactSupport eta)
    (hetaSupport : tsupport eta ⊆ PParabolic.euclideanBall (n := n) (5/4))
    (heta01 : ∀ x, 0 ≤ eta x ∧ eta x ≤ 1)
    (Ceta : ℝ) (hetaGrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient eta x‖ ≤ Ceta)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G)
    (htail : coldTail p.val sigma u)
    (hF : IntegrableOn
      (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1))
      (PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo (0 : ℝ) 1))
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∫ x in PParabolic.euclideanBall (n := n) (5/4), u (x,0)*eta x) -
      (∫ z in PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo (0 : ℝ) t,
        inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1)) ≤
      ∫ x in PParabolic.euclideanBall (n := n) (5/4), u (x,t)*eta x := by
  let D := PParabolic.euclideanBall (n := n) (5/4)
  let S : ℝ → ℝ := fun tau => ∫ x in D, u (x,tau)*eta x
  let F : PParabolic.Space n × ℝ → ℝ := fun z =>
    inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1)
  let f : ℝ → ℝ := fun tau => ∫ x in D, F (x,tau)
  let Q : ℝ → ℝ := fun tau => ∫ s in (0:ℝ)..tau, f s
  have hprofiles := cold_mass_test_scalar_profiles_integrable hn p hp sigma hsigma
    eta heta Ceta hetaGrad heta01 u G hu htail
  have hfsource : IntegrableOn f (Ioo (0 : ℝ) 1) := by
    simpa only [f,F,D] using hprofiles.2
  have hInit : Tendsto S (𝓝[>] (0 : ℝ)) (𝓝 (S 0)) := by
    simpa only [S,D] using cold_mass_test_initial_trace hn p eta heta hetaCompact u G hu
  have hflux0 := cold_mass_test_flux_tendsto_zero p eta G hF
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), e < 1 := by
    have hid : Tendsto (fun e : ℝ => e) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    exact hid.eventually (Iio_mem_nhds zero_lt_one)
  have hQeq : (fun e : ℝ =>
      ∫ z in D ×ˢ Ioo (0 : ℝ) e, F z) =ᶠ[𝓝[>] (0 : ℝ)] Q := by
    filter_upwards [self_mem_nhdsWithin,hsmall] with e he he1
    have hfb := cold_mass_test_flux_fubini p eta G hF 0 e (by norm_num)
      (le_of_lt he) he1.le
    simpa only [Q,f,F,D] using hfb
  have hQ : Tendsto Q (𝓝[>] (0 : ℝ)) (𝓝 0) := hflux0.congr' hQeq
  have hsmallt : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), e < t := by
    have hid : Tendsto (fun e : ℝ => e) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    exact hid.eventually (Iio_mem_nhds ht.1)
  have hlim : Tendsto (fun e : ℝ => S e - ∫ s in e..t, f s)
      (𝓝[>] (0 : ℝ)) (𝓝 (S 0-Q t)) := by
    have hbase := hInit.sub_const (Q t)
    have hadd := hbase.add hQ
    have heq : (fun e : ℝ => (S e-Q t)+Q e) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun e => S e-∫ s in e..t, f s) := by
      filter_upwards [self_mem_nhdsWithin,hsmall,hsmallt] with e he he1 heT
      have hfi0e : IntervalIntegrable f volume 0 e := by
        apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt he)).mpr
        exact hfsource.mono_set (by
          intro s hs
          exact ⟨hs.1,lt_trans hs.2 he1⟩)
      have hfit : IntervalIntegrable f volume e t := by
        apply (intervalIntegrable_iff_integrableOn_Ioo_of_le heT.le).mpr
        exact hfsource.mono_set (by
          intro s hs
          exact ⟨lt_trans he hs.1,lt_trans hs.2 ht.2⟩)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hfi0e hfit
      have hsplitQ : Q t = Q e + (∫ s in e..t, f s) := by
        dsimp only [Q]
        exact hsplit.symm
      linarith only [hsplitQ]
    have hlim' := hadd.congr' heq
    simpa only [add_zero] using hlim'
  have hineq : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
      S e-∫ s in e..t, f s ≤ S t := by
    filter_upwards [self_mem_nhdsWithin,hsmallt] with e he heT
    exact cold_mass_test_endpoint_comparison hn p hp sigma hsigma eta heta hetaCompact
      hetaSupport heta01 Ceta hetaGrad u G hu htail e t he heT ht.2
  have hfinal : S 0-Q t ≤ S t := by
    exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds hineq
  have hfb := cold_mass_test_flux_fubini p eta G hF 0 t (by norm_num)
    ht.1.le ht.2.le
  have hfb' : Q t = ∫ z in D ×ˢ Ioo (0 : ℝ) t, F z := by
    simpa only [Q,f,F,D] using hfb.symm
  rw [hfb'] at hfinal
  simpa only [S,D] using hfinal

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_mass_test_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (sigma : ℝ) (hsigma : 0 < sigma) :
    ∃ C0 C : ℝ, 0 < C0 ∧ 0 < C ∧ ∃ eta : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) eta ∧ HasCompactSupport eta ∧
      tsupport eta ⊆ PParabolic.euclideanBall (n := n) (5/4) ∧
      (∀ x, 0 ≤ eta x ∧ eta x ≤ 1) ∧
      (∀ x ∈ PParabolic.euclideanBall (n := n) 1, eta x = 1) ∧
      (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient eta x‖ ≤ C) ∧
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G →
      coldTail p.val sigma u →
      let F := fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1)
      IntegrableOn F (PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo 0 1) ∧
      Tendsto (fun e : ℝ => ∫ x in PParabolic.euclideanBall (n := n) (5/4), u (x,e)*eta x)
        (𝓝[>] 0) (𝓝 (∫ x in PParabolic.euclideanBall (n := n) (5/4), u (x,0)*eta x)) ∧
      Tendsto (fun e : ℝ => ∫ z in PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo 0 e, F z)
        (𝓝[>] 0) (𝓝 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        (∫ x in PParabolic.euclideanBall (n := n) (5/4), u (x,0)*eta x) -
          (∫ z in PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo 0 t, F z) ≤
            (∫ x in PParabolic.euclideanBall (n := n) (5/4), u (x,t)*eta x) ∧
        abs (∫ z in PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo 0 t, F z) ≤ C0) ∧
      (2*C0 ≤ (∫ x in PParabolic.euclideanBall (n := n) 1, u (x,0)) →
        ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
          C0 ≤ (∫ x in PParabolic.euclideanBall (n := n) (5/4), u (x,t))) := by
  obtain ⟨Ceta,hCeta,eta,heta,hetaCompact,hetaSupport,heta01,
      hetaPlateau,hetaGrad⟩ := Wiener.LocalEnergy.Degenerate.cold_mass_test_cutoff n
  obtain ⟨Cgrad,hCgrad,hGradient⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_gradient_constant n hn p hp sigma hsigma
  let C0 : ℝ := Ceta*Cgrad+1
  have hC0 : 0 < C0 := by
    dsimp only [C0]
    have hCeta0 : 0 ≤ Ceta := (norm_nonneg _).trans (hetaGrad 0)
    positivity
  refine ⟨C0,Ceta,hC0,hCeta,eta,heta,hetaCompact,hetaSupport,heta01,
    hetaPlateau,hetaGrad,?_⟩
  intro u G hu htail
  let D := PParabolic.euclideanBall (n := n) (5/4)
  let Q0 := D ×ˢ Ioo (0 : ℝ) 1
  let F : PParabolic.Space n × ℝ → ℝ := fun z =>
    inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1)
  have hFint : IntegrableOn F Q0 := by
    simpa only [F,Q0] using Wiener.LocalEnergy.Degenerate.cold_mass_flux_integrable hn p hp sigma hsigma
      eta heta Ceta hetaGrad u G hu htail
  obtain ⟨hGint,hGbound⟩ := hGradient u G hu htail
  have hCeta0 : 0 ≤ Ceta := (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient eta (0 : PParabolic.Space n))).trans
    (hetaGrad 0)
  have hFabs : IntegrableOn (fun z => |F z|) Q0 := hFint.norm
  have hGmajor : IntegrableOn (fun z => Ceta*‖G z‖^(p.val-1)) Q0 :=
    hGint.const_mul Ceta
  have hFpoint : ∀ z, |F z| ≤ Ceta*‖G z‖^(p.val-1) := by
    intro z
    calc
      |inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1)| ≤
          ‖PParabolic.Equation.pFlux p (G z)‖*‖PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1‖ :=
        abs_real_inner_le_norm _ _
      _ = ‖G z‖^(p.val-1)*‖PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1‖ := by rw [PParabolic.Equation.Internal.norm_pFlux]
      _ ≤ ‖G z‖^(p.val-1)*Ceta :=
        mul_le_mul_of_nonneg_left (hetaGrad z.1)
          (Real.rpow_nonneg (norm_nonneg _) _)
      _ = Ceta*‖G z‖^(p.val-1) := by ring
  have hFglobal : (∫ z in Q0, |F z|) ≤ Ceta*Cgrad := by
    calc
      _ ≤ ∫ z in Q0, Ceta*‖G z‖^(p.val-1) := by
        apply integral_mono_ae hFabs hGmajor
        filter_upwards with z
        exact hFpoint z
      _ = Ceta*(∫ z in Q0, ‖G z‖^(p.val-1)) := by rw [integral_const_mul]
      _ ≤ Ceta*Cgrad := mul_le_mul_of_nonneg_left hGbound hCeta0
  have hInitial : Tendsto (fun e : ℝ => ∫ x in D, u (x,e)*eta x)
      (𝓝[>] 0) (𝓝 (∫ x in D, u (x,0)*eta x)) := by
    simpa only [D] using Wiener.LocalEnergy.Degenerate.cold_mass_test_initial_trace hn p eta heta hetaCompact u G hu
  have hFluxSmall := Wiener.LocalEnergy.Degenerate.cold_mass_test_flux_tendsto_zero p eta G hFint
  have hDcompact : IsCompact (closure D) :=
    (PParabolic.Analysis.isBounded_euclideanBall (5/4)).isCompact_closure
  have hspatial : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hDle : closure D ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ 5/4} :=
    closure_minimal (fun x hx => (show PParabolic.spatialLength x < 5/4 from hx).le)
      (isClosed_le hspatial continuous_const)
  have hD8closure : closure D ⊆ PParabolic.euclideanBall (n := n) 8 := by
    intro x hx
    change PParabolic.spatialLength x < 8
    exact lt_of_le_of_lt (hDle hx) (by norm_num)
  have hMassAE : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      (∫ x in D, u (x,0)*eta x) - (∫ z in D ×ˢ Ioo (0 : ℝ) t, F z) ≤
        (∫ x in D, u (x,t)*eta x) ∧
      abs (∫ z in D ×ˢ Ioo (0 : ℝ) t, F z) ≤ C0 := by
    filter_upwards [ae_restrict_mem ((isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)).measurableSet)] with t ht
    have hEndpoint := Wiener.LocalEnergy.Degenerate.cold_mass_test_zero_endpoint hn p hp sigma hsigma eta heta
      hetaCompact hetaSupport heta01 Ceta hetaGrad u G hu htail hFint t ht
    have hfluxBound : abs (∫ z in D ×ˢ Ioo (0 : ℝ) t, F z) ≤ C0 := by
      let E := D ×ˢ Ioo (0 : ℝ) t
      have hEsub : E ⊆ Q0 := by
        intro z hz
        exact ⟨hz.1,hz.2.1,lt_trans hz.2.2 ht.2⟩
      have hmeasure : volume.restrict E ≤ volume.restrict Q0 :=
        Measure.restrict_mono hEsub le_rfl
      have hmon : (∫ z in E, |F z|) ≤ ∫ z in Q0, |F z| :=
        integral_mono_measure hmeasure (Eventually.of_forall fun _ => abs_nonneg _) hFabs
      calc
        _ ≤ ∫ z in E, |F z| := abs_integral_le_integral_abs
        _ ≤ ∫ z in Q0, |F z| := hmon
        _ ≤ Ceta*Cgrad := hFglobal
        _ ≤ C0 := by dsimp only [C0]; linarith
    exact ⟨hEndpoint,hfluxBound⟩
  have hInitialNonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,0) := by
    obtain ⟨M,hM⟩ := hu.2.1
    have hD8 : D ⊆ PParabolic.euclideanBall (n := n) 8 := subset_closure.trans hD8closure
    have hprodSub : D ×ˢ Ioo (0 : ℝ) ((2 : ℝ)^p.val) ⊆
        PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo (0 : ℝ) ((2 : ℝ)^p.val) :=
      Set.prod_mono hD8 subset_rfl
    have hsource : ∀ᵐ z ∂volume.restrict
        (D ×ˢ Ioo (0 : ℝ) ((2 : ℝ)^p.val)), 0 ≤ u z := by
      have hMlocal := hM.filter_mono
        (ae_mono (Measure.restrict_mono hprodSub le_rfl))
      filter_upwards [hMlocal] with z hz
      exact hz.1
    have hTpos : 0 < (2 : ℝ)^p.val := Real.rpow_pos_of_pos (by norm_num) _
    have hright := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.right_lebesgue_slice_on_compact (hu := hu) D
      hDcompact hD8closure 0 ⟨le_rfl,hTpos⟩)
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_right_l2_slice
      D 0 ((2 : ℝ)^p.val) hTpos u hsource hright.1
      (by simpa only [one_mul,zero_add] using hright.2)
  have hTbound : 2 ≤ (2 : ℝ)^p.val := by
    calc
      2 = (2 : ℝ)^1 := by norm_num [Real.rpow_one]
      _ ≤ (2 : ℝ)^p.val := Real.rpow_le_rpow_of_exponent_le
        (by norm_num) (by linarith only [hp])
  have hTpos : 0 < (2 : ℝ)^p.val := Real.rpow_pos_of_pos (by norm_num) _
  have hU0 : IntegrableOn (fun x => u (x,0)) D :=
    Wiener.LocalEnergy.Degenerate.cold_mass_slice_integrable hn p u G hu 0 ⟨le_rfl,hTpos⟩
  have hEtaMeas : AEStronglyMeasurable eta (volume.restrict D) :=
    heta.continuous.aestronglyMeasurable
  have hEtaBound : ∀ᵐ x ∂volume.restrict D, ‖eta x‖ ≤ 1 := by
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(heta01 x).1],(heta01 x).2⟩
  have hUeta0 : Integrable (fun x => u (x,0)*eta x) (volume.restrict D) :=
    hU0.mul_bdd hEtaMeas hEtaBound
  have hB1sub : PParabolic.euclideanBall (n := n) 1 ⊆ D := by
    intro x hx
    change PParabolic.spatialLength x < 1 at hx
    change PParabolic.spatialLength x < 5/4
    linarith
  have hB1eq : (∫ x in PParabolic.euclideanBall (n := n) 1, u (x,0)) =
      ∫ x in PParabolic.euclideanBall (n := n) 1, u (x,0)*eta x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) 1).measurableSet] with x hx
    rw [hetaPlateau x hx,mul_one]
  have hmu : volume.restrict (PParabolic.euclideanBall (n := n) 1) ≤ volume.restrict D :=
    Measure.restrict_mono hB1sub le_rfl
  have hUetaNonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,0)*eta x := by
    filter_upwards [hInitialNonneg] with x hx
    exact mul_nonneg hx (heta01 x).1
  have hmassInitial : (∫ x in PParabolic.euclideanBall (n := n) 1, u (x,0)) ≤
      (∫ x in D, u (x,0)*eta x) := by
    calc
      _ = ∫ x in PParabolic.euclideanBall (n := n) 1, u (x,0)*eta x := hB1eq
      _ ≤ ∫ x in D, u (x,0)*eta x :=
        integral_mono_measure hmu hUetaNonneg hUeta0
  have hImp : (2*C0 ≤ (∫ x in PParabolic.euclideanBall (n := n) 1, u (x,0))) →
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        C0 ≤ (∫ x in D, u (x,t)) := by
    intro hmass
    have hS0 : 2*C0 ≤ (∫ x in D, u (x,0)*eta x) := hmass.trans hmassInitial
    filter_upwards [hMassAE,ae_restrict_mem
      ((isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)).measurableSet)] with t hmassData ht
    have htT : t ∈ Ioo (0 : ℝ) ((2 : ℝ)^p.val) :=
      ⟨ht.1,lt_of_lt_of_le (lt_trans ht.2 (by norm_num)) hTbound⟩
    have hU : IntegrableOn (fun x => u (x,t)) D :=
      Wiener.LocalEnergy.Degenerate.cold_mass_slice_integrable hn p u G hu t ⟨htT.1.le,htT.2⟩
    have hnonT := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.nonneg_on_compact_slice (hu := hu) D hDcompact hD8closure t htT)
    have hUeta : Integrable (fun x => u (x,t)*eta x) (volume.restrict D) :=
      hU.mul_bdd hEtaMeas hEtaBound
    have hUetaLe : (∫ x in D, u (x,t)*eta x) ≤ ∫ x in D, u (x,t) := by
      apply integral_mono_ae hUeta hU
      filter_upwards [hnonT] with x hx
      exact (mul_le_mul_of_nonneg_left (heta01 x).2 hx).trans_eq (mul_one _)
    have hSlo : C0 ≤ (∫ x in D, u (x,t)*eta x) := by
      have hfluxLe : (∫ z in D ×ˢ Ioo (0 : ℝ) t, F z) ≤ C0 :=
        (abs_le.mp hmassData.2).2
      linarith only [hS0,hmassData.1,hfluxLe]
    exact hSlo.trans hUetaLe
  exact ⟨hFint,hInitial,hFluxSmall,hMassAE,hImp⟩

end Wiener.LocalEnergy.Degenerate
