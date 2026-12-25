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
import PParabolic.Equation.Weak.Renormalized.StateBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz
import PParabolic.Regularity.Degenerate.Cold.LiteralDefinitions
import PParabolic.Regularity.Degenerate.Cold.ReflectedPower
import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Continuity
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import PParabolic.Analysis.PositivePartEnergy
import PParabolic.Existence.Reaction.IntervalInvariance
import PParabolic.FunctionSpaces.Sobolev.Nonlinear.WeakCutoff
import PParabolic.Equation.Weak.Testing.ScalarPrimitive
import PParabolic.Equation.Weak.TruncatedEnergySteps
import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.Equation.Weak.AveragedResidual.VectorResidual
import PParabolic.FunctionSpaces.Sobolev.GlobalSobolevChain
import PParabolic.Equation.Weak.Testing.Steklov
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import PParabolic.Analysis.FiniteMeasureNormConvergence
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Necessity.DifferenceEnergy.RawProfiles
import PParabolic.Equation.Operator.FluxLpContinuity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import PParabolic.Regularity.Power.Young
import PParabolic.Regularity.Entropy.Calculus.ODE
import PParabolic.Regularity.Power.Integrability
import all PParabolic.Regularity.Degenerate.Cold.Negative.SliceRange
import all PParabolic.Regularity.Degenerate.Cold.Negative.TruncationHelpers
import all PParabolic.Regularity.Degenerate.Cold.NegativeTruncationRemoval
import all PParabolic.Regularity.Degenerate.Cold.Negative.NegativeTestingWindow
import PParabolic.Equation.Weak.ForcedEnergyEquation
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

local notation3 "coldPowerCutoff" => (fun (epsilon delta r : ℝ) => (max r 0+delta)^epsilon)
local notation3 "coldPowerPrimitive" => (fun (epsilon delta r : ℝ) => ∫ s in (0 : ℝ)..r, (max s 0+delta)^epsilon)
local notation3 "coldLocalL2Path" => (fun {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) =>
  ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) → closure E ⊆ D →
    ∀ t ∈ Ico a b,
      MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
      Tendsto (fun tau => eLpNorm (fun x => v (x,tau)-v (x,t)) 2
        (volume.restrict E)) (𝓝[Ico a b] t) (𝓝 0))

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_flux_pairing_identity {n : ℕ} (p : PParabolic.Exponent)
    (epsilon v phi : ℝ) (G grad : PParabolic.HilbertVec n) :
    inner ℝ (PParabolic.Equation.pFlux p G)
      ((epsilon*v^(epsilon-1)*phi^p.val) • G+
        (p.val*v^epsilon*phi^(p.val-1)) • grad) =
      epsilon*(v^(epsilon-1)*‖G‖^p.val*phi^p.val)+
        p.val*v^epsilon*phi^(p.val-1)*inner ℝ (PParabolic.Equation.pFlux p G) grad := by
  have hself : inner ℝ (PParabolic.Equation.pFlux p G) G = ‖G‖^p.val := by
    rw [real_inner_comm,PParabolic.Equation.Internal.inner_self_pFlux]
  rw [inner_add_right,inner_smul_right,inner_smul_right,hself]
  ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_abs_mixed_flux {n : ℕ} (p : PParabolic.Exponent) (C0 : ℝ)
    (hYoung : ∀ (eps v g c d : ℝ), 0 < eps → 0 < v → 0 ≤ g → 0 ≤ c → 0 ≤ d →
      p.val*v^eps*g^(p.val-1)*c^(p.val-1)*d ≤
        (eps/2)*v^(eps-1)*g^p.val*c^p.val+
          C0*eps^(1-p.val)*v^(p.val-1+eps)*d^p.val)
    (epsilon v phi : ℝ) (G grad : PParabolic.HilbertVec n)
    (heps : 0 < |epsilon|) (hv : 0 < v) (hphi : 0 ≤ phi) :
    |p.val*v^epsilon*phi^(p.val-1)*inner ℝ (PParabolic.Equation.pFlux p G) grad| ≤
      (|epsilon|/2)*v^(epsilon-1)*‖G‖^p.val*phi^p.val+
        C0*|epsilon|^(1-p.val)*v^(p.val-1+epsilon)*‖grad‖^p.val := by
  have hpos := Wiener.LocalEnergy.Degenerate.cold_HC09_young_mixed_flux p C0 hYoung epsilon v G grad phi heps hv hphi
  have hneg := Wiener.LocalEnergy.Degenerate.cold_HC09_young_mixed_flux p C0 hYoung epsilon v G (-grad) phi heps hv hphi
  have hneg' : -(p.val*v^epsilon*phi^(p.val-1)*inner ℝ (PParabolic.Equation.pFlux p G) grad) ≤
      (|epsilon|/2)*v^(epsilon-1)*‖G‖^p.val*phi^p.val+
        C0*|epsilon|^(1-p.val)*v^(p.val-1+epsilon)*‖grad‖^p.val := by
    simpa only [inner_neg_right,norm_neg,mul_neg] using hneg
  exact abs_le.mpr ⟨by simpa only [neg_neg] using neg_le_neg hneg',hpos⟩

private theorem cold_negative_cutoff_integrability {n : ℕ} (p : PParabolic.Exponent)
    {D E : Set (PParabolic.Space n)} (hD : IsOpen D) (hE : IsOpen E)
    (hEb : Bornology.IsBounded E) (hED : E ⊆ D) {a b : ℝ}
    (v : PParabolic.Space n × ℝ → ℝ) (hvm : AEStronglyMeasurable v
      (volume.restrict (D ×ˢ Ioo a b)))
    {L : ℝ} (hbound : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b), 1 ≤ v z ∧ v z ≤ L)
    (epsilon : ℝ) (phi : PParabolic.Space n × ℝ → ℝ) {Kphi : ℝ≥0}
    (hphi : LipschitzWith Kphi phi)
    (hphi01 : ∀ z ∈ D ×ˢ Icc a b, 0 ≤ phi z ∧ phi z ≤ 1) :
    IntegrableOn (fun z => v z^(p.val-1+epsilon)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val)
      (E ×ˢ Ioo a b) ∧
    IntegrableOn (fun z => v z^(1+epsilon)/(1+epsilon)*
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) z) (E ×ˢ Ioo a b) := by
  let Q := E ×ˢ Ioo a b
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((hEb.prod (Metric.isBounded_Ioo a b)).measure_lt_top.ne)
  have hsource : Q ⊆ D ×ˢ Ioo a b := fun z hz => ⟨hED hz.1,hz.2⟩
  have hμ : μ ≤ volume.restrict (D ×ˢ Ioo a b) := Measure.restrict_mono hsource le_rfl
  have hvsm : AEStronglyMeasurable v μ := hvm.mono_measure hμ
  have hrange : ∀ᵐ z ∂μ, 1 ≤ v z ∧ v z ≤ L := hbound.filter_mono (ae_mono hμ)
  have hpowSm (r : ℝ) : AEStronglyMeasurable (fun z => v z^r) μ :=
    PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hvsm (hrange.mono fun _ hz => hz.1) r
  have hpowB (r : ℝ) : ∀ᵐ z ∂μ, ‖v z^r‖ ≤ max 1 (L^r) :=
    hrange.mono fun _ hz => PParabolic.Regularity.Internal.LocalEnergy.Power.rpow_bound_of_one_le hz.1 hz.2
  have hGrad : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi) p.q μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_first_partials_lipschitz hphi μ).2.mono_exponent le_top
  have hGradInt : Integrable (fun z => ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val) μ := by
    simpa only [PParabolic.Exponent.q_toReal] using hGrad.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  refine ⟨hGradInt.bdd_mul (hpowSm _) (hpowB _), ?_⟩
  obtain ⟨w,Cw,hwLip,_hw01,hwEq⟩ := cold_HC08_clamp_power p hphi hphi01
  have hTimeW : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w) μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_first_partials_lipschitz hwLip μ).1.integrable (by simp)
  have hTimeEq : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w =ᵐ[μ]
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) := by
    filter_upwards [ae_restrict_mem (hE.prod isOpen_Ioo).measurableSet] with z hz
    exact (cold_HC08_strip_derivatives_eq_on_open hD hwEq z (hED hz.1) hz.2).2.2
  have hTime : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val)) μ :=
    hTimeW.congr hTimeEq
  apply ((hTime.bdd_mul (hpowSm (1+epsilon)) (hpowB (1+epsilon))).const_mul
    ((1+epsilon)⁻¹)).congr
  filter_upwards with z
  ring

private theorem cold_negative_local_densities (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpembed : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b : ℝ) (hab : a < b)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hv : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a b) v G)
    (henergy : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hpembed D a b v G)
    (hpath : coldLocalL2Path D a b v)
    (hbound : ∃ L : ℝ, ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b), 1 ≤ v z ∧ v z ≤ L)
    (epsilon : ℝ) (he0 : -1 < epsilon) (he1 : epsilon < 0)
    (E : Set (PParabolic.Space n)) (hE : IsOpen E) (hEb : Bornology.IsBounded E)
    (hEc : IsCompact (closure E)) (hED : closure E ⊆ D)
    (phi : PParabolic.Space n × ℝ → ℝ) (hphi : ∃ K : ℝ≥0, LipschitzWith K phi)
    (hphi01 : ∀ z ∈ D ×ˢ Icc a b, 0 ≤ phi z ∧ phi z ≤ 1)
    (hsupport : ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ E ∧
      ∀ t ∈ Icc a b, tsupport (fun x => phi (x,t)) ⊆ K)
    (c d : ℝ) (hac : a < c) (hcd : c < d) (hdb : d < b) :
    IntegrableOn (fun z => v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val) (E ×ˢ Ioo c d) ∧
    IntegrableOn (fun z => p.val*v z^epsilon*phi z^(p.val-1)*
      inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)) (E ×ˢ Ioo c d) := by
  let Q := E ×ˢ Ioo c d
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  have hsource : Q ⊆ D ×ˢ Ioo a b := fun z hz =>
    ⟨hED (subset_closure hz.1),hac.trans hz.2.1,hz.2.2.trans hdb⟩
  have hμ : μ ≤ volume.restrict (D ×ˢ Ioo a b) := Measure.restrict_mono hsource le_rfl
  obtain ⟨L,hL⟩ := hbound
  have hrange : ∀ᵐ z ∂μ, 1 ≤ v z ∧ v z ≤ L := hL.filter_mono (ae_mono hμ)
  have hvsm : AEStronglyMeasurable v μ := hv.1.1.mono_measure hμ
  have hG : MemLp G p.q μ := cold_HC08_local_source_G_memLp hD hEc hED hac hdb hv.1
  rcases hphi with ⟨Kphi,hphiLip⟩
  have hPhi : ∀ᵐ z ∂μ, 0 ≤ phi z ∧ phi z ≤ 1 := by
    filter_upwards [ae_restrict_mem (hE.prod isOpen_Ioo).measurableSet] with z hz
    exact hphi01 z ⟨hED (subset_closure hz.1),(hac.trans hz.2.1).le,(hz.2.2.trans hdb).le⟩
  have hA := PParabolic.Regularity.Internal.LocalEnergy.Power.integrable_power_gradient (eps := epsilon) p hvsm hG
    hphiLip.continuous.aestronglyMeasurable (hrange.mono fun _ hz => hz.1)
    (hrange.mono fun _ hz => hz.2) (hPhi.mono fun _ hz => hz.1) (hPhi.mono fun _ hz => hz.2)
  have htr := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_truncation_removal n hn p hp hpembed D hD a b hab
    v G hv henergy hpath ⟨L,hL⟩ epsilon he0 he1 E hE hEb hEc hED phi
    ⟨Kphi,hphiLip⟩ hphi01 hsupport c d hac hcd hdb
  refine ⟨hA, (htr.2.1.sub (hA.const_mul epsilon)).congr ?_⟩
  filter_upwards with z
  simp only [Pi.sub_apply]
  rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_flux_pairing_identity]
  ring

private theorem cold_time_lintegral_exhaustion {n : ℕ} {E : Set (PParabolic.Space n)}
    (hE : MeasurableSet E) {a b : ℝ} {delta : ℕ → ℝ}
    (hd : ∀ j, 0 ≤ delta j) (hanti : Antitone delta)
    (ht : Tendsto delta atTop (𝓝 0)) (f : PParabolic.Space n × ℝ → ℝ≥0∞)
    (hf : AEMeasurable f (volume.restrict (E ×ˢ Ioo a b))) :
    (∫⁻ z in E ×ˢ Ioo a b, f z) =
      ⨆ j, ∫⁻ z in E ×ˢ Ioo (a+delta j) (b-delta j), f z := by
  let Q := E ×ˢ Ioo a b
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let S : ℕ → Set (PParabolic.Space n × ℝ) := fun j => E ×ˢ Ioo (a+delta j) (b-delta j)
  have hS (j : ℕ) : MeasurableSet (S j) := hE.prod measurableSet_Ioo
  have hSQ (j : ℕ) : S j ⊆ Q := by
    intro z hz
    exact ⟨hz.1,by linarith only [hz.2.1,hd j],by linarith only [hz.2.2,hd j]⟩
  have hSmono : Monotone S := by
    intro i j hij z hz
    exact ⟨hz.1,by linarith only [hz.2.1,hanti hij],by linarith only [hz.2.2,hanti hij]⟩
  let F : ℕ → PParabolic.Space n × ℝ → ℝ≥0∞ := fun j => (S j).indicator f
  have hFm (j : ℕ) : AEMeasurable (F j) μ := hf.indicator (hS j)
  have hFmono : Monotone F := by
    intro i j hij z
    by_cases hz : z ∈ S i
    · simp only [F,indicator_of_mem hz,indicator_of_mem (hSmono hij hz)]
      exact le_rfl
    · simp only [F,indicator_of_notMem hz]
      exact bot_le
  have hlim : ∀ᵐ z ∂μ, (⨆ j, F j z) = f z := by
    filter_upwards [ae_restrict_mem (hE.prod measurableSet_Ioo)] with z hz
    have ha := ht.eventually (gt_mem_nhds (sub_pos.mpr hz.2.1))
    have hb := ht.eventually (gt_mem_nhds (sub_pos.mpr hz.2.2))
    apply iSup_eq_of_tendsto (fun i j hij => hFmono hij z)
    apply tendsto_const_nhds.congr'
    filter_upwards [ha,hb] with j hja hjb
    have hzS : z ∈ S j := ⟨hz.1,by linarith only [hja],by linarith only [hjb]⟩
    exact (indicator_of_mem hzS f).symm
  have hEq : (fun z => ⨆ j, F j z) =ᵐ[μ] f := hlim
  calc
    _ = ∫⁻ z, ⨆ j, F j z ∂μ := lintegral_congr_ae hEq.symm
    _ = ⨆ j, ∫⁻ z, F j z ∂μ := lintegral_iSup' hFm
      (Eventually.of_forall fun z i j hij => hFmono hij z)
    _ = _ := by
      congr 1
      funext j
      rw [show F j = (S j).indicator f from rfl,lintegral_indicator (hS j)]
      change (∫⁻ z, f z ∂(volume.restrict Q).restrict (S j)) = _
      rw [Measure.restrict_restrict (hS j),inter_eq_left.mpr (hSQ j)]

private theorem cold_integrable_of_bounded_windows {n : ℕ} {E : Set (PParabolic.Space n)}
    (hE : MeasurableSet E) {a b C : ℝ} (hab : a < b)
    {f : PParabolic.Space n × ℝ → ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict (E ×ˢ Ioo a b)))
    (hf0 : ∀ᵐ z ∂volume.restrict (E ×ˢ Ioo a b), 0 ≤ f z)
    (hlocal : ∀ c d : ℝ, a < c → c < d → d < b →
      IntegrableOn f (E ×ˢ Ioo c d) ∧ (∫ z in E ×ˢ Ioo c d, f z) ≤ C) :
    IntegrableOn f (E ×ˢ Ioo a b) := by
  obtain ⟨delta,hanti,hdbounds,hdt⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_source_exhaustion_buffers (R := 1) zero_lt_one hab
  have hsub (j : ℕ) : E ×ˢ Ioo (a+delta j) (b-delta j) ⊆ E ×ˢ Ioo a b := by
    intro z hz
    exact ⟨hz.1,by linarith only [hz.2.1,(hdbounds j).1],by linarith only [hz.2.2,(hdbounds j).1]⟩
  have hfin : (∫⁻ z in E ×ˢ Ioo a b, ENNReal.ofReal (f z)) ≤ ENNReal.ofReal C := by
    rw [cold_time_lintegral_exhaustion hE (fun j => (hdbounds j).1.le)
      hanti.antitone hdt _ hfm.aemeasurable.ennreal_ofReal]
    apply iSup_le
    intro j
    have hcd : a+delta j < b-delta j := by linarith only [(hdbounds j).2.2]
    obtain ⟨hi,hbound⟩ := hlocal _ _ (by linarith only [(hdbounds j).1]) hcd
      (by linarith only [(hdbounds j).1])
    have h0 := hf0.filter_mono (ae_mono (Measure.restrict_mono (hsub j) le_rfl))
    rw [←ofReal_integral_eq_lintegral_ofReal hi h0]
    exact ENNReal.ofReal_le_ofReal hbound
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_of_nonneg_lintegral_ne_top hfm hf0
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfin)

private theorem cold_negative_global_coercive_integrability (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpembed : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b : ℝ) (hab : a < b)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hv : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a b) v G)
    (henergy : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hpembed D a b v G)
    (hpath : coldLocalL2Path D a b v)
    (hbound : ∃ L : ℝ, ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b), 1 ≤ v z ∧ v z ≤ L)
    (epsilon : ℝ) (he0 : -1 < epsilon) (he1 : epsilon < 0)
    (E : Set (PParabolic.Space n)) (hE : IsOpen E) (hEb : Bornology.IsBounded E)
    (hEc : IsCompact (closure E)) (hED : closure E ⊆ D)
    (phi : PParabolic.Space n × ℝ → ℝ) (hphi : ∃ K : ℝ≥0, LipschitzWith K phi)
    (hphi01 : ∀ z ∈ D ×ˢ Icc a b, 0 ≤ phi z ∧ phi z ≤ 1)
    (hsupport : ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ E ∧
      ∀ t ∈ Icc a b, tsupport (fun x => phi (x,t)) ⊆ K) :
    IntegrableOn (fun z => v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val)
      (E ×ˢ Ioo a b) := by
  let A := fun z => v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val
  let B := fun z => v z^(p.val-1+epsilon)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val
  let M := fun z => p.val*v z^epsilon*phi z^(p.val-1)*
    inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)
  let P := fun z => v z^(1+epsilon)/(1+epsilon)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) z
  let F := fun t => ∫ x in E, v (x,t)^(1+epsilon)/(1+epsilon)*phi (x,t)^p.val
  let Q := E ×ˢ Ioo a b
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let ν : Measure (PParabolic.Space n) := volume.restrict E
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hEb.measure_lt_top.ne
  obtain ⟨L,hL⟩ := hbound
  obtain ⟨Kphi,hphiLip⟩ := hphi
  obtain ⟨C0,hC0,hYoung⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_cutoff_young_constant p
  have heps : 0 < |epsilon| := abs_pos.mpr (ne_of_lt he1)
  have hq : 0 < 1+epsilon := by linarith only [he0]
  have hsource : Q ⊆ D ×ˢ Ioo a b := fun z hz => ⟨hED (subset_closure hz.1),hz.2⟩
  have hμ : μ ≤ volume.restrict (D ×ˢ Ioo a b) := Measure.restrict_mono hsource le_rfl
  have hrange : ∀ᵐ z ∂μ, 1 ≤ v z ∧ v z ≤ L := hL.filter_mono (ae_mono hμ)
  have hPhi : ∀ᵐ z ∂μ, 0 ≤ phi z ∧ phi z ≤ 1 := by
    filter_upwards [ae_restrict_mem (hE.prod isOpen_Ioo).measurableSet] with z hz
    exact hphi01 z ⟨hED (subset_closure hz.1),hz.2.1.le,hz.2.2.le⟩
  obtain ⟨hBi,hPi⟩ := cold_negative_cutoff_integrability p hD hE hEb
    (subset_closure.trans hED) v hv.1.1 hL epsilon phi hphiLip hphi01
  change Integrable B μ at hBi
  change Integrable P μ at hPi
  have hvsm : AEStronglyMeasurable v μ := hv.1.1.mono_measure hμ
  have hGsm : AEStronglyMeasurable G μ := hv.1.2.1.mono_measure hμ
  have hAm : AEStronglyMeasurable A μ :=
    ((PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hvsm (hrange.mono fun _ hz => hz.1)
      (epsilon-1)).mul (hGsm.norm.aemeasurable.pow_const p.val).aestronglyMeasurable).mul
      (hphiLip.continuous.aemeasurable.pow_const p.val).aestronglyMeasurable
  have hA0 : ∀ᵐ z ∂μ, 0 ≤ A z := by
    filter_upwards [hrange,hPhi] with z hvz hphiz
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hvz.1) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg hphiz.1 _)
  have hB0 : ∀ᵐ z ∂μ, 0 ≤ B z := hrange.mono fun z hz =>
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hz.1) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  let K : ℝ := (max 1 (L^(1+epsilon))/(1+epsilon))*ν.real univ
  have hFbound (t : ℝ) (ht : t ∈ Ico a b) : |F t| ≤ K := by
    have hr := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_l2_path_range_every_slice hE hEb hEc hED hpath hL t ht
    have hbnd : ∀ᵐ x ∂ν,
        ‖v (x,t)^(1+epsilon)/(1+epsilon)*phi (x,t)^p.val‖ ≤
          max 1 (L^(1+epsilon))/(1+epsilon) := by
      filter_upwards [hr,ae_restrict_mem hE.measurableSet] with x hx hxE
      have hp01 := hphi01 (x,t) ⟨hED (subset_closure hxE),ht.1,ht.2.le⟩
      have hpow : ‖phi (x,t)^p.val‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hp01.1 _)]
        exact Real.rpow_le_one hp01.1 hp01.2 p.pos.le
      rw [norm_mul]
      calc
        _ ≤ ‖v (x,t)^(1+epsilon)/(1+epsilon)‖ :=
          mul_le_of_le_one_right (norm_nonneg _) hpow
        _ ≤ _ := by
          rw [norm_div,Real.norm_of_nonneg hq.le]
          exact div_le_div_of_nonneg_right (PParabolic.Regularity.Internal.LocalEnergy.Power.rpow_bound_of_one_le hx.1 hx.2) hq.le
    simpa only [F,K,ν,Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hbnd
  let coef : ℝ := C0*|epsilon|^(1-p.val)
  have hcoef : 0 ≤ coef := mul_nonneg hC0 (Real.rpow_nonneg (abs_nonneg _) _)
  let C : ℝ := (2*K+(∫ z in Q, |P z|)+coef*(∫ z in Q,B z))/(|epsilon|/2)
  apply cold_integrable_of_bounded_windows hE.measurableSet hab hAm hA0
  intro c d hac hcd hdb
  let S := E ×ˢ Ioo c d
  have hSQ : S ⊆ Q := fun z hz => ⟨hz.1,hac.trans hz.2.1,hz.2.2.trans hdb⟩
  have hμS : volume.restrict S ≤ μ := Measure.restrict_mono hSQ le_rfl
  obtain ⟨hAi,hMi⟩ := cold_negative_local_densities n hn p hp hpembed D hD a b hab
    v G hv henergy hpath ⟨L,hL⟩ epsilon he0 he1 E hE hEb hEc hED phi
    ⟨Kphi,hphiLip⟩ hphi01 hsupport c d hac hcd hdb
  have hBiS : Integrable B (volume.restrict S) := hBi.mono_measure hμS
  have hMpoint : ∀ᵐ z ∂volume.restrict S, M z ≤ |epsilon|/2*A z+coef*B z := by
    filter_upwards [hrange.filter_mono (ae_mono hμS),hPhi.filter_mono (ae_mono hμS)] with z hvz hphiz
    have h := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_abs_mixed_flux p C0 hYoung epsilon (v z) (phi z)
      (G z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z) heps (zero_lt_one.trans_le hvz.1) hphiz.1
    exact (le_abs_self (M z)).trans (by simpa only [M,A,B,coef,mul_assoc] using h)
  have hMbound : (∫ z in S,M z) ≤ |epsilon|/2*(∫ z in S,A z)+coef*(∫ z in S,B z) := by
    have h := integral_mono_ae hMi ((hAi.const_mul (|epsilon|/2)).add (hBiS.const_mul coef)) hMpoint
    simp only [Pi.add_apply] at h
    rwa [integral_add (hAi.const_mul (|epsilon|/2)) (hBiS.const_mul coef),
      integral_const_mul,integral_const_mul] at h
  have hFluxEq : (∫ z in S, inner ℝ (PParabolic.Equation.pFlux p (G z))
      ((epsilon*v z^(epsilon-1)*phi z^p.val) • G z+
        (p.val*v z^epsilon*phi z^(p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)) =
      epsilon*(∫ z in S,A z)+(∫ z in S,M z) := by
    simp_rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_flux_pairing_identity]
    exact integral_add (hAi.const_mul epsilon) hMi |>.trans (by rw [integral_const_mul])
  have hWindow : (∫ z in S,P z) ≤ F d-F c+epsilon*(∫ z in S,A z)+(∫ z in S,M z) := by
    have h := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_interior_window_pairing hn p hp hpembed D hD a b hab
      v G hv henergy hpath ⟨L,hL⟩ epsilon he0 he1 E hE hEb hEc hED phi
      ⟨Kphi,hphiLip⟩ hphi01 hsupport c d hac hcd hdb
    change (∫ z in S,P z) ≤ F d-F c+_ at h
    rw [hFluxEq] at h
    linarith only [h]
  have hPbound : -(∫ z in Q,|P z|) ≤ (∫ z in S,P z) := by
    have h := abs_integral_le_integral_abs (f := P) (μ := volume.restrict S)
    have hmono := integral_mono_measure hμS (Eventually.of_forall fun z => abs_nonneg (P z)) hPi.norm
    have habs : |∫ z in S,P z| ≤ ∫ z in Q,|P z| := h.trans hmono
    exact (abs_le.mp habs).1
  have hBbound : (∫ z in S,B z) ≤ (∫ z in Q,B z) := integral_mono_measure hμS hB0 hBi
  have hFd := (abs_le.mp (hFbound d ⟨(hac.trans hcd).le,hdb⟩)).2
  have hFc := (abs_le.mp (hFbound c ⟨hac.le,hcd.trans hdb⟩)).1
  have hMbound' := hMbound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hBbound hcoef))
  have heq : epsilon = -|epsilon| := by rw [abs_of_neg he1,neg_neg]
  rw [heq] at hWindow
  have hcore : (|epsilon|/2)*(∫ z in S,A z) ≤
      2*K+(∫ z in Q,|P z|)+coef*(∫ z in Q,B z) := by
    linarith only [hWindow,hMbound',hPbound,hFd,hFc]
  refine ⟨hAi,?_⟩
  exact (le_div_iff₀ (half_pos heps)).mpr (by simpa only [mul_comm] using hcore)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_global_densities (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpembed : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b : ℝ) (hab : a < b)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hv : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a b) v G)
    (henergy : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hpembed D a b v G)
    (hpath : coldLocalL2Path D a b v)
    (hbound : ∃ L : ℝ, ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b), 1 ≤ v z ∧ v z ≤ L)
    (epsilon : ℝ) (he0 : -1 < epsilon) (he1 : epsilon < 0)
    (E : Set (PParabolic.Space n)) (hE : IsOpen E) (hEb : Bornology.IsBounded E)
    (hEc : IsCompact (closure E)) (hED : closure E ⊆ D)
    (phi : PParabolic.Space n × ℝ → ℝ) (hphi : ∃ K : ℝ≥0, LipschitzWith K phi)
    (hphi01 : ∀ z ∈ D ×ˢ Icc a b, 0 ≤ phi z ∧ phi z ≤ 1)
    (hsupport : ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ E ∧
      ∀ t ∈ Icc a b, tsupport (fun x => phi (x,t)) ⊆ K) :
    IntegrableOn (fun z => v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val) (E ×ˢ Ioo a b) ∧
    IntegrableOn (fun z => v z^(p.val-1+epsilon)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val) (E ×ˢ Ioo a b) ∧
    IntegrableOn (fun z => p.val*v z^epsilon*phi z^(p.val-1)*
      inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)) (E ×ˢ Ioo a b) ∧
    IntegrableOn (fun z => v z^(1+epsilon)/(1+epsilon)*
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) z) (E ×ˢ Ioo a b) := by
  have hAi := Wiener.LocalEnergy.Degenerate.cold_negative_global_coercive_integrability n hn p hp hpembed D hD a b hab
    v G hv henergy hpath hbound epsilon he0 he1 E hE hEb hEc hED phi hphi hphi01 hsupport
  obtain ⟨L,hL⟩ := hbound
  obtain ⟨Kphi,hphiLip⟩ := hphi
  obtain ⟨C0,_hC0,hYoung⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_cutoff_young_constant p
  obtain ⟨hBi,hPi⟩ := Wiener.LocalEnergy.Degenerate.cold_negative_cutoff_integrability p hD hE hEb
    (subset_closure.trans hED) v hv.1.1 hL epsilon phi hphiLip hphi01
  refine ⟨hAi,hBi,?_,hPi⟩
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict (E ×ˢ Ioo a b)
  have hsource : E ×ˢ Ioo a b ⊆ D ×ˢ Ioo a b :=
    fun z hz => ⟨hED (subset_closure hz.1),hz.2⟩
  have hμ : μ ≤ volume.restrict (D ×ˢ Ioo a b) := Measure.restrict_mono hsource le_rfl
  have hrange : ∀ᵐ z ∂μ, 1 ≤ v z ∧ v z ≤ L := hL.filter_mono (ae_mono hμ)
  have hPhi : ∀ᵐ z ∂μ, 0 ≤ phi z ∧ phi z ≤ 1 := by
    filter_upwards [ae_restrict_mem (hE.prod isOpen_Ioo).measurableSet] with z hz
    exact hphi01 z ⟨hED (subset_closure hz.1),hz.2.1.le,hz.2.2.le⟩
  have hvsm : AEStronglyMeasurable v μ := hv.1.1.mono_measure hμ
  have hGsm : AEStronglyMeasurable G μ := hv.1.2.1.mono_measure hμ
  have hGradsm : AEStronglyMeasurable (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi) μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_first_partials_lipschitz hphiLip μ).2.aestronglyMeasurable
  have hMsm : AEStronglyMeasurable (fun z => p.val*v z^epsilon*phi z^(p.val-1)*
      inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)) μ :=
    (((hvsm.aemeasurable.pow_const epsilon).aestronglyMeasurable.const_mul p.val).mul
      (hphiLip.continuous.aemeasurable.pow_const (p.val-1)).aestronglyMeasurable).mul
        (((PParabolic.Equation.Internal.continuous_pFlux p).comp_aestronglyMeasurable hGsm).inner hGradsm)
  apply ((hAi.const_mul (|epsilon|/2)).add
    (hBi.const_mul (C0*|epsilon|^(1-p.val)))).mono' hMsm
  filter_upwards [hrange,hPhi] with z hvz hphiz
  rw [Real.norm_eq_abs]
  have h := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_abs_mixed_flux p C0 hYoung epsilon (v z) (phi z)
    (G z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z) (abs_pos.mpr (ne_of_lt he1))
      (zero_lt_one.trans_le hvz.1) hphiz.1
  simpa only [Pi.add_apply,mul_assoc] using h

end Wiener.LocalEnergy.Degenerate
