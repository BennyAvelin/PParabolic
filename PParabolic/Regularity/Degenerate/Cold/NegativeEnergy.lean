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
import all PParabolic.Regularity.Degenerate.Cold.Negative.NegativeTestingLimits
import all PParabolic.Regularity.Degenerate.Cold.Negative.NegativeEnergyHelpers
import all PParabolic.Regularity.Degenerate.Cold.NegativeTesting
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

local notation3 "coldLocalL2Path" => (fun {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) =>
  ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) → closure E ⊆ D →
    ∀ t ∈ Ico a b,
      MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
      Tendsto (fun tau => eLpNorm (fun x => v (x,tau)-v (x,t)) 2
        (volume.restrict E)) (𝓝[Ico a b] t) (𝓝 0))

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_negative_energy_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpembed : 2*(n : ℝ)/((n : ℝ)+2) < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)), IsOpen D →
      ∀ a b : ℝ, a < b → ∀ (v : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a b) v G →
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hpembed D a b v G →
      coldLocalL2Path D a b v →
      (∃ L : ℝ, ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b), 1 ≤ v z ∧ v z ≤ L) →
      ∀ epsilon : ℝ, -1 < epsilon → epsilon < 0 →
      ∀ phi : PParabolic.Space n × ℝ → ℝ,
      (∃ K : ℝ≥0, LipschitzWith K phi) →
      (∀ z ∈ D ×ˢ Icc a b, 0 ≤ phi z ∧ phi z ≤ 1) →
      (∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ D ∧
        ∀ t ∈ Icc a b, tsupport (fun x => phi (x,t)) ⊆ K) →
      (∀ x ∈ D, phi (x,b) = 0) →
      ENNReal.ofReal (abs epsilon) *
        (∫⁻ z in D ×ˢ Ioo a b,
          ENNReal.ofReal ((v z)^(epsilon-1)*‖G z‖^p.val*(phi z)^p.val)) +
        essSup (fun t => ∫⁻ x in D,
          ENNReal.ofReal ((v (x,t))^(1+epsilon)*(phi (x,t))^p.val))
            (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal (C/(abs epsilon)^(p.val-1)) *
        (∫⁻ z in D ×ˢ Ioo a b,
          ENNReal.ofReal ((v z)^(p.val-1+epsilon)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val)) +
      ENNReal.ofReal (C/((abs epsilon)*(1+epsilon))) *
        (∫⁻ z in D ×ˢ Ioo a b,
          ENNReal.ofReal ((v z)^(1+epsilon)*
            max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z) 0)) := by
  obtain ⟨Ct,hCt,hTest⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_negative_test_constant n hn p hp hpembed
  let C := 3*(Ct+1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro D hD a b hab v G hv henergy hpath hbound epsilon he0 he1 phi hphi hphi01 hsupport htop
  let e := |epsilon|
  let q := 1+epsilon
  let Q := D ×ˢ Ioo a b
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let A := fun z => v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val
  let B := fun z => v z^(p.val-1+epsilon)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val
  let M := fun z => p.val*v z^epsilon*phi z^(p.val-1)*
    inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)
  let P := fun z => v z^q/q*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) z
  let F := fun t => ∫ x in D,v (x,t)^q/q*phi (x,t)^p.val
  let R := fun z => v z^q*max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) z) 0
  let N := fun z => max (-P z) 0
  have he : 0 < e := abs_pos.mpr (ne_of_lt he1)
  have he_le : e ≤ 1 := by dsimp only [e]; rw [abs_of_neg he1]; linarith only [he0]
  have hq : 0 < q := by dsimp only [q]; linarith only [he0]
  have hq_le : q ≤ 1 := by dsimp only [q]; linarith only [he1]
  have heq : epsilon = -e := by dsimp only [e]; rw [abs_of_neg he1,neg_neg]
  have ht := hTest D hD a b hab v G hv henergy hpath hbound epsilon he0 he1
    phi hphi hphi01 hsupport htop
  dsimp only at ht
  rcases ht with ⟨hAi,hBi,hMi,hPi,hSliceI,_hPair,hWindows,_hFlow,hFtop,_hMPrefix,_hAPrefix,_hRetained⟩
  change Integrable A μ at hAi
  change Integrable B μ at hBi
  change Integrable M μ at hMi
  change Integrable P μ at hPi
  change Tendsto F (𝓝[<] b) (𝓝 0) at hFtop
  obtain ⟨L,hL⟩ := hbound
  have hPhi : ∀ᵐ z ∂μ,0 ≤ phi z ∧ phi z ≤ 1 := by
    filter_upwards [ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet] with z hz
    exact hphi01 z ⟨hz.1,hz.2.1.le,hz.2.2.le⟩
  have hA0 : ∀ᵐ z ∂μ,0 ≤ A z := by
    filter_upwards [hL,hPhi] with z hvz hphiz
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hvz.1) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg hphiz.1 _)
  have hB0 : ∀ᵐ z ∂μ,0 ≤ B z := hL.mono fun z hz =>
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hz.1) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hR0 : ∀ᵐ z ∂μ,0 ≤ R z := hL.mono fun z hz =>
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hz.1) _) (le_max_right _ _)
  have hRN : R =ᵐ[μ] (fun z => q*N z) := by
    filter_upwards [hL] with z hvz
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_time_density_identity _ _ q
      (Real.rpow_nonneg (zero_le_one.trans hvz.1) _) hq
  have hNm : AEStronglyMeasurable N μ :=
    (hPi.1.neg.aemeasurable.max aemeasurable_const).aestronglyMeasurable
  have hPabs : Integrable (fun z => |P z|) μ := by simpa only [Real.norm_eq_abs] using hPi.norm
  have hNi : Integrable N μ := by
    apply hPabs.mono' hNm
    filter_upwards with z
    rw [Real.norm_of_nonneg (le_max_right (-P z) 0)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have hRi : Integrable R μ := (hNi.const_mul q).congr hRN.symm
  have hRdiv : Integrable (fun z => R z/q) μ := by
    simpa only [div_eq_mul_inv] using hRi.mul_const q⁻¹
  have hPpoint : ∀ᵐ z ∂μ,-P z ≤ R z/q := by
    filter_upwards [hRN] with z hz
    have hEqR : R z/q = N z := by rw [hz]; field_simp [hq.ne']
    rw [hEqR]
    exact le_max_left _ _
  have hPbound (c : ℝ) (hac : a ≤ c) :
      -(∫ z in D ×ˢ Ioo c b,P z) ≤ (∫ z in Q,R z)/q := by
    have hsub : D ×ˢ Ioo c b ⊆ Q := fun z hz => ⟨hz.1,hac.trans_lt hz.2.1,hz.2.2⟩
    have hμS : volume.restrict (D ×ˢ Ioo c b) ≤ μ := Measure.restrict_mono hsub le_rfl
    have h := integral_mono_ae (hPi.neg.mono_measure hμS) (hRdiv.mono_measure hμS)
      (hPpoint.filter_mono (ae_mono hμS))
    simp only [Pi.neg_apply] at h
    rw [integral_neg,integral_div] at h
    exact h.trans (div_le_div_of_nonneg_right (integral_mono_measure hμS hR0 hRi) hq.le)
  have hTerminal (c : ℝ) (hac : a ≤ c) (hcb : c < b) :
      e/2*(∫ z in D ×ˢ Ioo c b,A z)+F c ≤
        Ct*e^(1-p.val)*(∫ z in D ×ˢ Ioo c b,B z)-(∫ z in D ×ˢ Ioo c b,P z) := by
    have hPl := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_integral_upper_window_limit hD.measurableSet hac hPi
    have hAl := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_integral_upper_window_limit hD.measurableSet hac hAi
    have hBl := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_integral_upper_window_limit hD.measurableSet hac hBi
    have hMl := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_integral_upper_window_limit hD.measurableSet hac hMi
    have hRight : Tendsto (fun d => F d-F c+epsilon*(∫ z in D ×ˢ Ioo c d,A z)+
        (∫ z in D ×ˢ Ioo c d,M z)) (𝓝[<] b)
        (𝓝 (0-F c+epsilon*(∫ z in D ×ˢ Ioo c b,A z)+(∫ z in D ×ˢ Ioo c b,M z))) :=
      ((hFtop.sub_const (F c)).add (hAl.const_mul epsilon)).add hMl
    have hRightM : Tendsto (fun d => e/2*(∫ z in D ×ˢ Ioo c d,A z)+
        Ct*e^(1-p.val)*(∫ z in D ×ˢ Ioo c d,B z)) (𝓝[<] b)
        (𝓝 (e/2*(∫ z in D ×ˢ Ioo c b,A z)+Ct*e^(1-p.val)*(∫ z in D ×ˢ Ioo c b,B z))) :=
      (hAl.const_mul (e/2)).add (hBl.const_mul (Ct*e^(1-p.val)))
    have hW1 : ∀ᶠ d in 𝓝[<] b,(∫ z in D ×ˢ Ioo c d,P z) ≤
        F d-F c+epsilon*(∫ z in D ×ˢ Ioo c d,A z)+(∫ z in D ×ˢ Ioo c d,M z) := by
      filter_upwards [(eventually_gt_nhds hcb).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with d hcd hdb
      exact (hWindows c d hac hcd hdb).1
    have hW2 : ∀ᶠ d in 𝓝[<] b,(∫ z in D ×ˢ Ioo c d,M z) ≤
        e/2*(∫ z in D ×ˢ Ioo c d,A z)+Ct*e^(1-p.val)*(∫ z in D ×ˢ Ioo c d,B z) := by
      filter_upwards [(eventually_gt_nhds hcb).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with d hcd hdb
      exact (hWindows c d hac hcd hdb).2
    have h1 := le_of_tendsto_of_tendsto hPl hRight hW1
    have h2 := le_of_tendsto_of_tendsto hMl hRightM hW2
    rw [heq] at h1
    linarith only [h1,h2]
  let K := Ct*e^(1-p.val)*(∫ z in Q,B z)+(∫ z in Q,R z)/q
  have hBtot : 0 ≤ ∫ z in Q,B z := integral_nonneg_of_ae hB0
  have hRtot : 0 ≤ ∫ z in Q,R z := integral_nonneg_of_ae hR0
  have hcoef : 0 ≤ Ct*e^(1-p.val) := mul_nonneg hCt.le (Real.rpow_nonneg he.le _)
  have hK : 0 ≤ K := add_nonneg (mul_nonneg hcoef hBtot) (div_nonneg hRtot hq.le)
  have hFa0 : 0 ≤ F a := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_source_weighted_slice_nonneg p D hD a b hab v hpath
    ⟨L,hL⟩ phi hphi01 hsupport q hq a ⟨le_rfl,hab⟩
  have hBulkReal : e*(∫ z in Q,A z) ≤ 2*K := by
    have hT := hTerminal a le_rfl hab
    have hP := hPbound a le_rfl
    change e/2*(∫ z in Q,A z)+F a ≤ Ct*e^(1-p.val)*(∫ z in Q,B z)-(∫ z in Q,P z) at hT
    dsimp only [K]
    linarith only [hT,hP,hFa0]
  have hFbound (t : ℝ) (ht : t ∈ Ioo a b) : F t ≤ K := by
    have hsub : D ×ˢ Ioo t b ⊆ Q := fun z hz => ⟨hz.1,ht.1.trans hz.2.1,hz.2.2⟩
    have hμS : volume.restrict (D ×ˢ Ioo t b) ≤ μ := Measure.restrict_mono hsub le_rfl
    have hAterm : 0 ≤ e/2*(∫ z in D ×ˢ Ioo t b,A z) :=
      mul_nonneg (half_pos he).le (integral_nonneg_of_ae (hA0.filter_mono (ae_mono hμS)))
    have hBmon := mul_le_mul_of_nonneg_left (integral_mono_measure hμS hB0 hBi) hcoef
    have hT := hTerminal t ht.1.le ht.2
    have hP := hPbound t ht.1.le
    dsimp only [K]
    linarith only [hT,hP,hAterm,hBmon]
  have hVeq (t : ℝ) : (∫ x in D,v (x,t)^q*phi (x,t)^p.val) = q*F t := by
    rw [show q*F t = ∫ x in D,q*(v (x,t)^q/q*phi (x,t)^p.val) by rw [integral_const_mul]]
    apply integral_congr_ae
    filter_upwards with x
    field_simp [hq.ne']
  have hVbound (t : ℝ) (ht : t ∈ Ioo a b) : (∫ x in D,v (x,t)^q*phi (x,t)^p.val) ≤ K := by
    rw [hVeq t]
    exact (mul_le_mul_of_nonneg_left (hFbound t ht) hq.le).trans (mul_le_of_le_one_left hK hq_le)
  have hProdRange : ∀ᵐ z ∂(volume.restrict D).prod (volume.restrict (Ioo a b)),1 ≤ v z ∧ v z ≤ L := by
    simpa only [Measure.prod_restrict,←Measure.volume_eq_prod] using hL
  have hSections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hProdRange
  have hTimeAE : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (∫⁻ x in D,ENNReal.ofReal (v (x,t)^q*phi (x,t)^p.val)) ≤ ENNReal.ofReal K := by
    filter_upwards [hSections,ae_restrict_mem measurableSet_Ioo] with t hvr ht
    have hnn : ∀ᵐ x ∂volume.restrict D,0 ≤ v (x,t)^q*phi (x,t)^p.val := by
      filter_upwards [hvr,ae_restrict_mem hD.measurableSet] with x hvx hx
      exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hvx.1) _)
        (Real.rpow_nonneg (hphi01 (x,t) ⟨hx,ht.1.le,ht.2.le⟩).1 _)
    rw [←ofReal_integral_eq_lintegral_ofReal (hSliceI t ⟨ht.1.le,ht.2⟩) hnn]
    exact ENNReal.ofReal_le_ofReal (hVbound t ht)
  have hEss := essSup_le_of_ae_le _ hTimeAE
  have hBulkExt : ENNReal.ofReal e*(∫⁻ z in Q,ENNReal.ofReal (A z)) ≤ ENNReal.ofReal (2*K) := by
    rw [←ofReal_integral_eq_lintegral_ofReal hAi hA0,←ENNReal.ofReal_mul he.le]
    exact ENNReal.ofReal_le_ofReal hBulkReal
  have hCB : 0 ≤ C/e^(p.val-1) := div_nonneg hC.le (Real.rpow_nonneg he.le _)
  have hCR : 0 ≤ C/(e*q) := div_nonneg hC.le (mul_nonneg he.le hq.le)
  change ENNReal.ofReal e*(∫⁻ z in Q,ENNReal.ofReal (A z))+
      essSup (fun t => ∫⁻ x in D,ENNReal.ofReal (v (x,t)^q*phi (x,t)^p.val)) (volume.restrict (Ioo a b)) ≤
    ENNReal.ofReal (C/e^(p.val-1))*(∫⁻ z in Q,ENNReal.ofReal (B z))+
      ENNReal.ofReal (C/(e*q))*(∫⁻ z in Q,ENNReal.ofReal (R z))
  calc
    _ ≤ ENNReal.ofReal (2*K)+ENNReal.ofReal K := add_le_add hBulkExt hEss
    _ = ENNReal.ofReal (3*K) := by
      rw [←ENNReal.ofReal_add (mul_nonneg (by norm_num) hK) hK]
      congr 1
      ring
    _ ≤ ENNReal.ofReal ((C/e^(p.val-1))*(∫ z in Q,B z)+(C/(e*q))*(∫ z in Q,R z)) :=
      ENNReal.ofReal_le_ofReal (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_energy_coefficients p hCt.le he he_le hq hBtot hRtot)
    _ = _ := by
      rw [ENNReal.ofReal_add (mul_nonneg hCB hBtot) (mul_nonneg hCR hRtot),
        ENNReal.ofReal_mul hCB,ENNReal.ofReal_mul hCR,
        ofReal_integral_eq_lintegral_ofReal hBi hB0,ofReal_integral_eq_lintegral_ofReal hRi hR0]

end Wiener.LocalEnergy.Degenerate
