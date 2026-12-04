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
import all PParabolic.Regularity.Degenerate.Cold.Negative.Averaging
import all PParabolic.Regularity.Degenerate.Cold.NegativeRegularization
import all PParabolic.Regularity.Degenerate.Cold.Negative.FluxHelpers
import all PParabolic.Regularity.Degenerate.Cold.Negative.AveragedTestHelpers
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

local notation3 "coldPowerCutoff" => (fun (epsilon delta r : ℝ) => (max r 0+delta)^epsilon)

local notation3 "coldPowerPrimitive" => (fun (epsilon delta r : ℝ) => ∫ s in (0 : ℝ)..r, (max s 0+delta)^epsilon)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_averaged_test (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpembed : 2*(n : ℝ)/((n : ℝ)+2) < p.val)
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
    (c d : ℝ) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (delta : ℝ) (hdelta : 0 < delta) :
    let N := coldPowerCutoff epsilon delta
    let F := coldPowerPrimitive epsilon delta
    ∀ h : ℝ, 0 < h → h < b-d →
      let vh := fun z : PParabolic.Space n × ℝ => h⁻¹*(∫ t in z.2..z.2+h, v (z.1,t))
      let Gh := fun z : PParabolic.Space n × ℝ => h⁻¹ • (∫ t in z.2..z.2+h, G (z.1,t))
      let Ah := fun z : PParabolic.Space n × ℝ => h⁻¹ • (∫ t in z.2..z.2+h, PParabolic.Equation.pFlux p (G (z.1,t)))
      let dvh := fun z : PParabolic.Space n × ℝ => h⁻¹*(v (z.1,z.2+h)-v z)
      let W := fun z => (phi z)^p.val*N (vh z)
      let H := fun z => ((phi z)^p.val*epsilon*(vh z+delta)^(epsilon-1)) • Gh z +
        (p.val*(phi z)^(p.val-1)*N (vh z)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z
      let Q := E ×ˢ Ioo c d
      let P := fun z => F (vh z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z
      MemLp W p.q (volume.restrict Q) ∧ MemLp H p.q (volume.restrict Q) ∧
      (∀ᵐ z ∂volume.restrict Q, 1 ≤ vh z ∧
        deriv (fun t => F (vh (z.1,t))) z.2 = dvh z*N (vh z)) ∧
      (∃ Z : PParabolic.FunctionSpaces.Evolution.Time c d → PParabolic.FunctionSpaces.DirichletSpace hn p hE hEb,
        MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure c d) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure c d,
          (Z t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E] (fun x => W (x,t.val)) ∧
          (Z t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E] (fun x => H (x,t.val))) ∧
      IntegrableOn (fun z => dvh z*N (vh z)*(phi z)^p.val) Q ∧
      IntegrableOn (fun z => inner ℝ (Ah z) (H z)) Q ∧ IntegrableOn P Q ∧
      IntegrableOn (fun x => F (vh (x,c))*(phi (x,c))^p.val) E ∧
      IntegrableOn (fun x => F (vh (x,d))*(phi (x,d))^p.val) E ∧
      0 ≤ (∫ z in Q, dvh z*N (vh z)*(phi z)^p.val+inner ℝ (Ah z) (H z)) ∧
      (∫ z in Q, dvh z*N (vh z)*(phi z)^p.val) =
        (∫ x in E, F (vh (x,d))*(phi (x,d))^p.val) -
        (∫ x in E, F (vh (x,c))*(phi (x,c))^p.val) - (∫ z in Q, P z) ∧
      (∫ z in Q, P z) ≤
        (∫ x in E, F (vh (x,d))*(phi (x,d))^p.val) -
        (∫ x in E, F (vh (x,c))*(phi (x,c))^p.val) +
        (∫ z in Q, inner ℝ (Ah z) (H z)) := by
  have _ := hD
  have _ := hab
  have _ := henergy
  have _ := hpath
  have _ := hpembed
  let N : ℝ → ℝ := fun r => (max r 0+delta)^epsilon
  let F : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, (max s 0+delta)^epsilon
  change ∀ h : ℝ, 0 < h → h < b-d → _
  intro h hh hhb
  let vh := fun z : PParabolic.Space n × ℝ => h⁻¹*(∫ t in z.2..z.2+h, v (z.1,t))
  let Gh := fun z : PParabolic.Space n × ℝ => h⁻¹ • (∫ t in z.2..z.2+h, G (z.1,t))
  let Ah := fun z : PParabolic.Space n × ℝ => h⁻¹ • (∫ t in z.2..z.2+h, PParabolic.Equation.pFlux p (G (z.1,t)))
  let dvh := fun z : PParabolic.Space n × ℝ => h⁻¹*(v (z.1,z.2+h)-v z)
  let W := fun z => (phi z)^p.val*N (vh z)
  let H := fun z => ((phi z)^p.val*epsilon*(vh z+delta)^(epsilon-1)) • Gh z +
    (p.val*(phi z)^(p.val-1)*N (vh z)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z
  let Q := E ×ˢ Ioo c d
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let P := fun z => F (vh z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z
  let Tphys := fun z => dvh z*N (vh z)*(phi z)^p.val
  change MemLp W p.q μ ∧ MemLp H p.q μ ∧
    (∀ᵐ z ∂μ, 1 ≤ vh z ∧ deriv (fun t => F (vh (z.1,t))) z.2 = dvh z*N (vh z)) ∧
    (∃ Z : PParabolic.FunctionSpaces.Evolution.Time c d → PParabolic.FunctionSpaces.DirichletSpace hn p hE hEb,
      MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure c d) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure c d,
        (Z t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E] (fun x => W (x,t.val)) ∧
        (Z t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E] (fun x => H (x,t.val))) ∧
    Integrable Tphys μ ∧ Integrable (fun z => inner ℝ (Ah z) (H z)) μ ∧ Integrable P μ ∧
    Integrable (fun x => F (vh (x,c))*(phi (x,c))^p.val) (volume.restrict E) ∧
    Integrable (fun x => F (vh (x,d))*(phi (x,d))^p.val) (volume.restrict E) ∧
    0 ≤ (∫ z, Tphys z+inner ℝ (Ah z) (H z) ∂μ) ∧
    (∫ z, Tphys z ∂μ) =
      (∫ x in E, F (vh (x,d))*(phi (x,d))^p.val) -
      (∫ x in E, F (vh (x,c))*(phi (x,c))^p.val) - (∫ z, P z ∂μ) ∧
    (∫ z, P z ∂μ) ≤
      (∫ x in E, F (vh (x,d))*(phi (x,d))^p.val) -
      (∫ x in E, F (vh (x,c))*(phi (x,c))^p.val) +
      (∫ z, inner ℝ (Ah z) (H z) ∂μ)
  have hQ : MeasurableSet Q := hE.measurableSet.prod measurableSet_Ioo
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E c d = μ := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hEb.measure_lt_top.ne
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((hEb.prod (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self)).measure_lt_top.ne)
  have hED0 : E ⊆ D := subset_closure.trans hED
  have hsource (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) : z.2 ∈ Ioo a b :=
    ⟨hac.trans hz.2.1,hz.2.2.trans hdb⟩
  obtain ⟨K,hK,hKE,hsK⟩ := hsupport
  obtain ⟨L,hLip⟩ := hphi
  have hphiAll (x : PParabolic.Space n) (t : ℝ) (ht : t ∈ Icc a b) :
      0 ≤ phi (x,t) ∧ phi (x,t) ≤ 1 := by
    by_cases hx : x ∈ D
    · exact hphi01 (x,t) ⟨hx,ht⟩
    · have hxK : x ∉ K := fun h => hx (hED0 (hKE h))
      have hzero : phi (x,t) = 0 := image_eq_zero_of_notMem_tsupport (f := fun x => phi (x,t))
        (fun h => hxK (hsK t ht h))
      rw [hzero]
      exact ⟨le_rfl,zero_le_one⟩
  obtain ⟨q,Cq,hq,hq01,hqeq⟩ := Wiener.LocalEnergy.Degenerate.cold_normalized_power_cutoff p hLip hphiAll
  obtain ⟨⟨LN,hNLip⟩,_,_,hNpos,hFd,_,_,_⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_regularized_test_profile epsilon delta he0 he1 hdelta
  have hNc : Continuous N := hNLip.continuous
  have hFN (r : ℝ) : deriv F r = N r := (hFd r).deriv
  have hF1 : ContDiff ℝ 1 F := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun r => (hFd r).differentiableAt,?_⟩
    have hd : deriv F = N := funext hFN
    rw [hd]
    exact hNc
  have hNb (r : ℝ) : |N r| ≤ delta^epsilon := by
    rw [abs_of_pos (hNpos r).1]
    exact (hNpos r).2
  have hNphysical (r : ℝ) (hr : 1 ≤ r) : N r = (r+delta)^epsilon := by
    dsimp only [N]
    rw [max_eq_left (zero_le_one.trans hr)]
  obtain ⟨J,A,hJ,hA0,hJA,hJphysical⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_shifted_negative_power_extension epsilon delta he0 he1 hdelta
  have hJN (r : ℝ) (hr : 1 ≤ r) : J r = N r :=
    (hJphysical r hr).1.trans (hNphysical r hr).symm
  obtain ⟨M,hr⟩ := hbound
  obtain ⟨heavg,hAh,hravg⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_forward_averages_energy_on_interior
    p hE hEb hEc hED hac hcd hv.1 hr hh hhb
  change PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E c d vh Gh at heavg
  change MemLp Ah p.dual.q μ at hAh
  change (∀ᵐ z ∂μ, 1 ≤ vh z ∧ vh z ≤ M) at hravg
  have hchainq : ∀ᵐ z ∂μ, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q z =
      (p.val*(phi z)^(p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z := by
    have hc := (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cutoff_product_derivatives hLip p.val p.one_lt.le
      (fun _ => (1 : ℝ)) contDiff_const).filter_mono
        (ae_mono (show μ ≤ volume from Measure.restrict_le_self))
    filter_upwards [hc,ae_restrict_mem hQ] with z hz hzQ
    have hloc := Wiener.LocalEnergy.Degenerate.cold_strip_derivatives_eq (q := q) (f := fun y => (phi y)^p.val) hqeq z (hsource z hzQ)
    exact hloc.2.1.trans (by simpa only [mul_one,one_mul] using hz.1)
  have heJ := Wiener.LocalEnergy.Degenerate.cold_composition_energy p hE hEb heavg hJ hJA
  have heqJ := Wiener.LocalEnergy.Degenerate.cold_lipschitz_product_energy p hE hEb heJ hq hq01
  have hWval : (fun z => q z*J (vh z)) =ᵐ[μ] W := by
    filter_upwards [hravg,ae_restrict_mem hQ] with z hz hzQ
    change q z*J (vh z) = (phi z)^p.val*N (vh z)
    rw [hqeq z.1 z.2 ⟨(hsource z hzQ).1.le,(hsource z hzQ).2.le⟩,hJN _ hz.1]
  have hHval : (fun z => q z • (deriv J (vh z) • Gh z)+J (vh z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q z)
      =ᵐ[μ] H := by
    filter_upwards [hravg,hchainq,ae_restrict_mem hQ] with z hz hqz hzQ
    rw [hqeq z.1 z.2 ⟨(hsource z hzQ).1.le,(hsource z hzQ).2.le⟩,
      (hJphysical _ hz.1).2,hJN _ hz.1,hqz]
    dsimp only [H]
    simp only [smul_smul,mul_assoc,mul_left_comm,mul_comm]
  have heWH : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E c d W H := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := heqJ)
    (hμ ▸ hWval) (hμ ▸ hHval))
  have hsW : ∀ t ∈ Ioo c d, ∀ x ∉ K, W (x,t) = 0 := by
    intro t ht x hx
    have ht0 : t ∈ Icc a b := ⟨(hac.trans ht.1).le,(ht.2.trans hdb).le⟩
    have hzero : phi (x,t) = 0 := image_eq_zero_of_notMem_tsupport (f := fun x => phi (x,t)) (fun h => hx (hsK t ht0 h))
    dsimp only [W]
    rw [hzero,Real.zero_rpow p.pos.ne',zero_mul]
  have hWbound (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) : ‖W z‖ ≤ delta^epsilon := by
    have hφ := hphiAll z.1 z.2 ⟨(hsource z hz).1.le,(hsource z hz).2.le⟩
    have hpow0 := Real.rpow_nonneg hφ.1 p.val
    have hpow1 := Real.rpow_le_one hφ.1 hφ.2 p.pos.le
    change ‖(phi z)^p.val*N (vh z)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hpow0 (hNpos _).1.le)]
    exact (mul_le_of_le_one_left (hNpos _).1.le hpow1).trans (hNpos _).2
  have hWnonneg (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) : 0 ≤ W z :=
    mul_nonneg (Real.rpow_nonneg (hphiAll z.1 z.2
      ⟨(hsource z hz).1.le,(hsource z hz).2.le⟩).1 _) (hNpos _).1.le
  obtain ⟨Z,hZm,hZs⟩ := Wiener.LocalEnergy.Degenerate.cold_compact_energy_dirichlet_profile hn p hE hEb hK hKE heWH hsW
  let a0 := (a+c)/2
  let b0 := (b+d+h)/2
  have haa0 : a < a0 := by dsimp only [a0]; linarith only [hac]
  have ha0c : a0 < c := by dsimp only [a0]; linarith only [hac]
  have hdhb0 : d+h < b0 := by dsimp only [b0]; linarith only [hhb]
  have hb0b : b0 < b := by dsimp only [b0]; linarith only [hhb]
  have ha0b0 : a0 < b0 := by linarith only [ha0c,hcd,hh,hdhb0]
  have hsrcset : closure E ×ˢ Icc a0 b0 ⊆ D ×ˢ Ioo a b := by
    intro z hz
    exact ⟨hED hz.1,haa0.trans_le hz.2.1,hz.2.2.trans_lt hb0b⟩
  have hsrc := hv.1.2.2 E hE hEc a0 b0 ha0b0 hsrcset
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a0 b0) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict E).prod (volume.restrict (Ioo a0 b0))))
  let u0 := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a0 b0 v
  let A0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a0 b0 v)
  let F0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.averagedSourceFlux p a0 b0 h G
  have hwin (z : PParabolic.Space n × ℝ) (hz : z.2 ∈ Icc c d) : z.2 ∈ Ioo a0 (b0-h) :=
    ⟨ha0c.trans_le hz.1,by linarith only [hz.2,hdhb0]⟩
  have hu0 (z : PParabolic.Space n × ℝ) (hz : z.2 ∈ Ioo a0 (b0-h)) : u0 z = vh z := by
    unfold u0 PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.movingTimeAverage_sourceTimeExtension_eq v z hz,
      Wiener.LocalEnergy.Degenerate.moving_average_interval_eq _ hh.le]
    rfl
  have hA0 (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) : A0 z = dvh z :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient_sourceTimeExtension_eq v hh.le z
      (hwin z ⟨hz.2.1.le,hz.2.2.le⟩)
  have hFraw := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_raw_vector_average_eq_extension p.dual
    (PParabolic.Equation.Internal.memLp_pFlux p hsrc.gradient_memLp) h
  have hF0 : F0 =ᵐ[μ] Ah := by
    have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E c d ≤ (volume.restrict E).prod volume :=
      Measure.prod_mono le_rfl Measure.restrict_le_self
    have hf := hFraw.filter_mono (ae_mono hm)
    rw [hμ] at hf
    filter_upwards [hf,ae_restrict_mem hQ] with z hz hzQ
    have heq := hz (hwin z ⟨hzQ.2.1.le,hzQ.2.2.le⟩)
    change PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.pFlux p (G (z.1,t))) z.2 = F0 z at heq
    exact heq.symm.trans (Wiener.LocalEnergy.Degenerate.moving_average_interval_eq _ hh.le z.2)
  have hp2 : (2 : ℝ≥0∞) ≤ p.q := by
    calc
      (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
      _ ≤ p.q := ENNReal.ofReal_le_ofReal hp.le
  have hchain0 := Wiener.LocalEnergy.Degenerate.cold_source_primitive_chain hEb hh
    (hsrc.value_memLp.mono_exponent hp2) hFd hNc
  have hchain : ∀ᵐ z ∂μ, 1 ≤ vh z ∧
      deriv (fun t => F (vh (z.1,t))) z.2 = dvh z*N (vh z) := by
    have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E c d ≤ (volume.restrict E).prod volume :=
      Measure.prod_mono le_rfl Measure.restrict_le_self
    have hc := hchain0.filter_mono (ae_mono hm)
    rw [hμ] at hc
    filter_upwards [hc,hravg,ae_restrict_mem hQ] with z hz hrz hzQ
    refine ⟨hrz.1,?_⟩
    change deriv (fun t => F (u0 (z.1,t))) z.2 = A0 z*N (u0 z) at hz
    have hnear : (fun t => F (u0 (z.1,t))) =ᶠ[𝓝 z.2]
        (fun t => F (vh (z.1,t))) := by
      filter_upwards [isOpen_Ioo.mem_nhds (hwin z ⟨hzQ.2.1.le,hzQ.2.2.le⟩)] with t ht
      rw [hu0 (z.1,t) ht]
    rw [← hnear.deriv_eq,hz,hA0 z hzQ,hu0 z (hwin z ⟨hzQ.2.1.le,hzQ.2.2.le⟩)]
  obtain ⟨hTi,hPi,hend,htime⟩ := Wiener.LocalEnergy.Degenerate.cold_source_primitive_time p hEb hcd.le hh
    hsrc hF1 hNc hFN hNb hq hq01
  rw [hμ] at hTi hPi htime
  let Ts := fun z => A0 z*N (u0 z)*q z
  let Ps := fun z => F (u0 z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z
  change Integrable Ts μ at hTi
  change Integrable Ps μ at hPi
  have hTeq : Ts =ᵐ[μ] Tphys := by
    filter_upwards [ae_restrict_mem hQ] with z hz
    change A0 z*N (u0 z)*q z = dvh z*N (vh z)*(phi z)^p.val
    rw [hA0 z hz,hu0 z (hwin z ⟨hz.2.1.le,hz.2.2.le⟩),
      hqeq z.1 z.2 ⟨(hsource z hz).1.le,(hsource z hz).2.le⟩]
  have hPeq : Ps =ᵐ[μ] P := by
    filter_upwards [ae_restrict_mem hQ] with z hz
    change F (u0 z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z = P z
    dsimp only [P]
    rw [hu0 z (hwin z ⟨hz.2.1.le,hz.2.2.le⟩),
      (Wiener.LocalEnergy.Degenerate.cold_strip_derivatives_eq (f := fun y => (phi y)^p.val) hqeq z (hsource z hz)).2.2]
  have hTd : Integrable Tphys μ := hTi.congr hTeq
  have hPd : Integrable P μ := hPi.congr hPeq
  have hendpoint (t : ℝ) (ht : t ∈ Icc c d) :
      (fun x => F (u0 (x,t))*q (x,t)) =ᵐ[volume.restrict E]
        fun x => F (vh (x,t))*(phi (x,t))^p.val := by
    filter_upwards with x
    rw [hu0 (x,t) (hwin (x,t) ht),hqeq x t
      ⟨(hac.trans_le ht.1).le,(ht.2.trans_lt hdb).le⟩]
  have hIc := (hend c).congr (hendpoint c ⟨le_rfl,hcd.le⟩)
  have hId := (hend d).congr (hendpoint d ⟨hcd.le,le_rfl⟩)
  change (∫ z, Ts z ∂μ) =
    (∫ x in E, F (u0 (x,d))*q (x,d))-
    (∫ x in E, F (u0 (x,c))*q (x,c))-(∫ z, Ps z ∂μ) at htime
  rw [integral_congr_ae hTeq,integral_congr_ae hPeq,
    integral_congr_ae (hendpoint c ⟨le_rfl,hcd.le⟩),
    integral_congr_ae (hendpoint d ⟨hcd.le,le_rfl⟩)] at htime
  obtain ⟨_,hFi,hpos⟩ := Wiener.LocalEnergy.Degenerate.cold_compact_forward_test p hv hE hEc hK hKE ha0b0 hsrcset
    hh ha0c hdhb0 heWH hsW (Real.rpow_nonneg hdelta.le epsilon) hWbound hWnonneg
  rw [hμ] at hFi hpos
  have hFlux : Integrable (fun z => inner ℝ (Ah z) (H z)) μ := by
    apply hFi.congr
    filter_upwards [hF0] with z hz
    change inner ℝ (F0 z) (H z) = inner ℝ (Ah z) (H z)
    rw [hz]
  have hresEq : (fun z => A0 z*W z+inner ℝ (F0 z) (H z)) =ᵐ[μ]
      fun z => Tphys z+inner ℝ (Ah z) (H z) := by
    filter_upwards [hF0,ae_restrict_mem hQ] with z hz hzQ
    rw [hA0 z hzQ,hz]
    dsimp only [W,Tphys]
    ring
  change 0 ≤ ∫ z, A0 z*W z+inner ℝ (F0 z) (H z) ∂μ at hpos
  rw [integral_congr_ae hresEq] at hpos
  have hfinal : (∫ z, P z ∂μ) ≤
      (∫ x in E, F (vh (x,d))*(phi (x,d))^p.val)-
      (∫ x in E, F (vh (x,c))*(phi (x,c))^p.val)+
      (∫ z, inner ℝ (Ah z) (H z) ∂μ) := by
    have hpositive := hpos
    rw [integral_add hTd hFlux] at hpositive
    linarith only [hpositive,htime]
  exact ⟨hμ ▸ heWH.value_memLp,hμ ▸ heWH.gradient_memLp,hchain,⟨Z,hZm,hZs⟩,
    hTd,hFlux,hPd,hIc,hId,hpos,htime,hfinal⟩

end Wiener.LocalEnergy.Degenerate
