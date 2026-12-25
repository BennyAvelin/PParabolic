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
import all PParabolic.Regularity.Degenerate.Cold.Negative.FluxHelpers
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

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_averaged_mixed_flux_limit (n : ℕ) (hn : 2 ≤ n)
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
    let Q := E ×ˢ Ioo c d
    let H := fun z => ((phi z)^p.val*epsilon*(v z+delta)^(epsilon-1)) • G z +
      (p.val*(phi z)^(p.val-1)*N (v z)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z
    let vh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => h⁻¹*(∫ t in z.2..z.2+h, v (z.1,t))
    let Gh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => h⁻¹ • (∫ t in z.2..z.2+h, G (z.1,t))
    let Ah := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => h⁻¹ • (∫ t in z.2..z.2+h, PParabolic.Equation.pFlux p (G (z.1,t)))
    let Hh := fun h z => ((phi z)^p.val*epsilon*(vh h z+delta)^(epsilon-1)) • Gh h z +
      (p.val*(phi z)^(p.val-1)*N (vh h z)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z
    MemLp H p.q (volume.restrict Q) ∧
    IntegrableOn (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) (H z)) Q ∧
    (∀ h : ℝ, 0 < h → h < b-d →
      MemLp (Hh h) p.q (volume.restrict Q) ∧ MemLp (Ah h) p.dual.q (volume.restrict Q) ∧
      IntegrableOn (fun z => inner ℝ (Ah h z) (Hh h z)) Q ∧
      IntegrableOn (fun z => ‖Ah h z-PParabolic.Equation.pFlux p (G z)‖*‖Hh h z‖) Q ∧
      IntegrableOn (fun z => ‖PParabolic.Equation.pFlux p (G z)‖*‖Hh h z-H z‖) Q) ∧
    Tendsto (fun h => eLpNorm (fun z => vh h z-v z) p.q (volume.restrict Q))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => eLpNorm (fun z => Gh h z-G z) p.q (volume.restrict Q))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => eLpNorm (fun z => Ah h z-PParabolic.Equation.pFlux p (G z)) p.dual.q (volume.restrict Q))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => eLpNorm (fun z => Hh h z-H z) p.q (volume.restrict Q))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => ∫ z in Q, ‖Ah h z-PParabolic.Equation.pFlux p (G z)‖*‖Hh h z‖) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => ∫ z in Q, ‖PParabolic.Equation.pFlux p (G z)‖*‖Hh h z-H z‖) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => ∫ z in Q, inner ℝ (Ah h z) (Hh h z)) (𝓝[>] 0)
      (𝓝 (∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (G z)) (H z))) := by
  have _ := hab
  have _ := henergy
  have _ := hpath
  have _ := hsupport
  let Q := E ×ˢ Ioo c d
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let N : ℝ → ℝ := fun r => (max r 0+delta)^epsilon
  let H := fun z => ((phi z)^p.val*epsilon*(v z+delta)^(epsilon-1)) • G z +
    (p.val*(phi z)^(p.val-1)*N (v z)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z
  let vh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => h⁻¹*(∫ t in z.2..z.2+h, v (z.1,t))
  let Gh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => h⁻¹ • (∫ t in z.2..z.2+h, G (z.1,t))
  let Ah := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => h⁻¹ • (∫ t in z.2..z.2+h, PParabolic.Equation.pFlux p (G (z.1,t)))
  let Hh := fun h z => ((phi z)^p.val*epsilon*(vh h z+delta)^(epsilon-1)) • Gh h z +
    (p.val*(phi z)^(p.val-1)*N (vh h z)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z
  change MemLp H p.q μ ∧ Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) (H z)) μ ∧
    (∀ h : ℝ, 0 < h → h < b-d → MemLp (Hh h) p.q μ ∧ MemLp (Ah h) p.dual.q μ ∧
      Integrable (fun z => inner ℝ (Ah h z) (Hh h z)) μ ∧
      Integrable (fun z => ‖Ah h z-PParabolic.Equation.pFlux p (G z)‖*‖Hh h z‖) μ ∧
      Integrable (fun z => ‖PParabolic.Equation.pFlux p (G z)‖*‖Hh h z-H z‖) μ) ∧
    Tendsto (fun h => eLpNorm (fun z => vh h z-v z) p.q μ) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => eLpNorm (fun z => Gh h z-G z) p.q μ) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => eLpNorm (fun z => Ah h z-PParabolic.Equation.pFlux p (G z)) p.dual.q μ) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => eLpNorm (fun z => Hh h z-H z) p.q μ) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => ∫ z, ‖Ah h z-PParabolic.Equation.pFlux p (G z)‖*‖Hh h z‖ ∂μ) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => ∫ z, ‖PParabolic.Equation.pFlux p (G z)‖*‖Hh h z-H z‖ ∂μ) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => ∫ z, inner ℝ (Ah h z) (Hh h z) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ z, inner ℝ (PParabolic.Equation.pFlux p (G z)) (H z) ∂μ))
  have hQmeas : MeasurableSet Q := hE.measurableSet.prod measurableSet_Ioo
  have hQU : Q ⊆ D ×ˢ Icc a b := by
    intro z hz
    exact ⟨hED (subset_closure hz.1),(hac.trans hz.2.1).le,(hz.2.2.trans hdb).le⟩
  have hQU' : Q ⊆ D ×ˢ Ioo a b := by
    intro z hz
    exact ⟨hED (subset_closure hz.1),hac.trans hz.2.1,hz.2.2.trans hdb⟩
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((hEb.prod (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self)).measure_lt_top.ne)
  obtain ⟨hvm,hGm,hFm,_,htv,htG,htF⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_forward_averages_strong_on_interior
    p hD hEc hED hac hdb hv.1
  obtain ⟨M,hr⟩ := hbound
  have hvone : ∀ᵐ z ∂μ, 1 ≤ v z :=
    (hr.filter_mono (ae_mono (Measure.restrict_mono hQU' le_rfl))).mono fun _ hz => hz.1
  have hμeq : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E c d = μ := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  have hdata (h : ℝ) (hh : 0 < h) (hhb : h < b-d) :
      MemLp (vh h) p.q μ ∧ MemLp (Gh h) p.q μ ∧ MemLp (Ah h) p.dual.q μ ∧
      (∀ᵐ z ∂μ, 1 ≤ vh h z) := by
    obtain ⟨he,hA,hrh⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_forward_averages_energy_on_interior
      p hE hEb hEc hED hac hcd hv.1 hr hh hhb
    exact ⟨hμeq ▸ he.value_memLp,hμeq ▸ he.gradient_memLp,hA,hrh.mono fun _ hz => hz.1⟩
  obtain ⟨T,A,hT,hA0,hTA,hphysical⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_shifted_negative_power_extension
    epsilon delta he0 he1 hdelta
  obtain ⟨L,hLip⟩ := hphi
  obtain ⟨hgrad,hgradbound⟩ := Wiener.LocalEnergy.Degenerate.lipschitz_spatial_gradient_data hLip μ
  let q : PParabolic.Space n × ℝ → ℝ := fun z => (phi z)^p.val
  let k : PParabolic.Space n × ℝ → ℝ := fun z => p.val*(phi z)^(p.val-1)
  let B : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => k z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z
  have hqc : Continuous q := (Real.continuous_rpow_const p.pos.le).comp hLip.continuous
  have hkc : Continuous k := continuous_const.mul
    ((Real.continuous_rpow_const (by linarith only [hp] : 0 ≤ p.val-1)).comp hLip.continuous)
  have hqbound : ∀ᵐ z ∂μ, ‖q z‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    have hz01 := hphi01 z (hQU hz)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hz01.1 _)]
    exact Real.rpow_le_one hz01.1 hz01.2 p.pos.le
  have hkbound : ∀ᵐ z ∂μ, ‖k z‖ ≤ p.val := by
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    have hz01 := hphi01 z (hQU hz)
    have hpow := Real.rpow_le_one hz01.1 hz01.2
      (by linarith only [hp] : 0 ≤ p.val-1)
    rw [Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg p.pos.le (Real.rpow_nonneg hz01.1 _))]
    exact (mul_le_mul_of_nonneg_left hpow p.pos.le).trans_eq (mul_one _)
  have hq : MemLp q ∞ μ := memLp_top_of_bound hqc.aestronglyMeasurable 1 hqbound
  have hk : MemLp k ∞ μ := memLp_top_of_bound hkc.aestronglyMeasurable p.val hkbound
  have hB : MemLp B ∞ μ := hk.smul hgrad
  let C : ℝ := p.val*((n : ℝ)*(L : ℝ))
  have hBbound : ∀ᵐ z ∂μ, ‖B z‖ ≤ C := by
    filter_upwards [hkbound] with z hz
    rw [norm_smul]
    exact mul_le_mul hz (hgradbound z) (norm_nonneg _) p.pos.le
  let Ktest := fun (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) z =>
    q z • (deriv T (u z) • g z) + T (u z) • B z
  have htestmem (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (hu : MemLp u p.q μ) (hg : MemLp g p.q μ) : MemLp (Ktest u g) p.q μ := by
    exact (hq.smul
      (PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound hu.aestronglyMeasurable hg hT hTA)).add
      ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hu hT hTA).smul hB)
  have htesteq (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (hu : ∀ᵐ z ∂μ, 1 ≤ u z) :
      Ktest u g =ᵐ[μ] fun z =>
        ((phi z)^p.val*epsilon*(u z+delta)^(epsilon-1)) • g z +
        (p.val*(phi z)^(p.val-1)*N (u z)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z := by
    filter_upwards [hu] with z hz
    obtain ⟨hTv,hTd⟩ := hphysical (u z) hz
    dsimp only [Ktest,q,B,k,N]
    rw [hTv,hTd,max_eq_left (zero_le_one.trans hz)]
    simp only [smul_smul]
    congr 1 <;> congr 1 <;> ring
  have hHeq : Ktest v G =ᵐ[μ] H := htesteq v G hvone
  have hHm : MemLp H p.q μ := (htestmem v G hvm hGm).ae_eq hHeq
  have hHhm (h : ℝ) (hh : 0 < h) (hhb : h < b-d) : MemLp (Hh h) p.q μ :=
    (htestmem (vh h) (Gh h) (hdata h hh hhb).1 (hdata h hh hhb).2.1).ae_eq
      (htesteq (vh h) (Gh h) (hdata h hh hhb).2.2.2)
  have hpair (f g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (hf : MemLp f p.dual.q μ) (hg : MemLp g p.q μ) :
      Integrable (fun z => inner ℝ (f z) (g z)) μ := by
    let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    exact memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hf hg)
  let I := {h : ℝ // 0 < h ∧ h < b-d}
  let l : Filter ℝ := 𝓝[>] 0
  let lI : Filter I := l.comap Subtype.val
  have hI : Set.range (Subtype.val : I → ℝ) ∈ l := by
    have hrange : Set.range (Subtype.val : I → ℝ) = Ioo 0 (b-d) := by
      ext h
      constructor
      · rintro ⟨i,rfl⟩
        exact i.property
      · intro hh
        exact ⟨⟨h,hh⟩,rfl⟩
    rw [hrange]
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.mpr hdb))] with h hh hhb
    exact ⟨hh,hhb⟩
  have hcomap : Tendsto (Subtype.val : I → ℝ) lI l := Filter.tendsto_comap
  have hbase := PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound hvm.aestronglyMeasurable hGm hT hTA
  let firstDiff (i : I) (z : PParabolic.Space n × ℝ) :=
    deriv T (vh i.val z) • Gh i.val z - deriv T (v z) • G z
  have hmain : Tendsto (fun i : I => eLpNorm (firstDiff i) p.q μ) lI (𝓝 0) :=
    Wiener.LocalEnergy.Degenerate.tendsto_deriv_smul_filter p
      (us := fun i : I => vh i.val) (gs := fun i : I => Gh i.val)
      (fun i => (hdata i.val i.property.1 i.property.2).1.aestronglyMeasurable) hvm.aestronglyMeasurable
      (fun i => (hdata i.val i.property.1 i.property.2).2.1) hGm
      (htv.comp hcomap) (htG.comp hcomap) hT hTA
  have hfirstMem (i : I) : MemLp (fun z => q z • firstDiff i z) p.q μ :=
    hq.smul ((PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound
      (hdata i.val i.property.1 i.property.2).1.aestronglyMeasurable
      (hdata i.val i.property.1 i.property.2).2.1 hT hTA).sub hbase)
  have hsecondMem (i : I) : MemLp (fun z => (T (vh i.val z)-T (v z)) • B z) p.q μ :=
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp
      (hdata i.val i.property.1 i.property.2).1 hT hTA).sub
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hvm hT hTA)).smul hB
  have hmainq : Tendsto (fun i : I => eLpNorm (fun z => q z • firstDiff i z) p.q μ) lI (𝓝 0) := by
    refine Wiener.LocalEnergy.Degenerate.tendsto_eLpNorm_of_bound
      (g := firstDiff) hmain (C := 1) ?_ (fun i => (hfirstMem i).aestronglyMeasurable)
    intro i
    filter_upwards [hqbound] with z hz
    calc
      ‖q z • firstDiff i z‖ = ‖q z‖ * ‖firstDiff i z‖ := norm_smul _ _
      _ ≤ 1 * ‖firstDiff i z‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  have hsecond : Tendsto (fun i : I => eLpNorm
      (fun z => (T (vh i.val z)-T (v z)) • B z) p.q μ) lI (𝓝 0) := by
    refine Wiener.LocalEnergy.Degenerate.tendsto_eLpNorm_of_bound (htv.comp hcomap) (C := A*C)
      ?_ (fun i => (hsecondMem i).aestronglyMeasurable)
    intro i
    filter_upwards [hBbound] with z hz
    have hlip : ‖T (vh i.val z)-T (v z)‖ ≤ A*‖vh i.val z-v z‖ := by
      simpa only [Real.dist_eq,Real.norm_eq_abs,Real.coe_toNNReal _ hA0] using
        (PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hT hTA).dist_le_mul (vh i.val z) (v z)
    rw [norm_smul]
    calc
      _ ≤ (A*‖vh i.val z-v z‖)*C :=
        mul_le_mul hlip hz (norm_nonneg _) (mul_nonneg hA0 (norm_nonneg _))
      _ = (A*C)*‖vh i.val z-v z‖ := by ring
  have hKlim : Tendsto (fun i : I => eLpNorm
      (fun z => Ktest (vh i.val) (Gh i.val) z-Ktest v G z) p.q μ) lI (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using hmainq.add hsecond) (fun _ => zero_le)
    intro i
    have heq : (fun z => Ktest (vh i.val) (Gh i.val) z-Ktest v G z) = fun z =>
        q z • firstDiff i z + (T (vh i.val z)-T (v z)) • B z := by
      funext z
      dsimp only [Ktest, firstDiff]
      simp only [smul_sub,sub_smul]
      abel
    dsimp only
    rw [heq]
    exact eLpNorm_add_le Fact.out
  have hHlimI : Tendsto (fun i : I => eLpNorm (fun z => Hh i.val z-H z) p.q μ) lI (𝓝 0) := by
    apply hKlim.congr
    intro i
    exact eLpNorm_congr_ae
      ((htesteq (vh i.val) (Gh i.val) (hdata i.val i.property.1 i.property.2).2.2.2).sub hHeq)
  have hHlim : Tendsto (fun h => eLpNorm (fun z => Hh h z-H z) p.q μ) l (𝓝 0) :=
    (Filter.tendsto_comap'_iff (m := fun h => eLpNorm (fun z => Hh h z-H z) p.q μ) hI).mp hHlimI
  have hnormlim : Tendsto (fun i : I => eLpNorm
      (fun z => ‖Hh i.val z‖-‖H z‖) p.q μ) lI (𝓝 0) := by
    refine Wiener.LocalEnergy.Degenerate.tendsto_eLpNorm_of_bound hHlimI (C := 1) ?_ ?_
    · intro i
      filter_upwards with z
      simpa only [one_mul,Real.norm_eq_abs] using abs_norm_sub_norm_le (Hh i.val z) (H z)
    · intro i
      exact ((hHhm i.val i.property.1 i.property.2).norm.sub hHm.norm).aestronglyMeasurable
  have herrFlim : Tendsto (fun i : I => eLpNorm
      (fun z => ‖Ah i.val z-PParabolic.Equation.pFlux p (G z)‖-(0 : ℝ)) p.dual.q μ) lI (𝓝 0) := by
    apply (htF.comp hcomap).congr
    intro i
    have hm : AEStronglyMeasurable (fun z => Ah i.val z-PParabolic.Equation.pFlux p (G z)) μ :=
      ((hdata i.val i.property.1 i.property.2).2.2.1.sub hFm).aestronglyMeasurable
    simp only [sub_zero, eLpNorm_norm _ hm, Function.comp_apply]
    rfl
  have herrHlim : Tendsto (fun i : I => eLpNorm
      (fun z => ‖Hh i.val z-H z‖-(0 : ℝ)) p.q μ) lI (𝓝 0) := by
    apply hHlimI.congr
    intro i
    have hm : AEStronglyMeasurable (fun z => Hh i.val z-H z) μ :=
      ((hHhm i.val i.property.1 i.property.2).sub hHm).aestronglyMeasurable
    simp only [sub_zero, eLpNorm_norm _ hm]
  have he₁ := Wiener.LocalEnergy.Degenerate.tendsto_integral_dual_mul p (MemLp.zero : MemLp (fun _ => (0 : ℝ)) p.dual.q μ)
    hHm.norm (fun i : I => ((hdata i.val i.property.1 i.property.2).2.2.1.sub hFm).norm)
    (fun i : I => (hHhm i.val i.property.1 i.property.2).norm) herrFlim hnormlim
  have he₂ := Wiener.LocalEnergy.Degenerate.tendsto_integral_dual_mul p hFm.norm (MemLp.zero : MemLp (fun _ => (0 : ℝ)) p.q μ)
    (fun _ : I => hFm.norm) (fun i : I => ((hHhm i.val i.property.1 i.property.2).sub hHm).norm)
    (by simpa only [sub_self,eLpNorm_fun_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : I => (0 : ℝ≥0∞)) lI (𝓝 0))) herrHlim
  have he₁' : Tendsto (fun h => ∫ z, ‖Ah h z-PParabolic.Equation.pFlux p (G z)‖*‖Hh h z‖ ∂μ) l (𝓝 0) := by
    apply (Filter.tendsto_comap'_iff (m := fun h => ∫ z, ‖Ah h z-PParabolic.Equation.pFlux p (G z)‖*‖Hh h z‖ ∂μ) hI).mp
    simpa only [Pi.zero_apply,Pi.sub_apply,Function.comp_def,zero_mul,integral_zero] using he₁
  have he₂' : Tendsto (fun h => ∫ z, ‖PParabolic.Equation.pFlux p (G z)‖*‖Hh h z-H z‖ ∂μ) l (𝓝 0) := by
    apply (Filter.tendsto_comap'_iff (m := fun h => ∫ z, ‖PParabolic.Equation.pFlux p (G z)‖*‖Hh h z-H z‖ ∂μ) hI).mp
    simpa only [Pi.zero_apply,Pi.sub_apply,Function.comp_def,mul_zero,integral_zero] using he₂
  have hpairlim := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_dual_inner_of_eLpNorm (l := lI) p hFm hHm
    (Eventually.of_forall fun i : I => ⟨(hdata i.val i.property.1 i.property.2).2.2.1,
      hHhm i.val i.property.1 i.property.2⟩) (htF.comp hcomap) hHlimI
  have hpairlim' : Tendsto (fun h => ∫ z, inner ℝ (Ah h z) (Hh h z) ∂μ) l
      (𝓝 (∫ z, inner ℝ (PParabolic.Equation.pFlux p (G z)) (H z) ∂μ)) :=
    (Filter.tendsto_comap'_iff (m := fun h => ∫ z, inner ℝ (Ah h z) (Hh h z) ∂μ) hI).mp hpairlim
  refine ⟨hHm,hpair _ _ hFm hHm,?_,htv,htG,htF,hHlim,he₁',he₂',hpairlim'⟩
  intro h hh hhb
  have hAh := (hdata h hh hhb).2.2.1
  have hHh := hHhm h hh hhb
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  exact ⟨hHh,hAh,hpair _ _ hAh hHh,(hAh.sub hFm).norm.integrable_mul hHh.norm,
    hFm.norm.integrable_mul (hHh.sub hHm).norm⟩

end Wiener.LocalEnergy.Degenerate
