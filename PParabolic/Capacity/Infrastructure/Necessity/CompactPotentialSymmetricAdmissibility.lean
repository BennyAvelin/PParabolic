/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialGlobalZeroTrace
public import PParabolic.Capacity.Infrastructure.Necessity.ZeroTraceForwardAverage
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialTimeSection
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialCanonicalLimit
public import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialTwoSlabKernelContinuity
public import PParabolic.FunctionSpaces.Sobolev.SpatialWeakGradientSmoothing
public import PParabolic.Equation.Analysis.SmoothApproximation.BallDilationTimeL2
public import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonForwardAdmissibility
public import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonForwardGradient
import PParabolic.Capacity.Infrastructure.Necessity.FiniteCubeUnionContactTubeTerminalMass
import PParabolic.Analysis.SmoothApproximation.SpatialSectionsNorm
import PParabolic.Analysis.EnergyDiagonal
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.Regularity.Analysis.SmoothApproximation.MixedCompact
import PParabolic.Regularity.Analysis.SmoothApproximation.FiniteSelectionProducer
import PParabolic.Regularity.Analysis.SmoothApproximation.TimeDerivativeConvolution
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- A compactly supported temporal kernel preserves the global zero-trace
profile of the actual compact potential at each time. -/
private theorem compactPotential_single_kernel_zeroTrace
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ) :
    let U := PParabolic.Capacity.continuation d
    let B := PParabolic.euclideanBall (n := n) d.radius
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U P H ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict U) ∧
      ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        MemLp w p.q (volume.restrict (Ioi d.bottom)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B] fun x => P (x,t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict B] fun x => H (x,t)) ∧
        ∀ t : ℝ, ∃ W : PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        W = ∫ u in Ioi d.bottom, κ (t-u) • w u ∧
        (((W.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B]
          fun x => ∫ u in Ioi d.bottom, κ (t-u) * P (x,u))) ∧
        (((W.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict B]
          fun x => ∫ u in Ioi d.bottom, κ (t-u) • H (x,u))) := by
  dsimp only
  let B := PParabolic.euclideanBall (n := n) d.radius
  let U := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let μx : Measure (PParabolic.Space n) := volume.restrict B
  let ν : Measure ℝ := volume.restrict (Ioi d.bottom)
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall d.radius).measure_lt_top.ne
  have hμ : μx.prod ν = volume.restrict U := by
    dsimp only [μx,ν,U,PParabolic.Capacity.continuation]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  obtain ⟨H,hRaw,hEnergy,w,hw,hval,hgrad⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_global_zeroTrace_profile hn p hp d
  have hH : MemLp H p.q (μx.prod ν) := by
    rw [hμ]
    apply (integrable_norm_rpow_iff hRaw.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hEnergy
  have hPmeas : AEStronglyMeasurable P (μx.prod ν) := by
    rw [hμ]
    exact (PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) d).2.1.1.1
  refine ⟨H,hRaw,hEnergy,w,hw,hval,hgrad,?_⟩
  intro t
  let k : ℝ → ℝ := fun u => κ (t-u)
  have hkcont : Continuous k := hκ.continuous.comp (continuous_const.sub continuous_id)
  have hkcompact : HasCompactSupport k := hcκ.comp_homeomorph (Homeomorph.subLeft t)
  have hkI : Integrable k ν := (hkcont.integrable_of_hasCompactSupport hkcompact).restrict
  have hkLp : MemLp k p.dual.q ν := (hkcont.memLp_of_hasCompactSupport hkcompact).restrict _
  have hkProd : MemLp (fun z : PParabolic.Space n × ℝ => k z.2) p.dual.q (μx.prod ν) := hkLp.comp_snd μx
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hnorm := hH.norm.integrable_mul hkProd.norm
  have hGmeas : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => k z.2 • H z) (μx.prod ν) :=
    hkProd.aestronglyMeasurable.smul hH.aestronglyMeasurable
  have hG : Integrable (fun z : PParabolic.Space n × ℝ => k z.2 • H z) (μx.prod ν) := by
    apply hnorm.mono' hGmeas
    filter_upwards with z
    simp only [norm_smul,Pi.mul_apply,mul_comm]
    exact le_rfl
  have hweighted : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => k z.2 * P z) (μx.prod ν) :=
    (hkcont.comp continuous_snd).aestronglyMeasurable.mul hPmeas
  have hdom : Integrable (fun z : PParabolic.Space n × ℝ => d.height * ‖k z.2‖) (μx.prod ν) := by
    have hi := (integrable_const d.height : Integrable (fun _ : PParabolic.Space n => d.height) μx).mul_prod hkI.norm
    simpa only [Pi.mul_apply] using hi
  have hmem : ∀ᵐ z ∂μx.prod ν, z ∈ U := by
    rw [hμ]
    exact ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi).measurableSet
  have hP : Integrable (fun z : PParabolic.Space n × ℝ => k z.2 * P z) (μx.prod ν) := by
    apply hdom.mono' hweighted
    filter_upwards [hmem] with z hz
    have hb := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).2.1 z hz
    change 0 ≤ P z ∧ P z ≤ d.height at hb
    change ‖k z.2 * P z‖ ≤ d.height * ‖k z.2‖
    rw [norm_mul]
    simp only [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact (mul_le_mul_of_nonneg_left hb.2 (abs_nonneg (k z.2))).trans_eq (mul_comm _ _)
  have hsec : ∀ᵐ u ∂ν,
      (((w u).val.fst : PParabolic.Space n → ℝ) =ᵐ[μx] fun x => P (x,u)) ∧
      (((w u).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μx] fun x => H (x,u)) := by
    filter_upwards [hval,hgrad] with u hu hg
    exact ⟨hu,hg⟩
  obtain ⟨W,hW,hWval,hWgrad,_hWeak⟩ := PParabolic.Capacity.Internal.Necessity.zeroTrace_weighted_global_integral_sections
    p (PParabolic.Analysis.isOpen_euclideanBall d.radius) (PParabolic.Analysis.isBounded_euclideanBall d.radius) ν w hw k hkLp
    P H hP hG hsec
  exact ⟨W,hW,hWval,hWgrad⟩
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener ContinuousLinearMap
open scoped ENNReal Topology Convolution
namespace Wiener.Necessity

/-- The canonical zero-trace-class temporal convolution is smooth as a
Banach-valued function, including across the initial time. -/
private theorem zeroTrace_global_kernel_profile_contDiff
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (b : ℝ)
    (w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD) (hw : MemLp w p.q (volume.restrict (Ioi b)))
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => ∫ u in Ioi b, κ (t-u) • w u) := by
  let w0 : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD := (Ioi b).indicator w
  have hw0 : MemLp w0 p.q volume := (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).2 hw
  have hloc : LocallyIntegrable w0 volume := hw0.locallyIntegrable Fact.out
  let L : PParabolic.FunctionSpaces.ZeroTraceClass p hD →L[ℝ] ℝ →L[ℝ] PParabolic.FunctionSpaces.ZeroTraceClass p hD := (lsmul ℝ ℝ).flip
  have hc := hcκ.contDiff_convolution_right L hloc hκ
  have heq : (fun t => ∫ u in Ioi b, κ (t-u) • w u) =
      w0 ⋆[L, volume] κ := by
    funext t
    rw [← integral_indicator measurableSet_Ioi]
    change (∫ u, (Ioi b).indicator (fun u => κ (t-u) • w u) u) =
      ∫ u, κ (t-u) • w0 u
    apply integral_congr_ae
    filter_upwards with u
    by_cases hu : u ∈ Ioi b <;> simp [w0,hu]
  rw [heq]
  exact hc
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The first temporal average of the actual compact potential admits a
smooth zero-trace-valued profile with the literal source gradient. -/
private theorem compactPotential_single_kernel_smooth_zeroTrace_profile
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ) :
    let U := PParabolic.Capacity.continuation d
    let B := PParabolic.euclideanBall (n := n) d.radius
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U P H ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict U) ∧
      ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        MemLp w p.q (volume.restrict (Ioi d.bottom)) ∧
        ContDiff ℝ (⊤ : ℕ∞) (fun t => ∫ u in Ioi d.bottom, κ (t-u) • w u) ∧
        ∀ t : ℝ,
        ((((∫ u in Ioi d.bottom, κ (t-u) • w u).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B]
          fun x => ∫ u in Ioi d.bottom, κ (t-u) * P (x,u))) ∧
        ((((∫ u in Ioi d.bottom, κ (t-u) • w u).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict B]
          fun x => ∫ u in Ioi d.bottom, κ (t-u) • H (x,u))) := by
  obtain ⟨H,hRaw,hEnergy,w,hw,_hval,_hgrad,hW⟩ :=
    compactPotential_single_kernel_zeroTrace hn p hp d κ hκ hcκ
  refine ⟨H,hRaw,hEnergy,w,hw,zeroTrace_global_kernel_profile_contDiff p
    (PParabolic.Analysis.isOpen_euclideanBall d.radius) d.bottom w hw κ hκ hcκ,?_⟩
  intro t
  obtain ⟨W,hW,hval,hgrad⟩ := hW t
  rw [← hW]
  exact ⟨hval,hgrad⟩
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener ContinuousLinearMap
open scoped ENNReal Topology Convolution
namespace Wiener.Necessity

/-- A smooth compact-kernel convolution of a locally integrable zero-trace
profile is a smooth zero-trace-valued function. -/
private theorem zeroTrace_full_kernel_profile_contDiff
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD) (hw : LocallyIntegrable w volume)
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => ∫ u : ℝ, κ (t-u) • w u) := by
  let L : PParabolic.FunctionSpaces.ZeroTraceClass p hD →L[ℝ] ℝ →L[ℝ] PParabolic.FunctionSpaces.ZeroTraceClass p hD := (lsmul ℝ ℝ).flip
  have hc := hcκ.contDiff_convolution_right L hw hκ
  have heq : (fun t => ∫ u : ℝ, κ (t-u) • w u) = w ⋆[L, volume] κ := by
    funext t
    rfl
  rw [heq]
  exact hc
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- A continuous zero-trace-valued profile on the real line is locally integrable. -/
private theorem zeroTrace_continuous_profile_locallyIntegrable
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD) (hw : Continuous w) : LocallyIntegrable w volume := by
  have hsecond : SecondCountableTopologyEither ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hD) := ⟨Or.inl inferInstance⟩
  exact @Continuous.locallyIntegrable ℝ _ _ _ _ volume _ w _ hsecond hw
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The source's first and second zero-trace-valued temporal averages are
smooth profiles; the first carries the literal potential and source gradient. -/
private theorem compactPotential_double_kernel_smooth_zeroTrace_profiles
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ) :
    let U := PParabolic.Capacity.continuation d
    let B := PParabolic.euclideanBall (n := n) d.radius
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U P H ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict U) ∧
      ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        MemLp w p.q (volume.restrict (Ioi d.bottom)) ∧
        ContDiff ℝ (⊤ : ℕ∞) (fun t => ∫ u in Ioi d.bottom, κ (t-u) • w u) ∧
        ContDiff ℝ (⊤ : ℕ∞) (fun t => ∫ v : ℝ, κ (t-v) •
          (∫ u in Ioi d.bottom, κ (v-u) • w u)) ∧
        ∀ t : ℝ,
        ((((∫ u in Ioi d.bottom, κ (t-u) • w u).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B]
          fun x => ∫ u in Ioi d.bottom, κ (t-u) * P (x,u))) ∧
        ((((∫ u in Ioi d.bottom, κ (t-u) • w u).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict B]
          fun x => ∫ u in Ioi d.bottom, κ (t-u) • H (x,u))) := by
  obtain ⟨H,hRaw,hEnergy,w,hw,hW,hsections⟩ :=
    compactPotential_single_kernel_smooth_zeroTrace_profile hn p hp d κ hκ hcκ
  have hloc := zeroTrace_continuous_profile_locallyIntegrable p (PParabolic.Analysis.isOpen_euclideanBall d.radius)
    (fun t => ∫ u in Ioi d.bottom, κ (t-u) • w u) hW.continuous
  refine ⟨H,hRaw,hEnergy,w,hw,hW,?_ ,hsections⟩
  exact zeroTrace_full_kernel_profile_contDiff p (PParabolic.Analysis.isOpen_euclideanBall d.radius)
    (fun t => ∫ u in Ioi d.bottom, κ (t-u) • w u) hloc κ hκ hcκ
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The actual compact potential and its coherent source gradient have global
Lp time-zero extensions on the source ball. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_zeroExtended_globalLp
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let B := PParabolic.euclideanBall (n := n) d.radius
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U P H ∧
      ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        MemLp w p.q (volume.restrict (Ioi d.bottom)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B] fun x => P (x,t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict B] fun x => H (x,t)) ∧
      MemLp (fun z : PParabolic.Space n × ℝ => if d.bottom < z.2 then P z else 0)
        p.q ((volume.restrict B).prod volume) ∧
      MemLp (fun z : PParabolic.Space n × ℝ => if d.bottom < z.2 then H z else 0)
        p.q ((volume.restrict B).prod volume) := by
  let B := PParabolic.euclideanBall (n := n) d.radius
  let U := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let ν : Measure ℝ := volume.restrict (Ioi d.bottom)
  let μ : Measure (PParabolic.Space n) := volume.restrict B
  have hμ : μ.prod ν = volume.restrict U := by
    dsimp [μ,ν,U,B,PParabolic.Capacity.continuation,PParabolic.Analysis.Comparison.continuationCylinder]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  obtain ⟨H,hRaw,hEnergy,w,hw,hval,hgrad⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_global_zeroTrace_profile hn p hp d
  let Lval : PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius) →L[ℝ] Lp ℝ p.q μ :=
    (WithLp.fstL p.q ℝ _ _).comp (PParabolic.FunctionSpaces.zeroTraceGraph p (PParabolic.Analysis.isOpen_euclideanBall d.radius)).subtypeL
  have hwv : MemLp (fun t => (w t).val.fst) p.q ν := Lval.comp_memLp' hw
  have hPm : AEStronglyMeasurable P (μ.prod ν) := by
    rw [hμ]
    exact (PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) d).2.1.1.1
  have heq := PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections p.q_lt_top.ne hPm
    (fun t => (w t).val.fst) hval
  have hP : MemLp P p.q (μ.prod ν) := by
    rw [memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero, heq]
    exact hwv.eLpNorm_lt_top
  have hH : MemLp H p.q (μ.prod ν) := by
    rw [hμ]
    apply (integrable_norm_rpow_iff hRaw.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hEnergy
  let S : Set (PParabolic.Space n × ℝ) := univ ×ˢ Ioi d.bottom
  have hmeasure : (μ.prod volume).restrict S = μ.prod ν := by
    rw [← Measure.prod_restrict (μ := μ) (ν := volume) (s := univ) (t := Ioi d.bottom)]
    simp only [Measure.restrict_univ]
    rfl
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioi
  have hPmext : MemLp (S.indicator P) p.q (μ.prod volume) := by
    rw [memLp_indicator_iff_restrict hS.nullMeasurableSet, hmeasure]
    exact hP
  have hHmext : MemLp (S.indicator H) p.q (μ.prod volume) := by
    rw [memLp_indicator_iff_restrict hS.nullMeasurableSet, hmeasure]
    exact hH
  refine ⟨H,hRaw,w,hw,hval,hgrad,?_,?_⟩
  · change MemLp (fun z => if d.bottom < z.2 then P z else 0) p.q (μ.prod volume)
    have he : S.indicator P = fun z => if d.bottom < z.2 then P z else 0 := by
      funext z
      by_cases hz : d.bottom < z.2 <;> simp [S,hz]
    rw [← he]
    exact hPmext
  · change MemLp (fun z => if d.bottom < z.2 then H z else 0) p.q (μ.prod volume)
    have he : S.indicator H = fun z => if d.bottom < z.2 then H z else 0 := by
      funext z
      by_cases hz : d.bottom < z.2 <;> simp [S,hz]
    rw [← he]
    exact hHmext
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The literal one- and two-fold symmetric temporal averages of the actual
compact potential and its source gradient have global Lp energy. -/
private theorem compactPotential_double_kernel_globalLp
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (κ : ℝ → ℝ)
    (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1) :
    let B := PParabolic.euclideanBall (n := n) d.radius
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let EP : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U P H ∧
      ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        MemLp w p.q (volume.restrict (Ioi d.bottom)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B] fun x => P (x,t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict B] fun x => H (x,t)) ∧
      let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
      let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ u : ℝ, κ (z.2-u) • EP (z.1,u)
      let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ u : ℝ, κ (z.2-u) • EH (z.1,u)
      let VV : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ, κ (z.2-t) • V (z.1,t)
      let GG : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ t : ℝ, κ (z.2-t) • G (z.1,t)
      MemLp EP p.q ((volume.restrict B).prod volume) ∧
      MemLp EH p.q ((volume.restrict B).prod volume) ∧
      MemLp V p.q ((volume.restrict B).prod volume) ∧
      MemLp G p.q ((volume.restrict B).prod volume) ∧
      MemLp VV p.q ((volume.restrict B).prod volume) ∧
      MemLp GG p.q ((volume.restrict B).prod volume) := by
  let B := PParabolic.euclideanBall (n := n) d.radius
  let μ : Measure (PParabolic.Space n) := volume.restrict B
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let EP : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  obtain ⟨H,hRaw,w,hw,hval,hgrad,hEP,hEH⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_zeroExtended_globalLp hn p hp d
  let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
  let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ u : ℝ, κ (z.2-u) • EP (z.1,u)
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ u : ℝ, κ (z.2-u) • EH (z.1,u)
  have hshift {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (f : PParabolic.Space n × ℝ → X) :
      (fun z : PParabolic.Space n × ℝ => ∫ u : ℝ, κ (z.2-u) • f (z.1,u)) =
        (fun z : PParabolic.Space n × ℝ => ∫ u : ℝ, κ u • f (z.1,z.2-u)) := by
    funext z
    simpa only [sub_sub_cancel] using
      (MeasureTheory.integral_sub_left_eq_self
        (fun u : ℝ => κ u • f (z.1,z.2-u)) volume z.2)
  have hV : MemLp V p.q (μ.prod volume) := by
    rw [show V = (fun z => ∫ u : ℝ, κ u • EP (z.1,z.2-u)) from hshift EP]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution μ p hEP hκ hcκ hκn hκi).1
  have hG : MemLp G p.q (μ.prod volume) := by
    rw [show G = (fun z => ∫ u : ℝ, κ u • EH (z.1,z.2-u)) from hshift EH]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution μ p hEH hκ hcκ hκn hκi).1
  have hVV : MemLp (fun z => ∫ t : ℝ, κ (z.2-t) • V (z.1,t)) p.q (μ.prod volume) := by
    rw [hshift V]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution μ p hV hκ hcκ hκn hκi).1
  have hGG : MemLp (fun z => ∫ t : ℝ, κ (z.2-t) • G (z.1,t)) p.q (μ.prod volume) := by
    rw [hshift G]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution μ p hG hκ hcκ hκn hκi).1
  exact ⟨H,hRaw,w,hw,hval,hgrad,hEP,hEH,hV,hG,hVV,hGG⟩
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- Assuming the raw supersolution and energy hypotheses `hRaw` and `hEnergy`,
and the profile and matching hypotheses `hw`, `hval`, and `_hgrad`, the zero
extensions of the potential and gradient belong to the stated global `L^q`
spaces. -/
private theorem compactPotential_profile_zeroExtended_globalLp
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius))
    (hRaw : PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) H)
    (hEnergy : Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict (PParabolic.Capacity.continuation d)))
    (hw : MemLp w p.q (volume.restrict (Ioi d.bottom)))
    (hval : ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius)]
        fun x => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t)).toReal)
    (_hgrad : ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius)] fun x => H (x,t)) :
    MemLp (fun z : PParabolic.Space n × ℝ => if d.bottom < z.2 then
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal else 0)
      p.q ((volume.restrict (PParabolic.euclideanBall d.radius)).prod volume) ∧
    MemLp (fun z : PParabolic.Space n × ℝ => if d.bottom < z.2 then H z else 0)
      p.q ((volume.restrict (PParabolic.euclideanBall d.radius)).prod volume) := by
  let B := PParabolic.euclideanBall (n := n) d.radius
  let U := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let ν : Measure ℝ := volume.restrict (Ioi d.bottom)
  let μ : Measure (PParabolic.Space n) := volume.restrict B
  have hμ : μ.prod ν = volume.restrict U := by
    dsimp [μ,ν,U,B,PParabolic.Capacity.continuation,PParabolic.Analysis.Comparison.continuationCylinder]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  let Lval : PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius) →L[ℝ] Lp ℝ p.q μ :=
    (WithLp.fstL p.q ℝ _ _).comp (PParabolic.FunctionSpaces.zeroTraceGraph p (PParabolic.Analysis.isOpen_euclideanBall d.radius)).subtypeL
  have hwv : MemLp (fun t => (w t).val.fst) p.q ν := Lval.comp_memLp' hw
  have hPm : AEStronglyMeasurable P (μ.prod ν) := by
    rw [hμ]
    exact (PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) d).2.1.1.1
  have heq := PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections p.q_lt_top.ne hPm
    (fun t => (w t).val.fst) hval
  have hP : MemLp P p.q (μ.prod ν) := by
    rw [memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero, heq]
    exact hwv.eLpNorm_lt_top
  have hH : MemLp H p.q (μ.prod ν) := by
    rw [hμ]
    apply (integrable_norm_rpow_iff hRaw.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hEnergy
  let S : Set (PParabolic.Space n × ℝ) := univ ×ˢ Ioi d.bottom
  have hmeasure : (μ.prod volume).restrict S = μ.prod ν := by
    rw [← Measure.prod_restrict (μ := μ) (ν := volume) (s := univ) (t := Ioi d.bottom)]
    simp only [Measure.restrict_univ]
    rfl
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioi
  have hPmext : MemLp (S.indicator P) p.q (μ.prod volume) := by
    rw [memLp_indicator_iff_restrict hS.nullMeasurableSet, hmeasure]
    exact hP
  have hHmext : MemLp (S.indicator H) p.q (μ.prod volume) := by
    rw [memLp_indicator_iff_restrict hS.nullMeasurableSet, hmeasure]
    exact hH
  refine ⟨?_,?_⟩
  · change MemLp (fun z => if d.bottom < z.2 then P z else 0) p.q (μ.prod volume)
    have he : S.indicator P = fun z => if d.bottom < z.2 then P z else 0 := by
      funext z
      by_cases hz : d.bottom < z.2 <;> simp [S,hz]
    rw [← he]
    exact hPmext
  · change MemLp (fun z => if d.bottom < z.2 then H z else 0) p.q (μ.prod volume)
    have he : S.indicator H = fun z => if d.bottom < z.2 then H z else 0 := by
      funext z
      by_cases hz : d.bottom < z.2 <;> simp [S,hz]
    rw [← he]
    exact hHmext
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- One source gradient and one source zero-trace profile simultaneously
control the literal first and second temporal averages. -/
private theorem compactPotential_kernel_source_profile_globalLp
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1) :
    let B := PParabolic.euclideanBall (n := n) d.radius
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let EP : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U P H ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict U) ∧
      ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        MemLp w p.q (volume.restrict (Ioi d.bottom)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B] fun x => P (x,t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict B] fun x => H (x,t)) ∧
        (∀ t, ∃ W : PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
          W = ∫ u in Ioi d.bottom, κ (t-u) • w u ∧
          (((W.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B]
            fun x => ∫ u in Ioi d.bottom, κ (t-u) * P (x,u))) ∧
          (((W.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict B]
            fun x => ∫ u in Ioi d.bottom, κ (t-u) • H (x,u)))) ∧
      let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
      let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ u : ℝ, κ (z.2-u) • EP (z.1,u)
      let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ u : ℝ, κ (z.2-u) • EH (z.1,u)
      let VV : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ, κ (z.2-t) • V (z.1,t)
      let GG : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ t : ℝ, κ (z.2-t) • G (z.1,t)
      MemLp EP p.q ((volume.restrict B).prod volume) ∧
      MemLp EH p.q ((volume.restrict B).prod volume) ∧
      MemLp V p.q ((volume.restrict B).prod volume) ∧
      MemLp G p.q ((volume.restrict B).prod volume) ∧
      MemLp VV p.q ((volume.restrict B).prod volume) ∧
      MemLp GG p.q ((volume.restrict B).prod volume) := by
  let B := PParabolic.euclideanBall (n := n) d.radius
  let μ : Measure (PParabolic.Space n) := volume.restrict B
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let EP : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  obtain ⟨H,hRaw,hEnergy,w,hw,hval,hgrad,hW⟩ :=
    compactPotential_single_kernel_zeroTrace hn p hp d κ hκ hcκ
  obtain ⟨hEP,hEH⟩ := compactPotential_profile_zeroExtended_globalLp hn p hp d H w hRaw hEnergy hw hval hgrad
  let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
  let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ u : ℝ, κ (z.2-u) • EP (z.1,u)
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ u : ℝ, κ (z.2-u) • EH (z.1,u)
  have hshift {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (f : PParabolic.Space n × ℝ → X) :
      (fun z : PParabolic.Space n × ℝ => ∫ u : ℝ, κ (z.2-u) • f (z.1,u)) =
        (fun z : PParabolic.Space n × ℝ => ∫ u : ℝ, κ u • f (z.1,z.2-u)) := by
    funext z
    simpa only [sub_sub_cancel] using
      (MeasureTheory.integral_sub_left_eq_self
        (fun u : ℝ => κ u • f (z.1,z.2-u)) volume z.2)
  have hV : MemLp V p.q (μ.prod volume) := by
    rw [show V = (fun z => ∫ u : ℝ, κ u • EP (z.1,z.2-u)) from hshift EP]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution μ p hEP hκ.continuous hcκ hκn hκi).1
  have hG : MemLp G p.q (μ.prod volume) := by
    rw [show G = (fun z => ∫ u : ℝ, κ u • EH (z.1,z.2-u)) from hshift EH]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution μ p hEH hκ.continuous hcκ hκn hκi).1
  have hVV : MemLp (fun z => ∫ t : ℝ, κ (z.2-t) • V (z.1,t)) p.q (μ.prod volume) := by
    rw [hshift V]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution μ p hV hκ.continuous hcκ hκn hκi).1
  have hGG : MemLp (fun z => ∫ t : ℝ, κ (z.2-t) • G (z.1,t)) p.q (μ.prod volume) := by
    rw [hshift G]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution μ p hG hκ.continuous hcκ hκn hκi).1
  exact ⟨H,hRaw,hEnergy,w,hw,hval,hgrad,hW,hEP,hEH,hV,hG,hVV,hGG⟩
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The actual double time averages of the compact potential and its source
gradient are the value and gradient of a zero-trace class at every time. -/
private theorem compactPotential_double_kernel_zeroTrace_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1) :
    let B := PParabolic.euclideanBall (n := n) d.radius
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let EP : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U P H ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict U) ∧
      (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        MemLp w p.q (volume.restrict (Ioi d.bottom)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B] fun x => P (x,t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict B] fun x => H (x,t))) ∧
      let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
      let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ u : ℝ, κ (z.2-u) • EP (z.1,u)
      let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ u : ℝ, κ (z.2-u) • EH (z.1,u)
      let VV : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ, κ (z.2-t) • V (z.1,t)
      let GG : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ t : ℝ, κ (z.2-t) • G (z.1,t)
      MemLp VV p.q ((volume.restrict B).prod volume) ∧
      MemLp GG p.q ((volume.restrict B).prod volume) ∧
      ∀ t : ℝ, ∃ W : PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        ((W.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B] fun x => VV (x,t)) ∧
        ((W.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict B] fun x => GG (x,t)) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn B (fun x => VV (x,t)) (fun x i => (GG (x,t)) i) := by
  let B := PParabolic.euclideanBall (n := n) d.radius
  let μ : Measure (PParabolic.Space n) := volume.restrict B
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let EP : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  obtain ⟨H,hRaw,hEnergy,w,hw,hval0,hgrad0,hW,hEP,hEH,hV,hG,hVV,hGG⟩ :=
    compactPotential_kernel_source_profile_globalLp hn p hp d κ hκ hcκ hκn hκi
  let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
  let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ u : ℝ, κ (z.2-u) • EP (z.1,u)
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ u : ℝ, κ (z.2-u) • EH (z.1,u)
  let W1 : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius) :=
    fun t => ∫ u in Ioi d.bottom, κ (t-u) • w u
  have hW1 : ContDiff ℝ (⊤ : ℕ∞) W1 :=
    zeroTrace_global_kernel_profile_contDiff p (PParabolic.Analysis.isOpen_euclideanBall d.radius) d.bottom w hw κ hκ hcκ
  have hval (t : ℝ) : ((W1 t).val.fst : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => V (x,t) := by
    obtain ⟨W,hW',hv,_hg⟩ := hW t
    have hE (x : PParabolic.Space n) : (∫ u in Ioi d.bottom, κ (t-u) * P (x,u)) = V (x,t) := by
      dsimp only [V,EP]
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards with u
      by_cases hu : d.bottom < u <;> simp [hu]
    rw [show W1 t = W from hW'.symm]
    exact hv.trans (Filter.Eventually.of_forall hE)
  have hgrad (t : ℝ) : ((W1 t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ] fun x => G (x,t) := by
    obtain ⟨W,hW',_hv,hg⟩ := hW t
    have hE (x : PParabolic.Space n) : (∫ u in Ioi d.bottom, κ (t-u) • H (x,u)) = G (x,t) := by
      dsimp only [G,EH]
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards with u
      by_cases hu : d.bottom < u <;> simp [hu]
    rw [show W1 t = W from hW'.symm]
    exact hg.trans (Filter.Eventually.of_forall hE)
  refine ⟨H,hRaw,hEnergy,⟨w,hw,hval0,hgrad0⟩,hVV,hGG,?_⟩
  intro t
  let k : ℝ → ℝ := fun v => κ (t-v)
  let q : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius) := fun v => k v • W1 v
  have hkcont : Continuous k := hκ.continuous.comp (continuous_const.sub continuous_id)
  have hkcompact : HasCompactSupport k := hcκ.comp_homeomorph (Homeomorph.subLeft t)
  have hqcont : Continuous q := hkcont.smul hW1.continuous
  have hqcompact : HasCompactSupport q := hkcompact.smul_right
  have hqint : Integrable q volume := hqcont.integrable_of_hasCompactSupport hqcompact
  have hkLp : MemLp k p.dual.q volume := hkcont.memLp_of_hasCompactSupport hkcompact
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall d.radius).measure_lt_top.ne
  have hkprod : MemLp (fun z : PParabolic.Space n × ℝ => k z.2) p.dual.q (μ.prod volume) := hkLp.comp_snd μ
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hU : Integrable (fun z : PParabolic.Space n × ℝ => k z.2 * V z) (μ.prod volume) := by
    have hi := hkprod.integrable_mul hV
    change Integrable (fun z => k z.2 * V z) (μ.prod volume) at hi
    exact hi
  have hnorm := hG.norm.integrable_mul hkprod.norm
  have hGmeas : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => k z.2 • G z) (μ.prod volume) :=
    hkprod.aestronglyMeasurable.smul hG.aestronglyMeasurable
  have hGint : Integrable (fun z : PParabolic.Space n × ℝ => k z.2 • G z) (μ.prod volume) := by
    apply hnorm.mono' hGmeas
    filter_upwards with z
    simp only [norm_smul,Pi.mul_apply,mul_comm]
    exact le_rfl
  have hsec : ∀ᵐ v ∂volume,
      (((q v).val.fst : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => k v * V (x,v)) ∧
      (((q v).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ] fun x => k v • G (x,v)) := by
    filter_upwards with v
    constructor
    · filter_upwards [Lp.coeFn_smul (k v) (W1 v).val.fst,hval v] with x hx hv
      change (k v • (W1 v).val.fst) x = k v * V (x,v)
      rw [hx,Pi.smul_apply,hv,smul_eq_mul]
    · filter_upwards [Lp.coeFn_smul (k v) (W1 v).val.snd,hgrad v] with x hx hg
      change (k v • (W1 v).val.snd) x = k v • G (x,v)
      rw [hx,Pi.smul_apply,hg]
  obtain ⟨W,_hW,hWval,hWgrad,hWeak⟩ := PParabolic.Capacity.Internal.Necessity.zeroTrace_integral_of_raw_sections p
    (PParabolic.Analysis.isOpen_euclideanBall d.radius) (PParabolic.Analysis.isBounded_euclideanBall d.radius) volume q hqint
    (fun z => k z.2 * V z) (fun z => k z.2 • G z) hU hGint hsec
  exact ⟨W,hWval,hWgrad,hWeak⟩
end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- The two-slab literal temporal mollification of the actual compact potential,
and the integral obtained by differentiating its outer kernel, are jointly
continuous for every smooth compactly supported kernel. -/
private theorem compactPotential_symmetric_slab_integrals_continuous
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (a c a' c' : ℝ) (hba : d.bottom < a)
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ContinuousOn (fun z : PParabolic.Space n × ℝ => ∫ t in Ioo a' c',
      (∫ u in Ioo a c, P (z.1,u) * κ (t-u)) * κ (z.2-t))
      (PParabolic.euclideanBall d.radius ×ˢ univ) ∧
    ContinuousOn (fun z : PParabolic.Space n × ℝ => ∫ t in Ioo a' c',
      (∫ u in Ioo a c, P (z.1,u) * κ (t-u)) * deriv κ (z.2-t))
      (PParabolic.euclideanBall d.radius ×ˢ univ) := by
  let k : ℝ → ℝ → ℝ := fun t u => κ (t-u)
  let k' : ℝ → ℝ → ℝ := fun t u => deriv κ (t-u)
  have hκ' : Continuous (deriv κ) := hκ.continuous_deriv (by norm_num)
  obtain ⟨C,hC⟩ := hκ.continuous.norm.bddAbove_range_of_hasCompactSupport hcκ.norm
  obtain ⟨D,hD⟩ := hκ'.norm.bddAbove_range_of_hasCompactSupport hcκ.deriv.norm
  let L := max C 0
  let L' := max D 0
  have hknorm (t u : ℝ) : ‖k t u‖ ≤ L := le_trans (hC (mem_range_self (t-u))) (le_max_left _ _)
  have hk'norm (t u : ℝ) : ‖k' t u‖ ≤ L' := le_trans (hD (mem_range_self (t-u))) (le_max_left _ _)
  have hkmeas (t : ℝ) : AEStronglyMeasurable (k t) (volume.restrict (Ioo a c)) :=
    (hκ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hk'meas (t : ℝ) : AEStronglyMeasurable (k' t) (volume.restrict (Ioo a' c')) :=
    (hκ'.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hk2meas (t : ℝ) : AEStronglyMeasurable (k t) (volume.restrict (Ioo a' c')) :=
    (hκ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hkcont : ∀ᵐ u ∂volume.restrict (Ioo a c), Continuous (fun t => k t u) :=
    Filter.Eventually.of_forall fun u => hκ.continuous.comp (continuous_id.sub continuous_const)
  have hk2cont : ∀ᵐ u ∂volume.restrict (Ioo a' c'), Continuous (fun t => k t u) :=
    Filter.Eventually.of_forall fun u => hκ.continuous.comp (continuous_id.sub continuous_const)
  have hk'cont : ∀ᵐ u ∂volume.restrict (Ioo a' c'), Continuous (fun t => k' t u) :=
    Filter.Eventually.of_forall fun u => hκ'.comp (continuous_id.sub continuous_const)
  have h1 := PParabolic.Capacity.Internal.Necessity.compactPotential_two_kernel_two_slabs_continuity hn p hp d N x0 r s T hr hst hK
    a c a' c' hba k k L L (le_max_right C 0) hkmeas
    (fun t => Filter.Eventually.of_forall (hknorm t)) hk2meas
    (fun t => Filter.Eventually.of_forall (hknorm t)) hk2cont hkcont
  have h2 := PParabolic.Capacity.Internal.Necessity.compactPotential_two_kernel_two_slabs_continuity hn p hp d N x0 r s T hr hst hK
    a c a' c' hba k k' L L' (le_max_right C 0) hkmeas
    (fun t => Filter.Eventually.of_forall (hknorm t)) hk'meas
    (fun t => Filter.Eventually.of_forall (hk'norm t)) hk'cont hkcont
  exact ⟨h1,h2⟩
end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- Compact temporal support reduces both integrals of a double convolution
to nested finite time windows. -/
private theorem double_time_convolution_eq_nested_slabs
    (f κ : ℝ → ℝ) (ε a c a' c' t : ℝ)
    (hκsupp : tsupport κ ⊆ Ioo (-ε) ε)
    (hla : a + ε ≤ a') (huc : c' + ε ≤ c)
    (ht : t ∈ Ioo (a'+ε) (c'-ε)) :
    (∫ v : ℝ, (∫ u : ℝ, f u * κ (v-u)) * κ (t-v)) =
      ∫ v in Ioo a' c', (∫ u in Ioo a c, f u * κ (v-u)) * κ (t-v) := by
  have houter (v : ℝ) (hv : v ∉ Ioo a' c') :
      (∫ u : ℝ, f u * κ (v-u)) * κ (t-v) = 0 := by
    have hz : κ (t-v) = 0 := by
      by_contra hne
      have hs := hκsupp (subset_tsupport κ hne)
      rcases not_and_or.mp hv with hlo | hhi
      · have hv' : v ≤ a' := le_of_not_gt hlo
        linarith [hs.2,ht.1]
      · have hv' : c' ≤ v := le_of_not_gt hhi
        linarith [hs.1,ht.2]
    rw [hz,mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero houter]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  have hinner (u : ℝ) (hu : u ∉ Ioo a c) : f u * κ (v-u) = 0 := by
    have hz : κ (v-u) = 0 := by
      by_contra hne
      have hs := hκsupp (subset_tsupport κ hne)
      rcases not_and_or.mp hu with hlo | hhi
      · have hu' : u ≤ a := le_of_not_gt hlo
        linarith [hs.2,hv.1]
      · have hu' : c ≤ u := le_of_not_gt hhi
        linarith [hs.1,hv.2]
    rw [hz,mul_zero]
  change (∫ u : ℝ, f u * κ (v-u)) * κ (t-v) =
    (∫ u in Ioo a c, f u * κ (v-u)) * κ (t-v)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hinner]
end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- The literal double time convolution of the zero-extended source potential
is its nested finite-slab integral wherever the kernel collars fit. -/
private theorem compactPotential_double_time_convolution_eq_nested_slabs
    {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.CapacityDatum n)
    (κ : ℝ → ℝ) (ε a c a' c' t : ℝ)
    (hκsupp : tsupport κ ⊆ Ioo (-ε) ε)
    (hba : d.bottom < a) (hla : a+ε ≤ a') (huc : c'+ε ≤ c)
    (ht : t ∈ Ioo (a'+ε) (c'-ε)) (x : PParabolic.Space n) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    (∫ v : ℝ, (∫ u : ℝ, E (x,u) * κ (v-u)) * κ (t-v)) =
      ∫ v in Ioo a' c', (∫ u in Ioo a c, P (x,u) * κ (v-u)) * κ (t-v) := by
  dsimp only
  rw [double_time_convolution_eq_nested_slabs _ κ ε a c a' c' t hκsupp hla huc ht]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v _
  have hinner : (∫ u in Ioo a c,
      (if d.bottom < u then (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) (x,u)).toReal else 0) * κ (v-u)) =
      ∫ u in Ioo a c, (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) (x,u)).toReal * κ (v-u) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    simp only [if_pos (hba.trans hu.1)]
  change (∫ u in Ioo a c, (if d.bottom < u then
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,u)).toReal else 0)
      * κ (v-u)) * κ (t-v) = _
  rw [hinner]
end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- The literal zero-extended double convolution is jointly continuous on
a future slab whose two temporal kernel collars fit inside the source slab. -/
private theorem compactPotential_double_time_convolution_continuous_on_slab
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (ε a c a' c' : ℝ) (hκsupp : tsupport κ ⊆ Ioo (-ε) ε)
    (hba : d.bottom < a) (hla : a+ε ≤ a') (huc : c'+ε ≤ c) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    ContinuousOn (fun z : PParabolic.Space n × ℝ => ∫ v : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (v-u)) * κ (z.2-v))
      (PParabolic.euclideanBall d.radius ×ˢ Ioo (a'+ε) (c'-ε)) := by
  dsimp only
  have hc := (compactPotential_symmetric_slab_integrals_continuous hn p hp d N x0 r s T hr hst hK
    a c a' c' hba κ hκ hcκ).1
  apply (hc.mono (Set.prod_mono (Set.Subset.refl _) (Set.subset_univ _))).congr
  intro z hz
  exact compactPotential_double_time_convolution_eq_nested_slabs p d κ ε a c a' c' z.2
    hκsupp hba hla huc hz.2 z.1
end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- Compact temporal support reduces both integrals of a double convolution
to nested finite time windows. -/
private theorem two_kernel_convolution_eq_nested_slabs
    (f κ η : ℝ → ℝ) (ε a c a' c' t : ℝ)
    (hκsupp : tsupport κ ⊆ Ioo (-ε) ε)
    (hηsupp : tsupport η ⊆ Ioo (-ε) ε)
    (hla : a + ε ≤ a') (huc : c' + ε ≤ c)
    (ht : t ∈ Ioo (a'+ε) (c'-ε)) :
    (∫ v : ℝ, (∫ u : ℝ, f u * κ (v-u)) * η (t-v)) =
      ∫ v in Ioo a' c', (∫ u in Ioo a c, f u * κ (v-u)) * η (t-v) := by
  have houter (v : ℝ) (hv : v ∉ Ioo a' c') :
      (∫ u : ℝ, f u * κ (v-u)) * η (t-v) = 0 := by
    have hz : η (t-v) = 0 := by
      by_contra hne
      have hs := hηsupp (subset_tsupport η hne)
      rcases not_and_or.mp hv with hlo | hhi
      · have hv' : v ≤ a' := le_of_not_gt hlo
        linarith [hs.2,ht.1]
      · have hv' : c' ≤ v := le_of_not_gt hhi
        linarith [hs.1,ht.2]
    rw [hz,mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero houter]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  have hinner (u : ℝ) (hu : u ∉ Ioo a c) : f u * κ (v-u) = 0 := by
    have hz : κ (v-u) = 0 := by
      by_contra hne
      have hs := hκsupp (subset_tsupport κ hne)
      rcases not_and_or.mp hu with hlo | hhi
      · have hu' : u ≤ a := le_of_not_gt hlo
        linarith [hs.2,hv.1]
      · have hu' : c ≤ u := le_of_not_gt hhi
        linarith [hs.1,hv.2]
    rw [hz,mul_zero]
  change (∫ u : ℝ, f u * κ (v-u)) * η (t-v) =
    (∫ u in Ioo a c, f u * κ (v-u)) * η (t-v)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hinner]
end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- The literal double time convolution of the zero-extended source potential
is its nested finite-slab integral wherever the kernel collars fit. -/
private theorem compactPotential_two_kernel_convolution_eq_nested_slabs
    {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.CapacityDatum n)
    (κ η : ℝ → ℝ) (ε a c a' c' t : ℝ)
    (hκsupp : tsupport κ ⊆ Ioo (-ε) ε)
    (hηsupp : tsupport η ⊆ Ioo (-ε) ε)
    (hba : d.bottom < a) (hla : a+ε ≤ a') (huc : c'+ε ≤ c)
    (ht : t ∈ Ioo (a'+ε) (c'-ε)) (x : PParabolic.Space n) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    (∫ v : ℝ, (∫ u : ℝ, E (x,u) * κ (v-u)) * η (t-v)) =
      ∫ v in Ioo a' c', (∫ u in Ioo a c, P (x,u) * κ (v-u)) * η (t-v) := by
  dsimp only
  rw [two_kernel_convolution_eq_nested_slabs _ κ η ε a c a' c' t hκsupp hηsupp hla huc ht]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v _
  have hinner : (∫ u in Ioo a c,
      (if d.bottom < u then (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) (x,u)).toReal else 0) * κ (v-u)) =
      ∫ u in Ioo a c, (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) (x,u)).toReal * κ (v-u) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    simp only [if_pos (hba.trans hu.1)]
  change (∫ u in Ioo a c, (if d.bottom < u then
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,u)).toReal else 0)
      * κ (v-u)) * η (t-v) = _
  rw [hinner]
end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- The literal outer-derivative integral of the zero-extended double convolution is jointly continuous on
a future slab whose two temporal kernel collars fit inside the source slab. -/
private theorem compactPotential_double_time_convolution_derivative_continuous_on_slab
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (ε a c a' c' : ℝ) (hκsupp : tsupport κ ⊆ Ioo (-ε) ε)
    (hba : d.bottom < a) (hla : a+ε ≤ a') (huc : c'+ε ≤ c) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    ContinuousOn (fun z : PParabolic.Space n × ℝ => ∫ v : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (v-u)) * deriv κ (z.2-v))
      (PParabolic.euclideanBall d.radius ×ˢ Ioo (a'+ε) (c'-ε)) := by
  dsimp only
  have hc := (compactPotential_symmetric_slab_integrals_continuous hn p hp d N x0 r s T hr hst hK
    a c a' c' hba κ hκ hcκ).2
  apply (hc.mono (Set.prod_mono (Set.Subset.refl _) (Set.subset_univ _))).congr
  intro z hz
  exact compactPotential_two_kernel_convolution_eq_nested_slabs p d κ (deriv κ) ε a c a' c' z.2
    hκsupp (tsupport_deriv_subset.trans hκsupp) hba hla huc hz.2 z.1
end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- The literal zero-extended compact potential has jointly continuous
finite-slab double kernel integrals, even when a slab crosses its bottom. -/
private theorem compactPotential_zero_extended_slab_integrals_continuous
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (a c a' c' : ℝ) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    ContinuousOn (fun z : PParabolic.Space n × ℝ => ∫ t in Ioo a' c',
      (∫ u in Ioo a c, E (z.1,u) * κ (t-u)) * κ (z.2-t))
      (PParabolic.euclideanBall d.radius ×ˢ univ) ∧
    ContinuousOn (fun z : PParabolic.Space n × ℝ => ∫ t in Ioo a' c',
      (∫ u in Ioo a c, E (z.1,u) * κ (t-u)) * deriv κ (z.2-t))
      (PParabolic.euclideanBall d.radius ×ˢ univ) := by
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  have hmeas : ∀ x ∈ PParabolic.euclideanBall d.radius,
      AEStronglyMeasurable (fun u => E (x,u)) (volume.restrict (Ioo a c)) := by
    intro x hx
    have hs := PParabolic.Capacity.Internal.Necessity.compactPotential_future_time_section_aestronglyMeasurable p d x hx
    have hi : AEStronglyMeasurable ((Ioi d.bottom).indicator (fun u => P (x,u))) volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Ioi).2 hs
    exact hi.restrict
  have hbound : ∀ x ∈ PParabolic.euclideanBall d.radius,
      ∀ᵐ u ∂volume.restrict (Ioo a c), ‖E (x,u)‖ ≤ d.height := by
    intro x hx
    filter_upwards with u
    by_cases hu : d.bottom < u
    · have hb := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).2.1 (x,u) ⟨hx,hu⟩
      change |E (x,u)| ≤ d.height
      simp only [E,if_pos hu]
      change |(PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,u)).toReal| ≤ d.height
      rw [abs_of_nonneg hb.1]
      exact hb.2
    · simp only [E,if_neg hu,norm_zero]
      exact d.height_pos.le
  have hsf := PParabolic.Capacity.Internal.Necessity.compactPotential_finite_cubes_ae_spatial_continuity hn p hp d N x0 r s T hr hst hK
  have hsGlobal := (ae_restrict_iff' measurableSet_Ioi).mp hsf
  have hslice : ∀ᵐ u ∂volume.restrict (Ioo a c),
      ContinuousOn (fun x => E (x,u)) (PParabolic.euclideanBall d.radius) := by
    apply ae_restrict_of_ae
    filter_upwards [hsGlobal] with u hu
    by_cases h : d.bottom < u
    · simpa only [E,if_pos h] using hu h
    · simpa only [E,if_neg h] using (continuousOn_const : ContinuousOn (fun _ : PParabolic.Space n => (0:ℝ)) (PParabolic.euclideanBall d.radius))
  let k : ℝ → ℝ → ℝ := fun t u => κ (t-u)
  let k' : ℝ → ℝ → ℝ := fun t u => deriv κ (t-u)
  have hκ' : Continuous (deriv κ) := hκ.continuous_deriv (by norm_num)
  obtain ⟨C,hC⟩ := hκ.continuous.norm.bddAbove_range_of_hasCompactSupport hcκ.norm
  obtain ⟨D,hD⟩ := hκ'.norm.bddAbove_range_of_hasCompactSupport hcκ.deriv.norm
  let L := max C 0
  let L' := max D 0
  have hknorm (t u : ℝ) : ‖k t u‖ ≤ L := le_trans (hC (mem_range_self (t-u))) (le_max_left _ _)
  have hk'norm (t u : ℝ) : ‖k' t u‖ ≤ L' := le_trans (hD (mem_range_self (t-u))) (le_max_left _ _)
  have hkmeas (t : ℝ) : AEStronglyMeasurable (k t) (volume.restrict (Ioo a c)) :=
    (hκ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hk'meas (t : ℝ) : AEStronglyMeasurable (k' t) (volume.restrict (Ioo a' c')) :=
    (hκ'.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hk2meas (t : ℝ) : AEStronglyMeasurable (k t) (volume.restrict (Ioo a' c')) :=
    (hκ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hkcont : ∀ᵐ u ∂volume.restrict (Ioo a c), Continuous (fun t => k t u) :=
    Filter.Eventually.of_forall fun u => hκ.continuous.comp (continuous_id.sub continuous_const)
  have hk2cont : ∀ᵐ u ∂volume.restrict (Ioo a' c'), Continuous (fun t => k t u) :=
    Filter.Eventually.of_forall fun u => hκ.continuous.comp (continuous_id.sub continuous_const)
  have hk'cont : ∀ᵐ u ∂volume.restrict (Ioo a' c'), Continuous (fun t => k' t u) :=
    Filter.Eventually.of_forall fun u => hκ'.comp (continuous_id.sub continuous_const)
  have h1 := PParabolic.Capacity.Internal.continuousOn_double_integral_two_bounded_kernels_two_measures
    (PParabolic.euclideanBall d.radius) (volume.restrict (Ioo a c)) (volume.restrict (Ioo a' c'))
    (fun x u => E (x,u)) k k d.height L L d.height_pos.le (le_max_right C 0)
    hmeas hkmeas hbound (fun t => Filter.Eventually.of_forall (hknorm t)) hk2meas
    (fun t => Filter.Eventually.of_forall (hknorm t)) hk2cont hslice hkcont
  have h2 := PParabolic.Capacity.Internal.continuousOn_double_integral_two_bounded_kernels_two_measures
    (PParabolic.euclideanBall d.radius) (volume.restrict (Ioo a c)) (volume.restrict (Ioo a' c'))
    (fun x u => E (x,u)) k k' d.height L L' d.height_pos.le (le_max_right C 0)
    hmeas hkmeas hbound (fun t => Filter.Eventually.of_forall (hknorm t)) hk'meas
    (fun t => Filter.Eventually.of_forall (hk'norm t)) hk'cont hslice hkcont
  exact ⟨h1,h2⟩
end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- Both full temporal double-convolution integrals of the actual zero-extended
compact potential are jointly continuous throughout the spatial ball. -/
private theorem compactPotential_double_time_convolution_joint_continuity
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (ε : ℝ) (hε : 0 < ε) (hκsupp : tsupport κ ⊆ Ioo (-ε) ε) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    ContinuousOn (fun z : PParabolic.Space n × ℝ => ∫ v : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (v-u)) * κ (z.2-v))
      (PParabolic.euclideanBall d.radius ×ˢ univ) ∧
    ContinuousOn (fun z : PParabolic.Space n × ℝ => ∫ v : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (v-u)) * deriv κ (z.2-v))
      (PParabolic.euclideanBall d.radius ×ˢ univ) := by
  dsimp only
  let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal else 0
  apply And.intro <;> apply continuousOn_of_forall_continuousAt
  all_goals
    intro z hz
    let a := z.2-4*ε
    let c := z.2+4*ε
    let a' := z.2-2*ε
    let c' := z.2+2*ε
    have hla : a+ε ≤ a' := by dsimp [a,a']; linarith
    have huc : c'+ε ≤ c := by dsimp [c,c']; linarith
    have hztime : z.2 ∈ Ioo (a'+ε) (c'-ε) := by
      dsimp [a',c']; constructor <;> linarith
    have hopen : IsOpen (PParabolic.euclideanBall (n := n) d.radius ×ˢ Ioo (a'+ε) (c'-ε)) :=
      (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius).prod isOpen_Ioo
    have hslabs := compactPotential_zero_extended_slab_integrals_continuous hn p hp d N x0 r s T hr hst hK
      a c a' c' κ hκ hcκ
  · have hc := hslabs.1.mono (Set.prod_mono (Set.Subset.refl _) (Set.subset_univ (Ioo (a'+ε) (c'-ε))))
    have heq : ContinuousOn (fun w : PParabolic.Space n × ℝ => ∫ v : ℝ,
        (∫ u : ℝ, E (w.1,u) * κ (v-u)) * κ (w.2-v))
        (PParabolic.euclideanBall d.radius ×ˢ Ioo (a'+ε) (c'-ε)) := by
      apply hc.congr
      intro w hw
      exact double_time_convolution_eq_nested_slabs (fun u => E (w.1,u)) κ ε a c a' c' w.2
        hκsupp hla huc hw.2
    exact (heq z ⟨hz.1,hztime⟩).continuousAt (hopen.mem_nhds ⟨hz.1,hztime⟩)
  · have hc := hslabs.2.mono (Set.prod_mono (Set.Subset.refl _) (Set.subset_univ (Ioo (a'+ε) (c'-ε))))
    have heq : ContinuousOn (fun w : PParabolic.Space n × ℝ => ∫ v : ℝ,
        (∫ u : ℝ, E (w.1,u) * κ (v-u)) * deriv κ (w.2-v))
        (PParabolic.euclideanBall d.radius ×ˢ Ioo (a'+ε) (c'-ε)) := by
      apply hc.congr
      intro w hw
      exact two_kernel_convolution_eq_nested_slabs (fun u => E (w.1,u)) κ (deriv κ) ε a c a' c' w.2
        hκsupp (tsupport_deriv_subset.trans hκsupp) hla huc hw.2
    exact (heq z ⟨hz.1,hztime⟩).continuousAt (hopen.mem_nhds ⟨hz.1,hztime⟩)
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Convolution
namespace Wiener

/-- Differentiating a compactly supported smooth temporal kernel inside a
convolution with an arbitrary locally integrable function. -/
theorem _root_.PParabolic.Capacity.Internal.time_kernel_convolution_hasDerivAt
    (f κ : ℝ → ℝ) (hf : LocallyIntegrable f volume)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ) (t : ℝ) :
    HasDerivAt (fun t => ∫ u : ℝ, f u * κ (t-u))
      (∫ u : ℝ, f u * deriv κ (t-u)) t := by
  have hd := hcκ.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf
    (hκ.of_le (by norm_num)) t
  have hconv : (fun t => ∫ u : ℝ, f u * κ (t-u)) =
      f ⋆[lsmul ℝ ℝ, volume] κ := by
    funext t
    rfl
  rw [hconv]
  have hder : deriv (f ⋆[lsmul ℝ ℝ, volume] κ) t =
      ∫ u : ℝ, f u * deriv κ (t-u) := by
    rw [← fderiv_apply_one_eq_deriv, hd.fderiv,
      convolution_precompR_apply (lsmul ℝ ℝ) hf (hcκ.fderiv ℝ)
        (hκ.continuous_fderiv (by norm_num))]
    simp only [fderiv_apply_one_eq_deriv]
    rfl
  rw [← hder]
  exact hd.differentiableAt.hasDerivAt
end Wiener
end

public section
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Convolution
namespace Wiener

/-- Two actual temporal convolutions have the outer-kernel derivative. -/
theorem _root_.PParabolic.Capacity.Internal.double_time_kernel_convolution_hasDerivAt
    (f κ : ℝ → ℝ) (hf : LocallyIntegrable f volume)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ) (t : ℝ) :
    HasDerivAt (fun t => ∫ v : ℝ, (∫ u : ℝ, f u * κ (v-u)) * κ (t-v))
      (∫ v : ℝ, (∫ u : ℝ, f u * κ (v-u)) * deriv κ (t-v)) t := by
  let F : ℝ → ℝ := fun t => ∫ u : ℝ, f u * κ (t-u)
  have hF : Continuous F := by
    have h := hcκ.contDiff_convolution_right (lsmul ℝ ℝ) hf hκ
    exact h.continuous
  exact PParabolic.Capacity.Internal.time_kernel_convolution_hasDerivAt F κ hF.locallyIntegrable hκ hcκ t
end Wiener
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- The full symmetric double convolution of the actual zero-extended compact
potential has the literal outer-kernel derivative at every spatial ball point. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_double_time_convolution_hasDerivAt
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall d.radius) (t : ℝ) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    HasDerivAt (fun t => ∫ v : ℝ, (∫ u : ℝ, E (x,u) * κ (v-u)) * κ (t-v))
      (∫ v : ℝ, (∫ u : ℝ, E (x,u) * κ (v-u)) * deriv κ (t-v)) t := by
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let f : ℝ → ℝ := (Ioi d.bottom).indicator (fun t => P (x,t))
  have hsec := PParabolic.Capacity.Internal.Necessity.compactPotential_future_time_section_aestronglyMeasurable p d x hx
  have hm : AEStronglyMeasurable f volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioi).2 hsec
  have hb : ∀ᵐ t ∂volume, ‖f t‖ ≤ d.height := by
    filter_upwards with t
    by_cases ht : t ∈ Ioi d.bottom
    · have h := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).2.1 (x,t) ⟨hx,ht⟩
      change |f t| ≤ d.height
      rw [show f t = P (x,t) from indicator_of_mem ht _, abs_of_nonneg h.1]
      exact h.2
    · rw [show f t = 0 from indicator_of_notMem ht _, norm_zero]
      exact d.height_pos.le
  have hfp : MemLp f ∞ volume := memLp_top_of_bound hm d.height hb
  have hloc : LocallyIntegrable f volume := hfp.locallyIntegrable Fact.out
  simpa only [f, Set.indicator_apply, mem_Ioi] using
    (PParabolic.Capacity.Internal.double_time_kernel_convolution_hasDerivAt f κ hloc hκ hcκ t)
end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem compactPotential_riesz_original_gradient {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G) :
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      μ.support ⊆ {z : U | z.val ∈ d.compactSet} ∧
      μ (Subtype.val ⁻¹' d.compactSet) < ⊤ ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ) (volume.restrict U) ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ z) = ∫ z : U, φ.val z.val ∂μ := by
  let U := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hU : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  obtain ⟨_hweak,_hbound,⟨μ,hμl,hμr,⟨G0,hG0,hμrep⟩,hsupport⟩,_hrest⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d
  obtain ⟨hi,ν,hνl,hνr,hνrep⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := hRaw) hU)
  obtain ⟨ρ,_hρ,huniq⟩ := PParabolic.existsUnique_rieszMeasure p U hU P (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hRaw))
  have hμeq : μ = ρ := huniq μ ⟨hμl,hμr,G0,hG0,hμrep⟩
  have hνeq : ν = ρ := huniq ν ⟨hνl,hνr,G,hRaw.1.hasCoherentSpatialGradient,
    fun φ => ⟨hi φ,hνrep φ⟩⟩
  have hνμ : ν = μ := hνeq.trans hμeq.symm
  have hKsub : d.compactSet ⊆ U := by
    intro z hz
    exact ⟨(d.subset hz).1,(d.subset hz).2.1⟩
  let e : d.compactSet → U := fun z => ⟨z.val,hKsub z.property⟩
  have he : Continuous e := by fun_prop
  have hrange : Set.range e = (Subtype.val ⁻¹' d.compactSet : Set U) := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro hz
      exact ⟨⟨z.val,hz⟩,Subtype.ext rfl⟩
  have hcompact : IsCompact (Subtype.val ⁻¹' d.compactSet : Set U) := by
    rw [← hrange]
    exact @isCompact_range d.compactSet U inferInstance inferInstance
      (isCompact_iff_compactSpace.mp d.isCompact) e he
  let : IsLocallyFiniteMeasure μ := hμl
  have hfinite : μ (Subtype.val ⁻¹' d.compactSet) < ⊤ := hcompact.measure_lt_top
  refine ⟨μ,hμl,hμr,hsupport,hfinite,?_⟩
  intro φ
  exact ⟨hi φ,(hνrep φ).trans (by rw [hνμ])⟩


end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- The symmetric double average, its literal time derivative, zero-trace
spatial gradients and the source Riesz measure refer to the same potential. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_symmetric_source_core
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (ε : ℝ) (hε : 0 < ε) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκnonneg : ∀ t, 0 ≤ κ t) (hκmass : ∫ t, κ t = 1)
    (hκsupp : tsupport κ ⊆ Ioo (-ε) ε) :
    let B := PParabolic.euclideanBall (n := n) d.radius
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * κ (z.2-t)
    let Dt : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * deriv κ (z.2-t)
    (∀ t ∈ Ioi d.bottom, (∀ j, t ≠ s j) → ContinuousOn (fun x => P (x,t)) B) ∧
    ContinuousOn V (B ×ˢ univ) ∧ ContinuousOn Dt (B ×ˢ univ) ∧
    (∀ x ∈ B, ∀ t : ℝ, HasDerivAt (fun t => V (x,t)) (Dt (x,t)) t) ∧
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U P H ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict U) ∧
      (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        MemLp w p.q (volume.restrict (Ioi d.bottom)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B] fun x => P (x,t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict B] fun x => H (x,t))) ∧
      let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
      let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ t : ℝ,
        κ (z.2-t) • (∫ u : ℝ, κ (t-u) • EH (z.1,u))
      MemLp V p.q ((volume.restrict B).prod volume) ∧
      MemLp G p.q ((volume.restrict B).prod volume) ∧
      (∀ t : ℝ, ∃ W : PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        ((W.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B] fun x => V (x,t)) ∧
        ((W.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict B] fun x => G (x,t)) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn B (fun x => V (x,t)) (fun x i => (G (x,t)) i)) ∧
      ∃ μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        μ.support ⊆ {z : U | z.val ∈ d.compactSet} ∧
        μ (Subtype.val ⁻¹' d.compactSet) < ⊤ ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z) = ∫ z : U, φ.val z.val ∂μ := by
  dsimp only
  have hslices := PParabolic.Capacity.Internal.Necessity.compactPotential_finite_cubes_spatial_continuity_off_bottoms hn p hp d N x0 r s T hr hst hK
  have hcont := Wiener.Necessity.compactPotential_double_time_convolution_joint_continuity hn p hp d N x0 r s T hr hst hK κ hκ hcκ ε hε hκsupp
  have hderiv (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall d.radius) (t : ℝ) :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_double_time_convolution_hasDerivAt hn p hp d κ hκ hcκ x hx t
  obtain ⟨H,hRaw,hEnergy,hprofile,hV,hG,hW⟩ := Wiener.Necessity.compactPotential_double_kernel_zeroTrace_source hn p hp d κ hκ hcκ hκnonneg hκmass
  obtain ⟨μ,hμl,hμr,hμsupp,hμfinite,hμrep⟩ := Wiener.Necessity.compactPotential_riesz_original_gradient hn p hp d H hRaw
  refine ⟨hslices,hcont.1,hcont.2,hderiv,H,hRaw,hEnergy,hprofile,?_,hG,?_,μ,hμl,hμr,hμsupp,hμfinite,hμrep⟩
  · simpa only [smul_eq_mul,mul_comm] using hV
  · simpa only [smul_eq_mul,mul_comm] using hW
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- A jointly continuous time derivative gives the exact weak time identity
for an arbitrary compactly time-truncated spatially continuous profile. -/
private theorem continuous_source_time_parts {n : ℕ}
    (B : Set (PParabolic.Space n)) (hB : MeasurableSet B) (a c : ℝ) (hac : a < c)
    (f g : PParabolic.Space n × ℝ → ℝ)
    (hg : ContinuousOn g (B ×ˢ univ))
    (hder : ∀ x ∈ B, ∀ t, HasDerivAt (fun t => f (x,t)) (g (x,t)) t)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ B ×ˢ Ioo a c) :
    let Q := B ×ˢ Ioo a c
    let V : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * f z
    let D : PParabolic.Space n × ℝ → ℝ := fun z => deriv θ z.2 * f z + θ z.2 * g z
    MemLp V 2 (volume.restrict Q) → MemLp D 2 (volume.restrict Q) →
      (∫ z in Q, V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z) = -(∫ z in Q, D z * φ z) := by
  dsimp only
  let Q := B ×ˢ Ioo a c
  let V : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * f z
  let D : PParabolic.Space n × ℝ → ℝ := fun z => deriv θ z.2 * f z + θ z.2 * g z
  intro hV hD
  have hφ2 : MemLp φ 2 (volume.restrict Q) :=
    (hφ.continuous.memLp_of_hasCompactSupport (μ := volume) hcφ).restrict Q
  have hφt2 : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ) 2 (volume.restrict Q) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative hφ hcφ 2 volume).restrict Q
  have hI1 : Integrable (fun z => V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z) (volume.restrict Q) :=
    hV.integrable_mul hφt2
  have hI2 : Integrable (fun z => D z * φ z) (volume.restrict Q) := hD.integrable_mul hφ2
  have hmeasure : volume.restrict Q = (volume.restrict B).prod (volume.restrict (Ioo a c)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [hmeasure] at hI1 hI2 ⊢
  rw [integral_prod _ hI1, integral_prod _ hI2, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hB] with x hx
  have hmap : Continuous (fun t : ℝ => (x,t)) := continuous_const.prodMk continuous_id
  have hmaps : MapsTo (fun t : ℝ => (x,t)) univ (B ×ˢ univ) := fun t _ => ⟨hx,mem_univ t⟩
  have hgcont : Continuous (fun t => g (x,t)) := continuousOn_univ.mp (hg.comp hmap.continuousOn hmaps)
  have hfdiff : Differentiable ℝ (fun t => f (x,t)) := fun t => (hder x hx t).differentiableAt
  have hdeq : deriv (fun t => f (x,t)) = fun t => g (x,t) := by
    funext t
    exact (hder x hx t).deriv
  have hfC1 : ContDiff ℝ 1 (fun t => f (x,t)) := contDiff_one_iff_deriv.mpr ⟨hfdiff,hdeq ▸ hgcont⟩
  have hφx : ContDiff ℝ (⊤ : ℕ∞) (fun t => φ (x,t)) := hφ.comp (contDiff_const.prodMk contDiff_id)
  have hsφx : tsupport (fun t => φ (x,t)) ⊆ Ioo a c := by
    have hsub : tsupport (fun t => φ (x,t)) ⊆ (fun t => (x,t)) ⁻¹' tsupport φ := by
      apply closure_minimal _ (isClosed_closure.preimage hmap)
      intro t ht
      exact subset_tsupport φ ht
    exact fun t ht => (hsφ (hsub ht)).2
  have hφa : φ (x,a) = 0 := by
    have h : (fun t => φ (x,t)) a = 0 := image_eq_zero_of_notMem_tsupport (f := fun t : ℝ => φ (x,t)) (fun ha => (hsφx ha).1.false)
    exact h
  have hφc : φ (x,c) = 0 := by
    have h : (fun t => φ (x,t)) c = 0 := image_eq_zero_of_notMem_tsupport (f := fun t : ℝ => φ (x,t)) (fun hc => (hsφx hc).2.false)
    exact h
  have hV1 : ContDiff ℝ 1 (fun t => θ t * f (x,t)) := (hθ.of_le (by norm_num)).mul hfC1
  have hφ1 : ContDiff ℝ 1 (fun t => φ (x,t)) := hφx.of_le (by norm_num)
  have hvAC : AbsolutelyContinuousOnInterval (fun t => θ t * f (x,t)) a c :=
    hV1.contDiffOn.absolutelyContinuousOnInterval
  have hφAC : AbsolutelyContinuousOnInterval (fun t => φ (x,t)) a c :=
    hφ1.contDiffOn.absolutelyContinuousOnInterval
  have hp := hvAC.integral_mul_deriv_eq_deriv_mul hφAC
  rw [hφa,hφc,mul_zero,mul_zero,sub_self,zero_sub] at hp
  rw [intervalIntegral.integral_of_le hac.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hac.le, integral_Ioc_eq_integral_Ioo] at hp
  have hvder (t : ℝ) : deriv (fun t => θ t * f (x,t)) t =
      deriv θ t * f (x,t) + θ t * g (x,t) := by
    exact (((hθ.differentiable (by simp) t).hasDerivAt).mul (hder x hx t)).deriv
  simpa only [V,D,Pi.neg_apply,hvder,PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_eq_deriv_section hφ x] using hp
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener ContinuousLinearMap
open scoped ENNReal Topology Convolution
namespace Wiener

/-- A bounded locally integrable scalar source remains bounded after literal
temporal convolution by the L1 norm of a compact continuous kernel. -/
theorem _root_.PParabolic.Capacity.Internal.time_kernel_convolution_abs_bound
    (f κ : ℝ → ℝ) (hf : LocallyIntegrable f volume)
    (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (M : ℝ) (hbound : ∀ u, |f u| ≤ M) (t : ℝ) :
    |∫ u : ℝ, f u * κ (t-u)| ≤ M * ∫ u : ℝ, |κ u| := by
  let kt : ℝ → ℝ := fun u => κ (t-u)
  have hkt : Continuous kt := hκ.comp (continuous_const.sub continuous_id)
  have hct : HasCompactSupport kt := hcκ.comp_homeomorph (Homeomorph.subLeft t)
  have hi : Integrable (fun u => f u * κ (t-u)) volume := by
    exact hcκ.convolutionExists_right (lsmul ℝ ℝ) hf hκ t
  have hdom : Integrable (fun u => M * |κ (t-u)|) volume :=
    (hkt.abs.integrable_of_hasCompactSupport hct.abs).const_mul M
  have hpoint (u : ℝ) : ‖f u * κ (t-u)‖ ≤ M * |κ (t-u)| := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hbound u) (abs_nonneg _)
  calc
    |∫ u : ℝ, f u * κ (t-u)| = ‖∫ u : ℝ, f u * κ (t-u)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u : ℝ, ‖f u * κ (t-u)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, M * |κ (t-u)| := integral_mono_ae hi.norm hdom (Eventually.of_forall hpoint)
    _ = M * ∫ u : ℝ, |κ (t-u)| := integral_const_mul _ _
    _ = M * ∫ u : ℝ, |κ u| := congrArg (fun q : ℝ => M*q)
      (MeasureTheory.integral_sub_left_eq_self (fun u : ℝ => |κ u|) volume t)
end Wiener
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener ContinuousLinearMap
open scoped ENNReal Topology Convolution
namespace Wiener.Necessity

/-- Pointwise bounds on the literal double temporal smoothing of the actual
compact potential and on its outer-kernel derivative integral. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_double_kernel_pointwise_bounds
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    ∀ x ∈ PParabolic.euclideanBall d.radius, ∀ t : ℝ,
      |∫ v : ℝ, (∫ u : ℝ, E (x,u) * κ (v-u)) * κ (t-v)| ≤ d.height ∧
      |∫ v : ℝ, (∫ u : ℝ, E (x,u) * κ (v-u)) * deriv κ (t-v)| ≤
        d.height * ∫ u : ℝ, |deriv κ u| := by
  dsimp only
  intro x hx t
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let f : ℝ → ℝ := (Ioi d.bottom).indicator (fun t => P (x,t))
  have hsec := PParabolic.Capacity.Internal.Necessity.compactPotential_future_time_section_aestronglyMeasurable p d x hx
  have hm : AEStronglyMeasurable f volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioi).2 hsec
  have hb (u : ℝ) : |f u| ≤ d.height := by
    by_cases hu : u ∈ Ioi d.bottom
    · have h := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).2.1 (x,u) ⟨hx,hu⟩
      rw [show f u = P (x,u) from indicator_of_mem hu _, abs_of_nonneg h.1]
      exact h.2
    · rw [show f u = 0 from indicator_of_notMem hu _, abs_zero]
      exact d.height_pos.le
  have hfp : MemLp f ∞ volume := memLp_top_of_bound hm d.height (Eventually.of_forall fun u => by
    simpa only [Real.norm_eq_abs] using hb u)
  have hloc : LocallyIntegrable f volume := hfp.locallyIntegrable Fact.out
  have hkabs : (∫ u : ℝ, |κ u|) = 1 := by
    simp_rw [abs_of_nonneg (hκn _)]
    exact hκi
  let F : ℝ → ℝ := fun t => ∫ u : ℝ, f u * κ (t-u)
  have hFcont : Continuous F := by
    have h := hcκ.contDiff_convolution_right (lsmul ℝ ℝ) hloc hκ
    exact h.continuous
  have hFbound (v : ℝ) : |F v| ≤ d.height := by
    have h := PParabolic.Capacity.Internal.time_kernel_convolution_abs_bound f κ hloc hκ.continuous hcκ d.height hb v
    simpa only [F,hkabs,mul_one] using h
  have hV := PParabolic.Capacity.Internal.time_kernel_convolution_abs_bound F κ hFcont.locallyIntegrable hκ.continuous hcκ d.height hFbound t
  have hD := PParabolic.Capacity.Internal.time_kernel_convolution_abs_bound F (deriv κ) hFcont.locallyIntegrable
    (hκ.continuous_deriv (by norm_num)) hcκ.deriv d.height hFbound t
  constructor
  · simpa only [F,f,Set.indicator_apply,mem_Ioi,hkabs,mul_one] using hV
  · simpa only [F,f,Set.indicator_apply,mem_Ioi] using hD
end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- Compact smooth tests approximate the actual symmetric double average,
its time derivative and its literal double-averaged source gradient. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_symmetric_smooth_approximation
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (ε : ℝ) (hε : 0 < ε) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκnonneg : ∀ t, 0 ≤ κ t) (hκmass : ∫ t, κ t = 1)
    (hκsupp : tsupport κ ⊆ Ioo (-ε) ε)
    (a c : ℝ) (hba : d.bottom < a) (hac : a < c)
    (hKQ : d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo a c)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo a c) :
    let B := PParabolic.euclideanBall (n := n) d.radius
    let U := PParabolic.Capacity.continuation d
    let Q : Set (PParabolic.Space n × ℝ) := B ×ˢ Ioo a c
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * κ (z.2-t)
    let Dt : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * deriv κ (z.2-t)
    let v : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * V z
    let D : PParabolic.Space n × ℝ → ℝ := fun z => deriv θ z.2 * V z + θ z.2 * Dt z
    (∀ t ∈ Ioi d.bottom, (∀ j, t ≠ s j) → ContinuousOn (fun x => P (x,t)) B) ∧
    ContinuousOn V (B ×ˢ univ) ∧ ContinuousOn Dt (B ×ˢ univ) ∧
    (∀ x ∈ B, ∀ t : ℝ, HasDerivAt (fun t => V (x,t)) (Dt (x,t)) t) ∧
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U P H ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict U) ∧
      (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        MemLp w p.q (volume.restrict (Ioi d.bottom)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B] fun x => P (x,t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict B] fun x => H (x,t))) ∧
      let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
      let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
        ∫ t : ℝ, κ (z.2-t) • (∫ u : ℝ, κ (t-u) • EH (z.1,u))
      let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 • G0 z
      (∀ t : ℝ, ∃ W : PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        ((W.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B] fun x => V (x,t)) ∧
        ((W.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict B] fun x => G0 (x,t)) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn B (fun x => V (x,t)) (fun x i => (G0 (x,t)) i)) ∧
      ContinuousOn (fun z : U => v z.val) (Subtype.val ⁻¹' d.compactSet) ∧
      MemLp D 2 (volume.restrict Q) ∧ MemLp G p.q (volume.restrict Q) ∧
      ∃ ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule U,
        (∀ j, tsupport (ψ j).val ⊆ Q) ∧
        TendstoUniformlyOn (fun j (z : U) => (ψ j).val z.val)
          (fun z : U => v z.val) atTop (Subtype.val ⁻¹' d.compactSet) ∧
        (∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val) 2 (volume.restrict Q)) ∧
        (∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val) p.q (volume.restrict Q)) ∧
        Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val - D)
          2 (volume.restrict Q)) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val - G)
          p.q (volume.restrict Q)) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun z => (ψ j).val z - θ z.2 * V z)
          p.q (volume.restrict Q)) atTop (𝓝 0) := by
  classical
  dsimp only
  let B := PParabolic.euclideanBall (n := n) d.radius
  let U := PParabolic.Capacity.continuation d
  let Q : Set (PParabolic.Space n × ℝ) := B ×ˢ Ioo a c
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
    (∫ u : ℝ, E (z.1,u) * κ (t-u)) * κ (z.2-t)
  let Dt : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
    (∫ u : ℝ, E (z.1,u) * κ (t-u)) * deriv κ (z.2-t)
  let v : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * V z
  let D : PParabolic.Space n × ℝ → ℝ := fun z => deriv θ z.2 * V z + θ z.2 * Dt z
  obtain ⟨hslice,hVc,hDtc,hder,H,hRaw,hEnergy,hprofile,hVglobal,hGglobal,hW,μ,hμloc,hμreg,hμsupp,hμfinite,hμrep⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_symmetric_source_core hn p hp d N x0 r s T hr hst hK ε hε κ hκ hcκ hκnonneg hκmass hκsupp
  let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
  let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ t : ℝ,
    κ (z.2-t) • (∫ u : ℝ, κ (t-u) • EH (z.1,u))
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 • G0 z
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo
  have hQmeas : MeasurableSet Q := hQopen.measurableSet
  have hQbounded : Bornology.IsBounded Q := (PParabolic.Analysis.isBounded_euclideanBall d.radius).prod (Metric.isBounded_Ioo _ _)
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQbounded.measure_lt_top.ne
  have hQprod : volume.restrict Q = (volume.restrict B).prod (volume.restrict (Ioo a c)) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have hQle : volume.restrict Q ≤ (volume.restrict B).prod volume := by
    rw [hQprod]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hVq : MemLp V p.q (volume.restrict Q) := hVglobal.mono_measure hQle
  have hGq : MemLp G0 p.q (volume.restrict Q) := hGglobal.mono_measure hQle
  obtain ⟨C,hC⟩ := hθ.continuous.norm.bddAbove_range_of_hasCompactSupport hcθ.norm
  obtain ⟨C',hC'⟩ := (hθ.continuous_deriv (by norm_num)).norm.bddAbove_range_of_hasCompactSupport hcθ.deriv.norm
  let K := max C 0
  let K' := max C' 0
  have hK0 : 0 ≤ K := le_max_right _ _
  have hK'0 : 0 ≤ K' := le_max_right _ _
  have hθbound (t : ℝ) : ‖θ t‖ ≤ K := (hC (mem_range_self t)).trans (le_max_left _ _)
  have hθ'bound (t : ℝ) : ‖deriv θ t‖ ≤ K' := (hC' (mem_range_self t)).trans (le_max_left _ _)
  have hθtop : MemLp (fun z : PParabolic.Space n × ℝ => θ z.2) ∞ (volume.restrict Q) :=
    memLp_top_of_bound (hθ.continuous.comp continuous_snd).aestronglyMeasurable K
      (Eventually.of_forall fun z => hθbound z.2)
  have hvp : MemLp v p.q (volume.restrict Q) := by
    have h : MemLp ((fun z : PParabolic.Space n × ℝ => θ z.2) • V) p.q (volume.restrict Q) :=
      hθtop.smul hVq
    change MemLp (fun z => θ z.2 * V z) p.q (volume.restrict Q) at h
    exact h
  have hGp : MemLp G p.q (volume.restrict Q) := hθtop.smul hGq
  have hb := PParabolic.Capacity.Internal.Necessity.compactPotential_double_kernel_pointwise_bounds hn p hp d κ hκ hcκ hκnonneg hκmass
  let L : ℝ := ∫ u : ℝ, |deriv κ u|
  have hL0 : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  let M := K * d.height
  let M' := K' * d.height + K * (d.height * L)
  have hM0 : 0 ≤ M := mul_nonneg hK0 d.height_pos.le
  have hM'0 : 0 ≤ M' := add_nonneg (mul_nonneg hK'0 d.height_pos.le)
    (mul_nonneg hK0 (mul_nonneg d.height_pos.le hL0))
  have hboundV (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) : |v z| ≤ M := by
    have hv := (hb z.1 hz.1 z.2).1
    change |θ z.2 * V z| ≤ K*d.height
    rw [abs_mul]
    exact mul_le_mul (hθbound z.2) hv (abs_nonneg _) hK0
  have hboundD (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) : |D z| ≤ M' := by
    have hv := (hb z.1 hz.1 z.2).1
    have hd := (hb z.1 hz.1 z.2).2
    change |deriv θ z.2 * V z + θ z.2 * Dt z| ≤ K'*d.height + K*(d.height*L)
    calc
      _ ≤ |deriv θ z.2| * |V z| + |θ z.2| * |Dt z| := by
        simpa only [abs_mul] using abs_add_le (deriv θ z.2 * V z) (θ z.2 * Dt z)
      _ ≤ K'*d.height + K*(d.height*L) := by
        apply add_le_add
        · exact mul_le_mul (hθ'bound z.2) hv (abs_nonneg _) hK'0
        · exact mul_le_mul (hθbound z.2) hd (abs_nonneg _) hK0
  have hQsub : Q ⊆ B ×ˢ univ := fun z hz => ⟨hz.1,mem_univ _⟩
  have hvc : ContinuousOn v Q := ((hθ.continuous.comp continuous_snd).continuousOn.mul (hVc.mono hQsub))
  have hdc : ContinuousOn D Q :=
    (((hθ.continuous_deriv (by norm_num)).comp continuous_snd).continuousOn.mul (hVc.mono hQsub)).add
      ((hθ.continuous.comp continuous_snd).continuousOn.mul (hDtc.mono hQsub))
  have hv2 : MemLp v 2 (volume.restrict Q) := MemLp.of_bound (hvc.aestronglyMeasurable hQmeas) M
    ((ae_restrict_mem hQmeas).mono fun z hz => by simpa only [Real.norm_eq_abs] using hboundV z hz)
  have hD2 : MemLp D 2 (volume.restrict Q) := MemLp.of_bound (hdc.aestronglyMeasurable hQmeas) M'
    ((ae_restrict_mem hQmeas).mono fun z hz => by simpa only [Real.norm_eq_abs] using hboundD z hz)
  have hslices : ∀ᵐ t ∂volume.restrict (Ioo a c), ∃ u : PParabolic.FunctionSpaces.W10pFunction B p.q,
      (fun x => v (x,t)) =ᵐ[volume.restrict B] u.toFun ∧
      (fun x => G (x,t)) =ᵐ[volume.restrict B] fun x => PParabolic.HilbertVec.ofVec (u.grad x) := by
    filter_upwards with t
    obtain ⟨W,hv,hg,_⟩ := hW t
    obtain ⟨u,hu,hdu⟩ := (θ t • W).property
    refine ⟨u,?_,?_⟩
    · have hs := Lp.coeFn_smul (θ t) W.val.fst
      filter_upwards [hs,hv,hu] with x hsx hvx hux
      change (θ t • W.val.fst : Lp ℝ p.q (volume.restrict B)) x = _ at hux
      rw [hsx,Pi.smul_apply,hvx,smul_eq_mul] at hux
      exact hux
    · have hs := Lp.coeFn_smul (θ t) W.val.snd
      filter_upwards [hs,hg,hdu] with x hsx hgx hux
      change (θ t • W.val.snd : Lp (PParabolic.HilbertVec n) p.q (volume.restrict B)) x = _ at hux
      rw [hsx,Pi.smul_apply,hgx] at hux
      exact hux
  have hts := PParabolic.Capacity.Internal.Necessity.cutoff_exists_interior_time_support a c hac θ hcθ hsθ V
  have hweak : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      (∫ z, v z * fderiv ℝ φ z (0,1) ∂volume.restrict Q) =
        -(∫ z, D z * φ z ∂volume.restrict Q) := by
    intro φ hφ hcφ hsφ
    simpa only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative] using Wiener.Necessity.continuous_source_time_parts B
      (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet a c hac V Dt hDtc hder θ hθ φ hφ hcφ hsφ hv2 hD2
  have hmixed := PParabolic.Equation.Internal.exists_ball_smooth_mixed_uniform_L2_time_approximation p (0 : PParabolic.Space n)
    d.radius d.radius_pos a c hac v G D M hM0
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hvp)
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hGp)
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hD2)
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      ((ae_restrict_mem hQmeas).mono fun z hz => hboundV z hz))
    (by rw [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero]; exact hslices)
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      (show ∃ aa cc : ℝ, a < aa ∧ aa < cc ∧ cc < c ∧
        ∀ᵐ z ∂volume.restrict Q, z.2 ∉ Icc aa cc → v z = 0 from
        let ⟨aa,cc,ha,hac',hc',ht⟩ := hts
        ⟨aa,cc,ha,hac',hc',Eventually.of_forall ht⟩))
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hvc)
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hweak)
  rw [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] at hmixed
  obtain ⟨aa,cc,vseq,haa',hacc,hcc,hreg,hvlim,hcoord,hgradlim,htimelim,hpositive,huniform⟩ := hmixed
  have hQU : Q ⊆ U := fun _ hz => ⟨hz.1,hba.trans hz.2.1⟩
  have hvsQ (j : ℕ) : tsupport (vseq j) ⊆ Q := by
    intro z hz
    have hs := (hreg j).2.2.1 hz
    exact ⟨hs.1,haa'.trans_le hs.2.1,lt_of_le_of_lt hs.2.2 hcc⟩
  let ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule U := fun j =>
    ⟨vseq j,(hreg j).1,(hreg j).2.1,(hvsQ j).trans hQU⟩
  have hvU : ContinuousOn (fun z : U => v z.val) (Subtype.val ⁻¹' d.compactSet) := by
    apply hvc.comp continuous_subtype_val.continuousOn
    intro z hz
    exact hKQ hz
  have huni := huniform d.compactSet d.isCompact hKQ
  have huniU : TendstoUniformlyOn (fun j (z : U) => (ψ j).val z.val)
      (fun z : U => v z.val) atTop (Subtype.val ⁻¹' d.compactSet) := by
    rw [Metric.tendstoUniformlyOn_iff] at huni ⊢
    intro η hη
    filter_upwards [huni η hη] with j hj z hz
    exact hj z.val hz
  refine ⟨hslice,hVc,hDtc,hder,H,hRaw,hEnergy,hprofile,hW,hvU,hD2,hGp,ψ,hvsQ,huniU,?_,?_,?_,?_,?_⟩
  · intro j
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative (hreg j).1 (hreg j).2.1 2 (volume.restrict Q)
  · intro j
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient (hreg j).1 (hreg j).2.1 p.q (volume.restrict Q)
  · change Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (vseq j) z-D z)
      2 (volume.restrict Q)) atTop (𝓝 0)
    simpa only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative] using htimelim
  · change Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (vseq j) z-G z)
      p.q (volume.restrict Q)) atTop (𝓝 0)
    exact hgradlim
  · exact hvlim
end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem tendsto_source_integral_of_uniform_on_set {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (K : Set α) (hK : MeasurableSet K)
    (hμ : μ K < ∞) (f : ℕ → α → ℝ) (g : α → ℝ)
    (hfi : ∀ j, Integrable (f j) (μ.restrict K))
    (hgi : Integrable g (μ.restrict K))
    (hconv : TendstoUniformlyOn f g atTop K) :
    Tendsto (fun j => ∫ x, f j x ∂μ.restrict K) atTop
      (𝓝 (∫ x, g x ∂μ.restrict K)) := by
  let ν := μ.restrict K
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hμ.ne
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ : ℝ := ε / (ν.real univ + 1)
  have hν : 0 ≤ ν.real univ := measureReal_nonneg
  have hδ : 0 < δ := div_pos hε (by linarith)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hconv) δ hδ] with j hj
  have hpoint : ∀ᵐ x ∂ν, ‖f j x-g x‖ ≤ δ := by
    filter_upwards [ae_restrict_mem hK] with x hx
    have h := hj x hx
    rw [Real.dist_eq] at h
    rw [Real.norm_eq_abs,abs_sub_comm]
    exact le_of_lt h
  have hi := norm_integral_le_of_norm_le_const (μ := ν) hpoint
  rw [integral_sub (hfi j) hgi] at hi
  rw [Real.dist_eq]
  calc
    |(∫ x, f j x ∂ν) - (∫ x, g x ∂ν)| =
        ‖(∫ x, f j x ∂ν) - (∫ x, g x ∂ν)‖ := by
          rw [Real.norm_eq_abs]
    _ ≤ δ * ν.real univ := hi
    _ < ε := by
      dsimp [δ]
      have hden : 0 < ν.real univ + 1 := by linarith
      have hrat : ν.real univ / (ν.real univ + 1) < 1 :=
        (div_lt_one hden).2 (by linarith)
      have : (ε / (ν.real univ + 1)) * ν.real univ =
          ε * (ν.real univ / (ν.real univ + 1)) := by ring
      rw [this]
      nlinarith
/-- Assuming the raw supersolution `hRaw`, continuity `hcont`, and uniform
test convergence `hconv` on the compact source, the Riesz pairing is represented
by a measure supported on that source and the test integrals converge to the
integral of `v`. -/
private theorem compactPotential_uniform_source_pairing {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G)
    (v : PParabolic.Capacity.continuation d → ℝ) (φ : ℕ → PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d))
    (hcont : ContinuousOn v (Subtype.val ⁻¹' d.compactSet))
    (hconv : TendstoUniformlyOn (fun j (z : PParabolic.Capacity.continuation d) => (φ j).val z.val) v
      atTop (Subtype.val ⁻¹' d.compactSet)) :
    ∃ μ : Measure (PParabolic.Capacity.continuation d),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      μ.support ⊆ {z : PParabolic.Capacity.continuation d | z.val ∈ d.compactSet} ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G φ)
          (volume.restrict (PParabolic.Capacity.continuation d)) ∧
        (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G φ z) =
          ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ) ∧
      Integrable v μ ∧
      Tendsto (fun j => ∫ z : PParabolic.Capacity.continuation d, (φ j).val z.val ∂μ)
        atTop (𝓝 (∫ z, v z ∂μ)) := by
  let U := PParabolic.Capacity.continuation d
  let K : Set U := Subtype.val ⁻¹' d.compactSet
  obtain ⟨μ,hμl,hμr,hsupp,hfin,hrep⟩ := compactPotential_riesz_original_gradient hn p hp d G hRaw
  let : IsLocallyFiniteMeasure μ := hμl
  have hKU : d.compactSet ⊆ U := by
    intro z hz
    exact ⟨(d.subset hz).1,(d.subset hz).2.1⟩
  let e : d.compactSet → U := fun z => ⟨z.val,hKU z.property⟩
  have he : Continuous e := by fun_prop
  have hrange : Set.range e = K := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro hz
      exact ⟨⟨z.val,hz⟩,Subtype.ext rfl⟩
  have hcompact : IsCompact K := by
    rw [← hrange]
    exact @isCompact_range d.compactSet U inferInstance inferInstance
      (isCompact_iff_compactSpace.mp d.isCompact) e he
  have hmeas : MeasurableSet K := hcompact.isClosed.measurableSet
  have hzero : μ Kᶜ = 0 := by
    apply le_antisymm
    · exact (measure_mono (compl_subset_compl.mpr hsupp)).trans_eq μ.measure_compl_support
    · exact zero_le
  have haek : ∀ᵐ z ∂μ, z ∈ K := by
    have hh := (measure_eq_zero_iff_ae_notMem).mp hzero
    filter_upwards [hh] with z hz
    exact not_not.mp hz
  have hrestrict : μ.restrict K = μ := Measure.restrict_eq_self_of_ae_mem haek
  have hv : Integrable v (μ.restrict K) := hcont.integrableOn_compact hcompact
  have hφ (j : ℕ) : Integrable (fun z : U => (φ j).val z.val) (μ.restrict K) :=
    (PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest μ (φ j)).restrict
  have hlim := tendsto_source_integral_of_uniform_on_set μ K hmeas hfin _ v hφ hv hconv
  rw [hrestrict] at hv hlim
  exact ⟨μ,hμl,hμr,hsupp,hrep,hv,hlim⟩


private theorem weak_pairing_tendsto_of_strong_tests {n : ℕ} (p : PParabolic.Exponent)
    (Q : Set (PParabolic.Space n × ℝ)) (P : PParabolic.Space n × ℝ → ℝ)
    (H L : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (D : PParabolic.Space n × ℝ → ℝ)
    (φ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hP : MemLp P 2 (volume.restrict Q))
    (hH : MemLp H p.q (volume.restrict Q))
    (hL : MemLp L p.q (volume.restrict Q))
    (hD : MemLp D 2 (volume.restrict Q))
    (ht : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j)) 2 (volume.restrict Q))
    (hg : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j)) p.q (volume.restrict Q))
    (htlim : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j)-D)
      2 (volume.restrict Q)) atTop (𝓝 0))
    (hglim : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j)-L)
      p.q (volume.restrict Q)) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j) z) atTop
      (𝓝 (∫ z in Q, -P z*D z + inner ℝ (PParabolic.Equation.pFlux p (H z)) (L z))) := by
  let μ := volume.restrict Q
  have hzero : Tendsto (fun _ : ℕ => eLpNorm (P-P) 2 μ) atTop (𝓝 0) := by
    simp only [sub_self,eLpNorm_zero]
    exact tendsto_const_nhds
  have htime := PParabolic.Analysis.Internal.EnergyDiagonal.tendsto_integral_mul_of_eLpNorm
    (fun _ : ℕ => hP) ht hP hD hzero htlim
  have hflux := PParabolic.Equation.Internal.memLp_pFlux p hH
  have hzeroG : Tendsto (fun _ : ℕ => eLpNorm
      (fun z => PParabolic.Equation.pFlux p (H z)-PParabolic.Equation.pFlux p (H z)) p.dual.q μ) atTop (𝓝 0) := by
    have hz : (fun z => PParabolic.Equation.pFlux p (H z)-PParabolic.Equation.pFlux p (H z)) =
        (0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) := by funext z; exact sub_self _
    rw [hz,eLpNorm_zero]
    exact tendsto_const_nhds
  have hspace := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_dual_inner_of_eLpNorm p hflux hL
    (Eventually.of_forall fun j => ⟨hflux,hg j⟩) hzeroG hglim
  have htimeInt (j : ℕ) : Integrable (fun z => -P z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j) z) μ :=
    by
      convert (hP.integrable_mul (ht j)).neg using 1
      funext z
      simp only [Pi.neg_apply,Pi.mul_apply,neg_mul]
  have hspaceInt (j : ℕ) : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j) z)) μ := PParabolic.Analysis.Internal.integrable_dual_inner p hflux (hg j)
  have htimeFinal : Integrable (fun z => -P z * D z) μ :=
    by
      convert (hP.integrable_mul hD).neg using 1
      funext z
      simp only [Pi.neg_apply,Pi.mul_apply,neg_mul]
  have hspaceFinal : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (L z)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hflux hL
  dsimp only [μ] at htimeInt hspaceInt htimeFinal hspaceFinal
  have hsum := htime.neg.add hspace
  have heq (j : ℕ) : (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j) z) =
      -(∫ z in Q, P z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j) z) +
        ∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j) z) := by
    change (∫ z in Q, -P z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j) z +
      inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j) z)) = _
    rw [integral_add (htimeInt j) (hspaceInt j)]
    simp only [neg_mul,integral_neg]
  have heqFinal : (∫ z in Q, -P z*D z + inner ℝ (PParabolic.Equation.pFlux p (H z)) (L z)) =
      -(∫ z in Q, P z*D z) + ∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (H z)) (L z) := by
    rw [integral_add htimeFinal hspaceFinal]
    simp only [neg_mul,integral_neg]
  simpa only [heq,heqFinal] using hsum

/-- Assuming the raw supersolution and energy hypotheses `hRaw` and `hEnergy`,
continuity and uniform convergence `hcont` and `hconv`, test support `hsupport`,
and the stated integrability and convergence hypotheses `hL`, `hD`, `ht`, `hg`,
`htlim`, and `hglim`, the Riesz and energy pairings have the same regularized
limit. -/
private theorem compactPotential_source_weak_pairing_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (Q : Set (PParabolic.Space n × ℝ)) (hQbounded : Bornology.IsBounded Q)
    (hQU : Q ⊆ PParabolic.Capacity.continuation d)
    (H L : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (D : PParabolic.Space n × ℝ → ℝ)
    (hRaw : PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) H)
    (hEnergy : Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict (PParabolic.Capacity.continuation d)))
    (v : PParabolic.Capacity.continuation d → ℝ) (φ : ℕ → PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d))
    (hcont : ContinuousOn v (Subtype.val ⁻¹' d.compactSet))
    (hconv : TendstoUniformlyOn (fun j (z : PParabolic.Capacity.continuation d) => (φ j).val z.val) v
      atTop (Subtype.val ⁻¹' d.compactSet))
    (hsupport : ∀ j, tsupport (φ j).val ⊆ Q)
    (hL : MemLp L p.q (volume.restrict Q)) (hD : MemLp D 2 (volume.restrict Q))
    (ht : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j).val) 2 (volume.restrict Q))
    (hg : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val) p.q (volume.restrict Q))
    (htlim : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j).val-D)
      2 (volume.restrict Q)) atTop (𝓝 0))
    (hglim : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val-L)
      p.q (volume.restrict Q)) atTop (𝓝 0)) :
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      μ.support ⊆ {z : U | z.val ∈ d.compactSet} ∧ Integrable v μ ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ z) = ∫ z : U, φ.val z.val ∂μ) ∧
      Tendsto (fun j => ∫ z : U, (φ j).val z.val ∂μ) atTop (𝓝 (∫ z, v z ∂μ)) ∧
      Tendsto (fun j => ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j).val z) atTop
        (𝓝 (∫ z in Q, -P z*D z + inner ℝ (PParabolic.Equation.pFlux p (H z)) (L z))) ∧
      (∫ z, v z ∂μ) = ∫ z in Q, -P z*D z + inner ℝ (PParabolic.Equation.pFlux p (H z)) (L z) := by
  let U := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQbounded.measure_lt_top.ne
  have hPmeas : AEStronglyMeasurable P (volume.restrict Q) :=
    hRaw.1.1.mono_measure (Measure.restrict_mono hQU le_rfl)
  have hP : MemLp P 2 (volume.restrict Q) := by
    apply MemLp.of_bound hPmeas d.height
    filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi).measurableSet |>.filter_mono
      (ae_mono (Measure.restrict_mono hQU le_rfl))] with z hz
    have hb := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).2.1 z hz
    change ‖P z‖ ≤ d.height
    rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
    exact hb.2
  have hHm : MemLp H p.q (volume.restrict U) := by
    apply (integrable_norm_rpow_iff hRaw.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hEnergy
  have hHQ := hHm.mono_measure (Measure.restrict_mono hQU le_rfl)
  obtain ⟨μ,hμl,hμr,hsupp,hrep,hvi,hsource⟩ :=
    compactPotential_uniform_source_pairing hn p hp d H hRaw v φ hcont hconv
  have henergy := weak_pairing_tendsto_of_strong_tests p Q P H L D
    (fun j => (φ j).val) hP hHQ hL hD ht hg htlim hglim
  have heq (j : ℕ) : (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j).val z) =
      ∫ z : U, (φ j).val z.val ∂μ := by
    calc
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j).val z :=
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun z hz => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p P H (φ j).val
            (fun hzφ => hz (hsupport j hzφ)))
      _ = ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j).val z :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun z hz => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p P H (φ j).val
            (fun hzφ => hz (hQU (hsupport j hzφ))))).symm
      _ = _ := (hrep (φ j)).2
  have hsource' : Tendsto (fun j => ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j).val z)
      atTop (𝓝 (∫ z : U, v z ∂μ)) := by
    simpa only [heq] using hsource
  have hidentity := tendsto_nhds_unique hsource' henergy
  exact ⟨μ,hμl,hμr,hsupp,hvi,fun φ => (hrep φ).2,hsource,henergy,hidentity⟩


end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- Symmetric double temporal convolution of the original compact potential is
an admissible zero-trace test, including the source and energy pairings. -/
private theorem compactPotential_symmetric_admissibility_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (ε : ℝ) (hε : 0 < ε) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκnonneg : ∀ t, 0 ≤ κ t) (hκmass : ∫ t, κ t = 1)
    (hκsupp : tsupport κ ⊆ Ioo (-ε) ε)
    (a c : ℝ) (hba : d.bottom < a) (hac : a < c)
    (hKQ : d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo a c) :
    let B := PParabolic.euclideanBall (n := n) d.radius
    let U := PParabolic.Capacity.continuation d
    let Q : Set (PParabolic.Space n × ℝ) := B ×ˢ Ioo a c
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * κ (z.2-t)
    let Dt : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * deriv κ (z.2-t)
    (∀ t ∈ Ioi d.bottom, (∀ j, t ≠ s j) → ContinuousOn (fun x => P (x,t)) B) ∧
    ContinuousOn V (B ×ˢ univ) ∧ ContinuousOn Dt (B ×ˢ univ) ∧
    (∀ x ∈ B, ∀ t : ℝ, HasDerivAt (fun t => V (x,t)) (Dt (x,t)) t) ∧
    ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (θ : ℝ → ℝ),
      PParabolic.IsWeakSupersolutionWith p U P H ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict U) ∧
      (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        MemLp w p.q (volume.restrict (Ioi d.bottom)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B] fun x => P (x,t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict B] fun x => H (x,t))) ∧
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ioo a c ∧
      (∀ z ∈ d.compactSet, θ z.2 = 1) ∧
      let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
      let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ t : ℝ,
        κ (z.2-t) • (∫ u : ℝ, κ (t-u) • EH (z.1,u))
      let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 • G0 z
      let D : PParabolic.Space n × ℝ → ℝ := fun z => deriv θ z.2 * V z + θ z.2 * Dt z
      (∀ t : ℝ, ∃ W : PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        ((W.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B] fun x => V (x,t)) ∧
        ((W.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict B] fun x => G0 (x,t)) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn B (fun x => V (x,t)) (fun x i => (G0 (x,t)) i)) ∧
      MemLp D 2 (volume.restrict Q) ∧ MemLp G p.q (volume.restrict Q) ∧
      ∃ ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule U,
        (∀ j, tsupport (ψ j).val ⊆ Q) ∧
        TendstoUniformlyOn (fun j (z : U) => (ψ j).val z.val)
          (fun z : U => V z.val) atTop (Subtype.val ⁻¹' d.compactSet) ∧
        (∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val) 2 (volume.restrict Q)) ∧
        (∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val) p.q (volume.restrict Q)) ∧
        Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val - D)
          2 (volume.restrict Q)) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val - G)
          p.q (volume.restrict Q)) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun z => (ψ j).val z - θ z.2 * V z)
          p.q (volume.restrict Q)) atTop (𝓝 0) ∧
        ∃! μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
          μ.support ⊆ {z : U | z.val ∈ d.compactSet} ∧
          Integrable (fun z : U => V z.val) μ ∧
          (∀ χ : PParabolic.Analysis.smoothTestSubmodule U,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H χ.val) (volume.restrict U) ∧
            (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H χ.val z) = ∫ z : U, χ.val z.val ∂μ) ∧
          Tendsto (fun j => ∫ z : U, (ψ j).val z.val ∂μ) atTop
            (𝓝 (∫ z : U, V z.val ∂μ)) ∧
          Tendsto (fun j => ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (ψ j).val z) atTop
            (𝓝 (∫ z in Q, -P z * D z + inner ℝ (PParabolic.Equation.pFlux p (H z)) (G z))) ∧
          (∫ z : U, V z.val ∂μ) =
            ∫ z in Q, -P z * D z + inner ℝ (PParabolic.Equation.pFlux p (H z)) (G z) := by
  classical
  dsimp only
  let B := PParabolic.euclideanBall (n := n) d.radius
  let U := PParabolic.Capacity.continuation d
  let Q : Set (PParabolic.Space n × ℝ) := B ×ˢ Ioo a c
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
    (∫ u : ℝ, E (z.1,u) * κ (t-u)) * κ (z.2-t)
  let Dt : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
    (∫ u : ℝ, E (z.1,u) * κ (t-u)) * deriv κ (z.2-t)
  let S : Set ℝ := Prod.snd '' d.compactSet
  have hScompact : IsCompact S := d.isCompact.image continuous_snd
  have hSQ : S ⊆ Ioo a c := by
    rintro t ⟨z,hz,rfl⟩
    exact (hKQ hz).2
  obtain ⟨θ,hθ,hcθ,hsθ,_hθbounds,hθnear⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hScompact isOpen_Ioo hSQ
  have hθone : ∀ z ∈ d.compactSet, θ z.2 = 1 := by
    intro z hz
    exact subset_of_mem_nhdsSet hθnear ⟨z,hz,rfl⟩
  have hQbounded : Bornology.IsBounded Q := (PParabolic.Analysis.isBounded_euclideanBall d.radius).prod (Metric.isBounded_Ioo _ _)
  have hQU : Q ⊆ U := fun _ hz => ⟨hz.1,hba.trans hz.2.1⟩
  have happ := PParabolic.Capacity.Internal.Necessity.compactPotential_symmetric_smooth_approximation hn p hp d N x0 r s T hr hst hK
    ε hε κ hκ hcκ hκnonneg hκmass hκsupp a c hba hac hKQ θ hθ hcθ hsθ
  dsimp only at happ
  obtain ⟨hslice,hVc,hDtc,hder,H,hRaw,hEnergy,hprofile,hW,hvcont,hD,hG,ψ,hSupp,hUni,hDt,hDx,hDconv,hGconv,hVconv⟩ := happ
  let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
  let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ t : ℝ,
    κ (z.2-t) • (∫ u : ℝ, κ (t-u) • EH (z.1,u))
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 • G0 z
  let D : PParabolic.Space n × ℝ → ℝ := fun z => deriv θ z.2 * V z + θ z.2 * Dt z
  have hpair := compactPotential_source_weak_pairing_limit hn p hp d Q hQbounded hQU
    H G D hRaw hEnergy (fun z : U => θ z.val.2 * V z.val) ψ
    hvcont hUni hSupp hG hD hDt hDx hDconv hGconv
  obtain ⟨μ,hμl,hμr,hμsupp,hvint,hμrep,hμlim,hElim,hEeq⟩ := hpair
  have hzero : μ (Subtype.val ⁻¹' d.compactSet : Set U)ᶜ = 0 := by
    apply le_antisymm
    · exact (measure_mono (compl_subset_compl.mpr hμsupp)).trans_eq μ.measure_compl_support
    · exact zero_le
  have haek : ∀ᵐ z ∂μ, z.val ∈ d.compactSet := by
    have hh := (measure_eq_zero_iff_ae_notMem).mp hzero
    filter_upwards [hh] with z hz
    exact not_not.mp hz
  have hcut : (fun z : U => θ z.val.2 * V z.val) =ᵐ[μ] (fun z : U => V z.val) := by
    filter_upwards [haek] with z hz
    rw [hθone z.val hz,one_mul]
  have hVint : Integrable (fun z : U => V z.val) μ := hvint.congr hcut
  have hIntegral : (∫ z : U, θ z.val.2 * V z.val ∂μ) = ∫ z : U, V z.val ∂μ := integral_congr_ae hcut
  have hUniV : TendstoUniformlyOn (fun j (z : U) => (ψ j).val z.val)
      (fun z : U => V z.val) atTop (Subtype.val ⁻¹' d.compactSet) := by
    rw [Metric.tendstoUniformlyOn_iff] at hUni ⊢
    intro η hη
    filter_upwards [hUni η hη] with j hj z hz
    simpa only [hθone z.val hz,one_mul] using hj z hz
  have hUopen : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  obtain ⟨hi,_ν,_hνl,_hνr,_hνrep⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := hRaw) hUopen)
  refine ⟨hslice,hVc,hDtc,hder,H,θ,hRaw,hEnergy,hprofile,hθ,hcθ,hsθ,hθone,hW,hD,hG,ψ,hSupp,hUniV,
    hDt,hDx,hDconv,hGconv,hVconv,μ,⟨hμl,hμr,hμsupp,hVint,?_,?_,hElim,?_⟩,?_⟩
  · intro χ
    exact ⟨hi χ,hμrep χ⟩
  · change Tendsto (fun j => ∫ z : U, (ψ j).val z.val ∂μ) atTop
      (𝓝 (∫ z : U, V z.val ∂μ))
    rw [← hIntegral]
    exact hμlim
  · change (∫ z : U, V z.val ∂μ) =
      ∫ z in Q, -P z * D z + inner ℝ (PParabolic.Equation.pFlux p (H z)) (G z)
    rw [← hIntegral]
    exact hEeq
  · intro ν hν
    obtain ⟨ρ,_hρ,huniq⟩ := PParabolic.existsUnique_rieszMeasure p U hUopen P (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hRaw))
    have hμeq : μ = ρ := huniq μ ⟨hμl,hμr,H,hRaw.1.hasCoherentSpatialGradient,
      fun χ => ⟨hi χ,hμrep χ⟩⟩
    have hνeq : ν = ρ := huniq ν ⟨hν.1,hν.2.1,H,hRaw.1.hasCoherentSpatialGradient,
      hν.2.2.2.2.1⟩
    exact hνeq.trans hμeq.symm
end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem compactPotential_choose_interior_bottom
    {n : ℕ} (d : PParabolic.CapacityDatum n) (c : ℝ) (hbc : d.bottom < c)
    (hKQ : d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom c) :
    ∃ a : ℝ, d.bottom < a ∧ a < c ∧
      d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo a c := by
  let S : Set ℝ := Prod.snd '' d.compactSet
  have hSc : IsCompact S := d.isCompact.image continuous_snd
  have hSQ : S ⊆ Ioo d.bottom c := by
    rintro t ⟨z,hz,rfl⟩
    exact (hKQ hz).2
  by_cases hne : S.Nonempty
  · obtain ⟨lo,hlo,hmin⟩ := hSc.exists_isMinOn hne continuous_id.continuousOn
    have hloQ := hSQ hlo
    let a := (d.bottom+lo)/2
    have ha : d.bottom < a := by dsimp [a]; linarith [hloQ.1]
    have hac : a < c := by dsimp [a]; linarith [hloQ.1,hloQ.2]
    refine ⟨a,ha,hac,?_⟩
    intro z hz
    have hzQ := hKQ hz
    have hlow := hmin (show z.2 ∈ S from ⟨z,hz,rfl⟩)
    change lo ≤ z.2 at hlow
    exact ⟨hzQ.1,by dsimp [a]; linarith [hloQ.1],hzQ.2.2⟩
  · let a := (d.bottom+c)/2
    have ha : d.bottom < a := by dsimp [a]; linarith
    have hac : a < c := by dsimp [a]; linarith
    refine ⟨a,ha,hac,?_⟩
    intro z hz
    exact (hne ⟨z.2,z,hz,rfl⟩).elim

private theorem compactPotential_symmetric_admissibility_source_original
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (ε : ℝ) (hε : 0 < ε) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκnonneg : ∀ t, 0 ≤ κ t) (hκmass : ∫ t, κ t = 1)
    (hκsupp : tsupport κ ⊆ Ioo (-ε) ε)
    (c : ℝ) (hbc : d.bottom < c)
    (hKQ : d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom c) :
    (∀ j, ∀ z ∈ (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Ioc (s j) (T j)),
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z = (d.height : EReal)) ∧
    ∃ a : ℝ, d.bottom < a ∧ a < c ∧
      d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo a c ∧
    let B := PParabolic.euclideanBall (n := n) d.radius
    let U := PParabolic.Capacity.continuation d
    let Q : Set (PParabolic.Space n × ℝ) := B ×ˢ Ioo a c
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * κ (z.2-t)
    let Dt : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * deriv κ (z.2-t)
    (∀ t ∈ Ioi d.bottom, (∀ j, t ≠ s j) → ContinuousOn (fun x => P (x,t)) B) ∧
    ContinuousOn V (B ×ˢ univ) ∧ ContinuousOn Dt (B ×ˢ univ) ∧
    (∀ x ∈ B, ∀ t : ℝ, HasDerivAt (fun t => V (x,t)) (Dt (x,t)) t) ∧
    ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (θ : ℝ → ℝ),
      PParabolic.IsWeakSupersolutionWith p U P H ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict U) ∧
      (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        MemLp w p.q (volume.restrict (Ioi d.bottom)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B] fun x => P (x,t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict B] fun x => H (x,t))) ∧
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ioo a c ∧
      (∀ z ∈ d.compactSet, θ z.2 = 1) ∧
      let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
      let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ t : ℝ,
        κ (z.2-t) • (∫ u : ℝ, κ (t-u) • EH (z.1,u))
      let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 • G0 z
      let D : PParabolic.Space n × ℝ → ℝ := fun z => deriv θ z.2 * V z + θ z.2 * Dt z
      (∀ t : ℝ, ∃ W : PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        ((W.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B] fun x => V (x,t)) ∧
        ((W.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict B] fun x => G0 (x,t)) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn B (fun x => V (x,t)) (fun x i => (G0 (x,t)) i)) ∧
      MemLp D 2 (volume.restrict Q) ∧ MemLp G p.q (volume.restrict Q) ∧
      ∃ ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule U,
        (∀ j, tsupport (ψ j).val ⊆ Q) ∧
        TendstoUniformlyOn (fun j (z : U) => (ψ j).val z.val)
          (fun z : U => V z.val) atTop (Subtype.val ⁻¹' d.compactSet) ∧
        (∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val) 2 (volume.restrict Q)) ∧
        (∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val) p.q (volume.restrict Q)) ∧
        Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val - D)
          2 (volume.restrict Q)) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val - G)
          p.q (volume.restrict Q)) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun z => (ψ j).val z - θ z.2 * V z)
          p.q (volume.restrict Q)) atTop (𝓝 0) ∧
        ∃! μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
          μ.support ⊆ {z : U | z.val ∈ d.compactSet} ∧
          Integrable (fun z : U => V z.val) μ ∧
          (∀ χ : PParabolic.Analysis.smoothTestSubmodule U,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H χ.val) (volume.restrict U) ∧
            (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H χ.val z) = ∫ z : U, χ.val z.val ∂μ) ∧
          Tendsto (fun j => ∫ z : U, (ψ j).val z.val ∂μ) atTop
            (𝓝 (∫ z : U, V z.val ∂μ)) ∧
          Tendsto (fun j => ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (ψ j).val z) atTop
            (𝓝 (∫ z in Q, -P z * D z + inner ℝ (PParabolic.Equation.pFlux p (H z)) (G z))) ∧
          (∫ z : U, V z.val ∂μ) =
            ∫ z in Q, -P z * D z + inner ℝ (PParabolic.Equation.pFlux p (H z)) (G z) := by
  refine ⟨(PParabolic.Capacity.Internal.Necessity.finite_cube_union_contact_tube_terminal_mass hn p (Or.inr hp) d N x0 r s T hr hst hK).2.2.1, ?_⟩
  obtain ⟨a,ha,hac,hKa⟩ := compactPotential_choose_interior_bottom d c hbc hKQ
  exact ⟨a,ha,hac,hKa,
    compactPotential_symmetric_admissibility_source hn p hp d N x0 r s T hr hst hK
      ε hε κ hκ hcκ hκnonneg hκmass hκsupp a c ha hac hKa⟩
end Wiener.Necessity
end
