/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import Mathlib.Analysis.Calculus.Deriv.Prod
public import PParabolic.Analysis.Euclidean
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.BackgroundSubcriticalMoment
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.BackgroundHighExponentGN
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.BackgroundSubcriticalMoment
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.BackgroundHighExponentGN
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.TestFunctions.SmoothTest
public import PParabolic.Equation.Operator.Euler.Equation
public import PParabolic.Boundary.Necessity.ExcessSignProfiles
public import PParabolic.Comparison.DifferenceEnergy.SourcePairing
public import PParabolic.Regularity.Degenerate.ReplacementFlux.SpatialCutoff
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.SmoothSobolevMultiplier
public import PParabolic.Comparison.DifferenceEnergy.MixedFlux
public import PParabolic.Comparison.DifferenceEnergy.SourcePrimitive
public import PParabolic.Comparison.DifferenceEnergy.SourceL2Averages
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
public import PParabolic.Equation.Weak.Renormalized.RawAverages
public import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
public import PParabolic.Equation.Weak.TruncatedEnergy
public import PParabolic.Equation.Weak.SignedTruncationSource
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import PParabolic.Equation.Weak.Renormalized.MixedResidual
public import PParabolic.Equation.Weak.WeakMinLimit
public import PParabolic.Comparison.DifferenceEnergy.SourceLpAverages
public import PParabolic.FunctionSpaces.TimeDependent.DistributionalPrimitive
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergy
public import PParabolic.Equation.Weak.Trace.ProductTest
public import PParabolic.Equation.Operator.Euler.FluxCalculus
public import PParabolic.Boundary.Necessity.DifferenceSmoothing.LevelMeasure
public import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
public import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
public import PParabolic.FunctionSpaces.Analysis.SmoothApproximation.RadialCutoffs
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Localization
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClosure
public import PParabolic.Equation.Weak.Basic.Profiles
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceTruncation
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceLinear
public import PParabolic.Equation.Weak.AveragedResidual.FluxLimit
public import PParabolic.Equation.Operator.Euler.FluxPairing
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.OriginalSourceResidual
public import PParabolic.Equation.Operator.FluxLpContinuity
public import PParabolic.Existence.LocalEnergy.Weak.AveragedResidual.ZeroTraceSlices
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Necessity.DifferenceEnergy.RawProfiles
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.TestApproximation
public import PParabolic.Equation.Weak.Basic.Definitions
import Mathlib.Tactic
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.ShiftedTestApproximation
public import PParabolic.Equation.Weak.AveragedResidual.BackwardFlux
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.AuxiliaryFixedWidthResidual
public import PParabolic.Equation.Weak.AveragedResidual.FixedWidthResidual
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.OriginalFixedWidthResidual
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.AuxiliarySmoothing
public import PParabolic.Equation.Weak.AveragedResidual.LimitAssembly
import PParabolic.Existence.LocalEnergy.Weak.AveragedResidual.MajorantSpatialTests
public import PParabolic.Equation.Weak.AveragedResidual.PairingLimits
public import PParabolic.Obstacle.LocalEnergy.Weak.AveragedResidual.BoundedSourceResidual
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.AveragedResidual
end Wiener.LocalEnergy.Weak.AveragedResidual
namespace Wiener.Necessity
end Wiener.Necessity



public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Wiener.Necessity

/-- The global sign ramp is in the same Lp class as the original difference,
even when the spatial measure is infinite. -/
private theorem sourceSignProfile_memLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {q : ℝ≥0∞} {w : α → ℝ} (hw : MemLp w q μ)
    (j : ℕ) : MemLp (fun y => PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (w y)) q μ := by
  obtain ⟨L,hL⟩ := PParabolic.Boundary.Internal.Necessity.sourceSignProfile_lipschitz j
  apply MemLp.of_le (hw.const_mul (L : ℝ))
  · exact hL.continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => by
      have hzero : PParabolic.Boundary.Internal.Necessity.sourceSignProfile j 0 = 0 :=
        PParabolic.Boundary.Internal.Necessity.sourceSignProfile_zero j le_rfl
      have hd := hL.dist_le_mul (w y) 0
      rw [hzero, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero] at hd
      simpa [Real.norm_eq_abs, norm_mul, abs_of_nonneg L.property] using hd

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Wiener.Necessity

private theorem sourceSignProfile_memLp_global {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {q : ℝ≥0∞} {w : α → ℝ} (hw : MemLp w q μ)
    (j : ℕ) : MemLp (fun y => PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (w y)) q μ := by
  obtain ⟨L,hL⟩ := PParabolic.Boundary.Internal.Necessity.sourceSignProfile_lipschitz j
  apply MemLp.of_le (hw.const_mul (L : ℝ))
  · exact hL.continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => by
      have hzero : PParabolic.Boundary.Internal.Necessity.sourceSignProfile j 0 = 0 := PParabolic.Boundary.Internal.Necessity.sourceSignProfile_zero j le_rfl
      have hd := hL.dist_le_mul (w y) 0
      rw [hzero, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero] at hd
      simpa [Real.norm_eq_abs, norm_mul, abs_of_nonneg L.property] using hd

/-- Quantitative global spatial-cutoff error for a dual flux and a scalar
zero-normalized test. No finite-volume assumption is used. -/
private theorem inner_cutoff_error_integral_bound
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure α) (p : PParabolic.Exponent)
    {F : α → E} (hF : MemLp F p.dual.q μ)
    {h : α → ℝ} (hh : MemLp h p.q μ)
    {g : α → E} (hg : AEStronglyMeasurable g μ)
    (C R : ℝ) (hC : 0 ≤ C) (hR : 0 < R)
    (hgrad : ∀ y, ‖g y‖ ≤ C/R) :
    Integrable (fun y => inner ℝ (F y) (h y • g y)) μ ∧
    |∫ y, inner ℝ (F y) (h y • g y) ∂μ| ≤
      (C/R) * ∫ y, ‖F y‖ * |h y| ∂μ := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hbase : Integrable (fun y => ‖F y‖ * |h y|) μ := by
    exact hF.norm.integrable_mul hh.norm
  have hnonneg : 0 ≤ C/R := div_nonneg hC hR.le
  have hmeas : AEStronglyMeasurable
      (fun y => inner ℝ (F y) (h y • g y)) μ :=
    hF.aestronglyMeasurable.inner (hh.aestronglyMeasurable.smul hg)
  have hbound (y : α) :
      ‖inner ℝ (F y) (h y • g y)‖ ≤ (C/R) * (‖F y‖ * |h y|) := by
    calc
      _ ≤ ‖F y‖ * ‖h y • g y‖ := norm_inner_le_norm _ _
      _ = ‖F y‖ * (|h y| * ‖g y‖) := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖F y‖ * (|h y| * (C/R)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hgrad y) (abs_nonneg _)) (norm_nonneg _)
      _ = (C/R) * (‖F y‖ * |h y|) := by ring
  have hpair : Integrable (fun y => inner ℝ (F y) (h y • g y)) μ :=
    (hbase.const_mul (C/R)).mono' hmeas (ae_of_all μ hbound)
  refine ⟨hpair, ?_⟩
  calc
    _ ≤ ∫ y, ‖inner ℝ (F y) (h y • g y)‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (fun y => inner ℝ (F y) (h y • g y)))
    _ ≤ ∫ y, (C/R) * (‖F y‖ * |h y|) ∂μ :=
      integral_mono_ae hpair.norm (hbase.const_mul (C/R)) (ae_of_all μ hbound)
    _ = (C/R) * ∫ y, ‖F y‖ * |h y| ∂μ := integral_const_mul _ _

/-- The cutoff error of the *original* mixed flux and the global source sign
ramp is controlled by C/R. The two potentials occur only through their one
difference; no separate equation is assumed. -/
private theorem whole_space_mixed_sign_cutoff_error_bound
    {n : ℕ} (p : PParabolic.Exponent) {b T : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ)
    (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ b T u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ b T v Gv)
    (j : ℕ) (chi : PParabolic.Space n → ℝ)
    (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (C R : ℝ) (hC : 0 ≤ C) (hR : 0 < R)
    (hgrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖ ≤ C/R) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T
    Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
      (PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (u y-v y) • PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1)) μ ∧
    |∫ y, inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
      (PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (u y-v y) • PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1) ∂μ| ≤
      (C/R) * ∫ y, ‖PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)‖ *
        |PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (u y-v y)| ∂μ := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T
  have hflux : MemLp (fun y => PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
      p.dual.q μ :=
    (PParabolic.Equation.Internal.memLp_pFlux p hu.gradient_memLp).sub (PParabolic.Equation.Internal.memLp_pFlux p hv.gradient_memLp)
  have hw : MemLp (fun y => u y-v y) p.q μ :=
    hu.value_memLp.sub hv.value_memLp
  have hsign := sourceSignProfile_memLp_global hw j
  have hg : AEStronglyMeasurable
      (fun y : PParabolic.Space n × ℝ => PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1) μ :=
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
      (hchi.of_le (by simp) : ContDiff ℝ 1 chi)).comp continuous_fst).aestronglyMeasurable
  exact inner_cutoff_error_integral_bound μ p hflux hsign hg C R hC hR
    (fun y => hgrad y.1)

/-- Smooth spatial cutoffs on expanding balls give zero flux error for the
source sign ramp in the one original mixed difference. -/
private theorem exists_whole_space_mixed_sign_cutoff_error_tendsto_zero
    {n : ℕ} (p : PParabolic.Exponent) {b T : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ)
    (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ b T u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ b T v Gv)
    (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ chi : ℕ → PParabolic.Space n → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (chi k) ∧ HasCompactSupport (chi k) ∧
        (∀ x, 0 ≤ chi k x ∧ chi k x ≤ 1) ∧
        (∀ x ∈ PParabolic.euclideanBall (2*((k:ℝ)+1)), chi k x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (chi k) x‖ ≤ C/((k:ℝ)+1))) ∧
      (∀ x, ∀ᶠ k in atTop, chi k x = 1) ∧
      Tendsto (fun k => ∫ y, inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
        (PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (u y-v y) • PParabolic.FunctionSpaces.smoothSpatialGradient (chi k) y.1)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T)
        atTop (𝓝 0) := by
  classical
  obtain ⟨C,hC,hcut⟩ := PParabolic.Regularity.Internal.Necessity.exists_flux_spatial_cutoff_constant
  have hR (k : ℕ) : 0 < (k:ℝ)+1 := by positivity
  let chi : ℕ → PParabolic.Space n → ℝ := fun k => Classical.choose (hcut n ((k:ℝ)+1) (hR k))
  have hchi (k : ℕ) := Classical.choose_spec (hcut n ((k:ℝ)+1) (hR k))
  refine ⟨C,hC,chi,fun k => ⟨(hchi k).1,(hchi k).2.1,
    (hchi k).2.2.2.1,(hchi k).2.2.2.2.1,(hchi k).2.2.2.2.2⟩,?_,?_⟩
  · intro x
    obtain ⟨N,hN⟩ := exists_nat_gt (PParabolic.spatialLength x)
    apply Filter.eventually_atTop.mpr
    refine ⟨N, ?_⟩
    intro k hk
    apply (hchi k).2.2.2.2.1
    change PParabolic.spatialLength x < 2*((k:ℝ)+1)
    have hkr : (N:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    linarith
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T
  let B := ∫ y, ‖PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)‖ *
    |PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (u y-v y)| ∂μ
  have hbound (k : ℕ) :
      |∫ y, inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
        (PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (u y-v y) • PParabolic.FunctionSpaces.smoothSpatialGradient (chi k) y.1) ∂μ| ≤
        (C/((k:ℝ)+1))*B := by
    exact (whole_space_mixed_sign_cutoff_error_bound p u v Gu Gv hu hv j (chi k)
      (hchi k).1 C ((k:ℝ)+1) hC.le (hR k) (hchi k).2.2.2.2.2).2
  have ht : Tendsto (fun k : ℕ => (C/((k:ℝ)+1))*B) atTop (𝓝 0) := by
    have h := (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_tendsto_zero.const_mul C).mul_const B
    convert h using 1
    · funext k
      dsimp [PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon]
      ring
    · simp
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · exact fun _ => norm_nonneg _
  · intro k
    simpa only [Real.norm_eq_abs] using hbound k

/-- The sign cutoff of the original nonnegative forcing is bounded by its
extended whole-space mass, even when that mass is infinite. -/
private theorem whole_space_mixed_sign_cutoff_source_le_mass
    {n : ℕ} {b T : ℝ} (u v f : PParabolic.Space n × ℝ → ℝ)
    (hf0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (Set.univ : Set (PParabolic.Space n)) b T, 0 ≤ f y)
    (j : ℕ) (chi : PParabolic.Space n → ℝ)
    (hchi : ∀ x, 0 ≤ chi x ∧ chi x ≤ 1) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T
    (∫⁻ y, ENNReal.ofReal
      (f y * chi y.1 * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (u y-v y)) ∂μ) ≤
      ∫⁻ y, ENNReal.ofReal (f y) ∂μ := by
  apply lintegral_mono_ae
  filter_upwards [hf0] with y hy
  apply ENNReal.ofReal_le_ofReal
  have hs := PParabolic.Boundary.Internal.Necessity.sourceSignProfile_bounds j (u y-v y)
  have hc := hchi y.1
  calc
    f y * chi y.1 * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (u y-v y) ≤
      f y * chi y.1 * 1 :=
        mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hy hc.1)
    _ = f y * chi y.1 := by ring
    _ ≤ f y * 1 := mul_le_mul_of_nonneg_left hc.2 hy
    _ = f y := mul_one _

/-- Fatou passes the cutoff source term to the genuine extended global
integral; eventual equality of each spatial cutoff handles infinite mass. -/
private theorem sign_source_mass_le_liminf_cutoff
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f w : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hw : AEStronglyMeasurable w μ)
    (j : ℕ) (chi : ℕ → α → ℝ)
    (hchi : ∀ k, AEStronglyMeasurable (chi k) μ)
    (heventually : ∀ y, ∀ᶠ k in atTop, chi k y = 1) :
    (∫⁻ y, ENNReal.ofReal (f y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (w y)) ∂μ) ≤
      liminf (fun k => ∫⁻ y,
        ENNReal.ofReal (f y * chi k y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (w y)) ∂μ) atTop := by
  have hsign : AEStronglyMeasurable (fun y => PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (w y)) μ :=
    (PParabolic.Boundary.Internal.Necessity.sourceSignProfile_lipschitz j).choose_spec.continuous.comp_aestronglyMeasurable hw
  have hmeas (k : ℕ) : AEMeasurable
      (fun y => ENNReal.ofReal (f y * chi k y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (w y))) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((hf.mul (hchi k)).mul hsign).aemeasurable)
  have hpoint (y : α) :
      liminf (fun k => ENNReal.ofReal
        (f y * chi k y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (w y))) atTop =
        ENNReal.ofReal (f y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (w y)) := by
    have ht : Tendsto (fun k => ENNReal.ofReal
        (f y * chi k y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (w y))) atTop
        (𝓝 (ENNReal.ofReal (f y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (w y)))) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [heventually y] with k hk
      simp only [hk, mul_one]
    exact ht.liminf_eq
  calc
    _ = ∫⁻ y, liminf (fun k => ENNReal.ofReal
        (f y * chi k y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (w y))) atTop ∂μ := by
      apply lintegral_congr_ae
      exact ae_of_all μ (fun y => (hpoint y).symm)
    _ ≤ _ := lintegral_liminf_le' hmeas

/-- The Fatou passage for the source of the original whole-space pair. -/
private theorem whole_space_mixed_sign_source_fatou
    {n : ℕ} (p : PParabolic.Exponent) {b T : ℝ}
    (u v f : PParabolic.Space n × ℝ → ℝ)
    (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ b T u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ b T v Gv)
    (hf : MemLp f ∞ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T))
    (j : ℕ) (chi : ℕ → PParabolic.Space n → ℝ)
    (hchi : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (chi k))
    (heventually : ∀ x, ∀ᶠ k in atTop, chi k x = 1) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T
    (∫⁻ y, ENNReal.ofReal
      (f y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (u y-v y)) ∂μ) ≤
      liminf (fun k => ∫⁻ y, ENNReal.ofReal
        (f y * chi k y.1 * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (u y-v y)) ∂μ) atTop := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T
  have hw : AEStronglyMeasurable (fun y => u y-v y) μ :=
    (hu.value_memLp.sub hv.value_memLp).aestronglyMeasurable
  have hchit (k : ℕ) : AEStronglyMeasurable
      (fun y : PParabolic.Space n × ℝ => chi k y.1) μ :=
    ((hchi k).continuous.comp continuous_fst).aestronglyMeasurable
  exact sign_source_mass_le_liminf_cutoff μ hf.aestronglyMeasurable hw j
    (fun k y => chi k y.1) hchit (fun y => heventually y.1)

/-- Both cutoff limits for the original mixed difference: the flux error
vanishes and the extended source term passes through spatial exhaustion. -/
private theorem exists_whole_space_mixed_sign_cutoff_limits
    {n : ℕ} (p : PParabolic.Exponent) {b T : ℝ}
    (u v f : PParabolic.Space n × ℝ → ℝ)
    (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ b T u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ b T v Gv)
    (hf : MemLp f ∞ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T))
    (hf0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T, 0 ≤ f y)
    (j : ℕ) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T
    let M := ∫⁻ y, ENNReal.ofReal (f y) ∂μ
    ∃ C : ℝ, 0 < C ∧ ∃ chi : ℕ → PParabolic.Space n → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (chi k) ∧ HasCompactSupport (chi k) ∧
        (∀ x, 0 ≤ chi k x ∧ chi k x ≤ 1) ∧
        (∀ x ∈ PParabolic.euclideanBall (2*((k:ℝ)+1)), chi k x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (chi k) x‖ ≤ C/((k:ℝ)+1))) ∧
      (∀ x, ∀ᶠ k in atTop, chi k x = 1) ∧
      Tendsto (fun k => ∫ y, inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
        (PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (u y-v y) • PParabolic.FunctionSpaces.smoothSpatialGradient (chi k) y.1) ∂μ)
        atTop (𝓝 0) ∧
      (∫⁻ y, ENNReal.ofReal (f y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (u y-v y)) ∂μ) ≤
        liminf (fun k => ∫⁻ y, ENNReal.ofReal
          (f y * chi k y.1 * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (u y-v y)) ∂μ) atTop ∧
      liminf (fun k => ∫⁻ y, ENNReal.ofReal
          (f y * chi k y.1 * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (u y-v y)) ∂μ) atTop ≤ M := by
  obtain ⟨C,hC,chi,hchi,heventually,hflux⟩ :=
    exists_whole_space_mixed_sign_cutoff_error_tendsto_zero p u v Gu Gv hu hv j
  refine ⟨C,hC,chi,hchi,heventually,hflux,?_,?_⟩
  · exact whole_space_mixed_sign_source_fatou p u v f Gu Gv hu hv hf j chi
      (fun k => (hchi k).1) heventually
  · have hb (k : ℕ) := whole_space_mixed_sign_cutoff_source_le_mass
      u v f hf0 j (chi k) (hchi k).2.2.1
    have hlim := Filter.liminf_le_liminf (f := atTop) (Eventually.of_forall hb)
    simpa only [liminf_const] using hlim

end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.AveragedResidual
variable {n : ℕ}

/-- The original mixed equation, including its original forcing, survives actual
forward time averaging on an arbitrary spatial domain. -/
private theorem mixed_forced_forwardAverage_identity {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c h : ℝ} {V H : PParabolic.Space n × ℝ → ℝ} {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hV : MemLp V p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c))
    (hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c))
    (hH : MemLp H p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c))
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a c),
      (∫ y, -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) =
      ∫ y, H y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a (c-h))) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V
    let f := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => F y i)
    let s := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c H
    Integrable (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2 *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y) μ ∧
    (∀ i, Integrable (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f i (y.1,t)) y.2 *
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) μ) ∧
    Integrable (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => s (y.1,t)) y.2 * φ.val y) μ ∧
    (∫ y, (∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f i (y.1,t)) y.2 *
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) -
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y ∂μ) =
    ∫ y, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => s (y.1,t)) y.2 * φ.val y ∂μ := by
  let μx := volume.restrict D
  let μ := μx.prod (volume : Measure ℝ)
  let ν := volume.restrict (Ioc 0 h)
  let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V
  let f := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => F y i)
  let s := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c H
  let q := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
  let Q := fun i : Fin n => fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i
  have hv : MemLp v p.q μ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hV
  have hf : ∀ i, MemLp (f i) p.dual.q μ := fun i =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hF.eval_piLp i)
  have hs : MemLp s p.dual.q μ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp H hH
  have hq : MemLp q p.dual.q μ := by
    have hq₀ := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q
      (volume.prod volume)
    dsimp only [μ, μx]
    rw [Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) D]
    exact hq₀.restrict _
  have hQ : ∀ i, MemLp (Q i) p.q μ := by
    intro i
    have hQ₀ := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q
      (volume.prod volume)).eval_piLp i
    dsimp only [μ, μx]
    rw [Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) D]
    exact hQ₀.restrict _
  have hφ : MemLp φ.val p.q μ := by
    have hm := φ.property.1.continuous.memLp_of_hasCompactSupport
      (μ := volume.prod volume) (p := p.q) φ.property.2.1
    dsimp only [μ, μx]
    rw [Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) D]
    exact hm.restrict _
  have hT := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardAverage_pairing_fubini μx p p.dual p.holder_conjugate.symm h v q hv hq
  have hS := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardAverage_pairing_fubini μx p.dual p p.holder_conjugate h
    (f i) (Q i) (hf i) (hQ i)
  have hA := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardAverage_pairing_fubini μx p.dual p p.holder_conjugate h s φ.val hs hφ
  let R : ℝ → ℝ := fun r =>
    (∑ i, ∫ y, f i (y.1,y.2+r)*Q i y ∂μ) -
      ∫ y, v (y.1,y.2+r)*q y ∂μ
  have hReq : R =ᵐ[ν] fun r => ∫ y, s (y.1,y.2+r)*φ.val y ∂μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    let ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a c) :=
      ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translatedTest_mem φ hr.1.le hr.2⟩
    have hti : Integrable (fun y => v y*q (y.1,y.2-r)) μ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integrable μx p p.dual p.holder_conjugate.symm r v q hv hq
    have hsi : ∀ i, Integrable (fun y => f i y*Q i (y.1,y.2-r)) μ := fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integrable μx p.dual p p.holder_conjugate r (f i) (Q i) (hf i) (hQ i)
    have heq : R r = ∫ y, (fun y => -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y + inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y)) y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c := by
      dsimp only [R]
      have hs (i : Fin n) : (∫ y, f i (y.1,y.2+r)*Q i y ∂μ) =
          ∫ y, f i y*Q i (y.1,y.2-r) ∂μ :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integral_eq μx p.dual p p.holder_conjugate r
          (f i) (Q i) (hf i) (hQ i)
      simp_rw [hs]
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integral_eq μx p p.dual p.holder_conjugate.symm r v q hv hq]
      rw [← integral_finsetSum Finset.univ (fun i _ => hsi i), ← integral_sub
        (integrable_finsetSum Finset.univ (fun i _ => hsi i)) hti]
      rw [show (∫ y, (fun y => -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y + inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y)) y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) =
        ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c ((fun y => -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y + inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y))) y ∂μ by
          simpa only [mul_one, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, μ, μx] using PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_pairing_eq (μ := μx)
            ((fun y => -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y + inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y))) (fun _ => 1)]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y.2 ∈ Ioo a c
      · simp only [v, f, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, mem_prod, mem_univ, true_and, hy,
          indicator_of_mem]
        change _ = -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ) y +
          inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ) y)
        rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.testTimeDerivative_translateTest r φ.property.1,
          PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.testSpatialGradient_translateTest r φ.property.1, PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial]
        dsimp only [Q, q]
        simp_rw [mul_comm (F y _)]
        ring
      · have hny : y ∉ univ ×ˢ Ioo a c := fun hmem => hy hmem.2
        simp only [v, f, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, indicator_of_notMem hny, zero_mul,
          Finset.sum_const_zero, sub_zero]
    rw [heq, hequation ψ]
    change (∫ y, H y * ψ.val y ∂μx.prod (volume.restrict (Ioo a c))) = _
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_pairing_eq (μ := μx) H ψ.val,
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integral_eq μx p.dual p p.holder_conjugate r s φ.val hs hφ]
    apply integral_congr_ae
    filter_upwards with y
    change s y * PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ.val y = _
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest_apply]
  refine ⟨hT.2.1, fun i => (hS i).2.1, hA.2.1, ?_⟩
  rw [integral_sub (integrable_finsetSum Finset.univ (fun i _ => (hS i).2.1)) hT.2.1,
    integral_finsetSum Finset.univ (fun i _ => (hS i).2.1)]
  simp_rw [(hS _).2.2]
  rw [hT.2.2, ← Finset.mul_sum, ← integral_finsetSum Finset.univ (fun i _ => (hS i).1),
    ← mul_sub, ← integral_sub (integrable_finsetSum Finset.univ (fun i _ => (hS i).1)) hT.1,
    hA.2.2]
  exact congrArg (fun z : ℝ => h⁻¹*z) (integral_congr_ae hReq)

/-- The exact finite-difference equation has the same original forcing after
averaging; no equation for either potential is split off. -/
private theorem mixed_forced_forwardDifferenceQuotient_identity
    {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {a c h : ℝ}
    {V H : PParabolic.Space n × ℝ → ℝ} {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hV : MemLp V p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c))
    (hV2 : MemLp V 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c))
    (hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c))
    (hH : MemLp H p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c))
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a c),
      (∫ y, -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) =
      ∫ y, H y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c)
    (hh : 0 < h) (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a (c-h))) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V)
    let A := fun i : Fin n => fun y : PParabolic.Space n × ℝ =>
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun z => F z i) (y.1,t)) y.2
    let B := fun y : PParabolic.Space n × ℝ =>
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c H (y.1,t)) y.2
    Integrable (fun y => Q y * φ.val y) μ ∧
    (∀ i, Integrable (fun y => A i y * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) μ) ∧
    Integrable (fun y => B y * φ.val y) μ ∧
    (∫ y, Q y * φ.val y + ∑ i, A i y * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i ∂μ) =
      ∫ y, B y * φ.val y ∂μ := by
  obtain ⟨hti,hsi,hhi,heq⟩ :=
    mixed_forced_forwardAverage_identity hV hF hH hequation φ
  obtain ⟨hqi,hquot⟩ := PParabolic.Comparison.Internal.LocalEnergy.Weak.AveragedResidual.integral_mixed_forwardDifferenceQuotient_test
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hV) (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hV2) hh φ
  refine ⟨hqi,hsi,hhi,?_⟩
  rw [integral_add hqi (integrable_finsetSum Finset.univ (fun i _ => hsi i)),hquot]
  rw [integral_sub (integrable_finsetSum Finset.univ (fun i _ => hsi i)) hti] at heq
  linarith only [heq]

end Wiener.LocalEnergy.Weak.AveragedResidual

namespace Wiener.LocalEnergy.Weak.Testing

/-- A compact nonnegative spatial Sobolev test preserves the exact original
mixed residual identity. The forcing coefficient is retained through the
nonnegative smooth approximation. -/
private theorem mixed_residual_eq_of_spatial_distribution
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {a c : ℝ}
    (hD : IsOpen D) {Q H : PParabolic.Space n × ℝ → ℝ}
    {F : Fin n → PParabolic.Space n × ℝ → ℝ}
    (hQ : MemLp Q 2 ((volume.restrict D).prod volume))
    (hH : MemLp H 2 ((volume.restrict D).prod volume))
    (hF : ∀ i, MemLp (F i) p.dual.q ((volume.restrict D).prod volume))
    (hres : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a c),
      (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
      (∫ y, Q y * (φ : PParabolic.Space n × ℝ → ℝ) y +
        ∑ i, F i y * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) y i
        ∂(volume.restrict D).prod volume) =
      ∫ y, H y * (φ : PParabolic.Space n × ℝ → ℝ) y
        ∂(volume.restrict D).prod volume)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKΩ : K ⊆ PParabolic.spaceTimeCylinder D a c)
    (f : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsupp : Function.support f ⊆ K) (hf : MemLp f 2 volume)
    (hg : MemLp g p.q volume) (hf0 : ∀ᵐ y ∂volume, 0 ≤ f y)
    (hweak : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g) :
    Integrable (fun y => Q y * f y) ((volume.restrict D).prod volume) ∧
    Integrable (fun y => H y * f y) ((volume.restrict D).prod volume) ∧
    (∀ i, Integrable (fun y => F i y * g y i)
      ((volume.restrict D).prod volume)) ∧
    (∫ y, Q y * f y + ∑ i, F i y * g y i
      ∂(volume.restrict D).prod volume) =
    ∫ y, H y * f y ∂(volume.restrict D).prod volume := by
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  have hμ : μ ≤ (volume : Measure (PParabolic.Space n × ℝ)) := by
    change (volume.restrict D).prod volume ≤ volume.prod volume
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have hfr : MemLp f 2 μ := hf.mono_measure hμ
  have hgr : MemLp g p.q μ := hg.mono_measure hμ
  have hQi : Integrable (fun y => Q y * f y) μ := hQ.integrable_mul hfr
  have hHi : Integrable (fun y => H y * f y) μ := hH.integrable_mul hfr
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hFi (i : Fin n) : Integrable (fun y => F i y * g y i) μ :=
    (hF i).integrable_mul (hgr.eval_piLp i)
  obtain ⟨ψ, hψ, hsψ, hval, hgrad⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.nonnegativeSpatialL2LpDensity_of_ae_nonneg p (PParabolic.spaceTimeCylinder D a c) K f g
      (hD.prod isOpen_Ioo) hK hKΩ hsupp hf hg hf0 hweak
  have hψm (j : ℕ) : MemLp (ψ j) 2 μ :=
    ((hψ j).1.continuous.memLp_of_hasCompactSupport (hψ j).2.1).mono_measure hμ
  have hdψm (j : ℕ) : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j)) p.q μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient (hψ j).1 (hψ j).2.1 p.q volume).mono_measure hμ
  have hvalt : Tendsto (fun j => eLpNorm (fun y => ψ j y-f y) 2 μ)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hval
      (fun _ => zero_le) (fun j => eLpNorm_mono_measure _ hμ)
  have hgradt (i : Fin n) : Tendsto (fun j => eLpNorm
      (fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y i-g y i) p.q μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgrad
      (fun _ => zero_le)
    intro j
    apply (eLpNorm_mono (((hdψm j).sub hgr).eval_piLp i).aestronglyMeasurable
      (fun y => PiLp.norm_apply_le
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y-g y) i)).trans
      (eLpNorm_mono_measure _ hμ)
  have hQt := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed
    hQ hfr hψm hvalt
  have hHt := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed
    hH hfr hψm hvalt
  have hFt (i : Fin n) := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed
    (hF i) (hgr.eval_piLp i) (fun j => (hdψm j).eval_piLp i) (hgradt i)
  have hFsum := tendsto_finsetSum Finset.univ (fun i _ => hFt i)
  have hleft : Tendsto (fun j =>
      (∫ y, Q y * ψ j y ∂μ) + ∑ i, ∫ y, F i y * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y i ∂μ)
      atTop (𝓝 ((∫ y, Q y * f y ∂μ) + ∑ i, ∫ y, F i y * g y i ∂μ)) :=
    hQt.add hFsum
  have hright : Tendsto (fun j => ∫ y, H y * ψ j y ∂μ) atTop
      (𝓝 (∫ y, H y * f y ∂μ)) := hHt
  have heq (j : ℕ) :
      (∫ y, Q y * ψ j y + ∑ i, F i y * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y i ∂μ) =
        (∫ y, Q y * ψ j y ∂μ) +
          ∑ i, ∫ y, F i y * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y i ∂μ := by
    have hQj : Integrable (fun y => Q y * ψ j y) μ := hQ.integrable_mul (hψm j)
    have hFj (i : Fin n) : Integrable
        (fun y => F i y * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y i) μ :=
      (hF i).integrable_mul ((hdψm j).eval_piLp i)
    rw [integral_add hQj (integrable_finsetSum Finset.univ (fun i _ => hFj i)),
      integral_finsetSum Finset.univ (fun i _ => hFj i)]
  have hresj : ∀ᶠ j : ℕ in atTop,
      (∫ y, Q y * ψ j y ∂μ) +
        ∑ i, ∫ y, F i y * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y i ∂μ =
      ∫ y, H y * ψ j y ∂μ := by
    filter_upwards [hsψ] with j hsupportj
    rw [← heq j]
    exact hres ⟨ψ j, (hψ j).1, (hψ j).2.1, hsupportj⟩
      ((hψ j).2.2)
  have hleft' : Tendsto (fun j => ∫ y, H y * ψ j y ∂μ) atTop
      (𝓝 ((∫ y, Q y * f y ∂μ) + ∑ i, ∫ y, F i y * g y i ∂μ)) :=
    Filter.Tendsto.congr' hresj hleft
  have hlimit := tendsto_nhds_unique hleft' hright
  have hmain :
      (∫ y, Q y * f y ∂μ) + ∑ i, ∫ y, F i y * g y i ∂μ =
        ∫ y, H y * f y ∂μ := by
    exact hlimit
  have hsumEq :
      (∫ y, Q y * f y + ∑ i, F i y * g y i ∂μ) =
        (∫ y, Q y * f y ∂μ) + ∑ i, ∫ y, F i y * g y i ∂μ := by
    rw [integral_add hQi (integrable_finsetSum Finset.univ (fun i _ => hFi i)),
      integral_finsetSum Finset.univ (fun i _ => hFi i)]
  exact ⟨hQi, hHi, hFi, hsumEq.trans hmain⟩

end Wiener.LocalEnergy.Weak.Testing

namespace Wiener.LocalEnergy.Weak.Renormalized

/-- Global original spatial energy produces the actual averaged raw energy
on the whole-space cylinder. No lateral boundary or compact support is used. -/
private theorem whole_space_averaged_raw_energy {n : ℕ} {p : PParabolic.Exponent}
    {a c h : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c V G) (hh : 0 < h) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.spaceTimeCylinder univ a (c-h))
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a c V) (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a c G) := by
  have hv : MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a c V) p.q volume := by
    have hm := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict univ) p
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hE.value_memLp) hh
    rw [Measure.volume_eq_prod]
    simpa only [Measure.restrict_univ, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue] using! hm
  have hg : MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a c G) p.q volume := by
    apply MemLp.of_eval_piLp
    intro i
    have hm := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict univ) p
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hE.gradient_memLp.eval_piLp i)) hh
    rw [Measure.volume_eq_prod]
    simpa only [Measure.restrict_univ, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient, PParabolic.HilbertVec.ofVec, PiLp.toLp_apply] using! hm
  refine ⟨hv.aestronglyMeasurable.restrict,hg.aestronglyMeasurable.restrict,?_⟩
  intro D _hD hcD d e _hde _hslab
  have hbD := hcD.isBounded.subset subset_closure
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hbD ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hE) (subset_univ D) (Subset.refl _))) hh d e

/-- The literal capped signed test of the actual forward average has its
physical gradient and all global memberships needed by mixed density. -/
private theorem whole_space_averaged_signed_test_data {n : ℕ} {p : PParabolic.Exponent}
    {a c h : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c V G) (hh : 0 < h)
    (ζ : PParabolic.Space n × ℝ → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hcζ : HasCompactSupport ζ) (hsζ : tsupport ζ ⊆ PParabolic.spaceTimeCylinder univ a (c-h))
    {k : ℝ} (hk : 0 < k) :
    let W := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a c V
    let A := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a c G
    let z := fun y => ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y)
    let g := fun y => ζ y • (if |W y| < k then A y else 0) +
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y
    MemLp z 2 volume ∧ MemLp g p.q volume ∧
      Function.support z ⊆ tsupport ζ ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient z g := by
  let W := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a c V
  let A := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a c G
  have hraw := whole_space_averaged_raw_energy hE hh
  have htest := (hraw.signedTruncation hk).smooth_mul ζ hζ hcζ
  let z := fun y => ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y)
  let g := fun y => ζ y • (if |W y| < k then A y else 0) +
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y
  have hzs : Function.support z ⊆ tsupport ζ := by
    intro y hy
    exact subset_tsupport ζ (left_ne_zero_of_mul hy)
  have hgs : Function.support g ⊆ tsupport ζ := by
    intro y hy
    by_contra hnot
    have hd : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y = 0 := by
      apply PiLp.ext
      intro i
      change fderiv ℝ ζ y (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
      rw [fderiv_of_notMem_tsupport ℝ hnot,zero_apply]
    have hz := image_eq_zero_of_notMem_tsupport hnot
    exact hy (by simp only [g,hz,zero_smul,hd,smul_zero,add_zero])
  have hzm : MemLp z 2 volume := by
    apply MemLp.of_le ((hζ.continuous.memLp_of_hasCompactSupport hcζ :
      MemLp ζ 2 volume).norm.const_mul k)
    · exact hζ.continuous.aestronglyMeasurable.mul
        ((PParabolic.Equation.Internal.LocalEnergy.Weak.signedTruncation_lipschitz k).continuous.comp_aestronglyMeasurable
          (by
            have hm := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict univ) p
              (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hE.value_memLp) hh
            rw [Measure.volume_eq_prod]
            simpa only [Measure.restrict_univ,W,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue] using! hm.aestronglyMeasurable))
    · filter_upwards with y
      rw [Real.norm_eq_abs,abs_mul]
      have hs : |PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y)| ≤ k := by
        rw [abs_le]
        exact ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩
      calc
        _ ≤ |ζ y| * k := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
        _ = ‖k * ‖ζ y‖‖ := by simp only [Real.norm_eq_abs,abs_mul,abs_of_pos hk,abs_abs]; ring
  have hgm : MemLp g p.q volume := by
    have hW : MemLp W p.q volume := by
      have hm := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict univ) p
        (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hE.value_memLp) hh
      rw [Measure.volume_eq_prod]
      simpa only [Measure.restrict_univ,W,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue] using! hm
    have hA : MemLp A p.q volume := by
      apply MemLp.of_eval_piLp
      intro i
      have hm := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict univ) p
        (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hE.gradient_memLp.eval_piLp i)) hh
      rw [Measure.volume_eq_prod]
      simpa only [Measure.restrict_univ,A,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient,PParabolic.HilbertVec.ofVec,PiLp.toLp_apply] using! hm
    have hmask : MemLp (fun y => if |W y| < k then A y else 0) p.q volume := by
      have hmaskMeas : NullMeasurableSet {y | |W y| < k} volume :=
        nullMeasurableSet_lt hW.aestronglyMeasurable.norm.aemeasurable aemeasurable_const
      apply (hA.indicator hmaskMeas).ae_eq
      exact Eventually.of_forall fun y => by simp [Set.indicator_apply]
    have hzeta : MemLp ζ ∞ volume := hζ.continuous.memLp_of_hasCompactSupport hcζ
    have hgradzeta : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ) ∞ volume :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hζ hcζ ∞ volume
    have hzero : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k 0 = 0 := by
      simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation,min_eq_left hk.le,max_eq_right (neg_nonpos.mpr hk.le)]
    have hcap := (PParabolic.Equation.Internal.LocalEnergy.Weak.signedTruncation_lipschitz k).comp_memLp hzero hW
    exact (hzeta.smul hmask).add (hcap.smul hgradzeta)
  exact ⟨hzm,hgm,hzs,htest.compact_spatialDistribution
    (isOpen_univ.prod isOpen_Ioo) hcζ hsζ hzs hgs hzm hgm⟩

end Wiener.LocalEnergy.Weak.Renormalized

namespace Wiener.LocalEnergy.Weak.AveragedResidual

/-- The one original mixed forced equation is tested with the actual capped
forward average and a compact cutoff on R^n. The test's weak gradient,
nonnegativity and density are all constructed from the original energy. -/
private theorem whole_space_mixed_forced_signed_steklov_test {n : ℕ} {p : PParabolic.Exponent}
    {a c h : ℝ} {V H : PParabolic.Space n × ℝ → ℝ}
    {G F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c V G)
    (hV2 : MemLp V 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (hH : MemLp H p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (hH2 : MemLp H 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (M : ℝ) (hbounded : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ V y ∧ V y ≤ M)
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder univ a c),
      (∫ y, -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) =
      ∫ y, H y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c)
    (hh : 0 < h) (ζ : PParabolic.Space n × ℝ → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcζ : HasCompactSupport ζ)
    (hsζ : tsupport ζ ⊆ PParabolic.spaceTimeCylinder univ a (c-h)) (hζ0 : ∀ y, 0 ≤ ζ y)
    {k : ℝ} (hk : 0 < k) :
    let W := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a c V
    let A := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a c G
    let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V)
    let B := fun y : PParabolic.Space n × ℝ =>
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c H (y.1,t)) y.2
    let C := fun i : Fin n => fun y : PParabolic.Space n × ℝ =>
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun z => F z i) (y.1,t)) y.2
    let z := fun y => ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y)
    let g := fun y => ζ y • (if |W y| < k then A y else 0) +
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y
    (z =ᵐ[volume] fun y => ζ y * min (W y) k) ∧
    Integrable (fun y => Q y * z y) volume ∧
    Integrable (fun y => B y * z y) volume ∧
    (∀ i, Integrable (fun y => C i y * g y i) volume) ∧
    (∫ y, Q y * z y + ∑ i, C i y * g y i) = ∫ y, B y * z y := by
  let W := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a c V
  let A := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a c G
  let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V)
  let B := fun y : PParabolic.Space n × ℝ =>
    PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c H (y.1,t)) y.2
  let C := fun i : Fin n => fun y : PParabolic.Space n × ℝ =>
    PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun z => F z i) (y.1,t)) y.2
  let z := fun y => ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y)
  let g := fun y => ζ y • (if |W y| < k then A y else 0) +
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y
  have hW : MemLp W p.q ((volume.restrict (univ : Set (PParabolic.Space n))).prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage _ p (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hE.value_memLp) hh
  have hrange : ∀ᵐ y ∂volume, 0 ≤ W y ∧ W y ≤ max 1 M := by
    have hs := PParabolic.Comparison.Internal.source_average_range p univ a c V hE.value_memLp M hbounded hh
    have hj := PParabolic.Comparison.Internal.ae_product_range_of_sections (volume.restrict univ) volume hW.aestronglyMeasurable
      (ae_of_all _ hs.2)
    simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using! hj
  have hzeq : z =ᵐ[volume] fun y => ζ y * min (W y) k := by
    filter_upwards [hrange] with y hy
    dsimp only [z,PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation]
    rw [max_eq_right ((neg_nonpos.mpr hk.le).trans (le_min hy.1 hk.le))]
  obtain ⟨hzm,hgm,hzs,hweak⟩ :=
    Renormalized.whole_space_averaged_signed_test_data hE hh ζ hζ hcζ hsζ hk
  have hz0 : ∀ᵐ y ∂volume, 0 ≤ z y := by
    filter_upwards [hrange] with y hy
    exact mul_nonneg (hζ0 y)
      (le_max_of_le_right (le_min hy.1 hk.le))
  have hQ : MemLp Q 2 ((volume.restrict (univ : Set (PParabolic.Space n))).prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hV2) h
  have hB : MemLp B 2 ((volume.restrict (univ : Set (PParabolic.Space n))).prod volume) :=
    PParabolic.Comparison.Internal.memLp_two_raw_average _ (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp H hH2) hh
  have hC (i : Fin n) : MemLp (C i) p.dual.q
      ((volume.restrict (univ : Set (PParabolic.Space n))).prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage _ p.dual
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hF.eval_piLp i)) hh
  have heq := Testing.mixed_residual_eq_of_spatial_distribution p isOpen_univ hQ hB hC
    (fun φ _ => (mixed_forced_forwardDifferenceQuotient_identity
      hE.value_memLp hV2 hF hH hequation hh φ).2.2.2)
    (tsupport ζ) hcζ hsζ z g hzs hzm hgm hz0 hweak
  refine ⟨hzeq,?_⟩
  simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using! heq

end Wiener.LocalEnergy.Weak.AveragedResidual

namespace Wiener.LocalEnergy.Weak.AveragedResidual

private theorem mixed_compact_integral_eq_full {n : ℕ} {D : Set (PParabolic.Space n)} {a c : ℝ}
    (V : PParabolic.Space n × ℝ → ℝ) (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a c)) :
    (∫ y, -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y + inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) =
    ∫ y, -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y + inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y)
      ∂volume.prod volume := by
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hnφ : y ∉ tsupport φ.val := fun hm => hy (φ.property.2.2 hm)
  have hd := fderiv_of_notMem_tsupport ℝ hnφ
  have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y = 0 := by
    apply PiLp.ext
    intro i
    simp only [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,hd,zero_apply,PParabolic.HilbertVec.ofVec,PiLp.toLp_apply,PiLp.zero_apply]
  simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,hd,zero_apply,mul_zero,hg,inner_zero_right,add_zero]

private theorem source_compact_integral_eq_full {n : ℕ} {D : Set (PParabolic.Space n)} {a c : ℝ}
    (H : PParabolic.Space n × ℝ → ℝ) (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a c)) :
    (∫ y, H y * φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) =
      ∫ y, H y * φ.val y ∂volume.prod volume := by
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport (fun hm => hy (φ.property.2.2 hm)),mul_zero]

private theorem supported_spatial_integral_to_global {n : ℕ} {U : Set (PParabolic.Space n)}
    {f : PParabolic.Space n × ℝ → ℝ}
    (hi : Integrable f ((volume.restrict U).prod volume))
    (hs : Function.support f ⊆ U ×ˢ univ) :
    Integrable f volume ∧ (∫ y, f y ∂(volume.restrict U).prod volume) = ∫ y, f y := by
  have hm : (volume.restrict U).prod (volume : Measure ℝ) =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict (U ×ˢ univ) := by
    rw [Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) U,
      ← Measure.volume_eq_prod]
  rw [hm] at hi ⊢
  refine ⟨(integrableOn_iff_integrable_of_support_subset hs).mp hi,?_⟩
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  by_contra hf
  exact hy (hs hf)

/-- Compact cutoff cap testing needs bounded forcing only. Its Holder classes
are produced on a bounded region containing the test, with no boundary trace
assumption on the original fields and no finite total forcing mass. -/
private theorem whole_space_mixed_forced_signed_steklov_test_bounded_source {n : ℕ} {p : PParabolic.Exponent}
    {a c h : ℝ} {V H : PParabolic.Space n × ℝ → ℝ} {G F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c V G)
    (hV2 : MemLp V 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (hH : MemLp H (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (M : ℝ) (hbounded : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ V y ∧ V y ≤ M)
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder univ a c),
      (∫ y, -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y + inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) = ∫ y, H y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c)
    (hh : 0 < h) (ζ : PParabolic.Space n × ℝ → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcζ : HasCompactSupport ζ)
    (hsζ : tsupport ζ ⊆ PParabolic.spaceTimeCylinder univ a (c-h)) (hζ0 : ∀ y, 0 ≤ ζ y)
    {k : ℝ} (hk : 0 < k) :
    let W := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a c V
    let A := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a c G
    let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V)
    let B := fun y : PParabolic.Space n × ℝ =>
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c H (y.1,t)) y.2
    let C := fun i : Fin n => fun y : PParabolic.Space n × ℝ =>
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun z => F z i) (y.1,t)) y.2
    let z := fun y => ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y)
    let g := fun y => ζ y • (if |W y| < k then A y else 0) +
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y
    (z =ᵐ[volume] fun y => ζ y * min (W y) k) ∧
    Integrable (fun y => Q y * z y) volume ∧ Integrable (fun y => B y * z y) volume ∧
    (∀ i, Integrable (fun y => C i y * g y i) volume) ∧
    (∫ y, Q y * z y + ∑ i, C i y * g y i) = ∫ y, B y * z y := by
  let W := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a c V
  let A := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a c G
  let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V)
  let B := fun y : PParabolic.Space n × ℝ =>
    PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c H (y.1,t)) y.2
  let C := fun i : Fin n => fun y : PParabolic.Space n × ℝ =>
    PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun z => F z i) (y.1,t)) y.2
  let z := fun y => ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y)
  let g := fun y => ζ y • (if |W y| < k then A y else 0) +
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y
  obtain ⟨U,hU,hKU,_hUD,hcU⟩ := exists_open_between_and_isCompact_closure
    (hcζ.image continuous_fst) isOpen_univ (subset_univ _)
  have hbU := hcU.isBounded.subset subset_closure
  have hsU : tsupport ζ ⊆ PParabolic.spaceTimeCylinder U a (c-h) := fun y hy =>
    ⟨hKU (mem_image_of_mem Prod.fst hy),(hsζ hy).2⟩
  have hle := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ U) (Subset.refl (Ioo a c))
  have hVU := hE.value_memLp.mono_measure hle
  have hV2U := hV2.mono_measure hle
  have hFU := hF.mono_measure hle
  have hHU := hH.mono_measure hle
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hbU.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict U).prod (volume.restrict (Ioo a c))))
  have hHUdual : MemLp H p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) :=
    MemLp.of_bound hHU.aestronglyMeasurable _ (ae_le_lpNorm_exponent_top hHU)
  have hHU2 : MemLp H 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) :=
    MemLp.of_bound hHU.aestronglyMeasurable _ (ae_le_lpNorm_exponent_top hHU)
  have heqU (ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder U a c)) :
      (∫ y, -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y + inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) = ∫ y, H y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c := by
    let ψg : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder univ a c) :=
      ⟨ψ.val,ψ.property.1,ψ.property.2.1,fun y hy => ⟨mem_univ _,(ψ.property.2.2 hy).2⟩⟩
    rw [mixed_compact_integral_eq_full V F ψ,source_compact_integral_eq_full H ψ]
    exact (mixed_compact_integral_eq_full V F ψg).symm.trans
      ((hequation ψg).trans (source_compact_integral_eq_full H ψg))
  obtain ⟨hzm,hgm,hzs,hweak⟩ :=
    Renormalized.whole_space_averaged_signed_test_data hE hh ζ hζ hcζ hsζ hk
  have hW : MemLp W p.q ((volume.restrict (univ : Set (PParabolic.Space n))).prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage _ p (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hE.value_memLp) hh
  have hrange : ∀ᵐ y ∂volume, 0 ≤ W y ∧ W y ≤ max 1 M := by
    have hs := PParabolic.Comparison.Internal.source_average_range p univ a c V hE.value_memLp M hbounded hh
    have hj := PParabolic.Comparison.Internal.ae_product_range_of_sections (volume.restrict univ) volume hW.aestronglyMeasurable (ae_of_all _ hs.2)
    simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using! hj
  have hzeq : z =ᵐ[volume] fun y => ζ y * min (W y) k := by
    filter_upwards [hrange] with y hy
    dsimp only [z,PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation]
    rw [max_eq_right ((neg_nonpos.mpr hk.le).trans (le_min hy.1 hk.le))]
  have hz0 : ∀ᵐ y ∂volume, 0 ≤ z y := by
    filter_upwards [hrange] with y hy
    exact mul_nonneg (hζ0 y) (le_max_of_le_right (le_min hy.1 hk.le))
  have hQ : MemLp Q 2 ((volume.restrict U).prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hV2U) h
  have hB : MemLp B 2 ((volume.restrict U).prod volume) :=
    PParabolic.Comparison.Internal.memLp_two_raw_average _ (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp H hHU2) hh
  have hC (i : Fin n) : MemLp (C i) p.dual.q ((volume.restrict U).prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage _ p.dual (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hFU.eval_piLp i)) hh
  obtain ⟨hQz,hBz,hCz,heq⟩ := Testing.mixed_residual_eq_of_spatial_distribution p hU hQ hB hC
    (fun φ _ => (mixed_forced_forwardDifferenceQuotient_identity hVU hV2U hFU hHUdual heqU hh φ).2.2.2)
    (tsupport ζ) hcζ hsU z g hzs hzm hgm hz0 hweak
  have hgs : Function.support g ⊆ tsupport ζ := by
    intro y hy
    by_contra hnζ
    have hd : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y = 0 := by
      apply PiLp.ext
      intro i
      change fderiv ℝ ζ y (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
      rw [fderiv_of_notMem_tsupport ℝ hnζ,zero_apply]
    exact hy (by simp only [g,image_eq_zero_of_notMem_tsupport hnζ,zero_smul,hd,smul_zero,add_zero])
  have hzsU : Function.support z ⊆ U ×ˢ univ := fun y hy =>
    ⟨(hsU (hzs hy)).1,mem_univ _⟩
  obtain ⟨hQglobal,hQint⟩ := supported_spatial_integral_to_global hQz (fun y hy =>
    hzsU (right_ne_zero_of_mul hy))
  obtain ⟨hBglobal,hBint⟩ := supported_spatial_integral_to_global hBz (fun y hy =>
    hzsU (right_ne_zero_of_mul hy))
  have hCglobal (i : Fin n) := supported_spatial_integral_to_global (hCz i) (by
    intro y hy
    have hg0 : g y ≠ 0 := by
      intro hz
      apply hy
      change C i y * g y i = 0
      rw [hz,PiLp.zero_apply,mul_zero]
    exact ⟨(hsU (hgs hg0)).1,mem_univ _⟩)
  refine ⟨hzeq,hQglobal,hBglobal,fun i => (hCglobal i).1,?_⟩
  rw [integral_add hQglobal (integrable_finsetSum Finset.univ (fun i _ => (hCglobal i).1)),
    integral_finsetSum Finset.univ (fun i _ => (hCglobal i).1),← hQint,← hBint]
  simp_rw [← (hCglobal _).2]
  rw [integral_add hQz (integrable_finsetSum Finset.univ (fun i _ => hCz i)),
    integral_finsetSum Finset.univ (fun i _ => hCz i)] at heq
  exact heq

end Wiener.LocalEnergy.Weak.AveragedResidual

namespace Wiener.Necessity

/-- Finite extended forcing mass and the source's boundedness produce every
finite Holder class, even on R^n. No finite-volume premise is used. -/
private theorem bounded_finite_source_memLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f (⊤ : ℝ≥0∞) μ)
    (hf0 : ∀ᵐ y ∂μ, 0 ≤ f y)
    (hfin : (∫⁻ y, ENNReal.ofReal (f y) ∂μ) ≠ (⊤ : ℝ≥0∞)) (p : PParabolic.Exponent) :
    MemLp f p.q μ := by
  have hi := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_of_nonneg_lintegral_ne_top hf.aestronglyMeasurable hf0 hfin
  let B := max 1 (lpNorm f (⊤ : ℝ≥0∞) μ)
  have hp0 : 0 ≤ p.val-1 := sub_nonneg.mpr p.one_lt.le
  have hpow : Integrable (fun y => ‖f y‖^p.val) μ := by
    apply (hi.const_mul (B^(p.val-1))).mono'
      ((Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hf.aestronglyMeasurable.norm)
    filter_upwards [ae_le_lpNorm_exponent_top hf,hf0] with y hy hy0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc
      _ = ‖f y‖ * ‖f y‖^(p.val-1) := by
        have he := Real.rpow_add_of_nonneg (norm_nonneg (f y))
          (by norm_num : (0 : ℝ) ≤ 1) hp0
        rw [show (1 : ℝ)+(p.val-1)=p.val by ring,Real.rpow_one] at he
        exact he
      _ ≤ ‖f y‖ * B^(p.val-1) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hy.trans (le_max_right _ _)) hp0) (norm_nonneg _)
      _ = B^(p.val-1) * f y := by rw [Real.norm_eq_abs,abs_of_nonneg hy0];ring
  have hmem : MemLp (fun y => ‖f y‖^p.q.toReal) (p.q/p.q) μ := by
    rw [ENNReal.div_self p.q_ne_zero p.q_lt_top.ne]
    exact memLp_one_iff_integrable.mpr (by simpa only [p.q_toReal] using hpow)
  exact (memLp_norm_rpow_iff hf.aestronglyMeasurable p.q_ne_zero p.q_lt_top.ne).mp hmem

end Wiener.Necessity

namespace Wiener.Necessity
open LocalEnergy.Weak

/-- Finite-exponent product membership gives spatial sections on SFinite
spaces, including R^n with its infinite Lebesgue measure. -/
private theorem ae_memLp_sections_sfinite {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (p : PParabolic.Exponent) {u : α × β → E} (hu : MemLp u p.q (μ.prod ν)) :
    ∀ᵐ t ∂ν, MemLp (fun x => u (x,t)) p.q μ := by
  have hint : Integrable (fun z => ‖u z‖^p.q.toReal) (μ.prod ν) :=
    memLp_one_iff_integrable.mp (hu.norm_rpow p.q_ne_zero p.q_lt_top.ne)
  filter_upwards [hu.aestronglyMeasurable.prodMk_right,hint.prod_left_ae] with t hsm ht
  have hm : MemLp (fun x => ‖u (x,t)‖^p.q.toReal) (p.q/p.q) μ := by
    rw [ENNReal.div_self p.q_ne_zero p.q_lt_top.ne]
    exact memLp_one_iff_integrable.mpr ht
  exact (memLp_norm_rpow_iff hsm p.q_ne_zero p.q_lt_top.ne).mp hm

/-- The cutoff cap identity applied to the two ORIGINAL whole-space fields
and their ONE mixed equation. Bounded forcing supplies its local Holder
memberships; neither field is assumed to solve a separate equation. -/
private theorem original_whole_space_mixed_forced_cap_steklov_test
    {n : ℕ} (p : PParabolic.Exponent) {a c h : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
      MemLp (fun x => u (x,t)) 2 (volume : Measure (PParabolic.Space n)) ∧
      MemLp (fun x => v (x,t)) 2 volume ∧
      (∫ x, |u (x,t)|^2) + (∫ x, |v (x,t)|^2) ≤ C)
    (huBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |u y| ≤ B)
    (hvBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |v y| ≤ B)
    (horder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ u y-v y)
    (f : PParabolic.Space n × ℝ → ℝ) (hf : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder univ a c),
      (∫ y, -(u y-v y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) = ∫ y, f y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c)
    (hh : 0 < h) (ζ : PParabolic.Space n × ℝ → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcζ : HasCompactSupport ζ)
    (hsζ : tsupport ζ ⊆ PParabolic.spaceTimeCylinder univ a (c-h)) (hζ0 : ∀ y, 0 ≤ ζ y)
    {k : ℝ} (hk : 0 < k) :
    let W := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a c (fun y => u y-v y)
    let A := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a c (fun y => Gu y-Gv y)
    let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => u y-v y))
    let B := fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c f (y.1,t)) y.2
    let C := fun i : Fin n => fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c
        (fun z => (PParabolic.Equation.pFlux p (Gu z)-PParabolic.Equation.pFlux p (Gv z)) i) (y.1,t)) y.2
    let z := fun y => ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y)
    let g := fun y => ζ y • (if |W y| < k then A y else 0) +
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y
    (z =ᵐ[volume] fun y => ζ y * min (W y) k) ∧
    Integrable (fun y => Q y * z y) volume ∧
    Integrable (fun y => B y * z y) volume ∧
    (∀ i, Integrable (fun y => C i y * g y i) volume) ∧
    (∫ y, Q y * z y + ∑ i, C i y * g y i) = ∫ y, B y * z y := by
  have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c (fun y => u y-v y) (fun y => Gu y-Gv y) := by
    refine ⟨hu.value_memLp.sub hv.value_memLp,hu.gradient_memLp.sub hv.gradient_memLp,?_⟩
    filter_upwards [ae_memLp_sections_sfinite p hu.value_memLp,ae_memLp_sections_sfinite p hv.value_memLp,
      ae_memLp_sections_sfinite p hu.gradient_memLp,ae_memLp_sections_sfinite p hv.gradient_memLp,
      hu.weakGradient,hv.weakGradient] with t hut hvt hGt hHt hwu hwv
    have hneg := PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) hwv
    have hadd := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp isOpen_univ p hut hvt.neg
      (fun i => hGt.eval_piLp i) (fun i => (hHt.eval_piLp i).neg) hwu
      (by simpa only [smul_eq_mul,neg_one_mul,Pi.neg_apply] using! hneg)
    simpa only [Pi.neg_apply,sub_eq_add_neg,PiLp.add_apply,PiLp.neg_apply] using hadd
  obtain ⟨hu2,hv2⟩ := PParabolic.Comparison.Internal.Necessity.difference_originals_memLp_two p n univ a c u v Gu Gv hu hv
    (by simpa only [Measure.restrict_univ] using hL2)
  obtain ⟨Bu,hBu⟩ := huBound
  obtain ⟨Bv,hBv⟩ := hvBound
  have hb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ u y-v y ∧ u y-v y ≤ Bu+Bv := by
    filter_upwards [horder,hBu,hBv] with y hy huy hvy
    exact ⟨hy,by linarith [le_abs_self (u y),neg_le_abs (v y)]⟩
  exact AveragedResidual.whole_space_mixed_forced_signed_steklov_test_bounded_source hE (hu2.sub hv2)
    ((PParabolic.Equation.Internal.memLp_pFlux p hu.gradient_memLp).sub (PParabolic.Equation.Internal.memLp_pFlux p hv.gradient_memLp))
    hf (Bu+Bv) hb
    hequation hh ζ hζ hcζ hsζ hζ0 hk

end Wiener.Necessity

namespace Wiener.Necessity

/-- On the source nonnegative range the sign ramp is literally the normalized
signed cap, including the zero level. -/
private theorem sourceSignProfile_eq_normalized_signedTruncation (j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    PParabolic.Boundary.Internal.Necessity.sourceSignProfile j s = (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)⁻¹ *
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) s := by
  have he := PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos j
  change (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)⁻¹ * min (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) (max s 0) =
    (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)⁻¹ * max (-PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) (min s (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j))
  rw [max_eq_left hs,max_eq_right
    ((neg_nonpos.mpr he.le).trans (le_min hs he.le)),min_comm s (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)]

end Wiener.Necessity

namespace Wiener.LocalEnergy.Weak.AveragedResidual

/-- The source positive sign ramp is tested in the ONE original mixed forced
whole-space equation. Its normalized cap gradient is retained explicitly. -/
private theorem whole_space_mixed_forced_sign_steklov_test {n : ℕ} {p : PParabolic.Exponent}
    {a c h : ℝ} {V H : PParabolic.Space n × ℝ → ℝ}
    {G F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c V G)
    (hV2 : MemLp V 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (hH : MemLp H (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (M : ℝ) (hbounded : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ V y ∧ V y ≤ M)
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder univ a c),
      (∫ y, -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) =
      ∫ y, H y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c)
    (hh : 0 < h) (ζ : PParabolic.Space n × ℝ → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcζ : HasCompactSupport ζ)
    (hsζ : tsupport ζ ⊆ PParabolic.spaceTimeCylinder univ a (c-h)) (hζ0 : ∀ y, 0 ≤ ζ y) (j : ℕ) :
    let e := PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j
    let W := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a c V
    let A := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a c G
    let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V)
    let B := fun y : PParabolic.Space n × ℝ =>
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c H (y.1,t)) y.2
    let C := fun i : Fin n => fun y : PParabolic.Space n × ℝ =>
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun z => F z i) (y.1,t)) y.2
    let z := fun y => ζ y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (W y)
    let g := fun y => ζ y • (if |W y| < e then A y else 0) +
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y
    Integrable (fun y => Q y * z y) volume ∧
    Integrable (fun y => B y * z y) volume ∧
    Integrable (fun y => e⁻¹ * ∑ i, C i y * g y i) volume ∧
    (∫ y, Q y * z y + e⁻¹ * ∑ i, C i y * g y i) = ∫ y, B y * z y := by
  let e := PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j
  let W := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a c V
  let A := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a c G
  let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V)
  let B := fun y : PParabolic.Space n × ℝ =>
    PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c H (y.1,t)) y.2
  let C := fun i : Fin n => fun y : PParabolic.Space n × ℝ =>
    PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun z => F z i) (y.1,t)) y.2
  let z := fun y => ζ y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (W y)
  let zcap := fun y => ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W y)
  let g := fun y => ζ y • (if |W y| < e then A y else 0) +
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y
  obtain ⟨_,hQcap,hBcap,hCcap,hcap⟩ := whole_space_mixed_forced_signed_steklov_test_bounded_source
    hE hV2 hF hH M hbounded hequation hh ζ hζ hcζ hsζ hζ0
      (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos j)
  have hW : MemLp W p.q ((volume.restrict (univ : Set (PParabolic.Space n))).prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage _ p (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hE.value_memLp) hh
  have hrange : ∀ᵐ y ∂volume, 0 ≤ W y ∧ W y ≤ max 1 M := by
    have hs := PParabolic.Comparison.Internal.source_average_range p univ a c V hE.value_memLp M hbounded hh
    have hj := PParabolic.Comparison.Internal.ae_product_range_of_sections (volume.restrict univ) volume hW.aestronglyMeasurable
      (ae_of_all _ hs.2)
    simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using! hj
  have hz : z =ᵐ[volume] fun y => e⁻¹ * zcap y := by
    filter_upwards [hrange] with y hy
    dsimp only [z,zcap,e]
    rw [Necessity.sourceSignProfile_eq_normalized_signedTruncation j hy.1]
    ring
  have hQeq : (fun y => Q y * z y) =ᵐ[volume] fun y => e⁻¹ * (Q y * zcap y) := by
    filter_upwards [hz] with y hy
    rw [hy]
    ring
  have hBeq : (fun y => B y * z y) =ᵐ[volume] fun y => e⁻¹ * (B y * zcap y) := by
    filter_upwards [hz] with y hy
    rw [hy]
    ring
  have hQsign : Integrable (fun y => Q y * z y) volume :=
    (hQcap.const_mul e⁻¹).congr hQeq.symm
  have hBsign : Integrable (fun y => B y * z y) volume :=
    (hBcap.const_mul e⁻¹).congr hBeq.symm
  have hFlux : Integrable (fun y => ∑ i, C i y * g y i) volume :=
    integrable_finsetSum Finset.univ (fun i _ => hCcap i)
  have hsplit : (∫ y, Q y * zcap y) + (∫ y, ∑ i, C i y * g y i) =
      ∫ y, B y * zcap y := by
    rw [← integral_add hQcap hFlux]
    exact hcap
  refine ⟨hQsign,hBsign,hFlux.const_mul e⁻¹,?_⟩
  rw [integral_add hQsign (hFlux.const_mul e⁻¹),integral_const_mul,
    integral_congr_ae hQeq,integral_congr_ae hBeq,integral_const_mul,integral_const_mul]
  calc
    _ = e⁻¹ * ((∫ y, Q y * zcap y) + ∫ y, ∑ i, C i y * g y i) := by ring
    _ = _ := congrArg (fun r : ℝ => e⁻¹*r) hsplit

end Wiener.LocalEnergy.Weak.AveragedResidual

namespace Wiener.LocalEnergy.Weak.Testing

/-- The actual forward signed-cap time term has its exact primitive for
compact time weights; both artificial endpoint terms vanish by support. -/
private theorem integral_steklov_signed_time {f eta : ℝ → ℝ} {a c h : ℝ}
    (hf : LocallyIntegrable f volume) (hh : 0 < h) (k : ℝ)
    (heta : ContDiff ℝ (⊤ : ℕ∞) eta) (hs : tsupport eta ⊆ Ioo a c) :
    (∫ t, (h⁻¹*(f (t+h)-f t)) * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (PParabolic.Analysis.Internal.movingTimeAverage h f t) * eta t) =
      -(∫ t, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (PParabolic.Analysis.Internal.movingTimeAverage h f t) * deriv eta t) := by
  have hd : deriv (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k) = PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k :=
    funext fun s => (PParabolic.Regularity.Internal.LocalEnergy.Weak.signedPrimitive_hasDerivAt k s).deriv
  have hetaAC := (heta.of_le (show (1 : WithTop ℕ∞) ≤
    (↑(⊤ : ℕ∞) : WithTop ℕ∞) by simp)).contDiffOn.absolutelyContinuousOnInterval (a := a) (b := c)
  have hea : eta a = 0 := image_eq_zero_of_notMem_tsupport (fun ha => (hs ha).1.false)
  have hec : eta c = 0 := image_eq_zero_of_notMem_tsupport (fun hc => (hs hc).2.false)
  have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.integral_steklov_nonlinear_time hf (PParabolic.Regularity.Internal.LocalEnergy.Weak.signedPrimitive_contDiff_one k) hh hetaAC
  simp only [hd,hea,hec,mul_zero,sub_zero,zero_sub] at he
  rw [intervalIntegral.integral_eq_integral_of_support_subset (f := fun t =>
      (h⁻¹*(f (t+h)-f t)) * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (PParabolic.Analysis.Internal.movingTimeAverage h f t) * eta t) (by
        intro t ht
        exact Ioo_subset_Ioc_self (hs (subset_tsupport eta (right_ne_zero_of_mul ht)))),
    intervalIntegral.integral_eq_integral_of_support_subset (f := fun t =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (PParabolic.Analysis.Internal.movingTimeAverage h f t) * deriv eta t) (by
        intro t ht
        exact Ioo_subset_Ioc_self (hs (tsupport_deriv_subset
          (subset_tsupport (deriv eta) (right_ne_zero_of_mul ht)))))] at he
  exact he

/-- Product L2 and a compact joint cutoff produce the actual forward cap
primitive identity on R^n, including every Fubini integrability obligation. -/
private theorem whole_space_steklov_cap_primitive {n : ℕ} {a c h : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} (hV2 : MemLp V 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (hh : 0 < h) {k : ℝ} (hk : 0 < k)
    (ζ : PParabolic.Space n × ℝ → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hcζ : HasCompactSupport ζ) (hsζ : tsupport ζ ⊆ PParabolic.spaceTimeCylinder univ a (c-h)) :
    let W := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a c V
    let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V)
    Integrable (fun y => Q y * (ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y))) volume ∧
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (W y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y) volume ∧
    (∫ y, Q y * (ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y))) =
      -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (W y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y) := by
  let w := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V
  let W := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a c V
  let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h w
  have hw : MemLp w 2 ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [Measure.restrict_univ,w] using PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hV2
  have hW : MemLp W 2 volume := by
    rw [Measure.volume_eq_prod]
    simpa only [W,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue,w] using! PParabolic.Comparison.Internal.memLp_two_raw_average _ hw hh
  have hQ : MemLp Q 2 volume := by
    rw [Measure.volume_eq_prod]
    have hw' : MemLp w 2 ((volume.restrict (univ : Set (PParabolic.Space n))).prod volume) := by
      simpa only [Measure.restrict_univ] using hw
    simpa only [Measure.restrict_univ] using PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient hw' h
  have hzero : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k 0 = 0 := by
    simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation,min_eq_left hk.le,max_eq_right (neg_nonpos.mpr hk.le)]
  have hT := (PParabolic.Equation.Internal.LocalEnergy.Weak.signedTruncation_lipschitz k).comp_memLp hzero hW
  have hz : MemLp (fun y => ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y)) 2 volume := by
    simpa only [Pi.mul_apply,Function.comp_apply,mul_comm] using! hT.mul
      (hζ.continuous.memLp_of_hasCompactSupport hcζ : MemLp ζ ∞ volume)
  have hiQ : Integrable (fun y => Q y * (ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y))) volume :=
    hQ.integrable_mul hz
  have hJ : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (W y)) 2 volume := by
    apply MemLp.of_le (hW.norm.const_mul k)
      ((PParabolic.Regularity.Internal.LocalEnergy.Weak.signedPrimitive_contDiff_one k).continuous.comp_aestronglyMeasurable hW.aestronglyMeasurable)
    filter_upwards with y
    have hb := (PParabolic.Equation.Internal.LocalEnergy.Weak.source_signed_truncation_calculus k hk).1 (W y)
    rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
    exact hb.2.trans_eq (by simp only [Real.norm_eq_abs,abs_mul,abs_of_pos hk,abs_abs])
  have hiJ : Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (W y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y) volume :=
    hJ.integrable_mul (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative hζ hcζ 2 volume)
  refine ⟨hiQ,hiJ,?_⟩
  change (∫ y, Q y * (ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y))) =
    -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (W y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y)
  rw [Measure.volume_eq_prod] at hiQ hiJ ⊢
  rw [integral_prod _ hiQ,integral_prod _ hiJ,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hw.integrable_sq.prod_right_ae,hw.aestronglyMeasurable.prodMk_left] with x hx hxm
  have hx2 : MemLp (fun t => w (x,t)) 2 volume :=
    (memLp_two_iff_integrable_sq hxm).mpr hx
  have hζx : ContDiff ℝ (⊤ : ℕ∞) (fun t => ζ (x,t)) :=
    hζ.comp (contDiff_const.prodMk contDiff_id)
  have hdt (t : ℝ) : deriv (fun s => ζ (x,s)) t = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (x,t) :=
    ((hζ.differentiable (by simp) (x,t)).hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t))).deriv
  have hsub : tsupport (fun t => ζ (x,t)) ⊆ (fun t => (x,t)) ⁻¹' tsupport ζ := by
    apply closure_minimal _ (isClosed_closure.preimage (continuous_const.prodMk continuous_id))
    intro t ht
    exact subset_tsupport ζ ht
  have hsx : tsupport (fun t => ζ (x,t)) ⊆ Ioo a (c-h) := fun t ht => (hsζ (hsub ht)).2
  simpa only [W,Q,w,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient,
    hdt,mul_assoc,mul_left_comm,mul_comm] using
    integral_steklov_signed_time (hx2.locallyIntegrable (by norm_num)) hh k hζx hsx

end Wiener.LocalEnergy.Weak.Testing

namespace Wiener.Necessity
open LocalEnergy.Weak

/-- The nonlinear cap distribution equation on the original whole-space data,
with its actual nonnegative time primitive. -/
private theorem original_whole_space_mixed_forced_cap_steklov_distribution
    {n : ℕ} (p : PParabolic.Exponent) {a c h : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
      MemLp (fun x => u (x,t)) 2 (volume : Measure (PParabolic.Space n)) ∧
      MemLp (fun x => v (x,t)) 2 volume ∧
      (∫ x, |u (x,t)|^2) + (∫ x, |v (x,t)|^2) ≤ C)
    (huBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |u y| ≤ B)
    (hvBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |v y| ≤ B)
    (horder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ u y-v y)
    (f : PParabolic.Space n × ℝ → ℝ) (hf : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder univ a c),
      (∫ y, -(u y-v y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) = ∫ y, f y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c)
    (hh : 0 < h) (ζ : PParabolic.Space n × ℝ → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcζ : HasCompactSupport ζ)
    (hsζ : tsupport ζ ⊆ PParabolic.spaceTimeCylinder univ a (c-h)) (hζ0 : ∀ y, 0 ≤ ζ y)
    {k : ℝ} (hk : 0 < k) :
    let W := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a c (fun y => u y-v y)
    let A := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a c (fun y => Gu y-Gv y)
    let B := fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c f (y.1,t)) y.2
    let C := fun i : Fin n => fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c
        (fun z => (PParabolic.Equation.pFlux p (Gu z)-PParabolic.Equation.pFlux p (Gv z)) i) (y.1,t)) y.2
    let z := fun y => ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y)
    let g := fun y => ζ y • (if |W y| < k then A y else 0) +
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (W y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y) volume ∧
    Integrable (fun y => ∑ i, C i y * g y i) volume ∧
    Integrable (fun y => B y * z y) volume ∧
    (∫ y, -(PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (W y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y) +
      ∑ i, C i y * g y i) = ∫ y, B y * z y := by
  obtain ⟨_,hQ,hB,hC,heq⟩ := original_whole_space_mixed_forced_cap_steklov_test
    p u v Gu Gv hu hv hL2 huBound hvBound horder f hf hequation
    hh ζ hζ hcζ hsζ hζ0 hk
  obtain ⟨hu2,hv2⟩ := PParabolic.Comparison.Internal.Necessity.difference_originals_memLp_two p n univ a c u v Gu Gv hu hv
    (by simpa only [Measure.restrict_univ] using hL2)
  have hw2 : MemLp (fun y => u y-v y) 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) := hu2.sub hv2
  obtain ⟨_,hJ,hprimitive⟩ := Testing.whole_space_steklov_cap_primitive
    hw2 hh hk ζ hζ hcζ hsζ
  have hFlux := integrable_finsetSum Finset.univ (fun i _ => hC i)
  refine ⟨hJ,hFlux,hB,?_⟩
  refine (integral_add hJ.neg hFlux).trans ?_
  simp only [Pi.neg_apply]
  rw [integral_neg,← hprimitive]
  exact (integral_add hQ hFlux).symm.trans heq

end Wiener.Necessity

namespace Wiener.Necessity
open LocalEnergy.Weak

/-- The actual source positive-sign ramp in the original whole-space mixed
equation, with bounded forcing and arbitrary extended mass. -/
private theorem original_whole_space_mixed_forced_sign_steklov_test
    {n : ℕ} (p : PParabolic.Exponent) {a c h : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
      MemLp (fun x => u (x,t)) 2 (volume : Measure (PParabolic.Space n)) ∧
      MemLp (fun x => v (x,t)) 2 volume ∧
      (∫ x, |u (x,t)|^2) + (∫ x, |v (x,t)|^2) ≤ C)
    (huBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |u y| ≤ B)
    (hvBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |v y| ≤ B)
    (horder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ u y-v y)
    (f : PParabolic.Space n × ℝ → ℝ) (hf : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder univ a c),
      (∫ y, -(u y-v y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) = ∫ y, f y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c)
    (hh : 0 < h) (ζ : PParabolic.Space n × ℝ → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcζ : HasCompactSupport ζ)
    (hsζ : tsupport ζ ⊆ PParabolic.spaceTimeCylinder univ a (c-h)) (hζ0 : ∀ y, 0 ≤ ζ y)
    (j : ℕ) :
    let e := PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j
    let W := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a c (fun y => u y-v y)
    let A := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a c (fun y => Gu y-Gv y)
    let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => u y-v y))
    let B := fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c f (y.1,t)) y.2
    let C := fun i : Fin n => fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c
        (fun z => (PParabolic.Equation.pFlux p (Gu z)-PParabolic.Equation.pFlux p (Gv z)) i) (y.1,t)) y.2
    let z := fun y => ζ y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (W y)
    let g := fun y => ζ y • (if |W y| < e then A y else 0) +
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y
    Integrable (fun y => Q y * z y) volume ∧
    Integrable (fun y => B y * z y) volume ∧
    Integrable (fun y => e⁻¹ * ∑ i, C i y * g y i) volume ∧
    (∫ y, Q y * z y + e⁻¹ * ∑ i, C i y * g y i) = ∫ y, B y * z y := by
  have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c (fun y => u y-v y) (fun y => Gu y-Gv y) := by
    refine ⟨hu.value_memLp.sub hv.value_memLp,hu.gradient_memLp.sub hv.gradient_memLp,?_⟩
    filter_upwards [ae_memLp_sections_sfinite p hu.value_memLp,ae_memLp_sections_sfinite p hv.value_memLp,
      ae_memLp_sections_sfinite p hu.gradient_memLp,ae_memLp_sections_sfinite p hv.gradient_memLp,
      hu.weakGradient,hv.weakGradient] with t hut hvt hGt hHt hwu hwv
    have hneg := PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) hwv
    have hadd := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp isOpen_univ p hut hvt.neg
      (fun i => hGt.eval_piLp i) (fun i => (hHt.eval_piLp i).neg) hwu
      (by simpa only [smul_eq_mul,neg_one_mul,Pi.neg_apply] using! hneg)
    simpa only [Pi.neg_apply,sub_eq_add_neg,PiLp.add_apply,PiLp.neg_apply] using hadd
  obtain ⟨hu2,hv2⟩ := PParabolic.Comparison.Internal.Necessity.difference_originals_memLp_two p n univ a c u v Gu Gv hu hv
    (by simpa only [Measure.restrict_univ] using hL2)
  obtain ⟨Bu,hBu⟩ := huBound
  obtain ⟨Bv,hBv⟩ := hvBound
  have hb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ u y-v y ∧ u y-v y ≤ Bu+Bv := by
    filter_upwards [horder,hBu,hBv] with y hy huy hvy
    exact ⟨hy,by linarith [le_abs_self (u y),neg_le_abs (v y)]⟩
  exact AveragedResidual.whole_space_mixed_forced_sign_steklov_test hE (hu2.sub hv2)
    ((PParabolic.Equation.Internal.memLp_pFlux p hu.gradient_memLp).sub (PParabolic.Equation.Internal.memLp_pFlux p hv.gradient_memLp))
    hf (Bu+Bv) hb
    hequation hh ζ hζ hcζ hsζ hζ0 j

end Wiener.Necessity

namespace Wiener.Necessity

/-- The source one-sided primitive agrees with the normalized signed-cap
primitive on its original nonnegative state range. -/
private theorem sourceSignPrimitive_eq_normalized_signedPrimitive (j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j s = (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)⁻¹ *
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) s := by
  rw [PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive_eq_intervalIntegral,PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r hr
  have hr0 : 0 ≤ r := (show r ∈ Icc 0 s by simpa only [uIcc_of_le hs] using hr).1
  exact sourceSignProfile_eq_normalized_signedTruncation j hr0

end Wiener.Necessity

namespace Wiener.Necessity
open LocalEnergy.Weak

/-- The original mixed equation's positive-sign test with its literal source
primitive, after forward time regularization and compact spatial cutoff. -/
private theorem original_whole_space_mixed_forced_sign_steklov_distribution
    {n : ℕ} (p : PParabolic.Exponent) {a c h : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
      MemLp (fun x => u (x,t)) 2 (volume : Measure (PParabolic.Space n)) ∧
      MemLp (fun x => v (x,t)) 2 volume ∧
      (∫ x, |u (x,t)|^2) + (∫ x, |v (x,t)|^2) ≤ C)
    (huBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |u y| ≤ B)
    (hvBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |v y| ≤ B)
    (horder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ u y-v y)
    (f : PParabolic.Space n × ℝ → ℝ) (hf : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder univ a c),
      (∫ y, -(u y-v y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) = ∫ y, f y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c)
    (hh : 0 < h) (ζ : PParabolic.Space n × ℝ → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcζ : HasCompactSupport ζ)
    (hsζ : tsupport ζ ⊆ PParabolic.spaceTimeCylinder univ a (c-h)) (hζ0 : ∀ y, 0 ≤ ζ y)
    (j : ℕ) :
    let e := PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j
    let W := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a c (fun y => u y-v y)
    let A := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a c (fun y => Gu y-Gv y)
    let B := fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c f (y.1,t)) y.2
    let C := fun i : Fin n => fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c
        (fun z => (PParabolic.Equation.pFlux p (Gu z)-PParabolic.Equation.pFlux p (Gv z)) i) (y.1,t)) y.2
    let z := fun y => ζ y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (W y)
    let g := fun y => ζ y • (if |W y| < e then A y else 0) +
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y
    Integrable (fun y => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j (W y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y) volume ∧
    Integrable (fun y => e⁻¹ * ∑ i, C i y * g y i) volume ∧
    Integrable (fun y => B y * z y) volume ∧
    (∫ y, -(PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j (W y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y) +
      e⁻¹ * ∑ i, C i y * g y i) = ∫ y, B y * z y := by
  let e := PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j
  let W := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a c (fun y => u y-v y)
  let A := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a c (fun y => Gu y-Gv y)
  let B := fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c f (y.1,t)) y.2
  let C := fun i : Fin n => fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c
      (fun z => (PParabolic.Equation.pFlux p (Gu z)-PParabolic.Equation.pFlux p (Gv z)) i) (y.1,t)) y.2
  let z := fun y => ζ y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (W y)
  let zcap := fun y => ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W y)
  let g := fun y => ζ y • (if |W y| < e then A y else 0) +
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y
  let L := fun y => ∑ i, C i y * g y i
  obtain ⟨hJcap,hFlux,hBcap,hcap⟩ := original_whole_space_mixed_forced_cap_steklov_distribution
    p u v Gu Gv hu hv hL2 huBound hvBound horder f hf hequation
    hh ζ hζ hcζ hsζ hζ0 (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos j)
  change Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y) volume at hJcap
  change Integrable L volume at hFlux
  change Integrable (fun y => B y * zcap y) volume at hBcap
  change (∫ y, -(PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y) + L y) =
    ∫ y, B y * zcap y at hcap
  obtain ⟨Bu,hBu⟩ := huBound
  obtain ⟨Bv,hBv⟩ := hvBound
  have hb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ u y-v y ∧ u y-v y ≤ Bu+Bv := by
    filter_upwards [horder,hBu,hBv] with y hy huy hvy
    exact ⟨hy,by linarith [le_abs_self (u y),neg_le_abs (v y)]⟩
  have hm : MemLp (fun y => u y-v y) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) :=
    hu.value_memLp.sub hv.value_memLp
  have hW : MemLp W p.q ((volume.restrict (univ : Set (PParabolic.Space n))).prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage _ p
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ hm) hh
  have hrange : ∀ᵐ y ∂volume, 0 ≤ W y ∧ W y ≤ max 1 (Bu+Bv) := by
    have hs := PParabolic.Comparison.Internal.source_average_range p univ a c _ hm (Bu+Bv) hb hh
    have hj := PParabolic.Comparison.Internal.ae_product_range_of_sections (volume.restrict univ) volume hW.aestronglyMeasurable
      (ae_of_all _ hs.2)
    simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using! hj
  have hJeq : (fun y => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j (W y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y) =ᵐ[volume]
      fun y => e⁻¹ * (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y) := by
    filter_upwards [hrange] with y hy
    rw [sourceSignPrimitive_eq_normalized_signedPrimitive j hy.1]
    dsimp only [e]
    ring
  have hBeq : (fun y => B y * z y) =ᵐ[volume] fun y => e⁻¹ * (B y * zcap y) := by
    filter_upwards [hrange] with y hy
    dsimp only [z,zcap]
    rw [sourceSignProfile_eq_normalized_signedTruncation j hy.1]
    dsimp only [e]
    ring
  have hJsign := (hJcap.const_mul e⁻¹).congr hJeq.symm
  have hBsign := (hBcap.const_mul e⁻¹).congr hBeq.symm
  have htime := (integral_congr_ae hJeq).trans (integral_const_mul _ _)
  have hsource := (integral_congr_ae hBeq).trans (integral_const_mul _ _)
  have hsplit := (integral_add hJcap.neg hFlux).symm.trans hcap
  simp only [Pi.neg_apply] at hsplit
  rw [integral_neg] at hsplit
  refine ⟨hJsign,hFlux.const_mul e⁻¹,hBsign,?_⟩
  refine (integral_add hJsign.neg (hFlux.const_mul e⁻¹)).trans ?_
  simp only [Pi.neg_apply]
  rw [integral_neg,integral_const_mul,htime,hsource]
  calc
    _ = e⁻¹ * (-(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (W y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y) + ∫ y, L y) := by ring
    _ = _ := congrArg (fun r : ℝ => e⁻¹*r) hsplit

end Wiener.Necessity



namespace Wiener.Necessity
open LocalEnergy.Weak

/-- The actual capped primitive in the whole-space mixed equation converges
strongly in the time-test pairing, from the original slice and energy data.
This is the endpoint-primitive component of the Steklov-width limit; it does
not assume a bound on the forcing mass. -/
private theorem original_whole_space_signedPrimitive_average_pairing_limit
    {n : ℕ} (p : PParabolic.Exponent) {a c k : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
      MemLp (fun x => u (x,t)) 2 (volume : Measure (PParabolic.Space n)) ∧
      MemLp (fun x => v (x,t)) 2 volume ∧
      (∫ x, |u (x,t)|^2) + (∫ x, |v (x,t)|^2) ≤ C)
    (hk : 0 < k) (ζ : PParabolic.Space n × ℝ → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcζ : HasCompactSupport ζ)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun j => ∫ y,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a c (fun z => u z-v z) y) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y ∂volume) atTop
      (𝓝 (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k
        (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun z => u z-v z) y) *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y ∂volume)) := by
  let w : PParabolic.Space n × ℝ → ℝ := fun z => u z-v z
  let wExt : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c w
  let W : ℕ → PParabolic.Space n × ℝ → ℝ :=
    fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a c w
  have hL2' : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
      MemLp (fun x => u (x,t)) 2 (volume.restrict univ) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict univ) ∧
      (∫ x in univ, |u (x,t)|^2) + (∫ x in univ, |v (x,t)|^2) ≤ C := by
    obtain ⟨C,hC⟩ := hL2
    refine ⟨C,?_⟩
    filter_upwards [hC] with t ht
    refine ⟨?_,?_,?_⟩
    · simpa using ht.1
    · simpa using ht.2.1
    · simpa using ht.2.2
  have hw2 := PParabolic.Comparison.Internal.Necessity.difference_originals_memLp_two p n univ a c u v Gu Gv hu hv hL2'
  have hw : MemLp w 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) := hw2.1.sub hw2.2
  have hwExt : MemLp wExt 2 volume := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp w hw
    simpa only [Measure.volume_eq_prod, Measure.restrict_univ, wExt] using h
  have hWraw := PParabolic.Comparison.Internal.tendsto_source_raw_average_L2 (D := univ) a c w
    (hw2.1.sub hw2.2) hs hst
  have hWraw' : Tendsto (fun j => eLpNorm (fun y => W j y-wExt y) 2 volume)
      atTop (𝓝 0) := by
    simpa only [Measure.volume_eq_prod, Measure.restrict_univ, wExt, W,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue] using hWraw
  have hWmem (j : ℕ) : MemLp (W j) 2 volume := by
    change MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage (s j)
      (fun r : ℝ => wExt (y.1,r)) y.2) 2 volume
    rw [Measure.volume_eq_prod]
    exact PParabolic.Comparison.Internal.memLp_two_raw_average (volume : Measure (PParabolic.Space n)) hwExt (hs j)
  have hJ0 : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k 0 = 0 := by
    simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive, intervalIntegral.integral_same]
  have hJderEq : deriv (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k) = PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k :=
    funext fun r => (PParabolic.Regularity.Internal.LocalEnergy.Weak.signedPrimitive_hasDerivAt k r).deriv
  have hJder (r : ℝ) :
      |deriv (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k) r| ≤ k := by
    rw [hJderEq]
    unfold PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation
    rw [abs_le]
    constructor
    · exact (le_max_left _ _).trans (by linarith)
    · exact max_le (by linarith) (min_le_right _ _)
  have hJlip : LipschitzWith k.toNNReal (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k) :=
    PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound (PParabolic.Regularity.Internal.LocalEnergy.Weak.signedPrimitive_contDiff_one k) hJder
  have hJmem (j : ℕ) : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (W j y)) 2 volume :=
    hJlip.comp_memLp hJ0 (hWmem j)
  have hJorig : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (wExt y)) 2 volume :=
    hJlip.comp_memLp hJ0 hwExt
  have hJconv : Tendsto (fun j => eLpNorm
      (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (W j y)-PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (wExt y)) 2 volume)
      atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hWraw' (C := k)
    intro j
    filter_upwards with y
    have hdist := hJlip.dist_le_mul (W j y) (wExt y)
    have hdist' : |PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (W j y)-PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (wExt y)| ≤
        k*|W j y-wExt y| := by
      simpa only [Real.dist_eq, Real.norm_eq_abs,
        Real.coe_toNNReal _ (le_of_lt hk)] using hdist
    exact hdist'
    exact fun j => ((hJmem j).sub hJorig).aestronglyMeasurable
  have htest : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ) 2 volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative hζ hcζ 2 volume
  have hpair := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed htest hJorig hJmem hJconv
  simpa only [mul_comm] using hpair

end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace Wiener.LocalEnergy.Weak.Raw

/-- Original whole-space energy gives the raw open-cylinder carrier needed by
compact interior limit theorems, without adding a boundary or trace condition. -/
private theorem whole_space_raw_energy_open {n : ℕ} {p : PParabolic.Exponent} {a c : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c u G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.spaceTimeCylinder univ a c) u G := by
  let U := PParabolic.spaceTimeCylinder (univ : Set (PParabolic.Space n)) a c
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (univ : Set (PParabolic.Space n)) a c =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict U := by
    simp [U, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      PParabolic.spaceTimeCylinder, ← Measure.prod_restrict,
      Measure.restrict_univ, Measure.volume_eq_prod]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hμ]
    exact hE.value_memLp.aestronglyMeasurable
  · rw [← hμ]
    exact hE.gradient_memLp.aestronglyMeasurable
  · intro D hD hcD b d hbd hDU
    by_cases hEmpty : D = ∅
    · subst D
      have hzero : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (∅ : Set (PParabolic.Space n)) b d = 0 := by
        simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.restrict_empty,
          Measure.zero_prod]
      refine ⟨?_, ?_, ?_⟩
      · rw [hzero]
        exact memLp_measure_zero
      · rw [hzero]
        exact memLp_measure_zero
      · filter_upwards with t
        intro i φ _ _ _
        simp only [Measure.restrict_empty, integral_zero_measure, neg_zero]
    · have hDne : D.Nonempty := Set.nonempty_iff_ne_empty.mpr hEmpty
      have htime : Ioo b d ⊆ Ioo a c := by
        intro t ht
        obtain ⟨x,hx⟩ := hDne
        have hm : (x,t) ∈ closure D ×ˢ Icc b d :=
          ⟨subset_closure hx, ⟨ht.1.le, ht.2.le⟩⟩
        exact (hDU hm).2
      exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hE) (subset_univ D) htime)

end Wiener.LocalEnergy.Weak.Raw

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction CompactlySupported

namespace Wiener.Necessity
open LocalEnergy.Weak

/-- The actual mixed-flux pairing with the nonlinear cap-gradient mask has a
whole-space Steklov-width limit on every compact interior test set. The
averages are those of the original mixed flux and original difference fields. -/
private theorem original_whole_space_signed_cap_flux_pairing_limit
    {n : ℕ} (p : PParabolic.Exponent) {a c k : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c v Gv)
    (ζ : PParabolic.Space n × ℝ → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hcζ : HasCompactSupport ζ) (K : Set (PParabolic.Space n × ℝ))
    (hK : IsCompact K) (hKU : K ⊆ PParabolic.spaceTimeCylinder (univ : Set (PParabolic.Space n)) a c)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0))
    :
    let ζB : (PParabolic.Space n × ℝ) →ᵇ ℝ :=
      (⟨⟨ζ, hζ.continuous⟩, hcζ⟩ : C_c(PParabolic.Space n × ℝ, ℝ)).toBoundedContinuousFunction
    let w : PParabolic.Space n × ℝ → ℝ := fun y => u y-v y
    let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => Gu y-Gv y
    let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)
    let wExt := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c w
    let gExt := (univ ×ˢ Ioo a c).indicator g
    let FExt := (univ ×ˢ Ioo a c).indicator F
    let Wavg : ℕ → PParabolic.Space n × ℝ → ℝ :=
      fun j y => PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => wExt (y.1,t)) y.2
    let Gavg : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j y =>
      PParabolic.HilbertVec.ofVec fun i => PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => gExt (y.1,t) i) y.2
    let Favg : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j y =>
      PParabolic.HilbertVec.ofVec fun i => PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => FExt (y.1,t) i) y.2
    Integrable (fun y => ζB y * (if |w y| < k then
      inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (Gu y-Gv y) else 0))
      (volume.restrict K) ∧
    Tendsto (fun j => ∫ y in K, ζB y * inner ℝ (Favg j y)
      (if |Wavg j y| < k then Gavg j y else 0)) atTop
      (𝓝 (∫ y in K, ζB y * (if |w y| < k then
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (Gu y-Gv y) else 0))) := by
  let U := PParabolic.spaceTimeCylinder (univ : Set (PParabolic.Space n)) a c
  let w : PParabolic.Space n × ℝ → ℝ := fun y => u y-v y
  let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => Gu y-Gv y
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)
  let wExt := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c w
  let gExt := (univ ×ˢ Ioo a c).indicator g
  let FExt := (univ ×ˢ Ioo a c).indicator F
  let Wavg : ℕ → PParabolic.Space n × ℝ → ℝ := fun j y =>
    PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => wExt (y.1,t)) y.2
  let Gavg : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j y =>
    PParabolic.HilbertVec.ofVec fun i => PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => gExt (y.1,t) i) y.2
  let Favg : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j y =>
    PParabolic.HilbertVec.ofVec fun i => PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => FExt (y.1,t) i) y.2
  let ζB : (PParabolic.Space n × ℝ) →ᵇ ℝ :=
    (⟨⟨ζ, hζ.continuous⟩, hcζ⟩ : C_c(PParabolic.Space n × ℝ, ℝ)).toBoundedContinuousFunction
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have huRaw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u Gu :=
    Raw.whole_space_raw_energy_open hu
  have hvRaw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v Gv :=
    Raw.whole_space_raw_energy_open hv
  have hw : MemLp w p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) := by
    exact hu.value_memLp.sub hv.value_memLp
  have hg : MemLp g p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) := by
    exact hu.gradient_memLp.sub hv.gradient_memLp
  have hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) := by
    exact (PParabolic.Equation.Internal.memLp_pFlux p hu.gradient_memLp).sub (PParabolic.Equation.Internal.memLp_pFlux p hv.gradient_memLp)
  have hwExt : MemLp wExt p.q volume := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp w hw
    simpa only [Measure.volume_eq_prod, Measure.restrict_univ, wExt] using h
  have hgExt : MemLp gExt p.q volume := by
    have h := PParabolic.Comparison.Internal.memLp_zero_time_extension (D := (univ : Set (PParabolic.Space n))) a c p.q g hg
    simpa only [Measure.volume_eq_prod, Measure.restrict_univ, gExt] using h
  have hFExt : MemLp FExt p.dual.q volume := by
    have h := PParabolic.Comparison.Internal.memLp_zero_time_extension (D := (univ : Set (PParabolic.Space n)))
      a c p.dual.q F hF
    simpa only [Measure.volume_eq_prod, Measure.restrict_univ, FExt] using h
  let Gboch : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j y =>
    PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => gExt (y.1,t)) y.2
  let Fboch : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j y =>
    PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => FExt (y.1,t)) y.2
  have hGboch (j : ℕ) : MemLp (Gboch j) p.q volume := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_joint_vector_average
      (volume : Measure (PParabolic.Space n)) p hgExt (hs j)
    simpa only [Measure.volume_eq_prod, Gboch] using h
  have hFboch (j : ℕ) : MemLp (Fboch j) p.dual.q volume := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_joint_vector_average
      (volume : Measure (PParabolic.Space n)) p.dual hFExt (hs j)
    simpa only [Measure.volume_eq_prod, Fboch] using h
  have hGae (j : ℕ) : Gboch j =ᵐ[volume] Gavg j := by
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.movingTimeAverage_hilbertVec_coord_ae
      (volume : Measure (PParabolic.Space n)) p hgExt (s j)] with y hy
    apply PiLp.ext
    intro i
    change PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => gExt (y.1,t)) y.2 i = _
    rw [hy i]
  have hFae (j : ℕ) : Fboch j =ᵐ[volume] Favg j := by
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.movingTimeAverage_hilbertVec_coord_ae
      (volume : Measure (PParabolic.Space n)) p.dual hFExt (s j)] with y hy
    apply PiLp.ext
    intro i
    change PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => FExt (y.1,t)) y.2 i = _
    rw [hy i]
  have hGavgMem (j : ℕ) : MemLp (Gavg j) p.q volume := (hGboch j).ae_eq (hGae j)
  have hFavgMem (j : ℕ) : MemLp (Favg j) p.dual.q volume := (hFboch j).ae_eq (hFae j)
  have hWavgMem (j : ℕ) : MemLp (Wavg j) p.q volume := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage
      (volume : Measure (PParabolic.Space n)) p hwExt (hs j)
    simpa only [Measure.volume_eq_prod, Wavg] using h
  have hWconv0 := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_average_sub (volume : Measure (PParabolic.Space n)) p hwExt hs hst
  have hGconv0 := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_vector_average_sub
    (volume : Measure (PParabolic.Space n)) p hgExt hs hst
  have hFconv0 := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_vector_average_sub
    (volume : Measure (PParabolic.Space n)) p.dual hFExt hs hst
  have hWconv : Tendsto (fun j => eLpNorm (fun y => Wavg j y-wExt y)
      p.q (volume.restrict K)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hWconv0
      (fun _ => zero_le)
    intro j
    simpa only [Measure.volume_eq_prod, Wavg] using
      (eLpNorm_mono_measure (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s j)
        (fun t => wExt (y.1,t)) y.2-wExt y) Measure.restrict_le_self)
  have hGconvBoch : Tendsto (fun j => eLpNorm (fun y => Gboch j y-gExt y)
      p.q (volume.restrict K)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGconv0
      (fun _ => zero_le)
    intro j
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hFconvBoch : Tendsto (fun j => eLpNorm (fun y => Fboch j y-FExt y)
      p.dual.q (volume.restrict K)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hFconv0
      (fun _ => zero_le)
    intro j
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hGaeK (j : ℕ) : Gboch j =ᵐ[volume.restrict K] Gavg j :=
    ae_mono Measure.restrict_le_self (hGae j)
  have hGconv : Tendsto (fun j => eLpNorm (fun y => Gavg j y-gExt y)
      p.q (volume.restrict K)) atTop (𝓝 0) := by
    apply hGconvBoch.congr'
    exact Eventually.of_forall fun j => eLpNorm_congr_ae
      ((hGaeK j).sub EventuallyEq.rfl)
  have hFaeK (j : ℕ) : Fboch j =ᵐ[volume.restrict K] Favg j :=
    ae_mono Measure.restrict_le_self (hFae j)
  have hFconv : Tendsto (fun j => eLpNorm (fun y => Favg j y-FExt y)
      p.dual.q (volume.restrict K)) atTop (𝓝 0) := by
    apply hFconvBoch.congr'
    exact Eventually.of_forall fun j => eLpNorm_congr_ae
      ((hFaeK j).sub EventuallyEq.rfl)
  have hWmemK (j : ℕ) : MemLp (Wavg j) p.q (volume.restrict K) :=
    (hWavgMem j).mono_measure Measure.restrict_le_self
  have hGmemK (j : ℕ) : MemLp (Gavg j) p.q (volume.restrict K) :=
    (hGavgMem j).mono_measure Measure.restrict_le_self
  have hFmemK (j : ℕ) : MemLp (Favg j) p.dual.q (volume.restrict K) :=
    (hFavgMem j).mono_measure Measure.restrict_le_self
  have hwK : wExt =ᵐ[volume.restrict K] w := by
    apply (ae_restrict_iff' hK.measurableSet).2
    filter_upwards with y hy
    change (univ ×ˢ Ioo a c).indicator w y = w y
    exact Set.indicator_of_mem (hKU hy) w
  have hgK : gExt =ᵐ[volume.restrict K] g := by
    apply (ae_restrict_iff' hK.measurableSet).2
    filter_upwards with y hy
    change (univ ×ˢ Ioo a c).indicator g y = g y
    exact Set.indicator_of_mem (hKU hy) g
  have hFK : FExt =ᵐ[volume.restrict K] F := by
    apply (ae_restrict_iff' hK.measurableSet).2
    filter_upwards with y hy
    change (univ ×ˢ Ioo a c).indicator F y = F y
    exact Set.indicator_of_mem (hKU hy) F
  have hWeq (j : ℕ) : (fun y => Wavg j y-w y) =ᵐ[volume.restrict K]
      (fun y => Wavg j y-wExt y) := by
    filter_upwards [hwK] with y hEq
    rw [hEq]
  have hWconvK : Tendsto (fun j => eLpNorm (fun y => Wavg j y-w y)
      p.q (volume.restrict K)) atTop (𝓝 0) := by
    apply hWconv.congr'
    exact Eventually.of_forall fun j => eLpNorm_congr_ae (hWeq j).symm
  have hGconvK : Tendsto (fun j => eLpNorm (fun y => Gavg j y-g y)
      p.q (volume.restrict K)) atTop (𝓝 0) := by
    apply hGconv.congr'
    exact Eventually.of_forall fun j => eLpNorm_congr_ae (by
      filter_upwards [hgK] with y hEq
      rw [hEq])
  have hFconvK : Tendsto (fun j => eLpNorm (fun y => Favg j y-F y)
      p.dual.q (volume.restrict K)) atTop (𝓝 0) := by
    apply hFconv.congr'
    exact Eventually.of_forall fun j => eLpNorm_congr_ae (by
      filter_upwards [hFK] with y hEq
      rw [hEq])
  have hraw := huRaw.signed_cutoff_pairing_tendsto_compact hU hvRaw K hK hKU
    (ζ := ζB) (ε := k) (ws := Wavg) (Ds := Gavg) (Fs := Favg)
    hWmemK hGmemK hFmemK hWconvK hGconvK hFconvK
  simpa only [ζB, Wavg, Gavg, Favg, w, g, F] using hraw

end Wiener.Necessity

namespace Wiener.Necessity
open LocalEnergy.Weak

/-- The complementary cutoff-gradient part of the actual cap test also
converges in the original mixed-flux pairing. -/
private theorem original_whole_space_signed_cap_cutoff_flux_pairing_limit
    {n : ℕ} (p : PParabolic.Exponent) {a c k : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c v Gv)
    (ζ : PParabolic.Space n × ℝ → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hcζ : HasCompactSupport ζ) (K : Set (PParabolic.Space n × ℝ))
    (hK : IsCompact K) (hKU : K ⊆ PParabolic.spaceTimeCylinder (univ : Set (PParabolic.Space n)) a c)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0))
    (hk : 0 < k) :
    let w : PParabolic.Space n × ℝ → ℝ := fun y => u y-v y
    let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)
    let FExt := (univ ×ˢ Ioo a c).indicator F
    let wExt := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c w
    let Favg : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j y =>
      PParabolic.HilbertVec.ofVec fun i => PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => FExt (y.1,t) i) y.2
    Tendsto (fun j => ∫ y in K, inner ℝ (Favg j y)
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k
        (PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => wExt (y.1,t)) y.2) •
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y)) atTop
      (𝓝 (∫ y in K, inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (w y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y))) := by
  let U := PParabolic.spaceTimeCylinder (univ : Set (PParabolic.Space n)) a c
  let w : PParabolic.Space n × ℝ → ℝ := fun y => u y-v y
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)
  let FExt := (univ ×ˢ Ioo a c).indicator F
  let wExt := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c w
  let Favg : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j y =>
    PParabolic.HilbertVec.ofVec fun i => PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => FExt (y.1,t) i) y.2
  have hw : MemLp w p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) :=
    hu.value_memLp.sub hv.value_memLp
  have hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) :=
    (PParabolic.Equation.Internal.memLp_pFlux p hu.gradient_memLp).sub (PParabolic.Equation.Internal.memLp_pFlux p hv.gradient_memLp)
  have hwExt : MemLp wExt p.q volume := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp w hw
    simpa only [Measure.volume_eq_prod, Measure.restrict_univ, wExt] using h
  have hFExt : MemLp FExt p.dual.q volume := by
    have h := PParabolic.Comparison.Internal.memLp_zero_time_extension (D := (univ : Set (PParabolic.Space n)))
      a c p.dual.q F hF
    simpa only [Measure.volume_eq_prod, Measure.restrict_univ, FExt] using h
  let Wavg : ℕ → PParabolic.Space n × ℝ → ℝ := fun j y =>
    PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => wExt (y.1,t)) y.2
  let Fboch : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j y =>
    PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => FExt (y.1,t)) y.2
  have hFboch (j : ℕ) : MemLp (Fboch j) p.dual.q volume := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_joint_vector_average
      (volume : Measure (PParabolic.Space n)) p.dual hFExt (hs j)
    simpa only [Measure.volume_eq_prod, Fboch] using h
  have hFae (j : ℕ) : Fboch j =ᵐ[volume] Favg j := by
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.movingTimeAverage_hilbertVec_coord_ae
      (volume : Measure (PParabolic.Space n)) p.dual hFExt (s j)] with y hy
    apply PiLp.ext
    intro i
    change PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => FExt (y.1,t)) y.2 i = _
    rw [hy i]
  have hFavgmem (j : ℕ) : MemLp (Favg j) p.dual.q volume := (hFboch j).ae_eq (hFae j)
  have hWavgmem (j : ℕ) : MemLp (Wavg j) p.q volume := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage
      (volume : Measure (PParabolic.Space n)) p hwExt (hs j)
    simpa only [Measure.volume_eq_prod, Wavg] using h
  have hWconv0 := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_average_sub (volume : Measure (PParabolic.Space n)) p hwExt hs hst
  have hFconv0 := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_vector_average_sub
    (volume : Measure (PParabolic.Space n)) p.dual hFExt hs hst
  have hWconv : Tendsto (fun j => eLpNorm (fun y => Wavg j y-wExt y)
      p.q (volume.restrict K)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hWconv0
      (fun _ => zero_le)
    intro j
    simpa only [Measure.volume_eq_prod, Wavg] using
      (eLpNorm_mono_measure (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s j)
        (fun t => wExt (y.1,t)) y.2-wExt y) Measure.restrict_le_self)
  have hFconvB : Tendsto (fun j => eLpNorm (fun y => Fboch j y-FExt y)
      p.dual.q (volume.restrict K)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hFconv0
      (fun _ => zero_le)
    intro j
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hFaeK (j : ℕ) : Fboch j =ᵐ[volume.restrict K] Favg j :=
    ae_mono Measure.restrict_le_self (hFae j)
  have hFconv : Tendsto (fun j => eLpNorm (fun y => Favg j y-FExt y)
      p.dual.q (volume.restrict K)) atTop (𝓝 0) := by
    apply hFconvB.congr'
    exact Eventually.of_forall fun j => eLpNorm_congr_ae
      ((hFaeK j).sub EventuallyEq.rfl)
  have hWmemK (j : ℕ) : MemLp (Wavg j) p.q (volume.restrict K) :=
    (hWavgmem j).mono_measure Measure.restrict_le_self
  have hFmemK (j : ℕ) : MemLp (Favg j) p.dual.q (volume.restrict K) :=
    (hFavgmem j).mono_measure Measure.restrict_le_self
  have hwK : wExt =ᵐ[volume.restrict K] w := by
    apply (ae_restrict_iff' hK.measurableSet).2
    filter_upwards with y hy
    change (univ ×ˢ Ioo a c).indicator w y = w y
    exact Set.indicator_of_mem (hKU hy) w
  have hFK : FExt =ᵐ[volume.restrict K] F := by
    apply (ae_restrict_iff' hK.measurableSet).2
    filter_upwards with y hy
    exact Set.indicator_of_mem (hKU hy) F
  have hTzero : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k 0 = 0 := by
    simp [PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation, hk.le]
  have hwLimK : MemLp w p.q (volume.restrict K) :=
    (hwExt.mono_measure Measure.restrict_le_self).ae_eq hwK
  have hTlim : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (w y)) p.q
      (volume.restrict K) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.signedTruncation_lipschitz k).comp_memLp hTzero hwLimK
  have hWconvK : Tendsto (fun j => eLpNorm (fun y => Wavg j y-w y)
      p.q (volume.restrict K)) atTop (𝓝 0) := by
    apply hWconv.congr'
    exact Eventually.of_forall fun j => eLpNorm_congr_ae (by
      filter_upwards [hwK] with y hEq
      rw [hEq])
  have hFconvK : Tendsto (fun j => eLpNorm (fun y => Favg j y-F y)
      p.dual.q (volume.restrict K)) atTop (𝓝 0) := by
    apply hFconv.congr'
    exact Eventually.of_forall fun j => eLpNorm_congr_ae (by
      filter_upwards [hFK] with y hEq
      rw [hEq])
  have hTmem (j : ℕ) : MemLp
      (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (Wavg j y)) p.q (volume.restrict K) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.signedTruncation_lipschitz k).comp_memLp hTzero (hWmemK j)
  have hTconv : Tendsto (fun j => eLpNorm
      (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (Wavg j y)-PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (w y))
      p.q (volume.restrict K)) atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hWconvK (C := 1)
    intro j
    filter_upwards with y
    have hh := (PParabolic.Equation.Internal.LocalEnergy.Weak.signedTruncation_lipschitz k).dist_le_mul (Wavg j y) (w y)
    simpa [Real.dist_eq, Real.norm_eq_abs] using hh
    exact fun j => ((hTmem j).sub hTlim).aestronglyMeasurable
  have hgradZ : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ) ∞ (volume.restrict K) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hζ hcζ ∞ volume).mono_measure Measure.restrict_le_self
  have hgradC := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 (hζ.of_le (by simp))
  have hgradSupport := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcζ
  obtain ⟨B,hB⟩ := hgradC.norm.bddAbove_range_of_hasCompactSupport hgradSupport.norm
  let C := max B 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hgradBound : ∀ y, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y‖ ≤ C := by
    intro y
    exact (hB (mem_range_self y)).trans (le_max_left _ _)
  let Davg : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j y =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (Wavg j y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y
  let Dorig : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (w y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y
  have hDavg (j : ℕ) : MemLp (Davg j) p.q (volume.restrict K) := by
    change MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (Wavg j y) •
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y) p.q (volume.restrict K)
    exact (hTmem j).smul hgradZ
  have hDorig : MemLp Dorig p.q (volume.restrict K) := hTlim.smul hgradZ
  have hDconv : Tendsto (fun j => eLpNorm (fun y => Davg j y-Dorig y)
      p.q (volume.restrict K)) atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hTconv (C := C)
    intro j
    filter_upwards with y
    dsimp only [Davg,Dorig]
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    calc
      |PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (Wavg j y)-PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (w y)| *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y‖ ≤
        |PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (Wavg j y)-PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (w y)| * C :=
          mul_le_mul_of_nonneg_left (hgradBound y) (abs_nonneg _)
      _ = C * |PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (Wavg j y)-PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (w y)| := by ring
    exact fun j => ((hDavg j).sub hDorig).aestronglyMeasurable
  have hlim := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_strong_pair p
    (F := F) (D := Dorig) (Fs := Favg) (Ds := Davg)
    ((hFExt.mono_measure Measure.restrict_le_self).ae_eq hFK)
    hDorig hFmemK hDavg hFconvK hDconv
  simpa only [Davg,Dorig,Favg,F,w] using hlim

end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.Necessity
open LocalEnergy.Weak

/-- The spatial-cutoff flux error for the original mixed equation vanishes
for the literal level test T_k(w), with only the original whole-space energy. -/
private theorem original_mixed_cap_cutoff_error_tendsto_zero
    {n : ℕ} (p : PParabolic.Exponent) {a c k : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c v Gv)
    (hk : 0 < k) {R : ℕ → ℝ} (hRpos : ∀ j, 0 < R j)
    (hRtop : Tendsto R atTop atTop) (chi : ℕ → PParabolic.Space n → ℝ)
    (hchi : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (chi j))
    (C : ℝ) (hC : 0 ≤ C)
    (hgrad : ∀ j x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (chi j) x‖ ≤ C/R j) :
    Tendsto (fun j => ∫ y,
      inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (u y-v y) • PParabolic.FunctionSpaces.smoothSpatialGradient (chi j) y.1)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) atTop (𝓝 0) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) a c
  let w : PParabolic.Space n × ℝ → ℝ := fun y => u y-v y
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)
  let T : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (w y)
  have hF : MemLp F p.dual.q μ :=
    (PParabolic.Equation.Internal.memLp_pFlux p hu.gradient_memLp).sub (PParabolic.Equation.Internal.memLp_pFlux p hv.gradient_memLp)
  have hw : MemLp w p.q μ := hu.value_memLp.sub hv.value_memLp
  have hTzero : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k 0 = 0 := by
    simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation, min_eq_left hk.le,
      max_eq_right (neg_nonpos.mpr hk.le)]
  have hT : MemLp T p.q μ := by
    change MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (w y)) p.q μ
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.signedTruncation_lipschitz k).comp_memLp hTzero hw
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hbase : Integrable (fun y => ‖F y‖ * |T y|) μ := hF.norm.integrable_mul hT.norm
  let A : ℝ := ∫ y, ‖F y‖ * |T y| ∂μ
  have hcoef : Tendsto (fun j => C/R j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hRtop
  have hbound (j : ℕ) :
      |∫ y, inner ℝ (F y) (T y • PParabolic.FunctionSpaces.smoothSpatialGradient (chi j) y.1) ∂μ| ≤
        (C/R j)*A := by
    have hg : AEStronglyMeasurable
        (fun y : PParabolic.Space n × ℝ => PParabolic.FunctionSpaces.smoothSpatialGradient (chi j) y.1) μ :=
      ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
        ((hchi j).of_le (by simp) : ContDiff ℝ 1 (chi j))).comp continuous_fst).aestronglyMeasurable
    have h := inner_cutoff_error_integral_bound μ p hF hT hg C (R j) hC (hRpos j)
      (fun y => hgrad j y.1)
    simpa only [A,T,F,w] using h.2
  have hprod : Tendsto (fun j => (C/R j)*A) atTop (𝓝 0) := by
    simpa only [zero_mul] using hcoef.mul tendsto_const_nhds
  have habs : Tendsto (fun j => |∫ y,
      inner ℝ (F y) (T y • PParabolic.FunctionSpaces.smoothSpatialGradient (chi j) y.1) ∂μ|) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod
      (fun _ => abs_nonneg _)
    exact fun j => hbound j
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs, sub_zero, T, F, w] using habs

end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.Necessity
open LocalEnergy.Weak

/-- With finite extended mass, the original bounded source and the capped
Steklov test pass to the zero-width limit on the whole-space carrier. -/
private theorem original_whole_space_forcing_cap_pairing_limit
    {n : ℕ} (p : PParabolic.Exponent) {a c k : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c v Gv)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hfTop : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (hfNonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ f y)
    (hfMass : (∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) ≠ ⊤)
    (ζ : PParabolic.Space n × ℝ → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hcζ : HasCompactSupport ζ) {s : ℕ → ℝ}
    (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) (hk : 0 < k) :
    let w : PParabolic.Space n × ℝ → ℝ := fun y => u y-v y
    let wExt := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c w
    let fExt := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c f
    let Wavg : ℕ → PParabolic.Space n × ℝ → ℝ := fun j y =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a c w y
    let Bavg : ℕ → PParabolic.Space n × ℝ → ℝ := fun j y =>
      PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => fExt (y.1,t)) y.2
    Tendsto (fun j => ∫ y, Bavg j y * (ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (Wavg j y)) ∂volume)
      atTop (𝓝 (∫ y, fExt y * (ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (wExt y)) ∂volume)) := by
  let w : PParabolic.Space n × ℝ → ℝ := fun y => u y-v y
  let wExt := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c w
  let fExt := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c f
  let Wavg : ℕ → PParabolic.Space n × ℝ → ℝ := fun j y =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a c w y
  let Bavg : ℕ → PParabolic.Space n × ℝ → ℝ := fun j y =>
    PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => fExt (y.1,t)) y.2
  let Zavg : ℕ → PParabolic.Space n × ℝ → ℝ := fun j y =>
    ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (Wavg j y)
  let Z : PParabolic.Space n × ℝ → ℝ := fun y =>
    ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (wExt y)
  have hf : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) :=
    bounded_finite_source_memLp hfTop hfNonneg hfMass p.dual
  have hfExt : MemLp fExt p.dual.q volume := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp f hf
    simpa only [Measure.volume_eq_prod, Measure.restrict_univ, fExt] using h
  have hw : MemLp w p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) :=
    hu.value_memLp.sub hv.value_memLp
  have hwExt : MemLp wExt p.q volume := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp w hw
    simpa only [Measure.volume_eq_prod, Measure.restrict_univ, wExt] using h
  have hWconv0 := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_average_sub (volume : Measure (PParabolic.Space n)) p hwExt hs hst
  have hWconv : Tendsto (fun j => eLpNorm (fun y => Wavg j y-wExt y) p.q volume)
      atTop (𝓝 0) := by
    simpa only [Wavg, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue, Measure.volume_eq_prod, wExt] using hWconv0
  have hWmem (j : ℕ) : MemLp (Wavg j) p.q volume := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage
      (volume : Measure (PParabolic.Space n)) p hwExt (hs j)
    simpa only [Measure.volume_eq_prod, Wavg, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue, wExt] using h
  have hTzero : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k 0 = 0 := by
    simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation, min_eq_left hk.le,
      max_eq_right (neg_nonpos.mpr hk.le)]
  have hTlim : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (wExt y)) p.q volume :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.signedTruncation_lipschitz k).comp_memLp hTzero hwExt
  have hTavg (j : ℕ) : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (Wavg j y)) p.q volume :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.signedTruncation_lipschitz k).comp_memLp hTzero (hWmem j)
  have hTconv : Tendsto (fun j => eLpNorm
      (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (Wavg j y)-PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (wExt y)) p.q volume)
      atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hWconv (C := 1)
    intro j
    filter_upwards with y
    have hdist := (PParabolic.Equation.Internal.LocalEnergy.Weak.signedTruncation_lipschitz k).dist_le_mul (Wavg j y) (wExt y)
    simpa [Real.dist_eq, Real.norm_eq_abs] using hdist
    exact fun j => ((hTavg j).sub hTlim).aestronglyMeasurable
  have hζtop : MemLp ζ ∞ volume := hζ.continuous.memLp_of_hasCompactSupport hcζ
  obtain ⟨B,hB⟩ := hζ.continuous.norm.bddAbove_range_of_hasCompactSupport hcζ.norm
  let C := max B 0
  have hζbound : ∀ y, |ζ y| ≤ C := by
    intro y
    exact (hB (Set.mem_range_self y)).trans (le_max_left _ _)
  have hZavg (j : ℕ) : MemLp (Zavg j) p.q volume := by
    exact hζtop.fun_mul (hTavg j)
  have hZ : MemLp Z p.q volume := by
    exact hζtop.fun_mul hTlim
  have hZconv : Tendsto (fun j => eLpNorm (fun y => Zavg j y-Z y) p.q volume)
      atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hTconv (C := C)
      (hf := fun j => ((hZavg j).sub hZ).aestronglyMeasurable)
    intro j
    filter_upwards with y
    simp only [Pi.sub_apply, Zavg, Z]
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    calc
      |ζ y| * |PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (Wavg j y)-PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (wExt y)| ≤
          C * |PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (Wavg j y)-PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (wExt y)| :=
        mul_le_mul_of_nonneg_right (hζbound y) (abs_nonneg _)
      _ = C * ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (Wavg j y)-PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (wExt y)‖ := by
        rw [Real.norm_eq_abs]
  have hBavg (j : ℕ) : MemLp (Bavg j) p.dual.q volume := by
    change MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => fExt (y.1,t)) y.2)
      p.dual.q volume
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage volume p.dual hfExt (hs j)
  have hBconv0 := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_average_sub (volume : Measure (PParabolic.Space n)) p.dual hfExt hs hst
  have hBconv : Tendsto (fun j => eLpNorm (fun y => Bavg j y-fExt y) p.dual.q volume)
      atTop (𝓝 0) := by
    simpa only [Bavg, Measure.volume_eq_prod, fExt] using hBconv0
  have hpair := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_integral_mul_of_strong_pair p
    hfExt hZ hBavg (fun j => hZavg j) hBconv hZconv
  simpa only [Bavg,Zavg,Z,Function.comp_def] using hpair

end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff CompactlySupported BoundedContinuousFunction

namespace Wiener.Necessity
open LocalEnergy.Weak

/-- The zero-width cap identity obtained by passing the actual original mixed
equation through its primitive, both flux pairings, and forcing pairings. -/
private theorem original_whole_space_mixed_forced_cap_identity_limit
    {n : ℕ} (p : PParabolic.Exponent) {a c : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
      MemLp (fun x => u (x,t)) 2 volume ∧ MemLp (fun x => v (x,t)) 2 volume ∧
      (∫ x, |u (x,t)|^2) + (∫ x, |v (x,t)|^2) ≤ C)
    (huBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |u y| ≤ B)
    (hvBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |v y| ≤ B)
    (horder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ u y-v y)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hfTop : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (hfNonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ f y)
    (hfMass : (∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) ≠ ⊤)
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder univ a c),
      (∫ y, -(u y-v y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) = ∫ y, f y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c)
    (ζ : PParabolic.Space n × ℝ → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hcζ : HasCompactSupport ζ) (hζ0 : ∀ y, 0 ≤ ζ y)
    {k : ℝ} (hk : 0 < k)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0))
    (hsζ : ∀ j, tsupport ζ ⊆ PParabolic.spaceTimeCylinder univ a (c-s j)) :
    let w : PParabolic.Space n × ℝ → ℝ := fun y => u y-v y
    let wExt := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c w
    let fExt := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c f
    let K := tsupport ζ
    let ζB : (PParabolic.Space n × ℝ) →ᵇ ℝ :=
      (⟨⟨ζ,hζ.continuous⟩,hcζ⟩ : C_c(PParabolic.Space n × ℝ,ℝ)).toBoundedContinuousFunction
    (-(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (wExt y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y ∂volume) +
      (∫ y in K, if |w y| < k then ζB y *
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (Gu y-Gv y) else 0) +
      (∫ y in K, inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (w y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y))) =
      ∫ y, fExt y * (ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (wExt y)) ∂volume := by
  let w : PParabolic.Space n × ℝ → ℝ := fun y => u y-v y
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)
  let wExt := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c w
  let fExt := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c f
  let FExt := (univ ×ˢ Ioo a c).indicator F
  let gExt := (univ ×ˢ Ioo a c).indicator (fun y => Gu y-Gv y)
  let K := tsupport ζ
  let ζB : (PParabolic.Space n × ℝ) →ᵇ ℝ :=
    (⟨⟨ζ,hζ.continuous⟩,hcζ⟩ : C_c(PParabolic.Space n × ℝ,ℝ)).toBoundedContinuousFunction
  let Wavg : ℕ → PParabolic.Space n × ℝ → ℝ := fun j y =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a c w y
  let Gavg : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j y =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a c (fun z => Gu z-Gv z) y
  let GavgV : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j y =>
    PParabolic.HilbertVec.ofVec fun i => PParabolic.Analysis.Internal.movingTimeAverage (s j)
      (fun t => (gExt (y.1,t)).ofLp i) y.2
  let Favg : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j y =>
    PParabolic.HilbertVec.ofVec fun i => PParabolic.Analysis.Internal.movingTimeAverage (s j)
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c
        (fun z => (PParabolic.Equation.pFlux p (Gu z)-PParabolic.Equation.pFlux p (Gv z)).ofLp i) (y.1,t)) y.2
  let FavgV : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j y =>
    PParabolic.HilbertVec.ofVec fun i => PParabolic.Analysis.Internal.movingTimeAverage (s j)
      (fun t => (FExt (y.1,t)).ofLp i) y.2
  let Bavg : ℕ → PParabolic.Space n × ℝ → ℝ := fun j y =>
    PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => fExt (y.1,t)) y.2
  let mask : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j y =>
    if |Wavg j y| < k then Gavg j y else 0
  let maskV : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j y =>
    if |Wavg j y| < k then GavgV j y else 0
  let main : ℕ → PParabolic.Space n × ℝ → ℝ := fun j y =>
    ζB y * inner ℝ (Favg j y) (mask j y)
  let mainV : ℕ → PParabolic.Space n × ℝ → ℝ := fun j y =>
    ζB y * inner ℝ (FavgV j y) (maskV j y)
  let cutoff : ℕ → PParabolic.Space n × ℝ → ℝ := fun j y =>
    inner ℝ (Favg j y)
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (Wavg j y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y)
  let cutoffV : ℕ → PParabolic.Space n × ℝ → ℝ := fun j y =>
    inner ℝ (FavgV j y)
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (Wavg j y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y)
  have hK : IsCompact K := hcζ.isCompact
  have hKU : K ⊆ PParabolic.spaceTimeCylinder (univ : Set (PParabolic.Space n)) a c := by
    intro y hy
    rcases hsζ 0 hy with ⟨hspace,ht⟩
    rcases ht with ⟨hl,hu⟩
    exact ⟨hspace,⟨hl,lt_trans hu (by linarith [hs 0])⟩⟩
  have hw : MemLp w p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) := hu.value_memLp.sub hv.value_memLp
  have hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) :=
    (PParabolic.Equation.Internal.memLp_pFlux p hu.gradient_memLp).sub (PParabolic.Equation.Internal.memLp_pFlux p hv.gradient_memLp)
  have hwExt : MemLp wExt p.q volume := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp w hw
    simpa only [Measure.volume_eq_prod,Measure.restrict_univ,wExt] using h
  have hFExt : MemLp FExt p.dual.q volume := by
    have h := PParabolic.Comparison.Internal.memLp_zero_time_extension (D := (univ : Set (PParabolic.Space n)))
      a c p.dual.q F hF
    simpa only [Measure.volume_eq_prod,Measure.restrict_univ,FExt] using h
  have hFboch (j : ℕ) : MemLp
      (fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => FExt (y.1,t)) y.2)
      p.dual.q volume := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_joint_vector_average
      (volume : Measure (PParabolic.Space n)) p.dual hFExt (hs j)
    simpa only [Measure.volume_eq_prod] using h
  have hFavgVae (j : ℕ) :
      (fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => FExt (y.1,t)) y.2)
        =ᵐ[volume] FavgV j := by
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.movingTimeAverage_hilbertVec_coord_ae
      (volume : Measure (PParabolic.Space n)) p.dual hFExt (s j)] with y hy
    apply PiLp.ext
    intro i
    change PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => FExt (y.1,t)) y.2 i = _
    rw [hy i]
  have hFavgAe (j : ℕ) : FavgV j =ᵐ[volume] Favg j := by
    filter_upwards with y
    apply PiLp.ext
    intro i
    change PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => (FExt (y.1,t)).ofLp i) y.2 =
      PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c
        (fun z => (PParabolic.Equation.pFlux p (Gu z)-PParabolic.Equation.pFlux p (Gv z)).ofLp i) (y.1,t)) y.2
    apply congrArg (fun φ : ℝ → ℝ => PParabolic.Analysis.Internal.movingTimeAverage (s j) φ y.2)
    funext t
    by_cases ht : (y.1,t) ∈ univ ×ˢ Ioo a c
    · simp [FExt,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,F,ht]
    · simp [FExt,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,F,ht]
  have hFae (j : ℕ) : FavgV j =ᵐ[volume] Favg j := hFavgAe j
  have hFm (j : ℕ) : MemLp (Favg j) p.dual.q volume :=
    ((hFboch j).ae_eq (hFavgVae j)).ae_eq (hFavgAe j)
  have hg : MemLp (fun y => Gu y-Gv y) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) :=
    hu.gradient_memLp.sub hv.gradient_memLp
  have hgExt : MemLp gExt p.q volume := by
    have h := PParabolic.Comparison.Internal.memLp_zero_time_extension (D := (univ : Set (PParabolic.Space n)))
      a c p.q (fun y => Gu y-Gv y) hg
    simpa only [Measure.volume_eq_prod,Measure.restrict_univ,gExt] using h
  have hζtop : MemLp ζ ∞ volume := hζ.continuous.memLp_of_hasCompactSupport hcζ
  have hgradζtop : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ) ∞ volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hζ hcζ ∞ volume
  have hPrim := original_whole_space_signedPrimitive_average_pairing_limit
    p u v Gu Gv hu hv hL2 hk ζ hζ hcζ hs hst
  have hMain := original_whole_space_signed_cap_flux_pairing_limit
    p u v Gu Gv hu hv ζ hζ hcζ K hK hKU (k := k) hs hst
  have hCut := original_whole_space_signed_cap_cutoff_flux_pairing_limit
    p u v Gu Gv hu hv ζ hζ hcζ K hK hKU hs hst hk
  have hForce := original_whole_space_forcing_cap_pairing_limit
    p u v Gu Gv hu hv f hfTop hfNonneg hfMass ζ hζ hcζ hs hst hk
  have hζzero (y : PParabolic.Space n × ℝ) (hy : y ∉ K) : ζ y = 0 :=
    image_eq_zero_of_notMem_tsupport hy
  have hgradzero (y : PParabolic.Space n × ℝ) (hy : y ∉ K) : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y = 0 := by
    apply PiLp.ext
    intro i
    change fderiv ℝ ζ y (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
    rw [fderiv_of_notMem_tsupport ℝ hy,zero_apply]
  have hmainK (j : ℕ) : ∫ y, main j y ∂volume = ∫ y in K, main j y := by
    rw [← integral_indicator hK.measurableSet]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ K
    · simp [hy]
    · simp [main,ζB,hy,hζzero y hy]
  have hcutK (j : ℕ) : ∫ y, cutoff j y ∂volume = ∫ y in K, cutoff j y := by
    rw [← integral_indicator hK.measurableSet]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ K
    · simp [hy]
    · simp [cutoff,hy,hgradzero y hy]
  have hMainSeqV : Tendsto (fun j => ∫ y in K, mainV j y) atTop
      (𝓝 (∫ y in K, ζB y * (if |w y| < k then inner ℝ (F y) (Gu y-Gv y) else 0))) := by
    have h := hMain.2
    change Tendsto (fun j => ∫ y in K, mainV j y) atTop _ at h
    exact h
  have hGavgVae (j : ℕ) : GavgV j =ᵐ[volume] Gavg j := by
    filter_upwards with y
    apply PiLp.ext
    intro i
    change PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => (gExt (y.1,t)).ofLp i) y.2 =
      PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c
        (fun z => (Gu z-Gv z).ofLp i) (y.1,t)) y.2
    apply congrArg (fun φ : ℝ → ℝ => PParabolic.Analysis.Internal.movingTimeAverage (s j) φ y.2)
    funext t
    by_cases ht : (y.1,t) ∈ univ ×ˢ Ioo a c
    · simp [gExt,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,ht]
    · simp [gExt,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,ht]
  have hmainEq (j : ℕ) : ∫ y in K, mainV j y = ∫ y in K, main j y := by
    apply integral_congr_ae
    filter_upwards [ae_mono Measure.restrict_le_self (hFae j),
      ae_mono Measure.restrict_le_self (hGavgVae j)] with y hF hG
    simp [mainV,main,maskV,mask,hF,hG]
  have hMainSeq : Tendsto (fun j => ∫ y in K, main j y) atTop
      (𝓝 (∫ y in K, ζB y * (if |w y| < k then inner ℝ (F y) (Gu y-Gv y) else 0))) := by
    apply hMainSeqV.congr'
    filter_upwards with j
    exact hmainEq j
  have hMainSeq' : Tendsto (fun j => ∫ y in K, main j y) atTop
      (𝓝 (∫ y in K, if |w y| < k then ζB y * inner ℝ (F y) (Gu y-Gv y) else 0)) := by
    simpa only [mul_ite,mul_zero] using hMainSeq
  have hmainConv : Tendsto (fun j => ∫ y, main j y ∂volume) atTop
      (𝓝 (∫ y in K, ζB y * (if |w y| < k then inner ℝ (F y) (Gu y-Gv y) else 0))) := by
    apply hMainSeq.congr'
    filter_upwards with j
    exact (hmainK j).symm
  have hCutSeqV : Tendsto (fun j => ∫ y in K, cutoffV j y) atTop
      (𝓝 (∫ y in K, inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (u y-v y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y))) := by
    have h := hCut
    change Tendsto (fun j => ∫ y in K, cutoffV j y) atTop _ at h
    exact h
  have hcutEq (j : ℕ) : ∫ y in K, cutoffV j y = ∫ y in K, cutoff j y := by
    apply integral_congr_ae
    filter_upwards [ae_mono Measure.restrict_le_self (hFae j)] with y hy
    simp [cutoffV,cutoff,hy]
  have hCutSeq : Tendsto (fun j => ∫ y in K, cutoff j y) atTop
      (𝓝 (∫ y in K, inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (u y-v y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y))) := by
    apply hCutSeqV.congr'
    filter_upwards with j
    exact hcutEq j
  have hcutConv : Tendsto (fun j => ∫ y, cutoff j y ∂volume) atTop
      (𝓝 (∫ y in K, inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (u y-v y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y))) := by
    apply hCutSeq.congr'
    filter_upwards with j
    exact (hcutK j).symm
  have hPrimNeg : Tendsto (fun j => -(∫ y,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (Wavg j y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y ∂volume)) atTop
      (𝓝 (-∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (wExt y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y ∂volume)) := by
    have h := hPrim.neg
    simpa [Wavg,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue,wExt,w] using h
  have hForcingConv : Tendsto (fun j => ∫ y,
      Bavg j y * (ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (Wavg j y)) ∂volume) atTop
      (𝓝 (∫ y, fExt y * (ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (wExt y)) ∂volume)) := by
    simpa [Bavg,Wavg,wExt,fExt,w,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue] using hForce
  have hLHSconv : Tendsto (fun j =>
      -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (Wavg j y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y ∂volume) +
        (∫ y in K, main j y) + (∫ y in K, cutoff j y)) atTop
      (𝓝 ((-∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (wExt y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y ∂volume) +
        (∫ y in K, if |w y| < k then ζB y * inner ℝ (F y) (Gu y-Gv y) else 0) +
        (∫ y in K, inner ℝ (F y)
          (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (w y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y)))) := by
    exact (hPrimNeg.add hMainSeq').add hCutSeq
  have hCapEq (j : ℕ) :
      -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (Wavg j y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y ∂volume) +
        (∫ y in K, main j y) + (∫ y in K, cutoff j y) =
      ∫ y, Bavg j y * (ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (Wavg j y)) ∂volume := by
    rcases original_whole_space_mixed_forced_cap_steklov_distribution
      p u v Gu Gv hu hv hL2 huBound hvBound horder f hfTop hequation
      (hs j) ζ hζ hcζ (hsζ j) hζ0 hk with ⟨hJ,hFluxInt,hSource,hEq⟩
    let W := Wavg j
    let A := Gavg j
    let C : Fin n → PParabolic.Space n × ℝ → ℝ := fun i y => Favg j y i
    let z := fun y => ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y)
    let gtest := fun y => ζ y • (if |W y| < k then A y else 0) +
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y
    have hpoint : (fun y => ∑ i, C i y * gtest y i) =
        fun y => main j y + cutoff j y := by
      funext y
      calc
        _ = inner ℝ (Favg j y) (gtest y) :=
          PParabolic.Equation.Internal.LocalEnergy.Weak.sum_coordinates_eq_inner (Favg j y) (gtest y)
        _ = main j y + cutoff j y := by
          dsimp [main,cutoff,mask,gtest]
          rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
          rfl
    have hmainI : Integrable (main j) volume := by
      have hFmem := hFm j
      have hWm : MemLp (Wavg j) p.q volume := by
        have hm := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage
          (volume : Measure (PParabolic.Space n)) p hwExt (hs j)
        rw [Measure.volume_eq_prod]
        change MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage (s j)
          (fun t => wExt (y.1,t)) y.2) p.q volume
        exact hm
      have hGboch := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_joint_vector_average
        (volume : Measure (PParabolic.Space n)) p hgExt (hs j)
      have hGae : (fun y : PParabolic.Space n × ℝ =>
          PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => gExt (y.1,t)) y.2) =ᵐ[volume] Gavg j := by
        filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.movingTimeAverage_hilbertVec_coord_ae
          (volume : Measure (PParabolic.Space n)) p hgExt (s j)] with y hy
        apply PiLp.ext
        intro i
        change PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => gExt (y.1,t)) y.2 i =
          PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c
            (fun z => (Gu z-Gv z).ofLp i) (y.1,t)) y.2
        rw [hy i]
        apply congrArg (fun φ : ℝ → ℝ => PParabolic.Analysis.Internal.movingTimeAverage (s j) φ y.2)
        funext t
        by_cases ht : (y.1,t) ∈ univ ×ˢ Ioo a c
        · simp [gExt,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,ht]
        · simp [gExt,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,ht]
      have hGm : MemLp (Gavg j) p.q volume := hGboch.ae_eq hGae
      have hmask : MemLp (mask j) p.q volume := by
        have hmaskMeas : NullMeasurableSet {y | |Wavg j y| < k} volume :=
          nullMeasurableSet_lt hWm.aestronglyMeasurable.norm.aemeasurable aemeasurable_const
        apply (hGm.indicator hmaskMeas).ae_eq
        exact Eventually.of_forall fun y => by simp [mask, Set.indicator_apply]
      have hζeq : ζB =ᵐ[volume] ζ := by
        filter_upwards with y
        rfl
      have hζtop' : MemLp ζB ∞ volume := hζtop.ae_eq hζeq.symm
      have hmainVec : MemLp (fun y => ζB y • mask j y) p.q volume := hζtop'.smul hmask
      have hi := PParabolic.Analysis.Internal.integrable_dual_inner p hFmem hmainVec
      apply hi.congr
      filter_upwards with y
      simp only [main,real_inner_smul_right]
    have hcutI : Integrable (cutoff j) volume := by
      have hFmem := hFm j
      have hWm : MemLp (Wavg j) p.q volume := by
        have hm := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage
          (volume : Measure (PParabolic.Space n)) p hwExt (hs j)
        rw [Measure.volume_eq_prod]
        change MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage (s j)
          (fun t => wExt (y.1,t)) y.2) p.q volume
        exact hm
      have hTzero : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k 0 = 0 := by
        simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation,min_eq_left hk.le,
          max_eq_right (neg_nonpos.mpr hk.le)]
      have hTm := (PParabolic.Equation.Internal.LocalEnergy.Weak.signedTruncation_lipschitz k).comp_memLp hTzero hWm
      have hcutVec : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (Wavg j y) •
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y) p.q volume := hTm.smul hgradζtop
      have hi := PParabolic.Analysis.Internal.integrable_dual_inner p hFmem hcutVec
      exact hi.congr (Filter.Eventually.of_forall fun y => rfl)
    have hsum : ∫ y, ∑ i, C i y * gtest y i ∂volume =
        (∫ y, main j y ∂volume) + ∫ y, cutoff j y ∂volume := by
      calc
        _ = ∫ y, main j y + cutoff j y ∂volume := by
          apply integral_congr_ae
          exact ae_of_all _ fun y => congrFun hpoint y
        _ = _ := integral_add hmainI hcutI
    have hsumI : Integrable (fun y => main j y + cutoff j y) volume := hmainI.add hcutI
    have hEqFlux : ∫ y, (fun y => ∑ i, C i y * gtest y i) y ∂volume =
        (∫ y, main j y ∂volume) + ∫ y, cutoff j y ∂volume := by
      rw [hpoint,integral_add hmainI hcutI]
    have hEqBase : ∫ y, -(PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (Wavg j y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y) +
        ∑ i, C i y * gtest y i ∂volume =
        ∫ y, Bavg j y * (ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (Wavg j y)) ∂volume := by
      simpa only [Wavg,W,Gavg,A,C,z,gtest,Bavg,Favg,F,wExt,w,fExt,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension] using hEq
    have hJ' : Integrable
        (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (Wavg j y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y) volume := by
      simpa [Wavg,wExt,w,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue] using hJ
    have hFluxInt' : Integrable (fun y => ∑ i, C i y * gtest y i) volume := by
      simpa only [C,gtest,A,Wavg,W,Gavg,Favg,F,wExt,w,fExt,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension] using hFluxInt
    have hsum' : ∫ y, ∑ i, C i y * gtest y i ∂volume =
        (∫ y, main j y ∂volume) + ∫ y, cutoff j y ∂volume := by
      exact hsum
    have hneg : -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (Wavg j y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y ∂volume) =
        ∫ y, -(PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (Wavg j y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y) ∂volume := by
      rw [integral_neg]
    have hEqSplit :
        -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (Wavg j y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y ∂volume) +
          (∫ y, main j y ∂volume) + ∫ y, cutoff j y ∂volume =
        -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (Wavg j y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y ∂volume) +
          ∫ y, ∑ i, C i y * gtest y i ∂volume := by
      calc
        _ = -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (Wavg j y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y ∂volume) +
              ((∫ y, main j y ∂volume) + ∫ y, cutoff j y ∂volume) := by ring
        _ = _ := by rw [← hsum']
    have hEq' : -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (Wavg j y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y ∂volume) +
        (∫ y, main j y ∂volume) + ∫ y, cutoff j y ∂volume =
        ∫ y, Bavg j y * (ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (Wavg j y)) ∂volume := by
      calc
        _ = (∫ y, -(PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (Wavg j y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y) ∂volume) +
              ∫ y, ∑ i, C i y * gtest y i ∂volume := by
          rw [← hneg]
          exact hEqSplit
        _ = ∫ y, -(PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (Wavg j y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y) +
              ∑ i, C i y * gtest y i ∂volume := by
          exact (integral_add hJ'.neg hFluxInt').symm
        _ = _ := hEqBase
    rw [← hmainK j,← hcutK j]
    exact hEq'
  have hLHSasForce : Tendsto (fun j =>
      -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (Wavg j y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y ∂volume) +
        (∫ y in K, main j y) + (∫ y in K, cutoff j y)) atTop
      (𝓝 (∫ y, fExt y * (ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (wExt y)) ∂volume)) := by
    apply hForcingConv.congr'
    filter_upwards with j
    exact (hCapEq j).symm
  have hunique := tendsto_nhds_unique hLHSconv hLHSasForce
  have hEqLim := hunique
  dsimp [main,cutoff,w,F,wExt,fExt,K,ζB] at hEqLim ⊢
  exact hEqLim

end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff CompactlySupported BoundedContinuousFunction

namespace Wiener.Necessity
open LocalEnergy.Weak

/-- Normalize the zero-width identity of the original mixed equation to the
source positive-sign ramp, on a compact nonnegative test. -/
private theorem original_whole_space_mixed_forced_sign_identity_limit
    {n : ℕ} (p : PParabolic.Exponent) {a c : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
      MemLp (fun x => u (x,t)) 2 volume ∧ MemLp (fun x => v (x,t)) 2 volume ∧
      (∫ x, |u (x,t)|^2) + (∫ x, |v (x,t)|^2) ≤ C)
    (huBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |u y| ≤ B)
    (hvBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |v y| ≤ B)
    (horder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ u y-v y)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hfTop : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (hfNonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ f y)
    (hfMass : (∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) ≠ ⊤)
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder univ a c),
      (∫ y, -(u y-v y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) =
      ∫ y, f y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c)
    (ζ : PParabolic.Space n × ℝ → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hcζ : HasCompactSupport ζ) (hζ0 : ∀ y, 0 ≤ ζ y)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0))
    (hsζ : ∀ j, tsupport ζ ⊆ PParabolic.spaceTimeCylinder univ a (c-s j))
    (j : ℕ) :
    let w : PParabolic.Space n × ℝ → ℝ := fun y => u y-v y
    let wExt := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c w
    let fExt := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c f
    let K := tsupport ζ
    let ζB : (PParabolic.Space n × ℝ) →ᵇ ℝ :=
      (⟨⟨ζ,hζ.continuous⟩,hcζ⟩ : C_c(PParabolic.Space n × ℝ,ℝ)).toBoundedContinuousFunction
    (-(∫ y, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j (wExt y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y ∂volume) +
      (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)⁻¹ * (∫ y in K,
        if |w y| < PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j then ζB y *
          inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (Gu y-Gv y) else 0) +
      (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)⁻¹ * (∫ y in K,
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
          (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) (w y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y))) =
      ∫ y, fExt y * (ζ y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (wExt y)) ∂volume := by
  let w : PParabolic.Space n × ℝ → ℝ := fun y => u y-v y
  let wExt := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c w
  let fExt := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c f
  let K := tsupport ζ
  let ζB : (PParabolic.Space n × ℝ) →ᵇ ℝ :=
    (⟨⟨ζ,hζ.continuous⟩,hcζ⟩ : C_c(PParabolic.Space n × ℝ,ℝ)).toBoundedContinuousFunction
  let e := PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j
  have he : 0 < e := PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos j
  have horderExt : 0 ≤ᵐ[volume] wExt := by
    have horderR : ∀ᵐ y ∂volume.restrict (univ ×ˢ Ioo a c), 0 ≤ w y := by
      simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.restrict_univ, Measure.volume_eq_prod,
        ← Measure.prod_restrict] using horder
    change 0 ≤ᵐ[volume] PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c w
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension]
    rw [ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioo)] at horderR
    filter_upwards [horderR] with y hy
    by_cases hm : y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioo a c
    · simpa [hm] using hy hm
    · simp [hm]
  have hcap := original_whole_space_mixed_forced_cap_identity_limit p u v Gu Gv hu hv
    hL2 huBound hvBound horder f hfTop hfNonneg hfMass hequation ζ hζ hcζ hζ0
    (k := e) he hs hst hsζ
  have hcapEq := hcap
  have hprim :
      (∫ y, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j (wExt y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y ∂volume) =
        e⁻¹ * (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (wExt y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y ∂volume) := by
    calc
      _ = ∫ y, e⁻¹ *
          (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (wExt y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y) ∂volume := by
        apply integral_congr_ae
        filter_upwards [horderExt] with y hy
        rw [sourceSignPrimitive_eq_normalized_signedPrimitive j hy]
        dsimp [e]
        ring
      _ = _ := integral_const_mul _ _
  have hsource :
      (∫ y, fExt y * (ζ y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (wExt y)) ∂volume) =
        e⁻¹ * (∫ y, fExt y * (ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wExt y)) ∂volume) := by
    calc
      _ = ∫ y, e⁻¹ *
          (fExt y * (ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wExt y))) ∂volume := by
        apply integral_congr_ae
        filter_upwards [horderExt] with y hy
        rw [sourceSignProfile_eq_normalized_signedTruncation j hy]
        dsimp [e]
        ring
      _ = _ := integral_const_mul _ _
  change (-(∫ y, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j (wExt y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y ∂volume) +
      e⁻¹ * (∫ y in K, if |w y| < e then ζB y *
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (Gu y-Gv y) else 0) +
      e⁻¹ * (∫ y in K, inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (w y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y)) =
      ∫ y, fExt y * (ζ y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (wExt y)))
  calc
    _ = e⁻¹ * (-(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e (wExt y) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y ∂volume) +
        (∫ y in K, if |w y| < e then ζB y *
          inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (Gu y-Gv y) else 0) +
        (∫ y in K, inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
          (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (w y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y))) := by
      rw [hprim]
      ring
    _ = e⁻¹ * (∫ y, fExt y * (ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (wExt y)) ∂volume) :=
      congrArg (fun x : ℝ => e⁻¹*x) hcapEq
    _ = _ := hsource.symm

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Wiener.Evolution

/-- A scalar distributional balance with a zero initial continuous trace gives
its endpoint bound. This is the time endpoint passage used after the whole-space
sign test has been reduced to a scalar balance. -/
theorem _root_.PParabolic.Boundary.Internal.Evolution.continuous_scalar_distributional_primitive_endpoint_bound
    {b T : ℝ} (hbt : b < T)
    (u d g : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (H : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ))
    (hu : Integrable u (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (L : ℝ →L[ℝ] ℝ) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (u t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (d t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hrep : u =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] fun t => H (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hinitial : H (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0)
    (hderiv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, d t ≤ g t)
    (hgnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, 0 ≤ g t)
    (M : ℝ) (hG : (∫ t, g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ M) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, H t ≤ M := by
  obtain ⟨V, hVae, hVinc⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.exists_continuous_representative_of_weak_derivative
      hbt hu hd hweak
  have hVHeq : V = H :=
    PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt V H (hVae.symm.trans hrep)
  have hVinitial : V (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 := by
    rw [hVHeq]
    exact hinitial
  intro t
  let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t
  have hμ : μ ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure b T := Measure.restrict_le_self
  have hdμ : Integrable d μ := hd.mono_measure hμ
  have hgμ : Integrable g μ := hg.mono_measure hμ
  have hderivμ : ∀ᵐ τ ∂μ, d τ ≤ g τ := hderiv.filter_mono (ae_mono hμ)
  have hcomp : (∫ τ, d τ ∂μ) ≤ ∫ τ, g τ ∂μ :=
    integral_mono_ae hdμ hgμ hderivμ
  have hgnonnegμ : ∀ᵐ τ ∂μ, 0 ≤ g τ := hgnonneg.filter_mono (ae_mono hμ)
  have hwhole : (∫ τ, g τ ∂μ) ≤ ∫ τ, g τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
    integral_mono_measure hμ hgnonneg hg
  have hinc := hVinc (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t (by exact t.property.1)
  have hVt : V t = ∫ τ, d τ ∂μ := by
    rw [hVinitial, sub_zero] at hinc
    simpa only [μ] using hinc
  calc
    H t = V t := by exact (congrArg (fun W : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) => W t) hVHeq).symm
    _ = ∫ τ, d τ ∂μ := hVt
    _ ≤ ∫ τ, g τ ∂μ := hcomp
    _ ≤ ∫ τ, g τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := hwhole
    _ ≤ M := hG

end Wiener.Evolution
end

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff CompactlySupported BoundedContinuousFunction

namespace Wiener.Necessity
open LocalEnergy.Weak

/-- Tensorizing the zero-width sign identity for the original mixed equation
and dropping only its nonnegative monotonicity term gives the source Kato
inequality. The spatial cutoff flux remains explicit for the subsequent
whole-space limit. -/
private theorem original_mixed_sign_tensor_test_inequality
    {n : ℕ} (p : PParabolic.Exponent) {b T T' : ℝ}
    (hT'T : T' < T)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ b T u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ b T v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => u (x,t)) 2 volume ∧ MemLp (fun x => v (x,t)) 2 volume ∧
      (∫ x, |u (x,t)|^2) + (∫ x, |v (x,t)|^2) ≤ C)
    (huBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b T, |u y| ≤ B)
    (hvBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b T, |v y| ≤ B)
    (horder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b T, 0 ≤ u y-v y)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hfTop : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b T))
    (hfNonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b T, 0 ≤ f y)
    (hfMass : (∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b T) ≠ ⊤)
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder univ b T),
      (∫ y, -(u y-v y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b T) =
      ∫ y, f y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b T)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hχ0 : ∀ x, 0 ≤ χ x)
    (η : ℝ → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcη : HasCompactSupport η) (hη0 : ∀ t, 0 ≤ η t)
    (hηsupport : tsupport η ⊆ Ioo b T') (j : ℕ) :
    let ζ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest χ η
    let w := fun y => u y-v y
    let wExt := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T w
    let fExt := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T f
    let K := tsupport ζ
    (-(∫ y, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j (wExt y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y ∂volume) ≤
      (∫ y, fExt y * (ζ y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (wExt y)) ∂volume) +
      abs ((PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)⁻¹ * (∫ y in K,
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
          (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) (w y) •
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y)))) := by
  let ζ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest χ η
  let w : PParabolic.Space n × ℝ → ℝ := fun y => u y-v y
  let wExt := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T w
  let fExt := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T f
  let K := tsupport ζ
  let ζB : (PParabolic.Space n × ℝ) →ᵇ ℝ :=
    (⟨⟨ζ,(PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hχ hη).continuous⟩,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hcχ hcη⟩ :
        C_c(PParabolic.Space n × ℝ,ℝ)).toBoundedContinuousFunction
  let e := PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j
  have hgap : 0 < T-T' := sub_pos.mpr hT'T
  let s : ℕ → ℝ := fun k => ((T-T')/2) * PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k
  have hs : ∀ k, 0 < s k := fun k =>
    mul_pos (div_pos hgap (by norm_num)) (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos k)
  have hst : Tendsto s atTop (𝓝 0) := by
    have h := PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_tendsto_zero.const_mul ((T-T')/2)
    simpa [s, mul_comm] using h
  have hepsle (k : ℕ) : PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k ≤ 1 := by
    dsimp [PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon]
    rw [div_le_iff₀ (by positivity)]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hsη (k : ℕ) : tsupport η ⊆ Ioo b (T-s k) := by
    intro t ht
    rcases hηsupport ht with ⟨hbt, htT'⟩
    have hsk : s k < T-T' := by
      dsimp [s]
      have hcoef : 0 ≤ (T-T')/2 := div_nonneg hgap.le (by norm_num)
      calc
        ((T-T')/2) * PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k ≤ (T-T')/2 := by
          simpa only [mul_one] using
            (mul_le_mul_of_nonneg_left (hepsle k) hcoef)
        _ < T-T' := by linarith
    exact ⟨hbt, lt_of_lt_of_le htT' (by linarith)⟩
  have hsζ (k : ℕ) : tsupport ζ ⊆ PParabolic.spaceTimeCylinder univ b (T-s k) := by
    intro y hy
    rcases PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hy with ⟨_, ht⟩
    exact ⟨Set.mem_univ _, hsη k ht⟩
  have hζ : ContDiff ℝ (⊤ : ℕ∞) ζ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hχ hη
  have hcζ : HasCompactSupport ζ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hcχ hcη
  have hζ0 : ∀ y, 0 ≤ ζ y := fun y => mul_nonneg (hχ0 y.1) (hη0 y.2)
  have hidentity := original_whole_space_mixed_forced_sign_identity_limit
    p u v Gu Gv hu hv hL2 huBound hvBound horder f hfTop hfNonneg hfMass
    hequation ζ hζ hcζ hζ0 hs hst hsζ j
  have he : 0 < e := PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos j
  have hD : 0 ≤ e⁻¹ * (∫ y in K,
      if |w y| < e then ζB y *
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (Gu y-Gv y) else 0) := by
    apply mul_nonneg (le_of_lt (inv_pos.mpr he))
    apply integral_nonneg
    intro y
    by_cases hsmall : |w y| < e
    · simp only [if_pos hsmall]
      apply mul_nonneg
      · change 0 ≤ ζ y
        exact hζ0 y
      · exact PParabolic.Equation.Internal.pFlux_monotone p (Gu y) (Gv y)
    · simp only [if_neg hsmall]
      exact le_rfl
  change (-(∫ y, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j (wExt y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y ∂volume)) ≤
    (∫ y, fExt y * (ζ y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (wExt y)) ∂volume) +
      abs (e⁻¹ * (∫ y in K, inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (w y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y)))
  dsimp only [e] at hidentity hD ⊢
  have hlin := hidentity
  have hcalc :
      -(∫ y, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j (wExt y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y ∂volume) =
        (∫ y, fExt y * (ζ y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile j (wExt y)) ∂volume) -
          (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)⁻¹ * (∫ y in K,
            if |w y| < PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j then ζB y *
              inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (Gu y-Gv y) else 0) -
          (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)⁻¹ * (∫ y in K,
            inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
              (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) (w y) •
                PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y)) := by
    linarith [hlin]
  rw [hcalc]
  have hD' : 0 ≤ (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)⁻¹ * (∫ y in K,
      if |w y| < PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j then ζB y *
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (Gu y-Gv y) else 0) := hD
  have hcut : -(PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)⁻¹ * (∫ y in K,
      inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) (w y) •
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y)) ≤ |(PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)⁻¹ * (∫ y in K,
      inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) (w y) •
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y))| := by
    let z := (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)⁻¹ * (∫ y in K,
      inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) (w y) •
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y))
    have hz : -z ≤ |z| := neg_le_abs z
    calc
      -(PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)⁻¹ * (∫ y in K,
          inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) (w y) •
              PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y)) = -z := by
        dsimp [z]
        ring
      _ ≤ |(PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)⁻¹ * (∫ y in K,
          inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) (w y) •
              PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y))| := hz
  linarith

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- Fatou on the whole-space cylinder converts the uniformly bounded source
sign primitives into the extended-real positive mass. No finite-volume or
constant-integrability assumption is used. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.source_sign_primitives_bound_extended_mass
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (w : α → ℝ)
    (hw : AEStronglyMeasurable w μ) (M : ℝ) (hM : 0 ≤ M)
    (hprimitive : ∀ k : ℕ,
      Integrable (fun x => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (w x)) μ ∧
      (∫ x, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (w x) ∂μ) ≤ M) :
    (∫⁻ x, ENNReal.ofReal (max (w x) 0) ∂μ) ≤ ENNReal.ofReal M := by
  let wm : α → ℝ := AEStronglyMeasurable.mk w hw
  have hwae : w =ᵐ[μ] wm := hw.ae_eq_mk
  have hwm : Measurable wm := hw.measurable_mk
  have hjcont (k : ℕ) : Continuous (PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive_hasDerivAt k x).continuousAt
  have hmeas (k : ℕ) : Measurable (fun x =>
      ENNReal.ofReal (PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (wm x))) :=
    ENNReal.measurable_ofReal.comp ((hjcont k).measurable.comp hwm)
  have hlimscalar (x : α) : Tendsto (fun k : ℕ => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (wm x))
      atTop (𝓝 (max (wm x) 0)) := by
    have hε : Tendsto PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon atTop (𝓝 (0 : ℝ)) :=
      PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_tendsto_zero
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using (tendsto_const_nhds.sub hε)) tendsto_const_nhds
    · intro k
      have ha := PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive_approx k (wm x)
      change max (wm x) 0 - PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k ≤ PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (wm x)
      linarith
    · intro k
      exact PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive_le_positivePart k (wm x)
  have hlimenn (x : α) : Tendsto (fun k : ℕ =>
      ENNReal.ofReal (PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (wm x))) atTop
      (𝓝 (ENNReal.ofReal (max (wm x) 0))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlimscalar x)
  have hpoint : (fun x => Filter.liminf
      (fun k : ℕ => ENNReal.ofReal (PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (wm x))) atTop) =
      (fun x => ENNReal.ofReal (max (wm x) 0)) := by
    funext x
    exact (hlimenn x).liminf_eq
  have hfatou := MeasureTheory.lintegral_liminf_le
    (μ := μ) (u := atTop) (f := fun k : ℕ => fun x =>
      ENNReal.ofReal (PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (wm x))) hmeas
  rw [hpoint] at hfatou
  have hbound (k : ℕ) :
      (∫⁻ x, ENNReal.ofReal (PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (wm x)) ∂μ) ≤ ENNReal.ofReal M := by
    have hI := (hprimitive k).1.congr
      (hwae.mono fun x hx => congrArg (PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k) hx)
    have hn : 0 ≤ᵐ[μ] fun x => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (wm x) :=
      Filter.Eventually.of_forall fun x => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive_nonneg k (wm x)
    rw [← ofReal_integral_eq_lintegral_ofReal hI hn]
    have hreal : (∫ x, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (wm x) ∂μ) ≤ M := by
      rw [← integral_congr_ae
        (hwae.mono fun x hx => congrArg (PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k) hx)]
      exact (hprimitive k).2
    exact (ENNReal.ofReal_le_ofReal_iff hM).2 hreal
  have hlimBound : Filter.liminf
      (fun k : ℕ => ∫⁻ x, ENNReal.ofReal (PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (wm x)) ∂μ) atTop ≤
        ENNReal.ofReal M := by
    apply Filter.liminf_le_of_le
      (show IsBoundedUnder (fun x y : ℝ≥0∞ => x ≥ y) atTop
        (fun k : ℕ => ∫⁻ x, ENNReal.ofReal (PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (wm x)) ∂μ) from by
          refine ⟨0, Filter.Eventually.of_forall ?_⟩
          intro k
          exact bot_le)
    intro a ha
    have hconst : ∀ᶠ k : ℕ in atTop, a ≤ ENNReal.ofReal M :=
      ha.mono fun k hk => hk.trans (hbound k)
    obtain ⟨k, hk⟩ := hconst.exists
    exact hk
  calc
    _ = ∫⁻ x, ENNReal.ofReal (max (wm x) 0) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hwae] with x hx
      rw [hx]
    _ ≤ ENNReal.ofReal M := hfatou.trans hlimBound



/-- If every finite sign primitive is bounded by the total original source mass,
Fatou gives the whole-space positive-part mass. The infinite extended-mass
case is handled explicitly by the top bound. -/
private theorem source_sign_primitives_le_forcing_mass
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f w : α → ℝ) (hw : AEStronglyMeasurable w μ)
    (hprimitive : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ⊤ →
      ∀ k : ℕ,
        Integrable (fun x => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (w x)) μ ∧
        (∫ x, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (w x) ∂μ) ≤
          (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal) :
    (∫⁻ x, ENNReal.ofReal (max (w x) 0) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hfinite : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ⊤
  · calc
      (∫⁻ x, ENNReal.ofReal (max (w x) 0) ∂μ) ≤
          ENNReal.ofReal ((∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal) :=
        PParabolic.Boundary.Internal.Necessity.source_sign_primitives_bound_extended_mass μ w hw
          ((∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal)
          (ENNReal.toReal_nonneg) (hprimitive hfinite)
      _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := ENNReal.ofReal_toReal hfinite
  · have htop : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ⊤ := not_ne_iff.mp hfinite
    rw [htop]
    exact le_top

/-- Original-data consumer for the finite/infinite source-mass passage. Its
only open input is the primitive bound that must be derived from the mixed
forced-difference equation by the preceding endpoint stage. -/
private theorem original_difference_forcing_mass_of_endpoint_bounds
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {b T : ℝ}
    (u v f : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ b T u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ b T v Gv)
    (hprimitive :
      (∫⁻ y, ENNReal.ofReal (f y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T) ≠ ⊤ →
      ∀ k : ℕ,
        Integrable (fun y => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (u y-v y))
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T) ∧
        (∫ y, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (u y-v y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T) ≤
          (∫⁻ y, ENNReal.ofReal (f y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T).toReal) :
    (∫⁻ y, ENNReal.ofReal (max (u y-v y) 0)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T) ≤
      ∫⁻ y, ENNReal.ofReal (f y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T := by
  have _hndim : 2 ≤ n := hn
  have hw : AEStronglyMeasurable (fun y => u y-v y)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T) :=
    (hu.value_memLp.sub hv.value_memLp).aestronglyMeasurable
  exact source_sign_primitives_le_forcing_mass
    (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T) f (fun y => u y-v y) hw hprimitive



/-- LevelMeasure composes the whole-cylinder slice-mass bound and the capped
parabolic moment into both source distribution estimates. The moment premise is
the exact output required from the zero-trace interpolation and truncation
energy stages. -/
private theorem forced_difference_distribution_bounds_of_mass_moment
    {n : ℕ} {b T : ℝ} (hbt : b < T) (p : PParabolic.Exponent)
    (w : PParabolic.Space n × ℝ → ℝ) (M C : ℝ)
    (hw : Integrable w ((volume : Measure (PParabolic.Space n)).prod
      (volume.restrict (Set.Ioo b T))))
    (hw0 : ∀ᵐ y ∂(volume : Measure (PParabolic.Space n)).prod
      (volume.restrict (Set.Ioo b T)), 0 ≤ w y)
    (hslice : ∀ᵐ t ∂volume.restrict (Set.Ioo b T),
      (∫ x, w (x,t) ∂(volume : Measure (PParabolic.Space n))) ≤ M)
    (hmoment : ∀ k : ℝ, 0 < k →
      Integrable (fun y => |min (w y) k|^(p.val+p.val/(n:ℝ)))
        ((volume : Measure (PParabolic.Space n)).prod (volume.restrict (Set.Ioo b T))) ∧
      (∫ y, |min (w y) k|^(p.val+p.val/(n:ℝ))
        ∂(volume : Measure (PParabolic.Space n)).prod (volume.restrict (Set.Ioo b T))) ≤
        C * M^(1+p.val/(n:ℝ)) * k) :
    ∀ k : ℝ, 0 < k →
      ((volume : Measure (PParabolic.Space n)).prod (volume.restrict (Set.Ioo b T)))
        {y | k < w y} < ⊤ ∧
      ((volume : Measure (PParabolic.Space n)).prod (volume.restrict (Set.Ioo b T))).real
        {y | k < w y} ≤ min ((T-b)*M/k)
          (C*M^(1+p.val/(n:ℝ))*k^(-(p.val-1+p.val/(n:ℝ)))) := by
  let μ : Measure (PParabolic.Space n × ℝ) :=
    (volume : Measure (PParabolic.Space n)).prod (volume.restrict (Set.Ioo b T))
  have hlow := PParabolic.Boundary.Internal.Necessity.low_level_distribution_of_slice_mass_allDomains
    (μ := (volume : Measure (PParabolic.Space n))) hbt w hw hw0 M hslice
  intro k hk
  have hlowk := hlow.2 k hk
  have hhigh := PParabolic.Boundary.Internal.Necessity.high_level_measure_le_capped_moment_allMeasures
    μ w k (p.val+p.val/(n:ℝ)) hk (hmoment k hk).1
  refine ⟨?_, le_min ?_ ?_⟩
  · exact hlowk.1
  · exact hlowk.2
  · calc
      μ.real {y | k < w y} ≤
          (∫ y, |min (w y) k|^(p.val+p.val/(n:ℝ)) ∂μ) /
            k^(p.val+p.val/(n:ℝ)) := hhigh.2
      _ ≤ C*M^(1+p.val/(n:ℝ))*k^(-(p.val-1+p.val/(n:ℝ))) := by
        apply (div_le_iff₀ (Real.rpow_pos_of_pos hk _)).2
        calc
          (∫ y, |min (w y) k|^(p.val+p.val/(n:ℝ)) ∂μ) ≤
              C*M^(1+p.val/(n:ℝ))*k := (hmoment k hk).2
          _ = C*M^(1+p.val/(n:ℝ))*k^(1:ℝ) := by rw [Real.rpow_one]
          _ = C*M^(1+p.val/(n:ℝ))*k^(-(p.val-1+p.val/(n:ℝ)) +
                (p.val+p.val/(n:ℝ))) := by
            congr 2
            have hexp : -(p.val-1+p.val/(n:ℝ)) + (p.val+p.val/(n:ℝ)) = 1 := by ring
            rw [hexp]
          _ = C*M^(1+p.val/(n:ℝ)) *
                (k^(-(p.val-1+p.val/(n:ℝ))) * k^(p.val+p.val/(n:ℝ))) := by
            rw [Real.rpow_add hk]
          _ = (C*M^(1+p.val/(n:ℝ))*k^(-(p.val-1+p.val/(n:ℝ)))) *
                k^(p.val+p.val/(n:ℝ)) := by ring

end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.Necessity
open LocalEnergy.Weak

/-- The literal capped time primitive has quadratic growth on the original
whole-space energy carrier. -/
private theorem signedPrimitive_le_sq {k : ℝ} (hk : 0 < k) (r : ℝ) :
    0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k r ∧ PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k r ≤ r^2 := by
  refine ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.signed_truncation_calculus k hk).1 r |>.1, ?_⟩
  have hz : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k 0 = 0 := by
    simp [PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation, hk.le, neg_nonpos.mpr hk.le]
  have hbound (s : ℝ) : |PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k s| ≤ |s| := by
    have h := (PParabolic.Equation.Internal.LocalEnergy.Weak.signedTruncation_lipschitz k).dist_le_mul s 0
    simpa [hz, Real.dist_eq] using h
  have hi : ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k r‖ ≤ |r| * |r| := by
    simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive, sub_zero] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0:ℝ)) (b := r) (f := PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k) (C := |r|) (by
          intro s hs
          rw [Real.norm_eq_abs]
          apply (hbound s).trans
          rcases hs with ⟨hl,hu⟩
          rw [abs_le]
          constructor
          · have hmin : -|r| ≤ min 0 r := le_min (neg_nonpos.mpr (abs_nonneg r)) (neg_abs_le r)
            exact hmin.trans hl.le
          · exact hu.trans (max_le (abs_nonneg r) (le_abs_self r))))
  calc
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k r ≤ ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k r‖ := le_abs_self _
    _ ≤ |r| * |r| := hi
    _ = r^2 := by rw [← sq_abs]; ring

private theorem integrable_signedPrimitive_of_memLp_two
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ} (hw : MemLp w 2 μ) {k : ℝ} (hk : 0 < k) :
    Integrable (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (w x)) μ := by
  apply hw.integrable_sq.mono'
    ((PParabolic.Regularity.Internal.LocalEnergy.Weak.signedPrimitive_contDiff_one k).continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable)
  exact ae_of_all μ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (signedPrimitive_le_sq hk (w x)).1]
    exact (signedPrimitive_le_sq hk (w x)).2

/-- Bounded spatial cutoffs that are eventually one at each point can be
removed from any genuinely integrable joint density. -/
private theorem integral_spatial_cutoff_tendsto
    {n : ℕ} {A : PParabolic.Space n × ℝ → ℝ} (hA : Integrable A volume)
    (χ : ℕ → PParabolic.Space n → ℝ) (hχ : ∀ j, Continuous (χ j))
    (hχ01 : ∀ j x, 0 ≤ χ j x ∧ χ j x ≤ 1)
    (hχone : ∀ x, ∀ᶠ j in atTop, χ j x = 1) :
    Tendsto (fun j => ∫ y, χ j y.1 * A y) atTop (𝓝 (∫ y, A y)) := by
  apply tendsto_integral_of_dominated_convergence (fun y => ‖A y‖)
  · intro j
    exact ((hχ j).comp continuous_fst).aestronglyMeasurable.mul hA.1
  · exact hA.norm
  · intro j
    exact ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ01 j y.1).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ01 j y.1).2
  · exact ae_of_all _ fun y => tendsto_const_nhds.congr' <|
      (hχone y.1).mono fun j hj => by simp only [hj, one_mul]

/-- Every compact time test in the open interval has a strict terminal buffer. -/
private theorem exists_time_test_terminal_buffer {a c : ℝ} (hac : a < c)
    {η : ℝ → ℝ} (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ Ioo a c) :
    ∃ d : ℝ, d < c ∧ tsupport η ⊆ Ioo a d := by
  by_cases he : (tsupport η).Nonempty
  · obtain ⟨m,hm,hmmax⟩ := hcη.isCompact.exists_isMaxOn he continuous_id.continuousOn
    refine ⟨(m+c)/2, by linarith [(hsη hm).2], ?_⟩
    intro t ht
    have htm : t ≤ m := hmmax ht
    exact ⟨(hsη ht).1, by linarith [(hsη hm).2]⟩
  · refine ⟨(a+c)/2, by linarith, ?_⟩
    intro t ht
    exact False.elim (he ⟨t,ht⟩)

end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff CompactlySupported BoundedContinuousFunction
namespace Wiener.Necessity
open LocalEnergy.Weak

/-- Remove the spatial cutoffs from the cap identity of the original mixed
forced equation. All three remaining densities are globally integrable. -/
private theorem original_mixed_global_cap_distribution
    {n : ℕ} (p : PParabolic.Exponent) {a c : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
      MemLp (fun x => u (x,t)) 2 volume ∧ MemLp (fun x => v (x,t)) 2 volume ∧
      (∫ x, |u (x,t)|^2) + (∫ x, |v (x,t)|^2) ≤ C)
    (huBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |u y| ≤ B)
    (hvBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |v y| ≤ B)
    (horder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ u y-v y)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hfTop : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (hfNonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ f y)
    (hfMass : (∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) ≠ ⊤)
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder univ a c),
      (∫ y, -(u y-v y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) = ∫ y, f y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c)
    (hac : a < c) {k : ℝ} (hk : 0 < k) :
    let W := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => u y-v y)
    let F := (PParabolic.spaceTimeCylinder univ a c).indicator (fun y => PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
    let G := (PParabolic.spaceTimeCylinder univ a c).indicator (fun y => Gu y-Gv y)
    let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c f
    let J := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (W y)
    let E := fun y => inner ℝ (F y) (if |W y| < k then G y else 0)
    let B := fun y => Q y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y)
    Integrable J volume ∧ Integrable E volume ∧ Integrable B volume ∧
    ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo a c → (∀ t, 0 ≤ η t) →
      -(∫ y, J y * deriv η y.2) + (∫ y, E y * η y.2) = ∫ y, B y * η y.2 := by
  let W := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => u y-v y)
  let F := (PParabolic.spaceTimeCylinder univ a c).indicator (fun y => PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
  let G := (PParabolic.spaceTimeCylinder univ a c).indicator (fun y => Gu y-Gv y)
  let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c f
  let J := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (W y)
  let E := fun y => inner ℝ (F y) (if |W y| < k then G y else 0)
  let B := fun y => Q y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y)
  have hL2' : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
      MemLp (fun x => u (x,t)) 2 (volume.restrict univ) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict univ) ∧
      (∫ x in univ, |u (x,t)|^2)+(∫ x in univ, |v (x,t)|^2) ≤ C := by
    simpa only [Measure.restrict_univ] using hL2
  have hw2 := PParabolic.Comparison.Internal.Necessity.difference_originals_memLp_two p n univ a c u v Gu Gv hu hv hL2'
  have hW2 : MemLp W 2 volume := by
    simpa only [W, Measure.volume_eq_prod, Measure.restrict_univ] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp (fun y => u y-v y) (hw2.1.sub hw2.2)
  have hWp : MemLp W p.q volume := by
    simpa only [W, Measure.volume_eq_prod, Measure.restrict_univ] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp (fun y => u y-v y) (hu.value_memLp.sub hv.value_memLp)
  have hF : MemLp F p.dual.q volume := by
    simpa only [F, PParabolic.spaceTimeCylinder, Measure.volume_eq_prod, Measure.restrict_univ] using
      PParabolic.Comparison.Internal.memLp_zero_time_extension (D := (univ : Set (PParabolic.Space n))) a c p.dual.q
        (fun y => PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
        ((PParabolic.Equation.Internal.memLp_pFlux p hu.gradient_memLp).sub (PParabolic.Equation.Internal.memLp_pFlux p hv.gradient_memLp))
  have hG : MemLp G p.q volume := by
    simpa only [G, PParabolic.spaceTimeCylinder, Measure.volume_eq_prod, Measure.restrict_univ] using
      PParabolic.Comparison.Internal.memLp_zero_time_extension (D := (univ : Set (PParabolic.Space n))) a c p.q
        (fun y => Gu y-Gv y) (hu.gradient_memLp.sub hv.gradient_memLp)
  have hQ : Integrable Q volume := by
    have hi := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_of_nonneg_lintegral_ne_top hfTop.aestronglyMeasurable hfNonneg hfMass
    have hm := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp f (memLp_one_iff_integrable.mpr hi)
    apply memLp_one_iff_integrable.mp
    simpa only [Q, Measure.volume_eq_prod, Measure.restrict_univ] using hm
  have hJ : Integrable J volume := integrable_signedPrimitive_of_memLp_two hW2 hk
  have hmask : MemLp (fun y => if |W y| < k then G y else 0) p.q volume := by
    have hmaskMeas : NullMeasurableSet {y | |W y| < k} volume :=
      nullMeasurableSet_lt hWp.aestronglyMeasurable.norm.aemeasurable aemeasurable_const
    apply (hG.indicator hmaskMeas).ae_eq
    exact Eventually.of_forall fun y => by simp [Set.indicator_apply]
  have hE : Integrable E volume := PParabolic.Analysis.Internal.integrable_dual_inner p hF hmask
  have hT0 : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k 0 = 0 := by
    simp [PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation, hk.le, neg_nonpos.mpr hk.le]
  have hT : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y)) p.q volume :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.signedTruncation_lipschitz k).comp_memLp hT0 hWp
  have hTk (r : ℝ) : ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k r‖ ≤ k := by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩
  have hB : Integrable B volume := hQ.mul_bdd hT.aestronglyMeasurable (ae_of_all _ fun y => hTk (W y))
  refine ⟨hJ,hE,hB,?_⟩
  intro η hη hcη hsη hη0
  obtain ⟨d,hdc,hsηd⟩ := exists_time_test_terminal_buffer hac hcη hsη
  let s : ℕ → ℝ := fun j => ((c-d)/2)*PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j
  have hs : ∀ j, 0 < s j := fun j => mul_pos (by linarith) (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos j)
  have hst : Tendsto s atTop (𝓝 0) := by
    simpa only [s,mul_zero] using PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_tendsto_zero.const_mul ((c-d)/2)
  have hsηwindow (j : ℕ) : tsupport η ⊆ Ioo a (c-s j) := by
    intro t ht
    have heps : PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j ≤ 1 := by
      dsimp [PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon]
      rw [div_le_iff₀ (by positivity)]
      have hnat : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
      linarith
    have hsj : s j ≤ (c-d)/2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left heps (by linarith : 0 ≤ (c-d)/2)
    exact ⟨(hsηd ht).1, by linarith [(hsηd ht).2]⟩
  obtain ⟨C,hC,hcut⟩ := PParabolic.Regularity.Internal.Necessity.exists_flux_spatial_cutoff_constant
  have hR (j : ℕ) : 0 < (j:ℝ)+1 := by positivity
  let χ : ℕ → PParabolic.Space n → ℝ := fun j => Classical.choose (hcut n ((j:ℝ)+1) (hR j))
  have hχ (j : ℕ) := Classical.choose_spec (hcut n ((j:ℝ)+1) (hR j))
  have hχ01 : ∀ j x, 0 ≤ χ j x ∧ χ j x ≤ 1 := fun j => (hχ j).2.2.2.1
  have hχone : ∀ x, ∀ᶠ j in atTop, χ j x = 1 := by
    intro x
    obtain ⟨N,hN⟩ := exists_nat_gt (PParabolic.spatialLength x)
    apply eventually_atTop.mpr
    refine ⟨N,?_⟩
    intro j hj
    apply (hχ j).2.2.2.2.1
    change PParabolic.spatialLength x < 2*((j:ℝ)+1)
    have hnj : (N:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
    linarith
  let ηB : ℝ →ᵇ ℝ := (⟨⟨η,hη.continuous⟩,hcη⟩ : C_c(ℝ,ℝ)).toBoundedContinuousFunction
  let η'B : ℝ →ᵇ ℝ :=
    (⟨⟨deriv η,hη.continuous_deriv (by simp)⟩,hcη.deriv⟩ : C_c(ℝ,ℝ)).toBoundedContinuousFunction
  have hηnorm (t : ℝ) : ‖η t‖ ≤ ‖ηB‖ := ηB.norm_coe_le_norm t
  have hη'norm (t : ℝ) : ‖deriv η t‖ ≤ ‖η'B‖ := η'B.norm_coe_le_norm t
  have hAJ : Integrable (fun y => J y * deriv η y.2) volume :=
    hJ.mul_bdd ((hη.continuous_deriv (by simp)).comp continuous_snd).aestronglyMeasurable
      (ae_of_all _ fun y => hη'norm y.2)
  have hAE : Integrable (fun y => E y * η y.2) volume :=
    hE.mul_bdd (hη.continuous.comp continuous_snd).aestronglyMeasurable
      (ae_of_all _ fun y => hηnorm y.2)
  have hAB : Integrable (fun y => B y * η y.2) volume :=
    hB.mul_bdd (hη.continuous.comp continuous_snd).aestronglyMeasurable
      (ae_of_all _ fun y => hηnorm y.2)
  have hJlim := integral_spatial_cutoff_tendsto hAJ χ (fun j => (hχ j).1.continuous) hχ01 hχone
  have hElim := integral_spatial_cutoff_tendsto hAE χ (fun j => (hχ j).1.continuous) hχ01 hχone
  have hBlim := integral_spatial_cutoff_tendsto hAB χ (fun j => (hχ j).1.continuous) hχ01 hχone
  let Err : ℕ → ℝ := fun j => ∫ y, inner ℝ (F y)
    ((η y.2 * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y)) • PParabolic.FunctionSpaces.smoothSpatialGradient (χ j) y.1)
  have hηtop : MemLp (fun y : PParabolic.Space n × ℝ => η y.2) ∞ volume :=
    memLp_top_of_bound (hη.continuous.comp continuous_snd).aestronglyMeasurable ‖ηB‖
      (ae_of_all _ fun y => hηnorm y.2)
  have hTη : MemLp (fun y => η y.2 * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y)) p.q volume := by
    change MemLp ((fun y : PParabolic.Space n × ℝ => η y.2) •
      (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y))) p.q volume
    exact hηtop.smul hT
  have hErr : Tendsto Err atTop (𝓝 0) := by
    let A := ∫ y, ‖F y‖ * |η y.2 * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y)|
    have hbound (j : ℕ) : |Err j| ≤ (C/((j:ℝ)+1))*A := by
      have hg : AEStronglyMeasurable
          (fun y : PParabolic.Space n × ℝ => PParabolic.FunctionSpaces.smoothSpatialGradient (χ j) y.1) volume :=
        ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
          ((hχ j).1.of_le (by simp) : ContDiff ℝ 1 (χ j))).comp continuous_fst).aestronglyMeasurable
      exact (inner_cutoff_error_integral_bound volume p hF hTη hg C ((j:ℝ)+1) hC.le
        (hR j) (fun y => (hχ j).2.2.2.2.2 y.1)).2
    have ht : Tendsto (fun j : ℕ => (C/((j:ℝ)+1))*A) atTop (𝓝 0) := by
      have h := (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_tendsto_zero.const_mul C).mul_const A
      convert h using 1
      · funext j
        dsimp [PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon]
        ring
      · simp
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => norm_nonneg _)
    exact fun j => (by simpa only [Real.norm_eq_abs] using hbound j)
  have hident (j : ℕ) :
      -(∫ y, χ j y.1 * (J y * deriv η y.2)) +
        (∫ y, χ j y.1 * (E y * η y.2)) + Err j =
        ∫ y, χ j y.1 * (B y * η y.2) := by
    let ζ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (χ j) η
    have hζ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest (hχ j).1 hη
    have hcζ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest (hχ j).2.1 hcη
    have hζ0 : ∀ y, 0 ≤ ζ y := fun y => mul_nonneg (hχ01 j y.1).1 (hη0 y.2)
    have hsζ (i : ℕ) : tsupport ζ ⊆ PParabolic.spaceTimeCylinder univ a (c-s i) := by
      intro y hy
      exact ⟨mem_univ _, hsηwindow i (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hy).2⟩
    have hKU : tsupport ζ ⊆ PParabolic.spaceTimeCylinder univ a c := by
      intro y hy
      exact ⟨mem_univ _,hsη (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hy).2⟩
    have hI := original_whole_space_mixed_forced_cap_identity_limit p u v Gu Gv hu hv hL2
      huBound hvBound horder f hfTop hfNonneg hfMass hequation ζ hζ hcζ hζ0 hk hs hst hsζ
    have hP : (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (W y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y) =
        ∫ y, χ j y.1 * (J y * deriv η y.2) := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (W y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y = χ j y.1 * (J y * deriv η y.2)
        rw [show PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y = χ j y.1 * deriv η y.2 from
          PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative (hχ j).1 hη y]
        dsimp [J]
        ring
    have hD : (∫ y in tsupport ζ, if |u y-v y| < k then ζ y *
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (Gu y-Gv y) else 0) =
        ∫ y, χ j y.1 * (E y * η y.2) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport ζ)
        (f := fun y => χ j y.1 * (E y * η y.2)) (by
          intro y hy
          have hz : ζ y = 0 := image_eq_zero_of_notMem_tsupport hy
          change χ j y.1 * η y.2 = 0 at hz
          calc
            χ j y.1 * (E y * η y.2) = (χ j y.1 * η y.2)*E y := by ring
            _ = 0 := by rw [hz,zero_mul])]
      apply setIntegral_congr_fun hcζ.isCompact.measurableSet
      intro y hy
      have hyU := hKU hy
      change y ∈ univ ×ˢ Ioo a c at hyU
      simp only [E,F,G,W,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,PParabolic.spaceTimeCylinder,
        indicator_of_mem hyU,ζ,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest]
      by_cases hsmall : |u y-v y| < k
      · simp only [if_pos hsmall]
        ring
      · simp only [if_neg hsmall,inner_zero_right,mul_zero,zero_mul]
    have hCerr : (∫ y in tsupport ζ, inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (u y-v y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y)) = Err j := by
      have hext : (∫ y, inner ℝ (F y)
          (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y)) = Err j := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          change inner ℝ (F y) (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y) =
            inner ℝ (F y) ((η y.2 * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y)) • PParabolic.FunctionSpaces.smoothSpatialGradient (χ j) y.1)
          rw [show PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y = η y.2 • PParabolic.FunctionSpaces.smoothSpatialGradient (χ j) y.1 from
            PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient (hχ j).1 hη y]
          rw [smul_smul]
          congr 2
          ring
      rw [← hext, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport ζ)
        (f := fun y => inner ℝ (F y)
          (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y)) (by
          intro y hy
          have hz : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y = 0 := image_eq_zero_of_notMem_tsupport
            (fun ht => hy (PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_testSpatialGradient_subset ζ ht))
          simp only [hz,smul_zero,inner_zero_right])]
      apply setIntegral_congr_fun hcζ.isCompact.measurableSet
      intro y hy
      have hyU := hKU hy
      change y ∈ univ ×ˢ Ioo a c at hyU
      simp only [F,W,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,PParabolic.spaceTimeCylinder,indicator_of_mem hyU]
    have hS : (∫ y, Q y * (ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y))) =
        ∫ y, χ j y.1 * (B y * η y.2) := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by dsimp [ζ,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest,B]; ring
    change -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (W y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y) +
      (∫ y in tsupport ζ, if |u y-v y| < k then ζ y *
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (Gu y-Gv y) else 0) +
      (∫ y in tsupport ζ, inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (u y-v y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y)) =
      ∫ y, Q y * (ζ y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y)) at hI
    simpa only [hP,hD,hCerr,hS] using hI
  have hlim := (hJlim.neg.add hElim).add hErr
  have heq := tendsto_nhds_unique hlim (hBlim.congr' (Eventually.of_forall fun j => (hident j).symm))
  simpa only [add_zero] using heq

end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff CompactlySupported BoundedContinuousFunction
namespace Wiener.Necessity
open Evolution

private theorem integrable_mul_compact_time {A η : ℝ → ℝ}
    (hA : Integrable A volume) (hη : Continuous η) (hcη : HasCompactSupport η) :
    Integrable (fun t => A t * η t) volume := by
  simpa only [smul_eq_mul,mul_comm] using
    hA.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hη hcη

/-- Equality on nonnegative smooth time tests determines the full scalar
weak derivative; the signed test is decomposed using a genuine smooth cutoff. -/
private theorem scalar_weak_identity_of_nonnegative_tests {a c : ℝ}
    (P D : ℝ → ℝ) (hP : Integrable P volume) (hD : Integrable D volume)
    (hpos : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a c → (∀ t, 0 ≤ φ t) →
      (∫ t, P t * deriv φ t) = -(∫ t, D t * φ t)) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a c →
      (∫ t, P t * deriv φ t) = -(∫ t, D t * φ t) := by
  intro φ hφ hcφ hsφ
  obtain ⟨θ,hθ,hcθ,hsθ,hθ01,hθone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hcφ.isCompact isOpen_Ioo hsφ
  let φB : ℝ →ᵇ ℝ := (⟨⟨φ,hφ.continuous⟩,hcφ⟩ : C_c(ℝ,ℝ)).toBoundedContinuousFunction
  let M := ‖φB‖
  let ψ : ℝ → ℝ := fun t => φ t + M * θ t
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.add (hθ.const_smul M)
  have hcψ : HasCompactSupport ψ := hcφ.add (hcθ.smul_left (f := fun _ => M))
  have hsψ : tsupport ψ ⊆ Ioo a c := by
    intro t ht
    rcases tsupport_add φ (fun t => M * θ t) ht with ht | ht
    · exact hsφ ht
    · exact hsθ (tsupport_smul_subset_right (fun _ => M) θ ht)
  have hψ0 (t : ℝ) : 0 ≤ ψ t := by
    by_cases ht : t ∈ tsupport φ
    · have hθt : θ t = 1 := subset_of_mem_nhdsSet hθone ht
      have hm : |φ t| ≤ M := φB.norm_coe_le_norm t
      dsimp [ψ]
      rw [hθt,mul_one]
      linarith [neg_abs_le (φ t)]
    · dsimp [ψ]
      rw [image_eq_zero_of_notMem_tsupport ht,zero_add]
      exact mul_nonneg (norm_nonneg φB) (hθ01 t).1
  have hψder (t : ℝ) : deriv ψ t = deriv φ t + M * deriv θ t :=
    (((hφ.differentiable (by simp)).differentiableAt.hasDerivAt).add
      (((hθ.differentiable (by simp)).differentiableAt.hasDerivAt).const_mul M)).deriv
  have hPφ := integrable_mul_compact_time hP (hφ.continuous_deriv (by simp)) hcφ.deriv
  have hPθ := integrable_mul_compact_time hP (hθ.continuous_deriv (by simp)) hcθ.deriv
  have hDφ := integrable_mul_compact_time hD hφ.continuous hcφ
  have hDθ := integrable_mul_compact_time hD hθ.continuous hcθ
  have hPplus : (∫ t, P t * deriv ψ t) =
      (∫ t, P t * deriv φ t) + M * (∫ t, P t * deriv θ t) := by
    calc
      _ = ∫ t, P t * deriv φ t + M * (P t * deriv θ t) := by
        apply integral_congr_ae
        exact ae_of_all _ fun t => by
          change P t * deriv ψ t = P t * deriv φ t + M * (P t * deriv θ t)
          rw [hψder]; ring
      _ = _ := by rw [integral_add hPφ (hPθ.const_mul M),integral_const_mul]
  have hDplus : (∫ t, D t * ψ t) =
      (∫ t, D t * φ t) + M * (∫ t, D t * θ t) := by
    calc
      _ = ∫ t, D t * φ t + M * (D t * θ t) := by
        apply integral_congr_ae
        exact ae_of_all _ fun t => by dsimp [ψ]; ring
      _ = _ := by rw [integral_add hDφ (hDθ.const_mul M),integral_const_mul]
  have hp := hpos ψ hψ hcψ hsψ hψ0
  have hθeq := hpos θ hθ hcθ hsθ (fun t => (hθ01 t).1)
  rw [hPplus,hDplus,hθeq] at hp
  linarith

/-- Fubini and the scalar weak fundamental theorem construct the continuous
primitive of the literal spatial integral from the globally integrated cap
identity. No scalar balance or representative is assumed. -/
private theorem continuous_scalar_primitive_of_joint_cap_identity
    {n : ℕ} {a c : ℝ} (hac : a < c)
    (J E B : PParabolic.Space n × ℝ → ℝ)
    (hJ : Integrable J volume) (hE : Integrable E volume) (hB : Integrable B volume)
    (hcap : ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo a c → (∀ t, 0 ≤ η t) →
      -(∫ y, J y * deriv η y.2) + (∫ y, E y * η y.2) = ∫ y, B y * η y.2) :
    ∃ P : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a c, ℝ),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => ∫ x, J (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a c]
        (fun t => P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ (L : ℝ →L[ℝ] ℝ) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a c →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, L (∫ x, J (x,t.val)) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a c,
            L ((∫ x, B (x,t.val))-(∫ x, E (x,t.val))) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c)) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, s.val ≤ t.val →
        P t - P s = ∫ τ,
          ((∫ x, B (x,τ.val))-(∫ x, E (x,τ.val))) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let U : ℝ → ℝ := fun t => ∫ x, J (x,t)
  let D : ℝ → ℝ := fun t => (∫ x, B (x,t))-(∫ x, E (x,t))
  have hJprod : Integrable J ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hJ
  have hEprod : Integrable E ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hE
  have hBprod : Integrable B ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hB
  have hU : Integrable U volume := hJprod.integral_prod_right
  have hD : Integrable D volume := hBprod.integral_prod_right.sub hEprod.integral_prod_right
  have htest (A : PParabolic.Space n × ℝ → ℝ) (hA : Integrable A volume)
      (η : ℝ → ℝ) (hη : Continuous η) (hcη : HasCompactSupport η) :
      (∫ y, A y * η y.2) = ∫ t, (∫ x, A (x,t))*η t := by
    let ηB : ℝ →ᵇ ℝ := (⟨⟨η,hη⟩,hcη⟩ : C_c(ℝ,ℝ)).toBoundedContinuousFunction
    have hi : Integrable (fun y => A y * η y.2) volume :=
      hA.mul_bdd (hη.comp continuous_snd).aestronglyMeasurable
        (ae_of_all _ fun y => ηB.norm_coe_le_norm y.2)
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [integral_prod_symm _ hi]
    apply integral_congr_ae
    exact ae_of_all _ fun t => by
      change (∫ x, A (x,t) * η t) = (∫ x, A (x,t)) * η t
      exact integral_mul_const _ _
  have hpos : ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo a c → (∀ t, 0 ≤ η t) →
      (∫ t, U t * deriv η t) = -(∫ t, D t * η t) := by
    intro η hη hcη hsη hη0
    have h := hcap η hη hcη hsη hη0
    rw [htest J hJ (deriv η) (hη.continuous_deriv (by simp)) hcη.deriv,
      htest E hE η hη.continuous hcη, htest B hB η hη.continuous hcη] at h
    have hBD : (∫ t, D t * η t) =
        (∫ t, (∫ x, B (x,t))*η t)-(∫ t, (∫ x, E (x,t))*η t) := by
      simp only [D,sub_mul]
      exact integral_sub (integrable_mul_compact_time hBprod.integral_prod_right hη.continuous hcη)
        (integrable_mul_compact_time hEprod.integral_prod_right hη.continuous hcη)
    dsimp only [U]
    rw [hBD]
    linarith
  have hfull := scalar_weak_identity_of_nonnegative_tests U D hU hD hpos
  have hUtime : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => U t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
    exact memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hU.integrableOn))
  have hDtime : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => D t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
    exact memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hD.integrableOn))
  have hweak : ∀ (L : ℝ →L[ℝ] ℝ) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a c →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, L (U t.val) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, L (D t.val) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
    intro L φ hφ hcφ hsφ
    have heq := hfull φ hφ hcφ hsφ
    have hUL : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, L (U t.val) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
        L 1 * (∫ t, U t * deriv φ t) := by
      rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := a) (T := c) (fun t => L (U t) * deriv φ t)]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
        have hz : deriv φ t = 0 := image_eq_zero_of_notMem_tsupport
          (fun h => ht (hsφ (tsupport_deriv_subset h)))
        rw [hz,mul_zero])]
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun t => by
        change L (U t) * deriv φ t = L 1 * (U t * deriv φ t)
        have hl : L (U t) = U t * L 1 := by simpa only [smul_eq_mul,mul_one] using L.map_smul (U t) 1
        rw [hl]; ring
    have hDL : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, L (D t.val) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
        L 1 * (∫ t, D t * φ t) := by
      rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := a) (T := c) (fun t => L (D t) * φ t)]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
        have hz : φ t = 0 := image_eq_zero_of_notMem_tsupport (fun h => ht (hsφ h))
        rw [hz,mul_zero])]
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun t => by
        change L (D t) * φ t = L 1 * (D t * φ t)
        have hl : L (D t) = D t * L 1 := by simpa only [smul_eq_mul,mul_one] using L.map_smul (D t) 1
        rw [hl]; ring
    rw [hUL,hDL,heq]
    ring
  obtain ⟨P,hrep,hinc⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_continuous_representative_of_weak_derivative hac hUtime hDtime hweak
  exact ⟨P,hrep,hweak,hinc⟩

end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.Necessity
open Evolution

/-- The source averaged zero L2 trace fixes the initial value of the actual
continuous capped spatial primitive. No pointwise raw time slice is selected. -/
private theorem continuous_cap_primitive_initial_eq_zero
    {n : ℕ} {a c : ℝ} (hac : a < c)
    (W J : PParabolic.Space n × ℝ → ℝ)
    (hW : MemLp W 2 volume) (hJ : Integrable J volume)
    (hJbound : ∀ y, 0 ≤ J y ∧ J y ≤ (W y)^2)
    (P : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a c, ℝ))
    (hrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => ∫ x, J (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a c]
      (fun t => P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hinitial : Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
      (∫⁻ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo a (a+δ), ENNReal.ofReal ((W y)^2)))
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞))) : P (PParabolic.FunctionSpaces.Evolution.initialTime hac) = 0 := by
  let clamp : ℝ → PParabolic.FunctionSpaces.Evolution.ClosedTime a c := fun t =>
    ⟨max a (min c t),le_max_left _ _,max_le hac.le (min_le_left _ _)⟩
  have hclamp : Continuous clamp :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  let H : ℝ → ℝ := fun t => P (clamp t)
  have hH : Continuous H := P.continuous.comp hclamp
  have hHa : H a = P (PParabolic.FunctionSpaces.Evolution.initialTime hac) := by
    apply congrArg P
    apply Subtype.ext
    simp [clamp,PParabolic.FunctionSpaces.Evolution.initialTime,min_eq_right hac.le]
  have hHt (t : PParabolic.FunctionSpaces.Evolution.Time a c) : H t.val = P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
    apply congrArg P
    apply Subtype.ext
    simp only [clamp,PParabolic.FunctionSpaces.Evolution.Time.toClosed]
    rw [min_eq_right t.property.2.le,max_eq_right t.property.1.le]
  let U : ℝ → ℝ := fun t => ∫ x, J (x,t)
  have hrepR : ∀ᵐ t ∂volume.restrict (Ioo a c), U t = H t := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hrep] with t ht
    exact ht.trans (hHt t).symm
  let S : ℝ → Set (PParabolic.Space n × ℝ) := fun δ => univ ×ˢ Ioo a (a+δ)
  let avgJ : ℝ → ℝ := fun δ => (1/δ) * ∫ y in S δ, J y
  let avgW : ℝ → ℝ := fun δ => (1/δ) * ∫ y in S δ, (W y)^2
  have hright : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hmeanW : Tendsto avgW (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp hinitial
    apply ht.congr'
    filter_upwards [hright] with δ hδ
    have hi : Integrable (fun y => (W y)^2) (volume.restrict (S δ)) := hW.integrable_sq.restrict
    have hn : 0 ≤ᵐ[volume.restrict (S δ)] fun y => (W y)^2 := ae_of_all _ fun y => sq_nonneg _
    change (ENNReal.ofReal (1/δ) * (∫⁻ y in S δ, ENNReal.ofReal ((W y)^2))).toReal = avgW δ
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (div_nonneg zero_le_one hδ.le),
      ENNReal.toReal_ofReal (integral_nonneg fun y => sq_nonneg _)]
  have hmeanJ : Tendsto avgJ (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ hmeanW
    · filter_upwards [hright] with δ hδ
      exact mul_nonneg (div_nonneg zero_le_one hδ.le)
        (integral_nonneg fun y => (hJbound y).1)
    · filter_upwards [hright] with δ hδ
      exact mul_le_mul_of_nonneg_left
        (integral_mono_ae hJ.restrict hW.integrable_sq.restrict
          (ae_of_all _ fun y => (hJbound y).2)) (div_nonneg zero_le_one hδ.le)
  have hJprod : Integrable J ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hJ
  have hU : Integrable U volume := hJprod.integral_prod_right
  have hFubini (δ : ℝ) : (∫ y in S δ, J y) = ∫ t in Ioo a (a+δ), U t := by
    have hi : Integrable J ((volume : Measure (PParabolic.Space n)).prod (volume.restrict (Ioo a (a+δ)))) := by
      have h := hJ.restrict (s := S δ)
      simpa only [S,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ] using h
    change (∫ y, J y ∂volume.restrict (S δ)) = _
    rw [show volume.restrict (S δ) =
      (volume : Measure (PParabolic.Space n)).prod (volume.restrict (Ioo a (a+δ))) by
        simp only [S,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]]
    exact integral_prod_symm J hi
  have havgEq : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      avgJ δ = (1/δ) * ∫ t in a..a+δ, H t := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hac)] with δ hδ
    have hsub : Ioo a (a+δ) ⊆ Ioo a c := by
      intro t ht
      exact ⟨ht.1,by linarith [ht.2,hδ.2]⟩
    have hrepδ : ∀ᵐ t ∂volume.restrict (Ioo a (a+δ)), U t = H t :=
      hrepR.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    dsimp [avgJ]
    rw [hFubini,integral_congr_ae hrepδ]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith [hδ.1] : a ≤ a+δ)]
    exact setIntegral_congr_set Ioo_ae_eq_Ioc
  have hder := intervalIntegral.integral_hasDerivAt_right
    (hH.intervalIntegrable a a) hH.stronglyMeasurable.stronglyMeasurableAtFilter hH.continuousAt
  have hmeanH : Tendsto (fun δ : ℝ => (1/δ) * ∫ t in a..a+δ, H t)
      (𝓝[>] (0:ℝ)) (𝓝 (H a)) := by
    have ht := hder.tendsto_slope_zero.mono_left
      (nhdsWithin_mono (0:ℝ) (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx))
    simpa only [smul_eq_mul,intervalIntegral.integral_same,sub_zero,one_div] using ht
  have hzero : H a = 0 := tendsto_nhds_unique hmeanH (hmeanJ.congr' havgEq)
  exact hHa.symm.trans hzero

end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.Necessity
open LocalEnergy.Weak Evolution

/-- Original mixed data, including the source zero initial L2 trace, construct
the continuous cap primitive and its unconditional finite-source endpoint
bound. The derivative and its upper source density remain literal integrals. -/
private theorem original_mixed_cap_primitive_endpoint
    {n : ℕ} (p : PParabolic.Exponent) {a c : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
      MemLp (fun x => u (x,t)) 2 volume ∧ MemLp (fun x => v (x,t)) 2 volume ∧
      (∫ x, |u (x,t)|^2) + (∫ x, |v (x,t)|^2) ≤ C)
    (huBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |u y| ≤ B)
    (hvBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |v y| ≤ B)
    (horder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ u y-v y)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hfTop : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (hfNonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ f y)
    (hfMass : (∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) ≠ ⊤)
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder univ a c),
      (∫ y, -(u y-v y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) = ∫ y, f y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c)
    (hac : a < c)
    (hinitial : Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
      (∫⁻ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo a (a+δ),
        ENNReal.ofReal ((u y-v y)^2) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞)))
    {k : ℝ} (hk : 0 < k) :
    let W := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => u y-v y)
    let F := (PParabolic.spaceTimeCylinder univ a c).indicator (fun y => PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
    let G := (PParabolic.spaceTimeCylinder univ a c).indicator (fun y => Gu y-Gv y)
    let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c f
    let J := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (W y)
    let E := fun y => inner ℝ (F y) (if |W y| < k then G y else 0)
    let B := fun y => Q y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y)
    let d := fun t : PParabolic.FunctionSpaces.Evolution.Time a c => (∫ x, B (x,t.val))-(∫ x, E (x,t.val))
    let g := fun t : PParabolic.FunctionSpaces.Evolution.Time a c => k * (∫ x, Q (x,t.val))
    ∃ P : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a c, ℝ),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => ∫ x, J (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a c]
        (fun t => P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      P (PParabolic.FunctionSpaces.Evolution.initialTime hac) = 0 ∧
      Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, d t ≤ g t) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, P t ≤ k *
        (∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c).toReal) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, s.val ≤ t.val →
        P t-P s = ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (Integrable E volume ∧ (∫ y, E y) ≤ k *
        (∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c).toReal) := by
  let W := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => u y-v y)
  let F := (PParabolic.spaceTimeCylinder univ a c).indicator (fun y => PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
  let G := (PParabolic.spaceTimeCylinder univ a c).indicator (fun y => Gu y-Gv y)
  let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c f
  let J := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive k (W y)
  let E := fun y => inner ℝ (F y) (if |W y| < k then G y else 0)
  let B := fun y => Q y * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y)
  let d := fun t : PParabolic.FunctionSpaces.Evolution.Time a c => (∫ x, B (x,t.val))-(∫ x, E (x,t.val))
  let g := fun t : PParabolic.FunctionSpaces.Evolution.Time a c => k * (∫ x, Q (x,t.val))
  let U := PParabolic.spaceTimeCylinder (univ : Set (PParabolic.Space n)) a c
  have hUset : MeasurableSet U := MeasurableSet.univ.prod measurableSet_Ioo
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (univ : Set (PParabolic.Space n)) a c = volume.restrict U := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,U,PParabolic.spaceTimeCylinder,Measure.volume_eq_prod,← Measure.prod_restrict,
      Measure.restrict_univ]
  obtain ⟨hJ,hE,hB,hcap⟩ := original_mixed_global_cap_distribution p u v Gu Gv hu hv
    hL2 huBound hvBound horder f hfTop hfNonneg hfMass hequation hac hk
  obtain ⟨P,hrep,hweak,hinc⟩ := continuous_scalar_primitive_of_joint_cap_identity hac J E B hJ hE hB hcap
  have hL2' : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
      MemLp (fun x => u (x,t)) 2 (volume.restrict univ) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict univ) ∧
      (∫ x in univ, |u (x,t)|^2)+(∫ x in univ, |v (x,t)|^2) ≤ C := by
    simpa only [Measure.restrict_univ] using hL2
  have hw2 := PParabolic.Comparison.Internal.Necessity.difference_originals_memLp_two p n univ a c u v Gu Gv hu hv hL2'
  have hW2 : MemLp W 2 volume := by
    simpa only [W,Measure.volume_eq_prod,Measure.restrict_univ] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp (fun y => u y-v y) (hw2.1.sub hw2.2)
  have htrace : Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
      (∫⁻ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo a (a+δ), ENNReal.ofReal ((W y)^2)))
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞)) := by
    apply hinitial.congr'
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hac)] with δ hδ
    have hsub : (univ : Set (PParabolic.Space n)) ×ˢ Ioo a (a+δ) ⊆ U := by
      intro y hy
      exact ⟨mem_univ _,hy.2.1,by linarith [hy.2.2,hδ.2]⟩
    congr 1
    rw [hμ,Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_Ioo),
      inter_eq_left.mpr hsub]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)] with y hy
    have hyU := hsub hy
    change y ∈ univ ×ˢ Ioo a c at hyU
    simp only [W,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,indicator_of_mem hyU]
  have hP0 : P (PParabolic.FunctionSpaces.Evolution.initialTime hac) = 0 :=
    continuous_cap_primitive_initial_eq_zero hac W J hW2 hJ
      (fun y => signedPrimitive_le_sq hk (W y)) P hrep htrace
  have hfi : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_of_nonneg_lintegral_ne_top hfTop.aestronglyMeasurable hfNonneg hfMass
  have hQ : Integrable Q volume := by
    apply memLp_one_iff_integrable.mp
    simpa only [Q,Measure.volume_eq_prod,Measure.restrict_univ] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp f (memLp_one_iff_integrable.mpr hfi)
  have hQ0 : ∀ᵐ y ∂volume, 0 ≤ Q y := by
    have hr : ∀ᵐ y ∂volume, y ∈ U → 0 ≤ f y :=
      (ae_restrict_iff' hUset).mp (by simpa only [← hμ] using hfNonneg)
    filter_upwards [hr] with y hy
    by_cases hmem : y ∈ U
    · change y ∈ univ ×ˢ Ioo a c at hmem
      simpa only [Q,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,indicator_of_mem hmem] using hy hmem
    · change y ∉ univ ×ˢ Ioo a c at hmem
      simp only [Q,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,indicator_of_notMem hmem,le_refl]
  have hE0 (y : PParabolic.Space n × ℝ) : 0 ≤ E y := by
    by_cases hy : y ∈ U
    · dsimp only [E,F,G]
      rw [indicator_of_mem hy,indicator_of_mem hy]
      split_ifs
      · exact PParabolic.Equation.Internal.pFlux_monotone p (Gu y) (Gv y)
      · simp only [inner_zero_right,le_refl]
    · dsimp only [E,F]
      rw [indicator_of_notMem hy,inner_zero_left]
  have hBQ : ∀ᵐ y ∂volume, B y ≤ k * Q y := by
    filter_upwards [hQ0] with y hy
    have hTk : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation k (W y) ≤ k :=
      max_le (by linarith) (min_le_right _ _)
    dsimp only [B]
    simpa only [mul_comm k] using mul_le_mul_of_nonneg_left hTk hy
  have hJprod : Integrable J ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hJ
  have hEprod : Integrable E ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hE
  have hBprod : Integrable B ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hB
  have hQprod : Integrable Q ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hQ
  have hQ0prod : ∀ᵐ y ∂(volume : Measure (PParabolic.Space n)).prod volume, 0 ≤ Q y := by
    simpa only [← Measure.volume_eq_prod] using hQ0
  have hBQprod : ∀ᵐ y ∂(volume : Measure (PParabolic.Space n)).prod volume, B y ≤ k*Q y := by
    simpa only [← Measure.volume_eq_prod] using hBQ
  have hQ0s := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hQ0prod)
  have hBQs := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hBQprod)
  have hDreal : Integrable (fun t : ℝ => (∫ x, B (x,t))-(∫ x, E (x,t))) volume :=
    hBprod.integral_prod_right.sub hEprod.integral_prod_right
  have hgreal : Integrable (fun t : ℝ => k * ∫ x, Q (x,t)) volume :=
    hQprod.integral_prod_right.const_mul k
  have hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hDreal.integrableOn))
  have hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hgreal.integrableOn))
  have hderiv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, d t ≤ g t := by
    dsimp only [d,g]
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := a) (T := c)
      (P := fun t => (∫ x, B (x,t))-(∫ x, E (x,t)) ≤ k * ∫ x, Q (x,t))).mpr
    apply ae_restrict_of_ae
    filter_upwards [hBprod.prod_left_ae,hEprod.prod_left_ae,hQprod.prod_left_ae,hBQs] with t hBt hEt hQt hineq
    have hi := integral_mono_ae hBt (hQt.const_mul k) hineq
    rw [integral_const_mul] at hi
    have hpos : 0 ≤ ∫ x, E (x,t) := integral_nonneg fun x => hE0 (x,t)
    linarith
  have hgnonnegReal : ∀ᵐ t ∂volume, 0 ≤ k * ∫ x, Q (x,t) := by
    filter_upwards [hQ0s] with t ht
    exact mul_nonneg hk.le (integral_nonneg_of_ae ht)
  have hgnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, 0 ≤ g t :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr (ae_restrict_of_ae hgnonnegReal)
  have hQint : (∫ y, Q y) = (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) := by
    simpa only [mul_one,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.restrict_univ,← Measure.volume_eq_prod,Q] using
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_pairing_eq (μ := (volume : Measure (PParabolic.Space n)))
        f (fun _ => 1)).symm
  have hfint : (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) =
      (∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c).toReal := by
    have he := congrArg ENNReal.toReal (ofReal_integral_eq_lintegral_ofReal hfi hfNonneg)
    simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hfNonneg)] using he
  have hG : (∫ t, g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ≤
      k * (∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c).toReal := by
    calc
      _ = ∫ t in Ioo a c, k * ∫ x, Q (x,t) := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp _
      _ ≤ ∫ t, k * ∫ x, Q (x,t) :=
        integral_mono_measure Measure.restrict_le_self hgnonnegReal hgreal
      _ = k * ∫ y, Q y := by rw [integral_const_mul,← integral_prod_symm Q hQprod,← Measure.volume_eq_prod]
      _ = _ := by rw [hQint,hfint]
  have hUtime : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => ∫ x, J (x,t.val)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hJprod.integral_prod_right.integrableOn))
  have hbound := PParabolic.Boundary.Internal.Evolution.continuous_scalar_distributional_primitive_endpoint_bound hac
    (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => ∫ x, J (x,t.val)) d g P hUtime hd hg hweak hrep hP0
    hderiv hgnonneg (k * (∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c).toReal) hG
  let Pplus : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a c, ℝ) :=
    ⟨fun t => max (P t) 0, P.continuous.max continuous_const⟩
  have hPP : P = Pplus := PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hac P Pplus (by
    filter_upwards [hrep] with t ht
    have hn : 0 ≤ P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
      rw [← ht]
      exact integral_nonneg fun x => (signedPrimitive_le_sq hk (W (x,t.val))).1
    change P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = max (P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0
    exact (max_eq_left hn).symm)
  have hPt0 : 0 ≤ P (PParabolic.FunctionSpaces.Evolution.terminalTime hac) := by
    have he := congrArg (fun H : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a c,ℝ) => H (PParabolic.FunctionSpaces.Evolution.terminalTime hac)) hPP
    change P (PParabolic.FunctionSpaces.Evolution.terminalTime hac) = max (P (PParabolic.FunctionSpaces.Evolution.terminalTime hac)) 0 at he
    exact (le_max_right _ _).trans_eq he.symm
  have htimeIntegral (A : PParabolic.Space n × ℝ → ℝ) (hA : Integrable A volume)
      (hAzero : ∀ y, y.2 ∉ Ioo a c → A y = 0) :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, (∫ x, A (x,t.val)) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) = ∫ y, A y := by
    have hAp : Integrable A ((volume : Measure (PParabolic.Space n)).prod volume) := by
      simpa only [← Measure.volume_eq_prod] using hA
    calc
      _ = ∫ t in Ioo a c, ∫ x, A (x,t) := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp _
      _ = ∫ t, ∫ x, A (x,t) := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        exact integral_eq_zero_of_ae (ae_of_all _ fun x => hAzero (x,t) ht)
      _ = _ := (integral_prod_symm A hAp).symm
  have hEint := htimeIntegral E hE (by
    intro y hy
    have hny : y ∉ PParabolic.spaceTimeCylinder univ a c := fun h => hy h.2
    dsimp only [E,F]
    rw [indicator_of_notMem hny,inner_zero_left])
  have hBint := htimeIntegral B hB (by
    intro y hy
    have hny : y ∉ (univ : Set (PParabolic.Space n)) ×ˢ Ioo a c := fun h => hy h.2
    simp only [B,Q,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,indicator_of_notMem hny,zero_mul])
  have hBT : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => ∫ x, B (x,t.val)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hBprod.integral_prod_right.integrableOn))
  have hET : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => ∫ x, E (x,t.val)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hEprod.integral_prod_right.integrableOn))
  have hfullslice : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hac) (PParabolic.FunctionSpaces.Evolution.terminalTime hac) = PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
    have hs : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hac) (PParabolic.FunctionSpaces.Evolution.terminalTime hac) = univ := by
      ext t
      simp only [PParabolic.FunctionSpaces.Internal.Evolution.timeSlice,PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val,PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val,mem_ofPred_eq,mem_univ,iff_true]
      exact ⟨t.property.1,t.property.2.le⟩
    simp only [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure,hs,Measure.restrict_univ]
  have hterminal := hinc (PParabolic.FunctionSpaces.Evolution.initialTime hac) (PParabolic.FunctionSpaces.Evolution.terminalTime hac) hac.le
  change P (PParabolic.FunctionSpaces.Evolution.terminalTime hac)-P (PParabolic.FunctionSpaces.Evolution.initialTime hac) =
    ∫ t, (∫ x, B (x,t.val))-(∫ x, E (x,t.val))
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hac) (PParabolic.FunctionSpaces.Evolution.terminalTime hac) at hterminal
  rw [hP0,sub_zero,hfullslice,integral_sub hBT hET,hEint,hBint] at hterminal
  have hforcing : (∫ y, B y) ≤ k *
      (∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c).toReal := by
    calc
      _ ≤ ∫ y, k * Q y := integral_mono_ae hB (hQ.const_mul k) hBQ
      _ = _ := by rw [integral_const_mul,hQint,hfint]
  have henergy : (∫ y, E y) ≤ k *
      (∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c).toReal := by
    linarith
  exact ⟨P,hrep,hP0,hd,hderiv,hbound,hinc,hE,henergy⟩

end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.Necessity
open LocalEnergy.Weak Evolution

/-- The original whole-space mixed equation and its source zero initial L2
trace give the slice-mass bound. The source mass is extended; its infinite
case is included. No endpoint estimate is an input. -/
private theorem original_mixed_forced_slice_mass
    {n : ℕ} (p : PParabolic.Exponent) {a c : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
      MemLp (fun x => u (x,t)) 2 volume ∧ MemLp (fun x => v (x,t)) 2 volume ∧
      (∫ x, |u (x,t)|^2) + (∫ x, |v (x,t)|^2) ≤ C)
    (huBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |u y| ≤ B)
    (hvBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |v y| ≤ B)
    (horder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ u y-v y)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hfTop : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (hfNonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ f y)
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder univ a c),
      (∫ y, -(u y-v y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) = ∫ y, f y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c)
    (hac : a < c)
    (hinitial : Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
      (∫⁻ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo a (a+δ),
        ENNReal.ofReal ((u y-v y)^2) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞))) :
    ∀ᵐ t ∂volume.restrict (Ioo a c),
      (∫⁻ x, ENNReal.ofReal (u (x,t)-v (x,t))) ≤
        ∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c := by
  let M := ∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c
  by_cases hfinite : M ≠ ⊤
  · have hcap (j : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo a c),
        (∫ x, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) (u (x,t)-v (x,t))) ≤
          PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j * M.toReal := by
      obtain ⟨P,hrep,_,_,_,hbound,_⟩ := original_mixed_cap_primitive_endpoint p u v Gu Gv hu hv
        hL2 huBound hvBound horder f hfTop hfNonneg hfinite hequation hac hinitial (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos j)
      apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := a) (T := c)
        (P := fun t => (∫ x, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) (u (x,t)-v (x,t))) ≤
          PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j * M.toReal)).mp
      filter_upwards [hrep] with t ht
      calc
        (∫ x, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) (u (x,t.val)-v (x,t.val))) =
            ∫ x, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)
              (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => u y-v y) (x,t.val)) := by
          apply integral_congr_ae
          exact ae_of_all _ fun x => by
            change PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) (u (x,t.val)-v (x,t.val)) =
              PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => u y-v y) (x,t.val))
            rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,indicator_of_mem
              (show (x,t.val) ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioo a c from ⟨mem_univ _,t.property⟩)]
        _ = P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := ht
        _ ≤ PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j * M.toReal := hbound (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    obtain ⟨C,hL2s⟩ := hL2
    have horderProd : ∀ᵐ y ∂(volume : Measure (PParabolic.Space n)).prod (volume.restrict (Ioo a c)),
        0 ≤ u y-v y := by simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.restrict_univ] using horder
    have horders := Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae horderProd)
    have hprimitive (j : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo a c),
        Integrable (fun x => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j (u (x,t)-v (x,t))) volume ∧
        (∫ x, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j (u (x,t)-v (x,t))) ≤ M.toReal := by
      filter_upwards [hcap j,hL2s,horders] with t ht h2 ho
      have he : 0 < PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j := PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos j
      have hJ : Integrable (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)
          (u (x,t)-v (x,t))) volume :=
        integrable_signedPrimitive_of_memLp_two (h2.1.sub h2.2.1) he
      have heq : (fun x => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j (u (x,t)-v (x,t))) =ᵐ[volume]
          (fun x => (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)⁻¹ * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)
            (u (x,t)-v (x,t))) := by
        filter_upwards [ho] with x hx
        exact sourceSignPrimitive_eq_normalized_signedPrimitive j hx
      refine ⟨(hJ.const_mul (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)⁻¹).congr heq.symm,?_⟩
      rw [integral_congr_ae heq,integral_const_mul]
      calc
        _ ≤ (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)⁻¹ * (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j * M.toReal) :=
          mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr he.le)
        _ = M.toReal := by rw [← mul_assoc,inv_mul_cancel₀ he.ne',one_mul]
    have hall : ∀ᵐ t ∂volume.restrict (Ioo a c), ∀ j : ℕ,
        Integrable (fun x => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j (u (x,t)-v (x,t))) volume ∧
        (∫ x, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j (u (x,t)-v (x,t))) ≤ M.toReal :=
      ae_all_iff.mpr hprimitive
    filter_upwards [hall,hL2s,horders] with t ht h2 ho
    have hfatou := PParabolic.Boundary.Internal.Necessity.source_sign_primitives_bound_extended_mass volume
      (fun x => u (x,t)-v (x,t)) (h2.1.sub h2.2.1).aestronglyMeasurable M.toReal ENNReal.toReal_nonneg ht
    have hm : (∫⁻ x, ENNReal.ofReal (u (x,t)-v (x,t))) =
        ∫⁻ x, ENNReal.ofReal (max (u (x,t)-v (x,t)) 0) := by
      apply lintegral_congr_ae
      filter_upwards [ho] with x hx
      change 0 ≤ u (x,t)-v (x,t) at hx
      rw [max_eq_left hx]
    rw [hm]
    exact hfatou.trans_eq (ENNReal.ofReal_toReal hfinite)
  · have htop : M = ⊤ := not_ne_iff.mp hfinite
    change ∀ᵐ t ∂volume.restrict (Ioo a c), (∫⁻ x, ENNReal.ofReal (u (x,t)-v (x,t))) ≤ M
    rw [htop]
    exact ae_of_all _ fun t => le_top

/-- The source space-time mass has the interval-length factor. -/
private theorem original_mixed_forced_spaceTime_mass
    {n : ℕ} (p : PParabolic.Exponent) {a c : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
      MemLp (fun x => u (x,t)) 2 volume ∧ MemLp (fun x => v (x,t)) 2 volume ∧
      (∫ x, |u (x,t)|^2) + (∫ x, |v (x,t)|^2) ≤ C)
    (huBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |u y| ≤ B)
    (hvBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |v y| ≤ B)
    (horder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ u y-v y)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hfTop : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (hfNonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ f y)
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder univ a c),
      (∫ y, -(u y-v y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) = ∫ y, f y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c)
    (hac : a < c)
    (hinitial : Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
      (∫⁻ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo a (a+δ),
        ENNReal.ofReal ((u y-v y)^2) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞))) :
    (∫⁻ y, ENNReal.ofReal (u y-v y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) ≤
      ENNReal.ofReal (c-a) * (∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) := by
  have hslice := original_mixed_forced_slice_mass p u v Gu Gv hu hv hL2 huBound hvBound
    horder f hfTop hfNonneg hequation hac hinitial
  have hm : AEMeasurable (fun y => ENNReal.ofReal (u y-v y))
      ((volume : Measure (PParabolic.Space n)).prod (volume.restrict (Ioo a c))) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.restrict_univ,Function.comp_def,Pi.sub_apply] using
      ENNReal.measurable_ofReal.comp_aemeasurable (hu.value_memLp.sub hv.value_memLp).aestronglyMeasurable.aemeasurable
  simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.restrict_univ]
  rw [lintegral_prod_symm _ hm]
  calc
    _ ≤ ∫⁻ t in Ioo a c, (∫⁻ y, ENNReal.ofReal (f y)
        ∂(volume : Measure (PParabolic.Space n)).prod (volume.restrict (Ioo a c))) := by
      apply lintegral_mono_ae
      simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.restrict_univ] using hslice
    _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,mul_comm]

end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.Necessity
open LocalEnergy.Weak Evolution

/-- The source T_k test gives the original whole-space truncation-gradient
energy, including infinite extended forcing mass. -/
private theorem original_mixed_forced_truncation_energy
    {n : ℕ} (p : PParabolic.Exponent) {a c : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
      MemLp (fun x => u (x,t)) 2 volume ∧ MemLp (fun x => v (x,t)) 2 volume ∧
      (∫ x, |u (x,t)|^2) + (∫ x, |v (x,t)|^2) ≤ C)
    (huBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |u y| ≤ B)
    (hvBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |v y| ≤ B)
    (horder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ u y-v y)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hfTop : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (hfNonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ f y)
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder univ a c),
      (∫ y, -(u y-v y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) = ∫ y, f y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c)
    (hp : 2 < p.val) (hac : a < c)
    (hinitial : Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
      (∫⁻ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo a (a+δ),
        ENNReal.ofReal ((u y-v y)^2) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞)))
    (k : ℝ) (hk : 0 < k) :
    (∫⁻ y, if 0 < u y-v y ∧ u y-v y < k then
      ENNReal.ofReal (‖Gu y-Gv y‖^p.val) else 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) ≤
      ENNReal.ofReal ((2:ℝ)^(p.val-2)*k) *
        (∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) := by
  let M := ∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c
  have hCpos : 0 < (2:ℝ)^(p.val-2)*k := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hk
  by_cases hfinite : M ≠ ⊤
  · let U := PParabolic.spaceTimeCylinder (univ : Set (PParabolic.Space n)) a c
    have hUset : MeasurableSet U := MeasurableSet.univ.prod measurableSet_Ioo
    let W := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => u y-v y)
    let F := U.indicator (fun y => PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
    let G := U.indicator (fun y => Gu y-Gv y)
    let E := fun y => inner ℝ (F y) (if |W y| < k then G y else 0)
    let L := fun y => if 0 < W y ∧ W y < k then ‖G y‖^p.val else 0
    obtain ⟨_,_,_,_,_,_,_,hE,henergy⟩ := original_mixed_cap_primitive_endpoint p u v Gu Gv hu hv
      hL2 huBound hvBound horder f hfTop hfNonneg hfinite hequation hac hinitial hk
    have hWp : MemLp W p.q volume := by
      simpa only [W,Measure.volume_eq_prod,Measure.restrict_univ] using
        PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp (fun y => u y-v y) (hu.value_memLp.sub hv.value_memLp)
    have hG : MemLp G p.q volume := by
      simpa only [G,U,PParabolic.spaceTimeCylinder,Measure.volume_eq_prod,Measure.restrict_univ] using
        PParabolic.Comparison.Internal.memLp_zero_time_extension (D := (univ : Set (PParabolic.Space n))) a c p.q
          (fun y => Gu y-Gv y) (hu.gradient_memLp.sub hv.gradient_memLp)
    have hpow : Integrable (fun y => ‖G y‖^p.val) volume := by
      simpa only [p.q_toReal] using hG.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    have hL : Integrable L volume := by
      have hset : NullMeasurableSet {y | 0 < W y ∧ W y < k} volume :=
        (nullMeasurableSet_lt aemeasurable_const hWp.aestronglyMeasurable.aemeasurable).inter
          (nullMeasurableSet_lt hWp.aestronglyMeasurable.aemeasurable aemeasurable_const)
      apply (hpow.indicator₀ hset).congr
      exact ae_of_all _ fun y => by
        by_cases hb : 0 < W y ∧ W y < k <;> simp [L,hb]
    have hL0 (y : PParabolic.Space n × ℝ) : 0 ≤ L y := by
      dsimp only [L]
      split_ifs
      · exact Real.rpow_nonneg (norm_nonneg _) _
      · exact le_rfl
    have hE0 (y : PParabolic.Space n × ℝ) : 0 ≤ E y := by
      by_cases hy : y ∈ U
      · dsimp only [E,F,G]
        rw [indicator_of_mem hy,indicator_of_mem hy]
        split_ifs
        · exact PParabolic.Equation.Internal.pFlux_monotone p (Gu y) (Gv y)
        · simp only [inner_zero_right,le_refl]
      · dsimp only [E,F]
        rw [indicator_of_notMem hy,inner_zero_left]
    have hpoint (y : PParabolic.Space n × ℝ) : (2:ℝ)^(2-p.val)*L y ≤ E y := by
      by_cases hband : 0 < W y ∧ W y < k
      · have hy : y ∈ U := by
          by_contra hny
          have hWzero : W y = 0 := by
            change y ∉ univ ×ˢ Ioo a c at hny
            simp only [W,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,indicator_of_notMem hny]
          rw [hWzero] at hband
          exact lt_irrefl 0 hband.1
        have hsmall : |W y| < k := abs_lt.mpr ⟨by linarith [hband.1],hband.2⟩
        dsimp only [L,E,F,G]
        rw [if_pos hband,if_pos hsmall,indicator_of_mem hy,indicator_of_mem hy]
        exact PParabolic.Equation.Internal.Necessity.pFlux_sharp_monotonicity p hp n (Gu y) (Gv y)
      · dsimp only [L]
        rw [if_neg hband,mul_zero]
        exact hE0 y
    have hI : (2:ℝ)^(2-p.val) * (∫ y, L y) ≤ k*M.toReal := by
      calc
        _ = ∫ y, (2:ℝ)^(2-p.val)*L y := (integral_const_mul _ _).symm
        _ ≤ ∫ y, E y := integral_mono_ae (hL.const_mul _) hE (ae_of_all _ hpoint)
        _ ≤ _ := henergy
    have hcprod : (2:ℝ)^(p.val-2)*(2:ℝ)^(2-p.val) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),show p.val-2+(2-p.val)=0 by ring,Real.rpow_zero]
    have hbound : (∫ y, L y) ≤ ((2:ℝ)^(p.val-2)*k)*M.toReal := by
      calc
        _ = (2:ℝ)^(p.val-2)*((2:ℝ)^(2-p.val)*(∫ y, L y)) := by
          rw [← mul_assoc,hcprod,one_mul]
        _ ≤ (2:ℝ)^(p.val-2)*(k*M.toReal) :=
          mul_le_mul_of_nonneg_left hI (Real.rpow_nonneg (by norm_num) _)
        _ = _ := by ring
    have hLext : (fun y => ENNReal.ofReal (L y)) = U.indicator
        (fun y => if 0 < u y-v y ∧ u y-v y < k then
          ENNReal.ofReal (‖Gu y-Gv y‖^p.val) else 0) := by
      funext y
      by_cases hy : y ∈ U
      · have hy' : y ∈ univ ×ˢ Ioo a c := hy
        simp only [L,W,G,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,indicator_of_mem hy,indicator_of_mem hy']
        split_ifs
        · rfl
        · exact ENNReal.ofReal_zero
      · have hy' : y ∉ univ ×ˢ Ioo a c := hy
        simp only [L,W,G,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,indicator_of_notMem hy,
          indicator_of_notMem hy',lt_self_iff_false,false_and,if_false,ENNReal.ofReal_zero]
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (univ : Set (PParabolic.Space n)) a c = volume.restrict U := by
      simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,U,PParabolic.spaceTimeCylinder,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
    have hmassL : (∫⁻ y, ENNReal.ofReal (L y)) =
        ∫⁻ y, if 0 < u y-v y ∧ u y-v y < k then
          ENNReal.ofReal (‖Gu y-Gv y‖^p.val) else 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c := by
      rw [hLext,lintegral_indicator hUset,← hμ]
    rw [← hmassL,← ofReal_integral_eq_lintegral_ofReal hL (ae_of_all _ hL0)]
    calc
      _ ≤ ENNReal.ofReal (((2:ℝ)^(p.val-2)*k)*M.toReal) := ENNReal.ofReal_le_ofReal hbound
      _ = _ := by rw [ENNReal.ofReal_mul hCpos.le,ENNReal.ofReal_toReal hfinite]
  · have htop : M = ⊤ := not_ne_iff.mp hfinite
    change _ ≤ ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M
    rw [htop,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCpos).ne']
    exact le_top

/-- Both whole-space source tests are produced simultaneously from the one
original mixed equation and its zero initial trace. -/
private theorem original_mixed_forced_difference_tests
    {n : ℕ} (p : PParabolic.Exponent) {a c : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p univ a c v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
      MemLp (fun x => u (x,t)) 2 volume ∧ MemLp (fun x => v (x,t)) 2 volume ∧
      (∫ x, |u (x,t)|^2) + (∫ x, |v (x,t)|^2) ≤ C)
    (huBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |u y| ≤ B)
    (hvBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, |v y| ≤ B)
    (horder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ u y-v y)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hfTop : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
    (hfNonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c, 0 ≤ f y)
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder univ a c),
      (∫ y, -(u y-v y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) = ∫ y, f y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c)
    (hp : 2 < p.val) (hac : a < c)
    (hinitial : Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
      (∫⁻ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo a (a+δ),
        ENNReal.ofReal ((u y-v y)^2) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c))
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞))) :
    let M := ∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c
    (∀ᵐ t ∂volume.restrict (Ioo a c),
      (∫⁻ x, ENNReal.ofReal (u (x,t)-v (x,t))) ≤ M) ∧
    ∀ k : ℝ, 0 < k →
      (∫⁻ y, if 0 < u y-v y ∧ u y-v y < k then
        ENNReal.ofReal (‖Gu y-Gv y‖^p.val) else 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a c) ≤
        ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M := by
  refine ⟨original_mixed_forced_slice_mass p u v Gu Gv hu hv hL2 huBound hvBound
    horder f hfTop hfNonneg hequation hac hinitial,?_⟩
  intro k hk
  exact original_mixed_forced_truncation_energy p u v Gu Gv hu hv hL2 huBound hvBound
    horder f hfTop hfNonneg hequation hp hac hinitial k hk

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity

private theorem ae_memLp_spatial_sections_finiteExponent {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] (p : PParabolic.Exponent) {ν : Measure ℝ} [SFinite ν]
    {f : PParabolic.Space n × ℝ → E} (hf : MemLp f p.q ((volume : Measure (PParabolic.Space n)).prod ν)) :
    ∀ᵐ t ∂ν, MemLp (fun x => f (x,t)) p.q volume := by
  have hpower : Integrable (fun y => ‖f y‖^p.val)
      ((volume : Measure (PParabolic.Space n)).prod ν) := by
    simpa only [p.q_toReal] using hf.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  filter_upwards [hf.aestronglyMeasurable.prodMk_right,hpower.prod_left_ae] with t hsm hint
  have hmem1 : MemLp (fun x => ‖f (x,t)‖^p.val) 1 volume :=
    memLp_one_iff_integrable.mpr hint
  have hmemq : MemLp (fun x => ‖f (x,t)‖^p.q.toReal) (p.q/p.q) volume := by
    simpa only [p.q_toReal,ENNReal.div_self p.q_ne_zero p.q_lt_top.ne] using hmem1
  exact (memLp_norm_rpow_iff hsm p.q_ne_zero p.q_lt_top.ne).mp hmemq

/-- On the whole Euclidean space, every actual finite-p W1 witness has the
source compact-smooth approximation required by W10. The radial cutoff error
in the gradient is controlled by the global Lp value tail and the O(R^-1)
derivative bound. -/
private theorem exists_w10p_univ_of_w1p {n : ℕ} (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W1pFunction (Set.univ : Set (PParabolic.Space n)) p.q) :
    ∃ z : PParabolic.FunctionSpaces.W10pFunction (Set.univ : Set (PParabolic.Space n)) p.q,
      z.toW1pFunction.toFun = u.toFun ∧ z.toW1pFunction.grad = u.grad := by
  have hu : MemLp u.toFun p.q (volume : Measure (PParabolic.Space n)) := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using u.memLp
  have hgrad (i : Fin n) : MemLp (fun x => u.grad x i) p.q (volume : Measure (PParabolic.Space n)) := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using u.gradMemLp i
  obtain ⟨χ,C,hC,hχ,hχlim,hχderiv⟩ := PParabolic.FunctionSpaces.Internal.exists_smooth_radial_cutoff_sequence n
  let dχ := fun (k : ℕ) (i : Fin n) (x : PParabolic.Space n) => fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i)
  let wk : ℕ → PParabolic.FunctionSpaces.W1pFunction (Set.univ : Set (PParabolic.Space n)) p.q := fun k =>
    PParabolic.FunctionSpaces.Internal.BoundaryTrace.compactSmooth_mul p isOpen_univ u (χ k) (hχ k).1 (hχ k).2.1
  let zwit : ∀ k, ∃ z : PParabolic.FunctionSpaces.W10pFunction (Set.univ : Set (PParabolic.Space n)) p.q, z.toW1pFunction = wk k := by
    intro k
    exact PParabolic.FunctionSpaces.Internal.CompactSobolev.exists_w10p_of_compact_ae_support p
      isOpen_univ (hχ k).2.1.isCompact (Set.subset_univ _) (wk k)
      (Eventually.of_forall fun x hx => by
        change (χ k x) * u.toFun x = 0
        rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])
  let zk : ℕ → PParabolic.FunctionSpaces.W10pFunction (Set.univ : Set (PParabolic.Space n)) p.q := fun k => (zwit k).choose
  have hzk (k : ℕ) : (zk k).toW1pFunction = wk k := (zwit k).choose_spec
  have hzkV (k : ℕ) : (zk k).toW1pFunction.toFun = fun x => χ k x * u.toFun x := by
    exact congrArg PParabolic.FunctionSpaces.W1pFunction.toFun (hzk k)
  have hzkG (k : ℕ) : (zk k).toW1pFunction.grad =
      fun x i => χ k x * u.grad x i + u.toFun x * dχ k i x := by
    exact congrArg PParabolic.FunctionSpaces.W1pFunction.grad (hzk k)
  have hχae : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
      Tendsto (fun k => χ k x) atTop (𝓝 1) :=
    ae_of_all _ fun x => hχlim x
  have hvalue : Tendsto (fun k => eLpNorm
      (fun x => (zk k).toW1pFunction.toFun x-u.toFun x) p.q volume)
      atTop (𝓝 0) := by
    have ht := PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_cutoff_mul_sub p.q_ne_zero p.q_lt_top.ne
      (fun k => (hχ k).1.continuous.aestronglyMeasurable)
      (fun k x => (hχ k).2.2.1 x) hχae hu
    apply ht.congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards with x
    rw [hzkV k]
    rfl
  have hgradient (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => (zk k).toW1pFunction.grad x i-u.grad x i) p.q volume)
      atTop (𝓝 0) := by
    let A : ℕ → PParabolic.Space n → ℝ := fun k x => χ k x * u.grad x i-u.grad x i
    let B : ℕ → PParabolic.Space n → ℝ := fun k x => u.toFun x * dχ k i x
    have hA : Tendsto (fun k => eLpNorm (A k) p.q volume) atTop (𝓝 0) := by
      have ht := PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_cutoff_mul_sub p.q_ne_zero p.q_lt_top.ne
        (fun k => (hχ k).1.continuous.aestronglyMeasurable)
        (fun k x => (hχ k).2.2.1 x) hχae (hgrad i)
      apply ht.congr
      intro k
      apply eLpNorm_congr_ae
      filter_upwards with x
      rfl
    have hBmem (k : ℕ) : MemLp (B k) p.q volume := by
      have hdi : MemLp (dχ k i) ⊤ volume := by
        let hd : PParabolic.Space n → ℝ := dχ k i
        have hcont : Continuous hd := by
          dsimp [hd,dχ]
          exact ((hχ k).1.continuous_fderiv (by norm_num)).clm_apply continuous_const
        have hcompact : HasCompactSupport hd := by
          dsimp [hd,dχ]
          exact HasCompactSupport.fderiv_apply ℝ (hχ k).2.1 (PParabolic.FunctionSpaces.Internal.basisVec i)
        exact hcont.memLp_of_hasCompactSupport hcompact
      exact hu.fun_mul hdi
    have hdiPoint (x : PParabolic.Space n) : Tendsto (fun k => dχ k i x) atTop (𝓝 0) := by
      have hop : Tendsto (fun k => ‖fderiv ℝ (χ k) x‖) atTop (𝓝 0) :=
        by
          have ht := (continuous_norm.tendsto (0 : PParabolic.Space n →L[ℝ] ℝ)).comp (hχderiv x)
          change Tendsto (fun k => ‖fderiv ℝ (χ k) x‖) atTop
            (𝓝 ‖(0 : PParabolic.Space n →L[ℝ] ℝ)‖) at ht
          simpa only [norm_zero] using ht
      have hcoord (k : ℕ) : ‖dχ k i x‖ ≤ ‖fderiv ℝ (χ k) x‖ := by
        have hbasis : ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ ≤ 1 := by simp [PParabolic.FunctionSpaces.Internal.basisVec, Pi.norm_single]
        dsimp [dχ]
        calc
          _ ≤ ‖fderiv ℝ (χ k) x‖ * ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ := (fderiv ℝ (χ k) x).le_opNorm _
          _ ≤ ‖fderiv ℝ (χ k) x‖ := mul_le_of_le_one_right (norm_nonneg _) hbasis
      have hnorm : Tendsto (fun k => ‖dχ k i x‖) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hop
          (fun _ => norm_nonneg _) hcoord
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    have hBae : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
        Tendsto (fun k => B k x) atTop (𝓝 0) := by
      filter_upwards with x
      simpa only [B, mul_zero] using (hdiPoint x).const_mul (u.toFun x)
    have hbound (k : ℕ) : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
        ‖B k x‖ ≤ ‖C * ‖u.toFun x‖‖ := by
      apply Eventually.of_forall
      intro x
      have hbasis : ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ ≤ 1 := by simp [PParabolic.FunctionSpaces.Internal.basisVec, Pi.norm_single]
      have hdle : ‖dχ k i x‖ ≤ C := by
        calc
          _ ≤ ‖fderiv ℝ (χ k) x‖ * ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ := (fderiv ℝ (χ k) x).le_opNorm _
          _ ≤ (C/((k:ℝ)+1))*1 := by
            exact mul_le_mul ((hχ k).2.2.2 x) hbasis (norm_nonneg _) (div_nonneg hC (by positivity))
          _ = C/((k:ℝ)+1) := by ring
          _ ≤ C := by
            apply (div_le_self hC ?_)
            norm_num
      calc
        ‖B k x‖ = ‖u.toFun x‖ * ‖dχ k i x‖ := norm_mul _ _
        _ ≤ ‖u.toFun x‖ * C := mul_le_mul_of_nonneg_left hdle (norm_nonneg _)
        _ = C * ‖u.toFun x‖ := by ring
        _ = ‖C * ‖u.toFun x‖‖ := by rw [Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))]
    have hdom : MemLp (fun x => C * ‖u.toFun x‖) p.q volume := hu.norm.const_mul C
    have hBlim : Tendsto (fun k => eLpNorm (B k) p.q volume) atTop (𝓝 0) := by
      have ht := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
        p.q_ne_zero p.q_lt_top.ne (fun k => (hBmem k).aestronglyMeasurable) MemLp.zero hdom hbound hBae
      have htarget : Tendsto (fun k => eLpNorm
          (fun x => B k x - (0 : PParabolic.Space n → ℝ) x) p.q volume) atTop (𝓝 0) := ht
      simpa only [Pi.zero_apply, sub_zero] using htarget
    have hdecomp (k : ℕ) : (fun x => (zk k).toW1pFunction.grad x i-u.grad x i) = A k+B k := by
      funext x
      rw [hzkG k]
      dsimp [A,B,dχ]
      ring
    have hsum : Tendsto (fun k => eLpNorm (A k+B k) p.q volume) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hA.add hBlim)
        (fun _ => zero_le)
      intro k
      exact eLpNorm_add_le Fact.out
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le)
    intro k
    apply le_of_eq
    apply eLpNorm_congr_ae
    exact Eventually.of_forall fun x => congrFun (hdecomp k) x
  exact PParabolic.FunctionSpaces.Internal.exists_w10p_of_eLpNorm_tendsto p u.memLp u.gradMemLp zk
    (by simpa only [Measure.restrict_univ] using hvalue)
    (by intro i; simpa only [Measure.restrict_univ] using hgradient i)


/-- A nonnegative whole-space zero-trace state has a zero-trace level cap.
The gradient is the source-band gradient; the scalar truncation chain rule
gives locality on the zero and cap levels. -/
private theorem exists_w10p_nonnegative_levelCap {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.FunctionSpaces.W10pFunction (Set.univ : Set (PParabolic.Space n)) p.q)
    (hz : ∀ᵐ x ∂volume, 0 ≤ z.toW1pFunction.toFun x)
    {k : ℝ} (hk : 0 ≤ k) :
    ∃ c : PParabolic.FunctionSpaces.W10pFunction (Set.univ : Set (PParabolic.Space n)) p.q,
      c.toW1pFunction.toFun =ᵐ[volume]
        (fun x => min (z.toW1pFunction.toFun x) k) ∧
      ∀ i : Fin n, (fun x => c.toW1pFunction.grad x i) =ᵐ[volume]
        (fun x => if 0 < z.toW1pFunction.toFun x ∧
          z.toW1pFunction.toFun x < k then z.toW1pFunction.grad x i else 0) := by
  obtain ⟨q,hqv,hqg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_positivePart p z hk
  obtain ⟨c,hcv,hcg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_sub isOpen_univ p z q
  let hbase := z.toW1pFunction
  have hbaseEq : hbase = z.toW1pFunction := rfl
  have hbaseval : MemLp hbase.toFun p.q volume := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using hbase.memLp
  have hbasegrad : MemLp (fun x => PParabolic.HilbertVec.ofVec (hbase.grad x)) p.q volume := by
    apply MemLp.of_eval_piLp
    intro i
    simpa only [PParabolic.HilbertVec.ofVec, PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using hbase.gradMemLp i
  have hzero0 := PParabolic.FunctionSpaces.Internal.SobolevTruncation.global_gradient_zero_on_level p
    hbaseval hbasegrad (by simpa only [PParabolic.HilbertVec.toVec_ofVec] using hbase.hasWeakGradient) 0
  have hzerok := PParabolic.FunctionSpaces.Internal.SobolevTruncation.global_gradient_zero_on_level p
    hbaseval hbasegrad (by simpa only [PParabolic.HilbertVec.toVec_ofVec] using hbase.hasWeakGradient) k
  refine ⟨c,?_ ,?_⟩
  · filter_upwards [hz] with x hx
    rw [hcv,hqv]
    change z.toW1pFunction.toFun x - max (z.toW1pFunction.toFun x-k) 0 =
      min (z.toW1pFunction.toFun x) k
    by_cases h : z.toW1pFunction.toFun x ≤ k
    · rw [max_eq_right (sub_nonpos.mpr h),sub_zero,min_eq_left h]
    · have h' : k < z.toW1pFunction.toFun x := lt_of_not_ge h
      rw [max_eq_left (sub_nonneg.mpr h'.le),min_eq_right h'.le]
      ring
  · intro i
    filter_upwards [hz,hzero0,hzerok] with x hx h0 hk0
    rw [hcg,hqg]
    change z.toW1pFunction.grad x i -
      (if k < z.toW1pFunction.toFun x then z.toW1pFunction.grad x i else 0) =
      (if 0 < z.toW1pFunction.toFun x ∧ z.toW1pFunction.toFun x < k
        then z.toW1pFunction.grad x i else 0)
    by_cases hbig : k < z.toW1pFunction.toFun x
    · have hband : ¬ (0 < z.toW1pFunction.toFun x ∧ z.toW1pFunction.toFun x < k) := by
        intro h
        exact (not_lt_of_ge hbig.le) h.2
      rw [if_pos hbig, if_neg hband]
      simp
    · by_cases hsmall : z.toW1pFunction.toFun x < k
      · by_cases hzero : z.toW1pFunction.toFun x = 0
        · have hz' : hbase.toFun x = 0 := by simpa only [hbaseEq] using hzero
          have hv := h0 hz'
          have hv' : PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x) = 0 := by
            simpa only [hbaseEq] using hv
          have hvi : (PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x)) i = 0 :=
            congrArg (fun v : PParabolic.HilbertVec n => v i) hv'
          have hcoord : z.toW1pFunction.grad x i = 0 := by simpa using hvi
          have hband : ¬ (0 < z.toW1pFunction.toFun x ∧ z.toW1pFunction.toFun x < k) := by
            intro h
            linarith
          rw [if_neg hbig, if_neg hband]
          simp [hcoord]
        · have hpos : 0 < z.toW1pFunction.toFun x :=
            lt_of_le_of_ne hx (Ne.symm hzero)
          have hband : 0 < z.toW1pFunction.toFun x ∧ z.toW1pFunction.toFun x < k :=
            ⟨hpos,hsmall⟩
          rw [if_neg hbig, if_pos hband]
          simp
      · have heq : z.toW1pFunction.toFun x = k :=
          le_antisymm (le_of_not_gt hbig) (le_of_not_gt hsmall)
        have hk' : hbase.toFun x = k := by simpa only [hbaseEq] using heq
        have hv := hk0 hk'
        have hv' : PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x) = 0 := by
          simpa only [hbaseEq] using hv
        have hvi : (PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x)) i = 0 :=
          congrArg (fun v : PParabolic.HilbertVec n => v i) hv'
        have hcoord : z.toW1pFunction.grad x i = 0 := by simpa using hvi
        have hband : ¬ (0 < z.toW1pFunction.toFun x ∧ z.toW1pFunction.toFun x < k) := by
          intro h
          exact ne_of_lt h.2 heq
        rw [if_neg hbig, if_neg hband]
        simp [hcoord]

/-- The original mixed energy witnesses yield, at almost every source time,
the zero-trace witness for the actual nonnegative cap. The whole-space W10
upgrade is derived by radial cutoffs; no lateral trace premise is used. -/
private theorem original_mixed_cap_W10_sections {n : ℕ} (p : PParabolic.Exponent) {a c : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ a c u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ a c v Gv)
    (horder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c,
      0 ≤ u y-v y) {k : ℝ} (hk : 0 ≤ k) :
    ∀ᵐ t ∂volume.restrict (Ioo a c),
      ∃ z : PParabolic.FunctionSpaces.W10pFunction (Set.univ : Set (PParabolic.Space n)) p.q,
        (fun x => min (u (x,t)-v (x,t)) k) =ᵐ[volume.restrict Set.univ]
          z.toW1pFunction.toFun ∧
        ∀ i : Fin n,
          (fun x => if 0 < u (x,t)-v (x,t) ∧ u (x,t)-v (x,t) < k
            then (Gu (x,t)-Gv (x,t)) i else 0) =ᵐ[volume.restrict Set.univ]
            fun x => z.toW1pFunction.grad x i := by
  let ν := volume.restrict (Ioo a c)
  have huProd : MemLp u p.q ((volume : Measure (PParabolic.Space n)).prod ν) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,ν,Measure.restrict_univ] using hu.value_memLp
  have hvProd : MemLp v p.q ((volume : Measure (PParabolic.Space n)).prod ν) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,ν,Measure.restrict_univ] using hv.value_memLp
  have hGuProd : MemLp Gu p.q ((volume : Measure (PParabolic.Space n)).prod ν) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,ν,Measure.restrict_univ] using hu.gradient_memLp
  have hGvProd : MemLp Gv p.q ((volume : Measure (PParabolic.Space n)).prod ν) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,ν,Measure.restrict_univ] using hv.gradient_memLp
  have horderProd : ∀ᵐ y ∂((volume : Measure (PParabolic.Space n)).prod ν),
      0 ≤ u y-v y := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,ν,Measure.restrict_univ] using horder
  have horderSections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections horderProd
  filter_upwards [ae_memLp_spatial_sections_finiteExponent p huProd,
    ae_memLp_spatial_sections_finiteExponent p hvProd,
    ae_memLp_spatial_sections_finiteExponent p hGuProd,
    ae_memLp_spatial_sections_finiteExponent p hGvProd,
    hu.weakGradient,hv.weakGradient,horderSections] with t huS hvS hGuS hGvS huW hvW hord
  have huSOn : PParabolic.FunctionSpaces.Internal.MemLpOn Set.univ p.q (fun x => u (x,t)) := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn,Measure.restrict_univ] using huS
  have hvSOn : PParabolic.FunctionSpaces.Internal.MemLpOn Set.univ p.q (fun x => v (x,t)) := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn,Measure.restrict_univ] using hvS
  have hGuSOn (i : Fin n) : PParabolic.FunctionSpaces.Internal.MemLpOn Set.univ p.q (fun x => Gu (x,t) i) := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn,Measure.restrict_univ] using hGuS.eval_piLp i
  have hGvSOn (i : Fin n) : PParabolic.FunctionSpaces.Internal.MemLpOn Set.univ p.q (fun x => Gv (x,t) i) := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn,Measure.restrict_univ] using hGvS.eval_piLp i
  have hminus : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (fun x => -v (x,t))
      (fun x i => -Gv (x,t) i) := by
    simpa only [Pi.neg_apply,neg_one_smul] using PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) hvW
  have hsum := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp isOpen_univ p
    huSOn hvSOn.neg hGuSOn (fun i => (hGvSOn i).neg) huW hminus
  have hweak : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (fun x => u (x,t)-v (x,t))
      (fun x i => Gu (x,t) i-Gv (x,t) i) := by
    simpa only [Pi.add_apply,Pi.neg_apply,sub_eq_add_neg] using hsum
  let w1 : PParabolic.FunctionSpaces.W1pFunction Set.univ p.q :=
    { toFun := fun x => u (x,t)-v (x,t)
      grad := fun x i => Gu (x,t) i-Gv (x,t) i
      memLp := by
        have heq : (fun x => u (x,t)-v (x,t)) =ᵐ[volume]
            ((fun x => u (x,t))-(fun x => v (x,t))) := ae_of_all _ fun _ => rfl
        have hm : MemLp (fun x => u (x,t)-v (x,t)) p.q volume :=
          (memLp_congr_ae heq).mpr (huS.sub hvS)
        simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn,Measure.restrict_univ] using hm
      gradMemLp := by
        intro i
        have heq : (fun x => Gu (x,t) i-Gv (x,t) i) =ᵐ[volume]
            ((fun x => Gu (x,t) i)-(fun x => Gv (x,t) i)) := ae_of_all _ fun _ => rfl
        have hm : MemLp (fun x => Gu (x,t) i-Gv (x,t) i) p.q volume :=
          (memLp_congr_ae heq).mpr ((hGuS.eval_piLp i).sub (hGvS.eval_piLp i))
        simpa only [PParabolic.FunctionSpaces.Internal.GradMemLpOn,PParabolic.FunctionSpaces.Internal.MemLpOn,Measure.restrict_univ] using hm
      hasWeakGradient := hweak }
  obtain ⟨z0,hz0v,hz0g⟩ := exists_w10p_univ_of_w1p p w1
  have hz0raw : z0.toW1pFunction.toFun = (fun x => u (x,t)-v (x,t)) := by
    simpa only [w1] using hz0v
  have hzpos : ∀ᵐ x ∂volume, 0 ≤ z0.toW1pFunction.toFun x := by
    filter_upwards [hord] with x hx
    rw [hz0raw]
    exact hx
  obtain ⟨z,hzv,hzg⟩ := exists_w10p_nonnegative_levelCap p z0 hzpos hk
  refine ⟨z,?_,?_⟩
  · have hmin : (fun x => min (z0.toW1pFunction.toFun x) k) =
        (fun x => min (u (x,t)-v (x,t)) k) := by
      funext x
      rw [congrFun hz0raw x]
    have hval : (fun x => min (u (x,t)-v (x,t)) k) =ᵐ[volume]
        z.toW1pFunction.toFun := (EventuallyEq.of_eq hmin.symm).trans hzv.symm
    simpa only [Measure.restrict_univ] using hval
  · intro i
    have hzgrad : z0.toW1pFunction.grad =
        fun x i => Gu (x,t) i-Gv (x,t) i := by
      simpa only [w1] using hz0g
    have hrawgrad : (fun x => if 0 < u (x,t)-v (x,t) ∧ u (x,t)-v (x,t) < k
        then (Gu (x,t)-Gv (x,t)) i else 0) =ᵐ[volume]
        (fun x => z.toW1pFunction.grad x i) := by
      filter_upwards [hzg i] with x hx
      have hval := congrFun hz0raw x
      have hgradx := congrFun (congrFun hzgrad x) i
      rw [hval,hgradx] at hx
      exact hx.symm
    simpa only [Measure.restrict_univ] using hrawgrad

/-- Assuming the zero-trace representation `htrace`, energy bound `henergy`,
and mass bound `hmass`, the domain-independent parabolic Gagliardo–Nirenberg
estimate gives the capped-profile moment bound on `ℝⁿ`. -/
private theorem capped_profile_parabolic_moment {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {a c : ℝ}
    (w : ℝ → PParabolic.Space n → ℝ) (g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n)
    (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo a c),
      ∃ z : PParabolic.FunctionSpaces.W10pFunction (Set.univ : Set (PParabolic.Space n)) p.q,
        w t =ᵐ[volume.restrict Set.univ] z.toW1pFunction.toFun ∧
        g t =ᵐ[volume.restrict Set.univ] fun x => PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x))
    (henergy : (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ^p.val ∂volume.restrict Set.univ
      ∂volume.restrict (Ioo a c)) ≠ ⊤)
    (hmass : ∀ᵐ t ∂volume.restrict (Ioo a c),
      (∫⁻ x, ‖w t x‖ₑ ∂volume.restrict Set.univ) ≤ M) :
    ∃ C : NNReal, (0 : NNReal) < C ∧
      (∫⁻ t, ∫⁻ x, ‖w t x‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume.restrict Set.univ
        ∂volume.restrict (Ioo a c)) < ⊤ ∧
      (∫⁻ t, ∫⁻ x, ‖w t x‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume.restrict Set.univ
        ∂volume.restrict (Ioo a c)) ≤
        (C:ℝ≥0∞)*M^(p.val/(n:ℝ))*
          (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ^p.val ∂volume.restrict Set.univ
            ∂volume.restrict (Ioo a c)) := by
  obtain ⟨C,hC,HC⟩ := PParabolic.Boundary.Internal.Necessity.exists_zeroTrace_mass_parabolic_constant_allDomains hn p
  have hnu : (volume : Measure (PParabolic.Space n)).restrict Set.univ = volume := Measure.restrict_univ
  have hresult := HC Set.univ isOpen_univ (volume.restrict (Ioo a c)) w g M hM
    htrace henergy hmass
  refine ⟨C,hC,?_,?_⟩
  · simpa only [hnu] using hresult.1
  · simpa only [hnu] using hresult.2

/-- Simultaneous low- and high-level distribution estimates from the actual
slice-mass and capped-moment bounds. This is the product-measure composition
used by the original mixed source argument. -/
private theorem simultaneous_distribution_of_mass_and_capMoment {n : ℕ} {a c : ℝ}
    (hac : a < c) (w : PParabolic.Space n × ℝ → ℝ) (k q M : ℝ) (hk : 0 < k)
    (hw : Integrable w ((volume : Measure (PParabolic.Space n)).prod (volume.restrict (Ioo a c))))
    (hnonneg : ∀ᵐ y ∂(volume : Measure (PParabolic.Space n)).prod (volume.restrict (Ioo a c)), 0 ≤ w y)
    (hmass : ∀ᵐ t ∂volume.restrict (Ioo a c), (∫ x, w (x,t)) ≤ M)
    (hcap : Integrable (fun y => |min (w y) k|^q)
      ((volume : Measure (PParabolic.Space n)).prod (volume.restrict (Ioo a c)))) :
    ((∫ y, w y ∂(volume : Measure (PParabolic.Space n)).prod (volume.restrict (Ioo a c))) ≤ (c-a)*M) ∧
    (∀ ℓ : ℝ, 0 < ℓ →
      ((volume : Measure (PParabolic.Space n)).prod (volume.restrict (Ioo a c)))
        {y | ℓ < w y} < ⊤ ∧
      ((volume : Measure (PParabolic.Space n)).prod (volume.restrict (Ioo a c))).real
        {y | ℓ < w y} ≤ (c-a)*M/ℓ) ∧
    (((volume : Measure (PParabolic.Space n)).prod (volume.restrict (Ioo a c)))
        {y | k < w y} < ⊤ ∧
      ((volume : Measure (PParabolic.Space n)).prod (volume.restrict (Ioo a c))).real
        {y | k < w y} ≤ (∫ y, |min (w y) k|^q
          ∂(volume : Measure (PParabolic.Space n)).prod (volume.restrict (Ioo a c)))/(k^q)) := by
  obtain ⟨hspace,hlow⟩ := PParabolic.Boundary.Internal.Necessity.low_level_distribution_of_slice_mass_allDomains
    (volume : Measure (PParabolic.Space n)) hac w hw hnonneg M hmass
  have hhigh := PParabolic.Boundary.Internal.Necessity.high_level_measure_le_capped_moment_allMeasures
    ((volume : Measure (PParabolic.Space n)).prod (volume.restrict (Ioo a c))) w k q hk hcap
  exact ⟨hspace,hlow,hhigh⟩

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener.Necessity
open LocalEnergy.Weak Evolution

/-- The actual whole-space cap has the source parabolic moment bound. The
slice cap witnesses, slice masses, and band gradient energy are derived from
the same original mixed forced equation. -/
private theorem original_mixed_forced_capMoment_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) :
    ∃ C : NNReal, 0 < C ∧
      ∀ {a c : ℝ} (u v : PParabolic.Space n × ℝ → ℝ)
        (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (_hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ a c u Gu)
        (_hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ a c v Gv)
        (_hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
          MemLp (fun x => u (x,t)) 2 volume ∧ MemLp (fun x => v (x,t)) 2 volume ∧
          (∫ x, |u (x,t)|^2) + (∫ x, |v (x,t)|^2) ≤ C)
        (_huBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c, |u y| ≤ B)
        (_hvBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c, |v y| ≤ B)
        (_horder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c, 0 ≤ u y-v y)
        (f : PParabolic.Space n × ℝ → ℝ)
        (_hfTop : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c))
        (_hfNonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c, 0 ≤ f y)
        (_hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder Set.univ a c),
          (∫ y, -(u y-v y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
            inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c) =
          ∫ y, f y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c)
        (_hp : 2 < p.val) (_hac : a < c)
        (_hinitial : Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
          (∫⁻ y in (Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo a (a+δ),
            ENNReal.ofReal ((u y-v y)^2) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c))
          (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞))),
        (let M := ∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c;
        ∀ k : ℝ, 0 < k →
          (∫⁻ t, ∫⁻ x, ‖min (u (x,t)-v (x,t)) k‖ₑ^(p.val+p.val/(n:ℝ))
            ∂volume ∂volume.restrict (Ioo a c)) ≤
            (C:ENNReal)*M^(p.val/(n:ℝ))*
              (ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M)) := by
  obtain ⟨C,hC,HC⟩ := PParabolic.Boundary.Internal.Necessity.exists_zeroTrace_mass_parabolic_constant_allDomains hn p
  refine ⟨C,hC,?_⟩
  intro a c u v Gu Gv hu hv hL2 huBound hvBound horder f hfTop hfNonneg hequation hp hac hinitial
  let M := ∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c
  dsimp only
  intro k hk
  let ν := volume.restrict (Ioo a c)
  let band : PParabolic.Space n × ℝ → Prop := fun y => 0 < u y-v y ∧ u y-v y < k
  let w : ℝ → PParabolic.Space n → ℝ := fun t x => min (u (x,t)-v (x,t)) k
  let g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n := fun t x =>
    if band (x,t) then Gu (x,t)-Gv (x,t) else 0
  have htests := original_mixed_forced_difference_tests p u v Gu Gv hu hv hL2
    huBound hvBound horder f hfTop hfNonneg hequation hp hac hinitial
  have htrace : ∀ᵐ t ∂ν, ∃ z : PParabolic.FunctionSpaces.W10pFunction Set.univ p.q,
      w t =ᵐ[volume.restrict Set.univ] z.toW1pFunction.toFun ∧
      g t =ᵐ[volume.restrict Set.univ]
        fun x => PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x) := by
    have hraw := original_mixed_cap_W10_sections p u v Gu Gv hu hv horder hk.le
    filter_upwards [hraw] with t ht
    obtain ⟨z,hzv,hzg⟩ := ht
    refine ⟨z,?_,?_⟩
    · simpa only [w,Measure.restrict_univ] using hzv
    · have hcoord (i : Fin n) :
        (fun x => if band (x,t) then (Gu (x,t)-Gv (x,t)) i else 0) =ᵐ[volume]
          fun x => z.toW1pFunction.grad x i := by
        simpa only [band,Measure.restrict_univ] using hzg i
      have hall : ∀ᵐ x ∂volume, ∀ i : Fin n,
          (if band (x,t) then (Gu (x,t)-Gv (x,t)) i else 0) =
            z.toW1pFunction.grad x i := ae_all_iff.mpr hcoord
      have hall' : ∀ᵐ x ∂(volume.restrict Set.univ), ∀ i : Fin n,
          (if band (x,t) then (Gu (x,t)-Gv (x,t)) i else 0) =
            z.toW1pFunction.grad x i := by
        simpa only [Measure.restrict_univ] using hall
      filter_upwards [hall'] with x hx
      have hg : g t x = PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x) := by
        by_cases hb : band (x,t)
        · have hcoords : (Gu (x,t)-Gv (x,t)).toVec = z.toW1pFunction.grad x := by
            funext i
            have hi := hx i
            rw [if_pos hb] at hi
            exact hi
          have hv : Gu (x,t)-Gv (x,t) =
              PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x) := by
            calc
              _ = PParabolic.HilbertVec.ofVec (Gu (x,t)-Gv (x,t)).toVec :=
                (PParabolic.HilbertVec.ofVec_toVec _).symm
              _ = PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x) :=
                congrArg PParabolic.HilbertVec.ofVec hcoords
          simpa [g,hb] using hv
        · have hcoords : z.toW1pFunction.grad x = 0 := by
            funext i
            have hi := hx i
            rw [if_neg hb] at hi
            exact hi.symm
          have hv : PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x) = 0 := by
            rw [hcoords]
            simp
          simpa [g,hb] using hv.symm
      exact hg
  have horderProd : ∀ᵐ y ∂(volume : Measure (PParabolic.Space n)).prod ν,
      0 ≤ u y-v y := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.restrict_univ] using horder
  have horders := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections horderProd
  have hmass : ∀ᵐ t ∂ν, (∫⁻ x, ‖w t x‖ₑ ∂volume) ≤ M := by
    filter_upwards [htests.1,horders] with t hmt hot
    apply (lintegral_mono_ae ?_).trans hmt
    filter_upwards [hot] with x hx
    have hw0 : 0 ≤ min (u (x,t)-v (x,t)) k := le_min hx hk.le
    calc
      _ = ENNReal.ofReal (min (u (x,t)-v (x,t)) k) := by
        rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg hw0]
      _ ≤ ENNReal.ofReal (u (x,t)-v (x,t)) :=
        ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hGpow : Integrable (fun y => ‖Gu y-Gv y‖^p.val)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c) := by
    simpa only [p.q_toReal,Pi.sub_apply] using
      (hu.gradient_memLp.sub hv.gradient_memLp).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  have hdiffMeas : AEMeasurable (fun y => u y-v y)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c) :=
    (hu.value_memLp.sub hv.value_memLp).aestronglyMeasurable.aemeasurable
  have hbandSet : NullMeasurableSet {y | band y} (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c) := by
    exact (nullMeasurableSet_lt aemeasurable_const hdiffMeas).inter
      (nullMeasurableSet_lt hdiffMeas aemeasurable_const)
  let L : PParabolic.Space n × ℝ → ℝ := fun y => if band y then ‖Gu y-Gv y‖^p.val else 0
  let Q : PParabolic.Space n × ℝ → ℝ≥0∞ := fun y =>
    if band y then ENNReal.ofReal (‖Gu y-Gv y‖^p.val) else 0
  have hL : Integrable L (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c) := by
    have hi := hGpow.indicator₀ hbandSet
    have he : {y | band y}.indicator (fun y => ‖Gu y-Gv y‖^p.val) = L := by
      funext y
      by_cases hy : band y <;> simp [L, hy]
    rw [he] at hi
    exact hi
  have hQmeas : AEMeasurable Q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c) := by
    have hmeas := ENNReal.measurable_ofReal.comp_aemeasurable
      hL.aestronglyMeasurable.aemeasurable
    have he : (fun y => ENNReal.ofReal (L y)) = Q := by
      funext y
      simp only [L,Q]
      split_ifs <;> simp
    rw [← he]
    exact hmeas
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c =
      (volume : Measure (PParabolic.Space n)).prod ν := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.restrict_univ,ν]
  have hQprod : AEMeasurable Q ((volume : Measure (PParabolic.Space n)).prod ν) := by
    rw [← hμ]
    exact hQmeas
  have hnorm (y : PParabolic.Space n × ℝ) :
      ‖g y.2 y.1‖ₑ^p.val = Q y := by
    change ‖if band y then Gu y-Gv y else 0‖ₑ^p.val = Q y
    by_cases hb : band y
    · rw [if_pos hb]
      rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
      simp [Q,hb]
    · rw [if_neg hb]
      simp [Q,hb,ENNReal.zero_rpow_of_pos p.pos]
  have hFmeas : AEMeasurable (fun y : PParabolic.Space n × ℝ => ‖g y.2 y.1‖ₑ^p.val)
      ((volume : Measure (PParabolic.Space n)).prod ν) := by
    have he : (fun y : PParabolic.Space n × ℝ => ‖g y.2 y.1‖ₑ^p.val) = Q := by
      funext y
      exact hnorm y
    rw [he]
    exact hQprod
  have hMomentEnergy :
      (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ^p.val ∂volume ∂ν) =
        ∫⁻ y, Q y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c := by
    calc
      _ = ∫⁻ y, ‖g y.2 y.1‖ₑ^p.val
          ∂((volume : Measure (PParabolic.Space n)).prod ν) := by
        symm
        rw [lintegral_prod_symm _ hFmeas]
      _ = ∫⁻ y, Q y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c := by
        rw [hμ]
        apply lintegral_congr
        intro y
        exact hnorm y
  have htestEnergy : (∫⁻ y, Q y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c) ≤
      ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M := by
    simpa only [Q,band] using htests.2 k hk
  have hsourceEnergy :
      (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ^p.val ∂volume ∂ν) ≤
        ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M :=
    hMomentEnergy.trans_le htestEnergy
  by_cases hfinite : M ≠ ⊤
  · have henergyFinite :
      (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ^p.val ∂volume ∂ν) ≠ ⊤ :=
      ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite) hsourceEnergy
    have hGN := HC Set.univ isOpen_univ ν w g M hfinite htrace
      (by simpa only [Measure.restrict_univ] using henergyFinite)
      (by simpa only [ν,Measure.restrict_univ] using hmass)
    have hbound := hGN.2
    have hbound' :
        (∫⁻ t, ∫⁻ x, ‖min (u (x,t)-v (x,t)) k‖ₑ^(p.val+p.val/(n:ℝ))
          ∂volume ∂ν) ≤
          (C:ENNReal)*M^(p.val/(n:ℝ))*
            (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ^p.val
              ∂volume.restrict Set.univ ∂volume.restrict (Ioo a c)) := by
      simpa only [w,ν,Measure.restrict_univ] using hbound
    have hsourceEnergy' :
        (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ^p.val
          ∂volume.restrict Set.univ ∂volume.restrict (Ioo a c)) ≤
            ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M := by
      simpa only [ν,Measure.restrict_univ] using hsourceEnergy
    exact hbound'.trans (by gcongr)
  · have htop : M = ⊤ := not_ne_iff.mp hfinite
    have hcoef : ENNReal.ofReal ((2:ℝ)^(p.val-2)*k) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (mul_pos
        (Real.rpow_pos_of_pos (by norm_num) _) hk)).ne'
    have hpow : M^(p.val/(n:ℝ)) = ⊤ := by
      rw [htop,ENNReal.top_rpow_of_pos (show 0 < p.val/(n:ℝ) by positivity)]
    have hCne : (C:ENNReal) ≠ 0 := by
      exact_mod_cast hC.ne'
    have hright : (C:ENNReal)*M^(p.val/(n:ℝ))*
        (ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M) = ⊤ := by
      rw [hpow,htop,ENNReal.mul_top hcoef,ENNReal.mul_top hCne]
      simp
    calc
      _ ≤ ⊤ := le_top
      _ = (C:ENNReal)*M^(p.val/(n:ℝ))*
          (ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M) := hright.symm


/-- For the stated whole-space mixed equation and difference hypotheses, the
slice mass, truncation energy, capped moment, and distribution bounds hold
with one level-independent constant. Extended-measure bounds include the
infinite forcing-mass case. -/
private theorem original_mixed_forced_difference_paragraph
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) :
    ∃ C : NNReal, 0 < C ∧
      ∀ {a c : ℝ} (u v : PParabolic.Space n × ℝ → ℝ)
        (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (_hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ a c u Gu)
        (_hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ a c v Gv)
        (_hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
          MemLp (fun x => u (x,t)) 2 volume ∧ MemLp (fun x => v (x,t)) 2 volume ∧
          (∫ x, |u (x,t)|^2) + (∫ x, |v (x,t)|^2) ≤ C)
        (_huBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c, |u y| ≤ B)
        (_hvBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c, |v y| ≤ B)
        (_horder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c, 0 ≤ u y-v y)
        (f : PParabolic.Space n × ℝ → ℝ)
        (_hfTop : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c))
        (_hfNonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c, 0 ≤ f y)
        (_hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder Set.univ a c),
          (∫ y, -(u y-v y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
            inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c) =
          ∫ y, f y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c)
        (_hp : 2 < p.val) (_hac : a < c)
        (_hinitial : Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
          (∫⁻ y in (Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo a (a+δ),
            ENNReal.ofReal ((u y-v y)^2) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c))
          (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞))),
        (let M := ∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c;
        (∀ᵐ t ∂volume.restrict (Ioo a c),
          (∫⁻ x, ENNReal.ofReal (u (x,t)-v (x,t))) ≤ M) ∧
        (∫⁻ y, ENNReal.ofReal (u y-v y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c ≤
          ENNReal.ofReal (c-a)*M) ∧
        ∀ k : ℝ, 0 < k →
          (∫⁻ y, if 0 < u y-v y ∧ u y-v y < k then
              ENNReal.ofReal (‖Gu y-Gv y‖^p.val) else 0
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c ≤
            ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M) ∧
          (∫⁻ t, ∫⁻ x,
              ‖min (u (x,t)-v (x,t)) k‖ₑ^(p.val+p.val/(n:ℝ))
              ∂volume ∂volume.restrict (Ioo a c) ≤
            (C:ENNReal)*M^(p.val/(n:ℝ))*
              (ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M) ∧
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c) {y | k < u y-v y} ≤
            min ((ENNReal.ofReal (c-a)*M)/ENNReal.ofReal k)
              (((C:ENNReal)*M^(p.val/(n:ℝ))*
                (ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M)) /
                  ENNReal.ofReal (k^(p.val+p.val/(n:ℝ)))))) := by
  obtain ⟨C,hC,hCapUniform⟩ := original_mixed_forced_capMoment_bound hn p
  refine ⟨C,hC,?_⟩
  intro a c u v Gu Gv hu hv hL2 huBound hvBound horder f hfTop hfNonneg hequation hp hac hinitial
  dsimp only
  let M := ∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c
  have hcapMoment := hCapUniform u v Gu Gv hu hv hL2 huBound hvBound horder
    f hfTop hfNonneg hequation hp hac hinitial
  let μ : Measure (PParabolic.Space n × ℝ) := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c
  let ν : Measure ℝ := volume.restrict (Ioo a c)
  have htests := original_mixed_forced_difference_tests p u v Gu Gv hu hv hL2
    huBound hvBound horder f hfTop hfNonneg hequation hp hac hinitial
  have hspaceTime := original_mixed_forced_spaceTime_mass p u v Gu Gv hu hv hL2
    huBound hvBound horder f hfTop hfNonneg hequation hac hinitial
  refine ⟨htests.1,?_,?_⟩
  · simpa only [M] using hspaceTime
  · intro k hk
    have hcapMoment' := hcapMoment k hk
    have hcapEnergy := htests.2 k hk
    let d : PParabolic.Space n × ℝ → ℝ := u-v
    have hdiffMeas : AEMeasurable d μ := by
      simpa only [d,μ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.restrict_univ]
        using (hu.value_memLp.sub hv.value_memLp).aestronglyMeasurable.aemeasurable
    have hμ : μ = (volume : Measure (PParabolic.Space n)).prod ν := by
      simp only [μ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.restrict_univ,ν]
    let q : ℝ := p.val+p.val/(n:ℝ)
    let cap : PParabolic.Space n × ℝ → ℝ≥0∞ := fun y => ‖min (d y) k‖ₑ^q
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hcapMeas : AEMeasurable cap μ := by
      have hcontinuous : Continuous (fun r : ℝ => |min r k|^q) :=
        ((continuous_id.min continuous_const).abs).rpow_const (fun _ => Or.inr hq)
      have hreal : AEMeasurable (fun y : PParabolic.Space n × ℝ =>
          ENNReal.ofReal (|min (d y) k|^q)) μ := by
        have hcm : Measurable (fun r : ℝ => ENNReal.ofReal (|min r k|^q)) :=
          (ENNReal.continuous_ofReal.comp hcontinuous).measurable
        exact hcm.comp_aemeasurable hdiffMeas
      have heq : cap = fun y : PParabolic.Space n × ℝ =>
          ENNReal.ofReal (|min (d y) k|^q) := by
        funext y
        simp only [cap,Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq
      rw [heq]
      exact hreal
    have hcapProd : AEMeasurable cap ((volume : Measure (PParabolic.Space n)).prod ν) := by
      rw [← hμ]
      exact hcapMeas
    have hmomentIntegral :
        (∫⁻ y, cap y ∂μ) =
          (∫⁻ t, ∫⁻ x,
            ‖min (u (x,t)-v (x,t)) k‖ₑ^q ∂volume ∂ν) := by
      calc
        _ = ∫⁻ y, cap y ∂((volume : Measure (PParabolic.Space n)).prod ν) := by rw [hμ]
        _ = ∫⁻ t, ∫⁻ x, cap (x,t) ∂volume ∂ν := by
          symm
          rw [lintegral_prod_symm _ hcapProd]
        _ = _ := by simp only [cap,d,q,Pi.sub_apply]
    have hmoment : (∫⁻ y, cap y ∂μ) ≤
        (C:ENNReal)*M^(p.val/(n:ℝ))*
          (ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M) := by
      rw [hmomentIntegral]
      simpa only [M,ν,Measure.restrict_univ] using hcapMoment'
    have hsourceMass :
        (∫⁻ y, ENNReal.ofReal (d y) ∂μ) ≤ ENNReal.ofReal (c-a)*M := by
      simpa only [M,d,μ,Pi.sub_apply] using hspaceTime
    have hlowSet : {y : PParabolic.Space n × ℝ | k < d y} ⊆
        {y | ENNReal.ofReal k ≤ ENNReal.ofReal (d y)} := by
      intro y hy
      exact ENNReal.ofReal_le_ofReal (le_of_lt hy)
    have hlow := (measure_mono hlowSet).trans
      (meas_ge_le_lintegral_div
        (ENNReal.measurable_ofReal.comp_aemeasurable hdiffMeas)
        (ENNReal.ofReal_ne_zero_iff.mpr hk) ENNReal.ofReal_ne_top)
    have hlow' : μ {y : PParabolic.Space n × ℝ | k < d y} ≤
        (ENNReal.ofReal (c-a)*M)/ENNReal.ofReal k := by
      exact hlow.trans (ENNReal.div_le_div_right hsourceMass _)
    have hhighSet : {y : PParabolic.Space n × ℝ | k < d y} ⊆
        {y | ENNReal.ofReal (k^q) ≤ cap y} := by
      intro y hy
      change ENNReal.ofReal (k^q) ≤ cap y
      dsimp only [cap]
      rw [Real.enorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq,
        min_eq_right (le_of_lt hy),abs_of_pos hk]
    have hhigh := (measure_mono hhighSet).trans
      (meas_ge_le_lintegral_div hcapMeas
        (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hk q)) ENNReal.ofReal_ne_top)
    have hhigh' : μ {y : PParabolic.Space n × ℝ | k < d y} ≤
        ((C:ENNReal)*M^(p.val/(n:ℝ))*
          (ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M)) /
            ENNReal.ofReal (k^q) := by
      exact hhigh.trans (ENNReal.div_le_div_right hmoment _)
    refine ⟨?_,?_,?_⟩
    · simpa only [μ,d] using hcapEnergy
    · simpa only [q,ν,Measure.restrict_univ] using hmomentIntegral ▸ hmoment
    · exact le_min hlow' (by simpa only [μ,d,Pi.sub_apply] using hhigh')

end Wiener.Necessity
end


public section
noncomputable section
open MeasureTheory Set Filter
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Weak.Testing
open scoped ENNReal Topology ContDiff
namespace Wiener.Necessity

private theorem boundedTest_inner_eq_sum_mul {n : ℕ}
    (F g : PParabolic.HilbertVec n) :
    inner ℝ F g = ∑ i, F i * g i := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- The original mixed equation on a bounded spatial domain extends to a
bounded zero-lateral-trace test. The test and its weak time
 derivative are approximated by one source-supported smooth sequence; the
 flux is paired with its actual spatial gradient throughout. -/
private theorem bounded_original_mixed_zeroTrace_test
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {b T : ℝ}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hbt : b < T)
    (V : PParabolic.Space n × ℝ → ℝ) (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (H : PParabolic.Space n × ℝ → ℝ)
    (hV : MemLp V (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hH : MemLp H p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, H y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (f q : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hf : MemLp f p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hg : MemLp g p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hq : Integrable q (volume.restrict (D ×ˢ Ioo b T)))
    (hfb : ∃ K : ℝ, 0 ≤ K ∧
      ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), |f z| ≤ K)
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => f (x,t)) =ᵐ[volume.restrict D] z.toW1pFunction.toFun ∧
        (fun x => g (x,t)) =ᵐ[volume.restrict D]
          fun x => PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x))
    (htsupport : ∃ a c : ℝ, b < a ∧ a < c ∧ c < T ∧
      ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T),
        z.2 ∉ Icc a c → f z = 0)
    (htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ z, f z * fderiv ℝ φ z (0,1)
        ∂volume.restrict (D ×ˢ Ioo b T)) =
      -(∫ z, q z * φ z ∂volume.restrict (D ×ˢ Ioo b T))) :
    (∫ y, -V y*q y + inner ℝ (F y) (g y)
      ∂(volume.restrict D).prod (volume.restrict (Ioo b T))) =
    ∫ y, H y*f y ∂(volume.restrict D).prod (volume.restrict (Ioo b T)) := by
  let μ := volume.restrict (D ×ˢ Ioo b T)
  let ν := (volume.restrict D).prod (volume.restrict (Ioo b T))
  have hμ : μ = ν := by
    change volume.restrict (D ×ˢ Ioo b T) =
      (volume.restrict D).prod (volume.restrict (Ioo b T))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hsourceMeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = μ := by
    have hm : volume.restrict (PParabolic.spaceTimeCylinder D b T) = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
      rw [PParabolic.spaceTimeCylinder, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.volume_eq_prod, Measure.prod_restrict]
    calc
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (PParabolic.spaceTimeCylinder D b T) := hm.symm
      _ = μ := rfl
  let K := hfb.choose
  have hK : 0 ≤ K := hfb.choose_spec.1
  have hKbound : ∀ᵐ z ∂μ, |f z| ≤ K := hfb.choose_spec.2
  obtain ⟨a,c,v,hba,hac,hcT,hv,hvalue,hgrad,htimeConv,hpos⟩ :=
    PParabolic.Regularity.Internal.exists_bounded_smooth_mixed_zeroTrace_approximation p hD hDb b T hbt
      f g q K hK hf hg hq hKbound hslices htsupport htime
  let dt := fun j z => fderiv ℝ (v j) z (0,1)
  let grad := fun j z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) z
  have hvμ (j : ℕ) : MemLp (v j) p.q μ := by
    exact (hv j).1.continuous.memLp_of_hasCompactSupport (hv j).2.1 |>.restrict _
  have hdtμ (j : ℕ) : MemLp (dt j) 1 μ := by
    have hc : Continuous (dt j) :=
      ((hv j).1.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact hc.memLp_of_hasCompactSupport ((hv j).2.1.fderiv_apply ℝ (0,1)) |>.restrict _
  have hgradμ (j : ℕ) : MemLp (grad j) p.q μ := by
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient (hv j).1 (hv j).2.1 p.q volume |>.restrict _
  have hVμ : MemLp V (⊤ : ℝ≥0∞) μ := by
    rw [← hsourceMeasure]
    exact hV
  have hHμ : MemLp H p.dual.q μ := by
    rw [← hsourceMeasure]
    exact hH
  have hFμ (i : Fin n) : MemLp (fun y => F y i) p.dual.q μ := by
    rw [← hsourceMeasure]
    exact hF.eval_piLp i
  have hdtConv : Tendsto (fun j => eLpNorm (fun z => dt j z-q z) 1 μ)
      atTop (𝓝 0) := by
    simpa only [μ, dt] using htimeConv
  have hvalueConv : Tendsto (fun j => eLpNorm (fun z => v j z-f z) p.q μ)
      atTop (𝓝 0) := by
    simpa only [μ] using hvalue
  have hgradConv (i : Fin n) : Tendsto
      (fun j => eLpNorm (fun z => grad j z i-g z i) p.q μ) atTop (𝓝 0) := by
    simpa only [μ, grad, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient, PParabolic.HilbertVec.ofVec,
      PiLp.toLp_apply] using hgrad i
  let : ENNReal.HolderConjugate (⊤ : ℝ≥0∞) 1 := inferInstance
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have htimePair : Tendsto (fun j => ∫ z, V z*dt j z ∂μ)
      atTop (𝓝 (∫ z, V z*q z ∂μ)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed
      hVμ (memLp_one_iff_integrable.mpr hq) (fun j => (hdtμ j)) hdtConv
  have hvaluePair : Tendsto (fun j => ∫ z, H z*v j z ∂μ)
      atTop (𝓝 (∫ z, H z*f z ∂μ)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed
      hHμ hf (fun j => hvμ j) hvalueConv
  have hgradPair (i : Fin n) : Tendsto
      (fun j => ∫ z, F z i*(grad j z i) ∂μ)
      atTop (𝓝 (∫ z, F z i*(g z i) ∂μ)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed
      (hFμ i) (hg.eval_piLp i) (fun j => (hgradμ j).eval_piLp i) (hgradConv i)
  have hgradSum : Tendsto (fun j => ∑ i, ∫ z, F z i*(grad j z i) ∂μ)
      atTop (𝓝 (∑ i, ∫ z, F z i*(g z i) ∂μ)) :=
    tendsto_finsetSum Finset.univ (fun i _ => hgradPair i)
  have hlhs : Tendsto (fun j => -(∫ z, V z*dt j z ∂μ) +
      ∑ i, ∫ z, F z i*(grad j z i) ∂μ)
      atTop (𝓝 (-(∫ z, V z*q z ∂μ) +
        ∑ i, ∫ z, F z i*(g z i) ∂μ)) := htimePair.neg.add hgradSum
  have hrhs : Tendsto (fun j => ∫ z, H z*v j z ∂μ)
      atTop (𝓝 (∫ z, H z*f z ∂μ)) := hvaluePair
  have heqj (j : ℕ) :
      -(∫ z, V z*dt j z ∂μ) +
        ∑ i, ∫ z, F z i*(grad j z i) ∂μ = ∫ z, H z*v j z ∂μ := by
    let ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) :=
      ⟨v j, (hv j).1, (hv j).2.1, fun z hz =>
        by
          have hz' := (hv j).2.2.1 hz
          exact ⟨hz'.1, hba.trans_le hz'.2.1, hz'.2.2.trans_lt hcT⟩⟩
    have hEq := hequation ψ
    rw [hsourceMeasure] at hEq
    change (∫ z, -V z*dt j z + inner ℝ (F z) (grad j z) ∂μ) =
      ∫ z, H z*v j z ∂μ at hEq
    have hintegrable : Integrable (fun z => V z*dt j z) μ :=
      (hVμ).integrable_mul (hdtμ j)
    have hHintegrable : Integrable (fun z => H z*v j z) μ :=
      (hHμ).integrable_mul (hvμ j)
    have hFint (i : Fin n) : Integrable (fun z => F z i*(grad j z i)) μ :=
      (hFμ i).integrable_mul ((hgradμ j).eval_piLp i)
    have hsumInt : Integrable (fun z => ∑ i, F z i*(grad j z i)) μ :=
      integrable_finsetSum Finset.univ (fun i _ => hFint i)
    have hLInt : Integrable (fun z => -(V z*dt j z) +
        ∑ i, F z i*(grad j z i)) μ := hintegrable.neg.add hsumInt
    have hsplit : (∫ z, -(V z*dt j z) +
        ∑ i, F z i*(grad j z i) ∂μ) =
        -(∫ z, V z*dt j z ∂μ) +
          ∑ i, ∫ z, F z i*(grad j z i) ∂μ := by
      have hsumInt' : Integrable (fun z => ∑ i, F z i*(grad j z i)) μ := hsumInt
      calc
        _ = ∫ z, (fun z => -(V z*dt j z)) z +
            (fun z => ∑ i, F z i*(grad j z i)) z ∂μ := rfl
        _ = (∫ z, -(V z*dt j z) ∂μ) +
            ∫ z, (∑ i, F z i*(grad j z i)) ∂μ :=
              integral_add hintegrable.neg hsumInt'
        _ = _ := by
          rw [integral_neg,
            integral_finsetSum Finset.univ (fun i _ => hFint i)]
    have hEq' : (∫ z, -(V z*dt j z) +
        ∑ i, F z i*(grad j z i) ∂μ) = ∫ z, H z*v j z ∂μ := by
      calc
        _ = ∫ z, -V z*dt j z + inner ℝ (F z) (grad j z) ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with z
          rw [boundedTest_inner_eq_sum_mul]
          ring
        _ = _ := hEq
    rw [hsplit] at hEq'
    exact hEq' 
  have hlim := tendsto_nhds_unique
    (Filter.Tendsto.congr' (Filter.Eventually.of_forall heqj) hlhs) hrhs
  have htarget :
      -(∫ z, V z*q z ∂μ) + ∑ i, ∫ z, F z i*(g z i) ∂μ =
        ∫ z, H z*f z ∂μ := hlim
  have hVq : Integrable (fun z => V z*q z) μ :=
    hVμ.integrable_mul (memLp_one_iff_integrable.mpr hq)
  have hHf : Integrable (fun z => H z*f z) μ := hHμ.integrable_mul hf
  have hFg (i : Fin n) : Integrable (fun z => F z i*g z i) μ :=
    (hFμ i).integrable_mul ((hg.eval_piLp i))
  have hsum : Integrable (fun z => ∑ i, F z i*g z i) μ :=
    integrable_finsetSum Finset.univ (fun i _ => hFg i)
  have hsplit :
      (∫ z, -V z*q z + inner ℝ (F z) (g z) ∂μ) =
        -(∫ z, V z*q z ∂μ) + ∑ i, ∫ z, F z i*g z i ∂μ := by
    calc
      _ = ∫ z, -(V z*q z) + ∑ i, F z i*g z i ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [boundedTest_inner_eq_sum_mul]
        ring
      _ = _ := by
        calc
          _ = (∫ z, -(V z*q z) ∂μ) + ∫ z, (∑ i, F z i*g z i) ∂μ :=
            integral_add hVq.neg hsum
          _ = _ := by
            rw [integral_neg,
              integral_finsetSum Finset.univ (fun i _ => hFg i)]
  have hsplit' := hsplit
  have htarget' := htarget
  rw [hμ] at hsplit' htarget'
  change (∫ z, -V z*q z + inner ℝ (F z) (g z) ∂ν) =
    ∫ z, H z*f z ∂ν
  rw [hsplit']
  exact htarget'

/-- Assuming the bounded-domain mixed equation `hequation`, the backward cap
test satisfies the corresponding identity. Its spatial zero trace follows
from the cap data, and its time derivative follows from the joint-time identity. -/
private theorem bounded_original_mixed_capped_backward_test_identity
    {n : ℕ} {hn : 2 ≤ n} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    {b T a c h : ℝ} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hbt : b < T) (hba : b < a) (hac : a < c) (hcT : c < T)
    (V : PParabolic.Space n × ℝ → ℝ) (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (H : PParabolic.Space n × ℝ → ℝ)
    (hV : MemLp V (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hH : MemLp H p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, H y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (B : ℝ) (hB : 0 ≤ B)
    (hVB : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, ‖V y‖ ≤ B)
    (w : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : MemLp G p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hsec : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
          (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
            b T V (x,s)) t) 0) ∧
      ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => G (x,t)))
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hη01 : ∀ t, 0 ≤ η t ∧ η t ≤ 1) (hsη : tsupport η ⊆ Icc a c)
    (hh : 0 < h) (k : ℝ) (hk : 0 ≤ k) :
    let W : PParabolic.Space n × ℝ → ℝ := fun z => max
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
          b T V (z.1,t)) z.2) 0
    let f : PParabolic.Space n × ℝ → ℝ := fun z => η z.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W z)
    let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => η z.2 •
      (if 0 < W z ∧ W z ≤ k then G z else 0)
    let q : PParabolic.Space n × ℝ → ℝ := fun z => deriv (fun t => f (z.1,t)) z.2
    (∫ y, -V y*q y + inner ℝ (F y) (g y)
      ∂(volume.restrict D).prod (volume.restrict (Ioo b T))) =
      ∫ y, H y*f y ∂(volume.restrict D).prod (volume.restrict (Ioo b T)) := by
  dsimp only
  let W0 : PParabolic.Space n × ℝ → ℝ := fun z => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
      b T V (z.1,t)) z.2
  let W : PParabolic.Space n × ℝ → ℝ := fun z => max (W0 z) 0
  let f : PParabolic.Space n × ℝ → ℝ := fun z => η z.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W z)
  let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => η z.2 •
    (if 0 < W z ∧ W z ≤ k then G z else 0)
  let q : PParabolic.Space n × ℝ → ℝ := fun z => deriv (fun t => f (z.1,t)) z.2
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    change IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T)))
    infer_instance
  let p2 : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hV2 : MemLp V p2.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := MemLp.of_bound hV.aestronglyMeasurable B hVB
  have hV0 : MemLp
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V)
      p2.q (μ.prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hV2
  have hW0full : MemLp W0 p2.q (μ.prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage μ p2 hV0 hh
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T ≤ μ.prod volume := by
    change (volume.restrict D).prod (volume.restrict (Ioo b T)) ≤ _
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hsourceMeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (D ×ˢ Ioo b T) := by
    change (volume.restrict D).prod (volume.restrict (Ioo b T)) = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hW0 : AEStronglyMeasurable W0 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    hW0full.aestronglyMeasurable.mono_measure hmeasure
  have hW0' : AEStronglyMeasurable W0 (volume.restrict (D ×ˢ Ioo b T)) := by
    rw [← hsourceMeasure]
    exact hW0
  have hW : AEStronglyMeasurable W (volume.restrict (D ×ˢ Ioo b T)) :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable hW0'
  have hG' : MemLp G p.q (volume.restrict (D ×ˢ Ioo b T)) := by
    rw [← hsourceMeasure]
    exact hG
  obtain ⟨hf,hg,hbound,hslices,hsupport⟩ :=
    PParabolic.Existence.Internal.Evolution.Penalty.capped_backward_test_spatial_data
      b T a c hba hac hcT w W G hW hG' hsec η hη.continuous hη01 hsη k hk
  have htime :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.capped_backward_test_joint_time_identity_of_bound
      hDb b T hbt V hV.aestronglyMeasurable B hB hVB hh k hk η hη hcη hη01
  have hqIntegral : Integrable q (volume.restrict (D ×ˢ Ioo b T)) := by
    simpa [q,f,W,W0,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_assoc,max_self] using htime.1
  have htimeD : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ z, f z*fderiv ℝ φ z (0,1)
        ∂volume.restrict (D ×ˢ Ioo b T)) =
      -(∫ z, q z*φ z ∂volume.restrict (D ×ˢ Ioo b T)) := by
    intro φ hφ hcφ hsφ
    simpa [f,q,W,W0,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_assoc,max_self] using
      htime.2 φ hφ hcφ hsφ
  have hbound' := hbound.mono fun _ hz => hz.2
  have hfb : ∃ K : ℝ, 0 ≤ K ∧
      ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), |f z| ≤ K :=
    ⟨k,hk,hbound'⟩
  have htsupport : ∃ a' c' : ℝ, b < a' ∧ a' < c' ∧ c' < T ∧
      ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T),
        z.2 ∉ Icc a' c' → f z = 0 := hsupport
  have htest := bounded_original_mixed_zeroTrace_test p hD hDb hbt
    V F H hV hF hH hequation f q g hf hg hqIntegral hfb
    hslices htsupport htimeD
  simpa only [W,f,g,q] using htest

end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Weak.Testing
open Wiener.LocalEnergy.Weak.AveragedResidual
namespace Wiener.Necessity

/-- The original nonnegative zero-trace difference and its physical gradient
produce the actual Dirichlet slices of its backward average. -/
private theorem original_zeroTrace_backward_average_slices
    {n : ℕ} {hn : 2 ≤ n} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b T h : ℝ}
    (V : PParabolic.Space n × ℝ → ℝ) (K : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V K)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.toFun ∧
      (fun x i => K (x,t) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.grad)
    (hpositive : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y) (hh : 0 < h) :
    let K0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := (univ ×ˢ Ioo b T).indicator K
    let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun s => (K0 (y.1,s)) i) y.2
    MemLp G p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
    ∃ w : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb,
      MemLp w p.q volume ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((w t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => max (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
            (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (x,s)) t) 0) ∧
        ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => G (x,t)) := by
  let μ : Measure (PParabolic.Space n) := PParabolic.FunctionSpaces.spatialMeasure D
  let S : Set (PParabolic.Space n × ℝ) := univ ×ˢ Ioo b T
  let K0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := S.indicator K
  let H0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun s => (K0 (y.1,s)) i) y.2
  have hK0 : MemLp K0 p.q (μ.prod volume) := by
    dsimp only [K0, S]
    rw [memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioo).nullMeasurableSet]
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    exact hV.gradient_memLp
  have hH0 : MemLp H0 p.q (μ.prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hV.value_memLp
  have hpos : ∀ᵐ y ∂μ.prod volume, 0 ≤ H0 y := by
    have hs : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioo
    have hr : ∀ᵐ y ∂(μ.prod volume).restrict S, 0 ≤ V y := by
      simpa only [S, ← Measure.prod_restrict, Measure.restrict_univ, μ,
        PParabolic.FunctionSpaces.spatialMeasure, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hpositive
    filter_upwards [(ae_restrict_iff' hs).mp hr] with y hy
    by_cases hyS : y ∈ S
    · simpa only [H0, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, S, indicator_of_mem hyS] using hy hyS
    · simp only [H0, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, S, indicator_of_notMem hyS, le_refl]
  obtain ⟨Z,hZ,_hZout,hZsec⟩ :=
    PParabolic.Existence.Internal.exists_global_raw_zeroTrace_profile p D hD b T V K hV.value_memLp
      hV.gradient_memLp htrace
  have hZsec' : ∀ᵐ t ∂volume,
      ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => H0 (x,t)) ∧
      ((Z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => K0 (x,t)) := by
    simpa only [H0, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, K0, S] using hZsec
  obtain ⟨w,hw,hws⟩ := PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.zeroTrace_backward_average_slices H0 K0 hH0 hK0 Z hZ
    hZsec' hpos hh
  have hGfull : MemLp G p.q (μ.prod volume) := by
    apply MemLp.of_eval_piLp
    intro i
    have hi := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage μ p (hK0.eval_piLp i) hh
    simpa only [G, PParabolic.HilbertVec.ofVec, PiLp.toLp_apply] using hi
  have hle : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T ≤ μ.prod volume := by
    change (volume.restrict D).prod (volume.restrict (Ioo b T)) ≤ _
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  refine ⟨hGfull.mono_measure hle, w, hw, ?_⟩
  filter_upwards [ae_restrict_of_ae hws] with t ht
  exact ⟨by simpa only [H0] using ht.1, by simpa only [G] using ht.2⟩

end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Weak.Testing
open Wiener.LocalEnergy.Weak.AveragedResidual
namespace Wiener.Necessity

/-- The bounded-domain backward cap test is constructed from the original
nonnegative difference and its zero-lateral-trace gradient slices. -/
private theorem original_bounded_mixed_capped_backward_identity
    {n : ℕ} {hn : 2 ≤ n} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    {b T a c h : ℝ} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hbt : b < T) (hba : b < a) (hac : a < c) (hcT : c < T)
    (V : PParabolic.Space n × ℝ → ℝ) (K F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (H : PParabolic.Space n × ℝ → ℝ)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V K)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.toFun ∧
      (fun x i => K (x,t) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.grad)
    (hpositive : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y)
    (hV : MemLp V (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hH : MemLp H p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, H y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (B : ℝ) (hB : 0 ≤ B)
    (hVB : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, ‖V y‖ ≤ B)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hη01 : ∀ t, 0 ≤ η t ∧ η t ≤ 1) (hsη : tsupport η ⊆ Icc a c)
    (hh : 0 < h) (k : ℝ) (hk : 0 ≤ k) :
    let K0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := (univ ×ˢ Ioo b T).indicator K
    let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun s => (K0 (y.1,s)) i) y.2
    let W : PParabolic.Space n × ℝ → ℝ := fun z => max
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (z.1,t)) z.2) 0
    let f : PParabolic.Space n × ℝ → ℝ := fun z => η z.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W z)
    let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => η z.2 •
      (if 0 < W z ∧ W z ≤ k then G z else 0)
    let q : PParabolic.Space n × ℝ → ℝ := fun z => deriv (fun t => f (z.1,t)) z.2
    (∫ y, -V y*q y + inner ℝ (F y) (g y)
      ∂(volume.restrict D).prod (volume.restrict (Ioo b T))) =
      ∫ y, H y*f y ∂(volume.restrict D).prod (volume.restrict (Ioo b T)) := by
  let K0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := (univ ×ˢ Ioo b T).indicator K
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun s => (K0 (y.1,s)) i) y.2
  obtain ⟨hG,w,_hw,hsec⟩ :=
    original_zeroTrace_backward_average_slices (hn := hn) p hD hDb V K hE htrace hpositive hh
  have hid := bounded_original_mixed_capped_backward_test_identity (hn := hn) p hD hDb hbt
    hba hac hcT V F H hV hF hH hequation B hB hVB w G hG hsec
    η hη hcη hη01 hsη hh k hk
  simpa only [K0,G] using hid

end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Weak.Testing
open Wiener.LocalEnergy.Weak.AveragedResidual
namespace Wiener.Necessity

/-- Backward cap identity for the original two-potential mixed equation on
a bounded domain, with zero trace imposed only on their difference. -/
private theorem original_bounded_forced_difference_capped_identity
    {n : ℕ} {hn : 2 ≤ n} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    {b T a c h : ℝ} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hbt : b < T) (hba : b < a) (hac : a < c) (hcT : c < T)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (huTop : MemLp u (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hvTop : MemLp v (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => u (x,t)-v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.toFun ∧
      (fun x i => (Gu (x,t)-Gv (x,t)) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        z.toW1pFunction.grad)
    (hpositive : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ u y-v y)
    (forcing : PParabolic.Space n × ℝ → ℝ)
    (hf : MemLp forcing (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, -(u y-v y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, forcing y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hη01 : ∀ t, 0 ≤ η t ∧ η t ≤ 1) (hsη : tsupport η ⊆ Icc a c)
    (hh : 0 < h) (k : ℝ) (hk : 0 ≤ k) :
    let V := fun y => u y-v y
    let K := fun y => Gu y-Gv y
    let F := fun y => PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)
    let K0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := (univ ×ˢ Ioo b T).indicator K
    let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun s => (K0 (y.1,s)) i) y.2
    let W : PParabolic.Space n × ℝ → ℝ := fun z => max
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (z.1,t)) z.2) 0
    let f : PParabolic.Space n × ℝ → ℝ := fun z => η z.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W z)
    let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => η z.2 •
      (if 0 < W z ∧ W z ≤ k then G z else 0)
    let q : PParabolic.Space n × ℝ → ℝ := fun z => deriv (fun t => f (z.1,t)) z.2
    (∫ y, -V y*q y + inner ℝ (F y) (g y)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = ∫ y, forcing y*f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    change IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T)))
    infer_instance
  let V := fun y => u y-v y
  let K := fun y => Gu y-Gv y
  let F := fun y => PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)
  have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V K := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient (hU := hu) hD hDb hv)
  have hV : MemLp V (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := huTop.sub hvTop
  have hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    (PParabolic.Equation.Internal.memLp_pFlux p hu.gradient_memLp).sub (PParabolic.Equation.Internal.memLp_pFlux p hv.gradient_memLp)
  have hf' : MemLp forcing p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := hf.mono_exponent le_top
  let B := lpNorm V ∞ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
  have hB : 0 ≤ B := lpNorm_nonneg
  have hVB : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, ‖V y‖ ≤ B :=
    ae_le_lpNorm_exponent_top hV
  have hcap := original_bounded_mixed_capped_backward_identity (hn := hn) p hD hDb
    hbt hba hac hcT V K F forcing hE htrace hpositive hV hF hf' hequation
    B hB hVB η hη hcη hη01 hsη hh k hk
  simpa only [V,K,F,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hcap

end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Weak.Testing
open Wiener.LocalEnergy.Weak.AveragedResidual
namespace Wiener.Necessity

/-- The original mixed equation gives its backward finite-difference residual
on bounded domains, with the original flux and forcing averaged in time. -/
private theorem original_bounded_mixed_backward_residual
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {b T h : ℝ}
    (hDb : Bornology.IsBounded D)
    (V H : PParabolic.Space n × ℝ → ℝ) (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hV : MemLp V p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hH : MemLp H p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, H y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (hh : 0 < h) (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D (b+h) T))
    (hφ : ∀ y, 0 ≤ φ.val y) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let V0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V
    let F0 := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => F y i)
    let H0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H
    let A := fun y : PParabolic.Space n × ℝ => h⁻¹*(V0 y-V0 (y.1,y.2-h))*φ.val y +
      (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F0 i (y.1,t)) y.2*
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) -
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => H0 (y.1,t)) y.2*φ.val y
    Integrable A μ ∧ (∫ y, A y ∂μ) ≤ 0 := by
  let μ : Measure (PParabolic.Space n × ℝ) := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let μfull : Measure (PParabolic.Space n × ℝ) := (volume.restrict D).prod volume
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T)))
    infer_instance
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hres : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T), (∀ y, 0 ≤ ψ.val y) →
      (∫ y, -V y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y+
        (∑ i, F y i*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y i)-H y*ψ.val y ∂μ) ≤ 0 := by
    intro ψ _hψ
    have ht : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val) p.dual.q μ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative ψ.property.1 ψ.property.2.1 p.dual.q μ
    have hg : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val) p.q μ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient ψ.property.1 ψ.property.2.1 p.q μ
    have hs : MemLp ψ.val p.q μ :=
      ψ.property.1.continuous.memLp_of_hasCompactSupport ψ.property.2.1
    have hiT : Integrable (fun y => -V y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y) μ := by
      have he : (fun y => -V y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y) =
          -(V * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val) := by
        funext y
        simp only [Pi.neg_apply,Pi.mul_apply,neg_mul]
      rw [he]
      exact (hV.integrable_mul ht).neg
    have hiF : Integrable (fun y => inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)) μ :=
      PParabolic.Analysis.Internal.integrable_dual_inner p hF hg
    have hiH : Integrable (fun y => H y*ψ.val y) μ := hH.integrable_mul hs
    have hiL : Integrable (fun y => -V y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)) μ := hiT.add hiF
    calc
      _ = ∫ y, (-V y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y+
          inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y))-H y*ψ.val y ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with y
        rw [boundedTest_inner_eq_sum_mul]
      _ = (∫ y, -V y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y+
          inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y) ∂μ) -
          ∫ y, H y*ψ.val y ∂μ := integral_sub hiL hiH
      _ = 0 := sub_eq_zero.mpr (hequation ψ)
      _ ≤ 0 := le_rfl
  have hV0 : MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V) p.q μfull :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hV
  have hV0i : Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V) μfull := by
    apply (integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Ioo)).mpr
    change Integrable V (((volume.restrict D).prod volume).restrict
      (univ ×ˢ Ioo b T))
    rw [← Measure.prod_restrict (μ := volume.restrict D) (ν := volume)
      (s := univ) (t := Ioo b T), Measure.restrict_univ]
    exact hV.integrable p.q_one_lt.le
  have hF0 (i : Fin n) : MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => F y i))
      p.dual.q μfull := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hF.eval_piLp i)
  have hH0 : MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H) p.dual.q μfull :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp H hH
  have hext := PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.zeroExtended_forced_residual V (fun i y => F y i) H hres
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.backwardDifference_forced_residual p (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V)
    (fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => F y i)) (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H)
    hV0 hV0i hF0 hH0 hext hh φ hφ

end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Weak.Testing
open Wiener.LocalEnergy.Weak.AveragedResidual
namespace Wiener.Necessity

/-- The backward residual is derived from one original forced difference
equation, retaining the actual two potential gradients and source. -/
private theorem original_bounded_forced_difference_backward_residual
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {b T h : ℝ}
    (hDb : Bornology.IsBounded D)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (forcing : PParabolic.Space n × ℝ → ℝ)
    (hf : MemLp forcing (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, -(u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, forcing y*ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (hh : 0 < h) (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D (b+h) T))
    (hφ : ∀ y, 0 ≤ φ.val y) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => u y-v y)
    let F := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) i)
    let R := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T forcing
    let A := fun y : PParabolic.Space n × ℝ => h⁻¹*(Q y-Q (y.1,y.2-h))*φ.val y +
      (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F i (y.1,t)) y.2*
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) -
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R (y.1,t)) y.2*φ.val y
    Integrable A μ ∧ (∫ y, A y ∂μ) ≤ 0 := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    change IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T)))
    infer_instance
  have hF : MemLp (fun y => PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) p.dual.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    (PParabolic.Equation.Internal.memLp_pFlux p hu.gradient_memLp).sub (PParabolic.Equation.Internal.memLp_pFlux p hv.gradient_memLp)
  have hf' : MemLp forcing p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := hf.mono_exponent le_top
  exact original_bounded_mixed_backward_residual p hDb (fun y => u y-v y)
    forcing (fun y => PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
    (hu.value_memLp.sub hv.value_memLp) hF hf' hequation hh φ hφ

end Wiener.Necessity


public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Wiener.Evolution Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Weak.Testing
open Wiener.LocalEnergy.Weak.AveragedResidual Wiener.LocalEnergy.Weak.Renormalized

namespace Wiener.Necessity

/-- The actual backward average of a nonnegative zero-trace difference has
the positive-part Dirichlet slices required for the auxiliary capped test. -/
private theorem original_zeroTrace_backward_average_positive_path
    {n : ℕ} {hn : 2 ≤ n} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b T h : ℝ}
    (V : PParabolic.Space n × ℝ → ℝ) (K : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V K)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.toFun ∧
      (fun x i => K (x,t) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.grad)
    (hpositive : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y) (hh : 0 < h) :
    let Q : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (y.1,t)) y.2
    let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => K z i) (y.1,t)) y.2
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Q G ∧
    ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb,
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => max (Q (x,t.val)) 0) ∧
        ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => if 0 < Q (x,t.val) then G (x,t.val) else 0) := by
  dsimp only
  let μ : Measure (PParabolic.Space n) := PParabolic.FunctionSpaces.spatialMeasure D
  let Q : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (y.1,t)) y.2
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => K z i) (y.1,t)) y.2
  have hle : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T ≤ (volume.restrict D).prod volume :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  have hQE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Q G := by
    refine ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage (volume.restrict D) p
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hV.value_memLp) hh).mono_measure hle, ?_, ?_⟩
    · apply MemLp.of_eval_piLp
      intro i
      exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage (volume.restrict D) p
        (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hV.gradient_memLp.eval_piLp i)) hh).mono_measure hle
    · apply Eventually.of_forall
      intro t
      have he (f : ℝ → ℝ) : PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t = PParabolic.Analysis.Internal.movingTimeAverage h f (t-h) := by
        simpa only [sub_add_cancel] using PParabolic.Equation.Internal.LocalEnergy.Weak.backward_average_eq_forward_shift f hh (t-h)
      simpa only [Q,G,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient,← he] using
        PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_weakGradient hDb hV h (t-h)
  have hKcoord (x : PParabolic.Space n) (s : ℝ) (i : Fin n) :
      ((univ ×ˢ Ioo b T).indicator K (x,s)) i =
        PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => K z i) (x,s) := by
    by_cases hs : s ∈ Ioo b T
    · simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, hs]
    · simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, hs]
  have hGid : (fun y : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun s => ((univ ×ˢ Ioo b T).indicator K (y.1,s)) i) y.2) = G := by
    funext y
    apply PiLp.ext
    intro i
    change PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun s => ((univ ×ˢ Ioo b T).indicator K (y.1,s)) i) y.2 =
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => K z i) (y.1,s)) y.2
    apply congrArg (fun f : ℝ → ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f y.2)
    funext s
    exact hKcoord y.1 s i
  obtain ⟨_,w,_,hws⟩ := original_zeroTrace_backward_average_slices
    (hn := hn) p hD hDb V K hV htrace hpositive hh
  have hws' : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => max (Q (x,t)) 0) ∧
      ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => G (x,t)) := by
    filter_upwards [hws] with t ht
    refine ⟨by simpa only [Q] using ht.1, ?_⟩
    filter_upwards [ht.2] with x hx
    exact hx.trans (congrFun hGid (x,t))
  let S : Set (PParabolic.Space n × ℝ) := univ ×ˢ Ioo b T
  have hposfull : ∀ᵐ y ∂μ.prod volume, 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V y := by
    have hs : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioo
    have hr : ∀ᵐ y ∂(μ.prod volume).restrict S, 0 ≤ V y := by
      simpa only [S, ← Measure.prod_restrict, Measure.restrict_univ, μ,
        PParabolic.FunctionSpaces.spatialMeasure, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hpositive
    filter_upwards [(ae_restrict_iff' hs).mp hr] with y hy
    by_cases hyS : y ∈ S
    · simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, S, indicator_of_mem hyS] using hy hyS
    · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, S, indicator_of_notMem hyS, le_refl]
  have hposx : ∀ᵐ x ∂μ, ∀ᵐ t ∂volume, 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (x,t) :=
    Measure.ae_ae_of_ae_prod hposfull
  have hQpos (t : ℝ) : ∀ᵐ x ∂μ, 0 ≤ Q (x,t) := by
    filter_upwards [hposx] with x hx
    have ht := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).quasiMeasurePreserving.ae hx
    have hi : 0 ≤ ∫ s in Ioc 0 h, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (x,t-s) :=
      integral_nonneg_of_ae (ae_restrict_of_ae ht)
    simpa only [Q,PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage,smul_eq_mul] using mul_nonneg (inv_nonneg.mpr hh.le) hi
  have hz := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_zero_on_level (hE := hQE) hD hDb 0)
  have hzs := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hz)
  have htime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (((w t.val).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => max (Q (x,t.val)) 0)) ∧
      (((w t.val).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => if 0 < Q (x,t.val) then G (x,t.val) else 0)) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := b) (T := T) (P := fun t : ℝ =>
      (((w t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => max (Q (x,t)) 0)) ∧
      (((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => if 0 < Q (x,t) then G (x,t) else 0)))).mpr
    filter_upwards [hws',hzs] with t hw hzero
    refine ⟨hw.1, ?_⟩
    filter_upwards [hw.2,hzero,hQpos t] with x hx hz0 hp
    by_cases hq : 0 < Q (x,t)
    · simpa only [if_pos hq] using hx
    · have hq0 : Q (x,t) = 0 := le_antisymm (le_of_not_gt hq) hp
      simp only [if_neg hq]
      exact hx.trans (hz0 hq0)
  refine ⟨hQE, fun t => w t.val, ?_⟩
  exact htime

/-- The shifted auxiliary cap tests are constructed from the original two
energy fields and the zero trace of their difference. -/
private theorem original_bounded_difference_shifted_cap_approximation
    {n : ℕ} {hn : 2 ≤ n} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b T h a c k δ : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => u (x,t)-v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.toFun ∧
      (fun x i => (Gu (x,t)-Gv (x,t)) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.grad)
    (hpositive : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ u y-v y)
    (hh : 0 < h) (houter : b+2*h < a) (hac : a < c) (hcT : c < T)
    (hk : 0 < k) (hδ : 0 < δ)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hη01 : ∀ t, 0 ≤ η t ∧ η t ≤ 1) (hsη : tsupport η ⊆ Icc a c) :
    let Q : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => u z-v z) (y.1,t)) y.2
    let K : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => (Gu z-Gv z) i) (y.1,t)) y.2
    let Hsrc := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Q y)
    let Gsrc := fun y => if 0 < Q y ∧ Q y < k then K y else 0
    let Havg : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension (b+2*h) T
        (fun z => Gsrc z i) (y.1,s)) y.2
    let W := fun y : PParabolic.Space n × ℝ => max (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
      (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension (b+2*h) T Hsrc (y.1,s)) y.2) 0
    let f := fun y : PParabolic.Space n × ℝ => η y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W y)
    let g := fun y : PParabolic.Space n × ℝ => η y.2 • (if 0 < W y ∧ W y ≤ k then Havg y else 0)
    let q := fun y : PParabolic.Space n × ℝ => deriv (fun t => f (y.1,t)) y.2
    ∃ (a' c' : ℝ) (φ : ℕ → PParabolic.Space n × ℝ → ℝ), b+2*h < a' ∧ a' < c' ∧ c' < T ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j) ∧ HasCompactSupport (φ j) ∧
        tsupport (φ j) ⊆ D ×ˢ Icc a' c' ∧ ∀ y, |φ j y| ≤ k) ∧
      Tendsto (fun j => eLpNorm (fun y => φ j y-f y) p.q
        (volume.restrict (D ×ˢ Ioo (b+2*h) T))) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun j => eLpNorm
        (fun y => fderiv ℝ (φ j) y (PParabolic.FunctionSpaces.Internal.basisVec i,0)-g y i) p.q
        (volume.restrict (D ×ˢ Ioo (b+2*h) T))) atTop (𝓝 0)) ∧
      Tendsto (fun j => eLpNorm (fun y => fderiv ℝ (φ j) y (0,1)-q y) 1
        (volume.restrict (D ×ˢ Ioo (b+2*h) T))) atTop (𝓝 0) ∧
      (∀ j y, 0 ≤ φ j y) := by
  have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (fun y => u y-v y) (fun y => Gu y-Gv y) :=
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient (hU := hu) hD hDb hv)
  obtain ⟨hQ,z,hz⟩ := original_zeroTrace_backward_average_positive_path
    (hn := hn) p hD hDb (fun y => u y-v y) (fun y => Gu y-Gv y)
    hE htrace hpositive hh
  exact PParabolic.Regularity.Internal.LocalEnergy.Weak.Testing.exists_smooth_capped_difference_backward_test_shifted
    (n := n) (hn := hn) (p := p) (D := D) (ho := hD) (hb := hDb)
    (b := b) (b' := b+2*h) (T := T) (a := a) (c := c)
    (by linarith) houter hac hcT hQ z hz hk hδ η hη hcη hη01 hsη

end Wiener.Necessity
end


public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Wiener.Evolution Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Weak.Testing
open Wiener.LocalEnergy.Weak.AveragedResidual
namespace Wiener.Necessity

/-- The single original mixed equation supplies the shifted auxiliary cap
residual, with the actual difference and flux and the actual source. -/
private theorem original_bounded_mixed_shifted_auxiliary_residual
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {b T a c h k δ : ℝ}
    (V : PParabolic.Space n × ℝ → ℝ) (K F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (H : PParabolic.Space n × ℝ → ℝ)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V K)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.toFun ∧
      (fun x i => K (x,t) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.grad)
    (hpositive : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y)
    (hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hH : MemLp H p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, -V y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, H y*ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (hh : 0 < h) (hk : 0 < k) (hδ : 0 < δ)
    (houter : b+2*h < a) (haux : δ < a-(b+2*h))
    (hac : a < c) (hcT : c < T)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hη01 : ∀ t, 0 ≤ η t ∧ η t ≤ 1) (hsη : tsupport η ⊆ Icc a c) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let Q0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V
    let F0 := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => F y i)
    let R0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H
    let Qbar : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => Q0 (y.1,t)) y.2
    let GQbar : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => K z i) (y.1,t)) y.2
    let Hsrc := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Qbar y)
    let Gsrc := fun y => if 0 < Qbar y ∧ Qbar y < k then GQbar y else 0
    let Havg : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => Gsrc z i) (y.1,s)) y.2
    let W := fun y : PParabolic.Space n × ℝ => max (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
      (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Hsrc (y.1,s)) y.2) 0
    let f := fun y : PParabolic.Space n × ℝ => η y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W y)
    let G := fun y : PParabolic.Space n × ℝ => η y.2 • (if 0 < W y ∧ W y ≤ k then Havg y else 0)
    Integrable (fun y => h⁻¹*(Q0 y-Q0 (y.1,y.2-h))*f y) μ ∧
    (∀ i, Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F0 i (y.1,t)) y.2*G y i) μ) ∧
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R0 (y.1,t)) y.2*f y) μ ∧
    (∫ y, h⁻¹*(Q0 y-Q0 (y.1,y.2-h))*f y+
      (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F0 i (y.1,t)) y.2*G y i)-
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R0 (y.1,t)) y.2*f y ∂μ) = 0 := by
  let Qbar : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (y.1,t)) y.2
  let GQbar : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => K z i) (y.1,t)) y.2
  let Hsrc : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Qbar y)
  let Gsrc : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    if 0 < Qbar y ∧ Qbar y < k then GQbar y else 0
  let HavgShift : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension (b+2*h) T
      (fun v => Gsrc v i) (y.1,s)) y.2
  let WShift : PParabolic.Space n × ℝ → ℝ := fun y => max (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
    (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension (b+2*h) T Hsrc (y.1,s)) y.2) 0
  let fShift : PParabolic.Space n × ℝ → ℝ := fun y => η y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (WShift y)
  let GShift : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    η y.2 • (if 0 < WShift y ∧ WShift y ≤ k then HavgShift y else 0)
  let Havg : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T
      (fun v => Gsrc v i) (y.1,s)) y.2
  let W : PParabolic.Space n × ℝ → ℝ := fun y => max (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
    (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Hsrc (y.1,s)) y.2) 0
  let f : PParabolic.Space n × ℝ → ℝ := fun y => η y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W y)
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    η y.2 • (if 0 < W y ∧ W y ≤ k then Havg y else 0)
  obtain ⟨hQ,z,hzsec⟩ := original_zeroTrace_backward_average_positive_path
    (hn := hn) p ho hb V K hE htrace hpositive hh
  change PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Qbar GQbar at hQ
  change ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
    ((z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => max (Qbar (x,t.val)) 0) ∧
    ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => if 0 < Qbar (x,t.val) then GQbar (x,t.val) else 0) at hzsec
  let Hsrc0 : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Qbar y)
  let Gsrc0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    if 0 < Qbar y ∧ Qbar y < k then GQbar y else 0
  let N : PParabolic.Space n × ℝ → ℝ := fun y => -Qbar y
  let GN : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => -GQbar y
  have hN : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T N GN := by
    simpa only [N,GN,Qbar,GQbar] using (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := hQ))
  have hcond (y : PParabolic.Space n × ℝ) :
      (0-k < N y ∧ N y < 0) ↔ 0 < Qbar y ∧ Qbar y < k := by
    constructor
    · rintro ⟨hlo,hhi⟩
      dsimp only [N] at hlo hhi
      constructor <;> linarith
    · rintro ⟨hlo,hhi⟩
      dsimp only [N]
      constructor <;> linarith
  have hHE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Hsrc0 Gsrc0 := by
    have hcap := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower (h := hN) ho hb 0 k hk)
    simpa [Hsrc0,Gsrc0,N,GN,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,hcond,and_comm] using hcap
  have hHEshift : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D (b+2*h) T Hsrc0 Gsrc0 :=
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hHE) (by intro x hx; exact hx) (by
      intro t ht
      exact ⟨by linarith [ht.1],ht.2⟩))
  have hbb' : b < b+2*h := by linarith
  have hηzero (t : ℝ) (ht : t ∉ Icc a c) : η t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hs => ht (hsη hs))
  have hscalarEq (y : PParabolic.Space n × ℝ) (hy : y.2 ∈ Icc a c) :
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension (b+2*h) T Hsrc0 (y.1,s)) y.2 =
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Hsrc0 (y.1,s)) y.2 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.backward_average_sourceExtension_eq_on_window
      hbb' haux hy hcT Hsrc0 y.1
  have hvectorEq (y : PParabolic.Space n × ℝ) (hy : y.2 ∈ Icc a c) : HavgShift y = Havg y := by
    apply PiLp.ext
    intro i
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.backward_average_sourceExtension_eq_on_window
      hbb' haux hy hcT (fun z => Gsrc0 z i) y.1
  have hWEq (y : PParabolic.Space n × ℝ) (hy : y.2 ∈ Icc a c) : WShift y = W y := by
    dsimp only [WShift,W]
    rw [hscalarEq y hy]
  have hfEq : fShift = f := by
    funext y
    by_cases hy : y.2 ∈ Icc a c
    · simp [fShift,f,hWEq y hy]
    · simp [fShift,f,hηzero y.2 hy]
  have hGEq : GShift = G := by
    funext y
    by_cases hy : y.2 ∈ Icc a c
    · simp [GShift,G,hWEq y hy,hvectorEq y hy]
    · simp [GShift,G,hηzero y.2 hy]
  let μ : Measure (PParabolic.Space n × ℝ) := (volume.restrict D).prod volume
  let μcyl : Measure (PParabolic.Space n × ℝ) := volume.restrict (D ×ˢ Ioo (b+2*h) T)
  have hfiniteD : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hfiniteTime : IsFiniteMeasure (volume.restrict (Ioo (b+2*h) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := hfiniteD
  let : IsFiniteMeasure (volume.restrict (Ioo (b+2*h) T)) := hfiniteTime
  have hfiniteCyl : IsFiniteMeasure μcyl := by
    change IsFiniteMeasure (volume.restrict (D ×ˢ Ioo (b+2*h) T))
    rw [Measure.volume_eq_prod,← Measure.prod_restrict]
    infer_instance
  let : IsFiniteMeasure μcyl := hfiniteCyl
  have hmeasure : μcyl = μ.restrict (Set.univ ×ˢ Ioo (b+2*h) T) := by
    dsimp only [μ,μcyl]
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,← Measure.prod_restrict,
      Measure.restrict_univ]
  have hle : μcyl ≤ μ := by rw [hmeasure]; exact Measure.restrict_le_self
  have hHsrcExt : MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension (b+2*h) T Hsrc0) p.q
      ((volume.restrict D).prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp Hsrc0 hHEshift.value_memLp
  have hHavgMem : MemLp HavgShift p.q μ := by
    apply MemLp.of_eval_piLp
    intro i
    have hKi := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp (fun y => Gsrc0 y i)
      (hHEshift.gradient_memLp.eval_piLp i)
    have hAvg := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage (volume.restrict D) p hKi hδ
    simpa only [HavgShift,PParabolic.HilbertVec.ofVec,PiLp.toLp_apply,μ] using hAvg
  have hWsource : MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
      (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension (b+2*h) T Hsrc0 (y.1,s)) y.2) p.q μ := by
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage (volume.restrict D) p hHsrcExt hδ
  have hWmeas : AEStronglyMeasurable WShift μ :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable hWsource.aestronglyMeasurable
  have hηjoint : AEStronglyMeasurable (fun y : PParabolic.Space n × ℝ => η y.2) μ :=
    (hη.continuous.comp continuous_snd).aestronglyMeasurable
  have hfmeas : AEStronglyMeasurable fShift μ := by
    have hcap : AEStronglyMeasurable
        (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (WShift y)) μ := by
      have hcont : Continuous (fun x : ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k x) := by
        change Continuous (fun x : ℝ => min k (max x 0))
        exact continuous_const.min (continuous_id.max continuous_const)
      exact hcont.comp_aestronglyMeasurable hWmeas
    exact hηjoint.mul hcap
  have hfbound : ∀ y, |fShift y| ≤ k := by
    intro y
    dsimp only [fShift]
    rw [abs_mul,abs_of_nonneg (hη01 y.2).1]
    have hcap0 : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (WShift y) :=
      le_min hk.le (le_max_right _ _)
    have hcapK : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (WShift y) ≤ k := min_le_left _ _
    rw [abs_of_nonneg hcap0]
    calc
      η y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (WShift y) ≤ 1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (WShift y) :=
        mul_le_mul_of_nonneg_right (hη01 y.2).2 hcap0
      _ = PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (WShift y) := one_mul _
      _ ≤ k := hcapK
  let Msk : Set (PParabolic.Space n × ℝ) := {y | 0 < WShift y ∧ WShift y ≤ k}
  have hMsk : NullMeasurableSet Msk μ := by
    change NullMeasurableSet ({y | (0 : ℝ) < WShift y} ∩ {y | WShift y ≤ k}) μ
    exact (nullMeasurableSet_lt aemeasurable_const hWmeas.aemeasurable).inter
      (nullMeasurableSet_le hWmeas.aemeasurable aemeasurable_const)
  have hηtop : MemLp (fun y : PParabolic.Space n × ℝ => η y.2) ∞ μ := by
    apply memLp_top_of_bound hηjoint 1
    filter_upwards [] with y
    rw [Real.norm_eq_abs,abs_of_nonneg (hη01 y.2).1]
    exact (hη01 y.2).2
  have hGmem : MemLp GShift p.q μ := by
    have hIndAes : AEStronglyMeasurable (Msk.indicator HavgShift) μ :=
      hHavgMem.aestronglyMeasurable.indicator₀ hMsk
    have hInd : MemLp (Msk.indicator HavgShift) p.q μ := by
      apply hHavgMem.norm.mono' hIndAes
      filter_upwards [] with y
      by_cases hy : y ∈ Msk
      · simp [hy]
      · simp [hy]
    have hsmul : MemLp (fun y => η y.2 • Msk.indicator HavgShift y) p.q μ :=
      hηtop.smul hInd
    have heq : GShift =ᵐ[μ] fun y => η y.2 • Msk.indicator HavgShift y := by
      filter_upwards [] with y
      by_cases hy : 0 < WShift y ∧ WShift y ≤ k
      · have hy' : y ∈ Msk := hy
        simp [GShift,Msk,hy,hy']
      · have hy' : y ∉ Msk := hy
        simp [GShift,Msk,hy,hy']
    exact hsmul.ae_eq heq.symm
  have hfzero : ∀ y, y ∉ (Set.univ ×ˢ Ioo (b+2*h) T) → fShift y = 0 := by
    intro y hy
    have ht : y.2 ∉ Icc a c := by
      intro hs
      exact hy ⟨mem_univ _,⟨by linarith [hs.1],by linarith [hs.2]⟩⟩
    simp [fShift,hηzero y.2 ht]
  have hGzero : ∀ i y, y ∉ (Set.univ ×ˢ Ioo (b+2*h) T) → GShift y i = 0 := by
    intro i y hy
    have ht : y.2 ∉ Icc a c := by
      intro hs
      exact hy ⟨mem_univ _,⟨by linarith [hs.1],by linarith [hs.2]⟩⟩
    simp [GShift,hηzero y.2 ht]
  obtain ⟨a',c',v,hba',ha'c',hc'T,hv,hvt,hvg,_hvtTime,hvnonneg⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.Testing.exists_smooth_capped_difference_backward_test_shifted
      (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
      (b := b) (b' := b+2*h) (T := T) (a := a) (c := c)
      hbb' houter hac hcT hQ z hzsec hk hδ η hη hcη hη01 hsη
  have hvfull (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (v j) ∧
      HasCompactSupport (v j) ∧ tsupport (v j) ⊆ D ×ˢ Icc a' c' ∧
      (∀ y, 0 ≤ v j y ∧ |v j y| ≤ k) := by
    exact ⟨(hv j).1,(hv j).2.1,(hv j).2.2.1,fun y => ⟨hvnonneg j y,(hv j).2.2.2 y⟩⟩
  have htest : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (v j) ∧ HasCompactSupport (v j) ∧
      tsupport (v j) ⊆ PParabolic.spaceTimeCylinder D (b+h) T ∧ ∀ y, 0 ≤ v j y := by
    intro j
    refine ⟨(hv j).1,(hv j).2.1,?_,hvnonneg j⟩
    intro y hy
    have ht := (hv j).2.2.1 hy
    exact ⟨ht.1,by linarith [hba',ht.2.1],ht.2.2.trans_lt hc'T⟩
  have hfull := PParabolic.Regularity.Internal.LocalEnergy.Weak.Testing.bounded_smooth_zeroTrace_approximation_full_product
    (p := p) (D := D) hb (b' := b+2*h) (T := T) (a' := a') (c' := c')
    hba' hc'T (f := fShift) (G := GShift) hfmeas (M := k) hfbound hGmem hfzero hGzero
    v (fun j => ⟨(hv j).1,(hv j).2.1,(hv j).2.2.1⟩)
    (fun j y => ⟨hvnonneg j y,(hv j).2.2.2 y⟩) hvt hvg
  rcases hfull with ⟨hf,hfdual,hG,hvalMem,hvtFull,hvdualFull,hgradFull⟩
  have hvmem (j : ℕ) : MemLp (v j) p.q μ := (hvalMem j).1
  have hvdual (j : ℕ) : MemLp (v j) p.dual.q μ := (hvalMem j).2.1
  have hgradmem (j : ℕ) : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j)) p.q μ :=
    (hvalMem j).2.2
  let Q0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V
  let F0 := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => F y i)
  let R0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H
  have hQ0 : MemLp Q0 p.q μ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hE.value_memLp
  have hF0 (i : Fin n) : MemLp (F0 i) p.dual.q μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hF.eval_piLp i)
  have hR0 : MemLp R0 p.dual.q μ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp H hH
  have hback := original_bounded_mixed_backward_residual p hb V H F
    hE.value_memLp hF hH hequation hh
  have hFixed := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.backward_residual_passes_to_bounded_capped_test p Q0 F0 R0
    hQ0 hF0 hR0 hh hback fShift GShift hf hfdual hG v htest
    hvmem hvdual hvtFull hvdualFull hgradmem hgradFull
  have hnegEq : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, -(-V y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (-F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, (-H y)*ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    intro ψ
    calc
      _ = -(∫ y, -V y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
          inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [inner_neg_left]
        ring
      _ = -(∫ y, H y*ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := congrArg Neg.neg (hequation ψ)
      _ = _ := by
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards [] with y
        ring
  have hQneg : PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => -V y) = -Q0 := by
    funext y
    by_cases hy : y ∈ univ ×ˢ Ioo b T <;> simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,Q0,hy]
  have hFneg (i : Fin n) : PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => (-F y) i) = -F0 i := by
    funext y
    by_cases hy : y ∈ univ ×ˢ Ioo b T <;> simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,F0,hy]
  have hRneg : PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => -H y) = -R0 := by
    funext y
    by_cases hy : y ∈ univ ×ˢ Ioo b T <;> simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,R0,hy]
  have hbackNeg := original_bounded_mixed_backward_residual p hb
    (fun y => -V y) (fun y => -H y) (fun y => -F y)
    hE.value_memLp.neg hF.neg hH.neg hnegEq hh
  have hback' : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D (b+h) T),
      (∀ y, 0 ≤ φ.val y) →
      let A := fun y : PParabolic.Space n × ℝ => h⁻¹*((-Q0) y-(-Q0) (y.1,y.2-h))*φ.val y+
        (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => (-F0 i) (y.1,t)) y.2*
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)-
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => (-R0) (y.1,t)) y.2*φ.val y
      Integrable A μ ∧ (∫ y, A y ∂μ) ≤ 0 := by
    intro φ hφ
    simpa only [hQneg,hFneg,hRneg] using hbackNeg φ hφ
  have hFixedNeg := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.backward_residual_passes_to_bounded_capped_test p (-Q0)
    (fun i => -F0 i) (-R0) hQ0.neg (fun i => (hF0 i).neg) hR0.neg
    hh hback' fShift GShift hf hfdual hG v htest
    hvmem hvdual hvtFull hvdualFull hgradmem hgradFull
  have havgNeg (f0 : ℝ → ℝ) (t : ℝ) :
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun s => -f0 s) t = -PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f0 t := by
    simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage,integral_neg,smul_neg]
  have hnegIntegral :
      (∫ y, h⁻¹*((-Q0) y-(-Q0) (y.1,y.2-h))*fShift y+
        (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => (-F0 i) (y.1,t)) y.2*GShift y i)-
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => (-R0) (y.1,t)) y.2*fShift y ∂μ) =
      -(∫ y, h⁻¹*(Q0 y-Q0 (y.1,y.2-h))*fShift y+
        (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F0 i (y.1,t)) y.2*GShift y i)-
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R0 (y.1,t)) y.2*fShift y ∂μ) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [] with y
    simp only [Pi.neg_apply,havgNeg,neg_mul,Finset.sum_neg_distrib]
    ring
  have heq : (∫ y, h⁻¹*(Q0 y-Q0 (y.1,y.2-h))*fShift y+
      (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F0 i (y.1,t)) y.2*GShift y i)-
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R0 (y.1,t)) y.2*fShift y ∂μ) = 0 := by
    have hn := hFixedNeg.2.2.2
    rw [hnegIntegral] at hn
    linarith [hFixed.2.2.2]
  exact ⟨by simpa only [hfEq] using hFixed.1,
    by simpa only [hGEq] using hFixed.2.1,
    by simpa only [hfEq] using hFixed.2.2.1,
    by simpa only [hfEq,hGEq] using heq⟩

end Wiener.Necessity
end

/- Copyright (c) 2026 Benny Avelin. All rights reserved. -/

/-! Removal of the auxiliary and source Steklov widths in the capped residual. -/
public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped ENNReal Topology

namespace Wiener.LocalEnergy.Weak.AveragedResidual
open Testing Renormalized

private theorem backward_average_hasEnergy
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hb : Bornology.IsBounded D) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G)
    {h : ℝ} (hh : 0 < h) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T
      (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (y.1,t)) y.2)
      (fun y => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => G z i) (y.1,t)) y.2) := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T ≤ (volume.restrict D).prod volume :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  refine ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage (volume.restrict D) p
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hE.value_memLp) hh).mono_measure hμ, ?_, ?_⟩
  · apply MemLp.of_eval_piLp
    intro i
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage (volume.restrict D) p
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hE.gradient_memLp.eval_piLp i)) hh).mono_measure hμ
  · apply Eventually.of_forall
    intro t
    have he (f : ℝ → ℝ) : PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t = PParabolic.Analysis.Internal.movingTimeAverage h f (t-h) := by
      simpa only [sub_add_cancel] using PParabolic.Equation.Internal.LocalEnergy.Weak.backward_average_eq_forward_shift f hh (t-h)
    simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient, ← he] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_weakGradient hb hE h (t-h)

private theorem integral_cylinder_eq_full_of_time_support
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (f : PParabolic.Space n × ℝ → ℝ) (hf : ∀ y, y.2 ∉ Ioo b T → f y = 0) :
    (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, f y ∂(volume.restrict D).prod volume := by
  have he : PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T f = f := by
    funext y
    by_cases ht : y.2 ∈ Ioo b T
    · simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension] using
        indicator_of_mem (s := univ ×ˢ Ioo b T) ⟨mem_univ _,ht⟩ f
    · rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, indicator_of_notMem (by simpa only [mem_prod, mem_univ,
        true_and] using ht), hf y ht]
  have hp := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_pairing_eq (μ := volume.restrict D)
    (a := b) (b := T) f (fun _ => 1)
  simpa only [mul_one,he,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hp

private theorem backward_average_cap_bounds
    {n : ℕ} {b T k δ : ℝ} {H : PParabolic.Space n × ℝ → ℝ}
    (hk : 0 ≤ k) (hH : ∀ y, 0 ≤ H y ∧ H y ≤ k) (hδ : 0 < δ)
    (y : PParabolic.Space n × ℝ) :
    let B := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t)) y.2
    0 ≤ B ∧ B ≤ k := by
  dsimp only
  have hext (t : ℝ) : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t) ∧
      ‖PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t)‖ ≤ k := by
    by_cases ht : t ∈ Ioo b T
    · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, indicator_of_mem (show (y.1,t) ∈ univ ×ˢ Ioo b T
        from ⟨mem_univ _,ht⟩), Real.norm_eq_abs, abs_of_nonneg (hH _).1]
      exact hH _
    · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, indicator_of_notMem (show (y.1,t) ∉ univ ×ˢ Ioo b T
        from fun h => ht h.2), norm_zero]
      exact ⟨le_rfl,hk⟩
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_window _ hδ.le]
  have hi := norm_setIntegral_le_of_norm_le_const
    (μ := volume) (s := Ioc (y.2-δ) y.2) (C := k) measure_Ioc_lt_top
    (fun t _ => (hext t).2)
  simp only [Measure.real, Real.volume_Ioc, sub_sub_cancel,
    ENNReal.toReal_ofReal hδ.le] at hi
  have hn : 0 ≤ ∫ t in Ioc (y.2-δ) y.2, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t) :=
    integral_nonneg (fun t => (hext t).1)
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hδ.le) hn
  · calc
      δ⁻¹*(∫ t in Ioc (y.2-δ) y.2, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t)) ≤
          δ⁻¹*(k*δ) := mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hi))
            (inv_nonneg.mpr hδ.le)
      _ = k := by field_simp

private theorem auxiliary_cap_gradient_eq
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T k δ : ℝ}
    {H : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T H G) (hk : 0 ≤ k)
    (hH : ∀ y, 0 ≤ H y ∧ H y ≤ k) (hδ : 0 < δ) :
    let B := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t)) y.2
    let GB := fun y => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => G z i) (y.1,t)) y.2
    (fun y => if 0 < max (B y) 0 ∧ max (B y) 0 ≤ k then GB y else 0) =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] GB := by
  dsimp only
  have hzero := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_zero_on_level (hE := (backward_average_hasEnergy hb hE hδ)) ho hb 0)
  filter_upwards [hzero] with y hy
  have hbound := backward_average_cap_bounds (b := b) (T := T) hk hH hδ y
  rw [max_eq_left hbound.1]
  by_cases hpos : 0 < PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t)) y.2
  · rw [if_pos ⟨hpos,hbound.2⟩]
  · rw [if_neg (fun h => hpos h.1)]
    exact (hy (le_antisymm (le_of_not_gt hpos) hbound.1)).symm

private theorem coordinate_sum_eq_inner {n : ℕ} (F G : PParabolic.HilbertVec n) :
    (∑ i, F i*G i) = inner ℝ F G := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply,conj_trivial]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem tendsto_residual_sum_eq_zero
    {ι : Type*} {l : Filter ι} [l.NeBot] {T F R : ι → ℝ} {T₀ F₀ R₀ : ℝ}
    (hres : ∀ᶠ i in l, T i + F i - R i = 0)
    (hT : Tendsto T l (𝓝 T₀)) (hF : Tendsto F l (𝓝 F₀))
    (hR : Tendsto R l (𝓝 R₀)) : T₀ + F₀ - R₀ = 0 := by
  have hsum : Tendsto (fun i => T i+F i-R i) l (𝓝 (T₀+F₀-R₀)) :=
    hT.add hF |>.sub hR
  have hz : Tendsto (fun i => T i+F i-R i) l (𝓝 0) :=
    tendsto_const_nhds.congr' (hres.mono fun _ h => h.symm)
  exact tendsto_nhds_unique hsum hz

private theorem auxiliary_residual_limit
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T k : ℝ}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {H : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T H G) (hk : 0 < k)
    (hH : ∀ y, 0 ≤ H y ∧ H y ≤ k)
    (θ : ℝ → ℝ) (hθ : Continuous θ) (hθ01 : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1)
    (hsθ : tsupport θ ⊆ Ioo b T)
    (A : PParabolic.Space n × ℝ → ℝ) (F : Fin n → PParabolic.Space n × ℝ → ℝ)
    (R : PParabolic.Space n × ℝ → ℝ)
    (hA : MemLp A p.q ((volume.restrict D).prod volume))
    (hF : ∀ i, MemLp (F i) p.dual.q ((volume.restrict D).prod volume))
    (hR : MemLp R p.dual.q ((volume.restrict D).prod volume))
    (ε : ℝ) (hε : 0 < ε)
    (hfinite : ∀ δ : ℝ, 0 < δ → δ < ε →
      let μ := (volume.restrict D).prod (volume : Measure ℝ)
      let B := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t)) y.2
      let GB := fun y => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => G z i) (y.1,t)) y.2
      let f := fun y => θ y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B y)
      let g := fun y => θ y.2 •
        (if 0 < max (B y) 0 ∧ max (B y) 0 ≤ k then GB y else 0)
      Integrable (fun y => A y*f y) μ ∧
      (∀ i, Integrable (fun y => F i y*g y i) μ) ∧
      Integrable (fun y => R y*f y) μ ∧
      (∫ y, A y*f y+(∑ i, F i y*g y i)-R y*f y ∂μ) = 0) :
    (∫ y, A y*(θ y.2*H y)+
      inner ℝ (PParabolic.HilbertVec.ofVec (fun i => F i y)) (θ y.2 • G y)-
      R y*(θ y.2*H y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = 0 := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let μfull := (volume.restrict D).prod (volume : Measure ℝ)
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T))))
  have hμ : μ ≤ μfull := Measure.prod_mono le_rfl Measure.restrict_le_self
  let s : ℕ → ℝ := fun j => ε*(1/((j:ℝ)+1))
  have hs (j : ℕ) : 0 < s j := by dsimp only [s]; positivity
  have hst : Tendsto s atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ε
  let B := fun j (y : PParabolic.Space n × ℝ) => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t)) y.2
  let Hs := fun j y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B j y)
  let Gs := fun j (y : PParabolic.Space n × ℝ) => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => G z i) (y.1,t)) y.2
  let FV := fun y => PParabolic.HilbertVec.ofVec (fun i => F i y)
  have hFVfull : MemLp FV p.dual.q μfull := MemLp.of_eval_piLp hF
  have hAc := hA.mono_measure hμ
  have hRc := hR.mono_measure hμ
  have hFVc := hFVfull.mono_measure hμ
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hθtop : MemLp (fun y : PParabolic.Space n × ℝ => θ y.2) ∞ μ := by
    apply MemLp.of_bound (hθ.comp continuous_snd).aestronglyMeasurable 1
    filter_upwards [] with y
    change ‖θ y.2‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (hθ01 y.2).1]
    exact (hθ01 y.2).2
  have hHdual : MemLp H p.dual.q μ := by
    apply MemLp.of_bound hE.value_memLp.aestronglyMeasurable k
    filter_upwards [] with y
    rw [Real.norm_eq_abs,abs_of_nonneg (hH y).1]
    exact (hH y).2
  have hHsdual (j : ℕ) : MemLp (Hs j) p.dual.q μ := by
    have hB := (backward_average_hasEnergy hb hE (hs j)).value_memLp
    apply MemLp.of_bound ((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz k).continuous.comp_aestronglyMeasurable hB.aestronglyMeasurable) k
    filter_upwards [] with y
    change ‖min k (max (B j y) 0)‖ ≤ k
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min hk.le (le_max_right _ _))]
    exact min_le_left _ _
  obtain ⟨_,_,_hval,hdual,_hgrad,hRlim,hFlim⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.Testing.capped_profile_auxiliary_smoothing_pairings hb hE k hk
      (Eventually.of_forall hH) θ hθ hθ01 hs hst R hRc FV hFVc
  have hθdual : Tendsto (fun j => eLpNorm
      (fun y => θ y.2*Hs j y-θ y.2*H y) p.dual.q μ) atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hdual (C := 1)
    intro j
    filter_upwards [] with y
    rw [show θ y.2*Hs j y-θ y.2*H y = θ y.2*(Hs j y-H y) by ring,norm_mul]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.norm_eq_abs,abs_of_nonneg (hθ01 y.2).1] using (hθ01 y.2).2)
      (norm_nonneg _)
    exact fun j => (hθtop.aestronglyMeasurable.mul (hHsdual j).aestronglyMeasurable).sub
      (hθtop.aestronglyMeasurable.mul hHdual.aestronglyMeasurable)
  have hTlim := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed (r := p.q) (s := p.dual.q) hAc
    (hθtop.fun_mul (p := ∞) (q := p.dual.q) (r := p.dual.q) hHdual)
    (fun j => hθtop.fun_mul (p := ∞) (q := p.dual.q) (r := p.dual.q) (hHsdual j)) hθdual
  have hTint : Integrable (fun y => A y*(θ y.2*H y)) μ := by
    let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
    exact hAc.integrable_mul
      (hθtop.fun_mul (p := ∞) (q := p.dual.q) (r := p.dual.q) hHdual)
  have hRint : Integrable (fun y => R y*(θ y.2*H y)) μ := by
    let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    exact hRc.integrable_mul
      (hθtop.fun_mul (p := ∞) (q := p.q) (r := p.q) hE.value_memLp)
  have hFint : Integrable (fun y => inner ℝ (FV y) (θ y.2 • G y)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hFVc (hθtop.smul hE.gradient_memLp)
  have hnonpos : (∫ y, A y*(θ y.2*H y) ∂μ)+
      (∫ y, inner ℝ (FV y) (θ y.2 • G y) ∂μ)-
      (∫ y, R y*(θ y.2*H y) ∂μ) = 0 := by
    apply tendsto_residual_sum_eq_zero (l := atTop)
      (T := fun j => ∫ y, A y*(θ y.2*Hs j y) ∂μ)
      (F := fun j => ∫ y, inner ℝ (FV y) (θ y.2 • Gs j y) ∂μ)
      (R := fun j => ∫ y, R y*(θ y.2*Hs j y) ∂μ) ?_ hTlim hFlim hRlim
    filter_upwards [hst.eventually (eventually_lt_nhds hε)] with j hjsmall
    have hj := hfinite (s j) (hs j) hjsmall
    dsimp only at hj
    have hmask := auxiliary_cap_gradient_eq ho hb hE hk.le hH (hs j)
    have heqMask : (∫ y, A y*(θ y.2*Hs j y)+
        inner ℝ (FV y) (θ y.2 • Gs j y)-R y*(θ y.2*Hs j y) ∂μ) =
      ∫ y, A y*(θ y.2*Hs j y)+
        (∑ i, F i y*(θ y.2 • (if 0 < max (B j y) 0 ∧ max (B j y) 0 ≤ k
          then Gs j y else 0)) i)-R y*(θ y.2*Hs j y) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hmask] with y hy
      rw [hy,← coordinate_sum_eq_inner]
    have hsumint (j : ℕ) : Integrable
        (fun y => inner ℝ (FV y) (θ y.2 • Gs j y)) μ := by
      have hGs := (backward_average_hasEnergy hb hE (hs j)).gradient_memLp
      exact PParabolic.Analysis.Internal.integrable_dual_inner p hFVc (hθtop.smul hGs)
    have hTi : Integrable (fun y => A y*(θ y.2*Hs j y)) μ := by
      let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
      exact hAc.integrable_mul
        (hθtop.fun_mul (p := ∞) (q := p.dual.q) (r := p.dual.q) (hHsdual j))
    have hRi : Integrable (fun y => R y*(θ y.2*Hs j y)) μ := by
      exact (hj.2.2.1).mono_measure hμ
    rw [← integral_add (f := fun y => A y*(θ y.2*Hs j y))
      (g := fun y => inner ℝ (FV y) (θ y.2 • Gs j y)) hTi (hsumint j),
      ← integral_sub (f := fun y => A y*(θ y.2*Hs j y)+
        inner ℝ (FV y) (θ y.2 • Gs j y))
        (g := fun y => R y*(θ y.2*Hs j y)) (hTi.add (hsumint j)) hRi]
    rw [heqMask]
    rw [integral_cylinder_eq_full_of_time_support _ (by
      intro y hy
      have h0 : θ y.2 = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hy (hsθ ht))
      simp only [h0,zero_mul,zero_smul,PiLp.zero_apply,mul_zero,Finset.sum_const_zero,
        add_zero,sub_zero])]
    exact hj.2.2.2
  change (∫ y, A y*(θ y.2*H y)+inner ℝ (FV y) (θ y.2 • G y)-
    R y*(θ y.2*H y) ∂μ) = 0
  rw [integral_sub (f := fun y => A y*(θ y.2*H y)+inner ℝ (FV y) (θ y.2 • G y))
    (g := fun y => R y*(θ y.2*H y)) (hTint.add hFint) hRint,
    integral_add (f := fun y => A y*(θ y.2*H y))
      (g := fun y => inner ℝ (FV y) (θ y.2 • G y)) hTint hFint]
  exact hnonpos

private theorem ae_memLp_time_sections
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {Q : PParabolic.Space n × ℝ → ℝ}
    (hQ : MemLp Q p.q ((volume.restrict D).prod volume)) :
    ∀ᵐ x ∂volume.restrict D, MemLp (fun t => Q (x,t)) p.q volume := by
  have hpow := hQ.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  filter_upwards [hQ.aestronglyMeasurable.prodMk_left,hpow.prod_right_ae] with x hsm hi
  have hm : MemLp (fun t => ‖Q (x,t)‖^p.q.toReal) 1 volume :=
    memLp_one_iff_integrable.mpr hi
  have hm' : MemLp (fun t => ‖Q (x,t)‖^p.q.toReal) (p.q/p.q) volume := by
    simpa only [ENNReal.div_self p.q_ne_zero p.q_lt_top.ne] using hm
  exact (memLp_norm_rpow_iff hsm p.q_ne_zero p.q_lt_top.ne).mp hm'

private theorem backward_quotient_primitive_pairing
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T k h : ℝ}
    (hb : Bornology.IsBounded D) (hbt : b < T) (hk : 0 ≤ k) (hh : 0 < h)
    (Q : PParabolic.Space n × ℝ → ℝ) (hQ : MemLp Q p.q ((volume.restrict D).prod volume))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo b T) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
    let B := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => Q (y.1,t)) y.2
    let A := fun y => h⁻¹*(Q y-Q (y.1,y.2-h))
    Integrable (fun y => A y*(θ y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B y))) μ ∧
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (B y)*deriv θ y.2) μ ∧
    (∫ y, A y*(θ y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B y)) ∂μ) =
      -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (B y)*deriv θ y.2 ∂μ) := by
  dsimp only
  let μx : Measure (PParabolic.Space n) := volume.restrict D
  let ν : Measure ℝ := volume.restrict (Ioo b T)
  let μ := μx.prod ν
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstance
  have hμ : μ ≤ μx.prod volume := Measure.prod_mono le_rfl Measure.restrict_le_self
  let B := fun y : PParabolic.Space n × ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => Q (y.1,t)) y.2
  let A := fun y : PParabolic.Space n × ℝ => h⁻¹*(Q y-Q (y.1,y.2-h))
  let P := fun y : PParabolic.Space n × ℝ => A y*(θ y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B y))
  let E := fun y : PParabolic.Space n × ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (B y)*deriv θ y.2
  have hB : MemLp B p.q μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage μx p hQ hh).mono_measure hμ
  have hθtop : MemLp (fun y : PParabolic.Space n × ℝ => θ y.2) ∞ μ :=
    (hθ.continuous.memLp_of_hasCompactSupport hcθ : MemLp θ ∞ ν).comp_snd μx
  have hdθtop : MemLp (fun y : PParabolic.Space n × ℝ => deriv θ y.2) ∞ μ :=
    ((hθ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcθ.deriv :
      MemLp (deriv θ) ∞ ν).comp_snd μx
  have hcap : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B y)) p.dual.q μ := by
    apply MemLp.of_bound ((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz k).continuous.comp_aestronglyMeasurable hB.aestronglyMeasurable) k
    filter_upwards [] with y
    rw [Real.norm_eq_abs,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,abs_of_nonneg (le_min hk (le_max_right _ _))]
    exact min_le_left _ _
  have hA : MemLp A p.q μ := by
    have hshift := hQ.comp_measurePreserving (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving μx (-h))
    exact ((hQ.sub hshift).const_smul h⁻¹).mono_measure hμ
  have hPi : Integrable P μ := by
    let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
    exact hA.integrable_mul
      (hθtop.fun_mul (p := ∞) (q := p.dual.q) (r := p.dual.q) hcap)
  have hEi : Integrable E μ := by
    have hE0 := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_cappedPositiveEnergy p hB.neg 0 k hk
    have hE0' : Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (B y)) μ := by
      simpa only [Pi.neg_apply,sub_neg_eq_add,zero_add] using hE0
    apply (hE0'.smul_of_top_right hdθtop).congr
    exact Eventually.of_forall fun _ => mul_comm _ _
  have hθb : θ b = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (hsθ ht).1.false)
  have hθT : θ T = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (hsθ ht).2.false)
  have heq : ∀ᵐ x ∂μx, (∫ t in Ioo b T, P (x,t)) = -(∫ t in Ioo b T, E (x,t)) := by
    filter_upwards [ae_memLp_time_sections p hQ] with x hx
    have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.integral_backward_capped_time p hx θ hθ k b T h hh
    rw [hθb,hθT,mul_zero,mul_zero,sub_self,zero_sub] at he
    have halg (t : ℝ) : P (x,t) = h⁻¹*(Q (x,t)-Q (x,t-h))*
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun s => Q (x,s)) t)*θ t := by
      dsimp only [P,A,B]
      ring
    simp_rw [halg]
    simpa only [intervalIntegral.integral_of_le hbt.le,← restrict_Ioo_eq_restrict_Ioc,E,B] using he
  refine ⟨hPi,hEi,?_⟩
  change (∫ y, P y ∂μ) = -(∫ y, E y ∂μ)
  rw [integral_prod _ hPi,integral_prod _ hEi,← integral_neg]
  exact integral_congr_ae heq

private theorem backward_averages_tendsto
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {b T : ℝ}
    {f : PParabolic.Space n × ℝ → ℝ} (hf : MemLp f p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T f (y.1,t)) y.2-f y)
      p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) atTop (𝓝 0) := by
  let μx : Measure (PParabolic.Space n) := volume.restrict D
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let μfull := μx.prod (volume : Measure ℝ)
  let ext := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T f
  have hfext : MemLp ext p.q μfull := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp f hf
  let ρ : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun y => (y.1,-y.2)
  have hρ : MeasurePreserving ρ μfull μfull :=
    (MeasurePreserving.id μx).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
  let fr := fun y : PParabolic.Space n × ℝ => ext (ρ y)
  have hfr : MemLp fr p.q μfull := hfext.comp_measurePreserving hρ
  have ht := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_average_sub μx p hfr hs hst
  have heq (j : ℕ) : eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
      (fun t => ext (y.1,t)) y.2-ext y) p.q μfull =
      eLpNorm (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => fr (y.1,t)) y.2-fr y) p.q μfull := by
    have hpoint : (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j) (fun t => ext (y.1,t)) y.2-ext y) =
        (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => fr (y.1,t)) y.2-fr y) ∘ ρ := by
      funext y
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_reflected]
      simp only [fr,ρ,Function.comp_apply,neg_neg,Prod.mk.eta]
    rw [hpoint]
    exact eLpNorm_comp_measurePreserving
      (((PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage μx p hfr (hs j)).sub hfr).aestronglyMeasurable) hρ
  have hfull : Tendsto (fun j => eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
      (fun t => ext (y.1,t)) y.2-ext y) p.q μfull) atTop (𝓝 0) := by
    simpa only [heq] using ht
  have hμ : μ ≤ μfull := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hext : ext =ᵐ[μ] f := by
    have htmem : ∀ᵐ y ∂μ, y.2 ∈ Ioo b T :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_snd)).2
        (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioo)
    filter_upwards [htmem] with y hy
    simpa only [ext,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension] using
      indicator_of_mem (s := univ ×ˢ Ioo b T) ⟨mem_univ _,hy⟩ f
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfull (fun _ => zero_le)
  intro j
  calc
    _ = eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j) (fun t => ext (y.1,t)) y.2-ext y) p.q μ := by
      apply eLpNorm_congr_ae
      filter_upwards [hext] with y hy
      rw [hy]
    _ ≤ _ := eLpNorm_mono_measure _ hμ

private theorem capped_backward_averages_tendsto
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T k : ℝ}
    {Q : PParabolic.Space n × ℝ → ℝ} {GQ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Q GQ)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
    let B := fun j y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Q (y.1,t)) y.2
    let GB := fun j y => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GQ z i) (y.1,t)) y.2
    Tendsto (fun j => eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B j y)-
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Q y)) p.q μ) atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fun y =>
      (if 0 < B j y ∧ B j y < k then GB j y else 0)-
      (if 0 < Q y ∧ Q y < k then GQ y else 0)) p.q μ) atTop (𝓝 0) := by
  dsimp only
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let B := fun (j : ℕ) (y : PParabolic.Space n × ℝ) => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Q (y.1,t)) y.2
  let GB := fun j (y : PParabolic.Space n × ℝ) => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GQ z i) (y.1,t)) y.2
  have hval := backward_averages_tendsto p hE.value_memLp hs hst
  have hAv (j : ℕ) := backward_average_hasEnergy hb hE (hs j)
  have hgrad : Tendsto (fun j => eLpNorm (fun y => GB j y-GQ y) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
      (fun j => ((hAv j).gradient_memLp.sub hE.gradient_memLp).aestronglyMeasurable)
    intro i
    exact backward_averages_tendsto p (hE.gradient_memLp.eval_piLp i) hs hst
  constructor
  · apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hval (C := 1)
    intro j
    filter_upwards [] with y
    have hLip := (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz k).dist_le_mul (B j y) (Q y)
    simpa only [NNReal.coe_one,one_mul,Real.dist_eq,Real.norm_eq_abs] using hLip
    let hcap := (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz k).continuous
    exact fun j => (hcap.comp_aestronglyMeasurable (hAv j).value_memLp.aestronglyMeasurable).sub
      (hcap.comp_aestronglyMeasurable hE.value_memLp.aestronglyMeasurable)
  · apply PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_band_gradient p hE.value_memLp.aestronglyMeasurable hE.gradient_memLp 0 k ?_
      (fun j => (hAv j).value_memLp.aestronglyMeasurable) (fun j => (hAv j).gradient_memLp.aestronglyMeasurable) hval hgrad
    filter_upwards [(PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_zero_on_level (hE := hE) ho hb 0),(PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_zero_on_level (hE := hE) ho hb k)]
      with y hy0 hyk hy
    exact hy.elim hy0 hyk

private theorem capped_positive_hasEnergy
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T k : ℝ}
    {Q : PParabolic.Space n × ℝ → ℝ} {GQ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Q GQ)
    (hk : 0 < k) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Q y))
      (fun y => if 0 < Q y ∧ Q y < k then GQ y else 0) := by
  have hc := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower (h := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := hE))) ho hb 0 k hk)
  have hcond (y : PParabolic.Space n × ℝ) :
      (0-k < -Q y ∧ -Q y < 0) ↔ 0 < Q y ∧ Q y < k := by
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  simpa only [Pi.neg_apply,sub_neg_eq_add,zero_add,neg_neg,hcond] using hc

private theorem capped_raw_distribution_of_fixed_residual
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T k : ℝ}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hbt : b < T) (hk : 0 < k)
    (Q : PParabolic.Space n × ℝ → ℝ) (GQ F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (R : PParabolic.Space n × ℝ → ℝ) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Q GQ)
    (hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hR : MemLp R p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hfinite : ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo b T → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ h : ℝ, 0 < h → h < ε →
      ∃ εδ : ℝ, 0 < εδ ∧ ∀ δ : ℝ, 0 < δ → δ < εδ →
      let μ := (volume.restrict D).prod (volume : Measure ℝ)
      let Q0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Q
      let F0 := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => F y i)
      let R0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R
      let B := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => Q0 (y.1,t)) y.2
      let GB := fun y => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GQ z i) (y.1,t)) y.2
      let H := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B y)
      let GH := fun y => if 0 < B y ∧ B y < k then GB y else 0
      let C := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t)) y.2
      let GC := fun y => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GH z i) (y.1,t)) y.2
      let f := fun y => θ y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (C y)
      let G := fun y => θ y.2 •
        (if 0 < max (C y) 0 ∧ max (C y) 0 ≤ k then GC y else 0)
      Integrable (fun y => h⁻¹*(Q0 y-Q0 (y.1,y.2-h))*f y) μ ∧
      (∀ i, Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F0 i (y.1,t)) y.2*G y i) μ) ∧
      Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R0 (y.1,t)) y.2*f y) μ ∧
      (∫ y, h⁻¹*(Q0 y-Q0 (y.1,y.2-h))*f y+
        (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F0 i (y.1,t)) y.2*G y i)-
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R0 (y.1,t)) y.2*f y ∂μ) = 0) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
    let H := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Q y)
    let GH := fun y => if 0 < Q y ∧ Q y < k then GQ y else 0
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (Q y)) μ ∧
    Integrable (fun y => inner ℝ (F y) (GH y)) μ ∧
    Integrable (fun y => R y*H y) μ ∧
    ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo b T → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      (∫ y, inner ℝ (F y) (θ y.2 • GH y) ∂μ) =
        (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (Q y)*deriv θ y.2 ∂μ)+
          ∫ y, R y*(θ y.2*H y) ∂μ := by
  dsimp only
  let μx : Measure (PParabolic.Space n) := volume.restrict D
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let μfull := μx.prod (volume : Measure ℝ)
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T))))
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hμ : μ ≤ μfull := Measure.prod_mono le_rfl Measure.restrict_le_self
  let Q0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Q
  let F0 := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => F y i)
  let R0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R
  let H := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Q y)
  let GH := fun y => if 0 < Q y ∧ Q y < k then GQ y else 0
  have hHE := capped_positive_hasEnergy ho hb hE hk
  have hEm : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (Q y)) p.q μ := by
    simpa only [Pi.neg_apply,sub_neg_eq_add,zero_add] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_cappedPositiveEnergy hE.value_memLp.neg 0 k hk.le
  refine ⟨hEm.integrable p.q_one_lt.le,PParabolic.Analysis.Internal.integrable_dual_inner p hF hHE.gradient_memLp,
    hR.integrable_mul hHE.value_memLp,?_⟩
  intro θ hθ hcθ hsθ hθ01
  obtain ⟨ε,hε,hfixed⟩ := hfinite θ hθ hcθ hsθ hθ01
  let s : ℕ → ℝ := fun j => 1/((j:ℝ)+1)
  have hs (j : ℕ) : 0 < s j := by dsimp only [s]; positivity
  have hst : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let B := fun (j : ℕ) (y : PParabolic.Space n × ℝ) => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
    (fun t => Q0 (y.1,t)) y.2
  let GB := fun (j : ℕ) (y : PParabolic.Space n × ℝ) => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GQ z i) (y.1,t)) y.2
  let Hs := fun j y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B j y)
  let GHs := fun j y => if 0 < B j y ∧ B j y < k then GB j y else 0
  let Fs := fun (j : ℕ) (y : PParabolic.Space n × ℝ) => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
    (fun t => F0 i (y.1,t)) y.2
  let Rs := fun (j : ℕ) (y : PParabolic.Space n × ℝ) => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
    (fun t => R0 (y.1,t)) y.2
  let As := fun (j : ℕ) (y : PParabolic.Space n × ℝ) => (s j)⁻¹*(Q0 y-Q0 (y.1,y.2-s j))
  have hQ0 : MemLp Q0 p.q μfull := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp Q hE.value_memLp
  have hF0 (i : Fin n) : MemLp (F0 i) p.dual.q μfull :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hF.eval_piLp i)
  have hR0 : MemLp R0 p.dual.q μfull := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp R hR
  have hAs (j : ℕ) : MemLp (As j) p.q μfull :=
    (hQ0.sub (hQ0.comp_measurePreserving
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving μx (-s j)))).const_smul (s j)⁻¹
  have hFsfull (j : ℕ) : MemLp (Fs j) p.dual.q μfull := by
    apply MemLp.of_eval_piLp
    intro i
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage μx p.dual (hF0 i) (hs j)
  have hRsfull (j : ℕ) : MemLp (Rs j) p.dual.q μfull :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage μx p.dual hR0 (hs j)
  have hAv (j : ℕ) := backward_average_hasEnergy hb hE (hs j)
  have hHEs (j : ℕ) := capped_positive_hasEnergy ho hb (hAv j) hk
  have hcapconv := capped_backward_averages_tendsto ho hb hE hs hst (k := k)
  have hval := backward_averages_tendsto p hE.value_memLp hs hst
  have hFconv : Tendsto (fun j => eLpNorm (fun y => Fs j y-F y) p.dual.q μ) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p.dual
      (fun j => (((hFsfull j).mono_measure hμ).sub hF).aestronglyMeasurable)
    intro i
    exact backward_averages_tendsto p.dual (hF.eval_piLp i) hs hst
  have hRconv := backward_averages_tendsto p.dual hR hs hst
  have hθtop : MemLp (fun y : PParabolic.Space n × ℝ => θ y.2) ∞ μ :=
    (hθ.continuous.memLp_of_hasCompactSupport hcθ :
      MemLp θ ∞ (volume.restrict (Ioo b T))).comp_snd μx
  have hdθ : MemLp (fun y : PParabolic.Space n × ℝ => deriv θ y.2) p.dual.q μ :=
    ((hθ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcθ.deriv :
      MemLp (deriv θ) p.dual.q (volume.restrict (Ioo b T))).comp_snd μx
  have hθval : Tendsto (fun j => eLpNorm (fun y => θ y.2*Hs j y-θ y.2*H y) p.q μ)
      atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hcapconv.1 (C := 1)
    intro j
    filter_upwards [] with y
    rw [show θ y.2*Hs j y-θ y.2*H y = θ y.2*(Hs j y-H y) by ring,norm_mul]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.norm_eq_abs,abs_of_nonneg (hθ01 y.2).1] using (hθ01 y.2).2)
      (norm_nonneg _)
    exact fun j => (hθtop.aestronglyMeasurable.mul (hHEs j).value_memLp.aestronglyMeasurable).sub
      (hθtop.aestronglyMeasurable.mul hHE.value_memLp.aestronglyMeasurable)
  have hθgrad : Tendsto (fun j => eLpNorm (fun y => θ y.2 • GHs j y-θ y.2 • GH y) p.q μ)
      atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hcapconv.2 (C := 1)
    intro j
    filter_upwards [] with y
    rw [← smul_sub,norm_smul]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.norm_eq_abs,abs_of_nonneg (hθ01 y.2).1] using (hθ01 y.2).2)
      (norm_nonneg _)
    exact fun j => (hθtop.aestronglyMeasurable.smul (hHEs j).gradient_memLp.aestronglyMeasurable).sub
      (hθtop.aestronglyMeasurable.smul hHE.gradient_memLp.aestronglyMeasurable)
  have hFlim := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_strong_pair p hF
    (hθtop.smul hHE.gradient_memLp)
    (fun j => (hFsfull j).mono_measure hμ)
    (fun j => hθtop.smul (hHEs j).gradient_memLp) hFconv hθgrad
  have hRlim := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_integral_reaction_pairing p hR
    (hθtop.fun_mul hHE.value_memLp)
    (fun j => (hRsfull j).mono_measure hμ)
    (fun j => hθtop.fun_mul (hHEs j).value_memLp) hRconv hθval
  have hEsm (j : ℕ) : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (B j y)) p.q μ := by
    simpa only [Pi.neg_apply,sub_neg_eq_add,zero_add] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_cappedPositiveEnergy (hAv j).value_memLp.neg 0 k hk.le
  have hEconv : Tendsto (fun j => eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (B j y)-
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (Q y)) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hval (C := k)
    intro j
    filter_upwards [] with y
    have hl := (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_lipschitz hk.le).dist_le_mul (B j y) (Q y)
    change dist (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (B j y)) (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (Q y)) ≤
      k*dist (B j y) (Q y) at hl
    simpa only [Real.dist_eq,Real.norm_eq_abs] using hl
    exact fun j => ((hEsm j).sub hEm).aestronglyMeasurable
  have hTlim := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed hdθ hEm hEsm hEconv
  have hTlim' : Tendsto (fun j => -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (B j y)*deriv θ y.2 ∂μ))
      atTop (𝓝 (-(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (Q y)*deriv θ y.2 ∂μ))) := by
    simpa only [mul_comm] using hTlim.neg
  have hnonpos : -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (Q y)*deriv θ y.2 ∂μ)+
      (∫ y, inner ℝ (F y) (θ y.2 • GH y) ∂μ)-
      (∫ y, R y*(θ y.2*H y) ∂μ) = 0 := by
    apply tendsto_residual_sum_eq_zero (l := atTop)
      (T := fun j => -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (B j y)*deriv θ y.2 ∂μ))
      (F := fun j => ∫ y, inner ℝ (Fs j y) (θ y.2 • GHs j y) ∂μ)
      (R := fun j => ∫ y, Rs j y*(θ y.2*Hs j y) ∂μ) ?_ hTlim' hFlim hRlim
    filter_upwards [hst.eventually (eventually_lt_nhds hε)] with j hj
    have hpoint (y : PParabolic.Space n × ℝ) : 0 ≤ Hs j y ∧ Hs j y ≤ k :=
      ⟨le_min hk.le (le_max_right _ _),min_le_left _ _⟩
    obtain ⟨εδ,hεδ,hfixedh⟩ := hfixed (s j) (hs j) hj
    have haux := auxiliary_residual_limit ho hb (hHEs j) hk hpoint θ hθ.continuous
      hθ01 hsθ (As j) (fun i y => Fs j y i) (Rs j) (hAs j)
      (fun i => (hFsfull j).eval_piLp i) (hRsfull j) εδ hεδ hfixedh
    have ht := backward_quotient_primitive_pairing hb hbt hk.le (hs j) Q0 hQ0 θ hθ hcθ hsθ
    have hFi : Integrable (fun y => inner ℝ (Fs j y) (θ y.2 • GHs j y)) μ :=
      PParabolic.Analysis.Internal.integrable_dual_inner p ((hFsfull j).mono_measure hμ) (hθtop.smul (hHEs j).gradient_memLp)
    have hRi : Integrable (fun y => Rs j y*(θ y.2*Hs j y)) μ :=
      ((hRsfull j).mono_measure hμ).integrable_mul
        (hθtop.fun_mul (p := ∞) (q := p.q) (r := p.q) (hHEs j).value_memLp)
    have hAsi : Integrable (fun y => As j y*(θ y.2*Hs j y)) μ := ht.1
    have haux' : (∫ y, As j y*(θ y.2*Hs j y)+
        inner ℝ (Fs j y) (θ y.2 • GHs j y)-Rs j y*(θ y.2*Hs j y) ∂μ) = 0 := by
      have hv (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec.ofVec (fun i => Fs j y i) = Fs j y := by
        apply PiLp.ext
        intro i
        rfl
      simpa only [hv] using haux
    rw [integral_sub (f := fun y => As j y*(θ y.2*Hs j y)+
        inner ℝ (Fs j y) (θ y.2 • GHs j y))
      (g := fun y => Rs j y*(θ y.2*Hs j y)) (hAsi.add hFi) hRi,
      integral_add (f := fun y => As j y*(θ y.2*Hs j y))
        (g := fun y => inner ℝ (Fs j y) (θ y.2 • GHs j y)) hAsi hFi] at haux'
    rw [ht.2.2] at haux'
    exact haux'
  linarith only [hnonpos]

/-- The original mixed equation, with zero trace only for its difference,
gives the bounded-domain cap distribution after both averaging widths vanish. -/
theorem _root_.PParabolic.Boundary.Internal.LocalEnergy.Weak.AveragedResidual.original_bounded_mixed_cap_distribution
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {b T : ℝ} (hbt : b < T)
    (V : PParabolic.Space n × ℝ → ℝ) (K F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (H : PParabolic.Space n × ℝ → ℝ)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V K)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.toFun ∧
      (fun x i => K (x,t) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.grad)
    (hpositive : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y)
    (hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hH : MemLp H p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, -V y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, H y*ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (k : ℝ) (hk : 0 < k) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
    let C := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (V y)
    let G := fun y => if 0 < V y ∧ V y < k then K y else 0
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (V y)) μ ∧
    Integrable (fun y => inner ℝ (F y) (G y)) μ ∧
    Integrable (fun y => H y*C y) μ ∧
    ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo b T → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      (∫ y, inner ℝ (F y) (θ y.2 • G y) ∂μ) =
        (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (V y)*deriv θ y.2 ∂μ)+
          ∫ y, H y*(θ y.2*C y) ∂μ := by
  apply Wiener.LocalEnergy.Weak.AveragedResidual.capped_raw_distribution_of_fixed_residual ho hb hbt hk V K F H hE hF hH
  intro θ hθ hcθ hsθ hθ01
  let mid : ℝ := b+(T-b)/2
  let Ktime : Set ℝ := tsupport θ ∪ {mid}
  have hmidb : b < mid := by dsimp [mid]; linarith
  have hmidT : mid < T := by dsimp [mid]; linarith
  have hKcompact : IsCompact Ktime := by
    dsimp only [Ktime]
    exact hcθ.union isCompact_singleton
  have hmidK : mid ∈ Ktime := by dsimp [Ktime]; simp
  obtain ⟨x0,hmin⟩ := hKcompact.exists_isLeast ⟨mid,hmidK⟩
  obtain ⟨x1,hmax⟩ := hKcompact.exists_isGreatest ⟨mid,hmidK⟩
  have hx0 : x0 ∈ Ktime := hmin.1
  have hx1 : x1 ∈ Ktime := hmax.1
  have hbx0 : b < x0 := by
    rcases hx0 with hx0 | hx0
    · exact (hsθ hx0).1
    · have : x0 = mid := by simpa using hx0
      rw [this]
      exact hmidb
  have hx1T : x1 < T := by
    rcases hx1 with hx1 | hx1
    · exact (hsθ hx1).2
    · have : x1 = mid := by simpa using hx1
      rw [this]
      exact hmidT
  have hx0x1 : x0 ≤ x1 := hmin.2 hx1
  let a : ℝ := (b+x0)/2
  let c : ℝ := (x1+T)/2
  have hba : b < a := by dsimp [a]; linarith
  have hac : a < c := by dsimp [a,c]; linarith
  have hcT : c < T := by dsimp [c]; linarith
  have hsη : tsupport θ ⊆ Icc a c := by
    intro t ht
    have hx0t : x0 ≤ t := hmin.2 (Or.inl ht)
    have htx1 : t ≤ x1 := hmax.2 (Or.inl ht)
    constructor <;> dsimp [a,c] <;> linarith
  let ε : ℝ := (a-b)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  refine ⟨ε,hε,?_⟩
  intro h hh hsmall
  have houter : b+2*h < a := by dsimp [ε] at hsmall; linarith
  let εδ : ℝ := a-(b+2*h)
  have hεδ : 0 < εδ := by dsimp [εδ]; linarith
  refine ⟨εδ,hεδ,?_⟩
  intro δ hδ hsmallδ
  have haux : δ < a-(b+2*h) := by dsimp [εδ] at hsmallδ; exact hsmallδ
  have hfixed := Wiener.Necessity.original_bounded_mixed_shifted_auxiliary_residual
    (hn := hn) (p := p) ho hb V K F H hE htrace hpositive hF hH hequation
    hh hk hδ houter haux hac hcT θ hθ hcθ hθ01 hsη
  obtain ⟨h1,h2,h3,h4⟩ := hfixed
  exact ⟨by simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_assoc,max_self] using h1,
    by simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_assoc,max_self] using h2,
    by simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_assoc,max_self] using h3,
    by simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_assoc,max_self] using h4⟩

end Wiener.LocalEnergy.Weak.AveragedResidual
end


public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff CompactlySupported BoundedContinuousFunction
open Wiener.Evolution Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Weak.AveragedResidual

namespace Wiener.Necessity

/-- The original bounded-domain mixed equation constructs its literal
continuous capped primitive and its scalar balance. -/
private theorem original_bounded_mixed_cap_balance
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {b T : ℝ} (hbt : b < T)
    (V : PParabolic.Space n × ℝ → ℝ) (K F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (H : PParabolic.Space n × ℝ → ℝ)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V K)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.toFun ∧
      (fun x i => K (x,t) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.grad)
    (hpositive : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y)
    (hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hH : MemLp H p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, -V y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, H y*ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (k : ℝ) (hk : 0 < k) :
    let U := PParabolic.spaceTimeCylinder D b T
    let W := U.indicator V
    let J := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (W y)
    let E := U.indicator (fun y => inner ℝ (F y)
      (if 0 < V y ∧ V y < k then K y else 0))
    let B := U.indicator (fun y => H y*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (V y))
    ∃ P : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, J (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
        (fun t => P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ (L : ℝ →L[ℝ] ℝ) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (∫ x, J (x,t.val))*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L ((∫ x, B (x,t.val))-(∫ x, E (x,t.val)))*φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        P t-P s = ∫ τ, ((∫ x, B (x,τ.val))-(∫ x, E (x,τ.val)))
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let U := PParabolic.spaceTimeCylinder D b T
  let W := U.indicator V
  let J := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (W y)
  let E := U.indicator (fun y => inner ℝ (F y)
    (if 0 < V y ∧ V y < k then K y else 0))
  let B := U.indicator (fun y => H y*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (V y))
  have hU : MeasurableSet U := ho.measurableSet.prod measurableSet_Ioo
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict U := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,U,PParabolic.spaceTimeCylinder,Measure.volume_eq_prod,← Measure.prod_restrict]
  have hdist := PParabolic.Boundary.Internal.LocalEnergy.Weak.AveragedResidual.original_bounded_mixed_cap_distribution hn p D ho hb hbt
    V K F H hE htrace hpositive hF hH hequation k hk
  have hJid : J = U.indicator (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (V y)) := by
    funext y
    by_cases hy : y ∈ U
    · simp [J,W,hy]
    · simp [J,W,hy,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_zero_of_nonpos hk.le (le_refl 0)]
  have hJ : Integrable J volume := by
    rw [hJid,integrable_indicator_iff hU]
    change Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (V y)) (volume.restrict U)
    rw [← hμ]
    exact hdist.1
  have hEc : Integrable (fun y => inner ℝ (F y)
      (if 0 < V y ∧ V y < k then K y else 0)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := hdist.2.1
  have hEint : Integrable E volume := by
    dsimp only [E]
    rw [integrable_indicator_iff hU]
    change Integrable (fun y => inner ℝ (F y)
      (if 0 < V y ∧ V y < k then K y else 0)) (volume.restrict U)
    rw [← hμ]
    exact hEc
  have hBc : Integrable (fun y => H y*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (V y))
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := hdist.2.2.1
  have hBint : Integrable B volume := by
    dsimp only [B]
    rw [integrable_indicator_iff hU]
    change Integrable (fun y => H y*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (V y)) (volume.restrict U)
    rw [← hμ]
    exact hBc
  have hJtest (θ : ℝ → ℝ) :
      (∫ y, J y*deriv θ y.2) =
        ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (V y)*deriv θ y.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    have he : (fun y => J y*deriv θ y.2) =
        U.indicator (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (V y)*deriv θ y.2) := by
      funext y
      by_cases hy : y ∈ U <;> simp [hJid,hy]
    rw [he,integral_indicator hU,← hμ]
  have hEtest (θ : ℝ → ℝ) :
      (∫ y, E y*θ y.2) =
        ∫ y, inner ℝ (F y) (θ y.2 •
          (if 0 < V y ∧ V y < k then K y else 0)) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    have he : (fun y => E y*θ y.2) = U.indicator
        (fun y => inner ℝ (F y) (θ y.2 •
          (if 0 < V y ∧ V y < k then K y else 0))) := by
      funext y
      by_cases hy : y ∈ U
      · simp only [E,indicator_of_mem hy,inner_smul_right]
        ring
      · simp [E,hy]
    rw [he,integral_indicator hU,← hμ]
  have hBtest (θ : ℝ → ℝ) :
      (∫ y, B y*θ y.2) =
        ∫ y, H y*(θ y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (V y)) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    have he : (fun y => B y*θ y.2) = U.indicator
        (fun y => H y*(θ y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (V y))) := by
      funext y
      by_cases hy : y ∈ U
      · simp only [B,indicator_of_mem hy]
        ring
      · simp [B,hy]
    rw [he,integral_indicator hU,← hμ]
  have hcap0 (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) (hcθ : HasCompactSupport θ)
      (hsθ : tsupport θ ⊆ Ioo b T) (hθ01 : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1) :
      -(∫ y, J y*deriv θ y.2)+(∫ y, E y*θ y.2) = ∫ y, B y*θ y.2 := by
    rw [hJtest,hEtest,hBtest]
    have h := hdist.2.2.2 θ hθ hcθ hsθ hθ01
    linarith only [h]
  have hcap : ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo b T → (∀ t, 0 ≤ η t) →
      -(∫ y, J y*deriv η y.2)+(∫ y, E y*η y.2) = ∫ y, B y*η y.2 := by
    intro η hη hcη hsη hη0
    let ηB : ℝ →ᵇ ℝ := (⟨⟨η,hη.continuous⟩,hcη⟩ : C_c(ℝ,ℝ)).toBoundedContinuousFunction
    let C : ℝ := ‖ηB‖+1
    have hC : 0 < C := by dsimp [C]; positivity
    let θ : ℝ → ℝ := fun t => C⁻¹*η t
    have hθ : ContDiff ℝ 1 θ := by
      have hη1 : ContDiff ℝ 1 η := hη.of_le (by simp)
      simpa only [θ] using (contDiff_const.mul hη1)
    have hcθ : HasCompactSupport θ := by
      change HasCompactSupport ((fun _ : ℝ => C⁻¹) * η)
      exact hcη.smul_left (f := fun _ : ℝ => C⁻¹)
    have hsθ : tsupport θ ⊆ Ioo b T := by
      intro t ht
      apply hsη
      exact tsupport_smul_subset_right (fun _ : ℝ => C⁻¹) η ht
    have hθ01 (t : ℝ) : 0 ≤ θ t ∧ θ t ≤ 1 := by
      have hηle : η t ≤ C := by
        have hm : |η t| ≤ ‖ηB‖ := by
          simpa [ηB,Real.norm_eq_abs] using ηB.norm_coe_le_norm t
        dsimp [C]
        linarith [le_abs_self (η t)]
      constructor
      · exact mul_nonneg (inv_nonneg.mpr hC.le) (hη0 t)
      · dsimp only [θ]
        exact (inv_mul_le_one₀ hC).2 hηle
    have hθd (t : ℝ) : deriv θ t = C⁻¹*deriv η t :=
      (((hη.differentiable (by simp)).differentiableAt.hasDerivAt).const_mul C⁻¹).deriv
    have hj : (∫ y, J y*deriv θ y.2) = C⁻¹*(∫ y, J y*deriv η y.2) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      rw [hθd]
      ring
    have he : (∫ y, E y*θ y.2) = C⁻¹*(∫ y, E y*η y.2) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      dsimp [θ]
      ring
    have hbr : (∫ y, B y*θ y.2) = C⁻¹*(∫ y, B y*η y.2) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      dsimp [θ]
      ring
    have h := hcap0 θ hθ hcθ hsθ hθ01
    rw [hj,he,hbr] at h
    have hci : 0 < C⁻¹ := inv_pos.mpr hC
    nlinarith only [h,hci]
  exact continuous_scalar_primitive_of_joint_cap_identity hbt J E B hJ hEint hBint hcap

end Wiener.Necessity
end


public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
open Wiener.Evolution Wiener.LocalEnergy.Weak

namespace Wiener.Necessity

/-- The source zero initial L2 trace fixes the initial value of the actual
bounded-domain capped primitive. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.original_bounded_mixed_cap_zero_initial
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {b T : ℝ} (hbt : b < T)
    (V : PParabolic.Space n × ℝ → ℝ) (K F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (H : PParabolic.Space n × ℝ → ℝ)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V K)
    (hV2 : MemLp V 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.toFun ∧
      (fun x i => K (x,t) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.grad)
    (hpositive : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y)
    (hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hH : MemLp H p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, -V y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, H y*ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (hinitial : Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
      (∫⁻ y in D ×ˢ Ioo b (b+δ), ENNReal.ofReal ((V y)^2)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞)))
    (k : ℝ) (hk : 0 < k) :
    let U := PParabolic.spaceTimeCylinder D b T
    let W := U.indicator V
    let J := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (W y)
    let E := U.indicator (fun y => inner ℝ (F y)
      (if 0 < V y ∧ V y < k then K y else 0))
    let B := U.indicator (fun y => H y*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (V y))
    ∃ P : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, J (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
        (fun t => P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧ P (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 ∧
      (∀ (L : ℝ →L[ℝ] ℝ) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (∫ x, J (x,t.val))*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L ((∫ x, B (x,t.val))-(∫ x, E (x,t.val)))*φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        P t-P s = ∫ τ, ((∫ x, B (x,τ.val))-(∫ x, E (x,τ.val)))
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let U := PParabolic.spaceTimeCylinder D b T
  let W := U.indicator V
  let J := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (W y)
  let E := U.indicator (fun y => inner ℝ (F y)
    (if 0 < V y ∧ V y < k then K y else 0))
  let B := U.indicator (fun y => H y*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (V y))
  have hU : MeasurableSet U := ho.measurableSet.prod measurableSet_Ioo
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict U := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,U,PParabolic.spaceTimeCylinder,Measure.volume_eq_prod,← Measure.prod_restrict]
  have hW2 : MemLp W 2 volume := by
    apply (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr
    rw [← hμ]
    exact hV2
  have hJbound (y : PParabolic.Space n × ℝ) : 0 ≤ J y ∧ J y ≤ (W y)^2 := by
    refine ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hk.le _, ?_⟩
    have hq := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_le_quadratic hk.le (W y)
    by_cases hs : 0 ≤ W y
    · rw [max_eq_left hs] at hq
      nlinarith [sq_nonneg (W y)]
    · rw [max_eq_right (le_of_not_ge hs)] at hq
      nlinarith [sq_nonneg (W y)]
  have hJ : Integrable J volume := by
    apply hW2.integrable_sq.mono'
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_contDiff k).continuous.comp_aestronglyMeasurable hW2.aestronglyMeasurable)
    filter_upwards [] with y
    rw [Real.norm_eq_abs,abs_of_nonneg (hJbound y).1]
    exact (hJbound y).2
  have htraceW : Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
      (∫⁻ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+δ), ENNReal.ofReal ((W y)^2)))
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞)) := by
    apply hinitial.congr'
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hbt)] with δ hδ
    let S : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo b (b+δ)
    let A : Set (PParabolic.Space n × ℝ) := univ ×ˢ Ioo b (b+δ)
    have hS : MeasurableSet S := ho.measurableSet.prod measurableSet_Ioo
    have hsub : S ⊆ U := by
      intro y hy
      exact ⟨hy.1,hy.2.1,by linarith [hy.2.2,hδ.2]⟩
    have hinter : U ∩ A = S := by
      ext y
      simp only [U,PParabolic.spaceTimeCylinder,A,S,mem_inter_iff,mem_prod,mem_univ,true_and,mem_Ioo]
      constructor
      · rintro ⟨⟨hyD,_,_⟩,hyb,hyδ⟩
        exact ⟨hyD,hyb,hyδ⟩
      · rintro ⟨hyD,hyb,hyδ⟩
        exact ⟨⟨hyD,hyb,by linarith [hyδ,hδ.2]⟩,hyb,hyδ⟩
    have he : (fun y => ENNReal.ofReal ((W y)^2)) =
        U.indicator (fun y => ENNReal.ofReal ((V y)^2)) := by
      funext y
      by_cases hy : y ∈ U <;> simp [W,hy]
    congr 1
    change (∫⁻ y in S, ENNReal.ofReal ((V y)^2) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫⁻ y in A, ENNReal.ofReal ((W y)^2)
    rw [hμ,Measure.restrict_restrict hS,inter_eq_left.mpr hsub]
    rw [he,lintegral_indicator hU,Measure.restrict_restrict hU,hinter]
  obtain ⟨P,hrep,hweak,hinc⟩ := Wiener.Necessity.original_bounded_mixed_cap_balance hn p D ho hb hbt
    V K F H hE htrace hpositive hF hH hequation k hk
  have hP0 := Wiener.Necessity.continuous_cap_primitive_initial_eq_zero hbt W J hW2 hJ hJbound P hrep htraceW
  exact ⟨P,hrep,hP0,hweak,hinc⟩

end Wiener.Necessity
end


public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
open Wiener.Evolution Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Weak.AveragedResidual

namespace Wiener.Necessity

/-- The original mixed equation and zero initial trace bound the capped
primitive and its full strict-band flux by the actual forcing mass. -/
private theorem original_bounded_forced_cap_endpoint
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {b T : ℝ} (hbt : b < T)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ C)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => u (x,t)-v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.toFun ∧
      (fun x i => (Gu (x,t)-Gv (x,t)) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.grad)
    (hpositive : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ u y-v y)
    (f : PParabolic.Space n × ℝ → ℝ) (hf : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hf0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ f y)
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, -(u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = ∫ y, f y*ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (hinitial : Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
      (∫⁻ y in D ×ˢ Ioo b (b+δ), ENNReal.ofReal ((u y-v y)^2)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞)))
    (k : ℝ) (hk : 0 < k) :
    let U := PParabolic.spaceTimeCylinder D b T
    let W := U.indicator (fun y => u y-v y)
    let J := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (W y)
    let E := U.indicator (fun y => inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
      (if 0 < u y-v y ∧ u y-v y < k then Gu y-Gv y else 0))
    ∃ P : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, J (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
        (fun t => P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, P t ≤ k*(∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) ∧
      Integrable E volume ∧ (∫ y, E y) ≤ k*(∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let U := PParabolic.spaceTimeCylinder D b T
  let V := fun y : PParabolic.Space n × ℝ => u y-v y
  let K := fun y : PParabolic.Space n × ℝ => Gu y-Gv y
  let F := fun y : PParabolic.Space n × ℝ => PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)
  let W := U.indicator V
  let J := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (W y)
  let E := U.indicator (fun y => inner ℝ (F y)
    (if 0 < V y ∧ V y < k then K y else 0))
  let B := U.indicator (fun y => f y*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (V y))
  let Q := U.indicator f
  let d := fun t : PParabolic.FunctionSpaces.Evolution.Time b T => (∫ x, B (x,t.val))-(∫ x, E (x,t.val))
  let g := fun t : PParabolic.FunctionSpaces.Evolution.Time b T => k*(∫ x, Q (x,t.val))
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T)))
    infer_instance
  have hU : MeasurableSet U := ho.measurableSet.prod measurableSet_Ioo
  have hμ : μ = volume.restrict U := by
    simp only [μ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,U,PParabolic.spaceTimeCylinder,Measure.volume_eq_prod,← Measure.prod_restrict]
  have hV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V K := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient (hU := hu) ho hb hv)
  have hF : MemLp F p.dual.q μ :=
    (PParabolic.Equation.Internal.memLp_pFlux p hu.gradient_memLp).sub (PParabolic.Equation.Internal.memLp_pFlux p hv.gradient_memLp)
  have hfdual : MemLp f p.dual.q μ := hf.mono_exponent le_top
  have hL := PParabolic.Comparison.Internal.Necessity.difference_originals_memLp_two p n D b T u v Gu Gv hu hv hL2
  have hV2 : MemLp V 2 μ := hL.1.sub hL.2
  obtain ⟨P,hrep,hP0,hweak,hinc⟩ := PParabolic.Boundary.Internal.Necessity.original_bounded_mixed_cap_zero_initial hn p D ho hb hbt
    V K F f hV hV2 htrace hpositive hF hfdual hequation hinitial k hk
  have hdist := PParabolic.Boundary.Internal.LocalEnergy.Weak.AveragedResidual.original_bounded_mixed_cap_distribution hn p D ho hb hbt
    V K F f hV htrace hpositive hF hfdual hequation k hk
  have hJid : J = U.indicator (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (V y)) := by
    funext y
    by_cases hy : y ∈ U
    · simp [J,W,hy]
    · simp [J,W,hy,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_zero_of_nonpos hk.le (le_refl 0)]
  have hJ : Integrable J volume := by
    rw [hJid,integrable_indicator_iff hU]
    change Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (V y)) (volume.restrict U)
    rw [← hμ]
    exact hdist.1
  have hEint : Integrable E volume := by
    dsimp only [E]
    rw [integrable_indicator_iff hU]
    change Integrable (fun y => inner ℝ (F y)
      (if 0 < V y ∧ V y < k then K y else 0)) (volume.restrict U)
    rw [← hμ]
    exact hdist.2.1
  have hBint : Integrable B volume := by
    dsimp only [B]
    rw [integrable_indicator_iff hU]
    change Integrable (fun y => f y*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (V y)) (volume.restrict U)
    rw [← hμ]
    exact hdist.2.2.1
  have hfi : Integrable f μ := hf.integrable le_top
  have hQ : Integrable Q volume := by
    dsimp only [Q]
    rw [integrable_indicator_iff hU]
    change Integrable f (volume.restrict U)
    rw [← hμ]
    exact hfi
  have hfglobal : ∀ᵐ y ∂volume, y ∈ U → 0 ≤ f y :=
    (ae_restrict_iff' hU).mp (by rw [← hμ]; exact hf0)
  have hQ0 : ∀ᵐ y ∂volume, 0 ≤ Q y := by
    filter_upwards [hfglobal] with y hy
    by_cases hyU : y ∈ U
    · simpa only [Q,indicator_of_mem hyU] using hy hyU
    · simp only [Q,indicator_of_notMem hyU,le_refl]
  have hBQ : ∀ᵐ y ∂volume, B y ≤ k*Q y := by
    filter_upwards [hfglobal] with y hy
    by_cases hyU : y ∈ U
    · simp only [B,Q,indicator_of_mem hyU]
      have hc : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (V y) ≤ k := min_le_left _ _
      have hm := mul_le_mul_of_nonneg_left hc (hy hyU)
      simpa only [mul_comm k] using hm
    · simp only [B,Q,indicator_of_notMem hyU,mul_zero,le_refl]
  have hE0 (y : PParabolic.Space n × ℝ) : 0 ≤ E y := by
    by_cases hyU : y ∈ U
    · simp only [E,indicator_of_mem hyU]
      split_ifs
      · exact PParabolic.Equation.Internal.pFlux_monotone p (Gu y) (Gv y)
      · simp
    · simp [E,hyU]
  have hJprod : Integrable J ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hJ
  have hEprod : Integrable E ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hEint
  have hBprod : Integrable B ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hBint
  have hQprod : Integrable Q ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hQ
  have hQ0prod : ∀ᵐ y ∂(volume : Measure (PParabolic.Space n)).prod volume, 0 ≤ Q y := by
    simpa only [← Measure.volume_eq_prod] using hQ0
  have hBQprod : ∀ᵐ y ∂(volume : Measure (PParabolic.Space n)).prod volume, B y ≤ k*Q y := by
    simpa only [← Measure.volume_eq_prod] using hBQ
  have hQ0s := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hQ0prod)
  have hBQs := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hBQprod)
  have hdreal : Integrable (fun t : ℝ => (∫ x, B (x,t))-(∫ x, E (x,t))) volume :=
    hBprod.integral_prod_right.sub hEprod.integral_prod_right
  have hgreal : Integrable (fun t : ℝ => k*(∫ x, Q (x,t))) volume :=
    hQprod.integral_prod_right.const_mul k
  have hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hdreal.integrableOn))
  have hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hgreal.integrableOn))
  have hderiv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, d t ≤ g t := by
    dsimp only [d,g]
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := b) (T := T)
      (P := fun t => (∫ x, B (x,t))-(∫ x, E (x,t)) ≤ k*(∫ x, Q (x,t)))).mpr
    apply ae_restrict_of_ae
    filter_upwards [hBprod.prod_left_ae,hEprod.prod_left_ae,hQprod.prod_left_ae,hBQs] with t hBt hEt hQt hineq
    have hi := integral_mono_ae hBt (hQt.const_mul k) hineq
    rw [integral_const_mul] at hi
    have hpos : 0 ≤ ∫ x, E (x,t) := integral_nonneg fun x => hE0 (x,t)
    linarith
  have hgnonnegReal : ∀ᵐ t ∂volume, 0 ≤ k*(∫ x, Q (x,t)) := by
    filter_upwards [hQ0s] with t ht
    exact mul_nonneg hk.le (integral_nonneg_of_ae ht)
  have hgnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, 0 ≤ g t :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr (ae_restrict_of_ae hgnonnegReal)
  have hQint : (∫ y, Q y) = ∫ y, f y ∂μ := by
    dsimp only [Q]
    rw [integral_indicator hU,← hμ]
  have hG : (∫ t, g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ k*(∫ y, f y ∂μ) := by
    calc
      _ = ∫ t in Ioo b T, k*(∫ x, Q (x,t)) := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp _
      _ ≤ ∫ t, k*(∫ x, Q (x,t)) :=
        integral_mono_measure Measure.restrict_le_self hgnonnegReal hgreal
      _ = k*(∫ y, Q y) := by rw [integral_const_mul,← integral_prod_symm Q hQprod,← Measure.volume_eq_prod]
      _ = _ := by rw [hQint]
  have hUtime : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, J (x,t.val)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hJprod.integral_prod_right.integrableOn))
  have hbound := PParabolic.Boundary.Internal.Evolution.continuous_scalar_distributional_primitive_endpoint_bound hbt
    (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, J (x,t.val)) d g P hUtime hd hg hweak hrep hP0
    hderiv hgnonneg (k*(∫ y, f y ∂μ)) hG
  let Pplus : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) := ⟨fun t => max (P t) 0, P.continuous.max continuous_const⟩
  have hPP : P = Pplus := PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt P Pplus (by
    filter_upwards [hrep] with t ht
    have hn : 0 ≤ P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
      rw [← ht]
      exact integral_nonneg fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hk.le _
    change P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = max (P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0
    exact (max_eq_left hn).symm)
  have hPt0 : 0 ≤ P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) := by
    have he := congrArg (fun A : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T,ℝ) => A (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) hPP
    change P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = max (P (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) 0 at he
    exact (le_max_right _ _).trans_eq he.symm
  have htimeIntegral (A : PParabolic.Space n × ℝ → ℝ) (hA : Integrable A volume)
      (hAzero : ∀ y, y.2 ∉ Ioo b T → A y = 0) :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, A (x,t.val)) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = ∫ y, A y := by
    have hAp : Integrable A ((volume : Measure (PParabolic.Space n)).prod volume) := by
      simpa only [← Measure.volume_eq_prod] using hA
    calc
      _ = ∫ t in Ioo b T, ∫ x, A (x,t) := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp _
      _ = ∫ t, ∫ x, A (x,t) := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        exact integral_eq_zero_of_ae (ae_of_all _ fun x => hAzero (x,t) ht)
      _ = _ := (integral_prod_symm A hAp).symm
  have hEtotal := htimeIntegral E hEint (by
    intro y hy
    have hny : y ∉ U := fun h => hy h.2
    simp [E,hny])
  have hBtotal := htimeIntegral B hBint (by
    intro y hy
    have hny : y ∉ U := fun h => hy h.2
    simp [B,hny])
  have hBT : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, B (x,t.val)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hBprod.integral_prod_right.integrableOn))
  have hET : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, E (x,t.val)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hEprod.integral_prod_right.integrableOn))
  have hfullslice : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    have hs : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = univ := by
      ext t
      simp only [PParabolic.FunctionSpaces.Internal.Evolution.timeSlice,PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val,PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val,mem_ofPred_eq,mem_univ,iff_true]
      exact ⟨t.property.1,t.property.2.le⟩
    simp only [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure,hs,Measure.restrict_univ]
  have hterminal := hinc (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) hbt.le
  rw [hP0,sub_zero,hfullslice,integral_sub hBT hET,hEtotal,hBtotal] at hterminal
  have hforcing : (∫ y, B y) ≤ k*(∫ y, f y ∂μ) := by
    calc
      _ ≤ ∫ y, k*Q y := integral_mono_ae hBint (hQ.const_mul k) hBQ
      _ = _ := by rw [integral_const_mul,hQint]
  have henergy : (∫ y, E y) ≤ k*(∫ y, f y ∂μ) := by linarith
  exact ⟨P,hrep,hbound,hEint,henergy⟩

end Wiener.Necessity
end


public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
open Wiener.Evolution Wiener.LocalEnergy.Weak

namespace Wiener.Necessity

/-- The original bounded-domain mixed forced equation yields the source
slice-mass estimate, with its actual extended forcing mass. -/
private theorem original_bounded_forced_slice_mass
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {b T : ℝ} (hbt : b < T)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ C)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => u (x,t)-v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.toFun ∧
      (fun x i => (Gu (x,t)-Gv (x,t)) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.grad)
    (hpositive : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ u y-v y)
    (f : PParabolic.Space n × ℝ → ℝ) (hf : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hf0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ f y)
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, -(u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = ∫ y, f y*ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (hinitial : Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
      (∫⁻ y in D ×ˢ Ioo b (b+δ), ENNReal.ofReal ((u y-v y)^2)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞))) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      (∫⁻ x in D, ENNReal.ofReal (u (x,t)-v (x,t))) ≤
        ∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let M : ℝ := ∫ y, f y ∂μ
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T)))
    infer_instance
  have hfi : Integrable f μ := hf.integrable le_top
  have hM : 0 ≤ M := integral_nonneg_of_ae hf0
  have hMext : ENNReal.ofReal M = ∫⁻ y, ENNReal.ofReal (f y) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hfi hf0
  have hcap (j : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (∫ x in D, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) (u (x,t)-v (x,t))) ≤
        PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j*M := by
    have he : 0 < PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j := PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos j
    obtain ⟨P,hrep,hbound,_hE,_henergy⟩ := original_bounded_forced_cap_endpoint hn p D ho hb hbt
      u v Gu Gv hu hv hL2 htrace hpositive f hf hf0 hequation hinitial (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) he
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := b) (T := T) (P := fun t =>
      (∫ x in D, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) (u (x,t)-v (x,t))) ≤
        PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j*M)).mp
    filter_upwards [hrep] with t ht
    have hJ : (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)
        ((PParabolic.spaceTimeCylinder D b T).indicator (fun y => u y-v y) (x,t.val))) =
        D.indicator (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) (u (x,t.val)-v (x,t.val))) := by
      funext x
      by_cases hx : x ∈ D
      · have hy : (x,t.val) ∈ PParabolic.spaceTimeCylinder D b T := ⟨hx,t.property⟩
        simp [hy,hx]
      · have hy : (x,t.val) ∉ PParabolic.spaceTimeCylinder D b T := fun h => hx h.1
        simp [hy,hx,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_zero_of_nonpos he.le (le_refl 0)]
    calc
      _ = ∫ x, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)
          ((PParabolic.spaceTimeCylinder D b T).indicator (fun y => u y-v y) (x,t.val)) := by
        rw [hJ,integral_indicator ho.measurableSet]
      _ = P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := ht
      _ ≤ PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j*M := hbound (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  obtain ⟨C,hL2s⟩ := hL2
  have hprimitive (j : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo b T),
      Integrable (fun x => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j (u (x,t)-v (x,t))) (volume.restrict D) ∧
      (∫ x in D, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j (u (x,t)-v (x,t))) ≤ M := by
    filter_upwards [hcap j,hL2s] with t ht h2
    have he : 0 < PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j := PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos j
    have hVint : Integrable (fun x => u (x,t)-v (x,t)) (volume.restrict D) :=
      (h2.1.sub h2.2.1).integrable (by norm_num)
    have hJ : Integrable (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)
        (u (x,t)-v (x,t))) (volume.restrict D) := by
      simpa only [Pi.neg_apply,zero_sub,neg_neg] using
        (PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_cappedPositiveEnergy_of_integrable hVint.neg 0 (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j) he.le)
    refine ⟨by simpa only [PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive] using hJ.const_mul (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)⁻¹, ?_⟩
    simp only [PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive,integral_const_mul]
    calc
      _ ≤ (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j)⁻¹*(PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon j*M) :=
        mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr he.le)
      _ = M := by rw [← mul_assoc,inv_mul_cancel₀ he.ne',one_mul]
  have hall : ∀ᵐ t ∂volume.restrict (Ioo b T), ∀ j : ℕ,
      Integrable (fun x => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j (u (x,t)-v (x,t))) (volume.restrict D) ∧
      (∫ x in D, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive j (u (x,t)-v (x,t))) ≤ M := ae_all_iff.mpr hprimitive
  have horders := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hpositive)
  filter_upwards [hall,hL2s,horders] with t ht h2 horder
  have hfatou := PParabolic.Boundary.Internal.Necessity.source_sign_primitives_bound_extended_mass (volume.restrict D)
    (fun x => u (x,t)-v (x,t)) (h2.1.sub h2.2.1).aestronglyMeasurable M hM ht
  have heq : (∫⁻ x in D, ENNReal.ofReal (u (x,t)-v (x,t))) =
      ∫⁻ x in D, ENNReal.ofReal (max (u (x,t)-v (x,t)) 0) := by
    apply lintegral_congr_ae
    filter_upwards [horder] with x hx
    change 0 ≤ u (x,t)-v (x,t) at hx
    rw [max_eq_left hx]
  rw [heq]
  exact hfatou.trans_eq hMext

end Wiener.Necessity
end


public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff

namespace Wiener.Necessity
open Wiener.LocalEnergy.Weak

/-- The capped time primitive pairing for the original bounded-domain
difference converges as the backward Steklov width tends to zero. -/
private theorem bounded_original_difference_cap_time_width_limit
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v Gv)
    (k : ℝ) (hk : 0 ≤ k)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η)
    (hcη : HasCompactSupport η) {s : ℕ → ℝ}
    (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
    let N := fun y => -(u y-v y)
    let E := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (0-N y)
    let Es := fun j y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k
      (0-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b N y)
    Tendsto (fun j => ∫ y, Es j y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ) atTop
      (𝓝 (∫ y, E y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ)) := by
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_difference_time_pairing_tendsto (hU := hu) hv hD hDb k hk η hη hcη hs hst)

/-- The original bounded-domain cap has the sharp flux coercivity on its
strict active band. This is the diffusion lower bound used in the
truncation-energy passage. -/
private theorem bounded_original_difference_band_coercivity
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v Gv)
    (k : ℝ) (hk : 0 < k) (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η)
    (hη01 : ∀ t, 0 ≤ η t ∧ η t ≤ 1) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
    let N := fun y => -(u y-v y)
    let H := fun y => if 0-k < N y ∧ N y < 0 then Gu y-Gv y else 0
    (2 : ℝ)^(2-p.val) * (∫ y, η y.2 * ‖H y‖^p.val ∂μ) ≤
      (∫ y, η y.2 * inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (H y) ∂μ) := by
  dsimp only
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let N : PParabolic.Space n × ℝ → ℝ := fun y => -(u y-v y)
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    if 0-k < N y ∧ N y < 0 then Gu y-Gv y else 0
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)
  let weight : PParabolic.Space n × ℝ → ℝ := fun y => η y.2
  have hfiniteD : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := hfiniteD
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hWenergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b (fun y => - (u y-v y))
      (fun y => -(Gu y-Gv y)) := by
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient (hU := hu) hD hDb hv))))
  have hcap := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower (h := hWenergy) hD hDb 0 k hk)
  have hH : MemLp H p.q μ := by
    simpa only [H, N, Pi.neg_apply, Pi.sub_apply, sub_neg_eq_add,
      neg_add, neg_neg, zero_add] using hcap.gradient_memLp
  have hF : MemLp F p.dual.q μ :=
    (PParabolic.Equation.Internal.memLp_pFlux p hu.gradient_memLp).sub (PParabolic.Equation.Internal.memLp_pFlux p hv.gradient_memLp)
  have hinner : Integrable (fun y => inner ℝ (F y) (H y)) μ :=
    PParabolic.Comparison.Internal.integrable_inner_of_dual_memLp μ p hF hH
  have hPow : Integrable (fun y => ‖H y‖^p.val) μ := by
    have h := hH.norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
    have h' : MemLp (fun y => ‖H y‖^p.val) 1 μ := by
      simpa only [p.q_toReal] using h
    exact memLp_one_iff_integrable.mp h'
  have hweight : AEStronglyMeasurable weight μ :=
    (hη.continuous.comp continuous_snd).aestronglyMeasurable
  have hweightBound : ∀ᵐ y ∂μ, ‖weight y‖ ≤ 1 := by
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (hη01 y.2).1]
    exact hη01 y.2 |>.2
  have hweightedPow : Integrable (fun y => weight y*‖H y‖^p.val) μ := by
    have haux := hPow.mul_bdd hweight hweightBound
    apply haux.congr
    filter_upwards with y
    dsimp [weight]
    ring
  have hweightedInner : Integrable (fun y => weight y*inner ℝ (F y) (H y)) μ := by
    have haux := hinner.mul_bdd hweight hweightBound
    apply haux.congr
    filter_upwards with y
    dsimp [weight]
    ring
  have hp0 : p.val ≠ 0 := ne_of_gt (lt_trans (by norm_num : (0:ℝ) < 2) hp)
  have hpoint : ∀ᵐ y ∂μ,
      (2 : ℝ)^(2-p.val) * (weight y*‖H y‖^p.val) ≤
        weight y*inner ℝ (F y) (H y) := by
    filter_upwards with y
    by_cases hy : 0-k < N y ∧ N y < 0
    · have hw : 0 ≤ weight y := hη01 y.2 |>.1
      have hmono := PParabolic.Equation.Internal.Necessity.pFlux_sharp_monotonicity p hp n (Gu y) (Gv y)
      have hmul := mul_le_mul_of_nonneg_left hmono hw
      have hHval : H y = Gu y-Gv y := by
        change (if 0-k < N y ∧ N y < 0 then Gu y-Gv y else 0) = _
        exact if_pos hy
      calc
        _ = weight y*((2 : ℝ)^(2-p.val)*‖Gu y-Gv y‖^p.val) := by rw [hHval]; ring
        _ ≤ weight y*inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (Gu y-Gv y) := hmul
        _ = _ := by rw [hHval]
    · have hHzero : H y = 0 := by
        change (if 0-k < N y ∧ N y < 0 then Gu y-Gv y else 0) = 0
        exact if_neg hy
      simp [hHzero, hp0]
  calc
    _ = ∫ y, (2 : ℝ)^(2-p.val)*(weight y*‖H y‖^p.val) ∂μ := by
      rw [integral_const_mul]
    _ ≤ ∫ y, weight y*inner ℝ (F y) (H y) ∂μ :=
      integral_mono_ae (hweightedPow.const_mul _) hweightedInner hpoint
    _ = _ := by rfl

/-- The two bounded-domain width stages applied to one original pair of
energy fields. The forced mixed equation is not separated into equations for
its individual potentials. -/
private theorem bounded_original_difference_width_consumer
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v Gv)
    (k : ℝ) (hk : 0 < k)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η)
    (hcη : HasCompactSupport η) {s : ℕ → ℝ}
    (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ)
    (hθ01 : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1) :
    (Tendsto (fun j => ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k
      (0-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b (fun z => -(u z-v z)) y) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) atTop
      (𝓝 (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (0-(-(u y-v y))) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))) ∧
    (2 : ℝ)^(2-p.val) * (∫ y, θ y.2 * ‖if 0-k < -(u y-v y) ∧
      -(u y-v y) < 0 then Gu y-Gv y else 0‖^p.val
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
      (∫ y, θ y.2 * inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
        (if 0-k < -(u y-v y) ∧ -(u y-v y) < 0 then Gu y-Gv y else 0)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
  exact ⟨bounded_original_difference_cap_time_width_limit p hD hDb u v Gu Gv hu hv
      k hk.le η hη hcη hs hst,
    bounded_original_difference_band_coercivity p hp hD hDb u v Gu Gv hu hv
      k hk θ hθ hθ01⟩

end Wiener.Necessity


public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
open Wiener.Evolution Wiener.LocalEnergy.Weak

namespace Wiener.Necessity

/-- The original mixed equation supplies the source strict-band truncation
energy, with the sharp monotonicity constant. -/
private theorem original_bounded_forced_truncation_energy
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {b T : ℝ} (hbt : b < T)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ C)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => u (x,t)-v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.toFun ∧
      (fun x i => (Gu (x,t)-Gv (x,t)) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.grad)
    (hpositive : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ u y-v y)
    (f : PParabolic.Space n × ℝ → ℝ) (hf : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hf0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ f y)
    (hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, -(u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = ∫ y, f y*ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (hinitial : Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
      (∫⁻ y in D ×ˢ Ioo b (b+δ), ENNReal.ofReal ((u y-v y)^2)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞)))
    (k : ℝ) (hk : 0 < k) :
    (∫⁻ y, if 0 < u y-v y ∧ u y-v y < k then
      ENNReal.ofReal (‖Gu y-Gv y‖^p.val) else 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤
      ENNReal.ofReal ((2:ℝ)^(p.val-2)*k) *
        (∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let U := PParabolic.spaceTimeCylinder D b T
  let N : PParabolic.Space n × ℝ → ℝ := fun y => -(u y-v y)
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    if 0-k < N y ∧ N y < 0 then Gu y-Gv y else 0
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)
  let E := U.indicator (fun y => inner ℝ (F y)
    (if 0 < u y-v y ∧ u y-v y < k then Gu y-Gv y else 0))
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T)))
    infer_instance
  have hU : MeasurableSet U := ho.measurableSet.prod measurableSet_Ioo
  have hμ : μ = volume.restrict U := by
    simp only [μ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,U,PParabolic.spaceTimeCylinder,Measure.volume_eq_prod,← Measure.prod_restrict]
  obtain ⟨_P,_hrep,_hbound,_hEi,henergy⟩ := original_bounded_forced_cap_endpoint hn p D ho hb hbt
    u v Gu Gv hu hv hL2 htrace hpositive f hf hf0 hequation hinitial k hk
  have hmask (y : PParabolic.Space n × ℝ) :
      (0-k < N y ∧ N y < 0) ↔ (0 < u y-v y ∧ u y-v y < k) := by
    dsimp only [N]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  have hEeq : (∫ y, E y) = ∫ y, inner ℝ (F y) (H y) ∂μ := by
    dsimp only [E]
    rw [integral_indicator hU,← hμ]
    apply integral_congr_ae
    filter_upwards [] with y
    dsimp only [H]
    by_cases hy : 0 < u y-v y ∧ u y-v y < k
    · have hn' := (hmask y).mpr hy
      simp only [if_pos hy,if_pos hn']
    · have hn' : ¬ (0-k < N y ∧ N y < 0) := fun h => hy ((hmask y).mp h)
      simp only [if_neg hy,if_neg hn']
  have hcoerc := bounded_original_difference_band_coercivity p hp ho hb u v Gu Gv hu hv
    k hk (fun _ => 1) contDiff_const (fun _ => ⟨by norm_num,by norm_num⟩)
  have hI : (2:ℝ)^(2-p.val)*(∫ y, ‖H y‖^p.val ∂μ) ≤ k*(∫ y, f y ∂μ) := by
    have hc : (2:ℝ)^(2-p.val)*(∫ y, ‖H y‖^p.val ∂μ) ≤
        ∫ y, inner ℝ (F y) (H y) ∂μ := by
      simpa only [N,H,F,one_mul] using hcoerc
    exact hc.trans (hEeq ▸ henergy)
  have hN : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T N (fun y => -(Gu y-Gv y)) := by
    simpa only [N] using (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient (hU := hu) ho hb hv))))
  have hcap := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower (h := hN) ho hb 0 k hk)
  have hH : MemLp H p.q μ := by
    simpa only [H,N,Pi.neg_apply,Pi.sub_apply,sub_neg_eq_add,
      neg_add,neg_neg,zero_add] using hcap.gradient_memLp
  have hpow : Integrable (fun y => ‖H y‖^p.val) μ := by
    simpa only [p.q_toReal] using hH.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hprod : (2:ℝ)^(p.val-2)*(2:ℝ)^(2-p.val) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),show p.val-2+(2-p.val)=0 by ring,Real.rpow_zero]
  have hbound : (∫ y, ‖H y‖^p.val ∂μ) ≤
      ((2:ℝ)^(p.val-2)*k)*(∫ y, f y ∂μ) := by
    calc
      _ = (2:ℝ)^(p.val-2)*((2:ℝ)^(2-p.val)*(∫ y, ‖H y‖^p.val ∂μ)) := by
        rw [← mul_assoc,hprod,one_mul]
      _ ≤ (2:ℝ)^(p.val-2)*(k*(∫ y, f y ∂μ)) :=
        mul_le_mul_of_nonneg_left hI (Real.rpow_nonneg (by norm_num) _)
      _ = _ := by ring
  have hmass : ENNReal.ofReal (∫ y, f y ∂μ) = ∫⁻ y, ENNReal.ofReal (f y) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (hf.integrable le_top) hf0
  have hp0 : p.val ≠ 0 := ne_of_gt (lt_trans (by norm_num : (0:ℝ)<2) hp)
  have hband : (fun y => if 0 < u y-v y ∧ u y-v y < k then
      ENNReal.ofReal (‖Gu y-Gv y‖^p.val) else 0) =
      fun y => ENNReal.ofReal (‖H y‖^p.val) := by
    funext y
    by_cases hy : 0 < u y-v y ∧ u y-v y < k
    · have hn' := (hmask y).mpr hy
      have hHy : H y = Gu y-Gv y := if_pos hn'
      rw [if_pos hy,hHy]
    · have hn' : ¬ (0-k < N y ∧ N y < 0) := fun h => hy ((hmask y).mp h)
      have hHy : H y = 0 := if_neg hn'
      rw [if_neg hy,hHy,norm_zero,Real.zero_rpow hp0,ENNReal.ofReal_zero]
  rw [hband,← ofReal_integral_eq_lintegral_ofReal hpow
    (ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg _) _)]
  calc
    _ ≤ ENNReal.ofReal (((2:ℝ)^(p.val-2)*k)*(∫ y, f y ∂μ)) := ENNReal.ofReal_le_ofReal hbound
    _ = _ := by rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hk.le),hmass]

end Wiener.Necessity
end


public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener.Necessity
open Wiener.LocalEnergy.Weak

/-- The cap of the actual nonnegative bounded-domain difference has the
literal zero-trace slice and the strict-band physical gradient. The witnesses
are obtained by composing the original W10 slice with zero-trace positive
parts; the level-set gradient at k is supplied by the original energy. -/
private theorem bounded_original_cap_W10_sections
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {b T k : ℝ}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hk : 0 < k)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => u (x,t)-v (x,t)) =ᵐ[volume.restrict D] z.toW1pFunction.toFun ∧
        (fun x i => (Gu (x,t)-Gv (x,t)) i) =ᵐ[volume.restrict D]
          (fun x i => z.toW1pFunction.grad x i))
    (hpositive : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ u y-v y) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => min (u (x,t)-v (x,t)) k) =ᵐ[volume.restrict D]
          z.toW1pFunction.toFun ∧
        ∀ i : Fin n,
          (fun x => if 0 < u (x,t)-v (x,t) ∧ u (x,t)-v (x,t) < k
            then (Gu (x,t)-Gv (x,t)) i else 0) =ᵐ[volume.restrict D]
              fun x => z.toW1pFunction.grad x i := by
  let μx : Measure (PParabolic.Space n) := volume.restrict D
  let μt : Measure ℝ := volume.restrict (Ioo b T)
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = μx.prod μt := by
    rfl
  have hposProd : ∀ᵐ y ∂(μx.prod μt), 0 ≤ u y-v y := by
    rw [← hmeasure]
    exact hpositive
  have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (fun y => u y-v y)
      (fun y => Gu y-Gv y) := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient (hU := hu) hD hDb hv)
  have hlevelProd : ∀ᵐ y ∂(μx.prod μt),
      (u y-v y = k → Gu y-Gv y = 0) := by
    rw [← hmeasure]
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_zero_on_level (hE := hE) hD hDb k)
  have hposSections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hposProd
  have hlevelSections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hlevelProd
  filter_upwards [htrace,hposSections,hlevelSections] with t htr hpos hlevel
  obtain ⟨z,hzval,hzgrad⟩ := htr
  have hznonneg : ∀ᵐ x ∂μx, 0 ≤ z.toW1pFunction.toFun x := by
    filter_upwards [hzval,hpos] with x hxv hxpos
    rw [← hxv]
    exact hxpos
  obtain ⟨z0,hz0v,hz0g⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_positivePart p z (le_rfl)
  obtain ⟨zk,hzkv,hzkg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_positivePart p z hk.le
  obtain ⟨zc,hzcv,hzcg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_sub hD p z0 zk
  refine ⟨zc,?_ ,?_⟩
  · filter_upwards [hzval,hznonneg] with x hxv hxnonneg
    have hpoint : max (z.toW1pFunction.toFun x) 0 -
        max (z.toW1pFunction.toFun x-k) 0 = min (u (x,t)-v (x,t)) k := by
      rw [max_eq_left hxnonneg]
      rw [← hxv]
      by_cases hxk : u (x,t)-v (x,t) ≤ k
      · rw [max_eq_right (by linarith), min_eq_left hxk]
        ring
      · have hkx : k < u (x,t)-v (x,t) := lt_of_not_ge hxk
        rw [max_eq_left (by linarith), min_eq_right (le_of_lt hkx)]
        ring
    change (fun x => min (u (x,t)-v (x,t)) k) x = zc.toW1pFunction.toFun x
    rw [hzcv,hz0v,hzkv]
    change min (u (x,t)-v (x,t)) k =
      max (z.toW1pFunction.toFun x-0) 0 -
        max (z.toW1pFunction.toFun x-k) 0
    simpa only [sub_zero] using hpoint.symm
  · intro i
    filter_upwards [hzval,hzgrad,hznonneg,hlevel] with x hxv hxg hxnonneg hxlevel
    let s := z.toW1pFunction.toFun x
    let a := z.toW1pFunction.grad x i
    have hxv' : u (x,t)-v (x,t) = s := hxv
    have hxg' : (Gu (x,t)-Gv (x,t)) i = a := congrFun hxg i
    have hlevel0 : s = k → a = 0 := by
      intro hsk
      have hstate : u (x,t)-v (x,t) = k := by rw [hxv']; exact hsk
      have hvzero := hxlevel hstate
      have hcoord := congrArg (fun q : PParabolic.HilbertVec n => q i) hvzero
      rw [hxg'] at hcoord
      exact hcoord
    have hformula :
        (if 0 < u (x,t)-v (x,t) ∧ u (x,t)-v (x,t) < k
          then (Gu (x,t)-Gv (x,t)) i else 0) =
        (if 0 < s then a else 0) - (if k < s then a else 0) := by
      by_cases hs0 : 0 < s
      · by_cases hsk : s < k
        · have hk_not : ¬ k < s := not_lt.mpr hsk.le
          simp [hxv',hxg',hs0,hsk,hk_not]
        · have hks : k ≤ s := le_of_not_gt hsk
          by_cases heq : s = k
          · have ha : a = 0 := hlevel0 heq
            simp [hxv',heq,ha]
          · have hks' : k < s := lt_of_le_of_ne hks (Ne.symm heq)
            have hnot : ¬ s < k := not_lt.mpr hks'.le
            simp [hxv',hs0,hks',hnot]
      · have hs : s = 0 := le_antisymm (le_of_not_gt hs0) hxnonneg
        have hk_not : ¬ k < 0 := not_lt.mpr hk.le
        simp [hxv',hs,hk_not]
    change (fun x => if 0 < u (x,t)-v (x,t) ∧ u (x,t)-v (x,t) < k
        then (Gu (x,t)-Gv (x,t)) i else 0) x = zc.toW1pFunction.grad x i
    rw [hzcg,hz0g,hzkg]
    simpa only [Pi.sub_apply] using hformula

/-- Given the original cap mass and band-energy estimates, the all-domain
parabolic Gagliardo–Nirenberg inequality gives a bounded-domain capped moment
with one structural constant independent of the data. -/
private theorem bounded_original_cap_moment_from_mass_energy
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) :
    ∃ C : NNReal, 0 < C ∧
      ∀ {D : Set (PParabolic.Space n)} {b T k : ℝ}
        (_hD : IsOpen D) (_hDb : Bornology.IsBounded D) (_hk : 0 < k)
        (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (_hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu) (_hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
        (_htrace : ∀ᵐ t ∂volume.restrict (Ioo b T),
          ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
            (fun x => u (x,t)-v (x,t)) =ᵐ[volume.restrict D] z.toW1pFunction.toFun ∧
            (fun x i => (Gu (x,t)-Gv (x,t)) i) =ᵐ[volume.restrict D]
              (fun x i => z.toW1pFunction.grad x i))
        (_hpositive : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ u y-v y)
        (M : ℝ≥0∞) (_hM : M ≠ ⊤)
        (_hmass : ∀ᵐ t ∂volume.restrict (Ioo b T),
          (∫⁻ x, ‖min (u (x,t)-v (x,t)) k‖ₑ ∂volume.restrict D) ≤ M)
        (_henergy :
          (∫⁻ t, ∫⁻ x,
            ‖(if 0 < u (x,t)-v (x,t) ∧ u (x,t)-v (x,t) < k then
                Gu (x,t)-Gv (x,t) else 0)‖ₑ^p.val
            ∂volume.restrict D ∂volume.restrict (Ioo b T)) ≠ ⊤),
        (∫⁻ t, ∫⁻ x,
          ‖min (u (x,t)-v (x,t)) k‖ₑ^(p.val+p.val/(n:ℝ))
          ∂volume.restrict D ∂volume.restrict (Ioo b T)) ≤
          (C:ENNReal)*M^(p.val/(n:ℝ))*
            (∫⁻ t, ∫⁻ x,
              ‖(if 0 < u (x,t)-v (x,t) ∧ u (x,t)-v (x,t) < k then
                  Gu (x,t)-Gv (x,t) else 0)‖ₑ^p.val
              ∂volume.restrict D ∂volume.restrict (Ioo b T)) := by
  obtain ⟨C,hC,HC⟩ := PParabolic.Boundary.Internal.Necessity.exists_zeroTrace_mass_parabolic_constant_allDomains hn p
  refine ⟨C,hC,?_⟩
  intro D b T k hD hDb hk u v Gu Gv hu hv htrace hpositive M hM hmass henergy
  let μx : Measure (PParabolic.Space n) := volume.restrict D
  let ν : Measure ℝ := volume.restrict (Ioo b T)
  let w : ℝ → PParabolic.Space n → ℝ := fun t x => min (u (x,t)-v (x,t)) k
  let g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n := fun t x =>
    if 0 < u (x,t)-v (x,t) ∧ u (x,t)-v (x,t) < k then
      Gu (x,t)-Gv (x,t) else 0
  have hsections := bounded_original_cap_W10_sections p hD hDb hk
    u v Gu Gv hu hv htrace hpositive
  have hsectionsDir : ∀ᵐ t ∂ν, ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
      w t =ᵐ[μx] z.toW1pFunction.toFun ∧
      g t =ᵐ[μx] fun x => PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x) := by
    filter_upwards [hsections] with t ht
    obtain ⟨z,hval,hgrad⟩ := ht
    refine ⟨z,hval,?_⟩
    have hcoords : ∀ i : Fin n, (fun x => g t x i) =ᵐ[μx]
        fun x => PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x) i := by
      intro i
      filter_upwards [hgrad i] with x hx
      by_cases hband : 0 < u (x,t)-v (x,t) ∧ u (x,t)-v (x,t) < k
      · have hpos : v (x,t) < u (x,t) := by linarith [hband.1]
        simpa [g, hband, hpos, PParabolic.HilbertVec.ofVec] using hx
      · have hnot : ¬ (v (x,t) < u (x,t) ∧ u (x,t)-v (x,t) < k) := by
          intro h
          apply hband
          exact ⟨by linarith [h.1], h.2⟩
        simpa [g, hnot, PParabolic.HilbertVec.ofVec] using hx
    have hall : ∀ᵐ x ∂μx, ∀ i : Fin n,
        g t x i = PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x) i := ae_all_iff.mpr hcoords
    filter_upwards [hall] with x hx
    by_cases hband : 0 < u (x,t)-v (x,t) ∧ u (x,t)-v (x,t) < k
    · have hpos : v (x,t) < u (x,t) := by linarith [hband.1]
      apply PiLp.ext
      intro i
      simpa [g, hband, hpos, PParabolic.HilbertVec.ofVec] using hx i
    · have hnot : ¬ (v (x,t) < u (x,t) ∧ u (x,t)-v (x,t) < k) := by
        intro h
        apply hband
        exact ⟨by linarith [h.1], h.2⟩
      apply PiLp.ext
      intro i
      simpa [g, hnot, PParabolic.HilbertVec.ofVec] using hx i
  have henergy' :
      (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ^p.val ∂μx ∂ν) ≠ ⊤ := by
    simpa only [g,μx,ν] using henergy
  have hres := HC D hD ν w g M hM
    (by simpa only [w,μx,ν] using hsectionsDir)
    henergy'
    (by simpa only [w,μx,ν] using hmass)
  simpa only [w,g,μx,ν] using hres.2

end Wiener.Necessity
end


public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
open Wiener.Evolution Wiener.LocalEnergy.Weak

namespace Wiener.Necessity

/-- The bounded original mixed equation gives its capped moment with a
constant chosen solely from n and p. -/
private theorem exists_original_bounded_forced_cap_moment
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) :
    ∃ C : NNReal, 0 < C ∧ ∀ {D : Set (PParabolic.Space n)} {b T : ℝ}
      (_ho : IsOpen D) (_hb : Bornology.IsBounded D) (_hbt : b < T)
      (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (_hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu) (_hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
      (_hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ C)
      (_htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => u (x,t)-v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.toFun ∧
        (fun x i => (Gu (x,t)-Gv (x,t)) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.grad)
      (_hpositive : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ u y-v y)
      (f : PParabolic.Space n × ℝ → ℝ) (_hf : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
      (_hf0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ f y)
      (_hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∫ y, -(u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
          inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = ∫ y, f y*ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
      (_hp : 2 < p.val)
      (_hinitial : Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
        (∫⁻ y in D ×ˢ Ioo b (b+δ), ENNReal.ofReal ((u y-v y)^2)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞))),
      let M := ∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
      ∀ k : ℝ, 0 < k →
        (∫⁻ t, ∫⁻ x, ‖min (u (x,t)-v (x,t)) k‖ₑ^(p.val+p.val/(n:ℝ))
          ∂volume.restrict D ∂volume.restrict (Ioo b T)) ≤
          (C:ENNReal)*M^(p.val/(n:ℝ))*(ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M) := by
  obtain ⟨C,hC,HC⟩ := bounded_original_cap_moment_from_mass_energy hn p
  refine ⟨C,hC,?_⟩
  intro D b T ho hb hbt u v Gu Gv hu hv hL2 htrace hpositive f hf hf0 hequation hp hinitial
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let ν := volume.restrict (Ioo b T)
  let M := ∫⁻ y, ENNReal.ofReal (f y) ∂μ
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T)))
    infer_instance
  have hfint : Integrable f μ := hf.integrable le_top
  have hM : M ≠ ⊤ := by
    have he := ofReal_integral_eq_lintegral_ofReal hfint hf0
    change (∫⁻ y, ENNReal.ofReal (f y) ∂μ) ≠ ⊤
    rw [← he]
    exact ENNReal.ofReal_ne_top
  have hmass := original_bounded_forced_slice_mass hn p D ho hb hbt u v Gu Gv
    hu hv hL2 htrace hpositive f hf hf0 hequation hinitial
  have horders := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hpositive)
  dsimp only
  intro k hk
  have hcapmass : ∀ᵐ t ∂ν,
      (∫⁻ x, ‖min (u (x,t)-v (x,t)) k‖ₑ ∂volume.restrict D) ≤ M := by
    filter_upwards [hmass,horders] with t hm ht
    apply (lintegral_mono_ae ?_).trans hm
    filter_upwards [ht] with x hx
    change 0 ≤ u (x,t)-v (x,t) at hx
    have hc : 0 ≤ min (u (x,t)-v (x,t)) k := le_min hx hk.le
    rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg hc]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  let band : PParabolic.Space n × ℝ → Prop := fun y => 0 < u y-v y ∧ u y-v y < k
  let Q : PParabolic.Space n × ℝ → ℝ≥0∞ := fun y =>
    if band y then ENNReal.ofReal (‖Gu y-Gv y‖^p.val) else 0
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => if band y then Gu y-Gv y else 0
  have hGpow : Integrable (fun y => ‖Gu y-Gv y‖^p.val) μ := by
    simpa only [p.q_toReal,Pi.sub_apply] using
      (hu.gradient_memLp.sub hv.gradient_memLp).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  have hdiff : AEMeasurable (fun y => u y-v y) μ :=
    (hu.value_memLp.sub hv.value_memLp).aestronglyMeasurable.aemeasurable
  have hset : NullMeasurableSet {y | band y} μ :=
    (nullMeasurableSet_lt aemeasurable_const hdiff).inter
      (nullMeasurableSet_lt hdiff aemeasurable_const)
  let L : PParabolic.Space n × ℝ → ℝ := fun y => if band y then ‖Gu y-Gv y‖^p.val else 0
  have hL : Integrable L μ := by
    have hi := hGpow.indicator₀ hset
    have he : {y | band y}.indicator (fun y => ‖Gu y-Gv y‖^p.val) = L := by
      funext y
      by_cases hy : band y <;> simp [L,hy]
    rw [he] at hi
    exact hi
  have hQmeas : AEMeasurable Q μ := by
    have hi := ENNReal.measurable_ofReal.comp_aemeasurable hL.1.aemeasurable
    have he : (fun y => ENNReal.ofReal (L y)) = Q := by
      funext y
      simp only [L,Q]
      split_ifs <;> simp
    rw [← he]
    exact hi
  have hnorm (y : PParabolic.Space n × ℝ) : ‖G y‖ₑ^p.val = Q y := by
    by_cases hy : band y
    · simp only [G,if_pos hy]
      rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
      simp [Q,hy]
    · simp [G,Q,hy,ENNReal.zero_rpow_of_pos p.pos]
  have hprod : AEMeasurable (fun y => ‖G y‖ₑ^p.val)
      ((volume.restrict D).prod ν) := by
    have he : (fun y => ‖G y‖ₑ^p.val) = Q := funext hnorm
    rw [he]
    exact hQmeas
  have henergyEq : (∫⁻ t, ∫⁻ x, ‖G (x,t)‖ₑ^p.val ∂volume.restrict D ∂ν) =
      ∫⁻ y, Q y ∂μ := by
    calc
      _ = ∫⁻ y, ‖G y‖ₑ^p.val ∂((volume.restrict D).prod ν) := by
        symm
        rw [lintegral_prod_symm _ hprod]
      _ = _ := by
        apply lintegral_congr
        exact hnorm
  have henergy : (∫⁻ t, ∫⁻ x, ‖G (x,t)‖ₑ^p.val ∂volume.restrict D ∂ν) ≤
      ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M := by
    rw [henergyEq]
    exact original_bounded_forced_truncation_energy hn p hp D ho hb hbt u v Gu Gv
      hu hv hL2 htrace hpositive f hf hf0 hequation hinitial k hk
  have henergyFinite : (∫⁻ t, ∫⁻ x, ‖G (x,t)‖ₑ^p.val
      ∂volume.restrict D ∂ν) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM) henergy
  have hmoment := HC ho hb hk u v Gu Gv hu hv htrace hpositive M hM hcapmass
    (by simpa only [G,band,ν] using henergyFinite)
  exact hmoment.trans (by gcongr)

end Wiener.Necessity
end


public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
open Wiener.Evolution Wiener.LocalEnergy.Weak

namespace Wiener.Necessity

/-- The bounded-domain mixed equation has the stated difference estimates with
a structural constant chosen before the domain and solution data. -/
private theorem exists_original_bounded_forced_difference_paragraph
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) :
    ∃ C : NNReal, 0 < C ∧ ∀ {D : Set (PParabolic.Space n)} {b T : ℝ}
      (_ho : IsOpen D) (_hb : Bornology.IsBounded D) (_hbt : b < T)
      (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (_hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu) (_hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
      (_hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ C)
      (_htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => u (x,t)-v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.toFun ∧
        (fun x i => (Gu (x,t)-Gv (x,t)) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.grad)
      (_hpositive : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ u y-v y)
      (f : PParabolic.Space n × ℝ → ℝ) (_hf : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
      (_hf0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ f y)
      (_hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∫ y, -(u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
          inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = ∫ y, f y*ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
      (_hp : 2 < p.val)
      (_hinitial : Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
        (∫⁻ y in D ×ˢ Ioo b (b+δ), ENNReal.ofReal ((u y-v y)^2)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞))),
      let M := ∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (u (x,t)-v (x,t))) ≤ M) ∧
      (∫⁻ y, ENNReal.ofReal (u y-v y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T ≤ ENNReal.ofReal (T-b)*M) ∧
      ∀ k : ℝ, 0 < k →
        (∫⁻ y, if 0 < u y-v y ∧ u y-v y < k then
          ENNReal.ofReal (‖Gu y-Gv y‖^p.val) else 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T ≤
          ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M) ∧
        (∫⁻ t, ∫⁻ x, ‖min (u (x,t)-v (x,t)) k‖ₑ^(p.val+p.val/(n:ℝ))
          ∂volume.restrict D ∂volume.restrict (Ioo b T) ≤
          (C:ENNReal)*M^(p.val/(n:ℝ))*(ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M)) ∧
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) {y | k < u y-v y} ≤
          min ((ENNReal.ofReal (T-b)*M)/ENNReal.ofReal k)
            (((C:ENNReal)*M^(p.val/(n:ℝ))*(ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M)) /
              ENNReal.ofReal (k^(p.val+p.val/(n:ℝ)))) := by
  obtain ⟨C,hC,HC⟩ := exists_original_bounded_forced_cap_moment hn p
  refine ⟨C,hC,?_⟩
  intro D b T ho hb hbt u v Gu Gv hu hv hL2 htrace hpositive f hf hf0 hequation hp hinitial
  dsimp only
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let ν := volume.restrict (Ioo b T)
  let M := ∫⁻ y, ENNReal.ofReal (f y) ∂μ
  let d : PParabolic.Space n × ℝ → ℝ := fun y => u y-v y
  have hmass := original_bounded_forced_slice_mass hn p D ho hb hbt u v Gu Gv
    hu hv hL2 htrace hpositive f hf hf0 hequation hinitial
  have hdiff : AEMeasurable d μ := (hu.value_memLp.sub hv.value_memLp).aestronglyMeasurable.aemeasurable
  have hμ : μ = (volume.restrict D).prod ν := rfl
  have hMmeas : AEMeasurable (fun y => ENNReal.ofReal (d y))
      ((volume.restrict D).prod ν) := by
    rw [← hμ]
    exact ENNReal.measurable_ofReal.comp_aemeasurable hdiff
  have hspace : (∫⁻ y, ENNReal.ofReal (d y) ∂μ) ≤ ENNReal.ofReal (T-b)*M := by
    rw [hμ,lintegral_prod_symm _ hMmeas]
    calc
      _ ≤ ∫⁻ t in Ioo b T, M := by
        apply lintegral_mono_ae
        simpa only [d,M,μ,ν] using hmass
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,mul_comm]
  refine ⟨by simpa only [M,μ] using hmass,by simpa only [d,μ,M] using hspace,?_⟩
  intro k hk
  have henergy := original_bounded_forced_truncation_energy hn p hp D ho hb hbt
    u v Gu Gv hu hv hL2 htrace hpositive f hf hf0 hequation hinitial k hk
  have hmoment := HC ho hb hbt u v Gu Gv hu hv hL2 htrace hpositive
    f hf hf0 hequation hp hinitial k hk
  let q : ℝ := p.val+p.val/(n:ℝ)
  let cap : PParabolic.Space n × ℝ → ℝ≥0∞ := fun y => ‖min (d y) k‖ₑ^q
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hcapMeas : AEMeasurable cap μ := by
    have hcont : Continuous (fun r : ℝ => |min r k|^q) :=
      ((continuous_id.min continuous_const).abs).rpow_const (fun _ => Or.inr hq)
    have hr : AEMeasurable (fun y : PParabolic.Space n × ℝ => ENNReal.ofReal (|min (d y) k|^q)) μ :=
      (ENNReal.continuous_ofReal.comp hcont).measurable.comp_aemeasurable hdiff
    have he : cap = fun y : PParabolic.Space n × ℝ => ENNReal.ofReal (|min (d y) k|^q) := by
      funext y
      simp only [cap,Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq
    rw [he]
    exact hr
  have hcapProd : AEMeasurable cap ((volume.restrict D).prod ν) := by
    rw [← hμ]
    exact hcapMeas
  have hmomentIntegral : (∫⁻ y, cap y ∂μ) =
      (∫⁻ t, ∫⁻ x, ‖min (u (x,t)-v (x,t)) k‖ₑ^q ∂volume.restrict D ∂ν) := by
    rw [hμ,lintegral_prod_symm _ hcapProd]
  have hmoment' : (∫⁻ y, cap y ∂μ) ≤
      (C:ENNReal)*M^(p.val/(n:ℝ))*(ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M) := by
    rw [hmomentIntegral]
    exact hmoment
  have hlowSet : {y : PParabolic.Space n × ℝ | k < d y} ⊆
      {y | ENNReal.ofReal k ≤ ENNReal.ofReal (d y)} := by
    intro y hy
    exact ENNReal.ofReal_le_ofReal (le_of_lt hy)
  have hlow := (measure_mono hlowSet).trans
    (meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp_aemeasurable hdiff)
      (ENNReal.ofReal_ne_zero_iff.mpr hk) ENNReal.ofReal_ne_top)
  have hlow' : μ {y : PParabolic.Space n × ℝ | k < d y} ≤
      (ENNReal.ofReal (T-b)*M)/ENNReal.ofReal k :=
    hlow.trans (ENNReal.div_le_div_right hspace _)
  have hhighSet : {y : PParabolic.Space n × ℝ | k < d y} ⊆
      {y | ENNReal.ofReal (k^q) ≤ cap y} := by
    intro y hy
    change ENNReal.ofReal (k^q) ≤ cap y
    dsimp only [cap]
    rw [Real.enorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq,
      min_eq_right (le_of_lt hy),abs_of_pos hk]
  have hhigh := (measure_mono hhighSet).trans
    (meas_ge_le_lintegral_div hcapMeas
      (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hk q)) ENNReal.ofReal_ne_top)
  have hhigh' : μ {y : PParabolic.Space n × ℝ | k < d y} ≤
      ((C:ENNReal)*M^(p.val/(n:ℝ))*(ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M)) /
        ENNReal.ofReal (k^q) := hhigh.trans (ENNReal.div_le_div_right hmoment' _)
  refine ⟨?_,?_,?_⟩
  · simpa only [μ,M] using henergy
  · simpa only [μ,M,ν,q] using hmoment
  · exact le_min hlow' (by simpa only [μ,d] using hhigh')

end Wiener.Necessity
end


public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
open Wiener.Evolution Wiener.LocalEnergy.Weak
namespace Wiener.Necessity

/-- The zero-trace spatial Gagliardo–Nirenberg and Sobolev inequalities give
one structural constant for all open spatial domains when `p > 2`. -/
private theorem exists_original_spatial_gn_constant_of_hp {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (_hp : 2 < p.val) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)), IsOpen D →
      ∀ z : PParabolic.FunctionSpaces.W10pFunction D p.q, MemLp z.toFun (1 : ℝ≥0∞) (volume.restrict D) →
        (∫⁻ x, ‖z.toFun x‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume.restrict D) ≤
          (C:ENNReal) *
            (∫⁻ x, ‖z.toFun x‖ₑ ∂volume.restrict D)^(p.val/(n:ℝ)) *
            (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x)‖ₑ^p.val
              ∂volume.restrict D) := by
  by_cases hpn : p.val < (n:ℝ)
  · obtain ⟨C,hC,HC⟩ := PParabolic.FunctionSpaces.Internal.exists_zeroTrace_subcritical_spatial_moment_constant hn p hpn
    refine ⟨C,hC,?_⟩
    intro D hD z hz
    have h := HC D hD 1 (by norm_num) z (by simpa using hz)
    have hexp : p.val+p.val*1/(n:ℝ)=p.val+p.val/(n:ℝ) := by ring
    have h' : (∫⁻ x, ‖z.toFun x‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume.restrict D) ≤
        (C:ENNReal) *
          (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x)‖ₑ^p.val
            ∂volume.restrict D) *
          (∫⁻ x, ‖z.toFun x‖ₑ^(1:ℝ) ∂volume.restrict D)^(p.val/(n:ℝ)) := by
      simpa only [hexp] using h.2
    calc
      _ ≤ (C:ENNReal) *
          (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x)‖ₑ^p.val
            ∂volume.restrict D) *
          (∫⁻ x, ‖z.toFun x‖ₑ ∂volume.restrict D)^(p.val/(n:ℝ)) := by
        simpa only [ENNReal.rpow_one] using h'
      _ = _ := by ac_rfl
  · obtain ⟨C,hC,HC⟩ := PParabolic.FunctionSpaces.Internal.exists_zeroTrace_highExponent_gn_constant hn p
      (le_of_not_gt hpn)
    refine ⟨C,hC,?_⟩
    intro D hD z hz
    have h := HC 1 le_rfl p.one_lt.le D hD z (by simpa using hz)
    have hexp : p.val+p.val*1/(n:ℝ)=p.val+p.val/(n:ℝ) := by ring
    have h' : (∫⁻ x, ‖z.toFun x‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume.restrict D) ≤
        (C:ENNReal) *
          (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x)‖ₑ^p.val
            ∂volume.restrict D) *
          (∫⁻ x, ‖z.toFun x‖ₑ^(1:ℝ) ∂volume.restrict D)^(p.val/(n:ℝ)) := by
      simpa only [hexp] using h.2
    calc
      _ ≤ (C:ENNReal) *
          (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x)‖ₑ^p.val
            ∂volume.restrict D) *
          (∫⁻ x, ‖z.toFun x‖ₑ ∂volume.restrict D)^(p.val/(n:ℝ)) := by
        simpa only [ENNReal.rpow_one] using h'
      _ = _ := by ac_rfl

private theorem exists_original_spatial_gn_constant {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (_hp : 2 < p.val) (D : Set (PParabolic.Space n)), IsOpen D →
      ∀ z : PParabolic.FunctionSpaces.W10pFunction D p.q, MemLp z.toFun (1 : ℝ≥0∞) (volume.restrict D) →
        (∫⁻ x, ‖z.toFun x‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume.restrict D) ≤
          (C:ENNReal) *
            (∫⁻ x, ‖z.toFun x‖ₑ ∂volume.restrict D)^(p.val/(n:ℝ)) *
            (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x)‖ₑ^p.val
              ∂volume.restrict D) := by
  by_cases hpt : 2 < p.val
  · obtain ⟨C,hC,HC⟩ := exists_original_spatial_gn_constant_of_hp hn p hpt
    exact ⟨C,hC,fun _hp => HC⟩
  · refine ⟨1,by norm_num,?_⟩
    intro hp D hD z hz
    exact False.elim (hpt hp)

private theorem original_cap_slice_gn_of_W10 {n : ℕ} {D : Set (PParabolic.Space n)}
    (p : PParabolic.Exponent) (C : ℝ≥0) (hD : IsOpen D)
    (w : PParabolic.Space n → ℝ) (g : PParabolic.Space n → PParabolic.HilbertVec n)
    (z : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (hvalue : w =ᵐ[volume.restrict D] z.toW1pFunction.toFun)
    (hgrad : g =ᵐ[volume.restrict D]
      fun x => PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x))
    (hnonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ w x)
    (hfinite : (∫⁻ x, ‖w x‖ₑ ∂volume.restrict D) ≠ ⊤)
    (HC : ∀ (D : Set (PParabolic.Space n)), IsOpen D →
      ∀ z : PParabolic.FunctionSpaces.W10pFunction D p.q, MemLp z.toFun (1 : ℝ≥0∞) (volume.restrict D) →
        (∫⁻ x, ‖z.toFun x‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume.restrict D) ≤
          (C:ENNReal) *
            (∫⁻ x, ‖z.toFun x‖ₑ ∂volume.restrict D)^(p.val/(n:ℝ)) *
            (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x)‖ₑ^p.val
              ∂volume.restrict D)) :
    (∫⁻ x, ‖w x‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume.restrict D) ≤
      (C:ENNReal) *
        (∫⁻ x, ‖w x‖ₑ ∂volume.restrict D)^(p.val/(n:ℝ)) *
        (∫⁻ x, ‖g x‖ₑ^p.val ∂volume.restrict D) := by
  have hznn : ∀ᵐ x ∂volume.restrict D, 0 ≤ z.toW1pFunction.toFun x := by
    filter_upwards [hvalue,hnonneg] with x hx hy
    rw [← hx]
    exact hy
  have hmassZ : (∫⁻ x, ‖z.toW1pFunction.toFun x‖ₑ ∂volume.restrict D) =
      (∫⁻ x, ‖w x‖ₑ ∂volume.restrict D) := by
    apply lintegral_congr_ae
    filter_upwards [hvalue] with x hx
    rw [hx]
  have hfiniteOfReal : (∫⁻ x, ENNReal.ofReal (z.toW1pFunction.toFun x)
      ∂volume.restrict D) ≠ ⊤ := by
    have heq : (∫⁻ x, ENNReal.ofReal (z.toW1pFunction.toFun x)
        ∂volume.restrict D) =
        (∫⁻ x, ‖z.toW1pFunction.toFun x‖ₑ ∂volume.restrict D) := by
      apply lintegral_congr_ae
      filter_upwards [hznn] with x hx
      simp [Real.enorm_eq_ofReal_abs, abs_of_nonneg hx]
    rw [heq,hmassZ]
    exact hfinite
  have hzint : Integrable z.toW1pFunction.toFun (volume.restrict D) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_of_nonneg_lintegral_ne_top
      z.toW1pFunction.memLp.aestronglyMeasurable hznn hfiniteOfReal
  have hzmem : MemLp z.toW1pFunction.toFun (1:ℝ≥0∞) (volume.restrict D) :=
    memLp_one_iff_integrable.mpr hzint
  have hbase := HC D hD z hzmem
  have hleft : (∫⁻ x, ‖z.toW1pFunction.toFun x‖ₑ^(p.val+p.val/(n:ℝ))
      ∂volume.restrict D) =
      (∫⁻ x, ‖w x‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume.restrict D) := by
    apply lintegral_congr_ae
    filter_upwards [hvalue] with x hx
    rw [hx]
  have hgradE : (∫⁻ x,
      ‖PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x)‖ₑ^p.val ∂volume.restrict D) =
      (∫⁻ x, ‖g x‖ₑ^p.val ∂volume.restrict D) := by
    apply lintegral_congr_ae
    filter_upwards [hgrad] with x hx
    rw [← hx]
  rw [hleft, hmassZ, hgradE] at hbase
  simpa only [mul_comm ((∫⁻ x, ‖w x‖ₑ ∂volume.restrict D)^(p.val/(n:ℝ)))
    ((∫⁻ x, ‖g x‖ₑ^p.val ∂volume.restrict D))] using hbase

private theorem original_cap_spatial_interpolation_of_sections
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T k : ℝ}
    (p : PParabolic.Exponent) (C : ℝ≥0) (hD : IsOpen D) (hk : 0 < k)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsections : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => min (u (x,t)-v (x,t)) k) =ᵐ[volume.restrict D]
          z.toW1pFunction.toFun ∧
        ∀ i : Fin n,
          (fun x => if 0 < u (x,t)-v (x,t) ∧ u (x,t)-v (x,t) < k
            then (Gu (x,t)-Gv (x,t)) i else 0) =ᵐ[volume.restrict D]
              fun x => z.toW1pFunction.grad x i)
    (hpositive : ∀ᵐ y ∂(volume.restrict D).prod (volume.restrict (Ioo b T)),
      0 ≤ u y-v y)
    (HC : ∀ (D : Set (PParabolic.Space n)), IsOpen D →
      ∀ z : PParabolic.FunctionSpaces.W10pFunction D p.q, MemLp z.toFun (1 : ℝ≥0∞) (volume.restrict D) →
        (∫⁻ x, ‖z.toFun x‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume.restrict D) ≤
          (C:ENNReal) *
            (∫⁻ x, ‖z.toFun x‖ₑ ∂volume.restrict D)^(p.val/(n:ℝ)) *
            (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x)‖ₑ^p.val
              ∂volume.restrict D)) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      (∫⁻ x, ‖min (u (x,t)-v (x,t)) k‖ₑ ∂volume.restrict D) ≠ ⊤ →
      (∫⁻ x, ‖min (u (x,t)-v (x,t)) k‖ₑ^(p.val+p.val/(n:ℝ))
        ∂volume.restrict D) ≤
        (C:ENNReal) *
          (∫⁻ x, ‖min (u (x,t)-v (x,t)) k‖ₑ ∂volume.restrict D)^(p.val/(n:ℝ)) *
          (∫⁻ x,
            ‖(if 0 < u (x,t)-v (x,t) ∧ u (x,t)-v (x,t) < k
              then Gu (x,t)-Gv (x,t) else 0)‖ₑ^p.val ∂volume.restrict D) := by
  let ν : Measure ℝ := volume.restrict (Ioo b T)
  let μx : Measure (PParabolic.Space n) := volume.restrict D
  let w : ℝ → PParabolic.Space n → ℝ := fun t x => min (u (x,t)-v (x,t)) k
  let g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n := fun t x =>
    if 0 < u (x,t)-v (x,t) ∧ u (x,t)-v (x,t) < k then
      Gu (x,t)-Gv (x,t) else 0
  have horderSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μx, 0 ≤ u (x,t)-v (x,t) := by
    exact Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hpositive)
  filter_upwards [hsections,horderSections] with t hsec horder
  obtain ⟨z,hvalue,hgrad⟩ := hsec
  have hnonneg : ∀ᵐ x ∂μx, 0 ≤ w t x := by
    filter_upwards [horder] with x hx
    exact le_min hx hk.le
  have hvalue' : w t =ᵐ[μx] z.toW1pFunction.toFun := by
    simpa only [w,μx] using hvalue
  have hcoords : ∀ i : Fin n, (fun x => g t x i) =ᵐ[μx]
      fun x => PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x) i := by
    intro i
    filter_upwards [hgrad i] with x hx
    by_cases hband : 0 < u (x,t)-v (x,t) ∧ u (x,t)-v (x,t) < k
    · have hpos : v (x,t) < u (x,t) := by linarith [hband.1]
      simpa [g,hband,hpos,PParabolic.HilbertVec.ofVec] using hx
    · have hnot : ¬ (v (x,t) < u (x,t) ∧ u (x,t)-v (x,t) < k) := by
        intro h
        apply hband
        exact ⟨by linarith [h.1],h.2⟩
      simpa [g,hnot,PParabolic.HilbertVec.ofVec] using hx
  have hall : ∀ᵐ x ∂μx, ∀ i : Fin n,
      g t x i = PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x) i := ae_all_iff.mpr hcoords
  have hvector : g t =ᵐ[μx]
      fun x => PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x) := by
    filter_upwards [hall] with x hx
    apply PiLp.ext
    intro i
    exact hx i
  intro hfinite
  have hresult := original_cap_slice_gn_of_W10 p C hD (w t) (g t) z
    hvalue' hvector hnonneg (by simpa only [w,μx] using hfinite) HC
  simpa only [w,g,μx] using hresult

/-- The difference estimates hold on bounded zero-trace domains and on whole
space, with one structural constant chosen before either domain and its data. -/
theorem _root_.PParabolic.forcedDifference_gradient_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) :
    ∃ C : NNReal, 0 < C ∧ (∀ {D : Set (PParabolic.Space n)} {b T : ℝ}
      (_ho : IsOpen D) (_hb : Bornology.IsBounded D) (_hbt : b < T)
      (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (_hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu) (_hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
      (_hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ C)
      (_htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => u (x,t)-v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.toFun ∧
        (fun x i => (Gu (x,t)-Gv (x,t)) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.toW1pFunction.grad)
      (_hpositive : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ u y-v y)
      (f : PParabolic.Space n × ℝ → ℝ) (_hf : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
      (_hf0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ f y)
      (_hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∫ y, -(u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
          inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = ∫ y, f y*ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
      (_hp : 2 < p.val)
      (_hinitial : Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
        (∫⁻ y in D ×ˢ Ioo b (b+δ), ENNReal.ofReal ((u y-v y)^2)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞))),
      let M := ∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (u (x,t)-v (x,t))) ≤ M) ∧
      (∫⁻ y, ENNReal.ofReal (u y-v y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T ≤ ENNReal.ofReal (T-b)*M) ∧
      ∀ k : ℝ, 0 < k →
        (∀ᵐ t ∂volume.restrict (Ioo b T),
          (∫⁻ x, ‖min (u (x,t)-v (x,t)) k‖ₑ ∂volume.restrict D) ≠ ⊤ →
          (∫⁻ x, ‖min (u (x,t)-v (x,t)) k‖ₑ^(p.val+p.val/(n:ℝ))
            ∂volume.restrict D) ≤
            (C:ENNReal) *
              (∫⁻ x, ‖min (u (x,t)-v (x,t)) k‖ₑ ∂volume.restrict D)^(p.val/(n:ℝ)) *
              (∫⁻ x,
                ‖(if 0 < u (x,t)-v (x,t) ∧ u (x,t)-v (x,t) < k
                  then Gu (x,t)-Gv (x,t) else 0)‖ₑ^p.val ∂volume.restrict D)) ∧
        (∫⁻ y, if 0 < u y-v y ∧ u y-v y < k then
          ENNReal.ofReal (‖Gu y-Gv y‖^p.val) else 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T ≤
          ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M) ∧
        (∫⁻ t, ∫⁻ x, ‖min (u (x,t)-v (x,t)) k‖ₑ^(p.val+p.val/(n:ℝ))
          ∂volume.restrict D ∂volume.restrict (Ioo b T) ≤
          (C:ENNReal)*M^(p.val/(n:ℝ))*(ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M)) ∧
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) {y | k < u y-v y} ≤
          min ((ENNReal.ofReal (T-b)*M)/ENNReal.ofReal k)
            (((C:ENNReal)*M^(p.val/(n:ℝ))*(ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M)) /
              ENNReal.ofReal (k^(p.val+p.val/(n:ℝ))))) ∧ (∀ {a c : ℝ} (u v : PParabolic.Space n × ℝ → ℝ)
        (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (_hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ a c u Gu)
        (_hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ a c v Gv)
        (_hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a c),
          MemLp (fun x => u (x,t)) 2 volume ∧ MemLp (fun x => v (x,t)) 2 volume ∧
          (∫ x, |u (x,t)|^2) + (∫ x, |v (x,t)|^2) ≤ C)
        (_huBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c, |u y| ≤ B)
        (_hvBound : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c, |v y| ≤ B)
        (_horder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c, 0 ≤ u y-v y)
        (f : PParabolic.Space n × ℝ → ℝ)
        (_hfTop : MemLp f (⊤ : ℝ≥0∞) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c))
        (_hfNonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c, 0 ≤ f y)
        (_hequation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder Set.univ a c),
          (∫ y, -(u y-v y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
            inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c) =
          ∫ y, f y * ψ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c)
        (_hp : 2 < p.val) (_hac : a < c)
        (_hinitial : Tendsto (fun δ : ℝ => ENNReal.ofReal (1/δ) *
          (∫⁻ y in (Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo a (a+δ),
            ENNReal.ofReal ((u y-v y)^2) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c))
          (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0∞))),
        (let M := ∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c;
        (∀ᵐ t ∂volume.restrict (Ioo a c),
          (∫⁻ x, ENNReal.ofReal (u (x,t)-v (x,t))) ≤ M) ∧
        (∫⁻ y, ENNReal.ofReal (u y-v y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c ≤
          ENNReal.ofReal (c-a)*M) ∧
        ∀ k : ℝ, 0 < k →
          (∀ᵐ t ∂volume.restrict (Ioo a c),
            (∫⁻ x, ‖min (u (x,t)-v (x,t)) k‖ₑ ∂volume) ≠ ⊤ →
            (∫⁻ x, ‖min (u (x,t)-v (x,t)) k‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume) ≤
              (C:ENNReal) *
                (∫⁻ x, ‖min (u (x,t)-v (x,t)) k‖ₑ ∂volume)^(p.val/(n:ℝ)) *
                (∫⁻ x,
                  ‖(if 0 < u (x,t)-v (x,t) ∧ u (x,t)-v (x,t) < k
                    then Gu (x,t)-Gv (x,t) else 0)‖ₑ^p.val ∂volume)) ∧
          (∫⁻ y, if 0 < u y-v y ∧ u y-v y < k then
              ENNReal.ofReal (‖Gu y-Gv y‖^p.val) else 0
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c ≤
            ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M) ∧
          (∫⁻ t, ∫⁻ x,
              ‖min (u (x,t)-v (x,t)) k‖ₑ^(p.val+p.val/(n:ℝ))
              ∂volume ∂volume.restrict (Ioo a c) ≤
            (C:ENNReal)*M^(p.val/(n:ℝ))*
              (ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M) ∧
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c) {y | k < u y-v y} ≤
            min ((ENNReal.ofReal (c-a)*M)/ENNReal.ofReal k)
              (((C:ENNReal)*M^(p.val/(n:ℝ))*
                (ENNReal.ofReal ((2:ℝ)^(p.val-2)*k)*M)) /
                  ENNReal.ofReal (k^(p.val+p.val/(n:ℝ))))))) := by
  obtain ⟨Cb,hCb,Hb⟩ := Wiener.Necessity.exists_original_bounded_forced_difference_paragraph hn p
  obtain ⟨Cw,hCw,Hw⟩ := Wiener.Necessity.original_mixed_forced_difference_paragraph hn p
  obtain ⟨Cg,hCg,HG⟩ := Wiener.Necessity.exists_original_spatial_gn_constant hn p
  let Ccommon : NNReal := max (max Cb Cw) Cg
  have hCpos : 0 < Ccommon := lt_of_lt_of_le hCb
    (le_trans (le_max_left Cb Cw) (le_max_left (max Cb Cw) Cg))
  refine ⟨Ccommon,hCpos,?_,?_⟩
  · intro D b T ho hb hbt u v Gu Gv hu hv hL2 htrace hpositive f hf hf0 hequation hp hinitial
    have h := Hb ho hb hbt u v Gu Gv hu hv hL2 htrace hpositive f hf hf0 hequation hp hinitial
    dsimp only at h ⊢
    obtain ⟨hmass,hspace,hlevels⟩ := h
    refine ⟨hmass,hspace,?_⟩
    intro k hk
    let C := Ccommon
    have hCgC : (Cg:ENNReal) ≤ (C:ENNReal) := by
      exact_mod_cast (le_max_right (max Cb Cw) Cg)
    have hGN : ∀ (D : Set (PParabolic.Space n)), IsOpen D →
        ∀ z : PParabolic.FunctionSpaces.W10pFunction D p.q, MemLp z.toFun (1:ℝ≥0∞) (volume.restrict D) →
          (∫⁻ x, ‖z.toFun x‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume.restrict D) ≤
            (C:ENNReal) *
              (∫⁻ x, ‖z.toFun x‖ₑ ∂volume.restrict D)^(p.val/(n:ℝ)) *
              (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x)‖ₑ^p.val
                ∂volume.restrict D) := by
      intro D hD z hz
      have hbase := HG hp D hD z hz
      exact hbase.trans (by gcongr)
    have hsections := Wiener.Necessity.bounded_original_cap_W10_sections p ho hb hk
      u v Gu Gv hu hv htrace hpositive
    have hpositiveProd : ∀ᵐ y ∂(volume.restrict D).prod (volume.restrict (Ioo b T)),
        0 ≤ u y-v y := by
      simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hpositive
    have hspatial := Wiener.Necessity.original_cap_spatial_interpolation_of_sections p C ho hk
      u v Gu Gv hsections hpositiveProd hGN
    obtain ⟨henergy,hmoment,hlevel⟩ := hlevels k hk
    have hCbC : (Cb:ENNReal) ≤ (C:ENNReal) := by
      exact_mod_cast (le_trans (le_max_left Cb Cw) (le_max_left (max Cb Cw) Cg))
    refine ⟨hspatial,henergy,hmoment.trans ?_,hlevel.trans ?_⟩ <;> gcongr
  · intro a c u v Gu Gv hu hv hL2 huBound hvBound horder f hf hf0 hequation hp hac hinitial
    have h := Hw u v Gu Gv hu hv hL2 huBound hvBound horder f hf hf0 hequation hp hac hinitial
    dsimp only at h ⊢
    obtain ⟨hmass,hspace,hlevels⟩ := h
    refine ⟨hmass,hspace,?_⟩
    intro k hk
    let C := Ccommon
    have hCgC : (Cg:ENNReal) ≤ (C:ENNReal) := by
      exact_mod_cast (le_max_right (max Cb Cw) Cg)
    have hGN : ∀ (D : Set (PParabolic.Space n)), IsOpen D →
        ∀ z : PParabolic.FunctionSpaces.W10pFunction D p.q, MemLp z.toFun (1:ℝ≥0∞) (volume.restrict D) →
          (∫⁻ x, ‖z.toFun x‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume.restrict D) ≤
            (C:ENNReal) *
              (∫⁻ x, ‖z.toFun x‖ₑ ∂volume.restrict D)^(p.val/(n:ℝ)) *
              (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x)‖ₑ^p.val
                ∂volume.restrict D) := by
      intro D hD z hz
      have hbase := HG hp D hD z hz
      exact hbase.trans (by gcongr)
    have hsections := Wiener.Necessity.original_mixed_cap_W10_sections p u v Gu Gv hu hv horder hk.le
    have hpositiveProd : ∀ᵐ y ∂(volume.restrict Set.univ).prod (volume.restrict (Ioo a c)),
        0 ≤ u y-v y := by
      simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.restrict_univ] using horder
    have hspatial := Wiener.Necessity.original_cap_spatial_interpolation_of_sections p C isOpen_univ hk
      u v Gu Gv hsections hpositiveProd hGN
    obtain ⟨henergy,hmoment,hlevel⟩ := hlevels k hk
    have hCwC : (Cw:ENNReal) ≤ (C:ENNReal) := by
      exact_mod_cast (le_trans (le_max_right Cb Cw) (le_max_left (max Cb Cw) Cg))
    have hspatial' : ∀ᵐ t ∂volume.restrict (Ioo a c),
        (∫⁻ x, ‖min (u (x,t)-v (x,t)) k‖ₑ ∂volume) ≠ ⊤ →
        (∫⁻ x, ‖min (u (x,t)-v (x,t)) k‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume) ≤
          (C:ENNReal) *
            (∫⁻ x, ‖min (u (x,t)-v (x,t)) k‖ₑ ∂volume)^(p.val/(n:ℝ)) *
            (∫⁻ x,
              ‖(if 0 < u (x,t)-v (x,t) ∧ u (x,t)-v (x,t) < k
                then Gu (x,t)-Gv (x,t) else 0)‖ₑ^p.val ∂volume) := by
      simpa only [Measure.restrict_univ] using hspatial
    refine ⟨hspatial',henergy,hmoment.trans ?_,hlevel.trans ?_⟩ <;> gcongr

end Wiener.Necessity
end
