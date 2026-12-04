/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Supersolutions.Resolutivity.Perron.CanonicalLowerRepresentative
import PParabolic.Perron.Perron.WeakSupersolutionToSuperparabolic
import PParabolic.Supersolutions.Resolutivity.Perron.PointwiseSuperparabolicOrder
import PParabolic.Perron.Perron.UpperPerronInterior
import PParabolic.Perron.Perron.LowerPerronInterior
import PParabolic.Supersolutions.Resolutivity.Perron.CanonicalRepresentativeIdentification
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import PParabolic.Analysis.Euclidean
import PParabolic.Equation.Weak.Basic.Definitions
import PParabolic.Equation.Weak.Basic.Adapters
import PParabolic.Equation.Weak.Basic.Restriction
import PParabolic.Regularity.Singular.Lower.CanonicalBounds
import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
import PParabolic.Equation.Evolution.TruncationDissipativity
import PParabolic.Equation.Weak.Density.Nonnegative
import PParabolic.Equation.Weak.Density.Convolution
import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import PParabolic.Perron.Resolutivity.Argument.UpperEnvelopeSourceBoundary
import PParabolic.Perron.Resolutivity.Argument.LowerEnvelopeSourceBoundary
import PParabolic.Obstacle.Reduction.BoundedReduction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

public section
noncomputable section
open MeasureTheory Filter Set Wiener Wiener.Resolutivity.Obstacle
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Argument

/-- A global distributional spatial gradient gives the literal cylinder energy
by smoothing in all space-time coordinates and taking the raw energy limit. -/
private theorem rawEnergyOnCylinder_of_spatialDistribution {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hDb : Bornology.IsBounded D) (a b : ℝ) (_hab : a < b)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (f : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (huf : u =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] f)
    (hGg : G =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] g)
    (hf2 : MemLp f 2 volume) (hfp : MemLp f p.q volume)
    (hgp : MemLp g p.q volume)
    (hweak : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G := by
  classical
  let A : ℕ → PParabolic.Space n × ℝ → ℝ := fun k =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth
      (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) f
  let B : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun k =>
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (A k)
  have hfcoord : MemLp (fun y : PParabolic.Space (n+1) => f
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y)) p.q volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hfp
  have hgcoord : MemLp (fun y : PParabolic.Space (n+1) => g
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y)) p.q volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hgp
  have hA (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (A k) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.contDiff_jointSmooth p hfp _
  have hAmem (k : ℕ) : MemLp (A k) p.q volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.memLp_jointSmooth p hfp _
  have hBmem (k : ℕ) : MemLp (B k) p.q volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.memLp_testSpatialGradient_jointSmooth p hf2 hgp hweak _
  have hBformula (k : ℕ) (z : PParabolic.Space n × ℝ) :
      B k z = PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
        (fun y => g (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y))
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.testSpatialGradient_smooth_pullback p hf2 hgp hweak _ z
  have hAconv : Tendsto (fun k => eLpNorm (fun z => A k z-f z) p.q volume)
      atTop (𝓝 0) := by
    have hconv := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hfcoord
    apply hconv.congr
    intro k
    have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate
      (q := p.q) (f := fun y : PParabolic.Space (n+1) =>
        PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
          (fun y => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y)) y -
            f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y))
      (((PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p hfcoord _).sub hfcoord).1)
    change eLpNorm
      (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
        (fun y => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y))
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z) -
          f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z))) p.q volume = _ at he
    simpa only [A, PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply] using he.symm
  have hBconv : Tendsto (fun k => eLpNorm (fun z => B k z-g z) p.q volume)
      atTop (𝓝 0) := by
    have hconv := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hgcoord
    apply hconv.congr
    intro k
    have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate
      (q := p.q) (f := fun y : PParabolic.Space (n+1) =>
        PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
          (fun y => g (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y)) y -
            g (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y))
      (((PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p hgcoord _).sub hgcoord).1)
    change eLpNorm
      (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
        (fun y => g (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y))
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z) -
          g (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z))) p.q volume = _ at he
    simpa only [hBformula, PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply] using he.symm
  have hμle : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact Measure.restrict_le_self
  have hAmemC (k : ℕ) : MemLp (A k) p.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    (hAmem k).mono_measure hμle
  have hBmemC (k : ℕ) : MemLp (B k) p.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    (hBmem k).mono_measure hμle
  have henergy (k : ℕ) : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b (A k) (B k) := by
    refine ⟨hAmemC k, hBmemC k, ?_⟩
    filter_upwards with t
    intro i
    have hsection : ContDiff ℝ (⊤ : ℕ∞) (fun x : PParabolic.Space n => A k (x,t)) :=
      (hA k).comp (contDiff_id.prodMk contDiff_const)
    have hweak' := PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ
      (i := i) (hsection.of_le (by norm_num))
    have hgrad (x : PParabolic.Space n) : (fderiv ℝ (fun y => A k (y,t)) x) (PParabolic.FunctionSpaces.Internal.basisVec i) =
        (B k (x,t)) i := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.fderiv_spatial_section
        ((hA k).differentiable (by simp)) x t (PParabolic.FunctionSpaces.Internal.basisVec i)]
      rfl
    have hweakD : PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn D i
        (fun x => A k (x,t)) (fun x => (B k (x,t)) i) := by
      intro φ hφ hcφ hφD
      have hzeroL (x : PParabolic.Space n) (hx : x ∉ D) :
          A k (x,t) * (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
        have hx' : x ∉ tsupport φ := fun hh => hx (hφD hh)
        rw [fderiv_of_notMem_tsupport ℝ hx', zero_apply, mul_zero]
      have hzeroR (x : PParabolic.Space n) (hx : x ∉ D) :
          (B k (x,t)) i * φ x = 0 := by
        have hx' : x ∉ tsupport φ := fun hh => hx (hφD hh)
        rw [image_eq_zero_of_notMem_tsupport hx', mul_zero]
      calc
        (∫ x in D, A k (x,t) * (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) =
            ∫ x, A k (x,t) * (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) :=
          setIntegral_eq_integral_of_forall_compl_eq_zero hzeroL
        _ = -(∫ x, φ x * (fderiv ℝ (fun y => A k (y,t)) x)
              (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
          simpa only [Measure.restrict_univ, mul_comm] using hweak' φ hφ hcφ (subset_univ _)
        _ = -(∫ x, (B k (x,t)) i * φ x) := by
          congr 1
          apply integral_congr_ae
          filter_upwards with x
          rw [hgrad x]
          ring
        _ = -(∫ x in D, (B k (x,t)) i * φ x) := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzeroR]
    exact hweakD
  have hvalLocal : Tendsto (fun k => eLpNorm (fun z => A k z-u z) p.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0) := by
    have hlocal : Tendsto (fun k => eLpNorm (fun z => A k z-f z) p.q
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAconv
        (fun _ => zero_le)
      intro k
      exact eLpNorm_mono_measure (fun z => A k z-f z) hμle
    apply hlocal.congr
    intro k
    exact eLpNorm_congr_ae (huf.symm.mono fun z hz => congrArg (fun x => A k z-x) hz)
  have hgradLocalP : Tendsto (fun k => eLpNorm (fun z => B k z-G z) p.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0) := by
    have hlocal : Tendsto (fun k => eLpNorm (fun z => B k z-g z) p.q
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBconv
        (fun _ => zero_le)
      intro k
      exact eLpNorm_mono_measure (fun z => B k z-g z) hμle
    apply hlocal.congr
    intro k
    exact eLpNorm_congr_ae (hGg.symm.mono fun z hz => congrArg (fun x => B k z-x) hz)
  have huLp : MemLp u p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    (memLp_congr_ae huf.symm).mp (hfp.mono_measure hμle)
  have hGLp : MemLp G p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    (memLp_congr_ae hGg.symm).mp (hgp.mono_measure hμle)
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    change IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b)))
    infer_instance
  have hgradLocal1 : Tendsto (fun k => eLpNorm (fun z => B k z-G z) 1
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0) :=
    PParabolic.Analysis.Internal.LocalEnergy.Weak.tendsto_eLpNorm_one_of_finite_exponent
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) p B G hBmemC hGLp hgradLocalP
  exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.of_valueLp_gradientL1_limit p D hDb a b
    A B u G henergy huLp hGLp hvalLocal hgradLocal1

private theorem sourceDatumCutoffSpatialData {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ d.Q) :
    let f := fun z => χ z * D.F z
    let g := fun z => χ z • D.gradient z + D.F z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z
    MemLp f 2 volume ∧ MemLp f p.q volume ∧ MemLp g p.q volume ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g := by
  classical
  let μ := volume.restrict d.Q
  let _ : IsFiniteMeasure μ := by
    change IsFiniteMeasure (volume.restrict d.Q)
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
  rcases hD with ⟨hcont,hF,hdt,hG,hres,htime,hspace,hresid⟩
  have hF' := hF
  change MemLp D.F ∞ ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) at hF'
  rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d] at hF'
  have hFμ : MemLp D.F ∞ μ := by simpa only [μ] using hF'
  have hG' := hG
  change MemLp (D.gradient : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) ∞
    ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) at hG'
  rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d] at hG'
  have hGμ : MemLp (D.gradient : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) ∞ μ := by
    simpa only [μ] using hG'
  have hχv : MemLp χ ∞ volume := hχ.continuous.memLp_of_hasCompactSupport hcχ
  have hχμ : MemLp χ ∞ μ := hχv.mono_measure Measure.restrict_le_self
  have hgradχv : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) ∞ volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1
      (hχ.of_le (by simp)) hcχ ∞ volume
  have hgradχμ : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) ∞ μ :=
    hgradχv.mono_measure Measure.restrict_le_self
  let _ : ENNReal.HolderTriple ∞ ∞ ∞ := (ENNReal.holderTriple_iff ∞ ∞ ∞).2 (by simp)
  let f : PParabolic.Space n × ℝ → ℝ := fun z => χ z * D.F z
  let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    χ z • D.gradient z + D.F z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z
  have hfμInf : MemLp f ∞ μ := by
    exact hFμ.mul hχμ
  have hgμInf : MemLp g ∞ μ := by
    exact (hGμ.smul hχμ).add (hgradχμ.smul hFμ)
  have hfμ2 : MemLp f 2 μ := hfμInf.mono_exponent le_top
  have hfμp : MemLp f p.q μ := hfμInf.mono_exponent le_top
  have hgμp : MemLp g p.q μ := hgμInf.mono_exponent le_top
  have hsF : Function.support f ⊆ d.Q := by
    intro z hz
    by_contra hzQ
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hzQ (hsχ h))
    exact hz (by simp [f,hχ0])
  have hsG : Function.support g ⊆ d.Q := by
    intro z hz
    by_contra hzQ
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hzQ (hsχ h))
    have hgrad0 : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z = 0 := by
      apply PiLp.ext
      intro i
      change fderiv ℝ χ z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
      have hznot : z ∉ tsupport χ := fun h => hzQ (hsχ h)
      rw [fderiv_of_notMem_tsupport ℝ hznot, zero_apply]
    exact hz (by simp [g,hχ0,hgrad0])
  have hf2 : MemLp f 2 volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_global_of_support (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
      (hfμ2) hsF
  have hfp : MemLp f p.q volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_global_of_support (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
      (hfμp) hsF
  have hgp : MemLp g p.q volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_global_of_support (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
      (hgμp) hsG
  have hweak : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g := by
    intro i φ hφ hcφ
    let ψ : PParabolic.Space n × ℝ → ℝ := fun z => χ z * φ z
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hχ.mul hφ
    have hcψ : HasCompactSupport ψ := hcχ.mul_right
    have hsψ : tsupport ψ ⊆ d.Q := (tsupport_mul_subset_left).trans hsχ
    let ψQ : PParabolic.Analysis.smoothTestSubmodule d.Q := ⟨ψ, ⟨hψ,hcψ,hsψ⟩⟩
    have hleft0 (z : PParabolic.Space n × ℝ) (hz : z ∉ d.Q) :
        f z * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0 := by
      have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hsχ h))
      simp [f,hχ0]
    have hright0 (z : PParabolic.Space n × ℝ) (hz : z ∉ d.Q) : g z i * φ z = 0 := by
      have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hsχ h))
      have hgrad0 : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z = 0 := by
        apply PiLp.ext
        intro k
        change fderiv ℝ χ z (PParabolic.FunctionSpaces.Internal.basisVec k,0) = 0
        have hznot : z ∉ tsupport χ := fun h => hz (hsχ h)
        rw [fderiv_of_notMem_tsupport ℝ hznot, zero_apply]
      simp [g,hχ0,hgrad0]
    have hprod (z : PParabolic.Space n × ℝ) :
        fderiv ℝ ψ z (PParabolic.FunctionSpaces.Internal.basisVec i,0) =
          χ z * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i,0) +
            φ z * fderiv ℝ χ z (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by
      change fderiv ℝ (χ * φ) z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = _
      rw [fderiv_mul (hχ.differentiable (by simp) |>.differentiableAt)
        (hφ.differentiable (by simp) |>.differentiableAt)]
      simp only [add_apply, smul_apply, smul_eq_mul]
    have hgradcoord (z : PParabolic.Space n × ℝ) :
        (g z).ofLp i * φ z = χ z * ((D.gradient z).ofLp i * φ z) +
          D.F z * (fderiv ℝ χ z (PParabolic.FunctionSpaces.Internal.basisVec i,0) * φ z) := by
      change (χ z • D.gradient z + D.F z •
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z).ofLp i * φ z = _
      simp only [PiLp.add_apply, PiLp.smul_apply]
      change (χ z * (D.gradient z).ofLp i + D.F z *
        (PParabolic.HilbertVec.ofVec (fun k => fderiv ℝ χ z (PParabolic.FunctionSpaces.Internal.basisVec k,0))).ofLp i) * φ z = _
      ring
    let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
      change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
      rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
      exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
    have hμle : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ≤ volume := by
      change (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T) ≤ volume
      rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
      exact Measure.restrict_le_self
    have hφMem : MemLp φ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      (hφ.continuous.memLp_of_hasCompactSupport hcφ).mono_measure hμle
    have hψMem : MemLp ψ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      (hψ.continuous.memLp_of_hasCompactSupport hcψ).mono_measure hμle
    have hχDerivVol : MemLp (fun z => fderiv ℝ χ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) ∞ volume := by
      exact (((hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hcχ.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i,0)))
    have hχDerivMem : MemLp (fun z => fderiv ℝ χ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) ∞
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hχDerivVol.mono_measure hμle
    have hψDerivVol : MemLp (fun z => fderiv ℝ ψ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) ∞ volume := by
      exact (((hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hcψ.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i,0)))
    have hψDerivMem : MemLp (fun z => fderiv ℝ ψ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) ∞
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hψDerivVol.mono_measure hμle
    let _ : ENNReal.HolderTriple ∞ ∞ ∞ := (ENNReal.holderTriple_iff ∞ ∞ ∞).2 (by simp)
    have hA : MemLp (fun z => D.F z * fderiv ℝ ψ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) ∞
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hψDerivMem.mul hF
    have hFφ : MemLp (fun z => D.F z * φ z) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      hφMem.mul hF
    have hB : MemLp (fun z => D.F z * φ z * fderiv ℝ χ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) ∞
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hχDerivMem.mul hFφ
    have hC : MemLp (fun z => (D.gradient z).ofLp i * ψ z) ∞
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hψMem.mul (hG.eval_piLp i)
    have hgProd : MemLp g ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
      change MemLp g ∞ ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
      rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
      exact hgμInf
    have hTarget : MemLp (fun z => (g z).ofLp i * φ z) ∞
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hφMem.mul (hgProd.eval_piLp i)
    have hAint := hA.integrable (by norm_num : 1 ≤ (∞ : ℝ≥0∞))
    have hBint := hB.integrable (by norm_num : 1 ≤ (∞ : ℝ≥0∞))
    have hCint := hC.integrable (by norm_num : 1 ≤ (∞ : ℝ≥0∞))
    have hTargetInt := hTarget.integrable (by norm_num : 1 ≤ (∞ : ℝ≥0∞))
    have hQae : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∈ d.Q := by
      change ∀ᵐ z ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), z ∈ d.Q
      rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
      exact self_mem_ae_restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
    calc
      (∫ z, f z * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) =
          ∫ z in d.Q, f z * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by
        symm
        exact setIntegral_eq_integral_of_forall_compl_eq_zero hleft0
      _ = ∫ z, f z * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i,0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
        change (∫ z, f z * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i,0) ∂volume.restrict d.Q) =
          ∫ z, f z * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)
            ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
        rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
      _ = ∫ z, (D.F z * fderiv ℝ ψ z (PParabolic.FunctionSpaces.Internal.basisVec i,0) -
            D.F z * φ z * fderiv ℝ χ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
        apply integral_congr_ae
        filter_upwards [hQae] with z hz
        dsimp [f]
        rw [hprod z]
        ring
      _ = (∫ z, D.F z * fderiv ℝ ψ z (PParabolic.FunctionSpaces.Internal.basisVec i,0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
            ∫ z, D.F z * φ z * fderiv ℝ χ z (PParabolic.FunctionSpaces.Internal.basisVec i,0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
        integral_sub hAint hBint
      _ = -(∫ z, (D.gradient z).ofLp i * ψ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
            ∫ z, D.F z * φ z * fderiv ℝ χ z (PParabolic.FunctionSpaces.Internal.basisVec i,0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
        rw [hspace i ψQ]
      _ = -(∫ z, (D.gradient z).ofLp i * ψ z +
            D.F z * φ z * fderiv ℝ χ z (PParabolic.FunctionSpaces.Internal.basisVec i,0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
        rw [integral_add hCint hBint]
        ring
      _ = -(∫ z, (g z).ofLp i * φ z ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) := by
        apply congrArg (fun x : ℝ => -x)
        apply integral_congr_ae
        filter_upwards [hQae] with z hz
        rw [hgradcoord z]
        dsimp [ψ]
        ring_nf
      _ = -(∫ z, (g z).ofLp i * φ z ∂volume) := by
        apply congrArg (fun x : ℝ => -x)
        change (∫ z, (g z).ofLp i * φ z
          ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))) =
          ∫ z, (g z).ofLp i * φ z ∂volume
        rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero hright0
  change MemLp f 2 volume ∧ MemLp f p.q volume ∧ MemLp g p.q volume ∧
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g
  exact ⟨hf2,hfp,hgp,hweak⟩

/-- The fixed admissible datum has its identified original gradient in raw local
energy on every open subset of the source cylinder. -/
private theorem sourceDatum_rawEnergyOnOpen {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (U : Set (PParabolic.Space n × ℝ)) (hUQ : closure U ⊆ d.Q) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U D.F D.gradient := by
  classical
  have hUsub : U ⊆ d.Q := subset_closure.trans hUQ
  have hmeasure : volume.restrict U ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    change volume.restrict U ≤ (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact Measure.restrict_mono hUsub le_rfl
  have hF : MemLp D.F ∞ (volume.restrict U) := hD.2.1.mono_measure hmeasure
  have hG : MemLp D.gradient ∞ (volume.restrict U) := hD.2.2.2.1.mono_measure hmeasure
  refine ⟨hF.aestronglyMeasurable,hG.aestronglyMeasurable,?_⟩
  intro V hV hVc a b hab hVU
  have hVQ : closure V ×ˢ Icc a b ⊆ d.Q := hVU.trans hUsub
  have hcompact : IsCompact (closure V ×ˢ Icc a b) := hVc.prod isCompact_Icc
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hcompact
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d) hVQ
  have hone : ∀ z ∈ closure V ×ˢ Icc a b, ∀ᶠ y in 𝓝 z, χ y = 1 :=
    eventually_nhdsSet_iff_forall.mp hχone
  have honePoint (z : PParabolic.Space n × ℝ) (hz : z ∈ closure V ×ˢ Icc a b) : χ z = 1 := by
    have hevt := hone z hz
    have hconst : (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) =ᶠ[𝓝 z] χ :=
      hevt.mono fun _ hy => hy.symm
    have hlim1 : Tendsto (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (𝓝 z) (𝓝 1) :=
      tendsto_const_nhds
    have hlimχ : Tendsto χ (𝓝 z) (𝓝 1) := hlim1.congr' hconst
    have heq := tendsto_nhds_unique hlimχ hχ.continuous.continuousAt
    linarith
  let f : PParabolic.Space n × ℝ → ℝ := fun z => χ z * D.F z
  let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    χ z • D.gradient z + D.F z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z
  have hdata := sourceDatumCutoffSpatialData d D hD χ hχ hcχ hsχ
  dsimp only [f,g] at hdata
  have hderivzero : ∀ z ∈ V ×ˢ Ioo a b,
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z = 0 := by
    intro z hz
    have hzK : z ∈ closure V ×ˢ Icc a b :=
      ⟨subset_closure hz.1,⟨hz.2.1.le,hz.2.2.le⟩⟩
    have hopen : IsOpen (V ×ˢ Ioo a b) := hV.prod isOpen_Ioo
    have hsubset : V ×ˢ Ioo a b ⊆ closure V ×ˢ Icc a b :=
      Set.prod_mono subset_closure Ioo_subset_Icc_self
    have hzinterior : z ∈ interior (closure V ×ˢ Icc a b) :=
      interior_mono hsubset (by simpa [hopen.interior_eq] using hz)
    have hnear : ∀ᶠ y in 𝓝 z, χ y = 1 := by
      have hmem : z ∈ interior (closure V ×ˢ Icc a b) := hzinterior
      filter_upwards [mem_interior_iff_mem_nhds.mp hmem] with y hy
      exact honePoint y hy
    have hconst : (fun _ : PParabolic.Space n × ℝ => (1:ℝ)) =ᶠ[𝓝 z] χ := hnear.mono fun y hy => hy.symm
    apply PiLp.ext
    intro i
    change fderiv ℝ χ z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
    rw [← hconst.fderiv_eq, fderiv_const_apply, zero_apply]
  have hcylinderMeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V a b =
      volume.restrict (V ×ˢ Ioo a b) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hself : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V a b, z ∈ V ×ˢ Ioo a b := by
    rw [hcylinderMeasure]
    exact self_mem_ae_restrict (hV.prod isOpen_Ioo).measurableSet
  have huf : D.F =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V a b] f := by
    filter_upwards [hself] with z hz
    simp [f,honePoint z ⟨subset_closure hz.1,⟨hz.2.1.le,hz.2.2.le⟩⟩]
  have hGg : D.gradient =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V a b] g := by
    filter_upwards [hself] with z hz
    simp [g,honePoint z ⟨subset_closure hz.1,⟨hz.2.1.le,hz.2.2.le⟩⟩,
      hderivzero z hz]
  have hVb : Bornology.IsBounded V := hVc.isBounded.subset subset_closure
  exact rawEnergyOnCylinder_of_spatialDistribution p V hVb a b hab D.F D.gradient f g huf hGg
    hdata.1 hdata.2.1 hdata.2.2.1 hdata.2.2.2

private theorem sourceEnergy_rawEnergy {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) (hs : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections u) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p d.D 0 d.T
      (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u) := by
  classical
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let Vmap : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.Sobolev p hD :=
    ((PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD).toContinuousLinearMap).comp
      ((WithLp.fstL 1 ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hD) (PParabolic.FunctionSpaces.ValueLp d.D)).comp
        (PParabolic.MixedGraph p hD).subtypeL)
  let z : ℝ → PParabolic.Sobolev p hD := fun t =>
    Vmap ((u.value : ℝ → PParabolic.MixedGraph p hD) t)
  have hz : MemLp z p.q (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    exact Vmap.comp_memLp' (Lp.memLp u.value)
  rcases hs with ⟨s⟩
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
          (fun x => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u (x,t)) ∧
      ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
          (fun x => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u (x,t)) := by
    filter_upwards [s.value_sections.holds u.value, s.gradient_sections.holds u.value]
      with t hP hG
    have hv : (z t).val.fst =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD ((u.value : ℝ → PParabolic.MixedGraph p hD) t) := rfl
    have hg : (z t).val.snd =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d ((u.value : ℝ → PParabolic.MixedGraph p hD) t) := by rfl
    constructor
    · filter_upwards [hP] with x hx
      change PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u (x,t) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD ((u.value : ℝ → PParabolic.MixedGraph p hD) t) x at hx
      change PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD
        ((u.value : ℝ → PParabolic.MixedGraph p hD) t) x = PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u (x,t)
      rw [← congrArg (fun f : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => f x) hv]
      exact hx.symm
    · filter_upwards [hG] with x hx
      change PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u (x,t) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d ((u.value : ℝ → PParabolic.MixedGraph p hD) t) x at hx
      change PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
        ((u.value : ℝ → PParabolic.MixedGraph p hD) t) x = PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u (x,t)
      rw [← congrArg (fun f : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => f x) hg]
      exact hx.symm
  have hV : AEStronglyMeasurable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure d.D 0 d.T) := by
    change AEStronglyMeasurable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    exact (Lp.aestronglyMeasurable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u))
  have hG : AEStronglyMeasurable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure d.D 0 d.T) := by
    change AEStronglyMeasurable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    exact (Lp.aestronglyMeasurable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u))
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_of_profile hD
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) z hz hV hG hshare

private theorem sourceEnergy_rawEnergyOnOpen {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) (hs : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections u)
    (U : Set (PParabolic.Space n × ℝ)) (hUQ : closure U ⊆ d.Q) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U
      (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u) := by
  classical
  have hraw := sourceEnergy_rawEnergy d u hs
  have hUsub : U ⊆ d.Q := subset_closure.trans hUQ
  have hmeasure : volume.restrict U ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    change volume.restrict U ≤ (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact Measure.restrict_mono hUsub le_rfl
  refine ⟨(Lp.aestronglyMeasurable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u)).mono_measure hmeasure,
    (Lp.aestronglyMeasurable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u)).mono_measure hmeasure, ?_⟩
  intro V hV hVc a b hab hVU
  have hboxQ : closure V ×ˢ Icc a b ⊆ d.Q := by
    intro z hz
    exact hUQ (subset_closure (hVU hz))
  by_cases hVne : V.Nonempty
  · have hVsub : V ⊆ d.D := by
      intro x hx
      have ht : a < (a + b) / 2 ∧ (a + b) / 2 < b := by
        constructor <;> nlinarith [hab]
      have hz : (x, (a + b) / 2) ∈ closure V ×ˢ Icc a b :=
        ⟨subset_closure hx, ⟨le_of_lt ht.1, le_of_lt ht.2⟩⟩
      exact (hboxQ hz).1
    have htime : Ioo a b ⊆ Ioo 0 d.T := by
      intro t ht
      obtain ⟨x, hx⟩ := hVne
      have hz : (x,t) ∈ closure V ×ˢ Icc a b :=
        ⟨subset_closure hx, Ioo_subset_Icc_self ht⟩
      exact (hboxQ hz).2
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hraw) hVsub htime)
  · have hVempty : V = ∅ := Set.not_nonempty_iff_eq_empty.mp hVne
    refine ⟨?_, ?_, ?_⟩
    · simp [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, hVempty]
    · simp [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, hVempty]
    · filter_upwards with t
      intro i φ hφ hφc hφV
      simp [hVempty]

private theorem rawEnergyOnOpen_add {n : ℕ} {p : PParabolic.Exponent}
    (U : Set (PParabolic.Space n × ℝ))
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u Gu)
    (hv : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v Gv) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => u z + v z)
      (fun z => Gu z + Gv z) := by
  classical
  refine ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, ?_⟩
  intro D hD hDc a b hab hDU
  have hDb : Bornology.IsBounded D := hDc.isBounded.subset subset_closure
  have hU := hu.2.2 D hD hDc a b hab hDU
  have hV := hv.2.2 D hD hDc a b hab hDU
  refine ⟨hU.value_memLp.add hV.value_memLp,
    hU.gradient_memLp.add hV.gradient_memLp, ?_⟩
  let _ : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hU.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p hV.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p hU.gradient_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p hV.gradient_memLp,
    hU.weakGradient, hV.weakGradient] with t huL hvL hGu hGv hwu hwv
  have hsum := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hD p huL hvL
    (fun i => hGu.eval_piLp i) (fun i => hGv.eval_piLp i) hwu hwv
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hsum))
  · exact Eventually.of_forall fun x => by dsimp
  · intro i
    exact Eventually.of_forall fun x => by
      change (Gu (x,t)).ofLp i + (Gv (x,t)).ofLp i =
        (Gu (x,t) + Gv (x,t)).ofLp i
      simp only [PiLp.add_apply]

private theorem sourceTestZeroOutside {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} (φ : PParabolic.Analysis.smoothTestSubmodule U)
    {z : PParabolic.Space n × ℝ} (hz : z ∉ U) :
    φ.val z = 0 ∧ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z = 0 ∧
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z = 0 := by
  have ht : z ∉ tsupport φ.val := fun h => hz (φ.property.2.2 h)
  refine ⟨image_eq_zero_of_notMem_tsupport ht, ?_, ?_⟩
  · change fderiv ℝ φ.val z (0,1) = 0
    rw [fderiv_of_notMem_tsupport ℝ ht, zero_apply]
  · apply PiLp.ext
    intro i
    change fderiv ℝ φ.val z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
    rw [fderiv_of_notMem_tsupport ℝ ht, zero_apply]

private theorem integral_cData_to_theta {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘQ : Θ ⊆ d.Q)
    (f : PParabolic.Space n × ℝ → ℝ) (hf : ∀ z ∉ Θ, f z = 0) :
    (∫ z, f z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) = ∫ z in Θ, f z := by
  change (∫ z, f z ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))) = _
  rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
  calc
    (∫ z in d.Q, f z ∂volume) = ∫ z, f z ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (by
        intro z hz
        exact hf z (fun hΘ => hz (hΘQ hΘ)))
    _ = ∫ z in Θ, f z ∂volume :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hf).symm

private theorem sourceDatum_residualEquation_onTheta {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘQ : Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (φ : PParabolic.Analysis.smoothTestSubmodule Θ) :
    (∫ z in Θ, D.residual z * φ.val z) =
      ∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p D.F D.gradient φ.val z := by
  rcases hD with ⟨_,_,_,_,_,_,_,hresid⟩
  let ψ : PParabolic.Analysis.smoothTestSubmodule d.Q := PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest hΘQ φ
  have heq := hresid ψ
  have hreszero : ∀ z ∉ Θ, D.residual z * φ.val z = 0 := by
    intro z hz
    rw [(sourceTestZeroOutside φ hz).1, mul_zero]
  have hbasezero : ∀ z ∉ Θ,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p D.F D.gradient φ.val z = 0 := by
    intro z hz
    obtain ⟨hφ,ht,hg⟩ := sourceTestZeroOutside φ hz
    simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, ht, hg]
  have hres := integral_cData_to_theta d Θ hΘQ
    (fun z => D.residual z * ψ.val z) (by
      intro z hz
      exact hreszero z hz)
  have hbase := integral_cData_to_theta d Θ hΘQ
    (fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p D.F D.gradient ψ.val z) (by
      intro z hz
      exact hbasezero z hz)
  calc
    (∫ z in Θ, D.residual z * φ.val z) =
        ∫ z, D.residual z * ψ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
          simpa only [ψ, PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest] using hres.symm
    _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p D.F D.gradient ψ.val z
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := heq
    _ = ∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p D.F D.gradient φ.val z := by
          simpa only [ψ, PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand] using hbase

/-- The tested upper and lower residual chains. -/
private def sourceUpperResidualAt {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Θ : Set (PParabolic.Space n × ℝ)) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ (φ : PParabolic.Analysis.smoothTestSubmodule Θ), (∀ z, 0 ≤ φ.val z) →
    ((∫ z in Θ, D.residual z * φ.val z) +
        (∫ z in Θ, c.h * φ.val z) +
        (∫ z in Θ, c.q.val z * φ.val z) = 0) ∧
    ((∫ z in Θ, D.residual z * φ.val z) +
        (∫ z in Θ, c.h * φ.val z) +
        (∫ z in Θ, c.q.val z * φ.val z) ≤
      ∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
        (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperGradient D c W H ns m)
        φ.val z)

private def sourceUpperResidualChainBody {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Θ : Set (PParabolic.Space n × ℝ)) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) : Prop :=
  ∀ m, sourceUpperResidualAt d Θ D c W H ns m

private def sourceLowerResidualChainBody {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) : Prop :=
  ∀ j (φ : PParabolic.Analysis.smoothTestSubmodule Θ),
    (∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
      (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient D c W ns wt j)
      φ.val z) =
      (∫ z in Θ, D.residual z * φ.val z) +
        (∫ z in Θ, c.h * φ.val z) -
        ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest (subset_closure.trans hΘQ) φ) +
        (∫ z in Θ, c.q.val z * φ.val z) ∧
    ((∫ z in Θ, D.residual z * φ.val z) +
        (∫ z in Θ, c.h * φ.val z) -
        ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest (subset_closure.trans hΘQ) φ) +
        (∫ z in Θ, c.q.val z * φ.val z)) =
      -ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest (subset_closure.trans hΘQ) φ) ∧
    ((∀ z, 0 ≤ φ.val z) →
      -ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest (subset_closure.trans hΘQ) φ) ≤ 0)

/-- Assuming `hD` gives an admissible datum and `hc`, `hpositive`, and `hnegative` give the correction
properties, the fixed upper competitor satisfies the raw weak supersolution inequality. -/
private theorem source_upper_weak_supersolution {n : ℕ} (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘQ : closure Θ ⊆ d.Q) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
    (hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
    (hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms) :
    ∀ m, PParabolic.IsWeakSupersolutionWith p Θ
      (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperGradient D c W H ns m) ∧
    ((∀ (φ : PParabolic.Analysis.smoothTestSubmodule Θ), (∀ z, 0 ≤ φ.val z) →
      (∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
        (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperGradient D c W H ns m) φ.val z) =
        (∫ z in Θ, D.residual z * φ.val z) +
        (∫ z in Θ, c.h * φ.val z) +
        (∫ z in Θ, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.q (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H)
          (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 φ.val z) +
        (∫ z in Θ, c.q.val z * φ.val z)) ∧
      (∀ (φ : PParabolic.Analysis.smoothTestSubmodule Θ), (∀ z, 0 ≤ φ.val z) →
        ((∫ z in Θ, D.residual z * φ.val z) +
            (∫ z in Θ, c.h * φ.val z) +
            (∫ z in Θ, c.q.val z * φ.val z) = 0) ∧
          ((∫ z in Θ, D.residual z * φ.val z) +
              (∫ z in Θ, c.h * φ.val z) +
              (∫ z in Θ, c.q.val z * φ.val z) ≤
            ∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperGradient D c W H ns m)
              φ.val z))) := by
  classical
  rcases hpositive with ⟨_,_,_,_,_,_,hpositiveEq,_,_,_,_,_,_⟩
  have hnegativeSections := hnegative.2.1
  have hnegativeInequality := hnegative.2.2.1
  have hnegativeEqW := hnegative.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hD with ⟨hFcont,hF,hDt,hGrad,hResidual,hTimeEq,hSpaceEq,hResidualEq⟩
  have hΘsub : Θ ⊆ d.Q := subset_closure.trans hΘQ
  have hΘmeasure : volume.restrict Θ ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    change volume.restrict Θ ≤ (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact Measure.restrict_mono hΘsub le_rfl
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
  let _ : IsFiniteMeasure (volume.restrict Θ) :=
    isFiniteMeasure_of_le (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) hΘmeasure
  have hRawF := sourceDatum_rawEnergyOnOpen d D
    ⟨hFcont,hF,hDt,hGrad,hResidual,hTimeEq,hSpaceEq,hResidualEq⟩ Θ hΘQ
  have hRawH : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Θ
      (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H) (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H) := hpositiveEq.1
  have hRawAll (m : ℕ) : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Θ
      (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperGradient D c W H ns m) := by
    have hRawW : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Θ
        (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2)
        (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2) := by
      exact sourceEnergy_rawEnergyOnOpen d (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2
        (hnegativeSections 0 m |>.2.2.1) Θ hΘQ
    have hRawFH := rawEnergyOnOpen_add Θ D.F (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H) D.gradient
      (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H) hRawF hRawH
    have hRaw := rawEnergyOnOpen_add Θ
      (fun z => D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z)
      (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2)
      (fun z => D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z)
      (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2) hRawFH hRawW
    change PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Θ
      (fun z => D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z +
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z)
      (fun z => D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z +
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z)
    exact hRaw
  intro m
  have hProof : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Θ,
      (∀ z, 0 ≤ φ.val z) →
      (0 ≤ ∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperGradient D c W H ns m) φ.val z) ∧
      (∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
        (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperGradient D c W H ns m) φ.val z) =
        (∫ z in Θ, D.residual z * φ.val z) +
        (∫ z in Θ, c.h * φ.val z) +
        (∫ z in Θ, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.q (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H)
          (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 φ.val z) +
        (∫ z in Θ, c.q.val z * φ.val z) ∧
      (((∫ z in Θ, D.residual z * φ.val z) +
          (∫ z in Θ, c.h * φ.val z) +
          (∫ z in Θ, c.q.val z * φ.val z) = 0) ∧
        ((∫ z in Θ, D.residual z * φ.val z) +
          (∫ z in Θ, c.h * φ.val z) +
          (∫ z in Θ, c.q.val z * φ.val z) ≤
        ∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperGradient D c W H ns m)
          φ.val z)) := by
    intro φ hφ
    let φQ : PParabolic.Analysis.smoothTestSubmodule d.Q := PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest hΘsub φ
    let pair : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d × PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d := PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m
    let a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H
    let base : PParabolic.Space n × ℝ → ℝ :=
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p D.F D.gradient φ.val
    let incH : PParabolic.Space n × ℝ → ℝ := fun z =>
      -PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z) - PParabolic.Equation.pFlux p (D.gradient z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
    let eqW : PParabolic.Space n × ℝ → ℝ :=
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.q a pair.2 φQ.val
    let qφ : PParabolic.Space n × ℝ → ℝ := fun z => c.q.val z * φ.val z
    have hφQval : φQ.val = φ.val := rfl
    let incW : PParabolic.Space n × ℝ → ℝ := fun z =>
      -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue pair.2 z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z +
          PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient pair.2 z) -
          PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
    have hBaseInt : Integrable base (volume.restrict Θ) :=
      hRawF.integrable_weakIntegrand hΘ φ
    have hHInt : Integrable incH (volume.restrict Θ) := by
      simpa only [incH] using (hpositiveEq.2 φ).1
    have hQInt : Integrable qφ (volume.restrict Θ) := by
      simpa only [qφ] using (hnegativeEqW.2 φ).2.1
    have hEqFullInt : Integrable eqW (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
      simpa only [eqW, a, pair] using
        ((hnegativeInequality 0 m φQ (fun z => hφ z)).2.1)
    have hEqZero : ∀ z ∉ Θ, eqW z = 0 := by
      intro z hz
      obtain ⟨hφz,ht,hg⟩ := sourceTestZeroOutside φ hz
      simp [eqW, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand, φQ, PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest, ht, hg, hφz]
    have hEqIntegral := integral_cData_to_theta d Θ hΘsub eqW hEqZero
    have hEqThetaInt : Integrable eqW (volume.restrict Θ) :=
      hEqFullInt.mono_measure hΘmeasure
    have hWpoint : incW =ᵐ[volume.restrict Θ] (fun z => eqW z + qφ z) := by
      filter_upwards [ae_mono hΘmeasure (Lp.coeFn_add D.gradient (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H))]
        with z hbg
      have hbgz : PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H z = D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z := by
        dsimp [PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit]
        exact hbg
      simp only [incW, eqW, qφ, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand, a, pair]
      rw [hbgz, hφQval]
      ring
    have hWInt : Integrable incW (volume.restrict Θ) := by
      apply (hEqThetaInt.add hQInt).congr
      exact hWpoint.symm
    have hResidualEq := sourceDatum_residualEquation_onTheta d Θ hΘsub D
      ⟨hFcont,hF,hDt,hGrad,hResidual,hTimeEq,hSpaceEq,hResidualEq⟩ φ
    have hφ1 : MemLp φ.val 1 (volume.restrict Θ) := by
      exact (φ.property.1.continuous.memLp_of_hasCompactSupport
        (μ := volume) φ.property.2.1).restrict Θ
    have hResidualInt : Integrable (fun z => D.residual z * φ.val z)
        (volume.restrict Θ) :=
      (hResidual.mono_measure hΘmeasure).integrable_mul hφ1
    have hConstInt : Integrable (fun z => c.h * φ.val z) (volume.restrict Θ) :=
      (hφ1.integrable (by norm_num : (1:ℝ≥0∞) ≤ 1)).const_mul c.h
    have hCancel : (∫ z in Θ, qφ z) =
        -((∫ z in Θ, D.residual z * φ.val z) + ∫ z in Θ, c.h * φ.val z) := by
      calc
        (∫ z in Θ, qφ z) =
            ∫ z in Θ, -(D.residual z * φ.val z + c.h * φ.val z) := by
              apply integral_congr_ae
              filter_upwards [ae_mono hΘmeasure hc.2.2.1] with z hz
              simp only [qφ]
              rw [hz.1]
              ring
        _ = -(∫ z in Θ, D.residual z * φ.val z + c.h * φ.val z) := by
              rw [integral_neg]
        _ = -((∫ z in Θ, D.residual z * φ.val z) + ∫ z in Θ, c.h * φ.val z) := by
              rw [integral_add hResidualInt hConstInt]
    have hEqNonneg (hφ : ∀ z, 0 ≤ φ.val z) : 0 ≤ ∫ z in Θ, eqW z := by
      rw [← hEqIntegral]
      simpa only [eqW, a, pair] using
        ((hnegativeInequality 0 m φQ (fun z => hφ z)).2.2.2)
    have hHidentity : (∫ z in Θ, incH z) = ∫ z in Θ, c.h * φ.val z := by
      simpa only [incH] using (hpositiveEq.2 φ).2
    have hWidentity : (∫ z in Θ, incW z) =
        (∫ z in Θ, eqW z) + ∫ z in Θ, qφ z := by
      calc
        (∫ z in Θ, incW z) = ∫ z in Θ, eqW z + qφ z := by
          apply integral_congr_ae
          exact hWpoint
        _ = _ := integral_add hEqThetaInt hQInt
    have hpoint (z : PParabolic.Space n × ℝ) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m)
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperGradient D c W H ns m) φ.val z =
          base z + incH z + incW z := by
      have hflux' : PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z +
          PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient pair.2 z) =
          PParabolic.Equation.pFlux p (D.gradient z) +
            (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z) - PParabolic.Equation.pFlux p (D.gradient z)) +
            (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z +
              PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient pair.2 z) -
              PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z)) := by
        abel
      change
        -(D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue pair.2 z) *
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z +
            PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient pair.2 z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) =
        (-D.F z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (D.gradient z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) +
        (-PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z) - PParabolic.Equation.pFlux p (D.gradient z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) +
        (-PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue pair.2 z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z +
            PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient pair.2 z) - PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z))
      rw [hflux']
      simp only [inner_add_left, inner_sub_left]
      ring
    have hTotal :
        (∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperGradient D c W H ns m) φ.val z) =
          (∫ z in Θ, base z) + (∫ z in Θ, incH z) + (∫ z in Θ, incW z) := by
      calc
        _ = ∫ z in Θ, base z + incH z + incW z := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall hpoint
        _ = (∫ z in Θ, (base z + incH z)) + ∫ z in Θ, incW z :=
          integral_add (hBaseInt.add hHInt) hWInt
        _ = _ := by rw [integral_add hBaseInt hHInt]
    have hResidualHqZero :
        (∫ z in Θ, D.residual z * φ.val z) +
          (∫ z in Θ, c.h * φ.val z) + (∫ z in Θ, qφ z) = 0 := by
      rw [hCancel]
      ring
    have hWeakEqualsEqW :
        (∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperGradient D c W H ns m)
          φ.val z) = ∫ z in Θ, eqW z := by
      calc
        _ = (∫ z in Θ, D.residual z * φ.val z) +
            (∫ z in Θ, c.h * φ.val z) +
            (∫ z in Θ, eqW z) + (∫ z in Θ, qφ z) := by
              rw [hTotal, hResidualEq, hHidentity, hWidentity]
              ring
        _ = ∫ z in Θ, eqW z := by rw [hCancel]; ring
    have hResidualHqLeWeak :
        (∫ z in Θ, D.residual z * φ.val z) +
          (∫ z in Θ, c.h * φ.val z) + (∫ z in Θ, qφ z) ≤
          ∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperGradient D c W H ns m)
            φ.val z := by
      rw [hResidualHqZero, hWeakEqualsEqW]
      exact hEqNonneg hφ
    refine ⟨?_, ⟨?_, ⟨hResidualHqZero, hResidualHqLeWeak⟩⟩⟩
    · 
      calc
        0 ≤ ∫ z in Θ, eqW z := hEqNonneg hφ
        _ = (∫ z in Θ, D.residual z * φ.val z) +
            (∫ z in Θ, c.h * φ.val z) +
            (∫ z in Θ, eqW z) + (∫ z in Θ, qφ z) := by
              rw [hCancel]
              ring
        _ = (∫ z in Θ, base z) + (∫ z in Θ, incH z) + (∫ z in Θ, incW z) := by
              rw [← hResidualEq, hHidentity, hWidentity]
              ring
        _ = ∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperGradient D c W H ns m) φ.val z :=
              hTotal.symm
    · calc
        (∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperGradient D c W H ns m) φ.val z) =
            (∫ z in Θ, base z) + (∫ z in Θ, incH z) + (∫ z in Θ, incW z) := hTotal
        _ = (∫ z in Θ, D.residual z * φ.val z) +
            (∫ z in Θ, c.h * φ.val z) +
            (∫ z in Θ, eqW z) + (∫ z in Θ, qφ z) := by
              rw [hResidualEq, hHidentity, hWidentity]
              ring
        _ = (∫ z in Θ, D.residual z * φ.val z) +
            (∫ z in Θ, c.h * φ.val z) +
            (∫ z in Θ, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.q (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H)
              (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 φ.val z) +
            (∫ z in Θ, c.q.val z * φ.val z) := by
                simp only [eqW, qφ, a, pair, hφQval]
  refine ⟨⟨hRawAll m, ?_⟩, ⟨?_, ?_⟩⟩
  · intro φ hφ
    exact (hProof φ hφ).1
  · intro φ hφ
    exact (hProof φ hφ).2.1
  · intro φ hφ
    exact (hProof φ hφ).2.2

/-- Assuming `hD` gives an admissible datum and `hc`, `hpositive`, and `hnegative` give the correction
properties, the fixed lower competitor satisfies the equation with the same reaction functional. -/
private theorem source_lower_reaction_equation {n : ℕ} (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘQ : closure Θ ⊆ d.Q) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
    (hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
    (hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms) :
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerReactionBody d Θ hΘQ D c W ns ν wt ∧
      (∀ j (φ : PParabolic.Analysis.smoothTestSubmodule Θ), (∀ z, 0 ≤ φ.val z) →
        -ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest (subset_closure.trans hΘQ) φ) ≤ 0) := by
  classical
  rcases hpositive with ⟨_, _, _, _, hpositiveFunctional, _, _, _, _, _, _, _, _⟩
  rcases hnegative with
    ⟨_, hnegativeSections, _, _, _, _, _, _, _, _, hwtEquations, _, _, _, _, _, _, _⟩
  rcases hD with ⟨hFcont,hF,hDt,hGrad,hResidual,hTimeEq,hSpaceEq,hResidualEq⟩
  have hΘsub : Θ ⊆ d.Q := subset_closure.trans hΘQ
  have hΘmeasure : volume.restrict Θ ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    change volume.restrict Θ ≤ (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact Measure.restrict_mono hΘsub le_rfl
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
  let _ : IsFiniteMeasure (volume.restrict Θ) :=
    isFiniteMeasure_of_le (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) hΘmeasure
  have hResidualEqOn := sourceDatum_residualEquation_onTheta d Θ hΘsub D
    ⟨hFcont,hF,hDt,hGrad,hResidual,hTimeEq,hSpaceEq,hResidualEq⟩
  have hφ1 (φ : PParabolic.Analysis.smoothTestSubmodule Θ) :
      MemLp φ.val 1 (volume.restrict Θ) := by
    exact (φ.property.1.continuous.memLp_of_hasCompactSupport
      (μ := volume) φ.property.2.1).restrict Θ
  have hResidualInt (φ : PParabolic.Analysis.smoothTestSubmodule Θ) :
      Integrable (fun z => D.residual z * φ.val z) (volume.restrict Θ) :=
    (hResidual.mono_measure hΘmeasure).integrable_mul (hφ1 φ)
  have hConstInt (φ : PParabolic.Analysis.smoothTestSubmodule Θ) :
      Integrable (fun z => c.h * φ.val z) (volume.restrict Θ) :=
    ((hφ1 φ).integrable (by norm_num : (1:ℝ≥0∞) ≤ 1)).const_mul c.h
  refine ⟨?_, ?_⟩
  · intro j φ
    let φQ : PParabolic.Analysis.smoothTestSubmodule d.Q := PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest hΘsub φ
    let incP : PParabolic.Space n × ℝ → ℝ := fun z =>
      -PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j) z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (D.gradient z +
          PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z) -
          PParabolic.Equation.pFlux p (D.gradient z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
    let incW : PParabolic.Space n × ℝ → ℝ := fun z =>
      -PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (D.gradient z +
          PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z +
          PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) z) -
          PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
    let incWSource : PParabolic.Space n × ℝ → ℝ := fun z =>
      -PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j z +
          PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) z) - PParabolic.Equation.pFlux p (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
    let qφ : PParabolic.Space n × ℝ → ℝ := fun z => c.q.val z * φ.val z
    have hφQval : φQ.val = φ.val := rfl
    have hincPFull : Integrable (fun z =>
        -PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j) z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φQ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (D.gradient z +
          PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z) -
          PParabolic.Equation.pFlux p (D.gradient z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φQ.val z))
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := (hpositiveFunctional.2 (ns j) φQ).1
    have hincPZero : ∀ z ∉ Θ,
        (-PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j) z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φQ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (D.gradient z +
          PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z) -
          PParabolic.Equation.pFlux p (D.gradient z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φQ.val z)) = 0 := by
      intro z hz
      obtain ⟨hφz,ht,hg⟩ := sourceTestZeroOutside φ hz
      rw [hφQval, ht, hg]
      simp
    have hincPFullEq := (hpositiveFunctional.2 (ns j) φQ).2
    have hincPInt : Integrable incP (volume.restrict Θ) := by
      have hfull := hincPFull.mono_measure hΘmeasure
      apply hfull.congr
      filter_upwards [] with z
      simp only [incP, φQ, PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest]
    have hincPIntegral :
        (∫ z in Θ, incP z) = (∫ z in Θ, c.h * φ.val z) - ν (ns j) φQ := by
      have hglobal := integral_cData_to_theta d Θ hΘsub
        (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j) z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φQ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (D.gradient z +
            PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z) -
            PParabolic.Equation.pFlux p (D.gradient z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φQ.val z))
        hincPZero
      have hConstGlobal :
          (∫ z, c.h * φQ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) = ∫ z in Θ, c.h * φ.val z := by
        apply integral_cData_to_theta d Θ hΘsub (fun z => c.h * φQ.val z)
        intro z hz
        obtain ⟨hφz,_,_⟩ := sourceTestZeroOutside φ hz
        simp [hφQval, hφz]
      calc
        (∫ z in Θ, incP z) =
            ∫ z, (-PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j) z *
              PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φQ.val z +
              inner ℝ (PParabolic.Equation.pFlux p (D.gradient z +
                PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z) -
                PParabolic.Equation.pFlux p (D.gradient z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φQ.val z))
              ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
                simpa only [incP, φQ, PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest] using hglobal.symm
        _ = (∫ z, c.h * φQ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) - ν (ns j) φQ := hincPFullEq
        _ = _ := by rw [hConstGlobal]
    have hincWData := hwtEquations j
    have hincWSourceInt : Integrable incWSource (volume.restrict Θ) := by
      simpa only [incWSource] using (hincWData.2 φ).1
    have hqInt : Integrable qφ (volume.restrict Θ) := by
      simpa only [qφ] using (hincWData.2 φ).2.1
    have hbackground : PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j =ᵐ[volume.restrict Θ]
        (fun z => D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z) := by
      filter_upwards [ae_mono hΘmeasure
        (Lp.coeFn_add D.gradient (PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j)))]
        with z hz
      dsimp [PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt, PParabolic.Perron.Internal.Resolutivity.Argument.backgroundSequence]
      exact hz
    have hincWSourceEq : incWSource =ᵐ[volume.restrict Θ] incW := by
      filter_upwards [hbackground] with z hz
      simp only [incWSource, incW]
      rw [hz]
    have hincWInt : Integrable incW (volume.restrict Θ) := by
      exact hincWSourceInt.congr hincWSourceEq
    have hWIntegral : (∫ z in Θ, incW z) = ∫ z in Θ, qφ z := by
      calc
        (∫ z in Θ, incW z) = ∫ z in Θ, incWSource z :=
          integral_congr_ae hincWSourceEq.symm
        _ = ∫ z in Θ, qφ z := by
          simpa only [incWSource, qφ] using (hincWData.2 φ).2.2
    have hResidualIntegral := hResidualEqOn φ
    have hCancel : (∫ z in Θ, qφ z) =
        -((∫ z in Θ, D.residual z * φ.val z) +
          ∫ z in Θ, c.h * φ.val z) := by
      calc
        (∫ z in Θ, qφ z) =
            ∫ z in Θ, -(D.residual z * φ.val z + c.h * φ.val z) := by
              apply integral_congr_ae
              filter_upwards [ae_mono hΘmeasure hc.2.2.1] with z hz
              simp only [qφ]
              rw [hz.1]
              ring
        _ = -(∫ z in Θ, D.residual z * φ.val z + c.h * φ.val z) := by
              rw [integral_neg]
        _ = _ := by rw [integral_add (hResidualInt φ) (hConstInt φ)]
    have hPResidual :
        (∫ z in Θ, incP z) =
          (∫ z in Θ, c.h * φ.val z) - ν (ns j) φQ := hincPIntegral
    have hpoint (z : PParabolic.Space n × ℝ) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j)
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient D c W ns wt j) φ.val z =
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p D.F D.gradient φ.val z + incP z + incW z := by
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue,
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient, incP, incW]
      have hflux : PParabolic.Equation.pFlux p (D.gradient z +
          PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z +
          PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) z) =
          PParabolic.Equation.pFlux p (D.gradient z) +
            (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z) -
              PParabolic.Equation.pFlux p (D.gradient z)) +
            (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z +
              PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) z) -
              PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z)) := by
        abel
      rw [hflux]
      simp only [inner_add_left, inner_sub_left]
      ring
    have hRawF := sourceDatum_rawEnergyOnOpen d D
      ⟨hFcont,hF,hDt,hGrad,hResidual,hTimeEq,hSpaceEq,hResidualEq⟩ Θ hΘQ
    have hbase := hRawF.integrable_weakIntegrand hΘ φ
    have hTotalInt : Integrable
        (fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient D c W ns wt j) φ.val z)
        (volume.restrict Θ) := by
      have hadd := (hbase.add hincPInt).add hincWInt
      apply hadd.congr
      exact Filter.Eventually.of_forall (fun z => (hpoint z).symm)
    refine ⟨hTotalInt, ?_⟩
    have htotal :
        (∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient D c W ns wt j) φ.val z) =
          (∫ z in Θ, D.residual z * φ.val z) +
            (∫ z in Θ, incP z) + (∫ z in Θ, incW z) := by
      calc
        _ = ∫ z in Θ,
            ((PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p D.F D.gradient φ.val z + incP z) + incW z) := by
              apply integral_congr_ae
              filter_upwards [] with z
              rw [hpoint z]
        _ = (∫ z in Θ, ((PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p D.F D.gradient φ.val z) + incP z)) +
              (∫ z in Θ, incW z) := integral_add (hbase.add hincPInt) hincWInt
        _ = ((∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p D.F D.gradient φ.val z) +
              (∫ z in Θ, incP z)) + (∫ z in Θ, incW z) := by
                rw [integral_add hbase hincPInt]
        _ = (∫ z in Θ, D.residual z * φ.val z) +
              (∫ z in Θ, incP z) + (∫ z in Θ, incW z) := by
                rw [hResidualIntegral]
    calc
      (∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient D c W ns wt j) φ.val z)
          = (∫ z in Θ, D.residual z * φ.val z) +
            ((∫ z in Θ, c.h * φ.val z) - ν (ns j) φQ) +
            (∫ z in Θ, qφ z) := by
              rw [htotal, hResidualIntegral, hPResidual, hWIntegral]
      _ = -ν (ns j) φQ := by rw [hCancel]; ring
  · intro j φ hφ
    have hφQ : ∀ z, 0 ≤ (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest hΘsub φ).val z := by
      intro z
      exact hφ z
    exact neg_nonpos.mpr (hpositiveFunctional.1 (ns j)
      (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest hΘsub φ) hφQ)

private theorem sourceLowerRawEnergy {n : ℕ} (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
    (hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
    (hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms) :
    ∀ j, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Θ
      (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient D c W ns wt j) := by
  classical
  rcases hpositive with ⟨_, hposFinite, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hnegative with
    ⟨_, _, _, _, _, _, _, _, _, _, hwtEquations, _, _, _, _, _, _, _⟩
  rcases hD with ⟨hFcont,hF,hDt,hGrad,hResidual,hTimeEq,hSpaceEq,hResidualEq⟩
  have hRawF := sourceDatum_rawEnergyOnOpen d D
    ⟨hFcont,hF,hDt,hGrad,hResidual,hTimeEq,hSpaceEq,hResidualEq⟩ Θ hΘQ
  have hRawFData : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Θ D.F D.gradient := by
    simpa only using hRawF
  intro j
  have hRawP : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Θ
      (PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j))
      (PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j)) := by
    have hu := (hposFinite (ns j)).2.2
    have hΘsub : Θ ⊆ d.Q := subset_closure.trans hΘQ
    refine ⟨hu.1.mono_measure (Measure.restrict_mono hΘsub le_rfl),
      hu.2.1.mono_measure (Measure.restrict_mono hΘsub le_rfl), ?_⟩
    intro U hU hUc a b hab hUΘ
    exact hu.2.2 U hU hUc a b hab (hUΘ.trans hΘsub)
  have hRawWt : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Θ
      (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j)) (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j)) := (hwtEquations j).1
  have hRawFPos := rawEnergyOnOpen_add Θ D.F
    (PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j)) D.gradient
    (PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j)) hRawFData hRawP
  have hRawAll := rawEnergyOnOpen_add Θ
    (fun z => D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j) z)
    (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j))
    (fun z => D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z)
    (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j)) hRawFPos hRawWt
  change PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Θ
    (fun z => D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j) z +
      PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z)
    (fun z => D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z +
      PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) z)
  exact hRawAll

private theorem sourceCompetitorBounds {n : ℕ} (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ)
    (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
    (hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
    (hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms) :
    (∀ m, ∃ B : ℝ, ∀ᵐ z ∂volume.restrict Θ,
      |PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m z| ≤ B) ∧
    (∀ j, ∃ B : ℝ, ∀ᵐ z ∂volume.restrict Θ,
      |PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j z| ≤ B) := by
  classical
  rcases hD with ⟨hFcont, _, _, _, _, _, _, _⟩
  obtain ⟨BF, hBF, hFclosure⟩ :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d D.F hFcont
  have hQae : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∈ d.Q := by
    change ∀ᵐ z ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), z ∈ d.Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact ae_restrict_mem (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
  have hΘsub : Θ ⊆ d.Q := subset_closure.trans hΘQ
  have hΘmeasure : volume.restrict Θ ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    change volume.restrict Θ ≤ (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact Measure.restrict_mono hΘsub le_rfl
  have hFbound : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, |D.F z| ≤ BF := by
    filter_upwards [hQae] with z hz
    simpa only [Real.norm_eq_abs] using hFclosure z (subset_closure hz)
  have hMpos : 0 < c.M := by
    have hmax : 0 < max c.h (PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) :=
      lt_of_lt_of_le hc.2.1 (le_max_left _ _)
    linarith [hc.2.2.2.1, mul_pos d.T_pos hmax]
  have hHtoM : c.h * d.T ≤ c.M := by
    calc
      c.h * d.T = d.T * c.h := by ring
      _ ≤ d.T * max c.h (PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) d.T_pos.le
      _ ≤ c.M := by linarith [hc.2.2.2.1]
  have hForceToM : d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q ≤ c.M := by
    calc
      d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q ≤ d.T * max c.h (PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) d.T_pos.le
      _ ≤ c.M := by linarith [hc.2.2.2.1]
  have hposLim : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H :=
    hpositive.2.2.1
  have hHbound : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, |PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z| ≤ c.M := by
    filter_upwards [hQae, hposLim.2.1] with z hzQ hz
    have hQ : z ∈ d.D ×ˢ Ioo (0 : ℝ) d.T := by
      change z ∈ d.D ×ˢ Ioo 0 d.T at hzQ
      exact hzQ
    have ht : z.2 ≤ d.T := hQ.2.2.le
    rw [abs_of_nonneg hz.2.2.2.1]
    calc
      PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z ≤ c.h * z.2 := hz.2.2.2.2
      _ ≤ c.h * d.T := mul_le_mul_of_nonneg_left ht hc.2.1.le
      _ ≤ c.M := hHtoM
  have hcuts := hc.2.2.2.2.1
  have hρprops (k : ℕ) :
      c.ρ k = (fun z => 1 - ∏ i ∈ Finset.range k, (1 - c.η i z)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (c.ρ k) ∧ HasCompactSupport (c.ρ k) ∧
      tsupport (c.ρ k) ⊆ Θ ∧ ∀ z, c.ρ k z ∈ Icc 0 1 :=
    hcuts.2.2.2.2.1 k
  have hPosbound (k : ℕ) :
      ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        |PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient k z| ≤ c.M := by
    filter_upwards [hposLim.2.1] with z hz
    have hp := (hz.1 k)
    have hρ := (hρprops k).2.2.2.2 z
    have hpos : PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient k z ≤ c.M := by
      calc
        PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient k z ≤ c.M * c.ρ k z := hp.2.1
        _ ≤ c.M := by nlinarith [hMpos.le, hρ.2]
    rw [abs_of_nonneg hp.1]
    exact hpos
  have hWtbound (j : ℕ) :
      ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, |PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z| ≤ c.M := by
    filter_upwards [hnegative.2.2.2.2.2.2.1 j] with z hz
    have hAbs : |PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z| ≤ d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q := by
      rw [abs_of_nonpos hz.2]
      linarith [hz.1]
    exact hAbs.trans hForceToM
  have hNegbound (m : ℕ) :
      ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        |PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z| ≤ c.M := by
    filter_upwards [hnegative.2.2.2.2.2.1 0 m] with z hz
    have hlow := hz.2.1
    have hupp := hz.2.2.2.2.2
    have hρ := (hρprops (ns m)).2.2.2.2 z
    rw [abs_of_nonpos hupp]
    nlinarith [hMpos.le, hρ.2]
  constructor
  · intro m
    refine ⟨BF + 2 * c.M, ?_⟩
    filter_upwards [ae_mono hΘmeasure hFbound, ae_mono hΘmeasure hHbound,
      ae_mono hΘmeasure (hNegbound m)] with z hF hH hN
    have htri : |D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z +
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z| ≤
        |D.F z| + |PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z| +
          |PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z| := by
      calc
        _ ≤ |D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z| +
            |PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z| := abs_add_le _ _
        _ ≤ |D.F z| + |PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z| +
            |PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z| := by
              nlinarith [abs_add_le (D.F z) (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z)]
    change |D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z +
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z| ≤ BF + 2 * c.M
    nlinarith
  · intro j
    refine ⟨BF + 2 * c.M, ?_⟩
    filter_upwards [ae_mono hΘmeasure hFbound, ae_mono hΘmeasure (hPosbound (ns j)),
      ae_mono hΘmeasure (hWtbound j)] with z hF hP hW
    have htri : |D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j) z +
        PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z| ≤
        |D.F z| + |PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j) z| +
          |PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z| := by
      calc
        _ ≤ |D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j) z| +
            |PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z| := abs_add_le _ _
        _ ≤ |D.F z| + |PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j) z| +
            |PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z| := by
              nlinarith [abs_add_le (D.F z)
                (PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j) z)]
    change |D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j) z +
      PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z| ≤ BF + 2 * c.M
    nlinarith

/-- Assuming `hD`, `hc`, `hpositive`, and `hnegative` give the admissible datum and correction
properties, each upper competitor is bounded and is a raw weak supersolution with the source
cancellation identity on positive tests. -/
private theorem source_upper_competitor_f10a {n : ℕ} (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘQ : closure Θ ⊆ d.Q) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
    (hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
    (hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms) :
    (∀ m, ∃ B : ℝ, ∀ᵐ z ∂volume.restrict Θ,
      |PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m z| ≤ B) ∧
    (∀ m,
      PParabolic.IsWeakSupersolutionWith p Θ
        (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperGradient D c W H ns m) ∧
      ((∀ φ : PParabolic.Analysis.smoothTestSubmodule Θ, (∀ z, 0 ≤ φ.val z) →
        (∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperGradient D c W H ns m) φ.val z) =
          (∫ z in Θ, D.residual z * φ.val z) +
          (∫ z in Θ, c.h * φ.val z) +
          (∫ z in Θ, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.q (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H)
            (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 φ.val z) +
          (∫ z in Θ, c.q.val z * φ.val z)) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Θ, (∀ z, 0 ≤ φ.val z) →
          ((∫ z in Θ, D.residual z * φ.val z) +
              (∫ z in Θ, c.h * φ.val z) +
              (∫ z in Θ, c.q.val z * φ.val z) = 0) ∧
            ((∫ z in Θ, D.residual z * φ.val z) +
                (∫ z in Θ, c.h * φ.val z) +
                (∫ z in Θ, c.q.val z * φ.val z) ≤
              ∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperGradient D c W H ns m)
                φ.val z)))) := by
  have hUpper := source_upper_weak_supersolution p d Θ hΘ hΘQ D hD c hc W H ns ν
    hpositive wt w ms hnegative
  have hBounds := sourceCompetitorBounds p d Θ hΘQ D hD c hc W H ns ν hpositive
    wt w ms hnegative
  exact ⟨hBounds.1, hUpper⟩


/-- Assuming `hD`, `hc`, `hpositive`, and `hnegative` give the admissible datum and correction
properties, the sign-reflected lower competitor is a raw weak supersolution. -/
private theorem source_lower_sign_reflected_supersolution {n : ℕ} (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘQ : closure Θ ⊆ d.Q) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
    (hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
    (hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms) :
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerReactionBody d Θ hΘQ D c W ns ν wt ∧
    (∀ j, PParabolic.IsWeakSupersolutionWith p Θ
      (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j z)
      (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient D c W ns wt j z)) := by
  classical
  have hReaction := source_lower_reaction_equation p d Θ hΘ hΘQ D hD c hc W H ns ν
    hpositive wt w ms hnegative
  have hRawV := sourceLowerRawEnergy p d Θ hΘQ D hD c W H ns ν
    hpositive wt w ms hnegative
  refine ⟨hReaction.1, ?_⟩
  intro j
  have hRawVj := hRawV j
  have hRawZero : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Θ
      (fun _ => 0) (fun _ => 0) := by
    have h := hRawVj.sub hRawVj
    simpa only [sub_self] using h
  have hRawNeg : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Θ
      (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j z)
      (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient D c W ns wt j z) := by
    have h := hRawZero.sub hRawVj
    simpa only [zero_sub] using h
  refine ⟨hRawNeg, ?_⟩
  intro φ hφ
  have hEquation := hReaction.1 j φ
  have hSign := hReaction.2 j φ hφ
  have hpoint (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
        (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y)
        (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient D c W ns wt j y) φ.val z =
      -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j)
        (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient D c W ns wt j) φ.val z := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,
      PParabolic.Equation.Internal.Evolution.pFlux_neg, inner_neg_left]
    ring
  have hΘsub : Θ ⊆ d.Q := subset_closure.trans hΘQ
  have hEquationWeak :
      (∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
        (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient D c W ns wt j) φ.val z) =
        -ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest hΘsub φ) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand] using hEquation.2
  calc
    0 ≤ ∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
        (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y)
        (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient D c W ns wt j y) φ.val z := by
      rw [show (∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y)
          (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient D c W ns wt j y) φ.val z) =
          -(∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient D c W ns wt j) φ.val z) by
          calc
            _ = ∫ z in Θ, -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient D c W ns wt j) φ.val z := by
                  apply integral_congr_ae
                  exact Filter.Eventually.of_forall hpoint
            _ = _ := by rw [integral_neg]]
      rw [hEquationWeak]
      linarith

/-- Assuming `hD` gives an admissible datum, `hc` gives the initial correction identities, and
`hQInt` gives test integrability,
the initial correction cancels the residual in every compactly supported test. -/
private theorem sourceCorrectionTestIntegralZero {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (φ : PParabolic.Analysis.smoothTestSubmodule Θ)
    (hQInt : Integrable (fun z => c.q.val z * φ.val z) (volume.restrict Θ)) :
    (∫ z in Θ, D.residual z * φ.val z) +
      (∫ z in Θ, c.h * φ.val z) +
      (∫ z in Θ, c.q.val z * φ.val z) = 0 := by
  classical
  have hΘsub : Θ ⊆ d.Q := subset_closure.trans hΘQ
  have hΘmeasure : volume.restrict Θ ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    change volume.restrict Θ ≤ (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact Measure.restrict_mono hΘsub le_rfl
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
  let _ : IsFiniteMeasure (volume.restrict Θ) :=
    isFiniteMeasure_of_le (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) hΘmeasure
  rcases hD with ⟨_, _, _, _, hResidual, _, _, _⟩
  have hφ1 : MemLp φ.val 1 (volume.restrict Θ) := by
    exact (φ.property.1.continuous.memLp_of_hasCompactSupport
      (μ := volume) φ.property.2.1).restrict Θ
  have hResidualInt : Integrable (fun z => D.residual z * φ.val z)
      (volume.restrict Θ) :=
    (hResidual.mono_measure hΘmeasure).integrable_mul hφ1
  have hConstInt : Integrable (fun z => c.h * φ.val z) (volume.restrict Θ) :=
    ((hφ1.integrable (by norm_num : (1:ℝ≥0∞) ≤ 1)).const_mul c.h)
  let f : PParabolic.Space n × ℝ → ℝ := fun z => D.residual z * φ.val z
  let g : PParabolic.Space n × ℝ → ℝ := fun z => c.h * φ.val z
  let qφ : PParabolic.Space n × ℝ → ℝ := fun z => c.q.val z * φ.val z
  have hfg : (∫ z in Θ, f z + g z) =
      (∫ z in Θ, D.residual z * φ.val z) + ∫ z in Θ, c.h * φ.val z := by
    exact integral_add hResidualInt hConstInt
  have hfgq : (∫ z in Θ, (f z + g z) + qφ z) =
      (∫ z in Θ, f z + g z) + ∫ z in Θ, qφ z :=
    integral_add (hResidualInt.add hConstInt) hQInt
  calc
    _ = (∫ z in Θ, f z + g z) + ∫ z in Θ, qφ z := by rw [hfg]
    _ = ∫ z in Θ, (f z + g z) + qφ z := hfgq.symm
    _ = ∫ z in Θ, (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [ae_mono hΘmeasure hc.2.2.1] with z hz
      dsimp [f, g, qφ]
      rw [hz.1]
      ring
    _ = 0 := by simp

/-- Assuming `hD`, `hc`, `hpositive`, and `hnegative` give the admissible datum and correction
properties, the lower competitor is bounded, satisfies its weak equation and sign condition,
and has the raw energy needed for its canonical upper representative. -/
private theorem source_lower_competitor_f10b {n : ℕ} (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘQ : closure Θ ⊆ d.Q) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
    (hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
    (hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms) :
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerReactionBody d Θ hΘQ D c W ns ν wt ∧
    (∀ j (φ : PParabolic.Analysis.smoothTestSubmodule Θ), (∀ z, 0 ≤ φ.val z) →
      -ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest (subset_closure.trans hΘQ) φ) ≤ 0) ∧
    (∀ j, ∃ B : ℝ, ∀ᵐ z ∂volume.restrict Θ,
      |PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j z| ≤ B) ∧
    (∀ j, PParabolic.IsWeakSupersolutionWith p Θ
      (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j z)
      (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient D c W ns wt j z)) ∧
    (∀ j (φ : PParabolic.Analysis.smoothTestSubmodule Θ),
      (∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
        (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient D c W ns wt j)
        φ.val z) =
        (∫ z in Θ, D.residual z * φ.val z) +
          (∫ z in Θ, c.h * φ.val z) -
          ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest (subset_closure.trans hΘQ) φ) +
          (∫ z in Θ, c.q.val z * φ.val z) ∧
      ((∫ z in Θ, D.residual z * φ.val z) +
          (∫ z in Θ, c.h * φ.val z) -
          ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest (subset_closure.trans hΘQ) φ) +
          (∫ z in Θ, c.q.val z * φ.val z)) =
        -ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest (subset_closure.trans hΘQ) φ) ∧
      ((∀ z, 0 ≤ φ.val z) →
        -ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest (subset_closure.trans hΘQ) φ) ≤ 0)) := by
  have hReaction := source_lower_reaction_equation p d Θ hΘ hΘQ D hD c hc W H ns ν
    hpositive wt w ms hnegative
  have hReflected := source_lower_sign_reflected_supersolution p d Θ hΘ hΘQ D hD c hc W H
    ns ν hpositive wt w ms hnegative
  have hBounds := sourceCompetitorBounds p d Θ hΘQ D hD c hc W H ns ν hpositive
    wt w ms hnegative
  have hChain : sourceLowerResidualChainBody d Θ hΘQ D c W ns ν wt := by
    rcases hnegative with
      ⟨_, _, _, _, _, _, _, _, _, _, hwtEquations, _, _, _, _, _, _, _⟩
    intro j φ
    have hQInt : Integrable (fun z => c.q.val z * φ.val z)
        (volume.restrict Θ) := (hwtEquations j).2 φ |>.2.1
    have hCancel := sourceCorrectionTestIntegralZero d Θ hΘQ D hD c hc φ hQInt
    have hFinal := (hReaction.1 j φ).2
    have hIntermediate :
        (∫ z in Θ, D.residual z * φ.val z) +
          (∫ z in Θ, c.h * φ.val z) -
          ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest (subset_closure.trans hΘQ) φ) +
          (∫ z in Θ, c.q.val z * φ.val z) =
        -ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest (subset_closure.trans hΘQ) φ) := by
      linarith
    constructor
    · calc
        _ = -ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest (subset_closure.trans hΘQ) φ) := by
          simpa only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand] using hFinal
        _ = _ := hIntermediate.symm
    constructor
    · exact hIntermediate
    · exact hReaction.2 j φ
  exact ⟨hReaction.1, hReaction.2, hBounds.2, ⟨hReflected.2, hChain⟩⟩

private theorem rawWeakSupersolution_congr_value_ae {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u v : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (huv : u =ᵐ[volume.restrict U] v) :
    PParabolic.IsWeakSupersolutionWith p U v G := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, hu.1.2.1, ?_⟩
    · exact hu.1.1.congr huv
    · intro D hD hDc a b hab hC
      have hCylinder : PParabolic.spaceTimeCylinder D a b ⊆ U := by
        intro z hz
        exact hC ⟨subset_closure hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩
      have hMeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict U := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact Measure.restrict_mono hCylinder le_rfl
      have huv' : u =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] v :=
        huv.filter_mono (ae_mono hMeasure)
      exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hu.1.2.2 D hD hDc a b hab hC)) huv'
        (Filter.Eventually.of_forall fun _ => rfl))
  · intro φ hφ
    have hIntegrand : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val =ᵐ[volume.restrict U]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val := by
      filter_upwards [huv] with z hz
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
    have hIntegral := integral_congr_ae hIntegrand
    rw [← hIntegral]
    exact hu.2 φ hφ

/-- Assuming `hD`, `hc`, `hpositive`, and `hnegative` give the admissible datum and correction
properties, the canonical representatives of the source competitors are superparabolic and
agree almost everywhere with the original competitor values. -/
private theorem source_use_d7_representatives {n : ℕ} (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘQ : closure Θ ⊆ d.Q) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
    (hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
    (hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms) :
    (∀ m, ∃ v : PParabolic.Space n × ℝ → EReal,
      (∀ z : Θ, v z.val =
        PParabolic.essLiminf Θ
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) z) ∧
      PParabolic.IsSuperparabolic p Θ v) ∧
    (∀ j, ∃ v : PParabolic.Space n × ℝ → EReal,
      (∀ z : Θ, v z.val =
        PParabolic.essLiminf Θ
          (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y) z) ∧
      PParabolic.IsSubparabolic p Θ (fun y => -v y)) := by
  have hUpper := source_upper_competitor_f10a p d Θ hΘ hΘQ D hD c hc W H ns ν
    hpositive wt w ms hnegative
  have hLower := source_lower_competitor_f10b p d Θ hΘ hΘQ D hD c hc W H ns ν
    hpositive wt w ms hnegative
  constructor
  · intro m
    let u := PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m
    let raw := (hUpper.2 m).1
    let aeMeasurable := raw.1.1
    let u' := aeMeasurable.mk u
    have hu'Measurable : Measurable u' := aeMeasurable.measurable_mk
    have huu' : u =ᵐ[volume.restrict Θ] u' := aeMeasurable.ae_eq_mk
    have hRaw' := rawWeakSupersolution_congr_value_ae raw huu'
    have hBound := hUpper.1 m
    have hloc : ∀ z : Θ, ∃ O : Set (PParabolic.Space n × ℝ), IsOpen O ∧ z.val ∈ O ∧
        O ⊆ Θ ∧ ∃ M : ℝ, ∀ᵐ y ∂volume.restrict O, |u' y| ≤ M := by
      intro z
      refine ⟨Θ, hΘ, z.property, subset_rfl, ?_⟩
      obtain ⟨B, hB⟩ := hBound
      refine ⟨B, ?_⟩
      filter_upwards [hB, huu'] with y hy heq
      rw [← heq]
      exact hy
    obtain ⟨v, hv, hsuper⟩ :=
      PParabolic.Perron.Internal.Resolutivity.Perron.weak_supersolution_to_superparabolic_D7
        d.dimension_pos p Θ hΘ u' hu'Measurable (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hRaw')) hloc
    refine ⟨v, ?_, hsuper⟩
    intro z
    calc
      v z.val = PParabolic.essLiminf Θ u' z := hv z
      _ = PParabolic.essLiminf Θ u z :=
        (PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_congr_ae Θ huu' z).symm
  · intro j
    let u := fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y
    let raw := (hLower.2.2.2.1 j)
    let aeMeasurable := raw.1.1
    let u' := aeMeasurable.mk u
    have hu'Measurable : Measurable u' := aeMeasurable.measurable_mk
    have huu' : u =ᵐ[volume.restrict Θ] u' := aeMeasurable.ae_eq_mk
    have hRaw' := rawWeakSupersolution_congr_value_ae raw huu'
    have hBound : ∃ B : ℝ, ∀ᵐ z ∂volume.restrict Θ, |u z| ≤ B := by
      obtain ⟨B, hB⟩ := hLower.2.2.1 j
      refine ⟨B, ?_⟩
      filter_upwards [hB] with z hz
      simpa only [u, abs_neg] using hz
    have hloc : ∀ z : Θ, ∃ O : Set (PParabolic.Space n × ℝ), IsOpen O ∧ z.val ∈ O ∧
        O ⊆ Θ ∧ ∃ M : ℝ, ∀ᵐ y ∂volume.restrict O, |u' y| ≤ M := by
      intro z
      refine ⟨Θ, hΘ, z.property, subset_rfl, ?_⟩
      obtain ⟨B, hB⟩ := hBound
      refine ⟨B, ?_⟩
      filter_upwards [hB, huu'] with y hy heq
      rw [← heq]
      exact hy
    obtain ⟨v, hv, hsuper⟩ :=
      PParabolic.Perron.Internal.Resolutivity.Perron.weak_supersolution_to_superparabolic_D7
        d.dimension_pos p Θ hΘ u' hu'Measurable (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hRaw')) hloc
    refine ⟨v, ?_, ?_⟩
    · intro z
      calc
        v z.val = PParabolic.essLiminf Θ u' z := hv z
        _ = PParabolic.essLiminf Θ u z :=
          (PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_congr_ae Θ huu' z).symm
    · simpa only [PParabolic.IsSubparabolic, neg_neg] using hsuper

/-- Assuming `hc`, `hpositive`, and `hnegative` give the correction properties, the fixed
cutoff collars order the source competitors near the boundary. -/
private theorem source_collar_order {n : ℕ}
    (_hn : 1 ≤ n) (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (_hΘb : Bornology.IsBounded Θ)
    (_hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (_hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (_h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (_hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
    (hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
    (hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms) :
    (∀ m, ∃ N : Set (PParabolic.Space n × ℝ), IsOpen N ∧ frontier Θ ⊆ N ∧
      ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∈ N →
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z = 0 ∧
        D.F z ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m z) ∧
    (∀ j, ∃ N : Set (PParabolic.Space n × ℝ), IsOpen N ∧ frontier Θ ⊆ N ∧
      ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∈ N →
        PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j) z = 0 ∧
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j z ≤ D.F z) := by
  classical
  have hcuts : PParabolic.Perron.Internal.Resolutivity.Argument.cutoffFamilyBody Θ d.Q c.K c.η c.ρ := hc.2.2.2.2.1
  have hρprops (k : ℕ) :
      c.ρ k = (fun z => 1 - ∏ i ∈ Finset.range k, (1 - c.η i z)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (c.ρ k) ∧ HasCompactSupport (c.ρ k) ∧
      tsupport (c.ρ k) ⊆ Θ ∧ ∀ z, c.ρ k z ∈ Icc 0 1 := hcuts.2.2.2.2.1 k
  have hposLimit : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H :=
    hpositive.2.2.1
  have hHnonneg : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z := by
    filter_upwards [hposLimit.2.1] with z hz
    exact hz.2.2.2.1
  have hPosBound : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      ∀ k, 0 ≤ PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient k z ∧
        PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient k z ≤ c.M * c.ρ k z := by
    filter_upwards [hposLimit.2.1] with z hz
    intro k
    exact ⟨(hz.1 k).1, (hz.1 k).2.1⟩
  have hNegBounds : ∀ j m, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      -c.M * c.ρ (ns m) z ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 z ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 z ≤ 0 := by
    intro j m
    exact (hnegative.2.2.2.2.2.1 j m).mono (by
      intro z hz
      exact ⟨hz.2.1, hz.2.2.2.2.2⟩)
  have hWtNonpos : ∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z ≤ 0 := by
    intro j
    exact (hnegative.2.2.2.2.2.2.1 j).mono (by intro z hz; exact hz.2)
  have hfront : Disjoint (frontier Θ) Θ := disjoint_frontier_iff_isOpen.mpr hΘ
  constructor
  · intro m
    let K : Set (PParabolic.Space n × ℝ) := tsupport (c.ρ (ns m))
    let N : Set (PParabolic.Space n × ℝ) := Kᶜ
    have hKsub : K ⊆ Θ := (hρprops (ns m)).2.2.2.1
    have hNopen : IsOpen N := (isClosed_tsupport (c.ρ (ns m))).isOpen_compl
    have hfrontN : frontier Θ ⊆ N := by
      intro z hz
      change z ∉ K
      intro hzK
      exact (disjoint_left.mp hfront) hz (hKsub hzK)
    refine ⟨N, hNopen, hfrontN, ?_⟩
    filter_upwards [hNegBounds 0 m, hHnonneg] with z hneg hH hzN
    have hρzero : c.ρ (ns m) z = 0 := image_eq_zero_of_notMem_tsupport hzN
    have hwzero : PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z = 0 := by
      rw [hρzero] at hneg
      exact le_antisymm (by linarith [hneg.2]) (by linarith [hneg.1])
    refine ⟨hwzero, ?_⟩
    change D.F z ≤ D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z +
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z
    rw [hwzero]
    linarith
  · intro j
    let K : Set (PParabolic.Space n × ℝ) := tsupport (c.ρ (ns j))
    let N : Set (PParabolic.Space n × ℝ) := Kᶜ
    have hKsub : K ⊆ Θ := (hρprops (ns j)).2.2.2.1
    have hNopen : IsOpen N := (isClosed_tsupport (c.ρ (ns j))).isOpen_compl
    have hfrontN : frontier Θ ⊆ N := by
      intro z hz
      change z ∉ K
      intro hzK
      exact (disjoint_left.mp hfront) hz (hKsub hzK)
    refine ⟨N, hNopen, hfrontN, ?_⟩
    filter_upwards [hPosBound, hWtNonpos j] with z hpos hwt hzN
    have hρzero : c.ρ (ns j) z = 0 := image_eq_zero_of_notMem_tsupport hzN
    have hPosZero : PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j) z = 0 := by
      have h := hpos (ns j)
      have hle : PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j) z ≤ 0 := by
        simpa only [hρzero, mul_zero] using h.2
      exact le_antisymm hle h.1
    refine ⟨hPosZero, ?_⟩
    change D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j) z +
        PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z ≤ D.F z
    rw [hPosZero]
    linarith

/-- Assuming `hD` gives an admissible datum and `h30`, `hW`, `hc`, `hpositive`, and `hnegative` give the physical family,
obstacle family, and correction properties, the collar inequalities imply the boundary order. -/
private theorem source_use_d8_collar_order {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
    (hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
    (hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms) :
    (∀ m, ∃ N : Set (PParabolic.Space n × ℝ), IsOpen N ∧ frontier Θ ⊆ N ∧
      ∀ (z : PParabolic.Space n × ℝ) (hz : z ∈ Θ), z ∈ N → (D.F z : EReal) ≤
        PParabolic.essLiminf Θ
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) ⟨z, hz⟩) ∧
    (∀ j, ∃ N : Set (PParabolic.Space n × ℝ), IsOpen N ∧ frontier Θ ⊆ N ∧
      ∀ (z : PParabolic.Space n × ℝ) (hz : z ∈ Θ), z ∈ N →
        -PParabolic.essLiminf Θ
          (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y) ⟨z, hz⟩ ≤
        (D.F z : EReal)) := by
  have hcollars := source_collar_order hn p d Θ hΘ hΘb hΘQ D hD c hc Cen Cst F R h30
    W hW H ns ν hpositive wt w ms hnegative
  have hupperRaw := source_upper_competitor_f10a p d Θ hΘ hΘQ D hD c hc W H ns ν
    hpositive wt w ms hnegative
  have hlowerRaw := source_lower_competitor_f10b p d Θ hΘ hΘQ D hD c hc W H ns ν
    hpositive wt w ms hnegative
  constructor
  · intro m
    obtain ⟨N, hNopen, hNfront, hcollar⟩ := hcollars.1 m
    let O := Θ ∩ N
    have hOopen : IsOpen O := hΘ.inter hNopen
    have hOΘ : O ⊆ Θ := inter_subset_left
    have hOQ : O ⊆ d.Q := fun z hz => hΘQ (subset_closure hz.1)
    have hOmeasure : volume.restrict O ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
      change volume.restrict O ≤ (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)
      rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
      exact Measure.restrict_mono hOQ le_rfl
    let u := PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m
    let raw := (hupperRaw.2 m).1
    let aeMeasurable := raw.1.1
    let u' := aeMeasurable.mk u
    have hu'Measurable : Measurable u' := aeMeasurable.measurable_mk
    have huu' : u =ᵐ[volume.restrict Θ] u' := aeMeasurable.ae_eq_mk
    have hFcont : ContinuousOn D.F O :=
      hD.1.mono fun z hz => subset_closure (hΘQ (subset_closure hz.1))
    have hF₀cont : Continuous (fun z : O => D.F z.val) :=
      continuousOn_iff_continuous_domRestrict.mp hFcont
    let F₀ : C(O, ℝ) := ⟨fun z => D.F z.val, hF₀cont⟩
    have hcollarO : ∀ᵐ y ∂volume.restrict O, D.F y ≤ u' y := by
      have hAE := hcollar.filter_mono (ae_mono hOmeasure)
      have hOae : ∀ᵐ y ∂volume.restrict O, y ∈ N := by
        filter_upwards [ae_restrict_mem hOopen.measurableSet] with y hy
        exact hy.2
      have huu'O : u =ᵐ[volume.restrict O] u' :=
        huu'.filter_mono (ae_mono (Measure.restrict_mono hOΘ le_rfl))
      filter_upwards [hAE, huu'O, hOae] with y hsource heq hyN
      have hsource' : D.F y ≤ u y := by
        exact (hsource hyN).2
      rw [← heq]
      exact hsource'
    have hFU : ∀ᵐ y ∂volume.restrict O, ∀ hy : y ∈ O, F₀ ⟨y, hy⟩ ≤ u' y := by
      filter_upwards [hcollarO] with y hy
      intro _
      exact hy
    have hD8 := PParabolic.Supersolutions.Internal.PotentialTheory.perron_D8_pointwise_order d.dimension_pos
      Θ hΘ u' hu'Measurable O hOopen hOΘ F₀ hFU
    refine ⟨N, hNopen, hNfront, ?_⟩
    intro z hzΘ hzN
    have hzO : z ∈ O := ⟨hzΘ, hzN⟩
    have hpoint := hD8 ⟨z, hzO⟩
    have hcan := PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_congr_ae Θ huu'
      ⟨z, hzΘ⟩
    change (D.F z : EReal) ≤
      PParabolic.essLiminf Θ u' ⟨z, hzΘ⟩ at hpoint
    exact hpoint.trans_eq hcan.symm
  · intro j
    obtain ⟨N, hNopen, hNfront, hcollar⟩ := hcollars.2 j
    let O := Θ ∩ N
    have hOopen : IsOpen O := hΘ.inter hNopen
    have hOΘ : O ⊆ Θ := inter_subset_left
    have hOQ : O ⊆ d.Q := fun z hz => hΘQ (subset_closure hz.1)
    have hOmeasure : volume.restrict O ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
      change volume.restrict O ≤ (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)
      rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
      exact Measure.restrict_mono hOQ le_rfl
    let u := fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j z
    let raw := (hlowerRaw.2.2.2.1 j)
    let aeMeasurable := raw.1.1
    let u' := aeMeasurable.mk u
    have hu'Measurable : Measurable u' := aeMeasurable.measurable_mk
    have huu' : u =ᵐ[volume.restrict Θ] u' := aeMeasurable.ae_eq_mk
    have hFcont : ContinuousOn D.F O :=
      hD.1.mono fun z hz => subset_closure (hΘQ (subset_closure hz.1))
    have hF₀cont : Continuous (fun z : O => -D.F z.val) :=
      (continuousOn_iff_continuous_domRestrict.mp hFcont).neg
    let F₀ : C(O, ℝ) := ⟨fun z => -D.F z.val, hF₀cont⟩
    have hcollarO : ∀ᵐ y ∂volume.restrict O, -D.F y ≤ u' y := by
      have hAE := hcollar.filter_mono (ae_mono hOmeasure)
      have hOae : ∀ᵐ y ∂volume.restrict O, y ∈ N := by
        filter_upwards [ae_restrict_mem hOopen.measurableSet] with y hy
        exact hy.2
      have huu'O : u =ᵐ[volume.restrict O] u' :=
        huu'.filter_mono (ae_mono (Measure.restrict_mono hOΘ le_rfl))
      filter_upwards [hAE, huu'O, hOae] with y hsource heq hyN
      have hsource' : PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y ≤ D.F y := by
        exact (hsource hyN).2
      rw [← heq]
      simpa only [u] using neg_le_neg hsource'
    have hFU : ∀ᵐ y ∂volume.restrict O, ∀ hy : y ∈ O, F₀ ⟨y, hy⟩ ≤ u' y := by
      filter_upwards [hcollarO] with y hy
      intro _
      exact hy
    have hD8 := PParabolic.Supersolutions.Internal.PotentialTheory.perron_D8_pointwise_order d.dimension_pos
      Θ hΘ u' hu'Measurable O hOopen hOΘ F₀ hFU
    refine ⟨N, hNopen, hNfront, ?_⟩
    intro z hzΘ hzN
    have hzO : z ∈ O := ⟨hzΘ, hzN⟩
    have hpoint := hD8 ⟨z, hzO⟩
    have hcan := PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_congr_ae Θ huu'
      ⟨z, hzΘ⟩
    change (-D.F z : EReal) ≤
      PParabolic.essLiminf Θ u' ⟨z, hzΘ⟩ at hpoint
    have hpoint' : (-D.F z : EReal) ≤
        PParabolic.essLiminf Θ u ⟨z, hzΘ⟩ :=
      hpoint.trans_eq hcan.symm
    exact EReal.neg_le.mp hpoint'


private theorem sourceDatum_continuousAt_frontier {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (ζ : frontier Θ) : ContinuousAt D.F ζ.val := by
  have hζQ : ζ.val ∈ d.Q := hΘQ (frontier_subset_closure ζ.property)
  have hQmem : d.Q ∈ 𝓝 ζ.val := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).mem_nhds hζQ
  have hclosureMem : closure d.Q ∈ 𝓝 ζ.val :=
    Filter.mem_of_superset hQmem subset_closure
  exact hD.1.continuousAt hclosureMem

private theorem source_upper_liminf_of_collar {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (v : PParabolic.Space n × ℝ → EReal) (u : PParabolic.Space n × ℝ → ℝ)
    (hrep : ∀ z : Θ, v z.val = PParabolic.essLiminf Θ u z)
    (N : Set (PParabolic.Space n × ℝ)) (hNopen : IsOpen N)
    (hNfront : frontier Θ ⊆ N)
    (horder : ∀ z (hz : z ∈ Θ), z ∈ N →
      (D.F z : EReal) ≤ PParabolic.essLiminf Θ u ⟨z,hz⟩) :
    ∀ ζ : frontier Θ,
      Filter.liminf v (𝓝[Θ] ζ.val) ≥ (D.F ζ.val : EReal) := by
  intro ζ
  apply le_of_forall_lt
  intro b hb
  obtain ⟨r, hbr, hrF⟩ := EReal.exists_between_coe_real hb
  have hcont := sourceDatum_continuousAt_frontier d Θ hΘQ D hD ζ
  have hFnear : {y | r < D.F y} ∈ 𝓝 ζ.val :=
    hcont ((isOpen_Ioi.mem_nhds (EReal.coe_lt_coe_iff.mp hrF)))
  have hNnear : N ∈ 𝓝 ζ.val := hNopen.mem_nhds (hNfront ζ.property)
  have hevent : ∀ᶠ y in 𝓝[Θ] ζ.val, (r : EReal) ≤ v y := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds hNnear, nhdsWithin_le_nhds hFnear] with y hyΘ hyN hyF
    have hcanon := horder y hyΘ hyN
    have hrep' := hrep ⟨y, hyΘ⟩
    rw [hrep']
    exact (EReal.coe_lt_coe_iff.mpr hyF).le.trans hcanon
  have hcb : Filter.IsCoboundedUnder (fun x y : EReal => x ≥ y)
      (𝓝[Θ] ζ.val) v := by
    refine ⟨⊤, ?_⟩
    intro a _
    exact le_top
  have hlim := Filter.le_liminf_of_le hcb hevent
  exact hbr.trans_le hlim

private theorem source_lower_limsup_of_collar {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (v : PParabolic.Space n × ℝ → EReal) (u : PParabolic.Space n × ℝ → ℝ)
    (hrep : ∀ z : Θ, v z.val =
      -PParabolic.essLiminf Θ (fun y => -u y) z)
    (N : Set (PParabolic.Space n × ℝ)) (hNopen : IsOpen N)
    (hNfront : frontier Θ ⊆ N)
    (horder : ∀ z (hz : z ∈ Θ), z ∈ N →
      -PParabolic.essLiminf Θ (fun y => -u y) ⟨z,hz⟩ ≤
        (D.F z : EReal)) :
    ∀ ζ : frontier Θ,
      Filter.limsup v (𝓝[Θ] ζ.val) ≤ (D.F ζ.val : EReal) := by
  intro ζ
  apply le_of_forall_gt
  intro b hb
  obtain ⟨r, hfr, hrb⟩ := EReal.exists_between_coe_real hb
  have hcont := sourceDatum_continuousAt_frontier d Θ hΘQ D hD ζ
  have hFnear : {y | D.F y < r} ∈ 𝓝 ζ.val :=
    hcont (isOpen_Iio.mem_nhds (EReal.coe_lt_coe_iff.mp hfr))
  have hNnear : N ∈ 𝓝 ζ.val := hNopen.mem_nhds (hNfront ζ.property)
  have hevent : ∀ᶠ y in 𝓝[Θ] ζ.val, v y ≤ (r : EReal) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds hNnear, nhdsWithin_le_nhds hFnear] with y hyΘ hyN hyF
    have hpoint := horder y hyΘ hyN
    have hrep' := hrep ⟨y, hyΘ⟩
    rw [hrep']
    exact hpoint.trans (EReal.coe_le_coe_iff.mpr hyF.le)
  have hcb : Filter.IsCoboundedUnder (fun x y : EReal => x ≤ y)
      (𝓝[Θ] ζ.val) v := by
    refine ⟨⊥, ?_⟩
    intro a _
    exact bot_le
  have hlim := Filter.limsup_le_of_le hcb hevent
  exact hlim.trans_lt hrb

/-- Assuming `hD` gives an admissible datum and `h30`, `hW`, `hc`, `hpositive`, and `hnegative` give the physical family,
obstacle family, and correction properties, the upper competitor's canonical representative
satisfies the full-boundary upper Perron conditions. -/
private theorem source_upper_competitor_f11a {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
    (hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
    (hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms) :
    ∀ m, ∃ v : PParabolic.Space n × ℝ → EReal,
      (∀ z : Θ, v z.val =
        PParabolic.essLiminf Θ
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) z) ∧
      (∃ a b : ℝ, ∀ z ∈ Θ, (a : EReal) ≤ v z ∧ v z ≤ (b : EReal)) ∧
      (∀ ζ : frontier Θ,
        Filter.liminf v (𝓝[Θ] ζ.val) ≥
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD ζ : EReal)) ∧
      v ∈ PParabolic.upperPerronClass p Θ
        (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) := by
  classical
  have hupperRaw := source_upper_competitor_f10a p d Θ hΘ hΘQ D hD c hc W H ns ν
    hpositive wt w ms hnegative
  have hrepresentatives := source_use_d7_representatives p d Θ hΘ hΘQ D hD c hc W H ns ν
    hpositive wt w ms hnegative
  have horders := source_use_d8_collar_order hn p d Θ hΘ hΘb hΘQ D hD c hc
    Cen Cst F R h30 W hW H ns ν hpositive wt w ms hnegative
  intro m
  obtain ⟨v, hrep, hsuper⟩ := hrepresentatives.1 m
  obtain ⟨N, hNopen, hNfront, horder⟩ := horders.1 m
  obtain ⟨B, hB⟩ := hupperRaw.1 m
  have hlow : ∀ᵐ z ∂volume.restrict Θ,
      -B ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m z := by
    filter_upwards [hB] with z hz
    exact (abs_le.mp hz).1
  have hupp : ∀ᵐ z ∂volume.restrict Θ,
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m z ≤ B := by
    filter_upwards [hB] with z hz
    exact (abs_le.mp hz).2
  have hcanonicalLower (z : Θ) :
      (-B : EReal) ≤ PParabolic.essLiminf Θ
        (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) z :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.le_canonicalLower_of_ae Θ
      (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) z (-B) hlow
  have hcanonicalUpper (z : Θ) :
      PParabolic.essLiminf Θ
        (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) z ≤ (B : EReal) :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.canonicalLower_le_of_ae Θ hΘ
      (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) z B hupp
  have hlim := source_upper_liminf_of_collar d Θ hΘQ D hD v
    (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) hrep N hNopen hNfront horder
  have hclass : v ∈ PParabolic.upperPerronClass p Θ
      (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) := by
    change PParabolic.IsSuperparabolic p Θ v ∧
      (∃ a : ℝ, ∀ z ∈ Θ, (a : EReal) ≤ v z) ∧
      ∀ ζ : frontier Θ,
        Filter.liminf v (𝓝[Θ] ζ.val) ≥
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD ζ : EReal)
    refine ⟨hsuper, ⟨-B, ?_⟩, ?_⟩
    · intro z hz
      rw [hrep ⟨z, hz⟩]
      exact hcanonicalLower ⟨z, hz⟩
    · intro ζ
      change Filter.liminf v (𝓝[Θ] ζ.val) ≥ (D.F ζ.val : EReal)
      exact hlim ζ
  refine ⟨v, hrep, ?_, hlim, hclass⟩
  refine ⟨-B, B, ?_⟩
  intro z hz
  rw [hrep ⟨z, hz⟩]
  exact ⟨hcanonicalLower ⟨z, hz⟩, hcanonicalUpper ⟨z, hz⟩⟩

/-- Assuming `hD` gives an admissible datum and `h30`, `hW`, `hc`, `hpositive`, and `hnegative` give the physical family,
obstacle family, and correction properties, the sign-reflected lower competitor's canonical
representative satisfies the full-boundary lower Perron conditions. -/
private theorem source_lower_competitor_f11b {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
    (hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
    (hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms) :
    ∀ j, ∃ v : PParabolic.Space n × ℝ → EReal,
      (∀ z : Θ, v z.val =
        -PParabolic.essLiminf Θ
          (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y) z) ∧
      (∃ a b : ℝ, ∀ z ∈ Θ, (a : EReal) ≤ v z ∧ v z ≤ (b : EReal)) ∧
      (∀ ζ : frontier Θ,
        Filter.limsup v (𝓝[Θ] ζ.val) ≤
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD ζ : EReal)) ∧
      v ∈ PParabolic.lowerPerronClass p Θ
        (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) := by
  classical
  have hlowerRaw := source_lower_competitor_f10b p d Θ hΘ hΘQ D hD c hc W H ns ν
    hpositive wt w ms hnegative
  have hrepresentatives := source_use_d7_representatives p d Θ hΘ hΘQ D hD c hc W H ns ν
    hpositive wt w ms hnegative
  have horders := source_use_d8_collar_order hn p d Θ hΘ hΘb hΘQ D hD c hc
    Cen Cst F R h30 W hW H ns ν hpositive wt w ms hnegative
  intro j
  obtain ⟨v, hrep, hsuper⟩ := hrepresentatives.2 j
  obtain ⟨N, hNopen, hNfront, horder⟩ := horders.2 j
  obtain ⟨B, hB⟩ := hlowerRaw.2.2.1 j
  have hlow : ∀ᵐ z ∂volume.restrict Θ,
      -B ≤ -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j z := by
    filter_upwards [hB] with z hz
    exact neg_le_neg (abs_le.mp hz).2
  have hupp : ∀ᵐ z ∂volume.restrict Θ,
      -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j z ≤ B := by
    filter_upwards [hB] with z hz
    simpa only [neg_neg] using neg_le_neg (abs_le.mp hz).1
  have hcanonicalLower (z : Θ) :
      (-B : EReal) ≤ PParabolic.essLiminf Θ
        (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y) z :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.le_canonicalLower_of_ae Θ
      (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y) z (-B) hlow
  have hcanonicalUpper (z : Θ) :
      PParabolic.essLiminf Θ
        (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y) z ≤ (B : EReal) :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.canonicalLower_le_of_ae Θ hΘ
      (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y) z B hupp
  have hrepLower : ∀ z : Θ,
      (fun y => -v y) z.val =
        -PParabolic.essLiminf Θ
          (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y) z := by
    intro z
    change -v z.val = -PParabolic.essLiminf Θ
      (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y) z
    rw [hrep z]
  have hlim := source_lower_limsup_of_collar d Θ hΘQ D hD
    (fun y => -v y) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j) hrepLower N hNopen hNfront horder
  let lower : PParabolic.Space n × ℝ → EReal := fun y => -v y
  have hclass : lower ∈ PParabolic.lowerPerronClass p Θ
      (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) := by
    change PParabolic.IsSubparabolic p Θ lower ∧
      (∃ a : ℝ, ∀ z ∈ Θ, lower z ≤ (a : EReal)) ∧
      ∀ ζ : frontier Θ,
        Filter.limsup lower (𝓝[Θ] ζ.val) ≤
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD ζ : EReal)
    refine ⟨hsuper, ⟨B, ?_⟩, ?_⟩
    · intro z hz
      change -v z ≤ (B : EReal)
      rw [hrep ⟨z, hz⟩]
      exact EReal.neg_le.mp (hcanonicalLower ⟨z, hz⟩)
    · intro ζ
      change Filter.limsup lower (𝓝[Θ] ζ.val) ≤ (D.F ζ.val : EReal)
      exact hlim ζ
  refine ⟨lower, ?_, ?_, hlim, hclass⟩
  · intro z
    exact hrepLower z
  · refine ⟨-B, B, ?_⟩
    intro z hz
    have hrep' : lower z =
        -PParabolic.essLiminf Θ
          (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y) ⟨z, hz⟩ := by
      change (fun y => -v y) z = _
      exact hrepLower ⟨z, hz⟩
    change (-B : EReal) ≤ lower z ∧ lower z ≤ (B : EReal)
    rw [hrep']
    have hdouble :
        - -PParabolic.essLiminf Θ
          (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y) ⟨z, hz⟩ ≤ (B : EReal) := by
      simpa only [neg_neg] using hcanonicalUpper ⟨z, hz⟩
    exact ⟨EReal.neg_le.mpr hdouble,
      EReal.neg_le.mp (hcanonicalLower ⟨z, hz⟩)⟩

/-- Assuming `hD` gives an admissible datum and `h30`, `hW`, `hc`, `hpositive`, and `hnegative` give the physical family,
obstacle family, and correction properties, there are upper and lower competitor families
with the stated comparison properties. -/
private theorem source_competitors {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d) (hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
    (hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms) :
    ∃ upper lower : ℕ → PParabolic.Space n × ℝ → EReal,
      PParabolic.Perron.Internal.Resolutivity.Argument.competitorSourceBody d Θ hΘQ D hD c W H ns ν wt upper lower := by
  classical
  have hUpper := source_upper_competitor_f10a p d Θ hΘ hΘQ D hD c hc W H ns ν
    hpositive wt w ms hnegative
  have hLower := source_lower_competitor_f10b p d Θ hΘ hΘQ D hD c hc W H ns ν
    hpositive wt w ms hnegative
  have hUpper11 := source_upper_competitor_f11a hn p d Θ hΘ hΘb hΘQ D hD c hc
    Cen Cst F R h30 W hW H ns ν hpositive wt w ms hnegative
  have hLower11 := source_lower_competitor_f11b hn p d Θ hΘ hΘb hΘQ D hD c hc
    Cen Cst F R h30 W hW H ns ν hpositive wt w ms hnegative
  have hCollars := source_collar_order hn p d Θ hΘ hΘb hΘQ D hD c hc
    Cen Cst F R h30 W hW H ns ν hpositive wt w ms hnegative
  let upper : ℕ → PParabolic.Space n × ℝ → EReal := fun m => Classical.choose (hUpper11 m)
  let lower : ℕ → PParabolic.Space n × ℝ → EReal := fun j => Classical.choose (hLower11 j)
  have hUpperSpec (m : ℕ) :
      (∀ z : Θ, upper m z.val =
        PParabolic.essLiminf Θ
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) z) ∧
      (∃ a b : ℝ, ∀ z ∈ Θ, (a : EReal) ≤ upper m z ∧ upper m z ≤ (b : EReal)) ∧
      (∀ ζ : frontier Θ,
        Filter.liminf (upper m) (𝓝[Θ] ζ.val) ≥
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD ζ : EReal)) ∧
      upper m ∈ PParabolic.upperPerronClass p Θ
        (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) := Classical.choose_spec (hUpper11 m)
  have hLowerSpec (j : ℕ) :
      (∀ z : Θ, lower j z.val =
        -PParabolic.essLiminf Θ
          (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y) z) ∧
      (∃ a b : ℝ, ∀ z ∈ Θ, (a : EReal) ≤ lower j z ∧ lower j z ≤ (b : EReal)) ∧
      (∀ ζ : frontier Θ,
        Filter.limsup (lower j) (𝓝[Θ] ζ.val) ≤
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD ζ : EReal)) ∧
      lower j ∈ PParabolic.lowerPerronClass p Θ
        (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) := Classical.choose_spec (hLower11 j)
  refine ⟨upper, lower, ?_⟩
  change PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerReactionBody d Θ hΘQ D c W ns ν wt ∧ _
  refine ⟨hLower.1, ?_⟩
  refine ⟨?_, ?_⟩
  · intro m
    exact (hUpper.2 m).1
  · refine ⟨?_, ?_⟩
    · intro j
      exact (hLower.2.2.2.1 j)
    · refine ⟨hUpper.1, ?_⟩
      refine ⟨?_, ?_⟩
      · intro j
        exact hLower.2.2.1 j
      · refine ⟨?_, ?_⟩
        · intro m z
          exact (hUpperSpec m).1 z
        · refine ⟨?_, ?_⟩
          · intro j z
            exact (hLowerSpec j).1 z
          · refine ⟨hCollars.1, ?_⟩
            refine ⟨hCollars.2, ?_⟩
            refine ⟨?_, ?_⟩
            · intro m ζ
              exact (hUpperSpec m).2.2.1 ζ
            · refine ⟨?_, ?_⟩
              · intro j ζ
                exact (hLowerSpec j).2.2.1 ζ
              · exact ⟨(fun m => (hUpperSpec m).2.2.2),
                  (fun j => (hLowerSpec j).2.2.2)⟩

/-- Assuming `hD` gives an admissible datum and `h30`, `hW`, `hc`, `hpositive`, and `hnegative` give the physical family,
obstacle family, and correction properties, there are competitor families satisfying the
comparison properties and tested residual inequalities. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.source_competitors_complete {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
    (hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
    (hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms) :
    ∃ upper lower : ℕ → PParabolic.Space n × ℝ → EReal,
      PParabolic.Perron.Internal.Resolutivity.Argument.competitorSourceBody d Θ hΘQ D hD c W H ns ν wt upper lower ∧
      (∀ m (φ : PParabolic.Analysis.smoothTestSubmodule Θ), (∀ z, 0 ≤ φ.val z) →
        ((∫ z in Θ, D.residual z * φ.val z) +
            (∫ z in Θ, c.h * φ.val z) +
            (∫ z in Θ, c.q.val z * φ.val z) = 0) ∧
          ((∫ z in Θ, D.residual z * φ.val z) +
              (∫ z in Θ, c.h * φ.val z) +
              (∫ z in Θ, c.q.val z * φ.val z) ≤
            ∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperGradient D c W H ns m)
              φ.val z)) ∧
      (∀ j (φ : PParabolic.Analysis.smoothTestSubmodule Θ),
        (∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient D c W ns wt j)
          φ.val z) =
          (∫ z in Θ, D.residual z * φ.val z) +
            (∫ z in Θ, c.h * φ.val z) -
            ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest (subset_closure.trans hΘQ) φ) +
            (∫ z in Θ, c.q.val z * φ.val z) ∧
        ((∫ z in Θ, D.residual z * φ.val z) +
            (∫ z in Θ, c.h * φ.val z) -
            ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest (subset_closure.trans hΘQ) φ) +
            (∫ z in Θ, c.q.val z * φ.val z)) =
          -ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest (subset_closure.trans hΘQ) φ) ∧
        ((∀ z, 0 ≤ φ.val z) →
          -ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest (subset_closure.trans hΘQ) φ) ≤ 0)) := by
  obtain ⟨upper, lower, hbody⟩ := Wiener.Resolutivity.Argument.source_competitors hn p d Θ hΘ hΘb hΘQ D hD c hc
    Cen Cst F R h30 W hW H ns ν hpositive wt w ms hnegative
  have hUpper := Wiener.Resolutivity.Argument.source_upper_competitor_f10a p d Θ hΘ hΘQ D hD c hc W H ns ν
    hpositive wt w ms hnegative
  have hLower := Wiener.Resolutivity.Argument.source_lower_competitor_f10b p d Θ hΘ hΘQ D hD c hc W H ns ν
    hpositive wt w ms hnegative
  refine ⟨upper, lower, hbody, ?_, ?_⟩
  · intro m φ hφ
    exact (hUpper.2 m).2.2 φ hφ
  · intro j φ
    exact hLower.2.2.2.2 j φ

/-- Assuming `hD` gives an admissible datum and `hpositive`, `hnegative`, `hpaired`, and `hcompetitors` give the correction,
limit, and competitor properties, the canonical representatives agree almost everywhere
with the competitors and retain the same source limits. -/
private theorem source_representative_ae_and_limits {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ))
    (hΘ : IsOpen Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
    (hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
    (hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms)
    (Csing Cdeg : ℝ) (hpaired : PParabolic.Perron.Internal.Resolutivity.Argument.pairedSourceBody d D c W H ns wt w ms Csing Cdeg)
    (upper lower : ℕ → PParabolic.Space n × ℝ → EReal)
    (hcompetitors : PParabolic.Perron.Internal.Resolutivity.Argument.competitorSourceBody d Θ hΘQ D hD c W H ns ν wt upper lower) :
    (∀ᵐ z ∂volume.restrict Θ,
      (∀ m, upper m z = (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m z : EReal)) ∧
      (∀ j, lower j z = (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j z : EReal))) ∧
    (∃ js : ℕ → ℕ, StrictMono js ∧
      ∀ᵐ z ∂volume.restrict Θ,
        Tendsto (fun m => upper m z) atTop
          (𝓝 ((D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z : ℝ) : EReal)) ∧
        Tendsto (fun j => lower (js j) z) atTop
          (𝓝 ((D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z : ℝ) : EReal))) := by
  classical
  rcases hcompetitors with ⟨_hreaction, hUpperWeak, hLowerWeak,
    hUpperBounds, hLowerBounds, hUpperRep, hLowerRep, _⟩
  have hΘsub : Θ ⊆ d.Q := subset_closure.trans hΘQ
  have hmeasure : volume.restrict Θ ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    change volume.restrict Θ ≤ (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact Measure.restrict_mono_set volume hΘsub
  have hupperCanon : ∀ m,
      (∀ z : Θ, PParabolic.essLiminf Θ
        (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) z ≠ ⊥ ∧
        PParabolic.essLiminf Θ
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) z ≠ ⊤) ∧
      (∀ᵐ y ∂volume.restrict Θ, ∀ hy : y ∈ Θ,
        (PParabolic.essLiminf Θ
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) ⟨y, hy⟩).toReal =
            PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m y) := by
    intro m
    have hlocal : ∀ z : Θ, ∃ O : Set (PParabolic.Space n × ℝ), IsOpen O ∧
        z.val ∈ O ∧ O ⊆ Θ ∧
        ∃ B : ℝ, ∀ᵐ y ∂volume.restrict O,
          |PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m y| ≤ B := by
      intro z
      obtain ⟨B, hB⟩ := hUpperBounds m
      exact ⟨Θ, hΘ, z.property, subset_rfl, B, hB⟩
    have hcanon :=
      PParabolic.Supersolutions.Internal.Resolutivity.Perron.canonical_representative_identification_all_dimensions
        hn p Θ hΘ (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m)
        (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := (hUpperWeak m))) hlocal
    exact ⟨hcanon.1, hcanon.2.2.1⟩
  have hlowerCanon : ∀ j,
      (∀ z : Θ, PParabolic.essLiminf Θ
        (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y) z ≠ ⊥ ∧
        PParabolic.essLiminf Θ
          (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y) z ≠ ⊤) ∧
      (∀ᵐ y ∂volume.restrict Θ, ∀ hy : y ∈ Θ,
        (PParabolic.essLiminf Θ
          (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y) ⟨y, hy⟩).toReal =
            -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y) := by
    intro j
    have hlocal : ∀ z : Θ, ∃ O : Set (PParabolic.Space n × ℝ), IsOpen O ∧
        z.val ∈ O ∧ O ⊆ Θ ∧
        ∃ B : ℝ, ∀ᵐ y ∂volume.restrict O,
          |(-PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y)| ≤ B := by
      intro z
      obtain ⟨B, hB⟩ := hLowerBounds j
      refine ⟨Θ, hΘ, z.property, subset_rfl, B, ?_⟩
      filter_upwards [hB] with y hy
      simpa only [abs_neg] using hy
    have hcanon :=
      PParabolic.Supersolutions.Internal.Resolutivity.Perron.canonical_representative_identification_all_dimensions
        hn p Θ hΘ (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y)
        (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := (hLowerWeak j))) hlocal
    exact ⟨hcanon.1, hcanon.2.2.1⟩
  have hupperId : ∀ m, ∀ᵐ z ∂volume.restrict Θ,
      upper m z = (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m z : EReal) := by
    intro m
    filter_upwards [hupperCanon m |>.2, ae_restrict_mem hΘ.measurableSet] with z hzcan hz
    calc
      upper m z = PParabolic.essLiminf Θ
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) ⟨z, hz⟩ := hUpperRep m ⟨z, hz⟩
      _ = (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m z : EReal) := by
        have hfinite := (hupperCanon m).1 ⟨z, hz⟩
        calc
          _ = (((PParabolic.essLiminf Θ
              (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) ⟨z, hz⟩).toReal : ℝ) : EReal) :=
            (EReal.coe_toReal hfinite.2 hfinite.1).symm
          _ = (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m z : EReal) :=
            congrArg (fun r : ℝ => (r : EReal)) (hzcan hz)
  have hlowerId : ∀ j, ∀ᵐ z ∂volume.restrict Θ,
      lower j z = (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j z : EReal) := by
    intro j
    filter_upwards [hlowerCanon j |>.2, ae_restrict_mem hΘ.measurableSet] with z hzcan hz
    calc
      lower j z = -PParabolic.essLiminf Θ
          (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y) ⟨z, hz⟩ :=
            hLowerRep j ⟨z, hz⟩
      _ = (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j z : EReal) := by
        have hfinite := (hlowerCanon j).1 ⟨z, hz⟩
        have hcan : PParabolic.essLiminf Θ
            (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y) ⟨z, hz⟩ =
              ((-PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j z : ℝ) : EReal) := by
          calc
            _ = (((PParabolic.essLiminf Θ
                (fun y => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j y) ⟨z, hz⟩).toReal : ℝ) : EReal) :=
              (EReal.coe_toReal hfinite.2 hfinite.1).symm
            _ = ((-PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j z : ℝ) : EReal) :=
              congrArg (fun r : ℝ => (r : EReal)) (hzcan hz)
        rw [hcan]
        simp only [EReal.coe_neg, neg_neg]
  have hbothId : ∀ᵐ z ∂volume.restrict Θ,
      (∀ m, upper m z = (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m z : EReal)) ∧
      (∀ j, lower j z = (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j z : EReal)) := by
    filter_upwards [ae_all_iff.mpr hupperId, ae_all_iff.mpr hlowerId] with z hU hL
    exact ⟨hU, hL⟩
  have hnegBody : PParabolic.Perron.Internal.Resolutivity.Argument.negativeLimitBody d W c.q (fun m => c.ψ (ns m))
      (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) wt w :=
    hnegative.2.2.2.2.1
  have hnegAE : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      (∀ j, Antitone (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue
        (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z) ∧
        Tendsto (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue
          (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z) atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z))) ∧
      Antitone (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z) ∧
      Tendsto (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z)
        atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z)) := hnegBody.2.2.2.1
  have hposBody : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ
      D.gradient c.h c.M c.ρ H := hpositive.2.2.1
  have hposAE : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      ((∀ j, 0 ≤ PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ
          D.gradient j z ∧
        PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z ≤ c.M * c.ρ j z ∧
        PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z ≤ c.h * z.2) ∧
        Monotone (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z) ∧
        Tendsto (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ
          D.gradient j z) atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z)) ∧
        0 ≤ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z ∧ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z ≤ c.h * z.2) := hposBody.2.1
  have hwtMem : ∀ j, MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j)) 2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    have hmem := hnegBody.2.2.1 2 (by norm_num) (by norm_num)
    exact hmem.2.2.1
  have hwMem : MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w) 2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    have hmem := hnegBody.2.2.1 2 (by norm_num) (by norm_num)
    exact hmem.2.2.2
  have hwtPair := hpaired.2.2.2.2.1
  have hwtMeasure : TendstoInMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
      (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j)) atTop (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (fun j => (hwtMem j).aestronglyMeasurable) hwMem.aestronglyMeasurable hwtPair
  obtain ⟨js, hjs, hwtAE⟩ := hwtMeasure.exists_seq_tendsto_ae
  have hsourceIds : ∀ᵐ z ∂volume.restrict Θ,
      (∀ m, upper m z = (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m z : EReal)) ∧
      (∀ j, lower j z = (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j z : EReal)) := hbothId
  have hlim : ∀ᵐ z ∂volume.restrict Θ,
      Tendsto (fun m => upper m z) atTop
        (𝓝 ((D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z : ℝ) : EReal)) ∧
      Tendsto (fun j => lower (js j) z) atTop
        (𝓝 ((D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z : ℝ) : EReal)) := by
    have hnegAEΘ := (Measure.absolutelyContinuous_of_le hmeasure).ae_le hnegAE
    have hposAEΘ := (Measure.absolutelyContinuous_of_le hmeasure).ae_le hposAE
    have hwtAEΘ := (Measure.absolutelyContinuous_of_le hmeasure).ae_le hwtAE
    filter_upwards [hsourceIds, hnegAEΘ, hposAEΘ, hwtAEΘ] with z hzIds hzNeg hzPos hzWt
    have hupperReal : Tendsto
        (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m z) atTop
        (𝓝 (D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z)) := by
      have hF : Tendsto (fun _ : ℕ => D.F z) atTop (𝓝 (D.F z)) := tendsto_const_nhds
      have hH : Tendsto (fun _ : ℕ => PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z) atTop
          (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z)) := tendsto_const_nhds
      have h := (hF.add hH).add hzNeg.2.2
      simpa only [PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue, PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt, PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue] using h
    have hlowerReal : Tendsto
        (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt (js j) z) atTop
        (𝓝 (D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z)) := by
      have hpositiveLimit : Tendsto
          (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns (js j)) z)
          atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z)) :=
        hzPos.2.2.1.comp (hpositive.1.tendsto_atTop.comp hjs.tendsto_atTop)
      have hF : Tendsto (fun _ : ℕ => D.F z) atTop (𝓝 (D.F z)) := tendsto_const_nhds
      have h := (hF.add hpositiveLimit).add hzWt
      simpa only [PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue] using h
    have hupperE : Tendsto (fun m => (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m z : EReal)) atTop
        (𝓝 ((D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z : ℝ) : EReal)) := by
      exact (continuous_coe_real_ereal.continuousAt.tendsto.comp hupperReal)
    have hlowerE : Tendsto
        (fun j => (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt (js j) z : EReal)) atTop
        (𝓝 ((D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z : ℝ) : EReal)) := by
      exact (continuous_coe_real_ereal.continuousAt.tendsto.comp hlowerReal)
    constructor
    · exact hupperE.congr' (Filter.Eventually.of_forall fun m => (hzIds.1 m).symm)
    · exact hlowerE.congr' (Filter.Eventually.of_forall fun j => (hzIds.2 (js j)).symm)
  exact ⟨hbothId, ⟨js, hjs, hlim⟩⟩


/-- Assuming `hD` gives an admissible datum and `hpositive`, `hnegative`, `hpaired`, and `hcompetitors` give the correction,
limit, and competitor properties, the canonical representatives satisfy the full-measure
Perron squeeze by the same source limit. -/
private theorem source_squeeze_ae {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘne : Θ.Nonempty)
    (hΘ : IsOpen Θ) (hΘb : Bornology.IsBounded Θ)
    (hΘQ : closure Θ ⊆ d.Q) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
    (hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
    (hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms)
    (Csing Cdeg : ℝ) (hpaired : PParabolic.Perron.Internal.Resolutivity.Argument.pairedSourceBody d D c W H ns wt w ms Csing Cdeg)
    (upper lower : ℕ → PParabolic.Space n × ℝ → EReal)
    (hcompetitors : PParabolic.Perron.Internal.Resolutivity.Argument.competitorSourceBody d Θ hΘQ D hD c W H ns ν wt upper lower) :
    ∀ᵐ z ∂volume.restrict Θ,
      ((D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z : ℝ) : EReal) ≤
        PParabolic.lowerPerronEnvelope p Θ
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) z ∧
      PParabolic.lowerPerronEnvelope p Θ
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) z ≤
        PParabolic.upperPerronEnvelope p Θ
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) z ∧
      PParabolic.upperPerronEnvelope p Θ
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) z ≤
        ((D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z : ℝ) : EReal) := by
  classical
  obtain ⟨_hids, ⟨js, _hjs, hlimits⟩⟩ :=
    source_representative_ae_and_limits hn p d Θ hΘ hΘQ D hD c W H ns ν
      hpositive wt w ms hnegative Csing Cdeg hpaired upper lower hcompetitors
  rcases hcompetitors with ⟨_hreaction, _hupperRaw, _hlowerRaw,
    _hupperBound, _hlowerBound, _hupperRep, _hlowerRep, _hupperCollar,
    _hlowerCollar, _hupperBoundary, _hlowerBoundary, hupperClass, hlowerClass⟩
  obtain ⟨_m, _M, _hmin, _hminOrder, _hmax, _hmaxOrder, _hupperNonempty,
    _hlowerNonempty, horder⟩ :=
    PParabolic.Perron.Internal.PotentialTheory.perron_order_finiteness_full_range_source
      hn p Θ hΘne hΘ hΘb (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD)
  filter_upwards [hlimits, ae_restrict_mem hΘ.measurableSet] with z hzlim hz
  obtain ⟨_hsourceLower, hlowerUpper, _hupperSource, _hbounded⟩ := horder z hz
  have hsourceLower :
      ((D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z : ℝ) : EReal) ≤
        PParabolic.lowerPerronEnvelope p Θ
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) z := by
    apply le_of_tendsto hzlim.2
    exact Filter.Eventually.of_forall fun j => by
      change lower (js j) z ≤
        ⨆ v : PParabolic.lowerPerronClass p Θ
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD), v.1 z
      exact le_iSup (fun v : PParabolic.lowerPerronClass p Θ
        (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) => v.1 z)
        ⟨lower (js j), hlowerClass (js j)⟩
  have hupperSource :
      PParabolic.upperPerronEnvelope p Θ
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) z ≤
        ((D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z : ℝ) : EReal) := by
    apply ge_of_tendsto hzlim.1
    exact Filter.Eventually.of_forall fun m => by
      change (⨅ v : PParabolic.upperPerronClass p Θ
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD), v.1 z) ≤ upper m z
      exact iInf_le (fun v : PParabolic.upperPerronClass p Θ
        (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) => v.1 z)
        ⟨upper m, hupperClass m⟩
  exact ⟨hsourceLower, hlowerUpper, hupperSource⟩


private theorem source_continuousOn_eq_of_ae_eq_on_open {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {f g : PParabolic.Space n × ℝ → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hEq : f =ᵐ[volume.restrict U] g) : ∀ x ∈ U, f x = g x := by
  intro x hx
  by_contra hne
  have hneAbs : 0 < |f x-g x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let δfTarget : ℝ := |f x-g x|/3
  have hδfTarget : 0 < δfTarget := by dsimp [δfTarget]; positivity
  obtain ⟨δf,hδf,hfclose⟩ := Metric.continuousAt_iff.mp
    (hf.continuousAt (hU.mem_nhds hx)) δfTarget hδfTarget
  obtain ⟨δg,hδg,hgclose⟩ := Metric.continuousAt_iff.mp
    (hg.continuousAt (hU.mem_nhds hx)) δfTarget hδfTarget
  let δ := min δf δg
  have hδ : 0 < δ := lt_min hδf hδg
  let S : Set (PParabolic.Space n × ℝ) := Metric.ball x δ ∩ U
  have hSopen : IsOpen S := Metric.isOpen_ball.inter hU
  have hSsubU : S ⊆ U := inter_subset_right
  have hnull : volume.restrict U {z | f z ≠ g z} = 0 := by
    have h0 := ae_iff.mp hEq
    simpa only [ne_eq, not_not] using h0
  have hSsubbad : S ⊆ {z | f z ≠ g z} := by
    intro z hz heq
    have hdist : dist z x < δ := Metric.mem_ball.mp hz.1
    have hclosef := hfclose (hdist.trans_le (min_le_left _ _))
    have hcloseg := hgclose (hdist.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at hclosef hcloseg
    have hfx : |f x-f z| < δfTarget := by
      calc
        |f x-f z| = |f z-f x| := abs_sub_comm _ _
        _ = dist (f z) (f x) := by rw [Real.dist_eq]
        _ < δfTarget := hclosef
    have hgx : |g z-g x| < δfTarget := by
      calc
        |g z-g x| = dist (g z) (g x) := by rw [Real.dist_eq]
        _ < δfTarget := hcloseg
    have hdecomp : f x-g x = (f x-f z)+(g z-g x) := by rw [heq]; ring
    have htriangle : |f x-g x| ≤ |f x-f z|+|g z-g x| := by
      rw [hdecomp]
      exact abs_add_le _ _
    have hlt : |f x-g x| < δfTarget+δfTarget :=
      lt_of_le_of_lt htriangle (add_lt_add hfx hgx)
    dsimp [δfTarget] at hlt
    linarith
  have hzero : volume S = 0 := by
    apply le_antisymm
    · calc
        volume S = volume.restrict U S := by
          rw [Measure.restrict_apply hSopen.measurableSet]
          rw [Set.inter_eq_left.mpr hSsubU]
        _ ≤ volume.restrict U {z | f z ≠ g z} := measure_mono hSsubbad
        _ = 0 := hnull
    · positivity
  exact hSopen.measure_ne_zero volume
    ⟨x,Metric.mem_ball_self hδ,hx⟩ hzero

/-- Assuming `hD` gives an admissible datum and `hpositive`, `hnegative`, `hpaired`, and `hcompetitors` give the correction,
limit, and competitor properties, continuity of the Perron envelopes upgrades the
almost-everywhere squeeze to pointwise equality on the fixed cylinder. -/
private theorem source_continuous_envelope_equality {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ))
    (hΘne : Θ.Nonempty) (hΘ : IsOpen Θ) (hΘb : Bornology.IsBounded Θ)
    (hΘQ : closure Θ ⊆ d.Q) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ)
    (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
    (hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
    (hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms)
    (Csing Cdeg : ℝ) (hpaired : PParabolic.Perron.Internal.Resolutivity.Argument.pairedSourceBody d D c W H ns wt w ms Csing Cdeg)
    (upper lower : ℕ → PParabolic.Space n × ℝ → EReal)
    (hcompetitors : PParabolic.Perron.Internal.Resolutivity.Argument.competitorSourceBody d Θ hΘQ D hD c W H ns ν wt upper lower) :
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceFixedDataBody d Θ hΘQ D hD H w := by
  classical
  have hclosureΘ : closure Θ ⊆ closure d.Q := hΘQ.trans subset_closure
  have hFcont : ContinuousOn D.F (closure Θ) := hD.1.mono hclosureΘ
  let fD9 : C(frontier Θ, ℝ) :=
    ⟨fun ζ => D.F ζ.val,
      continuousOn_iff_continuous_domRestrict.mp
        (hFcont.mono frontier_subset_closure)⟩
  have hD9aRaw :=
    PParabolic.Perron.Internal.Resolutivity.Argument.apply_D9a_to_source_boundary
      hn p Θ hΘne hΘ hΘb D.F hFcont
  have hD9bRaw :=
    PParabolic.Perron.Internal.Resolutivity.Argument.apply_D9b_to_source_boundary
      hn p Θ hΘne hΘ hΘb D.F hFcont
  have hBoundaryEq : fD9 = PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD := by
    ext ζ
    rfl
  have hD9a :
      (∀ z ∈ Θ, PParabolic.upperPerronEnvelope p Θ fD9 z ≠ ⊥ ∧
        PParabolic.upperPerronEnvelope p Θ fD9 z ≠ ⊤) ∧
      PParabolic.IsPParabolic p Θ
        (fun z => (PParabolic.upperPerronEnvelope p Θ fD9 z).toReal) ∧
      (∀ z ∈ Θ,
        (((PParabolic.upperPerronEnvelope p Θ fD9 z).toReal : ℝ) : EReal) =
          PParabolic.upperPerronEnvelope p Θ fD9 z) ∧
      ∀ z ∈ Θ, ∀ r : ℝ, (r : EReal) =
        PParabolic.upperPerronEnvelope p Θ fD9 z →
          r = (PParabolic.upperPerronEnvelope p Θ fD9 z).toReal := by
    simpa only [fD9] using hD9aRaw
  have hD9b :
      (∀ z ∈ Θ, PParabolic.lowerPerronEnvelope p Θ fD9 z ≠ ⊥ ∧
        PParabolic.lowerPerronEnvelope p Θ fD9 z ≠ ⊤) ∧
      PParabolic.IsPParabolic p Θ
        (fun z => (PParabolic.lowerPerronEnvelope p Θ fD9 z).toReal) ∧
      ∀ z ∈ Θ,
        (((PParabolic.lowerPerronEnvelope p Θ fD9 z).toReal : ℝ) : EReal) =
          PParabolic.lowerPerronEnvelope p Θ fD9 z := by
    simpa only [fD9] using hD9bRaw
  have hsq := source_squeeze_ae hn p d Θ hΘne hΘ hΘb hΘQ D hD c W H ns ν
    hpositive wt w ms hnegative Csing Cdeg hpaired upper lower hcompetitors
  have henvEqAE :
      (fun z => PParabolic.lowerPerronEnvelope p Θ fD9 z) =ᵐ[volume.restrict Θ]
      (fun z => PParabolic.upperPerronEnvelope p Θ fD9 z) := by
    filter_upwards [hsq] with z hz
    exact le_antisymm hz.2.1 (hz.2.2.trans hz.1)
  have hrealEq :
      (fun z => (PParabolic.lowerPerronEnvelope p Θ fD9 z).toReal) =ᵐ[volume.restrict Θ]
      (fun z => (PParabolic.upperPerronEnvelope p Θ fD9 z).toReal) := by
    filter_upwards [henvEqAE] with z hz
    exact congrArg EReal.toReal hz
  have hrealPoint := source_continuousOn_eq_of_ae_eq_on_open hΘ
    hD9b.2.1.1 hD9a.2.1.1 hrealEq
  have henvPoint : ∀ z ∈ Θ,
      PParabolic.lowerPerronEnvelope p Θ fD9 z =
        PParabolic.upperPerronEnvelope p Θ fD9 z := by
    intro z hz
    calc
      PParabolic.lowerPerronEnvelope p Θ fD9 z =
          (((PParabolic.lowerPerronEnvelope p Θ fD9 z).toReal : ℝ) : EReal) :=
        (hD9b.2.2 z hz).symm
      _ = (((PParabolic.upperPerronEnvelope p Θ fD9 z).toReal : ℝ) : EReal) :=
        congrArg (fun x : ℝ => (x : EReal)) (hrealPoint z hz)
      _ = PParabolic.upperPerronEnvelope p Θ fD9 z := hD9a.2.2.1 z hz
  change
    (∀ z ∈ Θ,
      PParabolic.lowerPerronEnvelope p Θ
        (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) z =
          PParabolic.upperPerronEnvelope p Θ
            (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) z ∧
        PParabolic.lowerPerronEnvelope p Θ
            (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) z ≠ ⊥ ∧
        PParabolic.lowerPerronEnvelope p Θ
            (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) z ≠ ⊤) ∧
      ∀ᵐ z ∂volume.restrict Θ,
        (PParabolic.lowerPerronEnvelope p Θ
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) z).toReal =
          D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z
  refine ⟨?_, ?_⟩
  · intro z hz
    have heq := henvPoint z hz
    have hfinite := hD9b.1 z hz
    have heqSource :
        PParabolic.lowerPerronEnvelope p Θ
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) z =
        PParabolic.upperPerronEnvelope p Θ
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) z := by
      simpa only [← hBoundaryEq] using heq
    have hfiniteSource :
        PParabolic.lowerPerronEnvelope p Θ
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) z ≠ ⊥ ∧
        PParabolic.lowerPerronEnvelope p Θ
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) z ≠ ⊤ := by
      simpa only [← hBoundaryEq] using hfinite
    exact ⟨heqSource, hfiniteSource.1, hfiniteSource.2⟩
  · filter_upwards [hsq] with z hz
    have htotal :
        PParabolic.lowerPerronEnvelope p Θ
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD) z =
          ((D.F z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z : ℝ) : EReal) :=
      le_antisymm (hz.2.1.trans hz.2.2) hz.1
    have hreal := congrArg EReal.toReal htotal
    simpa only [EReal.toReal_coe] using hreal


/-- Assuming `hD` gives an admissible datum and `hpositive`, `hnegative`, `hpaired`, and `hcompetitors` give the correction,
limit, and competitor properties, the canonical limits satisfy the Perron squeeze and have
equal continuous representatives. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.source_fixed_data_equality {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘne : Θ.Nonempty) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d) (hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
    (hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms)
    (Csing Cdeg : ℝ) (hCsing : 0 < Csing) (hCdeg : 0 < Cdeg)
    (hpaired : PParabolic.Perron.Internal.Resolutivity.Argument.pairedSourceBody d D c W H ns wt w ms Csing Cdeg)
    (upper lower : ℕ → PParabolic.Space n × ℝ → EReal)
    (hcompetitors : PParabolic.Perron.Internal.Resolutivity.Argument.competitorSourceBody d Θ hΘQ D hD c W H ns ν wt upper lower) :
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceFixedDataDetailedBody d Θ hΘQ D hD c W H ns wt w upper lower := by
  let _ := hc
  let _ := h30
  let _ := hW
  let _ := hCsing
  let _ := hCdeg
  have hrepresentatives := Wiener.Resolutivity.Argument.source_representative_ae_and_limits hn p d Θ hΘ hΘQ D hD c W H ns ν
    hpositive wt w ms hnegative Csing Cdeg hpaired upper lower hcompetitors
  have hsqueeze := Wiener.Resolutivity.Argument.source_squeeze_ae hn p d Θ hΘne hΘ hΘb hΘQ D hD c W H ns ν
    hpositive wt w ms hnegative Csing Cdeg hpaired upper lower hcompetitors
  have hfixed := Wiener.Resolutivity.Argument.source_continuous_envelope_equality hn p d Θ hΘne hΘ hΘb hΘQ D hD c W H ns ν
    hpositive wt w ms hnegative Csing Cdeg hpaired upper lower hcompetitors
  exact ⟨hrepresentatives.1, hrepresentatives.2, hsqueeze, hfixed⟩

/-- Assuming `hD` gives an admissible datum and `hpositive`, `hnegative`, and `hpaired` give
the correction and limit properties, the fixed-data conclusion holds in the stated exponent
range. -/
private theorem source_b1_fixed_data {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (_hp : ((2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) ∧ p.val < 2) ∨
      2 < p.val)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘne : Θ.Nonempty)
    (hΘ : IsOpen Θ) (hΘb : Bornology.IsBounded Θ)
    (hΘQ : closure Θ ⊆ d.Q) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (_hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (_Cen _Cst : ℝ) (_F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (_R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (_h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n _Cen _Cst _F ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n _F _R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n _R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (_hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d _F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
    (hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
    (hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms)
    (Csing Cdeg : ℝ) (_hCsing : 0 < Csing) (_hCdeg : 0 < Cdeg)
    (hpaired : PParabolic.Perron.Internal.Resolutivity.Argument.pairedSourceBody d D c W H ns wt w ms Csing Cdeg) :
    ∃ upper lower : ℕ → PParabolic.Space n × ℝ → EReal,
      PParabolic.Perron.Internal.Resolutivity.Argument.competitorSourceBody d Θ hΘQ D hD c W H ns ν wt upper lower ∧
      (∀ m (φ : PParabolic.Analysis.smoothTestSubmodule Θ), (∀ z, 0 ≤ φ.val z) →
        ((∫ z in Θ, D.residual z * φ.val z) +
            (∫ z in Θ, c.h * φ.val z) +
            (∫ z in Θ, c.q.val z * φ.val z) = 0) ∧
          ((∫ z in Θ, D.residual z * φ.val z) +
              (∫ z in Θ, c.h * φ.val z) +
              (∫ z in Θ, c.q.val z * φ.val z) ≤
            ∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperValue D c W H ns m) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceUpperGradient D c W H ns m)
              φ.val z)) ∧
      (∀ j (φ : PParabolic.Analysis.smoothTestSubmodule Θ),
        (∫ z in Θ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerValue D c W ns wt j) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceLowerGradient D c W ns wt j)
          φ.val z) =
          (∫ z in Θ, D.residual z * φ.val z) +
            (∫ z in Θ, c.h * φ.val z) -
            ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest (subset_closure.trans hΘQ) φ) +
            (∫ z in Θ, c.q.val z * φ.val z) ∧
        ((∫ z in Θ, D.residual z * φ.val z) +
            (∫ z in Θ, c.h * φ.val z) -
            ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest (subset_closure.trans hΘQ) φ) +
            (∫ z in Θ, c.q.val z * φ.val z)) =
          -ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest (subset_closure.trans hΘQ) φ) ∧
        ((∀ z, 0 ≤ φ.val z) →
          -ν (ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest (subset_closure.trans hΘQ) φ) ≤ 0)) ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceFixedDataDetailedBody d Θ hΘQ D hD c W H ns wt w upper lower := by
  have hn' : 1 ≤ n := le_trans (by norm_num) hn
  obtain ⟨upper, lower, hcomplete⟩ :=
    PParabolic.Perron.Internal.Resolutivity.Argument.source_competitors_complete hn' p d Θ hΘ hΘb hΘQ D hD c _hc
      _Cen _Cst _F _R _h30 W _hW H ns ν hpositive wt w ms hnegative
  refine ⟨upper, lower, hcomplete.1, hcomplete.2.1, hcomplete.2.2, ?_⟩
  exact PParabolic.Perron.Internal.Resolutivity.Argument.source_fixed_data_equality hn' p d Θ hΘne hΘ hΘb hΘQ D hD c
    _hc _Cen _Cst _F _R _h30 W _hW H ns ν hpositive wt w ms hnegative
    Csing Cdeg _hCsing _hCdeg hpaired upper lower hcomplete.1

end Wiener.Resolutivity.Argument
