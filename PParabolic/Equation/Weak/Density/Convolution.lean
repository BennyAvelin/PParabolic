/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/-
Spatial-only coordinate transport for the nonnegative density approximation. -/

module

public import PParabolic.Equation.Weak.Density.Coordinates
public import PParabolic.FunctionSpaces.Sobolev.SpatialWeakGradientSmoothing
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Density
end Wiener.LocalEnergy.Weak.Density
namespace Wiener.LocalEnergy.Weak.Density.HasSpatialDistributionGradient
end Wiener.LocalEnergy.Weak.Density.HasSpatialDistributionGradient


/-! Joint smoothing commutes with genuine spatial distributional derivatives.
No temporal distributional derivative is used. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Topology Convolution
namespace Wiener.LocalEnergy.Weak.Density

/-- The global spatial distribution identity on the raw product carrier.
Only spatial directions are tested; the gradient has the physical Hilbert norm. -/
def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient {n : ℕ} (f : PParabolic.Space n × ℝ → ℝ)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : Prop :=
  ∀ (i : Fin n) (φ : PParabolic.Space n × ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    (∫ z, f z * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) ∂volume) =
      -(∫ z, g z i * φ z ∂volume)

/-- A genuine spatial distribution identity gives a weak partial derivative in
the spatial coordinate after time. It does not supply a time derivative. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient.coordinate {n : ℕ}
    {f : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hweak : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g) (i : Fin n) :
    PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn univ i.succ
      (fun y => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y))
      (fun y => g (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y) i) := by
  intro η hη hηc _
  let e := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  let φ : PParabolic.Space n × ℝ → ℝ := fun z => η (e z)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hη.comp e.contDiff
  have hφc : HasCompactSupport φ := hηc.comp_homeomorph e.toHomeomorph
  have hsource := hweak i φ hφ hφc
  have hmp : MeasurePreserving e volume volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving
  have hderiv (z : PParabolic.Space n × ℝ) :
      fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = fderiv ℝ η (e z) (PParabolic.FunctionSpaces.Internal.basisVec i.succ) := by
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Density.testSpatialGradient_pullback hη z i
  rw [Measure.restrict_univ]
  calc
    (∫ y, f (e.symm y) * fderiv ℝ η y (PParabolic.FunctionSpaces.Internal.basisVec i.succ)) =
        ∫ z, f z * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) := by
      rw [← hmp.integral_comp e.toHomeomorph.measurableEmbedding]
      simp only [e.symm_apply_apply, hderiv]
    _ = -(∫ z, g z i * φ z) := hsource
    _ = -(∫ y, g (e.symm y) i * η y) := by
      rw [← hmp.integral_comp e.toHomeomorph.measurableEmbedding]
      simp only [e.symm_apply_apply, φ]

/-- Coordinate projection commutes with the literal Banach-valued convolution. -/
private theorem smooth_hilbert_coordinate {n d : ℕ} (p : PParabolic.Exponent)
    {g : PParabolic.Space d → PParabolic.HilbertVec n} (hg : MemLp g p.q volume)
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (x : PParabolic.Space d) (i : Fin n) :
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth r g x i =
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth r (fun y => g y i) x := by
  let P : PParabolic.HilbertVec n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i
  have hi := PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p hg
    (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel d r).continuous
    (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel d r) x
  have h := P.integral_comp_comm hi
  simpa only [PParabolic.Analysis.Internal.SpatialLpMollification.smooth, convolution_def,
    lsmul_apply, P, map_smul, PiLp.proj_apply, smul_eq_mul] using h.symm

/-- The physical gradient of the joint mollification is exactly the joint
mollification of the original physical weak gradient. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.testSpatialGradient_smooth_pullback {n : ℕ} (p : PParabolic.Exponent)
    {f : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hf : MemLp f 2 volume) (hg : MemLp g p.q volume)
    (hweak : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g)
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
      (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
        (fun y => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y)) (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)) z =
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
        (fun y => g (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y)) (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z) := by
  have hfc := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hf
  have hgc := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hg
  let two : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hfc' : MemLp (fun y : PParabolic.Space (n + 1) => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y))
      two.q volume := by simpa [two, PParabolic.Exponent.q] using hfc
  apply PiLp.ext
  intro i
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.testSpatialGradient_pullback (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth two hfc' r),
    PParabolic.FunctionSpaces.Internal.SpatialLpMollification.fderiv_smooth_apply two hfc' (hweak.coordinate i),
    Wiener.LocalEnergy.Weak.Density.smooth_hilbert_coordinate p hgc]

end Wiener.LocalEnergy.Weak.Density
