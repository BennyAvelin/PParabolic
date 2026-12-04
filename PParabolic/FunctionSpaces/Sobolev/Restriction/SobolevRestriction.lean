/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.SobolevClasses
import PParabolic.FunctionSpaces.Sobolev.CompactSobolevLocality
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Comparison
end Wiener.LocalEnergy.Singular.Comparison


/-! Literal continuous linear restriction of full Sobolev classes. No boundary
condition or compact containment is imposed on the smaller open set. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

namespace Wiener.LocalEnergy.Singular.Comparison

variable {n : ℕ} {D U : Set (PParabolic.Space n)}

/-- Restrict an actual Lp class by restricting its measure. -/
def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictLp (p : PParabolic.Exponent) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hUD : U ⊆ D) : Lp E p.q (volume.restrict D) →L[ℝ] Lp E p.q (volume.restrict U) :=
  LinearMap.mkContinuous
    { toFun v := ((Lp.memLp v).mono_measure (Measure.restrict_mono hUD le_rfl)).toLp v
      map_add' v w := by
        apply Lp.ext
        filter_upwards [((Lp.memLp (v + w)).mono_measure
            (Measure.restrict_mono hUD le_rfl)).coeFn_toLp,
          ((Lp.memLp v).mono_measure (Measure.restrict_mono hUD le_rfl)).coeFn_toLp,
          ((Lp.memLp w).mono_measure (Measure.restrict_mono hUD le_rfl)).coeFn_toLp,
          Lp.coeFn_add
            (((Lp.memLp v).mono_measure (Measure.restrict_mono hUD le_rfl)).toLp v)
            (((Lp.memLp w).mono_measure (Measure.restrict_mono hUD le_rfl)).toLp w),
          ae_mono (Measure.restrict_mono hUD le_rfl) (Lp.coeFn_add v w)]
          with x hsum hv hw hadd hvw
        rw [hadd, Pi.add_apply, hsum, hv, hw, hvw, Pi.add_apply]
      map_smul' r v := by
        apply Lp.ext
        filter_upwards [((Lp.memLp (r • v)).mono_measure
            (Measure.restrict_mono hUD le_rfl)).coeFn_toLp,
          ((Lp.memLp v).mono_measure (Measure.restrict_mono hUD le_rfl)).coeFn_toLp,
          Lp.coeFn_smul r
            (((Lp.memLp v).mono_measure (Measure.restrict_mono hUD le_rfl)).toLp v),
          ae_mono (Measure.restrict_mono hUD le_rfl) (Lp.coeFn_smul r v)]
          with x hscalar hv hr hrv
        simp only [RingHom.id_apply]
        rw [hr, Pi.smul_apply, hscalar, hv, hrv, Pi.smul_apply] }
    1 (fun v => by
      change ‖((Lp.memLp v).mono_measure
        (Measure.restrict_mono hUD le_rfl)).toLp v‖ ≤ 1 * ‖v‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v)
        (eLpNorm_mono_measure _ (Measure.restrict_mono hUD le_rfl)))

private theorem restrictLp_ae (p : PParabolic.Exponent) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hUD : U ⊆ D) (v : Lp E p.q (volume.restrict D)) :
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictLp p E hUD v : PParabolic.Space n → E) =ᵐ[volume.restrict U] (v : PParabolic.Space n → E) :=
  ((Lp.memLp v).mono_measure (Measure.restrict_mono hUD le_rfl)).coeFn_toLp

/-- Restrict both the scalar and physical Hilbert-gradient classes. -/
def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolevPair (p : PParabolic.Exponent) (hUD : U ⊆ D) :
    PParabolic.FunctionSpaces.SobolevLpPair p D →L[ℝ] PParabolic.FunctionSpaces.SobolevLpPair p U :=
  (WithLp.prodContinuousLinearEquiv p.q ℝ _ _).symm.toContinuousLinearMap.comp
    (((PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictLp p ℝ hUD).prodMap (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictLp p (PParabolic.HilbertVec n) hUD)).comp
      (WithLp.prodContinuousLinearEquiv p.q ℝ _ _).toContinuousLinearMap)

/-- Restriction preserves the distributional gradient by testing on the larger
domain and using the support of each compact test. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolevPair_mem (p : PParabolic.Exponent) (hoD : IsOpen D)
    (hUD : U ⊆ D) (z : PParabolic.Sobolev p hoD) :
    PParabolic.FunctionSpaces.Internal.IsSobolevPair p U (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolevPair p hUD z.val) := by
  have hw := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono hUD z.property
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) (Wiener.LocalEnergy.Singular.Comparison.restrictLp_ae p ℝ hUD z.val.fst).symm)
  intro i
  filter_upwards [Wiener.LocalEnergy.Singular.Comparison.restrictLp_ae p (PParabolic.HilbertVec n) hUD z.val.snd] with x hx
  exact congrArg (fun g : PParabolic.HilbertVec n => g i) hx.symm

/-- Full Sobolev restriction to an arbitrary open subset, continuously and linearly. -/
def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev (p : PParabolic.Exponent) (hoD : IsOpen D) (hoU : IsOpen U)
    (hUD : U ⊆ D) : PParabolic.Sobolev p hoD →L[ℝ] PParabolic.Sobolev p hoU :=
  ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolevPair p hUD).comp (PParabolic.FunctionSpaces.Internal.sobolevGraph p hoD).subtypeL).codRestrict
    (PParabolic.FunctionSpaces.Internal.sobolevGraph p hoU) (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolevPair_mem p hoD hUD)

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_value_ae (p : PParabolic.Exponent) (hoD : IsOpen D) (hoU : IsOpen U)
    (hUD : U ⊆ D) (z : PParabolic.Sobolev p hoD) :
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD z).val.fst : PParabolic.Space n → ℝ)
      =ᵐ[volume.restrict U] (z.val.fst : PParabolic.Space n → ℝ) :=
  Wiener.LocalEnergy.Singular.Comparison.restrictLp_ae p ℝ hUD z.val.fst

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_gradient_ae (p : PParabolic.Exponent) (hoD : IsOpen D) (hoU : IsOpen U)
    (hUD : U ⊆ D) (z : PParabolic.Sobolev p hoD) :
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD z).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)
      =ᵐ[volume.restrict U] (z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) :=
  Wiener.LocalEnergy.Singular.Comparison.restrictLp_ae p (PParabolic.HilbertVec n) hUD z.val.snd

/-- Restricting a Sobolev profile preserves every temporal Lr membership. -/
private theorem restrictSobolev_memLp (p : PParabolic.Exponent) (hoD : IsOpen D) (hoU : IsOpen U)
    (hUD : U ⊆ D) {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r : ℝ≥0∞} {z : α → PParabolic.Sobolev p hoD} (hz : MemLp z r μ) :
    MemLp (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD (z t)) r μ :=
  (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD).comp_memLp' hz

end Wiener.LocalEnergy.Singular.Comparison
