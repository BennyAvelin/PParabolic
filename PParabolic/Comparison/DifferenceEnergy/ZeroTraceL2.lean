/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.FunctionSpaces.Sobolev.SobolevFoundations.Banach
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
namespace Wiener
end Wiener

public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Wiener

/-- The actual zero-trace W1p class and L2 class have the same spatial value. -/
@[expose] def _root_.PParabolic.Comparison.Internal.zeroTraceL2Graph {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : Submodule ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hD × Lp ℝ 2 (volume.restrict D)) where
  carrier := {z | (z.1.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] z.2}
  zero_mem' := (Lp.coeFn_zero ℝ p.q _).trans (Lp.coeFn_zero ℝ 2 _).symm
  add_mem' := by
    intro z w hz hw
    change (z.1.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] z.2 at hz
    change (w.1.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] w.2 at hw
    exact (Lp.coeFn_add z.1.val.fst w.1.val.fst).trans
      ((hz.add hw).trans (Lp.coeFn_add z.2 w.2).symm)
  smul_mem' := by
    intro c z hz
    change (z.1.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] z.2 at hz
    exact (Lp.coeFn_smul c z.1.val.fst).trans
      ((hz.const_smul c).trans (Lp.coeFn_smul c z.2).symm)

/-- No finite spatial measure or Poincare inequality is needed for the mixed graph. -/
private theorem isClosed_zeroTraceL2Graph {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : IsClosed (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD : Set (PParabolic.FunctionSpaces.ZeroTraceClass p hD × Lp ℝ 2 (volume.restrict D))) := by
  apply IsSeqClosed.isClosed
  intro zs z hzs hz
  have hv : Tendsto (fun k => (zs k).1.val.fst) atTop (𝓝 z.1.val.fst) :=
    ((WithLp.continuous_fst p.q _ _).comp
      (continuous_subtype_val.comp continuous_fst)).tendsto z |>.comp hz
  have h2 : Tendsto (fun k => (zs k).2) atTop (𝓝 z.2) :=
    continuous_snd.tendsto z |>.comp hz
  have hvm := tendstoInMeasure_of_tendsto_eLpNorm p.q_ne_zero
    (fun k => Lp.aestronglyMeasurable ((zs k).1.val.fst))
    (Lp.aestronglyMeasurable z.1.val.fst)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hv)
  have h2m := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (fun k => Lp.aestronglyMeasurable ((zs k).2))
    (Lp.aestronglyMeasurable z.2)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp h2)
  exact tendstoInMeasure_ae_unique hvm
    (h2m.congr (fun k => by
      have hk : ((zs k).1.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (zs k).2 := hzs k
      exact hk.symm) EventuallyEq.rfl)

instance _root_.PParabolic.Comparison.Internal.zeroTraceL2Graph_completeSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : CompleteSpace (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) :=
  (Wiener.isClosed_zeroTraceL2Graph p hD).completeSpace_coe

/-- The L2 embedding is the second projection of the actual mixed graph. -/
@[expose] def _root_.PParabolic.Comparison.Internal.zeroTraceL2Inclusion {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD →L[ℝ] Lp ℝ 2 (volume.restrict D) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD).subtypeL

private theorem zeroTraceL2Inclusion_injective {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : Function.Injective (PParabolic.Comparison.Internal.zeroTraceL2Inclusion p hD) := by
  intro z w he
  have h2 : z.val.2 = w.val.2 := he
  have hz : (z.val.1.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] z.val.2 := z.property
  have hw : (w.val.1.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] w.val.2 := w.property
  have hval : z.val.1.val.fst = w.val.1.val.fst := Lp.ext
    (hz.trans ((congrArg (fun a : Lp ℝ 2 (volume.restrict D) =>
      (a : PParabolic.Space n → ℝ)) h2).eventuallyEq.trans hw.symm))
  have h1 := PParabolic.FunctionSpaces.ZeroTraceClass.value_injective p hD hval
  exact Subtype.ext (Prod.ext h1 h2)
end Wiener
