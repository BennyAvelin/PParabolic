/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Bounded L² pullback when the actual pushforward measure is dominated.
This constructs actual AE classes and never selects pointwise path values. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Singular

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

/-- Literal composition on L² for a map with dominated pushforward, as a
continuous linear contraction. In particular this covers restriction. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.dominatedPullbackL2 (F : α → β) (hF : Measurable F) (hmap : μ.map F ≤ ν) :
    Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ := by
  let P (f : Lp ℝ 2 ν) : Lp ℝ 2 μ :=
    (((Lp.memLp f).mono_measure hmap).comp_of_map hF.aemeasurable).toLp (f ∘ F)
  have hP (f : Lp ℝ 2 ν) : (P f : α → ℝ) =ᵐ[μ] (f ∘ F) :=
    (((Lp.memLp f).mono_measure hmap).comp_of_map hF.aemeasurable).coeFn_toLp
  have hQ : QuasiMeasurePreserving F μ ν :=
    ⟨hF.aemeasurable, Measure.absolutelyContinuous_of_le hmap⟩
  let L : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := P
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hP (f+g), hP f, hP g, hQ.ae (Lp.coeFn_add f g),
          Lp.coeFn_add (P f) (P g)] with x hp hf hg ha hb
        simpa only [Function.comp_apply, Pi.add_apply, hp, hf, hg, ha] using hb.symm
      map_smul' := by
        intro a f
        apply Lp.ext
        filter_upwards [hP (a • f), hP f, hQ.ae (Lp.coeFn_smul a f),
          Lp.coeFn_smul a (P f)] with x hp hf ha hb
        simpa only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hp, hf, ha] using hb.symm }
  exact L.mkContinuous 1 (fun f => by
    change ‖P f‖ ≤ 1*‖f‖
    rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hP f),
      ← eLpNorm_map_measure ((Lp.aestronglyMeasurable f).mono_measure hmap) hF.aemeasurable]
    exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (eLpNorm_mono_measure _ hmap))

/-- The bounded pullback has precisely the literal AE-composition meaning. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.coeFn_dominatedPullbackL2 (F : α → β) (hF : Measurable F)
    (hmap : μ.map F ≤ ν) (f : Lp ℝ 2 ν) :
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.dominatedPullbackL2 F hF hmap f : α → ℝ) =ᵐ[μ] (f ∘ F) :=
  (((Lp.memLp f).mono_measure hmap).comp_of_map hF.aemeasurable).coeFn_toLp

end Wiener.LocalEnergy.Singular
