/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.Analysis.LpSections
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace Wiener
end Wiener


/-! Pivot-adjoint time dual construction. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace Wiener

private theorem sourceA6_inclusion_contraction {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (v : PParabolic.MixedGraph p hD) :
    ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v‖ ≤ ‖v‖ := by
  change ‖v.val.snd‖ ≤ ‖v‖
  rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm]
  exact le_add_of_nonneg_left (norm_nonneg _)

private theorem sourceA6_adjoint_contraction {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (h : PParabolic.FunctionSpaces.ValueLp D) :
    ‖PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD h‖ ≤ ‖h‖ := by
  have hpoint : ∀ v : PParabolic.MixedGraph p hD,
      ‖inner ℝ h (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)‖ ≤ ‖h‖ * ‖v‖ := by
    intro v
    calc
      ‖inner ℝ h (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)‖ ≤
          ‖h‖ * ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v‖ := norm_inner_le_norm _ _
      _ ≤ ‖h‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_left (sourceA6_inclusion_contraction p hD v) (norm_nonneg _)
  exact @ContinuousLinearMap.opNorm_le_bound ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    (inferInstance : SeminormedAddCommGroup ℝ)
    (inferInstance : NontriviallyNormedField ℝ)
    (inferInstance : NontriviallyNormedField ℝ)
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    (inferInstance : NormedSpace ℝ ℝ)
    (RingHom.id ℝ) (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD h) ‖h‖ (norm_nonneg h) hpoint

/-- The source pairing identity for a time-dependent pivot-adjoint residual. -/
def _root_.PParabolic.Existence.Internal.sourceA6ResidualPairing {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (T : ℝ)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) : Prop :=
  ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, ∀ v : PParabolic.MixedGraph p hD,
    G t v = ∫ x, g (x, t) * (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x
      ∂PParabolic.FunctionSpaces.spatialMeasure D

private def sourceA6AdjointSections {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (F : ℝ → PParabolic.FunctionSpaces.ValueLp D) :
    ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
  fun t => PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (F t)

private theorem sourceA6_adjoint_sections {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (T : ℝ) (F : ℝ → PParabolic.FunctionSpaces.ValueLp D)
    (hFsm : AEStronglyMeasurable F (PParabolic.FunctionSpaces.timeMeasure T)) :
    AEStronglyMeasurable (sourceA6AdjointSections p hD F) (PParabolic.FunctionSpaces.timeMeasure T) :=
  (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD).continuous.comp_aestronglyMeasurable hFsm

private theorem sourceA6_adjoint_section_bound {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (T : ℝ) (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (F : ℝ → PParabolic.FunctionSpaces.ValueLp D)
    (hFbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
      ‖F t‖ ≤ (volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
      ‖sourceA6AdjointSections p hD F t‖ ≤
        (volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖ :=
  hFbound.mono fun t ht => (sourceA6_adjoint_contraction p hD (F t)).trans ht

private theorem sourceA6_adjoint_section_memLp {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (T : ℝ) (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (F : ℝ → PParabolic.FunctionSpaces.ValueLp D)
    (hFsm : AEStronglyMeasurable F (PParabolic.FunctionSpaces.timeMeasure T))
    (hFbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
      ‖F t‖ ≤ (volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) :
    MemLp (sourceA6AdjointSections p hD F) p.dual.q (PParabolic.FunctionSpaces.timeMeasure T) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let hGsm := sourceA6_adjoint_sections p hD T F hFsm
  let hGbound := sourceA6_adjoint_section_bound p hD T g F hFbound
  exact MemLp.of_bound hGsm ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) hGbound

private noncomputable def sourceA6DualOfSections {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (F : ℝ → PParabolic.FunctionSpaces.ValueLp D)
    (hFsm : AEStronglyMeasurable F (PParabolic.FunctionSpaces.timeMeasure T))
    (hFbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
      ‖F t‖ ≤ (volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T :=
  (sourceA6_adjoint_section_memLp p hD T g F hFsm hFbound).toLp
    (sourceA6AdjointSections p hD F)

private theorem sourceA6DualOfSections_ae {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (F : ℝ → PParabolic.FunctionSpaces.ValueLp D)
    (hFsm : AEStronglyMeasurable F (PParabolic.FunctionSpaces.timeMeasure T))
    (hFbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
      ‖F t‖ ≤ (volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) :
    (sourceA6DualOfSections p hD T g F hFsm hFbound :
      ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
        sourceA6AdjointSections p hD F :=
  (sourceA6_adjoint_section_memLp p hD T g F hFsm hFbound).coeFn_toLp

private theorem sourceA6_timeMeasure_ne_zero (T : ℝ) (hT : 0 < T) :
    PParabolic.FunctionSpaces.timeMeasure T ≠ 0 := by
  intro hzero
  have hmeasure : volume (Set.Ioo (0 : ℝ) T) = 0 := by
    simpa [PParabolic.FunctionSpaces.timeMeasure] using congrArg
      (fun m : Measure ℝ => m Set.univ) hzero
  have hmeasure' : T ≤ 0 := by
    simpa [Real.volume_Ioo, hT.le] using hmeasure
  exact (not_lt_of_ge hmeasure') hT

private theorem sourceA6_timeMeasure_mass (T : ℝ) :
    PParabolic.FunctionSpaces.timeMeasure T Set.univ = ENNReal.ofReal T := by
  simp [PParabolic.FunctionSpaces.timeMeasure, Real.volume_Ioo]

private theorem sourceA6_const_eLpNorm (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq : q ≠ 0) (T : ℝ) (hT : 0 < T) :
    eLpNorm (fun _ : ℝ => (1 : ℝ)) q (PParabolic.FunctionSpaces.timeMeasure T) =
      ENNReal.ofReal T ^ (1 / q.toReal) := by
  let ν := PParabolic.FunctionSpaces.timeMeasure T
  have hν : ν ≠ 0 := sourceA6_timeMeasure_ne_zero T hT
  rw [eLpNorm_const (p := q) (1 : ℝ) hq hν]
  rw [sourceA6_timeMeasure_mass T]
  norm_num

private theorem sourceA6_timeLp_bound {E : Type*} [NormedAddCommGroup E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ 0) (T : ℝ) (hT : 0 < T)
    (K : ℝ) (hK : 0 ≤ K) (F : ℝ → E)
    (hF : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, ‖F t‖ ≤ K) :
    (eLpNorm F q (PParabolic.FunctionSpaces.timeMeasure T)).toReal ≤ T ^ (1 / q.toReal) * K := by
  let ν := PParabolic.FunctionSpaces.timeMeasure T
  by_cases hm : AEStronglyMeasurable F ν
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hm, ENNReal.toReal_top]
    exact mul_nonneg (Real.rpow_nonneg hT.le _) hK
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hconst := sourceA6_const_eLpNorm q hq T hT
  have hconstMem : MemLp (fun _ : ℝ => (1 : ℝ)) q ν :=
    MemLp.of_bound aestronglyMeasurable_const 1
      (Eventually.of_forall fun _ => by norm_num)
  have hle : eLpNorm F q ν ≤ ENNReal.ofReal K *
      eLpNorm (fun _ : ℝ => (1 : ℝ)) q ν :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm
      (hF.mono fun t ht => by
        calc
          ‖F t‖ ≤ K := ht
          _ = K * ‖(fun _ : ℝ => (1 : ℝ)) t‖ := by simp) q
  have hright : ENNReal.ofReal K * eLpNorm (fun _ : ℝ => (1 : ℝ)) q ν ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hconstMem.eLpNorm_ne_top
  have hReal := ENNReal.toReal_mono hright hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK, hconst,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hT.le] at hReal
  simpa [mul_comm, mul_left_comm, mul_assoc] using hReal

private theorem sourceA6_pairing_of_sections {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (F : ℝ → PParabolic.FunctionSpaces.ValueLp D)
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hGa : (G : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
      sourceA6AdjointSections p hD F)
    (hFsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
      (F t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => g (x, t)) :
    PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g G := by
  let ν := PParabolic.FunctionSpaces.timeMeasure T
  change ∀ᵐ t ∂ν, ∀ v : PParabolic.MixedGraph p hD,
    (G : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) t v =
      ∫ x, g (x, t) * (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x
      ∂PParabolic.FunctionSpaces.spatialMeasure D
  filter_upwards [hGa, hFsec] with t hGt hFt
  intro v
  have hGpoint : (G : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) t =
      PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (F t) := hGt
  calc
    (G : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) t v =
        PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (F t) v := congrArg (fun f => f v) hGpoint
    _ = inner ℝ (F t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) := rfl
    _ = ∫ x, g (x, t) * (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hFt] with x hx
      rw [hx, Real.inner_apply]

private theorem sourceA6_dual_norm_of_sections {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (hT : 0 < T)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (F : ℝ → PParabolic.FunctionSpaces.ValueLp D)
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hGa : (G : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
      sourceA6AdjointSections p hD F)
    (hSectionBound : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
      ‖sourceA6AdjointSections p hD F t‖ ≤
        (volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) :
    ‖G‖ ≤ T ^ (1 / p.dual.q.toReal) *
      ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) := by
  have hK : 0 ≤ (volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖ :=
    mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (norm_nonneg _)
  rw [Lp.norm_def, eLpNorm_congr_ae hGa]
  exact sourceA6_timeLp_bound p.dual.q (PParabolic.Exponent.q_ne_zero p.dual) T hT _ hK _ hSectionBound

private theorem sourceA6_time_dual_of_sections {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (_hDb : Bornology.IsBounded D)
    (_hDpos : 0 < volume D) (T : ℝ) (hT : 0 < T)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (F : ℝ → PParabolic.FunctionSpaces.ValueLp D)
    (hFsm : AEStronglyMeasurable F (PParabolic.FunctionSpaces.timeMeasure T))
    (hFsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
      (F t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => g (x, t))
    (hFbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
      ‖F t‖ ≤ (volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) :
    ∃ G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T,
      PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g G ∧
      ‖G‖ ≤ T ^ (1 / p.dual.q.toReal) *
        ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) := by
  let hGbound := sourceA6_adjoint_section_bound p hD T g F hFbound
  let G := sourceA6DualOfSections p hD T g F hFsm hFbound
  have hGa := sourceA6DualOfSections_ae p hD T g F hFsm hFbound
  have hpair := sourceA6_pairing_of_sections p hD T g F G hGa hFsec
  have hnorm := sourceA6_dual_norm_of_sections p hD T hT g F G hGa hGbound
  exact ⟨G, hpair, hnorm⟩

/-- A spatial section gives the source residual functional and its integrated norm estimate. -/
theorem _root_.PParabolic.Existence.Internal.source_A6_dual_of_sections {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDpos : 0 < volume D) (T : ℝ) (hT : 0 < T)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (F : ℝ → PParabolic.FunctionSpaces.ValueLp D)
    (hFsm : AEStronglyMeasurable F (PParabolic.FunctionSpaces.timeMeasure T))
    (hFsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
      (F t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => g (x, t))
    (hFbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
      ‖F t‖ ≤ (volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) :
    ∃ G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T,
      PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g G ∧
      ‖G‖ ≤ T ^ (1 / p.dual.q.toReal) *
        ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) := by
  exact Wiener.sourceA6_time_dual_of_sections p hD hDb hDpos T hT g F hFsm hFsec hFbound

end Wiener
end
