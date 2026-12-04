/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletReflexivity
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Obstacle

private def cDataTimeInverse {T : ℝ} (hT : 0 < T) :
    ℝ → PParabolic.FunctionSpaces.Evolution.Time 0 T := by
  let : Nonempty (PParabolic.FunctionSpaces.Evolution.Time 0 T) :=
    ⟨⟨T / 2, by constructor <;> linarith⟩⟩
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).invFun

private theorem cDataTimeValMeasurePreserving {T : ℝ} :
    MeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) (PParabolic.FunctionSpaces.timeMeasure T) := by
  change MeasurePreserving (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)
    (volume.comap (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ))
    (volume.restrict (Set.Ioo 0 T))
  exact measurePreserving_subtype_coe (μa := volume) measurableSet_Ioo

private theorem cDataTimeInvMeasurePreserving {T : ℝ} (hT : 0 < T) :
    MeasurePreserving (cDataTimeInverse hT) (PParabolic.FunctionSpaces.timeMeasure T)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  let e : MeasurableEmbedding (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ) :=
    MeasurableEmbedding.subtype_coe (α := ℝ) (s := Set.Ioo (0 : ℝ) T)
      measurableSet_Ioo
  let : Nonempty (PParabolic.FunctionSpaces.Evolution.Time 0 T) :=
    ⟨⟨T / 2, by constructor <;> linarith⟩⟩
  have hm : MeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) (PParabolic.FunctionSpaces.timeMeasure T) :=
    cDataTimeValMeasurePreserving
  have hleft : Function.LeftInverse e.invFun (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ) :=
    e.leftInverse_invFun
  refine ⟨e.measurable_invFun, ?_⟩
  calc
    Measure.map e.invFun (PParabolic.FunctionSpaces.timeMeasure T) =
        Measure.map e.invFun (Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
          (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) := by rw [hm.map_eq]
    _ = Measure.map (e.invFun ∘ (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
          rw [Measure.map_map e.measurable_invFun measurable_subtype_coe]
    _ = PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
      have heq : e.invFun ∘ (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ) = id :=
        funext hleft
      rw [heq, Measure.map_id]

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataSourceTimeFinite (T : ℝ) :
    IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure T) := by
  change IsFiniteMeasure (volume.restrict (Set.Ioo 0 T))
  infer_instance

private theorem cDataTimeValInv_ae {T : ℝ} (hT : 0 < T) :
    (fun t : ℝ => (Subtype.val (cDataTimeInverse hT t))) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
      id := by
  let : Nonempty (PParabolic.FunctionSpaces.Evolution.Time 0 T) :=
    ⟨⟨T / 2, by constructor <;> linarith⟩⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  let s : PParabolic.FunctionSpaces.Evolution.Time 0 T := ⟨t, ht⟩
  have hs : (s : ℝ) = t := rfl
  rw [← hs]
  have hval : cDataTimeInverse hT (s : ℝ) = s := by
    change (MeasurableEmbedding.subtype_coe measurableSet_Ioo).invFun (s : ℝ) = s
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).leftInverse_invFun s
  exact congrArg Subtype.val hval

private def cDataSourceLpToInterval {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℝ≥0∞)
    (u : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) :
    Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
  Lp.compMeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
    cDataTimeValMeasurePreserving u

private def cDataIntervalLpToSource {T : ℝ} (hT : 0 < T) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℝ≥0∞)
    (u : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    Lp E q (PParabolic.FunctionSpaces.timeMeasure T) :=
  Lp.compMeasurePreserving (cDataTimeInverse hT) (cDataTimeInvMeasurePreserving hT) u

private theorem cDataIntervalSource_identity {T : ℝ} (hT : 0 < T) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℝ≥0∞)
    (u : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) :
    cDataIntervalLpToSource hT q (cDataSourceLpToInterval q u) = u := by
  change Lp.compMeasurePreserving (cDataTimeInverse hT)
      (cDataTimeInvMeasurePreserving hT)
      (Lp.compMeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
        cDataTimeValMeasurePreserving u) = u
  rw [← Lp.compMeasurePreserving_comp_apply]
  apply Lp.ext
  have hmap := Lp.coeFn_compMeasurePreserving u
    (cDataTimeValMeasurePreserving.comp (cDataTimeInvMeasurePreserving hT))
  filter_upwards [hmap, cDataTimeValInv_ae hT] with t hmap ht
  rw [Function.comp_apply] at hmap
  simpa [Function.comp_apply, ht] using hmap


private theorem exists_time_weak_subsequence_single
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) (p : PParabolic.Exponent)
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (seq : ℕ → Lp E p.q (PParabolic.FunctionSpaces.timeMeasure T))
    (hbound : ∃ C : ℝ, ∀ j, ‖seq j‖ ≤ C) :
    ∃ (v : Lp E p.q (PParabolic.FunctionSpaces.timeMeasure T)) (σ : ℕ → ℕ),
      StrictMono σ ∧
      ∀ L : StrongDual ℝ (Lp E p.q (PParabolic.FunctionSpaces.timeMeasure T)),
        Tendsto (fun j => L (seq (σ j))) atTop (𝓝 (L v)) := by
  let seqI : ℕ → Lp E p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
    fun j => cDataSourceLpToInterval p.q (seq j)
  obtain ⟨C, hC⟩ := hbound
  have hboundI : ∃ C : ℝ, ∀ j, ‖seqI j‖ ≤ C := by
    refine ⟨C, ?_⟩
    intro j
    dsimp [seqI, cDataSourceLpToInterval]
    rw [Lp.norm_compMeasurePreserving]
    exact hC j
  obtain ⟨v, σ, hσ, _, hweak, _⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_time_bochner_weak_subsequence hT p hE seqI hboundI
  refine ⟨cDataIntervalLpToSource hT p.q v, σ, hσ, ?_⟩
  intro L
  let A : Lp E p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) →L[ℝ]
      Lp E p.q (PParabolic.FunctionSpaces.timeMeasure T) :=
    (Lp.compMeasurePreservingₗᵢ ℝ (cDataTimeInverse hT)
      (cDataTimeInvMeasurePreserving hT)).toContinuousLinearMap
  have hweakA := hweak (L.comp A)
  have hleft (j : ℕ) : A (seqI (σ j)) = seq (σ j) := by
    exact cDataIntervalSource_identity hT p.q (seq (σ j))
  have hseq : (fun j => L (A (seqI (σ j)))) =
      (fun j => L (seq (σ j))) := by
    funext j
    rw [hleft]
  change Tendsto (fun j => L (A (seqI (σ j)))) atTop (𝓝 (L (A v))) at hweakA
  rw [hseq] at hweakA
  change Tendsto (fun j => L (seq (σ j))) atTop
    (𝓝 (L (cDataIntervalLpToSource hT p.q v))) at hweakA
  exact hweakA

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_exists_common_weak_subsequence_four
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {T : ℝ} (hT : 0 < T) (p : PParabolic.Exponent)
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (xSeq zSeq : ℕ → Lp V p.q (PParabolic.FunctionSpaces.timeMeasure T))
    (dSeq bSeq : ℕ → Lp (StrongDual ℝ V) p.dual.q
      (PParabolic.FunctionSpaces.timeMeasure T))
    (hxBound : ∃ C : ℝ, ∀ j, ‖xSeq j‖ ≤ C)
    (hzBound : ∃ C : ℝ, ∀ j, ‖zSeq j‖ ≤ C)
    (hdBound : ∃ C : ℝ, ∀ j, ‖dSeq j‖ ≤ C)
    (hbBound : ∃ C : ℝ, ∀ j, ‖bSeq j‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (x z : Lp V p.q (PParabolic.FunctionSpaces.timeMeasure T))
        (d b' : Lp (StrongDual ℝ V) p.dual.q
          (PParabolic.FunctionSpaces.timeMeasure T)),
      StrictMono σ ∧
      (∀ L : StrongDual ℝ (Lp V p.q (PParabolic.FunctionSpaces.timeMeasure T)),
        Tendsto (fun j => L (xSeq (σ j))) atTop (𝓝 (L x))) ∧
      (∀ L : StrongDual ℝ (Lp V p.q (PParabolic.FunctionSpaces.timeMeasure T)),
        Tendsto (fun j => L (zSeq (σ j))) atTop (𝓝 (L z))) ∧
      (∀ L : StrongDual ℝ (Lp (StrongDual ℝ V) p.dual.q
          (PParabolic.FunctionSpaces.timeMeasure T)),
        Tendsto (fun j => L (dSeq (σ j))) atTop (𝓝 (L d))) ∧
      (∀ L : StrongDual ℝ (Lp (StrongDual ℝ V) p.dual.q
          (PParabolic.FunctionSpaces.timeMeasure T)),
        Tendsto (fun j => L (bSeq (σ j))) atTop (𝓝 (L b'))) := by
  obtain ⟨x, σ₁, hσ₁, hx⟩ :=
    Wiener.Resolutivity.Obstacle.exists_time_weak_subsequence_single hT p hV xSeq hxBound
  let hVStar := PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_strongDual hV
  obtain ⟨Cd, hCd⟩ := hdBound
  obtain ⟨d, σ₂, hσ₂, hd⟩ :=
    Wiener.Resolutivity.Obstacle.exists_time_weak_subsequence_single hT p.dual hVStar
      (fun j => dSeq (σ₁ j)) ⟨Cd, fun j => hCd (σ₁ j)⟩
  obtain ⟨Cb, hCb⟩ := hbBound
  obtain ⟨b', σ₃, hσ₃, hb'⟩ :=
    Wiener.Resolutivity.Obstacle.exists_time_weak_subsequence_single hT p.dual hVStar
      (fun j => bSeq (σ₁ (σ₂ j))) ⟨Cb, fun j => hCb (σ₁ (σ₂ j))⟩
  obtain ⟨Cz, hCz⟩ := hzBound
  obtain ⟨z, σ₄, hσ₄, hz⟩ :=
    Wiener.Resolutivity.Obstacle.exists_time_weak_subsequence_single hT p hV
      (fun j => zSeq (σ₁ (σ₂ (σ₃ j)))) ⟨Cz, fun j => hCz (σ₁ (σ₂ (σ₃ j)))⟩
  let σ := σ₁ ∘ σ₂ ∘ σ₃ ∘ σ₄
  refine ⟨σ, x, z, d, b', ?_, ?_, ?_, ?_, ?_⟩
  · simpa [σ, Function.comp_def] using hσ₁.comp (hσ₂.comp (hσ₃.comp hσ₄))
  · intro L
    simpa [σ, Function.comp_def] using (hx L).comp (hσ₂.tendsto_atTop.comp
      (hσ₃.tendsto_atTop.comp hσ₄.tendsto_atTop))
  · intro L
    simpa [σ, Function.comp_def] using hz L
  · intro L
    simpa [σ, Function.comp_def] using (hd L).comp (hσ₃.tendsto_atTop.comp hσ₄.tendsto_atTop)
  · intro L
    simpa [σ, Function.comp_def] using (hb' L).comp hσ₄.tendsto_atTop

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_weak_limits_equal_of_strong_difference
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : Function.Injective L)
    (xSeq ySeq : ℕ → E) (x y : E)
    (hx : ∀ f : StrongDual ℝ E,
      Tendsto (fun j => f (xSeq j)) atTop (𝓝 (f x)))
    (hy : ∀ f : StrongDual ℝ E,
      Tendsto (fun j => f (ySeq j)) atTop (𝓝 (f y)))
    (hgap : Tendsto (fun j => L (ySeq j - xSeq j)) atTop (𝓝 0)) :
    x = y := by
  apply hL
  by_contra hne
  have hnonzero : L y - L x ≠ 0 := by
    intro h
    exact hne (sub_eq_zero.mp h).symm
  have hnormNonzero : ‖L y - L x‖ ≠ 0 := norm_ne_zero_iff.mpr hnonzero
  obtain ⟨f, hf, hfval⟩ := exists_dual_vector ℝ (L y - L x) hnormNonzero
  have hxL := hx (f.comp L)
  have hyL := hy (f.comp L)
  have hweak : Tendsto
      (fun j => f (L (ySeq j - xSeq j))) atTop
      (𝓝 (f (L y) - f (L x))) := by
    have hsub := hyL.sub hxL
    convert hsub using 1 <;> simp [map_sub]
  have hstrong : Tendsto
      (fun j => f (L (ySeq j - xSeq j))) atTop (𝓝 0) := by
    have hstrong0 := f.continuous.continuousAt.tendsto.comp hgap
    change Tendsto (fun j => f (L (ySeq j - xSeq j))) atTop (𝓝 (f 0)) at hstrong0
    simpa using hstrong0
  have hzero : f (L y) - f (L x) = 0 :=
    tendsto_nhds_unique hweak hstrong
  rw [← map_sub] at hzero
  rw [hfval] at hzero
  exact (ne_of_gt (norm_pos_iff.mpr hnonzero)) hzero



end Wiener.Resolutivity.Obstacle
end
