/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/

module
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.UniformIntegrable
namespace Wiener
end Wiener
namespace Wiener.BochnerFoundations
end Wiener.BochnerFoundations

/-! Measurable versions, completion transport and finite-exponent density. -/

public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.BochnerFoundations

theorem _root_.PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_measurable_version_from_completion {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ)
    (hf : @Measurable (NullMeasurableSpace α μ) ℝ _ _ f) :
    ∃ g : α → ℝ, Measurable g ∧ f =ᵐ[μ] g := by
  have h : AEMeasurable f μ := (show NullMeasurable f μ from hf).aemeasurable
  exact ⟨h.mk f, h.measurable_mk, h.ae_eq_mk⟩

theorem _root_.PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_measurable_null_cover {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (N : Set α) (hN : μ N = 0) :
    ∃ M : Set α, N ⊆ M ∧ MeasurableSet M ∧ μ M = 0 := by
  exact ⟨toMeasurable μ N, subset_toMeasurable μ N,
    measurableSet_toMeasurable μ N, by rw [measure_toMeasurable, hN]⟩

theorem _root_.PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_completionLp_isometry {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure α) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) :
    ∃ e : Lp E q μ.completion ≃ₗᵢ[ℝ] Lp E q μ,
      (∀ f, (e f : α → E) =ᵐ[μ] (f : NullMeasurableSpace α μ → E)) ∧
      (∀ g, (e.symm g : NullMeasurableSpace α μ → E) =ᵐ[μ] (g : α → E)) := by
  -- This equivalence is stated for finite `q` and identifies representatives on the original measure.
  have _hfinite := hq
  have hm : @MeasurePreserving (NullMeasurableSpace α μ) α
      (NullMeasurableSpace.instMeasurableSpace) inferInstance
      (fun x : NullMeasurableSpace α μ => (x : α))
      μ.completion μ := by
    refine ⟨fun s hs => hs.nullMeasurableSet, ?_⟩
    ext s hs
    rw [Measure.map_apply (fun _ ht => ht.nullMeasurableSet) hs]
    rfl
  let j : Lp E q μ →ₗᵢ[ℝ] Lp E q μ.completion :=
    Lp.compMeasurePreservingₗᵢ ℝ _ hm
  have hj : Function.Surjective j := by
    intro f
    borelize E
    let F : NullMeasurableSpace α μ → E := f
    have hfc : AEStronglyMeasurable F μ.completion :=
      Lp.aestronglyMeasurable f
    have hsm : AEStronglyMeasurable (fun x : α => F x) μ := by
      apply aestronglyMeasurable_iff_nullMeasurable_separable.mpr
      refine ⟨?_, hfc.isSeparable_ae_range⟩
      exact aemeasurable_iff_measurable.mp hfc.aemeasurable
    have hnorm : eLpNorm (fun x : α => F x) q μ =
        eLpNorm F q μ.completion :=
      (eLpNorm_comp_measurePreserving hsm hm).symm
    have hf : MemLp (fun x : α => F x) q μ :=
      (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q))).2
        (hnorm.trans_lt (Lp.memLp f).eLpNorm_lt_top)
    refine ⟨hf.toLp _, ?_⟩
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving _ hm).trans hf.coeFn_toLp
  let e := LinearIsometryEquiv.ofSurjective j hj
  refine ⟨e.symm, ?_, ?_⟩
  · intro f
    have h := Lp.coeFn_compMeasurePreserving (e.symm f) hm
    change (j (e.symm f) : NullMeasurableSpace α μ → E) =ᵐ[μ.completion]
      (fun x : NullMeasurableSpace α μ => (e.symm f : α → E) x) at h
    rw [show j (e.symm f) = f from e.apply_symm_apply f] at h
    exact h.symm
  · intro g
    exact Lp.coeFn_compMeasurePreserving g hm

theorem _root_.PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_simple_approximation {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (μ : Measure α) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (f : α → X) (hf : MemLp f q μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : SimpleFunc α X, MemLp s q μ ∧ eLpNorm (fun t => f t-s t) q μ < ENNReal.ofReal ε := by
  obtain ⟨s, hs, hmem⟩ := hf.exists_simpleFunc_eLpNorm_sub_lt hq
    (ENNReal.ofReal_pos.mpr hε).ne'
  exact ⟨s, hmem, hs⟩

open scoped Manifold

private theorem norm_cutoff_error
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (v : E) :
    ‖v - c • v‖ ≤ ‖v‖ := by
  have hnorm_factor : ‖(1 - c : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith
  calc
    ‖v - c • v‖ = ‖(1 - c) • v‖ := by
      congr 1
      simp [sub_smul]
    _ = ‖(1 - c : ℝ)‖ * ‖v‖ := norm_smul (1 - c) v
    _ ≤ 1 * ‖v‖ := by
      exact mul_le_mul_of_nonneg_right hnorm_factor (norm_nonneg v)
    _ = ‖v‖ := by simp

private theorem localize_smooth
    {U : Set ℝ} (hUopen : IsOpen U)
    (hUfinite : MeasureTheory.volume U ≠ ⊤)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {g : ℝ → ℝ} (hgLp : MemLp g q (volume.restrict U))
    (hg_cont : ContDiff ℝ (⊤ : ℕ∞) g) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ,
      ∃ _hφLp : MemLp φ q (volume.restrict U),
        MeasureTheory.eLpNorm (g - φ) q (volume.restrict U) ≤ ENNReal.ofReal ε ∧
        ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U := by
  obtain ⟨δ, hδpos, hδ⟩ :=
    hgLp.eLpNorm_indicator_le (p := q) (Fact.out : 1 ≤ q)
      hq (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨K, hKU, hK_compact, hK_closed, hμK⟩ :=
    hUopen.measurableSet.exists_isCompact_isClosed_sdiff_lt (μ := MeasureTheory.volume)
      hUfinite hδpos.ne'
  rcases exists_compact_closed_between hK_compact hUopen hKU with
    ⟨L, hL_compact, hL_closed, hKL, hLU⟩
  obtain ⟨η, hη_one, hη_zero, hη_range⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) (I := 𝓘(ℝ, ℝ))
      hK_closed hKL
  let φ : ℝ → ℝ := fun x => η x • g x
  have hη_cont : ContDiff ℝ (⊤ : ℕ∞) η := η.contMDiff.contDiff
  have hφ_cont : ContDiff ℝ (⊤ : ℕ∞) φ := by
    simpa [φ] using! hη_cont.smul hg_cont
  have hφ_support : Function.support φ ⊆ L := by
    intro x hx
    by_contra hxL
    have hz : η x = 0 := hη_zero x hxL
    exact hx (by simp [φ, hz])
  have hφ_compact : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact hL_compact hφ_support
  have hφ_tsupport : tsupport φ ⊆ U := by
    have hφ_tsupport_L : tsupport φ ⊆ L := by
      simpa [tsupport] using closure_minimal hφ_support hL_closed
    exact hφ_tsupport_L.trans hLU
  have hφLp : MemLp φ q (volume.restrict U) :=
    (hφ_cont.continuous.memLp_of_hasCompactSupport hφ_compact).restrict U
  refine ⟨φ, hφLp, ?_, hφ_cont, hφ_compact, hφ_tsupport⟩
  have hμsmall : (volume.restrict U) (U \ K) ≤ δ := by
    rw [MeasureTheory.Measure.restrict_apply (hUopen.measurableSet.diff hK_closed.measurableSet)]
    simpa [Set.inter_eq_self_of_subset_left (Set.sdiff_subset : U \ K ⊆ U)] using hμK.le
  have hindicator := hδ (U \ K) (hUopen.measurableSet.diff hK_closed.measurableSet).nullMeasurableSet hμsmall
  calc
    MeasureTheory.eLpNorm (g - φ) q (volume.restrict U)
        ≤ MeasureTheory.eLpNorm ((U \ K).indicator g) q (volume.restrict U) := by
          refine MeasureTheory.eLpNorm_mono_ae (hgLp.sub hφLp).aestronglyMeasurable ?_
          have hmem : ∀ᵐ x ∂ (volume.restrict U), x ∈ U := by
            exact MeasureTheory.ae_restrict_mem hUopen.measurableSet
          filter_upwards [hmem] with x hxU
          by_cases hxK : x ∈ K
          · have hφx : φ x = g x := by
              have hηx : η x = 1 := hη_one.self_of_nhdsSet x hxK
              simp [φ, hηx]
            simp [hφx, hxK]
          · have hxDiff : x ∈ U \ K := ⟨hxU, hxK⟩
            rw [Set.indicator_of_mem hxDiff]
            have hη01 := hη_range x
            exact norm_cutoff_error
              (η x) hη01.1 hη01.2 (g x)
    _ ≤ ENNReal.ofReal ε := hindicator

theorem _root_.PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_scalar_smooth_approximation (b T : ℝ) (hbt : b < T)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ioo b T ∧
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => φ t.val-f t) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
        < ENNReal.ofReal ε := by
  classical
  have _hinterval := hbt
  let F : ℝ → ℝ := Function.extend (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) f 0
  have hFval : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, F t.val = f t :=
    fun t => Subtype.coe_injective.extend_apply f 0 t
  have hmap : Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = volume.restrict (Ioo b T) :=
    map_comap_subtype_coe measurableSet_Ioo volume
  have hF : MemLp F q (volume.restrict (Ioo b T)) := by
    rw [← hmap, (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff]
    convert hf using 1
    exact funext hFval
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨g, hgcompact, hgcont, hgerr⟩ :=
    hF.exist_eLpNorm_sub_le hq Fact.out hthird
  have hgLp : MemLp g q (volume.restrict (Ioo b T)) :=
    (hgcont.continuous.memLp_of_hasCompactSupport hgcompact).restrict (Ioo b T)
  obtain ⟨φ, hφLp, hφerr, hφcont, hφcompact, hφsupp⟩ :=
    Wiener.BochnerFoundations.localize_smooth isOpen_Ioo ((Metric.isBounded_Ioo b T).measure_lt_top.ne)
      q hq hgLp hgcont hthird
  refine ⟨φ, hφcont, hφcompact, hφsupp, ?_⟩
  have herr : eLpNorm (F - φ) q (volume.restrict (Ioo b T)) ≤
      ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) := by
    calc
      _ = eLpNorm ((F - g) + (g - φ)) q (volume.restrict (Ioo b T)) := by
        congr 1
        ext x
        simp only [Pi.add_apply, Pi.sub_apply, sub_add_sub_cancel]
      _ ≤ eLpNorm (F - g) q (volume.restrict (Ioo b T)) +
          eLpNorm (g - φ) q (volume.restrict (Ioo b T)) :=
        eLpNorm_add_le Fact.out
      _ ≤ _ := add_le_add hgerr hφerr
  have hnorm : eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => φ t.val - f t) q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = eLpNorm (F - φ) q (volume.restrict (Ioo b T)) := by
    rw [← hmap, (MeasurableEmbedding.subtype_coe measurableSet_Ioo).eLpNorm_map_measure]
    calc
      _ = eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => φ t.val - F t.val) q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by simp only [hFval]
      _ = _ := eLpNorm_sub_comm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => φ t.val)
        (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => F t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  rw [hnorm]
  refine herr.trans_lt ?_
  rw [← ENNReal.ofReal_add hthird.le hthird.le]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)

end Wiener.BochnerFoundations
end
