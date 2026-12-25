/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.PenalizationContinuityForWienerCriteria
public import PParabolic.Obstacle.Penalty.Sufficiency.JointRepresentative
public import PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource
public import PParabolic.Obstacle.Penalty.Necessity.ContinuousPenaltySupremum
public import PParabolic.Obstacle.Penalty.Degenerate.PenaltyStabilization
public import PParabolic.Supersolutions.RieszMeasure.SourceSupport
public import PParabolic.Obstacle.Penalty.ContinuationObstacle
public import PParabolic.Obstacle.Penalty.ContinuousBallObstacle
public import PParabolic.Obstacle.Penalty.NecessityPositivePartContinuation
public import PParabolic.Obstacle.Penalty.WeakMajorant
public import PParabolic.Supersolutions.ConstantFutureExtension
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency
namespace Wiener.Sufficiency.Penalization
end Wiener.Sufficiency.Penalization

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Sufficiency.Penalization

private theorem coherent_trace_glue {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [Countable ι] (μ : Measure α)
    (C : ι → Set α) (hC : ∀ i, MeasurableSet (C i)) (f : ι → α → E)
    (hf : ∀ i, AEStronglyMeasurable (f i) (μ.restrict (C i)))
    (heq : ∀ i j, f i =ᵐ[μ.restrict (C i ∩ C j)] f j) :
    ∃ G : α → E, AEStronglyMeasurable G (μ.restrict (⋃ i, C i)) ∧
      ∀ i, G =ᵐ[μ.restrict (C i)] f i := by
  classical
  let G : α → E := fun y => if h : ∃ i, y ∈ C i then f h.choose y else 0
  have hG (j : ι) : G =ᵐ[μ.restrict (C j)] f j := by
    have hall : ∀ᵐ y ∂μ, ∀ i, y ∈ C j ∩ C i → f j y = f i y :=
      ae_all_iff.mpr (fun i => (ae_restrict_iff' ((hC j).inter (hC i))).mp (heq j i))
    apply (ae_restrict_iff' (hC j)).mpr
    filter_upwards [hall] with y hy hyj
    have hx : ∃ i, y ∈ C i := ⟨j, hyj⟩
    simp only [G, dif_pos hx]
    exact (hy hx.choose ⟨hyj, hx.choose_spec⟩).symm
  refine ⟨G, aestronglyMeasurable_iUnion_iff.mpr (fun i => (hf i).congr (hG i).symm), hG⟩

/-- Bounded compatible finite-horizon zero-trace profiles glue on the half-line. -/
theorem _root_.PParabolic.Obstacle.Internal.Sufficiency.Penalization.zeroTrace_global_of_uniform_horizon_profiles
    {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (b : ℝ) (V : PParabolic.Space n × ℝ → ℝ) (C : ℝ≥0∞) (hC : C < ∞)
    (hprofiles : ∀ T : ℝ, b < T →
      ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD,
        MemLp w p.q (volume.restrict (Ioo b T)) ∧
        eLpNorm w p.q (volume.restrict (Ioo b T)) ≤ C ∧
        ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => V (x,t)) :
    ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      MemLp w p.q (volume.restrict (Ioi b)) ∧
      ∀ᵐ t ∂volume.restrict (Ioi b),
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => V (x,t) := by
  classical
  let I : ℕ → Set ℝ := fun k => Ioo b (b + (k : ℝ) + 1)
  have hI (k : ℕ) : MeasurableSet (I k) := measurableSet_Ioo
  have hT (k : ℕ) : b < b + (k : ℝ) + 1 := by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hex (k : ℕ) := hprofiles (b + (k : ℝ) + 1) (hT k)
  choose w hw hbound hrep using hex
  have hcompat (i j : ℕ) : w i =ᵐ[volume.restrict (I i ∩ I j)] w j := by
    have hi : ∀ᵐ t ∂volume.restrict (I i ∩ I j),
        ((w i t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => V (x,t) :=
      (hrep i).filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))
    have hj : ∀ᵐ t ∂volume.restrict (I i ∩ I j),
        ((w j t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => V (x,t) :=
      (hrep j).filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))
    filter_upwards [hi,hj] with t hi hj
    apply PParabolic.FunctionSpaces.ZeroTraceClass.value_injective p hD
    apply Lp.ext
    exact hi.trans hj.symm
  obtain ⟨W,hWm,hWeq⟩ := Wiener.Sufficiency.Penalization.coherent_trace_glue volume I hI w (fun k => (hw k).aestronglyMeasurable) hcompat
  have hcover : (⋃ k, I k) = Ioi b := by
    ext t
    simp only [mem_iUnion, I, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨k,hb,_⟩
      exact hb
    · intro hb
      obtain ⟨k,hk⟩ := exists_nat_gt (t-b)
      exact ⟨k,hb,by linarith⟩
  rw [hcover] at hWm
  have hrepW : ∀ᵐ t ∂volume.restrict (Ioi b),
      ((W t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => V (x,t) := by
    rw [← hcover,ae_restrict_iUnion_iff]
    intro k
    filter_upwards [hWeq k,hrep k] with t he hr
    rw [he]
    exact hr
  have hmonoI : Monotone I := by
    intro i j hij t ht
    have hijr : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    exact ⟨ht.1,by linarith [ht.2]⟩
  let μ : Measure ℝ := volume.restrict (Ioi b)
  let F : ℕ → ℝ → ℝ≥0∞ := fun k t => (I k).indicator (fun s => ‖W s‖ₑ ^ p.val) t
  have hFmeas (k : ℕ) : AEMeasurable (F k) μ :=
    (hWm.enorm.pow_const p.val).indicator (hI k)
  have hmono : ∀ᵐ t ∂μ, Monotone (fun k => F k t) := by
    apply ae_of_all
    intro t i j hij
    by_cases hi : t ∈ I i
    · have hj : t ∈ I j := hmonoI hij hi
      simp [F,hi,hj]
    · simp [F,hi]
  have hlim : (fun t => ⨆ k, F k t) =ᵐ[μ] fun t => ‖W t‖ₑ ^ p.val := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨k,hk⟩ : ∃ k, t ∈ I k := mem_iUnion.mp (hcover.symm ▸ ht)
    apply le_antisymm
    · apply iSup_le
      intro j
      by_cases hj : t ∈ I j <;> simp [F,hj]
    · exact le_iSup_of_le k (by simp [F,hk])
  have hprefix (k : ℕ) : ∫⁻ t, F k t ∂μ ≤ C ^ p.val := by
    rw [show (∫⁻ t, F k t ∂μ) = ∫⁻ t, ‖W t‖ₑ ^ p.val ∂volume.restrict (I k) by
      rw [show F k = (I k).indicator (fun t => ‖W t‖ₑ ^ p.val) by rfl,
        lintegral_indicator (hI k), Measure.restrict_restrict (hI k)]
      congr 2
      exact inter_eq_self_of_subset_left (fun t ht => ht.1)]
    rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos]
    rw [eLpNorm'_congr_ae (hWeq k)]
    have hb := hbound k
    rw [eLpNorm_eq_eLpNorm' p.q_ne_zero p.q_lt_top.ne (hw k).aestronglyMeasurable,
      p.q_toReal] at hb
    exact ENNReal.rpow_le_rpow hb p.pos.le
  have hglobal : ∫⁻ t, ‖W t‖ₑ ^ p.val ∂μ ≤ C ^ p.val := by
    calc
      _ = ∫⁻ t, (⨆ k, F k t) ∂μ := lintegral_congr_ae hlim.symm
      _ = ⨆ k, ∫⁻ t, F k t ∂μ := lintegral_iSup' hFmeas hmono
      _ ≤ _ := iSup_le hprefix
  have hfinite : ∫⁻ t, ‖W t‖ₑ ^ p.q.toReal ∂μ < ∞ := by
    rw [p.q_toReal]
    exact lt_of_le_of_lt hglobal (ENNReal.rpow_lt_top_of_nonneg p.pos.le hC.ne)
  have hn : eLpNorm W p.q μ < ∞ :=
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top p.q_ne_zero p.q_lt_top.ne hWm).2 hfinite
  exact ⟨W, (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2 hn, hrepW⟩
end Wiener.Sufficiency.Penalization
end
