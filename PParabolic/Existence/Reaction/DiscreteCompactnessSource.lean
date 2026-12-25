/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Affine
public import PParabolic.Existence.Reaction.EssentialBoundCompactness
public import PParabolic.Existence.Reaction.DualGapTransfer
public import PParabolic.FunctionSpaces.Sobolev.BochnerFoundations.SobolevApplications
public import PParabolic.Existence.Rothe.Variational.AffineDerivativeCompactness
public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Evolution

private theorem source_energy_histories_totallyBounded {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (b T : ℝ) (hbt : b < T)
    (U : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (v : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hv : ∀ j, MemLp (v j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : ∀ j, MemLp (d j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hJ : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v j t)) hp) = (U j).interior t)
    (hderiv : ∀ j, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (U j) (d j))
    (K : ℝ) (hK : 0 ≤ K)
    (hbudget : ∀ j,
      eLpNorm (v j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal K ∧
      eLpNorm (U j).interior ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal K ∧
      eLpNorm (d j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal K) :
    ∃ hf : ∀ j, MemLp (U j).interior p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      TotallyBounded (range fun j => (hf j).toLp (U j).interior) := by
  obtain ⟨C, hC, hsource⟩ := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.energy_time_translation_source hn p ho hb hl hp
  have htrans := (hsource b T hbt U v d hv hd hJ hderiv K hK hbudget).2.2.2.2.2
  have hbound (j : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖(U j).interior t‖ ≤ K := by
    filter_upwards [enorm_ae_le_eLpNormEssSup (U j).interior (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)] with t ht
    exact (ENNReal.ofReal_le_ofReal_iff hK).mp (by
      simpa only [ofReal_norm] using ht.trans (eLpNormEssSup_le_eLpNorm_top.trans (hbudget j).2.1))
  have hV (j : ℕ) : (∫ t, ‖v j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ K ^ p.val := by
    have he := (hv j).eLpNorm_eq_integral_rpow_norm p.q_ne_zero p.q_lt_top.ne
    rw [PParabolic.Exponent.q_toReal] at he
    have hn : (eLpNorm (v j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal ^ p.val =
        ∫ t, ‖v j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      rw [he, ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun t => Real.rpow_nonneg (norm_nonneg _) _) _)]
      exact Real.rpow_inv_rpow (integral_nonneg fun t => Real.rpow_nonneg (norm_nonneg _) _) p.pos.ne'
    rw [← hn]
    apply Real.rpow_le_rpow ENNReal.toReal_nonneg _ p.pos.le
    simpa only [ENNReal.toReal_ofReal hK] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbudget j).1
  obtain ⟨hf, htot, _⟩ := PParabolic.FunctionSpaces.DirichletSpace.totallyBounded_timeLp_of_essential_bound hn p D ho hb hp
    b T hbt v hv (K ^ p.val) K hV U hbound hJ (by
      intro η hη
      obtain ⟨δ, hδ, _, hδprop⟩ := htrans 1 le_rfl η hη
      refine ⟨δ, hδ, ?_⟩
      intro ρ hρ hr j
      have he := hδprop ρ hρ (hr.trans_le (min_le_left _ _)) j
      have hm : AEStronglyMeasurable (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath (U j) hρ.le)
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ)) := by
        exact (((U j).continuous.comp ((PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T).comp
          (PParabolic.FunctionSpaces.Internal.Evolution.continuous_eulerTimeShift hρ.le))).sub
          ((U j).continuous.comp ((PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T).comp
          (PParabolic.FunctionSpaces.Internal.Evolution.continuous_eulerTimeRestrict hρ.le)))).aestronglyMeasurable
      have he' : eLpNorm (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath (U j) hρ.le) 1
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ)) ≤ ENNReal.ofReal η := by simpa using he.le
      have hi : (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translatePath (U j) hρ.le t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ)) ≤ η := by
        rw [integral_norm_eq_lintegral_enorm hm, ← eLpNorm_one_eq_lintegral_eNorm hm]
        simpa only [ENNReal.toReal_ofReal hη.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he'
      exact hi)
  exact ⟨hf, htot⟩

private theorem source_discrete_compactness_strong {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (b T : ℝ) (hbt : b < T)
    (Uhat : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (vhat vbar : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hhat : ∀ j, MemLp (vhat j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hbar : ∀ j, MemLp (vbar j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : ∀ j, MemLp (d j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hJ : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vhat j t)) hp) = (Uhat j).interior t)
    (hderiv : ∀ j, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (Uhat j) (d j))
    (K : ℝ) (hK : 0 ≤ K)
    (hbudget : ∀ j,
      eLpNorm (vhat j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal K ∧
      eLpNorm (vbar j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal K ∧
      eLpNorm (Uhat j).interior ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal K ∧
      eLpNorm (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vbar j t)) hp)) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal K ∧
      eLpNorm (d j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal K)
    (hgap : Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
        ((Uhat j).interior t - (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vbar j t)) hp)))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ W : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        Tendsto (fun j => eLpNorm (fun t =>
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vbar (σ j) t)) hp) - W t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
  obtain ⟨hf, htot⟩ := source_energy_histories_totallyBounded hn p D ho hb hl hp b T hbt
    Uhat vhat d hhat hd hJ hderiv K hK (fun j =>
      ⟨(hbudget j).1, (hbudget j).2.2.1, (hbudget j).2.2.2.2⟩)
  obtain ⟨W, _, σ, hσ, hlim⟩ :=
    (htot.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq
      (fun j => subset_closure (mem_range_self j))
  have hhatlim : Tendsto (fun j => eLpNorm (fun t =>
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vhat (σ j) t)) hp) - W t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
    have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ W).mp hlim
    convert ht using 1
    funext j
    apply eLpNorm_congr_ae
    filter_upwards [hJ (σ j), (hf (σ j)).coeFn_toLp] with t hJt ht
    simp only [Pi.sub_apply, Function.comp_apply]
    rw [ht, hJt]
  have hdual : Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
        ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vhat j t)) hp) - (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vbar j t)) hp)))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
    convert hgap using 1
    funext j
    apply eLpNorm_congr_ae
    filter_upwards [hJ j] with t ht
    rw [ht]
  have hH : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vhat j t)) hp)‖ ≤ K ∧ ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vbar j t)) hp)‖ ≤ K := by
    intro j
    filter_upwards [hJ j,
      enorm_ae_le_eLpNormEssSup (Uhat j).interior (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      enorm_ae_le_eLpNormEssSup (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vbar j t)) hp)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)] with t ht hh hb'
    constructor
    · rw [ht]
      exact (ENNReal.ofReal_le_ofReal_iff hK).mp (by
        simpa only [ofReal_norm] using hh.trans (eLpNormEssSup_le_eLpNorm_top.trans (hbudget j).2.2.1))
    · exact (ENNReal.ofReal_le_ofReal_iff hK).mp (by
        simpa only [ofReal_norm] using hb'.trans (eLpNormEssSup_le_eLpNorm_top.trans (hbudget j).2.2.2.1))
  have htransfer := PParabolic.Existence.Internal.Evolution.tendsto_step_gap_of_dual_gap hn p ho hb hp b T hbt vhat vbar hhat hbar
    ⟨ENNReal.ofReal K, ENNReal.ofReal_lt_top, fun j => ⟨(hbudget j).1, (hbudget j).2.1⟩⟩
    ⟨K, hH⟩ hdual
  exact ⟨σ, hσ, W, htransfer.2.2 σ hσ W hhatlim⟩

private theorem source_bounded_timeLp_joint_subsequence {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (b T : ℝ)
    (f : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.ValueLp D)
    (hf : ∀ j, MemLp (f j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (K : ℝ) (hbound : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖f j t‖ ≤ K)
    (W : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (σ : ℕ → ℕ)
    (hlim : Tendsto (fun j => eLpNorm (fun t => f (σ j) t - W t)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∃ (B : ℕ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (w : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ),
        (∀ j, StronglyMeasurable (B j)) ∧ StronglyMeasurable w ∧
        (∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, f j t =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => B j (x,t)) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, W t =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => w (x,t)) ∧
        TendstoInMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) (fun j => B (σ (τ j))) atTop w := by
  obtain ⟨τ, hτ, hAE⟩ := (tendstoInMeasure_of_tendsto_eLpNorm p.q_ne_zero hlim).exists_seq_tendsto_ae
  have hWbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖W t‖ ≤ K := by
    filter_upwards [hAE, ae_all_iff.mpr hbound] with t ht hb
    exact le_of_tendsto ht.norm (Eventually.of_forall fun j => hb (σ (τ j)))
  have hf2 (j : ℕ) : MemLp (f j) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    MemLp.of_bound (hf j).aestronglyMeasurable K (hbound j)
  have hW2 : MemLp (fun t => W t) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    MemLp.of_bound (Lp.aestronglyMeasurable W) K hWbound
  have hd (j : ℕ) : Integrable (fun t => f (σ (τ j)) t - W t) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    ((hf2 (σ (τ j))).sub hW2).integrable (by norm_num)
  have hdb (j : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖f (σ (τ j)) t - W t‖ ≤ 2*K := by
    filter_upwards [hbound (σ (τ j)), hWbound] with t ht hw
    exact (norm_sub_le _ _).trans (by linarith only [ht, hw])
  have hint : Tendsto (fun j => ∫ t, ‖f (σ (τ j)) t - W t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence (fun _ : PParabolic.FunctionSpaces.Evolution.Time b T => 2*K)
      (fun j => (hd j).1.norm) (integrable_const _) (by
        intro j
        filter_upwards [hdb j] with t ht
        simpa only [norm_norm] using ht) (by
        filter_upwards [hAE] with t ht
        simpa only [sub_self, norm_zero] using (ht.sub tendsto_const_nhds).norm)
    simpa only [sub_self, norm_zero, integral_zero] using ht
  have htwo : Tendsto (fun j => eLpNorm (fun t => f (σ (τ j)) t - W t)
      2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
    simpa using PParabolic.Analysis.Internal.tendsto_eLpNorm_zero_of_uniform_bound (by norm_num : (1:ℝ) ≤ 2) hd hdb hint
  let F := fun j => (hf2 j).toLp (f j)
  let V := hW2.toLp (fun t => W t)
  have hFV : Tendsto (fun j => F (σ (τ j))) atTop (𝓝 V) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ V).mpr
    convert htwo using 1
    funext j
    apply eLpNorm_congr_ae
    filter_upwards [(hf2 (σ (τ j))).coeFn_toLp, hW2.coeFn_toLp] with t ht hw
    simp only [Pi.sub_apply]
    exact congrArg₂ (· - ·) ht hw
  obtain ⟨e, _, hsec⟩ := PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry D b T (E := ℝ) 2 (by norm_num)
  let B := fun j => (e.symm (F j) : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
  let w := (e.symm V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
  refine ⟨τ, hτ, B, w, fun j => Lp.stronglyMeasurable _, Lp.stronglyMeasurable _, ?_, ?_, ?_⟩
  · intro j
    filter_upwards [hsec (F j), (hf2 j).coeFn_toLp] with t ht hw
    rw [hw] at ht
    exact ht
  · filter_upwards [hsec V, hW2.coeFn_toLp] with t ht hw
    rw [hw] at ht
    exact ht
  · exact tendstoInMeasure_of_tendsto_Lp (e.symm.continuous.tendsto V |>.comp hFV)

/-- A stronger partition-independent composition: every source affine history is included. -/
private theorem source_discrete_compactness {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (b T : ℝ) (hbt : b < T)
    (Uhat : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (vhat vbar : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hhat : ∀ j, MemLp (vhat j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hbar : ∀ j, MemLp (vbar j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : ∀ j, MemLp (d j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hJ : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vhat j t)) hp) = (Uhat j).interior t)
    (hderiv : ∀ j, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (Uhat j) (d j))
    (K : ℝ) (hK : 0 ≤ K)
    (hbudget : ∀ j,
      eLpNorm (vhat j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal K ∧
      eLpNorm (vbar j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal K ∧
      eLpNorm (Uhat j).interior ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal K ∧
      eLpNorm (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vbar j t)) hp)) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal K ∧
      eLpNorm (d j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal K)
    (hgap : Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
        ((Uhat j).interior t - (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vbar j t)) hp)))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ W : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        Tendsto (fun j => eLpNorm (fun t =>
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vbar (σ j) t)) hp) - W t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) ∧
        ∃ (B : ℕ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (w : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ),
          (∀ j, StronglyMeasurable (B j)) ∧ StronglyMeasurable w ∧
          (∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (vbar j t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => B j (x,t)) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, W t =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => w (x,t)) ∧
          TendstoInMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) (fun j => B (σ j)) atTop w := by
  obtain ⟨σ, hσ, W, hW⟩ := source_discrete_compactness_strong hn p D ho hb hl hp b T hbt
    Uhat vhat vbar d hhat hbar hd hJ hderiv K hK hbudget hgap
  have hf (j : ℕ) : MemLp (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vbar j t)) hp)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).comp_memLp' (hbar j)
  have hbound (j : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vbar j t)) hp)‖ ≤ K := by
    filter_upwards [enorm_ae_le_eLpNormEssSup (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vbar j t)) hp))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)] with t ht
    exact (ENNReal.ofReal_le_ofReal_iff hK).mp (by
      simpa only [ofReal_norm] using ht.trans (eLpNormEssSup_le_eLpNorm_top.trans (hbudget j).2.2.2.1))
  obtain ⟨τ, hτ, B, w, hB, hw, hBsec, hwsec, hmeasure⟩ :=
    source_bounded_timeLp_joint_subsequence p D b T (fun j t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vbar j t)) hp))
      hf K hbound W σ hW
  refine ⟨σ ∘ τ, hσ.comp hτ, W, hW.comp hτ.tendsto_atTop, B, w, hB, hw, ?_, hwsec, hmeasure⟩
  intro j
  filter_upwards [hBsec j] with t ht
  exact (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (vbar j t)).symm.trans ht

end Wiener.Evolution

