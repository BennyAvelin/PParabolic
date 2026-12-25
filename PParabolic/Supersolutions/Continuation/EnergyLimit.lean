/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.Continuation.GoodSlices
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import PParabolic.Equation.Weak.RawOpen

import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import PParabolic.Regularity.Continuity.Argument.CompactExhaustion
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Energy limits for supersolution continuation

Pass the uniform energy and local gradient constraints to the ordered limit.-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PParabolic.Supersolutions.Internal.Continuation

/-- A single coherent spatial gradient can be selected for a bounded
pointwise-convergent family of weak supersolutions. The gradients converge locally
in `L¹` along the full sequence and in measure. This is the limit step after the
homogeneous continuation family has been constructed (Avelin, Kuusi and
Parviainen, *Variational parabolic capacity*, DOI: 10.3934/dcds.2015.35.5665).
-/
theorem exists_weakSupersolution_gradient_limit {n : ℕ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (M : ℝ)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hv : ∀ j, PParabolic.IsWeakSupersolutionWith p U (v j) (G j))
    (hb : ∀ j, ∀ᵐ z ∂volume.restrict U, 0 ≤ v j z ∧ v j z ≤ M)
    (hlim : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => v j z) atTop (𝓝 (u z))) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U u H ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        Tendsto (fun j => eLpNorm (fun z => G j z - H z) 1
          (volume.restrict K)) atTop (𝓝 0) ∧
        TendstoInMeasure (volume.restrict K) G atTop H := by
  obtain ⟨H, hH, hAll, _hMeasures⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_supersolution_limit_source_general
      hn p U hU M v G u hv hb hlim
  refine ⟨H, hH, ?_⟩
  intro K hKcompact hKU
  have hlocal := hAll K hKcompact hKU
  exact ⟨hlocal.2.2.2.1, hlocal.2.2.2.2.2.2.1⟩


private def limitEnergyMap {n : ℕ} (p : PParabolic.Exponent)
    (v : PParabolic.HilbertVec n) : ℝ≥0∞ :=
  ENNReal.ofReal (‖v‖ ^ p.val)

private theorem limit_energy_map_continuous {n : ℕ}
    (p : PParabolic.Exponent) :
    Continuous (limitEnergyMap p : PParabolic.HilbertVec n → ℝ≥0∞) := by
  exact ENNReal.continuous_ofReal.comp
    ((Real.continuous_rpow_const p.pos.le).comp continuous_norm)

private def limitSliceMap (r : ℝ) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (r ^ 2)

private theorem limit_slice_map_continuous :
    Continuous limitSliceMap := by
  exact (ENNReal.continuous_const_mul (by norm_num :
    (1 / 2 : ℝ≥0∞) ≠ ⊤)).comp
      (ENNReal.continuous_ofReal.comp (continuous_id.pow 2))

/-- take the common-gradient limit once, then retain the same slice and gradient
budgets by Fatou and compact exhaustion.-/
theorem exists_energy_gradient_of_ordered_limit {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (_hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b M : ℝ} (_hM : 0 ≤ M) (a e : ℝ≥0∞) (_ha : a < ⊤)
    (he : e < ⊤)
    (U : PParabolic.Space n × ℝ → ℝ)
    (Uj : ℕ → PParabolic.Space n × ℝ → ℝ)
    (Hj : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (_hUmeas : AEStronglyMeasurable U
      (volume.restrict (D.carrier ×ˢ Ioi b)))
    (hweak : ∀ j, PParabolic.IsWeakSupersolutionWith p
      (D.carrier ×ˢ Ioi b) (Uj j) (Hj j))
    (hbound : ∀ j, ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioi b),
      0 ≤ Uj j z ∧ Uj j z ≤ M)
    (hlim : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioi b),
      Tendsto (fun j => Uj j z) atTop (𝓝 (U z)))
    (hAbudget : ∀ j,
      essSup (PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D (Uj j))
        (volume.restrict (Ioi b)) ≤ a)
    (hBbudget : ∀ j,
      (∫⁻ z, ENNReal.ofReal (‖Hj j z‖ ^ p.val)
        ∂volume.restrict (D.carrier ×ˢ Ioi b)) ≤ e) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p (D.carrier ×ˢ Ioi b) U H ∧
      MemLp H p.q (volume.restrict (D.carrier ×ˢ Ioi b)) ∧
      essSup (PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D U)
        (volume.restrict (Ioi b)) ≤ a ∧
      (∫⁻ z, ENNReal.ofReal (‖H z‖ ^ p.val)
        ∂volume.restrict (D.carrier ×ˢ Ioi b)) ≤ e ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
        K ⊆ D.carrier ×ˢ Ioi b →
        Tendsto (fun j => eLpNorm (fun z => Hj j z - H z) 1
          (volume.restrict K)) atTop (𝓝 0) ∧
        TendstoInMeasure (volume.restrict K) Hj atTop H := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioi b
  let μ : Measure (PParabolic.Space n) := volume.restrict D.carrier
  let ν : Measure ℝ := volume.restrict (Ioi b)
  have hQopen : IsOpen Q := D.geometry.1.prod isOpen_Ioi
  have hQmeas : MeasurableSet Q := hQopen.measurableSet
  have hprod : μ.prod ν = volume.restrict Q := by
    dsimp [μ, ν, Q]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  obtain ⟨H, hHweak, hLocal⟩ :=
    PParabolic.Supersolutions.Internal.Continuation.exists_weakSupersolution_gradient_limit
      (by omega) p Q hQopen M Uj Hj U hweak hbound hlim
  have hHmeas : AEStronglyMeasurable H (volume.restrict Q) := hHweak.1.2.1
  have hHenergyMap : AEMeasurable (limitEnergyMap p ∘ H)
      (volume.restrict Q) :=
    (limit_energy_map_continuous p).comp_aestronglyMeasurable hHmeas |>.aemeasurable

  have hUjMeasProd (j : ℕ) : AEStronglyMeasurable (Uj j) (μ.prod ν) := by
    rw [hprod]
    exact (hweak j).1.1
  have hUjSections (j : ℕ) :
      ∀ᵐ t ∂ν, AEStronglyMeasurable (fun x => Uj j (x, t)) μ :=
    (hUjMeasProd j).prodMk_right
  have hconvProd : ∀ᵐ z ∂μ.prod ν,
      Tendsto (fun j => Uj j z) atTop (𝓝 (U z)) := by
    rw [hprod]
    exact hlim
  have hconvSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      Tendsto (fun j => Uj j (x, t)) atTop (𝓝 (U (x, t))) := by
    exact Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hconvProd)
  have hAtime (j : ℕ) :
      ∀ᵐ t ∂ν,
        PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D (Uj j) t ≤ a := by
    filter_upwards [ENNReal.ae_le_essSup
      (PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D (Uj j))]
      with t ht
    exact ht.trans (hAbudget j)
  have hAtimeAll : ∀ᵐ t ∂ν, ∀ j,
      PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D (Uj j) t ≤ a :=
    ae_all_iff.2 hAtime
  have hUjSectionsAll : ∀ᵐ t ∂ν, ∀ j,
      AEStronglyMeasurable (fun x => Uj j (x, t)) μ :=
    ae_all_iff.2 hUjSections
  have hAslice : ∀ᵐ t ∂ν,
      PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D U t ≤ a := by
    filter_upwards [hAtimeAll, hUjSectionsAll, hconvSections]
      with t htA htmeas htlim
    let F : ℕ → PParabolic.Space n → ℝ≥0∞ :=
      fun j x => limitSliceMap (Uj j (x, t))
    have hFmeas (j : ℕ) : AEMeasurable (F j) μ :=
      (limit_slice_map_continuous.comp_aestronglyMeasurable (htmeas j)).aemeasurable
    have hFbound (j : ℕ) : (∫⁻ x, F j x ∂μ) ≤ a := by
      calc
        _ = (1 / 2 : ℝ≥0∞) *
            ∫⁻ x, ENNReal.ofReal ((Uj j (x, t)) ^ 2) ∂μ := by
          simp only [F, limitSliceMap]
          rw [lintegral_const_mul' _ _ (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤)]
        _ = PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D (Uj j) t := rfl
        _ ≤ a := htA j
    have hFtoLimit : ∀ᵐ x ∂μ,
        Tendsto (fun j => F j x) atTop
          (𝓝 (limitSliceMap (U (x, t)))) := by
      filter_upwards [htlim] with x hx
      exact limit_slice_map_continuous.continuousAt.tendsto.comp hx
    have hFae : (fun x => limitSliceMap (U (x, t))) =ᵐ[μ]
        (fun x => Filter.liminf (fun j => F j x) atTop) := by
      filter_upwards [hFtoLimit] with x hx
      exact hx.liminf_eq.symm
    calc
      PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D U t =
          ∫⁻ x, limitSliceMap (U (x, t)) ∂μ := by
        simp [PParabolic.Supersolutions.Internal.Continuation.sliceEnergy,
          limitSliceMap, μ, lintegral_const_mul']
      _ = ∫⁻ x, Filter.liminf (fun j => F j x) atTop ∂μ :=
        lintegral_congr_ae hFae
      _ ≤ Filter.liminf (fun j => ∫⁻ x, F j x ∂μ) atTop :=
        lintegral_liminf_le' hFmeas
      _ ≤ a := liminf_le_of_frequently_le'
        (Frequently.of_forall hFbound)
  have hAsup :
      essSup (PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D U)
        (volume.restrict (Ioi b)) ≤ a :=
    essSup_le_of_ae_le a hAslice

  have hGmeas (j : ℕ) : AEStronglyMeasurable (Hj j) (volume.restrict Q) :=
    (hweak j).1.2.1
  have hcompactExhaustion :=
    PParabolic.Regularity.Internal.Resolutivity.exists_compact_exhaustion Q hQopen
  obtain ⟨K, hKcompact, hKsubset, hKmono, hKcofinal⟩ := hcompactExhaustion
  have hKcover : ∀ z ∈ Q, ∃ k, z ∈ K k := by
    intro z hz
    have hsingle : ({z} : Set (PParabolic.Space n × ℝ)) ⊆ Q := by
      intro y hy
      simpa only [Set.mem_singleton_iff.mp hy] using hz
    obtain ⟨k, hk⟩ := hKcofinal {z} isCompact_singleton hsingle
    exact ⟨k, interior_subset (hk (by simp))⟩

  have hBudgetOnCompact (L : Set (PParabolic.Space n × ℝ))
      (hLcompact : IsCompact L) (hLsubset : L ⊆ Q) :
      (∫⁻ z, limitEnergyMap p (H z) ∂volume.restrict L) ≤ e := by
    obtain ⟨σ, _hσ, hσae⟩ :=
      (hLocal L hLcompact hLsubset).2.exists_seq_tendsto_ae
    have hFmeas (i : ℕ) :
        AEMeasurable (fun z => limitEnergyMap p (Hj (σ i) z))
          (volume.restrict L) := by
      have hGonL : AEStronglyMeasurable (Hj (σ i))
          (volume.restrict L) :=
        (hGmeas (σ i)).mono_measure (Measure.restrict_mono_set volume hLsubset)
      exact ((limit_energy_map_continuous p).comp_aestronglyMeasurable hGonL).aemeasurable
    have hFatou := lintegral_liminf_le' (μ := volume.restrict L) (u := atTop) hFmeas
    have hFtoLimit : ∀ᵐ z ∂volume.restrict L,
        Tendsto (fun i => limitEnergyMap p (Hj (σ i) z)) atTop
          (𝓝 (limitEnergyMap p (H z))) := by
      filter_upwards [hσae] with z hz
      exact ((limit_energy_map_continuous p).continuousAt (x := H z)).tendsto.comp hz
    have hFae : (fun z => limitEnergyMap p (H z)) =ᵐ[volume.restrict L]
        (fun z => Filter.liminf
          (fun i => limitEnergyMap p (Hj (σ i) z)) atTop) := by
      filter_upwards [hFtoLimit] with z hz
      exact hz.liminf_eq.symm
    have hBudgetSubseq (i : ℕ) :
        (∫⁻ z, limitEnergyMap p (Hj (σ i) z)
          ∂volume.restrict L) ≤ e := by
      calc
        _ = ∫⁻ z in L, limitEnergyMap p (Hj (σ i) z) ∂volume := rfl
        _ ≤ ∫⁻ z in Q, limitEnergyMap p (Hj (σ i) z) ∂volume :=
          lintegral_mono_set hLsubset
        _ = ∫⁻ z, limitEnergyMap p (Hj (σ i) z)
            ∂volume.restrict Q := rfl
        _ ≤ e := hBbudget (σ i)
    calc
      _ = ∫⁻ z, Filter.liminf
          (fun i => limitEnergyMap p (Hj (σ i) z)) atTop
          ∂volume.restrict L := lintegral_congr_ae hFae
      _ ≤ Filter.liminf
          (fun i => ∫⁻ z, limitEnergyMap p (Hj (σ i) z)
            ∂volume.restrict L) atTop := hFatou
      _ ≤ e := liminf_le_of_frequently_le'
        (Frequently.of_forall hBudgetSubseq)

  let q : ℕ → (PParabolic.Space n × ℝ) → ℝ≥0∞ := fun k =>
    (K k).indicator (limitEnergyMap p ∘ H)
  have hqmeas (k : ℕ) : AEMeasurable (q k) (volume.restrict Q) :=
    hHenergyMap.indicator (hKcompact k).measurableSet
  have hqmono : ∀ z, Monotone (fun k => q k z) := by
    intro z i j hij
    by_cases hi : z ∈ K i
    · have hj : z ∈ K j := hKmono hij hi
      simp [q, hi, hj]
    · simp [q, hi]
  have hqeq : (fun z => ⨆ k, q k z) =ᵐ[volume.restrict Q]
      (limitEnergyMap p ∘ H) := by
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    obtain ⟨k, hk⟩ := hKcover z hz
    apply le_antisymm
    · apply iSup_le
      intro j
      by_cases hj : z ∈ K j
      · simp [q, hj]
      · simp [q, hj]
    · exact le_iSup_of_le k (by simp [q, hk])
  have hGlobalBudget :
      (∫⁻ z, limitEnergyMap p (H z) ∂volume.restrict Q) ≤ e := by
    calc
      _ = ∫⁻ z, ⨆ k, q k z ∂volume.restrict Q := lintegral_congr_ae hqeq.symm
      _ = ⨆ k, ∫⁻ z, q k z ∂volume.restrict Q :=
        lintegral_iSup' hqmeas (Eventually.of_forall hqmono)
      _ = ⨆ k, ∫⁻ z, limitEnergyMap p (H z)
          ∂volume.restrict (K k) := by
        congr 1
        funext k
        rw [lintegral_indicator (hKcompact k).measurableSet,
          Measure.restrict_restrict_of_subset (hKsubset k)]
        simp only [Function.comp_apply]
      _ ≤ e := iSup_le (fun k => hBudgetOnCompact (K k) (hKcompact k) (hKsubset k))

  have hPowerBudget :
      (∫⁻ z, ‖H z‖ₑ ^ p.val ∂volume.restrict Q) ≤ e := by
    calc
      _ = ∫⁻ z, limitEnergyMap p (H z) ∂volume.restrict Q := by
        apply lintegral_congr_ae
        filter_upwards with z
        have hnorm : ‖H z‖ₑ = ENNReal.ofReal ‖H z‖ := by
          rw [enorm_eq_nnnorm, ENNReal.coe_nnreal_eq]
          exact congrArg ENNReal.ofReal (coe_nnnorm (H z))
        rw [limitEnergyMap, hnorm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
      _ ≤ e := hGlobalBudget
  have hPowerFinite :
      (∫⁻ z, ‖H z‖ₑ ^ p.val ∂volume.restrict Q) < ⊤ :=
    lt_of_le_of_lt hPowerBudget he
  have hHmem : MemLp H p.q (volume.restrict Q) := by
    apply (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p.q_ne_zero p.q_lt_top.ne hHmeas,
      p.q_toReal, one_div]
    exact ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr p.pos.le) hPowerFinite.ne

  refine ⟨H, hHweak, hHmem, hAsup, ?_, ?_⟩
  · simpa [limitEnergyMap] using hGlobalBudget
  · intro K hKcompact hKsubset
    exact hLocal K hKcompact hKsubset

end PParabolic.Supersolutions.Internal.Continuation
