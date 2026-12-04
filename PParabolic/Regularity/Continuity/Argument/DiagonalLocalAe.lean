/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Continuity.Argument.CompactExhaustion
public import PParabolic.Analysis.Exponent
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity


/-! Local Lp convergence on a bounded open set has one almost-everywhere
convergent increasing subsequence on that whole set. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener.Resolutivity

/-- A local Lp limit on a bounded source cylinder has one increasing subsequence
converging almost everywhere throughout the open set. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.exists_increasing_subseq_ae_of_local_eLpNorm_tendsto
    {n : ℕ} (p : PParabolic.Exponent) (_hn : 1 ≤ n)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hΘb : Bornology.IsBounded Θ)
    (f : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hf : ∀ j, AEStronglyMeasurable (f j) volume)
    (hg : AEStronglyMeasurable g volume)
    (hlocal : ∀ K, IsCompact K → K ⊆ Θ →
      Tendsto (fun j => eLpNorm (fun z => f j z - g z) p.q (volume.restrict K))
        atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ z ∂(volume.restrict Θ),
        Tendsto (fun j => f (ns j) z) atTop (𝓝 (g z)) := by
  let KData := PParabolic.Regularity.Internal.Resolutivity.exists_compact_exhaustion Θ hΘ
  obtain ⟨K, hKcompact, hKsub, hKmono, hKexhaust⟩ := KData
  have hcover : ∀ z ∈ Θ, ∃ j, z ∈ K j := by
    intro z hz
    have hsingleSub : ({z} : Set (PParabolic.Space n × ℝ)) ⊆ Θ := by
      intro y hy
      simpa only [Set.mem_singleton_iff.mp hy] using hz
    obtain ⟨j, hj⟩ := hKexhaust {z} isCompact_singleton hsingleSub
    have hzint : z ∈ interior (K j) := hj (by simp)
    exact ⟨j, interior_subset hzint⟩
  have hunion : (⋃ j, K j) = Θ := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset hKsub
    · intro z hz
      obtain ⟨j, hj⟩ := hcover z hz
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
  have hΘvol : volume Θ ≠ ⊤ := by
    have hclosure : IsCompact (closure Θ) := hΘb.isCompact_closure
    have hlt : volume Θ < ⊤ :=
      (measure_mono subset_closure).trans_lt hclosure.measure_lt_top
    exact ne_of_lt hlt
  have hvolK : Tendsto (fun j => volume (K j)) atTop (𝓝 (volume Θ)) := by
    have hh := MeasureTheory.tendsto_measure_iUnion_atTop (μ := volume) hKmono
    rw [hunion] at hh
    exact hh
  have hdiff (j : ℕ) : volume (Θ \ K j) = volume Θ - volume (K j) :=
    measure_sdiff (hKsub j) (hKcompact j).nullMeasurableSet (hKcompact j).measure_ne_top
  have hsub : Tendsto (fun j => volume Θ - volume (K j)) atTop
      (𝓝 (volume Θ - volume Θ)) :=
    ENNReal.Tendsto.sub tendsto_const_nhds hvolK (Or.inl hΘvol)
  have htail : Tendsto (fun j => volume (Θ \ K j)) atTop (𝓝 0) := by
    have hzero : volume Θ - volume Θ = 0 := tsub_self (volume Θ)
    rw [← hzero]
    exact hsub.congr' (Filter.Eventually.of_forall (fun j => (hdiff j).symm))
  have hpqzero : p.q ≠ 0 := by
    have hpos : 0 < ENNReal.ofReal p.val := ENNReal.ofReal_pos.mpr p.pos
    simpa [PParabolic.Exponent.q] using (ne_of_gt hpos)
  have hlocalMeasure (j : ℕ) :
      TendstoInMeasure (volume.restrict (K j)) f atTop g :=
    MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm hpqzero
      (fun i => (hf i).restrict) hg.restrict (hlocal (K j) (hKcompact j) (hKsub j))
  have hglobal : TendstoInMeasure (volume.restrict Θ) f atTop g := by
    intro ρ hρ
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    by_cases htop : ε = ⊤
    · exact Filter.Eventually.of_forall fun _ => by simp [htop]
    · have hεr : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) htop
      let δ : ℝ≥0∞ := ENNReal.ofReal (ε.toReal / 3)
      have hδ : 0 < δ := ENNReal.ofReal_pos.mpr (by positivity)
      have hsum : δ + δ < ε := by
        have hreal : ε.toReal / 3 + ε.toReal / 3 < ε.toReal := by linarith
        calc
          δ + δ = ENNReal.ofReal (ε.toReal / 3 + ε.toReal / 3) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          _ < ENNReal.ofReal ε.toReal :=
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hreal
          _ = ε := ENNReal.ofReal_toReal htop
      obtain ⟨J, hJ⟩ := (ENNReal.tendsto_atTop_zero.mp htail) δ hδ
      have hlocalBad := (hlocalMeasure J ρ hρ)
      obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hlocalBad) δ hδ
      have hbound (j : ℕ) :
          (volume.restrict Θ) {z | ρ ≤ edist (f j z) (g z)} ≤
            (volume.restrict (K J)) {z | ρ ≤ edist (f j z) (g z)} +
              volume (Θ \ K J) := by
        let B : Set (PParabolic.Space n × ℝ) := {z | ρ ≤ edist (f j z) (g z)}
        have hsub : B ∩ Θ ⊆ (B ∩ K J) ∪ (Θ \ K J) := by
          intro z hz
          rcases hz with ⟨hzB, hzΘ⟩
          by_cases hzK : z ∈ K J
          · exact Or.inl ⟨hzB, hzK⟩
          · exact Or.inr ⟨hzΘ, hzK⟩
        calc
          (volume.restrict Θ) B = volume (B ∩ Θ) :=
            Measure.restrict_apply' hΘ.measurableSet
          _ ≤ volume ((B ∩ K J) ∪ (Θ \ K J)) := measure_mono hsub
          _ ≤ volume (B ∩ K J) + volume (Θ \ K J) := measure_union_le _ _
          _ = (volume.restrict (K J)) B + volume (Θ \ K J) := by
            rw [Measure.restrict_apply' (hKcompact J).measurableSet]
      refine Filter.eventually_atTop.2 ⟨N, ?_⟩
      intro j hj
      have hLocalLe :
          (volume.restrict (K J)) {z | ρ ≤ edist (f j z) (g z)} ≤ δ := hN j hj
      have hTailLe : volume (Θ \ K J) ≤ δ := hJ J le_rfl
      exact (hbound j).trans ((add_le_add hLocalLe hTailLe).trans hsum.le)
  obtain ⟨ns, hns, hAE⟩ := hglobal.exists_seq_tendsto_ae
  exact ⟨ns, hns, hAE⟩

end Wiener.Resolutivity
