/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.OneStepComposition
public import PParabolic.Regularity.Degenerate.InitialTraceQuarterExpansion
public import PParabolic.Regularity.Degenerate.ColdTailMoment
public import PParabolic.Regularity.Degenerate.PersistenceRightTrace
import PParabolic.Regularity.Singular.OscillationExhaustion
import PParabolic.Regularity.Hot.Propagation
import PParabolic.Regularity.Hot.Alternative
import PParabolic.Regularity.Degenerate.Cold.FixedSlab
import PParabolic.Regularity.Degenerate.Cold.PlateauPersistenceComposition
import PParabolic.Regularity.Degenerate.TraceQuarterProofSteps
import PParabolic.Regularity.Hot.LocalExpansion
import PParabolic.Regularity.Upper.Continuous.Singular.Exhaustion
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Hot
end Wiener.LocalEnergy.Hot

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace Wiener.LocalEnergy.Hot

/- The hot alternative is stated in `PParabolic.Regularity.Hot.Alternative`. -/

/-- The common full-measure tail statement, including the threshold level. -/
private theorem hot_slice_or_common_cold_tail (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (σ H : ℝ) (hσ : 0 < σ)
    (hH : (2:ℝ)^p.val < H)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 H u G) :
    (∃ k s : ℝ, (8:ℝ)^(1/σ) < k ∧ s ∈ Ioo 0 ((2:ℝ)^p.val) ∧
      PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u s ∧
      ENNReal.ofReal (8*k^(-σ))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) <
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 | 8*k^(1+σ) < u (x,s)}) ∨
    (∀ᵐ t ∂volume.restrict (Ioo 0 ((2:ℝ)^p.val)),
      ∀ k : ℝ, (8:ℝ)^(1/σ) ≤ k →
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | 8*k^(1+σ) < u (x,t)} ≤
          ENNReal.ofReal (8*k^(-σ))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2)) := by
  classical
  have _ := hp
  let a : ℝ := (8:ℝ)^(1/σ)
  let F : ℝ → ℝ := fun k => 8*k^(1+σ)
  let C : ℝ → ℝ := fun k => 8*k^(-σ)
  have ha : 0 < a := by
    dsimp [a]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hroom : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo 0 H ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength x < 8} ×ˢ Ioo 0 H := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    refine ⟨?_,ht⟩
    change PParabolic.spatialLength (x - (0 : PParabolic.Space n)) < 8 at hx
    change PParabolic.spatialLength x < 8
    simpa only [sub_zero] using hx
  have hLebH : ∀ᵐ t ∂volume.restrict (Ioo 0 H), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.raw_ae_isLebesgueTime p hu.1.1 hroom
  have hI : Ioo 0 ((2:ℝ)^p.val) ⊆ Ioo 0 H := by
    intro t ht
    exact ⟨ht.1, ht.2.trans hH⟩
  have hLeb : ∀ᵐ t ∂volume.restrict (Ioo 0 ((2:ℝ)^p.val)), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t :=
    ae_restrict_of_ae_restrict_of_subset hI hLebH
  by_cases hhot : ∃ k s : ℝ, a < k ∧ s ∈ Ioo 0 ((2:ℝ)^p.val) ∧
      PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u s ∧
      ENNReal.ofReal (C k)*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) <
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | F k < u (x,s)}
  · left
    simpa only [a, F, C] using hhot
  · right
    filter_upwards [hLeb, ae_restrict_mem measurableSet_Ioo] with t htime ht
    intro k hk
    by_cases hkeq : k = a
    · subst k
      have hAbove : ∀ l : ℝ, a < l →
          volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | F l < u (x,t)} ≤
            ENNReal.ofReal (C l)*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) := by
        intro l hl
        by_contra hbad
        apply hhot
        refine ⟨l,t,?_,ht,htime,?_⟩
        · simpa only [a] using hl
        · exact lt_of_not_ge hbad
      have hboundary :
          volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | F a < u (x,t)} ≤
            ENNReal.ofReal (C a)*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) := by
        obtain ⟨q, hq, hqk, hlim⟩ :=
          Rat.denseRange_cast.exists_seq_strictAnti_tendsto
            (fun x y h => Rat.cast_le.mpr h) a
        let qr : ℕ → ℝ := Rat.cast ∘ q
        have hlimR : Tendsto qr atTop (𝓝 a) := by
          exact hlim
        have hFcont : ContinuousAt F a := by
          exact (Real.continuousAt_rpow_const a (1+σ)
            (Or.inr (by linarith only [hσ]))).const_mul 8
        have hCcont : ContinuousAt C a := by
          exact (Real.continuousAt_rpow_const a (-σ)
            (Or.inl (ne_of_gt ha))).const_mul 8
        have hFseq : Tendsto (fun j : ℕ => F (qr j)) atTop (𝓝 (F a)) :=
          hFcont.tendsto.comp hlimR
        have hFle (j : ℕ) : F a ≤ F (qr j) := by
          have hpw : a^(1+σ) ≤ (qr j)^(1+σ) :=
            Real.rpow_le_rpow ha.le (hqk j).le (by linarith only [hσ])
          dsimp [F]
          exact mul_le_mul_of_nonneg_left hpw (by norm_num)
        let E : ℕ → Set (PParabolic.Space n) := fun j =>
          {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | F (qr j) < u (x,t)}
        have hEmono : Monotone E := by
          intro i j hij x hx
          have hqji : qr j ≤ qr i := by
            dsimp [qr]
            exact Rat.cast_le.mpr (hq.antitone hij)
          have hqj : 0 ≤ qr j := le_of_lt (ha.trans (hqk j))
          have hpw : (qr j)^(1+σ) ≤ (qr i)^(1+σ) :=
            Real.rpow_le_rpow hqj hqji (by linarith only [hσ])
          refine ⟨hx.1, ?_⟩
          have hlevel : F (qr j) ≤ F (qr i) := by
            dsimp [F]
            exact mul_le_mul_of_nonneg_left hpw (by norm_num)
          exact hlevel.trans_lt hx.2
        have hunion : (⋃ j, E j) =
            {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | F a < u (x,t)} := by
          ext x
          simp only [mem_iUnion, Set.mem_ofPred_eq, E]
          constructor
          · rintro ⟨j,hxB,hxu⟩
            exact ⟨hxB, (hFle j).trans_lt hxu⟩
          · rintro ⟨hxB,hxu⟩
            have hnear : ∀ᶠ j : ℕ in atTop, F (qr j) < u (x,t) :=
              hFseq.eventually (gt_mem_nhds hxu)
            obtain ⟨j,hj⟩ := hnear.exists
            exact ⟨j,hxB,hj⟩
        have hballfin : volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≠ ∞ := by
          rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
          exact (PParabolic.Analysis.isBounded_euclideanBall (n := n) 2).measure_lt_top.ne
        have hleft : Tendsto (fun j : ℕ => volume (E j)) atTop
            (𝓝 (volume (⋃ j, E j))) := tendsto_measure_iUnion_atTop hEmono
        rw [hunion] at hleft
        have hright : Tendsto (fun j : ℕ =>
            ENNReal.ofReal (C (qr j))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2)) atTop
            (𝓝 (ENNReal.ofReal (C a)*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2))) := by
          exact (ENNReal.continuous_mul_const hballfin).continuousAt.tendsto.comp
            (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              (hCcont.tendsto.comp hlimR))
        have hbound (j : ℕ) : volume (E j) ≤
            ENNReal.ofReal (C (qr j))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) := by
          simpa only [E] using hAbove (qr j) (hqk j)
        exact le_of_tendsto_of_tendsto hleft hright
          (Eventually.of_forall hbound)
      simpa only [F, C, a] using hboundary
    · have hlt : a < k := lt_of_le_of_ne hk (Ne.symm hkeq)
      by_contra hbad
      apply hhot
      refine ⟨k,t,?_,ht,htime,?_⟩
      · simpa only [a] using hlt
      · exact lt_of_not_ge hbad

private theorem receiver_restrict_top {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {s H H' : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s H u G) (hH : H' ≤ H) :
    PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s H' u G := by
  have hsub : PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo s H' ⊆
      PParabolic.euclideanBall 8 ×ˢ Ioo s H :=
    Set.prod_mono subset_rfl (Ioo_subset_Ioo le_rfl hH)
  refine ⟨hu.1.restrict_open hsub ((PParabolic.Analysis.isOpen_euclideanBall 8).prod isOpen_Ioo), ?_, ?_, ?_⟩
  · obtain ⟨M,hM⟩ := hu.2.1
    exact ⟨M, ae_mono (Measure.restrict_mono hsub le_rfl) hM⟩
  · intro D ho hb hD a c hsa hac hc
    exact hu.2.2.1 D ho hb hD a c hsa hac (hc.trans_le hH)
  · intro R hR hR8 t ht
    obtain ⟨hm,hl⟩ := hu.2.2.2 R hR hR8 t ⟨ht.1,ht.2.trans_le hH⟩
    exact ⟨hm, hl.mono_left (nhdsWithin_mono _ (Ico_subset_Ico_right hH))⟩

private theorem receiver_bounded {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {s H : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s H u G) :
    MemLp u ∞ (volume.restrict (PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo s H)) := by
  obtain ⟨M,hM⟩ := hu.2.1
  apply memLp_top_of_bound hu.1.1.1 (max M 0)
  filter_upwards [hM] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
  exact hz.2.trans (le_max_left _ _)

/- The hot alternative uses this source-data package. -/
private theorem receiver_hot_solution_adapter {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} (hp : 2 < p.val) {Th : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 (2*Th) u G) :
    (PParabolic.IsWeakSupersolutionWith p
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo 0 (2*Th)) u G ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo 0 (2*Th)),
        0 ≤ u z) ∧
      MemLp u ∞ (volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo 0 (2*Th))) ∧
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
        (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8) 0 (2*Th) u G ∧
      ∀ r : ℝ, 0 < r → r < 8 → ∀ τ ∈ Ioo 0 (2*Th),
        MemLp (fun x => u (x,τ)) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) r)) ∧
        Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-u (x,τ)) 2
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) r)))
          (𝓝[Ioo 0 (2*Th)] τ) (𝓝 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall, sub_zero] using hu.1
  · obtain ⟨M,hM⟩ := hu.2.1
    simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall, sub_zero] using hM.mono (fun z hz => hz.1)
  · simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using receiver_bounded hu
  · simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.local_source_energy_paths (hu := hu) hp)
  · intro r hr hr8 τ hτ
    have hτIco : τ ∈ Ico (0:ℝ) (2*Th) := ⟨hτ.1.le,hτ.2⟩
    obtain ⟨hm,hlim⟩ := hu.2.2.2 r hr hr8 τ hτIco
    have hwindow : Ioo (0:ℝ) (2*Th) ⊆ Ico (0:ℝ) (2*Th) :=
      fun _ ht => ⟨ht.1.le,ht.2⟩
    refine ⟨?_, ?_⟩
    simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall, sub_zero] using hm
    simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall, sub_zero] using
      hlim.mono_left (nhdsWithin_mono τ hwindow)

/- Local cylinders for the expansion are obtained by restricting the receiver
energy-trace data, including arbitrary off-center compact traces. -/
private theorem receiver_hot_trace_ball {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} (hp : 2 < p.val) {Th : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 (2*Th) u G)
    {y : PParabolic.Space n} {R s S : ℝ}
    (hball : PParabolic.Regularity.LocalEnergy.Hot.spatialBall y R ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8)
    (hs : 0 ≤ s) (hS : S ≤ 2*Th) :
    PParabolic.Regularity.Internal.LocalEnergy.Hot.HasBoundedEnergyOnTraceBall hn p hp y R s S u G := by
  let U : Set (PParabolic.Space n × ℝ) :=
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo 0 (2*Th)
  let V : Set (PParabolic.Space n × ℝ) := PParabolic.Regularity.LocalEnergy.Hot.spatialBall y R ×ˢ Ioo s S
  have hVU : V ⊆ U := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨hball hx, ⟨lt_of_le_of_lt hs ht.1,
      lt_of_lt_of_le ht.2 hS⟩⟩
  have hrawU : PParabolic.IsWeakSupersolutionWith p U u G := by
    simpa only [U, PParabolic.Regularity.LocalEnergy.Hot.spatialBall, sub_zero] using hu.1
  have hraw : PParabolic.IsWeakSupersolutionWith p V u G := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · exact hrawU.1.1.mono_measure (Measure.restrict_mono hVU le_rfl)
      · exact hrawU.1.2.1.mono_measure (Measure.restrict_mono hVU le_rfl)
      · intro D hD hDc a b hab hDV
        exact hrawU.1.2.2 D hD hDc a b hab
          (fun z hz => hVU (hDV hz))
    · intro φ hφ
      let φU : PParabolic.Analysis.smoothTestSubmodule U :=
        ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩
      have hpos := hrawU.2 φU (fun z => hφ z)
      have heq :
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z
            ∂volume.restrict V) =
          ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φU.val z
            ∂volume.restrict U := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun z hz => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
            p u G φ.val (fun hs' => hz (φ.property.2.2 hs'))),
          setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun z hz => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
            p u G φU.val (fun hs' => hz (φU.property.2.2 hs')))]
      rw [heq]
      exact hpos
  have hnonU : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z := by
    obtain ⟨M,hM⟩ := hu.2.1
    simpa only [U, PParabolic.Regularity.LocalEnergy.Hot.spatialBall, sub_zero] using hM.mono (fun z hz => hz.1)
  have hnon : ∀ᵐ z ∂volume.restrict V, 0 ≤ u z :=
    ae_mono (Measure.restrict_mono hVU le_rfl) hnonU
  have hboundU : MemLp u ∞ (volume.restrict U) := by
    simpa only [U, PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using receiver_bounded hu
  have hbound : MemLp u ∞ (volume.restrict V) :=
    hboundU.mono_measure (Measure.restrict_mono hVU le_rfl)
  have hpaths0 : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8)
      0 (2*Th) u G := by
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.local_source_energy_paths (hu := hu) hp)
  have hpaths : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y R) s S u G := by
    intro D ho hb hDc hDsub a c hsa hac hcS
    apply hpaths0 D ho hb hDc
    · exact hDsub.trans hball
    · exact lt_of_le_of_lt hs hsa
    · exact hac
    · exact lt_of_lt_of_le hcS hS
  have htrace : ∀ ρ : ℝ, 0 < ρ → ρ < R → ∀ t ∈ Ico s S,
      MemLp (fun x => u (x,t)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ)) ∧
      Tendsto (fun τ => eLpNorm (fun x => u (x,τ)-u (x,t)) 2
        (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ))) (𝓝[Ico s S] t) (𝓝 0) := by
    intro ρ hρ hρR t ht
    have hbounded : Bornology.IsBounded (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ) := by
      change Bornology.IsBounded (PParabolic.FunctionSpaces.quantitativePhysicalBall y ρ)
      exact PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y ρ
    have hcompact : IsCompact (closure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ)) :=
      hbounded.isCompact_closure
    have hcl : closure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y R := by
      simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall, PParabolic.FunctionSpaces.quantitativePhysicalBall] using
        (PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.closure_ball_subset y hρR)
    have hD8 : closure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ) ⊆ PParabolic.euclideanBall 8 := by
      have hD8' := hcl.trans hball
      simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hD8'
    have htglobal : t ∈ Ico (0:ℝ) (2*Th) :=
      ⟨hs.trans ht.1, lt_of_lt_of_le ht.2 hS⟩
    obtain ⟨hm,hlim⟩ := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := hu) (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ)
      hcompact hD8 t htglobal)
    have htime : Ico s S ⊆ Ico (0:ℝ) (2*Th) := by
      intro t ht
      exact ⟨hs.trans ht.1, lt_of_lt_of_le ht.2 hS⟩
    exact ⟨hm, hlim.mono_left (nhdsWithin_mono t htime)⟩
  simpa only [U, V] using
    (show PParabolic.Regularity.Internal.LocalEnergy.Hot.HasBoundedEnergyOnTraceBall hn p hp y R s S u G from
      ⟨hraw, hnon, hbound, hpaths, htrace⟩)

/- The local expansion estimate applies on the original cylinder. -/
private theorem receiver_local_expansion_adapter (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (Th α : ℝ)
    (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ A B γ : ℝ, 0 < A ∧ A < B ∧ 0 < γ ∧
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 (2*Th) u G →
      ∀ (y : PParabolic.Space n) (r N s : ℝ), 0 < r → 0 < N →
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (6*r) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 →
        s ∈ Ioo 0 (2*Th) →
        s+B*N^(2-p.val)*r^p.val ≤ 2*Th →
        ENNReal.ofReal α*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r) ≤
          volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r | N < u (x,s)} →
        ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (3*r) ×ˢ
          Ioo (s+A*N^(2-p.val)*r^p.val) (s+B*N^(2-p.val)*r^p.val)),
          γ*N < u z := by
  obtain ⟨Tα,μα,Tf,μf,a,D,A,B,γ,_hTα,_hμα,_hμαle,_hTf,_hμf,_hμfle,
    _ha,_haPos,_hD,_hDlower,_hA,_hB,_hγ,hA,hAB,hγ,_hBupper,_hDfour,
    _hBA,_hratio7,_hratio16,hexp⟩ :=
      PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_uniform_local_expansion n hn p hp α hα
  refine ⟨A,B,γ,hA,hAB,hγ,?_⟩
  intro u G hu y r N s hr hN hy hs hclock hseed
  exact (hexp y r N s hr hN u G
    (receiver_hot_trace_ball hp hu hy hs.1.le hclock) hseed
    ).2

/-- The branch slab is evaluated at its middle energy time and expanded to the
radius-4 ball. -/
private theorem receiver_step_constants (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (v : ℝ) (hv : 0 < v) :
    ∃ d h : ℝ, 0 < d ∧ 0 < h ∧
      ∀ (H T : ℝ) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      0 < T → 2*T < H → 3*T/2+d < H →
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 H u G →
      (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo T (2*T)),
        v ≤ u z) →
      (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2), v ≤ u (x,3*T/2)) ∧
      ∃ τ ∈ Ioo (3*T/2) (3*T/2+d), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
        (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), h ≤ u (x,τ)) := by
  obtain ⟨a,ha,Ts,mo,mh,mstar,theta,hmstar,htheta,hconst,hthetapos,hstep⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_scaled_one_step_expansion_with_lebesgue_time n hn p hp
  let alpha : {x : ℝ // x ∈ Ioo (0 : ℝ) 1} := ⟨1/2, by norm_num⟩
  let N := v/2
  let d := Ts alpha*N^(2-p.val)*(2:ℝ)^p.val
  let h := mh alpha*N
  have hN : 0 < N := by dsimp [N]; positivity
  have hd : 0 < d := mul_pos (mul_pos (hconst alpha).1
    (Real.rpow_pos_of_pos hN _)) (Real.rpow_pos_of_pos (by norm_num) _)
  have hh : 0 < h := mul_pos (hconst alpha).2.2.2.1 hN
  refine ⟨d,h,hd,hh,?_⟩
  intro H T u G hT h2T hwindow hu hslab
  have hinc : Ioo T (2*T) ⊆ Ico (0:ℝ) H := by
    intro t ht
    exact ⟨(hT.trans ht.1).le, ht.2.trans h2T⟩
  have hmiddle : 3*T/2 ∈ Ioo T (2*T) := by constructor <;> linarith only [hT]
  have hslice : ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2),
      v ≤ u (x,3*T/2) := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
    apply (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.lower_bound_every_slice_on_compact (hu := hu) _
      ((PParabolic.Analysis.isBounded_euclideanBall (n := n) 2).isCompact_closure)
      (PParabolic.Regularity.Internal.LocalEnergy.closure_euclideanBall_subset_of_lt (by norm_num : (2:ℝ) < 8))
      T (2*T) v hinc)
    · simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hslab
    · exact hmiddle
  have hseed : ENNReal.ofReal (1/2:ℝ)*volume
      {x : PParabolic.Space n | PParabolic.spatialLength (x-(0:PParabolic.Space n)) < 2} ≤
      volume {x : PParabolic.Space n | PParabolic.spatialLength (x-(0:PParabolic.Space n)) < 2 ∧
        N < u (x,3*T/2)} := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_full_seed_measure
    filter_upwards [hslice] with x hx
    exact (show N < v by dsimp [N]; linarith only [hv]).trans_le hx
  have ht : 3*T/2 ∈ Ico (0:ℝ) H := hinc hmiddle
  have hball : {x : PParabolic.Space n | PParabolic.spatialLength (x-(0:PParabolic.Space n)) < 4*(2:ℝ)} ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength x < 8} := by
    intro x hx
    simpa only [sub_zero, show (4:ℝ)*2=8 by norm_num] using hx
  obtain ⟨_,_,τ,hτ,hLeb,_hL2,horder⟩ := hstep alpha 0 H u G hu 0 2 N
    (3*T/2) (by norm_num) hN ht hball (by simpa only [d] using hwindow.le) hseed
  refine ⟨hslice,τ,⟨?_,?_⟩,hLeb,?_⟩
  · change 3*T/2+d/2 < τ ∧ τ < 3*T/2+d at hτ
    linarith only [hτ.1,hd]
  · exact hτ.2
  · simpa only [h, PParabolic.Regularity.LocalEnergy.Hot.spatialBall, show (2:ℝ)*2=4 by norm_num] using
      horder.mono (fun _ hx => hx.le)

/-- Persistence reaches the prescribed original energy slice, rather than an AE time. -/
private theorem receiver_persistence_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (H τ S b : ℝ) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      0 < τ → τ < S → S < H → 0 < b →
      S ≤ κ*b^(2-p.val)*(4:ℝ)^p.val →
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 H u G →
      (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), b ≤ u (x,τ)) →
      ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2), b ≤ u (x,S) := by
  obtain ⟨κ,hκ,hpersist⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_plateau_persistence_constant n hn p hp
  refine ⟨κ,hκ,?_⟩
  intro H τ S b u G hτ hτS hSH hb hclock hu hfloor
  have hsub : PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo τ H ⊆
      PParabolic.euclideanBall 8 ×ˢ Ioo (0:ℝ) H := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨(show PParabolic.spatialLength x < 8 from (show PParabolic.spatialLength x < 4 from hx).trans (by norm_num)), hτ.trans ht.1, ht.2⟩
  have hraw := hu.1.restrict_open hsub ((PParabolic.Analysis.isOpen_euclideanBall 4).prod isOpen_Ioo)
  have hpaths : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.euclideanBall (n := n) 4) τ H u G := by
    intro E ho hbE hcE hE4 a c hτa hac hcH
    exact PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.local_source_energy_paths hp hu E ho hbE hcE
      (fun x hx => show PParabolic.spatialLength x < 8 from
        (show PParabolic.spatialLength x < 4 from hE4 hx).trans (by norm_num)) a c (hτ.trans hτa) hac hcH
  have hL2 : ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) →
      closure E ⊆ PParabolic.euclideanBall 4 → ∀ t ∈ Ico τ H,
        MemLp (fun x => u (x,t)) 2 (volume.restrict E) ∧
        Tendsto (fun a => eLpNorm (fun x => u (x,a)-u (x,t)) 2
          (volume.restrict E)) (𝓝[Ico τ H] t) (𝓝 0) := by
    intro E _ho hcE hE4 t ht
    obtain ⟨hm,hl⟩ := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := hu) E hcE
      (fun x hx => show PParabolic.spatialLength x < 8 from
        (show PParabolic.spatialLength x < 4 from hE4 hx).trans (by norm_num)) t ⟨hτ.le.trans ht.1,ht.2⟩)
    exact ⟨hm,hl.mono_left (nhdsWithin_mono _
      (show Ico τ H ⊆ Ico (0:ℝ) H from fun _ ht => ⟨hτ.le.trans ht.1,ht.2⟩))⟩
  obtain ⟨M,hM⟩ := hu.2.1
  have hbounded := ae_mono (Measure.restrict_mono hsub le_rfl) hM
  have hinit : ∀ r : ℝ, 0 < r → r < 4 →
      ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) r), b ≤ u (x,τ) := by
    intro r _hr hr4
    have hf : ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) 4), b ≤ u (x,τ) := by
      simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hfloor
    exact ae_mono (Measure.restrict_mono
      (show PParabolic.euclideanBall (n := n) r ⊆ PParabolic.euclideanBall 4 from
        fun x hx => (show PParabolic.spatialLength x < r from hx).trans hr4) le_rfl) hf
  have hresult := hpersist 4 τ H b (by norm_num) hb (hτS.trans hSH)
    u G hraw hpaths hL2 ⟨M,hbounded⟩ hinit
  have hstop : S ≤ min H (τ+κ*b^(2-p.val)*(4:ℝ)^p.val) :=
    le_min hSH.le (by linarith only [hclock,hτ])
  simpa only [show (4:ℝ)/2=2 by norm_num, PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using
    hresult.2.1 S ⟨hτS.le,hSH⟩ hstop

/-- Quarter expansion consumes the exact continuous L2 trace at S on the final horizon. -/
private theorem receiver_quarter_constants (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ Tq μq : ℝ, 2 ≤ Tq ∧ 0 < μq ∧
      ∀ (N S D : ℝ) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      0 < N → 0 < S → D = (2:ℝ)^p.val*Tq*N^(2-p.val) →
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 (S+D) u G →
      (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2), 2*N ≤ u (x,S)) →
      ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4 ×ˢ Ioo (S+D/4) (S+D)),
        μq*N ≤ u z := by
  obtain ⟨Tq,μq,hTq,hμq,hquarter⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_initial_trace_quarter_expansion hn p hp (1/2:ℝ) (by norm_num)
  refine ⟨Tq,μq,hTq,hμq,?_⟩
  intro N S D u G hN hS hD hu hfloor
  have hTpos : 0 < Tq := lt_of_lt_of_le (by norm_num) hTq
  have hDpos : 0 < D := by rw [hD]; positivity
  have hclock : Tq*N^(2-p.val)*(2:ℝ)^p.val = D := by rw [hD]; ring
  have hq := hquarter N 2 S (0:PParabolic.Space n) hN (by norm_num)
  dsimp only at hq
  simp only [sub_zero, show (4:ℝ)*2=8 by norm_num,
    show (2:ℝ)*2=4 by norm_num, hclock] at hq
  have hsub : PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo S (S+D) ⊆
      PParabolic.euclideanBall 8 ×ˢ Ioo (0:ℝ) (S+D) := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨hx,hS.trans ht.1,ht.2⟩
  have hpaths : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.euclideanBall (n := n) 8) S (S+D) u G := by
    intro E ho hbE hcE hE8 a c hSa hac hcH
    exact PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.local_source_energy_paths hp hu E ho hbE hcE
      hE8 a c (hS.trans hSa) hac hcH
  have htrace : ∀ ρ : ℝ, 0 < ρ → ρ < 8 →
      MemLp (fun x => u (x,S)) 2 (volume.restrict (PParabolic.euclideanBall (n := n) ρ)) ∧
      Tendsto (fun t => eLpNorm (fun x => u (x,t)-u (x,S)) 2
        (volume.restrict (PParabolic.euclideanBall (n := n) ρ)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter S (S+D)) (𝓝 0) := by
    intro ρ hρ hρ8
    obtain ⟨hm,hl⟩ := hu.2.2.2 ρ hρ hρ8 S ⟨hS.le,lt_add_of_pos_right _ hDpos⟩
    refine ⟨hm,hl.mono_left ?_⟩
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin S (S+D)).trans
      (nhdsWithin_mono _ (show Ioo S (S+D) ⊆ Ico (0:ℝ) (S+D) from
        fun _ ht => ⟨(hS.trans ht.1).le,ht.2⟩))
  have hseed := PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_full_seed_measure (0:PParabolic.Space n) 2 N S u
    (hfloor.mono (fun _ hx => (by linarith only [hN] : N < 2*N).trans_le hx))
  have hnon : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo (0:ℝ) (S+D)),
      0 ≤ u z := hu.2.1.choose_spec.mono (fun _ hz => hz.1)
  have hout := hq (PParabolic.euclideanBall 8 ×ˢ Ioo 0 (S+D))
    ((PParabolic.Analysis.isOpen_euclideanBall 8).prod isOpen_Ioo) hsub u G (fun x => u (x,S))
    hu.1 hnon (receiver_bounded hu) hpaths htrace
    (by simpa only [sub_zero, mem_ofPred_eq] using hseed)
  simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq, PParabolic.euclideanBall] using hout

/-- Lowering a positive height makes the degenerate persistence clock arbitrarily long. -/
private theorem receiver_small_height (p A C B : ℝ) (hp : 2 < p)
    (hA : 0 < A) (hC : 0 < C) (hB : 0 < B) :
    ∃ x : ℝ, 0 < x ∧ x ≤ B ∧ A ≤ C*x^(2-p) := by
  let root := (A/C)^(1/(2-p))
  have hroot : 0 < root := Real.rpow_pos_of_pos (div_pos hA hC) _
  let x := min B root
  have hx : 0 < x := lt_min hB hroot
  have hexp : 2-p < 0 := by linarith only [hp]
  have hrootpow : root^(2-p) = A/C := by
    dsimp only [root]
    rw [one_div, Real.rpow_inv_rpow (div_pos hA hC).le hexp.ne]
  refine ⟨x,hx,min_le_left _ _,?_⟩
  calc
    A = C*(A/C) := by field_simp
    _ = C*root^(2-p) := by rw [hrootpow]
    _ ≤ C*x^(2-p) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx (min_le_right _ _) hexp.le) hC.le

/-- Whole normalized receiver with branch plateaux, exact common trace S,
quarter expansion and its final-horizon containment. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_normalized_harnack_receiver_construction (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ Mc σ Th Tc ϑh ϑc Dh Dc bh bc κ S b Tq μq N D H ϑ : ℝ,
      0 < Mc ∧ 0 < σ ∧ 0 < Th ∧ 0 < Tc ∧ 0 < ϑh ∧ 0 < ϑc ∧
      0 < Dh ∧ 0 < Dc ∧ 0 < bh ∧ 0 < bc ∧ 0 < κ ∧
      S = 1+max (max (2*Th) (2*Tc)) (max (3*Th/2+Dh) (3*Tc/2+Dc)) ∧
      (2:ℝ)^p.val < S ∧ 0 < b ∧ b ≤ min bh bc/2 ∧ S ≤ κ*b^(2-p.val)*(4:ℝ)^p.val ∧
      2 ≤ Tq ∧ 0 < μq ∧ 0 < N ∧ N ≤ b/2 ∧
      D = (2:ℝ)^p.val*Tq*N^(2-p.val) ∧ 2*S ≤ D ∧
      H = S+D ∧ ϑ = μq*N ∧ 0 < ϑ ∧
      Ioo (H/2) H ⊆ Ioo (S+D/4) (S+D) ∧
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 H u G →
      Mc ≤ (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1)).toReal⁻¹*
        ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1, u (x,0) →
      ((∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo Th (2*Th)), ϑh ≤ u z) ∨
       ((∀ᵐ t ∂volume.restrict (Ioo 0 ((2:ℝ)^p.val)),
          ∀ k : ℝ, (8:ℝ)^(1/σ) ≤ k →
            volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 | 8*k^(1+σ) < u (x,t)} ≤
              ENNReal.ofReal (8*k^(-σ))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2)) ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo Tc (2*Tc)), ϑc ≤ u z))) ∧
      (∃ (T v d h : ℝ),
        ((T = Th ∧ v = ϑh ∧ d = Dh ∧ h = bh) ∨
         (T = Tc ∧ v = ϑc ∧ d = Dc ∧ h = bc)) ∧
        (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2), v ≤ u (x,3*T/2)) ∧
        ∃ τ ∈ Ioo (3*T/2) (3*T/2+d), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
          (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), h ≤ u (x,τ))) ∧
      (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2), b ≤ u (x,S)) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4 ×ˢ Ioo (S+D/4) (S+D)), ϑ ≤ u z) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4 ×ˢ Ioo (H/2) H), ϑ ≤ u z) := by
  classical
  obtain ⟨C0,c0,delta,alpha,A,B,gamma,K,C2,theta,C6,sigma,c,beta,
    Db,Dc,bb,bc,kappa,Th,vh,hstruct⟩ :=
      PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_hot_alternative_construction n hn p hp
  rcases hstruct with ⟨_,_,_,_,hdeltaPos,hdeltaUpper,halphaEq,
    _,_,_,_,_,_,_,_,_,_,_hsigmaEq,
    hsigma,_,_,_,_,_,_,_,_,hThEq,hvh,_hvhBound,happly⟩
  have hTh : 0 < Th := by rw [hThEq]; positivity
  have halpha : alpha ∈ Ioo (0:ℝ) 1 := by
    constructor
    · rw [halphaEq]
      positivity
    · rw [halphaEq]
      have hnp : 0 < (n:ℝ)+p.val := by positivity
      have hfpos : 0 < (3:ℝ)^(-((n:ℝ)+p.val)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have hflt : (3:ℝ)^(-((n:ℝ)+p.val)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have hdeltaLt : delta < 1 :=
        lt_of_lt_of_le hdeltaUpper (min_le_left _ _)
      calc
        (3:ℝ)^(-((n:ℝ)+p.val))*delta <
            (3:ℝ)^(-((n:ℝ)+p.val))*1 :=
          mul_lt_mul_of_pos_left hdeltaLt hfpos
        _ = (3:ℝ)^(-((n:ℝ)+p.val)) := mul_one _
        _ < 1 := hflt
  obtain ⟨C0,Tc,vc,hC0,hTc,hvc,hcold⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_fixed_slab_constants n hn p hp sigma hsigma
  have hTcpos : 0 < Tc := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _).trans_le hTc
  obtain ⟨Dh,bh,hDh,hbh,hstepH⟩ := Wiener.LocalEnergy.Hot.receiver_step_constants n hn p hp vh hvh
  obtain ⟨Dc,bc,hDc,hbc,hstepC⟩ := Wiener.LocalEnergy.Hot.receiver_step_constants n hn p hp vc hvc
  obtain ⟨κ,hκ,hpersist⟩ := Wiener.LocalEnergy.Hot.receiver_persistence_constant n hn p hp
  obtain ⟨Tq,μq,hTq,hμq,hquarter⟩ := Wiener.LocalEnergy.Hot.receiver_quarter_constants n hn p hp
  let S := 1+max (max (2*Th) (2*Tc)) (max (3*Th/2+Dh) (3*Tc/2+Dc))
  have h2Th : 2*Th < S := by
    have hm := (le_max_left (2*Th) (2*Tc)).trans
      (le_max_left (max (2*Th) (2*Tc)) (max (3*Th/2+Dh) (3*Tc/2+Dc)))
    dsimp only [S]; linarith only [hm]
  have h2Tc : 2*Tc < S := by
    have hm := (le_max_right (2*Th) (2*Tc)).trans
      (le_max_left (max (2*Th) (2*Tc)) (max (3*Th/2+Dh) (3*Tc/2+Dc)))
    dsimp only [S]; linarith only [hm]
  have hdelayH : 3*Th/2+Dh < S := by
    have hm := (le_max_left (3*Th/2+Dh) (3*Tc/2+Dc)).trans
      (le_max_right (max (2*Th) (2*Tc)) (max (3*Th/2+Dh) (3*Tc/2+Dc)))
    dsimp only [S]; linarith only [hm]
  have hdelayC : 3*Tc/2+Dc < S := by
    have hm := (le_max_right (3*Th/2+Dh) (3*Tc/2+Dc)).trans
      (le_max_right (max (2*Th) (2*Tc)) (max (3*Th/2+Dh) (3*Tc/2+Dc)))
    dsimp only [S]; linarith only [hm]
  have hS : 0 < S := by linarith only [hTh,h2Th]
  have hSpow : (2:ℝ)^p.val < S := by linarith only [hTc,hTcpos,h2Tc]
  obtain ⟨b,hb,hble,hbclock⟩ := Wiener.LocalEnergy.Hot.receiver_small_height p.val S
    (κ*(4:ℝ)^p.val) (min bh bc/2) hp hS (by positivity) (by positivity)
  have hclock : S ≤ κ*b^(2-p.val)*(4:ℝ)^p.val := by
    convert hbclock using 1
    ring
  have hbBh : b ≤ bh := by have hm := min_le_left bh bc; linarith only [hble,hm,hbh]
  have hbBc : b ≤ bc := by have hm := min_le_right bh bc; linarith only [hble,hm,hbc]
  have hTqpos : 0 < Tq := lt_of_lt_of_le (by norm_num) hTq
  obtain ⟨N,hN,hNle,hNclock⟩ := Wiener.LocalEnergy.Hot.receiver_small_height p.val (2*S)
    ((2:ℝ)^p.val*Tq) (b/2) hp (by positivity) (by positivity) (by positivity)
  let D := (2:ℝ)^p.val*Tq*N^(2-p.val)
  have hDpos : 0 < D := by dsimp only [D]; positivity
  have hDge : 2*S ≤ D := hNclock
  let H := S+D
  have hSH : S < H := lt_add_of_pos_right _ hDpos
  have hfinal : Ioo (H/2) H ⊆ Ioo (S+D/4) (S+D) := by
    intro t ht
    change S+D/4 < t ∧ t < S+D
    change (S+D)/2 < t ∧ t < S+D at ht
    exact ⟨by linarith only [ht.1,hDge],ht.2⟩
  let V := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 1)).toReal
  have hV : 0 < V := by
    have hne : (PParabolic.euclideanBall (n := n) 1).Nonempty := ⟨0,by
      change PParabolic.spatialLength (0:PParabolic.Space n) < 1
      simp only [PParabolic.Analysis.spatialLength_eq_norm, show PParabolic.HilbertVec.ofVec (0:PParabolic.Space n)=0 from rfl,
        norm_zero]
      norm_num⟩
    dsimp only [V]
    rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
    exact ENNReal.toReal_pos ((PParabolic.Analysis.isOpen_euclideanBall 1).measure_pos volume hne).ne'
      (PParabolic.Analysis.isBounded_euclideanBall 1).measure_lt_top.ne
  let Mc := 2*C0/V
  have hMc : 0 < Mc := div_pos (mul_pos zero_lt_two hC0) hV
  refine ⟨Mc,sigma,Th,Tc,vh,vc,Dh,Dc,bh,bc,κ,S,b,Tq,μq,N,D,H,μq*N,
    hMc,hsigma,hTh,hTcpos,hvh,hvc,hDh,hDc,hbh,hbc,hκ,rfl,hSpow,hb,hble,
    hclock,hTq,hμq,hN,hNle,rfl,hDge,rfl,rfl,mul_pos hμq hN,hfinal,?_⟩
  intro u G hu hmean
  have hmass : 2*C0 ≤ ∫ x in PParabolic.euclideanBall (n := n) 1, u (x,0) := by
    apply (div_le_div_iff_of_pos_right hV).mp
    simpa only [Mc,V,div_eq_mul_inv,mul_comm,PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hmean
  have hbranches :
      (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 2 ×ˢ Ioo Th (2*Th)), vh ≤ u z) ∨
      ((∀ᵐ t ∂volume.restrict (Ioo 0 ((2:ℝ)^p.val)),
        ∀ k : ℝ, (8:ℝ)^(1/sigma) ≤ k →
          volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 2 | 8*k^(1+sigma) < u (x,t)} ≤
            ENNReal.ofReal (8*k^(-sigma))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 2)) ∧
       (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 2 ×ˢ Ioo Tc (2*Tc)), vc ≤ u z)) := by
    rcases Wiener.LocalEnergy.Hot.hot_slice_or_common_cold_tail n hn p hp sigma H hsigma
      (hSpow.trans hSH) u G hu with hw | ht
    · rcases hw with ⟨k,s,hk,hs,hLeb,hmeasure⟩
      let huHot := Wiener.LocalEnergy.Hot.receiver_restrict_top hu (h2Th.trans hSH).le
      have hsolution := Wiener.LocalEnergy.Hot.receiver_hot_solution_adapter hp huHot
      have _localExpansion :=
        Wiener.LocalEnergy.Hot.receiver_local_expansion_adapter n hn p hp Th alpha halpha
      have hhotResult := happly u G hsolution k s hk hs hLeb hmeasure
      have hhotSlab :
          ∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo Th (2*Th)), vh ≤ u z := by
        exact hhotResult.2.2.2.2.2.2.2.2.2.2.2.2.2
      exact Or.inl hhotSlab
    · right
      refine ⟨ht,?_⟩
      have htail : ∀ k : ℝ, (8:ℝ)^(1/sigma) ≤ k →
          ∀ᵐ t ∂volume.restrict (Ioo 0 ((2:ℝ)^p.val)),
            volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ 8*k^(1+sigma) < u (x,t)} ≤
              ENNReal.ofReal (8*k^(-sigma))*volume (PParabolic.euclideanBall (n := n) 2) := by
        intro k hk
        simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using ht.mono (fun t ht => ht k hk)
      have hc := hcold (H/2) (by linarith only [h2Tc,hSH]) u G
        (by simpa only [show 2*(H/2)=H by ring] using hu) htail hmass
      simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hc
  have hselected : ∃ T v d h : ℝ,
      ((T=Th ∧ v=vh ∧ d=Dh ∧ h=bh) ∨ (T=Tc ∧ v=vc ∧ d=Dc ∧ h=bc)) ∧
      (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 2), v ≤ u (x,3*T/2)) ∧
      ∃ τ ∈ Ioo (3*T/2) (3*T/2+d), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
        (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4), h ≤ u (x,τ)) := by
    rcases hbranches with hh | hc
    · obtain ⟨hs,hτ⟩ := hstepH H Th u G hTh (h2Th.trans hSH) (hdelayH.trans hSH) hu hh
      exact ⟨Th,vh,Dh,bh,Or.inl ⟨rfl,rfl,rfl,rfl⟩,hs,hτ⟩
    · obtain ⟨hs,hτ⟩ := hstepC H Tc u G hTcpos (h2Tc.trans hSH) (hdelayC.trans hSH) hu hc.2
      exact ⟨Tc,vc,Dc,bc,Or.inr ⟨rfl,rfl,rfl,rfl⟩,hs,hτ⟩
  have hcommon : ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 2), b ≤ u (x,S) := by
    obtain ⟨T,v,d,h,hwhich,_hs,τ,hτ,_hLeb,hfloor⟩ := hselected
    have hbounds : 0 < T ∧ 3*T/2+d < S ∧ b ≤ h := by
      rcases hwhich with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
      · exact ⟨hTh,hdelayH,hbBh⟩
      · exact ⟨hTcpos,hdelayC,hbBc⟩
    have hτpos : 0 < τ := by linarith only [hbounds.1,hτ.1]
    exact hpersist H τ S b u G hτpos (hτ.2.trans hbounds.2.1) hSH hb hclock hu
      (hfloor.mono (fun _ hx => hbounds.2.2.trans hx))
  have hquarterFloor := hquarter N S D u G hN hS rfl hu
    (hcommon.mono (fun _ hx => (by linarith only [hNle] : 2*N ≤ b).trans hx))
  refine ⟨hbranches,hselected,hcommon,hquarterFloor,?_⟩
  exact ae_mono (Measure.restrict_mono (Set.prod_mono subset_rfl hfinal) le_rfl) hquarterFloor

end Wiener.LocalEnergy.Hot
