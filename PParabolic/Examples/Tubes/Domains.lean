/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener
open Filter
open scoped Topology

@[expose] def _root_.PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain {n : ℕ} (_hn : 2 ≤ n) (ζ : ℝ → ℝ) :
    Set (PParabolic.Space n × ℝ) :=
  {z | PParabolic.spatialLength z.1 < ζ z.2 ∧ -1 < z.2 ∧ z.2 < 0}

@[expose] def _root_.PParabolic.Examples.logarithmicTubeRadius (p : PParabolic.Exponent) (γ t : ℝ) : ℝ :=
  (-t) ^ (1 / p.val) * Real.log (Real.exp 1 / (-t)) ^ (-γ)

@[expose] def _root_.PParabolic.Examples.Internal.Legacy.Examples.logarithmicTubeDomain {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (γ : ℝ) (_hγ : 0 < γ) : Set (PParabolic.Space n × ℝ) :=
  {z | PParabolic.spatialLength z.1 <
      (-z.2) ^ (1 / p.val) * Real.log (Real.exp 1 / (-z.2)) ^ (-γ) ∧
      -1 < z.2 ∧ z.2 < 0}

private theorem continuous_spatialLength_tube {n : ℕ} :
    Continuous (PParabolic.spatialLength : PParabolic.Space n → ℝ) := by
  have hlen : PParabolic.spatialLength = fun x : PParabolic.Space n => ‖PParabolic.HilbertVec.ofVec x‖ := by
    funext x
    exact PParabolic.Analysis.spatialLength_eq_norm x
  rw [hlen]
  simpa only [PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm

theorem _root_.PParabolic.Examples.Internal.Examples.small_tube_bounded_open_boundary {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (ζ : ℝ → ℝ)
    (hζpos : ∀ t ∈ Set.Ioo (-1 : ℝ) 0, 0 < ζ t)
    (hζc : ContinuousOn ζ (Set.Ioo (-1) 0))
    (_hζo : Tendsto (fun t => ζ t / (-t) ^ (1 / p.val)) (𝓝[<] 0) (𝓝 0))
    (hb : Bornology.IsBounded (PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain hn ζ)) :
    IsOpen (PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain hn ζ) ∧ Bornology.IsBounded (PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain hn ζ) ∧
      (0 : PParabolic.Space n × ℝ) ∈ frontier (PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain hn ζ) := by
  let S : Set (PParabolic.Space n × ℝ) := Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0
  let F : PParabolic.Space n × ℝ → ℝ := fun z => PParabolic.spatialLength z.1 - ζ z.2
  have hSopen : IsOpen S := isOpen_univ.prod isOpen_Ioo
  have htime : ContinuousOn (fun z : PParabolic.Space n × ℝ => ζ z.2) S := by
    apply hζc.comp continuous_snd.continuousOn
    intro z hz
    exact hz.2
  have hspace : ContinuousOn (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) S :=
    (Wiener.Examples.continuous_spatialLength_tube.comp continuous_fst).continuousOn
  have hF : ContinuousOn F S := by
    exact hspace.sub htime
  have hopenAux : IsOpen (S ∩ F ⁻¹' Set.Iio 0) :=
    hF.isOpen_inter_preimage hSopen isOpen_Iio
  have hset : PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain hn ζ = S ∩ F ⁻¹' Set.Iio 0 := by
    ext z
    rcases z with ⟨x, t⟩
    simp only [PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain, S, F, Set.mem_ofPred_eq, Set.mem_univ, true_and,
      Set.mem_prod, Set.mem_Ioo, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio]
    constructor
    · rintro ⟨hxt, ht₁, ht₂⟩
      exact ⟨⟨ht₁, ht₂⟩, by linarith⟩
    · rintro ⟨⟨ht₁, ht₂⟩, hxt⟩
      exact ⟨by linarith, ht₁, ht₂⟩
  have hopen : IsOpen (PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain hn ζ) := hset ▸ hopenAux
  have hcurve : Continuous (fun t : ℝ => ((0 : PParabolic.Space n), t)) :=
    continuous_const.prodMk continuous_id
  have hIcl : (0 : ℝ) ∈ closure (Set.Ioo (-1 : ℝ) 0) := by
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0)]
    norm_num
  have hcl : (0 : PParabolic.Space n × ℝ) ∈ closure (PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain hn ζ) := by
    rw [mem_closure_iff]
    intro U hU h0U
    have hpre : IsOpen ((fun t : ℝ => ((0 : PParabolic.Space n), t)) ⁻¹' U) :=
      hcurve.isOpen_preimage U hU
    have hpre0 : (0 : ℝ) ∈ (fun t : ℝ => ((0 : PParabolic.Space n), t)) ⁻¹' U := h0U
    obtain ⟨t, ht⟩ := (mem_closure_iff.mp hIcl)
      _ hpre hpre0
    rcases ht with ⟨htpre, htI⟩
    have hpoint : ((0 : PParabolic.Space n), t) ∈ PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain hn ζ := by
      change PParabolic.spatialLength 0 < ζ t ∧ -1 < t ∧ t < 0
      exact ⟨by simpa [PParabolic.spatialLength] using hζpos t htI, htI.1, htI.2⟩
    refine ⟨((0 : PParabolic.Space n), t), ?_⟩
    exact ⟨htpre, hpoint⟩
  have hnot : (0 : PParabolic.Space n × ℝ) ∉ PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain hn ζ := by
    simp [PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain]
  refine ⟨hopen, hb, ?_⟩
  rw [hopen.frontier_eq]
  exact ⟨hcl, hnot⟩

theorem _root_.PParabolic.Examples.Internal.Examples.logarithmic_tube_radius_facts
    (p : PParabolic.Exponent) (γ : ℝ) (hγ : 0 < γ) :
    (∀ t ∈ Set.Ioo (-1 : ℝ) 0, 0 < PParabolic.Examples.logarithmicTubeRadius p γ t) ∧
      ContinuousOn (PParabolic.Examples.logarithmicTubeRadius p γ) (Set.Ioo (-1) 0) ∧
      Bornology.IsBounded (PParabolic.Examples.logarithmicTubeRadius p γ '' Set.Ioo (-1) 0) ∧
      Tendsto (fun t => PParabolic.Examples.logarithmicTubeRadius p γ t / (-t) ^ (1 / p.val))
        (𝓝[<] 0) (𝓝 0) ∧
      (∀ t ∈ Set.Ioo (-1 : ℝ) 0,
        PParabolic.Examples.logarithmicTubeRadius p γ t ≤ (-t) ^ (1 / p.val)) := by
  have hcont : ContinuousOn (PParabolic.Examples.logarithmicTubeRadius p γ) (Set.Ioo (-1) 0) := by
    have hu : ContinuousOn (fun t : ℝ => -t) (Set.Ioo (-1 : ℝ) 0) :=
      continuous_neg.continuousOn
    have hbase : ContinuousOn (fun t : ℝ => (-t) ^ (1 / p.val))
        (Set.Ioo (-1 : ℝ) 0) :=
      hu.rpow_const (fun t ht => Or.inl (ne_of_gt (by linarith [ht.2])))
    have harg : ContinuousOn (fun t : ℝ => Real.exp 1 / (-t))
        (Set.Ioo (-1 : ℝ) 0) :=
      continuousOn_const.div hu (fun t ht => ne_of_gt (by linarith [ht.2]))
    have hlog : ContinuousOn (fun t : ℝ => Real.log (Real.exp 1 / (-t)))
        (Set.Ioo (-1 : ℝ) 0) :=
      Real.continuousOn_log.comp harg (by
        intro t ht
        have hu : 0 < -t := by linarith [ht.2]
        exact ne_of_gt (div_pos (Real.exp_pos 1) hu))
    have hlogpos (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 0) :
        0 < Real.log (Real.exp 1 / (-t)) := by
      have hu : 0 < -t := by linarith [ht.2]
      have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
      have hmul : Real.exp 1 * (-t) < Real.exp 1 * 1 :=
        mul_lt_mul_of_pos_left (by linarith [ht.1]) (Real.exp_pos 1)
      have harg : Real.exp 1 < Real.exp 1 / (-t) :=
        (lt_div_iff₀ hu).2 (by simpa using hmul)
      exact Real.log_pos (lt_trans hexp harg)
    have hfactor : ContinuousOn
        (fun t : ℝ => Real.log (Real.exp 1 / (-t)) ^ (-γ))
        (Set.Ioo (-1 : ℝ) 0) :=
      hlog.rpow_const (fun t ht => Or.inl (ne_of_gt (hlogpos t ht)))
    change ContinuousOn
      (fun t : ℝ => (-t) ^ (1 / p.val) *
        Real.log (Real.exp 1 / (-t)) ^ (-γ)) (Set.Ioo (-1 : ℝ) 0)
    exact hbase.mul hfactor
  have hpos (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 0) :
      0 < PParabolic.Examples.logarithmicTubeRadius p γ t := by
    have hu : 0 < -t := by linarith [ht.2]
    have hargExp : Real.exp 1 < Real.exp 1 / (-t) := by
      have hmul : Real.exp 1 * (-t) < Real.exp 1 * 1 :=
        mul_lt_mul_of_pos_left (by linarith [ht.1]) (Real.exp_pos 1)
      exact (lt_div_iff₀ hu).2 (by simpa using hmul)
    have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    have harg : 1 < Real.exp 1 / (-t) := lt_trans hexp hargExp
    have hlog : 0 < Real.log (Real.exp 1 / (-t)) := Real.log_pos harg
    dsimp [PParabolic.Examples.logarithmicTubeRadius]
    exact mul_pos (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos hlog _)
  have hradle (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 0) :
      PParabolic.Examples.logarithmicTubeRadius p γ t ≤ (-t) ^ (1 / p.val) := by
    have hu : 0 < -t := by linarith [ht.2]
    have hargExp : Real.exp 1 < Real.exp 1 / (-t) := by
      have hmul : Real.exp 1 * (-t) < Real.exp 1 * 1 :=
        mul_lt_mul_of_pos_left (by linarith [ht.1]) (Real.exp_pos 1)
      exact (lt_div_iff₀ hu).2 (by simpa using hmul)
    have hqpos : 0 < Real.exp 1 / (-t) := by positivity
    have hlog : 1 ≤ Real.log (Real.exp 1 / (-t)) :=
      (Real.le_log_iff_exp_le hqpos).2 (le_of_lt hargExp)
    have hfactor : Real.log (Real.exp 1 / (-t)) ^ (-γ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlog (by linarith)
    dsimp [PParabolic.Examples.logarithmicTubeRadius]
    calc
      (-t) ^ (1 / p.val) * Real.log (Real.exp 1 / (-t)) ^ (-γ) ≤
          (-t) ^ (1 / p.val) * 1 :=
        mul_le_mul_of_nonneg_left hfactor (le_of_lt (Real.rpow_pos_of_pos hu _))
      _ = (-t) ^ (1 / p.val) := by ring
  have hbnd : Bornology.IsBounded
      (PParabolic.Examples.logarithmicTubeRadius p γ '' Set.Ioo (-1) 0) := by
    apply (Metric.isBounded_Icc (0 : ℝ) 1).subset
    rintro y ⟨t, ht, rfl⟩
    have hpowle : (-t) ^ (1 / p.val) ≤ 1 :=
      Real.rpow_le_one (by linarith [ht.2]) (by linarith [ht.1])
        (one_div_nonneg.mpr p.pos.le)
    exact ⟨le_of_lt (hpos t ht), (hradle t ht).trans
      hpowle⟩
  have hargTop : Tendsto (fun t : ℝ => Real.exp 1 / (-t)) (𝓝[<] 0) atTop := by
    have hneg : Tendsto Neg.neg (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
      by simpa only [neg_zero] using (tendsto_neg_nhdsLT (a := (0 : ℝ)))
    have hinv : Tendsto (fun t : ℝ => (-t)⁻¹) (𝓝[<] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp hneg
    simpa [div_eq_mul_inv] using hinv.const_mul_atTop (Real.exp_pos 1)
  have hlogTop : Tendsto (fun t : ℝ => Real.log (Real.exp 1 / (-t)))
      (𝓝[<] 0) atTop := Real.tendsto_log_atTop.comp hargTop
  have hfactorTop : Tendsto
      (fun t : ℝ => Real.log (Real.exp 1 / (-t)) ^ (-γ)) (𝓝[<] 0) (𝓝 0) :=
    (tendsto_rpow_neg_atTop hγ).comp hlogTop
  have hratioEq :
      (fun t : ℝ => PParabolic.Examples.logarithmicTubeRadius p γ t / (-t) ^ (1 / p.val)) =ᶠ[𝓝[<] 0]
        (fun t => Real.log (Real.exp 1 / (-t)) ^ (-γ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t < 0 at ht
    have hu : 0 < -t := by linarith
    dsimp [PParabolic.Examples.logarithmicTubeRadius]
    have hpow : (-t) ^ (1 / p.val) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos hu _)
    field_simp [hpow]
  have hlittle : Tendsto
      (fun t => PParabolic.Examples.logarithmicTubeRadius p γ t / (-t) ^ (1 / p.val))
      (𝓝[<] 0) (𝓝 0) :=
    hfactorTop.congr' (hratioEq.mono fun _ h => h.symm)
  exact ⟨hpos, hcont, hbnd, hlittle, hradle⟩

theorem _root_.PParabolic.Examples.Internal.Examples.logarithmic_tube_bounded_open_boundary {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (γ : ℝ) (hγ : 0 < γ) :
    IsOpen (PParabolic.Examples.Internal.Legacy.Examples.logarithmicTubeDomain hn p γ hγ) ∧
      Bornology.IsBounded (PParabolic.Examples.Internal.Legacy.Examples.logarithmicTubeDomain hn p γ hγ) ∧
      (0 : PParabolic.Space n × ℝ) ∈ frontier (PParabolic.Examples.Internal.Legacy.Examples.logarithmicTubeDomain hn p γ hγ) := by
  rcases PParabolic.Examples.Internal.Examples.logarithmic_tube_radius_facts p γ hγ with
    ⟨hpos, hcont, _hbnd, hlittle, hradle⟩
  let ζ : ℝ → ℝ := PParabolic.Examples.logarithmicTubeRadius p γ
  have hpos' : ∀ t ∈ Set.Ioo (-1 : ℝ) 0, 0 < ζ t := by
    simpa [ζ] using hpos
  have hcont' : ContinuousOn ζ (Set.Ioo (-1) 0) := by
    simpa [ζ] using hcont
  have hb : Bornology.IsBounded (PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain hn ζ) := by
    have hsub : PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain hn ζ ⊆
        PParabolic.euclideanBall (n := n) 1 ×ˢ Set.Ioo (-1 : ℝ) 0 := by
      intro z hz
      rcases z with ⟨x, t⟩
      change PParabolic.spatialLength x < ζ t ∧ -1 < t ∧ t < 0 at hz
      change x ∈ PParabolic.euclideanBall (n := n) 1 ∧ t ∈ Set.Ioo (-1 : ℝ) 0
      refine ⟨?_, ⟨hz.2.1, hz.2.2⟩⟩
      have hrad := hradle t ⟨hz.2.1, hz.2.2⟩
      have hpowle : (-t) ^ (1 / p.val) ≤ 1 :=
        Real.rpow_le_one (by linarith [hz.2.2]) (by linarith [hz.2.1])
          (one_div_nonneg.mpr p.pos.le)
      dsimp [ζ] at hz ⊢
      exact lt_of_lt_of_le hz.1 (hrad.trans hpowle)
    have hprod : Bornology.IsBounded
        (PParabolic.euclideanBall (n := n) 1 ×ˢ Set.Ioo (-1 : ℝ) 0) :=
      (PParabolic.Analysis.isBounded_euclideanBall 1).prod
        ((Metric.isBounded_Icc (-1 : ℝ) 0).subset Set.Ioo_subset_Icc_self)
    exact hprod.subset hsub
  have hsmall := PParabolic.Examples.Internal.Examples.small_tube_bounded_open_boundary hn p ζ hpos' hcont'
    (by simpa [ζ] using hlittle) hb
  have hEq : PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain hn ζ = PParabolic.Examples.Internal.Legacy.Examples.logarithmicTubeDomain hn p γ hγ := by
    ext z
    rcases z with ⟨x, t⟩
    rfl
  simpa only [hEq] using hsmall

end Wiener.Examples
end
