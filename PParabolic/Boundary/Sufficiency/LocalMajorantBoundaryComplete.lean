/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Sufficiency.LocalMajorantBoundaryParagraph
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency

public section
noncomputable section
namespace Wiener.Sufficiency
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
open Wiener.Comparison

/-- The full comparison paragraph, including the top lateral edge. -/
theorem _root_.PParabolic.Boundary.Internal.Sufficiency.local_majorant_boundary_complete_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ PParabolic.euclideanBall R ×ˢ Ioo b c)
    (w : PParabolic.Space n × ℝ → EReal)
    (hw : PParabolic.IsSuperparabolic p (PParabolic.euclideanBall R ×ˢ Ioo b c) w)
    (hw0 : ∀ z ∈ PParabolic.euclideanBall R ×ˢ Ioo b c, (0 : EReal) ≤ w z)
    (hwa : ∀ z ∈ K, (a : EReal) ≤ w z) :
    let Q := PParabolic.euclideanBall R ×ˢ Ioo b c
    let O := Q \ K
    let P := fun z => PParabolic.balayage p R b (K.indicator (fun _ => a)) z
    (∀ ζ ∈ frontier O, ζ.1 ∈ frontier (PParabolic.euclideanBall R) → ζ.2 = c →
      Tendsto P (𝓝[O] ζ) (𝓝 (0 : EReal)) ∧
      Filter.limsup P (𝓝[O] ζ) = 0 ∧ (0 : EReal) ≤ Filter.liminf w (𝓝[O] ζ)) ∧
    (∀ ζ ∈ frontier O, ζ.2 < c →
      (ζ ∈ K → Filter.limsup P (𝓝[O] ζ) ≤ (a : EReal) ∧
        (a : EReal) ≤ w ζ ∧ w ζ ≤ Filter.liminf w (𝓝[O] ζ)) ∧
      (ζ ∉ K → Tendsto P (𝓝[O] ζ) (𝓝 (0 : EReal)) ∧
        Filter.limsup P (𝓝[O] ζ) = (0 : EReal) ∧
        (0 : EReal) ≤ Filter.liminf w (𝓝[O] ζ))) ∧
    (∀ z ∈ Q \ K, P z ≤ w z) ∧ (∀ z ∈ K, P z ≤ (a : EReal) ∧ (a : EReal) ≤ w z) ∧
    (∀ z ∈ Q, P z ≤ w z) := by
  dsimp only
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioo b c
  let O : Set (PParabolic.Space n × ℝ) := Q \ K
  let P : PParabolic.Space n × ℝ → EReal := fun z => PParabolic.balayage p R b (K.indicator (fun _ => a)) z
  let PReal : PParabolic.Space n × ℝ → ℝ := fun z => (P z).toReal
  let d : PParabolic.CapacityDatum n := ⟨R,b,c,a,K,hR,hbc,ha,hK,by simpa [PParabolic.spaceTimeCylinder] using hKQ⟩
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hOopen : IsOpen O := hQopen.sdiff hK.isClosed
  have hedge : ∀ ζ ∈ frontier O, ζ.1 ∈ frontier (PParabolic.euclideanBall R) → ζ.2 = c →
      Tendsto P (𝓝[O] ζ) (𝓝 (0 : EReal)) ∧
      Filter.limsup P (𝓝[O] ζ) = 0 ∧ (0 : EReal) ≤ Filter.liminf w (𝓝[O] ζ) := by
    intro ζ hζ hxfront _htop
    have hne : (𝓝[O] ζ).NeBot := by
      apply nhdsWithin_neBot.mpr
      intro V hV
      obtain ⟨y,hyV,hyO⟩ := mem_closure_iff_nhds.mp hζ.1 V hV
      exact ⟨y,hyV,hyO⟩
    let : (𝓝[O] ζ).NeBot := hne
    obtain ⟨_hbottom,hdecay⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_initial_and_lateral_boundary hn p hp d
    have hxnot : ζ.1 ∉ PParabolic.euclideanBall R := by
      rw [(PParabolic.Analysis.isOpen_euclideanBall (n := n) R).frontier_eq] at hxfront
      exact hxfront.2
    have hRle : R ≤ PParabolic.spatialLength ζ.1 := by
      by_contra hh
      exact hxnot (show ζ.1 ∈ PParabolic.euclideanBall R from lt_of_not_ge hh)
    have hreal : Tendsto PReal (𝓝[O] ζ) (𝓝 (0 : ℝ)) := by
      apply Metric.tendsto_nhds.2
      intro δ hδ
      obtain ⟨r,hr,hout⟩ := hdecay δ hδ
      have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
        simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
      have hthreshold : R-r < PParabolic.spatialLength ζ.1 := by linarith
      have hnear : ∀ᶠ y in 𝓝[O] ζ, R-r < PParabolic.spatialLength y.1 := by
        have hn : {y : PParabolic.Space n × ℝ | R-r < PParabolic.spatialLength y.1} ∈ 𝓝 ζ :=
          (hlen.comp continuous_fst).continuousAt.eventually (Ioi_mem_nhds hthreshold)
        exact (show ∀ᶠ y in 𝓝 ζ, R-r < PParabolic.spatialLength y.1 from hn).filter_mono nhdsWithin_le_nhds
      filter_upwards [hnear,eventually_mem_nhdsWithin] with y hy hyO
      have hyQ : y ∈ Q := hyO.1
      have hh := hout y.1 hyQ.1 hy y.2 hyQ.2.1
      simpa [PReal,P,d,PParabolic.Capacity.obstacle,Real.dist_eq,sub_zero] using hh
    have hcoe : Tendsto (fun y => (PReal y : EReal)) (𝓝[O] ζ) (𝓝 (0 : EReal)) := by
      simpa only [Function.comp_def,EReal.coe_zero] using
        (continuous_coe_real_ereal.continuousAt.tendsto.comp hreal)
    have heq : (fun y => P y) =ᶠ[𝓝[O] ζ] (fun y => (PReal y : EReal)) := by
      filter_upwards [eventually_mem_nhdsWithin] with y hy
      have hyΩ : y ∈ PParabolic.Capacity.continuation d := ⟨hy.1.1,hy.1.2.1⟩
      have hb := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 ⟨y,hyΩ⟩
      have hb' : 0 ≤ P y ∧ P y ≤ (a : EReal) := by
        simpa [P,d,PParabolic.Capacity.reducedContinuation,PParabolic.Capacity.obstacle] using hb
      exact (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top a) hb'.2)
        (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hb'.1))).symm
    have hzero : Tendsto P (𝓝[O] ζ) (𝓝 (0 : EReal)) := hcoe.congr' heq.symm
    have hwpos : ∀ᶠ y in 𝓝[O] ζ, (0 : EReal) ≤ w y := by
      filter_upwards [eventually_mem_nhdsWithin] with y hy
      exact hw0 y hy.1
    exact ⟨hzero,hzero.limsup_eq,Filter.le_liminf_of_le (h := hwpos)⟩
  exact ⟨hedge,PParabolic.Boundary.Internal.Sufficiency.local_majorant_boundary_paragraph_source hn p hp R b c a hR hbc ha K hK hKQ w hw hw0 hwa⟩
end Wiener.Sufficiency
