/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Euclidean
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Order.OrderClosed



/-! Literal full essential lower limits, AE invariance, and local continuous lower bounds.
 -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Singular.Lower

@[expose] def _root_.PParabolic.essLiminf {n : ℕ} (D : Set (PParabolic.Space n × ℝ))
    (V : PParabolic.Space n × ℝ → ℝ) (z : D) : EReal :=
  ⨆ (s : Set (PParabolic.Space n × ℝ)) (_ : s ∈ 𝓝 z.val),
    essInf (fun y => (V y : EReal)) ((volume.restrict D).restrict s)


/-- The local essential lower limit is the supremum of levels whose strict
sublevel set has zero measure in some neighbourhood. -/
theorem _root_.PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_sSup {n : ℕ} (D : Set (PParabolic.Space n × ℝ))
    (V : PParabolic.Space n × ℝ → ℝ) (z : D) :
    PParabolic.essLiminf D V z = sSup {a : EReal | ∃ s ∈ 𝓝 z.val,
      ((volume.restrict D).restrict s) {y | (V y : EReal) < a} = 0} := by
  apply le_antisymm
  · unfold PParabolic.essLiminf
    refine iSup_le fun s => iSup_le fun hs => ?_
    rw [essInf_eq_sSup]
    exact sSup_le fun a ha => le_sSup ⟨s, hs, ha⟩
  · apply sSup_le
    rintro a ⟨s, hs, ha⟩
    apply le_trans (b := essInf (fun y => (V y : EReal)) ((volume.restrict D).restrict s))
    · rw [essInf_eq_sSup]
      exact le_sSup ha
    · exact le_iSup_of_le s (le_iSup_of_le hs le_rfl)

/-- The local essential lower limit is monotone under almost everywhere order. -/
theorem _root_.PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_mono_ae {n : ℕ} (D : Set (PParabolic.Space n × ℝ))
    {V W : PParabolic.Space n × ℝ → ℝ} (h : V ≤ᵐ[volume.restrict D] W) (z : D) :
    PParabolic.essLiminf D V z ≤ PParabolic.essLiminf D W z := by
  apply iSup_mono fun s => iSup_mono fun _ => ?_
  exact essInf_mono_ae ((ae_restrict_of_ae h).mono fun _ hy => EReal.coe_le_coe_iff.mpr hy)

/-- Almost everywhere equal functions have the same local essential lower limit. -/
theorem _root_.PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_congr_ae {n : ℕ} (D : Set (PParabolic.Space n × ℝ))
    {V W : PParabolic.Space n × ℝ → ℝ} (h : V =ᵐ[volume.restrict D] W) (z : D) :
    PParabolic.essLiminf D V z = PParabolic.essLiminf D W z :=
  le_antisymm (PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_mono_ae D h.le z) (PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_mono_ae D h.symm.le z)

/-- An almost everywhere local lower bound is below the local essential lower
limit. -/
theorem _root_.PParabolic.Analysis.Internal.LocalEnergy.Singular.Lower.le_canonicalLower_of_ae_nhds {n : ℕ} (D : Set (PParabolic.Space n × ℝ))
    (V : PParabolic.Space n × ℝ → ℝ) (z : D) (c : ℝ)
    (s : Set (PParabolic.Space n × ℝ)) (hs : s ∈ 𝓝 z.val)
    (h : ∀ᵐ y ∂(volume.restrict D).restrict s, c ≤ V y) :
    (c : EReal) ≤ PParabolic.essLiminf D V z := by
  apply le_trans (b := essInf (fun y => (V y : EReal)) ((volume.restrict D).restrict s))
  · exact le_essInf_of_ae_le _ (h.mono fun _ hy => EReal.coe_le_coe_iff.mpr hy)
  · exact le_iSup_of_le s (le_iSup_of_le hs le_rfl)



/-- A continuous local lower barrier is bounded above by the local essential
lower limit when it lies below the function almost everywhere nearby. -/
theorem _root_.PParabolic.Analysis.LocalEnergy.Singular.Lower.continuous_lower_le_essLiminf {n : ℕ} (D : Set (PParabolic.Space n × ℝ))
    (V g : PParabolic.Space n × ℝ → ℝ) (z : D)
    (s : Set (PParabolic.Space n × ℝ)) (hs : s ∈ 𝓝 z.val)
    (hg : ContinuousAt g z.val)
    (h : ∀ᵐ y ∂(volume.restrict D).restrict s, g y ≤ V y) :
    (g z.val : EReal) ≤ PParabolic.essLiminf D V z := by
  apply le_of_forall_lt
  intro b hb
  obtain ⟨c, hbc, hcg⟩ := EReal.exists_between_coe_real hb
  have hc : c < g z.val := EReal.coe_lt_coe_iff.mp hcg
  have hn : {y | c < g y} ∈ 𝓝 z.val := hg (lt_mem_nhds hc)
  obtain ⟨o, hoSub, hoOpen, hzo⟩ := mem_nhds_iff.mp hn
  have hsmall := PParabolic.Analysis.Internal.LocalEnergy.Singular.Lower.le_canonicalLower_of_ae_nhds D V z c
    (s ∩ o) (inter_mem hs (hoOpen.mem_nhds hzo)) (by
      have hm : ∀ᵐ y ∂(volume.restrict D).restrict (s ∩ o), g y ≤ V y :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_left h
      have hn' : ∀ᵐ y ∂(volume.restrict D).restrict (s ∩ o), c < g y := by
        have hmem : ∀ᵐ y ∂(volume.restrict D).restrict o, y ∈ o :=
          ae_restrict_mem hoOpen.measurableSet
        exact (ae_restrict_of_ae_restrict_of_subset inter_subset_right hmem).mono
          fun y hy => hoSub hy
      filter_upwards [hm, hn'] with y hy hc'
      exact hc'.le.trans hy)
  exact hbc.trans_le hsmall
/-- Metric balls give the same literal full essential lower limit. -/
theorem _root_.PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_iSup_ball {n : ℕ} (D : Set (PParabolic.Space n × ℝ))
    (V : PParabolic.Space n × ℝ → ℝ) (z : D) :
    PParabolic.essLiminf D V z = ⨆ (r : ℝ) (_ : 0 < r),
      essInf (fun y => (V y : EReal))
        ((volume.restrict D).restrict (Metric.ball z.val r)) := by
  apply le_antisymm
  · refine iSup_le fun s => iSup_le fun hs => ?_
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
    apply le_trans (b := essInf (fun y => (V y : EReal))
      ((volume.restrict D).restrict (Metric.ball z.val r)))
    · exact essInf_antitone_measure (Measure.restrict_mono hrs le_rfl).absolutelyContinuous
    · exact le_iSup_of_le r (le_iSup_of_le hr le_rfl)
  · refine iSup_le fun r => iSup_le fun hr => ?_
    exact le_iSup_of_le (Metric.ball z.val r)
      (le_iSup_of_le (Metric.ball_mem_nhds z.val hr) le_rfl)

/-- A continuous function is unchanged by literal canonical regularization. -/
theorem _root_.PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt {n : ℕ} (D : Set (PParabolic.Space n × ℝ))
    (hD : IsOpen D) (V : PParabolic.Space n × ℝ → ℝ) (z : D)
    (hV : ContinuousAt V z.val) : PParabolic.essLiminf D V z = (V z.val : EReal) := by
  apply le_antisymm
  · apply le_of_not_gt
    intro hlt
    obtain ⟨c, hVc, hc⟩ := EReal.exists_between_coe_real hlt
    obtain ⟨s, hcs⟩ := (lt_iSup_iff).mp hc
    obtain ⟨hsn, hcs⟩ := (lt_iSup_iff).mp hcs
    have hn : s ∩ {y | V y < c} ∈ 𝓝 z.val :=
      inter_mem hsn (hV (gt_mem_nhds (EReal.coe_lt_coe_iff.mp hVc)))
    obtain ⟨o, hoSub, hoOpen, hzo⟩ := mem_nhds_iff.mp hn
    let μ := (volume.restrict D).restrict o
    have hμ : μ ≠ 0 := by
      intro heq
      have hpos : 0 < volume (o ∩ D) :=
        Measure.measure_pos_of_mem_nhds (volume : Measure (PParabolic.Space n × ℝ))
          (inter_mem (hoOpen.mem_nhds hzo) (hD.mem_nhds z.property))
      have hmass : μ univ = volume (o ∩ D) := by
        dsimp only [μ]
        rw [Measure.restrict_apply_univ, Measure.restrict_apply hoOpen.measurableSet]
      simp only [heq, Measure.coe_zero, Pi.zero_apply] at hmass
      exact hpos.ne' hmass.symm
    let : NeZero μ := ⟨hμ⟩
    have hlow : ∀ᵐ y ∂μ, (c : EReal) < (V y : EReal) :=
      ae_restrict_of_ae_restrict_of_subset (fun y hy => (hoSub hy).1)
        (ae_lt_of_lt_essInf hcs)
    have hupp : ∀ᵐ y ∂μ, V y < c :=
      (ae_restrict_mem hoOpen.measurableSet).mono fun y hy => (hoSub hy).2
    obtain ⟨y, hyl, hyu⟩ := (hlow.and hupp).exists
    exact (not_lt_of_ge (EReal.coe_lt_coe_iff.mp hyl).le) hyu
  · exact PParabolic.Analysis.LocalEnergy.Singular.Lower.continuous_lower_le_essLiminf D V V z univ (Filter.univ_mem) hV
      (Filter.Eventually.of_forall fun _ => le_rfl)

end Wiener.LocalEnergy.Singular.Lower

namespace PParabolic.Analysis
open MeasureTheory Filter
open scoped Topology
/-- Pass an essential-infimum inequality to a measurable limiting receiver whose points eventually
lie in the measurable moving receivers. The coefficient is positive, the scalar terms converge,
and the approximants lie almost everywhere below the limiting function up to nonnegative errors
tending to zero. -/
theorem le_add_mul_essInf_of_eventually_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (V : Set α) (Vseq : ℕ → Set α) (hVseq : ∀ j, MeasurableSet (Vseq j))
    (hcover : ∀ z, z ∈ V → ∀ᶠ j in atTop, z ∈ Vseq j)
    (u : α → ℝ) (v : ℕ → α → ℝ)
    (m a e : ℕ → ℝ) (M A C : ℝ) (hC : 0 < C)
    (hm : Tendsto m atTop (𝓝 M)) (ha : Tendsto a atTop (𝓝 A))
    (_he_nonneg : ∀ j, 0 ≤ e j) (he : Tendsto e atTop (𝓝 0))
    (hineq : ∀ᶠ j in atTop,
      (m j : EReal) ≤ (a j : EReal) +
        (C : EReal) * essInf (fun z => (v j z : EReal)) (μ.restrict (Vseq j)))
    (hupper : ∀ᶠ j in atTop,
      ∀ᵐ z ∂μ.restrict (Vseq j), v j z ≤ u z + e j)
    (hV : MeasurableSet V) :
    (M : EReal) ≤ (A : EReal) +
      (C : EReal) * essInf (fun z => (u z : EReal)) (μ.restrict V) := by
  have hC0 : 0 ≤ (C : EReal) := by exact_mod_cast hC.le
  obtain ⟨N, hupperN⟩ := Filter.eventually_atTop.1 hupper
  have hsections (j : ℕ) : ∀ᵐ z ∂μ,
      (z ∈ Vseq j →
        essInf (fun y => (v j y : EReal)) (μ.restrict (Vseq j)) ≤ (v j z : EReal)) ∧
      (N ≤ j → z ∈ Vseq j → v j z ≤ u z + e j) := by
    have hlow : ∀ᵐ z ∂μ, z ∈ Vseq j →
        essInf (fun y => (v j y : EReal)) (μ.restrict (Vseq j)) ≤ (v j z : EReal) :=
      (ae_restrict_iff' (hVseq j)).1 ae_essInf_le
    have hupp : ∀ᵐ z ∂μ, N ≤ j → z ∈ Vseq j → v j z ≤ u z + e j := by
      by_cases hj : N ≤ j
      · filter_upwards [(ae_restrict_iff' (hVseq j)).1 (hupperN j hj)] with z hz
        intro _ hmem
        exact hz hmem
      · exact Filter.Eventually.of_forall fun _ hNj => (hj hNj).elim
    exact hlow.and hupp
  have hpoint : ∀ᵐ z ∂μ.restrict V, ((M - A) / C : ℝ) ≤ u z := by
    filter_upwards [ae_restrict_mem hV,
      (ae_all_iff.2 hsections).filter_mono ae_restrict_le] with z hz hall
    apply (div_le_iff₀ hC).2
    have hlim : Tendsto (fun j => a j + C * (u z + e j)) atTop (𝓝 (A + C * u z)) := by
      simpa only [add_zero] using ha.add
        (tendsto_const_nhds.mul (tendsto_const_nhds.add he))
    have horder : m ≤ᶠ[atTop] fun j => a j + C * (u z + e j) := by
      filter_upwards [hcover z hz, hineq,
        Filter.eventually_atTop.2 ⟨N, fun j hj => hj⟩] with j hj hbound hjN
      obtain ⟨hlower, hupper'⟩ := hall j
      apply EReal.coe_le_coe_iff.1
      push_cast
      exact hbound.trans (add_le_add_right (mul_le_mul_of_nonneg_left
        (hlower hj |>.trans (EReal.coe_le_coe_iff.2 (hupper' hjN hj))) hC0) _)
    linarith [le_of_tendsto_of_tendsto hm hlim horder]
  have hfloor := le_essInf_of_ae_le
    (((M - A) / C : ℝ) : EReal)
    (hpoint.mono fun _ hz => EReal.coe_le_coe_iff.2 hz)
  have hreal : M = A + C * ((M - A) / C) := by field_simp; ring
  calc
    (M : EReal) = (A : EReal) + (C : EReal) * (((M - A) / C : ℝ) : EReal) := by
      rw [← EReal.coe_mul, ← EReal.coe_add, ← hreal]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hfloor hC0) _
end PParabolic.Analysis
