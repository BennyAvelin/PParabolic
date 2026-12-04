/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.LowerEnvelopePastTruncation
public import PParabolic.Dirichlet.Comparison.TimeShiftSubparabolicTheorem
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import PParabolic.Obstacle.Reduction.BoundedReduction
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section
namespace Wiener.PotentialTheory
open Set Filter Wiener Wiener.Comparison
open scoped Topology

private theorem super_restrict_open {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (hV : IsOpen V) (hVU : V ⊆ U) :
    PParabolic.IsSuperparabolic p V v := by
  refine ⟨hv.1.mono hVU, fun z hz => hv.2.1 z (hVU hz), ?_, ?_⟩
  · intro z hz
    apply mem_closure_iff.mpr
    intro N hN hzN
    obtain ⟨y, hy⟩ := mem_closure_iff.mp (hv.2.2.1 (hVU hz))
      (N ∩ V) (hN.inter hV) ⟨hzN, hz⟩
    exact ⟨y, ⟨hy.1.1, ⟨hy.1.2, hy.2.2⟩⟩⟩
  · intro a b s t hab hst hbox h hcont hpara hbd z hz
    exact hv.2.2.2 a b s t hab hst (hbox.trans hVU) h hcont hpara hbd z hz

private theorem bounded_subtract_nonneg (v : EReal) (m M a : ℝ)
    (hl : (m : EReal) ≤ v) (hu : v ≤ (M : EReal)) (ha : 0 ≤ a) :
    v - (a : EReal) ≤ v := by
  have hcoe : ((v.toReal : ℝ) : EReal) = v := EReal.coe_toReal
    (ne_top_of_le_ne_top (EReal.coe_ne_top M) hu)
    (ne_of_gt ((EReal.bot_lt_coe m).trans_le hl))
  rw [← hcoe, ← EReal.coe_sub]
  exact EReal.coe_le_coe_iff.mpr (by linarith)

private theorem bounded_subtract_gap (v : EReal) (m M : ℝ)
    (hl : (m : EReal) ≤ v) (hu : v ≤ (M : EReal)) :
    v - ((M-m : ℝ) : EReal) ≤ (m : EReal) := by
  have hcoe : ((v.toReal : ℝ) : EReal) = v := EReal.coe_toReal
    (ne_top_of_le_ne_top (EReal.coe_ne_top M) hu)
    (ne_of_gt ((EReal.bot_lt_coe m).trans_le hl))
  have hvM : v.toReal ≤ M := EReal.coe_le_coe_iff.mp (by simpa [hcoe] using hu)
  rw [← hcoe, ← EReal.coe_sub]
  exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- The source shift of each bounded whole competitor into the past class,
with its unchanged selected value and the reverse envelope inequality. -/
theorem _root_.PParabolic.Perron.Internal.PotentialTheory.lower_perron_past_shift_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘne : Θ.Nonempty) (hΘ : IsOpen Θ)
    (hΘbdd : Bornology.IsBounded Θ) (g : ContinuousMap (closure Θ) ℝ) :
    let D := PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ
    let fΘ : ContinuousMap (frontier Θ) ℝ :=
      ⟨fun ζ => g ⟨ζ.1, frontier_subset_closure ζ.property⟩,
        g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
          (fun ζ => frontier_subset_closure ζ.property))⟩
    let fD : ContinuousMap (frontier D) ℝ :=
      ⟨fun ζ => g ⟨ζ.1, (closure_mono (show D ⊆ Θ from inter_subset_left))
          (frontier_subset_closure ζ.property)⟩,
        g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
          (fun ζ => (closure_mono (show D ⊆ Θ from inter_subset_left))
            (frontier_subset_closure ζ.property)))⟩
    ∃ m M : ℝ,
      (∃ z : closure Θ, g z = m ∧ ∀ y : closure Θ, m ≤ g y) ∧
      (∃ z : closure Θ, g z = M ∧ ∀ y : closure Θ, g y ≤ M) ∧
      (∀ V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ fΘ,
        (∀ y ∈ Θ, (m : EReal) ≤ V y ∧ V y ≤ (M : EReal)) →
        ∀ z ∈ D, ∃ ε : ℝ, 0 < ε ∧ z.2 < -ε ∧
          ∃ a : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) a ∧ Monotone a ∧
            (∀ t, 0 ≤ a t ∧ a t ≤ M-m) ∧
            (∀ t, t ≤ -ε → a t = 0) ∧
            (∀ t, -ε/2 ≤ t → a t = M-m) ∧
            PParabolic.IsSubparabolic p Θ (fun y => V y - (a y.2 : EReal)) ∧
            (fun y => V y - (a y.2 : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p D fD ∧
            (∀ ζ : frontier D, ζ.1.2 < 0 →
              Filter.limsup (fun y => V y - (a y.2 : EReal)) (𝓝[D] ζ.1) ≤ (fD ζ : EReal)) ∧
            (∀ ζ : frontier D, ζ.1.2 = 0 →
              Filter.limsup (fun y => V y - (a y.2 : EReal)) (𝓝[D] ζ.1) ≤ (m : EReal) ∧
                (m : EReal) ≤ (fD ζ : EReal)) ∧
            V z - (a z.2 : EReal) = V z) ∧
      ∀ z ∈ D, PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ fΘ z ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p D fD z := by
  classical
  dsimp only
  let D : Set (PParabolic.Space n × ℝ) := PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ
  let fΘ : ContinuousMap (frontier Θ) ℝ :=
    ⟨fun ζ => g ⟨ζ.1, frontier_subset_closure ζ.property⟩,
      g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
        (fun ζ => frontier_subset_closure ζ.property))⟩
  let fD : ContinuousMap (frontier D) ℝ :=
    ⟨fun ζ => g ⟨ζ.1, (closure_mono (show D ⊆ Θ from inter_subset_left))
        (frontier_subset_closure ζ.property)⟩,
      g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
        (fun ζ => (closure_mono (show D ⊆ Θ from inter_subset_left))
          (frontier_subset_closure ζ.property)))⟩
  have hDopen : IsOpen D := hΘ.inter (isOpen_Iio.preimage continuous_snd)
  have hDΘ : D ⊆ Θ := inter_subset_left
  obtain ⟨m,M,hmin,hmax,_hWholeTrunc,_hPastTrunc,hWholeEnv,_hPastEnv⟩ :=
    PParabolic.Perron.Internal.PotentialTheory.lowerPerron_past_truncation_use_source hn p hp Θ hΘne hΘ hΘbdd g
  obtain ⟨zmin,hminval,hminbound⟩ := hmin
  obtain ⟨zmax,hmaxval,hmaxbound⟩ := hmax
  have hmM : m ≤ M := by simpa only [hmaxval] using hminbound zmax
  have hDtime (ξ : PParabolic.Space n × ℝ) (hξ : ξ ∈ frontier D) : ξ.2 ≤ 0 := by
    have hc : IsClosed {z : PParabolic.Space n × ℝ | z.2 ≤ 0} := isClosed_Iic.preimage continuous_snd
    have hs : D ⊆ {z : PParabolic.Space n × ℝ | z.2 ≤ 0} := by
      intro z hz
      change z.2 ≤ 0
      exact (show z.2 < 0 from hz.2).le
    exact (closure_minimal hs hc) (frontier_subset_closure hξ)
  have hDfront (ξ : PParabolic.Space n × ℝ) (hξ : ξ ∈ frontier D) (ht : ξ.2 < 0) : ξ ∈ frontier Θ := by
    have hcl : ξ ∈ closure Θ := (closure_mono hDΘ) (frontier_subset_closure hξ)
    have hnD : ξ ∉ D := by
      have hh := hξ
      rw [hDopen.frontier_eq] at hh
      exact hh.2
    have hnΘ : ξ ∉ Θ := fun h => hnD ⟨h,ht⟩
    rw [hΘ.frontier_eq]
    exact ⟨hcl,hnΘ⟩
  have hshift (V : PParabolic.Space n × ℝ → EReal) (hV : V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ fΘ)
      (hVb : ∀ y ∈ Θ, (m : EReal) ≤ V y ∧ V y ≤ (M : EReal))
      (z : PParabolic.Space n × ℝ) (hz : z ∈ D) :
      ∃ ε : ℝ, 0 < ε ∧ z.2 < -ε ∧ ∃ a : ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) a ∧ Monotone a ∧
        (∀ t, 0 ≤ a t ∧ a t ≤ M-m) ∧ (∀ t, t ≤ -ε → a t = 0) ∧
        (∀ t, -ε/2 ≤ t → a t = M-m) ∧
        PParabolic.IsSubparabolic p Θ (fun y => V y - (a y.2 : EReal)) ∧
        (fun y => V y - (a y.2 : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p D fD ∧
        (∀ ζ : frontier D, ζ.1.2 < 0 →
          Filter.limsup (fun y => V y - (a y.2 : EReal)) (𝓝[D] ζ.1) ≤ (fD ζ : EReal)) ∧
        (∀ ζ : frontier D, ζ.1.2 = 0 →
          Filter.limsup (fun y => V y - (a y.2 : EReal)) (𝓝[D] ζ.1) ≤ (m : EReal) ∧
            (m : EReal) ≤ (fD ζ : EReal)) ∧
        V z - (a z.2 : EReal) = V z := by
    let ε : ℝ := -z.2 / 2
    have hzneg : z.2 < 0 := hz.2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hzε : z.2 < -ε := by dsimp [ε]; linarith
    let a : ℝ → ℝ := fun t => (M-m) * Real.smoothTransition ((t+ε)/(ε/2))
    have ha : ContDiff ℝ (⊤ : ℕ∞) a := by
      exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
        ((contDiff_id.add contDiff_const).div_const (ε/2)))
    have hamono : Monotone a := by
      intro x y hxy
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hmM)
      apply Real.smoothTransition.monotone
      exact div_le_div_of_nonneg_right (by linarith : x + ε ≤ y + ε) (by positivity)
    have habounds (t : ℝ) : 0 ≤ a t ∧ a t ≤ M-m := by
      refine ⟨mul_nonneg (sub_nonneg.mpr hmM) (Real.smoothTransition.nonneg _), ?_⟩
      simpa [a] using mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one ((t+ε)/(ε/2)))
        (sub_nonneg.mpr hmM)
    have ha0 (t : ℝ) (ht : t ≤ -ε) : a t = 0 := by
      have harg : (t+ε)/(ε/2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      simp [a, Real.smoothTransition.zero_of_nonpos harg]
    have ha1 (t : ℝ) (ht : -ε/2 ≤ t) : a t = M-m := by
      have harg : 1 ≤ (t+ε)/(ε/2) := (one_le_div (by positivity : 0 < ε/2)).2 (by linarith)
      simp [a, Real.smoothTransition.one_of_one_le harg]
    have hWhole : PParabolic.IsSubparabolic p Θ (fun y => V y - (a y.2 : EReal)) :=
      PParabolic.Dirichlet.Internal.Comparison.time_shift_subparabolic_source hn p hp Θ hΘ V hV.1 a ha hamono
    have hPast : PParabolic.IsSubparabolic p D (fun y => V y - (a y.2 : EReal)) := by
      change PParabolic.IsSuperparabolic p D (fun y => -(V y - (a y.2 : EReal)))
      exact Wiener.PotentialTheory.super_restrict_open hWhole hDopen hDΘ
    have hle (y : PParabolic.Space n × ℝ) (hy : y ∈ Θ) : V y - (a y.2 : EReal) ≤ V y :=
      Wiener.PotentialTheory.bounded_subtract_nonneg (V y) m M (a y.2) (hVb y hy).1 (hVb y hy).2 (habounds _).1
    have hboundary (ζ : frontier D) :
        Filter.limsup (fun y => V y - (a y.2 : EReal)) (𝓝[D] (ζ : PParabolic.Space n × ℝ)) ≤ (fD ζ : EReal) := by
      apply (Filter.limsup_le_iff).2
      intro q hq
      by_cases hneg : ζ.1.2 < 0
      · have hfront := hDfront ζ.1 ζ.2 hneg
        let ζΘ : frontier Θ := ⟨ζ.1,hfront⟩
        have hbd := hV.2.2 ζΘ
        have hq' : (fΘ ζΘ : EReal) < q := by simpa [fΘ,fD,ζΘ] using hq
        have hevent := (Filter.limsup_le_iff).1 hbd q hq'
        have heventD : ∀ᶠ y in 𝓝[D] (ζ : PParabolic.Space n × ℝ), V y < q :=
          hevent.filter_mono (nhdsWithin_mono _ hDΘ)
        filter_upwards [heventD, eventually_mem_nhdsWithin] with y hy hyD
        exact lt_of_le_of_lt (hle y (hDΘ hyD)) hy
      · have hz0 : ζ.1.2 = 0 := le_antisymm (hDtime ζ.1 ζ.2) (le_of_not_gt hneg)
        have htop : -ε/2 < ζ.1.2 := by rw [hz0]; linarith
        have ht : ∀ᶠ y in 𝓝[D] (ζ : PParabolic.Space n × ℝ), -ε/2 < y.2 :=
          ((continuous_snd.continuousAt.tendsto.eventually (Ioi_mem_nhds htop)).filter_mono nhdsWithin_le_nhds)
        have hmζ : m ≤ fD ζ := hminbound ⟨ζ.1, (closure_mono hDΘ) (frontier_subset_closure ζ.2)⟩
        filter_upwards [ht, eventually_mem_nhdsWithin] with y hy hyD
        have hyΘ := hDΘ hyD
        have hgap := Wiener.PotentialTheory.bounded_subtract_gap (V y) m M (hVb y hyΘ).1 (hVb y hyΘ).2
        rw [ha1 y.2 hy.le]
        exact lt_of_le_of_lt (hgap.trans (EReal.coe_le_coe_iff.mpr hmζ)) hq
    have hclass : (fun y => V y - (a y.2 : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p D fD := by
      refine ⟨hPast,⟨M,?_⟩,hboundary⟩
      intro y hy
      exact (hle y (hDΘ hy)).trans (hVb y (hDΘ hy)).2
    have htopBoundary (ζ : frontier D) (hz0 : ζ.1.2 = 0) :
        Filter.limsup (fun y => V y - (a y.2 : EReal)) (𝓝[D] ζ.1) ≤ (m : EReal) ∧
          (m : EReal) ≤ (fD ζ : EReal) := by
      refine ⟨?_, EReal.coe_le_coe_iff.mpr
        (hminbound ⟨ζ.1, (closure_mono hDΘ) (frontier_subset_closure ζ.2)⟩)⟩
      apply (Filter.limsup_le_iff).2
      intro q hq
      have htop : -ε/2 < ζ.1.2 := by rw [hz0]; linarith
      have ht : ∀ᶠ y in 𝓝[D] (ζ : PParabolic.Space n × ℝ), -ε/2 < y.2 :=
        ((continuous_snd.continuousAt.tendsto.eventually (Ioi_mem_nhds htop)).filter_mono nhdsWithin_le_nhds)
      filter_upwards [ht, eventually_mem_nhdsWithin] with y hy hyD
      have hyΘ := hDΘ hyD
      have hgap := Wiener.PotentialTheory.bounded_subtract_gap (V y) m M (hVb y hyΘ).1 (hVb y hyΘ).2
      rw [ha1 y.2 hy.le]
      exact lt_of_le_of_lt hgap hq
    refine ⟨ε,hε,hzε,a,ha,hamono,habounds,ha0,ha1,hWhole,hclass,?_,htopBoundary,?_⟩
    · exact fun ζ _ => hboundary ζ
    rw [ha0 z.2 hzε.le]
    simp
  refine ⟨m,M,⟨zmin,hminval,hminbound⟩,⟨zmax,hmaxval,hmaxbound⟩,hshift,?_⟩
  intro z hz
  rw [hWholeEnv z (hDΘ hz)]
  apply iSup_le
  intro v
  obtain ⟨ε,hε,hzε,a,ha,hamono,habounds,ha0,ha1,hWhole,hclass,hnegative,htop,heq⟩ :=
    hshift v.1.1 v.1.2 v.2 z hz
  calc
    v.1.1 z = v.1.1 z - (a z.2 : EReal) := heq.symm
    _ ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p D fD z :=
      le_iSup (fun w : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p D fD => w.1 z) ⟨_,hclass⟩

end Wiener.PotentialTheory
end
