/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron
import PParabolic.Supersolutions.ConstantFutureExtension
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section
namespace Wiener.PotentialTheory
open MeasureTheory Set Filter Wiener Wiener.Comparison
open scoped Topology
private theorem bounded_super_to_real_full {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v)
    (he : ∀ z ∈ U, v z = ((v z).toReal : EReal)) :
    PParabolic.IsSuperparabolic p U (fun z => ((v z).toReal : EReal)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he y hy
  · intro z hz
    exact EReal.coe_ne_bot _
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, htop⟩
    refine ⟨hz, ?_⟩
    intro heq
    apply htop
    rw [he z hz]
    exact heq
  · intro lo hi s t hlohi hst hclosure h hcont hpar hbd z hz
    have hbdV : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t, (h y : EReal) ≤ v y := by
      intro y hy
      have hyU := hclosure (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box lo hi s t hst hy)
      exact (hbd y hy).trans_eq (he y hyU).symm
    exact (hv.2.2.2 lo hi s t hlohi hst hclosure h hcont hpar hbdV z hz).trans_eq
      (he z (hclosure (subset_closure hz)))

/-- Bounded extended-real Perron competitors have an exact real representative
on the domain, preserving their competitor status. -/
theorem _root_.PParabolic.Perron.Internal.PotentialTheory.bounded_upper_perron_real_representative_full {n : ℕ} (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (f : ContinuousMap (frontier U) ℝ)
    (v : PParabolic.Space n × ℝ → EReal)
    (hv : PParabolic.IsSuperparabolic p U v ∧
      (∃ c : ℝ, ∀ z ∈ U, (c : EReal) ≤ v z) ∧
      ∀ ζ : frontier U, (f ζ : EReal) ≤ Filter.liminf v (𝓝[U] (ζ : PParabolic.Space n × ℝ)))
    (m M : ℝ) (hb : ∀ z ∈ U, (m : EReal) ≤ v z ∧ v z ≤ (M : EReal)) :
    (∀ z ∈ U, (((v z).toReal : ℝ) : EReal) = v z) ∧
    (PParabolic.IsSuperparabolic p U (fun z => ((v z).toReal : EReal)) ∧
      (∃ c : ℝ, ∀ z ∈ U, (c : EReal) ≤ ((v z).toReal : EReal)) ∧
      ∀ ζ : frontier U, (f ζ : EReal) ≤
        Filter.liminf (fun z => ((v z).toReal : EReal)) (𝓝[U] (ζ : PParabolic.Space n × ℝ))) ∧
    ∀ z ∈ U, m ≤ (v z).toReal ∧ (v z).toReal ≤ M := by
  have he (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : (((v z).toReal : ℝ) : EReal) = v z :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top M) (hb z hz).2)
      (ne_of_gt ((EReal.bot_lt_coe m).trans_le (hb z hz).1))
  refine ⟨he, ⟨Wiener.PotentialTheory.bounded_super_to_real_full hv.1 (fun z hz => (he z hz).symm), ?_, ?_⟩, ?_⟩
  · obtain ⟨c,hc⟩ := hv.2.1
    exact ⟨c, fun z hz => by rw [he z hz]; exact hc z hz⟩
  · intro ζ
    have hev : (fun z => ((v z).toReal : EReal)) =ᶠ[𝓝[U] (ζ : PParabolic.Space n × ℝ)] v := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact he z hz
    rw [Filter.liminf_congr hev]
    exact hv.2.2 ζ
  · intro z hz
    constructor <;> apply EReal.coe_le_coe_iff.mp
    · rw [he z hz]; exact (hb z hz).1
    · rw [he z hz]; exact (hb z hz).2

end Wiener.PotentialTheory
