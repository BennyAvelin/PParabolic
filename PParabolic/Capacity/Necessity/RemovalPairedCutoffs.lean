/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Necessity.RemovalBallAddedObstacleCutoffs
public section
noncomputable section
open Set Filter Wiener
open scoped Topology ContDiff
namespace Wiener.Necessity

/-- The two source obstacles have common compact containment and their maximum
approaches the height indicator of the union. -/
private theorem removal_ball_paired_obstacle_cutoffs {n : ℕ}
    (R b tstar eta h : ℝ) (heta : 0 < eta) (_hh : 0 < h)
    (E F : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hF : IsCompact F)
    (hEΩ : E ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hFΩ : F ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hFtime : ∀ z ∈ F, z.2 ≤ tstar) :
    ∃ (ψ φ : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ)),
      IsCompact S ∧ S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ S ∧ E ⊆ interior {z | ψ j z = 1} ∧
        ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ 1) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j) ∧ HasCompactSupport (φ j) ∧
        tsupport (φ j) ⊆ S ∧ F ⊆ interior {z | φ j z = 1} ∧
        (∀ z ∈ tsupport (φ j), z.2 < tstar + eta) ∧
        ∀ z, 0 ≤ φ j z ∧ φ j z ≤ 1) ∧
      (∀ z, Antitone (fun j => ψ j z)) ∧
      (∀ z, Antitone (fun j => φ j z)) ∧
      (∀ z, ∀ᶠ j in atTop,
        h * ψ j z = E.indicator (fun _ => h) z ∧
        h * φ j z = F.indicator (fun _ => h) z ∧
        h * max (ψ j z) (φ j z) = (E ∪ F).indicator (fun _ => h) z) := by
  classical
  have hΩ : IsOpen (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) :=
    (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  obtain ⟨ψ,SE,hSE,hSEΩ,hψ,hψdec,hψnear⟩ :=
    PParabolic.Capacity.Internal.Comparison.exists_decreasing_compact_obstacle_cutoffs
      (PParabolic.Analysis.Comparison.continuationCylinder R b) hΩ E hE hEΩ
  obtain ⟨φ,SF,hSF,hSFΩ,hSFtime,hφ,hφdec,hφnear⟩ :=
    PParabolic.Capacity.Internal.Necessity.removal_ball_added_obstacle_cutoffs R b tstar eta heta F hF hFΩ hFtime
  refine ⟨ψ,φ,SE ∪ SF,hSE.union hSF,union_subset hSEΩ hSFΩ,?_,?_,hψdec,hφdec,?_⟩
  · intro j
    obtain ⟨hsm,hcs,hs,hi,hbounds⟩ := hψ j
    exact ⟨hsm,hcs,hs.trans subset_union_left,hi,hbounds⟩
  · intro j
    obtain ⟨hsm,hcs,hs,hi,hbounds⟩ := hφ j
    exact ⟨hsm,hcs,hs.trans subset_union_right,hi,fun z hz => hSFtime z (hs hz),hbounds⟩
  · intro z
    have hEevent : ∀ᶠ j in atTop, ψ j z = if z ∈ E then 1 else 0 := by
      by_cases hz : z ∈ E
      · apply Filter.Eventually.of_forall
        intro j
        have hm := (hψ j).2.2.2.1 hz
        have hv : z ∈ {y | ψ j y = 1} := interior_subset hm
        simpa [hz] using hv
      · have hn := hψnear ({z}ᶜ) isClosed_singleton.isOpen_compl (by intro y hy; simpa using (fun h : y = z => hz (h ▸ hy))) 
        filter_upwards [hn] with j hj
        have hzout : z ∉ tsupport (ψ j) := fun h => (hj h) (by simp)
        have hv : ψ j z = 0 := image_eq_zero_of_notMem_tsupport hzout
        simpa [hz] using hv
    have hFevent : ∀ᶠ j in atTop, φ j z = if z ∈ F then 1 else 0 := by
      by_cases hz : z ∈ F
      · apply Filter.Eventually.of_forall
        intro j
        have hm := (hφ j).2.2.2.1 hz
        have hv : z ∈ {y | φ j y = 1} := interior_subset hm
        simpa [hz] using hv
      · have hn := hφnear ({z}ᶜ) isClosed_singleton.isOpen_compl (by intro y hy; simpa using (fun h : y = z => hz (h ▸ hy)))
        filter_upwards [hn] with j hj
        have hzout : z ∉ tsupport (φ j) := fun h => (hj h) (by simp)
        have hv : φ j z = 0 := image_eq_zero_of_notMem_tsupport hzout
        simpa [hz] using hv
    filter_upwards [hEevent,hFevent] with j he hf
    by_cases hez : z ∈ E <;> by_cases hfz : z ∈ F <;>
      simp [hez,hfz] at he hf ⊢ <;> simp [he,hf]

end Wiener.Necessity
end
