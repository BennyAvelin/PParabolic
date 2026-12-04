/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialClosure
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section

namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff

/-- A recursive subsequence of the canonical cutoff potentials, retaining their
source identities and the prescribed shrinking neighborhoods. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_recursive_cutoff_family {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    ∃ (h : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ))
      (U : ℕ → PParabolic.Space n × ℝ → ℝ),
      IsCompact S ∧ S ⊆ PParabolic.Capacity.continuation d ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (h j) ∧ HasCompactSupport (h j) ∧
        tsupport (h j) ⊆ S ∧ d.compactSet ⊆ interior {z | h j z = 1} ∧
        ∀ z, 0 ≤ h j z ∧ h j z ≤ 1) ∧
      (∀ z, Antitone (fun j => h j z)) ∧
      (∀ j, tsupport (h (j+1)) ⊆ interior {z | h j z = 1} ∧
        tsupport (h (j+1)) ⊆ PParabolic.Capacity.continuation d ∩
          Metric.thickening (1 / ((j : ℝ) + 2)) d.compactSet) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → d.compactSet ⊆ O →
        ∀ᶠ j in atTop, tsupport (h j) ⊆ O) ∧
      (∀ j, ContinuousOn (U j) (closure (PParabolic.euclideanBall d.radius) ×ˢ Ici d.bottom) ∧
        PParabolic.IsWeakSupersolution p (PParabolic.Capacity.continuation d) (U j) ∧
        (∀ z ∈ PParabolic.Capacity.continuation d, 0 ≤ U j z ∧ U j z ≤ d.height ∧
          d.height * h j z ≤ U j z) ∧
        PParabolic.IsSuperparabolic p (PParabolic.Capacity.continuation d) (fun z => (U j z : EReal)) ∧
        (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Capacity.continuation d)
            (fun z => d.height * h j z),
          ∀ z ∈ PParabolic.Capacity.continuation d, (U j z : EReal) ≤ v z) ∧
        (∀ z ∈ PParabolic.Capacity.continuation d,
          PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d)
            (fun z => d.height * h j z) z = (U j z : EReal))) ∧
      (∀ j z, z ∈ PParabolic.Capacity.continuation d → U (j+1) z ≤ U j z) ∧
      (∀ j z, z ∈ PParabolic.Capacity.continuation d →
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d) z ≤
          (U j z : EReal)) := by
  classical
  obtain ⟨h,S,U,hS,hSΩ,hh,hanti,hevent,hdata,hmono,_hBal⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_smooth_cutoff_family hn p hp d
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hKΩ : d.compactSet ⊆ Ω := by
    intro z hz
    exact ⟨(d.subset hz).1, (d.subset hz).2.1⟩
  let V : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    Ω ∩ Metric.thickening (1 / ((j : ℝ) + 2)) d.compactSet
  have hVopen (j : ℕ) : IsOpen (V j) := hΩ.inter Metric.isOpen_thickening
  have hKV (j : ℕ) : d.compactSet ⊆ V j := by
    intro z hz
    exact ⟨hKΩ hz, Metric.self_subset_thickening (by positivity) _ hz⟩
  have hnext (j k : ℕ) : ∃ m : ℕ, k < m ∧
      tsupport (h m) ⊆ interior {z | h k z = 1} ∧ tsupport (h m) ⊆ V j := by
    let O := interior {z | h k z = 1} ∩ V j
    have hO : IsOpen O := isOpen_interior.inter (hVopen j)
    have hKO : d.compactSet ⊆ O := fun z hz => ⟨(hh k).2.2.2.1 hz, hKV j hz⟩
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hevent O hO hKO)
    refine ⟨max N (k+1), by omega, ?_, ?_⟩
    · exact (hN _ (le_max_left _ _)).trans inter_subset_left
    · exact (hN _ (le_max_left _ _)).trans inter_subset_right
  let next (j k : ℕ) : ℕ := Nat.find (hnext j k)
  have hnextspec (j k : ℕ) : k < next j k ∧
      tsupport (h (next j k)) ⊆ interior {z | h k z = 1} ∧
      tsupport (h (next j k)) ⊆ V j := Nat.find_spec (hnext j k)
  let σ : ℕ → ℕ := Nat.rec 0 (fun j k => next j k)
  have hσstep (j : ℕ) : σ j < σ (j+1) ∧
      tsupport (h (σ (j+1))) ⊆ interior {z | h (σ j) z = 1} ∧
      tsupport (h (σ (j+1))) ⊆ V j := by
    exact hnextspec j (σ j)
  have hσmono : StrictMono σ := strictMono_nat_of_lt_succ (fun j => (hσstep j).1)
  have hσid (j : ℕ) : j ≤ σ j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => have hs := (hσstep j).1; omega
  have hUanti (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : Antitone (fun j => U j z) :=
    antitone_nat_of_succ_le (fun j => hmono j z hz)
  have hraw (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) z ≤ (U j z : EReal) := by
    have hmaj : (fun y => (U j y : EReal)) ∈
        PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (PParabolic.Capacity.obstacle d) := by
      refine ⟨(hdata j).2.2.2.1, ?_⟩
      intro y hy
      have hcut : PParabolic.Capacity.obstacle d y ≤ d.height * h j y := by
        by_cases hyK : y ∈ d.compactSet
        · have hm := interior_subset ((hh j).2.2.2.1 hyK)
          have hone : h j y = 1 := by simpa only [Set.mem_ofPred_eq] using hm
          simp [PParabolic.Capacity.obstacle,hyK,hone]
        · simp [PParabolic.Capacity.obstacle,hyK]
          exact mul_nonneg d.height_pos.le ((hh j).2.2.2.2 y).1
      exact ⟨EReal.coe_le_coe_iff.mpr ((hdata j).2.2.1 y hy).1,
        EReal.coe_le_coe_iff.mpr (hcut.trans ((hdata j).2.2.1 y hy).2.2)⟩
    exact iInf_le_of_le ⟨_,hmaj⟩ le_rfl
  refine ⟨fun j => h (σ j),S,fun j => U (σ j),hS,hSΩ,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun j => hh (σ j)
  · intro z i j hij
    exact hanti z (hσmono.monotone hij)
  · intro j
    exact ⟨(hσstep j).2.1,(hσstep j).2.2⟩
  · intro O hO hKO
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hevent O hO hKO)
    refine Filter.eventually_atTop.2 ⟨N,?_⟩
    intro j hj
    exact hN (σ j) (le_trans hj (hσid j))
  · intro j
    exact ⟨(hdata (σ j)).1,(hdata (σ j)).2.1,(hdata (σ j)).2.2.1,
      (hdata (σ j)).2.2.2.1,(hdata (σ j)).2.2.2.2.1,
      (hdata (σ j)).2.2.2.2.2.1⟩
  · intro j z hz
    exact hUanti z hz (hσmono.monotone (Nat.le_succ j))
  · intro j z hz
    exact hraw (σ j) z hz

end Wiener.Necessity
end
