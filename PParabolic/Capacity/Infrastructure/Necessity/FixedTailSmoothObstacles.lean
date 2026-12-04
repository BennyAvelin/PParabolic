/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Analysis.Geometry.EuclideanBall
import PParabolic.Analysis.SmoothCompactCutoff
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

theorem _root_.PParabolic.Capacity.Internal.Necessity.exists_fixed_tail_smooth_obstacles {n : ℕ} (N : ℕ)
    (E O L : ℕ → Set (PParabolic.Space n × ℝ)) (a R0 : ℝ) (ha : 0 < a) (hR0 : 0 < R0)
    (hE : ∀ i, N ≤ i → IsCompact (E i))
    (hO : ∀ i, N ≤ i → IsCompact (O i))
    (hL : ∀ i, N ≤ i → IsCompact (L i))
    (hcover : ∀ i, N ≤ i → E i ⊆ interior (O i) ∪ interior (L i))
    (hgeometry : ∀ i, N ≤ i → E i ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ (univ : Set ℝ)) :
    ∃ R : ℝ, R0 < R ∧ ∃ ψ : ℕ → PParabolic.Space n × ℝ → ℝ, ∀ i, N ≤ i →
      ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
      (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧ ∀ z ∈ V, ψ i z = a) ∧
      tsupport (ψ i) ⊆ O i ∪ L i ∧
      tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ (univ : Set ℝ) := by
  classical
  let R : ℝ := 2 * R0 + 1
  have hR : R0 < R := by dsimp [R]; linarith
  have hex (i : ℕ) (hi : N ≤ i) :
      ∃ f : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
        (∀ z, 0 ≤ f z ∧ f z ≤ a) ∧
        (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧ ∀ z ∈ V, f z = a) ∧
        tsupport f ⊆ O i ∪ L i ∧ tsupport f ⊆ PParabolic.euclideanBall R ×ˢ (univ : Set ℝ) := by
    let U := (interior (O i) ∪ interior (L i)) ∩
      (PParabolic.euclideanBall R ×ˢ (univ : Set ℝ))
    have hU : IsOpen U :=
      (isOpen_interior.union isOpen_interior).inter
        ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_univ)
    have hEU : E i ⊆ U := by
      intro z hz
      exact ⟨hcover i hi hz, lt_of_le_of_lt (hgeometry i hi hz).1 hR, mem_univ _⟩
    obtain ⟨χ, hχ, _, hsχ, hbχ, hnχ⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff (hE i hi) hU hEU
    have hs : tsupport (fun z => a * χ z) ⊆ tsupport χ := tsupport_mul_subset_right
    have hOL : tsupport (fun z => a * χ z) ⊆ O i ∪ L i := by
      intro z hz
      rcases (hsχ (hs hz)).1 with hzO | hzL
      · exact Or.inl (interior_subset hzO)
      · exact Or.inr (interior_subset hzL)
    obtain ⟨V, hV, hEV, hVχ⟩ := eventually_nhdsSet_iff_exists.mp hnχ
    refine ⟨fun z => a * χ z, contDiff_const.mul hχ,
      ((hO i hi).union (hL i hi)).of_isClosed_subset isClosed_closure hOL,
      ?_, ⟨V, hV, hEV, ?_⟩, hOL, ?_⟩
    · intro z
      exact ⟨mul_nonneg ha.le (hbχ z).1, by simpa using mul_le_mul_of_nonneg_left (hbχ z).2 ha.le⟩
    · intro z hz
      change a * χ z = a
      rw [hVχ z hz, mul_one]
    · exact fun z hz => (hsχ (hs hz)).2
  choose f hf using hex
  refine ⟨R, hR, fun i => if hi : N ≤ i then f i hi else 0, ?_⟩
  intro i hi
  simpa only [dif_pos hi] using hf i hi
end Wiener.Necessity
