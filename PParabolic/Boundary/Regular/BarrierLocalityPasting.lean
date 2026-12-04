/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.Comparison.PastingTheorem
public import PParabolic.Supersolutions.Majorants
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
namespace Wiener.Comparison
open Set Filter Wiener
open scoped Topology

private theorem pasted_constant_lsc_of_local_lower {n : ℕ}
    (U G : Set (PParabolic.Space n × ℝ)) (hG : IsOpen G)
    (v : PParabolic.Space n × ℝ → EReal) (hv : LowerSemicontinuousOn v G) (c : ℝ)
    (hpatch : ∀ z ∈ U, z ∈ closure G → z ∉ G →
      ∀ᶠ y in 𝓝 z, y ∈ G → (c : EReal) ≤ v y) :
    LowerSemicontinuousOn (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (c : EReal)) v) U := by
  intro z hz
  apply lowerSemicontinuousWithinAt_iff.mpr
  intro a ha
  by_cases hzG : z ∈ G
  · have hGnhds : G ∈ 𝓝 z := hG.mem_nhds hzG
    have hpair : a < (c : EReal) ∧ a < v z := by
      simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzG] using ha
    have hvev := (lowerSemicontinuousWithinAt_iff.mp (hv z hzG)) a hpair.2
    have hvev' : ∀ᶠ y in 𝓝 z, a < v y := by
      simpa only [nhdsWithin_eq_nhds.mpr hGnhds] using hvev
    have hvevU : ∀ᶠ y in 𝓝[U] z, a < v y := hvev'.filter_mono nhdsWithin_le_nhds
    have hGevU : ∀ᶠ y in 𝓝[U] z, y ∈ G :=
      (Filter.eventually_of_mem hGnhds (fun _ hy => hy)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hvevU, hGevU] with y hyv hyG
    simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hyG] using lt_min hpair.1 hyv
  · by_cases hzcl : z ∈ closure G
    · have hsevent : ∀ᶠ y in 𝓝[U] z, y ∈ G → (c : EReal) ≤ v y :=
        (hpatch z hz hzcl hzG).filter_mono nhdsWithin_le_nhds
      have hac : a < (c : EReal) := by simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzG] using ha
      filter_upwards [hsevent] with y hy
      by_cases hyG : y ∈ G
      · simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hyG, min_eq_left (hy hyG), hac]
      · simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hyG] using hac
    · have hOpen : IsOpen (closure G)ᶜ := isClosed_closure.isOpen_compl
      have hnevent : ∀ᶠ y in 𝓝[U] z, y ∉ G :=
        (Filter.eventually_of_mem (hOpen.mem_nhds hzcl)
          (fun y hy => fun hyG => hy (subset_closure hyG))).filter_mono nhdsWithin_le_nhds
      have hac : a < (c : EReal) := by simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzG] using ha
      filter_upwards [hnevent] with y hy
      simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hy] using hac

/-- Assuming `hw` is a barrier family, `hzero` makes `d` positive away from
`ξ₀`, and `hgrowth` bounds every multiple of `d` by a family member, there is
a positive boundary minimum for `d` and the corresponding pasted minima are
superparabolic. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.barrier_locality_pasting_use_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Θ B : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hΘbdd : Bornology.IsBounded Θ)
    (hB : IsOpen B) (ξ₀ : PParabolic.Space n × ℝ) (_hξ : ξ₀ ∈ frontier Θ) (hξB : ξ₀ ∈ B)
    (w : ℕ → PParabolic.Space n × ℝ → EReal) (d : PParabolic.Space n × ℝ → ℝ)
    (hw : PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily p (Θ ∩ B) ξ₀ w)
    (_hwcont : ∀ j, ContinuousOn (w j) (Θ ∩ B))
    (hd : ContinuousOn d (closure (Θ ∩ B)))
    (hzero : ∀ z ∈ closure (Θ ∩ B), 0 ≤ d z ∧ (d z = 0 ↔ z = ξ₀))
    (hgrowth : ∀ k : ℕ, 1 ≤ k → ∃ j : ℕ, ∀ z ∈ Θ ∩ B,
      ((k : ℝ) * d z : EReal) ≤ w j z) :
    let G := Θ ∩ B
    let I := closure G ∩ frontier B
    ∃ m : ℝ, 0 < m ∧
        (I.Nonempty → ∃ z ∈ I, d z = m ∧ ∀ y ∈ I, m ≤ d y) ∧
        (I = ∅ → m = 1) ∧
        ∀ k : ℕ, 1 ≤ k → ∃ j : ℕ,
          (∀ z ∈ G, ((k : ℝ) * d z : EReal) ≤ w j z) ∧
          (∀ z ∈ G, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (((k : ℝ) * m : ℝ) : EReal)) (w j) z =
            min (w j z) (((k : ℝ) * m : ℝ) : EReal)) ∧
          (∀ z ∈ Θ, z ∉ B → PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (((k : ℝ) * m : ℝ) : EReal)) (w j) z =
            (((k : ℝ) * m : ℝ) : EReal)) ∧
          PParabolic.IsSuperparabolic p Θ
            (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (((k : ℝ) * m : ℝ) : EReal)) (w j)) := by
  classical
  dsimp only
  let G : Set (PParabolic.Space n × ℝ) := Θ ∩ B
  let I : Set (PParabolic.Space n × ℝ) := closure G ∩ frontier B
  have hG : IsOpen G := hΘ.inter hB
  have hGU : G ⊆ Θ := inter_subset_left
  have hGc : IsCompact (closure G) :=
    hΘbdd.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono hGU)
  have hIc : IsCompact I := hGc.inter_right isClosed_frontier
  have hξnotI : ξ₀ ∉ I := by
    intro hξI
    have hnot : ξ₀ ∉ B := by
      have hf := hξI.2
      rw [hB.frontier_eq] at hf
      exact hf.2
    exact hnot hξB
  have hpositive (z : PParabolic.Space n × ℝ) (hz : z ∈ I) : 0 < d z := by
    have hn := (hzero z hz.1).1
    have hne : d z ≠ 0 := by
      intro h
      exact hξnotI ((hzero z hz.1).2.mp h ▸ hz)
    exact lt_of_le_of_ne hn (Ne.symm hne)
  have hm : ∃ m : ℝ, 0 < m ∧
      (I.Nonempty → ∃ z ∈ I, d z = m ∧ ∀ y ∈ I, m ≤ d y) ∧
      (I = ∅ → m = 1) ∧ ∀ y ∈ I, m ≤ d y := by
    by_cases hne : I.Nonempty
    · obtain ⟨z,hz,hmin⟩ := hIc.exists_isMinOn hne (hd.mono inter_subset_left)
      refine ⟨d z,hpositive z hz,?_,?_,?_⟩
      · intro _
        exact ⟨z,hz,rfl,fun y hy => hmin hy⟩
      · intro he
        exact (hne.ne_empty he).elim
      · exact fun y hy => hmin hy
    · have he : I = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      refine ⟨1,by norm_num,fun h => (hne h).elim,fun _ => rfl,?_⟩
      simp [he]
  obtain ⟨m,hmpos,hmmin,hmempty,hmI⟩ := hm
  refine ⟨m,hmpos,hmmin,hmempty,?_⟩
  intro k hk
  obtain ⟨j,hj⟩ := hgrowth (2*k) (by omega)
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hbound (z : PParabolic.Space n × ℝ) (hz : z ∈ G) :
      ((k : ℝ) * d z : EReal) ≤ w j z := by
    have hd0 := (hzero z (subset_closure hz)).1
    have hreal : (k : ℝ) * d z ≤ ((2*k : ℕ) : ℝ) * d z := by push_cast; nlinarith
    exact (EReal.coe_le_coe_iff.mpr hreal).trans (hj z hz)
  have hpatch : ∀ z ∈ Θ, z ∈ closure G → z ∉ G →
      ∀ᶠ y in 𝓝 z, y ∈ G → (((k : ℝ) * m : ℝ) : EReal) ≤ w j y := by
    intro z hz hzcl hznot
    have hzB : z ∉ B := by
      intro hzB
      exact hznot ⟨hz,hzB⟩
    have hzclB : z ∈ closure B := (closure_mono inter_subset_right) hzcl
    have hzfront : z ∈ frontier B := by
      rw [hB.frontier_eq]
      exact ⟨hzclB,hzB⟩
    have hzm : m ≤ d z := hmI z ⟨hzcl,hzfront⟩
    have hhalf : m / 2 < d z := by linarith
    have hev : ∀ᶠ y in 𝓝[closure G] z, m / 2 < d y :=
      (hd z hzcl).tendsto.eventually (Ioi_mem_nhds hhalf)
    have hev' : ∀ᶠ y in 𝓝 z, y ∈ closure G → m / 2 < d y :=
      eventually_nhdsWithin_iff.mp hev
    filter_upwards [hev'] with y hy hyG
    have hdy := hy (subset_closure hyG)
    have hreal : (k : ℝ) * m ≤ ((2*k : ℕ) : ℝ) * d y := by
      push_cast
      nlinarith
    exact (EReal.coe_le_coe_iff.mpr hreal).trans (hj y hyG)
  have hconst : PParabolic.IsSuperparabolic p Θ (fun _ => (((k : ℝ) * m : ℝ) : EReal)) :=
    PParabolic.IsSuperparabolic.const p Θ hΘ ((k : ℝ) * m)
  have hlocal : PParabolic.IsSuperparabolic p G (w j) := (hw.1 j).2.1
  have hlsc : LowerSemicontinuousOn
      (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (((k : ℝ) * m : ℝ) : EReal)) (w j)) Θ :=
    Wiener.Comparison.pasted_constant_lsc_of_local_lower Θ G hG (w j) hlocal.1 ((k : ℝ) * m) hpatch
  refine ⟨j,hbound,?_,?_,PParabolic.Dirichlet.Internal.Comparison.pasted_minimum_superparabolic_source hn p hp Θ G hΘ hG hGU _ _ hconst hlocal hlsc⟩
  · intro z hz
    simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hz, min_comm]
  · intro z _hz hzB
    simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzB]

end Wiener.Comparison
end
