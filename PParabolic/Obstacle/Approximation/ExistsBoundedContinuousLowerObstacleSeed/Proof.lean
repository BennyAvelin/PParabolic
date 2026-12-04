/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Dirichlet.Comparison.LowerObstacleBoundarySeeds
public import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set

namespace PParabolic.Internal.TierE

/-- Proof module for `exists_bounded_continuous_lower_obstacle_seed`. (manuscript,
`full:lower-obstacle-seed`; `full:finite-max-subsolutions`; `ext:eq:weak`). -/
theorem lower_obstacle_seed {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDc : IsConnected D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b : ℝ) (hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hKU : closure D ×ˢ Icc a b ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ) (hh : ContinuousOn h (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), (h z : EReal) ≤ u z)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ v₀ : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v₀ (closure D ×ˢ Icc a b) ∧
      (∃ M : ℝ, ∀ z ∈ closure D ×ˢ Icc a b, |v₀ z| ≤ M) ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v₀ ∧
      (∀ z ∈ closure D ×ˢ Icc a b, (v₀ z : EReal) ≤ u z) ∧
      ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), h z - δ ≤ v₀ z := by
  classical
  let C : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  let P : Set (PParabolic.Space n × ℝ) := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  have hCcompact : IsCompact C := hDb.isCompact_closure.prod isCompact_Icc
  have hPC : P ⊆ C := by
    rintro z (hbot | hlat)
    · obtain ⟨hx, ht⟩ := hbot
      have hta : z.2 = a := Set.mem_singleton_iff.mp ht
      exact ⟨hx, by rw [hta]; exact ⟨le_rfl, hab.le⟩⟩
    · exact ⟨frontier_subset_closure hlat.1, hlat.2⟩
  have hPclosed : IsClosed P :=
    (isClosed_closure.prod isClosed_singleton).union (isClosed_frontier.prod isClosed_Icc)
  have hPcompact : IsCompact P := hCcompact.of_isClosed_subset hPclosed hPC
  obtain ⟨m, hm, hlocal⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_compact_lower_bound_and_boundary_seeds
      hn p hp D hD hDb hDl U hU a b hab hKU u hu h hh hbd δ hδ
  have hlocalSeed (z : P) := hlocal z.1 z.2
  let seed : P → PParabolic.Space n × ℝ → ℝ := fun z => Classical.choose (hlocalSeed z)
  have hseed (z : P) := Classical.choose_spec (hlocalSeed z)
  have hball (z : P) : ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ Metric.ball z.1 r, y ∈ C → h y - δ < seed z y := by
    have hdiff : ContinuousOn (fun y => seed z y - h y + δ) C :=
      ((hseed z).1.sub hh).add continuousOn_const
    have hcenter : 0 < seed z z.1 - h z.1 + δ := by
      linarith [(hseed z).2.2.2.2]
    have hpositive : {y | 0 < seed z y - h y + δ} ∈ nhdsWithin z.1 C :=
      (hdiff z.1 (hPC z.2)).eventually (Ioi_mem_nhds hcenter)
    obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpositive
    obtain ⟨r, hr, hballV⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨r, hr, ?_⟩
    intro y hy hCy
    have hypos := hVsub ⟨hballV hy, hCy⟩
    change 0 < seed z y - h y + δ at hypos
    linarith
  let radius : P → ℝ := fun z => Classical.choose (hball z)
  have hradius (z : P) := Classical.choose_spec (hball z)
  have hcover : P ⊆ ⋃ z : P, Metric.ball z.1 (radius z) := by
    intro y hy
    let z : P := ⟨y, hy⟩
    exact Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (hradius z).1⟩
  obtain ⟨s, hsCover⟩ := hPcompact.elim_finite_subcover
    (fun z : P => Metric.ball z.1 (radius z)) (fun _ => Metric.isOpen_ball) hcover
  have hs : s.Nonempty := by
    by_contra hempty
    obtain ⟨x, hx⟩ := hDc.1
    have hxP : (x, a) ∈ P := Or.inl ⟨subset_closure hx, rfl⟩
    have hxCover := hsCover hxP
    simp [Finset.not_nonempty_iff_eq_empty.mp hempty] at hxCover
  let v₀ : PParabolic.Space n × ℝ → ℝ := fun y => s.sup' hs (fun z => seed z y)
  have hvC : ContinuousOn v₀ C :=
    ContinuousOn.finset_sup'_apply hs (fun z _ => (hseed z).1)
  have hvBound : ∃ M : ℝ, ∀ y ∈ C, |v₀ y| ≤ M := by
    obtain ⟨M, hM⟩ := hCcompact.exists_bound_of_continuousOn hvC
    exact ⟨M, fun y hy => by simpa only [Real.norm_eq_abs] using hM y hy⟩
  have hvWeak : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v₀ :=
    PParabolic.IsWeakSubsolution.Internal.finset_max_on_cylinder
      p s hs hD hab seed (fun z _ => (hseed z).2.2.1)
  have hvBelow : ∀ y ∈ C, (v₀ y : EReal) ≤ u y := by
    intro y hy
    apply Finset.sup'_induction hs (fun z => seed z y)
      (p := fun w : ℝ => (w : EReal) ≤ u y)
    · intro x hx z hz
      change max (x : EReal) (z : EReal) ≤ u y
      exact max_le hx hz
    · intro z _
      exact (hseed z).2.2.2.1 y hy
  refine ⟨v₀, hvC, hvBound, hvWeak, hvBelow, ?_⟩
  intro y hy
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hsCover hy)
  obtain ⟨hzs, hzy⟩ := Set.mem_iUnion.mp hz
  exact le_trans ((hradius z).2 y hzy (hPC hy)).le (Finset.le_sup' (fun i => seed i y) hzs)

end PParabolic.Internal.TierE
