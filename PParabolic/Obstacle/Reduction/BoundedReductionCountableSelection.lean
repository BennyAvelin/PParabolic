/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Reduction.BoundedReduction
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set Filter Wiener Wiener.Comparison
open scoped Topology
namespace Wiener.Comparison

structure _root_.PParabolic.Obstacle.Internal.Comparison.CountableRelativelyCompactBallBasis {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) where
  balls : Set (Set (PParabolic.Space n × ℝ))
  countable_balls : balls.Countable
  every_ball : ∀ B ∈ balls, ∃ z r, B = PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ∧ 0 < r ∧
    IsCompact (closure B) ∧ closure B ⊆ U
  basis_at : ∀ z ∈ U, ∀ r : ℝ, 0 < r → PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ⊆ U →
    ∃ B ∈ balls, z ∈ B ∧ B ⊆ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r

@[expose] def _root_.PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (ψ : PParabolic.Space n × ℝ → ℝ) (a : ℝ) :
    Set (PParabolic.Space n × ℝ → ℝ) :=
  {v | PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)) ∧
    ∀ z ∈ U, 0 ≤ v z ∧ ψ z ≤ v z ∧ v z ≤ a}

@[expose] def _root_.PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (ψ : PParabolic.Space n × ℝ → ℝ) (a : ℝ)
    (z : PParabolic.Space n × ℝ) : ℝ :=
  sInf (Set.range fun v : PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a => v.val z)

@[expose] def _root_.PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn {n : ℕ} (g : PParabolic.Space n × ℝ → ℝ)
    (B : Set (PParabolic.Space n × ℝ)) : ℝ :=
  sInf (Set.range fun z : {z : PParabolic.Space n × ℝ // z ∈ B} => g z)

@[expose] def _root_.PParabolic.Obstacle.Internal.Comparison.sourceOrdinaryLowerRegularization {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (g : PParabolic.Space n × ℝ → ℝ)
    (z : PParabolic.Space n × ℝ) : ℝ :=
  sSup (Set.range fun r : {r : ℝ // 0 < r ∧
      IsCompact (closure (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r)) ∧ closure (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r) ⊆ U} =>
    PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r))

@[expose] def _root_.PParabolic.Obstacle.Internal.Comparison.sourceFiniteSelectionInfimum {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (ψ : PParabolic.Space n × ℝ → ℝ)
    (a : ℝ) (f : ℕ → PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a)
    (N : ℕ) (z : PParabolic.Space n × ℝ) : ℝ :=
  match N with
  | 0 => (f 0).val z
  | N + 1 => min (PParabolic.Obstacle.Internal.Comparison.sourceFiniteSelectionInfimum p U ψ a f N z)
      ((f (N + 1)).val z)

@[expose] def _root_.PParabolic.Obstacle.Internal.Comparison.sourceInfiniteSelectionInfimum {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (ψ : PParabolic.Space n × ℝ → ℝ)
    (a : ℝ) (f : ℕ → PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a)
    (z : PParabolic.Space n × ℝ) : ℝ :=
  sInf (Set.range fun j : ℕ => (f j).val z)

@[expose] noncomputable def _root_.PParabolic.Obstacle.Internal.Comparison.constantSourceBoundedMajorant {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (ψ : PParabolic.Space n × ℝ → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (hψ : ∀ z ∈ U, 0 ≤ ψ z ∧ ψ z ≤ a) :
    PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a := by
  refine ⟨fun _ => a, ?_, ?_⟩
  · exact PParabolic.IsSuperparabolic.const p U hU a
  · intro z hz
    exact ⟨ha, (hψ z hz).2, le_rfl⟩

private theorem source_exists_selection_witness {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (ψ : PParabolic.Space n × ℝ → ℝ) (a : ℝ)
    (B : Set (PParabolic.Space n × ℝ)) (hB : B.Nonempty) (hBU : B ⊆ U)
    (hS : Nonempty (PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a)) (q : ℝ)
    (htrigger : PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn (PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a) B < q) :
    ∃ x : {x : PParabolic.Space n × ℝ // x ∈ B},
      PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a x < q ∧
        ∃ v : PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a, v.val x < q := by
  let : Nonempty {x : PParabolic.Space n × ℝ // x ∈ B} :=
    ⟨⟨Classical.choose hB, Classical.choose_spec hB⟩⟩
  let : Nonempty (PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a) := hS
  have hRlower (x : {x : PParabolic.Space n × ℝ // x ∈ B}) :
      0 ≤ PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a x := by
    apply le_csInf (Set.range_nonempty fun v : PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a => v.val x)
    intro y hy
    obtain ⟨v, rfl⟩ := Set.mem_range.mp hy
    exact (v.property.2 x (hBU x.property)).1
  have hRbelow : BddBelow (Set.range fun x : {x : PParabolic.Space n × ℝ // x ∈ B} =>
      PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a x) := by
    refine ⟨0, ?_⟩
    rintro y ⟨x, rfl⟩
    exact hRlower x
  have hRnonempty := Set.range_nonempty
    (fun x : {x : PParabolic.Space n × ℝ // x ∈ B} => PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a x)
  have htrigger' : sInf (Set.range fun x : {x : PParabolic.Space n × ℝ // x ∈ B} =>
      PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a x) < q := htrigger
  obtain ⟨x, hxrange, hx⟩ := (csInf_lt_iff hRbelow hRnonempty).mp htrigger'
  obtain ⟨x, rfl⟩ := Set.mem_range.mp hxrange
  refine ⟨x, hx, ?_⟩
  have hVbelow : BddBelow (Set.range fun v : PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a => v.val x) := by
    refine ⟨0, ?_⟩
    rintro y ⟨v, rfl⟩
    exact (v.property.2 x (hBU x.property)).1
  have hVnonempty := Set.range_nonempty
    (fun v : PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a => v.val x)
  have hx' : sInf (Set.range fun v : PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a => v.val x) < q := hx
  obtain ⟨y, hy, hyq⟩ := (csInf_lt_iff hVbelow hVnonempty).mp hx'
  obtain ⟨v, rfl⟩ := Set.mem_range.mp hy
  exact ⟨v, hyq⟩

private theorem sourceInfimumOn_bounded {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (g : PParabolic.Space n × ℝ → ℝ) (a : ℝ)
    (B : Set (PParabolic.Space n × ℝ)) (hB : B.Nonempty) (hBU : B ⊆ U)
    (hg : ∀ z ∈ U, 0 ≤ g z ∧ g z ≤ a) :
    0 ≤ PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g B ∧ PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g B ≤ a := by
  rcases hB with ⟨z₀, hz₀⟩
  let : Nonempty {z : PParabolic.Space n × ℝ // z ∈ B} :=
    ⟨⟨z₀, hz₀⟩⟩
  have hbelow : BddBelow
      (Set.range fun z : {z : PParabolic.Space n × ℝ // z ∈ B} => g z) := by
    refine ⟨0, ?_⟩
    rintro y ⟨z, rfl⟩
    exact (hg z (hBU z.property)).1
  have hnonempty := Set.range_nonempty
    (fun z : {z : PParabolic.Space n × ℝ // z ∈ B} => g z)
  have hlower : 0 ≤ PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g B :=
    le_csInf hnonempty (by
      intro y hy
      obtain ⟨z, rfl⟩ := Set.mem_range.mp hy
      exact (hg z (hBU z.property)).1)
  have hcenter : g (⟨z₀, hz₀⟩ : {z : PParabolic.Space n × ℝ // z ∈ B}) ∈
      Set.range (fun z : {z : PParabolic.Space n × ℝ // z ∈ B} => g z) :=
    ⟨(⟨z₀, hz₀⟩ : {z : PParabolic.Space n × ℝ // z ∈ B}), rfl⟩
  have hupper := (csInf_le hbelow hcenter).trans
    (hg z₀ (hBU hz₀)).2
  exact ⟨hlower, hupper⟩

private theorem sourceInfimumOn_antitone {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (g : PParabolic.Space n × ℝ → ℝ)
    (A B : Set (PParabolic.Space n × ℝ)) (hA : A.Nonempty) (hB : B ⊆ U)
    (hAB : A ⊆ B) (hg : ∀ z ∈ U, 0 ≤ g z) :
    PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g B ≤ PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g A := by
  rcases hA with ⟨z₀, hz₀⟩
  let : Nonempty {z : PParabolic.Space n × ℝ // z ∈ A} :=
    ⟨⟨z₀, hz₀⟩⟩
  have hBbelow : BddBelow
      (Set.range fun z : {z : PParabolic.Space n × ℝ // z ∈ B} => g z) := by
    refine ⟨0, ?_⟩
    rintro y ⟨z, rfl⟩
    exact hg z (hB z.property)
  apply le_csInf (Set.range_nonempty
    (fun z : {z : PParabolic.Space n × ℝ // z ∈ A} => g z))
  intro y hy
  obtain ⟨z, rfl⟩ := Set.mem_range.mp hy
  exact csInf_le hBbelow ⟨⟨z.1, hAB z.property⟩, rfl⟩

private theorem sourceOrdinaryLowerRegularization_eq_countable_basis {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (basis : PParabolic.Obstacle.Internal.Comparison.CountableRelativelyCompactBallBasis U)
    (g : PParabolic.Space n × ℝ → ℝ) (a : ℝ)
    (hg : ∀ z ∈ U, 0 ≤ g z ∧ g z ≤ a)
    (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
    PParabolic.Obstacle.Internal.Comparison.sourceOrdinaryLowerRegularization U g z =
      sSup (Set.range fun B : {B : Set (PParabolic.Space n × ℝ) // B ∈ basis.balls ∧ z ∈ B} =>
        PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g B) := by
  let radii := {r : ℝ // 0 < r ∧
    IsCompact (closure (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r)) ∧ closure (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r) ⊆ U}
  let basisAtZ := {B : Set (PParabolic.Space n × ℝ) // B ∈ basis.balls ∧ z ∈ B}
  obtain ⟨K, hK, hzK, hKU⟩ := exists_compact_subset hU hz
  obtain ⟨r₀, hr₀, hr₀K⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small z (isOpen_interior.mem_nhds hzK)
  have hr₀closure : closure (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r₀) ⊆ K :=
    closure_minimal (hr₀K.trans interior_subset) hK.isClosed
  have hr₀compact : IsCompact (closure (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r₀)) :=
    hK.of_isClosed_subset isClosed_closure hr₀closure
  have hr₀U : PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r₀ ⊆ U :=
    (subset_closure.trans hr₀closure).trans hKU
  obtain ⟨B₀, hB₀, hzB₀, _⟩ := basis.basis_at z hz r₀ hr₀ hr₀U
  let : Nonempty basisAtZ := ⟨⟨B₀, hB₀, hzB₀⟩⟩
  let : Nonempty radii := ⟨⟨r₀, hr₀, hr₀compact, hr₀closure.trans hKU⟩⟩
  have hcenteredBound : BddAbove (Set.range fun r : radii =>
      PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r)) := by
    refine ⟨a, ?_⟩
    rintro y ⟨r, rfl⟩
    have hballNonempty : (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r).Nonempty :=
      ⟨z, PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z r.property.1⟩
    have hballU : PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ⊆ U := subset_closure.trans r.property.2.2
    exact (sourceInfimumOn_bounded U g a (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r) hballNonempty
      hballU hg).2
  have hbasisBound : BddAbove (Set.range fun B : basisAtZ =>
      PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g B) := by
    refine ⟨a, ?_⟩
    rintro y ⟨B, rfl⟩
    obtain ⟨c, ρ, hBball, hρ, _hcompact, hclosureU⟩ :=
      basis.every_ball B.1 B.property.1
    have hcB : c ∈ B.1 := by
      rw [hBball]
      exact PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self c hρ
    have hBnonempty : B.1.Nonempty := ⟨c, hcB⟩
    have hBU : B.1 ⊆ U := fun y hy => hclosureU (subset_closure hy)
    exact (sourceInfimumOn_bounded U g a B.1 hBnonempty hBU hg).2
  have hcenteredNonempty := Set.range_nonempty
    (fun r : radii => PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r))
  have hbasisNonempty := Set.range_nonempty
    (fun B : basisAtZ => PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g B)
  have hcenteredLeBasis :
      sSup (Set.range fun r : radii => PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r)) ≤
        sSup (Set.range fun B : basisAtZ => PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g B) := by
    apply csSup_le hcenteredNonempty
    rintro y ⟨r, rfl⟩
    have hballU : PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ⊆ U := subset_closure.trans r.property.2.2
    obtain ⟨B, hB, hzB, hsub⟩ := basis.basis_at z hz r r.property.1 hballU
    obtain ⟨c, ρ, hBball, hρ, _hcompact, hclosureU⟩ := basis.every_ball B hB
    have hcB : c ∈ B := by
      rw [hBball]
      exact PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self c hρ
    have hBnonempty : B.Nonempty := ⟨c, hcB⟩
    have hInf : PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r) ≤ PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g B :=
      sourceInfimumOn_antitone U g B (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r) hBnonempty hballU
        hsub (fun x hx => (hg x hx).1)
    exact hInf.trans (le_csSup hbasisBound ⟨⟨B, hB, hzB⟩, rfl⟩)
  have hBasisLeCentered :
      sSup (Set.range fun B : basisAtZ => PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g B) ≤
        sSup (Set.range fun r : radii => PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r)) := by
    apply csSup_le hbasisNonempty
    rintro y ⟨B, rfl⟩
    obtain ⟨c, ρ, hBball, hρ, _hcompact, hclosureU⟩ :=
      basis.every_ball B.1 B.property.1
    have hzBall : z ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall c ρ := hBball.symm ▸ B.property.2
    obtain ⟨s, hs, hsB⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small z
      ((PParabolic.Analysis.Internal.Comparison.isOpen_spaceTimeBall c ρ).mem_nhds hzBall)
    have hBU : B.1 ⊆ U := fun y hy => hclosureU (subset_closure hy)
    have hsB' : PParabolic.Analysis.Internal.Comparison.spaceTimeBall z s ⊆ B.1 := by
      rw [← hBball] at hsB
      exact hsB
    have hsNonempty : (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z s).Nonempty :=
      ⟨z, PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z hs⟩
    have hsClosure : closure (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z s) ⊆ closure B.1 := closure_mono hsB'
    have hsCompact : IsCompact (closure (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z s)) :=
      _hcompact.of_isClosed_subset isClosed_closure hsClosure
    have hsClosureU : closure (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z s) ⊆ U := hsClosure.trans hclosureU
    have hInf : PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g B ≤ PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z s) :=
      sourceInfimumOn_antitone U g (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z s) B.1 hsNonempty hBU
        hsB' (fun x hx => (hg x hx).1)
    exact hInf.trans (le_csSup hcenteredBound ⟨⟨s, hs, hsCompact, hsClosureU⟩, rfl⟩)
  change sSup (Set.range fun r : radii => PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r)) =
    sSup (Set.range fun B : basisAtZ => PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g B)
  exact le_antisymm hcenteredLeBasis hBasisLeCentered

private theorem exists_countable_relatively_compact_ball_basis {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) :
    Nonempty (PParabolic.Obstacle.Internal.Comparison.CountableRelativelyCompactBallBasis U) := by
  classical
  let allBalls : Set (Set (PParabolic.Space n × ℝ)) :=
    {B | ∃ z r, B = PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r}
  have hallBalls : TopologicalSpace.IsTopologicalBasis allBalls := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · rintro B ⟨z, r, rfl⟩
      exact PParabolic.Analysis.Internal.Comparison.isOpen_spaceTimeBall z r
    · intro z V hz hV
      obtain ⟨r, hr, hsub⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small z (hV.mem_nhds hz)
      exact ⟨PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r, ⟨z, r, rfl⟩, PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z hr, hsub⟩
  obtain ⟨basis, hBasisSub, hBasisCount, hBasis⟩ := hallBalls.exists_countable
  let goodBalls : Set (Set (PParabolic.Space n × ℝ)) :=
    {B | B ∈ basis ∧ ∃ z r, B = PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ∧ 0 < r ∧
      IsCompact (closure B) ∧ closure B ⊆ U}
  have hGoodSub : goodBalls ⊆ basis := fun _ h => h.1
  have hGoodCount : goodBalls.Countable := hBasisCount.mono hGoodSub
  have hEvery : ∀ B ∈ goodBalls,
      ∃ z r, B = PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ∧ 0 < r ∧
        IsCompact (closure B) ∧ closure B ⊆ U := by
    intro B hB
    exact hB.2
  have hAt : ∀ z ∈ U, ∀ r : ℝ, 0 < r → PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ⊆ U →
      ∃ B ∈ goodBalls, z ∈ B ∧ B ⊆ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r := by
    intro z hz r hr hrU
    have hV : IsOpen (U ∩ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r) :=
      hU.inter (PParabolic.Analysis.Internal.Comparison.isOpen_spaceTimeBall z r)
    have hzV : z ∈ U ∩ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r :=
      ⟨hz, PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z hr⟩
    obtain ⟨K, hK, hzK, hKU⟩ := exists_compact_subset hV hzV
    have hInterior : IsOpen (interior K) := isOpen_interior
    obtain ⟨B, hBBasis, hzB, hBInterior⟩ :=
      hBasis.exists_subset_of_mem_open hzK hInterior
    obtain ⟨c, ρ, hBball⟩ := hBasisSub hBBasis
    have hρ : 0 < ρ := by
      rw [hBball] at hzB
      have hmem : Real.sqrt (PParabolic.spatialLength (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2) < ρ := by
        simpa [PParabolic.Analysis.Internal.Comparison.spaceTimeBall] using hzB
      exact lt_of_le_of_lt (Real.sqrt_nonneg _) hmem
    have hBsubsetK : PParabolic.Analysis.Internal.Comparison.spaceTimeBall c ρ ⊆ K := by
      rw [← hBball]
      exact hBInterior.trans interior_subset
    have hclosureB : closure (PParabolic.Analysis.Internal.Comparison.spaceTimeBall c ρ) ⊆ K :=
      closure_minimal hBsubsetK hK.isClosed
    have hcompactB : IsCompact (closure (PParabolic.Analysis.Internal.Comparison.spaceTimeBall c ρ)) :=
      hK.of_isClosed_subset isClosed_closure hclosureB
    have hclosureU : closure (PParabolic.Analysis.Internal.Comparison.spaceTimeBall c ρ) ⊆ U :=
      hclosureB.trans (fun y hy => (hKU hy).1)
    have hBgood : B ∈ goodBalls := by
      refine ⟨hBBasis, c, ρ, hBball, hρ, ?_, ?_⟩
      · simpa [hBball] using hcompactB
      · simpa [hBball] using hclosureU
    refine ⟨B, hBgood, hzB, ?_⟩
    intro y hy
    have hyK : y ∈ K := hBsubsetK (hBball ▸ hy)
    exact (hKU hyK).2
  exact ⟨⟨goodBalls, hGoodCount, hEvery, hAt⟩⟩


theorem _root_.PParabolic.Obstacle.Internal.Comparison.bounded_reduction_countable_selection {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ z ∈ U, 0 ≤ ψ z ∧ ψ z ≤ a) :
    ∃ basis : PParabolic.Obstacle.Internal.Comparison.CountableRelativelyCompactBallBasis U,
      ∃ f : ℕ → PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a,
        f 0 = PParabolic.Obstacle.Internal.Comparison.constantSourceBoundedMajorant p U hU ψ a ha hψ ∧
        (∀ i : {B : Set (PParabolic.Space n × ℝ) // B ∈ basis.balls},
          ∀ q : ℚ,
            PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn (PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a) i.1 < (q : ℝ) →
              ∃ x, x ∈ i.1 ∧ PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a x < (q : ℝ) ∧
                ∃ v : PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a,
                  v.val x < (q : ℝ) ∧ ∃ j : ℕ, f j = v) ∧
        ∃ u : PParabolic.Space n × ℝ → ℝ,
          u = PParabolic.Obstacle.Internal.Comparison.sourceInfiniteSelectionInfimum p U ψ a f ∧
          (∀ B ∈ basis.balls,
            PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn u B =
              PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn (PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a) B) ∧
          (∀ z ∈ U,
            PParabolic.Obstacle.Internal.Comparison.sourceOrdinaryLowerRegularization U u z =
              PParabolic.Obstacle.Internal.Comparison.sourceOrdinaryLowerRegularization U
                (PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a) z) := by
  classical
  obtain ⟨basis⟩ := Wiener.Comparison.exists_countable_relatively_compact_ball_basis U hU
  let S := PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a
  let c : S := PParabolic.Obstacle.Internal.Comparison.constantSourceBoundedMajorant p U hU ψ a ha hψ
  let β := {B : Set (PParabolic.Space n × ℝ) // B ∈ basis.balls}
  let : Countable β := basis.countable_balls.to_subtype
  obtain ⟨enumerate, henumerate⟩ := exists_surjective_nat (Option (β × ℚ))
  have hball_nonempty (i : β) : i.1.Nonempty := by
    obtain ⟨z, r, hball, hr, _hcompact, _hclosure⟩ := basis.every_ball i.1 i.2
    refine ⟨z, ?_⟩
    rw [hball]
    exact PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z hr
  have hball_subset (i : β) : i.1 ⊆ U := by
    obtain ⟨_z, _r, _hball, _hr, _hcompact, hclosure⟩ := basis.every_ball i.1 i.2
    exact fun z hz => hclosure (subset_closure hz)
  have hSnonempty : Nonempty S := ⟨c⟩
  have hPick (i : β) (q : ℚ)
      (htrig : PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn (PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a) i.1 < (q : ℝ)) :
      ∃ x : {x : PParabolic.Space n × ℝ // x ∈ i.1},
        PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a x < (q : ℝ) ∧
          ∃ v : S, v.val x < (q : ℝ) :=
    Wiener.Comparison.source_exists_selection_witness p U ψ a i.1 (hball_nonempty i)
      (hball_subset i) hSnonempty (q : ℝ) htrig
  let choosePair : β × ℚ → S := fun t =>
    if htrig : PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn (PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a) t.1.1 < (t.2 : ℝ) then
      Classical.choose ((Classical.choose_spec (hPick t.1 t.2 htrig)).2)
    else c
  let f : ℕ → S := fun
    | 0 => c
    | k + 1 => match enumerate k with
      | none => c
      | some t => choosePair t
  let u : PParabolic.Space n × ℝ → ℝ := PParabolic.Obstacle.Internal.Comparison.sourceInfiniteSelectionInfimum p U ψ a f
  have hRbounds : ∀ z ∈ U,
      0 ≤ PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a z ∧
        PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a z ≤ a := by
    intro z hz
    have hbelow : BddBelow
        (Set.range fun v : S => v.val z) := by
      refine ⟨0, ?_⟩
      rintro y ⟨v, rfl⟩
      exact (v.property.2 z hz).1
    have hnonempty := Set.range_nonempty (fun v : S => v.val z)
    have hlower := le_csInf hnonempty (by
      intro y hy
      obtain ⟨v, rfl⟩ := Set.mem_range.mp hy
      exact (v.property.2 z hz).1)
    have hconst : c.val z ∈ Set.range (fun v : S => v.val z) := ⟨c, rfl⟩
    have hupper := (csInf_le hbelow hconst).trans (c.property.2 z hz).2.2
    exact ⟨hlower, hupper⟩
  have hfbounds : ∀ j z, z ∈ U → 0 ≤ (f j).val z ∧ (f j).val z ≤ a := by
    intro j z hz
    exact ⟨((f j).property.2 z hz).1, ((f j).property.2 z hz).2.2⟩
  have hUbounds : ∀ z ∈ U, 0 ≤ u z ∧ u z ≤ a := by
    intro z hz
    have hbelow : BddBelow (Set.range fun j : ℕ => (f j).val z) := by
      refine ⟨0, ?_⟩
      rintro y ⟨j, rfl⟩
      exact (hfbounds j z hz).1
    have hnonempty := Set.range_nonempty (fun j : ℕ => (f j).val z)
    have hlower := le_csInf hnonempty (by
      intro y hy
      obtain ⟨j, rfl⟩ := Set.mem_range.mp hy
      exact (hfbounds j z hz).1)
    have hconst : (f 0).val z ∈ Set.range (fun j : ℕ => (f j).val z) := ⟨0, rfl⟩
    have hupper := (csInf_le hbelow hconst).trans (c.property.2 z hz).2.2
    exact ⟨hlower, hupper⟩
  have hRleU (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a z ≤ u z := by
    have hRbelow : BddBelow (Set.range fun v : S => v.val z) := by
      refine ⟨0, ?_⟩
      rintro y ⟨v, rfl⟩
      exact (v.property.2 z hz).1
    apply le_csInf (Set.range_nonempty (fun j : ℕ => (f j).val z))
    intro y hy
    obtain ⟨j, rfl⟩ := Set.mem_range.mp hy
    exact csInf_le hRbelow ⟨f j, rfl⟩
  have htriggerBound (i : β) (q : ℚ)
      (htrig : PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn (PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a) i.1 < (q : ℝ)) :
      PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn u i.1 < (q : ℝ) := by
    let x := Classical.choose (hPick i q htrig)
    have hx := Classical.choose_spec (hPick i q htrig)
    let v := Classical.choose hx.2
    have hv := Classical.choose_spec hx.2
    obtain ⟨k, hk⟩ := henumerate (some (i, q))
    have hselected : choosePair (i, q) = v := by
      simp [choosePair, htrig, v]
    have hfi : f (k + 1) = v := by
      simp [f, hk, hselected]
    have hUbelow : BddBelow (Set.range fun j : ℕ => (f j).val x.1) := by
      refine ⟨0, ?_⟩
      rintro y ⟨j, rfl⟩
      exact ((f j).property.2 x.1 (hball_subset i x.2)).1
    have hle : u x.1 ≤ (f (k + 1)).val x.1 := by
      change sInf (Set.range fun j : ℕ => (f j).val x.1) ≤ (f (k + 1)).val x.1
      exact csInf_le hUbelow ⟨k + 1, rfl⟩
    have hlt : u x.1 < (q : ℝ) := by
      change sInf (Set.range fun j : ℕ => (f j).val x.1) < (q : ℝ)
      rw [hfi] at hle
      exact lt_of_le_of_lt hle hv
    have hBbelow : BddBelow (Set.range fun y : {y : PParabolic.Space n × ℝ // y ∈ i.1} => u y) := by
      refine ⟨0, ?_⟩
      rintro y ⟨y', rfl⟩
      exact (hUbounds y' ((hball_subset i) y'.property)).1
    have hInf := csInf_le hBbelow ⟨x, rfl⟩
    exact lt_of_le_of_lt hInf hlt
  have hInfima (B : Set (PParabolic.Space n × ℝ)) (hB : B ∈ basis.balls) :
      PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn u B = PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn (PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a) B := by
    obtain ⟨cB, rB, hBball, hrB, _hcompact, hclosureB⟩ := basis.every_ball B hB
    have hcB : cB ∈ B := by
      rw [hBball]
      exact PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self cB hrB
    let : Nonempty {x : PParabolic.Space n × ℝ // x ∈ B} := ⟨⟨cB, hcB⟩⟩
    have hBU : B ⊆ U := fun z hz => hclosureB (subset_closure hz)
    have hRlower : BddBelow
        (Set.range fun x : {x : PParabolic.Space n × ℝ // x ∈ B} =>
          PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a x) := by
      refine ⟨0, ?_⟩
      rintro y ⟨x, rfl⟩
      exact (hRbounds x (hBU x.property)).1
    have hUlower : BddBelow
        (Set.range fun x : {x : PParabolic.Space n × ℝ // x ∈ B} => u x) := by
      refine ⟨0, ?_⟩
      rintro y ⟨x, rfl⟩
      exact (hUbounds x (hBU x.property)).1
    have hUrangeNonempty : (Set.range fun x : {x : PParabolic.Space n × ℝ // x ∈ B} => u x).Nonempty :=
      ⟨u (⟨cB, hcB⟩ : {x : PParabolic.Space n × ℝ // x ∈ B}),
        ⟨(⟨cB, hcB⟩ : {x : PParabolic.Space n × ℝ // x ∈ B}), rfl⟩⟩
    apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    · exact hUrangeNonempty
    · intro y hy
      obtain ⟨x, rfl⟩ := Set.mem_range.mp hy
      exact (csInf_le hRlower ⟨x, rfl⟩).trans (hRleU x (hBU x.property))
    · intro w hw
      obtain ⟨q, hqR, hqw⟩ := exists_rat_btwn hw
      have hUq := htriggerBound ⟨B, hB⟩ q hqR
      obtain ⟨y, hy, hyq⟩ := (csInf_lt_iff hUlower hUrangeNonempty).mp hUq
      obtain ⟨x, rfl⟩ := Set.mem_range.mp hy
      exact ⟨u x, ⟨x, rfl⟩, lt_trans hyq hqw⟩
  refine ⟨basis, f, rfl, ?_, ⟨u, rfl, ?_, ?_⟩⟩
  · intro i q htrig
    let x := Classical.choose (hPick i q htrig)
    have hx := Classical.choose_spec (hPick i q htrig)
    let v := Classical.choose hx.2
    have hv := Classical.choose_spec hx.2
    obtain ⟨k, hk⟩ := henumerate (some (i, q))
    have hselected : choosePair (i, q) = v := by
      simp [choosePair, htrig, v]
    have hfi : f (k + 1) = v := by
      simp [f, hk, hselected]
    exact ⟨x.1, x.2, hx.1, v, hv, k + 1, hfi⟩
  · intro B hB
    exact hInfima B hB
  · intro z hz
    have hmaps :
        (fun B : {B : Set (PParabolic.Space n × ℝ) // B ∈ basis.balls ∧ z ∈ B} =>
          PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn u B.1) =
        (fun B => PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn (PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a) B.1) := by
      funext B
      exact hInfima B.1 B.property.1
    rw [Wiener.Comparison.sourceOrdinaryLowerRegularization_eq_countable_basis U hU basis u a hUbounds z hz,
      Wiener.Comparison.sourceOrdinaryLowerRegularization_eq_countable_basis U hU basis
        (PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a) a hRbounds z hz]
    rw [hmaps]


/-- The recursive finite-minimum equation for the first `N + 1` selected
majorants.  The Lean index zero is the source's first majorant `f_1`. -/
private theorem sourceFiniteSelectionInfimum_succ {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (ψ : PParabolic.Space n × ℝ → ℝ)
    (a : ℝ) (f : ℕ → PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a)
    (N : ℕ) (z : PParabolic.Space n × ℝ) :
    PParabolic.Obstacle.Internal.Comparison.sourceFiniteSelectionInfimum p U ψ a f (N + 1) z =
      min (PParabolic.Obstacle.Internal.Comparison.sourceFiniteSelectionInfimum p U ψ a f N z) ((f (N + 1)).val z) := by
  rfl

private theorem sourceFiniteSelectionInfimum_le_entry {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (ψ : PParabolic.Space n × ℝ → ℝ)
    (a : ℝ) (f : ℕ → PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a)
    (N j : ℕ) (hjn : j ≤ N) (z : PParabolic.Space n × ℝ) :
    PParabolic.Obstacle.Internal.Comparison.sourceFiniteSelectionInfimum p U ψ a f N z ≤ (f j).val z := by
  induction N with
  | zero =>
      have hj : j = 0 := Nat.eq_zero_of_le_zero hjn
      subst j
      simp [PParabolic.Obstacle.Internal.Comparison.sourceFiniteSelectionInfimum]
  | succ N ih =>
      by_cases hle : j ≤ N
      · rw [sourceFiniteSelectionInfimum_succ]
        exact (min_le_left _ _).trans (ih hle)
      · have hj : j = N + 1 := by omega
        subst j
        rw [sourceFiniteSelectionInfimum_succ]
        exact min_le_right _ _

private theorem sourceFiniteSelectionInfimum_lower_bound {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (ψ : PParabolic.Space n × ℝ → ℝ)
    (a : ℝ) (f : ℕ → PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a)
    (N : ℕ) (z : PParabolic.Space n × ℝ) (b : ℝ)
    (hb : ∀ j, b ≤ (f j).val z) :
    b ≤ PParabolic.Obstacle.Internal.Comparison.sourceFiniteSelectionInfimum p U ψ a f N z := by
  induction N with
  | zero => simpa [PParabolic.Obstacle.Internal.Comparison.sourceFiniteSelectionInfimum] using hb 0
  | succ N ih =>
      rw [sourceFiniteSelectionInfimum_succ]
      exact le_min ih (hb (N + 1))

/-- The source-indexed sequence of finite minima; term `N + 1` is the
minimum of the first `N + 1` selected majorants, since `f 0` is source `f_1`.
The zero term extends this sequence constantly at its first value. -/
@[expose] def _root_.PParabolic.Obstacle.Internal.Comparison.sourceSelectionFiniteMinimum {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (ψ : PParabolic.Space n × ℝ → ℝ)
    (a : ℝ) (f : ℕ → PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a)
    (N : ℕ) (z : PParabolic.Space n × ℝ) : ℝ :=
  match N with
  | 0 => (f 0).val z
  | N + 1 => PParabolic.Obstacle.Internal.Comparison.sourceFiniteSelectionInfimum p U ψ a f N z

/-- For every `N`, term `N + 1` is the source finite minimum
`min_{1 ≤ j ≤ N} f_j`. The selected-family index is shifted by one: Lean
`f 0` is source `f_1`. -/
private theorem sourceSelectionFiniteMinimum_succ {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (ψ : PParabolic.Space n × ℝ → ℝ)
    (a : ℝ) (f : ℕ → PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a)
    (N : ℕ) (z : PParabolic.Space n × ℝ) :
    PParabolic.Obstacle.Internal.Comparison.sourceSelectionFiniteMinimum p U ψ a f (N + 1) z =
      PParabolic.Obstacle.Internal.Comparison.sourceFiniteSelectionInfimum p U ψ a f N z := by
  rfl

/-- Appending source term `f_{N+2}` updates the finite minimum by one
`min`; the Lean index is one less than the source index. -/
theorem _root_.PParabolic.Obstacle.Internal.Comparison.sourceSelectionFiniteMinimum_add_two {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (ψ : PParabolic.Space n × ℝ → ℝ)
    (a : ℝ) (f : ℕ → PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a)
    (N : ℕ) (z : PParabolic.Space n × ℝ) :
    PParabolic.Obstacle.Internal.Comparison.sourceSelectionFiniteMinimum p U ψ a f (N + 2) z =
      min (PParabolic.Obstacle.Internal.Comparison.sourceSelectionFiniteMinimum p U ψ a f (N + 1) z)
        ((f (N + 1)).val z) := by
  rw [Wiener.Comparison.sourceSelectionFiniteMinimum_succ, Wiener.Comparison.sourceSelectionFiniteMinimum_succ,
    Wiener.Comparison.sourceFiniteSelectionInfimum_succ]

private theorem sourceSelectionFiniteMinimum_le_entry {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (ψ : PParabolic.Space n × ℝ → ℝ)
    (a : ℝ) (f : ℕ → PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a)
    (N j : ℕ) (hjn : j < N) (z : PParabolic.Space n × ℝ) :
    PParabolic.Obstacle.Internal.Comparison.sourceSelectionFiniteMinimum p U ψ a f N z ≤ (f j).val z := by
  cases N with
  | zero => omega
  | succ N =>
      rw [sourceSelectionFiniteMinimum_succ]
      exact sourceFiniteSelectionInfimum_le_entry p U ψ a f N j (by omega) z

/-- Assuming `hψ` bounds the obstacle between zero and `a`, there is a selected
family, its finite minima, and their pointwise limit, with source indexing for
positive terms and a first-value extension at index zero. -/
theorem _root_.PParabolic.Obstacle.Internal.Comparison.bounded_reduction_countable_selection_with_sequence {n : ℕ}
    (_hn : 2 ≤ n) (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ z ∈ U, 0 ≤ ψ z ∧ ψ z ≤ a) :
    ∃ basis : PParabolic.Obstacle.Internal.Comparison.CountableRelativelyCompactBallBasis U,
      ∃ f : ℕ → PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a,
        f 0 = PParabolic.Obstacle.Internal.Comparison.constantSourceBoundedMajorant p U hU ψ a ha hψ ∧
        (∀ i : {B : Set (PParabolic.Space n × ℝ) // B ∈ basis.balls},
          ∀ q : ℚ,
            PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn (PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a) i.1 < (q : ℝ) →
              ∃ x, x ∈ i.1 ∧ PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a x < (q : ℝ) ∧
                ∃ v : PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a,
                  v.val x < (q : ℝ) ∧ ∃ j : ℕ, f j = v) ∧
        ∃ u : PParabolic.Space n × ℝ → ℝ,
          u = PParabolic.Obstacle.Internal.Comparison.sourceInfiniteSelectionInfimum p U ψ a f ∧
          (∀ B ∈ basis.balls,
            PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn u B =
              PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn (PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a) B) ∧
          (∀ z ∈ U,
            PParabolic.Obstacle.Internal.Comparison.sourceOrdinaryLowerRegularization U u z =
              PParabolic.Obstacle.Internal.Comparison.sourceOrdinaryLowerRegularization U
                (PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a) z) ∧
          (∀ z ∈ U, PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a z ≤ u z) ∧
          (∀ z ∈ U,
            Antitone (fun N : ℕ => PParabolic.Obstacle.Internal.Comparison.sourceSelectionFiniteMinimum p U ψ a f N z) ∧
            Tendsto (fun N : ℕ => PParabolic.Obstacle.Internal.Comparison.sourceSelectionFiniteMinimum p U ψ a f N z)
              atTop (𝓝 (u z))) := by
  obtain ⟨basis, f, hf0, htrigger, u, hu, hInfima, hEnvelope⟩ :=
    PParabolic.Obstacle.Internal.Comparison.bounded_reduction_countable_selection _hn p U hU a ha ψ hψ
  refine ⟨basis, f, hf0, htrigger, u, hu, hInfima, hEnvelope, ?_, ?_⟩
  · intro z hz
    have hbelow : BddBelow (Set.range fun j : ℕ => (f j).val z) := by
      refine ⟨0, ?_⟩
      rintro y ⟨j, rfl⟩
      exact (f j).property.2 z hz |>.1
    have hnonempty := Set.range_nonempty (fun j : ℕ => (f j).val z)
    have hu_eq : u z = sInf (Set.range fun j : ℕ => (f j).val z) := by
      rw [hu]
      rfl
    have hRbelow : BddBelow
        (Set.range fun v : PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a => v.val z) := by
      refine ⟨0, ?_⟩
      rintro y ⟨v, rfl⟩
      exact (v.property.2 z hz).1
    rw [hu_eq]
    apply le_csInf hnonempty
    intro y hy
    obtain ⟨j, rfl⟩ := Set.mem_range.mp hy
    exact csInf_le hRbelow ⟨f j, rfl⟩
  · intro z hz
    have hbelow : BddBelow (Set.range fun j : ℕ => (f j).val z) := by
      refine ⟨0, ?_⟩
      rintro y ⟨j, rfl⟩
      exact (f j).property.2 z hz |>.1
    have hnonempty := Set.range_nonempty (fun j : ℕ => (f j).val z)
    have hu_eq : u z = sInf (Set.range fun j : ℕ => (f j).val z) := by
      rw [hu]
      rfl
    have hu_le_entry (j : ℕ) : u z ≤ (f j).val z := by
      rw [hu_eq]
      exact csInf_le hbelow ⟨j, rfl⟩
    constructor
    · intro N M hNM
      induction M with
      | zero =>
          have hN : N = 0 := Nat.eq_zero_of_le_zero hNM
          subst N
          rfl
      | succ M ih =>
          by_cases hNM' : N ≤ M
          · calc
              PParabolic.Obstacle.Internal.Comparison.sourceSelectionFiniteMinimum p U ψ a f (M + 1) z ≤
                  PParabolic.Obstacle.Internal.Comparison.sourceSelectionFiniteMinimum p U ψ a f M z := by
                    cases M with
                    | zero => rfl
                    | succ M =>
                        change PParabolic.Obstacle.Internal.Comparison.sourceFiniteSelectionInfimum p U ψ a f (M + 1) z ≤
                          PParabolic.Obstacle.Internal.Comparison.sourceFiniteSelectionInfimum p U ψ a f M z
                        rw [Wiener.Comparison.sourceFiniteSelectionInfimum_succ]
                        exact min_le_left _ _
              _ ≤ PParabolic.Obstacle.Internal.Comparison.sourceSelectionFiniteMinimum p U ψ a f N z := ih hNM'
          · have hN : N = M + 1 := by omega
            subst N
            rfl
    · apply tendsto_order.2
      constructor
      · intro b hb
        filter_upwards [] with N
        have hlo : u z ≤ PParabolic.Obstacle.Internal.Comparison.sourceSelectionFiniteMinimum p U ψ a f N z := by
          cases N with
          | zero => exact hu_le_entry 0
          | succ N =>
              rw [Wiener.Comparison.sourceSelectionFiniteMinimum_succ]
              exact Wiener.Comparison.sourceFiniteSelectionInfimum_lower_bound p U ψ a f N z
                (u z) hu_le_entry
        exact lt_of_lt_of_le hb hlo
      · intro b hb
        rw [hu_eq] at hb
        obtain ⟨y, hy, hyb⟩ := (csInf_lt_iff hbelow hnonempty).mp hb
        obtain ⟨j, rfl⟩ := Set.mem_range.mp hy
        filter_upwards [eventually_atTop.2 ⟨j + 1, fun N hN =>
          lt_of_le_of_lt
            (Wiener.Comparison.sourceSelectionFiniteMinimum_le_entry p U ψ a f N j (by omega) z) hyb⟩]
          with N hN
        exact hN



end Wiener.Comparison
