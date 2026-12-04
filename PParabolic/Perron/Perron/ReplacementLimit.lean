/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Supersolutions.Comparison.BoundaryMetricMinorants
import PParabolic.Equation.Weak.OpenDomain
import Mathlib.Tactic
import PParabolic.Supersolutions.Properties
import PParabolic.Obstacle.Resolutivity.Perron.BoundedMonotoneSolutionLimit
import PParabolic.Perron.Perron.InfConvolution
import PParabolic.Obstacle.Resolutivity.Dirichlet.ContinuousDirichletBoxUnion
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron

public section
noncomputable section

open Set Filter Topology
open Wiener.Comparison
open Wiener.LocalEnergy.Weak

namespace Wiener.Resolutivity.Perron

/-- The fixed-enlargement Dirichlet solutions and their actual bounded supremum. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Perron.replacement_limit {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (a d : PParabolic.Space n) (s b : ℝ) (had : ∀ i, a i < d i) (hsb : s < b)
    (hQ : closure (PParabolic.Analysis.Comparison.comparisonBox a d s b) ⊆ U) :
    ∃ c : ℝ, b < c ∧ IsCompact (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
      closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) ⊆ U ∧
      ∀ (u : PParabolic.Space n × ℝ → ℝ),
        PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)) →
        (∃ M₀ : ℝ, ∀ z ∈ U, |u z| ≤ M₀) →
        ∃ M : ℝ, 0 ≤ M ∧ (∀ z ∈ U, |u z| ≤ M) ∧
          ∃ hsc : s < c, ∃ hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty,
          ∃ hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c),
            let C : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBox a d s c;
            let P : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBoundary a d s c;
            let g : ℕ → PParabolic.Space n × ℝ → ℝ := fun k z =>
              PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k z;
            (∀ k z, z ∈ P → g k z ≤ u z) ∧
            ∃ hseq : ℕ → PParabolic.Space n × ℝ → ℝ,
              (∀ k, ContinuousOn (hseq k) (closure C) ∧
                PParabolic.IsWeakSolution p C (hseq k) ∧
                ∀ z, z ∈ P → hseq k z = g k z) ∧
              (∀ k v, ContinuousOn v (closure C) → PParabolic.IsWeakSolution p C v →
                (∀ z, z ∈ P → v z = g k z) →
                ∀ z, z ∈ closure C → v z = hseq k z) ∧
              (∀ k z, z ∈ closure C → hseq k z ≤ hseq (k + 1) z) ∧
              (∀ k z, z ∈ C → hseq k z ≤ u z) ∧
              (∀ k z, z ∈ C → |hseq k z| ≤ M) ∧
              (∃ hlim : PParabolic.Space n × ℝ → ℝ,
                PParabolic.IsPParabolic p C hlim ∧
                (∀ z, z ∈ C → hlim z = ⨆ k : ℕ, hseq k z) ∧
                (∀ z, z ∈ C → |hlim z| ≤ M) ∧
                ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ C →
                  TendstoUniformlyOn hseq hlim atTop K) := by
  obtain ⟨c, hbc, hCc, hCU, _, hminorants⟩ :=
    PParabolic.Perron.Internal.Comparison.perron_extended_boundary_minorants p U hU a d s b had hsb hQ
  refine ⟨c, hbc, hCc, hCU, ?_⟩
  intro u hu hb
  obtain ⟨M₀, hM₀⟩ := hb
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hMU : ∀ z ∈ U, |u z| ≤ M := by
    intro z hz
    exact (hM₀ z hz).trans (le_max_left _ _)
  refine ⟨M, hM, hMU, ?_⟩
  obtain ⟨hsc, hne, hlower, hglb, hlip, hboundg, hmono, hle, hlim⟩ :=
    hminorants u hu ⟨M, hMU⟩
  have hPcl : PParabolic.Analysis.Comparison.comparisonBoundary a d s c ⊆ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) := by
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsc]
    intro z hz
    rcases hz with hz | hz
    · exact ⟨hz.1, by
        simpa only [mem_singleton_iff.mp hz.2, mem_Icc] using
          (show s ≤ s ∧ s ≤ c from ⟨le_rfl, hsc.le⟩)⟩
    · exact ⟨frontier_subset_closure hz.1, hz.2⟩
  have hPU : PParabolic.Analysis.Comparison.comparisonBoundary a d s c ⊆ U := fun z hz => hCU (hPcl hz)
  have hglower : ∀ k z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c →
      -M ≤ PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k z := by
    intro k z hz
    apply (hglb k z).2
    rintro _ ⟨y, _, rfl⟩
    have hy := (abs_le.mp (hMU y.val (hPU y.property))).1
    have hnonneg : 0 ≤ (k : ℝ) *
        Real.sqrt (PParabolic.spatialLength (z.1 - y.val.1)^2 + (z.2 - y.val.2)^2) :=
      mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _)
    calc
      -M ≤ u y.val := hy
      _ ≤ u y.val + (k : ℝ) *
          Real.sqrt (PParabolic.spatialLength (z.1 - y.val.1)^2 + (z.2 - y.val.2)^2) :=
        le_add_of_nonneg_right hnonneg
  have hcontinuous (k : ℕ) :
      ContinuousOn (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k)
        (PParabolic.Analysis.Comparison.comparisonBoundary a d s c) :=
    (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_continuous a d s c had hsc hne u hlower k).continuousOn
  have hdataMono : ∀ k z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c →
      PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k z ≤
        PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower (k + 1) z := by
    intro k z hz
    exact hmono z hz (Nat.le_succ k)
  refine ⟨hsc, hne, hlower, ?_⟩
  intro C P g
  let lo : Fin 1 → PParabolic.Space n := fun _ => a
  let hi : Fin 1 → PParabolic.Space n := fun _ => d
  let D : Set (PParabolic.Space n) := ⋃ j : Fin 1, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  let Pdd : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ ({s} : Set ℝ)) ∪ (frontier D ×ˢ Icc s c)
  let Kdd : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc s c
  let Udd : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo s c
  have _hbox : ∀ j : Fin 1, ∀ i, lo j i < hi j i := by
    intro j i
    exact had i
  have _hfaces : ∀ i, Function.Injective (fun q : Fin 1 × Bool =>
      if q.2 then hi q.1 i else lo q.1 i) := by
    intro i q r heq
    rcases q with ⟨j, side⟩
    rcases r with ⟨j', side'⟩
    have hj : j = j' := Subsingleton.elim _ _
    subst j'
    change (if side then d i else a i) = (if side' then d i else a i) at heq
    cases side <;> cases side'
    · rfl
    · exact False.elim ((ne_of_lt (had i)) (by simpa using heq))
    · exact False.elim ((ne_of_gt (had i)) (by simpa using heq))
    · rfl
  have hDspatial : D = PParabolic.Analysis.Comparison.spatialBox a d := by
    ext x
    simp [D, lo, hi, PParabolic.Analysis.Comparison.spatialBox]
  have hCeq : C = Udd := by
    change PParabolic.Analysis.Comparison.comparisonBox a d s c = D ×ˢ Ioo s c
    rw [hDspatial]
    ext z
    rcases z with ⟨x, t⟩
    simp [PParabolic.Analysis.Comparison.comparisonBox, PParabolic.Analysis.Comparison.spatialBox, Set.mem_prod, mem_Ioo]
  have hKeq : Kdd = closure C := by
    change closure D ×ˢ Icc s c = closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)
    rw [hDspatial, PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsc]
  have hPeq : Pdd = P := by
    change (closure D ×ˢ ({s} : Set ℝ)) ∪ (frontier D ×ˢ Icc s c) =
      PParabolic.Analysis.Comparison.comparisonBoundary a d s c
    rw [hDspatial, PParabolic.Analysis.Comparison.comparisonBoundary]
  have hInterface :=
    PParabolic.Obstacle.Internal.Legacy.Resolutivity.Dirichlet.existsUnique_continuous_dirichlet_box_union
      hn p lo hi _hbox _hfaces D (by rfl) s c hsc
  have hDD6 : ∀ f : PParabolic.Space n × ℝ → ℝ, ContinuousOn f Pdd →
      (∃ v : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn v Kdd ∧ PParabolic.IsWeakSolution p Udd v ∧
        (∀ z, z ∈ Pdd → v z = f z) ∧
        ∀ w : PParabolic.Space n × ℝ → ℝ, ContinuousOn w Kdd →
          PParabolic.IsWeakSolution p Udd w →
          (∀ z, z ∈ Pdd → w z = f z) →
          ∀ z, z ∈ Kdd → v z = w z) ∧
      ∀ g' : PParabolic.Space n × ℝ → ℝ, ContinuousOn g' Pdd →
        (∀ z, z ∈ Pdd → f z ≤ g' z) →
        ∀ v w : PParabolic.Space n × ℝ → ℝ,
          (ContinuousOn v Kdd ∧ PParabolic.IsWeakSolution p Udd v ∧
            ∀ z, z ∈ Pdd → v z = f z) →
          (ContinuousOn w Kdd ∧ PParabolic.IsWeakSolution p Udd w ∧
            ∀ z, z ∈ Pdd → w z = g' z) →
          ∀ z, z ∈ Kdd → v z ≤ w z := by
    intro f hf
    let fsub : {z : PParabolic.Space n × ℝ // z ∈ Pdd} → ℝ := fun z => f z.val
    have hfSub : Continuous fsub := by
      change Continuous (Pdd.domRestrict f)
      exact hf.domRestrict
    obtain ⟨uF, huFK, huFU, huFBoundary, huFUnique⟩ := hInterface.1 fsub hfSub
    have hExist : ∃ v : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn v Kdd ∧ PParabolic.IsWeakSolution p Udd v ∧
        (∀ z, z ∈ Pdd → v z = f z) ∧
        ∀ w : PParabolic.Space n × ℝ → ℝ, ContinuousOn w Kdd →
          PParabolic.IsWeakSolution p Udd w →
          (∀ z, z ∈ Pdd → w z = f z) →
          ∀ z, z ∈ Kdd → v z = w z := by
      refine ⟨uF, huFK, huFU, ?_, ?_⟩
      · intro z hz
        exact huFBoundary z hz
      · intro w hwK hwU hwBoundary z hz
        exact (huFUnique w hwK hwU (fun z hz => hwBoundary z hz) z hz).symm
    refine ⟨hExist, ?_⟩
    intro g' hg' hfg v w hv hw
    let gsub : {z : PParabolic.Space n × ℝ // z ∈ Pdd} → ℝ := fun z => g' z.val
    have hgSub : Continuous gsub := by
      change Continuous (Pdd.domRestrict g')
      exact hg'.domRestrict
    have hfgSub : ∀ z : {z : PParabolic.Space n × ℝ // z ∈ Pdd}, fsub z ≤ gsub z :=
      fun z => hfg z.val z.property
    rcases hInterface.2 fsub gsub hfSub hgSub hfgSub with
      ⟨uF', uG', hUF', hUG', hOrder⟩
    let uGData := hInterface.1 gsub hgSub
    rcases uGData with ⟨uG, huGK, huGU, huGBoundary, huGUnique⟩
    have hvBoundary : ∀ z, z ∈ Pdd → v z = f z := hv.2.2
    have hwBoundary : ∀ z, z ∈ Pdd → w z = g' z := hw.2.2
    have huF'Boundary : ∀ z, z ∈ Pdd → uF' z = f z := by
      intro z hz
      exact hUF'.2.2 z hz
    have huG'Boundary : ∀ z, z ∈ Pdd → uG' z = g' z := by
      intro z hz
      exact hUG'.2.2 z hz
    have hvFixed : ∀ z, z ∈ Kdd → v z = uF z := by
      intro z hz
      exact huFUnique v hv.1 hv.2.1 (fun z hz => hvBoundary z hz) z hz
    have huF'Fixed : ∀ z, z ∈ Kdd → uF' z = uF z := by
      intro z hz
      exact huFUnique uF' hUF'.1 hUF'.2.1
        (fun z hz => huF'Boundary z hz) z hz
    have hwFixed : ∀ z, z ∈ Kdd → w z = uG z := by
      intro z hz
      exact huGUnique w hw.1 hw.2.1 (fun z hz => hwBoundary z hz) z hz
    have huG'Fixed : ∀ z, z ∈ Kdd → uG' z = uG z := by
      intro z hz
      exact huGUnique uG' hUG'.1 hUG'.2.1
        (fun z hz => huG'Boundary z hz) z hz
    intro z hz
    calc
      v z = uF' z := (hvFixed z hz).trans (huF'Fixed z hz).symm
      _ ≤ uG' z := hOrder z hz
      _ = w z := (huG'Fixed z hz).trans (hwFixed z hz).symm
  have hgcontinuous : ∀ k, ContinuousOn (g k) P := by
    intro k
    exact hcontinuous k
  have hgdataMono : ∀ k z, z ∈ P → g k z ≤ g (k + 1) z := hdataMono
  have hglower' : ∀ k z, z ∈ P → -M ≤ g k z := hglower
  have hgcontinuousDD : ∀ k, ContinuousOn (g k) Pdd := by
    intro k
    simpa only [hPeq.symm] using hgcontinuous k
  have hgdataMonoDD : ∀ k z, z ∈ Pdd → g k z ≤ g (k + 1) z := by
    intro k z hz
    exact hgdataMono k z (by simpa only [hPeq] using hz)
  have hglowerDD : ∀ k z, z ∈ Pdd → -M ≤ g k z := by
    intro k z hz
    exact hglower' k z (by simpa only [hPeq] using hz)
  have hconst : PParabolic.IsPParabolic p C (fun _ => -M) := PParabolic.Equation.Internal.Comparison.constant_parabolic p C (-M)
  have hsolutions : ∀ k, ∃ v : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v (closure C) ∧ PParabolic.IsWeakSolution p C v ∧
        ∀ z, z ∈ P → v z = g k z := by
    intro k
    obtain ⟨⟨v, hvK, hvU, hvTrace, _⟩, _⟩ := hDD6 (g k) (hgcontinuousDD k)
    exact ⟨v, by simpa only [hKeq] using hvK,
      by simpa only [hCeq] using hvU,
      by simpa only [hPeq] using hvTrace⟩
  choose hseq hhseq using hsolutions
  have hseqDD6 (k : ℕ) :
      ContinuousOn (hseq k) Kdd ∧ PParabolic.IsWeakSolution p Udd (hseq k) ∧
        ∀ z, z ∈ Pdd → hseq k z = g k z := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hKeq.symm] using (hhseq k).1
    · simpa only [hCeq.symm] using (hhseq k).2.1
    · simpa only [hPeq.symm] using (hhseq k).2.2
  have hseqUnique : ∀ k v, ContinuousOn v (closure C) → PParabolic.IsWeakSolution p C v →
      (∀ z, z ∈ P → v z = g k z) →
      ∀ z, z ∈ closure C → v z = hseq k z := by
    intro k v hvC hvW hvtrace z hz
    obtain ⟨v₀, _, _, _, hv₀unique⟩ :=
      (hDD6 (g k) (hgcontinuousDD k)).1
    have hvK : ContinuousOn v Kdd := by simpa only [hKeq.symm] using hvC
    have hvU : PParabolic.IsWeakSolution p Udd v := by simpa only [hCeq.symm] using hvW
    have hvTrace : ∀ z, z ∈ Pdd → v z = g k z := by
      simpa only [hPeq.symm] using hvtrace
    have hzK : z ∈ Kdd := by simpa only [hKeq.symm] using hz
    calc
      v z = v₀ z := (hv₀unique v hvK hvU hvTrace z hzK).symm
      _ = hseq k z := hv₀unique (hseq k) (hseqDD6 k).1 (hseqDD6 k).2.1
        (hseqDD6 k).2.2 z hzK
  have hparabolic (k : ℕ) : PParabolic.IsPParabolic p C (hseq k) := by
    refine ⟨(hhseq k).1.mono ?_, (hhseq k).2.1⟩
    intro z hz
    exact subset_closure hz
  have horder (k : ℕ) : ∀ z, z ∈ closure C → hseq k z ≤ hseq (k + 1) z := by
    intro z hz
    have hzK : z ∈ Kdd := by simpa only [hKeq.symm] using hz
    exact (hDD6 (g k) (hgcontinuousDD k)).2 (g (k + 1))
      (hgcontinuousDD (k + 1)) (hgdataMonoDD k)
      (hseq k) (hseq (k + 1)) (hseqDD6 k) (hseqDD6 (k + 1)) z hzK
  have hbelow (k : ℕ) : ∀ z, z ∈ closure C → -M ≤ hseq k z := by
    intro z hz
    have hzK : z ∈ Kdd := by simpa only [hKeq.symm] using hz
    have hconstDD6 : ContinuousOn (fun _ => -M) Kdd ∧
        PParabolic.IsWeakSolution p Udd (fun _ => -M) ∧
        ∀ z, z ∈ Pdd → (fun _ => -M) z = (fun _ => -M) z := by
      refine ⟨continuousOn_const, ?_, fun _ _ => rfl⟩
      simpa only [hCeq.symm] using hconst.2
    have hcomp := (hDD6 (fun _ => -M) continuousOn_const).2 (g k)
      (hgcontinuousDD k) (hglowerDD k)
      (fun _ => -M) (hseq k) hconstDD6 (hseqDD6 k) z hzK
    exact hcomp
  have hupperOn (k : ℕ) : ∀ z, z ∈ C → hseq k z ≤ u z := by
    intro z hz
    rcases hu with ⟨_, _, _, hcomparison⟩
    have hsolution : PParabolic.IsPParabolic p C (hseq k) := hparabolic k
    have hbd : ∀ y, y ∈ P → ((hseq k y : ℝ) : EReal) ≤ (u y : EReal) := by
      intro y hy
      rw [(hhseq k).2.2 y hy]
      exact EReal.coe_le_coe_iff.mpr (hle k y hy)
    have hcomp := hcomparison a d s c had hsc hCU (hseq k) (hhseq k).1
      hsolution hbd z hz
    exact EReal.coe_le_coe_iff.mp hcomp
  have hbound (k : ℕ) : ∀ z, z ∈ C → |hseq k z| ≤ M := by
    intro z hz
    apply abs_le.mpr
    refine ⟨?_, ?_⟩
    · exact (hbelow k z (subset_closure hz))
    · exact (hupperOn k z hz).trans ((abs_le.mp (hMU z (hCU (subset_closure hz)))).2)
  have hmonoOn : ∀ k z, z ∈ C → hseq k z ≤ hseq (k + 1) z := by
    intro k z hz
    exact horder k z (subset_closure hz)
  have hCopen : IsOpen C := by
    change IsOpen (PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioo s c)
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a d).prod isOpen_Ioo
  obtain ⟨hlim, hlimP, hlimBound, hlimUniform, hlimDirection⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Perron.bounded_monotone_solution_limit hn p C hCopen hseq M hM hparabolic hbound
      (Or.inl hmonoOn)
  have hlim_eq : ∀ z, z ∈ C → hlim z = ⨆ k : ℕ, hseq k z := by
    rcases hlimDirection with ⟨_, hsup⟩ | ⟨hdec, hinf⟩
    · exact hsup
    · intro z hz
      have hconst : ∀ k, hseq k z = hseq 0 z := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
            have hforward := hmonoOn k z hz
            have hbackward := hdec k z hz
            exact (le_antisymm hforward hbackward).symm.trans ih
      have hseqBddAbove : BddAbove (Set.range (fun k => hseq k z)) := by
        refine ⟨hseq 0 z, ?_⟩
        rintro y ⟨k, rfl⟩
        exact le_of_eq (hconst k)
      have hseqBddBelow : BddBelow (Set.range (fun k => hseq k z)) := by
        refine ⟨hseq 0 z, ?_⟩
        rintro y ⟨k, rfl⟩
        exact le_of_eq (hconst k).symm
      have hsup0 : (⨆ k : ℕ, hseq k z) = hseq 0 z := by
        apply le_antisymm
        · exact ciSup_le (fun k => le_of_eq (hconst k))
        · exact le_ciSup hseqBddAbove 0
      have hinf0 : (⨅ k : ℕ, hseq k z) = hseq 0 z := by
        apply le_antisymm
        · exact ciInf_le hseqBddBelow 0
        · exact le_ciInf (fun k => le_of_eq (hconst k).symm)
      exact (hinf z hz).trans (hinf0.trans hsup0.symm)
  exact ⟨hle, hseq, hhseq, hseqUnique, horder, hupperOn, hbound,
    ⟨hlim, hlimP, hlim_eq, hlimBound, hlimUniform⟩⟩

end Wiener.Resolutivity.Perron
end
