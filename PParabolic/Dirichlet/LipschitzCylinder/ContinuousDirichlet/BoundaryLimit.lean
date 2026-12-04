/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
public import PParabolic.Elliptic.PoissonTimeData
public import PParabolic.Dirichlet.LipschitzCylinder.DirichletBarriers.LateralCapData
public import PParabolic.Dirichlet.LipschitzCylinder.DirichletBarriers.BottomBarriers
public import PParabolic.Analysis.SmoothCompactApproximation
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.LocallyUniformLimit
import Mathlib.Topology.TietzeExtension
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.Replacement Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Comparison
private theorem exists_uniform_limit_of_uniform_cauchy
    {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (u : ℕ → α → ℝ) (hu : ∀ j, Continuous (u j))
    (hCauchy : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J, ∀ z : α,
      |u i z-u j z| < ε) :
    ∃ g : C(α, ℝ), TendstoUniformly (fun j z => u j z) (fun z => g z) atTop := by
  let cseq : ℕ → C(α, ℝ) := fun j => ⟨u j, hu j⟩
  have hcseq : CauchySeq cseq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨J, hJ⟩ := hCauchy (ε/2) (by linarith)
    refine ⟨J, ?_⟩
    intro i hi j hj
    rw [ContinuousMap.dist_lt_iff (by linarith : 0 < ε)]
    intro z
    change dist (u i z) (u j z) < ε
    rw [Real.dist_eq]
    exact lt_trans (hJ i hi j hj z) (by linarith)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcseq
  have hUniform : TendstoUniformly (fun j z => cseq j z) g atTop :=
    (ContinuousMap.tendsto_iff_tendstoUniformly).mp hg
  exact ⟨g, hUniform⟩


theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_continuous_uniform_limit_with_boundary_values
    {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDc : IsConnected D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (hab : a < b) :
    let K := closure D ×ˢ Icc a b
    let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    ∀ (f : P → ℝ), Continuous f →
      ∀ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j, ContinuousOn (u j) K) →
      (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
        ∀ z ∈ K, |u i z-u j z| < ε) →
      TendstoUniformly (fun j (z : P) => u j z) f atTop →
      ∃ v : PParabolic.Space n × ℝ → ℝ, ContinuousOn v K ∧
        TendstoUniformlyOn u v atTop K ∧ ∀ z : P, v z = f z := by
  have _ := hD
  have _ := hDc

  dsimp only
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  let P : Set (PParabolic.Space n × ℝ) := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  intro f hf u huC hCauchy hboundary
  change ∃ v : PParabolic.Space n × ℝ → ℝ, ContinuousOn v K ∧
    TendstoUniformlyOn u v atTop K ∧ ∀ z : P, v z = f z
  have hK : IsCompact (closure D ×ˢ Icc a b) :=
    hDb.isCompact_closure.prod isCompact_Icc
  let uK : ℕ → K → ℝ := fun j => K.domRestrict (u j)
  have huK (j : ℕ) : Continuous (uK j) :=
    (continuousOn_iff_continuous_domRestrict).mp (huC j)
  have hCauchyK : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J, ∀ z : K,
      |uK i z-uK j z| < ε := by
    intro ε hε
    obtain ⟨J, hJ⟩ := hCauchy ε hε
    refine ⟨J, ?_⟩
    intro i hi j hj z
    exact hJ i hi j hj z z.property
  obtain ⟨g, hUniform⟩ := @Wiener.Comparison.exists_uniform_limit_of_uniform_cauchy K _
    (isCompact_iff_compactSpace.mp hK) uK huK hCauchyK
  obtain ⟨V, hExt⟩ := ContinuousMap.exists_extension
    hK.isClosed.isClosedEmbedding_subtypeVal g
  let v : PParabolic.Space n × ℝ → ℝ := V
  have hvEq (z : K) : v z = g z := by
    have h := congrArg (fun q : C(K, ℝ) => q z) hExt
    simpa [v] using h
  have hvC : ContinuousOn v K := V.continuous.continuousOn
  have hUniformK : TendstoUniformlyOn u v atTop K := by
    intro ε hε
    filter_upwards [hUniform ε hε] with j hj
    intro z hz
    have h := hj ⟨z, hz⟩
    simpa [uK, hvEq ⟨z, hz⟩] using h
  have hPK (z : P) : (z : PParabolic.Space n × ℝ) ∈ K := by
    change (z : PParabolic.Space n × ℝ) ∈ (closure D ×ˢ Icc a b)
    rcases z.property with hbottom | hlateral
    · rcases hbottom with ⟨hx, ht⟩
      have ht' : (z : PParabolic.Space n × ℝ).2 = a := by simpa using ht
      refine ⟨hx, ?_⟩
      rw [ht']
      exact ⟨le_rfl, hab.le⟩
    · exact ⟨frontier_subset_closure hlateral.1, hlateral.2⟩
  refine ⟨v, hvC, hUniformK, ?_⟩
  intro z
  have h1 : Tendsto (fun j => u j z) atTop (𝓝 (v z)) :=
    hUniformK.tendsto_at (hPK z)
  exact tendsto_nhds_unique h1 (hboundary.tendsto_at z)

end Wiener.Comparison
