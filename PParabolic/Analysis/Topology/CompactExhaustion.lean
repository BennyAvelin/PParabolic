/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Euclidean
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! Diagonal selection for uniform convergence on compact subsets. -/

public section

open Set Filter
open scoped Topology

namespace PParabolic.Analysis

/-- Given a compact exhaustion of U, a diagonal choice makes the companion error tend to zero and gives uniform convergence on every compact subset of U. -/
theorem exists_diagonal_tendstoUniformlyOn_compacts {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    (K : CompactExhaustion {z // z ∈ U})
    (w : ℕ → ℕ → (PParabolic.Space n × ℝ) → ℝ)
    (f : PParabolic.Space n × ℝ → ℝ) (err : ℕ → ℕ → ℝ)
    (herr0 : ∀ j k, 0 ≤ err j k)
    (herr : ∀ j, Tendsto (fun k => err j k) atTop (𝓝 0))
    (hunif : ∀ j, TendstoUniformlyOn (w j) f atTop (Subtype.val '' K j)) :
    ∃ m : ℕ → ℕ,
      Tendsto (fun j => err j (m j)) atTop (𝓝 0) ∧
      ∀ C : Set (PParabolic.Space n × ℝ), IsCompact C → C ⊆ U →
        TendstoUniformlyOn (fun j z => w j (m j) z) f atTop C := by
  classical
  let ε : ℕ → ℝ := fun j => (1 : ℝ) / ((j : ℝ) + 1)
  have hεpos (j : ℕ) : 0 < ε j := by positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0))
  have hUevent (j : ℕ) : ∀ᶠ k in atTop,
      ∀ z ∈ Subtype.val '' K j, dist (f z) (w j k z) < ε j := by
    have hu := hunif j
    rw [Metric.tendstoUniformlyOn_iff] at hu
    exact hu (ε j) (hεpos j)
  have hEevent (j : ℕ) : ∀ᶠ k in atTop, err j k < ε j :=
    (herr j).eventually (isOpen_Iio.mem_nhds (hεpos j))
  let m : ℕ → ℕ := fun j =>
    Classical.choose (Filter.eventually_atTop.1 ((hUevent j).and (hEevent j)))
  have hmU (j : ℕ) : ∀ z ∈ Subtype.val '' K j,
      dist (f z) (w j (m j) z) < ε j :=
    (Classical.choose_spec (Filter.eventually_atTop.1 ((hUevent j).and (hEevent j))))
      (m j) (Nat.le_refl _) |>.1
  have hmE (j : ℕ) : err j (m j) < ε j :=
    (Classical.choose_spec (Filter.eventually_atTop.1 ((hUevent j).and (hEevent j))))
      (m j) (Nat.le_refl _) |>.2
  have herr' : Tendsto (fun j => err j (m j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεlim
      (fun j => herr0 j (m j)) (fun j => le_of_lt (hmE j))
  refine ⟨m, herr', ?_⟩
  intro C hC hCU
  have hCsub : IsCompact ((fun z : C => (⟨z.1, hCU z.2⟩ : {z // z ∈ U})) '' Set.univ) := by
    set_option linter.style.haveILetI false in
    haveI : CompactSpace C := isCompact_iff_compactSpace.mp hC
    exact isCompact_univ.image
      (Continuous.subtype_mk continuous_subtype_val (fun z : C => hCU z.property))
  obtain ⟨j₀, hj₀⟩ := K.exists_superset_of_isCompact hCsub
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hεsmall : ∀ᶠ j in atTop, ε j < δ :=
    hεlim.eventually (isOpen_Iio.mem_nhds hδ)
  filter_upwards [eventually_ge_atTop j₀, hεsmall] with j hj₀j hjε
  intro z hz
  have hzK : (⟨z, hCU hz⟩ : {z // z ∈ U}) ∈ K j := by
    apply K.subset hj₀j
    apply hj₀
    exact ⟨⟨z, hz⟩, Set.mem_univ _, rfl⟩
  have hzImage : z ∈ Subtype.val '' K j := ⟨⟨z, hCU hz⟩, hzK, rfl⟩
  simpa only [dist_comm] using lt_trans (hmU j z hzImage) hjε

end PParabolic.Analysis

end
