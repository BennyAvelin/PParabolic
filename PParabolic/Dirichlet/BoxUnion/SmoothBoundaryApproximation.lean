/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Analysis.Euclidean
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import PParabolic.Analysis.SmoothCompactApproximation
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Wiener.Resolutivity.Dirichlet

/-- Smooth boundary approximation provides two Tietze extensions, a compact buffer, and uniform convergence. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd41_smooth_approximation
    {n : ℕ} (D : Set (PParabolic.Space n)) (_hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ) :
    let P : Set (PParabolic.Space n × ℝ) :=
      (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    let Pδ : Set (PParabolic.Space n × ℝ) :=
      (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a (b + δ))
    let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a (b + δ)
    ∀ f : P → ℝ, Continuous f →
      ∃ (E₀ E₁ : C(PParabolic.Space n × ℝ, ℝ))
        (e : PParabolic.Space n × ℝ → ℝ) (L : Set (PParabolic.Space n × ℝ))
        (F : ℕ → PParabolic.Space n × ℝ → ℝ),
        IsClosed P ∧ IsCompact P ∧ IsCompact K ∧
        (∀ z : P, E₀ z = f z) ∧
        Continuous e ∧ (∀ z : P, e z = f z) ∧
        (∀ x ∈ closure D, ∀ t ∈ Icc a b, e (x, t) = E₀ (x, t)) ∧
        (∀ x ∈ closure D, ∀ t ∈ Icc b (b + δ), e (x, t) = e (x, b)) ∧
        (∀ z ∈ K, E₁ z = e z) ∧
        IsCompact L ∧ K ⊆ interior L ∧ UniformContinuousOn E₁ L ∧
        P ⊆ Pδ ∧ Pδ ⊆ K ∧
        (∀ j, ContDiff ℝ ∞ (F j)) ∧
        (∀ j z, z ∈ K → |F j z - E₁ z| ≤ 1 / ((j : ℝ) + 1)) ∧
        TendstoUniformlyOn F E₁ atTop K := by
  dsimp only
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  let Pδ : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a (b + δ))
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a (b + δ)
  intro f hf
  have hP : IsClosed P := by
    dsimp [P]
    exact (isClosed_closure.prod isClosed_singleton).union
      (isClosed_frontier.prod isClosed_Icc)
  have hK : IsCompact K := by
    dsimp [K]
    exact hDb.isCompact_closure.prod isCompact_Icc
  have hPsubK0 : P ⊆ closure D ×ˢ Icc a b := by
    intro z hz
    rcases hz with hbottom | hlateral
    · rcases hbottom with ⟨hx, ht⟩
      have ht' : (z : PParabolic.Space n × ℝ).2 = a := by simpa using ht
      refine ⟨hx, ?_⟩
      simpa [ht'] using (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
    · rcases hlateral with ⟨hx, ht⟩
      exact ⟨frontier_subset_closure hx, ht⟩
  have hPcompact : IsCompact P :=
    (hDb.isCompact_closure.prod isCompact_Icc).of_isClosed_subset hP hPsubK0
  obtain ⟨E₀, hExt₀⟩ := ContinuousMap.exists_extension
    hP.isClosedEmbedding_subtypeVal (ContinuousMap.mk f hf)
  have hExt₀eval (z : P) : E₀ z = f z := by
    have h := congrArg (fun g : C(P, ℝ) => g z) hExt₀
    simpa using h
  let clamp : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    fun z => (z.1, min z.2 b)
  have hclamp : Continuous clamp :=
    continuous_fst.prodMk (continuous_snd.min continuous_const)
  let e : PParabolic.Space n × ℝ → ℝ := fun z => E₀ (clamp z)
  have heC : Continuous e := E₀.continuous.comp hclamp
  have heP : ∀ z : P, e z = f z := by
    intro z
    have hcz : clamp z = z := by
      rcases z.property with hbottom | hlateral
      · rcases hbottom with ⟨_hx, ht⟩
        have ht' : (z : PParabolic.Space n × ℝ).2 = a := by simpa using ht
        ext <;> simp [clamp, ht', hab.le]
      · rcases hlateral with ⟨_hx, ht⟩
        simp [clamp, min_eq_left ht.2]
    change E₀ (clamp z) = f z
    rw [hcz]
    exact hExt₀eval z
  have heOriginal : ∀ x ∈ closure D, ∀ t ∈ Icc a b, e (x, t) = E₀ (x, t) := by
    intro x hx t ht
    simp [e, clamp, min_eq_left ht.2]
  have heFrozen : ∀ x ∈ closure D, ∀ t ∈ Icc b (b + δ),
      e (x, t) = e (x, b) := by
    intro x hx t ht
    simp [e, clamp, min_eq_right ht.1]
  obtain ⟨E₁, hExt₁⟩ := ContinuousMap.exists_extension
    hK.isClosed.isClosedEmbedding_subtypeVal
    (ContinuousMap.mk (fun z : K => e z) (heC.comp continuous_subtype_val))
  have hExt₁eval (z : K) : E₁ z = e z := by
    have h := congrArg (fun g : C(K, ℝ) => g z) hExt₁
    simpa using h
  obtain ⟨L, hL, hKL, _hLuniv⟩ :=
    exists_compact_between hK isOpen_univ (subset_univ K)
  have hE₁set : ∀ z, z ∈ K → E₁ z = e z := by
    intro z hz
    exact hExt₁eval ⟨z, hz⟩
  have hE₁UC : UniformContinuousOn E₁ L :=
    hL.uniformContinuousOn_of_continuous E₁.continuous.continuousOn
  obtain ⟨χ, hχ, hχc, hχL, _hχ01, hχone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK isOpen_interior hKL
  let E₁fun : PParabolic.Space n × ℝ → ℝ := fun z => E₁ z
  let e₀ : PParabolic.Space n × ℝ → ℝ := χ * E₁fun
  have he₀C : Continuous e₀ := hχ.continuous.mul E₁.continuous
  have he₀c : HasCompactSupport e₀ := by
    change HasCompactSupport (χ * E₁fun)
    exact hχc.mul_right
  have he₀support : tsupport e₀ ⊆ interior L :=
    tsupport_mul_subset_left.trans hχL
  have hApprox (j : ℕ) :
      ∃ G : PParabolic.Space n × ℝ → ℝ,
        ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ tsupport G ⊆ L ∧
          ∀ z, |G z - e₀ z| ≤ 1 / ((j : ℝ) + 1) := by
    have hε : 0 < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨G, hGd, hGc, hGL, hGerr⟩ :=
      PParabolic.Analysis.Internal.exists_smooth_approximation_in_compact he₀C he₀c hL he₀support hε
    exact ⟨G, hGd, hGc, hGL, hGerr⟩
  choose F hF using hApprox
  have hχK (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : χ z = 1 :=
    hχone.self_of_nhdsSet z hz
  have he₀K (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : e₀ z = E₁ z := by
    simp [e₀, E₁fun, hχK z hz]
  have hPoint : ∀ j z, z ∈ K → |F j z - E₁ z| ≤ 1 / ((j : ℝ) + 1) := by
    intro j z hz
    rw [← he₀K z hz]
    exact (hF j).2.2.2 z
  have hUniform : TendstoUniformlyOn F E₁ atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨J, hJ⟩ := exists_nat_gt (1 / ε)
    refine Filter.eventually_atTop.2 ⟨J, ?_⟩
    intro j hj z hz
    have hj' : 1 / ε < (j : ℝ) := lt_of_lt_of_le hJ (by exact_mod_cast hj)
    have hj'' : 1 / ε < (j : ℝ) + 1 := by linarith
    have hjε : 1 / ((j : ℝ) + 1) < ε :=
      (div_lt_iff₀ (by positivity : 0 < (j : ℝ) + 1)).2 (by
        nlinarith [((div_lt_iff₀ hε).mp hj'')])
    rw [Real.dist_eq]
    change |E₁ z - F j z| < ε
    exact lt_of_le_of_lt (by rw [abs_sub_comm]; exact hPoint j z hz) hjε
  have habδ : b ≤ b + δ := by linarith
  have haδ : a ≤ b + δ := le_trans hab.le habδ
  have hPsub : P ⊆ Pδ := by
    intro z hz
    rcases hz with hbottom | hlateral
    · rcases hbottom with ⟨hx, ht⟩
      exact Or.inl ⟨hx, ht⟩
    · rcases hlateral with ⟨hx, ht⟩
      exact Or.inr ⟨hx, ⟨ht.1, le_trans ht.2 habδ⟩⟩
  have hPδK : Pδ ⊆ K := by
    intro z hz
    rcases hz with hbottom | hlateral
    · rcases hbottom with ⟨hx, ht⟩
      have ht' : (z : PParabolic.Space n × ℝ).2 = a := by simpa using ht
      refine ⟨hx, ?_⟩
      simpa [ht'] using (show a ∈ Icc a (b + δ) from ⟨le_rfl, haδ⟩)
    · rcases hlateral with ⟨hx, ht⟩
      exact ⟨frontier_subset_closure hx, ht⟩
  exact ⟨E₀, E₁, e, L, F, hP, hPcompact, hK, hExt₀eval, heC, heP, heOriginal, heFrozen,
    hE₁set, hL, hKL, hE₁UC, hPsub, hPδK,
    (fun j => (hF j).1), hPoint, hUniform⟩

end Wiener.Resolutivity.Dirichlet
