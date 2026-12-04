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

theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_common_enlarged_smooth_boundary_approximation
    {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDc : IsConnected D) (hDb : Bornology.IsBounded D)
    (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ) :
    let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    let K := closure D ×ˢ Icc a (b+δ)
    ∀ f : P → ℝ, Continuous f →
      ∃ (e : PParabolic.Space n × ℝ → ℝ) (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (b+δ)),
        Continuous e ∧ (∀ z : P, e z = f z) ∧
        (∀ x ∈ closure D, ∀ t ∈ Icc b (b+δ), e (x,t) = e (x,b)) ∧
        (∀ j, ∀ z ∈ K, |(F j).toFun z-e z| ≤ 1/((j:ℝ)+1)) ∧
        TendstoUniformlyOn (fun j => (F j).toFun) e atTop K := by
  have _ := hD
  have _ := hDc
  have _ := hδ

  dsimp only
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a (b+δ)
  intro f hf
  have hP : IsClosed P := by
    dsimp [P]
    exact (isClosed_closure.prod isClosed_singleton).union
      (isClosed_frontier.prod isClosed_Icc)
  have hK : IsCompact K := by
    dsimp [K]
    exact hDb.isCompact_closure.prod isCompact_Icc
  obtain ⟨E, hExt⟩ := ContinuousMap.exists_extension
    hP.isClosedEmbedding_subtypeVal (ContinuousMap.mk f hf)
  have hExtEval (z : P) : E z = f z := by
    have h := congrArg (fun g : C(P, ℝ) => g z) hExt
    simpa using h
  let clamp : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (z.1, min z.2 b)
  have hclamp : Continuous clamp :=
    continuous_fst.prodMk (continuous_snd.min continuous_const)
  let e : PParabolic.Space n × ℝ → ℝ := fun z => E (clamp z)
  have heC : Continuous e := E.continuous.comp hclamp
  have heOnP : ∀ z : P, e z = f z := by
    intro z
    have hcz : clamp z = z := by
      rcases z.property with hbottom | hlateral
      · rcases hbottom with ⟨_hx, ht⟩
        have ht' : (z : PParabolic.Space n × ℝ).2 = a := by simpa using ht
        ext <;> simp [clamp, ht', hab.le]
      · rcases hlateral with ⟨_hx, ht⟩
        simp [clamp, min_eq_left ht.2]
    change E (clamp z) = f z
    rw [hcz]
    exact hExtEval z
  have heFrozen : ∀ x ∈ closure D, ∀ t ∈ Icc b (b+δ),
      e (x,t) = e (x,b) := by
    intro x hx t ht
    simp [e, clamp, min_eq_right ht.1]
  obtain ⟨L, hL, hKL, _hLuniv⟩ :=
    exists_compact_between hK isOpen_univ (subset_univ K)
  obtain ⟨χ, hχ, hχc, hχL, _hχ01, hχone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK isOpen_interior hKL
  let e0 : PParabolic.Space n × ℝ → ℝ := fun z => χ z * e z
  have he0C : Continuous e0 := hχ.continuous.mul heC
  have he0c : HasCompactSupport e0 := by
    change HasCompactSupport (χ * e)
    exact hχc.mul_right
  have he0support : tsupport e0 ⊆ interior L :=
    tsupport_mul_subset_left.trans hχL
  have he0K (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : e0 z = e z := by
    have hone := hχone.self_of_nhdsSet z hz
    simp [e0, hone]
  have hApprox (j : ℕ) : ∃ G : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ tsupport G ⊆ L ∧
        ∀ z, |G z - e0 z| ≤ 1/((j:ℝ)+1) := by
    have hε : 0 < 1/((j:ℝ)+1) := by positivity
    obtain ⟨G, hGd, hGc, hGL, hGerr⟩ :=
      PParabolic.Analysis.Internal.exists_smooth_approximation_in_compact he0C he0c hL he0support hε
    exact ⟨G, hGd, hGc, hGL, hGerr⟩
  choose G hG using hApprox
  let F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (b+δ) := fun j =>
    ⟨G j, univ, isOpen_univ, subset_univ _, (hG j).1.contDiffOn⟩
  have hPoint : ∀ j, ∀ z ∈ K, |(F j).toFun z-e z| ≤ 1/((j:ℝ)+1) := by
    intro j z hz
    change |G j z-e z| ≤ 1/((j:ℝ)+1)
    rw [← he0K z hz]
    exact (hG j).2.2.2 z
  have hUniform : TendstoUniformlyOn (fun j => (F j).toFun) e atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨J, hJ⟩ := exists_nat_gt (1/ε)
    refine Filter.eventually_atTop.2 ⟨J, ?_⟩
    intro j hj z hz
    have hj' : 1/ε < (j:ℝ) := lt_of_lt_of_le hJ (by exact_mod_cast hj)
    have hj'' : 1/ε < (j:ℝ)+1 := by linarith
    have hjε : 1/((j:ℝ)+1) < ε :=
      (div_lt_iff₀ (by positivity : 0 < (j:ℝ)+1)).2 (by
        nlinarith [((div_lt_iff₀ hε).mp hj'')])
    have h := hPoint j z hz
    rw [Real.dist_eq]
    change |e z - G j z| < ε
    exact lt_of_le_of_lt (by rw [abs_sub_comm]; exact h) hjε
  exact ⟨e, F, heC, heOnP, heFrozen, hPoint, hUniform⟩

end Wiener.Comparison
