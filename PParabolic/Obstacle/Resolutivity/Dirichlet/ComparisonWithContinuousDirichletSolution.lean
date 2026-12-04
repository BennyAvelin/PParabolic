/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Finite bounds, iterates, solution estimates, limit continuity, and the
resulting comparison inequality. -/
module
import PParabolic.Supersolutions.CompactBounds
public import PParabolic.Dirichlet.Comparison.FiniteUnionComparison
import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SubsolutionPoissonModification
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SmoothSingle
import PParabolic.Obstacle.Capacity.SuperToWeak
import PParabolic.Equation.Weak.RawOpen
import PParabolic.Equation.Weak.WeakTruncation
import PParabolic.Dirichlet.BoxUnion.IntervalUnions
import PParabolic.Obstacle.Resolutivity.Dirichlet.BoxModification
import PParabolic.Obstacle.Resolutivity.Dirichlet.FiniteMaxBoundarySeed
import PParabolic.Obstacle.Resolutivity.Dirichlet.ContinuousDirichletBoxUnion
import PParabolic.Obstacle.Resolutivity.Dirichlet.HomogeneousLocalStability
import PParabolic.Obstacle.Resolutivity.Perron.CommonCompactModulus
import PParabolic.Regularity.Continuity.IntrinsicOscillationContraction
public import PParabolic.Regularity.Continuity.ReciprocalSquareEstimate
import Mathlib.Tactic
public import PParabolic.Obstacle.Reduction.BoundedReduction
import PParabolic.Obstacle.Penalty.ContinuousObstacleSource
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section

open Set Wiener Filter MeasureTheory
open Wiener.LocalEnergy.Weak
open Wiener.Resolutivity.Regularity
open Wiener.Comparison
open scoped Topology

namespace Wiener.Resolutivity.Dirichlet

private theorem dc4_weak_solution_local_cover {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u)
    {ι : Type*} (C : ι → Set (PParabolic.Space n × ℝ))
    (hC : ∀ i, IsOpen (C i)) (hCU : ∀ i, C i ⊆ U)
    (hcover : U ⊆ ⋃ i, C i) (G : ι → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hlocal : ∀ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (C i) u (G i) ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (C i),
        (∫ y in C i, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u (G i) φ y) = 0) :
    PParabolic.IsWeakSolution p U u := by
  classical
  obtain ⟨J, hJm, hJE, _, _⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU u hu
  have hJ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u J :=
    ⟨hJm, fun D hD a b hab hc hs => (hJE D hD a b hab hc hs).1⟩
  refine ⟨hu, J, hJ, ?_⟩
  intro φ
  have hcvr : tsupport φ.val ⊆ ⋃ i, C i := φ.property.2.2.trans hcover
  obtain ⟨s, hs⟩ := φ.property.2.1.elim_finite_subcover C hC hcvr
  let I := {i : ι // i ∈ s}
  let : Fintype I := inferInstanceAs (Fintype {i : ι // i ∈ s})
  obtain ⟨R, _, hR⟩ := φ.property.2.1.isBounded.exists_pos_norm_lt
  let W : I → Set (PParabolic.Space n × ℝ) := fun i => C i.val ∩ Metric.ball 0 R
  have hWcover : tsupport φ.val ⊆ ⋃ i : I, W i := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hs hy)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hyi, by
      rw [Metric.mem_ball, dist_zero_right]
      exact hR y hy⟩
  obtain ⟨χ, hχ, hcχ, hsχ, _hχ0, hχ1⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_joint_finite_smooth_partition φ.property.2.1 W
      (fun i => (hC i.val).inter Metric.isOpen_ball)
      (fun _ => Metric.isBounded_ball.subset inter_subset_right) hWcover
  let ψ : I → PParabolic.Space n × ℝ → ℝ := fun i y => χ i y * φ.val y
  have hψ (i : I) : ContDiff ℝ (⊤ : ℕ∞) (ψ i) :=
    (hχ i).mul φ.property.1
  have hcψ (i : I) : HasCompactSupport (ψ i) := (hcχ i).mul_right
  have hsψ (i : I) : tsupport (ψ i) ⊆ C i.val :=
    tsupport_mul_subset_left.trans ((hsχ i).trans inter_subset_left)
  have hsum : (∑ i, ψ i) = φ.val := by
    funext y
    simp only [Finset.sum_apply, ψ]
    rw [← Finset.sum_mul]
    by_cases hy : y ∈ tsupport φ.val
    · rw [hχ1 y hy, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hJlocal (i : I) :
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (C i.val) u J := by
    refine ⟨hJ.1.mono_measure (Measure.restrict_mono (hCU i.val) le_rfl), ?_⟩
    intro D hD a b hab hc hsD
    exact hJ.2 D hD a b hab hc (hsD.trans (hCU i.val))
  have hEq (i : I) : J =ᵐ[volume.restrict (C i.val)] G i.val := by
    obtain ⟨K, _, _, _, huniq⟩ :=
      PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p (hC i.val) u
        (hlocal i.val).1.localBochnerSobolev
    exact (huniq J (hJlocal i).1 (hJlocal i).2).1.symm.trans
      (huniq (G i.val) (hlocal i.val).1.coherent.1
        (hlocal i.val).1.coherent.2).1
  have hpart (i : I) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i)) volume ∧
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i) y ∂volume) = 0 := by
    let Ψ : PParabolic.Analysis.smoothTestSubmodule (C i.val) := ⟨ψ i, hψ i, hcψ i, hsψ i⟩
    have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i) =ᵐ[volume.restrict (C i.val)]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u (G i.val) (ψ i) := by
      filter_upwards [hEq i] with y hy
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]
    have hi := (hlocal i.val).1.integrable_weakIntegrand (hC i.val) Ψ
    have hiJ : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i))
        (volume.restrict (C i.val)) := hi.congr heq.symm
    have hsupp : Function.support (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i)) ⊆ C i.val := by
      intro y hy
      by_contra hn
      exact hy (PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u J (ψ i)
        (fun hh => hn (hsψ i hh)))
    refine ⟨(integrableOn_iff_integrable_of_support_subset hsupp).mp hiJ, ?_⟩
    have hsign := (hlocal i.val).2 Ψ
    have hlocalEq :
        (∫ y in C i.val, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i) y) =
          ∫ y in C i.val, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u (G i.val) (ψ i) y :=
      integral_congr_ae heq
    have hglobalEq :
        (∫ y in C i.val, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i) y) =
          ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i) y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u J (ψ i)
        (fun hh => hy (hsψ i hh))
    rw [← hglobalEq, hlocalEq]
    exact hsign
  have hglobal : (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J φ.val y) =
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J φ.val y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u J φ.val
      (fun hh => hy (φ.property.2.2 hh))
  rw [hglobal, ← hsum,
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_sum_test p u J ψ (fun i => (hψ i).of_le (by simp)),
    integral_finsetSum _ (fun i _ => (hpart i).1)]
  exact Finset.sum_eq_zero (fun i _ => (hpart i).2)

private theorem dc4_finite_bound {n N : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n) (_hbox : ∀ j i, lo j i < hi j i)
    (_hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (a b : ℝ) (hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (hKU : closure
      ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ)
    (hc : ContinuousOn h
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
      (h z : EReal) ≤ u z) :
    let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
    let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
    let P : Set (PParabolic.Space n × ℝ) :=
      (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    (D = ∅ → K = ∅ ∧ ∀ z ∈ D ×ˢ Ioo a b, (h z : EReal) ≤ u z) ∧
    (D ≠ ∅ → 0 < N ∧ IsCompact K ∧ ∃ M : ℝ,
      (∃ z ∈ K, h z = M) ∧
      (∀ z ∈ K, h z ≤ M) ∧
      PParabolic.IsSuperparabolic p U (fun z => min (u z) (M : EReal)) ∧
      (∀ z, min (u z) (M : EReal) ≤ (M : EReal)) ∧
      (∃ m : ℝ, ∀ z ∈ K, (m : EReal) < min (u z) (M : EReal)) ∧
      (∀ z ∈ P, (h z : EReal) ≤ min (u z) (M : EReal))) := by
  classical
  dsimp only
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  have hDopen : IsOpen D := by
    dsimp only [D]
    exact isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j))
  have hDbdd : Bornology.IsBounded D := by
    dsimp only [D]
    exact Bornology.isBounded_iUnion.mpr (fun j =>
      (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset subset_closure)
  have hclosure : closure (D ×ˢ Ioo a b) = K := by
    dsimp only [K]
    rw [closure_prod_eq, closure_Ioo hab.ne]
  have hKcompact : IsCompact K := by
    dsimp only [K]
    exact hDbdd.isCompact_closure.prod isCompact_Icc
  have hDneK (hDne : D.Nonempty) : K.Nonempty := by
    obtain ⟨x, hx⟩ := hDne
    refine ⟨(x, a), subset_closure hx, ?_⟩
    exact ⟨le_rfl, hab.le⟩
  have hKsubU : K ⊆ U := by
    rw [← hclosure]
    simpa only [D] using hKU
  constructor
  · intro hDempty
    have hKempty : K = ∅ := by simp [K, D, hDempty]
    refine ⟨hKempty, ?_⟩
    intro z hz
    have hfalse : z.1 ∈ (∅ : Set (PParabolic.Space n)) := by
      simpa [D, hDempty] using hz.1
    exact False.elim hfalse
  · intro hDne
    have hN : 0 < N := by
      by_contra hN'
      have hNzero : N = 0 := Nat.eq_zero_of_not_pos hN'
      subst N
      have hDempty : D = ∅ := by simp [D]
      exact hDne hDempty
    have hDne' : D.Nonempty := Set.nonempty_iff_ne_empty.mpr hDne
    have hKsubU' : K ⊆ U := hKsubU
    have hKne' : K.Nonempty := hDneK hDne'
    obtain ⟨M, hattained, hmax, huclip, hclipUpper, hclipLower, hclipIff⟩ :=
      PParabolic.Supersolutions.Internal.Comparison.superparabolic_min_constant_and_compact_bounds p U K u hu hKcompact
        hKsubU' h hc hKne'
    obtain ⟨m, hm⟩ := PParabolic.Supersolutions.Internal.Comparison.superparabolic_compact_strict_lower_bound p U K
      (fun z => min (u z) (M : EReal)) huclip hKcompact hKsubU'
    refine ⟨hN, hKcompact, M, ?_, hmax, huclip, hclipUpper, ⟨m, hm⟩, ?_⟩
    · rcases hattained with ⟨z, hz, hzm⟩
      exact ⟨z, hz, hzm⟩
    · intro z hz
      have hzK : z ∈ K := by
        rcases hz with hz | hz
        · rcases hz with ⟨hx, ht⟩
          have hta : z.2 = a := Set.mem_singleton_iff.mp ht
          exact ⟨hx, by rw [hta]; exact ⟨le_rfl, hab.le⟩⟩
        · exact ⟨frontier_subset_closure hz.1, hz.2⟩
      exact (hclipIff z hzK).mp (hbd z (by simpa [P, D] using hz))

private theorem dc4_single_box_faces {n : ℕ} (lo hi : PParabolic.Space n)
    (hbox : ∀ i, lo i < hi i) :
    ∀ i : Fin n, Function.Injective (fun q : Fin 1 × Bool =>
      if q.2 then (fun _ : Fin 1 => hi) q.1 i else (fun _ => lo) q.1 i) := by
  intro i ⟨j, e⟩ ⟨k, f⟩ he
  have hj : j = 0 := Fin.eq_zero j
  have hk : k = 0 := Fin.eq_zero k
  subst j
  subst k
  cases e <;> cases f <;> simp_all [ne_of_lt (hbox i), ne_of_gt (hbox i)]

private theorem dc4_solution_subsolution {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSolution p U u) :
    PParabolic.IsWeakSubsolution p U u := by
  rcases hu with ⟨hloc, G, hG, heq⟩
  exact ⟨hloc, G, hG, fun φ _ => (heq φ).le⟩

private theorem dc4_solution_supersolution {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSolution p U u) :
    PParabolic.IsWeakSupersolution p U u := by
  rcases hu with ⟨hloc, G, hG, heq⟩
  exact ⟨hloc, G, hG, fun φ _ => (heq φ).symm.le⟩

private abbrev dc2BoundarySeedStatement : Prop :=
  ∀ {n N : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n) (_hbox : ∀ j i, lo j i < hi j i)
    (_hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (a b : ℝ) (_hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (_hKU : closure ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (_hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ)
    (_hh : ContinuousOn h
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b))
    (_hbd : ∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
      (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
      (h z : EReal) ≤ u z)
    (δ : ℝ) (_hδ : 0 < δ),
    let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
    let C : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
    let P : Set (PParabolic.Space n × ℝ) :=
      (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    ∃ v0 : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v0 C ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v0 ∧
      (∀ z ∈ C, (v0 z : EReal) ≤ u z) ∧
      (∀ z ∈ P, h z-δ ≤ v0 z)

private theorem dc4_step {n N : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (_hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n)) (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (a b : ℝ) (hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (hKU : closure (D ×ˢ Ioo a b) ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (M : ℝ) (_hM : 0 ≤ M) (v₀ : PParabolic.Space n × ℝ → ℝ)
    (s : PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b M u v₀
      ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b))) (i : Fin N) :
    ∃ t : PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b M u v₀
        ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)),
      ∃ q : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a b) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) q ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a b, q z = s.value z) ∧
        (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a b, |q z| ≤ M) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b, (q z : EReal) ≤ u z) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioc a b, t.value z = q z) ∧
        (∀ z, z.1 ∉ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) → t.value z = s.value z) ∧
        (∀ z ∈ closure D ×ˢ Icc a b, s.value z ≤ t.value z) := by
  classical
  let E : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  have hDopen : IsOpen D := by
    rw [hDbox]
    exact isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j))
  have hDbounded : Bornology.IsBounded D := by
    rw [hDbox]
    exact Bornology.isBounded_iUnion.mpr (fun j =>
      (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset subset_closure)
  have hEopen : IsOpen E := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo i) (hi i)
  have hEbounded : Bornology.IsBounded E :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo i) (hi i)).isBounded.subset subset_closure
  have hEsub : E ⊆ D := by
    rw [hDbox]
    exact Set.subset_iUnion (fun j : Fin N => PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) i
  have hclosure : closure (D ×ˢ Ioo a b) = K := by
    dsimp [K]
    rw [closure_prod_eq, closure_Ioo hab.ne]
  have hKU' : K ⊆ U := by rw [← hclosure]; exact hKU
  have hEclosure : closure E ⊆ closure D := closure_mono hEsub
  have hPsubsetK : (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b) ⊆ K := by
    rintro z (hbot | hlat)
    · rcases hbot with ⟨hx, ht⟩
      have hta : z.2 = a := Set.mem_singleton_iff.mp ht
      exact ⟨hx, by rw [hta]; exact ⟨le_rfl, hab.le⟩⟩
    · exact ⟨frontier_subset_closure hlat.1, hlat.2⟩
  have hPbox : PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a b =
      (closure E ×ˢ {a}) ∪ (frontier E ×ˢ Icc a b) := by
    rfl
  have hPboxsubset : PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a b ⊆ K := by
    rw [hPbox]
    rintro z (hbot | hlat)
    · rcases hbot with ⟨hx, ht⟩
      have hta : z.2 = a := Set.mem_singleton_iff.mp ht
      exact ⟨hEclosure hx, by rw [hta]; exact ⟨le_rfl, hab.le⟩⟩
    · exact ⟨hEclosure (frontier_subset_closure hlat.1), hlat.2⟩
  let lo1 : Fin 1 → PParabolic.Space n := fun _ => lo i
  let hi1 : Fin 1 → PParabolic.Space n := fun _ => hi i
  have hbox1 : ∀ j k, lo1 j k < hi1 j k := by
    intro j k
    exact hbox i k
  have hfaces1 : ∀ k : Fin n, Function.Injective (fun q : Fin 1 × Bool =>
      if q.2 then hi1 q.1 k else lo1 q.1 k) := by
    intro k
    exact dc4_single_box_faces (lo i) (hi i) (hbox i) k
  have hDbox1 : E = ⋃ j : Fin 1, PParabolic.Analysis.Comparison.spatialBox (lo1 j) (hi1 j) := by
    ext x
    simp [E, lo1, hi1, PParabolic.Analysis.Comparison.spatialBox]
  obtain ⟨q, hqData, _hqUniqueDC3, hmod⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dc3_box_modification _hn p D N lo hi hbox hDbox a b hab
      (lo i) (hi i) ⟨i, rfl, rfl⟩ s.value s.continuous s.subsolution
  rcases hqData with ⟨hqC, hqWeak, hqbd⟩
  obtain ⟨hPvC, hPvWeak, hPvgeOpen, hPvgeTop, hPvfixed⟩ := hmod
  have hQeq : PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b = E ×ˢ Ioo a b := by
    ext z
    simp [PParabolic.Analysis.Comparison.comparisonBox, E, PParabolic.Analysis.Comparison.spatialBox]
  have hQopen : IsOpen (E ×ˢ Ioo a b) := hEopen.prod isOpen_Ioo
  have hQcompactClosure : closure (E ×ˢ Ioo a b) =
      closure E ×ˢ Icc a b := by
    rw [closure_prod_eq, closure_Ioo hab.ne]
  have hclosureQ : closure (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b) =
      closure E ×ˢ Icc a b := by
    rw [hQeq, closure_prod_eq, closure_Ioo hab.ne]
  have hqCfull : ContinuousOn q (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b) :=
    hqC.mono (by
      rw [hQeq]
      rintro z ⟨hx, ht⟩
      exact ⟨subset_closure hx, ht.1.le, ht.2.le⟩)
  have hqPara : PParabolic.IsPParabolic p
      (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b) q := by
    exact ⟨hqCfull, by simpa [hQeq] using hqWeak⟩
  have hqsub : PParabolic.IsWeakSubsolution p (E ×ˢ Ioo a b) q :=
    dc4_solution_subsolution p _ q (by simpa [hQeq] using hqWeak)
  have hqsuper : PParabolic.IsWeakSupersolution p (E ×ˢ Ioo a b) q :=
    dc4_solution_supersolution p _ q (by simpa [hQeq] using hqWeak)
  have hqge : ∀ z ∈ closure E ×ˢ Icc a b, s.value z ≤ q z := by
    have hbdq : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a b, s.value z ≤ q z := by
      intro z hz
      rw [hqbd z hz]
    have hsub : PParabolic.IsWeakSubsolution p (E ×ˢ Ioo a b) s.value :=
      (PParabolic.IsWeakSubsolution.Internal.mono_source (hu := s.subsolution) (by simpa [hQeq] using Set.prod_mono hEsub subset_rfl))
    have hqsuper := dc4_solution_supersolution p _ q hqWeak
    exact PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p E hEopen hEbounded a b hab s.value q
      (s.continuous.mono (Set.prod_mono hEclosure subset_rfl)) hqC hsub hqsuper hbdq
  have hqleu : ∀ z ∈ E ×ˢ Ioo a b, (q z : EReal) ≤ u z := by
    intro z hz
    let c : ℝ := (z.2 + b) / 2
    have hac : a < c := by dsimp [c]; linarith [hz.2.1]
    have hcb : c < b := by dsimp [c]; linarith [hz.2.2]
    have hshortSub : PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a c ⊆
        PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b := by
      intro y hy
      exact ⟨hy.1, hy.2.1, hy.2.2.trans hcb⟩
    have hshortClosed : closure (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a c) ⊆
        closure E ×ˢ Icc a b := by
      have hbase : PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b = E ×ˢ Ioo a b := hQeq
      have hclbase : closure (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b) =
          closure E ×ˢ Icc a b := by rw [hbase, closure_prod_eq, closure_Ioo hab.ne]
      rw [← hclbase]
      exact closure_mono hshortSub
    have hshortK : closure (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a c) ⊆ K := by
      intro y hy
      have hyE := hshortClosed hy
      exact ⟨hEclosure hyE.1, hyE.2⟩
    have hshortKU : closure (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a c) ⊆ U :=
      hshortK.trans hKU'
    have hqCshort : ContinuousOn q (closure (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a c)) :=
      hqC.mono hshortClosed
    have hqParashort : PParabolic.IsPParabolic p
        (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a c) q :=
      PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open p _ _ hshortSub q hqPara
    have hbdshort : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a c,
        (q y : EReal) ≤ u y := by
      intro y hy
      have hqboundary : q y = s.value y := by
        apply hqbd
        rcases hy with hbot | hlat
        · exact Or.inl hbot
        · exact Or.inr ⟨hlat.1, ⟨hlat.2.1, hlat.2.2.trans hcb.le⟩⟩
      have hyK : y ∈ closure D ×ˢ Ico a b := by
        rcases hy with hbot | hlat
        · exact ⟨hEclosure hbot.1, by
            rcases hbot with ⟨_, ht⟩
            have hta : y.2 = a := Set.mem_singleton_iff.mp ht
            rw [hta]
            exact ⟨le_rfl, hab⟩⟩
        · exact ⟨hEclosure (frontier_subset_closure hlat.1),
            ⟨hlat.2.1, lt_of_le_of_lt hlat.2.2 hcb⟩⟩
      rw [hqboundary]
      exact s.below y hyK
    obtain ⟨_, _, _, hcompare⟩ := hu
    have hqleShort := hcompare (lo i) (hi i) a c (hbox i) hac hshortKU q
      hqCshort hqParashort hbdshort
    have hzshort : z ∈ PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a c := by
      simpa [PParabolic.Analysis.Comparison.comparisonBox, E, PParabolic.Analysis.Comparison.spatialBox] using
        (show z ∈ E ×ˢ Ioo a c from ⟨hz.1, hz.2.1, by dsimp [c]; linarith [hz.2.2]⟩)
    exact hqleShort z hzshort
  have hqUpperBd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a b, q z ≤ M := by
    intro z hz
    rw [hqbd z hz]
    exact (abs_le.mp (s.bounded z (hPboxsubset hz))).2
  have hqLowerBd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a b, -M ≤ q z := by
    intro z hz
    rw [hqbd z hz]
    exact (abs_le.mp (s.bounded z (hPboxsubset hz))).1
  have hconst := PParabolic.Equation.Internal.Comparison.constant_parabolic p (E ×ˢ Ioo a b) M
  have hconstNeg := PParabolic.Equation.Internal.Comparison.constant_parabolic p (E ×ˢ Ioo a b) (-M)
  have hconstSuper : PParabolic.IsWeakSupersolution p
      (E ×ˢ Ioo a b) (fun _ => M) :=
    dc4_solution_supersolution p _ _ hconst.2
  have hconstNegSub : PParabolic.IsWeakSubsolution p
      (E ×ˢ Ioo a b) (fun _ => -M) :=
    dc4_solution_subsolution p _ _ hconstNeg.2
  have hqUpper := PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p E hEopen hEbounded a b hab
    q (fun _ => M) hqC continuousOn_const hqsub hconstSuper hqUpperBd
  have hqLower := PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p E hEopen hEbounded a b hab
    (fun _ => -M) q continuousOn_const hqC hconstNegSub hqsuper hqLowerBd
  have hqBound : ∀ z ∈ closure E ×ˢ Icc a b, |q z| ≤ M := by
    intro z hz
    exact abs_le.mpr ⟨hqLower z hz, hqUpper z hz⟩
  let Pv : PParabolic.Space n × ℝ → ℝ := fun z =>
    @ite ℝ (z.1 ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ∧ z.2 ∈ Ioc a b)
      (Classical.propDecidable _) (q z) (s.value z)
  have hPvBound : ∀ z ∈ K, |Pv z| ≤ M := by
    intro z hz
    by_cases hactive : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ∧ z.2 ∈ Ioc a b
    · simp only [Pv, if_pos hactive]
      have hqK : z ∈ closure E ×ˢ Icc a b :=
        ⟨subset_closure (by simpa [E] using hactive.1), hactive.2.1.le, hactive.2.2⟩
      exact abs_le.mpr ⟨le_of_not_gt (fun hlt => not_le_of_gt hlt (hqLower z hqK)),
        hqUpper z hqK⟩
    · simp only [Pv, if_neg hactive]
      exact s.bounded z hz
  have hPvBelow : ∀ z ∈ closure D ×ˢ Ico a b, (Pv z : EReal) ≤ u z := by
    intro z hz
    by_cases hactive : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ∧ z.2 ∈ Ioc a b
    · simp only [Pv, if_pos hactive]
      have hzQ : z ∈ E ×ˢ Ioo a b :=
        ⟨by simpa [E] using hactive.1, hactive.2.1, hz.2.2⟩
      exact hqleu z hzQ
    · simp only [Pv, if_neg hactive]
      exact s.below z hz
  have hPvfixed' : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      Pv z = v₀ z := by
    intro z hz
    exact (hPvfixed z hz).trans (s.fixedBoundary z hz)
  have hPvMono : ∀ z ∈ K, s.value z ≤ Pv z := by
    intro z hz
    by_cases hzOpen : z ∈ D ×ˢ Ioo a b
    · simpa only [Pv] using hPvgeOpen z hzOpen
    · by_cases hzTop : z ∈ D ×ˢ {b}
      · simpa only [Pv] using hPvgeTop z hzTop
      · have hzP : z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b) := by
          rcases hz with ⟨hxcl, ht⟩
          by_cases hxD : z.1 ∈ D
          · by_cases hta : z.2 = a
            · exact Or.inl ⟨hxcl, Set.mem_singleton_iff.mpr hta⟩
            · by_cases htb : z.2 = b
              · exact False.elim (hzTop ⟨hxD, Set.mem_singleton_iff.mpr htb⟩)
              · have hgt : a < z.2 := lt_of_le_of_ne ht.1 (Ne.symm hta)
                have hlt : z.2 < b := lt_of_le_of_ne ht.2 htb
                exact False.elim (hzOpen ⟨hxD, hgt, hlt⟩)
          · right
            rw [hDopen.frontier_eq]
            exact ⟨⟨hxcl, hxD⟩, ht⟩
        have hfix := hPvfixed z hzP
        have hfix' : Pv z = s.value z := by simpa only [Pv] using hfix
        rw [hfix']
  have hPvC' : ContinuousOn Pv K := by simpa only [Pv] using hPvC
  have hPvweak' : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) Pv := by
    simpa only [Pv] using hPvWeak
  let t : PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b M u v₀
      ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)) := {
    value := Pv
    continuous := hPvC'
    subsolution := hPvweak'
    bounded := hPvBound
    below := hPvBelow
    fixedBoundary := hPvfixed'
  }
  refine ⟨t, q, hqC, hqWeak, hqbd, hqBound, hqleu, ?_, ?_, ?_⟩
  · intro z hz
    have hactive : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ∧ z.2 ∈ Ioc a b := hz
    change @ite ℝ _ (Classical.propDecidable _) (q z) (s.value z) = q z
    simp only [if_pos hactive]
  · intro z hz
    have hnot : ¬ (z.1 ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ∧ z.2 ∈ Ioc a b) :=
      fun hzActive => hz hzActive.1
    change @ite ℝ _ (Classical.propDecidable _) (q z) (s.value z) = s.value z
    simp only [if_neg hnot]
  · intro z hz
    exact hPvMono z hz

private theorem dc4_cycle_recursion {n N : ℕ} (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n)
    (D : Set (PParabolic.Space n)) (a b B : ℝ) (u : PParabolic.Space n × ℝ → EReal)
    (v₀ : PParabolic.Space n × ℝ → ℝ) (P : Set (PParabolic.Space n × ℝ))
    (hN : 0 < N)
    (s₀ : PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b B u v₀ P)
    (hs₀ : s₀.value = v₀)
    (hstep : ∀ (s : PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b B u v₀ P) (i : Fin N),
      ∃ t : PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b B u v₀ P,
        ∃ q : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a b) ∧
          PParabolic.IsWeakSolution p
            (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) q ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a b, q z = s.value z) ∧
          (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a b, |q z| ≤ B) ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b, (q z : EReal) ≤ u z) ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioc a b, t.value z = q z) ∧
          (∀ z, z.1 ∉ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) → t.value z = s.value z) ∧
          (∀ z ∈ closure D ×ˢ Icc a b, s.value z ≤ t.value z)) :
    ∃ states : ℕ → PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b B u v₀ P,
      (states 0).value = v₀ ∧
      ∀ k, (∀ z ∈ closure D ×ˢ Icc a b,
          (states k).value z ≤ (states (k + 1)).value z) ∧
        ∃ q : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))) ×ˢ Icc a b) ∧
          PParabolic.IsWeakSolution p
            (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
              (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioo a b) q ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) a b,
            q z = (states k).value z) ∧
          (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))) ×ˢ Icc a b, |q z| ≤ B) ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioo a b,
            (q z : EReal) ≤ u z) ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioc a b,
            (states (k + 1)).value z = q z) ∧
          (∀ z : PParabolic.Space n × ℝ, z.1 ∉ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) →
            (states (k + 1)).value z = (states k).value z) := by
  classical
  let idx : ℕ → Fin N := fun k => ⟨k % N, Nat.mod_lt _ hN⟩
  let step : ∀ (s : PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b B u v₀ P) (i : Fin N),
      ∃ t : PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b B u v₀ P,
        ∃ q : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a b) ∧
          PParabolic.IsWeakSolution p
            (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) q ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a b, q z = s.value z) ∧
          (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a b, |q z| ≤ B) ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b, (q z : EReal) ≤ u z) ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioc a b, t.value z = q z) ∧
          (∀ z, z.1 ∉ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) → t.value z = s.value z) ∧
          (∀ z ∈ closure D ×ˢ Icc a b, s.value z ≤ t.value z) := hstep
  let states : ℕ → PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b B u v₀ P := fun k =>
    Nat.rec s₀ (fun j prev => Classical.choose (step prev (idx j))) k
  have hstates0 : (states 0).value = v₀ := by simpa [states] using hs₀
  have hstatesSucc (k : ℕ) :
      states (k + 1) = Classical.choose (step (states k) (idx k)) := rfl
  refine ⟨states, hstates0, ?_⟩
  intro k
  rcases Classical.choose_spec (step (states k) (idx k)) with
    ⟨q, hqC, hqWeak, hqbd, hqBound, hqleu, hactive, houtside, hmono⟩
  refine ⟨?_, ⟨q, ?_, hqWeak, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    rw [hstatesSucc]
    exact hmono z hz
  · simpa [idx] using hqC
  · simpa [idx] using hqbd
  · simpa [idx] using hqBound
  · simpa [idx] using hqleu
  · intro z hz
    rw [hstatesSucc]
    exact hactive z hz
  · intro z hz
    rw [hstatesSucc]
    exact houtside z hz

/-- The source seed and cyclic replacements give estimates for the clipped
obstacle. -/
private theorem dc4_iterates {n N : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n)) (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (hDne : D.Nonempty) (a b : ℝ) (hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hKU : closure (D ×ˢ Ioo a b) ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ)
    (hc : ContinuousOn h (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      (h z : EReal) ≤ u z)
    (δ : ℝ) (hδ : 0 < δ)

 :
    ∃ M B : ℝ, ∃ hN : 0 < N, ∃ v₀ : PParabolic.Space n × ℝ → ℝ,
      ∃ states : ℕ → PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b B
        (fun z => min (u z) (M : EReal)) v₀
        ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)),
        let uclip : PParabolic.Space n × ℝ → EReal := fun z => min (u z) (M : EReal)
        0 ≤ B ∧ PParabolic.IsSuperparabolic p U uclip ∧
        (∀ z ∈ closure D ×ˢ Icc a b, uclip z ≤ u z) ∧
        ContinuousOn v₀ (closure D ×ˢ Icc a b) ∧
        PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v₀ ∧
        (∀ z ∈ closure D ×ˢ Icc a b, (v₀ z : EReal) ≤ uclip z) ∧
        (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), h z - δ ≤ v₀ z) ∧
        (∀ z ∈ closure D ×ˢ Icc a b, |v₀ z| ≤ B) ∧
        (states 0).value = v₀ ∧
        (∀ k, ContinuousOn (states k).value (closure D ×ˢ Icc a b) ∧
          PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) (states k).value ∧
          (∀ z ∈ closure D ×ˢ Icc a b, |(states k).value z| ≤ B) ∧
          (∀ z ∈ D ×ˢ Ioo a b, ((states k).value z : EReal) ≤ uclip z) ∧
          (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
            (states k).value z = v₀ z) ∧
          ∀ z ∈ closure D ×ˢ Icc a b,
            (states k).value z ≤ (states (k + 1)).value z) ∧
        (∀ k, ∃ q : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))) ×ˢ Icc a b) ∧
          PParabolic.IsWeakSolution p
            (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
              (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioo a b) q ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) a b,
            q z = (states k).value z) ∧
          (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))) ×ˢ Icc a b, |q z| ≤ B) ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioo a b,
            (q z : EReal) ≤ uclip z) ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioc a b,
            (states (k + 1)).value z = q z) ∧
          (∀ z, z.1 ∉ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) →
            (states (k + 1)).value z = (states k).value z)) := by
  classical
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  have hKUUnion : closure ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) ⊆ U := by
    rw [← hDbox]
    exact hKU
  have hcUnion : ContinuousOn h
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b) := by
    simpa [hDbox] using hc
  have hbdUnion : ∀ z ∈
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
      (h z : EReal) ≤ u z := by
    simpa [hDbox] using hbd
  have hDUnionNe : (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ≠ ∅ := by
    rw [← hDbox]
    exact hDne.ne_empty
  have hfb := dc4_finite_bound hn p lo hi hbox hfaces a b hab U hU hKUUnion
    u hu h hcUnion hbdUnion
  obtain ⟨_, hnonempty⟩ := hfb
  obtain ⟨hNfinite, hfiniteRest⟩ := hnonempty hDUnionNe
  obtain ⟨_hKcompactFinite, hexistsM⟩ := hfiniteRest
  obtain ⟨M, hpack⟩ := hexistsM
  rcases hpack with ⟨hattained, hpack⟩
  rcases hpack with ⟨hmax, hpack⟩
  let KUnion : Set (PParabolic.Space n × ℝ) :=
    closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b
  have hDUnionNonempty : (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr hDUnionNe
  have hKUnionNe : KUnion.Nonempty := by
    obtain ⟨x,hx⟩ := hDUnionNonempty
    exact ⟨(x,a), subset_closure hx, ⟨le_rfl,hab.le⟩⟩
  have hSnon : (h '' KUnion).Nonempty := by
    obtain ⟨z,hz⟩ := hKUnionNe
    exact ⟨h z, Set.mem_image_of_mem h hz⟩
  have hSbdd : BddAbove (h '' KUnion) := ⟨M, by
    rintro y ⟨z,hz,rfl⟩
    exact hmax z hz⟩
  obtain ⟨z,hz,hzM⟩ := hattained
  have hMleSup : M ≤ sSup (h '' KUnion) := le_csSup hSbdd ⟨z,hz,hzM⟩
  have hSupLeM : sSup (h '' KUnion) ≤ M := csSup_le hSnon (by
    rintro y ⟨z,hz,rfl⟩
    exact hmax z hz)
  have hMeq : M = sSup (h '' KUnion) := le_antisymm hMleSup hSupLeM
  have hMeqSource : M =
      sSup (h '' (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b)) := by
    simpa [KUnion] using hMeq
  rcases hpack with ⟨huclip, hpack⟩
  rcases hpack with ⟨_hclipUpper, hpack⟩
  rcases hpack with ⟨_hclipLower, hclipbd⟩
  let uclip : PParabolic.Space n × ℝ → EReal := fun z => min (u z) (M : EReal)
  have hclipLE : ∀ z ∈ K, uclip z ≤ u z := by
    intro z _
    exact min_le_left _ _
  have hclipbdD : ∀ z ∈
      (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      (h z : EReal) ≤ uclip z := by
    simpa [hDbox, uclip] using hclipbd
  have huclipAtSourceMaximum : PParabolic.IsSuperparabolic p U
      (fun z : PParabolic.Space n × ℝ => min (u z)
        ((sSup (h '' (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b)) : ℝ) : EReal)) := by
    rw [← hMeqSource]
    exact huclip
  have hclipbdAtSourceMaximum : ∀ z ∈
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
      (h z : EReal) ≤ min (u z)
        (((sSup (h '' (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b)) : ℝ) : EReal)) := by
    simpa only [hMeqSource] using hclipbd
  have huclipAtSourceM : PParabolic.IsSuperparabolic p U uclip := by
    change PParabolic.IsSuperparabolic p U (fun z : PParabolic.Space n × ℝ => min (u z) (M : EReal))
    rw [hMeqSource]
    exact huclipAtSourceMaximum
  have hclipbdAtSourceM : ∀ z ∈
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
      (h z : EReal) ≤ uclip z := by
    simpa [uclip, hMeqSource] using hclipbdAtSourceMaximum
  obtain ⟨v₀, hv₀CUnion, hv₀weakUnion, hv₀belowUnion, hv₀lowerUnion⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.db_dc2_boundary_seed hn p lo hi hbox hfaces
      a b hab U hU hKUUnion uclip huclipAtSourceM h hcUnion
      hclipbdAtSourceM δ hδ
  have hv₀C : ContinuousOn v₀ K := by simpa [K, hDbox] using hv₀CUnion
  have hv₀weak : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v₀ := by
    simpa [hDbox] using hv₀weakUnion
  have hv₀below : ∀ z ∈ K, (v₀ z : EReal) ≤ uclip z := by
    simpa [K, hDbox, uclip, KUnion, hMeqSource] using hv₀belowUnion
  have hv₀lower : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      h z - δ ≤ v₀ z := by
    simpa [hDbox] using hv₀lowerUnion
  have hDbounded : Bornology.IsBounded D := by
    rw [hDbox]
    exact Bornology.isBounded_iUnion.mpr (fun j =>
      (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset subset_closure)
  have hKcompact : IsCompact K := by
    dsimp [K]
    exact hDbounded.isCompact_closure.prod isCompact_Icc
  obtain ⟨B, hBnonneg, hv₀B⟩ := PParabolic.Dirichlet.Internal.Comparison.continuousOn_abs_bound hKcompact v₀ hv₀C
  have hN : 0 < N := hNfinite
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  let vstate : PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b B uclip v₀ P :=
    { value := v₀
      continuous := hv₀C
      subsolution := hv₀weak
      bounded := hv₀B
      below := fun z hz => hv₀below z ⟨hz.1, hz.2.1, hz.2.2.le⟩
      fixedBoundary := fun _ _ => rfl }
  have hstep : ∀ (s : PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b B uclip v₀ P) (i : Fin N),
      ∃ t : PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b B uclip v₀ P,
        ∃ q : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a b) ∧
          PParabolic.IsWeakSolution p
            (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) q ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a b, q z = s.value z) ∧
          (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a b, |q z| ≤ B) ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b, (q z : EReal) ≤ uclip z) ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioc a b, t.value z = q z) ∧
          (∀ z, z.1 ∉ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) → t.value z = s.value z) ∧
          (∀ z ∈ closure D ×ˢ Icc a b, s.value z ≤ t.value z) := by
    intro s i
    obtain ⟨t, q, hqC, hqWeak, hqbd, hqBound, hqleu, hactive, houtside, hmono⟩ :=
      dc4_step hn p lo hi hbox hfaces D hDbox a b hab U hU hKU uclip huclip B hBnonneg
        v₀ s i
    exact ⟨t, q, hqC, hqWeak, hqbd, hqBound, hqleu, hactive, houtside, hmono⟩
  obtain ⟨states, hstates0, hcycle⟩ :=
    dc4_cycle_recursion p lo hi D a b B uclip v₀ P hN vstate rfl hstep
  refine ⟨M, B, hN, v₀, states, hBnonneg, huclip, hclipLE, hv₀C, hv₀weak,
    hv₀below, hv₀lower, hv₀B, hstates0, ?_, ?_⟩
  · intro k
    refine ⟨(states k).continuous, (states k).subsolution, (states k).bounded,
      ?_, (states k).fixedBoundary, ?_⟩
    · intro z hz
      exact (states k).below z
        ⟨subset_closure hz.1, hz.2.1.le, hz.2.2⟩
    · exact (hcycle k).1
  · intro k
    exact (hcycle k).2

/-- The Dirichlet solution with the seed data bounds every iterate and their finite
pointwise supremum. -/
private theorem dc4_solution_bound {n N : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n)) (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (a b : ℝ) (hab : a < b) (U : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → EReal)
    (h : PParabolic.Space n × ℝ → ℝ) (δ : ℝ)
    (M B : ℝ) (hN : 0 < N) (v₀ : PParabolic.Space n × ℝ → ℝ)
    (states : ℕ → PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b B
      (fun z => min (u z) (M : EReal)) v₀
      ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)))
    (hIterates :
        let uclip : PParabolic.Space n × ℝ → EReal := fun z => min (u z) (M : EReal)
        0 ≤ B ∧
        PParabolic.IsSuperparabolic p U uclip ∧
        (∀ z ∈ closure D ×ˢ Icc a b, uclip z ≤ u z) ∧
        ContinuousOn v₀ (closure D ×ˢ Icc a b) ∧
        PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v₀ ∧
        (∀ z ∈ closure D ×ˢ Icc a b, (v₀ z : EReal) ≤ uclip z) ∧
        (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), h z - δ ≤ v₀ z) ∧
        (∀ z ∈ closure D ×ˢ Icc a b, |v₀ z| ≤ B) ∧
        (states 0).value = v₀ ∧
        (∀ k, ContinuousOn (states k).value (closure D ×ˢ Icc a b) ∧
          PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) (states k).value ∧
          (∀ z ∈ closure D ×ˢ Icc a b, |(states k).value z| ≤ B) ∧
          (∀ z ∈ D ×ˢ Ioo a b, ((states k).value z : EReal) ≤ uclip z) ∧
          (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
            (states k).value z = v₀ z) ∧
          ∀ z ∈ closure D ×ˢ Icc a b,
            (states k).value z ≤ (states (k + 1)).value z) ∧
        (∀ k, ∃ q : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))) ×ˢ Icc a b) ∧
          PParabolic.IsWeakSolution p
            (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
              (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioo a b) q ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) a b,
            q z = (states k).value z) ∧
          (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))) ×ˢ Icc a b, |q z| ≤ B) ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioo a b,
            (q z : EReal) ≤ uclip z) ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioc a b,
            (states (k + 1)).value z = q z) ∧
          (∀ z : PParabolic.Space n × ℝ,
            z.1 ∉ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
              (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) →
            (states (k + 1)).value z = (states k).value z)))
    (hDD6 : ∀ {N' : ℕ} (loD hiD : Fin N' → PParabolic.Space n)
      (_hboxes : ∀ j i, loD j i < hiD j i)
      (_hfacesD : ∀ i, Function.Injective (fun q : Fin N' × Bool =>
        if q.2 then hiD q.1 i else loD q.1 i))
      (D' : Set (PParabolic.Space n)) (_hDbox' : D' = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (loD j) (hiD j))
      (s t : ℝ) (_hst : s < t),
      (∀ (datum : {z : PParabolic.Space n × ℝ // z ∈
          (closure D' ×ˢ ({s} : Set ℝ)) ∪ (frontier D' ×ˢ Icc s t)} → ℝ)
        (_hdatum : Continuous datum),
        ∃ q : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn q (closure D' ×ˢ Icc s t) ∧
          PParabolic.IsWeakSolution p (D' ×ˢ Ioo s t) q ∧
          (∀ z (hz : z ∈ (closure D' ×ˢ ({s} : Set ℝ)) ∪
            (frontier D' ×ˢ Icc s t)), q z = datum ⟨z, hz⟩) ∧
          (∀ q', ContinuousOn q' (closure D' ×ˢ Icc s t) →
            PParabolic.IsWeakSolution p (D' ×ˢ Ioo s t) q' →
            (∀ z (hz : z ∈ (closure D' ×ˢ ({s} : Set ℝ)) ∪
              (frontier D' ×ˢ Icc s t)), q' z = datum ⟨z, hz⟩) →
            ∀ z ∈ closure D' ×ˢ Icc s t, q' z = q z)) ∧
      (∀ (f g : {z : PParabolic.Space n × ℝ // z ∈
          (closure D' ×ˢ ({s} : Set ℝ)) ∪ (frontier D' ×ˢ Icc s t)} → ℝ)
        (_hf : Continuous f) (_hg : Continuous g), (∀ z, f z ≤ g z) →
        ∃ uf ug : PParabolic.Space n × ℝ → ℝ,
          (ContinuousOn uf (closure D' ×ˢ Icc s t) ∧
           PParabolic.IsWeakSolution p (D' ×ˢ Ioo s t) uf ∧
           (∀ z (hz : z ∈ (closure D' ×ˢ ({s} : Set ℝ)) ∪
             (frontier D' ×ˢ Icc s t)), uf z = f ⟨z, hz⟩)) ∧
          (ContinuousOn ug (closure D' ×ˢ Icc s t) ∧
           PParabolic.IsWeakSolution p (D' ×ˢ Ioo s t) ug ∧
           (∀ z (hz : z ∈ (closure D' ×ˢ ({s} : Set ℝ)) ∪
             (frontier D' ×ˢ Icc s t)), ug z = g ⟨z, hz⟩)) ∧
          ∀ z ∈ closure D' ×ˢ Icc s t, uf z ≤ ug z)) :
    ∃ H₀ w : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn H₀ (closure D ×ˢ Icc a b) ∧
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) H₀ ∧
      (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), H₀ z = v₀ z) ∧
      (∀ k z, z ∈ closure D ×ˢ Icc a b → (states k).value z ≤ H₀ z) ∧
      (∀ z ∈ closure D ×ˢ Icc a b, v₀ z ≤ H₀ z) ∧
      (∀ z ∈ closure D ×ˢ Icc a b,
        w z = sSup (Set.range fun k => (states k).value z)) ∧
      (∀ z ∈ closure D ×ˢ Icc a b, v₀ z ≤ w z ∧ w z ≤ H₀ z) := by
  classical
  rcases hIterates with
    ⟨_hB, _huclip, _hclipLE, hv₀C, _hv₀weak, _hv₀below, _hv₀lower,
      _hv₀bound, hstates0, hstates, _hstepSolutions⟩
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  let datum : {z : PParabolic.Space n × ℝ // z ∈ P} → ℝ := fun z => v₀ z.1
  have hPsubset : P ⊆ closure D ×ˢ Icc a b := by
    rintro z (hbot | hlat)
    · rcases hbot with ⟨hx, ht⟩
      have hta : z.2 = a := Set.mem_singleton_iff.mp ht
      exact ⟨hx, by rw [hta]; exact ⟨le_rfl, hab.le⟩⟩
    · exact ⟨frontier_subset_closure hlat.1, hlat.2⟩
  have hdatumC : Continuous datum := by
    apply continuousOn_iff_continuous_domRestrict.mp
    exact hv₀C.mono hPsubset
  obtain ⟨H₀, hH₀C, hH₀weak, hH₀bd, _hH₀unique⟩ :=
    (hDD6 lo hi hbox hfaces D hDbox a b hab).1 datum hdatumC
  have hDopen : IsOpen D := by
    rw [hDbox]
    exact isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j))
  have hDbounded : Bornology.IsBounded D := by
    rw [hDbox]
    exact Bornology.isBounded_iUnion.mpr (fun j =>
      (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset subset_closure)
  have hH₀super : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b) H₀ :=
    dc4_solution_supersolution p _ H₀ hH₀weak
  have hstateLeH₀ : ∀ k z, z ∈ closure D ×ˢ Icc a b → (states k).value z ≤ H₀ z := by
    intro k z hz
    have hbd : ∀ y ∈ P, (states k).value y ≤ H₀ y := by
      intro y hy
      rw [(hstates k).2.2.2.2.1 y hy, hH₀bd y hy]
    exact PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p D hDopen hDbounded a b hab
      (states k).value H₀ (hstates k).1 hH₀C (hstates k).2.1 hH₀super hbd z hz
  have hv₀leH₀ : ∀ z ∈ closure D ×ˢ Icc a b, v₀ z ≤ H₀ z := by
    intro z hz
    have h0 : (states 0).value z ≤ H₀ z := hstateLeH₀ 0 z hz
    simpa only [hstates0] using h0
  let w : PParabolic.Space n × ℝ → ℝ := fun z => sSup (Set.range fun k => (states k).value z)
  have hwBounds : ∀ z ∈ closure D ×ˢ Icc a b, v₀ z ≤ w z ∧ w z ≤ H₀ z := by
    intro z hz
    have hne : (Set.range fun k => (states k).value z).Nonempty :=
      ⟨(states 0).value z, ⟨0, rfl⟩⟩
    have hbdd : BddAbove (Set.range fun k => (states k).value z) := by
      refine ⟨H₀ z, ?_⟩
      rintro y ⟨k, rfl⟩
      exact hstateLeH₀ k z hz
    have hv₀mem : v₀ z ∈ Set.range fun k => (states k).value z := by
      exact ⟨0, congrArg (fun f : PParabolic.Space n × ℝ → ℝ => f z) hstates0⟩
    exact ⟨le_csSup hbdd hv₀mem, csSup_le hne (fun y hy => by
      rcases hy with ⟨k, rfl⟩
      exact hstateLeH₀ k z hz)⟩
  refine ⟨H₀, w, hH₀C, hH₀weak, hH₀bd, hstateLeH₀, hv₀leH₀, ?_, hwBounds⟩
  intro z _
  rfl



private theorem dc4_monotone_bounded_tendsto_csSup {f : ℕ → ℝ}
    (hmono : Monotone f) (hbound : ∃ C : ℝ, ∀ k, f k ≤ C) :
    Tendsto f atTop (𝓝 (sSup (Set.range f))) := by
  have hne : (Set.range f).Nonempty := Set.range_nonempty f
  have hbdd : BddAbove (Set.range f) := by
    obtain ⟨C, hC⟩ := hbound
    exact ⟨C, by rintro x ⟨k, rfl⟩; exact hC k⟩
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro x hx
    have hex : ∃ k, x < f k := by
      by_contra hno
      have hupper : ∀ k, f k ≤ x := by
        intro k
        exact le_of_not_gt (fun hk => hno ⟨k, hk⟩)
      have hs : sSup (Set.range f) ≤ x :=
        csSup_le hne (by rintro y ⟨k, rfl⟩; exact hupper k)
      exact (not_le_of_gt hx) hs
    obtain ⟨k, hk⟩ := hex
    have hevent : ∀ᶠ j : ℕ in atTop, x < f j :=
      eventually_atTop.2 ⟨k, fun j hj => lt_of_lt_of_le hk (hmono hj)⟩
    filter_upwards [hevent] with j hj
    exact hj
  · intro x hx
    filter_upwards [Eventually.of_forall fun k =>
      le_csSup hbdd (Set.mem_range_self k)] with k hk
    exact lt_of_le_of_lt hk hx


private theorem dc4_monotone_continuous_limit_uniform_on_compact {α : Type*}
    [MetricSpace α] {K : Set α} (hK : IsCompact K) (hne : K.Nonempty)
    (f : ℕ → α → ℝ) (g : α → ℝ)
    (hf : ∀ k, ContinuousOn (f k) K) (hg : ContinuousOn g K)
    (hmono : ∀ x ∈ K, Monotone (fun k => f k x))
    (hlim : ∀ x ∈ K, Tendsto (fun k => f k x) atTop (𝓝 (g x))) :
    TendstoUniformlyOn f g atTop K := by
  classical
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hle (x : α) (hx : x ∈ K) (k : ℕ) : f k x ≤ g x := by
    apply ge_of_tendsto (hlim x hx)
    filter_upwards [eventually_ge_atTop k] with j hj
    exact hmono x hx hj
  let C : Set α := K
  let V : ℕ → Set C := fun k => {x | dist (f k x.1) (g x.1) < ε}
  have hfC (k : ℕ) : Continuous (fun x : C => f k x.1) :=
    (continuousOn_iff_continuous_domRestrict).mp (hf k)
  have hgC : Continuous (fun x : C => g x.1) :=
    (continuousOn_iff_continuous_domRestrict).mp hg
  have hVopen (k : ℕ) : IsOpen (V k) := by
    change IsOpen ((fun x : C => dist (f k x.1) (g x.1)) ⁻¹' Iio ε)
    exact isOpen_Iio.preimage ((hfC k).dist hgC)
  have hcover : (Set.univ : Set C) ⊆ ⋃ k, V k := by
    intro x _
    have hevent := (Metric.tendsto_nhds.mp (hlim x.1 x.property)) ε hε
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp hevent
    refine mem_iUnion.mpr ⟨J, ?_⟩
    change dist (f J x.1) (g x.1) < ε
    exact hJ J le_rfl
  let : CompactSpace C := isCompact_iff_compactSpace.mp hK
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover V hVopen hcover
  have hSne : S.Nonempty := by
    by_contra hS0
    have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS0
    obtain ⟨x, hx⟩ := hne
    have hmem := hS (Set.mem_univ (⟨x, hx⟩ : C))
    simp [he] at hmem
  let J : ℕ := S.max' hSne
  have hJcover : ∀ x : C, x ∈ V J := by
    intro x
    obtain ⟨i, hiS, hxi⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
    have hiJ : i ≤ J := Finset.le_max' S i hiS
    have hnest := hmono x.1 x.property hiJ
    have hleJ := hle x.1 x.property J
    have hleI := hle x.1 x.property i
    have hdistI : g x.1 - f i x.1 < ε := by
      change dist (f i x.1) (g x.1) < ε at hxi
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hleI)] at hxi
      linarith
    have hdistJ : dist (f J x.1) (g x.1) = g x.1 - f J x.1 := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hleJ)]
      ring
    change dist (f J x.1) (g x.1) < ε
    rw [hdistJ]
    linarith
  have hJevent : ∀ᶠ k : ℕ in atTop, J ≤ k :=
    Filter.eventually_atTop.2 ⟨J, fun k hk => hk⟩
  filter_upwards [hJevent] with k hk
  intro x hx
  have hxC : (⟨x, hx⟩ : C) ∈ V J := hJcover ⟨x, hx⟩
  have hmonoJK := hmono x hx hk
  have hleK := hle x hx k
  have hleJ := hle x hx J
  have hdistJ : g x - f J x < ε := by
    change dist (f J x) (g x) < ε at hxC
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hleJ)] at hxC
    linarith
  have hdistK : dist (f k x) (g x) = g x - f k x := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hleK)]
    ring
  rw [dist_comm, hdistK]
  have hsmall : g x - f k x ≤ g x - f J x := by linarith
  exact lt_of_le_of_lt hsmall hdistJ


private theorem dc4_cycle_index_ge {N : ℕ} (hN : 0 < N)
    (i : Fin N) (j : ℕ) : j ≤ j * N + i.val + 1 := by
  have hmul : j ≤ j * N := by
    calc
      j = j * 1 := by simp
      _ ≤ j * N := Nat.mul_le_mul_left j (Nat.succ_le_of_lt hN)
  omega

private theorem dc4_cycle_index_tendsto {N : ℕ} (hN : 0 < N)
    (i : Fin N) : Tendsto (fun j : ℕ => j * N + i.val + 1) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro k
  filter_upwards [eventually_atTop.2 ⟨k, fun j hj =>
    le_trans hj (dc4_cycle_index_ge hN i j)⟩] with j hj
  exact hj


private theorem dc4_modulus_limit_continuous {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {Ω : Set (PParabolic.Space n × ℝ)} (hΩ : IsOpen Ω)
    (B : ℝ) (hB : 0 ≤ B)
    (q : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hq : ∀ j, ContinuousOn (q j) Ω ∧
      PParabolic.IsWeakSolution p Ω (q j))
    (hbound : ∀ j z, z ∈ Ω → |q j z| ≤ B)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hlimit : ∀ z, z ∈ Ω → Tendsto (fun j => q j z) atTop (𝓝 (w z))) :
    (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ Ω →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ j x, x ∈ E → ∀ y, y ∈ E →
          dist x y < δ → |q j x - q j y| < ε) ∧
    ContinuousOn w Ω := by
  obtain ⟨_v, _hreps, _hpointwise, hmodulus⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Perron.dp12_common_compact_modulus_and_representatives
      hn p hΩ B hB q hq hbound
  refine ⟨hmodulus, ?_⟩
  intro x hx
  have hxnhds : Ω ∈ 𝓝 x := hΩ.mem_nhds hx
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp hxnhds
  have hcompact : IsCompact (Metric.closedBall x (R/2)) := isCompact_closedBall x (R/2)
  have hballsubset : Metric.closedBall x (R/2) ⊆ Ω := by
    intro y hy
    have hy' : dist y x ≤ R/2 := Metric.mem_closedBall.mp hy
    exact hRsub (Metric.mem_ball.mpr (lt_of_le_of_lt hy' (by linarith)))
  have hxball : x ∈ Metric.closedBall x (R/2) := by
    rw [Metric.mem_closedBall, dist_self]
    linarith
  have hcontAt : ContinuousAt w x := by
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := hmodulus (Metric.closedBall x (R/2))
      hcompact hballsubset (ε/3) (by linarith)
    refine ⟨min (R/2) δ, lt_min (by linarith) hδ, ?_⟩
    intro y hy
    have hyball : y ∈ Metric.closedBall x (R/2) := by
      rw [Metric.mem_closedBall]
      exact (Metric.mem_ball.mp hy).le.trans (min_le_left _ _)
    have hdist : dist x y < δ := by
      calc
        dist x y = dist y x := dist_comm _ _
        _ < min (R/2) δ := by simpa [dist_comm] using hy
        _ ≤ δ := min_le_right _ _
    have hupper : w y - w x ≤ ε/3 := by
      apply le_of_tendsto ((hlimit y (hballsubset hyball)).sub
        (hlimit x (hballsubset hxball)))
      exact Eventually.of_forall fun j => by
        have hqclose := hclose j x hxball y hyball hdist
        have hreverse : |q j y-q j x| < ε/3 := by
          simpa only [abs_sub_comm] using hqclose
        exact le_trans (le_abs_self _) hreverse.le
    have hlower : w x - w y ≤ ε/3 := by
      apply le_of_tendsto ((hlimit x (hballsubset hxball)).sub
        (hlimit y (hballsubset hyball)))
      exact Eventually.of_forall fun j => by
        have hqclose := hclose j x hxball y hyball hdist
        exact le_trans (le_abs_self _) hqclose.le
    have habs : |w y - w x| ≤ ε/3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hlt : |w y - w x| < ε := by linarith
    simpa only [Real.dist_eq, abs_sub_comm] using hlt
  exact hcontAt.continuousWithinAt


/-- The intrinsic oscillation constants used in the limit are fixed from
dimension and exponent alone, before the box family and solutions are chosen. -/
private theorem dc4_dr9_intrinsic_constants {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ K beta theta : ℝ, 0 < K ∧ 0 < beta ∧ beta < 1 ∧
      0 < theta ∧ theta < 1 ∧
      (∀ (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
        (u : PParabolic.Space n × ℝ → ℝ) (_hu : PParabolic.IsWeakSolution p U u)
        (y : PParabolic.Space n) (e m r omega : ℝ) (_hr : 0 < r) (_homega : 0 < omega),
        let H : ℝ := K * omega ^ (2-p.val) * r ^ p.val
        (hcover : closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y) ×ˢ Icc (e-H) e ⊆ U) →
        (∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e),
          m ≤ u z ∧ u z ≤ m+omega) →
        ∃ a b : ℝ, b-a=theta*omega ∧
          ∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e),
            a ≤ u z ∧ u z ≤ b) ∧
      (∀ (u : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n) (e m r H : ℝ),
        0 < r → 0 < H →
        (∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e),
          m ≤ u z ∧ u z ≤ m) →
        ∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e), u z = m) := by
  obtain ⟨K,beta,theta,hK,hbeta0,hbeta1,htheta0,htheta1,hcontract⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr9_intrinsic_oscillation_contraction hn p
  rcases hcontract with ⟨hbounded,hzero⟩
  refine ⟨K,beta,theta,hK,hbeta0,hbeta1,htheta0,htheta1,?_,hzero⟩
  intro U hU u hu y e m r omega hr homega
  exact hbounded U hU u hu y e m r omega hr homega

private theorem dc4_box_sequence_regularity {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {Ω : Set (PParabolic.Space n × ℝ)} (hΩ : IsOpen Ω)
    (B : ℝ) (hB : 0 ≤ B)
    (q : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hq : ∀ j, ContinuousOn (q j) Ω ∧
      PParabolic.IsWeakSolution p Ω (q j))
    (hbound : ∀ j z, z ∈ Ω → |q j z| ≤ B)
    :
    (∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j, ContinuousOn (v j) Ω ∧
        v j =ᵐ[volume.restrict Ω] q j) ∧
      (∀ j x, x ∈ Ω → v j x = q j x) ∧
      (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ Ω →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ j x, x ∈ E → ∀ y, y ∈ E →
            dist x y < δ → |q j x - q j y| < ε)) := by
  obtain ⟨v, hv, hpoint, hmodulus⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Perron.dp12_common_compact_modulus_and_representatives
      hn p hΩ B hB q hq hbound
  exact ⟨v, hv, hpoint, hmodulus⟩


private theorem dc4_actual_box_limit {n N : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (lo hi : Fin N → PParabolic.Space n)
    (_hbox : ∀ i k, lo i k < hi i k) (hN : 0 < N)
    (D : Set (PParabolic.Space n)) (hDbox : D = ⋃ i, PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i))
    (a b B : ℝ) (_hab : a < b) (hB : 0 ≤ B)
    (i : Fin N) (uclip : PParabolic.Space n × ℝ → EReal)
    (v₀ : PParabolic.Space n × ℝ → ℝ) (P : Set (PParabolic.Space n × ℝ))
    (states : ℕ → PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b B uclip v₀ P)
    (H₀ w : PParabolic.Space n × ℝ → ℝ)
    (hstateMono : ∀ k z, z ∈ closure D ×ˢ Icc a b →
      (states k).value z ≤ (states (k+1)).value z)
    (hstateBound : ∀ k z, z ∈ closure D ×ˢ Icc a b →
      (states k).value z ≤ H₀ z)
    (hwsup : ∀ z, z ∈ closure D ×ˢ Icc a b →
      w z = sSup (Set.range fun k => (states k).value z))
    (hcycle : ∀ k, ∃ q : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox
        (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
        (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))) ×ˢ Icc a b) ∧
      PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioo a b) q ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary
        (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
        (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) a b,
        q z = (states k).value z) ∧
      (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox
        (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
        (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))) ×ˢ Icc a b,
        |q z| ≤ B) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
        (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioo a b,
        (q z : EReal) ≤ uclip z) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
        (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioc a b,
        (states (k+1)).value z = q z) ∧
      (∀ z, z.1 ∉ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
        (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) →
        (states (k+1)).value z = (states k).value z))
    :
    ∃ q : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j, ContinuousOn (q j)
        (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) (q j)) ∧
      (∀ j, ContinuousOn (q j) (closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a b)) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a b →
        q j z = (states (j*N+i.val)).value z) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b → |q j z| ≤ B) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b →
        (states (j*N+i.val+1)).value z = q j z) ∧
      (∀ z, z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b →
        Tendsto (fun j => q j z) atTop (𝓝 (w z))) ∧
      (∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
        (∀ j, ContinuousOn (v j) (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) ∧
          v j =ᵐ[volume.restrict (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b)] q j) ∧
        (∀ j x, x ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b → v j x = q j x) ∧
        (∀ F : Set (PParabolic.Space n × ℝ), IsCompact F →
          F ⊆ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b →
          ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
            ∀ j x, x ∈ F → ∀ y, y ∈ F →
              dist x y < η → |q j x-q j y| < ε)) ∧
      (∀ F : Set (PParabolic.Space n × ℝ), IsCompact F →
        F ⊆ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b →
        TendstoUniformlyOn q w atTop F) ∧
      ContinuousOn w (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) := by
  classical
  let Q : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)
  let Ω : Set (PParabolic.Space n × ℝ) := Q ×ˢ Ioo a b
  let q : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
    Classical.choose (hcycle (j*N+i.val))
  have hΩopen : IsOpen Ω := by
    dsimp [Ω,Q]
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo i) (hi i)).prod isOpen_Ioo
  have hQsubD : Q ⊆ D := by
    rw [hDbox]
    exact Set.subset_iUnion (fun j : Fin N => PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) i
  have hΩsubBox : Ω ⊆ closure Q ×ˢ Icc a b := by
    rintro z ⟨hzQ,hzt⟩
    exact ⟨subset_closure hzQ, ⟨hzt.1.le,hzt.2.le⟩⟩
  have hΩsubK : Ω ⊆ closure D ×ˢ Icc a b := by
    rintro z ⟨hzQ,hzt⟩
    exact ⟨subset_closure (hQsubD hzQ), ⟨hzt.1.le,hzt.2.le⟩⟩
  have hstateLimit : ∀ z, z ∈ closure D ×ˢ Icc a b →
      Tendsto (fun k => (states k).value z) atTop (𝓝 (w z)) := by
    intro z hz
    have hmono : Monotone (fun k => (states k).value z) := by
      intro k l hkl
      induction hkl with
      | refl => exact le_rfl
      | @step l hkl ih => exact ih.trans (hstateMono l z hz)
    have hupper : ∃ C : ℝ, ∀ k, (states k).value z ≤ C :=
      ⟨H₀ z, fun k => hstateBound k z hz⟩
    have hlim := dc4_monotone_bounded_tendsto_csSup hmono hupper
    rw [← hwsup z hz] at hlim
    exact hlim
  have hboxIndex (j : ℕ) :
      (⟨(j*N+i.val)%N, Nat.mod_lt _ hN⟩ : Fin N) = i := by
    apply Fin.ext
    simp [Nat.add_mod, Nat.mod_eq_of_lt i.isLt]
  have hqFacts (j : ℕ) := Classical.choose_spec (hcycle (j*N+i.val))
  have hqC : ∀ j, ContinuousOn (q j) (closure Q ×ˢ Icc a b) := by
    intro j
    simpa only [q,Q,hboxIndex] using (hqFacts j).1
  have hqWeak : ∀ j, PParabolic.IsWeakSolution p Ω (q j) := by
    intro j
    simpa only [q,Ω,Q,hboxIndex,PParabolic.Analysis.Comparison.comparisonBox] using (hqFacts j).2.1
  have hqBoundary : ∀ j z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a b →
      q j z = (states (j*N+i.val)).value z := by
    intro j z hz
    have hz' : z ∈ PParabolic.Analysis.Comparison.comparisonBoundary
        (lo (⟨(j*N+i.val)%N,Nat.mod_lt _ hN⟩ : Fin N))
        (hi (⟨(j*N+i.val)%N,Nat.mod_lt _ hN⟩ : Fin N)) a b := by
      simpa only [hboxIndex] using hz
    have hboundaryIndex := (hqFacts j).2.2.1 z hz'
    change q j z = (states (j*N+i.val)).value z
    exact hboundaryIndex
  have hqBound : ∀ j z, z ∈ Ω → |q j z| ≤ B := by
    intro j z hz
    have hq := (hqFacts j).2.2.2.1 z
    have hz' : z ∈ closure
        (PParabolic.Analysis.Comparison.spatialBox (lo (⟨(j*N+i.val)%N,Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨(j*N+i.val)%N,Nat.mod_lt _ hN⟩ : Fin N))) ×ˢ Icc a b := by
      exact ⟨subset_closure (by simpa only [hboxIndex,Q] using hz.1),
        ⟨hz.2.1.le,hz.2.2.le⟩⟩
    have hq' := hq hz'
    simpa only [q] using hq'
  have hqActive : ∀ j z, z ∈ Ω →
      (states (j*N+i.val+1)).value z = q j z := by
    intro j z hz
    have hactive := (hqFacts j).2.2.2.2.2.1
    have hz' : z ∈ PParabolic.Analysis.Comparison.spatialBox
        (lo (⟨(j*N+i.val)%N,Nat.mod_lt _ hN⟩ : Fin N))
        (hi (⟨(j*N+i.val)%N,Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioc a b := by
      exact ⟨by simpa only [hboxIndex] using hz.1,
        ⟨hz.2.1,hz.2.2.le⟩⟩
    simpa only [q] using hactive z hz'
  have hqLimit : ∀ z, z ∈ Ω → Tendsto (fun j => q j z) atTop (𝓝 (w z)) := by
    intro z hz
    have hzK := hΩsubK hz
    have hindex := dc4_cycle_index_tendsto hN i
    have ht := (hstateLimit z hzK).comp hindex
    have heq : (fun j => q j z) = fun j => (states (j*N+i.val+1)).value z := by
      funext j
      symm
      exact hqActive j z hz
    rw [heq]
    exact ht
  have hqΩ : ∀ j, ContinuousOn (q j) Ω ∧
      PParabolic.IsWeakSolution p Ω (q j) := by
    intro j
    exact ⟨(hqC j).mono hΩsubBox, hqWeak j⟩
  have hreg := dc4_box_sequence_regularity hn p hΩopen B hB q hqΩ hqBound
  rcases hreg with ⟨v,hv,hpoint,hmod⟩
  have hcont := (dc4_modulus_limit_continuous hn p hΩopen B hB q
    hqΩ hqBound w hqLimit).2
  have hqMonotone : ∀ z, z ∈ Ω → Monotone (fun j => q j z) := by
    intro z hz
    apply monotone_nat_of_le_succ
    intro j
    have hindex : j*N+i.val+1 ≤ (j+1)*N+i.val+1 := by
      have hm : j*N ≤ (j+1)*N := by
        simpa only [Nat.succ_eq_add_one] using
          (Nat.mul_le_mul_right N (Nat.le_succ j))
      calc
        j*N+i.val+1 = j*N+(i.val+1) := by omega
        _ ≤ (j+1)*N+(i.val+1) := Nat.add_le_add_right hm _
        _ = (j+1)*N+i.val+1 := by omega
    have hstates : (states (j*N+i.val+1)).value z ≤
        (states ((j+1)*N+i.val+1)).value z := by
      have hle : ∀ k l, k ≤ l →
          (states k).value z ≤ (states l).value z := by
        intro k l hkl
        induction hkl with
        | refl => exact le_rfl
        | @step l hkl ih => exact ih.trans (hstateMono l z (hΩsubK hz))
      exact hle _ _ hindex
    rw [hqActive j z hz, hqActive (j+1) z hz] at hstates
    exact hstates
  have hqUniform : ∀ F : Set (PParabolic.Space n × ℝ), IsCompact F →
      F ⊆ Ω → TendstoUniformlyOn q w atTop F := by
    intro F hF hFΩ
    by_cases hFne : F.Nonempty
    · exact dc4_monotone_continuous_limit_uniform_on_compact hF hFne q w
        (fun j => (hqΩ j).1.mono hFΩ) (hcont.mono hFΩ)
        (fun z hz => hqMonotone z (hFΩ hz))
        (fun z hz => hqLimit z (hFΩ hz))
    · have hFempty : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hFne
      subst F
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards with j
      intro x hx
      exact False.elim hx
  refine ⟨q, hqΩ, hqC, hqBoundary, hqBound,
    hqActive, hqLimit, ⟨v,hv,hpoint,hmod⟩, hqUniform, hcont⟩


private theorem dc4_continuous_short {n N : ℕ}
    (lo hi : Fin N → PParabolic.Space n) (_hbox : ∀ i k, lo i k < hi i k)
    (D : Set (PParabolic.Space n)) (hDbox : D = ⋃ i, PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i))
    (hDopen : IsOpen D) (a b c : ℝ) (_hac : a < c) (hcb : c < b)
    (v₀ H₀ w : PParabolic.Space n × ℝ → ℝ)
    (hv₀ : ContinuousOn v₀ (closure D ×ˢ Icc a b))
    (hH₀ : ContinuousOn H₀ (closure D ×ˢ Icc a b))
    (hH₀boundary : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      H₀ z = v₀ z)
    (hSandwich : ∀ z ∈ closure D ×ˢ Icc a b, v₀ z ≤ w z ∧ w z ≤ H₀ z)
    (hboxes : ∀ i, ContinuousOn w
      (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b)) :
    ContinuousOn w (closure D ×ˢ Icc a c) := by
  let Kc : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a c
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  have hKcK : Kc ⊆ K := by
    exact Set.prod_mono subset_rfl (Icc_subset_Icc le_rfl hcb.le)
  have hv₀Kc : ContinuousOn v₀ Kc := hv₀.mono hKcK
  have hH₀Kc : ContinuousOn H₀ Kc := hH₀.mono hKcK
  intro z hz
  have hzK : z ∈ K := hKcK hz
  by_cases hzInterior : z ∈ D ×ˢ Ioo a b
  · have hxD : z.1 ∈ D := hzInterior.1
    have hxunion : z.1 ∈ ⋃ i, PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) := by
      simpa only [hDbox] using hxD
    obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hxunion
    have hVopen : IsOpen (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) :=
      (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo i) (hi i)).prod isOpen_Ioo
    have hzbox : z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b :=
      ⟨hzi,hzInterior.2⟩
    exact ((hboxes i).continuousAt (hVopen.mem_nhds hzbox)).continuousWithinAt
  · let P : Set (PParabolic.Space n × ℝ) :=
      (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    have hzP : z ∈ P := by
      by_cases hxD : z.1 ∈ D
      · have hta : z.2 = a := by
          by_contra hne
          have hgt : a < z.2 := lt_of_le_of_ne hz.2.1 (Ne.symm hne)
          have hlt : z.2 < b := lt_of_le_of_lt hz.2.2 hcb
          exact hzInterior ⟨hxD, ⟨hgt,hlt⟩⟩
        exact Or.inl ⟨hz.1, by simp [hta]⟩
      · have hfront : z.1 ∈ frontier D := by
          rw [hDopen.frontier_eq]
          exact ⟨hz.1,hxD⟩
        exact Or.inr ⟨hfront, ⟨hz.2.1,hz.2.2.trans hcb.le⟩⟩
    have hwz : w z = v₀ z := by
      have hs := hSandwich z hzK
      rw [hH₀boundary z hzP] at hs
      exact le_antisymm hs.2 hs.1
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨r₁,hr₁,hvnear⟩ := Metric.continuousWithinAt_iff.mp
      (hv₀Kc z hz) (ε/2) (by linarith)
    obtain ⟨r₂,hr₂,hHnear⟩ := Metric.continuousWithinAt_iff.mp
      (hH₀Kc z hz) (ε/2) (by linarith)
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
    intro y hy hdist
    have hyKc : y ∈ Kc := hy
    have hyK : y ∈ K := hKcK hyKc
    have hdist₁ : dist y z < r₁ := lt_of_lt_of_le hdist (min_le_left _ _)
    have hdist₂ : dist y z < r₂ := lt_of_lt_of_le hdist (min_le_right _ _)
    have hvnear' : |v₀ y-v₀ z| < ε/2 := by
      simpa only [Real.dist_eq] using hvnear hyKc hdist₁
    have hHnear' : |H₀ y-H₀ z| < ε/2 := by
      simpa only [Real.dist_eq] using hHnear hyKc hdist₂
    have hsY := hSandwich y hyK
    have hupper : w y-w z ≤ H₀ y-H₀ z := by
      rw [hwz, hH₀boundary z hzP]
      exact sub_le_sub_right hsY.2 (v₀ z)
    have hlower : w z-w y ≤ v₀ z-v₀ y := by rw [hwz]; exact sub_le_sub_left hsY.1 _
    have habsUpper : H₀ y-H₀ z ≤ |H₀ y-H₀ z| := le_abs_self _
    have habsLower : v₀ z-v₀ y ≤ |v₀ z-v₀ y| := le_abs_self _
    have hupper' : w y-w z < ε/2 := lt_of_le_of_lt (hupper.trans habsUpper) hHnear'
    have hlower' : w z-w y < ε/2 := lt_of_le_of_lt (hlower.trans habsLower) (by
      simpa only [abs_sub_comm] using hvnear')
    have hdistw : |w y-w z| < ε := by
      rw [abs_lt]
      constructor <;> linarith
    simpa only [Real.dist_eq] using hdistw


private abbrev dc4_dr9_fixed_contract {n : ℕ} (p : PParabolic.Exponent)
    (K beta theta : ℝ) : Prop :=
  0 < K ∧ 0 < beta ∧ beta < 1 ∧ 0 < theta ∧ theta < 1 ∧
    (∀ (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
      (u : PParabolic.Space n × ℝ → ℝ) (_hu : PParabolic.IsWeakSolution p U u)
      (y : PParabolic.Space n) (e m r omega : ℝ) (_hr : 0 < r) (_homega : 0 < omega),
      let H : ℝ := K * omega ^ (2-p.val) * r ^ p.val
      (hcover : closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y) ×ˢ Icc (e-H) e ⊆ U) →
      (∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e),
        m ≤ u z ∧ u z ≤ m+omega) →
      ∃ a b : ℝ, b-a=theta*omega ∧
        ∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e),
          a ≤ u z ∧ u z ≤ b) ∧
    (∀ (u : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n) (e m r H : ℝ),
      0 < r → 0 < H →
      (∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e), m ≤ u z ∧ u z ≤ m) →
      ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-beta*H) e), u z = m)

private abbrev dc4_solution_bound_output {n N : ℕ} (p : PParabolic.Exponent)

    (lo hi : Fin N → PParabolic.Space n) (_hbox : ∀ j i, lo j i < hi j i)
    (_hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n)) (_hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (_hDne : D.Nonempty) (a b : ℝ) (_hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (_hKU : closure (D ×ˢ Ioo a b) ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (_hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ)
    (_hc : ContinuousOn h (closure D ×ˢ Icc a b))
    (_hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      (h z : EReal) ≤ u z)
    (δ : ℝ) (_hδ : 0 < δ)
 (KDR9 betaDR9 thetaDR9 : ℝ) : Prop :=
    ∃ M B : ℝ, ∃ hN : 0 < N, ∃ v₀ : PParabolic.Space n × ℝ → ℝ,
      ∃ states : ℕ → PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b B
        (fun z => min (u z) (M : EReal)) v₀
        ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)),
      ∃ H₀ w : PParabolic.Space n × ℝ → ℝ,
        0 ≤ B ∧
        ContinuousOn H₀ (closure D ×ˢ Icc a b) ∧
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) H₀ ∧
        (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
          H₀ z = v₀ z) ∧
        (∀ k z, z ∈ closure D ×ˢ Icc a b → (states k).value z ≤ H₀ z) ∧
        (∀ z ∈ closure D ×ˢ Icc a b, v₀ z ≤ H₀ z) ∧
        (∀ z ∈ closure D ×ˢ Icc a b,
          w z = sSup (Set.range fun k => (states k).value z)) ∧
        (∀ z ∈ closure D ×ˢ Icc a b, v₀ z ≤ w z ∧ w z ≤ H₀ z) ∧
      (∀ k z, z ∈ closure D ×ˢ Icc a b →
        (states k).value z ≤ (states (k+1)).value z) ∧
      (∀ k, ∃ q : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox
          (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))) ×ˢ Icc a b) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioo a b) q ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) a b,
          q z = (states k).value z) ∧
        (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox
          (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))) ×ˢ Icc a b, |q z| ≤ B) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioo a b,
          (q z : EReal) ≤ min (u z) (M : EReal)) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioc a b,
          (states (k+1)).value z = q z) ∧
        (∀ z, z.1 ∉ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) →
          (states (k+1)).value z = (states k).value z)) ∧
      (∀ i : Fin N, ∃ q : ℕ → PParabolic.Space n × ℝ → ℝ,
        (∀ j, ContinuousOn (q j) (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) ∧
          PParabolic.IsWeakSolution p
            (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) (q j)) ∧
        (∀ j, ContinuousOn (q j) (closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a b)) ∧
        (∀ j z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a b →
          q j z = (states (j*N+i.val)).value z) ∧
        (∀ j z, z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b → |q j z| ≤ B) ∧
        (∀ j z, z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b →
          (states (j*N+i.val+1)).value z = q j z) ∧
        (∀ z, z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b →
          Tendsto (fun j => q j z) atTop (𝓝 (w z))) ∧
        (∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j, ContinuousOn (v j) (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) ∧
            v j =ᵐ[volume.restrict (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b)] q j) ∧
          (∀ j x, x ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b → v j x = q j x) ∧
          (∀ F : Set (PParabolic.Space n × ℝ), IsCompact F →
            F ⊆ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b →
            ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
              ∀ j x, x ∈ F → ∀ y, y ∈ F →
                dist x y < η → |q j x-q j y| < ε)) ∧
        (∀ F : Set (PParabolic.Space n × ℝ), IsCompact F →
          F ⊆ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b →
          TendstoUniformlyOn q w atTop F) ∧
        ContinuousOn w (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b)) ∧
      ContinuousOn w (D ×ˢ Ioo a b) ∧
      (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), w z = v₀ z) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < b-a →
        ContinuousOn w (closure D ×ˢ Icc a (b-ρ)) ∧
        TendstoUniformlyOn (fun k => (states k).value) w atTop
          (closure D ×ˢ Icc a (b-ρ))) ∧
      (∀ i : Fin N, ∀ ρ : ℝ, 0 < ρ → ρ < b-a →
        ∃ q : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a (b-ρ)) ∧
          PParabolic.IsWeakSolution p
            (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a (b-ρ)) q ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a (b-ρ), q z = w z) ∧
          (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j, J ≤ j →
            (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a (b-ρ),
              (states (j*N+i.val+1)).value z ≤ q z+ε) ∧
            (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a (b-ρ),
              q z-ε ≤ (states (j*N+i.val+1)).value z)) ∧
          (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a (b-ρ),
            w z = q z) ∧
          PParabolic.IsWeakSolution p
            (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) w) ∧
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) w ∧
      (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
        h z-δ ≤ v₀ z) ∧
      ContinuousOn v₀ (closure D ×ˢ Icc a b) ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v₀ ∧
      (∀ z ∈ closure D ×ˢ Icc a b, (v₀ z : EReal) ≤ min (u z) (M : EReal)) ∧
      (∀ z ∈ closure D ×ˢ Icc a b, |v₀ z| ≤ B) ∧
      (states 0).value = v₀ ∧
      dc4_dr9_fixed_contract (n := n) p KDR9 betaDR9 thetaDR9 ∧
                  (∀ k : ℕ, ∃ q : PParabolic.Space n × ℝ → ℝ,
              PParabolic.IsWeakSolution p
                (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
                  (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioo a b) q ∧
              (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
                  (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioo a b,
                (states (k+1)).value z = q z) ∧
              (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
                  (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))) ×ˢ Icc a b,
                |q z| ≤ B) ∧
              (∀ (y : PParabolic.Space n) (e m r omega : ℝ), 0 < r → 0 < omega →
                let H : ℝ := KDR9 * omega ^ (2-p.val) * r ^ p.val
                closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y) ×ˢ Icc (e-H) e ⊆
                  (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
                    (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioo a b) →
                (∀ᵐ z ∂volume.restrict
                  (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e),
                  m ≤ q z ∧ q z ≤ m+omega) →
                ∃ a₀ b₀ : ℝ, b₀-a₀=thetaDR9*omega ∧
                  ∀ᵐ z ∂volume.restrict
                    (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-betaDR9*H) e),
                    a₀ ≤ q z ∧ q z ≤ b₀) ∧
              (∀ (y : PParabolic.Space n) (e m r H : ℝ), 0 < r → 0 < H →
                (∀ᵐ z ∂volume.restrict
                  (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e),
                  m ≤ q z ∧ q z ≤ m) →
                ∀ᵐ z ∂volume.restrict
                  (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-betaDR9*H) e), q z = m))

private theorem dc4_solution_bound_for_data {n N : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (KDR9 betaDR9 thetaDR9 : ℝ)
    (hDR9Fixed : dc4_dr9_fixed_contract (n := n) p KDR9 betaDR9 thetaDR9)

    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n)) (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (hDne : D.Nonempty) (a b : ℝ) (hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hKU : closure (D ×ˢ Ioo a b) ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ)
    (hc : ContinuousOn h (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      (h z : EReal) ≤ u z)
    (δ : ℝ) (hδ : 0 < δ)

 :
    dc4_solution_bound_output p lo hi hbox hfaces D hDbox hDne a b hab U hU hKU u hu h hc hbd δ hδ KDR9 betaDR9 thetaDR9 := by
  rcases hDR9Fixed with ⟨hKDR9,hbeta0,hbeta1,htheta0,htheta1,
    hDR9contract,hDR9zero⟩

  have hDD6 := fun {N' : ℕ} (loD hiD : Fin N' → PParabolic.Space n)
      (hboxes : ∀ j i, loD j i < hiD j i)
      (hfacesD : ∀ i, Function.Injective (fun q : Fin N' × Bool =>
        if q.2 then hiD q.1 i else loD q.1 i))
      (D' : Set (PParabolic.Space n)) (hDbox' : D' = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (loD j) (hiD j))
      (s t : ℝ) (hst : s < t) =>
    PParabolic.Obstacle.Internal.Legacy.Resolutivity.Dirichlet.existsUnique_continuous_dirichlet_box_union hn p loD hiD hboxes hfacesD D' hDbox' s t hst
  obtain ⟨M, B, hN, v₀, states, hIterates⟩ :=
    dc4_iterates hn p lo hi hbox hfaces D hDbox hDne a b hab U hU hKU
      u hu h hc hbd δ hδ
  obtain ⟨H₀, w, hH₀C, hH₀weak, hH₀bd, hstateLe, hv₀le, hwsup, hwBounds⟩ :=
    dc4_solution_bound hn p lo hi hbox hfaces D hDbox a b hab U u h δ
      M B hN v₀ states hIterates hDD6
  rcases hIterates with
      ⟨hB, _huclip, _hclipLE, hv₀C, hv₀weak, hv₀below, hv₀lower,
      hv₀bound, hstates0, hstates, hcycle⟩
  have hDR9Applications : ∀ k : ℕ, ∃ q : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioo a b) q ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioo a b,
        (states (k+1)).value z = q z) ∧
      (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))) ×ˢ Icc a b,
        |q z| ≤ B) ∧
      (∀ (y : PParabolic.Space n) (e m r omega : ℝ), 0 < r → 0 < omega →
        let H : ℝ := KDR9 * omega ^ (2-p.val) * r ^ p.val
        closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y) ×ˢ Icc (e-H) e ⊆
          (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioo a b) →
        (∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e),
          m ≤ q z ∧ q z ≤ m+omega) →
        ∃ a₀ b₀ : ℝ, b₀-a₀=thetaDR9*omega ∧
          ∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-betaDR9*H) e),
            a₀ ≤ q z ∧ q z ≤ b₀) ∧
      (∀ (y : PParabolic.Space n) (e m r H : ℝ), 0 < r → 0 < H →
        (∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e),
          m ≤ q z ∧ q z ≤ m) →
        ∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-betaDR9*H) e), q z = m) := by
    intro k
    obtain ⟨q, _hqContinuous, hqWeak, _hqBoundary, hqBound, _hqLE,
      hqState, _hqOutside⟩ := hcycle k
    let Q : Set (PParabolic.Space n × ℝ) :=
      PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
        (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioo a b
    have hqStateQ : ∀ z ∈ Q, (states (k+1)).value z = q z := by
      intro z hz
      exact hqState z ⟨hz.1, ⟨hz.2.1, le_of_lt hz.2.2⟩⟩
    have hQopen : IsOpen Q := by
      dsimp [Q]
      exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
        (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))).prod isOpen_Ioo
    refine ⟨q, hqWeak, hqStateQ, hqBound, ?_, ?_⟩
    · intro y e m r omega hr homega
      dsimp only
      intro hcover hosc
      exact hDR9contract Q hQopen q hqWeak y e m r omega hr homega hcover hosc
    · intro y e m r H hr hH hconstant
      exact hDR9zero q y e m r H hr hH hconstant

  have hstateMono : ∀ k z, z ∈ closure D ×ˢ Icc a b →
      (states k).value z ≤ (states (k+1)).value z := by
    intro k z hz
    exact (hstates k).2.2.2.2.2 z hz
  have hboxClaims : ∀ i : Fin N,
      ∃ q : ℕ → PParabolic.Space n × ℝ → ℝ,
        (∀ j, ContinuousOn (q j) (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) ∧
          PParabolic.IsWeakSolution p
            (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) (q j)) ∧
        (∀ j, ContinuousOn (q j) (closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a b)) ∧
        (∀ j z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a b →
          q j z = (states (j*N+i.val)).value z) ∧
        (∀ j z, z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b → |q j z| ≤ B) ∧
        (∀ j z, z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b →
          (states (j*N+i.val+1)).value z = q j z) ∧
        (∀ z, z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b →
          Tendsto (fun j => q j z) atTop (𝓝 (w z))) ∧
        (∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j, ContinuousOn (v j) (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) ∧
            v j =ᵐ[volume.restrict (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b)] q j) ∧
          (∀ j x, x ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b → v j x = q j x) ∧
          (∀ F : Set (PParabolic.Space n × ℝ), IsCompact F →
            F ⊆ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b →
            ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
              ∀ j x, x ∈ F → ∀ y, y ∈ F →
                dist x y < η → |q j x-q j y| < ε)) ∧
        (∀ F : Set (PParabolic.Space n × ℝ), IsCompact F →
          F ⊆ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b →
          TendstoUniformlyOn q w atTop F) ∧
        ContinuousOn w (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) := by
    intro i
    obtain ⟨q, hq, hqClosed, hqBoundary, hqBound, hqActive, hqLimit,
      hrep, hqUniform, hcont⟩ :=
      dc4_actual_box_limit hn p lo hi hbox hN D hDbox a b B hab hB i
        (fun z => min (u z) (M : EReal)) v₀
        ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)) states H₀ w
        hstateMono hstateLe hwsup hcycle
    exact ⟨q, hq, hqClosed, hqBoundary, hqBound, hqActive, hqLimit,
      hrep, hqUniform, hcont⟩
  have hboxes : ∀ i, ContinuousOn w
      (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) := by
    intro i
    rcases hboxClaims i with ⟨q, hq, _hqClosed, _hqBoundary, hbound,
      hactive, hlimit, hrep, huniform, hcont⟩
    exact hcont
  have hDopen : IsOpen D := by
    rw [hDbox]
    exact isOpen_iUnion (fun i => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo i) (hi i))
  have hcontinuousOpen : ContinuousOn w (D ×ˢ Ioo a b) := by
    intro z hz
    have hxUnion : z.1 ∈ ⋃ i, PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) := by
      simpa only [hDbox] using hz.1
    obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hxUnion
    have hVopen : IsOpen (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) :=
      (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo i) (hi i)).prod isOpen_Ioo
    have hzV : z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b := ⟨hzi, hz.2⟩
    exact (hboxes i).continuousAt (hVopen.mem_nhds hzV) |>.continuousWithinAt
  have hboundary : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      w z = v₀ z := by
    intro z hz
    have hzK : z ∈ closure D ×ˢ Icc a b := by
      rcases hz with hz | hz
      · rcases hz with ⟨hx, ht⟩
        have hta : z.2 = a := Set.mem_singleton_iff.mp ht
        exact ⟨hx, by rw [hta]; exact ⟨le_rfl, hab.le⟩⟩
      · exact ⟨frontier_subset_closure hz.1, hz.2⟩
    have hs := hwBounds z hzK
    rw [hH₀bd z hz] at hs
    exact le_antisymm hs.2 hs.1
  have hshort : ∀ ρ : ℝ, 0 < ρ → ρ < b-a →
      ContinuousOn w (closure D ×ˢ Icc a (b-ρ)) ∧
      TendstoUniformlyOn (fun k => (states k).value) w atTop
        (closure D ×ˢ Icc a (b-ρ)) := by
    intro ρ hρ hρlt
    let c : ℝ := b-ρ
    have hac : a < c := by dsimp [c]; linarith
    have hcb : c < b := by dsimp [c]; linarith
    have hwshort := dc4_continuous_short lo hi hbox D hDbox hDopen a b c hac hcb
      v₀ H₀ w hv₀C hH₀C hH₀bd hwBounds hboxes
    have hDbdd : Bornology.IsBounded D := by
      rw [hDbox]
      exact Bornology.isBounded_iUnion.mpr (fun i =>
        (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo i) (hi i)).isBounded.subset subset_closure)
    have hKcompact : IsCompact (closure D ×ˢ Icc a c) := by
      exact hDbdd.isCompact_closure.prod isCompact_Icc
    have hKne : (closure D ×ˢ Icc a c).Nonempty := by
      obtain ⟨x, hx⟩ := hDne
      exact ⟨(x,a), subset_closure hx, ⟨le_rfl,hac.le⟩⟩
    have hstatesContinuous : ∀ k, ContinuousOn (fun z => (states k).value z)
        (closure D ×ˢ Icc a c) := by
      intro k
      exact (hstates k).1.mono
        (Set.prod_mono subset_rfl (Icc_subset_Icc le_rfl hcb.le))
    have hstatesMonotone : ∀ z ∈ closure D ×ˢ Icc a c,
        Monotone (fun k => (states k).value z) := by
      intro z hz
      exact monotone_nat_of_le_succ (fun k => hstateMono k z
        ⟨hz.1, ⟨hz.2.1, hz.2.2.trans hcb.le⟩⟩)
    have hstatesLimit : ∀ z, z ∈ closure D ×ˢ Icc a c →
        Tendsto (fun k => (states k).value z) atTop (𝓝 (w z)) := by
      intro z hz
      have hmono : Monotone (fun k => (states k).value z) := hstatesMonotone z hz
      have hupper : ∃ C : ℝ, ∀ k, (states k).value z ≤ C :=
        ⟨H₀ z, fun k => hstateLe k z
          ⟨hz.1, ⟨hz.2.1, hz.2.2.trans hcb.le⟩⟩⟩
      have hlim := dc4_monotone_bounded_tendsto_csSup hmono hupper
      rw [← hwsup z ⟨hz.1, ⟨hz.2.1, hz.2.2.trans hcb.le⟩⟩] at hlim
      exact hlim
    have huniform := dc4_monotone_continuous_limit_uniform_on_compact
      hKcompact hKne (fun k z => (states k).value z) w
      hstatesContinuous hwshort hstatesMonotone hstatesLimit
    simpa only [c] using ⟨hwshort, huniform⟩
  have hlimitBox : ∀ i : Fin N, ∀ ρ : ℝ, 0 < ρ → ρ < b-a →
      ∃ q : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a (b-ρ)) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a (b-ρ)) q ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a (b-ρ), q z = w z) ∧
        (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j, J ≤ j →
          (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a (b-ρ),
            (states (j*N+i.val+1)).value z ≤ q z+ε) ∧
          (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a (b-ρ),
            q z-ε ≤ (states (j*N+i.val+1)).value z)) ∧
        (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a (b-ρ),
          w z = q z) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) w := by
    intro i ρ hρ hρlt
    let c : ℝ := b-ρ
    let Q : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)
    have hac : a < c := by dsimp [c]; linarith
    have hcb : c < b := by dsimp [c]; linarith
    have hshortData := hshort ρ hρ hρlt
    have hQsubD : Q ⊆ D := by
      intro x hx
      rw [hDbox]
      exact Set.mem_iUnion.mpr ⟨i,hx⟩
    have hQclsub : closure Q ⊆ closure D := closure_mono hQsubD
    obtain ⟨qj,hqj,hqjClosed,hqjBoundary,hqjBound,hqjActive,hqjLimit,
      _hqjRep,hqjUniform,_hqjCont⟩ := hboxClaims i
    have hQopen : IsOpen Q := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo i) (hi i)
    have hUopen : IsOpen (Q ×ˢ Ioo a b) := hQopen.prod isOpen_Ioo
    have hweakW : PParabolic.IsWeakSolution p (Q ×ˢ Ioo a b) w := by
      have hboundAE : ∀ j, ∀ᵐ z ∂volume.restrict (Q ×ˢ Ioo a b),
          ‖qj j z‖ ≤ B := by
        intro j
        filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
        rw [Real.norm_eq_abs]
        exact hqjBound j z hz
      have huniform : ∀ F, IsCompact F → F ⊆ Q ×ˢ Ioo a b →
          TendstoUniformlyOn qj w atTop F := hqjUniform
      obtain ⟨G,hG⟩ := PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd5_homogeneous_stability
        hn p hUopen qj (fun j => hqj j |>.2) ⟨B,hB,hboundAE⟩ w huniform
      exact hG.1
    have hfullPara : PParabolic.IsPParabolic p (Q ×ˢ Ioo a b) w :=
      ⟨_hqjCont,hweakW⟩
    have hshortPara : PParabolic.IsPParabolic p (Q ×ˢ Ioo a c) w :=
      PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open p (Q ×ˢ Ioo a b) (Q ×ˢ Ioo a c)
        (Set.prod_mono subset_rfl (Ioo_subset_Ioo le_rfl hcb.le)) w hfullPara
    let lo1 : Fin 1 → PParabolic.Space n := fun _ => lo i
    let hi1 : Fin 1 → PParabolic.Space n := fun _ => hi i
    have hboxes1 : ∀ j k, lo1 j k < hi1 j k := by
      intro j k
      exact hbox i k
    have hfaces1 : ∀ k : Fin n, Function.Injective
        (fun q : Fin 1 × Bool => if q.2 then hi1 q.1 k else lo1 q.1 k) := by
      intro k
      exact dc4_single_box_faces (lo i) (hi i) (hbox i) k
    have hQeq : Q = ⋃ j : Fin 1, PParabolic.Analysis.Comparison.spatialBox (lo1 j) (hi1 j) := by
      ext x
      simp [Q,lo1,hi1]
    have hshortDD6 := hDD6 lo1 hi1 hboxes1 hfaces1 Q hQeq a c hac
    let S : Set (PParabolic.Space n × ℝ) :=
      (closure Q ×ˢ {a}) ∪ (frontier Q ×ˢ Icc a c)
    have hSK : S ⊆ closure D ×ˢ Icc a c := by
      intro z hz
      rcases hz with hz | hz
      · rcases hz with ⟨hx,ht⟩
        have hta : z.2 = a := Set.mem_singleton_iff.mp ht
        exact ⟨hQclsub hx, by rw [hta]; exact ⟨le_rfl,hac.le⟩⟩
      · exact ⟨hQclsub (frontier_subset_closure hz.1),hz.2⟩
    have hdata : Continuous (fun z : {z : PParabolic.Space n × ℝ // z ∈ S} => w z.1) := by
      have hwdom : Continuous (fun z : closure D ×ˢ Icc a c => w z.1) :=
        continuousOn_iff_continuous_domRestrict.mp hshortData.1
      let e : {z : PParabolic.Space n × ℝ // z ∈ S} → closure D ×ˢ Icc a c :=
        fun z => ⟨z.1,hSK z.2⟩
      have he : Continuous e := continuous_subtype_val.subtype_mk _
      exact hwdom.comp he
    obtain ⟨q,hqCshort,hqWeakShort,hqData,hqUnique⟩ :=
      hshortDD6.1 (fun z : {z : PParabolic.Space n × ℝ // z ∈ S} => w z.1) hdata
    have hqBoundary : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a c,
        q z = w z := by
      intro z hz
      have hzS : z ∈ S := by
        rcases hz with hz | hz
        · exact Or.inl hz
        · exact Or.inr ⟨hz.1,hz.2⟩
      simpa only [S] using hqData z hzS
    have hqWshort : ∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a c,
        w z = q z := by
      have hweakWshort : PParabolic.IsWeakSolution p (Q ×ˢ Ioo a c) w :=
        hshortPara.2
      have hwQshort : ContinuousOn w (closure Q ×ˢ Icc a c) :=
        hshortData.1.mono (Set.prod_mono hQclsub subset_rfl)
      have hunique := hqUnique w hwQshort hweakWshort (by
        intro z hz
        rfl)
      intro z hz
      apply hunique z
      simpa only [Q] using hz
    have hqjShort : ∀ j, PParabolic.IsPParabolic p
        (Q ×ˢ Ioo a c) (qj j) := by
      intro j
      have hcontj : ContinuousOn (qj j) (Q ×ˢ Ioo a b) :=
        (hqjClosed j).mono (Set.prod_mono subset_closure Ioo_subset_Icc_self)
      have hfullj : PParabolic.IsPParabolic p (Q ×ˢ Ioo a b) (qj j) :=
        ⟨hcontj,(hqj j).2⟩
      exact PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open p (Q ×ˢ Ioo a b) (Q ×ˢ Ioo a c)
        (Set.prod_mono subset_rfl (Ioo_subset_Ioo le_rfl hcb.le)) (qj j) hfullj
    have hqjClosedQ (j : ℕ) :
        ContinuousOn (qj j) (closure Q ×ˢ Icc a b) := by
      simpa only [Q] using hqjClosed j
    have hqjCshort (j : ℕ) :
        ContinuousOn (qj j) (closure Q ×ˢ Icc a c) := by
      exact (hqjClosedQ j).mono (by
        intro z hz
        exact ⟨hz.1, ⟨hz.2.1, le_trans hz.2.2 hcb.le⟩⟩)
    have hboundaryClose : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j, J ≤ j →
        ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a c,
          |qj j z-w z| < ε := by
      intro ε hε
      have htail := Metric.tendstoUniformlyOn_iff.mp hshortData.2 ε hε
      obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp htail
      refine ⟨J,?_⟩
      intro j hj z hz
      have hzFull : z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a b := by
        rcases hz with hz | hz
        · exact Or.inl hz
        · exact Or.inr ⟨hz.1,⟨hz.2.1,hz.2.2.trans hcb.le⟩⟩
      have hzF : z ∈ closure D ×ˢ Icc a c := by
        rcases hz with hz | hz
        · rcases hz with ⟨hx,ht⟩
          have hta : z.2 = a := Set.mem_singleton_iff.mp ht
          exact ⟨hQclsub hx,by rw [hta]; exact ⟨le_rfl,hac.le⟩⟩
        · exact ⟨hQclsub (frontier_subset_closure hz.1),hz.2⟩
      have hindex : j ≤ j*N+i.val := by
        calc
          j = j*1 := by simp
          _ ≤ j*N := Nat.mul_le_mul_left j (Nat.succ_le_of_lt hN)
          _ ≤ j*N+i.val := Nat.le_add_right _ _
      have hdist := hJ (j*N+i.val) (hj.trans hindex) z hzF
      rw [hqjBoundary j z hzFull]
      simpa only [Real.dist_eq, abs_sub_comm] using hdist
    have hqjEqState : ∀ j z, z ∈ closure Q ×ˢ Icc a c →
        qj j z = (states (j*N+i.val+1)).value z := by
      intro j z hz
      by_cases hx : z.1 ∈ Q
      · by_cases ht : z.2 = a
        · have hzP : z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b) := by
            exact Or.inl ⟨hQclsub hz.1,Set.mem_singleton_iff.mpr ht⟩
          have hpre := (hstates (j*N+i.val)).2.2.2.2.1 z hzP
          have hpost := (hstates (j*N+i.val+1)).2.2.2.2.1 z hzP
          have hzFull : z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a b :=
            Or.inl ⟨hz.1,Set.mem_singleton_iff.mpr ht⟩
          rw [hqjBoundary j z hzFull,hpre,hpost]
        · have htlo : a < z.2 := lt_of_le_of_ne hz.2.1 (Ne.symm ht)
          have hqActive' := hqjActive j z ⟨hx,htlo,hz.2.2.trans_lt hcb⟩
          exact hqActive'.symm
      · have hzFull : z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a b := by
          have hfront : z.1 ∈ frontier Q := by
            rw [frontier, hQopen.interior_eq]
            exact ⟨hz.1,hx⟩
          exact Or.inr ⟨hfront,⟨hz.2.1,hz.2.2.trans hcb.le⟩⟩
        have hboxIndex :
            (⟨(j*N+i.val)%N,Nat.mod_lt _ hN⟩ : Fin N) = i := by
          apply Fin.ext
          simp [Nat.add_mod,Nat.mod_eq_of_lt i.isLt]
        have hx' : z.1 ∉ PParabolic.Analysis.Comparison.spatialBox
            (lo (⟨(j*N+i.val)%N,Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨(j*N+i.val)%N,Nat.mod_lt _ hN⟩ : Fin N)) := by
          simpa only [hboxIndex] using hx
        have houtside :=
          (Classical.choose_spec (hcycle (j*N+i.val))).2.2.2.2.2.2 z hx'
        rw [hqjBoundary j z hzFull]
        exact houtside.symm
    have hboxBounded : Bornology.IsBounded Q :=
      (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo i) (hi i)).isBounded.subset subset_closure
    have hweakQjSub (j : ℕ) : PParabolic.IsWeakSubsolution p
        (Q ×ˢ Ioo a c) (qj j) :=
      dc4_solution_subsolution p _ _ (hqjShort j).2
    have hweakQSuper : PParabolic.IsWeakSupersolution p
        (Q ×ˢ Ioo a c) q := dc4_solution_supersolution p _ q hqWeakShort
    have hlateComp : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j, J ≤ j →
        (∀ z ∈ closure Q ×ˢ Icc a c, qj j z ≤ q z+ε) ∧
        (∀ z ∈ closure Q ×ˢ Icc a c, q z-ε ≤ qj j z) := by
      intro ε hε
      obtain ⟨J,hclose⟩ := hboundaryClose ε hε
      refine ⟨J,?_⟩
      intro j hj
      constructor
      · intro z hz
        have hbd : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a c,
            qj j y ≤ q y+ε := by
          intro y hy
          have hyclose := hclose j hj y hy
          have hqData' := hqBoundary y hy
          rw [hqData']
          have := (abs_lt.mp hyclose).2
          linarith
        have hQopen : IsOpen Q := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo i) (hi i)
        exact PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p Q hQopen hboxBounded a c hac
          (qj j) (fun z => q z+ε)
          (hqjCshort j)
          (hqCshort.add continuousOn_const) (hweakQjSub j)
          (PParabolic.Dirichlet.Comparison.supersolution_add_const_on_cylinder hweakQSuper ε)
          hbd z hz
      · intro z hz
        have hbd : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a c,
            q y-ε ≤ qj j y := by
          intro y hy
          have hyclose := hclose j hj y hy
          have hqData' := hqBoundary y hy
          rw [hqData']
          have := (abs_lt.mp hyclose).1
          linarith
        have hQopen : IsOpen Q := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo i) (hi i)
        exact PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p Q hQopen hboxBounded a c hac
          (fun z => q z-ε) (qj j)
          (hqCshort.sub continuousOn_const)
          (hqjCshort j)
          (PParabolic.Supersolutions.Comparison.subsolution_add_const_on_cylinder
            (dc4_solution_subsolution p _ q hqWeakShort) (-ε))
          (dc4_solution_supersolution p _ _ (hqjShort j).2)
          hbd z hz
    have hlateStateComp : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j, J ≤ j →
        (∀ z ∈ closure Q ×ˢ Icc a c,
          (states (j*N+i.val+1)).value z ≤ q z+ε) ∧
        (∀ z ∈ closure Q ×ˢ Icc a c,
          q z-ε ≤ (states (j*N+i.val+1)).value z) := by
      intro ε hε
      obtain ⟨J,hJ⟩ := hlateComp ε hε
      refine ⟨J,?_⟩
      intro j hj
      constructor <;> intro z hz
      · rw [← hqjEqState j z hz]
        exact (hJ j hj).1 z hz
      · rw [← hqjEqState j z hz]
        exact (hJ j hj).2 z hz
    exact ⟨q,hqCshort,hqWeakShort,hqBoundary,hlateStateComp,hqWshort,hweakW⟩
  let Ω0 : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a b
  let C : Fin N → Set (PParabolic.Space n × ℝ) := fun i =>
    PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b
  have hΩ0open : IsOpen Ω0 := by
    dsimp [Ω0]
    exact hDopen.prod isOpen_Ioo
  have hcover : Ω0 ⊆ ⋃ i, C i := by
    intro z hz
    have hzi : z.1 ∈ ⋃ i, PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) := by
      simpa only [hDbox] using hz.1
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzi
    exact mem_iUnion.mpr ⟨i, ⟨hi,hz.2⟩⟩
  have hCU (i : Fin N) : C i ⊆ Ω0 := by
    intro z hz
    exact ⟨by
      rw [hDbox]
      exact Set.mem_iUnion.mpr ⟨i,hz.1⟩, hz.2⟩
  have hlocBound : ∀ z ∈ Ω0,
      ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
        ∃ M : ℝ, ∀ y ∈ V ∩ Ω0, |w y| ≤ M := by
    intro z hz
    have hcontAt := (hcontinuousOpen z hz).continuousAt (hΩ0open.mem_nhds hz)
    obtain ⟨r,hr,hnear⟩ := Metric.continuousAt_iff.mp hcontAt 1 (by norm_num)
    refine ⟨Metric.ball z r,Metric.ball_mem_nhds z hr,|w z|+1,?_⟩
    intro y hy
    have hnear' := hnear (Metric.mem_ball.mp hy.1)
    rw [Real.dist_eq] at hnear'
    have htri : |w y| ≤ |w y-w z|+|w z| := by
      calc
        |w y| = |(w y-w z)+w z| := by congr 1; ring
        _ ≤ |w y-w z|+|w z| := abs_add_le _ _
    linarith [abs_lt.mp hnear']
  have hlocalRaw : ∀ i : Fin N,
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (C i) w G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (C i),
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G φ z ∂volume.restrict (C i)) = 0 := by
    intro i
    let ρ : ℝ := (b-a)/2
    have hρ : 0 < ρ := by dsimp [ρ]; linarith
    have hρlt : ρ < b-a := by dsimp [ρ]; linarith
    obtain ⟨q,_hqC,hqWeak,_hqBoundary,_hlate,_heq,_hweakFull⟩ :=
      hlimitBox i ρ hρ hρlt
    exact (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.weakSolution_iff_exists_raw_equation p (C i) w).mp
      (by simpa only [C] using _hweakFull)
  choose G hG using hlocalRaw
  obtain ⟨_H,hRawGlobal,_hGradientAgreement,hProfiles⟩ :=
    PParabolic.Obstacle.Internal.LocalEnergy.Weak.locally_bounded_energy_and_profiles_of_cover_source
      p hΩ0open w hlocBound C (fun i =>
        (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo i) (hi i)).prod isOpen_Ioo) hCU hcover G
      (fun i => (hG i).1)
  have hweakGlobal := dc4_weak_solution_local_cover p hΩ0open w hProfiles
    C (fun i => (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo i) (hi i)).prod isOpen_Ioo)
    hCU hcover G hG
  refine ⟨M, B, hN, v₀, states, H₀, w, hB, hH₀C, hH₀weak, hH₀bd,
    hstateLe, hv₀le, hwsup, hwBounds, hstateMono, hcycle,
    hboxClaims, hcontinuousOpen, hboundary, hshort, hlimitBox, hweakGlobal,
    hv₀lower, hv₀C, hv₀weak, hv₀below, hv₀bound, hstates0, ⟨hKDR9,hbeta0,hbeta1,htheta0,htheta1,hDR9contract,hDR9zero⟩, ?_⟩
  exact hDR9Applications


private theorem dc4_solution_bound_source {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ KDR9 betaDR9 thetaDR9 : ℝ,
      (0 < KDR9 ∧ 0 < betaDR9 ∧ betaDR9 < 1 ∧ 0 < thetaDR9 ∧ thetaDR9 < 1 ∧
    (∀ (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
      (u : PParabolic.Space n × ℝ → ℝ) (_hu : PParabolic.IsWeakSolution p U u)
      (y : PParabolic.Space n) (e m r omega : ℝ) (_hr : 0 < r) (_homega : 0 < omega),
      let H : ℝ := KDR9 * omega ^ (2-p.val) * r ^ p.val
      (hcover : closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y) ×ˢ Icc (e-H) e ⊆ U) →
      (∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e),
        m ≤ u z ∧ u z ≤ m+omega) →
      ∃ a b : ℝ, b-a=thetaDR9*omega ∧
        ∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-betaDR9*H) e),
          a ≤ u z ∧ u z ≤ b) ∧
    (∀ (u : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n) (e m r H : ℝ),
      0 < r → 0 < H →
      (∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e), m ≤ u z ∧ u z ≤ m) →
      ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-betaDR9*H) e), u z = m)) ∧
      ∀ {N : ℕ} (lo hi : Fin N → PParabolic.Space n) (_hbox : ∀ j i, lo j i < hi j i)
    (_hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n)) (_hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (_hDne : D.Nonempty) (a b : ℝ) (_hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (_hKU : closure (D ×ˢ Ioo a b) ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (_hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ)
    (_hc : ContinuousOn h (closure D ×ˢ Icc a b))
    (_hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      (h z : EReal) ≤ u z)
    (δ : ℝ) (_hδ : 0 < δ),
        ∃ M B : ℝ, ∃ hN : 0 < N, ∃ v₀ : PParabolic.Space n × ℝ → ℝ,
      ∃ states : ℕ → PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b B
        (fun z => min (u z) (M : EReal)) v₀
        ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)),
      ∃ H₀ w : PParabolic.Space n × ℝ → ℝ,
        0 ≤ B ∧
        ContinuousOn H₀ (closure D ×ˢ Icc a b) ∧
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) H₀ ∧
        (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
          H₀ z = v₀ z) ∧
        (∀ k z, z ∈ closure D ×ˢ Icc a b → (states k).value z ≤ H₀ z) ∧
        (∀ z ∈ closure D ×ˢ Icc a b, v₀ z ≤ H₀ z) ∧
        (∀ z ∈ closure D ×ˢ Icc a b,
          w z = sSup (Set.range fun k => (states k).value z)) ∧
        (∀ z ∈ closure D ×ˢ Icc a b, v₀ z ≤ w z ∧ w z ≤ H₀ z) ∧
      (∀ k z, z ∈ closure D ×ˢ Icc a b →
        (states k).value z ≤ (states (k+1)).value z) ∧
      (∀ k, ∃ q : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox
          (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))) ×ˢ Icc a b) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioo a b) q ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) a b,
          q z = (states k).value z) ∧
        (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox
          (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))) ×ˢ Icc a b, |q z| ≤ B) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioo a b,
          (q z : EReal) ≤ min (u z) (M : EReal)) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioc a b,
          (states (k+1)).value z = q z) ∧
        (∀ z, z.1 ∉ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) →
          (states (k+1)).value z = (states k).value z)) ∧
      (∀ i : Fin N, ∃ q : ℕ → PParabolic.Space n × ℝ → ℝ,
        (∀ j, ContinuousOn (q j) (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) ∧
          PParabolic.IsWeakSolution p
            (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) (q j)) ∧
        (∀ j, ContinuousOn (q j) (closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a b)) ∧
        (∀ j z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a b →
          q j z = (states (j*N+i.val)).value z) ∧
        (∀ j z, z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b → |q j z| ≤ B) ∧
        (∀ j z, z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b →
          (states (j*N+i.val+1)).value z = q j z) ∧
        (∀ z, z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b →
          Tendsto (fun j => q j z) atTop (𝓝 (w z))) ∧
        (∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j, ContinuousOn (v j) (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) ∧
            v j =ᵐ[volume.restrict (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b)] q j) ∧
          (∀ j x, x ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b → v j x = q j x) ∧
          (∀ F : Set (PParabolic.Space n × ℝ), IsCompact F →
            F ⊆ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b →
            ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
              ∀ j x, x ∈ F → ∀ y, y ∈ F →
                dist x y < η → |q j x-q j y| < ε)) ∧
        (∀ F : Set (PParabolic.Space n × ℝ), IsCompact F →
          F ⊆ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b →
          TendstoUniformlyOn q w atTop F) ∧
        ContinuousOn w (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b)) ∧
      ContinuousOn w (D ×ˢ Ioo a b) ∧
      (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), w z = v₀ z) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < b-a →
        ContinuousOn w (closure D ×ˢ Icc a (b-ρ)) ∧
        TendstoUniformlyOn (fun k => (states k).value) w atTop
          (closure D ×ˢ Icc a (b-ρ))) ∧
      (∀ i : Fin N, ∀ ρ : ℝ, 0 < ρ → ρ < b-a →
        ∃ q : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a (b-ρ)) ∧
          PParabolic.IsWeakSolution p
            (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a (b-ρ)) q ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a (b-ρ), q z = w z) ∧
          (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j, J ≤ j →
            (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a (b-ρ),
              (states (j*N+i.val+1)).value z ≤ q z+ε) ∧
            (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a (b-ρ),
              q z-ε ≤ (states (j*N+i.val+1)).value z)) ∧
          (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a (b-ρ),
            w z = q z) ∧
          PParabolic.IsWeakSolution p
            (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b) w) ∧
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) w ∧
      (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
        h z-δ ≤ v₀ z) ∧
      ContinuousOn v₀ (closure D ×ˢ Icc a b) ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v₀ ∧
      (∀ z ∈ closure D ×ˢ Icc a b, (v₀ z : EReal) ≤ min (u z) (M : EReal)) ∧
      (∀ z ∈ closure D ×ˢ Icc a b, |v₀ z| ≤ B) ∧
      (states 0).value = v₀ ∧
      (0 < KDR9 ∧ 0 < betaDR9 ∧ betaDR9 < 1 ∧ 0 < thetaDR9 ∧ thetaDR9 < 1 ∧
    (∀ (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
      (u : PParabolic.Space n × ℝ → ℝ) (_hu : PParabolic.IsWeakSolution p U u)
      (y : PParabolic.Space n) (e m r omega : ℝ) (_hr : 0 < r) (_homega : 0 < omega),
      let H : ℝ := KDR9 * omega ^ (2-p.val) * r ^ p.val
      (hcover : closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y) ×ˢ Icc (e-H) e ⊆ U) →
      (∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e),
        m ≤ u z ∧ u z ≤ m+omega) →
      ∃ a b : ℝ, b-a=thetaDR9*omega ∧
        ∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-betaDR9*H) e),
          a ≤ u z ∧ u z ≤ b) ∧
    (∀ (u : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n) (e m r H : ℝ),
      0 < r → 0 < H →
      (∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e), m ≤ u z ∧ u z ≤ m) →
      ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-betaDR9*H) e), u z = m)) ∧
                  (∀ k : ℕ, ∃ q : PParabolic.Space n × ℝ → ℝ,
              PParabolic.IsWeakSolution p
                (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
                  (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioo a b) q ∧
              (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
                  (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioo a b,
                (states (k+1)).value z = q z) ∧
              (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
                  (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))) ×ˢ Icc a b,
                |q z| ≤ B) ∧
              (∀ (y : PParabolic.Space n) (e m r omega : ℝ), 0 < r → 0 < omega →
                let H : ℝ := KDR9 * omega ^ (2-p.val) * r ^ p.val
                closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y) ×ˢ Icc (e-H) e ⊆
                  (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
                    (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioo a b) →
                (∀ᵐ z ∂volume.restrict
                  (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e),
                  m ≤ q z ∧ q z ≤ m+omega) →
                ∃ a₀ b₀ : ℝ, b₀-a₀=thetaDR9*omega ∧
                  ∀ᵐ z ∂volume.restrict
                    (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-betaDR9*H) e),
                    a₀ ≤ q z ∧ q z ≤ b₀) ∧
              (∀ (y : PParabolic.Space n) (e m r H : ℝ), 0 < r → 0 < H →
                (∀ᵐ z ∂volume.restrict
                  (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e),
                  m ≤ q z ∧ q z ≤ m) →
                ∀ᵐ z ∂volume.restrict
                  (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*r) y ×ˢ Ioo (e-betaDR9*H) e), q z = m)) := by
  rcases dc4_dr9_intrinsic_constants hn p with
    ⟨KDR9,betaDR9,thetaDR9,hKDR9,hbeta0,hbeta1,htheta0,htheta1,
      hDR9contract,hDR9zero⟩
  let hDR9Fixed : dc4_dr9_fixed_contract (n := n) p KDR9 betaDR9 thetaDR9 :=
    ⟨hKDR9,hbeta0,hbeta1,htheta0,htheta1,hDR9contract,hDR9zero⟩
  refine ⟨KDR9,betaDR9,thetaDR9,hDR9Fixed,?_⟩
  intro N lo hi hbox hfaces D hDbox hDne a b hab U hU hKU u hu h hc hbd δ hδ
  exact dc4_solution_bound_for_data hn p KDR9 betaDR9 thetaDR9 hDR9Fixed
    lo hi hbox hfaces D hDbox hDne a b hab U hU hKU u hu h hc hbd δ hδ




/-- Comparison of the fixed seed and its limiting weak solution on every
shortened cylinder, followed by the source's two limiting passages. -/
private theorem dc4_final_comparison {n N : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n)) (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (a b : ℝ) (hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hKU : closure (D ×ˢ Ioo a b) ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ)
    (hc : ContinuousOn h (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      (h z : EReal) ≤ u z)
    (hsol : PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) h)

 :
    ((D.Nonempty → ∀ δ : ℝ, 0 < δ →
      ∃ v₀ w : PParabolic.Space n × ℝ → ℝ,
        (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
          h z - δ ≤ v₀ z ∧ w z = v₀ z) ∧
        ContinuousOn w (D ×ˢ Ioo a b) ∧
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) w ∧
        (∀ ρ : ℝ, 0 < ρ → ρ < b-a →
          ContinuousOn (fun z => h z - δ) (closure D ×ˢ Icc a (b-ρ)) ∧
          PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b-ρ))
            (fun z => h z - δ) ∧
          ContinuousOn w (closure D ×ˢ Icc a (b-ρ)) ∧
          PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b-ρ)) w ∧
          (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a (b-ρ)),
            h z - δ ≤ w z) ∧
          (∀ z ∈ closure D ×ˢ Icc a (b-ρ), h z - δ ≤ w z)) ∧
        (∀ z ∈ D ×ˢ Ioo a b, (w z : EReal) ≤ u z) ∧
        (∀ z ∈ D ×ˢ Ioo a b, ((h z - δ : ℝ) : EReal) ≤ u z)) ∧
      ∀ z ∈ D ×ˢ Ioo a b, (h z : EReal) ≤ u z) := by
  classical
  have hDopen : IsOpen D := by
    rw [hDbox]
    exact isOpen_iUnion (fun i => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo i) (hi i))
  have hDbounded : Bornology.IsBounded D := by
    rw [hDbox]
    exact Bornology.isBounded_iUnion.mpr (fun i =>
      (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo i) (hi i)).isBounded.subset subset_closure)
  have hcompare : D.Nonempty → ∀ δ : ℝ, 0 < δ →
      ∃ v₀ w : PParabolic.Space n × ℝ → ℝ,
        (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
          h z - δ ≤ v₀ z ∧ w z = v₀ z) ∧
        ContinuousOn w (D ×ˢ Ioo a b) ∧
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) w ∧
        (∀ ρ : ℝ, 0 < ρ → ρ < b-a →
          ContinuousOn (fun z => h z - δ) (closure D ×ˢ Icc a (b-ρ)) ∧
          PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b-ρ))
            (fun z => h z - δ) ∧
          ContinuousOn w (closure D ×ˢ Icc a (b-ρ)) ∧
          PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b-ρ)) w ∧
          (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a (b-ρ)),
            h z - δ ≤ w z) ∧
          (∀ z ∈ closure D ×ˢ Icc a (b-ρ), h z - δ ≤ w z)) ∧
        (∀ z ∈ D ×ˢ Ioo a b, (w z : EReal) ≤ u z) ∧
        (∀ z ∈ D ×ˢ Ioo a b, ((h z - δ : ℝ) : EReal) ≤ u z) := by
    intro hDne δ hδ
    rcases dc4_solution_bound_source hn p with
      ⟨KDR9,betaDR9,thetaDR9,_hDR9Fixed,hForData⟩
    obtain ⟨M,B,hN,v₀,states,H₀,w,hB,hH₀C,hH₀weak,hH₀bd,
      hstateLe,hv₀le,hwsup,hwBounds,hstateMono,hcycle,hboxClaims,
      hcontinuousOpen,hboundary,hshort,hlimitBox,hweakGlobal,hv₀lower,
      _hv₀C,_hv₀weak,_hv₀below,_hv₀bound,_hstates0,_hDR9Fixed,_hDR9Applications⟩ :=
      hForData lo hi hbox hfaces D hDbox hDne a b hab U hU hKU u hu h hc hbd δ hδ
    have hwleu : ∀ z ∈ D ×ˢ Ioo a b, (w z : EReal) ≤ u z := by
      intro z hz
      have hzK : z ∈ closure D ×ˢ Icc a b := by
        exact ⟨subset_closure hz.1, ⟨hz.2.1.le,hz.2.2.le⟩⟩
      have hzU : z ∈ U := hKU (subset_closure hz)
      have huBot : u z ≠ ⊥ := hu.2.1 z hzU
      by_cases huTop : u z = ⊤
      · rw [huTop]
        exact le_top
      · have hcast : ((u z).toReal : EReal) = u z :=
          EReal.coe_toReal huTop huBot
        have hstateReal : ∀ k : ℕ, (states k).value z ≤ (u z).toReal := by
          intro k
          have hclip := (states k).below z
            ⟨subset_closure hz.1,hz.2.1.le,hz.2.2⟩
          have hstateE : ((states k).value z : EReal) ≤ u z :=
            hclip.trans (min_le_left (u z) (M : EReal))
          rw [← hcast] at hstateE
          exact EReal.coe_le_coe_iff.mp hstateE
        have hbounded : BddAbove (Set.range (fun k : ℕ => (states k).value z)) :=
          ⟨(u z).toReal, by
            rintro r ⟨k,rfl⟩
            exact hstateReal k⟩
        have hsup : sSup (Set.range (fun k : ℕ => (states k).value z)) ≤
            (u z).toReal :=
          csSup_le (Set.range_nonempty _) (by
            rintro r ⟨k,rfl⟩
            exact hstateReal k)
        have hwreal : w z ≤ (u z).toReal := by
          rw [hwsup z hzK]
          exact hsup
        rw [← hcast]
        exact EReal.coe_le_coe_iff.mpr hwreal
    have hshortCompare : ∀ ρ : ℝ, 0 < ρ → ρ < b-a →
        ContinuousOn (fun z => h z - δ) (closure D ×ˢ Icc a (b-ρ)) ∧
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b-ρ))
          (fun z => h z - δ) ∧
        ContinuousOn w (closure D ×ˢ Icc a (b-ρ)) ∧
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b-ρ)) w ∧
        (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a (b-ρ)),
          h z - δ ≤ w z) ∧
        (∀ z ∈ closure D ×ˢ Icc a (b-ρ), h z - δ ≤ w z) := by
      intro ρ hρ hρlt
      let c := b-ρ
      have hac : a < c := by dsimp [c]; linarith
      have hcb : c < b := by dsimp [c]; linarith
      have hsolCylinder : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) h := by
        simpa only [PParabolic.spaceTimeCylinder] using hsol
      have hminusFullCylinder : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b)
          (fun z => h z - δ) := by
        simpa only [sub_eq_add_neg] using
          PParabolic.Obstacle.Internal.Comparison.weak_solution_add_constant_source hsolCylinder (-δ)
      have hminusFull : PParabolic.IsWeakSolution p
          (D ×ˢ Ioo a b) (fun z => h z - δ) := by
        simpa only [PParabolic.spaceTimeCylinder] using hminusFullCylinder
      have hhPar : PParabolic.IsPParabolic p (D ×ˢ Ioo a b)
          (fun z => h z - δ) :=
        ⟨(hc.sub continuousOn_const).mono
            (Set.prod_mono subset_closure Ioo_subset_Icc_self),hminusFull⟩
      have hhParShort := PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open p (D ×ˢ Ioo a b)
        (D ×ˢ Ioo a c)
        (Set.prod_mono subset_rfl (Ioo_subset_Ioo le_rfl hcb.le))
        (fun z => h z-δ) hhPar
      have hminusShort : PParabolic.IsWeakSolution p
          (D ×ˢ Ioo a c) (fun z => h z - δ) := hhParShort.2
      have hwPar : PParabolic.IsPParabolic p (D ×ˢ Ioo a b) w :=
        ⟨hcontinuousOpen,hweakGlobal⟩
      have hwParShort := PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open p (D ×ˢ Ioo a b)
        (D ×ˢ Ioo a c)
        (Set.prod_mono subset_rfl (Ioo_subset_Ioo le_rfl hcb.le)) w hwPar
      have hwShort : PParabolic.IsWeakSolution p (D ×ˢ Ioo a c) w :=
        hwParShort.2
      have hshortCont := (hshort ρ hρ hρlt).1
      have hminusCont : ContinuousOn (fun z => h z - δ)
          (closure D ×ˢ Icc a c) :=
        (hc.sub continuousOn_const).mono
          (Set.prod_mono subset_rfl (Icc_subset_Icc le_rfl hcb.le))
      let P : Set (PParabolic.Space n × ℝ) :=
        (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
      have hboundaryOrder : ∀ z ∈
          (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a c),
          h z - δ ≤ w z := by
        intro z hz
        have hzP : z ∈ P := by
          rcases hz with hz | hz
          · exact Or.inl hz
          · exact Or.inr ⟨hz.1,⟨hz.2.1,le_trans hz.2.2 hcb.le⟩⟩
        calc
          h z - δ ≤ v₀ z := hv₀lower z hzP
          _ = w z := (hboundary z hzP).symm
      have hDopen : IsOpen D := hDopen
      have hcomparison := PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p D hDopen hDbounded
        a c hac (fun z => h z-δ) w hminusCont hshortCont
        (dc4_solution_subsolution p _ _ hminusShort)
        (dc4_solution_supersolution p _ w hwShort) hboundaryOrder
      have hboundaryReduced := hboundaryOrder
      have horder : ∀ z ∈ closure D ×ˢ Icc a c, h z-δ ≤ w z := by
        exact hcomparison
      exact ⟨hminusCont,hminusShort,hshortCont,hwShort,
        hboundaryReduced,horder⟩
    have hminusLeU : ∀ z ∈ D ×ˢ Ioo a b,
        ((h z-δ : ℝ) : EReal) ≤ u z := by
      intro z hz
      let ρ := (b-z.2)/2
      have hρ : 0 < ρ := by dsimp [ρ]; linarith [hz.2.2]
      have hρlt : ρ < b-a := by dsimp [ρ]; linarith [hz.2.1]
      have hcap : z.2 ≤ b-ρ := by dsimp [ρ]; linarith [hz.2.2]
      have horder := (hshortCompare ρ hρ hρlt).2.2.2.2.2
        z ⟨subset_closure hz.1,⟨hz.2.1.le,hcap⟩⟩
      have hminusW : ((h z-δ : ℝ) : EReal) ≤ (w z : EReal) :=
        EReal.coe_le_coe_iff.mpr horder
      exact hminusW.trans (hwleu z hz)
    refine ⟨v₀,w,?_,hcontinuousOpen,hweakGlobal,hshortCompare,hwleu,hminusLeU⟩
    intro z hz
    exact ⟨hv₀lower z hz,hboundary z hz⟩
  have hparent : ∀ z ∈ D ×ˢ Ioo a b, (h z : EReal) ≤ u z := by
    intro z hz
    by_cases hDne : D.Nonempty
    · have hcompareδ := hcompare hDne
      have huBot : u z ≠ ⊥ := hu.2.1 z (hKU (subset_closure hz))
      by_cases huTop : u z = ⊤
      · rw [huTop]
        exact le_top
      · have hcast : ((u z).toReal : EReal) = u z :=
          EReal.coe_toReal huTop huBot
        have hforall : ∀ δ : ℝ, 0 < δ → h z - δ ≤ (u z).toReal := by
          intro δ hδ
          obtain ⟨v₀,w,_hboundary,_hcont,_hweak,_hshort,_hwleu,hminusU⟩ :=
            hcompareδ δ hδ
          have hδU := hminusU z hz
          rw [← hcast] at hδU
          exact EReal.coe_le_coe_iff.mp hδU
        have hreal : h z ≤ (u z).toReal := by
          by_contra hnot
          have hgt : (u z).toReal < h z := lt_of_not_ge hnot
          let δ := (h z-(u z).toReal)/2
          have hδ : 0 < δ := by dsimp [δ]; linarith
          have := hforall δ hδ
          dsimp [δ] at this
          linarith
        rw [← hcast]
        exact EReal.coe_le_coe_iff.mpr hreal
    · have hDempty : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hDne
      have hfalse : False := by simp [hDempty] at hz
      exact hfalse.elim
  exact ⟨hcompare,hparent⟩

/-- The finite-union comparison theorem for the original obstacle and source
data, obtained by composing the seed, iterates, and shortened-cylinder limit. -/
theorem _root_.PParabolic.IsWeakSolution.le_of_isSuperparabolic {n N : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n)) (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (a b : ℝ) (hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hKU : closure (D ×ˢ Ioo a b) ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ)
    (hc : ContinuousOn h (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      (h z : EReal) ≤ u z)
    (hsol : PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) h)

 :
    ∀ z ∈ D ×ˢ Ioo a b, (h z : EReal) ≤ u z := by
  exact (Wiener.Resolutivity.Dirichlet.dc4_final_comparison hn p lo hi hbox hfaces D hDbox a b hab
    U hU hKU u hu h hc hbd hsol).2


end Wiener.Resolutivity.Dirichlet
end
