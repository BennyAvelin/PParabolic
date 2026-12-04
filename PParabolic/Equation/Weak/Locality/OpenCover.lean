/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.API.ExplicitGradientWeakSolutions

import PParabolic.Equation.Weak.DomainLocality
import PParabolic.Equation.Weak.WeakTruncation
import PParabolic.Equation.Weak.Basic.Restriction
import PParabolic.Equation.Weak.RawEnergyAdapters
import PParabolic.Equation.Weak.Affine.OpenDomainAddConstant

/-! # Weak equations on open covers

Local weak solutions with a coherent Sobolev gradient assemble across an open
cover. Restriction, representative changes, constant shifts and cover assembly
for the weak equation are collected here.-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false
noncomputable section

open MeasureTheory Set
open scoped Topology ENNReal ContDiff

namespace PParabolic.IsWeakSolution

/-- A weak solution on an open set follows from local raw energy data and
vanishing weak-equation integrals on an open cover.-/
theorem of_open_cover {n : ℕ} (p : Exponent)
    {U : Set (Space n × ℝ)} (hU : IsOpen U) (u : Space n × ℝ → ℝ)
    (hu : Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u)
    {ι : Type*} (C : ι → Set (Space n × ℝ))
    (hC : ∀ i, IsOpen (C i)) (hCU : ∀ i, C i ⊆ U)
    (hcover : U ⊆ ⋃ i, C i) (G : ι → Space n × ℝ → HilbertVec n)
    (hlocal : ∀ i,
      Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (C i) u (G i) ∧
      ∀ φ : Analysis.smoothTestSubmodule (C i),
        (∫ y in C i, Equation.LocalEnergy.Weak.weakIntegrand p u (G i) φ y) = 0) :
    IsWeakSolution p U u := by
  classical
  obtain ⟨J, hJm, hJE, _, _⟩ :=
    Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU u hu
  have hJ : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u J :=
    ⟨hJm, fun D hD a b hab hc hs => (hJE D hD a b hab hc hs).1⟩
  refine ⟨hu, J, hJ, ?_⟩
  intro φ
  have hcvr : tsupport φ.val ⊆ ⋃ i, C i := φ.property.2.2.trans hcover
  obtain ⟨s, hs⟩ := φ.property.2.1.elim_finite_subcover C hC hcvr
  let I := {i : ι // i ∈ s}
  let _ : Fintype I := inferInstanceAs (Fintype {i : ι // i ∈ s})
  obtain ⟨R, _, hR⟩ := φ.property.2.1.isBounded.exists_pos_norm_lt
  let W : I → Set (Space n × ℝ) := fun i => C i.val ∩ Metric.ball 0 R
  have hWcover : tsupport φ.val ⊆ ⋃ i : I, W i := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hs hy)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hyi, by
      rw [Metric.mem_ball, dist_zero_right]
      exact hR y hy⟩
  obtain ⟨χ, hχ, hcχ, hsχ, _hχ0, hχ1⟩ :=
    Equation.Internal.LocalEnergy.Weak.exists_joint_finite_smooth_partition
      φ.property.2.1 W
      (fun i => (hC i.val).inter Metric.isOpen_ball)
      (fun _ => Metric.isBounded_ball.subset inter_subset_right) hWcover
  let ψ : I → Space n × ℝ → ℝ := fun i y => χ i y * φ.val y
  have hψ (i : I) : ContDiff ℝ (⊤ : ℕ∞) (ψ i) := (hχ i).mul φ.property.1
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
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (C i.val) u J := by
    refine ⟨hJ.1.mono_measure
      (Measure.restrict_mono (hCU i.val) le_rfl), ?_⟩
    intro D hD a b hab hc hsD
    exact hJ.2 D hD a b hab hc (hsD.trans (hCU i.val))
  have hEq (i : I) : J =ᵐ[volume.restrict (C i.val)] (G i.val) := by
    obtain ⟨_, _, _, _, huniq⟩ :=
      Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient
        p (hC i.val) u (hlocal i.val).1.localBochnerSobolev
    exact (huniq J (hJlocal i).1 (hJlocal i).2).1.symm.trans
      (huniq (G i.val) (hlocal i.val).1.coherent.1
        (hlocal i.val).1.coherent.2).1
  have hpart (i : I) :
      Integrable (Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i)) volume ∧
      (∫ y, Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i) y ∂volume) = 0 := by
    let Ψ : Analysis.smoothTestSubmodule (C i.val) :=
      ⟨ψ i, hψ i, hcψ i, hsψ i⟩
    have heq : Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i) =ᵐ[volume.restrict (C i.val)]
        Equation.LocalEnergy.Weak.weakIntegrand p u (G i.val) (ψ i) := by
      filter_upwards [hEq i] with y hy
      simp only [Equation.LocalEnergy.Weak.weakIntegrand, hy]
    have hi := (hlocal i.val).1.integrable_weakIntegrand (hC i.val) Ψ
    have hiJ : Integrable
        (Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i))
        (volume.restrict (C i.val)) := hi.congr heq.symm
    have hsupp : Function.support
        (Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i)) ⊆ C i.val := by
      intro y hy
      by_contra hn
      exact hy (Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u J (ψ i) (fun hh => hn (hsψ i hh)))
    refine ⟨(integrableOn_iff_integrable_of_support_subset hsupp).mp hiJ, ?_⟩
    have hsign := (hlocal i.val).2 Ψ
    have hlocalEq :
        (∫ y in C i.val, Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i) y) =
          ∫ y in C i.val, Equation.LocalEnergy.Weak.weakIntegrand p u (G i.val) (ψ i) y :=
      integral_congr_ae heq
    have hglobalEq :
        (∫ y in C i.val, Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i) y) =
          ∫ y, Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i) y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      exact Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u J (ψ i) (fun hh => hy (hsψ i hh))
    rw [← hglobalEq, hlocalEq]
    exact hsign
  have hglobal :
      (∫ y in U, Equation.LocalEnergy.Weak.weakIntegrand p u J φ.val y) =
        ∫ y, Equation.LocalEnergy.Weak.weakIntegrand p u J φ.val y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
      p u J φ.val (fun hh => hy (φ.property.2.2 hh))
  rw [hglobal, ← hsum,
    Equation.Internal.LocalEnergy.Weak.weakIntegrand_sum_test p u J ψ
      (fun i => (hψ i).of_le (by simp)),
    integral_finsetSum _ (fun i _ => (hpart i).1)]
  exact Finset.sum_eq_zero (fun i _ => (hpart i).2)


end PParabolic.IsWeakSolution

namespace PParabolic.Equation

/-- Restriction to subsets, almost-everywhere congruence, fixed-gradient constant
shifts on cylinders, and open-cover gluing for weak subsolutions, supersolutions,
and solutions.
-/
theorem weak_equation_locality :
    (∀ {n : ℕ} (p : PParabolic.Exponent)
      {U V : Set (PParabolic.Space n × ℝ)} (u : PParabolic.Space n × ℝ → ℝ),
        V ⊆ U → PParabolic.IsWeakSupersolution p U u → PParabolic.IsWeakSupersolution p V u) ∧
    (∀ {n : ℕ} (p : PParabolic.Exponent)
      {U V : Set (PParabolic.Space n × ℝ)} (u : PParabolic.Space n × ℝ → ℝ),
        V ⊆ U → PParabolic.IsWeakSubsolution p U u → PParabolic.IsWeakSubsolution p V u) ∧
    (∀ {n : ℕ} (p : PParabolic.Exponent)
      {U V : Set (PParabolic.Space n × ℝ)} (u : PParabolic.Space n × ℝ → ℝ),
        V ⊆ U → PParabolic.IsWeakSolution p U u → PParabolic.IsWeakSolution p V u) ∧
    (∀ {n : ℕ} (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
      (u v : PParabolic.Space n × ℝ → ℝ),
        PParabolic.IsWeakSupersolution p U u →
        u =ᵐ[volume.restrict U] v → PParabolic.IsWeakSupersolution p U v) ∧
    (∀ {n : ℕ} (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
      (u v : PParabolic.Space n × ℝ → ℝ),
        PParabolic.IsWeakSubsolution p U u →
        u =ᵐ[volume.restrict U] v → PParabolic.IsWeakSubsolution p U v) ∧
    (∀ {n : ℕ} (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
      (u v : PParabolic.Space n × ℝ → ℝ),
        PParabolic.IsWeakSolution p U u →
        u =ᵐ[volume.restrict U] v → PParabolic.IsWeakSolution p U v) ∧
    (∀ {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
      {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
      {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (c : ℝ),
        PParabolic.IsWeakSupersolutionWith p (PParabolic.spaceTimeCylinder D a b) u G →
        PParabolic.IsWeakSupersolutionWith p (PParabolic.spaceTimeCylinder D a b)
          (fun y => u y + c) G) ∧
    (∀ {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
      {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
      {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (c : ℝ),
        PParabolic.IsWeakSubsolutionWith p (PParabolic.spaceTimeCylinder D a b) u G →
        PParabolic.IsWeakSubsolutionWith p (PParabolic.spaceTimeCylinder D a b)
          (fun y => u y + c) G) ∧
    (∀ {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
      {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
      {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (c : ℝ),
        PParabolic.IsWeakSolutionWith p (PParabolic.spaceTimeCylinder D a b) u G →
        PParabolic.IsWeakSolutionWith p (PParabolic.spaceTimeCylinder D a b)
          (fun y => u y + c) G) ∧
    (∀ {n : ℕ} (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
      (u : PParabolic.Space n × ℝ → ℝ), IsOpen U →
      (∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
        ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M) →
      ∀ {ι : Type*} (C : ι → Set (PParabolic.Space n × ℝ)),
        (∀ i, IsOpen (C i)) → (∀ i, C i ⊆ U) → U ⊆ ⋃ i, C i →
        ∀ (G : ι → PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          (∀ i, PParabolic.IsWeakSupersolutionWith p (C i) u (G i)) →
          PParabolic.IsWeakSupersolution p U u) ∧
    (∀ {n : ℕ} (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
      (u : PParabolic.Space n × ℝ → ℝ), IsOpen U →
      (∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
        ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M) →
      ∀ {ι : Type*} (C : ι → Set (PParabolic.Space n × ℝ)),
        (∀ i, IsOpen (C i)) → (∀ i, C i ⊆ U) → U ⊆ ⋃ i, C i →
        ∀ (G : ι → PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          (∀ i, PParabolic.IsWeakSubsolutionWith p (C i) u (G i)) →
          PParabolic.IsWeakSubsolution p U u) ∧
    (∀ {n : ℕ} (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
      (u : PParabolic.Space n × ℝ → ℝ), IsOpen U →
      (∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
        ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M) →
      ∀ {ι : Type*} (C : ι → Set (PParabolic.Space n × ℝ)),
        (∀ i, IsOpen (C i)) → (∀ i, C i ⊆ U) → U ⊆ ⋃ i, C i →
        ∀ (G : ι → PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          (∀ i, PParabolic.IsWeakSolutionWith p (C i) u (G i)) →
          PParabolic.IsWeakSolution p U u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n p U V u hVU hu
    exact PParabolic.IsWeakSupersolution.restrict p hVU u hu
  · intro n p U V u hVU hu
    exact PParabolic.IsWeakSubsolution.restrict p hVU u hu
  · intro n p U V u hVU hu
    obtain ⟨hloc, G, hG, heq⟩ := hu
    have hlocV :
        PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p V u := by
      refine ⟨hloc.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
      intro D hD a b hab hc hs
      exact hloc.2 D hD a b hab hc (hs.trans hVU)
    have hGV : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V u G := by
      refine ⟨hG.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
      intro D hD a b hab hc hs
      exact hG.2 D hD a b hab hc (hs.trans hVU)
    refine ⟨hlocV, G, hGV, ?_⟩
    intro φ
    let ψ : PParabolic.Analysis.smoothTestSubmodule U :=
      ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩
    have hzeroV (y : PParabolic.Space n × ℝ) (hy : y ∉ V) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u G φ.val (fun hh => hy (φ.property.2.2 hh))
    have hzeroU (y : PParabolic.Space n × ℝ) (hy : y ∉ U) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val y = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u G ψ.val (fun hh => hy (ψ.property.2.2 hh))
    have hV :
        (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
          ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val y := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzeroV,
        setIntegral_eq_integral_of_forall_compl_eq_zero hzeroU]
    rw [hV]
    exact heq ψ
  · intro n p U u v hu huv
    exact PParabolic.IsWeakSupersolution.congr_ae p hu huv
  · intro n p U u v hu huv
    exact PParabolic.IsWeakSubsolution.congr_ae p hu huv
  · intro n p U u v hu huv
    exact PParabolic.IsWeakSolution.congr_ae p hu huv
  · intro n p D a b u G c hu
    exact PParabolic.IsWeakSupersolutionWith.add_const hu c
  · intro n p D a b u G c hu
    exact PParabolic.IsWeakSubsolutionWith.add_const hu c
  · intro n p D a b u G c hu
    exact PParabolic.IsWeakSolutionWith.add_const hu c
  · intro n p U u hU hloc ι C hC hCU hcover G hlocal
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.isWeakSupersolution_of_open_cover p
      hU u hloc C hC hCU hcover G hlocal
  · intro n p U u hU hloc ι C hC hCU hcover G hlocal
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.isWeakSubsolution_of_open_cover p
      hU u hloc C hC hCU hcover G hlocal
  · intro n p U u hU hloc ι C hC hCU hcover G hlocal
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.isWeakSolution_of_open_cover p
      hU u hloc C hC hCU hcover G hlocal


end PParabolic.Equation
