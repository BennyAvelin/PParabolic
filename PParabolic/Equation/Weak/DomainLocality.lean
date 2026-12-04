/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.API.ExplicitGradientWeakSolutions

import PParabolic.Equation.Weak.OpenDomain.Locality
import PParabolic.Equation.Weak.SignAndConstants
import PParabolic.Equation.Weak.WeakTruncation
import PParabolic.Obstacle.Capacity.SuperToWeak

/-! # Locality properties of weak solutions

Restriction to arbitrary subdomains, invariance under almost-everywhere changes,
and assembly from local weak solutions on an open cover.
-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false
noncomputable section

open MeasureTheory Set
open scoped Topology ENNReal ContDiff

universe uι
namespace PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev

private theorem restrict {n : ℕ} (p : PParabolic.Exponent)
    {U V : Set (PParabolic.Space n × ℝ)} (hVU : V ⊆ U)
    {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p V u := by
  refine ⟨hu.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
  intro D hD a b hab hc hs
  exact hu.2 D hD a b hab hc (hs.trans hVU)

end PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev

namespace PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient

private theorem restrict {n : ℕ} (p : PParabolic.Exponent)
    {U V : Set (PParabolic.Space n × ℝ)} (hVU : V ⊆ U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G) :
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V u G := by
  refine ⟨hG.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
  intro D hD a b hab hc hs
  exact hG.2 D hD a b hab hc (hs.trans hVU)

end PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient

namespace PParabolic.Equation.Internal.LocalEnergy.Weak

private theorem compact_open_refinement {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {ι : Type uι} (C : ι → Set (PParabolic.Space n × ℝ))
    (hC : ∀ i, IsOpen (C i)) (hCU : ∀ i, C i ⊆ U)
    (hcover : U ⊆ ⋃ i, C i) :
    ∃ (κ : Type uι) (B : κ → Set (PParabolic.Space n × ℝ)) (owner : κ → ι),
      (∀ i, IsOpen (B i)) ∧ (∀ i, IsCompact (closure (B i))) ∧
      (∀ i, B i ⊆ U) ∧ U ⊆ ⋃ i, B i ∧
      (∀ i, B i ⊆ C (owner i)) := by
  let κ := {q : ι × ((PParabolic.Space n × ℝ) × ℝ) //
    0 < q.2.2 ∧ closure (Metric.ball q.2.1 q.2.2) ⊆ C q.1}
  let B : κ → Set (PParabolic.Space n × ℝ) := fun q => Metric.ball q.val.2.1 q.val.2.2
  let owner : κ → ι := fun q => q.val.1
  have hBopen : ∀ i, IsOpen (B i) := fun _ => Metric.isOpen_ball
  have hBcompact : ∀ i, IsCompact (closure (B i)) := by
    intro i
    exact Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_closure, (Metric.isBounded_ball : Bornology.IsBounded
        (Metric.ball i.val.2.1 i.val.2.2)).closure⟩
  have hBU : ∀ i, B i ⊆ U := by
    intro i z hz
    exact hCU i.val.1 (i.property.2 (subset_closure hz))
  have hBcover : U ⊆ ⋃ i, B i := by
    intro z hz
    obtain ⟨j, hzj⟩ := mem_iUnion.mp (hcover hz)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hC j) z hzj
    have hεhalf : 0 < ε / 2 := by linarith
    have hclosure : closure (Metric.ball z (ε / 2)) ⊆ Metric.closedBall z (ε / 2) := by
      apply closure_minimal ?_ Metric.isClosed_closedBall
      intro y hy
      rw [Metric.mem_ball] at hy
      rw [Metric.mem_closedBall]
      exact hy.le
    have hclosedInside : Metric.closedBall z (ε / 2) ⊆ Metric.ball z ε := by
      intro y hy
      rw [Metric.mem_closedBall] at hy
      rw [Metric.mem_ball]
      linarith
    have hsubset : closure (Metric.ball z (ε / 2)) ⊆ C j :=
      hclosure.trans (hclosedInside.trans hball)
    let i : κ := ⟨(j, (z, ε / 2)), hεhalf, hsubset⟩
    exact mem_iUnion.mpr ⟨i, by simp only [B, i]; exact Metric.mem_ball_self hεhalf⟩
  refine ⟨κ, B, owner, hBopen, hBcompact, hBU, hBcover, ?_⟩
  intro i z hz
  exact i.property.2 (subset_closure hz)

private theorem integral_weakTest_restrict {n : ℕ} (p : PParabolic.Exponent)
    {U V : Set (PParabolic.Space n × ℝ)} (hVU : V ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (φ : PParabolic.Analysis.smoothTestSubmodule V) :
    (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
      ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G
        (⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩ :
          PParabolic.Analysis.smoothTestSubmodule U) y := by
  let ψ : PParabolic.Analysis.smoothTestSubmodule U :=
    ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩
  have hzeroV (y : PParabolic.Space n × ℝ) (hy : y ∉ V) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
      p u G φ.val (fun h => hy (φ.property.2.2 h))
  have hzeroU (y : PParabolic.Space n × ℝ) (hy : y ∉ U) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val y = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
      p u G ψ.val (fun h => hy (ψ.property.2.2 h))
  have hEq :
      (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
        ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzeroV,
      setIntegral_eq_integral_of_forall_compl_eq_zero hzeroU]
  exact hEq

end PParabolic.Equation.Internal.LocalEnergy.Weak

namespace PParabolic.IsWeakSubsolutionWith

/-- Forget the supplied gradient witness while retaining local Sobolev regularity. -/

theorem isWeakSubsolution {n : ℕ} (p : PParabolic.Exponent)
    {O : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSubsolutionWith p O u G) :
    PParabolic.IsWeakSubsolution p O u := by
  exact ⟨h.1.localBochnerSobolev, G, h.1.coherent, h.2⟩

end PParabolic.IsWeakSubsolutionWith

namespace PParabolic.IsWeakSupersolutionWith

/-- Restrict a fixed-gradient weak supersolution to a subset. -/

theorem restrict {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hVU : V ⊆ U)
    (h : PParabolic.IsWeakSupersolutionWith p U u G) :
    PParabolic.IsWeakSupersolutionWith p V u G := by
  refine ⟨Wiener.LocalEnergy.Weak.raw_energy_restrict hVU h.1, ?_⟩
  intro φ hφ
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakTest_restrict p hVU u G φ]
  exact h.2 ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩ hφ

end PParabolic.IsWeakSupersolutionWith

namespace PParabolic.IsWeakSubsolutionWith

/-- Restrict a fixed-gradient weak subsolution to a subset. -/

theorem mono {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hVU : V ⊆ U)
    (h : PParabolic.IsWeakSubsolutionWith p U u G) :
    PParabolic.IsWeakSubsolutionWith p V u G := by
  refine ⟨Wiener.LocalEnergy.Weak.raw_energy_restrict hVU h.1, ?_⟩
  intro φ hφ
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakTest_restrict p hVU u G φ]
  exact h.2 ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩ hφ

end PParabolic.IsWeakSubsolutionWith

namespace PParabolic.IsWeakSolutionWith

/-- Restrict a fixed-gradient weak solution to a subset. -/

theorem restrict {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hVU : V ⊆ U)
    (h : PParabolic.IsWeakSolutionWith p U u G) :
    PParabolic.IsWeakSolutionWith p V u G := by
  refine ⟨Wiener.LocalEnergy.Weak.raw_energy_restrict hVU h.1, ?_⟩
  intro φ
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakTest_restrict p hVU u G φ]
  exact h.2 ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩

end PParabolic.IsWeakSolutionWith

namespace PParabolic.IsWeakSupersolution

/-- Restrict a weak supersolution to an arbitrary subset. -/

theorem restrict {n : ℕ} (p : PParabolic.Exponent)
    {U V : Set (PParabolic.Space n × ℝ)} (hVU : V ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSupersolution p U u) :
    PParabolic.IsWeakSupersolution p V u := by
  obtain ⟨G, hG, hsign⟩ := hu.2
  refine ⟨PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev.restrict p hVU hu.1, G, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient.restrict p hVU hG, ?_⟩
  intro φ hφ
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakTest_restrict p hVU u G φ]
  exact hsign ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩ hφ

end PParabolic.IsWeakSupersolution

namespace PParabolic.IsWeakSubsolution

/-- Restrict a weak subsolution to an arbitrary subset. -/

theorem restrict {n : ℕ} (p : PParabolic.Exponent)
    {U V : Set (PParabolic.Space n × ℝ)} (hVU : V ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSubsolution p U u) :
    PParabolic.IsWeakSubsolution p V u := by
  obtain ⟨G, hG, hsign⟩ := hu.2
  refine ⟨PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev.restrict p hVU hu.1, G, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient.restrict p hVU hG, ?_⟩
  intro φ hφ
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakTest_restrict p hVU u G φ]
  exact hsign ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩ hφ

end PParabolic.IsWeakSubsolution

namespace PParabolic.IsWeakSupersolution

/-- Change a weak supersolution on a null subset of its domain. -/

theorem congr_ae {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)}
    {u v : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSupersolution p U u)
    (huv : u =ᵐ[volume.restrict U] v) : PParabolic.IsWeakSupersolution p U v := by
  obtain ⟨G, hG, hsign⟩ := hu.2
  have hRaw := PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hu.1.1 hG
  have hRaw' := PParabolic.Equation.LocalEnergy.Weak.raw_energy_congr_ae_open hRaw huv
  refine ⟨hRaw'.localBochnerSobolev, G, hRaw'.coherent, ?_⟩
  intro φ hφ
  have hAE :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ =ᵐ[volume.restrict U]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ := by
    filter_upwards [huv] with y hy
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]
  rw [← integral_congr_ae hAE]
  exact hsign φ hφ

end PParabolic.IsWeakSupersolution

namespace PParabolic.IsWeakSubsolution

/-- Change a weak subsolution on a null subset of its domain. -/

theorem congr_ae {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)}
    {u v : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSubsolution p U u)
    (huv : u =ᵐ[volume.restrict U] v) : PParabolic.IsWeakSubsolution p U v := by
  obtain ⟨G, hG, hsign⟩ := hu.2
  have hRaw := PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hu.1.1 hG
  have hRaw' := PParabolic.Equation.LocalEnergy.Weak.raw_energy_congr_ae_open hRaw huv
  refine ⟨hRaw'.localBochnerSobolev, G, hRaw'.coherent, ?_⟩
  intro φ hφ
  have hAE :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ =ᵐ[volume.restrict U]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ := by
    filter_upwards [huv] with y hy
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]
  rw [← integral_congr_ae hAE]
  exact hsign φ hφ

end PParabolic.IsWeakSubsolution

namespace PParabolic.IsWeakSolution

/-- Change a weak solution on a null subset of its domain. -/

theorem congr_ae {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)}
    {u v : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSolution p U u)
    (huv : u =ᵐ[volume.restrict U] v) : PParabolic.IsWeakSolution p U v := by
  obtain ⟨G, hG, heq⟩ := hu.2
  have hRaw := PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hu.1.1 hG
  have hRaw' := PParabolic.Equation.LocalEnergy.Weak.raw_energy_congr_ae_open hRaw huv
  refine ⟨hRaw'.localBochnerSobolev, G, hRaw'.coherent, ?_⟩
  intro φ
  have hAE :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ =ᵐ[volume.restrict U]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ := by
    filter_upwards [huv] with y hy
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]
  rw [← integral_congr_ae hAE]
  exact heq φ

end PParabolic.IsWeakSolution

namespace PParabolic.Equation.Internal.LocalEnergy.Weak

/-- Assemble local weak supersolutions over an open cover. -/

theorem isWeakSupersolution_of_open_cover {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hloc : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M)
    {ι : Type*} (C : ι → Set (PParabolic.Space n × ℝ))
    (hC : ∀ i, IsOpen (C i)) (hCU : ∀ i, C i ⊆ U)
    (hcover : U ⊆ ⋃ i, C i)
    (G : ι → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hlocal : ∀ i, PParabolic.IsWeakSupersolutionWith p (C i) u (G i)) :
    PParabolic.IsWeakSupersolution p U u := by
  classical
  obtain ⟨κ, C', owner, hC', hCcompact', hCU', hcover', hCsub⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.compact_open_refinement C hC hCU hcover
  let G' : κ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun i => G (owner i)
  have hlocal' : ∀ i, PParabolic.IsWeakSupersolutionWith p (C' i) u (G' i) := by
    intro i
    exact PParabolic.IsWeakSupersolutionWith.restrict (hCsub i) (hlocal (owner i))
  obtain ⟨H, hRaw, hEq, hLocalBochner⟩ :=
    PParabolic.Obstacle.Internal.LocalEnergy.Weak.locally_bounded_energy_and_profiles_of_cover_source
      p hU u hloc C' hC' hCU' hcover' G' (fun i => (hlocal' i).1)
  have hH := hRaw.coherent
  refine ⟨hLocalBochner, H, hH, ?_⟩
  intro φ hφ
  have hcvr : tsupport φ.val ⊆ ⋃ i, C' i := φ.property.2.2.trans hcover'
  obtain ⟨s, hs⟩ := φ.property.2.1.elim_finite_subcover C' hC' hcvr
  let I := {i : κ // i ∈ s}
  letI d3WeakLocalFiniteIndex : Fintype I := inferInstanceAs (Fintype {i : κ // i ∈ s})
  obtain ⟨R, _, hR⟩ := φ.property.2.1.isBounded.exists_pos_norm_lt
  let W : I → Set (PParabolic.Space n × ℝ) := fun i => C' i.val ∩ Metric.ball 0 R
  have hWcover : tsupport φ.val ⊆ ⋃ i : I, W i := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hs hy)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hyi, by
      rw [Metric.mem_ball, dist_zero_right]
      exact hR y hy⟩
  obtain ⟨χ, hχ, hcχ, hsχ, hχ0, hχ1⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_joint_finite_smooth_partition
      φ.property.2.1 W
      (fun i => (hC' i.val).inter Metric.isOpen_ball)
      (fun _ => Metric.isBounded_ball.subset inter_subset_right) hWcover
  let ψ : I → PParabolic.Space n × ℝ → ℝ := fun i y => χ i y * φ.val y
  have hψ (i : I) : ContDiff ℝ (⊤ : ℕ∞) (ψ i) := (hχ i).mul φ.property.1
  have hcψ (i : I) : HasCompactSupport (ψ i) := (hcχ i).mul_right
  have hsψ (i : I) : tsupport (ψ i) ⊆ C' i.val :=
    tsupport_mul_subset_left.trans ((hsχ i).trans inter_subset_left)
  have hψ0 (i : I) (y : PParabolic.Space n × ℝ) : 0 ≤ ψ i y :=
    mul_nonneg (hχ0 i y) (hφ y)
  have hsum : (∑ i, ψ i) = φ.val := by
    funext y
    simp only [Finset.sum_apply, ψ]
    rw [← Finset.sum_mul]
    by_cases hy : y ∈ tsupport φ.val
    · rw [hχ1 y hy, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hpart (i : I) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H (ψ i)) volume ∧
        0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H (ψ i) y := by
    let Ψ : PParabolic.Analysis.smoothTestSubmodule (C' i.val) :=
      ⟨ψ i, hψ i, hcψ i, hsψ i⟩
    have heq :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H (ψ i) =ᵐ[volume.restrict (C' i.val)]
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u (G' i.val) (ψ i) := by
      filter_upwards [hEq i.val] with y hy
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]
    have hi := (hlocal' i.val).1.integrable_weakIntegrand (hC' i.val) Ψ
    have hiH : Integrable
        (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H (ψ i))
        (volume.restrict (C' i.val)) := hi.congr heq.symm
    have hsupp : Function.support
        (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H (ψ i)) ⊆ C' i.val := by
      intro y hy
      by_contra hn
      exact hy (PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u H (ψ i) (fun hh => hn (hsψ i hh)))
    refine ⟨(integrableOn_iff_integrable_of_support_subset hsupp).mp hiH, ?_⟩
    have hsign := (hlocal' i.val).2 Ψ (hψ0 i)
    have hlocalEq :
        (∫ y in C' i.val, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H (ψ i) y) =
          ∫ y in C' i.val, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u (G' i.val) (ψ i) y :=
      integral_congr_ae heq
    have hglobalEq :
        (∫ y in C' i.val, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H (ψ i) y) =
          ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H (ψ i) y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u H (ψ i) (fun hh => hy (hsψ i hh))
    rw [← hglobalEq, hlocalEq]
    exact hsign
  have hglobal :
      (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val y) =
        ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
      p u H φ.val (fun hh => hy (φ.property.2.2 hh))
  rw [hglobal, ← hsum, PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_sum_test
    p u H ψ (fun i => (hψ i).of_le (by simp)),
    integral_finsetSum _ (fun i _ => (hpart i).1)]
  exact Finset.sum_nonneg (fun i _ => (hpart i).2)

end PParabolic.Equation.Internal.LocalEnergy.Weak

namespace PParabolic.Equation.Internal.LocalEnergy.Weak

/-- Assemble local weak solutions over an open cover. -/

theorem isWeakSolution_of_open_cover {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hloc : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M)
    {ι : Type*} (C : ι → Set (PParabolic.Space n × ℝ))
    (hC : ∀ i, IsOpen (C i)) (hCU : ∀ i, C i ⊆ U)
    (hcover : U ⊆ ⋃ i, C i)
    (G : ι → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hlocal : ∀ i, PParabolic.IsWeakSolutionWith p (C i) u (G i)) :
    PParabolic.IsWeakSolution p U u := by
  classical
  obtain ⟨κ, C', owner, hC', hCcompact', hCU', hcover', hCsub⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.compact_open_refinement C hC hCU hcover
  let G' : κ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun i => G (owner i)
  have hlocal' : ∀ i, PParabolic.IsWeakSolutionWith p (C' i) u (G' i) := by
    intro i
    exact PParabolic.IsWeakSolutionWith.restrict (hCsub i) (hlocal (owner i))
  obtain ⟨H, hRaw, hEq, hLocalBochner⟩ :=
    PParabolic.Obstacle.Internal.LocalEnergy.Weak.locally_bounded_energy_and_profiles_of_cover_source
      p hU u hloc C' hC' hCU' hcover' G' (fun i => (hlocal' i).1)
  have hH := hRaw.coherent
  refine ⟨hLocalBochner, H, hH, ?_⟩
  intro φ
  have hcvr : tsupport φ.val ⊆ ⋃ i, C' i := φ.property.2.2.trans hcover'
  obtain ⟨s, hs⟩ := φ.property.2.1.elim_finite_subcover C' hC' hcvr
  let I := {i : κ // i ∈ s}
  letI d3WeakLocalSolutionFiniteIndex : Fintype I := inferInstanceAs (Fintype {i : κ // i ∈ s})
  obtain ⟨R, _, hR⟩ := φ.property.2.1.isBounded.exists_pos_norm_lt
  let W : I → Set (PParabolic.Space n × ℝ) := fun i => C' i.val ∩ Metric.ball 0 R
  have hWcover : tsupport φ.val ⊆ ⋃ i : I, W i := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hs hy)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hyi, by
      rw [Metric.mem_ball, dist_zero_right]
      exact hR y hy⟩
  obtain ⟨χ, hχ, hcχ, hsχ, hχ0, hχ1⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_joint_finite_smooth_partition
      φ.property.2.1 W
      (fun i => (hC' i.val).inter Metric.isOpen_ball)
      (fun _ => Metric.isBounded_ball.subset inter_subset_right) hWcover
  let ψ : I → PParabolic.Space n × ℝ → ℝ := fun i y => χ i y * φ.val y
  have hψ (i : I) : ContDiff ℝ (⊤ : ℕ∞) (ψ i) := (hχ i).mul φ.property.1
  have hcψ (i : I) : HasCompactSupport (ψ i) := (hcχ i).mul_right
  have hsψ (i : I) : tsupport (ψ i) ⊆ C' i.val :=
    tsupport_mul_subset_left.trans ((hsχ i).trans inter_subset_left)
  have hsum : (∑ i, ψ i) = φ.val := by
    funext y
    simp only [Finset.sum_apply, ψ]
    rw [← Finset.sum_mul]
    by_cases hy : y ∈ tsupport φ.val
    · rw [hχ1 y hy, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hpart (i : I) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H (ψ i)) volume ∧
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H (ψ i) y) = 0 := by
    let Ψ : PParabolic.Analysis.smoothTestSubmodule (C' i.val) :=
      ⟨ψ i, hψ i, hcψ i, hsψ i⟩
    have heq :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H (ψ i) =ᵐ[volume.restrict (C' i.val)]
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u (G' i.val) (ψ i) := by
      filter_upwards [hEq i.val] with y hy
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]
    have hi := (hlocal' i.val).1.integrable_weakIntegrand (hC' i.val) Ψ
    have hiH : Integrable
        (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H (ψ i))
        (volume.restrict (C' i.val)) := hi.congr heq.symm
    have hsupp : Function.support
        (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H (ψ i)) ⊆ C' i.val := by
      intro y hy
      by_contra hn
      exact hy (PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u H (ψ i) (fun hh => hn (hsψ i hh)))
    refine ⟨(integrableOn_iff_integrable_of_support_subset hsupp).mp hiH, ?_⟩
    have hlocalEq :
        (∫ y in C' i.val, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H (ψ i) y) =
          ∫ y in C' i.val, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u (G' i.val) (ψ i) y :=
      integral_congr_ae heq
    have hglobalEq :
        (∫ y in C' i.val, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H (ψ i) y) =
          ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H (ψ i) y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u H (ψ i) (fun hh => hy (hsψ i hh))
    rw [← hglobalEq, hlocalEq]
    exact (hlocal' i.val).2 Ψ
  have hglobal :
      (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val y) =
        ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
      p u H φ.val (fun hh => hy (φ.property.2.2 hh))
  rw [hglobal, ← hsum, PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_sum_test
    p u H ψ (fun i => (hψ i).of_le (by simp)),
    integral_finsetSum _ (fun i _ => (hpart i).1)]
  exact Finset.sum_eq_zero (fun i _ => (hpart i).2)

end PParabolic.Equation.Internal.LocalEnergy.Weak

namespace PParabolic.Equation.Internal.LocalEnergy.Weak

/-- Assemble local weak subsolutions over an open cover. -/

theorem isWeakSubsolution_of_open_cover {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hloc : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M)
    {ι : Type*} (C : ι → Set (PParabolic.Space n × ℝ))
    (hC : ∀ i, IsOpen (C i)) (hCU : ∀ i, C i ⊆ U)
    (hcover : U ⊆ ⋃ i, C i)
    (G : ι → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hlocal : ∀ i, PParabolic.IsWeakSubsolutionWith p (C i) u (G i)) :
    PParabolic.IsWeakSubsolution p U u := by
  have hlocNeg : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |(-u y)| ≤ M := by
    intro z hz
    obtain ⟨V, hV, M, hM⟩ := hloc z hz
    refine ⟨V, hV, M, ?_⟩
    intro y hy
    simpa only [abs_neg] using hM y hy
  have hlocalNeg : ∀ i,
      PParabolic.IsWeakSupersolutionWith p (C i) (fun y => -u y) (fun y => -G i y) := by
    intro i
    exact (PParabolic.IsWeakSubsolutionWith.iff_neg_raw p (C i) u (G i)).mp (hlocal i)
  have hsuper := PParabolic.Equation.Internal.LocalEnergy.Weak.isWeakSupersolution_of_open_cover p hU (fun y => -u y) hlocNeg
    C hC hCU hcover (fun i y => -G i y) hlocalNeg
  simpa only [Pi.neg_apply, neg_neg] using
    (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p U
      (fun y => -u y)).mp hsuper

end PParabolic.Equation.Internal.LocalEnergy.Weak

