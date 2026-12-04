/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.ResidualSource
public import PParabolic.Analysis.TestFunctions.PositiveSmoothOrder
public import PParabolic.Analysis.TestFunctions.SmoothFunctionalMeasure
public import PParabolic.Analysis.TestFunctions.CommonCompactMassLimit
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory


public section
noncomputable section

open Set MeasureTheory
open scoped Topology

namespace Wiener.PotentialTheory

theorem _root_.PParabolic.Supersolutions.Internal.PotentialTheory.support_of_off_source_weak_equation {n : ℕ} (p : PParabolic.Exponent)
    (_hn : 2 ≤ n)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (μ : Measure U) [IsLocallyFiniteMeasure μ] [μ.Regular]
    (hrepresentation : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =
        ∫ y : U, φ.val y.val ∂μ)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsClosed S)
    (hoff : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      tsupport φ.val ⊆ U \ S →
        (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0) :
    μ.support ⊆ {y : U | y.val ∈ S} := by
  intro x hx
  by_contra hnot
  have hxU : x.val ∈ U := x.property
  have hxV : x.val ∈ U \ S := ⟨hxU, hnot⟩
  have hV : IsOpen (U \ S) := hU.sdiff hS
  obtain ⟨χ, hχ01, hχK⟩ :=
    PParabolic.Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff hV isCompact_singleton
      (singleton_subset_iff.mpr hxV)
  let φ : PParabolic.Analysis.smoothTestSubmodule U :=
    ⟨χ.val, χ.property.1, χ.property.2.1,
      χ.property.2.2.trans Set.sdiff_subset⟩
  have hzero : (∫ y : U, φ.val y.val ∂μ) = 0 := by
    rw [← hrepresentation φ]
    apply hoff φ
    exact χ.property.2.2
  have hzeroAE : (fun y : U => φ.val y.val) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y : U => (hχ01 y.val).1)
      (PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest μ φ)).mp
      hzero
  have hone : φ.val x.val = 1 :=
    subset_of_mem_nhdsSet hχK (mem_singleton x.val)
  have hopen : IsOpen {y : U | 0 < φ.val y.val} :=
    isOpen_lt continuous_const (φ.property.1.continuous.comp continuous_subtype_val)
  have hnull : μ {y : U | 0 < φ.val y.val} = 0 := by
    apply measure_mono_null (fun y hy => ?_) (ae_iff.mp hzeroAE)
    exact ne_of_gt hy
  have hxnhds : {y : U | 0 < φ.val y.val} ∈ 𝓝 x :=
    hopen.mem_nhds (by change 0 < φ.val x.val; rw [hone]; norm_num)
  exact (Measure.notMem_support_iff_exists.mpr ⟨_, hxnhds, hnull⟩) hx

theorem _root_.PParabolic.Supersolutions.Internal.PotentialTheory.homogeneous_equation_after_source {n : ℕ} (p : PParabolic.Exponent)
    (_hn : 2 ≤ n)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (μ : Measure U) [IsLocallyFiniteMeasure μ] [μ.Regular]
    (hrepresentation : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =
        ∫ y : U, φ.val y.val ∂μ)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsClosed S)
    (hoff : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      tsupport φ.val ⊆ U \ S →
        (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0)
    (c : ℝ) (hSc : ∀ z ∈ S, z.2 < c) :
    μ {z : U | c ≤ z.val.2} = 0 ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        tsupport φ.val ⊆ U ∩ {z | c < z.2} →
          (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0 := by
  have hsupp := PParabolic.Supersolutions.Internal.PotentialTheory.support_of_off_source_weak_equation p _hn U hU u G μ hrepresentation S hS hoff
  have hae : ∀ᵐ z ∂μ, z ∈ μ.support := μ.support_mem_ae_of_regular
  constructor
  · have hnot : ∀ᵐ z ∂μ, ¬ c ≤ z.val.2 := by
      filter_upwards [hae] with z hz
      intro htime
      have hsource := hSc z.val (hsupp hz)
      exact (not_le_of_gt hsource) htime
    have hzero : μ {z : U | ¬ ¬ c ≤ z.val.2} = 0 := ae_iff.mp hnot
    have hset : {z : U | ¬ ¬ c ≤ z.val.2} = {z : U | c ≤ z.val.2} := by
      ext z
      simp
    rw [hset] at hzero
    exact hzero
  · intro φ hφ
    have hzeroAE : (fun z : U => φ.val z.val) =ᵐ[μ] 0 := by
      filter_upwards [hae] with z hz
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hfuture := hφ hmem
      have hsource := hSc z.val (hsupp hz)
      exact (not_lt_of_ge hsource.le) hfuture.2
    rw [hrepresentation φ]
    exact integral_eq_zero_of_ae hzeroAE

end Wiener.PotentialTheory
