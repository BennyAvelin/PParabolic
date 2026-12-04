/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.VariationalCapacity

import PParabolic.Analysis.Euclidean
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.Capacity.Capacity.SmoothTestDuality

/-! Smooth compactly supported competitors for general-reference variational capacity. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace PParabolic.GeneralReference

private theorem smooth_variational_cost_ne_top
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ D.carrier ×ˢ (Set.univ : Set ℝ)) :
    (∫⁻ z in PParabolic.GeneralReference.continuation D b,
      ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val) +
      (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
          (∫⁻ z in PParabolic.GeneralReference.continuation D b,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
        ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D b,
          φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^
        p.dual.val ≠ ⊤ := by
  let μ := volume.restrict (PParabolic.GeneralReference.continuation D b)
  let G := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ
  have hG : MemLp G p.q μ := by
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient
      hφ hcφ p.q volume).restrict _
  have hGpow : Integrable (fun z => ‖G z‖ ^ p.val) μ := by
    simpa only [PParabolic.Exponent.q_toReal] using
      hG.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hGpow0 : ∀ᵐ z ∂μ, 0 ≤ ‖G z‖ ^ p.val :=
    Filter.Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hfirst : (∫⁻ z in PParabolic.GeneralReference.continuation D b,
      ENNReal.ofReal ‖G z‖ ^ p.val) ≠ ⊤ := by
    have heq : (∫⁻ z in PParabolic.GeneralReference.continuation D b,
        ENNReal.ofReal ‖G z‖ ^ p.val) =
        ENNReal.ofReal (∫ z, ‖G z‖ ^ p.val ∂μ) := by
      calc
        _ = ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val) ∂μ := by
          apply lintegral_congr_ae
          filter_upwards with z
          rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
        _ = ENNReal.ofReal (∫ z, ‖G z‖ ^ p.val ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hGpow hGpow0).symm
    rw [heq]
    exact ENNReal.ofReal_ne_top
  obtain ⟨L, _hprofiles, _hnorm, hdualpow, _hsigned, _hintegrable⟩ :=
    _root_.PParabolic.Capacity.Internal.Capacity.exists_smooth_ray_source_action_with_dual_norm
      (hn := hn) p hp D b φ hφ hcφ hsφ
  have hsecond : (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
        (∫⁻ z in PParabolic.GeneralReference.continuation D b,
          ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
      ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D b,
        φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^
      p.dual.val ≠ ⊤ := by
    rw [← hdualpow]
    exact ENNReal.rpow_ne_top_of_nonneg p.dual.pos.le ENNReal.ofReal_ne_top
  exact ENNReal.add_ne_top.mpr ⟨hfirst, hsecond⟩

private theorem variationalCapacity_empty
    {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKU : K ⊆ PParabolic.GeneralReference.continuation D b)
    (hKempty : K = ∅) :
    PParabolic.GeneralReference.variationalCapacity p hp D b K hK hKU = 0 := by
  let zero : {f : PParabolic.Space n × ℝ → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) ∧
        ∀ z ∈ PParabolic.GeneralReference.continuation D b,
          K.indicator (fun _ => (1 : ℝ)) z ≤ f z} := by
    refine ⟨0, contDiff_const, ?_, ?_, ?_⟩
    · refine HasCompactSupport.intro isCompact_empty ?_
      intro z hz
      rfl
    · simp only [tsupport_zero, Set.empty_subset]
    · intro z hz
      simp [hKempty]
  have hzero :
      (∫⁻ z in PParabolic.GeneralReference.continuation D b,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zero.val z‖ ^ p.val) +
        (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
            tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
            (∫⁻ z in PParabolic.GeneralReference.continuation D b,
              ENNReal.ofReal
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
          ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D b,
            zero.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^
          p.dual.val = 0 := by
    simp [zero, _root_.PParabolic.HilbertVec.ofVec_zero,
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,
      ENNReal.zero_rpow_of_pos p.pos]
    exact p.dual.pos
  unfold PParabolic.GeneralReference.variationalCapacity
  apply le_antisymm
  ·
    calc
      (⨅ ψ : {f : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) ∧
          ∀ z ∈ PParabolic.GeneralReference.continuation D b,
            K.indicator (fun _ => (1 : ℝ)) z ≤ f z},
        (∫⁻ z in PParabolic.GeneralReference.continuation D b,
          ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ^ p.val) +
          (⨆ ψ' : {f : PParabolic.Space n × ℝ → ℝ //
            ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
              tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
              (∫⁻ z in PParabolic.GeneralReference.continuation D b,
                ENNReal.ofReal
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
            ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D b,
              ψ.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ'.val z|) ^
            p.dual.val) ≤ _ := iInf_le _ zero
      _ = 0 := hzero
  · exact bot_le

/-- AKP: every
compact subset of the continuation has a nonnegative smooth compact
competitor equal to one near it, with finite literal variational cost. The
competitor support is allowed before the initial time. For the empty compact
set the zero function is a competitor and the variational capacity is zero. -/
theorem exists_smooth_variational_competitor
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKU : K ⊆ PParabolic.GeneralReference.continuation D b) :
    ∃ φ : {f : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) ∧
          ∀ z ∈ PParabolic.GeneralReference.continuation D b,
            K.indicator (fun _ => (1 : ℝ)) z ≤ f z},
      (∀ z, 0 ≤ φ.val z) ∧
      (∀ᶠ z in 𝓝ˢ K, φ.val z = 1) ∧
      (∫⁻ z in PParabolic.GeneralReference.continuation D b,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z‖ ^ p.val) +
        (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
            tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
            (∫⁻ z in PParabolic.GeneralReference.continuation D b,
              ENNReal.ofReal
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
          ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D b,
            φ.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^
        p.dual.val ≠ ⊤ ∧
      (K = ∅ → (∀ z, φ.val z = 0) ∧
        PParabolic.GeneralReference.variationalCapacity p hp D b K hK hKU = 0) := by
  classical
  by_cases hKempty : K = ∅
  · let φ : {f : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) ∧
          ∀ z ∈ PParabolic.GeneralReference.continuation D b,
            K.indicator (fun _ => (1 : ℝ)) z ≤ f z} := by
      refine ⟨0, contDiff_const, ?_, ?_, ?_⟩
      · refine HasCompactSupport.intro isCompact_empty ?_
        intro z hz
        rfl
      · simp only [tsupport_zero, Set.empty_subset]
      · intro z hz
        simp [hKempty]
    refine ⟨φ, ?_, ?_, ?_, ?_⟩
    · intro z
      simp [φ]
    · simp [hKempty]
    · simp [φ, _root_.PParabolic.HilbertVec.ofVec_zero,
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,
        ENNReal.zero_rpow_of_pos p.pos]
      exact p.dual.pos.le
    · intro _
      exact ⟨by intro z; simp [φ],
        variationalCapacity_empty p hp D b K hK hKU hKempty⟩
  · have hKn : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKempty
    have hKopen : K ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) := by
      rintro ⟨x, t⟩ hz
      exact ⟨(hKU hz).1, Set.mem_univ _⟩
    obtain ⟨χ, hχ, hcχ, hsχ, hχ01, hχone⟩ :=
      PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK
        (D.geometry.1.prod isOpen_univ) hKopen
    have hχmajor : ∀ z ∈ PParabolic.GeneralReference.continuation D b,
        K.indicator (fun _ => (1 : ℝ)) z ≤ χ z := by
      intro z hz
      by_cases hzK : z ∈ K
      · rw [Set.indicator_of_mem hzK]
        rw [hχone.self_of_nhdsSet z hzK]
      · rw [Set.indicator_of_notMem hzK]
        exact (hχ01 z).1
    let φ : {f : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) ∧
          ∀ z ∈ PParabolic.GeneralReference.continuation D b,
            K.indicator (fun _ => (1 : ℝ)) z ≤ f z} :=
      ⟨χ, hχ, hcχ, hsχ, hχmajor⟩
    have hcost := smooth_variational_cost_ne_top hn p hp D b φ.val
      φ.property.1 φ.property.2.1 φ.property.2.2.1
    refine ⟨φ, ?_, hχone, hcost, ?_⟩
    · intro z
      exact (hχ01 z).1
    · intro hK0
      exact (hKempty hK0).elim

end PParabolic.GeneralReference

end
