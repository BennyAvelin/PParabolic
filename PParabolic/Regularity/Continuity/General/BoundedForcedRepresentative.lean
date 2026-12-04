/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Equation.Weak.Basic.Definitions
import PParabolic.Regularity.Continuity.General.RegularityBackEnd
import PParabolic.Regularity.Degenerate.ForcedCenteredIteration

/-! Continuous representatives for bounded raw forced solutions on open cylinders. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Regularity

/-- A bounded weak solution of a raw forced equation on an open cylinder has
a continuous representative in the interior. -/
theorem exists_continuousOn_ae_eq_of_bounded_forced_equation {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {b T F M : ℝ} (_hbt : b < T) (hF : 0 ≤ F) (hM : 0 ≤ M)
    (u f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hEnergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u G)
    (hfmeas : AEStronglyMeasurable f
      (volume.restrict (D ×ˢ Ioo b T)))
    (hfBound : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), |f z| ≤ F)
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo b T),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
        (volume.restrict (D ×ˢ Ioo b T)) ∧
      Integrable (fun z => f z * φ.val z) (volume.restrict (D ×ˢ Ioo b T)) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z
        ∂volume.restrict (D ×ˢ Ioo b T)) =
      ∫ z, f z * φ.val z ∂volume.restrict (D ×ˢ Ioo b T))
    (huBound : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), |u z| ≤ M) :
    ∃ W : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn W (D ×ˢ Ioo b T) ∧
      W =ᵐ[volume.restrict (D ×ˢ Ioo b T)] u := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo b T
  obtain ⟨K, cf, θ, σ, hK, hcf, hθ, hσ, hscale, hforceScale, hq, hcore⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_forced_centered_oscillation_neighborhoods hn p hp
  have hKpos : 0 < K := by linarith
  have hω : 0 < 2 * M + 1 := by linarith
  have hωM : 2 * M ≤ 2 * M + 1 := by linarith
  have hp0 : 0 < p.val := by linarith
  have hcoef : 0 < K * (2 * M + 1) ^ (2 - p.val) := by positivity
  have hQopen : IsOpen Q := hD.prod isOpen_Ioo
  have hpacket (y : Q) : ∃ R : ℝ, 0 < R ∧
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1.1 (8 * R) ⊆ D ∧
      K * (2 * M + 1) ^ (2 - p.val) * R ^ p.val < y.1.2 - b ∧
      K * (2 * M + 1) ^ (2 - p.val) * R ^ p.val < 2 * (T - y.1.2) ∧
      F * R ^ p.val ≤ cf * (2 * M + 1) ^ (p.val - 1) := by
    let toSpace : PParabolic.HilbertVec n → PParabolic.Space n := fun z => z.toVec + y.1.1
    have htoSpace : Continuous toSpace :=
      (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous.add continuous_const
    have hpreimage : IsOpen (toSpace ⁻¹' D) := hD.preimage htoSpace
    have hzero : (0 : PParabolic.HilbertVec n) ∈ toSpace ⁻¹' D := by
      change (0 : PParabolic.Space n) + y.1.1 ∈ D
      simpa using y.2.1
    obtain ⟨ρ, hρ, hballOpen⟩ := Metric.isOpen_iff.mp hpreimage 0 hzero
    have hball : {x : PParabolic.Space n | PParabolic.spatialLength (x - y.1.1) < ρ} ⊆ D := by
      intro x hx
      change PParabolic.spatialLength (x - y.1.1) < ρ at hx
      have hxball : PParabolic.HilbertVec.ofVec (x - y.1.1) ∈ Metric.ball 0 ρ := by
        rw [Metric.mem_ball, dist_zero_right]
        simpa only [PParabolic.Analysis.spatialLength_eq_norm] using hx
      have hxD := hballOpen hxball
      change (PParabolic.HilbertVec.ofVec (x - y.1.1)).toVec + y.1.1 ∈ D at hxD
      simpa only [PParabolic.HilbertVec.toVec_ofVec, sub_add_cancel] using hxD
    let cForce := cf * (2 * M + 1) ^ (p.val - 1) / (F + 1)
    let cLower := (y.1.2 - b) / (K * (2 * M + 1) ^ (2 - p.val))
    let cUpper := (2 * (T - y.1.2)) / (K * (2 * M + 1) ^ (2 - p.val))
    let cSpace := (ρ / 8) ^ p.val
    have hcForce : 0 < cForce := by
      dsimp [cForce]
      exact div_pos (mul_pos hcf (Real.rpow_pos_of_pos hω _)) (by linarith)
    have hcLower : 0 < cLower := by
      dsimp [cLower]
      exact div_pos (sub_pos.mpr y.2.2.1) hcoef
    have hcUpper : 0 < cUpper := by
      dsimp [cUpper]
      exact div_pos (mul_pos (by norm_num) (sub_pos.mpr y.2.2.2)) hcoef
    have hcSpace : 0 < cSpace := by
      dsimp [cSpace]
      exact Real.rpow_pos_of_pos (by positivity) _
    have hc : 0 < min cForce (min cLower (min cUpper cSpace)) :=
      lt_min hcForce (lt_min hcLower (lt_min hcUpper hcSpace))
    let c := min cForce (min cLower (min cUpper cSpace))
    have hc' : 0 < c := by simpa [c] using hc
    let R := c ^ p.val⁻¹ / 2
    have hR : 0 < R := by
      dsimp [R]
      exact div_pos (Real.rpow_pos_of_pos hc' _) (by norm_num)
    have hRbelow : R < c ^ p.val⁻¹ := by
      dsimp [R]
      exact div_lt_self (Real.rpow_pos_of_pos hc' _) (by norm_num)
    have hRp : R ^ p.val < c := by
      calc
        R ^ p.val < (c ^ p.val⁻¹) ^ p.val :=
          (Real.rpow_lt_rpow_iff hR.le (Real.rpow_nonneg hc'.le _) hp0).2 hRbelow
        _ = c := Real.rpow_inv_rpow hc'.le hp0.ne'
    have hRpForce : R ^ p.val < cForce :=
      lt_of_lt_of_le hRp (show c ≤ cForce by dsimp [c]; exact min_le_left _ _)
    have hRpLower : R ^ p.val < cLower :=
      lt_of_lt_of_le hRp (show c ≤ cLower by dsimp [c]; exact le_trans (min_le_right _ _) (min_le_left _ _))
    have hRpUpper : R ^ p.val < cUpper :=
      lt_of_lt_of_le hRp (show c ≤ cUpper by dsimp [c]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hRpSpace : R ^ p.val < cSpace :=
      lt_of_lt_of_le hRp (show c ≤ cSpace by dsimp [c]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hRsmall : R < ρ / 8 := by
      apply (Real.rpow_lt_rpow_iff hR.le (by positivity) hp0).mp
      simpa [cSpace] using hRpSpace
    have hBsub : PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1.1 (8 * R) ⊆ D := by
      intro x hx
      apply hball
      change PParabolic.spatialLength (x - y.1.1) < 8 * R at hx
      change PParabolic.spatialLength (x - y.1.1) < ρ
      nlinarith
    let H0 := K * (2 * M + 1) ^ (2 - p.val) * R ^ p.val
    have hHlower : H0 < y.1.2 - b := by
      have hh := (lt_div_iff₀ hcoef).mp hRpLower
      calc
        H0 = (K * (2 * M + 1) ^ (2 - p.val)) * R ^ p.val := by
          dsimp [H0]
        _ < y.1.2 - b := by simpa [mul_comm] using hh
    have hHupper : H0 < 2 * (T - y.1.2) := by
      have hh := (lt_div_iff₀ hcoef).mp hRpUpper
      calc
        H0 = (K * (2 * M + 1) ^ (2 - p.val)) * R ^ p.val := by
          dsimp [H0]
        _ < 2 * (T - y.1.2) := by simpa [mul_comm] using hh
    have hfrp : (F + 1) * R ^ p.val < cf * (2 * M + 1) ^ (p.val - 1) := by
      have hRpForce' : R ^ p.val <
          cf * (2 * M + 1) ^ (p.val - 1) / (F + 1) := by
        simpa [cForce] using hRpForce
      simpa [mul_comm] using
        (lt_div_iff₀ (by linarith : 0 < F + 1)).mp hRpForce'
    have hsmall : F * R ^ p.val ≤ cf * (2 * M + 1) ^ (p.val - 1) := by
      have hrpow : 0 ≤ R ^ p.val := Real.rpow_nonneg hR.le _
      nlinarith
    exact ⟨R, hR, hBsub, hHlower, hHupper, hsmall⟩
  choose R hR hBsub hTimeLeft hTimeRight hsmall using hpacket
  let C : Q → ℕ → Set (PParabolic.Space n × ℝ) := fun y j =>
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1.1 (8 * (σ ^ j * R y)) ×ˢ
      Ioo (y.1.2 - K * (θ ^ j * (2 * M + 1)) ^ (2 - p.val) *
          (σ ^ j * R y) ^ p.val / 2)
        (y.1.2 + K * (θ ^ j * (2 * M + 1)) ^ (2 - p.val) *
          (σ ^ j * R y) ^ p.val / 2)
  let Ω : Q → ℕ → ℝ := fun _ j => θ ^ j * (2 * M + 1)
  have hΩ (y : Q) : Tendsto (Ω y) atTop (𝓝 0) := by
    dsimp [Ω]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).mul_const (2 * M + 1)
  have hCopen (y : Q) (j : ℕ) : IsOpen (C y j) := by
    exact PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _ |>.prod isOpen_Ioo
  have hHpos (y : Q) (j : ℕ) :
      0 < K * (θ ^ j * (2 * M + 1)) ^ (2 - p.val) * (σ ^ j * R y) ^ p.val := by
    exact mul_pos (mul_pos hKpos
      (Real.rpow_pos_of_pos (mul_pos (pow_pos hθ.1 j) hω) _))
      (Real.rpow_pos_of_pos (mul_pos (pow_pos hσ.1 j) (hR y)) _)
  have hCcenter (y : Q) (j : ℕ) : (y : PParabolic.Space n × ℝ) ∈ C y j := by
    constructor
    · change PParabolic.spatialLength (y.1.1 - y.1.1) < 8 * (σ ^ j * R y)
      rw [sub_self]
      have hr : 0 < 8 * (σ ^ j * R y) :=
        mul_pos (by norm_num) (mul_pos (pow_pos hσ.1 j) (hR y))
      simpa [PParabolic.Analysis.spatialLength_eq_norm] using hr
    · rw [mem_Ioo]
      exact ⟨by linarith [hHpos y j], by linarith [hHpos y j]⟩
  have hstage (y : Q) (j : ℕ) :
      ∃ lo hi : ℝ, hi - lo = Ω y j ∧
        ∀ᵐ z ∂volume.restrict (C y j), lo ≤ u z ∧ u z ≤ hi := by
    let H0 := K * (2 * M + 1) ^ (2 - p.val) * (R y) ^ p.val
    let B := PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1.1 (8 * R y)
    let U0 := B ×ˢ Ioo (y.1.2 - H0) (y.1.2 + H0 / 2)
    have hU0sub : U0 ⊆ Q := by
      intro z hz
      change z.1 ∈ B ∧ z.2 ∈ Ioo (y.1.2 - H0) (y.1.2 + H0 / 2) at hz
      refine ⟨hBsub y hz.1, ?_⟩
      change b < z.2 ∧ z.2 < T
      constructor
      · linarith [hTimeLeft y, hz.2.1]
      · linarith [hTimeRight y, hz.2.2]
    have hEnergy0 : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B
        (y.1.2 - H0) (y.1.2 + H0 / 2) u G := by
      apply PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict
        (h := hEnergy) (hBsub y)
      intro t ht
      constructor
      · linarith [hTimeLeft y, ht.1]
      · linarith [hTimeRight y, ht.2]
    have hfmeas0 : AEStronglyMeasurable f (volume.restrict U0) :=
      hfmeas.mono_measure (Measure.restrict_mono hU0sub le_rfl)
    have hfBound0 : ∀ᵐ z ∂volume.restrict U0, |f z| ≤ F :=
      ae_mono (Measure.restrict_mono hU0sub le_rfl) hfBound
    have huBound0 : ∀ᵐ z ∂volume.restrict U0, |u z| ≤ M :=
      ae_mono (Measure.restrict_mono hU0sub le_rfl) huBound
    have heq0 := PParabolic.Regularity.Internal.LocalEnergy.Weak.forced_equation_restrict_tests
      hU0sub heq
    obtain ⟨lo, hi, c, hwidth, hbounds, _hintersect, _hCauchy, _hmid, _hcmem, _hRlim, _hHlim⟩ :=
      hcore y.1.1 y.1.2 (R y) (2 * M + 1) F M (hR y) hω hF hM hωM (hsmall y)
        u f G hEnergy0 hfmeas0 hfBound0 heq0 huBound0
    refine ⟨lo j, hi j, ?_, ?_⟩
    · simpa [Ω] using hwidth j
    · simpa only [C] using hbounds j
  exact PParabolic.Regularity.exists_continuous_representative_of_ae_interval_bounds
    Q hQopen C hCopen hCcenter Ω hΩ u hstage

end PParabolic.Regularity
