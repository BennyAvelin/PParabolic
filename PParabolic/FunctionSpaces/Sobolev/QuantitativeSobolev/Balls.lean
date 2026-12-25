/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/
module
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Spatial
public import PParabolic.Analysis.Geometry.EuclideanBall

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic


/-! # Physical ball Sobolev bounds with the actual radius scaling -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Topology

namespace Wiener

/-- The translated physical Euclidean ball, in the source coordinate carrier. -/
def _root_.PParabolic.FunctionSpaces.quantitativePhysicalBall {n : ℕ} (x0 : PParabolic.Space n) (R : ℝ) : Set (PParabolic.Space n) :=
  {x | PParabolic.spatialLength (x - x0) < R}

theorem _root_.PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero {n : ℕ} (R : ℝ) :
    PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) R = PParabolic.euclideanBall R := by
  ext x
  simp only [PParabolic.FunctionSpaces.quantitativePhysicalBall, PParabolic.euclideanBall, sub_zero, Set.mem_ofPred_eq]

theorem _root_.PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall {n : ℕ} (x0 : PParabolic.Space n) (R : ℝ) :
    IsOpen (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) :=
  (PParabolic.Analysis.isOpen_euclideanBall R).preimage (continuous_id.sub continuous_const)

theorem _root_.PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_subset_ball {n : ℕ} (x0 : PParabolic.Space n) (R : ℝ) :
    PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ⊆ Metric.ball x0 R := by
  intro x hx
  have hnorm : ‖x - x0‖ ≤ PParabolic.spatialLength (x - x0) := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (x - x0)) i
  exact hnorm.trans_lt hx

theorem _root_.PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall {n : ℕ} (x0 : PParabolic.Space n) (R : ℝ) :
    Bornology.IsBounded (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) :=
  Metric.isBounded_ball.subset (PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_subset_ball x0 R)

/-- Physical-ball volume is controlled by a coordinate cube of the same radius. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.volume_quantitativePhysicalBall_le {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) :
    volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ≤ ENNReal.ofReal ((2 * R) ^ n) := by
  calc
    volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ≤ volume (Metric.ball x0 R) :=
      measure_mono (PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_subset_ball x0 R)
    _ = _ := by simpa only [Fintype.card_fin] using Real.volume_pi_ball x0 hR

theorem _root_.PParabolic.FunctionSpaces.Internal.volume_quantitativePhysicalBall_rpow_le {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R)
    (a : ℝ) (ha : 0 ≤ a) :
    volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ^ a ≤
      ENNReal.ofReal 2 ^ ((n : ℝ) * a) * ENNReal.ofReal R ^ ((n : ℝ) * a) := by
  calc
    volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ^ a ≤ ENNReal.ofReal ((2 * R) ^ n) ^ a :=
      ENNReal.rpow_le_rpow (PParabolic.FunctionSpaces.Internal.volume_quantitativePhysicalBall_le x0 hR) ha
    _ = (ENNReal.ofReal 2 * ENNReal.ofReal R) ^ ((n : ℝ) * a) := by
      rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, ENNReal.ofReal_mul (by norm_num)]
    _ = _ := ENNReal.mul_rpow_of_nonneg _ _ (mul_nonneg (Nat.cast_nonneg _) ha)

/-- The radius power in the physical Sobolev inequality is forced by the
critical-r exponent relation, including when r<p. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.sobolev_radius_exponent {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (r q : ℝ≥0)
    (hq : (q : ℝ)⁻¹ = (r : ℝ)⁻¹ - (n : ℝ)⁻¹) :
    1 + (n : ℝ) / (q : ℝ) - (n : ℝ) / p.val =
      (n : ℝ) * (1 / (r : ℝ) - 1 / p.val) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hn))
  simp only [div_eq_mul_inv, hq, one_mul]
  field_simp [hn0]
  ring

/-- The constant is selected before the center, radius and function. The exact
unnormalized radius exponent is retained even in the noncritical p range. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_physical_ball_sobolev_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (r q : ℝ≥0)
    (hr : 1 ≤ r) (hrp : (r : ℝ) ≤ p.val) (hrn : (r : ℝ) < (n : ℝ))
    (hq : (q : ℝ)⁻¹ = (r : ℝ)⁻¹ - (n : ℝ)⁻¹) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (x0 : PParabolic.Space n) (R : ℝ), 0 < R →
    ∀ u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) p.q,
      eLpNorm u.toW1pFunction.toFun q (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal R ^ (1 + (n : ℝ) / (q : ℝ) - (n : ℝ) / p.val) *
        eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q
          (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)) := by
  let a : ℝ := 1 / (r : ℝ) - 1 / p.val
  have ha : 0 ≤ a := sub_nonneg.mpr (one_div_le_one_div_of_le
    (lt_of_lt_of_le zero_lt_one (by exact_mod_cast hr)) hrp)
  let C₀ : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) (r : ℝ) * n
  let C : ℝ≥0 := C₀ * (2 : ℝ≥0) ^ ((n : ℝ) * a) + 1
  refine ⟨C, by dsimp [C]; positivity, fun x0 R hR u => ?_⟩
  have hC : (C₀ : ℝ≥0∞) * ENNReal.ofReal 2 ^ ((n : ℝ) * a) ≤ (C : ℝ≥0∞) := by
    have hc : C₀ * (2 : ℝ≥0) ^ ((n : ℝ) * a) ≤ C := le_add_of_nonneg_right zero_le_one
    exact_mod_cast (by
      simpa only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (mul_nonneg (Nat.cast_nonneg _) ha),
        ENNReal.coe_ofNat] using (show
          ((C₀ * (2 : ℝ≥0) ^ ((n : ℝ) * a) : ℝ≥0) : ℝ≥0∞) ≤ (C : ℝ≥0∞) from
            ENNReal.coe_le_coe.mpr hc))
  calc
    eLpNorm u.toW1pFunction.toFun q (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)) ≤
        ((C₀ : ℝ≥0∞) * volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ^ a) *
          eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q
            (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)) := by
      simpa only [C₀, ENNReal.coe_mul, ENNReal.coe_natCast] using
        (PParabolic.FunctionSpaces.W10pFunction.Internal.quantitative_sobolev_physical (u := u) (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall x0 R) p r q hr hrp hrn hq)
    _ ≤ ((C₀ : ℝ≥0∞) *
        (ENNReal.ofReal 2 ^ ((n : ℝ) * a) * ENNReal.ofReal R ^ ((n : ℝ) * a))) *
          eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q
            (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)) := by
      gcongr
      exact PParabolic.FunctionSpaces.Internal.volume_quantitativePhysicalBall_rpow_le x0 hR a ha
    _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal R ^ ((n : ℝ) * a) *
          eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q
            (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)) := by
      rw [← mul_assoc (C₀ : ℝ≥0∞)]
      exact mul_le_mul' (mul_le_mul' hC le_rfl) le_rfl
    _ = _ := by rw [PParabolic.FunctionSpaces.Internal.sobolev_radius_exponent hn p r q hq]

/-- The source average form has exactly one power of the physical radius.
The constant is independent of radius, center and function. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_physical_ball_sobolev_average_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (r q : ℝ≥0)
    (hr : 1 ≤ r) (hrp : (r : ℝ) ≤ p.val) (hrn : (r : ℝ) < (n : ℝ))
    (hq : (q : ℝ)⁻¹ = (r : ℝ)⁻¹ - (n : ℝ)⁻¹) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (x0 : PParabolic.Space n) (R : ℝ), 0 < R →
    ∀ u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) p.q,
      volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ^ (-1 / (q : ℝ)) *
        eLpNorm u.toW1pFunction.toFun q (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal R *
        (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ^ (-1 / p.val) *
          eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q
            (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R))) := by
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  let C₀ : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) (r : ℝ) * n
  let C : ℝ≥0 := C₀ * 2 + 1
  refine ⟨C, by dsimp [C]; positivity, fun x0 R hR u => ?_⟩
  let V : ℝ≥0∞ := volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)
  have hV0 : V ≠ 0 := ne_of_gt ((PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 R).measure_pos volume
    ⟨x0, by simpa only [PParabolic.FunctionSpaces.quantitativePhysicalBall, Set.mem_ofPred_eq, sub_self,
      PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec, WithLp.toLp_zero, norm_zero] using hR⟩)
  have hVtop : V ≠ ⊤ := (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall x0 R).measure_lt_top.ne
  have hdim : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
  have hV : V ^ (1 / (n : ℝ)) ≤ ENNReal.ofReal 2 * ENNReal.ofReal R := by
    simpa only [hdim, ENNReal.rpow_one] using
      PParabolic.FunctionSpaces.Internal.volume_quantitativePhysicalBall_rpow_le x0 hR (1 / (n : ℝ)) (by positivity)
  have hsplit : V ^ (-1 / (q : ℝ)) * V ^ (1 / (r : ℝ) - 1 / p.val) =
      V ^ (1 / (n : ℝ)) * V ^ (-1 / p.val) := by
    rw [← ENNReal.rpow_add _ _ hV0 hVtop, ← ENNReal.rpow_add _ _ hV0 hVtop]
    congr 1
    simp only [div_eq_mul_inv, one_mul, neg_mul, hq]
    ring
  have hC : (C₀ : ℝ≥0∞) * ENNReal.ofReal 2 ≤ (C : ℝ≥0∞) := by
    have hc : C₀ * 2 ≤ C := le_add_of_nonneg_right zero_le_one
    exact_mod_cast hc
  calc
    V ^ (-1 / (q : ℝ)) *
        eLpNorm u.toW1pFunction.toFun q (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)) ≤
      V ^ (-1 / (q : ℝ)) *
        (((C₀ : ℝ≥0∞) * V ^ (1 / (r : ℝ) - 1 / p.val)) *
          eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q
            (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R))) := by
      gcongr
      simpa only [C₀, ENNReal.coe_mul, ENNReal.coe_natCast] using
        (PParabolic.FunctionSpaces.W10pFunction.Internal.quantitative_sobolev_physical (u := u) (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall x0 R)
          p r q hr hrp hrn hq)
    _ = (C₀ : ℝ≥0∞) * V ^ (1 / (n : ℝ)) *
        (V ^ (-1 / p.val) * eLpNorm
          (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q
            (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R))) := by
      calc
        _ = (C₀ : ℝ≥0∞) *
          (V ^ (-1 / (q : ℝ)) * V ^ (1 / (r : ℝ) - 1 / p.val)) *
          eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q
            (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)) := by ring
        _ = _ := by rw [hsplit]; ring
    _ ≤ (C₀ : ℝ≥0∞) * (ENNReal.ofReal 2 * ENNReal.ofReal R) *
        (V ^ (-1 / p.val) * eLpNorm
          (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q
            (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R))) := by gcongr
    _ ≤ _ := by
      rw [← mul_assoc (C₀ : ℝ≥0∞)]
      exact mul_le_mul' (mul_le_mul' hC le_rfl) le_rfl

end Wiener

@[expose] public section

open MeasureTheory
open Filter
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PParabolic.FunctionSpaces.Internal

/-- A fixed critical Sobolev constant
controls the physical (L^p) norm on (B_{2r}) by (r) times the whole-space
physical gradient norm. -/
theorem exists_lp_norm_le_radius_mul_gradient_norm {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ (r : ℝ), 0 < r → ∀ (w : PParabolic.Space n → ℝ),
        ContDiff ℝ (∞ : ℕ∞ω) w → HasCompactSupport w →
        eLpNorm w p.q
            (volume.restrict
              (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (2 * r))) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal r *
            eLpNorm (PParabolic.FunctionSpaces.smoothSpatialGradient w) p.q volume := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hnNe : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have hp0 : 0 < p.val := lt_trans (by norm_num) hp
  let pN : ℝ≥0 := ⟨p.val, hp0.le⟩
  have hpNval : (pN : ℝ) = p.val := rfl
  have hpNq : (pN : ℝ≥0∞) = p.q := by
    calc
      (pN : ℝ≥0∞) = ENNReal.ofReal (pN : ℝ) :=
        (ENNReal.ofReal_eq_coe_nnreal pN.property).symm
      _ = ENNReal.ofReal p.val := by rw [hpNval]
      _ = p.q := rfl
  let qR : ℝ := (n : ℝ) * p.val / ((n : ℝ) - p.val)
  have hqRpos : 0 < qR := by
    dsimp [qR]
    exact div_pos (mul_pos hnR hp0) (sub_pos.mpr hpn)
  let qN : ℝ≥0 := ⟨qR, hqRpos.le⟩
  have hqNval : (qN : ℝ) = qR := rfl
  let qE : ℝ≥0∞ := qN
  have hqEeq : qE = ENNReal.ofReal qR := by
    calc
      qE = (qN : ℝ≥0∞) := rfl
      _ = ENNReal.ofReal (qN : ℝ) :=
        (ENNReal.ofReal_eq_coe_nnreal qN.property).symm
      _ = ENNReal.ofReal qR := by rw [hqNval]
  have hqEToReal : qE.toReal = qR := by
    rw [hqEeq, ENNReal.toReal_ofReal hqRpos.le]
  have hpqR : p.val < qR := by
    dsimp [qR]
    rw [lt_div_iff₀ (sub_pos.mpr hpn)]
    calc
      p.val * ((n : ℝ) - p.val) < p.val * (n : ℝ) :=
        mul_lt_mul_of_pos_left (sub_lt_self _ hp0) hp0
      _ = (n : ℝ) * p.val := by ring
  have hpqN : pN ≤ qN := by exact_mod_cast hpqR.le
  have hpqE : p.q ≤ qE := by
    rw [← hpNq]
    change (pN : ℝ≥0∞) ≤ (qN : ℝ≥0∞)
    exact ENNReal.coe_le_coe.mpr hpqN
  have hfinrank : Module.finrank ℝ (PParabolic.Space n) = n := by
    simp [PParabolic.Space]
  have hnrank : 0 < Module.finrank ℝ (PParabolic.Space n) := by
    rw [hfinrank]
    exact hn0
  have hpNone : (1 : ℝ≥0) ≤ pN := by
    exact_mod_cast (show (1 : ℝ) ≤ p.val from (by norm_num : (1 : ℝ) ≤ 2).trans hp.le)
  have hqrelation : (qN : ℝ)⁻¹ = (pN : ℝ)⁻¹ - (Module.finrank ℝ (PParabolic.Space n) : ℝ)⁻¹ := by
    rw [hqNval, hpNval, hfinrank]
    dsimp [qR]
    field_simp [ne_of_gt hp0, hnNe, ne_of_gt (sub_pos.mpr hpn)]
  let C₀ : ℝ≥0 :=
    SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) p.val * n
  let C : ℝ≥0 := C₀ * 4 + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro r hr w hw hcompact
  let B := PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (2 * r)
  have hnroot : (n : ℝ) * (1 / (n : ℝ)) = 1 := by
    field_simp [hnNe]
  have hvolroot : volume B ^ (1 / (n : ℝ)) ≤ ENNReal.ofReal 4 * ENNReal.ofReal r := by
    calc
      volume B ^ (1 / (n : ℝ)) ≤
          ENNReal.ofReal 2 ^ ((n : ℝ) * (1 / (n : ℝ))) *
            ENNReal.ofReal (2 * r) ^ ((n : ℝ) * (1 / (n : ℝ))) :=
        PParabolic.FunctionSpaces.Internal.volume_quantitativePhysicalBall_rpow_le
          (0 : PParabolic.Space n) (R := 2 * r) (by positivity)
          (1 / (n : ℝ)) (by positivity)
      _ = ENNReal.ofReal 4 * ENNReal.ofReal r := by
        simp only [hnroot, ENNReal.rpow_one]
        calc
          ENNReal.ofReal 2 * ENNReal.ofReal (2 * r) = ENNReal.ofReal (4 * r) := by
            rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1
            ring
          _ = ENNReal.ofReal 4 * ENNReal.ofReal r := by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have hqexponent : 1 / p.val - 1 / qR = 1 / (n : ℝ) := by
    have hqrel : qR⁻¹ = p.val⁻¹ - (n : ℝ)⁻¹ := by
      simpa only [hqNval, hpNval, hfinrank] using hqrelation
    calc
      1 / p.val - 1 / qR = p.val⁻¹ - qR⁻¹ := by simp [one_div]
      _ = 1 / (n : ℝ) := by rw [hqrel]; ring
  have hmeasure : AEStronglyMeasurable w (volume.restrict B) :=
    hw.continuous.aestronglyMeasurable
  have hholder₀ :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := p.q) (q := qE) hpqE hmeasure
  have hholder :
      eLpNorm w p.q (volume.restrict B) ≤
        eLpNorm w qE (volume.restrict B) * volume B ^ (1 / (n : ℝ)) := by
    simpa only [Measure.restrict_apply_univ, PParabolic.Exponent.q_toReal,
      hqEToReal, hqexponent] using hholder₀
  have hrestrict : eLpNorm w qE (volume.restrict B) ≤ eLpNorm w qE volume :=
    eLpNorm_mono_measure w Measure.restrict_le_self
  have hsobolev :=
    eLpNorm_le_eLpNorm_fderiv_of_eq (μ := volume)
      (hw.of_le (by simp)) hcompact
      (p := pN) (p' := qN) hpNone hnrank hqrelation
  have hsobolev' :
      eLpNorm w qE volume ≤
        (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) p.val) *
          eLpNorm (fderiv ℝ w) p.q volume := by
    simpa only [qE, hpNq, hpNval] using hsobolev
  have hpoint (x : PParabolic.Space n) :
      ‖fderiv ℝ w x‖₊ ≤ (n : ℝ≥0) *
        ‖PParabolic.FunctionSpaces.smoothSpatialGradient w x‖₊ := by
    exact_mod_cast
      PParabolic.FunctionSpaces.Internal.norm_fderiv_le_dim_mul_norm_smooth_spatial_gradient w x
  have hpointAE : ∀ᵐ x ∂volume,
      ‖fderiv ℝ w x‖₊ ≤ (n : ℝ≥0) *
        ‖PParabolic.FunctionSpaces.smoothSpatialGradient w x‖₊ :=
    Filter.Eventually.of_forall hpoint
  have hgradient₀ :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (f := fderiv ℝ w) (g := PParabolic.FunctionSpaces.smoothSpatialGradient w)
      (μ := volume) (c := (n : ℝ≥0))
      ((hw.continuous_fderiv (by norm_num)).aestronglyMeasurable) hpointAE p.q
  have hgradient :
      eLpNorm (fderiv ℝ w) p.q volume ≤
        (n : ℝ≥0∞) * eLpNorm (PParabolic.FunctionSpaces.smoothSpatialGradient w) p.q volume := by
    simpa [ENNReal.smul_def, smul_eq_mul] using hgradient₀
  have hglobal :
      eLpNorm w qE volume ≤
        (C₀ : ℝ≥0∞) *
          eLpNorm (PParabolic.FunctionSpaces.smoothSpatialGradient w) p.q volume := by
    calc
      eLpNorm w qE volume ≤
          (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) p.val) *
            eLpNorm (fderiv ℝ w) p.q volume := hsobolev'
      _ ≤
          (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) p.val) *
            ((n : ℝ≥0∞) *
              eLpNorm (PParabolic.FunctionSpaces.smoothSpatialGradient w) p.q volume) :=
        mul_le_mul_of_nonneg_left hgradient (by positivity)
      _ = (C₀ : ℝ≥0∞) *
          eLpNorm (PParabolic.FunctionSpaces.smoothSpatialGradient w) p.q volume := by
        simp [C₀, mul_assoc]
  have hCbound : C₀ * 4 ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right zero_le_one
  have hCboundENN :
      (C₀ : ℝ≥0∞) * ENNReal.ofReal 4 ≤ (C : ℝ≥0∞) := by
    simpa using (ENNReal.coe_le_coe.mpr hCbound)
  have hcoeff :
      (C₀ : ℝ≥0∞) * (ENNReal.ofReal 4 * ENNReal.ofReal r) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal r := by
    calc
      (C₀ : ℝ≥0∞) * (ENNReal.ofReal 4 * ENNReal.ofReal r) =
          ((C₀ : ℝ≥0∞) * ENNReal.ofReal 4) * ENNReal.ofReal r := by ring
      _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal r :=
        mul_le_mul_of_nonneg_right hCboundENN (by positivity)
  calc
    eLpNorm w p.q (volume.restrict B) ≤
        eLpNorm w qE (volume.restrict B) * volume B ^ (1 / (n : ℝ)) := hholder
    _ ≤ eLpNorm w qE volume * volume B ^ (1 / (n : ℝ)) := by
      exact mul_le_mul hrestrict le_rfl (by positivity) (by positivity)
    _ ≤
        (C₀ : ℝ≥0∞) *
          eLpNorm (PParabolic.FunctionSpaces.smoothSpatialGradient w) p.q volume *
            (ENNReal.ofReal 4 * ENNReal.ofReal r) := by
      exact mul_le_mul hglobal hvolroot (by positivity) (by positivity)
    _ ≤
        (C : ℝ≥0∞) * ENNReal.ofReal r *
          eLpNorm (PParabolic.FunctionSpaces.smoothSpatialGradient w) p.q volume := by
      calc
        (C₀ : ℝ≥0∞) *
            eLpNorm (PParabolic.FunctionSpaces.smoothSpatialGradient w) p.q volume *
              (ENNReal.ofReal 4 * ENNReal.ofReal r) =
          ((C₀ : ℝ≥0∞) * (ENNReal.ofReal 4 * ENNReal.ofReal r)) *
            eLpNorm (PParabolic.FunctionSpaces.smoothSpatialGradient w) p.q volume := by ring
        _ ≤ ((C : ℝ≥0∞) * ENNReal.ofReal r) *
            eLpNorm (PParabolic.FunctionSpaces.smoothSpatialGradient w) p.q volume :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = _ := by ring

end PParabolic.FunctionSpaces.Internal

end
