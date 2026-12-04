/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.SpatialLpMollification
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
import PParabolic.Analysis.Euclidean
import PParabolic.Regularity.Upper.Continuous.Degenerate.Exhaustion

/-! Raw spatial-kernel bounds and uniform mass estimates on boxes. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Analysis.Internal.SpatialLpMollification

private theorem rawKernel_eq_zero_of_large {n : ℕ} (r : Radius)
    {x : PParabolic.Space n} (hx : r.val ≤ PParabolic.spatialLength x) :
    PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel n r x = 0 := by
  have hsum : r.val ^ 2 ≤ ∑ i, x i ^ 2 := by
    rw [← PParabolic.Analysis.spatialLength_sq]
    have hlen : 0 ≤ PParabolic.spatialLength x := by
      simp [PParabolic.spatialLength]
    have hprod : 0 ≤ (PParabolic.spatialLength x - r.val) *
        (PParabolic.spatialLength x + r.val) :=
      mul_nonneg (sub_nonneg.mpr hx) (add_nonneg hlen r.property.le)
    nlinarith [hprod]
  rw [PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel]
  apply Real.smoothTransition.zero_of_nonpos
  have harg : 2 - 2 * (∑ i, x i ^ 2) / r.val ^ 2 ≤ 0 := by
    have hratio : 1 ≤ (∑ i, x i ^ 2) / r.val ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos r.property)).2
      simpa only [one_mul] using hsum
    have hterm : 2 * (∑ i, x i ^ 2) / r.val ^ 2 =
        2 * ((∑ i, x i ^ 2) / r.val ^ 2) := by ring
    rw [hterm]
    nlinarith [hratio]
  exact harg

private theorem spatialLength_nonneg {n : ℕ} (x : PParabolic.Space n) :
    0 ≤ PParabolic.spatialLength x := by
  simp [PParabolic.spatialLength]

private theorem spatialLength_add_le {n : ℕ} (x y : PParabolic.Space n) :
    PParabolic.spatialLength (x + y) ≤
      PParabolic.spatialLength x + PParabolic.spatialLength y := by
  have hxy : PParabolic.HilbertVec.ofVec (x + y) =
      PParabolic.HilbertVec.ofVec x + PParabolic.HilbertVec.ofVec y := by
    apply PiLp.ext
    intro i
    simp
  rw [PParabolic.Analysis.spatialLength_eq_norm, hxy,
    PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
  exact norm_add_le _ _

private theorem spatialLength_smul_eq {n : ℕ} (a : ℝ) (x : PParabolic.Space n) :
    PParabolic.spatialLength (a • x) = |a| * PParabolic.spatialLength x := by
  have hax : PParabolic.HilbertVec.ofVec (a • x) =
      a • PParabolic.HilbertVec.ofVec x := by
    apply PiLp.ext
    intro i
    simp
  rw [PParabolic.Analysis.spatialLength_eq_norm, hax,
    PParabolic.Analysis.spatialLength_eq_norm, norm_smul, Real.norm_eq_abs]

theorem rawKernel_eq_one_of_spatialLength_le {n : ℕ} (r : Radius)
    {x : PParabolic.Space n}
    (hx : PParabolic.spatialLength x ≤ r.val / Real.sqrt 2) :
    PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel n r x = 1 := by
  have hlen : 0 ≤ PParabolic.spatialLength x := by simp [PParabolic.spatialLength]
  have hscaled : PParabolic.spatialLength x / r.val ≤ 1 / Real.sqrt 2 := by
    apply (div_le_iff₀ r.property).2
    calc
      PParabolic.spatialLength x ≤ r.val / Real.sqrt 2 := hx
      _ = (1 / Real.sqrt 2) * r.val := by ring
  have hscaledNonneg : 0 ≤ PParabolic.spatialLength x / r.val :=
    div_nonneg hlen r.property.le
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hunit : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, hsqrt]
  have hprod : 0 ≤ (1 / Real.sqrt 2 - PParabolic.spatialLength x / r.val) *
      (1 / Real.sqrt 2 + PParabolic.spatialLength x / r.val) :=
    mul_nonneg (sub_nonneg.mpr hscaled)
      (add_nonneg (by positivity) hscaledNonneg)
  have hsumratio : (∑ i, x i ^ 2) / r.val ^ 2 ≤ 1 / 2 := by
    rw [← PParabolic.Analysis.spatialLength_sq, ← div_pow]
    nlinarith [hprod, hunit]
  rw [PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel]
  apply Real.smoothTransition.one_of_one_le
  have hterm : 2 * (∑ i, x i ^ 2) / r.val ^ 2 =
      2 * ((∑ i, x i ^ 2) / r.val ^ 2) := by ring
  rw [hterm]
  nlinarith [hsumratio]

theorem rawKernel_le_one {n : ℕ} (r : Radius)
    (x : PParabolic.Space n) :
    PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel n r x ≤ 1 :=
  Real.smoothTransition.le_one _

private theorem integrable_rawKernel_local {n : ℕ} (r : Radius) :
    Integrable (rawKernel n r) volume := by
  let Z := ∫ y, rawKernel n r y
  have hZ : Z ≠ 0 := by
    intro hZ
    have hkernel : kernel n r = fun _ => 0 := by
      funext x
      simp [kernel,
        Z, hZ]
    have hmass := integral_kernel n r
    have hkernel' : kernel n r =
        fun _ => 0 := hkernel
    rw [hkernel'] at hmass
    norm_num at hmass
  have hk : Integrable (kernel n r) volume :=
    (contDiff_kernel n r).continuous
      |>.integrable_of_hasCompactSupport
        (hasCompactSupport_kernel n r)
  have heq : rawKernel n r =
      fun x => Z * kernel n r x := by
    funext x
    change rawKernel n r x =
      Z * (rawKernel n r x /
        (∫ y, rawKernel n r y))
    dsimp [Z]
    symm
    calc
      (∫ y, rawKernel n r y) *
          (rawKernel n r x /
            ∫ y, rawKernel n r y) =
          (∫ y, rawKernel n r y) *
            rawKernel n r x /
              (∫ y, rawKernel n r y) := by
        rw [div_eq_mul_inv]
        ring
      _ = rawKernel n r x := by
        rw [mul_div_cancel_left₀ _ hZ]
  rw [heq]
  change Integrable (fun x => Z • kernel n r x) volume
  exact hk.smul Z

private theorem spatialLength_sub_le {n : ℕ} (x y : PParabolic.Space n) :
    PParabolic.spatialLength (x-y) ≤
      PParabolic.spatialLength x + PParabolic.spatialLength y := by
  have subVec : PParabolic.HilbertVec.ofVec (x - y) =
      PParabolic.HilbertVec.ofVec x - PParabolic.HilbertVec.ofVec y := by
    apply PiLp.ext
    intro i
    simp
  simp only [PParabolic.Analysis.spatialLength_eq_norm, subVec]
  exact norm_sub_le _ _

theorem integral_rawKernel_le_volume_ball {n : ℕ} (r : Radius) :
    (∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel n r y) ≤
      ((volume (PParabolic.FunctionSpaces.quantitativePhysicalBall
        (0 : PParabolic.Space n) r.val)).toReal) := by
  let B := PParabolic.FunctionSpaces.quantitativePhysicalBall
    (0 : PParabolic.Space n) r.val
  have hBmeas : MeasurableSet B := by
    exact (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall 0 r.val).measurableSet
  have hBfinite : volume B ≠ ∞ := by
    exact (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall 0 r.val).measure_lt_top.ne
  have hBind : Integrable (B.indicator (fun _ : PParabolic.Space n => (1 : ℝ))) volume :=
    (integrableOn_const hBfinite).integrable_indicator hBmeas
  have hdom : ∀ y, PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel n r y ≤
      B.indicator (fun _ : PParabolic.Space n => (1 : ℝ)) y := by
    intro y
    by_cases hy : y ∈ B
    · simp only [Set.indicator_of_mem hy]
      exact rawKernel_le_one r y
    · have hy' : r.val ≤ PParabolic.spatialLength y := by
        change ¬ PParabolic.spatialLength (y - 0) < r.val at hy
        have hy'' : ¬ PParabolic.spatialLength y < r.val := by simpa [sub_zero] using hy
        exact le_of_not_gt hy''
      rw [rawKernel_eq_zero_of_large r hy']
      simp [hy]
  have hmono := integral_mono (integrable_rawKernel_local r) hBind hdom
  simpa [B, hBmeas, Measure.real] using hmono

theorem support_rawKernel_subset_physicalBall {n : ℕ} (r : Radius) :
    Function.support (PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel n r) ⊆
      PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) r.val := by
  intro x hx
  by_contra hout
  change ¬ PParabolic.spatialLength (x - 0) < r.val at hout
  have hlarge : r.val ≤ PParabolic.spatialLength x := by
    exact le_of_not_gt (by simpa [sub_zero] using hout)
  have hz := rawKernel_eq_zero_of_large r hlarge
  exact hx (by simp [hz])

theorem inv_eight_zpow_le_integral_kernel_indicator_ball {n : ℕ}
    (c x : PParabolic.Space n) (R δ : ℝ)
    (hR : 0 < R) (hδ : 0 < δ) (hδR : δ ≤ R)
    (hx : PParabolic.spatialLength (x - c) ≤ R) :
    (8 : ℝ) ^ (-(n : ℤ)) ≤
      ∫ y, kernel n ⟨δ, hδ⟩ y *
        (PParabolic.FunctionSpaces.quantitativePhysicalBall c R).indicator
          (fun _ : PParabolic.Space n => (1 : ℝ)) (x - y) := by
  let r : Radius := ⟨δ, hδ⟩
  let Z : ℝ := ∫ y, rawKernel n r y
  let y₀ : PParabolic.Space n := (δ / (4 * R)) • (x - c)
  let A : Set (PParabolic.Space n) :=
    PParabolic.FunctionSpaces.quantitativePhysicalBall y₀ (δ / 8)
  let B : Set (PParabolic.Space n) :=
    PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) δ
  have hcoef_nonneg : 0 ≤ δ / (4 * R) := by positivity
  have hcoef_le : δ / (4 * R) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity : 0 < 4 * R)]
    nlinarith
  have hy₀ : PParabolic.spatialLength y₀ ≤ δ / 4 := by
    dsimp [y₀]
    rw [spatialLength_smul_eq, abs_of_nonneg hcoef_nonneg]
    calc
      δ / (4 * R) * PParabolic.spatialLength (x - c) ≤
          δ / (4 * R) * R := mul_le_mul_of_nonneg_left hx hcoef_nonneg
      _ = δ / 4 := by field_simp [ne_of_gt hR]
  have hcapSmall (y : PParabolic.Space n) (hy : y ∈ A) :
      PParabolic.spatialLength y ≤ δ / 2 := by
    have hdist : PParabolic.spatialLength (y - y₀) < δ / 8 := by
      simpa [A, PParabolic.FunctionSpaces.quantitativePhysicalBall] using hy
    have h := spatialLength_add_le (y - y₀) y₀
    have hdecomp : (y - y₀) + y₀ = y := by abel
    rw [hdecomp] at h
    linarith
  have hcapBall (y : PParabolic.Space n) (hy : y ∈ A) :
      x - y ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall c R := by
    have hdist : PParabolic.spatialLength (y - y₀) < δ / 8 := by
      simpa [A, PParabolic.FunctionSpaces.quantitativePhysicalBall] using hy
    have hfactor_nonneg : 0 ≤ 1 - δ / (4 * R) := by linarith
    have hfactor_le : 1 - δ / (4 * R) ≤ 1 := by linarith
    have hdecomp : x - y - c =
        (1 - δ / (4 * R)) • (x - c) - (y - y₀) := by
      dsimp [y₀]
      ext i
      simp
      ring
    have hbase : PParabolic.spatialLength
        ((1 - δ / (4 * R)) • (x - c)) ≤ R - δ / 4 := by
      rw [spatialLength_smul_eq, abs_of_nonneg hfactor_nonneg]
      calc
        (1 - δ / (4 * R)) * PParabolic.spatialLength (x - c) ≤
            (1 - δ / (4 * R)) * R := mul_le_mul_of_nonneg_left hx hfactor_nonneg
        _ = R - δ / 4 := by field_simp [ne_of_gt hR]
    have hlen : PParabolic.spatialLength (x - y - c) < R := by
      rw [hdecomp]
      calc
        PParabolic.spatialLength
            ((1 - δ / (4 * R)) • (x - c) - (y - y₀)) ≤
            PParabolic.spatialLength ((1 - δ / (4 * R)) • (x - c)) +
              PParabolic.spatialLength (y - y₀) := by
          exact spatialLength_sub_le _ _
        _ < (R - δ / 4) + δ / 8 := add_lt_add_of_le_of_lt hbase hdist
        _ < R := by linarith
    simpa [PParabolic.FunctionSpaces.quantitativePhysicalBall] using hlen
  have hZpos : 0 < Z := by
    have hZnonneg : 0 ≤ Z := by
      apply integral_nonneg
      intro y
      exact Real.smoothTransition.nonneg _
    have hZne : Z ≠ 0 := by
      intro hZ
      have hkernel : kernel n r = fun _ => 0 := by
        funext y
        simp [kernel,
          Z, hZ]
      have hmass := integral_kernel n r
      have hkernel' : kernel n r =
          fun _ => 0 := hkernel
      rw [hkernel'] at hmass
      norm_num at hmass
    exact lt_of_le_of_ne hZnonneg (Ne.symm hZne)
  have hballVolPos : 0 < (volume B).toReal := by
    simpa [B, PParabolic.FunctionSpaces.quantitativePhysicalBall] using
      PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos
        (0 : PParabolic.Space n) hδ
  have hunitVolPos : 0 < (volume (PParabolic.euclideanBall (n := n) 1)).toReal := by
    have := PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos
      (0 : PParabolic.Space n) (by norm_num : (0 : ℝ) < 1)
    simpa [PParabolic.FunctionSpaces.quantitativePhysicalBall, PParabolic.euclideanBall,
      PParabolic.spatialLength] using this
  have hvolratio : (volume A).toReal = (8 : ℝ) ^ (-(n : ℤ)) * (volume B).toReal := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal
      y₀ (by positivity),
      PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal
      (0 : PParabolic.Space n) hδ]
    field_simp [ne_of_gt hδ, ne_of_gt hunitVolPos]
    norm_num [zpow_neg, zpow_natCast, one_div]
    rw [div_pow, div_eq_mul_inv]
    ring
  have hZle : Z ≤ (volume B).toReal := by
    simpa [Z, B] using integral_rawKernel_le_volume_ball r
  have hAmeas : MeasurableSet A := by
    exact (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y₀ _).measurableSet
  have hAfin : volume A ≠ ∞ :=
    (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y₀ _).measure_lt_top.ne
  have hkint : Integrable (kernel n r) volume :=
    (contDiff_kernel n r).continuous
      |>.integrable_of_hasCompactSupport
        (hasCompactSupport_kernel n r)
  have hcapmass : (Z⁻¹) * (volume A).toReal ≤ ∫ y in A, kernel n r y :=
    setIntegral_ge_of_const_le_real hAmeas hAfin
      (fun y hy => by
        rw [kernel]
        have hsqrt2 : Real.sqrt 2 ≤ 2 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
        have hfrac : (1 : ℝ) / 2 ≤ 1 / Real.sqrt 2 := by
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hsqrt2pos]
          nlinarith
        have hplateau : PParabolic.spatialLength y ≤ δ / Real.sqrt 2 := by
          calc
            PParabolic.spatialLength y ≤ δ / 2 := hcapSmall y hy
            _ = δ * (1 / 2 : ℝ) := by ring
            _ ≤ δ * (1 / Real.sqrt 2) := mul_le_mul_of_nonneg_left hfrac hδ.le
            _ = δ / Real.sqrt 2 := by ring
        have hraw := rawKernel_eq_one_of_spatialLength_le r hplateau
        have hkval : kernel n r y = Z⁻¹ := by
          rw [kernel,
            hraw]
          dsimp [Z]
          field_simp [ne_of_gt hZpos]
        exact le_of_eq hkval.symm)
      hkint.integrableOn
  have hcoefMass : (8 : ℝ) ^ (-(n : ℤ)) ≤ (Z⁻¹) * (volume A).toReal := by
    rw [hvolratio]
    calc
      (8 : ℝ) ^ (-(n : ℤ)) = Z⁻¹ * ((8 : ℝ) ^ (-(n : ℤ)) * Z) := by
        field_simp [ne_of_gt hZpos]
      _ ≤ Z⁻¹ * ((8 : ℝ) ^ (-(n : ℤ)) * (volume B).toReal) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hZle (by positivity)) (inv_nonneg.mpr hZpos.le)
  have hAinput : A ⊆ {y : PParabolic.Space n |
      x - y ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall c R} := by
    intro y hy
    exact hcapBall y hy
  have hinputMeas : MeasurableSet {y : PParabolic.Space n |
      x - y ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall c R} := by
    exact (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall c R).preimage
      (continuous_const.sub continuous_id) |>.measurableSet
  have hmassLower : ∫ y in A, kernel n r y ≤
      ∫ y in {y : PParabolic.Space n |
        x - y ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall c R},
          kernel n r y := by
    apply setIntegral_mono_set hkint.integrableOn
    · exact ae_of_all _ (fun y =>
        kernel_nonneg n r y)
    · exact ae_of_all _ (fun y hy => hAinput hy)
  have hmassEq : ∫ y, kernel n r y *
        (PParabolic.FunctionSpaces.quantitativePhysicalBall c R).indicator
          (fun _ : PParabolic.Space n => (1 : ℝ)) (x-y) =
      ∫ y in {y : PParabolic.Space n |
        x - y ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall c R},
          kernel n r y := by
    rw [show (fun y => kernel n r y *
        (PParabolic.FunctionSpaces.quantitativePhysicalBall c R).indicator
          (fun _ : PParabolic.Space n => (1 : ℝ)) (x-y)) =
        {y : PParabolic.Space n |
          x-y ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall c R}.indicator
            (kernel n r) by
      funext y
      by_cases hy : x-y ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall c R
      · simp [hy]
      · simp [hy]]
    exact integral_indicator hinputMeas
  calc
    (8 : ℝ) ^ (-(n : ℤ)) ≤ (Z⁻¹) * (volume A).toReal := hcoefMass
    _ ≤ ∫ y in A, kernel n r y := hcapmass
    _ ≤ ∫ y in {y : PParabolic.Space n |
        x - y ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall c R},
          kernel n r y := hmassLower
    _ = ∫ y, kernel n r y *
        (PParabolic.FunctionSpaces.quantitativePhysicalBall c R).indicator
          (fun _ : PParabolic.Space n => (1 : ℝ)) (x-y) := hmassEq.symm

private theorem timeKernel_even (ε : {r : ℝ // 0 < r}) (t : ℝ) :
    PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε (-t) =
      PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε t := by
  change PParabolic.FunctionSpaces.Internal.Evolution.timeBump ε (-t) /
      (∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeBump ε s) =
    PParabolic.FunctionSpaces.Internal.Evolution.timeBump ε t /
      (∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeBump ε s)
  unfold PParabolic.FunctionSpaces.Internal.Evolution.timeBump
  congr 1
  congr 1
  ring

private theorem integral_eq_interval_of_tsupport {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hs : tsupport f ⊆ Icc a b) :
    (∫ x, f x) = ∫ x in a..b, f x := by
  have hz : ∀ x ∉ Icc a b, f x = 0 := by
    intro x hx
    have hnot : x ∉ Function.support f := by
      intro hmem
      exact hx (hs (subset_closure hmem))
    by_contra hzero
    exact hnot (Function.mem_support.mpr hzero)
  calc
    (∫ x, f x) = ∫ x in Icc a b, f x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ = ∫ x in Ioc a b, f x := integral_Icc_eq_integral_Ioc
    _ = ∫ x in a..b, f x := (intervalIntegral.integral_of_le hab).symm

private theorem time_half_mass (ε : {r : ℝ // 0 < r}) :
    (∫ t in -ε.val..0,
        PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε t) = 1 / 2 ∧
      (∫ t in 0..ε.val,
        PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε t) = 1 / 2 := by
  let k := PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε
  have hsupport : tsupport k ⊆ Icc (-ε.val) ε.val := by
    apply closure_minimal ?_ isClosed_Icc
    rw [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel]
    exact Ioo_subset_Icc_self
  have htotal : (∫ t in -ε.val..ε.val, k t) = 1 := by
    rw [← integral_eq_interval_of_tsupport (by linarith [ε.property]) hsupport]
    exact PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel ε
  have hleftInt : IntervalIntegrable k volume (-ε.val) 0 :=
    (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).continuous
      |>.intervalIntegrable (μ := volume) _ _
  have hrightInt : IntervalIntegrable k volume 0 ε.val :=
    (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).continuous
      |>.intervalIntegrable (μ := volume) _ _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hleftInt hrightInt
  have hequal : (∫ t in -ε.val..0, k t) = ∫ t in 0..ε.val, k t := by
    calc
      (∫ t in -ε.val..0, k t) = ∫ t in 0..ε.val, k (-t) := by
        simpa only [neg_zero, neg_neg] using
          (intervalIntegral.integral_comp_neg (f := k) (a := 0) (b := ε.val)).symm
      _ = ∫ t in 0..ε.val, k t := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact timeKernel_even ε t
  rw [htotal] at hsplit
  constructor <;> linarith

private theorem setIntegral_Icc_eq_interval {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) :
    (∫ t in Icc a b, f t) = ∫ t in a..b, f t := by
  calc
    (∫ t in Icc a b, f t) = ∫ t in Ioc a b, f t := integral_Icc_eq_integral_Ioc
    _ = ∫ t in a..b, f t := (intervalIntegral.integral_of_le hab).symm

private theorem time_kernel_interval_mass
    (ε a b t : ℝ) (hε : 0 < ε)
    (hεlen : 2 * ε ≤ b - a) (ht : t ∈ Icc a b) :
    (1 / 2 : ℝ) ≤
      ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨ε, hε⟩ s *
        (Icc a b).indicator (fun _ : ℝ => (1 : ℝ)) (t - s) := by
  let k := PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨ε, hε⟩
  let G : Set ℝ := {s | t - s ∈ Icc a b}
  have hkint : Integrable k volume :=
    (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ⟨ε, hε⟩).continuous
      |>.integrable_of_hasCompactSupport
        (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ⟨ε, hε⟩)
  have hGmeas : MeasurableSet G := by
    exact measurableSet_Icc.preimage (continuous_const.sub continuous_id).measurable
  have hleft : 0 ≤ᵐ[volume.restrict G] k :=
    ae_of_all _ (fun s => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg ⟨ε, hε⟩ s)
  have hselected : ∃ S : Set ℝ,
      (S = Icc (-ε) 0 ∨ S = Icc 0 ε) ∧ S ⊆ G := by
    by_cases hmid : t ≤ (a + b) / 2
    · refine ⟨Icc (-ε) 0, Or.inl rfl, ?_⟩
      intro s hs
      change t - s ∈ Icc a b
      constructor
      · linarith [ht.1, hs.2]
      · linarith [ht.2, hs.1, hεlen]
    · refine ⟨Icc 0 ε, Or.inr rfl, ?_⟩
      intro s hs
      change t - s ∈ Icc a b
      constructor
      · linarith [ht.1, hs.2, hεlen]
      · linarith [ht.2, hs.1]
  obtain ⟨S, hSform, hSG⟩ := hselected
  have hmono : (∫ s in S, k s) ≤ ∫ s in G, k s := by
    apply setIntegral_mono_set hkint.integrableOn hleft
    exact ae_of_all _ (fun s hs => hSG hs)
  have hhalf : (1 / 2 : ℝ) ≤ ∫ s in S, k s := by
    rcases hSform with hS | hS
    · rw [hS, setIntegral_Icc_eq_interval (by linarith [hε])]
      exact (time_half_mass ⟨ε, hε⟩).1.symm.le
    · rw [hS, setIntegral_Icc_eq_interval (by linarith [hε])]
      exact (time_half_mass ⟨ε, hε⟩).2.symm.le
  have hmassEq : (∫ s, k s * (Icc a b).indicator (fun _ : ℝ => (1 : ℝ)) (t - s)) =
      ∫ s in G, k s := by
    rw [show (fun s => k s * (Icc a b).indicator (fun _ : ℝ => (1 : ℝ)) (t-s)) =
        G.indicator k by
      funext s
      by_cases hs : t-s ∈ Icc a b
      · have hGs : s ∈ G := hs
        rw [Set.indicator_of_mem hs, Set.indicator_of_mem hGs]
        simp
      · have hGs : s ∉ G := hs
        rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hGs]
        simp]
    exact integral_indicator hGmeas
  exact hhalf.trans hmono |>.trans_eq hmassEq.symm

private def openOrthant {n : ℕ} (σ : Fin n → Bool) : Set (PParabolic.Space n) :=
  Set.univ.pi fun i => if σ i then Set.Ioi (0 : ℝ) else Set.Iio 0

private def signEquiv {n : ℕ} (σ : Fin n → Bool) :
    PParabolic.Space n ≃ᵐ PParabolic.Space n where
  toEquiv :=
    { toFun := fun y i => if σ i then y i else -y i
      invFun := fun y i => if σ i then y i else -y i
      left_inv := by
        intro y
        funext i
        by_cases hi : σ i <;> simp [hi]
      right_inv := by
        intro y
        funext i
        by_cases hi : σ i <;> simp [hi] }
  measurable_toFun := by
    exact measurable_pi_lambda _ (fun i =>
      Measurable.ite (p := fun _ : PParabolic.Space n => σ i)
        (MeasurableSet.const (σ i)) (measurable_pi_apply i)
        (measurable_neg.comp (measurable_pi_apply i)))
  measurable_invFun := by
    exact measurable_pi_lambda _ (fun i =>
      Measurable.ite (p := fun _ : PParabolic.Space n => σ i)
        (MeasurableSet.const (σ i)) (measurable_pi_apply i)
        (measurable_neg.comp (measurable_pi_apply i)))

private theorem signEquiv_apply {n : ℕ} (σ : Fin n → Bool)
    (y : PParabolic.Space n) (i : Fin n) :
    signEquiv σ y i = if σ i then y i else -y i := by
  rfl

private theorem signEquiv_measurePreserving {n : ℕ} (σ : Fin n → Bool) :
    MeasurePreserving (signEquiv σ) (volume : Measure (PParabolic.Space n))
      (volume : Measure (PParabolic.Space n)) := by
  rw [volume_pi]
  change MeasurePreserving (fun y i => if σ i then y i else -y i)
    (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
    (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
  refine MeasureTheory.measurePreserving_pi
    (μ := fun _ : Fin n => (volume : Measure ℝ))
    (ν := fun _ : Fin n => (volume : Measure ℝ))
    (f := fun i x => if σ i then x else -x) ?_
  intro i
  cases hi : σ i with
  | false => simpa [hi] using Measure.measurePreserving_neg (volume : Measure ℝ)
  | true => exact ⟨measurable_id, by simp⟩

private theorem kernel_sign_invariant {n : ℕ}
    (r : Radius) (σ : Fin n → Bool) (y : PParabolic.Space n) :
    PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r
      (signEquiv σ y) =
    PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r y := by
  unfold PParabolic.Analysis.Internal.SpatialLpMollification.kernel
    PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel
  have hsum : (∑ i, (signEquiv σ y i) ^ 2) = ∑ i, y i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [signEquiv_apply]
    by_cases hσ : σ i <;> simp [hσ]
  rw [hsum]

private theorem integral_kernel_orthant_eq {n : ℕ}
    (r : Radius) (σ : Fin n → Bool) :
    (∫ y in openOrthant σ,
      PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r y) =
    (∫ y in openOrthant (fun _ => true),
      PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r y) := by
  let e := signEquiv σ
  let k := PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r
  have horthant : MeasurableSet (openOrthant σ) := by
    apply (measurableSet_pi Set.countable_univ).2
    left
    intro i hi
    by_cases hσ : σ i <;> simp [hσ]
  have hpos : MeasurableSet (openOrthant (fun _ : Fin n => true)) := by
    apply (measurableSet_pi Set.countable_univ).2
    left
    intro i hi
    simp
  have hchange := (signEquiv_measurePreserving σ).integral_comp'
    (fun y => (openOrthant (fun _ : Fin n => true)).indicator k y)
  have hfun : ∀ y, (openOrthant (fun _ : Fin n => true)).indicator k (e y) =
      (openOrthant σ).indicator k y := by
    intro y
    by_cases hy : y ∈ openOrthant σ
    · have hey : e y ∈ openOrthant (fun _ : Fin n => true) := by
        intro i hi
        have hyi := (Set.mem_pi.mp hy) i (Set.mem_univ i)
        have happly : e y i = if σ i then y i else -y i :=
          signEquiv_apply σ y i
        rw [happly]
        by_cases hσ : σ i
        · simpa [hσ] using hyi
        · simpa [hσ] using hyi
      have hk : k (e y) = k y := kernel_sign_invariant r σ y
      simp [Set.indicator_of_mem hey, Set.indicator_of_mem hy, hk]
    · have hey : e y ∉ openOrthant (fun _ : Fin n => true) := by
        intro h
        apply hy
        intro i hi'
        have hi := (Set.mem_pi.mp h) i (Set.mem_univ i)
        have happly : e y i = if σ i then y i else -y i :=
          signEquiv_apply σ y i
        rw [happly] at hi
        by_cases hσ : σ i
        · simpa [hσ] using hi
        · simpa [hσ] using hi
      simp [Set.indicator_of_notMem hey, Set.indicator_of_notMem hy]
  calc
    (∫ y in openOrthant σ, k y) = ∫ y, (openOrthant σ).indicator k y :=
      (integral_indicator horthant).symm
    _ = ∫ y, (openOrthant (fun _ : Fin n => true)).indicator k (e y) := by
      congr 1
      funext y
      exact (hfun y).symm
    _ = ∫ y, (openOrthant (fun _ : Fin n => true)).indicator k y := hchange
    _ = ∫ y in openOrthant (fun _ : Fin n => true), k y := integral_indicator hpos

private theorem kernel_integral_eq_orthant_sum {n : ℕ}
    (r : Radius) :
    (∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r y) =
    ∑ σ : Fin n → Bool,
      (∫ y in openOrthant σ,
        PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r y) := by
  classical
  let k := PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r
  have hkint : Integrable k volume :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r).continuous
      |>.integrable_of_hasCompactSupport
        (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r)
  have hcoord : ∀ᵐ y : PParabolic.Space n ∂volume, ∀ i, y i ≠ 0 := by
    rw [volume_pi]
    rw [ae_all_iff]
    intro i
    exact Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) i 0
  have hsum_ae : (fun y =>
      ∑ σ : Fin n → Bool, (openOrthant σ).indicator k y) =ᵐ[volume] k := by
    filter_upwards [hcoord] with y hy
    classical
    let σ₀ : Fin n → Bool := fun i => decide (0 < y i)
    have hmem : y ∈ openOrthant σ₀ := by
      apply Set.mem_pi.2
      intro i hi
      dsimp [σ₀]
      by_cases hi : 0 < y i
      · simp [hi]
      · have hi' : y i < 0 := lt_of_le_of_ne (le_of_not_gt hi) (hy i)
        simp [hi, hi']
    have hunique : ∀ σ : Fin n → Bool, y ∈ openOrthant σ → σ = σ₀ := by
      intro σ hσ
      funext i
      dsimp [σ₀]
      by_cases hi : 0 < y i
      · have hσi := (Set.mem_pi.mp hσ) i (Set.mem_univ i)
        have htrue : σ i = true := by
          cases hs : σ i with
          | false => simp [hs] at hσi; linarith
          | true => rfl
        simp [hi, htrue]
      · have hi' : y i < 0 := lt_of_le_of_ne (le_of_not_gt hi) (hy i)
        have hσi := (Set.mem_pi.mp hσ) i (Set.mem_univ i)
        have hfalse : σ i = false := by
          cases hs : σ i with
          | false => rfl
          | true => simp [hs] at hσi; linarith
        simp [hi, hfalse]
    rw [Finset.sum_eq_single σ₀]
    · simp [Set.indicator_of_mem hmem]
    · intro σ hσ hne
      simp [Set.indicator_of_notMem (fun h => hne (hunique σ h))]
    · intro hnot
      exact (hnot (Finset.mem_univ σ₀)).elim
  have hsum_integral := integral_congr_ae hsum_ae
  rw [← hsum_integral, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro σ hσ
    exact integral_indicator (by
      apply (measurableSet_pi Set.countable_univ).2
      left
      intro i hi
      by_cases hσ : σ i <;> simp [hσ])
  · intro σ hσ
    exact hkint.indicator (by
      apply (measurableSet_pi Set.countable_univ).2
      left
      intro i hi
      by_cases hσ : σ i <;> simp [hσ])

private theorem integral_kernel_pos_orthant {n : ℕ}
    (r : Radius) :
    (2 : ℝ) ^ (-(n : ℤ)) ≤
      (∫ y in openOrthant (fun _ : Fin n => true),
        PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r y) := by
  have hsum := kernel_integral_eq_orthant_sum (n := n) r
  have heq : ∀ σ : Fin n → Bool,
      (∫ y in openOrthant σ,
        PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r y) =
      (∫ y in openOrthant (fun _ : Fin n => true),
        PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r y) :=
    fun σ => integral_kernel_orthant_eq r σ
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  rw [show (∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r y) = 1 from
    PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n r] at hsum
  rw [Finset.sum_congr rfl (fun σ hσ => heq σ)] at hsum
  simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at hsum
  have hpos : 0 < (2 : ℝ) ^ n := by positivity
  rw [zpow_neg, zpow_natCast, inv_le_iff_one_le_mul₀' hpos]
  norm_num at hsum
  exact le_of_eq hsum

/-- For each finite family of solid Euclidean-ball cylinders, this returns
common positive spatial and temporal scales and the fixed kernel-mass lower
bound. -/
private theorem eight_zpow_le_two_zpow (n : ℕ) :
    (8 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
  have hpow : (2 : ℝ) ^ n ≤ (8 : ℝ) ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  simpa only [zpow_neg, zpow_natCast] using
    (inv_le_inv₀ (by positivity : 0 < (8 : ℝ) ^ n)
      (by positivity : 0 < (2 : ℝ) ^ n)).2 hpow

private theorem coord_abs_le_spatialLength {n : ℕ}
    (y : PParabolic.Space n) (i : Fin n) :
    |y i| ≤ PParabolic.spatialLength y := by
  have hsum : y i ^ 2 ≤ ∑ j, y j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
  have hlenSq : PParabolic.spatialLength y ^ 2 = ∑ j, y j ^ 2 :=
    PParabolic.Analysis.spatialLength_sq y
  apply abs_le_of_sq_le_sq
  · rw [hlenSq]
    exact hsum
  · exact spatialLength_nonneg y

/-- For a solid box with every side at least `2δ`, the literal radial kernel
puts at least `2^(-n)` mass in the translated box at each point of the box. -/
theorem spatial_kernel_integral_indicator_box_lower_bound {n : ℕ}
    (lo hi x : PParabolic.Space n) (δ : ℝ)
    (hδ : 0 < δ) (hside : ∀ i, 2 * δ ≤ hi i - lo i)
    (hx : x ∈ Set.Icc lo hi) :
    (2 : ℝ) ^ (-(n : ℤ)) ≤
      ∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n ⟨δ, hδ⟩ y *
        (Set.Icc lo hi).indicator (fun _ : PParabolic.Space n => (1 : ℝ)) (x - y) := by
  let σ : Fin n → Bool := fun i => if δ ≤ x i - lo i then true else false
  let O := openOrthant σ
  let B := PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) δ
  let A := O ∩ B
  let G := {y : PParabolic.Space n | x - y ∈ Set.Icc lo hi}
  let k := PParabolic.Analysis.Internal.SpatialLpMollification.kernel n ⟨δ, hδ⟩
  have hO : MeasurableSet O := by
    apply (measurableSet_pi Set.countable_univ).2
    left
    intro i hi
    by_cases hs : σ i <;> simp [hs]
  have hB : MeasurableSet B :=
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall 0 δ).measurableSet
  have hA : MeasurableSet A := hO.inter hB
  have hboxMeas : MeasurableSet (Set.Icc lo hi) := isClosed_Icc.measurableSet
  have hG : MeasurableSet G := by
    exact hboxMeas.preimage (continuous_const.sub continuous_id).measurable
  have hsupportBall : ∀ y, y ∉ B → k y = 0 := by
    intro y hy
    have hy' : ¬ PParabolic.spatialLength y < δ := by
      simpa [B, PParabolic.FunctionSpaces.quantitativePhysicalBall, sub_zero] using hy
    have hlarge : δ ≤ PParabolic.spatialLength y := le_of_not_gt hy'
    change PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel n ⟨δ, hδ⟩ y /
      (∫ z, PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel n ⟨δ, hδ⟩ z) = 0
    rw [rawKernel_eq_zero_of_large ⟨δ, hδ⟩ hlarge]
    simp
  have hIcc : ∀ i, lo i ≤ x i ∧ x i ≤ hi i := by
    have hx' := Set.mem_Icc.mp hx
    intro i
    exact ⟨hx'.1 i, hx'.2 i⟩
  have hroom : ∀ i, if σ i then δ ≤ x i - lo i else δ ≤ hi i - x i := by
    intro i
    dsimp [σ]
    by_cases hleft : δ ≤ x i - lo i
    · simp [hleft]
    · have hright : δ ≤ hi i - x i := by
        have hwidth := hside i
        have hleft' : x i - lo i < δ := lt_of_not_ge hleft
        linarith
      simp [hleft, hright]
  have hAtoG : A ⊆ G := by
    intro y hy
    rcases hy with ⟨hyO, hyB⟩
    have hyNorm : PParabolic.spatialLength y < δ := by
      simpa [B, PParabolic.FunctionSpaces.quantitativePhysicalBall, sub_zero] using hyB
    have hcoord : ∀ i, |y i| < δ := by
      intro i
      exact (coord_abs_le_spatialLength y i).trans_lt hyNorm
    change x - y ∈ Set.Icc lo hi
    change lo ≤ x - y ∧ x - y ≤ hi
    constructor
    · intro i
      change lo i ≤ x i - y i
      have hxi := (hIcc i).1
      have hyi := (Set.mem_pi.mp hyO) i (Set.mem_univ i)
      have hri := hroom i
      by_cases hs : σ i
      · have hypos : 0 < y i := by simpa [hs] using hyi
        have hylt : y i < δ := by simpa [abs_of_pos hypos] using hcoord i
        simp [hs] at hri
        linarith
      · have hyneg : y i < 0 := by simpa [hs] using hyi
        linarith
    · intro i
      change x i - y i ≤ hi i
      have hxi := (hIcc i).2
      have hyi := (Set.mem_pi.mp hyO) i (Set.mem_univ i)
      have hri := hroom i
      by_cases hs : σ i
      · have hypos : 0 < y i := by simpa [hs] using hyi
        linarith
      · have hyneg : y i < 0 := by simpa [hs] using hyi
        have hylt : -y i < δ := by simpa [abs_of_neg hyneg] using hcoord i
        simp [hs] at hri
        linarith
  have hkernelInt : Integrable k volume :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n ⟨δ, hδ⟩).continuous
      |>.integrable_of_hasCompactSupport
        (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n ⟨δ, hδ⟩)
  have hindicator : A.indicator k = O.indicator k := by
    funext y
    by_cases hyO : y ∈ O
    · by_cases hyB : y ∈ B
      · simp [A, hyO, hyB]
      · have hk0 := hsupportBall y hyB
        simp [A, hyO, hyB, hk0]
    · simp [A, hyO]
  have hcapMass :
      (∫ y in A, k y) = (∫ y in O, k y) := by
    calc
      (∫ y in A, k y) = ∫ y, A.indicator k y := (integral_indicator hA).symm
      _ = ∫ y, O.indicator k y := by
        rw [hindicator]
      _ = ∫ y in O, k y := integral_indicator hO
  have hmassLower : (∫ y in A, k y) ≤ ∫ y in G, k y := by
    apply setIntegral_mono_set hkernelInt.integrableOn
    · exact ae_of_all _ (fun y =>
        PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n ⟨δ, hδ⟩ y)
    · exact ae_of_all _ (fun y hy => hAtoG hy)
  have hmassEq :
      (∫ y, k y * (Set.Icc lo hi).indicator (fun _ : PParabolic.Space n => (1 : ℝ)) (x-y)) =
        ∫ y in G, k y := by
    rw [show (fun y => k y *
        (Set.Icc lo hi).indicator (fun _ : PParabolic.Space n => (1 : ℝ)) (x-y)) =
        G.indicator k by
      funext y
      by_cases hy : x-y ∈ Set.Icc lo hi
      · have hGy : y ∈ G := hy
        rw [Set.indicator_of_mem hGy]
        rw [Set.indicator_of_mem hy]
        simp
      · have hGy : y ∉ G := hy
        rw [Set.indicator_of_notMem hGy]
        rw [Set.indicator_of_notMem hy]
        simp]
    exact integral_indicator hG
  have horthantMass := integral_kernel_pos_orthant (n := n) ⟨δ, hδ⟩
  calc
    (2 : ℝ) ^ (-(n : ℤ)) ≤ ∫ y in O, k y := by
      simpa [O, k] using horthantMass.trans_eq
        (integral_kernel_orthant_eq (n := n) ⟨δ, hδ⟩ σ).symm
    _ = ∫ y in A, k y := hcapMass.symm
    _ ≤ ∫ y in G, k y := hmassLower
    _ = ∫ y, k y * (Set.Icc lo hi).indicator
        (fun _ : PParabolic.Space n => (1 : ℝ)) (x-y) := hmassEq.symm

private theorem exists_positive_list_lower_bound (rs : List ℝ)
    (hpos : ∀ r ∈ rs, 0 < r) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ rs, r₀ ≤ r := by
  induction rs with
  | nil => exact ⟨1, by norm_num, by simp⟩
  | cons r rs ih =>
      have hr : 0 < r := hpos r (by simp)
      obtain ⟨r₀, hr₀, hbound⟩ := ih (fun q hq => hpos q (by simp [hq]))
      refine ⟨min r₀ r, lt_min hr₀ hr, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hbound q hq)

private theorem exists_uniform_box_scales {n : ℕ}
    (cs : List ((PParabolic.Space n × PParabolic.Space n) × (ℝ × ℝ)))
    (hbox : ∀ c ∈ cs, ∀ i, c.1.1 i < c.1.2 i)
    (ht : ∀ c ∈ cs, c.2.1 < c.2.2) :
    ∃ ε₀ δ₀ : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧
      ∀ c ∈ cs, ε₀ ≤ (c.2.2 - c.2.1) / 2 ∧
        ∀ i, δ₀ ≤ (c.1.2 i - c.1.1 i) / 2 := by
  let timeHalves := cs.map fun c => (c.2.2 - c.2.1) / 2
  let sideHalves := cs.flatMap fun c =>
    (Finset.univ.toList).map fun i => (c.1.2 i - c.1.1 i) / 2
  have htimePositive : ∀ r ∈ timeHalves, 0 < r := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨c, hc, hrc⟩
    rw [← hrc]
    have htc := ht c hc
    linarith
  have hsidePositive : ∀ r ∈ sideHalves, 0 < r := by
    intro r hr
    rcases List.mem_flatMap.mp hr with ⟨c, hc, hr⟩
    rcases List.mem_map.mp hr with ⟨i, hi, hri⟩
    rw [← hri]
    have hci := hbox c hc i
    linarith
  obtain ⟨ε₀, hε₀, htimeBound⟩ :=
    exists_positive_list_lower_bound timeHalves htimePositive
  obtain ⟨δ₀, hδ₀, hsideBound⟩ :=
    exists_positive_list_lower_bound sideHalves hsidePositive
  refine ⟨ε₀, δ₀, hε₀, hδ₀, ?_⟩
  intro c hc
  constructor
  · apply htimeBound
    unfold timeHalves
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  · intro i
    apply hsideBound
    unfold sideHalves
    apply List.mem_flatMap.mpr
    refine ⟨c, hc, ?_⟩
    apply List.mem_map.mpr
    refine ⟨i, ?_, rfl⟩
    simp

/-- For every finite family of solid box cylinders, choose one pair of
positive scales and a product mass lower bound at every point in each box. -/
theorem exists_uniform_box_cylinder_kernel_mass_lower_bound {n : ℕ} (hn : 2 ≤ n)
    (cs : List ((PParabolic.Space n × PParabolic.Space n) × (ℝ × ℝ)))
    (hbox : ∀ c ∈ cs, ∀ i, c.1.1 i < c.1.2 i)
    (ht : ∀ c ∈ cs, c.2.1 < c.2.2) :
    ∃ ε₀ δ₀ : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧
      ∀ ε δ : ℝ, (hε : 0 < ε) → ε < ε₀ → (hδ : 0 < δ) → δ < δ₀ →
        ∀ c ∈ cs, ∀ x t,
          x ∈ Set.Icc c.1.1 c.1.2 →
          t ∈ Icc c.2.1 c.2.2 →
          (8 : ℝ) ^ (-(n : ℤ)) / 2 ≤
            (∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨ε, hε⟩ s *
              (Icc c.2.1 c.2.2).indicator (fun _ : ℝ => (1 : ℝ)) (t-s)) *
            (∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n ⟨δ, hδ⟩ y *
              (Set.Icc c.1.1 c.1.2).indicator
                (fun _ : PParabolic.Space n => (1 : ℝ)) (x-y)) := by
  have _hn_positive : 0 < n := by omega
  obtain ⟨ε₀, δ₀, hε₀, hδ₀, hscales⟩ :=
    exists_uniform_box_scales cs hbox ht
  refine ⟨ε₀, δ₀, hε₀, hδ₀, ?_⟩
  intro ε δ hε hεsmall hδ hδsmall c hc x t hx htime
  have hscale := hscales c hc
  have hεlen : 2 * ε ≤ c.2.2 - c.2.1 := by
    have hεhalf : ε < (c.2.2 - c.2.1) / 2 := lt_of_lt_of_le hεsmall hscale.1
    linarith
  have hδside : ∀ i, 2 * δ ≤ c.1.2 i - c.1.1 i := by
    intro i
    have hδhalf : δ < (c.1.2 i - c.1.1 i) / 2 :=
      lt_of_lt_of_le hδsmall (hscale.2 i)
    linarith
  have htmass :=
    time_kernel_interval_mass ε c.2.1 c.2.2 t hε hεlen htime
  have hsmass :=
    spatial_kernel_integral_indicator_box_lower_bound c.1.1 c.1.2 x δ hδ hδside hx
  have hsmassWeak : (8 : ℝ) ^ (-(n : ℤ)) ≤
      ∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n ⟨δ, hδ⟩ y *
        (Set.Icc c.1.1 c.1.2).indicator
          (fun _ : PParabolic.Space n => (1 : ℝ)) (x-y) := by
    exact (eight_zpow_le_two_zpow n).trans hsmass
  calc
    (8 : ℝ) ^ (-(n : ℤ)) / 2 =
        (1 / 2) * (8 : ℝ) ^ (-(n : ℤ) ) := by ring
    _ ≤
        (∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨ε, hε⟩ s *
          (Icc c.2.1 c.2.2).indicator (fun _ : ℝ => (1 : ℝ)) (t-s)) *
        (∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n ⟨δ, hδ⟩ y *
          (Set.Icc c.1.1 c.1.2).indicator
            (fun _ : PParabolic.Space n => (1 : ℝ)) (x-y)) := by
      exact mul_le_mul htmass hsmassWeak (by positivity)
        (by linarith [htmass])


end PParabolic.Analysis.Internal.SpatialLpMollification

end
