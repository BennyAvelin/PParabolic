/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Degenerate.ColdTailMoment
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
public import PParabolic.Regularity.Degenerate.Cold.LiteralDefinitions
import PParabolic.Regularity.Moser.Cutoff.Product
import PParabolic.Equation.Weak.TruncatedEnergy
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Degenerate

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_reverse_holder_cutoffs (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ rho : ℝ, 1 < rho → rho < 2 → ∀ M : ℕ,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M 0 = 2 ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M (M+1) = rho ∧
      ∀ j : ℕ, j ≤ M → ∃ phi : PParabolic.Space n × ℝ → ℝ,
        (∃ K : ℝ≥0, LipschitzWith K phi) ∧
        (∀ z, 0 ≤ phi z ∧ phi z ≤ 1) ∧
        (∀ z ∈ PParabolic.euclideanBall (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M (j+1)) ×ˢ
            Ioo 0 ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M (j+1))^p.val), phi z = 1) ∧
        (∀ t ∈ Icc 0 ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M j)^p.val),
          tsupport (fun x => phi (x,t)) ⊆ PParabolic.euclideanBall (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M j)) ∧
        (∀ x, phi (x,(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M j)^p.val) = 0) ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M j) ×ˢ
            Ioo 0 ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M j)^p.val)),
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖ ≤ C*(2 : ℝ)^(j : ℝ)/(2-rho) ∧
          max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z) 0 ≤
            C*(2 : ℝ)^((j : ℝ)*p.val)/(2-rho)^p.val) := by
  obtain ⟨K,hK0,hK⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_transition_derivative_bound
  let C : ℝ := 1+16*K+2*K*2^p.val
  have hC : 0 < C := by dsimp [C]; positivity
  have _hn0 : 0 < n := by omega
  have hCsp : 16*K ≤ C := by
    dsimp [C]
    have hp2 : 0 ≤ (2:ℝ)^p.val := Real.rpow_nonneg (by norm_num) _
    nlinarith [mul_nonneg hK0 hp2]
  have hCtm : 2*K*2^p.val ≤ C := by
    dsimp [C]
    have hp2 : 0 ≤ (2:ℝ)^p.val := Real.rpow_nonneg (by norm_num) _
    nlinarith [mul_nonneg hK0 hp2]
  refine ⟨C,hC,?_⟩
  intro rho hrho hrho2 M
  let B : ℝ := 1-(2:ℝ)^(-(M:ℝ)-1)
  let delta : ℝ := 2-rho
  have hdelta : 0 < delta := by dsimp [delta]; linarith
  have hdelta1 : delta ≤ 1 := by dsimp [delta]; linarith
  have hpowNegSucc (k : ℕ) : (2:ℝ)^(-(k:ℝ)-1) = (2^(k+1))⁻¹ := by
    have hexp : -(k:ℝ)-1 = -((k+1:ℕ):ℝ) := by
      rw [Nat.cast_add,Nat.cast_one]
      ring
    rw [hexp,Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)) ((k+1:ℕ):ℝ)]
    rw [← Real.rpow_natCast]
  have hpowM : (2:ℝ)^(-(M:ℝ)-1) < 1 := by
    rw [hpowNegSucc]
    have hpow : 1 < (2:ℝ)^(M+1) := by
      exact one_lt_pow₀ (by norm_num : 1 < (2:ℝ)) (by omega)
    exact inv_lt_one_of_one_lt₀ hpow
  have hB : 0 < B := by dsimp [B]; linarith
  have hB1 : B ≤ 1 := by
    dsimp [B]
    linarith [Real.rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) (-(M:ℝ)-1)]
  have hpowHalf (j : ℕ) :
      (2:ℝ)^(-(j:ℝ)-1) = (2:ℝ)^(-(j:ℝ))/2 := by
    calc
      (2:ℝ)^(-(j:ℝ)-1) = (2:ℝ)^(-(j:ℝ)+(-1)) := by rfl
      _ = (2:ℝ)^(-(j:ℝ))*(2:ℝ)^(-1) :=
        Real.rpow_add (by norm_num : 0 < (2:ℝ)) (-(j:ℝ)) (-1)
      _ = (2:ℝ)^(-(j:ℝ))/2 := by
        rw [Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)) 1,Real.rpow_one]
        ring
  have hrad0 : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M 0 = 2 := by
    simp [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius]
  have hradEnd : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M (M+1) = rho := by
    unfold PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius
    have hexp : -((M+1:ℕ):ℝ) = -(M:ℝ)-1 := by
      have hc : ((M+1:ℕ):ℝ) = (M:ℝ)+1 := by push_cast; ring
      rw [hc]
      ring
    rw [show (2:ℝ)^(-((M+1:ℕ):ℝ)) = (2:ℝ)^(-(M:ℝ)-1) by rw [hexp]]
    have hnz : 1-(2:ℝ)^(-(M:ℝ)-1) ≠ 0 := ne_of_gt hB
    field_simp [hnz]
    ring
  refine ⟨hrad0,hradEnd,?_⟩
  intro j hj
  let R : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M j
  let r : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M (j+1)
  have hjEnd : j+1 ≤ M+1 := by omega
  have hpowOrder : (2:ℝ)^(-(M:ℝ)-1) ≤ (2:ℝ)^(-(j:ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ))
    have hjR : (j:ℝ) ≤ M := by exact_mod_cast hj
    linarith
  have hpowJle1 : (2:ℝ)^(-(j:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : 1 ≤ (2:ℝ))
      (neg_nonpos.mpr (Nat.cast_nonneg j))
  have hRbounds : rho ≤ R ∧ R ≤ 2 := by
    have hnum0 : 0 ≤ 1-(2:ℝ)^(-(j:ℝ)) := sub_nonneg.mpr hpowJle1
    have hnumB : 1-(2:ℝ)^(-(j:ℝ)) ≤ B := by
      dsimp only [B]
      exact sub_le_sub_left hpowOrder 1
    have hfrac0 : 0 ≤ (1-(2:ℝ)^(-(j:ℝ)))/B := div_nonneg hnum0 hB.le
    have hfrac1 : (1-(2:ℝ)^(-(j:ℝ)))/B ≤ 1 := (div_le_one hB).2 hnumB
    have hfrac1' : (1-(2:ℝ)^(-(j:ℝ)))/(1-(2:ℝ)^(-(M:ℝ)-1)) ≤ 1 := by
      simpa only [B] using hfrac1
    have hfrac0' : 0 ≤ (1-(2:ℝ)^(-(j:ℝ)))/(1-(2:ℝ)^(-(M:ℝ)-1)) := by
      simpa only [B] using hfrac0
    constructor
    · have hformula : R = 2-delta*((1-(2:ℝ)^(-(j:ℝ)))/(1-(2:ℝ)^(-(M:ℝ)-1))) := by
        dsimp only [R,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius,delta]
        ring
      have hprod : delta*((1-(2:ℝ)^(-(j:ℝ)))/(1-(2:ℝ)^(-(M:ℝ)-1))) ≤ delta := by
        calc
          _ ≤ delta*1 := mul_le_mul_of_nonneg_left hfrac1' hdelta.le
          _ = delta := by ring
      rw [hformula]
      have hdeltaEq : delta = 2-rho := rfl
      calc
        rho = 2-delta := by rw [hdeltaEq]; ring
        _ ≤ 2-delta*((1-(2:ℝ)^(-(j:ℝ)))/(1-(2:ℝ)^(-(M:ℝ)-1))) := by linarith [hprod]
    · have hformula : R = 2-delta*((1-(2:ℝ)^(-(j:ℝ)))/(1-(2:ℝ)^(-(M:ℝ)-1))) := by
        dsimp only [R,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius,delta]
        ring
      have hprod : 0 ≤ delta*((1-(2:ℝ)^(-(j:ℝ)))/(1-(2:ℝ)^(-(M:ℝ)-1))) :=
        mul_nonneg hdelta.le hfrac0'
      rw [hformula]
      linarith [hprod]
  have hrhoR0 : 0 < R := by
    have hrho0 : 0 < rho := by linarith
    exact lt_of_lt_of_le hrho0 hRbounds.1
  have hrhoR1 : 0 < r := by
    have hrrbounds : rho ≤ r ∧ r ≤ 2 := by
      have hnum0 : 0 ≤ 1-(2:ℝ)^(-((j+1:ℕ):ℝ)) :=
        sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : 1 ≤ (2:ℝ))
          (neg_nonpos.mpr (Nat.cast_nonneg (j+1))))
      have hnumB : 1-(2:ℝ)^(-((j+1:ℕ):ℝ)) ≤ B := by
        have hj1 : ((j+1:ℕ):ℝ) ≤ (M+1:ℕ) := by exact_mod_cast hjEnd
        have hpow1 : (2:ℝ)^(-(M:ℝ)-1) ≤ (2:ℝ)^(-((j+1:ℕ):ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ))
          have hc : ((j+1:ℕ):ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast hjEnd
          linarith
        dsimp only [B]
        exact sub_le_sub_left hpow1 1
      have hfrac0 : 0 ≤ (1-(2:ℝ)^(-((j+1:ℕ):ℝ)))/B := div_nonneg hnum0 hB.le
      have hfrac1 : (1-(2:ℝ)^(-((j+1:ℕ):ℝ)))/B ≤ 1 := (div_le_one hB).2 hnumB
      have hfrac0' : 0 ≤ (1-(2:ℝ)^(-((j+1:ℕ):ℝ)))/(1-(2:ℝ)^(-(M:ℝ)-1)) := by
        simpa only [B] using hfrac0
      have hfrac1' : (1-(2:ℝ)^(-((j+1:ℕ):ℝ)))/(1-(2:ℝ)^(-(M:ℝ)-1)) ≤ 1 := by
        simpa only [B] using hfrac1
      constructor
      · have hformula : r = 2-delta*((1-(2:ℝ)^(-((j+1:ℕ):ℝ)))/(1-(2:ℝ)^(-(M:ℝ)-1))) := by
          dsimp only [r,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius,delta]
          ring
        have hprod : delta*((1-(2:ℝ)^(-((j+1:ℕ):ℝ)))/(1-(2:ℝ)^(-(M:ℝ)-1))) ≤ delta := by
          calc
            _ ≤ delta*1 := mul_le_mul_of_nonneg_left hfrac1' hdelta.le
            _ = delta := by ring
        rw [hformula]
        calc
          rho = 2-delta := by rw [show delta = 2-rho from rfl]; ring
          _ ≤ 2-delta*((1-(2:ℝ)^(-((j+1:ℕ):ℝ)))/(1-(2:ℝ)^(-(M:ℝ)-1))) := by linarith [hprod]
      · have hformula : r = 2-delta*((1-(2:ℝ)^(-((j+1:ℕ):ℝ)))/(1-(2:ℝ)^(-(M:ℝ)-1))) := by
          dsimp only [r,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius,delta]
          ring
        have hprod : 0 ≤ delta*((1-(2:ℝ)^(-((j+1:ℕ):ℝ)))/(1-(2:ℝ)^(-(M:ℝ)-1))) :=
          mul_nonneg hdelta.le hfrac0'
        rw [hformula]
        linarith [hprod]
    have hrr : rho ≤ r := hrrbounds.1
    exact lt_of_lt_of_le (by linarith : 0 < rho) hrr
  have hrR : r < R := by
    have hgapform : R-r = delta*(2:ℝ)^(-(j:ℝ)-1)/B := by
      dsimp only [R,r,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius,delta,B]
      rw [show -((j+1:ℕ):ℝ) = -(j:ℝ)-1 by
          have hc : ((j+1:ℕ):ℝ) = (j:ℝ)+1 := by push_cast; ring
          rw [hc]
          ring,
        hpowHalf j]
      field_simp [hB.ne']
      ring
    have hgap0 : 0 < delta*(2:ℝ)^(-(j:ℝ)-1)/B :=
      div_pos (mul_pos hdelta (Real.rpow_pos_of_pos (by norm_num) _)) hB
    linarith [hgapform,hgap0]
  have hgapform : R-r = delta*(2:ℝ)^(-(j:ℝ)-1)/B := by
    dsimp only [R,r,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius,delta,B]
    rw [show -((j+1:ℕ):ℝ) = -(j:ℝ)-1 by
        have hc : ((j+1:ℕ):ℝ) = (j:ℝ)+1 := by push_cast; ring
        rw [hc]
        ring,
      hpowHalf j]
    field_simp [hB.ne']
    ring
  have hgaplow : delta*(2:ℝ)^(-(j:ℝ)-1) ≤ R-r := by
    rw [hgapform]
    apply (le_div_iff₀ hB).2
    have hnonneg : 0 ≤ delta*(2:ℝ)^(-(j:ℝ)-1) :=
      mul_nonneg hdelta.le (Real.rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) (-(j:ℝ)-1))
    calc
      delta*(2:ℝ)^(-(j:ℝ)-1)*B ≤ delta*(2:ℝ)^(-(j:ℝ)-1)*1 :=
        mul_le_mul_of_nonneg_left hB1 hnonneg
      _ = delta*(2:ℝ)^(-(j:ℝ)-1) := by ring
  have hgap : 0 < R-r := sub_pos.mpr hrR
  have ha0 : 0 < r^p.val := Real.rpow_pos_of_pos hrhoR1 p.val
  have hab : r^p.val < R^p.val := Real.rpow_lt_rpow hrhoR1.le hrR p.pos
  have htimegap : (R^p.val-r^p.val) ≥ (R-r)^p.val := by
    have h := Real.add_rpow_le_rpow_add hrhoR1.le hgap.le (by linarith only [hp])
    have hRadd : R = r+(R-r) := by ring
    have hpow : (r+(R-r))^p.val = R^p.val := by rw [← hRadd]
    linarith
  let lower : ℝ := delta*(2:ℝ)^(-(j:ℝ)-1)
  have hlower : 0 < lower := by dsimp [lower]; positivity
  have hgaplowerPow : lower^p.val ≤ (R-r)^p.val :=
    by
      apply Real.rpow_le_rpow
      · exact hlower.le
      · exact hgaplow
      · exact le_of_lt (by linarith only [hp] : 0 < p.val)
  have hlowerPow : lower^p.val = delta^p.val / (2:ℝ)^(((j:ℝ)+1)*p.val) := by
    dsimp only [lower]
    rw [Real.mul_rpow hdelta.le (Real.rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) _)]
    rw [← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
    rw [show (-(j:ℝ)-1)*p.val = -(((j:ℝ)+1)*p.val) by ring,
      Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ))]
    rw [div_eq_mul_inv]
  have hexp : ((j:ℝ)+1)*p.val = (j:ℝ)*p.val+p.val := by ring
  have hpowExp : (2:ℝ)^(((j:ℝ)+1)*p.val) =
      (2:ℝ)^((j:ℝ)*p.val)*(2:ℝ)^p.val := by
    rw [hexp,Real.rpow_add (by norm_num)]
  let a := r^p.val
  let b := R^p.val
  let psi : PParabolic.Space n → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R
  let theta : ℝ → ℝ := fun t => PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0 t *
    (1-PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b t)
  let phi : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest psi theta
  have hpsi : ContDiff ℝ (⊤ : ℕ∞) psi := PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_spatialCutoff n r R
  have htheta : ContDiff ℝ (⊤ : ℕ∞) theta := by
    dsimp only [theta]
    exact PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff (-1) 0 |>.mul
      ((contDiff_const.sub (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff a b)))
  have htheta01 : ∀ t, 0 ≤ theta t ∧ theta t ≤ 1 := by
    intro t
    dsimp only [theta]
    obtain ⟨hL0,hL1⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_bounds (-1) 0 t
    obtain ⟨hU0,hU1⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_bounds a b t
    constructor
    · exact mul_nonneg hL0 (sub_nonneg.mpr hU1)
    · exact mul_le_one₀ hL1 (sub_nonneg.mpr hU1) (sub_le_self 1 hU0)
  have htheta_compact : HasCompactSupport theta := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Icc (-1:ℝ) b) (isCompact_Icc)
    intro t ht
    change theta t ≠ 0 at ht
    constructor
    · by_contra h
      have htlt : t < -1 := lt_of_not_ge h
      have hzero : PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0 t = 0 :=
        PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_zero (by norm_num) (by linarith)
      apply ht
      change PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0 t *
        (1-PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b t) = 0
      rw [hzero]
      ring
    · by_contra h
      have htgt : b < t := lt_of_not_ge h
      have hone : PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b t = 1 :=
        PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_one hab (le_of_lt htgt)
      apply ht
      change PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0 t *
        (1-PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b t) = 0
      rw [hone]
      ring
  have htheta_support : tsupport theta ⊆ Icc (-1) b := by
    have hsupport : Function.support theta ⊆ Icc (-1) b := by
      intro t ht
      change theta t ≠ 0 at ht
      constructor
      · by_contra h
        have htlt : t < -1 := lt_of_not_ge h
        have hzero := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_zero
          (by norm_num : (-1:ℝ) < 0) (by linarith : t ≤ (-1+0:ℝ)/2)
        apply ht
        change PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0 t *
          (1-PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b t) = 0
        rw [hzero]
        ring
      · by_contra h
        have htgt : b < t := lt_of_not_ge h
        have hone := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_one hab (le_of_lt htgt)
        apply ht
        change PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0 t *
          (1-PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b t) = 0
        rw [hone]
        ring
    exact closure_minimal hsupport isClosed_Icc
  have hpsi_compact : HasCompactSupport psi :=
    PParabolic.Regularity.Internal.LocalEnergy.Moser.hasCompactSupport_spatialCutoff (le_of_lt hrhoR1) hrR
  have hphi_cont : ContDiff ℝ (⊤ : ℕ∞) phi := by
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hpsi htheta
  have hphi_compact : HasCompactSupport phi := by
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hpsi_compact htheta_compact
  obtain ⟨Lip,hLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hphi_compact hphi_cont (by simp)
  refine ⟨phi,⟨Lip,hLip⟩,?_⟩
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_⟩
  · intro z
    dsimp only [phi,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest]
    obtain ⟨hψ0,hψ1⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_bounds r R z.1
    obtain ⟨hθ0,hθ1⟩ := htheta01 z.2
    exact ⟨mul_nonneg hψ0 hθ0,mul_le_one₀ hψ1 hθ0 hθ1⟩
  · intro z hz
    obtain ⟨hx,ht⟩ := hz
    dsimp only [phi,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest]
    have hlowone : PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0 z.2 = 1 :=
      PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_one (by norm_num) (le_of_lt ht.1)
    have hupzero : PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b z.2 = 0 :=
      PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_zero hab (by
        have hmid : r^p.val ≤ (a+b)/2 := by dsimp only [a,b]; linarith [hab]
        exact le_trans ht.2.le hmid)
    change PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R z.1 *
      (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0 z.2 *
        (1-PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b z.2)) = 1
    rw [PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_one (le_of_lt hrhoR1) hrR (le_of_lt (by
      change PParabolic.spatialLength z.1 < r at hx
      exact hx)),hlowone,hupzero]
    ring
  · intro t ht
    dsimp only [phi,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest]
    exact (tsupport_mul_subset_left).trans
      (PParabolic.Regularity.Internal.LocalEnergy.Moser.tsupport_spatialCutoff_subset (le_of_lt hrhoR1) hrR)
  · intro x
    dsimp only [phi,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest,theta]
    rw [PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_one hab (by rfl)]
    ring
  · have hsp : ∀ z : PParabolic.Space n × ℝ,
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖ ≤ C*(2:ℝ)^(j:ℝ)/delta := by
      intro z
      rw [show phi = PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest psi theta by rfl,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hpsi htheta]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (htheta01 z.2).1]
      have hgrad := PParabolic.Regularity.Internal.LocalEnergy.Moser.norm_smoothSpatialGradient_spatialCutoff_le
        hK0 hK (le_of_lt hrhoR1) hrR z.1
      have hinv : (R-r)⁻¹ ≤ (2^(j+1:ℕ))/delta := by
        calc
          (R-r)⁻¹ ≤ lower⁻¹ := by
            simpa only [one_div] using one_div_le_one_div_of_le hlower hgaplow
          _ = (2^(j+1:ℕ))/delta := by
            dsimp only [lower]
            rw [hpowNegSucc j]
            field_simp [ne_of_gt hdelta]
      have hpowj : (2:ℝ)^(j+1:ℕ) = 2*(2:ℝ)^(j:ℝ) := by
        rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one, Real.rpow_add (by norm_num), Real.rpow_one]
        ring
      have hgrad' : 8*K/(R-r) ≤ 16*K*(2:ℝ)^(j:ℝ)/delta := by
        calc
          _ = 8*K*(R-r)⁻¹ := by ring
          _ ≤ 8*K*((2^(j+1:ℕ))/delta) := mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = 16*K*(2:ℝ)^(j:ℝ)/delta := by rw [hpowj]; ring
      exact (mul_le_of_le_one_left (norm_nonneg _) (htheta01 z.2).2).trans
        (hgrad.trans (hgrad'.trans (by
          apply div_le_div_of_nonneg_right _ (le_of_lt hdelta)
          exact mul_le_mul_of_nonneg_right hCsp (Real.rpow_nonneg (by norm_num) _))))
    have htime : ∀ z : PParabolic.Space n × ℝ, z.2 ∈ Ioo 0 b →
        max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z) 0 ≤ C*(2:ℝ)^((j:ℝ)*p.val)/delta^p.val := by
      intro z hzt
      rw [show phi = PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest psi theta by rfl,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hpsi htheta]
      have hlowone : PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0 z.2 = 1 :=
        PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_one (by norm_num) hzt.1.le
      have hlowder : deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0) z.2 = 0 := by
        rw [PParabolic.Regularity.Internal.LocalEnergy.Moser.deriv_bottomCutoff]
        have harg : 1 < ((z.2 - (-1+0:ℝ)/2)/(0-(-1+0:ℝ)/2)) := by
          norm_num
          nlinarith [hzt.1]
        rw [PParabolic.Regularity.Internal.LocalEnergy.Moser.deriv_smoothTransition_eq_zero_of_one_lt harg]
        simp
      have hthetader : deriv theta z.2 = -deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b) z.2 := by
        change deriv ((PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0) *
          (fun t => 1-PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b t)) z.2 = _
        have hlowdiff : DifferentiableAt ℝ (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0) z.2 :=
          (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff (-1) 0).differentiable (by norm_num) z.2
        have hupdiff : DifferentiableAt ℝ (fun t => 1-PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b t) z.2 :=
          ((contDiff_const.sub (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff a b)).differentiable
            (by norm_num) z.2)
        rw [deriv_mul hlowdiff hupdiff,hlowder,hlowone]
        simp
      have hdt := PParabolic.Regularity.Internal.LocalEnergy.Moser.abs_deriv_bottomCutoff_le hab hK z.2
      have hdt' : |deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b) z.2| ≤ 2*K/(b-a) := hdt
      have hlowerB : lower^p.val ≤ b-a := by
        dsimp only [a,b]
        exact le_trans hgaplowerPow htimegap
      have htimeLower : 2*K/(b-a) ≤ 2*K/lower^p.val := by
        apply div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*K)
          (Real.rpow_pos_of_pos hlower p.val) hlowerB
      have hpowerbound : 2*K/lower^p.val ≤ C*(2:ℝ)^((j:ℝ)*p.val)/delta^p.val := by
        rw [hlowerPow,hpowExp]
        have hcoeff : 2*K*2^p.val ≤ C := hCtm
        have hmul : 0 ≤ (2:ℝ)^((j:ℝ)*p.val)/delta^p.val := div_nonneg
          (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hdelta.le _)
        calc
          _ = (2*K*2^p.val)*((2:ℝ)^((j:ℝ)*p.val)/delta^p.val) := by field_simp
          _ ≤ C*((2:ℝ)^((j:ℝ)*p.val)/delta^p.val) := mul_le_mul_of_nonneg_right hcoeff hmul
          _ = _ := by ring
      have habs : |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z| ≤ C*(2:ℝ)^((j:ℝ)*p.val)/delta^p.val := by
        rw [show PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z = psi z.1*deriv theta z.2 by
          rw [show phi = PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest psi theta by rfl,
            PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hpsi htheta]]
        rw [abs_mul,abs_of_nonneg (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_bounds r R z.1).1,
          hthetader,abs_neg]
        exact (mul_le_of_le_one_left (abs_nonneg _) (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_bounds r R z.1).2).trans
          (hdt'.trans (htimeLower.trans hpowerbound))
      have hderivEq : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z = psi z.1*deriv theta z.2 := by
        rw [show phi = PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest psi theta by rfl,
          PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hpsi htheta]
      rw [max_le_iff]
      constructor
      · have habs' := habs
        rw [hderivEq] at habs'
        exact (neg_le_abs _).trans habs'
      · positivity
    have hmeas : MeasurableSet
        (PParabolic.euclideanBall (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M j) ×ˢ Ioo (0:ℝ) ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M j)^p.val)) :=
      (PParabolic.Analysis.isOpen_euclideanBall (n := n) _).measurableSet.prod measurableSet_Ioo
    filter_upwards [ae_restrict_mem hmeas] with z hz
    exact ⟨hsp z,htime z hz.2⟩

end Wiener.LocalEnergy.Degenerate
