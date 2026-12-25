/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.EllipticBoundaryDecay.Foundation
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Regularity.Continuity.ReciprocalSquareEstimate
import PParabolic.Elliptic.EllipticBoundaryDecay.SingularClock
import PParabolic.Regularity.Continuity.DRPOS
import PParabolic.Dirichlet.Resolutivity.Dirichlet.CylinderBoundaryDecay.Truncation
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


public section
noncomputable section

open Set MeasureTheory Filter Wiener Wiener.Comparison
open scoped Topology ENNReal

namespace Wiener.Resolutivity.Dirichlet

private theorem dc24_boundaryMaximum_mono {n : ℕ} (p : PParabolic.Exponent)
    (ν : ℝ)
    (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (r0 F : ℝ)
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hdata : PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 F w G)
    (r s : ℝ) (hr : 0 < r) (hrs : r ≤ s) (hs : s < r0) :
    PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r ≤ PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w s := by
  obtain ⟨hDopen,_hLip,_hfront,_hr0,_hF,_hdens,_hsub,_htrace,hpos,hbd⟩ := hdata
  obtain ⟨B,hB⟩ := hbd
  have hpos0 : ∀ᵐ x ∂volume, x ∈ D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 → 0 ≤ w x :=
    (ae_restrict_iff' (hDopen.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0)).measurableSet).mp hpos
  have hbound0 : ∀ᵐ x ∂volume, x ∈ D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 → w x ≤ B :=
    (ae_restrict_iff' (hDopen.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0)).measurableSet).mp hB
  have hposS : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s),
      0 ≤ D.indicator w x := by
    filter_upwards [ae_mono Measure.restrict_le_self hpos0,
      ae_restrict_mem (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 s).measurableSet] with x hx hxS
    by_cases hxD : x ∈ D
    · simp only [indicator_of_mem hxD]
      exact hx ⟨hxD,hxS.trans hs⟩
    · simp only [indicator_of_notMem hxD,le_rfl]
  have hboundS : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s),
      D.indicator w x ≤ max B 0 := by
    filter_upwards [ae_mono Measure.restrict_le_self hbound0,
      ae_restrict_mem (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 s).measurableSet] with x hx hxS
    by_cases hxD : x ∈ D
    · simp only [indicator_of_mem hxD]
      exact (hx ⟨hxD,hxS.trans hs⟩).trans (le_max_left _ _)
    · simp only [indicator_of_notMem hxD]
      exact le_max_right _ _
  have hsmallLow : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r),
      (0:EReal) ≤ ((D.indicator w x:ℝ):EReal) := by
    have hballSub : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ⊆
        PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s := by
      intro x hx
      exact hx.trans_le hrs
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hballSub) hposS] with x hx
    exact EReal.coe_le_coe_iff.mpr hx
  have hlargeUp : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s),
      ((D.indicator w x:ℝ):EReal) ≤ (max B 0:EReal) := by
    filter_upwards [hboundS] with x hx
    exact EReal.coe_le_coe_iff.mpr hx
  have hball : (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r).Nonempty := by
    refine ⟨x0,?_⟩
    simpa only [PParabolic.Elliptic.Internal.Comparison.centeredBall,mem_ofPred_eq,sub_self,PParabolic.spatialLength,Pi.zero_apply,
      zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,Real.sqrt_zero] using hr
  have hμ : volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) ≠ 0 := by
    intro hzero
    exact (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measure_pos volume hball |>.ne'
      (Measure.restrict_eq_zero.mp hzero)
  have hnebot : (ae (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r))).NeBot :=
    ae_neBot.mpr hμ
  change essSup (fun x => ((D.indicator w x:ℝ):EReal))
      (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)) ≤
    essSup (fun x => ((D.indicator w x:ℝ):EReal))
      (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s))
  exact essSup_mono_measure'
    (Measure.restrict_mono_set volume (fun _ hx => hx.trans_le hrs))
    (@IsBoundedUnder.isCoboundedUnder_le _ _ _ _ _ hnebot
      (isBoundedUnder_of_eventually_ge hsmallLow))
    (isBoundedUnder_of_eventually_le hlargeUp)

private theorem dc24_dr86Cube_volume {n : ℕ} {rho : ℝ} (hrho : 0 < rho)
    (x0 : PParabolic.Space n) :
    (volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho x0)).toReal = (2*rho)^n := by
  let K := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho x0
  have hK : K = Set.univ.pi (fun i : Fin n => Set.Ioo (x0 i-rho) (x0 i+rho)) := by
    ext x
    simp only [K,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube,Set.mem_ofPred_eq,
      Set.mem_univ_pi,Set.mem_Ioo]
    constructor
    · intro hx i
      have h := abs_lt.mp (hx i)
      constructor <;> linarith
    · intro hx i
      have h := hx i
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
  rw [show volume K = volume (Set.univ.pi
    (fun i : Fin n => Set.Ioo (x0 i-rho) (x0 i+rho))) by rw [hK]]
  rw [Real.volume_pi_Ioo_toReal]
  · have hlen (i : Fin n) : (x0 i+rho)-(x0 i-rho) = 2*rho := by ring
    simp [hlen,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  · intro i
    dsimp
    linarith

private theorem dc24_centeredBall_subset_cube {n : ℕ} {rho : ℝ} (_hrho : 0 < rho)
    (x0 : PParabolic.Space n) : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho ⊆
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho x0 := by
  intro x hx i
  have hcoord : |x i-x0 i| ≤ PParabolic.spatialLength (x-x0) := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using
      (PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (x-x0)) i)
  exact lt_of_le_of_lt hcoord hx

private theorem dc24_closed_cube16_subset_ball {n : ℕ} (hn : 1 ≤ n)
    {rho : ℝ} (hrho : 0 < rho) (x0 : PParabolic.Space n) :
    closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*rho) x0) ⊆
      PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (32*Real.sqrt (n:ℝ)*rho) := by
  let C : Set (PParabolic.Space n) := {x | ∀ i, |x i-x0 i| ≤ 16*rho}
  have hclosed : IsClosed C := by
    dsimp only [C]
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    have heval : Continuous (fun x : PParabolic.Space n => x i-x0 i) :=
      (continuous_apply i).sub continuous_const
    change IsClosed {x : PParabolic.Space n | |x i-x0 i| ≤ 16*rho}
    exact isClosed_le (continuous_abs.comp heval) continuous_const
  have hsub : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*rho) x0 ⊆ C := by
    intro x hx
    change ∀ i, |x i-x0 i| ≤ 16*rho
    intro i
    exact (le_of_lt (hx i))
  have hclosure : closure
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*rho) x0) ⊆ C :=
    closure_minimal hsub hclosed
  intro x hx
  have hcoord (i : Fin n) : |x i-x0 i| ≤ 16*rho := hclosure hx i
  have hsum : ∑ i : Fin n, (x i-x0 i)^2 ≤ (n:ℝ)*(16*rho)^2 := by
    calc
      _ ≤ ∑ _i : Fin n, (16*rho)^2 := by
        apply Finset.sum_le_sum
        intro i hi
        have habs := hcoord i
        rcases abs_le.mp habs with ⟨hlo,hhi⟩
        nlinarith [sq_nonneg (16*rho-(x i-x0 i)),
          sq_nonneg (16*rho+(x i-x0 i))]
      _ = (n:ℝ)*(16*rho)^2 := by simp [Finset.sum_const,Finset.card_univ]
  have hroot : (n:ℝ)*(16*rho)^2 = (16*Real.sqrt (n:ℝ)*rho)^2 := by
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
    have hsqrt : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hn0
    nlinarith [Real.sq_sqrt hn0.le]
  have hlength : PParabolic.spatialLength (x-x0) ≤ 16*Real.sqrt (n:ℝ)*rho := by
    rw [PParabolic.spatialLength]
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · rw [← hroot]
      exact hsum
  have hstrict : 16*Real.sqrt (n:ℝ)*rho < 32*Real.sqrt (n:ℝ)*rho := by
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
    have hsqrt : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hn0
    nlinarith
  exact lt_of_le_of_lt hlength hstrict

private theorem dc24_exterior_measure_fraction {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (ν : ℝ) (hν : 0 < ν) (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n)
    (r0 F : ℝ) (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hdata : PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 F w G)
    {rho : ℝ} (hrho : 0 < rho) (hrhor0 : rho ≤ r0) :
    let K := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho x0
    let alpha := min (1/2:ℝ)
      (ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*(2:ℝ)^(-(n:ℝ)-1))
    0 < alpha ∧ alpha < 1 ∧
    (volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho)).toReal =
      (volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal * (2:ℝ)^(-(n:ℝ)) *
        (volume K).toReal ∧
    alpha*(volume K).toReal ≤ (volume (K \ D)).toReal ∧
    ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho)).toReal ≤ (volume (K \ D)).toReal := by
  classical
  let K := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho x0
  let alpha := min (1/2:ℝ)
    (ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*(2:ℝ)^(-(n:ℝ)-1))
  obtain ⟨_hopen,_hlip,_hfront,_hr0,_hF,hdens,_hsub,_htrace,_hpos,_hbound⟩ := hdata
  have hunit : 0 < (volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal := by
    have hnonempty : (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1).Nonempty := by
        refine ⟨0,?_⟩
        simp [PParabolic.Elliptic.Internal.Comparison.centeredBall,PParabolic.spatialLength]
    have hpos : 0 < volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1) :=
      (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen (0:PParabolic.Space n) 1).measure_pos volume hnonempty
    exact ENNReal.toReal_pos (ne_of_gt hpos)
      ((PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded (0:PParabolic.Space n) 1).measure_lt_top.ne)
  have halpha : 0 < alpha ∧ alpha < 1 := by
    dsimp [alpha]
    constructor
    · apply lt_min
      · norm_num
      · exact mul_pos (mul_pos hν hunit) (Real.rpow_pos_of_pos (by norm_num) _)
    · exact (min_le_left _ _).trans_lt (by norm_num)
  have hballFinite : volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho) ≠ ⊤ :=
    (PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 rho).measure_lt_top.ne
  have hballExteriorFinite : volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho \ D) ≠ ⊤ :=
    ne_top_of_le_ne_top hballFinite (measure_mono sdiff_subset)
  have hcubeFinite : volume K ≠ ⊤ := by
    rw [show K = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho x0 by rfl,
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball (by omega) hrho x0]
    exact Metric.isBounded_ball.measure_lt_top.ne
  have hcubeExteriorFinite : volume (K \ D) ≠ ⊤ :=
    ne_top_of_le_ne_top hcubeFinite (measure_mono sdiff_subset)
  have hcubeVolume : (volume K).toReal = (2*rho)^n := by
    exact dc24_dr86Cube_volume hrho x0
  have hballVolume : (volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho)).toReal =
      rho^(n:ℝ)*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal := by
    rw [PParabolic.Elliptic.Internal.Comparison.centeredBall_volume_toReal x0 hrho]
    have hset : PParabolic.euclideanBall (n := n) 1 = PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1 := by
      ext x
      simp [PParabolic.euclideanBall,PParabolic.Elliptic.Internal.Comparison.centeredBall]
    rw [hset]
  have hpower : (2:ℝ)^(-(n:ℝ)-1)*(2*rho)^n = rho^(n:ℝ)/2 := by
    have hpowneg : (2:ℝ)^(-(n:ℝ)-1) = ((2:ℝ)^(n+1))⁻¹ := by
      have hcast : (n:ℝ)+1 = ((n+1:ℕ):ℝ) := by norm_cast
      rw [show -(n:ℝ)-1 = -((n:ℝ)+1) by ring,
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),hcast,Real.rpow_natCast]
    rw [hpowneg,mul_pow,pow_succ,Real.rpow_natCast]
    field_simp
  have hvolratio : (volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho)).toReal =
      (volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal *
        (2:ℝ)^(-(n:ℝ))*(volume K).toReal := by
    rw [hballVolume,hcubeVolume]
    have hpowcube : (2*rho)^n = (2:ℝ)^(n:ℝ)*rho^(n:ℝ) := by
      rw [← Real.rpow_natCast (2*rho) n,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hrho.le,
        ]
    rw [hpowcube]
    have hcancel : (2:ℝ)^(n:ℝ) * (2:ℝ)^(-(n:ℝ)) = 1 := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _))
    have hcancel' : (2:ℝ)^(-(n:ℝ))*(2:ℝ)^(n:ℝ) = 1 := by
      rw [mul_comm]
      exact hcancel
    calc
      rho^(n:ℝ)*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal =
          (volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal *
            ((2:ℝ)^(-(n:ℝ))*(2:ℝ)^(n:ℝ))*rho^(n:ℝ) := by
              rw [hcancel']
              ring
      _ = (volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal *
            ((2:ℝ)^(-(n:ℝ))*((2:ℝ)^(n:ℝ)*rho^(n:ℝ))) := by ring
      _ = _ := by ring
  have hdensENN := hdens rho hrho hrhor0
  have hdenReal : ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho)).toReal ≤
      (volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho \ D)).toReal := by
    calc
      _ = (ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho)).toReal := by
        rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hν.le]
      _ ≤ _ := ENNReal.toReal_mono hballExteriorFinite hdensENN
  have hballSubset : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho ⊆ K :=
    dc24_centeredBall_subset_cube hrho x0
  have hmeasureSubset : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho \ D ⊆ K \ D := by
    intro x hx
    exact ⟨hballSubset hx.1,hx.2⟩
  have hdenCube : (volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho \ D)).toReal ≤
      (volume (K \ D)).toReal :=
    ENNReal.toReal_mono hcubeExteriorFinite (measure_mono hmeasureSubset)
  have hcoeff : alpha ≤ ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*
      (2:ℝ)^(-(n:ℝ)-1) := min_le_right _ _
  have hKnonneg : 0 ≤ (volume K).toReal := ENNReal.toReal_nonneg
  have hscaled : ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*
      (2:ℝ)^(-(n:ℝ)-1)*(volume K).toReal =
      (ν/2)*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho)).toReal := by
    rw [hcubeVolume,hballVolume]
    calc
      ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*(2:ℝ)^(-(n:ℝ)-1)*(2*rho)^n =
          ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*
            ((2:ℝ)^(-(n:ℝ)-1)*(2*rho)^n) := by ring
      _ = ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*(rho^(n:ℝ)/2) := by
        rw [hpower]
      _ = (ν/2)*(rho^(n:ℝ)*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal) := by ring
  have hdenAlpha : alpha*(volume K).toReal ≤ (volume (K \ D)).toReal := by
    calc
      alpha*(volume K).toReal ≤
        ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*
          (2:ℝ)^(-(n:ℝ)-1)*(volume K).toReal :=
        mul_le_mul_of_nonneg_right hcoeff hKnonneg
      _ = (ν/2)*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho)).toReal := hscaled
      _ ≤ ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho)).toReal := by
        apply mul_le_mul_of_nonneg_right _ (ENNReal.toReal_nonneg)
        linarith
      _ ≤ (volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho \ D)).toReal := hdenReal
      _ ≤ (volume (K \ D)).toReal := hdenCube
  have hdenSource : ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho)).toReal ≤
      (volume (K \ D)).toReal := by
    exact hdenReal.trans hdenCube
  exact ⟨halpha.1,halpha.2,hvolratio,hdenAlpha,hdenSource⟩

private theorem dc24_affine_time_integral (s h A : ℝ) (hh : 0 < h) :
    (∫ t in Ioo s (s+h), A*(t-s)) = A*h^2/2 := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : s ≤ s+h)]
  rw [intervalIntegral.integral_const_mul]
  have hcoef (t : ℝ) : 2*(t-s)*(2:ℝ)⁻¹ = t-s := by field_simp
  have hderiv (t : ℝ) : HasDerivAt (fun x => (x-s)^2/2) (t-s) t := by
    simpa [div_eq_mul_inv,hcoef] using
      (((hasDerivAt_id t).sub_const s).pow 2).div_const 2
  have hFTC : (∫ t in s..(s+h), (t-s)) =
      ((s+h-s)^2/2)-((s-s)^2/2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      ((continuous_id.sub continuous_const).intervalIntegrable s (s+h))
  rw [hFTC]
  ring

private theorem dc24_alpha_pos {n : ℕ} (_hn : 2 ≤ n) (ν : ℝ) (hν : 0 < ν) :
    let alpha := min (1/2:ℝ)
      (ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*(2:ℝ)^(-(n:ℝ)-1))
    0 < alpha ∧ alpha < 1 := by
  let alpha := min (1/2:ℝ)
    (ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*(2:ℝ)^(-(n:ℝ)-1))
  have hunit : 0 < (volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal := by
    have hnonempty : (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1).Nonempty := by
      refine ⟨0,?_⟩
      simp [PParabolic.Elliptic.Internal.Comparison.centeredBall,PParabolic.spatialLength]
    have hpos : 0 < volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1) :=
      (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen (0:PParabolic.Space n) 1).measure_pos volume hnonempty
    exact ENNReal.toReal_pos (ne_of_gt hpos)
      ((PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded (0:PParabolic.Space n) 1).measure_lt_top.ne)
  have halpha : 0 < alpha ∧ alpha < 1 := by
    dsimp [alpha]
    constructor
    · apply lt_min
      · norm_num
      · exact mul_pos (mul_pos hν hunit) (Real.rpow_pos_of_pos (by norm_num) _)
    · exact (min_le_left _ _).trans_lt (by norm_num)
  simpa only [alpha] using halpha

private theorem dc24_actual_affine_trace {n : ℕ} (K : Set (PParabolic.Space n))
    (hKmeas : MeasurableSet K)
    (D : Set (PParabolic.Space n)) (w : PParabolic.Space n → ℝ) (M F s : ℝ) (hF : 0 ≤ F) :
    ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧
      ∀ h : ℝ, 0 < h → h < d →
        (∫ t in Ioo s (s+h), ∫ x in K,
          |(M-D.indicator w x+F*t)-(M-D.indicator w x+F*s)|) < e*h := by
  intro e he
  let μK := (volume K).toReal
  let q := F*μK
  have hμK : 0 ≤ μK := ENNReal.toReal_nonneg
  have hq : 0 ≤ q := mul_nonneg hF hμK
  have hden : 0 < q+1 := by linarith
  refine ⟨e/(q+1),div_pos he hden,?_⟩
  intro h hh hsmall
  have hinner (t : ℝ) (ht : s < t) :
      (∫ x in K,
        |(M-D.indicator w x+F*t)-(M-D.indicator w x+F*s)|) =
        F*(t-s)*μK := by
    have hdiff (x : PParabolic.Space n) :
        |(M-D.indicator w x+F*t)-(M-D.indicator w x+F*s)| = F*(t-s) := by
      rw [show (M-D.indicator w x+F*t)-(M-D.indicator w x+F*s) = F*(t-s) by ring,
        abs_of_nonneg (mul_nonneg hF (sub_nonneg.mpr ht.le))]
    calc
      _ = (∫ x in K, F*(t-s)) :=
        setIntegral_congr_fun hKmeas (fun x _ => hdiff x)
      _ = _ := by
        rw [MeasureTheory.setIntegral_const]
        change (volume K).toReal • (F*(t-s)) = F*(t-s)*μK
        simp only [smul_eq_mul]
        dsimp [μK]
        ring
  have houter :
      (∫ t in Ioo s (s+h), ∫ x in K,
        |(M-D.indicator w x+F*t)-(M-D.indicator w x+F*s)|) =
        q*h^2/2 := by
    calc
      _ = ∫ t in Ioo s (s+h), F*(t-s)*μK := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        exact hinner t ht.1
      _ = _ := by
        dsimp [q,μK]
        rw [show (fun t : ℝ => F*(t-s)*(volume K).toReal) =
            (fun t => (F*(volume K).toReal)*(t-s)) by
              funext t
              ring]
        exact dc24_affine_time_integral s h (F*(volume K).toReal) hh
  have hratio : q/(2*(q+1)) < 1 := by
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith
  have hfrac : q*(e/(q+1))/2 < e := by
    have heq : q*(e/(q+1))/2 = e*(q/(2*(q+1))) := by
      field_simp [hden.ne']
    rw [heq]
    simpa only [mul_one] using (mul_lt_mul_of_pos_left hratio he)
  have hqh : q*h/2 < e := by
    calc
      q*h/2 ≤ q*(e/(q+1))/2 := by
        have hmul := mul_le_mul_of_nonneg_left (le_of_lt hsmall) hq
        nlinarith
      _ < e := hfrac
  rw [houter]
  have hlast := mul_lt_mul_of_pos_right hqh hh
  nlinarith

private theorem dc24_continuous_l1_path {n : ℕ} (K B : Set (PParabolic.Space n))
    (hKB : K ⊆ B) (hKfinite : volume K ≠ ⊤)
    (V : PParabolic.Space n × ℝ → ℝ) (F : ℝ)
    (v : ℝ → Lp ℝ 2 (volume.restrict B))
    (hV : ∀ t, (v t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B]
      (fun x => V (x,t)))
    (hAffine : ∀ x t, V (x,t) = V (x,0)+F*t) :
    ∃ z : ℝ → Lp ℝ 1 (volume.restrict K), Continuous z ∧
      ∀ t, (z t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict K] (fun x => V (x,t)) := by
  let μ := volume.restrict K
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hKfinite
  have hVmem2 : MemLp (fun x => V (x,0)) 2 μ := by
    have hmem : MemLp (fun x => (v 0 : PParabolic.Space n → ℝ) x) 2 μ :=
      (Lp.memLp (v 0)).mono_measure (Measure.restrict_mono_set volume hKB)
    have hv0 : (v 0 : PParabolic.Space n → ℝ) =ᵐ[μ] (fun x => V (x,0)) :=
      MeasureTheory.ae_mono (Measure.restrict_mono_set volume hKB) (hV 0)
    exact (memLp_congr_ae hv0).mp hmem
  have hVmem1 : MemLp (fun x => V (x,0)) 1 μ :=
    hVmem2.mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hFmem : MemLp (fun _ : PParabolic.Space n => F) 1 μ := memLp_const F
  let base : Lp ℝ 1 μ := hVmem1.toLp (fun x => V (x,0))
  let force : Lp ℝ 1 μ := hFmem.toLp (fun _ : PParabolic.Space n => F)
  let z : ℝ → Lp ℝ 1 μ := fun t => base + t • force
  have hzcont : Continuous z := by
    dsimp [z]
    fun_prop
  have hzrep (t : ℝ) : (z t : PParabolic.Space n → ℝ) =ᵐ[μ] (fun x => V (x,t)) := by
    filter_upwards [Lp.coeFn_add base (t • force), Lp.coeFn_smul t force,
      hVmem1.coeFn_toLp, hFmem.coeFn_toLp] with x hadd hsmul hbase hforce
    have hforce' : force x = F := by simpa [force] using hforce
    rw [hadd]
    change base x + (t • force) x = V (x,t)
    rw [hsmul]
    rw [hbase]
    change V (x,0)+t*force x = V (x,t)
    rw [hforce',hAffine x t]
    ring
  exact ⟨z,hzcont,hzrep⟩

private theorem dc24_fubini_time_section {n : ℕ} (K : Set (PParabolic.Space n)) (J : Set ℝ)
    (hJmeas : MeasurableSet J) (hJpos : 0 < volume J)
    (P : PParabolic.Space n × ℝ → Prop)
    (hP : ∀ᵐ z ∂volume.restrict (K ×ˢ J), P z) :
    ∃ t ∈ J, ∀ᵐ x ∂volume.restrict K, P (x,t) := by
  have hPprod : ∀ᵐ z ∂(volume.restrict K).prod (volume.restrict J) , P z := by
    simpa only [Measure.volume_eq_prod,Measure.prod_restrict] using hP
  have hPswap : ∀ᵐ z ∂(volume.restrict J).prod (volume.restrict K), P (z.2,z.1) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hPprod
  have hsections := Measure.ae_ae_of_ae_prod hPswap
  have htime : ∀ᵐ t ∂volume.restrict J, t ∈ J := ae_restrict_mem hJmeas
  have hμ : volume.restrict J ≠ 0 := by
    intro hzero
    exact hJpos.ne' (Measure.restrict_eq_zero.mp hzero)
  have hexists := @Filter.Eventually.exists ℝ _ (ae (volume.restrict J))
    (ae_neBot.mpr hμ) (hsections.and htime)
  obtain ⟨t,⟨hsec,hmem⟩⟩ := hexists
  exact ⟨t,hmem,hsec⟩

private abbrev DC24ReceiverContract {n : ℕ} (p : PParabolic.Exponent) (alpha eta delta epsilon b : ℝ) :
    Prop :=
  ∀ (y : PParabolic.Space n) (s M rho : ℝ), 0 < M → 0 < rho →
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
    ∀ (u : PParabolic.Space n × ℝ → ℝ), PParabolic.IsWeakSupersolution p U u →
      let T : ℝ := if 2 < p.val then
          b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val
        else if p.val = 2 then delta*rho^(2:ℝ)
        else delta*M^(2-p.val)*rho^p.val
      let lambda : ℝ := if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon
      (∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ Ioo s (s+T)), 0 ≤ u z) →
      closure {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ Icc s (s+T) ⊆ U →
      Integrable (fun x : PParabolic.Space n => u (x,s))
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}) →
      (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧
        ∀ h : ℝ, 0 < h → h < d →
          (∫ t in Ioo s (s+h),
            ∫ x in {x : PParabolic.Space n | ∀ i, |x i-y i| < rho},
              |u (x,t)-u (x,s)|) < e*h) →
      volume.real ({x : PParabolic.Space n | ∀ i, |x i-y i| < rho} ∩ {x | M ≤ u (x,s)}) ≥
        alpha*(volume {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}).toReal →
      ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i-y i| < 2*rho} ×ˢ
          Ioo (s+lambda*T) (s+T)), eta*M ≤ u z

private theorem dc24_positivity_setup {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (ν : ℝ) (hν : 0 < ν) (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (r0 F : ℝ)
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hdata : PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 F w G)
    (M : ℝ) (hMpos : 0 < M) (eta delta epsilon b : ℝ)
    (heta : 0 < eta) (heta1 : eta < 1) (hdelta : 0 < delta)
    (_hdelta1 : delta < 1) (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1)
    (hb : 1 < b)
    (r : ℝ) (hr : 0 < r) (hrr : r < r0)
    (hparent : DC24ReceiverContract (n := n) p
      (min (1/2:ℝ) (ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*
        (2:ℝ)^(-(n:ℝ)-1))) eta delta epsilon b)
    (hWeak : PParabolic.IsWeakSupersolution p
      (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0) (PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M))
    (hVnonneg : ∀ᵐ z ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0),
      0 ≤ PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M z)
    (hpathData : ∃ v : ℝ → Lp ℝ 2 (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)),
      Continuous v ∧ ∀ t, (v t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)]
        (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,t)))
    (houtside : ∀ x ∉ D, D.indicator w x = 0) :
    let rho : ℝ := r/(32*Real.sqrt (n:ℝ))
    let theta : ℝ := 1/(32*Real.sqrt (n:ℝ))
    let alpha0 : ℝ := min (1/2:ℝ)
      (ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*(2:ℝ)^(-(n:ℝ)-1))
    let K : Set (PParabolic.Space n) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho x0
    let K2 : Set (PParabolic.Space n) := {x | ∀ i, |x i-x0 i| < 2*rho}
    let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i-x0 i| < 16*rho}
    let V : PParabolic.Space n × ℝ → ℝ := PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M
    let T : ℝ := if 2 < p.val then
        b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val
      else if p.val = 2 then delta*rho^(2:ℝ)
      else delta*M^(2-p.val)*rho^p.val
    let lambda : ℝ := if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon
    let U : Set (PParabolic.Space n × ℝ) := PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0
    let c : ℝ := if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta else delta
    0 < theta ∧ theta < 1 ∧
    closure K16 ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ∧
    closure K16 ×ˢ Icc T (T+T) ⊆ U ∧
    IsCompact (closure K16 ×ˢ Icc T (T+T)) ∧
    PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho ⊆ K ∧
    PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho ⊆ K2 ∧
    (volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho)).toReal =
      (volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*(2:ℝ)^(-(n:ℝ))*(volume K).toReal ∧
    (ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho)).toReal ≤ (volume (K \ D)).toReal ∧
      ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho)).toReal =
        ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*(2:ℝ)^(-(n:ℝ))*(volume K).toReal) ∧
    alpha0 = min (1/2:ℝ)
      (ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*(2:ℝ)^(-(n:ℝ)-1)) ∧
    0 < alpha0 ∧ alpha0 < 1 ∧
    c = (if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta else delta) ∧
    0 < c ∧
    lambda = (if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon) ∧
    0 < T ∧ T = c*M^(2-p.val)*rho^p.val ∧ IsOpen U ∧
    PParabolic.IsWeakSupersolution p U V ∧
    (∀ᵐ z ∂volume.restrict U, 0 ≤ V z) ∧
    (∀ᵐ z ∂volume.restrict (K16 ×ˢ Ioo T (T+T)), 0 ≤ V z) ∧
    (∀ x ∉ D, D.indicator w x = 0) ∧
    (∃ v : ℝ → Lp ℝ 2 (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)),
      Continuous v ∧ ∀ t, (v t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)]
        (fun x => V (x,t))) ∧
    Integrable (fun x => V (x,T)) (volume.restrict K) ∧
    (∃ z : ℝ → Lp ℝ 1 (volume.restrict K),
      Continuous z ∧ ∀ t, (z t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict K]
        (fun x => V (x,t))) ∧
    (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h < d →
      (∫ t in Ioo T (T+h), ∫ x in K, |V (x,t)-V (x,T)|) < e*h) ∧
    (K \ D ⊆ K ∩ {x | M ≤ V (x,T)}) ∧
    volume.real (K ∩ {x | M ≤ V (x,T)}) ≥ alpha0*(volume K).toReal ∧
    (∀ᵐ z ∂volume.restrict (K2 ×ˢ Ioo (T+lambda*T) (T+T)), eta*M ≤ V z) ∧
    (∃ t ∈ Ioo (T+lambda*T) (T+T), ∀ᵐ x ∂volume.restrict K2, eta*M ≤ V (x,t)) ∧
    (∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho),
      D.indicator w x ≤ (1-eta)*M+2*F*T) := by
  classical
  let alpha0 : ℝ := min (1/2:ℝ)
    (ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*(2:ℝ)^(-(n:ℝ)-1))
  have halpha := dc24_alpha_pos hn ν hν
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hFdata : 0 ≤ F := by
    obtain ⟨_,_,_,_,hFdata,_,_,_,_,_⟩ := hdata
    exact hFdata
  let hdataOrig := hdata
  obtain ⟨hDopen,hLip,hfront,hr0data,hF,hdens,hsub,htrace,hpos,hbd⟩ := hdata
  let rho : ℝ := r/(32*Real.sqrt (n:ℝ))
  let theta : ℝ := 1/(32*Real.sqrt (n:ℝ))
  let K := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho x0
  let K2 : Set (PParabolic.Space n) := {x | ∀ i, |x i-x0 i| < 2*rho}
  let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i-x0 i| < 16*rho}
  let V := PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M
  let T : ℝ := if 2 < p.val then
      b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val
    else if p.val = 2 then delta*rho^(2:ℝ)
    else delta*M^(2-p.val)*rho^p.val
  let lambda : ℝ := if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon
  have hsqrtn : 1 < Real.sqrt (n:ℝ) := by
    have hsqrt : 0 ≤ Real.sqrt (n:ℝ) := Real.sqrt_nonneg _
    have hsq := Real.sq_sqrt (show 0 ≤ (n:ℝ) by exact_mod_cast (Nat.zero_le n))
    have hnreal : (2:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hrhole : rho ≤ r := by
    dsimp [rho]
    apply (div_le_iff₀ (by positivity : 0 < 32*Real.sqrt (n:ℝ))).2
    have hden : 1 ≤ 32*Real.sqrt (n:ℝ) := by nlinarith
    calc
      r = r*1 := by ring
      _ ≤ r*(32*Real.sqrt (n:ℝ)) := mul_le_mul_of_nonneg_left hden hr.le
  have hrho : 0 < rho := by positivity
  obtain ⟨halphaPos,halpha1,hvolratio,hden,hdenSource⟩ :=
    dc24_exterior_measure_fraction (n := n) hn p ν hν D x0 r0 F w G hdataOrig
      (rho := rho) hrho (le_of_lt (lt_of_le_of_lt hrhole hrr))
  have halphaEq : alpha0 =
      min (1/2:ℝ) (ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*
        (2:ℝ)^(-(n:ℝ)-1)) := rfl
  have hscale : 32*Real.sqrt (n:ℝ)*rho = r := by
    change 32*Real.sqrt (n:ℝ)*(r/(32*Real.sqrt (n:ℝ))) = r
    have hnreal : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hnreal)]
  have htheta : 0 < theta ∧ theta < 1 := by
    dsimp [theta]
    constructor
    · positivity
    · have hsqrtn' : 1 < 32*Real.sqrt (n:ℝ) := by nlinarith
      simpa using (one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 1) hsqrtn')
  have hrhor : rho ≤ r := by rw [← hscale]; nlinarith [hsqrtn]
  have hrhor0 : rho < r0 := lt_of_le_of_lt hrhor hrr
  have htheta_rho : rho = theta*r := by dsimp [rho,theta]; ring
  have hcube16 : closure K16 ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r := by
    have hsub := dc24_closed_cube16_subset_ball hn1 hrho x0
    simpa [K16,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube,hscale] using hsub
  have hballCube : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho ⊆ K := by
    simpa only [K] using dc24_centeredBall_subset_cube hrho x0
  have hballK2 : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho ⊆ K2 := by
    intro x hx i
    have hcoord := hballCube hx i
    exact lt_of_lt_of_le hcoord (by nlinarith [hrho])
  have hKfinite : volume K ≠ ⊤ := by
    rw [show K = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho x0 by rfl,
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn1 hrho x0]
    exact Metric.isBounded_ball.measure_lt_top.ne
  have hKmeas : MeasurableSet K := by
    rw [show K = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho x0 by rfl,
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn1 hrho x0]
    exact Metric.isOpen_ball.measurableSet
  have hvolK : (volume K).toReal = (2*rho)^n := dc24_dr86Cube_volume hrho x0
  have hdenK : alpha0*(volume K).toReal ≤ (volume (K \ D)).toReal := by
    simpa only [K,alpha0] using hden
  have hKsubBall : K ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r := by
    intro x hx
    have hx16 : x ∈ K16 := by
      intro i
      have hxi := hx i
      change |x i-x0 i| < 16*rho
      exact lt_of_lt_of_le hxi (by nlinarith [hrho])
    exact hcube16 (subset_closure hx16)
  obtain ⟨v,hvCont,hv⟩ := hpathData
  have hL1path := dc24_continuous_l1_path K (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) hKsubBall
    hKfinite V F v (by simpa [V,PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution] using hv)
    (by
      intro x t
      dsimp [V,PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution]
      ring_nf)
  rcases hL1path with ⟨z,hzcont,hz⟩
  let μ := volume.restrict K
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hKfinite
  have hIntMem : MemLp (fun x => V (x,T)) 1 μ :=
    (memLp_congr_ae (hz T)).mp (Lp.memLp (z T))
  have hfT : Integrable (fun x => V (x,T)) μ := hIntMem.integrable le_rfl
  have htrace := dc24_actual_affine_trace K hKmeas D w M F T hF
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0
  have hU : IsOpen U := (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).prod isOpen_Ioi
  let c : ℝ := if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta else delta
  have hT : 0 < T := by
    dsimp [T]
    split_ifs with hp hpEq <;> positivity
  have hc : 0 < c := by
    dsimp [c]
    split_ifs with hp <;> positivity
  have hTform : T = c*M^(2-p.val)*rho^p.val := by
    by_cases hp : 2 < p.val
    · have hmulpow : (eta*M)^(2-p.val) = eta^(2-p.val)*M^(2-p.val) :=
        Real.mul_rpow (le_of_lt heta) hMpos.le
      have hcval : c = b^(p.val-2)*eta^(2-p.val)*delta := by simp [c,hp]
      calc
        T = b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val := by simp [T,hp]
        _ = c*M^(2-p.val)*rho^p.val := by rw [hcval]; rw [hmulpow]; ring
    · by_cases hpEq : p.val = 2
      · have hpowM : M^(2-p.val) = 1 := by rw [hpEq]; simp
        have hpowR : rho^p.val = rho^(2:ℝ) := by rw [hpEq]
        dsimp [T,c]
        simp only [if_neg hp, if_pos hpEq]
        rw [hpowM,hpowR]
        ring
      · have hpNe : p.val ≠ 2 := hpEq
        dsimp [T,c]
        simp only [if_neg hp,if_neg hpNe]
  have hlambda : 0 < lambda ∧ lambda < 1 := by
    dsimp [lambda]
    split_ifs with hp
    · norm_num
    · constructor <;> linarith [hepsilon,hepsilon1]
  have hcover : closure K16 ×ˢ Icc T (T+T) ⊆ U := by
    intro z hz
    rcases hz with ⟨hx16,htime⟩
    change z.1 ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ∧ z.2 ∈ Ioi 0
    exact ⟨hcube16 hx16, lt_of_lt_of_le hT htime.1⟩
  have hK16Bounded : Bornology.IsBounded (closure K16) :=
    (PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 r).subset hcube16
  have hK16Compact : IsCompact (closure K16) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hK16Bounded⟩
  have hCylCompact : IsCompact (closure K16 ×ˢ Icc T (T+T)) :=
    hK16Compact.prod isCompact_Icc
  have hVaff : ∀ x t, V (x,t)=M-D.indicator w x+F*t := by
    intro x t
    dsimp [V,PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution]
  have hnonneg : ∀ᵐ z ∂volume.restrict (K16 ×ˢ Ioo T (T+T)), 0 ≤ V z := by
    apply MeasureTheory.ae_mono (Measure.restrict_mono_set volume ?_) hVnonneg
    intro z hz
    rcases hz with ⟨hx16,htime⟩
    exact ⟨hcube16 (subset_closure hx16), lt_trans hT htime.1⟩
  have hF : 0 ≤ F := hFdata
  have hdonorSet : K \ D ⊆ K ∩ {x | M ≤ V (x,T)} := by
    intro x hx
    refine ⟨hx.1,?_⟩
    have hout := houtside x hx.2
    dsimp [V,PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution]
    rw [hout]
    have hFT : 0 ≤ F*T := mul_nonneg hF hT.le
    nlinarith
  have hdonorFinite : volume (K ∩ {x | M ≤ V (x,T)}) ≠ ⊤ :=
    ne_top_of_le_ne_top hKfinite (measure_mono Set.inter_subset_left)
  have hdonorReal : alpha0*(volume K).toReal ≤
      (volume (K ∩ {x | M ≤ V (x,T)})).toReal := by
    calc
      _ ≤ (volume (K \ D)).toReal := hdenK
      _ ≤ _ := ENNReal.toReal_mono hdonorFinite (measure_mono hdonorSet)
  have hdonor : volume.real (K ∩ {x | M ≤ V (x,T)}) ≥ alpha0*(volume K).toReal := hdonorReal
  have hparentWeak : PParabolic.IsWeakSupersolution p U V := by
    simpa only [U,V,PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution] using hWeak
  have hparentResult := hparent x0 T M rho hMpos hrho U hU V hparentWeak
    (by simpa [T] using hnonneg) (by simpa [K16,T] using hcover) hfT htrace hdonor
  have hJpos : 0 < volume (Ioo (T+lambda*T) (T+T)) := by
    have hwidth : T+lambda*T < T+T := by nlinarith [hT,hlambda.2]
    rw [Real.volume_Ioo]
    have harg : 0 < T+T-(T+lambda*T) := by linarith
    exact ENNReal.ofReal_pos.mpr harg
  have hparentResult' : ∀ᵐ z ∂volume.restrict
      (K2 ×ˢ Ioo (T+lambda*T) (T+T)), eta*M ≤ V z := by
    simpa only [T,lambda,K2] using hparentResult
  obtain ⟨t,htJ,hsection⟩ := dc24_fubini_time_section K2
    (Ioo (T+lambda*T) (T+T)) measurableSet_Ioo hJpos
    (fun z => eta*M ≤ V z) hparentResult'
  have hpoint : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho),
      D.indicator w x ≤ (1-eta)*M+2*F*T := by
    have hsection' := MeasureTheory.ae_mono
      (Measure.restrict_mono_set volume hballK2) hsection
    filter_upwards [hsection'] with x hx
    have h := hx
    change eta*M ≤ M-D.indicator w x+F*t at h
    have htlt : t < 2*T := by
      calc
        t < T+T := htJ.2
        _ = 2*T := by ring
    have hFt : F*t ≤ 2*F*T := by
      calc F*t ≤ F*(2*T) := mul_le_mul_of_nonneg_left htlt.le hF
        _ = 2*F*T := by ring
    linarith
  have hExteriorEq : ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho)).toReal =
      ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*(2:ℝ)^(-(n:ℝ))*(volume K).toReal := by
    rw [hvolratio]
    ring
  exact ⟨htheta.1,htheta.2,hcube16,hcover,hCylCompact,hballCube,hballK2,hvolratio,
    ⟨hdenSource,hExteriorEq⟩,halphaEq,halphaPos,halpha1,rfl,hc,rfl,hT,hTform,hU,
    hparentWeak,hVnonneg,hnonneg,houtside,⟨v,hvCont,fun t => by
      simpa only [V,PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution] using hv t⟩,hfT,⟨z,hzcont,hz⟩,by
        simpa only [PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution] using htrace,hdonorSet,hdonor,hparentResult',
    ⟨t,htJ,hsection⟩,hpoint⟩

private theorem dc24_boundaryMaximum_le_of_ae {n : ℕ}
    (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (w : PParabolic.Space n → ℝ) (rho R : ℝ)
    (hμ : volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho) ≠ 0)
    (hlow : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho),
      (0:EReal) ≤ ((D.indicator w x:ℝ):EReal))
    (hup : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho),
      ((D.indicator w x:ℝ):EReal) ≤ (R:EReal)) :
    PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w rho ≤ (R:EReal) := by
  change essSup (fun x => ((D.indicator w x:ℝ):EReal))
    (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho)) ≤ _
  have hfbdd : IsCoboundedUnder (· ≤ ·) (ae (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho)))
      (fun x => ((D.indicator w x:ℝ):EReal)) :=
    @isCoboundedUnder_le_of_eventually_le EReal (PParabolic.Space n) inferInstance
      (ae (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho))) (ae_neBot.mpr hμ) _ 0 hlow
  exact essSup_le_of_ae_le _ hup hfbdd

private theorem db_dc24_positivity_use {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (ν : ℝ) (hν : 0 < ν) :
    ∃ eta delta epsilon b : ℝ,
      0 < eta ∧ eta < 1 ∧ 0 < delta ∧ delta < 1 ∧
      0 < epsilon ∧ epsilon < 1 ∧ 1 < b ∧
      (∀ (y : PParabolic.Space n) (s M rho : ℝ), 0 < M → 0 < rho →
        ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ (u : PParabolic.Space n × ℝ → ℝ), PParabolic.IsWeakSupersolution p U u →
          let T : ℝ := if 2 < p.val then
              b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val
            else if p.val = 2 then delta*rho^(2:ℝ)
            else delta*M^(2-p.val)*rho^p.val
          let lambda : ℝ := if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon
          (∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ Ioo s (s+T)), 0 ≤ u z) →
          closure {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ Icc s (s+T) ⊆ U →
          Integrable (fun x : PParabolic.Space n => u (x,s))
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}) →
          (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧
            ∀ h : ℝ, 0 < h → h < d →
              (∫ t in Ioo s (s+h),
                ∫ x in {x : PParabolic.Space n | ∀ i, |x i-y i| < rho},
                  |u (x,t)-u (x,s)|) < e*h) →
          volume.real ({x : PParabolic.Space n | ∀ i, |x i-y i| < rho} ∩ {x | M ≤ u (x,s)}) ≥
            min (1/2:ℝ)
              (ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*(2:ℝ)^(-(n:ℝ)-1)) *
                (volume {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}).toReal →
          ∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i-y i| < 2*rho} ×ˢ Ioo (s+lambda*T) (s+T)),
              eta*M ≤ u z) ∧
      ∀ (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (r0 F : ℝ)
        (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n),
        PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 F w G →
        ∀ r : ℝ, 0 < r → r < r0 →
        ∃ M : ℝ,
          ((M : EReal) = PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r ∧ 0 ≤ M) ∧
          (0 < M → ∃ m : ℝ,
            (m : EReal) = PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (r/(32*Real.sqrt (n:ℝ))) ∧
            0 ≤ m ∧
            m ≤ (1-eta)*M+2*F*(if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta
              else delta)*M^(2-p.val)*(r/(32*Real.sqrt (n:ℝ)))^p.val ∧
            (2*F*(if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta else delta)*
                M^(2-p.val)*(r/(32*Real.sqrt (n:ℝ)))^p.val ≤ eta*M/2 →
              m ≤ (1-eta/2)*M) ∧
            m ≤ M ∧
            (eta*M/2 < 2*F*(if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta else delta)*
                M^(2-p.val)*(r/(32*Real.sqrt (n:ℝ)))^p.val →
              M^(p.val-1) < (4*F*(if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta
                  else delta)/eta)*(r/(32*Real.sqrt (n:ℝ)))^p.val ∧
              M ≤ (4*(if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta else delta)/eta)^
                (1/(p.val-1))*F^(1/(p.val-1))*
                (r/(32*Real.sqrt (n:ℝ)))^(p.val/(p.val-1))) ∧
            (let rho : ℝ := r/(32*Real.sqrt (n:ℝ))
             let theta : ℝ := 1/(32*Real.sqrt (n:ℝ))
             let alpha : ℝ := min (1/2:ℝ)
               (ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*(2:ℝ)^(-(n:ℝ)-1))
             let K : Set (PParabolic.Space n) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho x0
             let K2 : Set (PParabolic.Space n) := {x | ∀ i, |x i-x0 i| < 2*rho}
             let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i-x0 i| < 16*rho}
             let c : ℝ := if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta else delta
             let T : ℝ := if 2 < p.val then
                 b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val
               else if p.val = 2 then delta*rho^(2:ℝ)
               else delta*M^(2-p.val)*rho^p.val
             let lambda : ℝ := if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon
             let V : PParabolic.Space n × ℝ → ℝ := PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M
             let U : Set (PParabolic.Space n × ℝ) := PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0
             let gamma : ℝ := 1-eta/2
             let C : ℝ := (4*c/eta)^(1/(p.val-1))*theta^(p.val/(p.val-1))
             0 < theta ∧ theta < 1 ∧
             closure K16 ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ∧
             closure K16 ×ˢ Icc T (T+T) ⊆ U ∧
             IsCompact (closure K16 ×ˢ Icc T (T+T)) ∧
             PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho ⊆ K ∧
             PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho ⊆ K2 ∧
             (volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho)).toReal =
               (volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*(2:ℝ)^(-(n:ℝ))*
                 (volume K).toReal ∧
             (ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho)).toReal ≤ (volume (K \ D)).toReal ∧
               ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho)).toReal =
                 ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*(2:ℝ)^(-(n:ℝ))*
                   (volume K).toReal) ∧
             alpha = min (1/2:ℝ)
               (ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*(2:ℝ)^(-(n:ℝ)-1)) ∧
             0 < alpha ∧ alpha < 1 ∧
             c = (if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta else delta) ∧
             0 < c ∧
             lambda = (if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon) ∧
             0 < T ∧ T = c*M^(2-p.val)*rho^p.val ∧
             IsOpen U ∧
             PParabolic.IsWeakSupersolution p U V ∧
             (∀ᵐ z ∂volume.restrict (U), 0 ≤ V z) ∧
             (∀ᵐ z ∂volume.restrict (K16 ×ˢ Ioo T (T+T)), 0 ≤ V z) ∧
             (∀ x ∉ D, D.indicator w x = 0) ∧
             (∀ x ∉ D, V (x,T) = M+F*T) ∧
             (∃ v : ℝ → Lp ℝ 2 (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)),
               Continuous v ∧ ∀ t, (v t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)]
                 (fun x => V (x,t))) ∧
             Integrable (fun x => V (x,T)) (volume.restrict K) ∧
             (∃ z : ℝ → Lp ℝ 1 (volume.restrict K),
               Continuous z ∧ ∀ t, (z t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict K]
                 (fun x => V (x,t))) ∧
             (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧
               ∀ h : ℝ, 0 < h → h < d →
                 (∫ t in Ioo T (T+h), ∫ x in K, |V (x,t)-V (x,T)|) < e*h) ∧
             (K \ D ⊆ K ∩ {x | M ≤ V (x,T)}) ∧
             volume.real (K ∩ {x | M ≤ V (x,T)}) ≥ alpha*(volume K).toReal ∧
             (∀ᵐ z ∂volume.restrict
               (K2 ×ˢ Ioo (T+lambda*T) (T+T)), eta*M ≤ V z) ∧
             (∃ t ∈ Ioo (T+lambda*T) (T+T),
               ∀ᵐ x ∂volume.restrict K2, eta*M ≤ V (x,t)) ∧
             (∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho),
               D.indicator w x ≤ (1-eta)*M+2*F*T) ∧
             gamma = 1-eta/2 ∧
             C = (4*c/eta)^(1/(p.val-1))*theta^(p.val/(p.val-1)) ∧
             0 < gamma ∧ gamma < 1 ∧ 0 < C ∧
             m ≤ gamma*M+C*F^(1/(p.val-1))*r^(p.val/(p.val-1)))) := by
  classical
  let alpha : ℝ := min (1/2:ℝ)
    (ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*(2:ℝ)^(-(n:ℝ)-1))
  have halpha := dc24_alpha_pos hn ν hν
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  obtain ⟨eta,delta,epsilon,b,heta,heta1,hdelta,hdelta1,
      hepsilon,hepsilon1,hb,hparent⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr_pos_intrinsic_expansion_of_positivity hn1 p alpha halpha.1 halpha.2
  refine ⟨eta,delta,epsilon,b,heta,heta1,hdelta,hdelta1,
    hepsilon,hepsilon1,hb,hparent,?_⟩
  intro D x0 r0 F w G hdata r hr hrr
  have hdataOrig := hdata
  obtain ⟨hDopen,hLip,hfront,hr0data,hF,hdens,hsub,htrace,hpos,hbd⟩ := hdata
  have htrunc := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dc24_truncation hn p D hDopen hLip x0 hfront r0 F ν
    hr0data hF hν hdens w G hsub htrace hpos hbd r hr hrr
  let M : ℝ := Classical.choose htrunc
  have htruncSpec := Classical.choose_spec htrunc
  have hSup := htruncSpec.1
  have hMnon := htruncSpec.2.1
  have hbranch := htruncSpec.2.2.1
  have houtside := htruncSpec.2.2.2.1
  refine ⟨M,⟨hSup,hMnon⟩,?_⟩
  intro hMpos
  rcases hbranch with hMzero | ⟨hMpos',hWeak,hVnonneg,hpathData⟩
  · exact (hMpos.ne' hMzero).elim
  · have hMpos' : 0 < M := hMpos'
    let rho : ℝ := r/(32*Real.sqrt (n:ℝ))
    let theta : ℝ := 1/(32*Real.sqrt (n:ℝ))
    let alpha := min (1/2:ℝ)
      (ν*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0:PParabolic.Space n) 1)).toReal*(2:ℝ)^(-(n:ℝ)-1))
    let K := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho x0
    let K2 : Set (PParabolic.Space n) := {x | ∀ i, |x i-x0 i| < 2*rho}
    let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i-x0 i| < 16*rho}
    let V := PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M
    let T : ℝ := if 2 < p.val then
        b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val
      else if p.val = 2 then delta*rho^(2:ℝ)
      else delta*M^(2-p.val)*rho^p.val
    let lambda : ℝ := if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon
    let U : Set (PParabolic.Space n × ℝ) := PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0
    let c : ℝ := if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta else delta
    rcases dc24_positivity_setup hn p ν hν D x0 r0 F w G hdataOrig M hMpos'
        eta delta epsilon b heta heta1 hdelta hdelta1 hepsilon hepsilon1 hb r hr hrr
        hparent hWeak hVnonneg hpathData houtside with
      ⟨hthetaL,hthetaR,hcube16,hcover,hCylCompact,hballCube,hballK2,hvolratio,
        ⟨hdenSource,hExteriorEq⟩,halphaEq,halphaPos,halpha1,_hcEq,hc,_hlambdaEq,
        hT,hTform,hU,hparentWeak,_hVnonnegOut,hnonneg,_houtsideOut,hpathV,hfT,
        hL1pathOut,htraceV,hdonorSet,hdonor,hparentResult',⟨t,htJ,hsection⟩,hpoint⟩
    have htheta : 0 < theta ∧ theta < 1 := ⟨hthetaL,hthetaR⟩
    have hrho : 0 < rho := by positivity
    have htheta_rho : rho = theta*r := by dsimp [rho,theta]; ring
    have hrhor : rho ≤ r := by rw [htheta_rho]; nlinarith [hr,htheta.2]
    have hrhor0 : rho < r0 := lt_of_le_of_lt hrhor hrr
    obtain ⟨v,hvCont,hvV⟩ := hpathV
    obtain ⟨z,hzcont,hz⟩ := hL1pathOut
    obtain ⟨m,hm,hm0⟩ := PParabolic.Elliptic.Internal.Comparison.exists_real_boundaryMaximum_from_source hn p ν hν
      D x0 r0 F w G hdataOrig rho hrho hrhor0
    have hpos0 : ∀ᵐ x ∂volume, x ∈ D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 → 0 ≤ w x :=
      (ae_restrict_iff' (hDopen.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0)).measurableSet).mp hpos
    have hposSmall : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho),
        0 ≤ D.indicator w x := by
      filter_upwards [ae_mono Measure.restrict_le_self hpos0,
        ae_restrict_mem (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 rho).measurableSet] with x hx hxsmall
      by_cases hxD : x ∈ D
      · simp only [indicator_of_mem hxD]
        exact hx ⟨hxD,lt_trans hxsmall hrhor0⟩
      · simp only [indicator_of_notMem hxD,le_rfl]
    have hpointE : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho),
        ((D.indicator w x:ℝ):EReal) ≤ (((1-eta)*M+2*F*T:ℝ):EReal) :=
      hpoint.mono fun _ hx => EReal.coe_le_coe_iff.mpr hx
    have hlowE : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho),
        (0:EReal) ≤ ((D.indicator w x:ℝ):EReal) :=
      hposSmall.mono fun _ hx => EReal.coe_le_coe_iff.mpr hx
    have hball : (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho).Nonempty := by
      refine ⟨x0,?_⟩
      simpa only [PParabolic.Elliptic.Internal.Comparison.centeredBall,mem_ofPred_eq,sub_self,PParabolic.spatialLength,Pi.zero_apply,
        zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,Real.sqrt_zero] using hrho
    have hμ : volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rho) ≠ 0 := by
      intro hzero
      exact (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 rho).measure_pos volume hball |>.ne'
        (Measure.restrict_eq_zero.mp hzero)
    have hess : PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w rho ≤ (((1-eta)*M+2*F*T:ℝ):EReal) :=
      dc24_boundaryMaximum_le_of_ae D x0 w rho ((1-eta)*M+2*F*T) hμ hlowE hpointE
    have hmAffine : m ≤ (1-eta)*M+2*F*T := by
      apply EReal.coe_le_coe_iff.mp
      rw [hm]
      exact hess
    have hTtail : 2*F*T =
        2*F*c*M^(2-p.val)*rho^p.val := by
      calc
        2*F*T = 2*F*(c*M^(2-p.val)*rho^p.val) := by
          simpa only [T,c,rho] using congrArg (fun τ : ℝ => 2*F*τ) hTform
        _ = 2*F*c*M^(2-p.val)*rho^p.val := by ring
    have hfirst : m ≤ (1-eta)*M+2*F*c*M^(2-p.val)*rho^p.val := by
      calc
        m ≤ (1-eta)*M+2*F*T := hmAffine
        _ = (1-eta)*M+2*F*c*M^(2-p.val)*rho^p.val := by rw [hTtail]
    have hsmallCase : 2*F*c*M^(2-p.val)*rho^p.val ≤ eta*M/2 →
        m ≤ (1-eta/2)*M := by
      intro hs
      calc
        m ≤ (1-eta)*M+2*F*c*M^(2-p.val)*rho^p.val := hfirst
        _ ≤ (1-eta)*M+eta*M/2 := add_le_add le_rfl hs
        _ = (1-eta/2)*M := by ring
    have hmleM : m ≤ M := by
      apply EReal.coe_le_coe_iff.mp
      rw [hm,hSup]
      exact @dc24_boundaryMaximum_mono n p ν D x0 r0 F w G hdataOrig rho r hrho hrhor hrr
    have hlargeCase : eta*M/2 < 2*F*c*M^(2-p.val)*rho^p.val →
        M^(p.val-1) < (4*F*c/eta)*rho^p.val ∧
        M ≤ (4*c/eta)^(1/(p.val-1))*F^(1/(p.val-1))*rho^(p.val/(p.val-1)) := by
      intro hlarge
      have hu : 0 < M^(p.val-2) := Real.rpow_pos_of_pos hMpos _
      have huv : M^(2-p.val)*M^(p.val-2) = 1 := by
        rw [← Real.rpow_add hMpos]
        have hexp : (2-p.val)+(p.val-2)=0 := by ring
        rw [hexp,Real.rpow_zero]
      have hpower : M^(p.val-1) = M*M^(p.val-2) := by
        rw [show p.val-1 = 1+(p.val-2) by ring,
          Real.rpow_add hMpos,Real.rpow_one]
      have hscaled : M^(p.val-1) < (4*F*c/eta)*rho^p.val := by
        have hmul := mul_lt_mul_of_pos_left
          (mul_lt_mul_of_pos_right hlarge hu) (by positivity : 0 < (2:ℝ)/eta)
        calc
          M^(p.val-1) = (2/eta)*(eta*M/2*M^(p.val-2)) := by
            rw [hpower]
            field_simp [ne_of_gt heta]
          _ < (2/eta)*(2*F*c*M^(2-p.val)*rho^p.val*M^(p.val-2)) := by
            exact hmul
          _ = (2/eta)*(2*F*c*rho^p.val*(M^(2-p.val)*M^(p.val-2))) := by ring
          _ = (4*F*c/eta)*rho^p.val := by rw [huv]; ring
      let q : ℝ := 1/(p.val-1)
      have hq : 0 < q := one_div_pos.mpr (sub_pos.mpr p.one_lt)
      have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hMpos.le _) hscaled.le hq.le
      have hleft : (M^(p.val-1))^q = M := by
        rw [← Real.rpow_mul hMpos.le]
        rw [show (p.val-1)*q=1 by dsimp [q]; field_simp [(sub_pos.mpr p.one_lt).ne']]
        exact Real.rpow_one M
      have hright : ((4*F*c/eta)*rho^p.val)^q =
          (4*F*c/eta)^q*rho^(p.val/(p.val-1)) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hrho.le _)]
        rw [← Real.rpow_mul hrho.le]
        have hexp : p.val*q = p.val/(p.val-1) := by
          dsimp [q]
          simp only [div_eq_mul_inv, one_mul]
        rw [hexp]
      rw [hleft,hright] at hroot
      have hcoef : (4*F*c/eta)^q = (4*c/eta)^q*F^q := by
        rw [show 4*F*c/eta = (4*c/eta)*F by ring,
          Real.mul_rpow (by positivity : 0 ≤ 4*c/eta) hF]
      have hMbound : M ≤ (4*c/eta)^q*F^q*rho^(p.val/(p.val-1)) := by
        calc
          M ≤ (4*F*c/eta)^q*rho^(p.val/(p.val-1)) := hroot
          _ = (4*c/eta)^q*F^q*rho^(p.val/(p.val-1)) := by rw [hcoef]
      have hqEq : q = 1/(p.val-1) := rfl
      constructor
      · exact hscaled
      · simpa [q] using hMbound
    let beta : ℝ := 1/(p.val-1)
    let q0 : ℝ := p.val/(p.val-1)
    have hcaseContraction :
        m ≤ (1-eta/2)*M+(4*c/eta)^beta*F^beta*rho^q0 := by
      have htailNon : 0 ≤ (4*c/eta)^beta*F^beta*rho^q0 := by
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg hF _)) (Real.rpow_nonneg hrho.le _)
      by_cases hs : 2*F*c*M^(2-p.val)*rho^p.val ≤ eta*M/2
      · calc
          m ≤ (1-eta/2)*M := hsmallCase hs
          _ ≤ (1-eta/2)*M+(4*c/eta)^beta*F^beta*rho^q0 :=
            le_add_of_nonneg_right htailNon
      · have hl : eta*M/2 < 2*F*c*M^(2-p.val)*rho^p.val := lt_of_not_ge hs
        obtain ⟨_,hMboundCase⟩ := hlargeCase (by simpa [c] using hl)
        have hmbound' : m ≤ (4*c/eta)^beta*F^beta*rho^q0 := by
          calc
            m ≤ M := hmleM
            _ ≤ (4*c/eta)^beta*F^beta*rho^q0 := by
              simpa [c,beta,q0] using hMboundCase
        have hgamM : 0 ≤ (1-eta/2)*M := by
          exact mul_nonneg (by linarith [heta,heta1]) hMpos'.le
        calc
          m ≤ (4*c/eta)^beta*F^beta*rho^q0 := hmbound'
          _ ≤ (1-eta/2)*M+(4*c/eta)^beta*F^beta*rho^q0 :=
            le_add_of_nonneg_left hgamM
    have hcaseContractionScaled :
        m ≤ (1-eta/2)*M+(4*c/eta)^beta*theta^q0*F^beta*r^(q0) := by
      have hfactor : (4*c/eta)^beta*F^beta*rho^q0 =
          (4*c/eta)^beta*theta^q0*F^beta*r^q0 := by
        rw [htheta_rho,Real.mul_rpow htheta.1.le hr.le]
        ring
      rw [hfactor] at hcaseContraction
      exact hcaseContraction
    refine ⟨m,hm,hm0,hfirst,?_ ,?_ ,?_ ,?_⟩
    · exact hsmallCase
    · exact hmleM
    · exact hlargeCase
    · exact ⟨htheta.1,htheta.2,hcube16,hcover,hCylCompact,hballCube,hballK2,hvolratio,
        ⟨hdenSource,hExteriorEq⟩,halphaEq,halphaPos,halpha1,rfl,hc,rfl,hT,hTform,hU,
        hparentWeak,hVnonneg,hnonneg,houtside,
        (by
          intro x hx
          dsimp [V,PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution]
          rw [houtside x hx]
          ring),
        ⟨v,hvCont,hvV⟩,hfT,
        ⟨z,hzcont,hz⟩,htraceV,hdonorSet,hdonor,hparentResult',
        ⟨t,htJ,hsection⟩,hpoint,rfl,rfl,
        (by linarith [heta1]),
        (by linarith [heta]),
        (by
          change 0 < (4*c/eta)^(1/(p.val-1))*theta^(p.val/(p.val-1))
          apply mul_pos
          · apply Real.rpow_pos_of_pos
            exact div_pos (mul_pos (by norm_num) hc) heta
          · exact Real.rpow_pos_of_pos htheta.1 _),
        hcaseContractionScaled⟩

private theorem dc24_weighted_tail_bound {gamma s : ℝ} (hgamma0 : 0 ≤ gamma)
    (hgamma1 : gamma < 1) (hs0 : 0 < s) (hs1 : s < 1) (j k0 : ℕ)
    (_hk0 : k0 ≤ j) :
    (∑ k ∈ (Finset.range j).filter (fun k => k0 ≤ k),
      gamma^(j-1-k)*s^k) ≤ s^k0/(1-gamma) := by
  classical
  let S := (Finset.range j).filter (fun k => k0 ≤ k)
  let f : ℕ → ℕ := fun k => j-1-k
  let I := S.image f
  have hpow (k : ℕ) (hk : k ∈ S) : s^k ≤ s^k0 := by
    have hk0k : k0 ≤ k := (Finset.mem_filter.mp hk).2
    have heq : k = k0+(k-k0) := by omega
    rw [heq,pow_add]
    calc
      s^k0*s^(k-k0) ≤ s^k0*1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hs0.le hs1.le) (pow_nonneg hs0.le _)
      _ = s^k0 := mul_one _
  have hinj : Set.InjOn f S := by
    intro k1 hk1 k2 hk2 heq
    have hk1lt : k1 < j := Finset.mem_range.mp (Finset.mem_filter.mp hk1).1
    have hk2lt : k2 < j := Finset.mem_range.mp (Finset.mem_filter.mp hk2).1
    dsimp [f] at heq
    omega
  have hI : I ⊆ Finset.range j := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    have hklt : k < j := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    dsimp [I,S,f]
    exact Finset.mem_range.mpr (by omega)
  have hsumImage : (∑ k ∈ S, gamma^(f k)) = ∑ i ∈ I, gamma^i := by
    dsimp [I]
    simpa using (Finset.sum_image (s := S) (f := fun i => gamma^i) (g := f) hinj).symm
  have hsumSub : (∑ i ∈ I, gamma^i) ≤ ∑ i ∈ Finset.range j, gamma^i :=
    Finset.sum_le_sum_of_subset_of_nonneg hI (by
      intro i hi hnot
      exact pow_nonneg hgamma0 _)
  have hden : 0 < 1-gamma := by linarith
  have hgeomId (j : ℕ) : (1-gamma)*(∑ i ∈ Finset.range j, gamma^i) = 1-gamma^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        (1-gamma)*(∑ i ∈ Finset.range (j+1), gamma^i) =
            (1-gamma)*(∑ i ∈ Finset.range j, gamma^i)+(1-gamma)*gamma^j := by
              rw [Finset.sum_range_succ]
              ring
        _ = (1-gamma^j)+(1-gamma)*gamma^j := by rw [ih]
        _ = 1-gamma^(j+1) := by rw [pow_succ]; ring
  have hgeom : (∑ i ∈ Finset.range j, gamma^i) ≤ 1/(1-gamma) := by
    rw [le_div_iff₀ hden]
    calc
      (∑ i ∈ Finset.range j, gamma^i)*(1-gamma) =
          (1-gamma)*(∑ i ∈ Finset.range j, gamma^i) := by ring
      _ = 1-gamma^j := hgeomId j
      _ ≤ 1 := by nlinarith [pow_nonneg hgamma0 j]
  calc
    (∑ k ∈ S, gamma^(j-1-k)*s^k) ≤
        ∑ k ∈ S, gamma^(j-1-k)*s^k0 := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (hpow k hk) (pow_nonneg hgamma0 _)
    _ = s^k0*(∑ k ∈ S, gamma^(j-1-k)) := by rw [← Finset.sum_mul]; ring
    _ = s^k0*(∑ i ∈ I, gamma^i) := by rw [hsumImage]
    _ ≤ s^k0*(∑ i ∈ Finset.range j, gamma^i) :=
      mul_le_mul_of_nonneg_left hsumSub (pow_nonneg hs0.le _)
    _ ≤ s^k0*(1/(1-gamma)) := mul_le_mul_of_nonneg_left hgeom (pow_nonneg hs0.le _)
    _ = s^k0/(1-gamma) := by ring

private def dc24_convolution (gamma s : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j, gamma^(j-1-k)*s^k

private theorem dc24_convolution_succ (gamma s : ℝ) (j : ℕ) :
    dc24_convolution gamma s (j+1) = gamma*dc24_convolution gamma s j+s^j := by
  have hterms : (∑ k ∈ Finset.range j, gamma^(j-k)*s^k) =
      gamma*(∑ k ∈ Finset.range j, gamma^(j-1-k)*s^k) := by
    calc
      (∑ k ∈ Finset.range j, gamma^(j-k)*s^k) =
          ∑ k ∈ Finset.range j, gamma^(j-1-k+1)*s^k := by
            apply Finset.sum_congr rfl
            intro k hk
            have hklt := Finset.mem_range.mp hk
            congr 2
            omega
      _ = ∑ k ∈ Finset.range j, (gamma^(j-1-k)*gamma)*s^k := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [pow_succ]
      _ = gamma*(∑ k ∈ Finset.range j, gamma^(j-1-k)*s^k) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            ring
  dsimp [dc24_convolution]
  rw [show j+1 = Nat.succ j by omega,Finset.sum_range_succ]
  simp only [Nat.sub_self,pow_zero,one_mul]
  rw [hterms]

private theorem dc24_convolution_tendsto {gamma s : ℝ} (hgamma0 : 0 ≤ gamma)
    (hgamma1 : gamma < 1) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Tendsto (dc24_convolution gamma s) atTop (𝓝 0) := by
  let rho := max gamma s
  have hrho0 : 0 ≤ rho := le_trans hgamma0 (le_max_left _ _)
  have hrho1 : rho < 1 := max_lt hgamma1 hs1
  have hmul : Tendsto (fun j : ℕ => (j:ℝ)*rho^j) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one hrho0 hrho1
  have hpow : Tendsto (fun j : ℕ => rho^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hrho0 hrho1
  have hboundSeq : Tendsto (fun j : ℕ => ((j:ℝ)+1)*rho^j) atTop (𝓝 0) := by
    have hadd := hmul.add hpow
    convert hadd using 1 <;> ext j <;> simp [add_mul]
  have hshift : Tendsto (fun j : ℕ => dc24_convolution gamma s (j+1)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨?_,?_⟩
    · intro a ha
      filter_upwards with j
      have hnon : 0 ≤ dc24_convolution gamma s (j+1) := by
        apply Finset.sum_nonneg
        intro k hk
        exact mul_nonneg (pow_nonneg hgamma0 _) (pow_nonneg hs0 _)
      exact lt_of_lt_of_le ha hnon
    · intro a ha
      have hevent : ∀ᶠ j : ℕ in atTop, ((j:ℝ)+1)*rho^j < a :=
        hboundSeq.eventually (Iio_mem_nhds ha)
      filter_upwards [hevent] with j hj
      have hupper : dc24_convolution gamma s (j+1) ≤ ((j:ℝ)+1)*rho^j := by
        dsimp [dc24_convolution]
        have hterm : ∀ k ∈ Finset.range (j+1),
            gamma^((j+1)-1-k)*s^k ≤ rho^j := by
          intro k hk
          have hklt : k < j+1 := Finset.mem_range.mp hk
          have hk_le : k ≤ j := by omega
          have hgpow : gamma^(j-k) ≤ rho^(j-k) :=
            pow_le_pow_left₀ hgamma0 (le_max_left gamma s) _
          have hspow : s^k ≤ rho^k := pow_le_pow_left₀ hs0 (le_max_right gamma s) _
          have hsum : j-k+k = j := by omega
          calc
            gamma^((j+1)-1-k)*s^k = gamma^(j-k)*s^k := by simp
            _ ≤ rho^(j-k)*rho^k := mul_le_mul hgpow hspow
                (pow_nonneg hs0 _) (pow_nonneg hrho0 _)
            _ = rho^j := by rw [← pow_add,hsum]
        calc
          (∑ k ∈ Finset.range (j+1), gamma^((j+1)-1-k)*s^k) ≤
              ∑ k ∈ Finset.range (j+1), rho^j := by
                apply Finset.sum_le_sum
                intro k hk
                exact hterm k hk
          _ = ((j:ℝ)+1)*rho^j := by simp [Finset.sum_const,Nat.cast_add]
      exact lt_of_le_of_lt hupper hj
  have hpred : Tendsto (fun j : ℕ => j-1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    have hevent : ∀ᶠ j : ℕ in atTop, b+1 ≤ j :=
      eventually_atTop.2 ⟨b+1,fun j hj => hj⟩
    filter_upwards [hevent] with j hj
    have hb_lt : b < j := by omega
    omega
  have hcomp := hshift.comp hpred
  have heq : (fun j : ℕ => dc24_convolution gamma s ((j-1)+1)) =ᶠ[atTop]
      dc24_convolution gamma s := by
    have hevent : ∀ᶠ j : ℕ in atTop, 1 ≤ j := eventually_atTop.2 ⟨1,fun j hj => hj⟩
    filter_upwards [hevent] with j hj
    have h : (j-1)+1=j := Nat.sub_add_cancel hj
    rw [h]
  exact Filter.Tendsto.congr' heq hcomp

private theorem dc24_prefix_tendsto {gamma s : ℝ} (hgamma0 : 0 ≤ gamma)
    (hgamma1 : gamma < 1) (k0 : ℕ) :
    Tendsto (fun j : ℕ => ∑ k ∈ Finset.range k0, gamma^(j-1-k)*s^k)
      atTop (𝓝 0) := by
  induction k0 with
  | zero => simp
  | succ k ih =>
    have hsum (j : ℕ) :
        (∑ i ∈ Finset.range (k+1), gamma^(j-1-i)*s^i) =
          (∑ i ∈ Finset.range k, gamma^(j-1-i)*s^i)+gamma^(j-1-k)*s^k := by
      rw [show k+1 = Nat.succ k by omega,Finset.sum_range_succ]
    have heq : (fun j : ℕ => ∑ i ∈ Finset.range (k+1), gamma^(j-1-i)*s^i) =
        (fun j => (∑ i ∈ Finset.range k, gamma^(j-1-i)*s^i)+gamma^(j-1-k)*s^k) :=
      funext fun j => hsum j
    have hpred : Tendsto (fun j : ℕ => j-1-k) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      have hevent : ∀ᶠ j : ℕ in atTop, b+k+1 ≤ j :=
        eventually_atTop.2 ⟨b+k+1,fun j hj => hj⟩
      filter_upwards [hevent] with j hj
      omega
    have hpow : Tendsto (fun j : ℕ => gamma^(j-1-k)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hgamma0 hgamma1).comp hpred
    have hterm := hpow.mul_const (s^k)
    rw [heq]
    simpa using ih.add hterm

private theorem db_dc24_one_step {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (ν : ℝ) (hν : 0 < ν) :
    ∃ theta gamma C : ℝ,
      0 < theta ∧ theta < 1 ∧ 0 < gamma ∧ gamma < 1 ∧ 0 < C ∧
      ∀ (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (r0 F : ℝ)
        (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n),
        PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 F w G →
        ∀ r : ℝ, 0 < r → r < r0 →
          PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (theta*r) ≤
            (gamma:EReal)*PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r +
              ((C*F^(1/(p.val-1))*r^(p.val/(p.val-1)):ℝ):EReal) := by
  classical
  obtain ⟨eta,delta,epsilon,b,heta,heta1,hdelta,hdelta1,hepsilon,hepsilon1,hb,
      _hparentContract,huse⟩ := db_dc24_positivity_use hn p ν hν
  let theta : ℝ := 1/(32*Real.sqrt (n:ℝ))
  let gamma : ℝ := 1-eta/2
  let c : ℝ := if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta else delta
  let alpha : ℝ := 1/(p.val-1)
  let q : ℝ := p.val/(p.val-1)
  let C : ℝ := (4*c/eta)^alpha*theta^q
  have hnreal : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hroot : 1 < Real.sqrt (n:ℝ) := by
    have hs := Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)
    have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.sqrt_nonneg (n:ℝ),hnR]
  have htheta : 0 < theta ∧ theta < 1 := by
    dsimp [theta]
    constructor
    · positivity
    · rw [div_lt_one (by positivity : (0:ℝ) < 32*Real.sqrt (n:ℝ))]
      nlinarith
  have hgamma : 0 < gamma ∧ gamma < 1 := by
    dsimp [gamma]
    constructor <;> nlinarith [heta,heta1]
  have hc : 0 < c := by
    dsimp [c]
    split_ifs <;> positivity
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos
      (Real.rpow_pos_of_pos (div_pos (by positivity) heta) _)
      (Real.rpow_pos_of_pos htheta.1 _)
  have hpone : 1 < p.val := p.one_lt
  have halpha : 0 < alpha := by
    dsimp [alpha]
    exact one_div_pos.mpr (sub_pos.mpr hpone)
  have hq : 0 < q := by
    dsimp [q]
    exact div_pos (by linarith) (sub_pos.mpr hpone)
  refine ⟨theta,gamma,C,htheta.1,htheta.2,hgamma.1,hgamma.2,hC,?_⟩
  intro D x0 r0 F w G hdata r hr hrr
  have hF : 0 ≤ F := by
    obtain ⟨_,_,_,_,hF,_,_,_,_,_⟩ := hdata
    exact hF
  have rhoPos : 0 < r/(32*Real.sqrt (n:ℝ)) := by positivity
  have hden : 1 < 32*Real.sqrt (n:ℝ) := by nlinarith [hroot]
  have hrhoLE : r/(32*Real.sqrt (n:ℝ)) ≤ r := by
    apply (div_le_iff₀ (by positivity : 0 < 32*Real.sqrt (n:ℝ))).2
    nlinarith [hr,hden]
  have rhoLt : r/(32*Real.sqrt (n:ℝ)) < r0 := hrhoLE.trans_lt hrr
  have hrhoEq : r/(32*Real.sqrt (n:ℝ)) = theta*r := by
    dsimp [theta]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hnreal)]
  obtain ⟨M,⟨hM,hMnon⟩,hbranch⟩ := huse D x0 r0 F w G hdata r hr hrr
  have hmono : PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (r/(32*Real.sqrt (n:ℝ))) ≤
      PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r :=
    @dc24_boundaryMaximum_mono n p ν D x0 r0 F w G hdata
      (r/(32*Real.sqrt (n:ℝ))) r rhoPos hrhoLE hrr
  have htargetPos : 0 ≤ C*F^alpha*r^q := by
    exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hF _))
      (Real.rpow_nonneg hr.le _)
  by_cases hMzero : M = 0
  · obtain ⟨m,hm,hm0⟩ := PParabolic.Elliptic.Internal.Comparison.exists_real_boundaryMaximum_from_source hn p ν hν
      D x0 r0 F w G hdata (r/(32*Real.sqrt (n:ℝ))) rhoPos rhoLt
    have hlow : (0:EReal) ≤ PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (r/(32*Real.sqrt (n:ℝ))) := by
      rw [← hm]
      exact EReal.coe_le_coe_iff.mpr hm0
    have hhigh : PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (r/(32*Real.sqrt (n:ℝ))) ≤ 0 := by
      calc
        PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (r/(32*Real.sqrt (n:ℝ))) ≤ PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r := hmono
        _ = 0 := by rw [← hM]; simp [hMzero]
    have hzero : PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (r/(32*Real.sqrt (n:ℝ))) = 0 := le_antisymm hhigh hlow
    rw [← hrhoEq,hzero]
    have heq : (gamma:EReal)*PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r +
        ((C*F^(1/(p.val-1))*r^(p.val/(p.val-1)):ℝ):EReal) =
        ((C*F^alpha*r^q:ℝ):EReal) := by
      rw [← hM]
      simp only [EReal.coe_mul]
      simp [hMzero,alpha,q]
    rw [heq]
    exact EReal.coe_le_coe_iff.mpr htargetPos
  · have hMpos : 0 < M := lt_of_le_of_ne hMnon (Ne.symm hMzero)
    obtain ⟨m,hm,hm0,hstep,hsmall,hmleM,hlarge,_hcertificate⟩ := hbranch hMpos
    have hFterm : 0 ≤ C*F^alpha*r^q := htargetPos
    have hbound : m ≤ gamma*M+C*F^alpha*r^q := by
      by_cases hs : 2*F*(if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta else delta)*
          M^(2-p.val)*(r/(32*Real.sqrt (n:ℝ)))^p.val ≤ eta*M/2
      · have hs' := hsmall hs
        calc
          m ≤ gamma*M := hs'
          _ ≤ gamma*M+C*F^alpha*r^q := le_add_of_nonneg_right hFterm
      · have hl : eta*M/2 < 2*F*(if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta else delta)*
          M^(2-p.val)*(r/(32*Real.sqrt (n:ℝ)))^p.val := lt_of_not_ge hs
        obtain ⟨_,hMlarge⟩ := hlarge hl
        have hfactor :
            (4*c/eta)^alpha*F^alpha*(r/(32*Real.sqrt (n:ℝ)))^q = C*F^alpha*r^q := by
          rw [hrhoEq,Real.mul_rpow htheta.1.le hr.le]
          dsimp [C]
          ring
        have hlarge' : m ≤ C*F^alpha*r^q := by
          calc
            m ≤ M := hmleM
            _ ≤ C*F^alpha*r^q := by
              simpa [alpha,q,c] using hMlarge.trans_eq hfactor
        have hgamM : 0 ≤ gamma*M := mul_nonneg hgamma.1.le hMnon
        calc
          m ≤ C*F^alpha*r^q := hlarge'
          _ ≤ gamma*M+C*F^alpha*r^q := by
            calc
              C*F^alpha*r^q ≤ C*F^alpha*r^q+gamma*M := le_add_of_nonneg_right hgamM
              _ = gamma*M+C*F^alpha*r^q := by ring
    have hradius : PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (theta*r) =
        PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (r/(32*Real.sqrt (n:ℝ))) := by rw [hrhoEq]
    rw [hradius]
    calc
      PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (r/(32*Real.sqrt (n:ℝ))) = (m:EReal) := hm.symm
      _ ≤ ((gamma*M+C*F^alpha*r^q:ℝ):EReal) := EReal.coe_le_coe_iff.mpr hbound
      _ = (gamma:EReal)*PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r+
          ((C*F^(1/(p.val-1))*r^(p.val/(p.val-1)):ℝ):EReal) := by
        rw [EReal.coe_add,EReal.coe_mul,hM]

private theorem db_dc24_iteration {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (ν : ℝ) (hν : 0 < ν) :
    ∃ theta gamma C : ℝ,
      0 < theta ∧ theta < 1 ∧ 0 < gamma ∧ gamma < 1 ∧ 0 < C ∧
      ∀ (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (r0 F : ℝ)
        (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n),
        PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 F w G →
        (∀ r : ℝ, 0 < r → r < r0 →
          PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (theta*r) ≤
            (gamma:EReal)*PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r+
              ((C*F^(1/(p.val-1))*r^(p.val/(p.val-1)):ℝ):EReal)) ∧
        ∀ rStar : ℝ, 0 < rStar → rStar < r0 →
          (∀ j : ℕ, PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (theta^j*rStar) ≤
            ((gamma^j:ℝ):EReal)*PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w rStar+
              ((C*F^(1/(p.val-1))*rStar^(p.val/(p.val-1))*
                ∑ k ∈ Finset.range j,
                  gamma^(j-1-k)*theta^((p.val/(p.val-1))*(k:ℝ)) : ℝ):EReal)) ∧
          (∀ j k0 : ℕ, k0 ≤ j →
            (∑ k ∈ (Finset.range j).filter (fun k => k0 ≤ k),
              gamma^(j-1-k)*theta^((p.val/(p.val-1))*(k:ℝ))) ≤
                theta^((p.val/(p.val-1))*(k0:ℝ))/(1-gamma)) ∧
          (∀ k0 : ℕ, Tendsto
            (fun j : ℕ => ∑ k ∈ Finset.range k0,
              gamma^(j-1-k)*theta^((p.val/(p.val-1))*(k:ℝ))) atTop (𝓝 0)) ∧
          Tendsto (fun k0 : ℕ =>
            theta^((p.val/(p.val-1))*(k0:ℝ))/(1-gamma)) atTop (𝓝 0) ∧
          Tendsto (fun j : ℕ => ∑ k ∈ Finset.range j,
            gamma^(j-1-k)*theta^((p.val/(p.val-1))*(k:ℝ))) atTop (𝓝 0) ∧
          Tendsto (fun j : ℕ => gamma^j) atTop (𝓝 0) ∧
          Tendsto (fun j : ℕ => ((gamma^j:ℝ):EReal)*PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w rStar)
            atTop (𝓝 (0:EReal)) ∧
          (∀ r s : ℝ, 0 < r → r ≤ s → s < r0 →
            PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r ≤ PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w s) ∧
          Tendsto (PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w) (𝓝[>] (0:ℝ)) (𝓝 (0:EReal)) := by
  classical
  obtain ⟨theta,gamma,C,htheta,htheta1,hgamma,hgamma1,hC,hcontract⟩ :=
    db_dc24_one_step hn p ν hν
  refine ⟨theta,gamma,C,htheta,htheta1,hgamma,hgamma1,hC,?_⟩
  intro D x0 r0 F w G hdata
  have hcontractData := hcontract D x0 r0 F w G hdata
  have hF : 0 ≤ F := by
    obtain ⟨_,_,_,_,hF,_,_,_,_,_⟩ := hdata
    exact hF
  have hr0 : 0 < r0 := by
    obtain ⟨_,_,_,hr0,_,_,_,_,_,_⟩ := hdata
    exact hr0
  refine ⟨hcontractData,?_⟩
  intro rStar hrStar hrStar0
  let alpha : ℝ := 1/(p.val-1)
  let q : ℝ := p.val/(p.val-1)
  let s : ℝ := theta^q
  let rad : ℕ → ℝ := fun j => theta^j*rStar
  have hpone : 1 < p.val := p.one_lt
  have hq : 0 < q := by
    dsimp [q]
    exact div_pos (by linarith) (sub_pos.mpr hpone)
  have halpha : 0 < alpha := by
    dsimp [alpha]
    exact one_div_pos.mpr (sub_pos.mpr hpone)
  have hs : 0 < s ∧ s < 1 := by
    dsimp [s]
    constructor
    · exact Real.rpow_pos_of_pos htheta _
    · simpa using Real.rpow_lt_rpow htheta.le htheta1 hq
  have hsPow (k : ℕ) : s^k = theta^(q*(k:ℝ)) := by
    dsimp [s]
    calc
      (theta^q)^k = (theta^q)^(k:ℝ) := by rw [← Real.rpow_natCast]
      _ = theta^(q*(k:ℝ)) := by rw [← Real.rpow_mul htheta.le]
  have hrad (j : ℕ) : 0 < rad j ∧ rad j ≤ rStar := by
    constructor
    · exact mul_pos (pow_pos htheta j) hrStar
    · dsimp [rad]
      calc
        theta^j*rStar = rStar*theta^j := by ring
        _ ≤ rStar := mul_le_of_le_one_right hrStar.le (pow_le_one₀ htheta.le htheta1.le)
  have hradlt (j : ℕ) : rad j < r0 := (hrad j).2.trans_lt hrStar0
  have hradSucc (j : ℕ) : rad (j+1) = theta*rad j := by
    dsimp [rad]
    rw [pow_succ]
    ring
  have hpowRadius (j : ℕ) : rad j^q = rStar^q*s^j := by
    dsimp [rad]
    rw [Real.mul_rpow (pow_nonneg htheta.le j) hrStar.le]
    calc
      (theta^j)^q*rStar^q = theta^(q*(j:ℝ))*rStar^q := by
        rw [← Real.rpow_natCast,← Real.rpow_mul htheta.le]
        congr 1
        ring
      _ = rStar^q*s^j := by
        rw [hsPow]
        ring
  have hsource (j : ℕ) : ∃ M : ℝ,
      (M:EReal)=PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (rad j) ∧ 0 ≤ M :=
    PParabolic.Elliptic.Internal.Comparison.exists_real_boundaryMaximum_from_source hn p ν hν D x0 r0 F w G hdata
      (rad j) (hrad j).1 (hradlt j)
  let M : ℕ → ℝ := fun j => Classical.choose (hsource j)
  have hMspec (j : ℕ) : (M j:EReal)=PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (rad j) :=
    (Classical.choose_spec (hsource j)).1
  have hMnon (j : ℕ) : 0 ≤ M j := (Classical.choose_spec (hsource j)).2
  have hbase : rad 0 = rStar := by simp [rad]
  have hMbase : (M 0:EReal)=PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w rStar := by
    simpa [hbase] using hMspec 0
  let A : ℝ := C*F^alpha*rStar^q
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hF _))
      (Real.rpow_nonneg hrStar.le _)
  have hrec (j : ℕ) : M (j+1) ≤ gamma*M j+A*s^j := by
    have hstep := hcontractData (rad j) (hrad j).1 (hradlt j)
    rw [← hradSucc j,← hMspec (j+1),← hMspec j] at hstep
    have hterm : C*F^alpha*rad j^q=A*s^j := by
      dsimp [A]
      rw [hpowRadius j]
      ring
    have hstepTerm := hstep
    rw [show C*F^(1/(p.val-1))*rad j^(p.val/(p.val-1))=A*s^j by
      simpa [alpha,q] using hterm] at hstepTerm
    have hstepCast : (M (j+1):EReal) ≤ ((gamma*M j+A*s^j:ℝ):EReal) := by
      simpa only [EReal.coe_add,EReal.coe_mul] using hstepTerm
    exact EReal.coe_le_coe_iff.mp hstepCast
  have hiterReal (j : ℕ) : M j ≤ gamma^j*M 0+A*dc24_convolution gamma s j := by
    induction j with
    | zero => simp [dc24_convolution]
    | succ j ih =>
        calc
          M (j+1) ≤ gamma*M j+A*s^j := hrec j
          _ ≤ gamma*(gamma^j*M 0+A*dc24_convolution gamma s j)+A*s^j :=
            add_le_add (mul_le_mul_of_nonneg_left ih hgamma.le) le_rfl
          _ = gamma^(j+1)*M 0+A*dc24_convolution gamma s (j+1) := by
            rw [dc24_convolution_succ]
            rw [pow_succ]
            ring
  have hconvLim : Tendsto (dc24_convolution gamma s) atTop (𝓝 0) :=
    dc24_convolution_tendsto hgamma.le hgamma1 hs.1.le hs.2
  have hpowLim : Tendsto (fun j : ℕ => gamma^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hgamma.le hgamma1
  have hweightedReal : Tendsto (fun j : ℕ => gamma^j*M 0) atTop (𝓝 0) := by
    simpa using hpowLim.mul_const (M 0)
  have hweightedLim : Tendsto
      (fun j : ℕ => ((gamma^j:ℝ):EReal)*PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w rStar)
      atTop (𝓝 (0:EReal)) := by
    have hcoe : Tendsto (fun j : ℕ => ((gamma^j*M 0:ℝ):EReal))
        atTop (𝓝 (0:EReal)) := (EReal.tendsto_coe).2 hweightedReal
    have heq : (fun j : ℕ => ((gamma^j*M 0:ℝ):EReal)) =ᶠ[atTop]
        fun j : ℕ => ((gamma^j:ℝ):EReal)*PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w rStar := by
      filter_upwards with j
      rw [← hMbase]
      simp only [EReal.coe_mul]
    exact Filter.Tendsto.congr' heq hcoe
  have hupperLim : Tendsto
      (fun j : ℕ => gamma^j*M 0+A*dc24_convolution gamma s j) atTop (𝓝 0) := by
    have hleft := hpowLim.mul_const (M 0)
    have hright := hconvLim.const_mul A
    simpa using hleft.add hright
  have hMlim : Tendsto M atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨?_,?_⟩
    · intro a ha
      filter_upwards with j
      exact lt_of_lt_of_le ha (hMnon j)
    · intro a ha
      have hevent : ∀ᶠ j : ℕ in atTop,
          gamma^j*M 0+A*dc24_convolution gamma s j < a :=
        hupperLim.eventually (Iio_mem_nhds ha)
      filter_upwards [hevent] with j hj
      exact lt_of_le_of_lt (hiterReal j) hj
  have hiter (j : ℕ) : PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (rad j) ≤
      ((gamma^j:ℝ):EReal)*PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w rStar+
        ((C*F^alpha*rStar^q*dc24_convolution gamma s j:ℝ):EReal) := by
    calc
      PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (rad j) = (M j:EReal) := (hMspec j).symm
      _ ≤ ((gamma^j*M 0+A*dc24_convolution gamma s j:ℝ):EReal) :=
        EReal.coe_le_coe_iff.mpr (hiterReal j)
      _ = ((gamma^j:ℝ):EReal)*PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w rStar+
          ((C*F^alpha*rStar^q*dc24_convolution gamma s j:ℝ):EReal) := by
        rw [← hMbase]
        simp only [EReal.coe_add,EReal.coe_mul]
        dsimp [A]
  have htail (j k0 : ℕ) (hk0 : k0 ≤ j) :
      (∑ k ∈ (Finset.range j).filter (fun k => k0 ≤ k),
        gamma^(j-1-k)*theta^(q*(k:ℝ))) ≤ theta^(q*(k0:ℝ))/(1-gamma) := by
    calc
      (∑ k ∈ (Finset.range j).filter (fun k => k0 ≤ k),
          gamma^(j-1-k)*theta^(q*(k:ℝ))) =
        ∑ k ∈ (Finset.range j).filter (fun k => k0 ≤ k), gamma^(j-1-k)*s^k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hsPow k]
      _ ≤ s^k0/(1-gamma) := dc24_weighted_tail_bound hgamma.le hgamma1 hs.1 hs.2 j k0 hk0
      _ = theta^(q*(k0:ℝ))/(1-gamma) := by rw [hsPow k0]
  have hconvSource : Tendsto
      (fun j : ℕ => ∑ k ∈ Finset.range j,
        gamma^(j-1-k)*theta^(q*(k:ℝ))) atTop (𝓝 0) := by
    have heq : (fun j : ℕ => ∑ k ∈ Finset.range j,
        gamma^(j-1-k)*theta^(q*(k:ℝ))) =ᶠ[atTop] dc24_convolution gamma s := by
      filter_upwards with j
      dsimp [dc24_convolution]
      apply Finset.sum_congr rfl
      intro k hk
      rw [hsPow k]
    exact Filter.Tendsto.congr' heq.symm hconvLim
  have hprefix (k0 : ℕ) : Tendsto
      (fun j : ℕ => ∑ k ∈ Finset.range k0,
        gamma^(j-1-k)*theta^(q*(k:ℝ))) atTop (𝓝 0) := by
    have heq : (fun j : ℕ => ∑ k ∈ Finset.range k0,
        gamma^(j-1-k)*theta^(q*(k:ℝ))) =ᶠ[atTop]
          fun j => ∑ k ∈ Finset.range k0, gamma^(j-1-k)*s^k := by
      filter_upwards with j
      apply Finset.sum_congr rfl
      intro k hk
      rw [hsPow k]
    exact Filter.Tendsto.congr' heq.symm
      (dc24_prefix_tendsto hgamma.le hgamma1 k0)
  have htailLim : Tendsto (fun k0 : ℕ => theta^(q*(k0:ℝ))/(1-gamma))
      atTop (𝓝 0) := by
    have hpows : Tendsto (fun k0 : ℕ => s^k0) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hs.1.le hs.2
    have hdiv := hpows.div_const (1-gamma)
    have heq : (fun k0 : ℕ => s^k0/(1-gamma)) =ᶠ[atTop]
        fun k0 => theta^(q*(k0:ℝ))/(1-gamma) := by
      filter_upwards with k0
      rw [hsPow k0]
    exact Filter.Tendsto.congr' heq (by simpa using hdiv)
  have hsourceRadius (r : ℝ) (hr : 0 < r) (hrr : r < r0) :
      ∃ M : ℝ, (M:EReal)=PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r ∧ 0 ≤ M :=
    PParabolic.Elliptic.Internal.Comparison.exists_real_boundaryMaximum_from_source hn p ν hν D x0 r0 F w G hdata r hr hrr
  let m : ℝ → ℝ := fun r => if h : 0 < r ∧ r < r0 then
    Classical.choose (hsourceRadius r h.1 h.2) else 0
  have hmSpec (r : ℝ) (hr : 0 < r) (hrr : r < r0) :
      (m r:EReal)=PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r := by
    dsimp [m]
    rw [dif_pos ⟨hr,hrr⟩]
    exact (Classical.choose_spec (hsourceRadius r hr hrr)).1
  have hmNon (r : ℝ) (hr : 0 < r) (hrr : r < r0) : 0 ≤ m r := by
    dsimp [m]
    rw [dif_pos ⟨hr,hrr⟩]
    exact (Classical.choose_spec (hsourceRadius r hr hrr)).2
  have hvalid : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r ∧ r < r0 := by
    have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r < r0 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hr0)
    filter_upwards [self_mem_nhdsWithin,hsmall] with r hr hrr
    exact ⟨hr,hrr⟩
  have hmLim : Tendsto m (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine tendsto_order.2 ⟨?_,?_⟩
    · intro a ha
      filter_upwards [hvalid] with r ⟨hr,hrr⟩
      exact lt_of_lt_of_le ha (hmNon r hr hrr)
    · intro a ha
      have hevent : ∀ᶠ j : ℕ in atTop, M j < a :=
        hMlim.eventually (Iio_mem_nhds ha)
      obtain ⟨j,hMj⟩ := hevent.exists
      have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r < rad j :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds (hrad j).1)
      filter_upwards [hvalid,hsmall] with r ⟨hr,hrr⟩ hrj
      have hmono := @dc24_boundaryMaximum_mono n p ν D x0 r0 F w G hdata
        r (rad j) hr (le_of_lt hrj) (hradlt j)
      have hreal : m r ≤ M j := by
        apply EReal.coe_le_coe_iff.mp
        rw [hmSpec r hr hrr,hMspec j]
        exact hmono
      exact lt_of_le_of_lt hreal hMj
  have hboundaryLimit : Tendsto (PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w)
      (𝓝[>] (0:ℝ)) (𝓝 (0:EReal)) := by
    have hcoe : Tendsto (fun r : ℝ => (m r:EReal))
        (𝓝[>] (0:ℝ)) (𝓝 (0:EReal)) := (EReal.tendsto_coe).2 hmLim
    have heq : (fun r : ℝ => (m r:EReal)) =ᶠ[𝓝[>] (0:ℝ)]
        PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w := by
      filter_upwards [hvalid] with r ⟨hr,hrr⟩
      exact hmSpec r hr hrr
    exact Filter.Tendsto.congr' heq hcoe
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,hboundaryLimit⟩
  · intro j
    have hmain := hiter j
    simpa [rad,alpha,q,dc24_convolution,hsPow] using hmain
  · intro j k0 hk0
    exact htail j k0 hk0
  · exact hprefix
  · exact htailLim
  · exact hconvSource
  · exact hpowLim
  · exact hweightedLim
  · intro r s hr hrs hs'
    exact @dc24_boundaryMaximum_mono n p ν D x0 r0 F w G hdata r s hr hrs hs'

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.db_dc24_full_range_boundary_decay {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (ν : ℝ) (hν : 0 < ν) :
    ∃ theta gamma C : ℝ,
      0 < theta ∧ theta < 1 ∧ 0 < gamma ∧ gamma < 1 ∧ 0 < C ∧
      ∀ (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (r0 F : ℝ)
        (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n),
        PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 F w G →
        (∀ r : ℝ, 0 < r → r < r0 →
          PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (theta*r) ≤
            (gamma:EReal)*PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r+
              ((C*F^(1/(p.val-1))*r^(p.val/(p.val-1)):ℝ):EReal)) ∧
        Tendsto (PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w) (𝓝[>] (0:ℝ)) (𝓝 (0:EReal)) := by
  classical
  obtain ⟨theta,gamma,C,htheta,htheta1,hgamma,hgamma1,hC,hiter⟩ :=
    Wiener.Resolutivity.Dirichlet.db_dc24_iteration hn p ν hν
  refine ⟨theta,gamma,C,htheta,htheta1,hgamma,hgamma1,hC,?_⟩
  intro D x0 r0 F w G hdata
  obtain ⟨hcontract, hrest⟩ := hiter D x0 r0 F w G hdata
  have hr0 : 0 < r0 := by
    obtain ⟨_,_,_,hr0,_,_,_,_,_,_⟩ := hdata
    exact hr0
  have hdecay := hrest (r0/2) (by linarith) (by linarith)
  rcases hdecay with ⟨_,_,_,_,_,_,_,_,hboundaryLimit⟩
  exact ⟨hcontract,hboundaryLimit⟩

end Wiener.Resolutivity.Dirichlet
