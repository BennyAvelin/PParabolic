/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Scaling.Geometry
public import PParabolic.Equation.Scaling.Integrals
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import PParabolic.Regularity.Power.BallCaccioppoli
import Mathlib.Topology.Order.Lattice
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Continuous
end Wiener.LocalEnergy.Upper.Continuous
namespace Wiener.LocalEnergy.Upper.Continuous.Degenerate
end Wiener.LocalEnergy.Upper.Continuous.Degenerate


/-! Compact exhaustion geometry and extended mass comparisons for continuous
local upper bounds. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Upper.Continuous.Degenerate
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.spatialAverage {n : ℕ} (x0 : PParabolic.Space n) (r : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r))⁻¹ *
    ∫⁻ x in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r, ENNReal.ofReal (u (x,t))
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.maximalAverage {n : ℕ} (x0 : PParabolic.Space n) (r b c : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) : ℝ≥0∞ :=
  essSup (PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.spatialAverage x0 r u) (volume.restrict (Ioo b c))

 theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.real_bound_of_extended {v a b q : ℝ} {A : ℝ≥0∞}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) (hA : A ≠ ⊤)
    (h : ENNReal.ofReal v ≤ ENNReal.ofReal a + ENNReal.ofReal b * A ^ q) :
    v ≤ a + b * A.toReal ^ q := by
  have hr : 0 ≤ a + b * A.toReal ^ q :=
    add_nonneg ha (mul_nonneg hb (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  apply (ENNReal.ofReal_le_ofReal_iff hr).mp
  rw [ENNReal.ofReal_add ha (mul_nonneg hb (Real.rpow_nonneg ENNReal.toReal_nonneg _)), ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq,
    ENNReal.ofReal_toReal hA]
  exact h

 theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.extended_bound_of_real {v a b q : ℝ} {A : ℝ≥0∞}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) (hA : A ≠ ⊤)
    (h : v ≤ a + b * A.toReal ^ q) :
    ENNReal.ofReal v ≤ ENNReal.ofReal a + ENNReal.ofReal b * A ^ q := by
  have hh := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_add ha (mul_nonneg hb (Real.rpow_nonneg ENNReal.toReal_nonneg _)), ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq,
    ENNReal.ofReal_toReal hA] at hh
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.spatialAverage_toReal {n : ℕ} (x0 : PParabolic.Space n) (r : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (t : ℝ)
    (hu0 : ∀ᵐ x ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r), 0 ≤ u (x,t))
    (hum : AEStronglyMeasurable (fun x => u (x,t))
      (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r))) :
    (PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.spatialAverage x0 r u t).toReal =
      (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r)).toReal⁻¹ *
        ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r, u (x,t) := by
  rw [PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.spatialAverage, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← integral_eq_lintegral_of_nonneg_ae hu0 hum]

 theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.spatialAverage_mono {n : ℕ} (x0 : PParabolic.Space n) {r s : ℝ}
    (hrs : r ≤ s) (hs0 : volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 s) ≠ 0)
    (hst : volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 s) ≠ ⊤)
    (u : PParabolic.Space n × ℝ → ℝ) (t : ℝ) :
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.spatialAverage x0 r u t ≤
      (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r))⁻¹ *
        volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 s) * PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.spatialAverage x0 s u t := by
  have hsub : PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 s :=
    fun _ hx => lt_of_lt_of_le hx hrs
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.spatialAverage]
  calc
    _ ≤ (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r))⁻¹ *
        ∫⁻ x in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 s, ENNReal.ofReal (u (x,t)) :=
      mul_le_mul' le_rfl (lintegral_mono_set hsub)
    _ = _ := by rw [← mul_assoc, mul_assoc _ (volume _),
      ENNReal.mul_inv_cancel hs0 hst, mul_one]
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal {n : ℕ} (x0 : PParabolic.Space n) {r : ℝ} (hr : 0 < r) :
    (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r)).toReal =
      r^n * (volume (PParabolic.euclideanBall (n := n) 1)).toReal := by
  have hv := PParabolic.Equation.Internal.LocalEnergy.Scaling.volume_preimage_affineSpace x0 hr
    (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (r*1))
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hr, mul_one] at hv
  have hv := congrArg ENNReal.toReal hv
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_pos hr n).le)] at hv
  calc
    _ = r^n * ((r^n)⁻¹ * (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r)).toReal) := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hr n).ne', one_mul]
    _ = _ := by rw [← hv]

 theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos {n : ℕ} (x0 : PParabolic.Space n) {r : ℝ} (hr : 0 < r) :
    0 < (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r)).toReal := by
  apply ENNReal.toReal_pos
  · exact ne_of_gt ((PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 r).measure_pos volume
      ⟨x0, by simpa only [PParabolic.FunctionSpaces.quantitativePhysicalBall, mem_ofPred_eq, sub_self,
        PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec, WithLp.toLp_zero, norm_zero] using hr⟩)
  · exact (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall x0 r).measure_lt_top.ne

 theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_ratio {n : ℕ} (x0 : PParabolic.Space n) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hRr : R ≤ 2*r) :
    (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R))).toReal /
      (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r))).toReal ≤ (2:ℝ)^n := by
  have hv := PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos x0 (mul_pos (by norm_num : (0:ℝ)<2) hr)
  apply (div_le_iff₀ hv).mpr
  rw [PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal x0 (by positivity),
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal x0 (by positivity), ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2*R)
      (mul_le_mul_of_nonneg_left hRr (by norm_num)) n) ENNReal.toReal_nonneg

 theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.closure_physicalBall_subset {n : ℕ} (x0 : PParabolic.Space n) {r R : ℝ}
    (hrR : r < R) :
    closure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r) ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R := by
  have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-x0)) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, Function.comp_apply, Pi.sub_apply, id_eq, PParabolic.HilbertVec.ofVecL_apply] using
      ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
  have hle : closure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r) ⊆
      {x | PParabolic.spatialLength (x-x0) ≤ r} :=
    closure_minimal (fun _ hx => (show PParabolic.spatialLength (_-x0) < r from hx).le) (isClosed_le hc continuous_const)
  exact fun x hx => (hle hx).trans_lt hrR

 theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.pointwise_le_of_ae {n : ℕ} {D : Set (PParabolic.Space n)} {b c L : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} (hD : IsOpen D)
    (hu : ContinuousOn u (PParabolic.spaceTimeCylinder D b c))
    (h : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c, u y ≤ L) :
    ∀ y ∈ PParabolic.spaceTimeCylinder D b c, u y ≤ L := by
  have hm : u =ᵐ[(volume.prod volume).restrict (PParabolic.spaceTimeCylinder D b c)]
      (fun y => min (u y) L) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict] at h
    exact h.mono fun _ hy => (min_eq_left hy).symm
  have he := Measure.eqOn_open_of_ae_eq hm (hD.prod isOpen_Ioo) hu
    (hu.inf continuousOn_const)
  intro y hy
  rw [he hy]
  exact min_le_right _ _
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.compact_maximalAverage_le {n : ℕ} (x0 : PParabolic.Space n) {r R a c b d : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hRr : R ≤ 2*r)
    (hac : a < c) (htime : Ioo a c ⊆ Ioo b d) (u : PParabolic.Space n × ℝ → ℝ)
    (hu0 : ∀ t ∈ Ioo a c, ∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r), 0 ≤ u (x,t))
    (hum : ∀ t ∈ Ioo a c, AEStronglyMeasurable (fun x => u (x,t))
      (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r))))
    (hA : PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.maximalAverage x0 (2*R) b d u ≠ ⊤) :
    0 ≤ essSup (fun t => (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r))).toReal⁻¹ *
      ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r), u (x,t)) (volume.restrict (Ioo a c)) ∧
    essSup (fun t => (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r))).toReal⁻¹ *
      ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r), u (x,t)) (volume.restrict (Ioo a c)) ≤
      (2:ℝ)^n * (PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.maximalAverage x0 (2*R) b d u).toReal := by
  have hμ : volume.restrict (Ioo a c) ≠ 0 := by
    apply mt Measure.restrict_eq_zero.mp
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hac)).ne'
  have : NeZero (volume.restrict (Ioo a c)) := ⟨hμ⟩
  have hR : 0 < R := hr.trans_le hrR
  have hvs := PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos x0 (mul_pos (by norm_num : (0:ℝ)<2) hr)
  have hvl := PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos x0 (mul_pos (by norm_num : (0:ℝ)<2) hR)
  have hs0 := (ENNReal.toReal_pos_iff.mp hvs).1.ne'
  have hlt := (ENNReal.toReal_pos_iff.mp hvl).2.ne
  have hsavg := ae_mono (Measure.restrict_mono htime le_rfl)
    (ENNReal.ae_le_essSup (PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.spatialAverage x0 (2*R) u) (μ := volume.restrict (Ioo b d)))
  have hnonneg : ∀ᵐ t ∂volume.restrict (Ioo a c), 0 ≤
      (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r))).toReal⁻¹ *
        ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r), u (x,t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg_of_ae ((ae_restrict_iff' (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 (2*r)).measurableSet).mpr
        (ae_of_all _ (hu0 t ht))))
  have hupp : ∀ᵐ t ∂volume.restrict (Ioo a c),
      (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r))).toReal⁻¹ *
        (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r), u (x,t)) ≤
      (2:ℝ)^n * (PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.maximalAverage x0 (2*R) b d u).toReal := by
    filter_upwards [hsavg, ae_restrict_mem measurableSet_Ioo] with t ht htm
    have hvcomp := PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.spatialAverage_mono x0 (mul_le_mul_of_nonneg_left hrR (by norm_num))
      ((ENNReal.toReal_pos_iff.mp hvl).1.ne') hlt u t
    have hh : PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.spatialAverage x0 (2*r) u t ≤
        ((volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r)))⁻¹ *
          volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R))) * PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.maximalAverage x0 (2*R) b d u :=
      hvcomp.trans (mul_le_mul' le_rfl ht)
    have hfin : (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r)))⁻¹ *
        volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R)) * PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.maximalAverage x0 (2*R) b d u ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hs0) hlt) hA
    have hh' := ENNReal.toReal_mono hfin hh
    rw [PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.spatialAverage_toReal x0 (2*r) u t
      ((ae_restrict_iff' (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 (2*r)).measurableSet).mpr
        (ae_of_all _ (hu0 t htm))) (hum t htm),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_right
      (by simpa only [div_eq_mul_inv, mul_comm] using
        PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_ratio x0 hr hR hRr) ENNReal.toReal_nonneg)
  have hb : IsBoundedUnder (· ≤ ·) (ae (volume.restrict (Ioo a c)))
      (fun t => (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r))).toReal⁻¹ *
        ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r), u (x,t)) := ⟨_,hupp⟩
  constructor
  · obtain ⟨t,ht0,htle⟩ := (hnonneg.and (ae_le_essSup hb)).exists
    exact ht0.trans htle
  · exact essSup_le_of_ae_le _ hupp (isCoboundedUnder_le_of_eventually_le _ hnonneg)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.compact_receiver_parameters {n : ℕ} (x0 : PParabolic.Space n) (t0 : ℝ) {R τ : ℝ}
    (hR : 0 < R) (hτ : 0 < τ) {y : PParabolic.Space n × ℝ}
    (hy : y ∈ PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) (t0+τ/2) (t0+τ)) :
    ∃ r a c : ℝ, 0 < r ∧ r < R ∧ R ≤ 2*r ∧ t0 < a ∧ a < c ∧
      c < t0+τ ∧ τ/2 ≤ c-a ∧ c-a ≤ τ ∧
      y ∈ PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r) (a+(c-a)/2) (a+(c-a)) := by
  let d := PParabolic.spatialLength (y.1-x0)
  have hd : 0 ≤ d := by dsimp only [d]; rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _
  have hdR : d < R := hy.1
  refine ⟨(d+R)/2, t0+τ/8, (y.2+(t0+τ))/2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hd,hR]
  · linarith only [hdR]
  · linarith only [hd]
  · linarith only [hτ]
  · linarith only [hy.2.1,hτ]
  · linarith only [hy.2.2]
  · linarith only [hy.2.1,hτ]
  · linarith only [hy.2.2,hτ]
  · refine ⟨?_, ?_, ?_⟩
    · change d < (d+R)/2
      linarith only [hdR]
    · linarith only [hy.2.1,hτ]
    · linarith only [hy.2.2]
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.compact_estimate_le (n : ℕ) {p C r R d τ A B : ℝ}
    (hp : 2 < p) (hC : 0 < C) (hr : 0 < r) (hrR : r ≤ R) (hRr : R ≤ 2*r)
    (hτ : 0 < τ) (hdτ : τ/2 ≤ d) (hdτ' : d ≤ τ)
    (hB : 0 ≤ B) (hBA : B ≤ (2:ℝ)^n * A) (hA : 0 ≤ A) :
    C * (r^p/d)^(1/(p-2)) + (C*d/r^p) * B^(p-1) ≤
      (C * ((2:ℝ)^(1/(p-2)) + (2:ℝ)^p * ((2:ℝ)^n)^(p-1))) *
        (R^p/τ)^(1/(p-2)) +
      ((C * ((2:ℝ)^(1/(p-2)) + (2:ℝ)^p * ((2:ℝ)^n)^(p-1)))*τ/R^p) * A^(p-1) := by
  have hp0 : 0 < p := (by norm_num : (0:ℝ)<2).trans hp
  have hq : 0 ≤ p-1 := by linarith only [hp]
  have hα : 0 ≤ 1/(p-2) := (one_div_pos.mpr (sub_pos.mpr hp)).le
  have hR : 0 < R := hr.trans_le hrR
  have hd : 0 < d := (half_pos hτ).trans_le hdτ
  have hrpow := Real.rpow_pos_of_pos hr p
  have hRpow := Real.rpow_pos_of_pos hR p
  have htwo : (0:ℝ) < 2 := by norm_num
  have hratio : r^p/d ≤ 2*(R^p/τ) := by
    calc
      _ ≤ R^p/(τ/2) := by gcongr
      _ = _ := by field_simp
  have hrpowR : R^p ≤ 2^p * r^p := by
    rw [← Real.mul_rpow htwo.le hr.le]
    exact Real.rpow_le_rpow hR.le hRr hp0.le
  have hratio' : d/r^p ≤ (2:ℝ)^p * τ/R^p := by
    calc
      d/r^p ≤ τ/r^p := div_le_div_of_nonneg_right hdτ' hrpow.le
      _ ≤ (2:ℝ)^p * τ/R^p := (div_le_div_iff₀ hrpow hRpow).mpr (by
        calc
          τ * R^p ≤ τ * (2^p * r^p) := mul_le_mul_of_nonneg_left hrpowR hτ.le
          _ = _ := by ring)
  have hfirst : C * (r^p/d)^(1/(p-2)) ≤
      C * (2:ℝ)^(1/(p-2)) * (R^p/τ)^(1/(p-2)) := by
    rw [mul_assoc, ← Real.mul_rpow htwo.le (div_pos hRpow hτ).le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_pos hrpow hd).le hratio hα) hC.le
  have hmass : B^(p-1) ≤ ((2:ℝ)^n)^(p-1) * A^(p-1) := by
    rw [← Real.mul_rpow (by positivity : (0:ℝ) ≤ 2^n) hA]
    exact Real.rpow_le_rpow hB hBA hq
  have hsecond : (C*d/r^p) * B^(p-1) ≤
      (C * ((2:ℝ)^p * ((2:ℝ)^n)^(p-1))*τ/R^p) * A^(p-1) := by
    calc
      _ = C * (d/r^p) * B^(p-1) := by ring
      _ ≤ C * ((2:ℝ)^p * τ/R^p) * (((2:ℝ)^n)^(p-1) * A^(p-1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hratio' hC.le) hmass
          (Real.rpow_nonneg hB _) (by positivity)
      _ = _ := by ring
  have hc1 : C * (2:ℝ)^(1/(p-2)) ≤
      C * ((2:ℝ)^(1/(p-2)) + (2:ℝ)^p*((2:ℝ)^n)^(p-1)) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC.le
  have hc2 : C * ((2:ℝ)^p*((2:ℝ)^n)^(p-1)) ≤
      C * ((2:ℝ)^(1/(p-2)) + (2:ℝ)^p*((2:ℝ)^n)^(p-1)) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hC.le
  exact add_le_add
    (hfirst.trans (mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg (by positivity) _)))
    (hsecond.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 hτ.le) hRpow.le)
      (Real.rpow_nonneg hA _)))
end Wiener.LocalEnergy.Upper.Continuous.Degenerate
