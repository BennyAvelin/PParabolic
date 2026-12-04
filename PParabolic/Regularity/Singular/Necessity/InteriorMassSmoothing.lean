/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Upper.Continuous.Degenerate.RealAverage
public import PParabolic.Equation.Weak.Basic.Restriction
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
namespace Wiener.Necessity

/-- Exact optimized-radius normalization; the margin constant depends only on n,p. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.optimized_mass_radius (n : ℕ) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R T S : ℝ) (hR : 0 < R) (_hT : 0 < T) (hS : 0 < S)
    (hsmall : T*S^(p.val-2) ≤
      (16 : ℝ)^(-((n:ℝ)*(p.val-2)+p.val))*R^((n:ℝ)*(p.val-2)+p.val))
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    let lambda := (n : ℝ)*(p.val-2)+p.val
    let r := (t*S^(p.val-2))^(1/lambda)
    0 < r ∧ r < R/8 ∧
      (r^p.val/t)^(1/(p.val-2)) = t^(-(n:ℝ)/lambda)*S^(p.val/lambda) ∧
      t*r^(-p.val)*(S*r^(-(n:ℝ)))^(p.val-1) =
        t^(-(n:ℝ)/lambda)*S^(p.val/lambda) := by
  let lambda := (n : ℝ)*(p.val-2)+p.val
  let r := (t*S^(p.val-2))^(1/lambda)
  have hk : 0 < p.val-2 := sub_pos.mpr hp
  have hL : 0 < lambda := add_pos_of_nonneg_of_pos
    (mul_nonneg (Nat.cast_nonneg n) hk.le) p.pos
  have hr : 0 < r := Real.rpow_pos_of_pos (mul_pos ht.1 (Real.rpow_pos_of_pos hS _)) _
  have hrP : r^lambda = t*S^(p.val-2) := by
    dsimp [r]
    rw [← Real.rpow_mul (mul_nonneg ht.1.le (Real.rpow_nonneg hS.le _)),
      one_div_mul_cancel hL.ne', Real.rpow_one]
  have hc : (16 : ℝ)^(-lambda)*R^lambda = (R/16)^lambda := by
    rw [Real.div_rpow hR.le (by norm_num), Real.rpow_neg (by norm_num)]
    ring
  have hlt : r^lambda < (R/16)^lambda := by
    rw [hrP]
    exact (mul_lt_mul_of_pos_right ht.2 (Real.rpow_pos_of_pos hS _)).trans_le (hsmall.trans_eq hc)
  have hmargin : r < R/8 := by
    have hm : r < R/16 := (Real.rpow_lt_rpow_iff hr.le (div_pos hR (by norm_num)).le hL).mp hlt
    linarith
  have hlog : Real.log r = (Real.log t+(p.val-2)*Real.log S)/lambda := by
    dsimp [r]
    rw [Real.log_rpow (mul_pos ht.1 (Real.rpow_pos_of_pos hS _)),
      Real.log_mul ht.1.ne' (Real.rpow_pos_of_pos hS _).ne', Real.log_rpow hS]
    ring
  refine ⟨hr,hmargin,?_,?_⟩
  · apply Real.log_injOn_pos
      (Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hr _) ht.1) _)
      (mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos hS _))
    rw [Real.log_rpow (div_pos (Real.rpow_pos_of_pos hr _) ht.1),
      Real.log_div (Real.rpow_pos_of_pos hr _).ne' ht.1.ne', Real.log_rpow hr,
      Real.log_mul (Real.rpow_pos_of_pos ht.1 _).ne' (Real.rpow_pos_of_pos hS _).ne',
      Real.log_rpow ht.1, Real.log_rpow hS, hlog]
    dsimp [lambda]
    field_simp [hL.ne',hk.ne']
    ring
  · apply Real.log_injOn_pos
      (mul_pos (mul_pos ht.1 (Real.rpow_pos_of_pos hr _))
        (Real.rpow_pos_of_pos (mul_pos hS (Real.rpow_pos_of_pos hr _)) _))
      (mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos hS _))
    rw [Real.log_mul (mul_pos ht.1 (Real.rpow_pos_of_pos hr _)).ne'
        (Real.rpow_pos_of_pos (mul_pos hS (Real.rpow_pos_of_pos hr _)) _).ne',
      Real.log_mul ht.1.ne' (Real.rpow_pos_of_pos hr _).ne',
      Real.log_rpow hr, Real.log_rpow (mul_pos hS (Real.rpow_pos_of_pos hr _)),
      Real.log_mul hS.ne' (Real.rpow_pos_of_pos hr _).ne', Real.log_rpow hr,
      Real.log_mul (Real.rpow_pos_of_pos ht.1 _).ne' (Real.rpow_pos_of_pos hS _).ne',
      Real.log_rpow ht.1, Real.log_rpow hS, hlog]
    dsimp [lambda]
    field_simp [hL.ne']
    ring
/-- The optimized interior balls lie strictly inside the original source ball. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.mass_smoothing_ball_containment (n : ℕ) (R r : ℝ) (hR : 0 < R)
    (hr : r < R/8) (x : PParabolic.Space n)
    (hx : x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (3*R)) :
    PParabolic.FunctionSpaces.quantitativePhysicalBall x (2*r) ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall 0 (4*R) := by
  intro y hy
  have hx' : PParabolic.spatialLength x < 3*R := by simpa only [PParabolic.FunctionSpaces.quantitativePhysicalBall, sub_zero, mem_ofPred_eq] using hx
  have hy' : PParabolic.spatialLength (y-x) < 2*r := hy
  have htri : PParabolic.spatialLength ((y-x)+x) ≤ PParabolic.spatialLength (y-x)+PParabolic.spatialLength x := by
    simp only [PParabolic.Analysis.spatialLength_eq_norm]
    change ‖PParabolic.HilbertVec.ofVecL n ((y-x)+x)‖ ≤ ‖PParabolic.HilbertVec.ofVecL n (y-x)‖+‖PParabolic.HilbertVec.ofVecL n x‖
    rw [map_add]
    exact norm_add_le _ _
  rw [sub_add_cancel] at htri
  change PParabolic.spatialLength (y-0) < 4*R
  rw [sub_zero]
  linarith
/-- Restricting the original mass budget controls the actual local spatial averages. -/
private theorem restricted_mass_average (n : ℕ) (R T S : ℝ) (v : PParabolic.Space n × ℝ → ℝ)
    (hcont : ContinuousOn v (PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall 0 (4*R)) 0 T))
    (hzero : ∀ y ∈ PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall 0 (4*R)) 0 T, 0 ≤ v y)
    (hbound : ∃ M : ℝ, ∀ y ∈ PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall 0 (4*R)) 0 T, v y ≤ M)
    (hmass : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (4*R), v (x,t)) ≤ S)
    (x0 : PParabolic.Space n) (r a c : ℝ) (hac : a < c) (htime : Ioo a c ⊆ Ioo 0 T)
    (hball : PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r) ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall 0 (4*R)) :
    0 ≤ essSup (fun t => (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r))).toReal⁻¹ *
      ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r), v (x,t)) (volume.restrict (Ioo a c)) ∧
    essSup (fun t => (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r))).toReal⁻¹ *
      ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r), v (x,t)) (volume.restrict (Ioo a c)) ≤
      (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r))).toReal⁻¹ * S := by
  let D := PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (4*R)
  let B := PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r)
  have hD : MeasurableSet D := (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall 0 (4*R)).measurableSet
  have hB : MeasurableSet B := (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 (2*r)).measurableSet
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr ((PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall 0 (4*R)).measure_lt_top.ne)
  have hne : volume.restrict (Ioo a c) ≠ 0 := by
    apply mt Measure.restrict_eq_zero.mp
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hac)).ne'
  let : NeZero (volume.restrict (Ioo a c)) := ⟨hne⟩
  obtain ⟨M,hM⟩ := hbound
  have hi (t : ℝ) (ht : t ∈ Ioo 0 T) : IntegrableOn (fun x => v (x,t)) D := by
    have hc : ContinuousOn (fun x => v (x,t)) D := hcont.comp
      (continuousOn_id.prodMk continuousOn_const) (fun _ hx => ⟨hx,ht⟩)
    have hb : ∀ᵐ x ∂volume.restrict D, ‖v (x,t)‖ ≤ M := by
      filter_upwards [ae_restrict_mem hD] with x hx
      rw [Real.norm_of_nonneg (hzero (x,t) ⟨hx,ht⟩)]
      exact hM (x,t) ⟨hx,ht⟩
    exact (MemLp.of_bound (p := 1) (hc.aestronglyMeasurable hD) M hb).integrable (by norm_num)
  have hnonneg (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ∀ᵐ x ∂volume.restrict D, 0 ≤ v (x,t) := by
    filter_upwards [ae_restrict_mem hD] with x hx
    exact hzero (x,t) ⟨hx,ht⟩
  have hupper : ∀ᵐ t ∂volume.restrict (Ioo a c),
      (volume B).toReal⁻¹ * (∫ x in B, v (x,t)) ≤ (volume B).toReal⁻¹ * S := by
    filter_upwards [hmass.filter_mono (ae_mono (Measure.restrict_mono htime le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with t ht htm
    have hm := setIntegral_mono_set (hi t (htime htm)) (hnonneg t (htime htm))
      (Filter.Eventually.of_forall hball)
    exact mul_le_mul_of_nonneg_left (hm.trans ht) (inv_nonneg.mpr ENNReal.toReal_nonneg)
  have hlower : ∀ᵐ t ∂volume.restrict (Ioo a c),
      0 ≤ (volume B).toReal⁻¹ * (∫ x in B, v (x,t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    apply mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hB] with x hx
    exact hzero (x,t) ⟨hball hx,htime ht⟩
  have hbavg : IsBoundedUnder (· ≤ ·) (ae (volume.restrict (Ioo a c)))
      (fun t => (volume B).toReal⁻¹ * (∫ x in B, v (x,t))) := ⟨_,hupper⟩
  obtain ⟨t,ht0,htle⟩ := (hlower.and (ae_le_essSup hbavg)).exists
  exact ⟨ht0.trans htle,essSup_le_of_ae_le _ hupper (isCoboundedUnder_le_of_eventually_le _ hlower)⟩
/-- A genuine pointwise bound makes the local maximal average finite. -/
private theorem bounded_maximal_average (n : ℕ) (x0 : PParabolic.Space n) (r a c M : ℝ) (hr : 0 < r)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hbound : ∀ t ∈ Ioo a c, ∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r, v (x,t) ≤ M) :
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.maximalAverage x0 r a c v ≠ ⊤ := by
  have hp := PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos x0 hr
  have hvol0 := (ENNReal.toReal_pos_iff.mp hp).1.ne'
  have hvoltop := (ENNReal.toReal_pos_iff.mp hp).2.ne
  have hb : ∀ᵐ t ∂volume.restrict (Ioo a c),
      PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.spatialAverage x0 r v t ≤ ENNReal.ofReal M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    unfold PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.spatialAverage
    calc
      _ ≤ (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r))⁻¹ *
          ∫⁻ _ in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r, ENNReal.ofReal M := by
        apply mul_le_mul_of_nonneg_left _ zero_le
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 r).measurableSet] with x hx
        exact ENNReal.ofReal_le_ofReal (hbound t ht x hx)
      _ = ENNReal.ofReal M := by
        rw [lintegral_const, Measure.restrict_apply_univ, mul_comm (ENNReal.ofReal M),
          ENNReal.inv_mul_cancel_left hvol0 hvoltop]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (essSup_le_of_ae_le _ hb)
end Wiener.Necessity




namespace Wiener.Necessity
theorem _root_.PParabolic.Regularity.Internal.Necessity.homogeneous_interior_mass_smoothing
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (R T S : ℝ), 0 < R → 0 < T → 0 < S →
      ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p
        (PParabolic.FunctionSpaces.quantitativePhysicalBall 0 (4*R)) 0 T v G →
      ContinuousOn v (PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall 0 (4*R)) 0 T) →
      (∀ y ∈ PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall 0 (4*R)) 0 T,
        0 ≤ v y) →
      (∃ M : ℝ, ∀ y ∈ PParabolic.spaceTimeCylinder
        (PParabolic.FunctionSpaces.quantitativePhysicalBall 0 (4*R)) 0 T, v y ≤ M) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (4*R), v (x,t)) ≤ S) →
      T*S^(p.val-2) ≤ c*R^(n*(p.val-2)+p.val) →
      ∀ t ∈ Ioo 0 T,
      let lambda := (n : ℝ)*(p.val-2)+p.val
      let r := (t*S^(p.val-2))^(1/lambda)
      0 < r ∧ r < R/8 ∧
      (∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (3*R),
        PParabolic.FunctionSpaces.quantitativePhysicalBall x (2*r) ⊆
          PParabolic.FunctionSpaces.quantitativePhysicalBall 0 (4*R)) ∧
      (r^p.val/t)^(1/(p.val-2)) = t^(-(n:ℝ)/lambda)*S^(p.val/lambda) ∧
      t*r^(-p.val)*(S*r^(-(n:ℝ)))^(p.val-1) =
        t^(-(n:ℝ)/lambda)*S^(p.val/lambda) ∧
      ∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (3*R),
        v (x,t) ≤ C*t^(-(n:ℝ)/lambda)*S^(p.val/lambda) := by
  obtain ⟨C0,hC0,hupper⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.exists_literal_upper_constant n hn p hp
  let V0 := (volume (PParabolic.euclideanBall (n := n) 1)).toReal
  have hV0 : 0 < V0 := by
    simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos (0 : PParabolic.Space n) (by norm_num : (0:ℝ)<1)
  let C := 2*C0*(1+V0^(-(p.val-1)))
  have hC : 0 < C := mul_pos (mul_pos (by norm_num) hC0)
    (add_pos_of_pos_of_nonneg (by norm_num) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  refine ⟨(16 : ℝ)^(-((n:ℝ)*(p.val-2)+p.val)),C,
    Real.rpow_pos_of_pos (by norm_num) _,hC,?_⟩
  intro R T S hR hT hS v G H hcont hnonneg hbounded hmass hsmall t ht
  dsimp only
  obtain ⟨hr,hmargin,hfirst,hsecond⟩ := PParabolic.Regularity.Internal.Necessity.optimized_mass_radius n p hp R T S hR hT hS hsmall t ht
  refine ⟨hr,hmargin,?_,hfirst,hsecond,?_⟩
  · intro x hx
    exact PParabolic.Regularity.Internal.Necessity.mass_smoothing_ball_containment n R _ hR hmargin x hx
  · intro x hx
    let lambda := (n : ℝ)*(p.val-2)+p.val
    let r := (t*S^(p.val-2))^(1/lambda)
    have hrpos : 0 < r := hr
    let tau := t + min t (T-t)/2
    have hmint : 0 < min t (T-t) := lt_min ht.1 (sub_pos.mpr ht.2)
    have httau : t < tau := by dsimp [tau]; linarith
    have htauT : tau ≤ T := by
      have hh := min_le_right t (T-t)
      dsimp [tau]
      linarith
    have htau2 : tau < 2*t := by
      have hh := min_le_left t (T-t)
      dsimp [tau]
      linarith [ht.1]
    have hball : PParabolic.FunctionSpaces.quantitativePhysicalBall x (2*r) ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall 0 (4*R) :=
      PParabolic.Regularity.Internal.Necessity.mass_smoothing_ball_containment n R r hR hmargin x hx
    have hcont' : ContinuousOn v (PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x (2*r)) 0 T) :=
      hcont.mono (fun y hy => ⟨hball hy.1,hy.2⟩)
    have hnonneg' : ∀ y ∈ PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x (2*r)) 0 T, 0 ≤ v y :=
      fun y hy => hnonneg y ⟨hball hy.1,hy.2⟩
    obtain ⟨M,hM⟩ := hbounded
    have hA := Wiener.Necessity.bounded_maximal_average n x (2*r) 0 tau M (by linarith) v
      (fun s hs y hy => hM (y,s) ⟨hball hy, hs.1, hs.2.trans_le htauT⟩)
    have hpt : (x,t) ∈ PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x r) (0+tau/2) (0+tau) := by
      refine ⟨?_,?_,?_⟩
      · change PParabolic.spatialLength (x-x) < r
        have hz : PParabolic.spatialLength (0 : PParabolic.Space n) = 0 := by simp [PParabolic.Analysis.spatialLength_eq_norm]
        rw [sub_self,hz]
        exact hr
      · linarith
      · simpa using httau
    have hup := hupper x 0 r T hr hT v G (by simpa only [zero_add] using (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.restrict (h := H) hball (le_refl 0) (le_refl T)))
      (by simpa only [zero_add] using hcont') (by simpa only [zero_add] using hnonneg')
      tau (ht.1.trans httau) htauT (by simpa only [zero_add] using hA) (x,t) hpt
    have hav := Wiener.Necessity.restricted_mass_average n R T S v hcont hnonneg ⟨M,hM⟩ hmass
      x r 0 tau (ht.1.trans httau) (fun s hs => ⟨hs.1,hs.2.trans_le htauT⟩) hball
    have hvol : (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x (2*r))).toReal⁻¹ ≤ V0⁻¹*r^(-(n:ℝ)) := by
      have he : V0⁻¹*r^(-(n:ℝ)) = (r^n*V0)⁻¹ := by
        rw [Real.rpow_neg hrpos.le, Real.rpow_natCast]
        simp only [mul_inv_rev]
      rw [he, PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal x (by linarith : 0 < 2*r)]
      apply (inv_le_inv₀ (mul_pos (pow_pos (by linarith : 0 < 2*r) n) hV0)
        (mul_pos (pow_pos hrpos n) hV0)).mpr
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hrpos.le (by linarith) n) hV0.le
    have hav' : essSup (fun s => (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x (2*r))).toReal⁻¹ *
        ∫ y in PParabolic.FunctionSpaces.quantitativePhysicalBall x (2*r), v (y,s)) (volume.restrict (Ioo 0 tau)) ≤
        V0⁻¹*(S*r^(-(n:ℝ))) := by
      calc
        _ ≤ _ := hav.2
        _ ≤ (V0⁻¹*r^(-(n:ℝ)))*S := mul_le_mul_of_nonneg_right hvol hS.le
        _ = _ := by ring
    have hfirstbound : (r^p.val/tau)^(1/(p.val-2)) ≤ t^(-(n:ℝ)/lambda)*S^(p.val/lambda) := by
      rw [← hfirst]
      apply Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hrpos.le _) (ht.1.trans httau).le) _ (by positivity)
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hrpos.le _) ht.1 httau.le
    have hsecondbound : (C0*tau/r^p.val) *
        (essSup (fun s => (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x (2*r))).toReal⁻¹ *
          ∫ y in PParabolic.FunctionSpaces.quantitativePhysicalBall x (2*r), v (y,s)) (volume.restrict (Ioo 0 tau)))^(p.val-1) ≤
        2*C0*V0^(-(p.val-1))*(t^(-(n:ℝ)/lambda)*S^(p.val/lambda)) := by
      have havpow := Real.rpow_le_rpow hav.1 hav' (by linarith : 0 ≤ p.val-1)
      have hcoef : C0*tau/r^p.val ≤ C0*(2*t)/r^p.val :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htau2.le hC0.le) (Real.rpow_nonneg hrpos.le _)
      have hVpow : (V0⁻¹)^(p.val-1) = V0^(-(p.val-1)) := by
        rw [Real.inv_rpow hV0.le, Real.rpow_neg hV0.le]
      calc
        _ ≤ (C0*tau/r^p.val)*(V0⁻¹*(S*r^(-(n:ℝ))))^(p.val-1) :=
          mul_le_mul_of_nonneg_left havpow (div_nonneg (mul_nonneg hC0.le (ht.1.trans httau).le) (Real.rpow_nonneg hrpos.le _))
        _ ≤ (C0*(2*t)/r^p.val)*(V0⁻¹*(S*r^(-(n:ℝ))))^(p.val-1) :=
          mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (by positivity) _)
        _ = 2*C0*V0^(-(p.val-1))*(t*r^(-p.val)*(S*r^(-(n:ℝ)))^(p.val-1)) := by
          rw [Real.mul_rpow (inv_nonneg.mpr hV0.le) (by positivity), hVpow,
            Real.rpow_neg hrpos.le p.val]
          ring
        _ = _ := by rw [hsecond]
    have htarget : 0 ≤ t^(-(n:ℝ)/lambda)*S^(p.val/lambda) :=
      mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg hS.le _)
    have hcombine := add_le_add (mul_le_mul_of_nonneg_left hfirstbound hC0.le) hsecondbound
    simp only [zero_add] at hup
    apply hup.trans
    apply hcombine.trans
    dsimp [C]
    nlinarith only [mul_nonneg hC0.le htarget]


end Wiener.Necessity
