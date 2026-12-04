/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Upper.Degenerate.Estimate
public import PParabolic.Equation.Scaling.Physical
import PParabolic.Equation.Weak.Affine.AddConstant
import PParabolic.Equation.Weak.Basic.Restriction
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Physical
end Wiener.LocalEnergy.Upper.Physical
namespace Wiener.LocalEnergy.Upper.Physical.Degenerate
end Wiener.LocalEnergy.Upper.Physical.Degenerate

/-! A physical local upper bound for bounded weak subsolutions, obtained from
the normalized L¹ estimate and affine transport identities.
No temporal continuity is imposed on the original weak subsolution. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Upper.Physical.Degenerate

private theorem real_bounds {X : Type*} [MeasurableSpace X] {mu : Measure X}
    {f : X → ℝ} {M : ℝ} (hmu : mu ≠ 0)
    (hlo : ∀ᵐ x ∂mu, 0 ≤ f x) (hhi : ∀ᵐ x ∂mu, f x ≤ M) :
    0 ≤ essSup f mu ∧ essSup f mu ≤ M ∧ ∀ᵐ x ∂mu, f x ≤ essSup f mu := by
  have : NeZero mu := ⟨hmu⟩
  have hs : ∀ᵐ x ∂mu, f x ≤ essSup f mu :=
    ae_le_essSup (isBoundedUnder_of_eventually_le hhi)
  obtain ⟨x, hx0, hxs⟩ := (hlo.and hs).exists
  exact ⟨hx0.trans hxs, essSup_le_of_ae_le M hhi
    (isCoboundedUnder_le_of_eventually_le (ae mu) hlo), hs⟩

private theorem bounded_average {X : Type*} [MeasurableSpace X]
    {mu : Measure X} {nu : Measure ℝ} [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    {f : X × ℝ → ℝ} {M : ℝ} (hV : 0 < (mu univ).toReal)
    (hm : AEStronglyMeasurable f (mu.prod nu))
    (hr : ∀ᵐ z ∂mu.prod nu, 0 ≤ f z ∧ f z ≤ M) :
    (∀ᵐ t ∂nu, Integrable (fun x => f (x,t)) mu) ∧
    AEStronglyMeasurable (fun t => (mu univ).toReal⁻¹ * ∫ x, f (x,t) ∂mu) nu ∧
    ∀ᵐ t ∂nu,
      0 ≤ (mu univ).toReal⁻¹ * (∫ x, f (x,t) ∂mu) ∧
      (mu univ).toReal⁻¹ * (∫ x, f (x,t) ∂mu) ≤ M := by
  have hi : Integrable f (mu.prod nu) := Integrable.of_bound hm |M| (hr.mono fun z hz => by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨(neg_nonpos.mpr (abs_nonneg M)).trans hz.1,
      hz.2.trans (le_abs_self M)⟩)
  have hs : ∀ᵐ t ∂nu, ∀ᵐ x ∂mu, 0 ≤ f (x,t) ∧ f (x,t) ≤ M :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hr
  refine ⟨hi.prod_left_ae, hi.integral_prod_right.aestronglyMeasurable.const_mul _, ?_⟩
  filter_upwards [hi.prod_left_ae, hs] with t hit hrt
  refine ⟨mul_nonneg (inv_nonneg.mpr hV.le)
    (integral_nonneg_of_ae (hrt.mono fun _ hx => hx.1)), ?_⟩
  have hhi := integral_mono_ae hit (integrable_const M) (hrt.mono fun _ hx => hx.2)
  rw [integral_const, smul_eq_mul] at hhi
  exact (inv_mul_le_iff₀ hV).mpr hhi

private theorem one_add_power {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) :
    (1+a)^q ≤ 2^q*(a^q+1) := by
  have hm : 1+a ≤ 2*max 1 a := by
    have h1 := le_max_left (1:ℝ) a
    have h2 := le_max_right (1:ℝ) a
    linarith only [h1,h2]
  calc
    (1+a)^q ≤ (2*max 1 a)^q := Real.rpow_le_rpow (by linarith only [ha]) hm hq
    _ = 2^q*max 1 (a^q) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2)
        (le_trans zero_le_one (le_max_left _ _)),
        Real.rpow_max zero_le_one ha hq, Real.one_rpow]
    _ ≤ 2^q*(a^q+1) := mul_le_mul_of_nonneg_left
      (max_le (by linarith only [Real.rpow_nonneg ha q]) (by linarith))
      (Real.rpow_nonneg (by norm_num) _)
private theorem ball_volume_pos {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) :
    0 < (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)).toReal := by
  have h0 := (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 R).measure_pos volume
    ⟨x0, by simpa only [PParabolic.FunctionSpaces.quantitativePhysicalBall, Set.mem_ofPred_eq, sub_self,
      PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec, WithLp.toLp_zero, norm_zero] using hR⟩
  exact ENNReal.toReal_pos h0.ne'
    (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall x0 R).measure_lt_top.ne

private theorem time_ne_zero {a b : ℝ} (hab : a < b) :
    volume.restrict (Ioo a b) ≠ (0 : Measure ℝ) := by
  intro hz
  have ht := Measure.restrict_eq_zero.mp hz
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at ht
  exact (sub_pos.mpr hab).not_ge ht

private theorem cylinder_ne_zero {n : ℕ} (x0 : PParabolic.Space n) {R a b : ℝ}
    (hR : 0 < R) (hab : a < b) :
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) a b ≠ 0 := by
  intro hz
  have hv := congrArg (fun mu : Measure (PParabolic.Space n × ℝ) => mu univ) hz
  have hb := (ball_volume_pos x0 hR).ne'
  simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
    Real.volume_Ioo, Measure.coe_zero, Pi.zero_apply, mul_eq_zero, ENNReal.ofReal_eq_zero] at hv
  rcases hv with hv | hv
  · exact hb (by rw [hv, ENNReal.toReal_zero])
  · exact (sub_pos.mpr hab).not_ge hv

/-- For a nonnegative bounded weak subsolution on a physical cylinder, the
estimate uses a constant chosen before the physical parameters and solution.
It gives finite spatial integrals and real essential suprema even when the
subsolution has downward time jumps. No transformed equation, moment bound, or
mass bound is assumed. -/
theorem _root_.PParabolic.IsWeakSubsolution.localUpperBound_degenerate (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x0 : PParabolic.Space n) (t0 R T tau : ℝ),
        0 < R → 0 < tau → tau ≤ T →
        ∀ (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R))
          t0 (t0+T) u g →
        ∀ M : ℝ,
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R))
            t0 (t0+T), 0 ≤ u z ∧ u z ≤ M) →
        essSup u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)
          (t0+tau/2) (t0+tau)) ≤
          C * (R^p.val/tau)^(1/(p.val-2)) +
          C * tau / R^p.val *
            (essSup (fun t =>
              (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R))).toReal⁻¹ *
                ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R), u (x,t))
              (volume.restrict (Ioo t0 (t0+tau))))^(p.val-1) := by
  obtain ⟨C0, hC0, hunit⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.exists_l1_upper_constant n hn p hp
  let C := C0 * 2^(p.val-1)
  have hC : 0 < C := mul_pos hC0 (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨C, hC, ?_⟩
  intro x0 t0 R T tau hR htau htauT u g H M hrange
  let D := PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R)
  let mu : Measure (PParabolic.Space n) := volume.restrict D
  let nu : Measure ℝ := volume.restrict (Ioo t0 (t0+tau))
  let K := PParabolic.Equation.Internal.LocalEnergy.Scaling.degenerateAmplitude p.val R tau
  have hK : 0 < K := PParabolic.Equation.Internal.LocalEnergy.Scaling.degenerateAmplitude_pos hR htau
  have htime : Ioo t0 (t0+tau) ⊆ Ioo t0 (t0+T) :=
    Ioo_subset_Ioo le_rfl (add_le_add_right htauT t0)
  have Htau := (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.restrict (h := H) (Subset.refl D) le_rfl (add_le_add_right htauT t0))
  have hr : ∀ᵐ z ∂mu.prod nu, 0 ≤ u z ∧ u z ≤ M :=
    ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (Subset.refl D) htime) hrange
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall x0 (2*R)).measure_lt_top.ne
  let : IsFiniteMeasure nu := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hV : 0 < (mu univ).toReal := by
    simpa only [mu, D, Measure.restrict_apply_univ] using
      Wiener.LocalEnergy.Upper.Physical.Degenerate.ball_volume_pos x0 (mul_pos (by norm_num : (0:ℝ)<2) hR)
  have havg := Wiener.LocalEnergy.Upper.Physical.Degenerate.bounded_average hV Htau.value_aestronglyMeasurable hr
  let av := fun t => (volume D).toReal⁻¹ * ∫ x in D, u (x,t)
  have havrange : ∀ᵐ t ∂nu, 0 ≤ av t ∧ av t ≤ M := by
    simpa only [mu, Measure.restrict_apply_univ] using havg.2.2
  have hnu : nu ≠ 0 := Wiener.LocalEnergy.Upper.Physical.Degenerate.time_ne_zero (lt_add_of_pos_right t0 htau)
  have hA := Wiener.LocalEnergy.Upper.Physical.Degenerate.real_bounds hnu (havrange.mono fun _ hx => hx.1)
    (havrange.mono fun _ hx => hx.2)
  let A := essSup av nu
  have hA0 : 0 ≤ A := hA.1
  let w := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R tau K u
  let G := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R tau K g
  have Hw : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p (PParabolic.euclideanBall 2) 0 1 w G :=
    PParabolic.Equation.Internal.LocalEnergy.Scaling.degenerate_normalization hp x0 t0 hR htau Htau
  have htransport := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff x0 t0 hR htau D
    (Ioo t0 (t0+tau)) (fun z => 0 ≤ u z ∧ u z ≤ M)).mpr hr
  have hw : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1,
      0 ≤ w z ∧ w z ≤ K⁻¹*M := by
    have hgeom : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D = PParabolic.euclideanBall 2 := by
      simpa only [D, mul_comm R 2] using PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR 2
    have htgeom : PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 tau ⁻¹' Ioo t0 (t0+tau) = Ioo 0 1 := by
      simpa only [mul_zero, add_zero, mul_one] using
        PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo t0 htau 0 1
    rw [hgeom, htgeom] at htransport
    exact htransport.mono fun z hz =>
      ⟨mul_nonneg (inv_pos.mpr hK).le hz.1,
        mul_le_mul_of_nonneg_left hz.2 (inv_pos.mpr hK).le⟩
  let v := fun z => w z + 1
  have Hv := (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.add_const (h := Hw) 1)
  have hv : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1,
      1 ≤ v z ∧ v z ≤ K⁻¹*M+1 := hw.mono fun z hz =>
    ⟨le_add_of_nonneg_left hz.1, add_le_add hz.2 le_rfl⟩
  have hUv := (hunit v G Hv (K⁻¹*M+1) hv).2
  have hunitavg := PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.source_average_bounds Hv.toHasLocalEnergy hv
  have hvol : 0 < (volume (PParabolic.euclideanBall (n := n) 2)).toReal :=
    ENNReal.toReal_pos (PParabolic.Regularity.LocalEnergy.Moser.volume_euclideanBall_pos (by norm_num : (0:ℝ)<2)).ne'
      (PParabolic.Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top 2).ne
  let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) 2)) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top 2).ne
  let : NeZero (volume.restrict (Ioo (0:ℝ) 1)) := ⟨Wiener.LocalEnergy.Upper.Physical.Degenerate.time_ne_zero zero_lt_one⟩
  let : NeZero (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) 0) :=
    ⟨PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateMeasure_ne_zero le_rfl⟩
  have hav_identity : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) 1),
      PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.spatialAverage v s = 1+K⁻¹*av (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 tau s) := by
    filter_upwards [hunitavg.2.2.2] with s hs
    have hwint : Integrable (fun x => w (x,s)) (volume.restrict (PParabolic.euclideanBall 2)) := by
      have hi := hs.1.sub (integrable_const (1:ℝ))
      change Integrable (fun x => (w (x,s)+1)-1)
        (volume.restrict (PParabolic.euclideanBall 2)) at hi
      simpa only [add_sub_cancel_right] using hi
    have hav := PParabolic.Equation.Internal.LocalEnergy.Scaling.spatial_average_affine_mul x0 hR 2 K⁻¹
      (fun x => u (x, PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 tau s))
    rw [mul_comm R 2] at hav
    change (volume (PParabolic.euclideanBall (n := n) 2)).toReal⁻¹ *
      (∫ x in PParabolic.euclideanBall 2, w (x,s)+1) = _
    rw [integral_add hwint (integrable_const 1), integral_const, smul_eq_mul,
      mul_add, mul_one, Measure.real, Measure.restrict_apply_univ, inv_mul_cancel₀ hvol.ne']
    change (volume (PParabolic.euclideanBall (n := n) 2)).toReal⁻¹ *
      (∫ x in PParabolic.euclideanBall 2, K⁻¹*u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x,
        PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 tau s)) + 1 = _
    rw [hav]
    ring
  have htgeom : PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 tau ⁻¹' Ioo t0 (t0+tau) = Ioo 0 1 := by
    simpa only [mul_zero, add_zero, mul_one] using
      PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo t0 htau 0 1
  have htime_sup : essSup (fun s => K⁻¹*av (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 tau s))
      (volume.restrict (Ioo (0:ℝ) 1)) = K⁻¹*A := by
    have hh := PParabolic.Equation.Internal.LocalEnergy.Scaling.essSup_affineTime_mul t0 htau (inv_pos.mpr hK)
      (Ioo t0 (t0+tau)) av hnu (havrange.mono fun _ hx => hx.1)
      ⟨M, havrange.mono fun _ hx => hx.2⟩
    rw [htgeom] at hh
    exact hh
  have havbound := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineTime_iff t0 htau (Ioo t0 (t0+tau))
    (fun t => av t ≤ M)).mpr (havrange.mono fun _ hx => hx.2)
  rw [htgeom] at havbound
  have hphysavg : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) 1),
      K⁻¹*av (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 tau s) ≤ K⁻¹*A := by
    rw [← htime_sup]
    exact ae_le_essSup (isBoundedUnder_of_eventually_le
      (havbound.mono fun _ hs => mul_le_mul_of_nonneg_left hs (inv_pos.mpr hK).le))
  have hmax : PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v ≤ 1+K⁻¹*A := by
    apply essSup_le_of_ae_le _ _
      (isCoboundedUnder_le_of_eventually_le _
        (hunitavg.2.2.2.mono fun _ hs => by
          have hlow := integral_mono_ae (integrable_const (1:ℝ)) hs.1
            (hs.2.1.mono fun _ hx => hx.1)
          rw [integral_const, smul_eq_mul, mul_one] at hlow
          change 1 ≤ (volume (PParabolic.euclideanBall (n := n) 2)).toReal⁻¹ * _
          exact (le_inv_mul_iff₀ hvol).mpr (by simpa only [mul_one, Measure.real, Measure.restrict_apply_univ, v] using hlow)))
    filter_upwards [hav_identity, hphysavg] with s hs ht
    rw [hs]
    exact add_le_add le_rfl ht
  have hV0 : 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v := zero_le_one.trans hunitavg.2.1
  have hwb : essSup w (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure 0) ≤
      C0*(1+K⁻¹*A)^(p.val-1) := by
    have hwsub : ∀ᵐ z ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) 0,
        0 ≤ w z ∧ w z ≤ K⁻¹*M := ae_mono (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.degenerateMeasure_le_source (by norm_num : (0:ℝ)≤1)) hw
    have hvsub : ∀ᵐ z ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) 0,
        1 ≤ v z ∧ v z ≤ K⁻¹*M+1 := ae_mono (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.degenerateMeasure_le_source (by norm_num : (0:ℝ)≤1)) hv
    exact (essSup_mono_ae (ae_of_all _ fun z => le_add_of_nonneg_right zero_le_one)
      (isCoboundedUnder_le_of_eventually_le _ (hwsub.mono fun _ hx => hx.1))
      (isBoundedUnder_of_eventually_le (hvsub.mono fun _ hx => hx.2))).trans
      (hUv.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hV0 hmax (sub_pos.mpr p.one_lt).le) hC0.le))
  have hrsub : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)
      (t0+tau/2) (t0+tau) ≤ mu.prod nu := by
    apply PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
    · intro x hx
      exact hx.trans_le (le_mul_of_one_le_left hR.le (by norm_num : (1:ℝ)≤2))
    · apply Ioo_subset_Ioo _ le_rfl
      linarith only [htau]
  have hrecv : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)
      (t0+tau/2) (t0+tau), 0 ≤ u z ∧ u z ≤ M := ae_mono hrsub hr
  have hscl := PParabolic.Equation.Internal.LocalEnergy.Scaling.essSup_affineSpaceTime_mul x0 t0 hR htau (inv_pos.mpr hK)
    (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*1)) (Ioo (t0+tau*(1/2)) (t0+tau*1)) u
    (by simpa only [mul_one, mul_one_div, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using
      Wiener.LocalEnergy.Upper.Physical.Degenerate.cylinder_ne_zero x0 hR (by linarith only [htau] : t0+tau/2 < t0+tau))
    (by simpa only [mul_one, mul_one_div, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hrecv.mono fun _ hx => hx.1)
    ⟨M, by simpa only [mul_one, mul_one_div, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hrecv.mono fun _ hx => hx.2⟩
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR,
    PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo t0 htau] at hscl
  simp only [mul_one, mul_one_div] at hscl
  have hsup : essSup w (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure 0) =
      K⁻¹ * essSup u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)
        (t0+tau/2) (t0+tau)) := by
    norm_num only [PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure, add_zero, sub_zero]
    exact hscl
  rw [hsup] at hwb
  have hsep := Wiener.LocalEnergy.Upper.Physical.Degenerate.one_add_power (mul_nonneg (inv_pos.mpr hK).le hA0)
    (sub_pos.mpr p.one_lt).le
  have hraw : essSup u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)
      (t0+tau/2) (t0+tau)) ≤ K*C*((K⁻¹*A)^(p.val-1)+1) := by
    have hh := hwb.trans (mul_le_mul_of_nonneg_left hsep hC0.le)
    have hh' := (inv_mul_le_iff₀ hK).mp hh
    simpa only [C, mul_assoc] using hh'
  have hcoeff : K * (K⁻¹*A)^(p.val-1) = tau/R^p.val*A^(p.val-1) := by
    rw [Real.mul_rpow (inv_pos.mpr hK).le hA0, Real.inv_rpow hK.le]
    have hkpow : K * (K^(p.val-1))⁻¹ = K^(2-p.val) := by
      rw [← Real.rpow_neg hK.le]
      calc
        K * K^(-(p.val-1)) = K^((1:ℝ)+(-(p.val-1))) := by
          rw [Real.rpow_add hK, Real.rpow_one]
        _ = K^(2-p.val) := by congr 1; ring
    rw [← mul_assoc, hkpow, PParabolic.Equation.Internal.LocalEnergy.Scaling.degenerate_upper_coefficient hp hR htau]
  calc
    _ ≤ K*C*((K⁻¹*A)^(p.val-1)+1) := hraw
    _ = C*K+C*tau/R^p.val*A^(p.val-1) := by
      calc
        _ = C*K + C*(K*(K⁻¹*A)^(p.val-1)) := by ring
        _ = _ := by rw [hcoeff]; ring
    _ = _ := rfl

end Wiener.LocalEnergy.Upper.Physical.Degenerate
