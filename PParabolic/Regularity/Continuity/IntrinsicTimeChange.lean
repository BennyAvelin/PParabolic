/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.IntrinsicAffineEnergyTransport
public import PParabolic.Regularity.Continuity.StrictBandEnergy.StructuralFirst
public import PParabolic.Equation.Scaling.Definitions
import PParabolic.Regularity.Continuity.ReceiverClock
import PParabolic.Regularity.Continuity.ReceiverTransportEnergy
import PParabolic.Regularity.Continuity.ZeroSetPoincareOnCube
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity


public section
noncomputable section

open Set MeasureTheory
open Wiener.LocalEnergy
open scoped ENNReal

namespace Wiener.Resolutivity.Regularity

private theorem dr6_affine_preimage_cube {n : ℕ} (y : PParabolic.Space n)
    (r q : ℝ) (hr : 0 < r) :
    PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' {x : PParabolic.Space n | ∀ i, |x i-y i| < q*r} =
      {x : PParabolic.Space n | ∀ i, |x i| < q} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · intro hx i
    have hterm : (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x) i-y i = r*x i := by
      simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
    have hmul : r*|x i| < r*q := by
      have h := hx i
      rw [hterm, abs_mul, abs_of_pos hr] at h
      simpa [mul_comm] using h
    by_contra hnot
    have hqle : q ≤ |x i| := le_of_not_gt hnot
    have hreverse : r*q ≤ r*|x i| := mul_le_mul_of_nonneg_left hqle hr.le
    exact (not_le_of_gt hmul) hreverse
  · intro hx i
    have hmul : r*|x i| < r*q := mul_lt_mul_of_pos_left (hx i) hr
    have hterm : (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x) i-y i = r*x i := by
      simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
    rw [hterm, abs_mul, abs_of_pos hr]
    simpa [mul_comm] using hmul

private theorem dr6_fraction_to_real {n : ℕ} (beta L0 : ℝ)
    (hbeta : 0 ≤ beta) (w : PParabolic.Space n × ℝ → ℝ) (t : ℝ)
    (h : ENNReal.ofReal beta * volume {x : PParabolic.Space n | ∀ i, |x i| < 4} ≤
      volume {x | x ∈ {x : PParabolic.Space n | ∀ i, |x i| < 4} ∧ L0 < w (x,t)}) :
    beta*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
      (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal := by
  let K4 : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| < 4}
  let E : Set (PParabolic.Space n) := {x | x ∈ K4 ∧ L0 < w (x,t)}
  have hK4neTop : volume K4 ≠ ⊤ := by
    intro htop
    have hcube := PParabolic.Regularity.Internal.dr6_1_cube_volume (n := n) (a := 4) (by norm_num)
    simp [K4, htop] at hcube
    have hpos : 0 < (2*4:ℝ)^n := pow_pos (by norm_num) _
    linarith
  have hEneTop : volume E ≠ ⊤ :=
    measure_ne_top_of_subset (by
      intro x hx
      exact hx.1) hK4neTop
  have hreal := ENNReal.toReal_mono hEneTop h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hbeta] at hreal
  exact hreal

-- Restated from PParabolic/Regularity/Degenerate/LogarithmicBandsReceiver.lean:
-- a smooth one-dimensional clock preserves spacetime null sets.
private theorem dr6_volume_image_differentiable_null (q q' : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (q' t) t) (hinj : Function.Injective q)
    {A : Set ℝ} (hA : volume A=0) : volume (q '' A)=0 := by
  let B := toMeasurable volume A
  have hB : MeasurableSet B := measurableSet_toMeasurable volume A
  have hB0 : volume B=0 := (measure_toMeasurable A).trans hA
  have hi := lintegral_image_eq_lintegral_abs_deriv_mul hB
    (fun t _ => (hq t).hasDerivWithinAt) hinj.injOn (fun _ => (1:ℝ≥0∞))
  have hrestrict : volume.restrict B=0 := Measure.restrict_eq_zero.mpr hB0
  simp only [lintegral_const,Measure.restrict_apply_univ,one_mul,hrestrict,
    lintegral_zero_measure] at hi
  exact measure_mono_null (image_mono (subset_toMeasurable volume A)) hi

private theorem dr6_volume_spacetime_clock_image_null {n : ℕ} (q q' : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (q' t) t) (hinj : Function.Injective q)
    {A : Set (PParabolic.Space n × ℝ)} (hA : volume A=0) :
    volume ((fun z : PParabolic.Space n × ℝ => (z.1,q z.2)) '' A)=0 := by
  let B := toMeasurable volume A
  let F := fun z : PParabolic.Space n × ℝ => (z.1,q z.2)
  have hB : MeasurableSet B := measurableSet_toMeasurable volume A
  have hB0 : volume B=0 := (measure_toMeasurable A).trans hA
  have hcont : Continuous q := continuous_iff_continuousAt.mpr (fun t => (hq t).continuousAt)
  have hF : MeasurableEmbedding F := by
    change MeasurableEmbedding (Prod.map id q)
    exact MeasurableEmbedding.id.prodMap (hcont.measurableEmbedding hinj)
  have hFB : MeasurableSet (F '' B) := hF.measurableSet_image.mpr hB
  have hBae : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), ∀ᵐ t ∂(volume : Measure ℝ),
      (x,t) ∉ B := by
    have hb : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)), z ∉ B :=
      measure_eq_zero_iff_ae_notMem.mp hB0
    rw [Measure.volume_eq_prod] at hb
    exact Measure.ae_ae_of_ae_prod (p := fun z => z ∉ B) hb
  have hFB0 : volume (F '' B)=0 := by
    rw [Measure.volume_eq_prod,Measure.prod_apply hFB]
    have hzero : (fun x : PParabolic.Space n => volume (Prod.mk x ⁻¹' (F '' B))) =ᵐ[volume]
        fun _ => (0:ℝ≥0∞) := by
      filter_upwards [hBae] with x hx
      have hs : Prod.mk x ⁻¹' (F '' B)=q '' (Prod.mk x ⁻¹' B) := by
        ext t
        constructor
        · rintro ⟨z,hz,heq⟩
          have hfst : z.1=x := congrArg Prod.fst heq
          have hsnd : q z.2=t := congrArg Prod.snd heq
          have hz' : (z.1,z.2) ∈ B := hz
          rw [hfst] at hz'
          exact ⟨z.2,hz',hsnd⟩
        · rintro ⟨s,hs,hst⟩
          exact ⟨(x,s),hs,Prod.ext rfl hst⟩
      rw [hs]
      exact dr6_volume_image_differentiable_null q q' hq hinj
        (measure_eq_zero_iff_ae_notMem.mpr hx)
    rw [lintegral_congr_ae hzero,lintegral_zero]
  exact measure_mono_null (image_mono (subset_toMeasurable volume A)) hFB0

private theorem dr6_ae_clock_forward {n : ℕ} (D : Set (PParabolic.Space n)) (hD : MeasurableSet D)
    (q q' : ℝ → ℝ) (hq : ∀ t, HasDerivAt q (q' t) t) (hmono : StrictMono q)
    (a b : ℝ) (P : PParabolic.Space n × ℝ → Prop)
    (hP : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b), P (z.1,q z.2)) :
    ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo (q a) (q b)), P z := by
  let E := {z : PParabolic.Space n × ℝ | z ∈ D ×ˢ Ioo a b ∧ ¬ P (z.1,q z.2)}
  have hE0 : volume E=0 := by
    have h := (ae_restrict_iff' (hD.prod measurableSet_Ioo)).mp hP
    have hz := ae_iff.mp h
    have heq : E={z | ¬ (z ∈ D ×ˢ Ioo a b → P (z.1,q z.2))} := by
      ext z
      simp only [E,mem_ofPred_eq,Classical.not_imp]
    rw [heq]
    exact hz
  have hImage0 := dr6_volume_spacetime_clock_image_null q q' hq hmono.injective hE0
  have hcont : Continuous q := continuous_iff_continuousAt.mpr (fun t => (hq t).continuousAt)
  have htime := hcont.image_Ioo_of_strictMono hmono (a := a) (b := b)
  apply (ae_restrict_iff' (hD.prod measurableSet_Ioo)).mpr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hImage0] with z hz hzD
  by_contra hnot
  obtain ⟨s,hs,hsz⟩ := (Set.ext_iff.mp htime z.2).mpr hzD.2
  apply hz
  exact ⟨(z.1,s),⟨⟨hzD.1,hs⟩,by simpa only [hsz] using hnot⟩,Prod.ext rfl hsz⟩

private theorem dr6_log_receiver_to_source {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 < p.val) (c : ℝ) (hc : 0 < c) (S : ℝ)
    (hSbig : 4*c*Real.log 2 ≤ S) (k : ℝ) (hk : 0 < k)
    (T0 : ℝ) (hT0 : T0=c*Real.exp (S/c))
    (mu0 eta M rho : ℝ) (hmu0 : mu0=(k/2)*Real.exp (-S/(c*(p.val-2))))
    (hetaMu : eta ≤ mu0) (hM : 0 < M) (hrho : 0 < rho)
    (y : PParabolic.Space n) (s : ℝ) (U : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSupersolution p U u)
    (tau : ℝ) (htau : 0 < tau)
    (hTauDef : tau=M^(2-p.val)*rho^p.val) (v : PParabolic.Space n × ℝ → ℝ)
    (hVdef : ∀ z, v z = PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s rho tau M u z)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hident : ∀ x sigma, w (x,sigma) =
      Real.exp (sigma/(c*(p.val-2)))*v (x,c*Real.exp (sigma/c)))
    (hrecv : ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i| < 2} ×ˢ Ioo (3*S/4) S), k/2 ≤ w z) :
    ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < 2*rho} ×ˢ
        Ioo (s+tau*(T0/2)) (s+tau*T0)), eta*M ≤ u z := by
  let K2 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 2}
  let Kphys2 : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < 2*rho}
  let q : ℝ → ℝ := fun sigma => c*Real.exp (sigma/c)
  let q' : ℝ → ℝ := fun sigma => Real.exp (sigma/c)
  have hq : ∀ sigma, HasDerivAt q (q' sigma) sigma := by
    intro sigma
    have hh := (Real.hasDerivAt_exp (sigma/c)).comp sigma
      (hasDerivAt_id sigma |>.div_const c)
    have hh' := hh.const_mul c
    have hderiv : c*(Real.exp (sigma/c)*(1/c)) = Real.exp (sigma/c) := by
      field_simp [hc.ne']
    rw [hderiv] at hh'
    simpa only [Function.comp_apply,id_eq,q,q'] using hh'
  have hqmono : StrictMono q := by
    intro a b hab
    dsimp [q]
    exact mul_lt_mul_of_pos_left (Real.exp_strictMono (div_lt_div_of_pos_right hab hc)) hc
  have hden : 0 < c*(p.val-2) := mul_pos hc (sub_pos.mpr hp)
  have hK2meas : MeasurableSet K2 := by
    have heq : K2 = ⋂ i : Fin n, {x : PParabolic.Space n | |x i| < 2} := by
      ext x
      simp [K2]
    rw [heq]
    exact (isOpen_iInter_of_finite (fun i =>
      isOpen_lt (continuous_apply i).abs continuous_const)).measurableSet
  have hP : ∀ᵐ z ∂volume.restrict (K2 ×ˢ Ioo (3*S/4) S),
      eta ≤ v (z.1,q z.2) := by
    filter_upwards [hrecv,ae_restrict_mem (hK2meas.prod measurableSet_Ioo)] with z hz hzmem
    have hsigma : 3*S/4 < z.2 ∧ z.2 < S := hzmem.2
    have hexp : Real.exp (-S/(c*(p.val-2))) ≤
        Real.exp (-z.2/(c*(p.val-2))) := by
      apply Real.exp_le_exp.mpr
      apply (div_le_div_iff_of_pos_right hden).2
      nlinarith [hsigma.2.le]
    have hcoef : 0 ≤ k/2 := by positivity
    have hscale : mu0 ≤ Real.exp (-z.2/(c*(p.val-2)))*(k/2) := by
      calc
        mu0 = (k/2)*Real.exp (-S/(c*(p.val-2))) := hmu0
        _ ≤ (k/2)*Real.exp (-z.2/(c*(p.val-2))) := mul_le_mul_of_nonneg_left hexp hcoef
        _ = Real.exp (-z.2/(c*(p.val-2)))*(k/2) := by ring
    have hmul := mul_le_mul_of_nonneg_left hz
      (Real.exp_nonneg (-z.2/(c*(p.val-2))))
    have hvalue : Real.exp (-z.2/(c*(p.val-2)))*(k/2) ≤
        v (z.1,q z.2) := by
      calc
        _ ≤ Real.exp (-z.2/(c*(p.val-2)))*w (z.1,z.2) := hmul
        _ = (Real.exp (-z.2/(c*(p.val-2))) *
              Real.exp (z.2/(c*(p.val-2)))) * v (z.1,q z.2) := by
          rw [hident]
          ring
        _ = v (z.1,q z.2) := by
          have hx : -z.2/(c*(p.val-2)) + z.2/(c*(p.val-2)) = 0 := by ring
          rw [← Real.exp_add,hx,Real.exp_zero,one_mul]
    exact le_trans (le_trans hetaMu hscale) hvalue
  have hlog := dr6_ae_clock_forward K2 hK2meas q q' hq hqmono
    (3*S/4) S (fun z => eta ≤ v z) hP
  have hqtop : q S = T0 := by
    simp [q,hT0]
  have hqleft : q (3*S/4) ≤ T0/2 := by
    have hlog : Real.log 2 ≤ S/(4*c) := by
      rw [le_div_iff₀ (by positivity : 0 < (4:ℝ)*c)]
      nlinarith [hSbig]
    have hexp : Real.exp (3*S/4/c) ≤ Real.exp (S/c-Real.log 2) := by
      apply Real.exp_le_exp.mpr
      have hcLog : c*Real.log 2 ≤ S/4 := by nlinarith [hSbig]
      have halg : (S/c-Real.log 2)*c = S-c*Real.log 2 := by
        field_simp [hc.ne']
      rw [div_le_iff₀ hc]
      nlinarith [hcLog,halg]
    have hsub : Real.exp (S/c-Real.log 2) = Real.exp (S/c)/2 := by
      rw [Real.exp_sub,Real.exp_log (by norm_num : (2:ℝ)>0)]
    dsimp [q]
    calc
      c*Real.exp (3*S/4/c) ≤ c*Real.exp (S/c-Real.log 2) :=
        mul_le_mul_of_nonneg_left hexp hc.le
      _ = T0/2 := by rw [hsub,hT0]; ring
  have hsubset : K2 ×ˢ Ioo (T0/2) T0 ⊆ K2 ×ˢ Ioo (q (3*S/4)) (q S) := by
    rw [hqtop]
    exact Set.prod_mono subset_rfl (Ioo_subset_Ioo hqleft le_rfl)
  have hlogSource := (Measure.absolutelyContinuous_of_le
    (Measure.restrict_mono hsubset le_rfl)).ae_le hlog
  have hpre2 : PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho ⁻¹' Kphys2 = K2 := by
    simpa [Kphys2,K2] using dr6_affine_preimage_cube y rho 2 hrho
  let Iphys := Ioo (s+tau*(T0/2)) (s+tau*T0)
  have htimePre : PParabolic.Equation.LocalEnergy.Scaling.affineTime s tau ⁻¹' Iphys = Ioo (T0/2) T0 := by
    simpa [Iphys] using PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo s htau (T0/2) T0
  have hnormv : ∀ᵐ z ∂volume.restrict (K2 ×ˢ Ioo (T0/2) T0),
      eta ≤ v z := hlogSource
  have hnormPre : ∀ᵐ z ∂volume.restrict
      ((PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho ⁻¹' Kphys2) ×ˢ
        (PParabolic.Equation.LocalEnergy.Scaling.affineTime s tau ⁻¹' Iphys)), eta*M ≤ u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s rho tau z) := by
    simpa only [hpre2,htimePre] using hnormv.mono (fun z hz => by
      have hv : eta ≤ M⁻¹*u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s rho tau z) := by
        simpa [hVdef,PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
          PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime,hTauDef] using hz
      have hmul := mul_le_mul_of_nonneg_left hv hM.le
      have heq : M*(M⁻¹*u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s rho tau z)) =
          u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s rho tau z) := by
        field_simp [hM.ne']
      rw [heq] at hmul
      nlinarith [hmul])
  rcases PParabolic.Regularity.Internal.LocalEnergy.Weak.intrinsic_affine_carrier_trace
      p U u hu y s M rho hM hrho with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,haeCylinder⟩
  rw [hTauDef] at hnormPre
  have hphysical :=
    (haeCylinder Kphys2 Iphys (fun z : PParabolic.Space n × ℝ => eta*M ≤ u z)).1 hnormPre
  simpa [Iphys] using hphysical

private theorem dr6_step2_apply {n : ℕ} (p : PParabolic.Exponent)
    (alpha : ℝ) (c L0 beta : ℝ) (hc : 0 < c) (hbeta : 0 < beta)
    (S k eta delta b : ℝ) (hS : 0 < S)
    (hclockScale : ∀ M rho : ℝ, 0 < M → 0 < rho →
      (c*Real.exp (S/c))*M^(2-p.val)*rho^p.val =
        b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val)
    (hDR63 : ∀ (T : ℝ) (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ),
      c < T → IsOpen U →
      closure {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Icc (0:ℝ) T ⊆ U →
      PParabolic.IsWeakSupersolution p U u →
      (∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) T), 0 ≤ u z) →
      Integrable (fun x : PParabolic.Space n => u (x,0))
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1}) →
      (∀ epsilon > 0, ∃ delta > 0, ∀ h : ℝ, 0 < h → h < delta →
        (∫ t in Ioo (0:ℝ) h, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
          |u (x,t)-u (x,0)|) < epsilon*h) →
      ENNReal.ofReal alpha * volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1})
          {x | 1 ≤ u (x,0)} →
      let ST : ℝ := c*Real.log (T/c)
      let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
      let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
      let W : Set (PParabolic.Space n × ℝ) := K16 ×ˢ Ioo (0:ℝ) ST
      let w : PParabolic.Space n × ℝ → ℝ := fun z =>
        Real.exp (z.2/(c*(p.val-2)))*u (z.1,c*Real.exp (z.2/c))
      PParabolic.IsWeakSupersolution p W w ∧
      (∀ᵐ z ∂volume.restrict W, 0 ≤ w z) ∧
      ∀ᵐ sigma ∂volume.restrict (Ioo (0:ℝ) ST),
        ENNReal.ofReal beta * volume K4 ≤
          volume {x | x ∈ K4 ∧ L0 < w (x,sigma)})
    (hReceiver : ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U →
      ∀ w : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p U w →
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w z) →
        (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
          beta*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
            (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) →
        ∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i| < 2} ×ˢ Ioo (3*S/4) S),
          k/2 ≤ w z)
    (y : PParabolic.Space n) (s M rho : ℝ) (hM : 0 < M) (hrho : 0 < rho)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hU : IsOpen U) (hu : PParabolic.IsWeakSupersolution p U u)
    (hcover : closure {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ
      Icc s (s+b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val) ⊆ U)
    (hnon : ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ
        Ioo s (s+b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val)),
      0 ≤ u z)
    (hu0 : Integrable (fun x : PParabolic.Space n => u (x,s))
      (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}))
    (htrace : ∀ epsilon > 0, ∃ delta0 > 0, ∀ h : ℝ, 0 < h → h < delta0 →
      (∫ t in Ioo s (s+h), ∫ x in {x : PParabolic.Space n | ∀ i, |x i-y i| < rho},
        |u (x,t)-u (x,s)|) < epsilon*h)
    (hdonor : ENNReal.ofReal alpha *
      volume {x : PParabolic.Space n | ∀ i, |x i-y i| < rho} ≤
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < rho})
          {x | M ≤ u (x,s)}) :
    let T0 : ℝ := c*Real.exp (S/c)
    let tau : ℝ := M^(2-p.val)*rho^p.val
    let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
    let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
    let K2 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 2}
    let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s rho tau
    let V : Set (PParabolic.Space n × ℝ) := F ⁻¹' U
    let v : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s rho tau M u
    let W : Set (PParabolic.Space n × ℝ) := K16 ×ˢ Ioo (0:ℝ) S
    let w : PParabolic.Space n × ℝ → ℝ := fun z =>
      Real.exp (z.2/(c*(p.val-2)))*v (z.1,c*Real.exp (z.2/c))
    IsOpen V ∧
    closure K16 ×ˢ Icc (0:ℝ) T0 ⊆ V ∧
    PParabolic.IsWeakSupersolution p V v ∧
    (∀ᵐ z ∂volume.restrict (K16 ×ˢ Ioo (0:ℝ) T0), 0 ≤ v z) ∧
    Integrable (fun x : PParabolic.Space n => v (x,0)) (volume.restrict K1) ∧
    (∀ epsilon > 0, ∃ delta0 > 0, ∀ h : ℝ, 0 < h → h < delta0 →
      (∫ t in Ioo (0:ℝ) h, ∫ x in K1, |v (x,t)-v (x,0)|) < epsilon*h) ∧
    ENNReal.ofReal alpha * volume K1 ≤
      (volume.restrict K1) {x | 1 ≤ v (x,0)} ∧
    PParabolic.IsWeakSupersolution p W w ∧
    (∀ᵐ z ∂volume.restrict W, 0 ≤ w z) ∧
    (∀ᵐ sigma ∂volume.restrict (Ioo (0:ℝ) S),
      ENNReal.ofReal beta * volume {x : PParabolic.Space n | ∀ i, |x i| < 4} ≤
        volume {x | x ∈ {x : PParabolic.Space n | ∀ i, |x i| < 4} ∧ L0 < w (x,sigma)}) ∧
    (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
      beta*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
        (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) ∧
    ∀ᵐ z ∂volume.restrict (K2 ×ˢ Ioo (3*S/4) S), k/2 ≤ w z := by
  let tau : ℝ := M^(2-p.val)*rho^p.val
  let T : ℝ := b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val
  let T0 : ℝ := c*Real.exp (S/c)
  let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let K2 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 2}
  let Kphys16 : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < 16*rho}
  let Kphys1 : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < rho}
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s rho tau
  let V : Set (PParabolic.Space n × ℝ) := F ⁻¹' U
  let v : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s rho tau M u
  let W : Set (PParabolic.Space n × ℝ) := K16 ×ˢ Ioo (0:ℝ) S
  let w : PParabolic.Space n × ℝ → ℝ := fun z =>
    Real.exp (z.2/(c*(p.val-2)))*v (z.1,c*Real.exp (z.2/c))
  have htau : 0 < tau := by
    dsimp [tau]
    exact mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hrho _)
  have hclockSource := hclockScale M rho hM hrho
  have hTclock : T0*tau = T := by
    calc
      T0*tau = (c*Real.exp (S/c))*M^(2-p.val)*rho^p.val := by
        simp [T0,tau]
        ring
      _ = b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val := hclockSource
      _ = T := by rfl
  have hTtime : s+T = s+tau*T0 := by
    calc
      s+T = s+(T0*tau) := by rw [hTclock]
      _ = s+tau*T0 := by congr 1; ring
  have hT0pos : 0 < T0 := by dsimp [T0]; positivity
  have hT0c : c < T0 := by
    have hexp : 1 < Real.exp (S/c) :=
      Real.one_lt_exp_iff.mpr (div_pos hS hc)
    dsimp [T0]
    nlinarith [mul_lt_mul_of_pos_left hexp hc]
  have hST : c*Real.log (T0/c) = S := by
    have hratio : T0/c = Real.exp (S/c) := by
      dsimp [T0]
      field_simp [hc.ne']
    rw [hratio, Real.log_exp]
    field_simp [hc.ne']
  have hpre16 : PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho ⁻¹' Kphys16 = K16 := by
    simpa [Kphys16,K16] using dr6_affine_preimage_cube y rho 16 hrho
  have hpre1 : PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho ⁻¹' Kphys1 = K1 := by
    simpa [Kphys1,K1] using dr6_affine_preimage_cube y rho 1 hrho
  have hImage16 : PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho '' K16 = Kphys16 := by
    have h := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hrho).image_preimage Kphys16
    simpa only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceHomeomorph,hpre16] using h
  have hClosureImage : closure Kphys16 =
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho '' closure K16 := by
    calc
      closure Kphys16 = closure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho '' K16) := by
        rw [hImage16]
      _ = PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho '' closure K16 := by
        symm
        exact (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hrho).image_closure K16
  have hIpre : PParabolic.Equation.LocalEnergy.Scaling.affineTime s tau ⁻¹' Ioo s (s+T) = Ioo (0:ℝ) T0 := by
    rw [hTtime]
    simpa [PParabolic.Equation.LocalEnergy.Scaling.affineTime] using
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo s htau 0 T0)
  have hVopen : IsOpen V := by
    let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph y s hrho htau
    have h := hU.preimage e.continuous
    simpa [V,F,e,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime] using h
  have hcoverNorm : closure K16 ×ˢ Icc (0:ℝ) T0 ⊆ V := by
    intro z hz
    rcases z with ⟨x,t⟩
    rcases hz with ⟨hx,ht⟩
    change F (x,t) ∈ U
    apply hcover
    constructor
    · change PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x ∈ closure Kphys16
      rw [hClosureImage]
      exact ⟨x,hx,rfl⟩
    · constructor
      · change s ≤ s+tau*t
        have : 0 ≤ tau*t := mul_nonneg htau.le ht.1
        linarith
      · change s+tau*t ≤ s+T
        have hmul := mul_le_mul_of_nonneg_left ht.2 htau.le
        rw [hTtime]
        nlinarith
  rcases PParabolic.Regularity.Internal.LocalEnergy.Weak.intrinsic_affine_carrier_trace
      p U u hu y s M rho hM hrho with
    ⟨hweakV,hprofile,_hslice,_hae,_herr,_haverage,_hinterval,hright,_htwo,
      hdonorScale,_hcube,_hcubeVol,_hdonorExact,_hspaceTimeVol,_hnull,haeCylinder⟩
  have hlevelPhys : NullMeasurableSet {x : PParabolic.Space n | M ≤ u (x,s)}
      (volume.restrict Kphys1) :=
    nullMeasurableSet_le measurable_const.aemeasurable
      hu0.aestronglyMeasurable.aemeasurable
  have hdonorPlain : ENNReal.ofReal alpha * volume Kphys1 ≤
      volume {x | x ∈ Kphys1 ∧ M ≤ u (x,s)} := by
    have h := hdonor
    rw [Measure.restrict_apply₀ hlevelPhys] at h
    have hset : {x : PParabolic.Space n | x ∈ Kphys1 ∧ M ≤ u (x,s)} =
        {x | M ≤ u (x,s)} ∩ Kphys1 := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_inter_iff]
      exact and_comm
    rw [hset]
    exact h
  have hv0int : Integrable (fun x : PParabolic.Space n => v (x,0))
      (volume.restrict K1) := by
    have h := hprofile (fun x : PParabolic.Space n => u (x,s)) hu0
    change Integrable (fun x : PParabolic.Space n =>
      M⁻¹*u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,s)) (volume.restrict K1) at h
    simpa [v,PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime,tau] using h
  have hvtrace : ∀ epsilon > 0, ∃ delta0 > 0, ∀ h : ℝ,
      0 < h → h < delta0 →
      (∫ t in Ioo (0:ℝ) h, ∫ x in K1, |v (x,t)-v (x,0)|) < epsilon*h := by
    have h := hright (fun x : PParabolic.Space n => u (x,s)) htrace
    simpa [v,PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime,tau] using h
  have hlevelNorm : NullMeasurableSet {x : PParabolic.Space n | 1 ≤ v (x,0)}
      (volume.restrict K1) :=
    nullMeasurableSet_le measurable_const.aemeasurable
      hv0int.aestronglyMeasurable.aemeasurable
  have hdonorNorm : ENNReal.ofReal alpha * volume K1 ≤
      (volume.restrict K1) {x : PParabolic.Space n | 1 ≤ v (x,0)} := by
    have h := hdonorScale (fun x : PParabolic.Space n => u (x,s)) alpha hdonorPlain
    have hKset : {x : PParabolic.Space n | x ∈ K1 ∧ 1 ≤ v (x,0)} =
        {x : PParabolic.Space n | 1 ≤ v (x,0)} ∩ K1 := by
      ext x
      simp [and_comm]
    have h' : ENNReal.ofReal alpha * volume K1 ≤
        volume {x : PParabolic.Space n | x ∈ K1 ∧ 1 ≤ v (x,0)} := by
      simpa [v,PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime,tau,K1] using h
    have hplain : ENNReal.ofReal alpha * volume K1 ≤
        volume ({x : PParabolic.Space n | 1 ≤ v (x,0)} ∩ K1) := by
      rw [← hKset]
      exact h'
    calc
      ENNReal.ofReal alpha * volume K1 ≤
          volume ({x : PParabolic.Space n | 1 ≤ v (x,0)} ∩ K1) := hplain
      _ = (volume.restrict K1) {x : PParabolic.Space n | 1 ≤ v (x,0)} :=
        (Measure.restrict_apply₀ hlevelNorm).symm
  have hnonScaled : ∀ᵐ z ∂volume.restrict
      (Kphys16 ×ˢ Ioo s (s+T)), 0 ≤ M⁻¹*u z :=
    hnon.mono (fun z hz => mul_nonneg (inv_nonneg.mpr hM.le) hz)
  have hnonTransfer :=
    (haeCylinder Kphys16 (Ioo s (s+T)) (fun z => 0 ≤ M⁻¹*u z)).mpr hnonScaled
  have hnonNorm : ∀ᵐ z ∂volume.restrict (K16 ×ˢ Ioo (0:ℝ) T0),
      0 ≤ v z := by
    rw [hpre16,hIpre] at hnonTransfer
    simpa [v,PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime,F,tau] using hnonTransfer
  have hDR63out := hDR63 T0 V v hT0c hVopen hcoverNorm hweakV
    hnonNorm hv0int hvtrace hdonorNorm
  rcases hDR63out with ⟨hweakW,hWnon,hWfrac⟩
  have hK16open : IsOpen K16 := by
    have heq : K16 = ⋂ i : Fin n, {x : PParabolic.Space n | |x i| < 16} := by
      ext x
      simp [K16]
    rw [heq]
    exact isOpen_iInter_of_finite (fun i =>
      isOpen_lt (continuous_apply i).abs continuous_const)
  have hWopen : IsOpen W := hK16open.prod isOpen_Ioo
  have hWcontain : K16 ×ˢ Ioo (0:ℝ) S ⊆ W := by
    intro z hz
    exact hz
  have hWweak : PParabolic.IsWeakSupersolution p W w := by
    simpa [W,w,hST] using hweakW
  have hWnon : ∀ᵐ z ∂volume.restrict W, 0 ≤ w z := by
    simpa [W,w,hST] using hWnon
  have hWfrac : ∀ᵐ sigma ∂volume.restrict (Ioo (0:ℝ) S),
      ENNReal.ofReal beta * volume {x : PParabolic.Space n | ∀ i, |x i| < 4} ≤
        volume {x | x ∈ {x : PParabolic.Space n | ∀ i, |x i| < 4} ∧ L0 < w (x,sigma)} := by
    simpa [w,hST] using hWfrac
  have hWfracReal : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
      beta*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
        (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal := by
    filter_upwards [hWfrac] with t ht
    exact dr6_fraction_to_real beta L0 hbeta.le w t ht
  have hWnonCyl : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w z := by
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 0 S =
        volume.restrict (K16 ×ˢ Ioo (0:ℝ) S) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
        ← Measure.volume_eq_prod]
    rw [hmeasure]
    exact hWnon
  have hReceiverOut := hReceiver W hWopen hWcontain w hWweak hWnonCyl hWfracReal
  refine ⟨hVopen,hcoverNorm,hweakV,hnonNorm,hv0int,hvtrace,hdonorNorm,
    hWweak,hWnon,hWfrac,hWfracReal,hReceiverOut⟩

/-- The constant selection for the intrinsic-time estimate. -/
private theorem dr6_step1_claim1 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (alpha : ℝ) (halpha : 0 < alpha)
    (halpha1 : alpha < 1) :
    ∃ c L0 beta : ℝ,
      0 < c ∧ c < 1 ∧ 0 < L0 ∧ 0 < beta ∧ beta ≤ 1/2 ∧
      ∃ m0 : ℕ, 1 ≤ m0 ∧
        (∀ m : ℕ, m0 ≤ m →
          ∃ k S : ℝ, k = L0/(2:ℝ)^m ∧ S = 8*k^(2-p.val) ∧
            0 < k ∧ 0 < S ∧
            ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
              {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U →
              ∀ w : PParabolic.Space n × ℝ → ℝ,
                PParabolic.IsWeakSupersolution p U w →
                (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                  {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w z) →
                (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
                  beta*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
                    (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) →
                ∀ᵐ z ∂volume.restrict
                  ({x : PParabolic.Space n | ∀ i, |x i| < 2} ×ˢ Ioo (3*S/4) S),
                  k/2 ≤ w z) ∧
        (∀ (T : ℝ) (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ),
          c < T → IsOpen U →
          closure {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Icc (0:ℝ) T ⊆ U →
          PParabolic.IsWeakSupersolution p U u →
          (∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) T), 0 ≤ u z) →
          Integrable (fun x : PParabolic.Space n => u (x,0))
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1}) →
          (∀ epsilon > 0, ∃ delta > 0, ∀ h : ℝ, 0 < h → h < delta →
            (∫ t in Ioo (0:ℝ) h, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
              |u (x,t)-u (x,0)|) < epsilon*h) →
          ENNReal.ofReal alpha * volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1})
              {x | 1 ≤ u (x,0)} →
          let ST : ℝ := c*Real.log (T/c)
          let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
          let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
          let W : Set (PParabolic.Space n × ℝ) := K16 ×ˢ Ioo (0:ℝ) ST
          let w : PParabolic.Space n × ℝ → ℝ := fun z =>
            Real.exp (z.2/(c*(p.val-2)))*u (z.1,c*Real.exp (z.2/c))
          PParabolic.IsWeakSupersolution p W w ∧
          (∀ᵐ z ∂volume.restrict W, 0 ≤ w z) ∧
          ∀ᵐ sigma ∂volume.restrict (Ioo (0:ℝ) ST),
            ENNReal.ofReal beta * volume K4 ≤
              volume {x | x ∈ K4 ∧ L0 < w (x,sigma)}) ∧
        ∃ m : ℕ, ∃ k S : ℝ,
          m0 ≤ m ∧ k = L0/(2:ℝ)^m ∧ S = 8*k^(2-p.val) ∧
          0 < k ∧ 0 < S ∧ 4*c*Real.log 2 ≤ S ∧
          (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
            {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U →
            ∀ w : PParabolic.Space n × ℝ → ℝ,
              PParabolic.IsWeakSupersolution p U w →
              (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w z) →
              (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
                beta*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
                  (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) →
              ∀ᵐ z ∂volume.restrict
                ({x : PParabolic.Space n | ∀ i, |x i| < 2} ×ˢ Ioo (3*S/4) S),
                k/2 ≤ w z) ∧
          let T0 : ℝ := c*Real.exp (S/c)
          let mu0 : ℝ := (k/2)*Real.exp (-S/(c*(p.val-2)))
          ∃ eta delta b : ℝ,
            0 < eta ∧ eta < 1 ∧ eta ≤ mu0 ∧
            0 < delta ∧ delta < 1 ∧ 1 < b ∧
            T0 = b^(p.val-2)*eta^(2-p.val)*delta ∧
            (∀ M rho : ℝ, 0 < M → 0 < rho →
              T0*M^(2-p.val)*rho^p.val =
                b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val) ∧
            ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 ∧ epsilon = 1/2 := by
  obtain ⟨c,L0,beta,hc,hc1,hL0,hbeta,hbeta1,hDR63⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr63_source_parent hn p hp alpha halpha halpha1
  have hbetaOne : beta ≤ 1 := le_trans hbeta1 (by norm_num)
  obtain ⟨m0,hm0,hAll⟩ :=
    PParabolic.Regularity.Internal.dr64_parent_from_structural_first hn p hp L0 beta hL0 hbeta hbetaOne
  have hpowLower : ∀ m : ℕ, (m:ℝ)+1 ≤ (2:ℝ)^m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
        calc
          (m.succ:ℝ)+1 = (m:ℝ)+2 := by push_cast; ring
          _ ≤ 2*((m:ℝ)+1) := by
            have hmnon : 0 ≤ (m:ℝ) := Nat.cast_nonneg m
            nlinarith
          _ ≤ 2*((2:ℝ)^m) := by nlinarith [ih]
          _ = (2:ℝ)^(m.succ) := by rw [pow_succ]; ring
  obtain ⟨N,hLN⟩ := exists_nat_gt L0
  let m : ℕ := m0+N
  have hm0m : m0 ≤ m := by dsimp [m]; omega
  have hNm : N ≤ m := by dsimp [m]; omega
  have hNreal : (N:ℝ) ≤ (m:ℝ) := by exact_mod_cast hNm
  have hL0pow : L0 ≤ (2:ℝ)^m := by
    have h := hpowLower m
    nlinarith
  obtain ⟨k,S,hkEq,hSEq,hk,hS,hReceive⟩ := hAll m hm0m
  have hdivLeOne : L0/(2:ℝ)^m ≤ 1 :=
    (div_le_one₀ (by positivity : 0 < (2:ℝ)^m)).2 hL0pow
  have hkLeOne : k ≤ 1 := by rw [hkEq]; exact hdivLeOne
  have hkp : 0 < k^(p.val-2) := Real.rpow_pos_of_pos hk _
  have hkpLeOne : k^(p.val-2) ≤ 1 := by
    have h := Real.rpow_le_rpow hk.le hkLeOne (sub_nonneg.mpr hp.le)
    simpa using h
  have hExpZero : (2-p.val)+(p.val-2) = 0 := by ring
  have hPowMul : k^(2-p.val)*k^(p.val-2) = 1 := by
    rw [← Real.rpow_add hk (2-p.val) (p.val-2), hExpZero, Real.rpow_zero]
  have hPowInv : k^(2-p.val) = (k^(p.val-2))⁻¹ := by
    calc
      k^(2-p.val) = k^(2-p.val)*1 := by ring
      _ = k^(2-p.val)*(k^(p.val-2)*(k^(p.val-2))⁻¹) := by
        rw [mul_inv_cancel₀ hkp.ne']
      _ = (k^(2-p.val)*k^(p.val-2))*(k^(p.val-2))⁻¹ := by ring
      _ = (k^(p.val-2))⁻¹ := by rw [hPowMul]; simp
  have hOneLePow : 1 ≤ k^(2-p.val) := by
    rw [hPowInv]
    exact (one_le_inv₀ hkp).2 hkpLeOne
  have hEightLeS : 8 ≤ S := by rw [hSEq]; nlinarith [hOneLePow]
  have hlog : Real.log 2 ≤ 1 := by
    calc
      Real.log 2 ≤ 2-1 := Real.log_le_sub_one_of_pos (by norm_num)
      _ = 1 := by norm_num
  have hlogPos : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
  have hcLog : c*Real.log 2 ≤ 1 := by
    calc
      c*Real.log 2 ≤ 1*Real.log 2 := mul_le_mul_of_nonneg_right hc1.le hlogPos
      _ ≤ 1*1 := mul_le_mul_of_nonneg_left hlog (by norm_num : 0 ≤ (1:ℝ))
      _ = 1 := by ring
  have hSbig : 4*c*Real.log 2 ≤ S := by
    calc
      4*c*Real.log 2 ≤ 4 := by nlinarith [hcLog]
      _ ≤ 8 := by norm_num
      _ ≤ S := hEightLeS
  have hT0 : 0 < c*Real.exp (S/c) := mul_pos hc (Real.exp_pos _)
  have hmu0 : 0 < (k/2)*Real.exp (-S/(c*(p.val-2))) :=
    mul_pos (by positivity) (Real.exp_pos _)
  let T0 : ℝ := c*Real.exp (S/c)
  let mu0 : ℝ := (k/2)*Real.exp (-S/(c*(p.val-2)))
  obtain ⟨eta,delta,b,heta,heta1,hetaMuLt,hetaMu,hdelta,hdelta1,hb,hb2,
    hdeltaDef,hclock,hscale⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.exists_receiver_clock p.val T0 mu0 hp hT0 hmu0
  rcases hscale with ⟨_hheightScale,hscaleClock⟩
  refine ⟨c,L0,beta,hc,hc1,hL0,hbeta,hbeta1,m0,hm0,hAll,?_,?_⟩
  · exact hDR63
  · refine ⟨m,⟨k,S,hm0m,hkEq,hSEq,hk,hS,hSbig,?_,?_⟩⟩
    · intro U hU hcontain w hw hnon hfrac
      exact hReceive U hU hcontain w hw hnon hfrac
    · dsimp [T0,mu0]
      refine ⟨eta,delta,b,heta,heta1,hetaMu,hdelta,hdelta1,hb,hclock,?_,?_⟩
      · intro M rho hM hrho
        exact hscaleClock M rho hM hrho
      · refine ⟨1/2, by norm_num, by norm_num, by norm_num⟩

private theorem dr6_step1 : type_of% (@dr6_step1_claim1) := @dr6_step1_claim1

/-- The source-data estimate combining the energy and band bounds for fixed
constants. -/
private theorem dr6_step2 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (alpha : ℝ) (halpha : 0 < alpha)
    (halpha1 : alpha < 1) :
    ∃ c L0 beta : ℝ,
      0 < c ∧ c < 1 ∧ 0 < L0 ∧ 0 < beta ∧ beta ≤ 1/2 ∧
      (∀ (T : ℝ) (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ),
        c < T → IsOpen U →
        closure {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Icc (0:ℝ) T ⊆ U →
        PParabolic.IsWeakSupersolution p U u →
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) T), 0 ≤ u z) →
        Integrable (fun x : PParabolic.Space n => u (x,0))
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1}) →
        (∀ epsilon > 0, ∃ delta0 > 0, ∀ h : ℝ,
          0 < h → h < delta0 →
          (∫ t in Ioo (0:ℝ) h,
            ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
              |u (x,t)-u (x,0)|) < epsilon*h) →
        ENNReal.ofReal alpha * volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1})
            {x | 1 ≤ u (x,0)} →
        let ST : ℝ := c*Real.log (T/c)
        let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
        let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
        let W : Set (PParabolic.Space n × ℝ) := K16 ×ˢ Ioo (0:ℝ) ST
        let w : PParabolic.Space n × ℝ → ℝ := fun z =>
          Real.exp (z.2/(c*(p.val-2)))*u (z.1,c*Real.exp (z.2/c))
        PParabolic.IsWeakSupersolution p W w ∧
        (∀ᵐ z ∂volume.restrict W, 0 ≤ w z) ∧
        ∀ᵐ sigma ∂volume.restrict (Ioo (0:ℝ) ST),
          ENNReal.ofReal beta * volume K4 ≤
            volume {x | x ∈ K4 ∧ L0 < w (x,sigma)}) ∧
      ∃ m : ℕ, ∃ k S : ℝ,
        1 ≤ m ∧ k = L0/(2:ℝ)^m ∧ S = 8*k^(2-p.val) ∧
        0 < k ∧ 0 < S ∧ 4*c*Real.log 2 ≤ S ∧
        (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
          {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U →
          ∀ w : PParabolic.Space n × ℝ → ℝ,
            PParabolic.IsWeakSupersolution p U w →
            (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
              {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w z) →
            (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
              beta*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
                (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) →
            ∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | ∀ i, |x i| < 2} ×ˢ Ioo (3*S/4) S),
              k/2 ≤ w z) ∧
        ∃ eta delta b : ℝ,
          0 < eta ∧ eta < 1 ∧
          eta ≤ (k/2)*Real.exp (-S/(c*(p.val-2))) ∧
          0 < delta ∧ delta < 1 ∧ 1 < b ∧
          c*Real.exp (S/c) = b^(p.val-2)*eta^(2-p.val)*delta ∧
          (∀ M rho : ℝ, 0 < M → 0 < rho →
            c*Real.exp (S/c)*M^(2-p.val)*rho^p.val =
              b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val) ∧
          ∀ (y : PParabolic.Space n) (s M rho : ℝ) (_hM : 0 < M) (_hrho : 0 < rho)
            (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
            (_hU : IsOpen U)
            (_hu : PParabolic.IsWeakSupersolution p U u)
            (_hcover : closure
              {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ
                Icc s (s+b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val) ⊆ U)
            (_hnon : ∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ
                Ioo s (s+b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val)),
              0 ≤ u z)
            (_hu0 : Integrable (fun x : PParabolic.Space n => u (x,s))
              (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}))
            (_htrace : ∀ epsilon > 0, ∃ delta0 > 0, ∀ h : ℝ,
              0 < h → h < delta0 →
              (∫ t in Ioo s (s+h),
                ∫ x in {x : PParabolic.Space n | ∀ i, |x i-y i| < rho},
                  |u (x,t)-u (x,s)|) < epsilon*h)
            (_hdonor : ENNReal.ofReal alpha *
              volume {x : PParabolic.Space n | ∀ i, |x i-y i| < rho} ≤
              (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < rho})
                {x | M ≤ u (x,s)}),
            let T0 : ℝ := c*Real.exp (S/c)
            let tau : ℝ := M^(2-p.val)*rho^p.val
            let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
            let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
            let _K2 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 2}
            let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
              PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s rho tau
            let V : Set (PParabolic.Space n × ℝ) := F ⁻¹' U
            let v : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s rho tau M u
            let W : Set (PParabolic.Space n × ℝ) := K16 ×ˢ Ioo (0:ℝ) S
            let w : PParabolic.Space n × ℝ → ℝ := fun z =>
              Real.exp (z.2/(c*(p.val-2)))*v (z.1,c*Real.exp (z.2/c))
            IsOpen V ∧
            closure K16 ×ˢ Icc (0:ℝ) T0 ⊆ V ∧
            PParabolic.IsWeakSupersolution p V v ∧
            (∀ᵐ z ∂volume.restrict (K16 ×ˢ Ioo (0:ℝ) T0), 0 ≤ v z) ∧
            Integrable (fun x : PParabolic.Space n => v (x,0)) (volume.restrict K1) ∧
            (∀ epsilon > 0, ∃ delta0 > 0, ∀ h : ℝ, 0 < h → h < delta0 →
              (∫ t in Ioo (0:ℝ) h, ∫ x in K1,
                |v (x,t)-v (x,0)|) < epsilon*h) ∧
            ENNReal.ofReal alpha * volume K1 ≤
              (volume.restrict K1) {x | 1 ≤ v (x,0)} ∧
            PParabolic.IsWeakSupersolution p W w ∧
            (∀ᵐ z ∂volume.restrict W, 0 ≤ w z) ∧
            (∀ᵐ sigma ∂volume.restrict (Ioo (0:ℝ) S),
              ENNReal.ofReal beta *
                volume {x : PParabolic.Space n | ∀ i, |x i| < 4} ≤
                volume {x | x ∈ {x : PParabolic.Space n | ∀ i, |x i| < 4} ∧
                  L0 < w (x,sigma)}) ∧
            (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
              beta*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
                (volume {x | (∀ i, |x i| < 4) ∧
                  L0 < w (x,t)}).toReal) ∧
            ∀ᵐ z ∂volume.restrict
              (_K2 ×ˢ Ioo (3*S/4) S), k/2 ≤ w z := by
  rcases dr6_step1_claim1 hn p hp alpha halpha halpha1 with
    ⟨c,L0,beta,hc,hc1,hL0,hbeta,hbeta1,m0,hm0,hAll,hDR63,
      m,hselected⟩
  rcases hselected with
    ⟨k,S,hm0m,hkEq,hSEq,hk,hS,hSbig,hReceiver,hClock⟩
  rcases hClock with
    ⟨eta,delta,b,heta,heta1,hetaMu,hdelta,hdelta1,hb,hclock,hscale,
      epsilon,hepsilon,hepsilon1,hepsilonEq⟩
  have hmOne : 1 ≤ m := le_trans hm0 hm0m
  refine ⟨c,L0,beta,hc,hc1,hL0,hbeta,hbeta1,hDR63,m,k,S,hmOne,hkEq,
    hSEq,hk,hS,hSbig,hReceiver,eta,delta,b,heta,heta1,hetaMu,hdelta,
    hdelta1,hb,hclock,hscale,?_⟩
  intro y s M rho hM hrho U u hU hu hcover hnon hu0 htrace hdonor
  exact dr6_step2_apply p alpha c L0 beta hc hbeta S k eta delta b hS
    hscale hDR63 hReceiver y s M rho hM hrho U u hU hu hcover hnon hu0
    htrace hdonor

private theorem dr6_step2_claim1 : type_of% (@dr6_step2) := @dr6_step2

/-- Transfer the logarithmic receiver to the source terminal half-slab, with
the receiver and clock determined by the fixed parameters. -/
private theorem dr6_step3_claim1 {n : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val)
    (c : ℝ) (hc : 0 < c) (S : ℝ) (hSbig : 4*c*Real.log 2 ≤ S)
    (k : ℝ) (hk : 0 < k) (T0 : ℝ) (hT0 : T0 = c*Real.exp (S/c))
    (mu0 : ℝ)
    (hmu0 : mu0 = (k/2)*Real.exp (-S/(c*(p.val-2))))
    (eta : ℝ) (hetaMu : eta ≤ mu0)
    (M : ℝ) (_hM : 0 < M) (rho : ℝ) (_hrho : 0 < rho)
    (y : PParabolic.Space n) (s : ℝ) (_U : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → ℝ) (_hu : PParabolic.IsWeakSupersolution p _U u)
    (tau : ℝ) (_htau : 0 < tau)
    (hTauDef : tau = M^(2-p.val)*rho^p.val)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hVdef : ∀ z, v z = PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s rho tau M u z)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hident : ∀ x sigma, w (x,sigma) =
      Real.exp (sigma/(c*(p.val-2)))*v (x,c*Real.exp (sigma/c)))
    (hrecv : ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i| < 2} ×ˢ Ioo (3*S/4) S), k/2 ≤ w z)
    (b delta : ℝ)
    (hclock : T0 = b^(p.val-2)*eta^(2-p.val)*delta)
    (hscale : ∀ M' rho' : ℝ, 0 < M' → 0 < rho' →
      (c*Real.exp (S/c))*M'^(2-p.val)*rho'^p.val =
        b^(p.val-2)*(eta*M')^(2-p.val)*delta*rho'^p.val) :
    (4*c*Real.log 2 ≤ S) ∧
    (T0 = c*Real.exp (S/c)) ∧
    (mu0 = (k/2)*Real.exp (-S/(c*(p.val-2)))) ∧
    (tau = M^(2-p.val)*rho^p.val) ∧
    (∀ z, v z = PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s rho tau M u z) ∧
    (∀ x sigma, w (x,sigma) =
      Real.exp (sigma/(c*(p.val-2)))*v (x,c*Real.exp (sigma/c))) ∧
    (∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i| < 2} ×ˢ Ioo (3*S/4) S), k/2 ≤ w z) ∧
    (T0/2 ≥ c*Real.exp (3*S/(4*c))) ∧
    (let K2 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 2}
     let q : ℝ → ℝ := fun sigma => c*Real.exp (sigma/c)
     let qSpaceTime : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (z.1,q z.2)
     K2 ×ˢ Ioo (T0/2) T0 ⊆
       qSpaceTime '' (K2 ×ˢ Ioo (3*S/4) S)) ∧
    (let q : ℝ → ℝ := fun sigma => c*Real.exp (sigma/c)
     ∀ sigma, HasDerivAt q (Real.exp (sigma/c)) sigma ∧
       0 < Real.exp (sigma/c)) ∧
    (∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i| < 2} ×ˢ Ioo (3*S/4) S),
      v (z.1,c*Real.exp (z.2/c)) =
          Real.exp (-z.2/(c*(p.val-2)))*w z ∧
        Real.exp (-z.2/(c*(p.val-2)))*w z ≥
          Real.exp (-S/(c*(p.val-2)))*(k/2) ∧
        Real.exp (-S/(c*(p.val-2)))*(k/2) = mu0 ∧ mu0 ≥ eta) ∧
    (let K2 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 2}
     ∀ (P : PParabolic.Space n × ℝ → Prop),
       (∀ᵐ z ∂volume.restrict (K2 ×ˢ Ioo (3*S/4) S),
         P (z.1,c*Real.exp (z.2/c))) →
       ∀ᵐ z ∂volume.restrict (K2 ×ˢ Ioo (T0/2) T0), P z) ∧
    (∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i| < 2} ×ˢ Ioo (T0/2) T0), eta ≤ v z) ∧
    (∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < 2*rho} ×ˢ
        Ioo (s+tau*(T0/2)) (s+tau*T0)), eta*M ≤ u z) ∧
    (T0 = b^(p.val-2)*eta^(2-p.val)*delta) ∧
    T0*tau = b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val := by
  let K2 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 2}
  let q : ℝ → ℝ := fun sigma => c*Real.exp (sigma/c)
  let q' : ℝ → ℝ := fun sigma => Real.exp (sigma/c)
  let qSpaceTime : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (z.1,q z.2)
  have hden : 0 < c*(p.val-2) := mul_pos hc (sub_pos.mpr hp)
  have hq : ∀ sigma, HasDerivAt q (q' sigma) sigma := by
    intro sigma
    have hh := (Real.hasDerivAt_exp (sigma/c)).comp sigma
      (hasDerivAt_id sigma |>.div_const c)
    have hh' := hh.const_mul c
    have hderiv : c*(Real.exp (sigma/c)*(1/c)) = Real.exp (sigma/c) := by
      field_simp [hc.ne']
    rw [hderiv] at hh'
    simpa only [Function.comp_apply,id_eq,q,q'] using hh'
  have hqmono : StrictMono q := by
    intro a b hab
    dsimp [q]
    exact mul_lt_mul_of_pos_left
      (Real.exp_strictMono (div_lt_div_of_pos_right hab hc)) hc
  have hK2meas : MeasurableSet K2 := by
    have heq : K2 = ⋂ i : Fin n, {x : PParabolic.Space n | |x i| < 2} := by
      ext x
      simp [K2]
    rw [heq]
    exact (isOpen_iInter_of_finite (fun i =>
      isOpen_lt (continuous_apply i).abs continuous_const)).measurableSet
  have hqeval : q (3*S/4) = c*Real.exp (3*S/(4*c)) := by
    dsimp [q]
    congr 1
    field_simp [hc.ne']
  have hqleft : q (3*S/4) ≤ T0/2 := by
    have hcLog : c*Real.log 2 ≤ S/4 := by nlinarith [hSbig]
    have hExpo : 3*S/(4*c) ≤ S/c-Real.log 2 := by
      apply (div_le_iff₀ (by positivity : 0 < (4:ℝ)*c)).2
      have htmp : (S/c-Real.log 2)*(4*c) = 4*S-4*c*Real.log 2 := by
        field_simp [hc.ne']
      nlinarith [hcLog,htmp]
    have hexp : Real.exp (3*S/(4*c)) ≤
        Real.exp (S/c-Real.log 2) := Real.exp_le_exp.mpr hExpo
    have hsub : Real.exp (S/c-Real.log 2) = Real.exp (S/c)/2 := by
      rw [Real.exp_sub, Real.exp_log (by norm_num : (2:ℝ)>0)]
    calc
      q (3*S/4) = c*Real.exp (3*S/(4*c)) := hqeval
      _ ≤ c*Real.exp (S/c-Real.log 2) := mul_le_mul_of_nonneg_left hexp hc.le
      _ = T0/2 := by rw [hsub,hT0]; ring
  have hT0half : T0/2 ≥ c*Real.exp (3*S/(4*c)) := by
    calc
      T0/2 ≥ q (3*S/4) := hqleft
      _ = c*Real.exp (3*S/(4*c)) := hqeval
  have hqtop : q S = T0 := by simp [q,hT0]
  have hcont : Continuous q := continuous_iff_continuousAt.mpr
    (fun t => (hq t).continuousAt)
  have htime := hcont.image_Ioo_of_strictMono hqmono
    (a := 3*S/4) (b := S)
  have htimeHalf : Ioo (T0/2) T0 ⊆ q '' Ioo (3*S/4) S := by
    calc
      Ioo (T0/2) T0 ⊆ Ioo (q (3*S/4)) (q S) :=
        Ioo_subset_Ioo hqleft (by rw [hqtop])
      _ = q '' Ioo (3*S/4) S := htime.symm
  have hImage : K2 ×ˢ Ioo (T0/2) T0 ⊆
      qSpaceTime '' (K2 ×ˢ Ioo (3*S/4) S) := by
    intro z hz
    rcases z with ⟨x,t⟩
    rcases hz with ⟨hx,ht⟩
    obtain ⟨sigma,hsigma,hsig⟩ := htimeHalf ht
    exact ⟨(x,sigma),⟨hx,hsigma⟩,by simp [qSpaceTime,hsig]⟩
  have hderivPositive : ∀ sigma,
      HasDerivAt q (Real.exp (sigma/c)) sigma ∧ 0 < Real.exp (sigma/c) := by
    intro sigma
    exact ⟨by simpa [q'] using hq sigma,Real.exp_pos _⟩
  have hchain : ∀ᵐ z ∂volume.restrict (K2 ×ˢ Ioo (3*S/4) S),
      v (z.1,c*Real.exp (z.2/c)) =
          Real.exp (-z.2/(c*(p.val-2)))*w z ∧
        Real.exp (-z.2/(c*(p.val-2)))*w z ≥
          Real.exp (-S/(c*(p.val-2)))*(k/2) ∧
        Real.exp (-S/(c*(p.val-2)))*(k/2) = mu0 ∧ mu0 ≥ eta := by
    have hKmeas : MeasurableSet (K2 ×ˢ Ioo (3*S/4) S) :=
      hK2meas.prod measurableSet_Ioo
    filter_upwards [hrecv,ae_restrict_mem hKmeas] with z hrecvZ hz
    have hsigma : 3*S/4 < z.2 ∧ z.2 < S := hz.2
    have hexp : Real.exp (-S/(c*(p.val-2))) ≤
        Real.exp (-z.2/(c*(p.val-2))) := by
      apply Real.exp_le_exp.mpr
      apply (div_le_div_iff_of_pos_right hden).2
      nlinarith [hsigma.2.le]
    have hcoef : 0 ≤ k/2 := by positivity
    have hscale0 : mu0 ≤
        Real.exp (-z.2/(c*(p.val-2)))*(k/2) := by
      calc
        mu0 = (k/2)*Real.exp (-S/(c*(p.val-2))) := hmu0
        _ ≤ (k/2)*Real.exp (-z.2/(c*(p.val-2))) :=
          mul_le_mul_of_nonneg_left hexp hcoef
        _ = Real.exp (-z.2/(c*(p.val-2)))*(k/2) := by ring
    have hmul := mul_le_mul_of_nonneg_left hrecvZ
      (Real.exp_nonneg (-z.2/(c*(p.val-2))))
    have hid : Real.exp (-z.2/(c*(p.val-2)))*w z =
        v (z.1,c*Real.exp (z.2/c)) := by
      rw [hident]
      have hexp0 : -z.2/(c*(p.val-2)) + z.2/(c*(p.val-2)) = 0 := by ring
      calc
        Real.exp (-z.2/(c*(p.val-2))) *
            (Real.exp (z.2/(c*(p.val-2))) * v (z.1,c*Real.exp (z.2/c))) =
            (Real.exp (-z.2/(c*(p.val-2))) *
              Real.exp (z.2/(c*(p.val-2)))) *
              v (z.1,c*Real.exp (z.2/c)) := by rw [mul_assoc]
        _ = v (z.1,c*Real.exp (z.2/c)) := by
          rw [← Real.exp_add,hexp0,Real.exp_zero,one_mul]
    have hsource : mu0 ≤ v (z.1,c*Real.exp (z.2/c)) :=
      le_trans hscale0 (by rw [← hid]; exact hmul)
    refine ⟨hid.symm, ?_, ?_, hetaMu⟩
    · calc
        Real.exp (-z.2/(c*(p.val-2)))*w z ≥
            Real.exp (-z.2/(c*(p.val-2)))*(k/2) := hmul
        _ ≥ Real.exp (-S/(c*(p.val-2)))*(k/2) :=
          mul_le_mul_of_nonneg_right hexp hcoef
    · calc
        Real.exp (-S/(c*(p.val-2)))*(k/2) =
            (k/2)*Real.exp (-S/(c*(p.val-2))) := by ring
        _ = mu0 := hmu0.symm
  have htrans : ∀ (P : PParabolic.Space n × ℝ → Prop),
      (∀ᵐ z ∂volume.restrict (K2 ×ˢ Ioo (3*S/4) S),
        P (z.1,c*Real.exp (z.2/c))) →
      ∀ᵐ z ∂volume.restrict (K2 ×ˢ Ioo (T0/2) T0), P z := by
    intro P hP
    have hfull := dr6_ae_clock_forward K2 hK2meas q q' hq hqmono
      (3*S/4) S P hP
    have hsubset : K2 ×ˢ Ioo (T0/2) T0 ⊆
        K2 ×ˢ Ioo (q (3*S/4)) (q S) :=
      Set.prod_mono subset_rfl (Ioo_subset_Ioo hqleft (by rw [hqtop]))
    exact (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono hsubset le_rfl)).ae_le hfull
  have hnorm : ∀ᵐ z ∂volume.restrict (K2 ×ˢ Ioo (T0/2) T0), eta ≤ v z :=
    htrans (fun z => eta ≤ v z) (by
      filter_upwards [hchain] with z hz
      calc
        eta ≤ mu0 := hetaMu
        _ = Real.exp (-S/(c*(p.val-2)))*(k/2) := hz.2.2.1.symm
        _ ≤ Real.exp (-z.2/(c*(p.val-2)))*w z := hz.2.1
        _ = v (z.1,c*Real.exp (z.2/c)) := hz.1.symm)
  have hphysical := dr6_log_receiver_to_source p hp c hc S hSbig k hk T0 hT0
    mu0 eta M rho hmu0 hetaMu _hM _hrho y s _U u _hu tau _htau hTauDef v hVdef
    w hident hrecv
  have hclockScaled : T0*tau =
      b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val := by
    calc
      T0*tau = (c*Real.exp (S/c))*M^(2-p.val)*rho^p.val := by
        rw [hT0,hTauDef]
        ring
      _ = b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val :=
        hscale M rho _hM _hrho
  exact ⟨hSbig,hT0,hmu0,hTauDef,hVdef,hident,hrecv,hT0half,hImage,
    hderivPositive,hchain,htrans,hnorm,hphysical,hclock,hclockScaled⟩

private theorem dr6_step3 : type_of% (@dr6_step3_claim1) := @dr6_step3_claim1

/-- The complete source estimate, with its constants fixed before the
supersolution data are quantified. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr6_parent {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (alpha : ℝ) (halpha : 0 < alpha)
    (halpha1 : alpha < 1) :
    ∃ eta delta epsilon b : ℝ,
      0 < eta ∧ eta < 1 ∧ 0 < delta ∧ delta < 1 ∧
      0 < epsilon ∧ epsilon < 1 ∧ 1 < b ∧
      ∀ y : PParabolic.Space n, ∀ s M rho : ℝ, 0 < M → 0 < rho →
        ∀ U : Set (PParabolic.Space n × ℝ), ∀ u : PParabolic.Space n × ℝ → ℝ, IsOpen U →
        let T : ℝ := b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val
        PParabolic.IsWeakSupersolution p U u →
        closure {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ Icc s (s+T) ⊆ U →
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ Ioo s (s+T)), 0 ≤ u z) →
        Integrable (fun x : PParabolic.Space n => u (x,s))
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}) →
        (∀ e > 0, ∃ d > 0, ∀ h : ℝ, 0 < h → h < d →
          (∫ t in Ioo s (s+h), ∫ x in {x : PParabolic.Space n | ∀ i, |x i-y i| < rho},
            |u (x,t)-u (x,s)|) < e*h) →
        ENNReal.ofReal alpha *
          volume {x : PParabolic.Space n | ∀ i, |x i-y i| < rho} ≤
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < rho})
            {x | M ≤ u (x,s)} →
        ∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < 2*rho} ×ˢ Ioo (s+T/2) (s+T)),
          eta*M ≤ u z := by
  rcases Wiener.Resolutivity.Regularity.dr6_step2 hn p hp alpha halpha halpha1 with
    ⟨c,L0,beta,hc,hc1,hL0,hbeta,hbeta1,_hDR63,
      m,k,S,hmOne,hkEq,hSEq,hk,hS,hSbig,_hReceiver,
      eta,delta,b,heta,heta1,hetaMu,hdelta,hdelta1,hb,hclock,hscale,
      hStep2Data⟩
  let epsilon : ℝ := 1/2
  have hepsilon : 0 < epsilon := by norm_num [epsilon]
  have hepsilon1 : epsilon < 1 := by norm_num [epsilon]
  refine ⟨eta,delta,epsilon,b,heta,heta1,hdelta,hdelta1,
    hepsilon,hepsilon1,hb,?_⟩
  intro y s M rho hM hrho U u hU
  dsimp only
  intro hu hcover hnon hu0 htrace hdonor
  let tau : ℝ := M^(2-p.val)*rho^p.val
  let T0 : ℝ := c*Real.exp (S/c)
  let mu0 : ℝ := (k/2)*Real.exp (-S/(c*(p.val-2)))
  have htau : 0 < tau := by
    dsimp [tau]
    exact mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hrho _)
  have hstep2 := hStep2Data y s M rho hM hrho U u hU hu hcover hnon
    hu0 htrace hdonor
  rcases hstep2 with
    ⟨_,_,_,_,_,_,_,_,_,_,_,hreceiverOut⟩
  let v : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s rho tau M u
  let w : PParabolic.Space n × ℝ → ℝ := fun z =>
    Real.exp (z.2/(c*(p.val-2)))*v (z.1,c*Real.exp (z.2/c))
  have hT0 : T0=c*Real.exp (S/c) := rfl
  have hmu0 : mu0=(k/2)*Real.exp (-S/(c*(p.val-2))) := rfl
  have hreceiver : ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i| < 2} ×ˢ Ioo (3*S/4) S), k/2 ≤ w z := by
    simpa [w,v,tau,T0,mu0,PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime] using hreceiverOut
  rcases Wiener.Resolutivity.Regularity.dr6_step3_claim1 hn p hp c hc S hSbig k hk T0 hT0 mu0 hmu0 eta
      hetaMu M hM rho hrho y s U u hu tau htau rfl v (by
        intro z
        rfl) w (by
        intro x sigma
        rfl) hreceiver b delta hclock hscale with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hphysical,⟨_,hclockScaled⟩⟩
  have hTclock : T0*tau =
      b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val := hclockScaled
  have hTauT : tau*T0 = b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val := by
    calc
      tau*T0 = T0*tau := by ring
      _ = b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val := hTclock
  have htimeLo : s+tau*(T0/2) =
      s+(b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val)/2 := by
    rw [← hTauT]
    congr 1
    ring
  have htimeHi : s+tau*T0 =
      s+b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val := by
    rw [hTauT]
  simpa only [htimeLo,htimeHi] using hphysical

end Wiener.Resolutivity.Regularity
