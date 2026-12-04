/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Equation.Weak.Basic.Profiles
import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
import PParabolic.Regularity.Power.Extension
import PParabolic.Regularity.Power.JointCutoff
import PParabolic.FunctionSpaces.Sobolev.Multiplier.PowerCutoff
import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Test
import Mathlib.Topology.MetricSpace.Thickening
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

private theorem exists_compact_open_neighborhood {n : ℕ} {U K : Set (PParabolic.Space n)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V : Set (PParabolic.Space n), IsOpen V ∧ IsCompact (closure V) ∧
      K ⊆ V ∧ closure V ⊆ U := by
  obtain ⟨δ, hδ, hbuffer⟩ := hK.exists_cthickening_subset_open hU hKU
  let V : Set (PParabolic.Space n) := Metric.thickening δ K
  have hV : IsOpen V := Metric.isOpen_thickening
  have hVcSub : closure V ⊆ Metric.cthickening δ K := by
    apply closure_minimal _ Metric.isClosed_cthickening
    exact Metric.thickening_subset_cthickening δ K
  have hVc : IsCompact (closure V) :=
    (hK.cthickening (r := δ)).of_isClosed_subset isClosed_closure hVcSub
  refine ⟨V, hV, hVc, ?_, hVcSub.trans hbuffer⟩
  exact Metric.self_subset_thickening hδ K

private theorem gradient_powerCutoff_c1 {n : ℕ} (p : PParabolic.Exponent)
    {chi : PParabolic.Space n → ℝ} (hchi : ContDiff ℝ 1 chi) (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p chi) x =
      (p.val * chi x ^ (p.val - 1)) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p chi) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
  have hd := ((hchi.differentiable (by norm_num)) x).hasFDerivAt.rpow_const
    (p := p.val) (Or.inr p.one_lt.le)
  rw [show fderiv ℝ (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p chi) x =
      (p.val * chi x ^ (p.val - 1)) • fderiv ℝ chi x from hd.fderiv]
  rfl

private theorem exists_transformed_w10_slices_window {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) {D U K : Set (PParabolic.Space n)}
    {t0 T a c epsilon L : ℝ} {v phi : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D t0 T v G)
    (hU : IsOpen U) (hUD : U ⊆ D) (hK : IsCompact K) (hKU : K ⊆ U)
    (hta : t0 < a) (hac : a < c) (hcT : c < T)
    (he0 : -1 < epsilon) (_he1 : epsilon < 0)
    (hrange : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D t0 T, 1 ≤ v z ∧ v z ≤ L)
    (hphi : ContDiffOn ℝ 1 phi (univ ×ˢ Ioo t0 T))
    (hphi0 : ∀ x t, t ∈ Ioo t0 T → 0 ≤ phi (x,t))
    (hsupport : ∀ t ∈ Ioo t0 T, tsupport (fun x => phi (x,t)) ⊆ K) :
    ∀ᵐ t ∂volume.restrict (Ioo a c),
      ∃ u : PParabolic.FunctionSpaces.W10pFunction U p.q,
        (fun x => v (x,t)^((p.val-1+epsilon)/p.val) *
          phi (x,t)^((p.val-1+epsilon)/(1+epsilon))) =ᵐ[volume.restrict U]
            u.toW1pFunction.toFun ∧
        (fun x => ((p.val-1+epsilon)/p.val *
            v (x,t)^((p.val-1+epsilon)/p.val-1) *
            phi (x,t)^((p.val-1+epsilon)/(1+epsilon))) • G (x,t) +
          ((p.val-1+epsilon)/(1+epsilon) *
            v (x,t)^((p.val-1+epsilon)/p.val) *
            phi (x,t)^((p.val-1+epsilon)/(1+epsilon)-1)) •
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (x,t)) =ᵐ[volume.restrict U]
              (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) := by
  obtain ⟨V, hV, hVc, hKV, hVcU⟩ := exists_compact_open_neighborhood hU hK hKU
  have hVcD : closure V ⊆ D := hVcU.trans hUD
  have hVbounded : Bornology.IsBounded V := hVc.isBounded.subset subset_closure
  have hKVclosed : K ⊆ closure V := hKV.trans subset_closure
  obtain ⟨z, _, hzt⟩ := h.exists_profile V hV hVc hVcD a c hta hac hcT
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V a c ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D t0 T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hVcD)
      (fun _ ht => ⟨hta.trans ht.1, ht.2.trans hcT⟩)
  have hrangeSections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections (ae_mono hmeasure hrange)
  have halpha : 0 < p.val-1+epsilon := by linarith only [hp,he0]
  have honeeps : 0 < 1+epsilon := by linarith only [he0]
  have hgamma : 0 < (p.val-1+epsilon)/p.val := div_pos halpha p.pos
  have hbeta : 1 < (p.val-1+epsilon)/(1+epsilon) := by
    apply (one_lt_div honeeps).2
    linarith only [hp]
  let bpower : PParabolic.Exponent := ⟨(p.val-1+epsilon)/(1+epsilon), hbeta⟩
  let R : ℝ := max 1 L
  obtain ⟨_, F, A, _, hF, _, _, _, hA, hAgree⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_extension hgamma (le_max_left 1 L)
  filter_upwards [hzt, hrangeSections, ae_restrict_mem measurableSet_Ioo] with t hzt hrt ht
  have htSource : t ∈ Ioo t0 T := ⟨hta.trans ht.1, ht.2.trans hcT⟩
  have hphiZeroAt {x : PParabolic.Space n} (hxK : x ∉ K) : phi (x,t) = 0 := by
    have hnonneg := hphi0 x t htSource
    apply le_antisymm
    · by_contra hnle
      have hpos : 0 < phi (x,t) := lt_of_not_ge hnle
      exact hxK (hsupport t htSource
        (subset_closure (Function.mem_support.mpr (ne_of_gt hpos))))
    · exact hnonneg
  have hstate : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure V, 1 ≤ (z t).val.fst x ∧ (z t).val.fst x ≤ R := by
    filter_upwards [hrt, hzt.1] with x hx hv
    rw [hv]
    exact ⟨hx.1, le_trans hx.2 (le_max_right 1 L)⟩
  let chi : PParabolic.Space n → ℝ := fun x => phi (x,t)
  let q : PParabolic.Space n → ℝ := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff bpower chi
  have hchi : ContDiff ℝ 1 chi := by
    apply hphi.comp_contDiff (contDiff_id.prodMk contDiff_const)
    intro x
    exact ⟨mem_univ x, htSource⟩
  have hq : ContDiff ℝ 1 q := by
    change ContDiff ℝ 1 (fun x => chi x ^ ((p.val-1+epsilon)/(1+epsilon)))
    exact hchi.rpow_const_of_le (by exact_mod_cast bpower.one_lt.le)
  have hqts : tsupport q ⊆ K :=
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.tsupport_powerCutoff_subset bpower chi).trans (hsupport t htSource)
  have hqcompact : HasCompactSupport q := hK.of_isClosed_subset isClosed_closure hqts
  have hqV : tsupport q ⊆ V := hqts.trans hKV
  let d := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hVbounded q hq hqcompact hqV
    F hF hA (z t)
  have hdValue := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_value_ae
    hn hVbounded q hq hqcompact hqV F hF hA (z t)
  have hdGradient := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_gradient_ae
    hn hVbounded q hq hqcompact hqV F hF hA (z t)
  obtain ⟨uV, huv, hug⟩ := d.toClass.property
  let uV1 : PParabolic.FunctionSpaces.W1pFunction V p.q := uV.toW1pFunction
  have hvalueV :
      (fun x => v (x,t)^((p.val-1+epsilon)/p.val) *
        phi (x,t)^((p.val-1+epsilon)/(1+epsilon))) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure V]
          uV1.toFun := by
    filter_upwards [hdValue, huv, hstate, hzt.1] with x hdv huvx hs hv
    have hag := hAgree ((z t).val.fst x) ⟨hs.1, hs.2⟩
    change d.scalarLp x = q x * F ((z t).val.fst x) at hdv
    change d.scalarLp x = uV1.toFun x at huvx
    calc
      v (x,t)^((p.val-1+epsilon)/p.val) *
          phi (x,t)^((p.val-1+epsilon)/(1+epsilon)) =
        q x * F ((z t).val.fst x) := by
          rw [← hv, hag.2.1]
          dsimp [q, chi, PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff]
          ring
      _ = d.scalarLp x := hdv.symm
      _ = uV1.toFun x := huvx
  have hgradV :
      (fun x => ((p.val-1+epsilon)/p.val *
          v (x,t)^((p.val-1+epsilon)/p.val-1) *
          phi (x,t)^((p.val-1+epsilon)/(1+epsilon))) • G (x,t) +
        ((p.val-1+epsilon)/(1+epsilon) *
          v (x,t)^((p.val-1+epsilon)/p.val) *
          phi (x,t)^((p.val-1+epsilon)/(1+epsilon)-1)) •
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure V]
            (fun x => PParabolic.HilbertVec.ofVec (uV1.grad x)) := by
    filter_upwards [hdGradient, hug, hstate, hzt.1, hzt.2] with x hdg hugx hs hv hg
    have hag := hAgree ((z t).val.fst x) ⟨hs.1, hs.2⟩
    have hdiff : DifferentiableAt ℝ phi (x,t) :=
      (hphi.differentiableOn (by norm_num)).differentiableAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ x, htSource⟩)
    have hqgrad : PParabolic.FunctionSpaces.smoothSpatialGradient q x =
        (((p.val-1+epsilon)/(1+epsilon)) *
          phi (x,t)^((p.val-1+epsilon)/(1+epsilon)-1)) •
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (x,t) := by
      change PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff bpower chi) x = _
      rw [gradient_powerCutoff_c1 bpower hchi x, PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice hdiff]
    change d.gradientLp x = PParabolic.HilbertVec.ofVec (uV1.grad x) at hugx
    calc
      ((p.val-1+epsilon)/p.val *
          v (x,t)^((p.val-1+epsilon)/p.val-1) *
          phi (x,t)^((p.val-1+epsilon)/(1+epsilon))) • G (x,t) +
        ((p.val-1+epsilon)/(1+epsilon) *
          v (x,t)^((p.val-1+epsilon)/p.val) *
          phi (x,t)^((p.val-1+epsilon)/(1+epsilon)-1)) •
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (x,t) =
        ((p.val-1+epsilon)/p.val *
            (z t).val.fst x ^ ((p.val-1+epsilon)/p.val-1) *
            phi (x,t)^((p.val-1+epsilon)/(1+epsilon))) • (z t).val.snd x +
          ((z t).val.fst x)^((p.val-1+epsilon)/p.val) •
            PParabolic.FunctionSpaces.smoothSpatialGradient q x := by
              rw [← hv, ← hg, ← hag.2.2, ← hag.2.1, hqgrad, smul_smul]
              congr 2
              ring
      _ = (q x * deriv F ((z t).val.fst x)) • (z t).val.snd x +
          F ((z t).val.fst x) • PParabolic.FunctionSpaces.smoothSpatialGradient q x := by
            rw [← hag.2.2, ← hag.2.1]
            dsimp [q, chi, PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff]
            congr 2
            ring
      _ = d.gradientLp x := hdg.symm
      _ = PParabolic.HilbertVec.ofVec (uV1.grad x) := hugx
  have hzeroV : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure V, x ∉ K → uV1.toFun x = 0 := by
    filter_upwards [hvalueV] with x hx hxK
    rw [← hx]
    have hphiZero := hphiZeroAt hxK
    rw [hphiZero, Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one hbeta)), mul_zero]
  let zext := PParabolic.FunctionSpaces.Internal.CompactSobolev.zeroExtension p hV hK hKV uV1 hzeroV
  let uU : PParabolic.FunctionSpaces.W1pFunction U p.q :=
    { toFun := zext.toFun
      grad := zext.grad
      memLp := by
        simpa only [Measure.restrict_univ] using
          zext.memLp.mono_measure (Measure.restrict_mono (subset_univ U) le_rfl)
      gradMemLp := fun i => by
        simpa only [Measure.restrict_univ] using
          (zext.gradMemLp i).mono_measure (Measure.restrict_mono (subset_univ U) le_rfl)
      hasWeakGradient := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (subset_univ U)
        zext.hasWeakGradient }
  have hvalueVVolume : ∀ᵐ x ∂volume, x ∈ V →
      v (x,t)^((p.val-1+epsilon)/p.val) *
        phi (x,t)^((p.val-1+epsilon)/(1+epsilon)) = uV1.toFun x :=
    (ae_restrict_iff' hV.measurableSet).1 hvalueV
  have hvalueU :
      (fun x => v (x,t)^((p.val-1+epsilon)/p.val) *
        phi (x,t)^((p.val-1+epsilon)/(1+epsilon))) =ᵐ[volume.restrict U]
          uU.toFun := by
    apply (ae_restrict_iff' hU.measurableSet).2
    filter_upwards [hvalueVVolume] with x hx hxU
    by_cases hxV : x ∈ V
    · rw [hx hxV]
      simp [uU, zext, PParabolic.FunctionSpaces.Internal.CompactSobolev.zeroExtension, hxV]
    · have hxK : x ∉ K := fun hxk => hxV (hKV hxk)
      have hphiZero := hphiZeroAt hxK
      rw [hphiZero, Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one hbeta)), mul_zero]
      simp [uU, zext, PParabolic.FunctionSpaces.Internal.CompactSobolev.zeroExtension, hxV]
  have hzeroU : ∀ᵐ x ∂volume.restrict U, x ∉ K → uU.toFun x = 0 := by
    filter_upwards [hvalueU] with x hx hxK
    rw [← hx]
    have hphiZero := hphiZeroAt hxK
    rw [hphiZero, Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one hbeta)), mul_zero]
  obtain ⟨u, hu⟩ := PParabolic.FunctionSpaces.Internal.CompactSobolev.exists_w10p_of_compact_ae_support
    p hU hK hKU uU hzeroU
  have hgradVVolume : ∀ᵐ x ∂volume, x ∈ V →
      (fun x => ((p.val-1+epsilon)/p.val *
          v (x,t)^((p.val-1+epsilon)/p.val-1) *
          phi (x,t)^((p.val-1+epsilon)/(1+epsilon))) • G (x,t) +
        ((p.val-1+epsilon)/(1+epsilon) *
          v (x,t)^((p.val-1+epsilon)/p.val) *
          phi (x,t)^((p.val-1+epsilon)/(1+epsilon)-1)) •
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (x,t)) x =
        PParabolic.HilbertVec.ofVec (uV1.grad x) :=
    (ae_restrict_iff' hV.measurableSet).1 hgradV
  have hgradU :
      (fun x => ((p.val-1+epsilon)/p.val *
          v (x,t)^((p.val-1+epsilon)/p.val-1) *
          phi (x,t)^((p.val-1+epsilon)/(1+epsilon))) • G (x,t) +
        ((p.val-1+epsilon)/(1+epsilon) *
          v (x,t)^((p.val-1+epsilon)/p.val) *
          phi (x,t)^((p.val-1+epsilon)/(1+epsilon)-1)) •
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (x,t)) =ᵐ[volume.restrict U]
        (fun x => PParabolic.HilbertVec.ofVec (uU.grad x)) := by
    apply (ae_restrict_iff' hU.measurableSet).2
    filter_upwards [hgradVVolume] with x hx hxU
    by_cases hxV : x ∈ V
    · rw [hx hxV]
      simp [uU, zext, PParabolic.FunctionSpaces.Internal.CompactSobolev.zeroExtension, hxV]
    · have hxK : x ∉ K := fun hxk => hxV (hKV hxk)
      have hphiZero := hphiZeroAt hxK
      have hzeroPow : (0 : ℝ)^((p.val-1+epsilon)/(1+epsilon)) = 0 :=
        Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one hbeta))
      have hzeroPow' : (0 : ℝ)^((p.val-1+epsilon)/(1+epsilon)-1) = 0 :=
        Real.zero_rpow (ne_of_gt (by linarith only [hbeta]))
      rw [hphiZero, hzeroPow, hzeroPow']
      simp [uU, zext, PParabolic.FunctionSpaces.Internal.CompactSobolev.zeroExtension, hxV]
      ext i
      simp
  refine ⟨u, ?_, ?_⟩
  · exact hvalueU.trans (EventuallyEq.of_eq (congrArg PParabolic.FunctionSpaces.W1pFunction.toFun hu).symm)
  · exact hgradU.trans (EventuallyEq.of_eq
      (congrArg (fun g : PParabolic.Space n → PParabolic.Space n => fun x => PParabolic.HilbertVec.ofVec (g x))
        (congrArg PParabolic.FunctionSpaces.W1pFunction.grad hu).symm))

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_transformed_w10_slices_common_support {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) {D U K : Set (PParabolic.Space n)}
    {t0 T epsilon L : ℝ} {v phi : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D t0 T v G)
    (hT : t0 < T) (hU : IsOpen U) (hUD : U ⊆ D)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (he0 : -1 < epsilon) (_he1 : epsilon < 0)
    (hrange : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D t0 T, 1 ≤ v z ∧ v z ≤ L)
    (hphi : ContDiffOn ℝ 1 phi (univ ×ˢ Ioo t0 T))
    (hphi0 : ∀ x t, t ∈ Ioo t0 T → 0 ≤ phi (x,t))
    (hsupport : ∀ t ∈ Ioo t0 T, tsupport (fun x => phi (x,t)) ⊆ K) :
    ∀ᵐ t ∂volume.restrict (Ioo t0 T),
      ∃ u : PParabolic.FunctionSpaces.W10pFunction U p.q,
        (fun x => v (x,t)^((p.val-1+epsilon)/p.val) *
          phi (x,t)^((p.val-1+epsilon)/(1+epsilon))) =ᵐ[volume.restrict U]
            u.toW1pFunction.toFun ∧
        (fun x => ((p.val-1+epsilon)/p.val *
            v (x,t)^((p.val-1+epsilon)/p.val-1) *
            phi (x,t)^((p.val-1+epsilon)/(1+epsilon))) • G (x,t) +
          ((p.val-1+epsilon)/(1+epsilon) *
            v (x,t)^((p.val-1+epsilon)/p.val) *
            phi (x,t)^((p.val-1+epsilon)/(1+epsilon)-1)) •
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (x,t)) =ᵐ[volume.restrict U]
              (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) := by
  let δ : ℕ → ℝ := fun k => (T-t0)/((k:ℝ)+3)
  let a : ℕ → ℝ := fun k => t0 + δ k
  let c : ℕ → ℝ := fun k => T - δ k
  have hlen : 0 < T-t0 := by linarith
  have hdelta (k : ℕ) : 0 < δ k := by
    dsimp [δ]
    exact div_pos hlen (by positivity)
  have hleft (k : ℕ) : t0 < a k := by
    dsimp [a]
    linarith [hdelta k]
  have hright (k : ℕ) : c k < T := by
    dsimp [c]
    linarith [hdelta k]
  have hmiddle (k : ℕ) : a k < c k := by
    have hkden : 2 < (k:ℝ)+3 := by
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have hhalf : δ k < (T-t0)/2 := by
      dsimp [δ]
      rw [div_lt_div_iff₀ (by positivity : 0 < (k:ℝ)+3) (by norm_num : (0:ℝ) < 2)]
      nlinarith [hlen, hkden]
    dsimp [a,c]
    linarith
  have hwindow (k : ℕ) := Wiener.LocalEnergy.Degenerate.exists_transformed_w10_slices_window hn p hp h
    hU hUD hK hKU (hleft k) (hmiddle k) (hright k) he0 _he1 hrange hphi hphi0 hsupport
  have hwindowFull (k : ℕ) : ∀ᵐ t ∂volume, t ∈ Ioo (a k) (c k) →
      ∃ u : PParabolic.FunctionSpaces.W10pFunction U p.q,
        (fun x => v (x,t)^((p.val-1+epsilon)/p.val) *
          phi (x,t)^((p.val-1+epsilon)/(1+epsilon))) =ᵐ[volume.restrict U]
            u.toW1pFunction.toFun ∧
        (fun x => ((p.val-1+epsilon)/p.val *
            v (x,t)^((p.val-1+epsilon)/p.val-1) *
            phi (x,t)^((p.val-1+epsilon)/(1+epsilon))) • G (x,t) +
          ((p.val-1+epsilon)/(1+epsilon) *
            v (x,t)^((p.val-1+epsilon)/p.val) *
            phi (x,t)^((p.val-1+epsilon)/(1+epsilon)-1)) •
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (x,t)) =ᵐ[volume.restrict U]
              (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) := by
    exact (ae_restrict_iff' measurableSet_Ioo).1 (hwindow k)
  have hAllWindows : ∀ᵐ t ∂volume.restrict (Ioo t0 T), ∀ k : ℕ,
      t ∈ Ioo (a k) (c k) →
        ∃ u : PParabolic.FunctionSpaces.W10pFunction U p.q,
          (fun x => v (x,t)^((p.val-1+epsilon)/p.val) *
            phi (x,t)^((p.val-1+epsilon)/(1+epsilon))) =ᵐ[volume.restrict U]
              u.toW1pFunction.toFun ∧
          (fun x => ((p.val-1+epsilon)/p.val *
              v (x,t)^((p.val-1+epsilon)/p.val-1) *
              phi (x,t)^((p.val-1+epsilon)/(1+epsilon))) • G (x,t) +
            ((p.val-1+epsilon)/(1+epsilon) *
              v (x,t)^((p.val-1+epsilon)/p.val) *
              phi (x,t)^((p.val-1+epsilon)/(1+epsilon)-1)) •
              PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (x,t)) =ᵐ[volume.restrict U]
                (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) := by
    apply ae_all_iff.mpr
    intro k
    exact ae_mono Measure.restrict_le_self (hwindowFull k)
  have hcover (t : ℝ) (ht : t ∈ Ioo t0 T) :
      ∃ k : ℕ, t ∈ Ioo (a k) (c k) := by
    have hmargin : 0 < min (t-t0) (T-t) := by
      exact lt_min (by linarith [ht.1]) (by linarith [ht.2])
    let margin : ℝ := min (t-t0) (T-t)
    have hmargin' : 0 < margin := hmargin
    obtain ⟨k, hk⟩ := exists_nat_gt ((T-t0)/margin)
    have hkden : (T-t0)/margin < (k:ℝ)+3 := by
      have hk' : (T-t0)/margin < (k:ℝ) := by exact_mod_cast hk
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      dsimp [margin]
      linarith
    have hprod : T-t0 < margin*((k:ℝ)+3) := by
      have hdiv := (div_lt_iff₀ hmargin').1 hkden
      nlinarith [hdiv]
    have hdeltaSmall : δ k < margin := by
      dsimp [δ]
      apply (div_lt_iff₀ (by positivity : (0:ℝ) < (k:ℝ)+3)).2
      nlinarith [hprod]
    have hleftt : a k < t := by
      dsimp [a]
      dsimp [margin] at hdeltaSmall
      have hml : min (t-t0) (T-t) ≤ t-t0 := min_le_left _ _
      linarith
    have htright : t < c k := by
      dsimp [c]
      dsimp [margin] at hdeltaSmall
      have hmr : min (t-t0) (T-t) ≤ T-t := min_le_right _ _
      linarith
    exact ⟨k, ⟨hleftt, htright⟩⟩
  filter_upwards [hAllWindows, ae_restrict_mem measurableSet_Ioo] with t htAll ht
  obtain ⟨k, htk⟩ := hcover t ht
  exact htAll k htk

end Wiener.LocalEnergy.Degenerate
