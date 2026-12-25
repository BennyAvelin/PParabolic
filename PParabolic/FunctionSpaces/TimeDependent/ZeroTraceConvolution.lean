/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Analysis.SmoothApproximation.SpatialSectionsNorm
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialSymmetricAdmissibility
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonFutureGradientIdentities
import PParabolic.Capacity.Infrastructure.Necessity.SymmetricTimePairingCancellation
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.SobolevZeroViews
import PParabolic.GeneralReference.CapacityDatum
import PParabolic.GeneralReference.CompactObstacle
import PParabolic.GeneralReference.HasZeroReferenceValues

public import PParabolic.Equation.Weak.RawOpen

import PParabolic.FunctionSpaces.TimeDependent.SymmetricConvolution

/-! Symmetric convolution estimates and zero-trace profiles on time intervals. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open ContinuousLinearMap
open MeasureTheory Set Filter ContinuousLinearMap
open Set Filter MeasureTheory
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Convolution
open scoped ENNReal Topology
open scoped ENNReal Topology Convolution

namespace PParabolic.FunctionSpaces.Evolution

/-- On an open spatial domain, convolving an L^p zero-trace profile on the time ray with a smooth
compactly supported kernel gives a smooth Banach-valued function on the full time line. -/
private theorem zero_trace_kernel_profile_contDiff {n : ℕ}
    (p : Exponent) {D : Set (Space n)} (hD : IsOpen D) (b : ℝ)
    (w : ℝ → FunctionSpaces.ZeroTraceClass p hD)
    (hw : MemLp w p.q (volume.restrict (Ioi b)))
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hcκ : HasCompactSupport κ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun t => ∫ u in Ioi b, κ (t-u) • w u) := by
  let w0 : ℝ → FunctionSpaces.ZeroTraceClass p hD := (Ioi b).indicator w
  have hw0 : MemLp w0 p.q volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).2 hw
  have hloc : LocallyIntegrable w0 volume := hw0.locallyIntegrable Fact.out
  let L : FunctionSpaces.ZeroTraceClass p hD →L[ℝ]
      ℝ →L[ℝ] FunctionSpaces.ZeroTraceClass p hD := (lsmul ℝ ℝ).flip
  have hc := hcκ.contDiff_convolution_right L hloc hκ
  have heq : (fun t => ∫ u in Ioi b, κ (t-u) • w u) = w0 ⋆[L, volume] κ := by
    funext t
    rw [← integral_indicator measurableSet_Ioi]
    change (∫ u, (Ioi b).indicator (fun u => κ (t-u) • w u) u) =
      ∫ u, κ (t-u) • w0 u
    apply integral_congr_ae
    filter_upwards with u
    by_cases hu : u ∈ Ioi b <;> simp [w0, hu]
  rw [heq]
  exact hc

end PParabolic.FunctionSpaces.Evolution
end

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology Convolution

namespace PParabolic.FunctionSpaces.Evolution

/-- A bounded-open zero-trace
profile and its actual raw gradient yield global Lp bounds for their zero
extensions and for the first and second smooth compact-kernel time averages. -/
theorem memLp_symmetric_kernel_profile {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (b : ℝ)
    (u : Space n × ℝ → ℝ) (H : Space n × ℝ → HilbertVec n)
    (hraw : IsWeakSupersolutionWith p (D ×ˢ Ioi b) u H)
    (hEnergy : Integrable (fun z => ‖H z‖ ^ p.val)
      (volume.restrict (D ×ˢ Ioi b)))
    (w : ℝ → FunctionSpaces.ZeroTraceClass p hD)
    (hw : MemLp w p.q (volume.restrict (Ioi b)))
    (hwval : ∀ᵐ t ∂volume.restrict (Ioi b),
      ((w t).val.fst : Space n → ℝ) =ᵐ[
        FunctionSpaces.spatialMeasure D] fun x => u (x,t))
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hcκ : HasCompactSupport κ) (hκnonneg : ∀ t, 0 ≤ κ t)
    (hκmass : ∫ t, κ t = 1) :
    let μ := FunctionSpaces.spatialMeasure D
    let EP : Space n × ℝ → ℝ := fun z => if b < z.2 then u z else 0
    let EH : Space n × ℝ → HilbertVec n := fun z => if b < z.2 then H z else 0
    let V : Space n × ℝ → ℝ := fun z => ∫ s : ℝ,
      κ (z.2-s) • EP (z.1,s)
    let G : Space n × ℝ → HilbertVec n := fun z => ∫ s : ℝ,
      κ (z.2-s) • EH (z.1,s)
    let VV : Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      κ (z.2-t) • V (z.1,t)
    let GG : Space n × ℝ → HilbertVec n := fun z => ∫ t : ℝ,
      κ (z.2-t) • G (z.1,t)
    MemLp EP p.q (μ.prod volume) ∧
    MemLp EH p.q (μ.prod volume) ∧
    MemLp V p.q (μ.prod volume) ∧
    MemLp G p.q (μ.prod volume) ∧
    MemLp VV p.q (μ.prod volume) ∧
    MemLp GG p.q (μ.prod volume) := by
  classical
  let μ : Measure (Space n) := FunctionSpaces.spatialMeasure D
  let ν : Measure ℝ := volume.restrict (Ioi b)
  let EP : Space n × ℝ → ℝ := fun z => if b < z.2 then u z else 0
  let EH : Space n × ℝ → HilbertVec n := fun z => if b < z.2 then H z else 0
  let V : Space n × ℝ → ℝ := fun z => ∫ s : ℝ, κ (z.2-s) • EP (z.1,s)
  let G : Space n × ℝ → HilbertVec n := fun z => ∫ s : ℝ, κ (z.2-s) • EH (z.1,s)
  let VV : Space n × ℝ → ℝ := fun z => ∫ t : ℝ, κ (z.2-t) • V (z.1,t)
  let GG : Space n × ℝ → HilbertVec n := fun z => ∫ t : ℝ, κ (z.2-t) • G (z.1,t)
  let U : Set (Space n × ℝ) := D ×ˢ Ioi b
  have hμ : μ.prod ν = volume.restrict U := by
    change (volume.restrict D).prod (volume.restrict (Ioi b)) =
      volume.restrict (D ×ˢ Ioi b)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  let Lval : FunctionSpaces.ZeroTraceClass p hD →L[ℝ]
      Lp ℝ p.q μ :=
    (WithLp.fstL p.q ℝ _ _).comp (FunctionSpaces.zeroTraceGraph p hD).subtypeL
  have hwv : MemLp (fun t => (w t).val.fst) p.q ν := Lval.comp_memLp' hw
  have huMeas : AEStronglyMeasurable u (μ.prod ν) := by
    rw [hμ]
    exact hraw.1.1
  have hPnorm := PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections
    p.q_lt_top.ne huMeas (fun t => (w t).val.fst) hwval
  have huMem : MemLp u p.q (μ.prod ν) := by
    rw [memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero, hPnorm]
    exact hwv.eLpNorm_lt_top
  have hHMemU : MemLp H p.q (volume.restrict U) := by
    apply (integrable_norm_rpow_iff hraw.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hEnergy
  have hHMem : MemLp H p.q (μ.prod ν) := by
    rw [hμ]
    exact hHMemU
  let S : Set (Space n × ℝ) := univ ×ˢ Ioi b
  have hmeasure : (μ.prod volume).restrict S = μ.prod ν := by
    rw [← Measure.prod_restrict (μ := μ) (ν := volume)
      (s := univ) (t := Ioi b)]
    simp only [Measure.restrict_univ]
    rfl
  have huExt : MemLp (S.indicator u) p.q (μ.prod volume) := by
    rw [memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioi).nullMeasurableSet,
      hmeasure]
    exact huMem
  have hHExt : MemLp (S.indicator H) p.q (μ.prod volume) := by
    rw [memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioi).nullMeasurableSet,
      hmeasure]
    exact hHMem
  have hEP : MemLp EP p.q (μ.prod volume) := by
    change MemLp (fun z => if b < z.2 then u z else 0) p.q (μ.prod volume)
    have he : S.indicator u = fun z => if b < z.2 then u z else 0 := by
      funext z
      by_cases hz : b < z.2 <;> simp [S, hz]
    rw [← he]
    exact huExt
  have hEH : MemLp EH p.q (μ.prod volume) := by
    change MemLp (fun z => if b < z.2 then H z else 0) p.q (μ.prod volume)
    have he : S.indicator H = fun z => if b < z.2 then H z else 0 := by
      funext z
      by_cases hz : b < z.2 <;> simp [S, hz]
    rw [← he]
    exact hHExt
  have hshift {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (F : Space n × ℝ → X) :
      (fun z : Space n × ℝ => ∫ s : ℝ, κ (z.2-s) • F (z.1,s)) =
        (fun z => ∫ s : ℝ, κ s • F (z.1,z.2-s)) := by
    funext z
    simpa only [sub_sub_cancel] using
      (integral_sub_left_eq_self
        (fun s : ℝ => κ s • F (z.1,z.2-s)) volume z.2)
  have hV : MemLp V p.q (μ.prod volume) := by
    rw [show V = fun z => ∫ s : ℝ, κ s • EP (z.1,z.2-s) from hshift EP]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution
      μ p hEP hκ.continuous hcκ hκnonneg hκmass).1
  have hG : MemLp G p.q (μ.prod volume) := by
    rw [show G = fun z => ∫ s : ℝ, κ s • EH (z.1,z.2-s) from hshift EH]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution
      μ p hEH hκ.continuous hcκ hκnonneg hκmass).1
  have hVV : MemLp VV p.q (μ.prod volume) := by
    change MemLp (fun z => ∫ t : ℝ, κ (z.2-t) • V (z.1,t)) p.q
      (μ.prod volume)
    rw [hshift V]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution
      μ p hV hκ.continuous hcκ hκnonneg hκmass).1
  have hGG : MemLp GG p.q (μ.prod volume) := by
    change MemLp (fun z => ∫ t : ℝ, κ (z.2-t) • G (z.1,t)) p.q
      (μ.prod volume)
    rw [hshift G]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution
      μ p hG hκ.continuous hcκ hκnonneg hκmass).1
  exact ⟨hEP, hEH, hV, hG, hVV, hGG⟩

/-- The literal double temporal
convolution of a source profile and its raw gradient has zero-trace slices on
every time section, with the corresponding weak spatial gradient. -/
theorem symmetric_kernel_zeroTrace_profile {n : ℕ}
    (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (b : ℝ)
    (u : Space n × ℝ → ℝ) (H : Space n × ℝ → HilbertVec n)
    (hraw : IsWeakSupersolutionWith p (D ×ˢ Ioi b) u H)
    (hEnergy : Integrable (fun z => ‖H z‖ ^ p.val)
      (volume.restrict (D ×ˢ Ioi b)))
    (w : ℝ → FunctionSpaces.ZeroTraceClass p hD)
    (hw : MemLp w p.q (volume.restrict (Ioi b)))
    (hwval : ∀ᵐ t ∂volume.restrict (Ioi b),
      ((w t).val.fst : Space n → ℝ) =ᵐ[
        FunctionSpaces.spatialMeasure D] fun x => u (x,t))
    (hwgrad : ∀ᵐ t ∂volume.restrict (Ioi b),
      ((w t).val.snd : Space n → HilbertVec n) =ᵐ[
        FunctionSpaces.spatialMeasure D] fun x => H (x,t))
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hcκ : HasCompactSupport κ) (hκnonneg : ∀ t, 0 ≤ κ t)
    (hκmass : ∫ t, κ t = 1) :
    let μ := FunctionSpaces.spatialMeasure D
    let EP : Space n × ℝ → ℝ := fun z => if b < z.2 then u z else 0
    let EH : Space n × ℝ → HilbertVec n := fun z => if b < z.2 then H z else 0
    let V : Space n × ℝ → ℝ := fun z => ∫ s : ℝ,
      κ (z.2-s) • EP (z.1,s)
    let G : Space n × ℝ → HilbertVec n := fun z => ∫ s : ℝ,
      κ (z.2-s) • EH (z.1,s)
    let VV : Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      κ (z.2-t) • V (z.1,t)
    let GG : Space n × ℝ → HilbertVec n := fun z => ∫ t : ℝ,
      κ (z.2-t) • G (z.1,t)
    MemLp EP p.q (μ.prod volume) ∧
    MemLp EH p.q (μ.prod volume) ∧
    MemLp V p.q (μ.prod volume) ∧
    MemLp G p.q (μ.prod volume) ∧
    MemLp VV p.q (μ.prod volume) ∧
    MemLp GG p.q (μ.prod volume) ∧
    (∀ t : ℝ, ∃ W : FunctionSpaces.ZeroTraceClass p hD,
      ((W.val.fst : Space n → ℝ) =ᵐ[μ] fun x => VV (x,t)) ∧
      ((W.val.snd : Space n → HilbertVec n) =ᵐ[μ] fun x => GG (x,t)) ∧
      FunctionSpaces.HasWeakGradientOn D (fun x => VV (x,t))
        (fun x i => (GG (x,t)) i)) := by
  classical
  let μ : Measure (Space n) := FunctionSpaces.spatialMeasure D
  let ν : Measure ℝ := volume.restrict (Ioi b)
  let EP : Space n × ℝ → ℝ := fun z => if b < z.2 then u z else 0
  let EH : Space n × ℝ → HilbertVec n := fun z => if b < z.2 then H z else 0
  let V : Space n × ℝ → ℝ := fun z => ∫ s : ℝ, κ (z.2-s) • EP (z.1,s)
  let G : Space n × ℝ → HilbertVec n := fun z => ∫ s : ℝ, κ (z.2-s) • EH (z.1,s)
  let VV : Space n × ℝ → ℝ := fun z => ∫ t : ℝ, κ (z.2-t) • V (z.1,t)
  let GG : Space n × ℝ → HilbertVec n := fun z => ∫ t : ℝ, κ (z.2-t) • G (z.1,t)
  let U : Set (Space n × ℝ) := D ×ˢ Ioi b
  let Lgrad : FunctionSpaces.ZeroTraceClass p hD →L[ℝ]
      Lp (HilbertVec n) p.q μ :=
    (WithLp.sndL p.q ℝ _ _).comp (FunctionSpaces.zeroTraceGraph p hD).subtypeL
  have hwg : MemLp (fun t => (w t).val.snd) p.q ν := Lgrad.comp_memLp' hw
  have hμ : μ.prod ν = volume.restrict U := by
    change (volume.restrict D).prod (volume.restrict (Ioi b)) =
      volume.restrict (D ×ˢ Ioi b)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have huMeas : AEStronglyMeasurable u (μ.prod ν) := by
    rw [hμ]
    exact hraw.1.1
  have hHMeas : AEStronglyMeasurable H (μ.prod ν) := by
    rw [hμ]
    exact hraw.1.2.1
  have huMem : MemLp u p.q (μ.prod ν) := by
    let Lval : FunctionSpaces.ZeroTraceClass p hD →L[ℝ] Lp ℝ p.q μ :=
      (WithLp.fstL p.q ℝ _ _).comp
        (FunctionSpaces.zeroTraceGraph p hD).subtypeL
    have hwv : MemLp (fun t => (w t).val.fst) p.q ν := Lval.comp_memLp' hw
    have heq := PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections
      p.q_lt_top.ne huMeas (fun t => (w t).val.fst) hwval
    rw [memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero, heq]
    exact hwv.eLpNorm_lt_top
  have hHMem : MemLp H p.q (μ.prod ν) := by
    have hU : MemLp H p.q (volume.restrict U) := by
      apply (integrable_norm_rpow_iff hraw.1.2.1
        p.q_ne_zero p.q_lt_top.ne).mp
      simpa only [p.q_toReal] using hEnergy
    rw [hμ]
    exact hU
  have hlp := PParabolic.FunctionSpaces.Evolution.memLp_symmetric_kernel_profile p hD b u H hraw
    hEnergy w hw hwval κ hκ hcκ hκnonneg hκmass
  rcases hlp with ⟨hEP, hEH, hV, hG, hVV, hGG⟩
  have hW1cont : ContDiff ℝ (⊤ : ℕ∞)
      (fun t => ∫ s in Ioi b, κ (t-s) • w s) :=
    PParabolic.FunctionSpaces.Evolution.zero_trace_kernel_profile_contDiff p hD b w hw κ hκ hcκ
  have hW1 : ∀ t : ℝ, ∃ W : FunctionSpaces.ZeroTraceClass p hD,
      W = ∫ s in Ioi b, κ (t-s) • w s ∧
      ((W.val.fst : Space n → ℝ) =ᵐ[μ]
        fun x => ∫ s in Ioi b, κ (t-s) * u (x,s)) ∧
      ((W.val.snd : Space n → HilbertVec n) =ᵐ[μ]
        fun x => ∫ s in Ioi b, κ (t-s) • H (x,s)) := by
    intro t
    let k : ℝ → ℝ := fun s => κ (t-s)
    have hkcont : Continuous k := hκ.continuous.comp
      (continuous_const.sub continuous_id)
    have hkcompact : HasCompactSupport k :=
      hcκ.comp_homeomorph (Homeomorph.subLeft t)
    have hk : MemLp k p.dual.q ν := hkcont.memLp_of_hasCompactSupport hkcompact
    let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
    have hkw : MemLp (fun s => k s • w s) 1 ν := hk.smul hw
    have hki : Integrable (fun s => k s • w s) ν :=
      memLp_one_iff_integrable.mp hkw
    have hkprod : MemLp (fun z : Space n × ℝ => k z.2)
        p.dual.q (μ.prod ν) := hk.comp_snd μ
    have huPair : Integrable (fun z : Space n × ℝ =>
        k z.2 * u (z.1,z.2)) (μ.prod ν) := by
      have hi := hkprod.integrable_mul huMem
      change Integrable (fun z => k z.2 * u (z.1,z.2)) (μ.prod ν) at hi
      exact hi
    have hHPair : Integrable (fun z : Space n × ℝ =>
        k z.2 • H (z.1,z.2)) (μ.prod ν) := by
      have hnorm := hHMem.norm.integrable_mul hkprod.norm
      have hmeas := hkprod.aestronglyMeasurable.smul hHMeas
      apply hnorm.mono' hmeas
      filter_upwards with z
      change ‖k z.2 • H (z.1,z.2)‖ ≤ _
      simp [norm_smul, mul_comm]
    have hsec : ∀ᵐ s ∂ν,
        (((k s • w s).val.fst : Space n → ℝ) =ᵐ[μ]
          fun x => k s * u (x,s)) ∧
        (((k s • w s).val.snd : Space n → HilbertVec n) =ᵐ[μ]
          fun x => k s • H (x,s)) := by
      filter_upwards [hwval, hwgrad] with s hvs hgs
      constructor
      · filter_upwards [Lp.coeFn_smul (k s) (w s).val.fst, hvs]
          with x hx hy
        change (k s • (w s).val.fst) x = k s * u (x,s)
        rw [hx, Pi.smul_apply, hy, smul_eq_mul]
      · filter_upwards [Lp.coeFn_smul (k s) (w s).val.snd, hgs]
          with x hx hy
        change (k s • (w s).val.snd) x = k s • H (x,s)
        rw [hx, Pi.smul_apply, hy]
    obtain ⟨W, hW, hWval, hWgrad, _hweak⟩ :=
      PParabolic.Capacity.Internal.Necessity.zeroTrace_integral_of_raw_sections
        p hD hDb ν (fun s => k s • w s) hki
        (fun z => k z.2 * u (z.1,z.2)) (fun z => k z.2 • H (z.1,z.2))
        huPair hHPair hsec
    have hval' : (W.val.fst : Space n → ℝ) =ᵐ[μ]
        fun x => ∫ s in Ioi b, κ (t-s) * u (x,s) := by
      simpa [k] using hWval
    have hgrad' : (W.val.snd : Space n → HilbertVec n) =ᵐ[μ]
        fun x => ∫ s in Ioi b, κ (t-s) • H (x,s) := by
      simpa [k] using hWgrad
    exact ⟨W, by simpa [k] using hW, hval', hgrad'⟩
  refine ⟨hEP, hEH, hV, hG, hVV, hGG, ?_⟩
  intro t
  let k : ℝ → ℝ := fun s => κ (t-s)
  let W1 : ℝ → FunctionSpaces.ZeroTraceClass p hD :=
    fun s => ∫ v in Ioi b, κ (s-v) • w v
  have hW1val (s : ℝ) : (W1 s).val.fst =ᵐ[μ]
      fun x => V (x,s) := by
    obtain ⟨W, hW, hv, _⟩ := hW1 s
    have he (x : Space n) :
        (∫ v in Ioi b, κ (s-v) * u (x,v)) = V (x,s) := by
      dsimp [V, EP]
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards with v
      by_cases hv : b < v <;> simp [hv]
    have hW1eq : W1 s = W := by simpa [W1] using hW.symm
    rw [hW1eq]
    exact hv.trans (Eventually.of_forall he)
  have hW1grad (s : ℝ) : (W1 s).val.snd =ᵐ[μ]
      fun x => G (x,s) := by
    obtain ⟨W, hW, _, hg⟩ := hW1 s
    have he (x : Space n) :
        (∫ v in Ioi b, κ (s-v) • H (x,v)) = G (x,s) := by
      dsimp [G, EH]
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards with v
      by_cases hv : b < v <;> simp [hv]
    have hW1eq : W1 s = W := by simpa [W1] using hW.symm
    rw [hW1eq]
    exact hg.trans (Eventually.of_forall he)
  have hkcont : Continuous k := hκ.continuous.comp
    (continuous_const.sub continuous_id)
  have hkcompact : HasCompactSupport k :=
    hcκ.comp_homeomorph (Homeomorph.subLeft t)
  have hqcont : Continuous (fun s => k s • W1 s) :=
    hkcont.smul hW1cont.continuous
  have hqcompact : HasCompactSupport (fun s => k s • W1 s) :=
    hkcompact.smul_right
  have hqint : Integrable (fun s => k s • W1 s) volume :=
    hqcont.integrable_of_hasCompactSupport hqcompact
  have hkLp : MemLp k p.dual.q volume :=
    hkcont.memLp_of_hasCompactSupport hkcompact
  have hkprod : MemLp (fun z : Space n × ℝ => k z.2)
      p.dual.q (μ.prod volume) := hkLp.comp_snd μ
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hVPair : Integrable (fun z : Space n × ℝ =>
      k z.2 * V (z.1,z.2)) (μ.prod volume) := by
    have hi := hkprod.integrable_mul hV
    change Integrable (fun z => k z.2 * V (z.1,z.2)) (μ.prod volume) at hi
    exact hi
  have hGPair : Integrable (fun z : Space n × ℝ =>
      k z.2 • G (z.1,z.2)) (μ.prod volume) := by
    have hnorm := hG.norm.integrable_mul hkprod.norm
    have hmeas := hkprod.aestronglyMeasurable.smul hG.aestronglyMeasurable
    apply hnorm.mono' hmeas
    filter_upwards with z
    change ‖k z.2 • G (z.1,z.2)‖ ≤
      ‖G (z.1,z.2)‖ * ‖k z.2‖
    rw [norm_smul]
    exact le_of_eq (mul_comm _ _)
  have hsec : ∀ᵐ s ∂volume,
      (((k s • W1 s).val.fst : Space n → ℝ) =ᵐ[μ]
        fun x => k s * V (x,s)) ∧
      (((k s • W1 s).val.snd : Space n → HilbertVec n) =ᵐ[μ]
        fun x => k s • G (x,s)) := by
    filter_upwards with s
    constructor
    · filter_upwards [Lp.coeFn_smul (k s) (W1 s).val.fst, hW1val s]
        with x hx hv
      change (k s • (W1 s).val.fst) x = k s * V (x,s)
      rw [hx, Pi.smul_apply, hv, smul_eq_mul]
    · filter_upwards [Lp.coeFn_smul (k s) (W1 s).val.snd, hW1grad s]
        with x hx hg
      change (k s • (W1 s).val.snd) x = k s • G (x,s)
      rw [hx, Pi.smul_apply, hg]
  obtain ⟨W, _hW, hWval, hWgrad, hweak⟩ :=
    PParabolic.Capacity.Internal.Necessity.zeroTrace_integral_of_raw_sections
      p hD hDb volume (fun s => k s • W1 s) hqint
      (fun z => k z.2 * V (z.1,z.2)) (fun z => k z.2 • G (z.1,z.2))
      hVPair hGPair hsec
  have hval : (W.val.fst : Space n → ℝ) =ᵐ[μ] fun x => VV (x,t) := by
    simpa [VV, k, smul_eq_mul] using hWval
  have hgrad : (W.val.snd : Space n → HilbertVec n) =ᵐ[μ]
      fun x => GG (x,t) := by
    simpa [GG, k] using hWgrad
  exact ⟨W, hval, hgrad, hweak⟩

end PParabolic.FunctionSpaces.Evolution
