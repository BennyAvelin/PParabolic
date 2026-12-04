/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.HasZeroReferenceValues
public import PParabolic.Equation.Weak.Basic.Profiles
import PParabolic.FunctionSpaces.TimeDependent.IntervalTransport
import PParabolic.Equation.Evolution.FluxProductBounds
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.FunctionSpaces.Sobolev.BochnerFoundations.SobolevApplications
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceGraphGradientBound
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
import PParabolic.Supersolutions.Continuation.ZeroTraceLimit

/-!
Proof-specific finite-horizon compactness for the selected clipped penalty family.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate

private theorem memLp_global_restrict_time {X : Type*} [NormedAddCommGroup X]
    {p : ℝ≥0∞} {b T : ℝ} (f : ℝ → X)
    (hf : MemLp f p (volume.restrict (Ioi b))) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) p
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hsub : Ioo b T ⊆ Ioi b := fun _ ht => ht.1
  have hi : MemLp f p (volume.restrict (Ioo b T)) :=
    hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  rw [← map_comap_subtype_coe measurableSet_Ioo,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff] at hi
  exact hi

private theorem zero_trace_profile_on_time {n : ℕ} (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T : ℝ) (_hT : b < T)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hzero : PParabolic.GeneralReference.HasZeroReferenceValues p D b u)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T u G) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time b T →
        PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => G (x,t.val)) := by
  obtain ⟨w, hwMem, hwval⟩ := hzero.2.1
  have hwMemT := memLp_global_restrict_time (p := p.q) (b := b) (T := T) w hwMem
  obtain ⟨z, hzMem, hzshare⟩ :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile
      D.geometry.1 D.geometry.2.2.1 henergy
  have hwvalIoo : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,t) := by
    filter_upwards [hwval.filter_mono (ae_mono
      (Measure.restrict_mono (show Ioo b T ⊆ Ioi b from fun _ ht => ht.1) le_rfl))]
      with t ht
    exact ht
  have hwvalSub := (ae_restrict_iff_subtype measurableSet_Ioo).mp hwvalIoo
  have hwvalT : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((w t.val).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,t.val) := by
    simpa [PParabolic.FunctionSpaces.Evolution.timeMeasure,
      PParabolic.FunctionSpaces.Evolution.Time] using hwvalSub
  have hzshareSub := (ae_restrict_iff_subtype measurableSet_Ioo).mp hzshare
  have hzshareT : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (((z t.val).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,t.val)) ∧
      (((z t.val).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => G (x,t.val)) := by
    simpa [PParabolic.FunctionSpaces.Evolution.timeMeasure,
      PParabolic.FunctionSpaces.Evolution.Time] using hzshareSub
  have hclass : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p D.geometry.1 (w t.val) = z t.val := by
    filter_upwards [hwvalT, hzshareT] with t hwt hzt
    apply PParabolic.Sobolev.value_injective p D.geometry.1
    apply Lp.ext
    exact hwt.trans hzt.1.symm
  have hwgradT : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((w t.val).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => G (x,t.val) := by
    filter_upwards [hclass, hzshareT] with t hwt hzt
    have hsnd : (w t.val).val.snd = (z t.val).val.snd := by
      have hsnd := congrArg (fun y : PParabolic.Sobolev p D.geometry.1 => y.val.snd) hwt
      change (w t.val).val.snd = (z t.val).val.snd at hsnd
      exact hsnd
    filter_upwards [hzt.2] with x hx
    exact (congrArg (fun f : Lp (PParabolic.HilbertVec n) p.q
      (PParabolic.FunctionSpaces.spatialMeasure D.carrier) => f x) hsnd).trans hx
  exact ⟨fun t => w t.val, hwMemT, hwvalT, hwgradT⟩

private theorem zero_trace_profile_norm_bound {n : ℕ} [NeZero n]
    (p : PParabolic.Exponent) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (C : ℝ) (hC : 0 ≤ C)
    (hprofile : ∀ w : PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1,
      ‖w‖ ≤ C * ‖w.val.snd‖)
    (b T E : ℝ) (hE : 0 ≤ E)
    (w : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1)
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : MemLp G p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T))
    (hGenergy : (∫ y in D.carrier ×ˢ Ioo b T, ‖G y‖ ^ p.val) ≤ E)
    (hwgrad : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => G (x,t.val)) :
      ‖hw.toLp w‖ ≤ C * (E ^ p.val⁻¹) := by
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T
  have hGtime : MemLp (fun y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T => G (y.1,y.2.val)) p.q μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hG
  obtain ⟨e, he⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
      D.geometry.2.2.1 b T (E := PParabolic.HilbertVec n) p
  let g := e (hGtime.toLp (fun y : PParabolic.Space n ×
    PParabolic.FunctionSpaces.Evolution.Time b T => G (y.1,y.2.val)))
  have hGae : ∀ᵐ y ∂μ, G (y.1,y.2.val) =
      hGtime.toLp (fun y : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b T => G (y.1,y.2.val)) y := by
    filter_upwards [hGtime.coeFn_toLp] with y hy
    exact hy.symm
  have hGsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        fun x => hGtime.toLp (fun y : PParabolic.Space n ×
          PParabolic.FunctionSpaces.Evolution.Time b T => G (y.1,y.2.val)) (x,t) := by
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
      (μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier)
      (ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      (by simpa [μ, PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using hGae)
  have hgrad : (fun t => (hw.toLp w t).val.snd) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure b T] g := by
    filter_upwards [hwgrad, he.1 (hGtime.toLp (fun y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T => G (y.1,y.2.val))), hGsections,
      hw.coeFn_toLp] with t hwt hgt hGsec hwtlp
    apply Lp.ext
    filter_upwards [hwt, hgt, hGsec] with x hx hgx hGx
    rw [hwtlp]
    exact hx.trans (hGx.trans hgx.symm)
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T =
      volume.restrict (D.carrier ×ˢ Ioo b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hGenergyRaw : (∫ y, ‖G y‖ ^ p.val
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T) ≤ E := by
    rw [hμ]
    exact hGenergy
  have hGint : (∫ y, ‖(fun y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T => G (y.1,y.2.val)) y‖ ^ p.val ∂μ) ≤ E := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
      D.carrier b T (fun y => ‖G y‖ ^ p.val)]
    exact hGenergyRaw
  have hGnorm := PParabolic.Equation.Internal.eLpNorm_le_of_integral_norm_rpow_le
    p hGtime hGint
  have hgnorm : ‖g‖ ≤ E ^ p.val⁻¹ := by
    calc
      ‖g‖ = ‖hGtime.toLp (fun y : PParabolic.Space n ×
          PParabolic.FunctionSpaces.Evolution.Time b T => G (y.1,y.2.val))‖ := e.norm_map _
      _ = (eLpNorm (fun y : PParabolic.Space n ×
          PParabolic.FunctionSpaces.Evolution.Time b T => G (y.1,y.2.val)) p.q μ).toReal :=
        Lp.norm_toLp _ hGtime
      _ ≤ (ENNReal.ofReal (E ^ p.val⁻¹)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hGnorm
      _ = E ^ p.val⁻¹ := ENNReal.toReal_ofReal (Real.rpow_nonneg hE _)
  have htimebound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ‖hw.toLp w t‖ ≤ C * ‖g t‖ := by
    filter_upwards [hw.coeFn_toLp, hgrad] with t hwt hgt
    have hgt' := hgt
    rw [hwt] at hgt'
    rw [hwt]
    calc
      ‖w t‖ ≤ C * ‖(w t).val.snd‖ := hprofile (w t)
      _ = C * ‖g t‖ := by rw [hgt']
  have hnorm := Lp.norm_le_mul_norm_of_ae_le_mul htimebound
  calc
    ‖hw.toLp w‖ ≤ C * ‖g‖ := hnorm
    _ ≤ C * (E ^ p.val⁻¹) := mul_le_mul_of_nonneg_left hgnorm hC

private theorem dominated_value_Lp_limit {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    (p : PParabolic.Exponent) (a : ℝ) (ha : 0 ≤ a)
    (u : ℕ → α → ℝ) (U : α → ℝ)
    (huBound : ∀ j z, 0 ≤ u j z ∧ u j z ≤ a)
    (hUboundAE : ∀ᵐ z ∂μ, ‖U z‖ ≤ a)
    (huMem : ∀ j, MemLp (u j) p.q μ)
    (huLimit : ∀ᵐ z ∂μ,
      Tendsto (fun j => u j z) atTop (𝓝 (U z))) :
    ∃ hU : MemLp U p.q μ,
      Tendsto (fun j => (huMem j).toLp (u j)) atTop (𝓝 (hU.toLp U)) := by
  classical
  have hUasm : AEStronglyMeasurable U μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (huMem j).aestronglyMeasurable) huLimit
  have hUmem : MemLp U p.q μ := MemLp.of_bound hUasm a hUboundAE
  have hpowLimit : Tendsto
      (fun j => ∫ z, ‖u j z - U z‖ ^ p.val ∂μ) atTop (𝓝 0) := by
    let F : ℕ → α → ℝ := fun j z => ‖u j z - U z‖ ^ p.val
    let B : α → ℝ := fun _ => (2*a) ^ p.val
    have hFmeas : ∀ j, AEStronglyMeasurable (F j) μ := by
      intro j
      exact (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable
        ((huMem j).aestronglyMeasurable.sub hUasm).norm
    have hBint : Integrable B μ := by
      dsimp [B]
      exact integrable_const _
    have hFbound : ∀ j, ∀ᵐ z ∂μ, ‖F j z‖ ≤ B z := by
      intro j
      filter_upwards [hUboundAE] with z hUz
      dsimp [F, B]
      calc
        ‖‖u j z - U z‖ ^ p.val‖ = ‖u j z - U z‖ ^ p.val := by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        _ ≤ (2*a) ^ p.val := by
          apply Real.rpow_le_rpow (norm_nonneg _)
          calc
            ‖u j z - U z‖ ≤ ‖u j z‖ + ‖U z‖ := norm_sub_le _ _
            _ ≤ a + a := by
              apply add_le_add
              · rw [Real.norm_eq_abs]
                exact abs_le.mpr ⟨(neg_nonpos.mpr ha).trans (huBound j z).1,
                  (huBound j z).2⟩
              · rw [Real.norm_eq_abs]
                exact hUz
            _ = 2*a := by ring
          exact p.pos.le
    have hFpoint : ∀ᵐ z ∂μ, Tendsto (fun j => F j z) atTop (𝓝 0) := by
      filter_upwards [huLimit] with z hz
      have hcont : Continuous (fun r : ℝ => ‖r - U z‖ ^ p.val) :=
        (Real.continuous_rpow_const p.pos.le).comp
          (continuous_norm.comp (continuous_id.sub continuous_const))
      have ht := hcont.continuousAt.tendsto.comp hz
      change Tendsto (fun j => ‖u j z - U z‖ ^ p.val) atTop
        (𝓝 (‖U z - U z‖ ^ p.val)) at ht
      simpa [F, sub_self, Real.zero_rpow (ne_of_gt p.pos)] using ht
    have hDCT := tendsto_integral_of_dominated_convergence B hFmeas hBint hFbound hFpoint
    simpa [F, B] using hDCT
  have hdiff (j : ℕ) : MemLp (fun z => u j z - U z) p.q μ := (huMem j).sub hUmem
  have hnormLimit : Tendsto
      (fun j => eLpNorm (fun z => u j z - U z) p.q μ) atTop (𝓝 0) := by
    have hroot : Tendsto
        (fun j => (∫ z, ‖u j z - U z‖ ^ p.val ∂μ) ^ p.val⁻¹)
        atTop (𝓝 0) := by
      have hcont : Continuous (fun r : ℝ => r ^ p.val⁻¹) :=
        Real.continuous_rpow_const (inv_nonneg.mpr p.pos.le)
      have ht := hcont.continuousAt.tendsto.comp hpowLimit
      change Tendsto (fun j => (∫ z, ‖u j z - U z‖ ^ p.val ∂μ) ^ p.val⁻¹)
        atTop (𝓝 (0 ^ p.val⁻¹)) at ht
      have hzero : (0 : ℝ) ^ p.val⁻¹ = 0 :=
        Real.zero_rpow (ne_of_gt (inv_pos.mpr p.pos))
      rw [hzero] at ht
      exact ht
    have hofReal : Tendsto
        (fun j => ENNReal.ofReal ((∫ z, ‖u j z - U z‖ ^ p.val ∂μ) ^ p.val⁻¹))
        atTop (𝓝 (0 : ℝ≥0∞)) := by
      have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hroot
      have hfun : (ENNReal.ofReal ∘ fun j =>
          (∫ z, ‖u j z - U z‖ ^ p.val ∂μ) ^ p.val⁻¹) =
          fun j => ENNReal.ofReal ((∫ z, ‖u j z - U z‖ ^ p.val ∂μ) ^ p.val⁻¹) := by
        funext j
        rfl
      rw [hfun] at ht
      simpa using ht
    have hnormEq (j : ℕ) : eLpNorm (fun z => u j z - U z) p.q μ =
        ENNReal.ofReal ((∫ z, ‖u j z - U z‖ ^ p.val ∂μ) ^ p.val⁻¹) := by
      change eLpNorm (fun z => u j z - U z) (ENNReal.ofReal p.val) μ = _
      simpa only [ENNReal.toReal_ofReal p.pos.le] using (hdiff j).eLpNorm_eq_integral_rpow_norm
        (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
    exact Tendsto.congr' (Eventually.of_forall fun j => (hnormEq j).symm) hofReal
  have hconvLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    u huMem U hUmem).mpr hnormLimit
  exact ⟨hUmem, hconvLp⟩


set_option maxHeartbeats 400000

/-- For the fixed pointwise limit and the actual energy-bounded zero-trace penalty
paths, each finite horizon has uniformly bounded zero-trace profiles; a weak
subsequence has value equal to that same limit and an actual local weak
gradient. (manuscript, `lem:penalty`) -/
structure FiniteHorizonProfileLimitData {n : ℕ} (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T a E C : ℝ)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (U : PParabolic.Space n × ℝ → ℝ) where
  /-- The actual finite-time zero-trace profiles of the penalty family. (manuscript, `lem:penalty`) -/
  profile : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T →
    PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1
  /-- Every selected time profile belongs to the finite-time Bochner space. (manuscript, `lem:penalty`) -/
  profile_memLp : ∀ j, MemLp (profile j) p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  /-- The profiles obey one horizon-independent norm bound. (manuscript, `lem:penalty`) -/
  profile_norm : ∀ j, ‖(profile_memLp j).toLp (profile j)‖ ≤ C * (E ^ p.val⁻¹)
  /-- The profile values are the actual penalty path sections. (manuscript, `lem:penalty`) -/
  profile_value : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
    ((profile j t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u j (x,t.val)
  /-- The profile gradients are the actual penalty path gradients. (manuscript, `lem:penalty`) -/
  profile_gradient : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
    ((profile j t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => G j (x,t.val)
  /-- The weak time-Bochner limit of a subsequence of the profiles. (manuscript, `lem:penalty`) -/
  limit : Lp (PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1) p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  /-- The one subsequence used for every dual functional. (manuscript, `lem:penalty`) -/
  subsequence : ℕ → ℕ
  /-- The profile subsequence is strictly increasing. (manuscript, `lem:penalty`) -/
  subsequence_strictMono : StrictMono subsequence
  /-- The weak limit has a strongly measurable time representative. (manuscript, `lem:penalty`) -/
  limit_stronglyMeasurable : StronglyMeasurable
    (limit : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1)
  /-- Weak convergence holds against every continuous linear functional. (manuscript, `lem:penalty`) -/
  limit_weakly : ∀ L : StrongDual ℝ
      (Lp (PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
    Tendsto (fun k => L ((profile_memLp (subsequence k)).toLp
      (profile (subsequence k)))) atTop (𝓝 (L limit))
  /-- The weak limit obeys the same uniform profile norm bound. (manuscript, `lem:penalty`) -/
  limit_norm : ‖limit‖ ≤ C * (E ^ p.val⁻¹)
  /-- The limit profile has the value component of the fixed monotone limit. (manuscript, `lem:penalty`) -/
  limit_value : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
    ((limit t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => U (x,t.val)
  /-- The fixed monotone limit belongs to the raw finite-cylinder Lp space. (manuscript, `lem:penalty`) -/
  value_memLp : MemLp U p.q
    (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T)
  /-- That finite-cylinder Lp representative has the same uniform norm bound. (manuscript, `lem:penalty`) -/
  value_norm : ‖value_memLp.toLp U‖ ≤ C * (E ^ p.val⁻¹)
  /-- An ambient representative of the limiting profile's actual gradient. (manuscript, `lem:penalty`) -/
  gradient : PParabolic.Space n × ℝ → PParabolic.HilbertVec n
  /-- The fixed limit has finite-horizon energy with that gradient. (manuscript, `lem:penalty`) -/
  gradient_energy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T U gradient
  /-- The weak limit's gradient sections equal the actual ambient gradient. (manuscript, `lem:penalty`) -/
  limit_gradient : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
    ((limit t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => gradient (x,t.val)

/-- Choose one graph-gradient constant that works for all finite horizons and
produce the full profile-limit data on each horizon. (manuscript, `lem:penalty`) -/
theorem finite_horizon_profile_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b a E : ℝ) (ha : 0 ≤ a)
    (V : ℕ → PParabolic.Space n × ℝ → ℝ) (U : PParabolic.Space n × ℝ → ℝ)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hUbound : ∀ z ∈ D.carrier ×ˢ Ioi b, 0 ≤ U z ∧ U z ≤ a)
    (hUlim : ∀ z ∈ D.carrier ×ˢ Ioi b,
      Tendsto (fun j => V j z) atTop (𝓝 (U z)))
    (huBound : ∀ j z, 0 ≤ u j z ∧ u j z ≤ a)
    (hVae : ∀ j, V j =ᵐ[volume.restrict (D.carrier ×ˢ Ioi b)] (u j))
    (hzero : ∀ j, PParabolic.GeneralReference.HasZeroReferenceValues p D b (u j))
    (henergy : ∀ j T (_hT : b < T),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T (u j) (G j))
    (henergyBound : ∀ j T (_hT : b < T),
      (∫ y in D.carrier ×ˢ Ioo b T, ‖G j y‖ ^ p.val) ≤ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T (_hT : b < T),
      Nonempty (FiniteHorizonProfileLimitData p D b T a E C u G U) := by
  classical
  have hgraph : ∃ C : ℝ, 0 ≤ C ∧ ∀ w :
      PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1, ‖w‖ ≤ C * ‖w.val.snd‖ :=
    @PParabolic.FunctionSpaces.ZeroTraceClass.exists_graph_gradient_bound n ⟨by omega⟩
      p D.carrier D.geometry.1 D.geometry.2.2.1
  obtain ⟨C, hC, hprofile⟩ := hgraph
  refine ⟨C, hC, ?_⟩
  intro T hT
  let μT := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let μST := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T
  let μQ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T
  let uST : ℕ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
    fun j y => u j (y.1,y.2.val)
  let UST : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
    fun y => U (y.1,y.2.val)
  have : IsFiniteMeasure μST :=
    PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure
      D.geometry.2.2.1 b T
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T =
      volume.restrict (D.carrier ×ˢ Ioo b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  have huST (j : ℕ) : MemLp (uST j) p.q μST := by
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
      (henergy j T hT).value_memLp
  have hUboundRaw : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T,
      ‖U z‖ ≤ a := by
    rw [hμ]
    filter_upwards [ae_restrict_mem ((D.geometry.1.prod isOpen_Ioo).measurableSet)] with y hy
    have hUy := hUbound y ⟨hy.1, hy.2.1⟩
    rw [Real.norm_eq_abs, abs_of_nonneg hUy.1]
    exact hUy.2
  have hUboundAE : ∀ᵐ y ∂μST, ‖UST y‖ ≤ a := by
    simpa [μST, UST] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hUboundRaw
  have hUVvol : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo b T),
      ∀ j, u j z = V j z := by
    apply ae_all_iff.mpr
    intro j
    have hsubset : D.carrier ×ˢ Ioo b T ⊆ D.carrier ×ˢ Ioi b :=
      fun _ hz => ⟨hz.1, hz.2.1⟩
    exact (hVae j).symm.filter_mono
      (ae_mono (Measure.restrict_mono_set volume hsubset))
  have hUV : ∀ᵐ z ∂μQ, ∀ j, u j z = V j z := by
    simpa [μQ, hμ] using hUVvol
  have huLimitRaw : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T,
      Tendsto (fun j => u j z) atTop (𝓝 (U z)) := by
    rw [hμ]
    filter_upwards [hUVvol, ae_restrict_mem ((D.geometry.1.prod isOpen_Ioo).measurableSet)]
      with y hy hmem
    have hz : y ∈ D.carrier ×ˢ Ioi b := ⟨hmem.1, hmem.2.1⟩
    have hseq : ∀ j, u j y = V j y := hy
    have hlim := hUlim y hz
    exact hlim.congr' (Eventually.of_forall fun j => (hseq j).symm)
  have huLimit : ∀ᵐ y ∂μST,
      Tendsto (fun j => uST j y) atTop (𝓝 (UST y)) := by
    simpa [μST, uST, UST] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr huLimitRaw
  have huBoundST : ∀ j y, 0 ≤ uST j y ∧ uST j y ≤ a := by
    intro j y
    exact huBound j (y.1,y.2.val)
  obtain ⟨hUmemST, hUconv⟩ :=
    dominated_value_Lp_limit p a ha uST UST huBoundST hUboundAE huST huLimit
  have hUmem : MemLp U p.q μQ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp hUmemST
  have hE : 0 ≤ E := by
    have hnonneg : 0 ≤ (∫ y in D.carrier ×ˢ Ioo b T, ‖G 0 y‖ ^ p.val) :=
      integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _
    exact hnonneg.trans (henergyBound 0 T hT)
  obtain ⟨eU, heU⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
      D.geometry.2.2.1 b T (E := ℝ) p
  let w : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1 := fun j =>
    Classical.choose (zero_trace_profile_on_time p D b T hT (u j) (G j)
      (hzero j) (henergy j T hT))
  have hwdata (j : ℕ) :
      MemLp (w j) p.q μT ∧
      (∀ᵐ t ∂μT, ((w j t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u j (x,t.val)) ∧
      (∀ᵐ t ∂μT, ((w j t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => G j (x,t.val)) := by
    exact Classical.choose_spec (zero_trace_profile_on_time p D b T hT (u j) (G j)
      (hzero j) (henergy j T hT))
  have hwbnd (j : ℕ) : ‖(hwdata j).1.toLp (w j)‖ ≤ C * (E ^ p.val⁻¹) := by
    exact @zero_trace_profile_norm_bound n ⟨by omega⟩ p D C hC hprofile b T E hE (w j)
      (hwdata j).1 (G j) (henergy j T hT).gradient_memLp (henergyBound j T hT)
      (hwdata j).2.2
  let q : ℕ → Lp (PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1) p.q μT :=
    fun j => (hwdata j).1.toLp (w j)
  have hqbound : ∃ B : ℝ, ∀ j, ‖q j‖ ≤ B := by
    exact ⟨C * (E ^ p.val⁻¹), hwbnd⟩
  obtain ⟨W, σ, hσ, hWstrong, hWweak, _hWliminf⟩ :=
    PParabolic.Supersolutions.Internal.Continuation.zeroTrace_time_weak_subsequence p D.geometry.1 hT q hqbound
  have hBnonneg : 0 ≤ C * (E ^ p.val⁻¹) :=
    mul_nonneg hC (Real.rpow_nonneg hE _)
  have hWnorm : ‖W‖ ≤ C * (E ^ p.val⁻¹) := by
    apply NormedSpace.norm_le_dual_bound (𝕜 := ℝ) W hBnonneg
    intro L
    apply le_of_tendsto (hWweak L).norm
    apply Eventually.of_forall
    intro k
    calc
      ‖L (q (σ k))‖ ≤ ‖L‖ * ‖q (σ k)‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (C * (E ^ p.val⁻¹)) :=
        mul_le_mul_of_nonneg_left (hwbnd (σ k)) (norm_nonneg _)
      _ = (C * (E ^ p.val⁻¹)) * ‖L‖ := mul_comm _ _
  let S : PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1 →L[ℝ]
      Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D.carrier) :=
    (WithLp.fstL p.q ℝ (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D.carrier))
      (Lp (PParabolic.HilbertVec n) p.q
        (PParabolic.FunctionSpaces.spatialMeasure D.carrier))).comp
      (PParabolic.FunctionSpaces.zeroTraceGraph p D.geometry.1).subtypeL
  let J : Lp (PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1) p.q μT →L[ℝ]
      Lp (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D.carrier)) p.q μT :=
    S.compLpL p.q μT
  have hScontract (z : PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1) :
      ‖S z‖ ≤ ‖z‖ := by
    calc
      ‖S z‖ = ‖z.val.fst‖ := rfl
      _ ≤ ‖z.val‖ := WithLp.norm_fst_le _ _
      _ = ‖z‖ := rfl
  have hJq (j : ℕ) : J (q j) = eU ((huST j).toLp (uST j)) := by
    apply Lp.ext
    filter_upwards [S.coeFn_compLpL (q j), (hwdata j).1.coeFn_toLp,
      heU.1 ((huST j).toLp (uST j)),
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
        (μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier) (ν := μT)
        (by
          filter_upwards [(huST j).coeFn_toLp] with y hy
          exact hy.symm),
      (hwdata j).2.1] with t hJ hwl he hraw hval
    change J (q j) t = S (q j t) at hJ
    rw [hJ, hwl]
    apply Lp.ext
    filter_upwards [hval, he, hraw] with x hx₁ hx₂ hx₃
    change (w j t).val.fst x = (eU ((huST j).toLp (uST j)) t) x
    exact hx₁.trans (hx₃.trans hx₂.symm)
  have hUstrongE : Tendsto
      (fun j => eU ((huST j).toLp (uST j))) atTop
      (𝓝 (eU (hUmemST.toLp UST))) :=
    (eU.continuous.tendsto (hUmemST.toLp UST)).comp hUconv
  have hJW : J W = eU (hUmemST.toLp UST) := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    intro L
    have hweak := hWweak (L.comp J)
    change Tendsto (fun k => L (J (q (σ k)))) atTop (𝓝 (L (J W))) at hweak
    have hweak' := hweak.congr' (Eventually.of_forall fun k =>
      congrArg L (hJq (σ k)))
    have hstrong := (L.continuous.tendsto (eU (hUmemST.toLp UST))).comp
      (hUstrongE.comp hσ.tendsto_atTop)
    exact tendsto_nhds_unique hweak' hstrong
  have hJpoint : ∀ᵐ t ∂μT, ‖J W t‖ ≤ ‖W t‖ := by
    filter_upwards [S.coeFn_compLpL W] with t hJ
    change J W t = S (W t) at hJ
    rw [hJ]
    exact hScontract (W t)
  have hJnormW : ‖J W‖ ≤ ‖W‖ := Lp.norm_le_norm_of_ae_le hJpoint
  have hWvalueLp : ∀ᵐ t ∂μT, (W t).val.fst = (eU (hUmemST.toLp UST)) t := by
    filter_upwards [S.coeFn_compLpL W] with t hJ
    change J W t = S (W t) at hJ
    rw [hJW] at hJ
    exact hJ.symm
  have hWvalue : ∀ᵐ t ∂μT,
      ((W t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => U (x,t.val) := by
    filter_upwards [hWvalueLp, heU.1 (hUmemST.toLp UST),
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
        (μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier) (ν := μT)
        (by
          filter_upwards [hUmemST.coeFn_toLp] with y hy
          exact hy.symm)] with t hcl he hraw
    filter_upwards [Eventually.of_forall fun x => congrArg
      (fun f : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D.carrier) => f x) hcl,
      he, hraw] with x hx₁ hx₂ hx₃
    exact hx₁.trans (hx₂.trans hx₃.symm)
  have hUprofileNorm : ‖hUmemST.toLp UST‖ ≤ C * (E ^ p.val⁻¹) := by
    calc
      ‖hUmemST.toLp UST‖ = ‖eU (hUmemST.toLp UST)‖ := eU.norm_map _ |>.symm
      _ = ‖J W‖ := congrArg norm hJW.symm
      _ ≤ ‖W‖ := hJnormW
      _ ≤ C * (E ^ p.val⁻¹) := hWnorm
  have hnormMap : eLpNorm U p.q μQ = eLpNorm UST p.q μST := by
    have hmap := PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure
      D.carrier b T
    change eLpNorm U p.q
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T) = _
    rw [← hmap]
    change eLpNorm U p.q
        (Measure.map (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime
          (b := b) (T := T)) μST) =
      eLpNorm (U ∘ PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime
        (b := b) (T := T)) p.q μST
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
      (n := n) b T).eLpNorm_map_measure (g := U) (p := p.q) (μ := μST)
  have hUprofileNormRaw : ‖hUmem.toLp U‖ ≤ C * (E ^ p.val⁻¹) := by
    have hnormEq : ‖hUmem.toLp U‖ = ‖hUmemST.toLp UST‖ := by
      rw [Lp.norm_toLp _ hUmem, Lp.norm_toLp _ hUmemST, hnormMap]
    rw [hnormEq]
    exact hUprofileNorm
  let TG : PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1 →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q
        (PParabolic.FunctionSpaces.spatialMeasure D.carrier) :=
    (WithLp.sndL p.q ℝ (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D.carrier))
      (Lp (PParabolic.HilbertVec n) p.q
        (PParabolic.FunctionSpaces.spatialMeasure D.carrier))).comp
      (PParabolic.FunctionSpaces.zeroTraceGraph p D.geometry.1).subtypeL
  let gTime := TG.compLpL p.q μT W
  obtain ⟨eG, heG⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
      D.geometry.2.2.1 b T (E := PParabolic.HilbertVec n) p
  let Hsub : Lp (PParabolic.HilbertVec n) p.q μST := eG.symm gTime
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    if hz : z.2 ∈ Ioo b T then Hsub (z.1, ⟨z.2,hz⟩) else 0
  have hHmemST : MemLp (fun y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T => H (y.1,y.2.val)) p.q μST := by
    have heq : (fun y : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b T => H (y.1,y.2.val)) = Hsub := by
      funext y
      simp [H, y.2.property.1, y.2.property.2]
    exact (memLp_congr_ae (Eventually.of_forall fun y => congrFun heq y)).mpr
      (Lp.memLp Hsub)
  have hHmem : MemLp H p.q μQ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp hHmemST
  have hHvalue : ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
      H (y.1,y.2.val) = Hsub y := by
    intro y
    simp [H, y.2.property.1, y.2.property.2]
  have hWgradient : ∀ᵐ t ∂μT,
      ((W t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => H (x,t.val) := by
    have hTG := TG.coeFn_compLpL W
    change ∀ᵐ t ∂μT, gTime t = TG (W t) at hTG
    filter_upwards [hTG, heG.2 gTime] with t hTG he
    filter_upwards [Eventually.of_forall fun x => congrArg
      (fun f : Lp (PParabolic.HilbertVec n) p.q
        (PParabolic.FunctionSpaces.spatialMeasure D.carrier) => f x) hTG.symm,
      he] with x hx₁ hx₂
    exact hx₁.trans (hx₂.trans (hHvalue (x,t)).symm)
  have henergyU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T U H := by
    refine ⟨hUmem, hHmem, ?_⟩
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hWvalue, hWgradient] with t hval hgrad
    have hweak : PParabolic.FunctionSpaces.HasWeakGradientOn D.carrier
        ((W t).val.fst : PParabolic.Space n → ℝ)
        (fun x i => (W t).val.snd x i) :=
      (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p D.geometry.1 (W t)).property
    apply PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae hval
    intro i
    filter_upwards [hgrad] with x hx
    exact congrArg (fun g : PParabolic.HilbertVec n => g i) hx
    exact hweak
  refine ⟨{
    profile := fun j => w j
    profile_memLp := fun j => (hwdata j).1
    profile_norm := hwbnd
    profile_value := fun j => (hwdata j).2.1
    profile_gradient := fun j => (hwdata j).2.2
    limit := W
    subsequence := σ
    subsequence_strictMono := hσ
    limit_stronglyMeasurable := hWstrong
    limit_weakly := ?_
    limit_norm := hWnorm
    limit_value := hWvalue
    value_memLp := hUmem
    value_norm := hUprofileNormRaw
    gradient := H
    gradient_energy := henergyU
    limit_gradient := hWgradient
  }⟩
  intro L
  have hweak := hWweak L
  change Tendsto (fun k => L (q (σ k))) atTop (𝓝 (L W)) at hweak
  exact hweak

end PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate

end
