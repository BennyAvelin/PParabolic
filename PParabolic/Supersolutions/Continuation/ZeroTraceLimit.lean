/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
public import PParabolic.FunctionSpaces.TimeDependent.IntervalTransport
public import PParabolic.FunctionSpaces.ParabolicSobolev.Reflexive

import PParabolic.Obstacle.Penalty.Sufficiency.ZeroTraceHorizonGluing
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
import PParabolic.Equation.Weak.Basic.MeasureAdapters

/-! # Zero trace limits in supersolution continuation

Recover a zero trace profile from an ordered limit on every finite horizon.-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Supersolutions.Internal.Continuation

private theorem zeroTrace_raw_profiles_to_timeLp {n : ℕ}
    (p : Exponent) {D : Set (Space n)} (hD : IsOpen D) {b T : ℝ}
    (w : ℕ → ℝ → FunctionSpaces.ZeroTraceClass p hD)
    (hw : ∀ k, MemLp (w k) p.q (volume.restrict (Ioo b T)))
    (C : ℝ≥0∞) (hCfinite : C < ⊤)
    (hC : ∀ k, eLpNorm (w k) p.q (volume.restrict (Ioo b T)) ≤ C) :
    ∃ s : ℕ → Lp (FunctionSpaces.ZeroTraceClass p hD) p.q
        (FunctionSpaces.Evolution.timeMeasure b T),
      (∀ k, (s k : FunctionSpaces.Evolution.Time b T → FunctionSpaces.ZeroTraceClass p hD) =ᵐ[
        FunctionSpaces.Evolution.timeMeasure b T] fun t => w k t.val) ∧
      ∀ k, ‖s k‖ ≤ C.toReal := by
  let emb := MeasurableEmbedding.subtype_coe (s := Ioo b T) measurableSet_Ioo
  have hmap : (FunctionSpaces.Evolution.timeMeasure b T).map
      (Subtype.val : FunctionSpaces.Evolution.Time b T → ℝ) = volume.restrict (Ioc b T) := by
    rw [FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo,
      restrict_Ioo_eq_restrict_Ioc]
  have hmemMap (f : ℝ → FunctionSpaces.ZeroTraceClass p hD) :
      MemLp f p.q (volume.restrict (Ioc b T)) ↔
        MemLp (fun t : FunctionSpaces.Evolution.Time b T => f t.val) p.q
          (FunctionSpaces.Evolution.timeMeasure b T) := by
    rw [← hmap]
    exact emb.memLp_map_measure_iff
  have hnormMap (f : ℝ → FunctionSpaces.ZeroTraceClass p hD) :
      eLpNorm (fun t : FunctionSpaces.Evolution.Time b T => f t.val) p.q
          (FunctionSpaces.Evolution.timeMeasure b T) =
        eLpNorm f p.q (volume.restrict (Ioc b T)) := by
    rw [← hmap]
    exact emb.eLpNorm_map_measure.symm
  have hmem (k : ℕ) : MemLp
      (fun t : FunctionSpaces.Evolution.Time b T => w k t.val) p.q
      (FunctionSpaces.Evolution.timeMeasure b T) := by
    have hk : MemLp (w k) p.q (volume.restrict (Ioc b T)) := by
      simpa only [restrict_Ioo_eq_restrict_Ioc] using hw k
    exact (hmemMap (w k)).mp hk
  let s : ℕ → Lp (FunctionSpaces.ZeroTraceClass p hD) p.q
      (FunctionSpaces.Evolution.timeMeasure b T) := fun k =>
        (hmem k).toLp (fun t : FunctionSpaces.Evolution.Time b T => w k t.val)
  have hsSections (k : ℕ) :
      (s k : FunctionSpaces.Evolution.Time b T → FunctionSpaces.ZeroTraceClass p hD) =ᵐ[
        FunctionSpaces.Evolution.timeMeasure b T] fun t => w k t.val :=
    (hmem k).coeFn_toLp
  refine ⟨s, hsSections, ?_⟩
  intro k
  have hLp : eLpNorm (s k) p.q (FunctionSpaces.Evolution.timeMeasure b T) ≤ C := by
    calc
      _ = eLpNorm (fun t : FunctionSpaces.Evolution.Time b T => w k t.val)
            p.q (FunctionSpaces.Evolution.timeMeasure b T) :=
          eLpNorm_congr_ae (hsSections k)
      _ = eLpNorm (w k) p.q (volume.restrict (Ioc b T)) := hnormMap (w k)
      _ = eLpNorm (w k) p.q (volume.restrict (Ioo b T)) := by
        rw [← restrict_Ioo_eq_restrict_Ioc]
      _ ≤ C := hC k
  calc
    ‖s k‖ = (eLpNorm (s k) p.q
        (FunctionSpaces.Evolution.timeMeasure b T)).toReal := rfl
    _ ≤ C.toReal := ENNReal.toReal_mono hCfinite.ne hLp

/-- A bounded sequence of zero-trace time-Lp profiles admits a weakly convergent
subsequence whose limit norm is bounded by the liminf of the original sequence's
norms.
-/
theorem zeroTrace_time_weak_subsequence {n : ℕ}
    (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    {b T : ℝ} (hbt : b < T)
    (s : ℕ → Lp (FunctionSpaces.ZeroTraceClass p hD) p.q
      (FunctionSpaces.Evolution.timeMeasure b T))
    (hbound : ∃ C : ℝ, ∀ k, ‖s k‖ ≤ C) :
    ∃ v : Lp (FunctionSpaces.ZeroTraceClass p hD) p.q
        (FunctionSpaces.Evolution.timeMeasure b T),
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        StronglyMeasurable (v : FunctionSpaces.Evolution.Time b T →
          FunctionSpaces.ZeroTraceClass p hD) ∧
        (∀ L : StrongDual ℝ
          (Lp (FunctionSpaces.ZeroTraceClass p hD) p.q
            (FunctionSpaces.Evolution.timeMeasure b T)),
          Tendsto (fun k => L (s (σ k))) atTop (𝓝 (L v))) ∧
        ‖v‖ ≤ Filter.liminf (fun k => ‖s k‖) atTop := by
  have hX := PParabolic.FunctionSpaces.Evolution.zero_trace_bidual_surjective p hD
  exact FunctionSpaces.Internal.BochnerFoundations.exists_time_bochner_weak_subsequence
    hbt p hX s hbound

set_option maxHeartbeats 400000 in
private theorem zeroTrace_weak_limit_value {n : ℕ}
    (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    {b T : ℝ}
    (s : ℕ → Lp (FunctionSpaces.ZeroTraceClass p hD) p.q
      (FunctionSpaces.Evolution.timeMeasure b T))
    (σ : ℕ → ℕ)
    (hσ : StrictMono σ)
    (v : Lp (FunctionSpaces.ZeroTraceClass p hD) p.q
      (FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ L : StrongDual ℝ
      (Lp (FunctionSpaces.ZeroTraceClass p hD) p.q
        (FunctionSpaces.Evolution.timeMeasure b T)),
      Tendsto (fun k => L (s (σ k))) atTop (𝓝 (L v)))
    (V : Lp (Lp ℝ p.q (FunctionSpaces.spatialMeasure D)) p.q
      (FunctionSpaces.Evolution.timeMeasure b T))
    (hvalue : Tendsto
      (fun k => (PParabolic.FunctionSpaces.Internal.ParabolicSobolev.zeroTraceToValueLp p hD).compLpL p.q
        (FunctionSpaces.Evolution.timeMeasure b T) (s k))
      atTop (𝓝 V)) :
    (PParabolic.FunctionSpaces.Internal.ParabolicSobolev.zeroTraceToValueLp p hD).compLpL p.q
      (FunctionSpaces.Evolution.timeMeasure b T) v = V := by
  let μ := FunctionSpaces.spatialMeasure D
  let ν := FunctionSpaces.Evolution.timeMeasure b T
  have hlim (L : StrongDual ℝ (Lp (Lp ℝ p.q μ) p.q ν)) :
      L ((PParabolic.FunctionSpaces.Internal.ParabolicSobolev.zeroTraceToValueLp p hD).compLpL p.q ν v) = L V := by
    have hs := hweak (L.comp
      ((PParabolic.FunctionSpaces.Internal.ParabolicSobolev.zeroTraceToValueLp p hD).compLpL p.q ν))
    have ht := (L.continuous.tendsto V).comp hvalue
    exact tendsto_nhds_unique hs (ht.comp hσ.tendsto_atTop)
  apply (NormedSpace.inclusionInDoubleDualLi ℝ
    (E := Lp (Lp ℝ p.q μ) p.q ν)).injective
  ext L
  exact hlim L

private theorem zeroTrace_liminf_norm_bound {X : Type*}
    [NormedAddCommGroup X] (s : ℕ → X) (C : ℝ)
    (hbound : ∀ k, ‖s k‖ ≤ C) :
    Filter.liminf (fun k => ‖s k‖) atTop ≤ C := by
  let u : ℕ → ℝ := fun k => ‖s k‖
  have hupper : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) u :=
    Filter.isBoundedUnder_of ⟨C, fun k => hbound k⟩
  have hlower : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) u :=
    Filter.isBoundedUnder_of ⟨0, fun k => norm_nonneg (s k)⟩
  have hCob : (atTop : Filter ℕ).IsCoboundedUnder (· ≤ ·) u :=
    Filter.isCoboundedUnder_le_of_le atTop (fun k => norm_nonneg (s k))
  have hlimsup : Filter.limsup (fun k => ‖s k‖) atTop ≤ C :=
    Filter.limsup_le_of_le hCob (Eventually.of_forall fun k => hbound k)
  exact (Filter.liminf_le_limsup hupper hlower).trans hlimsup

-- The extraction retains the liminf bound and identifies the same weak limit
-- through the value map. The combined argument exceeds the default reduction
-- budget, so this helper uses a 400000 heartbeat budget.
set_option maxHeartbeats 400000 in
private theorem zeroTrace_extract_time_profile {n : ℕ}
    (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    {b T : ℝ} (hbt : b < T)
    (s : ℕ → Lp (FunctionSpaces.ZeroTraceClass p hD) p.q
      (FunctionSpaces.Evolution.timeMeasure b T))
    (C : ℝ) (hbound : ∀ k, ‖s k‖ ≤ C)
    (V : Lp (Lp ℝ p.q (FunctionSpaces.spatialMeasure D)) p.q
      (FunctionSpaces.Evolution.timeMeasure b T))
    (hvalue : Tendsto
      (fun k => (PParabolic.FunctionSpaces.Internal.ParabolicSobolev.zeroTraceToValueLp p hD).compLpL p.q
        (FunctionSpaces.Evolution.timeMeasure b T) (s k))
      atTop (𝓝 V)) :
    ∃ v : Lp (FunctionSpaces.ZeroTraceClass p hD) p.q
        (FunctionSpaces.Evolution.timeMeasure b T),
      (PParabolic.FunctionSpaces.Internal.ParabolicSobolev.zeroTraceToValueLp p hD).compLpL p.q
        (FunctionSpaces.Evolution.timeMeasure b T) v = V ∧
      ‖v‖ ≤ C := by
  obtain ⟨v, σ, hσ, _hvMeas, hweak, hvn⟩ :=
    zeroTrace_time_weak_subsequence p hD hbt s ⟨C, hbound⟩
  have hvEq := zeroTrace_weak_limit_value p hD s σ hσ v hweak V hvalue
  have hliminf := zeroTrace_liminf_norm_bound s C hbound
  exact ⟨v, hvEq, hvn.trans hliminf⟩

private theorem zeroTrace_joint_representative {n : ℕ}
    (p : Exponent) {D : Set (Space n)} {b S : ℝ}
    (P : Lp ℝ p.q (FunctionSpaces.Evolution.spaceTimeMeasure D b S)) :
    ∃ R : Space n × ℝ → ℝ, Measurable R ∧
      (fun z : Space n × FunctionSpaces.Evolution.Time b S => P z) =ᵐ[
        FunctionSpaces.Evolution.spaceTimeMeasure D b S]
        fun z => R (z.1, z.2.val) := by
  classical
  let emb : MeasurableEmbedding
      (fun z : Space n × FunctionSpaces.Evolution.Time b S => (z.1, z.2.val)) :=
    MeasurableEmbedding.id.prodMap
      (MeasurableEmbedding.subtype_coe (s := Ioo b S) measurableSet_Ioo)
  let hP : AEMeasurable (fun z : Space n × FunctionSpaces.Evolution.Time b S => P z)
      (FunctionSpaces.Evolution.spaceTimeMeasure D b S) :=
    (Lp.aestronglyMeasurable P).aemeasurable
  let g := hP.mk (fun z : Space n × FunctionSpaces.Evolution.Time b S => P z)
  obtain ⟨R, hR, hRcomp⟩ := emb.exists_measurable_extend hP.measurable_mk
    (fun _ : Space n × ℝ => ⟨0⟩)
  refine ⟨R, hR, ?_⟩
  filter_upwards [hP.ae_eq_mk] with z hz
  calc
    P z = g z := hz
    _ = R (z.1, z.2.val) := (congrFun hRcomp z).symm

set_option linter.style.haveILetI false in
private theorem bounded_value_limit_eLpNorm {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n)
    {b S M : ℝ} (hM : 0 ≤ M)
    (Rj : ℕ → Space n × ℝ → ℝ) (U : Space n × ℝ → ℝ)
    (hRjMeas : ∀ j, AEStronglyMeasurable (Rj j)
      (volume.restrict (D.carrier ×ˢ Ioo b S)))
    (hUMeas : AEStronglyMeasurable U
      (volume.restrict (D.carrier ×ˢ Ioo b S)))
    (hRjBound : ∀ j, ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo b S),
      0 ≤ Rj j z ∧ Rj j z ≤ M)
    (hUBound : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo b S),
      0 ≤ U z ∧ U z ≤ M)
    (hRjLimit : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo b S),
      Tendsto (fun j => Rj j z) atTop (𝓝 (U z))) :
    Tendsto
      (fun j => eLpNorm (fun z => Rj j z - U z) p.q
        (volume.restrict (D.carrier ×ˢ Ioo b S))) atTop (𝓝 0) := by
  letI : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let μ := volume.restrict D.carrier
  let ν := volume.restrict (Ioo b S)
  let Z : Set (Space n × ℝ) := D.carrier ×ˢ Ioo b S
  have hprod : μ.prod ν = volume.restrict Z := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  letI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  letI : IsFiniteMeasure (volume.restrict Z) := by
    rw [← hprod]
    infer_instance
  have hbounds (j : ℕ) : ∀ᵐ z ∂volume.restrict Z,
      ‖Rj j z - U z‖ ≤ M := by
    have hj := hRjBound j
    have hu := hUBound
    filter_upwards [hj, hu] with z hz hu
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith [hz.1, hz.2, hu.1, hu.2]
  have hdiffMeas (j : ℕ) : AEStronglyMeasurable
      (fun z : Space n × ℝ => Rj j z - U z) (volume.restrict Z) :=
    (hRjMeas j).sub hUMeas
  have hpoint : ∀ᵐ z ∂volume.restrict Z,
      Tendsto (fun j => Rj j z - U z) atTop (𝓝 0) := by
    filter_upwards [hRjLimit] with z hz
    simpa only [sub_self] using
      hz.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => U z) atTop (𝓝 (U z)))
  have h := PParabolic.Existence.Internal.tendsto_eLpNorm_of_bounded_pointwise_zero
    p (fun (j : ℕ) (z : Space n × ℝ) => Rj j z - U z)
    hdiffMeas M hM hbounds hpoint
  exact h

private theorem zeroTrace_valueMap_apply {n : ℕ}
    (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    (v : FunctionSpaces.ZeroTraceClass p hD) :
    PParabolic.FunctionSpaces.Internal.ParabolicSobolev.zeroTraceToValueLp p hD v = (v.val.fst : Lp ℝ p.q
      (FunctionSpaces.spatialMeasure D)) := by
  rfl

--The finite-horizon transport combines product and actual-time Lp
--identifications with the norm-retaining weak extraction.
set_option maxHeartbeats 400000 in
set_option linter.style.haveILetI false in
private theorem finite_horizon_zeroTrace_limit_profile {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n)
    {b S M : ℝ} (hbS : b < S) (hM : 0 ≤ M)
    (Uj : ℕ → Space n × ℝ → ℝ) (U : Space n × ℝ → ℝ)
    (hUMeas : AEStronglyMeasurable U
      (volume.restrict (D.carrier ×ˢ Ioi b)))
    (hUjBound : ∀ j, ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioi b),
      0 ≤ Uj j z ∧ Uj j z ≤ M)
    (hUjLimit : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioi b),
      Tendsto (fun j => Uj j z) atTop (𝓝 (U z)))
    (wj : ℕ → ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1)
    (hwjMem : ∀ j, MemLp (wj j) p.q (volume.restrict (Ioi b)))
    (hwjValue : ∀ j, ∀ᵐ t ∂volume.restrict (Ioi b),
      ((wj j t).val.fst : Space n → ℝ) =ᵐ[volume.restrict D.carrier]
        fun x => Uj j (x,t))
    (C : ℝ≥0∞) (hCfinite : C < ⊤)
    (hwjBound : ∀ j R, b < R →
      eLpNorm (wj j) p.q (volume.restrict (Ioo b R)) ≤ C) :
    ∃ w : ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1,
      MemLp w p.q (volume.restrict (Ioo b S)) ∧
      eLpNorm w p.q (volume.restrict (Ioo b S)) ≤ C ∧
      ∀ᵐ t ∂volume.restrict (Ioo b S),
        ((w t).val.fst : Space n → ℝ) =ᵐ[volume.restrict D.carrier]
          fun x => U (x,t) := by
  classical
  letI : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let μ := FunctionSpaces.spatialMeasure D.carrier
  let ν := FunctionSpaces.Evolution.timeMeasure b S
  let ρ := FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b S
  let timeEmb := MeasurableEmbedding.subtype_coe (s := Ioo b S) measurableSet_Ioo
  let spaceTimeEmb : MeasurableEmbedding
      (fun z : Space n × FunctionSpaces.Evolution.Time b S => (z.1,z.2.val)) :=
    MeasurableEmbedding.id.prodMap timeEmb
  let valueMap := PParabolic.FunctionSpaces.Internal.ParabolicSobolev.zeroTraceToValueLp p D.geometry.1
  have hmapTime : ν.map (Subtype.val : FunctionSpaces.Evolution.Time b S → ℝ) =
      volume.restrict (Ioo b S) := by
    change Measure.map (Subtype.val : FunctionSpaces.Evolution.Time b S → ℝ)
      (FunctionSpaces.Evolution.timeMeasure b S) = _
    rw [FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
  have hmapProduct : ρ.map
      (fun z : Space n × FunctionSpaces.Evolution.Time b S => (z.1, z.2.val)) =
      volume.restrict (D.carrier ×ˢ Ioo b S) := by
    change Measure.map
      (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (b := b) (T := S))
      (FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b S) = _
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hprod : μ.prod (volume.restrict (Ioo b S)) =
      volume.restrict (D.carrier ×ˢ Ioo b S) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  letI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  letI : IsFiniteMeasure (volume.restrict (Ioo b S)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hsubset : D.carrier ×ˢ Ioo b S ⊆ D.carrier ×ˢ Ioi b := by
    rintro ⟨x, t⟩ ⟨hx, hbt, htS⟩
    exact ⟨hx, hbt⟩
  have hprodFuture : μ.prod (volume.restrict (Ioo b S)) ≤
      volume.restrict (D.carrier ×ˢ Ioi b) := by
    calc
      μ.prod (volume.restrict (Ioo b S)) =
          volume.restrict (D.carrier ×ˢ Ioo b S) := hprod
      _ ≤ volume.restrict (D.carrier ×ˢ Ioi b) :=
        Measure.restrict_mono hsubset le_rfl
  have hUjBoundAll : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioi b),
      ∀ j, 0 ≤ Uj j z ∧ Uj j z ≤ M := ae_all_iff.mpr hUjBound
  have hUBound : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioi b),
      0 ≤ U z ∧ U z ≤ M := by
    filter_upwards [hUjBoundAll, hUjLimit] with z hz hlim
    exact ⟨ge_of_tendsto hlim (Eventually.of_forall fun j => (hz j).1),
      le_of_tendsto hlim (Eventually.of_forall fun j => (hz j).2)⟩
  have hUMeasS : AEStronglyMeasurable U
      (volume.restrict (D.carrier ×ˢ Ioo b S)) := by
    rw [← hprod]
    exact hUMeas.mono_measure hprodFuture
  have hUBoundsS : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo b S),
      ‖U z‖ ≤ M := by
    rw [← hprod]
    filter_upwards [hUBound.filter_mono (ae_mono hprodFuture)] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2
  letI : IsFiniteMeasure (volume.restrict (D.carrier ×ˢ Ioo b S)) := by
    rw [← hprod]
    infer_instance
  have hUMemRaw : MemLp U p.q (volume.restrict (D.carrier ×ˢ Ioo b S)) :=
    MemLp.of_bound hUMeasS M hUBoundsS
  have hUMemSub : MemLp
      (fun z : Space n × FunctionSpaces.Evolution.Time b S => U (z.1,z.2.val))
      p.q ρ := by
    have hm : MemLp U p.q (ρ.map
        (fun z : Space n × FunctionSpaces.Evolution.Time b S => (z.1,z.2.val))) := by
      rw [hmapProduct]
      exact hUMemRaw
    exact (spaceTimeEmb.memLp_map_measure_iff).mp hm
  let USub : Space n × FunctionSpaces.Evolution.Time b S → ℝ :=
    fun z => U (z.1,z.2.val)
  let P : Lp ℝ p.q ρ := hUMemSub.toLp USub
  have hwjMemS (j : ℕ) : MemLp (wj j) p.q (volume.restrict (Ioo b S)) := by
    exact (hwjMem j).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioi_self) le_rfl)
  have hwjValueS (j : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo b S),
      ((wj j t).val.fst : Space n → ℝ) =ᵐ[μ] fun x => Uj j (x,t) :=
    (hwjValue j).filter_mono
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioi_self) le_rfl))
  have hwjValueTime (j : ℕ) : ∀ᵐ t ∂ν,
      ((wj j t.val).val.fst : Space n → ℝ) =ᵐ[μ]
        fun x => Uj j (x,t.val) := by
    have hraw := hwjValueS j
    rw [← hmapTime] at hraw
    exact timeEmb.ae_map_iff.mp hraw
  obtain ⟨s, hsSections, hsBound⟩ :=
    zeroTrace_raw_profiles_to_timeLp p D.geometry.1 wj hwjMemS C hCfinite
      (fun j => hwjBound j S hbS)
  obtain ⟨e, heSection, heSectionInv⟩ :=
    FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
      D.geometry.2.2.1 b S (E := ℝ) p
  let valueMap := PParabolic.FunctionSpaces.Internal.ParabolicSobolev.zeroTraceToValueLp p D.geometry.1
  let Sval (j : ℕ) := valueMap.compLpL p.q ν (s j)
  let Pj (j : ℕ) : Lp ℝ p.q ρ := e.symm (Sval j)
  let V := e P
  let Rj (j : ℕ) : Space n × ℝ → ℝ :=
    Classical.choose (zeroTrace_joint_representative p (Pj j))
  have hRjMeas (j : ℕ) : Measurable (Rj j) :=
    (Classical.choose_spec (zeroTrace_joint_representative p (Pj j))).1
  have hPjRj (j : ℕ) :
      (fun z : Space n × FunctionSpaces.Evolution.Time b S => Pj j z) =ᵐ[ρ]
        fun z => Rj j (z.1, z.2.val) :=
    (Classical.choose_spec (zeroTrace_joint_representative p (Pj j))).2
  let RjSub (j : ℕ) : Space n × FunctionSpaces.Evolution.Time b S → ℝ :=
    fun z => Rj j (z.1, z.2.val)
  have hRjSubMeas (j : ℕ) : Measurable (RjSub j) :=
    (hRjMeas j).comp spaceTimeEmb.measurable
  have hRjMemSub (j : ℕ) : MemLp (RjSub j) p.q ρ := by
    exact (memLp_congr_ae (hPjRj j)).mp (Lp.memLp (Pj j))
  have hRjToLp (j : ℕ) : (hRjMemSub j).toLp (RjSub j) = Pj j := by
    apply Lp.ext
    filter_upwards [(hRjMemSub j).coeFn_toLp, hPjRj j] with z hto hclass
    exact hto.trans hclass.symm
  have hPjProfileSections (j : ℕ) :
      ∀ᵐ t : FunctionSpaces.Evolution.Time b S ∂ν,
        (fun x : Space n => Pj j (x,t)) =ᵐ[μ] fun x => Uj j (x,t.val) := by
    filter_upwards [heSectionInv (Sval j), valueMap.coeFn_compLpL (s j),
      hsSections j, hwjValueTime j] with t hinv hcomp hs hvalue
    change valueMap.compLpL p.q ν (s j) t = valueMap (s j t) at hcomp
    have hclass : valueMap (s j t) = valueMap (wj j t.val) :=
      congrArg valueMap hs
    have hleft : (Sval j t : Space n → ℝ) =ᵐ[μ]
        fun x => Uj j (x,t.val) := by
      rw [hcomp]
      rw [hclass, zeroTrace_valueMap_apply]
      exact hvalue
    filter_upwards [hinv, hleft] with x hx hy
    exact hx.symm.trans hy
  have hPjRjSections (j : ℕ) :
      ∀ᵐ t : FunctionSpaces.Evolution.Time b S ∂ν,
        (fun x : Space n => Pj j (x,t)) =ᵐ[μ] fun x => Rj j (x,t.val) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
        (hPjRj j))
  have hRjSections (j : ℕ) :
      ∀ᵐ t : FunctionSpaces.Evolution.Time b S ∂ν,
        (fun x : Space n => Rj j (x,t.val)) =ᵐ[μ] fun x => Uj j (x,t.val) := by
    filter_upwards [hPjRjSections j, hPjProfileSections j] with t hrep hprofile
    filter_upwards [hrep, hprofile] with x hx hy
    exact hx.symm.trans hy
  have hUjLimitRawS : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo b S),
      Tendsto (fun j => Uj j z) atTop (𝓝 (U z)) := by
    have h := hUjLimit.filter_mono (ae_mono hprodFuture)
    rw [hprod] at h
    exact h
  have hUjLimitSub : ∀ᵐ z ∂ρ,
      Tendsto (fun j => Uj j (z.1,z.2.val)) atTop (𝓝 (U (z.1,z.2.val))) := by
    have h := hUjLimitRawS
    rw [← hmapProduct] at h
    exact spaceTimeEmb.ae_map_iff.mp h
  have hUjLimitSections :
      ∀ᵐ t : FunctionSpaces.Evolution.Time b S ∂ν,
        ∀ᵐ x ∂μ, Tendsto (fun j => Uj j (x,t.val)) atTop (𝓝 (U (x,t.val))) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
        hUjLimitSub)
  have hUjBoundSub : ∀ᵐ z ∂ρ, ∀ j, 0 ≤ Uj j (z.1,z.2.val) ∧
      Uj j (z.1,z.2.val) ≤ M := by
    have h := hUjBoundAll.filter_mono (ae_mono hprodFuture)
    rw [hprod] at h
    rw [← hmapProduct] at h
    exact spaceTimeEmb.ae_map_iff.mp h
  have hUjBoundSections :
      ∀ᵐ t : FunctionSpaces.Evolution.Time b S ∂ν,
        ∀ᵐ x ∂μ, ∀ j, 0 ≤ Uj j (x,t.val) ∧ Uj j (x,t.val) ≤ M :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
        hUjBoundSub)
  have hRjBoundSections (j : ℕ) :
      ∀ᵐ t : FunctionSpaces.Evolution.Time b S ∂ν,
        ∀ᵐ x ∂μ, 0 ≤ Rj j (x,t.val) ∧ Rj j (x,t.val) ≤ M := by
    filter_upwards [hUjBoundSections, hRjSections j] with t hb he
    filter_upwards [hb, he] with x hx heq
    rw [heq]
    exact hx j
  have hRjBoundSet (j : ℕ) : MeasurableSet
      {z : Space n × FunctionSpaces.Evolution.Time b S |
        0 ≤ RjSub j z ∧ RjSub j z ≤ M} := by
    exact (measurableSet_le measurable_const (hRjSubMeas j)).inter
      (measurableSet_le (hRjSubMeas j) measurable_const)
  have hRjBoundSub (j : ℕ) : ∀ᵐ z ∂ρ,
      0 ≤ RjSub j z ∧ RjSub j z ≤ M :=
    (Measure.ae_prod_iff_ae_ae (hRjBoundSet j)).2
      ((Measure.ae_ae_comm (hRjBoundSet j)).2 (hRjBoundSections j))
  have hRjBoundRaw (j : ℕ) : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo b S),
      0 ≤ Rj j z ∧ Rj j z ≤ M := by
    rw [← hmapProduct]
    exact spaceTimeEmb.ae_map_iff.mpr (hRjBoundSub j)
  have hUBoundS : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo b S),
      0 ≤ U z ∧ U z ≤ M := by
    have h := hUBound.filter_mono (ae_mono hprodFuture)
    rw [hprod] at h
    exact h
  have hRjMeasS (j : ℕ) : AEStronglyMeasurable (Rj j)
      (volume.restrict (D.carrier ×ˢ Ioo b S)) :=
    (hRjMeas j).aestronglyMeasurable
  have hUrepAEMeas : AEMeasurable U
      (volume.restrict (D.carrier ×ˢ Ioo b S)) := hUMeasS.aemeasurable
  let Urep := hUrepAEMeas.mk U
  have hUrepMeas : Measurable Urep := hUrepAEMeas.measurable_mk
  have hUrepEq : U =ᵐ[volume.restrict (D.carrier ×ˢ Ioo b S)] Urep :=
    hUrepAEMeas.ae_eq_mk
  have hUrepEqSub : USub =ᵐ[ρ] fun z => Urep (z.1,z.2.val) := by
    have h := hUrepEq
    rw [← hmapProduct] at h
    exact spaceTimeEmb.ae_map_iff.mp h
  have hUrepSections :
      ∀ᵐ t : FunctionSpaces.Evolution.Time b S ∂ν,
        ∀ᵐ x ∂μ, U (x,t.val) = Urep (x,t.val) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
        hUrepEqSub)
  have hRjEqUjAll : ∀ᵐ t : FunctionSpaces.Evolution.Time b S ∂ν,
      ∀ j, ∀ᵐ x ∂μ, Rj j (x,t.val) = Uj j (x,t.val) :=
    ae_all_iff.mpr fun j => hRjSections j
  have hRjLimitSections :
      ∀ᵐ t : FunctionSpaces.Evolution.Time b S ∂ν,
        ∀ᵐ x ∂μ, Tendsto (fun j => Rj j (x,t.val)) atTop
          (𝓝 (Urep (x,t.val))) := by
    filter_upwards [hUjLimitSections, hUrepSections, hRjEqUjAll] with t hlim hrep heqAll
    have heqAll' : ∀ᵐ x ∂μ, ∀ j, Rj j (x,t.val) = Uj j (x,t.val) :=
      ae_all_iff.mpr fun j => heqAll j
    filter_upwards [hlim, hrep, heqAll'] with x hlim hrep heqAll
    have hseq : (fun j => Rj j (x,t.val)) = fun j => Uj j (x,t.val) := by
      funext j
      exact heqAll j
    have hlimRep : Tendsto (fun j => Uj j (x,t.val)) atTop
        (𝓝 (Urep (x,t.val))) := by
      simpa only [hrep] using hlim
    simpa only [hseq] using hlimRep
  have hRjConvSet : MeasurableSet
      {z : Space n × FunctionSpaces.Evolution.Time b S |
        Tendsto (fun j => RjSub j z) atTop (𝓝 (Urep (z.1,z.2.val)))} :=
    MeasureTheory.measurableSet_tendsto_fun (fun j => hRjSubMeas j)
      (hUrepMeas.comp spaceTimeEmb.measurable)
  have hRjLimitSub : ∀ᵐ z ∂ρ,
      Tendsto (fun j => RjSub j z) atTop (𝓝 (Urep (z.1,z.2.val))) :=
    (Measure.ae_prod_iff_ae_ae hRjConvSet).2
      ((Measure.ae_ae_comm hRjConvSet).2 hRjLimitSections)
  have hRjLimitRawS : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo b S),
      Tendsto (fun j => Rj j z) atTop (𝓝 (U z)) := by
    have hlimitRep : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo b S),
        Tendsto (fun j => Rj j z) atTop (𝓝 (Urep z)) := by
      rw [← hmapProduct]
      exact spaceTimeEmb.ae_map_iff.mpr hRjLimitSub
    filter_upwards [hlimitRep, hUrepEq] with z hlim heq
    rw [heq]
    exact hlim
  have hrawConv := bounded_value_limit_eLpNorm p D hM Rj U
    hRjMeasS hUMeasS hRjBoundRaw hUBoundS hRjLimitRawS
  have hRjSubDiffConv : Tendsto
      (fun j => eLpNorm (RjSub j - USub) p.q ρ) atTop (𝓝 0) := by
    apply hrawConv.congr'
    filter_upwards [] with j
    calc
      eLpNorm (fun z => Rj j z - U z) p.q
          (volume.restrict (D.carrier ×ˢ Ioo b S)) =
        eLpNorm (fun z => Rj j z - U z) p.q (Measure.map
          (fun z : Space n × FunctionSpaces.Evolution.Time b S => (z.1,z.2.val)) ρ) := by
          rw [hmapProduct]
      _ = eLpNorm (fun z : Space n × FunctionSpaces.Evolution.Time b S =>
          (fun z => Rj j z - U z) (z.1,z.2.val)) p.q ρ :=
        spaceTimeEmb.eLpNorm_map_measure
      _ = eLpNorm (RjSub j - USub) p.q ρ := by rfl
  have hRjLpConv : Tendsto (fun j => (hRjMemSub j).toLp (RjSub j)) atTop (𝓝 P) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' RjSub
      (fun j => hRjMemSub j) USub hUMemSub).2 hRjSubDiffConv
  have hPjConv : Tendsto Pj atTop (𝓝 P) := by
    apply hRjLpConv.congr'
    filter_upwards [] with j
    exact hRjToLp j
  have hVConv : Tendsto (fun j => e (Pj j)) atTop (𝓝 V) :=
    (e.continuous.tendsto P).comp hPjConv
  have hSvalEq (j : ℕ) : e (Pj j) = Sval j := e.apply_symm_apply _
  have hvalue : Tendsto (fun j => Sval j) atTop (𝓝 V) := by
    apply hVConv.congr'
    filter_upwards [] with j
    exact hSvalEq j
  have hPSections :
      ∀ᵐ t : FunctionSpaces.Evolution.Time b S ∂ν,
        (fun x : Space n => P (x,t)) =ᵐ[μ] fun x => U (x,t.val) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
        hUMemSub.coeFn_toLp)
  obtain ⟨v, hvValue, hvNorm⟩ :=
    zeroTrace_extract_time_profile p D.geometry.1 hbS s C.toReal hsBound V hvalue
  let prof : ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1 := fun t =>
    if ht : t ∈ Ioo b S then v ⟨t, ht⟩ else 0
  have hprofComp :
      (fun t : FunctionSpaces.Evolution.Time b S => prof t.val) = v := by
    funext t
    change (if ht : t.val ∈ Ioo b S then v ⟨t.val, ht⟩ else 0) = v t
    rw [dif_pos t.property]
  have hprofMem : MemLp prof p.q (volume.restrict (Ioo b S)) := by
    let emb := MeasurableEmbedding.subtype_coe (s := Ioo b S) measurableSet_Ioo
    have hmemComp : MemLp (fun t : FunctionSpaces.Evolution.Time b S => prof t.val)
        p.q ν := by
      exact (memLp_congr_ae (Eventually.of_forall fun t => congrFun hprofComp t)).mpr
        (Lp.memLp v)
    rw [← hmapTime]
    apply emb.memLp_map_measure_iff.mpr
    exact hmemComp
  have hprofNorm : eLpNorm prof p.q (volume.restrict (Ioo b S)) ≤ C := by
    let emb := MeasurableEmbedding.subtype_coe (s := Ioo b S) measurableSet_Ioo
    have hEq : eLpNorm prof p.q (volume.restrict (Ioo b S)) =
        eLpNorm v p.q ν := by
      rw [← hmapTime]
      calc
        eLpNorm prof p.q (Measure.map Subtype.val ν) =
            eLpNorm (fun t : FunctionSpaces.Evolution.Time b S => prof t.val) p.q ν :=
          emb.eLpNorm_map_measure
        _ = eLpNorm v p.q ν := eLpNorm_congr_ae
          (Eventually.of_forall fun t => congrFun hprofComp t)
    have hnormV : eLpNorm v p.q ν = ENNReal.ofReal ‖v‖ := by
      rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v), Lp.norm_def]
    calc
      eLpNorm prof p.q (volume.restrict (Ioo b S)) = eLpNorm v p.q ν := hEq
      _ = ENNReal.ofReal ‖v‖ := hnormV
      _ ≤ ENNReal.ofReal C.toReal := ENNReal.ofReal_le_ofReal hvNorm
      _ = C := ENNReal.ofReal_toReal hCfinite.ne
  have hvSections : ∀ᵐ t ∂ν,
      ((v t).val.fst : Space n → ℝ) =ᵐ[μ] fun x => U (x,t.val) := by
    have hcomp := valueMap.coeFn_compLpL v
    rw [hvValue] at hcomp
    filter_upwards [hcomp, heSection P, hPSections] with t hcomp he hP
    have hvalueLp : (v t).val.fst = V t := by
      calc
        (v t).val.fst = valueMap (v t) :=
          (zeroTrace_valueMap_apply p D.geometry.1 (v t)).symm
        _ = V t := hcomp.symm
    filter_upwards [Lp.ext_iff.mp hvalueLp, he, hP] with x hx heq hp
    exact hx.trans (heq.trans hp)
  have hvValueRaw : ∀ᵐ t ∂volume.restrict (Ioo b S),
      ((prof t).val.fst : Space n → ℝ) =ᵐ[μ] fun x => U (x,t) := by
    rw [← hmapTime]
    apply timeEmb.ae_map_iff.mpr
    filter_upwards [hvSections] with t ht
    rw [show prof t.val = v t from congrFun hprofComp t]
    exact ht
  exact ⟨prof, hprofMem, hprofNorm, hvValueRaw⟩

/-- retain one zero-trace profile through the bounded pointwise limit and glue its
uniform finite-horizon bounds into a profile on the whole half-line.-/
theorem exists_zeroTrace_profile_of_ordered_limit {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n)
    {b M : ℝ} (hM : 0 ≤ M)
    (Uj : ℕ → Space n × ℝ → ℝ) (U : Space n × ℝ → ℝ)
    (hUMeas : AEStronglyMeasurable U
      (volume.restrict (D.carrier ×ˢ Ioi b)))
    (hUjBound : ∀ j, ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioi b),
      0 ≤ Uj j z ∧ Uj j z ≤ M)
    (hUjLimit : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioi b),
      Tendsto (fun j => Uj j z) atTop (𝓝 (U z)))
    (wj : ℕ → ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1)
    (hwjMem : ∀ j, MemLp (wj j) p.q (volume.restrict (Ioi b)))
    (hwjValue : ∀ j, ∀ᵐ t ∂volume.restrict (Ioi b),
      ((wj j t).val.fst : Space n → ℝ) =ᵐ[volume.restrict D.carrier]
        fun x => Uj j (x,t))
    (C : ℝ≥0∞) (hCfinite : C < ⊤)
    (hwjBound : ∀ j S, b < S →
      eLpNorm (wj j) p.q (volume.restrict (Ioo b S)) ≤ C) :
    ∃ w : ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1,
      MemLp w p.q (volume.restrict (Ioi b)) ∧
      ∀ᵐ t ∂volume.restrict (Ioi b),
        ((w t).val.fst : Space n → ℝ) =ᵐ[volume.restrict D.carrier]
          fun x => U (x,t) := by
  exact PParabolic.Obstacle.Internal.Sufficiency.Penalization.zeroTrace_global_of_uniform_horizon_profiles
    p D.carrier D.geometry.1 b U C hCfinite (fun S hbS =>
      finite_horizon_zeroTrace_limit_profile p D hbS hM Uj U hUMeas
        hUjBound hUjLimit wj hwjMem hwjValue C hCfinite hwjBound)

end PParabolic.Supersolutions.Internal.Continuation
