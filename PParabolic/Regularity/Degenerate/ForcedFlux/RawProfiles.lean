/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.FullEnergy
public import PParabolic.Equation.API.WeakForcedSolution
public import PParabolic.Capacity.WholeSpace.WholeSpaceSourceRestriction

import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.Regularity.Degenerate.ForcedFlux.SignedJoint

/-! Raw representatives from a full-energy profile and its physical-time forced equation. -/

public section

open Set MeasureTheory Filter
open scoped ENNReal

noncomputable section

/-- **** (manuscript, `def:weak-solutions`; `sec:flux`): from one supplied full energy witness and
the source H-path bound, construct fixed real-time raw value and gradient representatives with
full energy, a common time-section identification, and the same cylinder bound. -/
theorem PParabolic.Regularity.Internal.Necessity.exists_raw_profile_of_fullEnergyWitness
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (_hbt : b < T)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness
      hn p ho hb
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
      u z d)
    (hbound : ∃ M : ℝ, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ (u.interior t : PParabolic.Space n → ℝ) x ∧
          (u.interior t : PParabolic.Space n → ℝ) x ≤ M) :
    ∃ A : PParabolic.Space n × ℝ → ℝ,
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T A G ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => A (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => G (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (z t).val.snd) ∧
      ∃ M : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        0 ≤ A y ∧ A y ≤ M := by
  classical
  obtain ⟨M, hM⟩ := hbound
  obtain ⟨v, a, hsections⟩ :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.exists_full_joint_value_gradient
      hb z hfull.1
  let hvrep : AEStronglyMeasurable v
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    Lp.aestronglyMeasurable v
  let harep : AEStronglyMeasurable a
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    Lp.aestronglyMeasurable a
  let zraw : ℝ → PParabolic.Sobolev p ho := fun t =>
    if ht : t ∈ Ioo b T then z ⟨t, ht⟩ else 0
  let A : PParabolic.Space n × ℝ → ℝ := fun y =>
    if ht : y.2 ∈ Ioo b T then hvrep.mk v (y.1, ⟨y.2, ht⟩) else 0
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    if ht : y.2 ∈ Ioo b T then harep.mk a (y.1, ⟨y.2, ht⟩) else 0
  have hzrawSubEq : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => zraw t.val) = z := by
    funext t
    dsimp [zraw]
    rw [dif_pos t.property]
  have hApull : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      A (y.1, y.2.val)) = fun y => hvrep.mk v y := by
    funext y
    change (if ht : y.2.val ∈ Ioo b T then
      hvrep.mk v (y.1, ⟨y.2.val, ht⟩) else 0) = hvrep.mk v y
    rw [dif_pos y.2.property]
  have hGpull : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      G (y.1, y.2.val)) = fun y => harep.mk a y := by
    funext y
    change (if ht : y.2.val ∈ Ioo b T then
      harep.mk a (y.1, ⟨y.2.val, ht⟩) else 0) = harep.mk a y
    rw [dif_pos y.2.property]
  have hzrawSub : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => zraw t.val)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    rw [hzrawSubEq]
    exact hfull.1
  have hzraw : MemLp zraw p.q (volume.restrict (Ioo b T)) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff
      (f := zraw)).mp hzrawSub
  have hAmeas : Measurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        A (y.1, y.2.val)) := by
    rw [hApull]
    exact hvrep.stronglyMeasurable_mk.measurable
  have hGmeas : Measurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        G (y.1, y.2.val)) := by
    rw [hGpull]
    exact harep.stronglyMeasurable_mk.measurable
  have hAeq : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      A (y.1, y.2.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] v := by
    filter_upwards [hvrep.ae_eq_mk] with y hy
    rw [congrFun hApull y]
    exact hy.symm
  have hGeq : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      G (y.1, y.2.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] a := by
    filter_upwards [harep.ae_eq_mk] with y hy
    rw [congrFun hGpull y]
    exact hy.symm
  have hALpSub : MemLp
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        A (y.1, y.2.val)) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (memLp_congr_ae hAeq).2 (Lp.memLp v)
  have hGLpSub : MemLp
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        G (y.1, y.2.val)) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (memLp_congr_ae hGeq).2 (Lp.memLp a)
  have hALp : MemLp A p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff
      (f := A)).mp hALpSub
  have hGLp : MemLp G p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff
      (f := G)).mp hGLpSub
  have hvsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        hvrep.mk v (x, t) = v (x, t) := by
    have h := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections
      hvrep.ae_eq_mk
    filter_upwards [h] with t ht
    filter_upwards [ht] with x hx
    exact hx.symm
  have hasections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        harep.mk a (x, t) = a (x, t) := by
    have h := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections
      harep.ae_eq_mk
    filter_upwards [h] with t ht
    filter_upwards [ht] with x hx
    exact hx.symm
  have hprofileSections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => A (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (z t).val.fst ∧
      (fun x => G (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (z t).val.snd := by
    filter_upwards [hsections, hvsections, hasections] with t hs hv ha
    refine ⟨?_, ?_⟩
    · filter_upwards [hv, hs.1] with x hvx hsx
      calc
        A (x, t.val) = hvrep.mk v (x, t) := by
          change (if ht : t.val ∈ Ioo b T then
            hvrep.mk v (x, ⟨t.val, ht⟩) else 0) = _
          rw [dif_pos t.property]
        _ = v (x, t) := hvx
        _ = (z t).val.fst x := hsx
    · filter_upwards [ha, hs.2] with x hax hsx
      calc
        G (x, t.val) = harep.mk a (x, t) := by
          change (if ht : t.val ∈ Ioo b T then
            harep.mk a (x, ⟨t.val, ht⟩) else 0) = _
          rw [dif_pos t.property]
        _ = a (x, t) := hax
        _ = (z t).val.snd x := hsx
  have hvalueProfile : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (z t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (u.interior t : PParabolic.Space n → ℝ) := hfull.2.2.1
  have hsectionsU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => A (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (u.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => G (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (z t).val.snd := by
    filter_upwards [hprofileSections, hvalueProfile] with t hs hu
    exact ⟨hs.1.trans hu, hs.2⟩
  have hprofileSectionsRaw : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (zraw t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => A (x, t)) ∧
      (zraw t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => G (x, t)) := by
    have hsub : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (zraw t.val).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => A (x, t.val)) ∧
        (zraw t.val).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => G (x, t.val)) := by
      filter_upwards [hprofileSections] with t hs
      have hz : zraw t.val = z t := by
        dsimp [zraw]
        rw [dif_pos t.property]
      simpa only [hz] using ⟨hs.1.symm, hs.2.symm⟩
    have hreal :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
        (P := fun t : ℝ =>
          (zraw t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (fun x => A (x, t)) ∧
            (zraw t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (fun x => G (x, t)))).mp hsub
    simpa only [zraw, dif_pos] using hreal
  have henergy := PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_of_profile
      ho hb zraw hzraw hALp.aestronglyMeasurable hGLp.aestronglyMeasurable
      hprofileSectionsRaw
  have hboundSub : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ A (x, t.val) ∧ A (x, t.val) ≤ M := by
    filter_upwards [hM, hsectionsU] with t ht hs
    filter_upwards [ht, hs.1] with x hx hxu
    rw [hxu]
    exact hx
  have hboundSet : MeasurableSet
      {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T |
        0 ≤ A (y.1, y.2.val) ∧ A (y.1, y.2.val) ≤ M} := by
    exact (measurableSet_Ici.preimage hAmeas).inter
      (measurableSet_Iic.preimage hAmeas)
  have hboundProd : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      0 ≤ A (y.1, y.2.val) ∧ A (y.1, y.2.val) ≤ M :=
    (Measure.ae_prod_iff_ae_ae hboundSet).2
      ((Measure.ae_ae_comm hboundSet).2 hboundSub)
  have hboundCylinder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ A y ∧ A y ≤ M :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D) (b := b) (T := T)).mp hboundProd
  exact ⟨A, G, henergy, hsectionsU, M, hboundCylinder⟩

/-- ****: for the supplied full-energy and forced profiles, transfer their signed joint-test
identity to the supplied raw representatives and physical-time forcing. -/
theorem PParabolic.Regularity.Internal.Necessity.satisfiesRawForcedEquation_of_profile_sections
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness
      hn p ho hb
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
      u z d)
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hforced : PParabolic.IsWeakForcedSolution hn p ho hb
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
      f z d)
    (hf : MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hf_nonneg : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      0 ≤ f y)
    (A : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hEnergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T A G)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => A (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (u.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => G (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) :
    let fhat : PParabolic.Space n × ℝ → ℝ := fun y =>
      if ht : y.2 ∈ Ioo b T then f (y.1, ⟨y.2, ht⟩) else 0
    PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation
        p D b T A fhat G ∧
      MemLp fhat ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        0 ≤ fhat y) := by
  classical
  let fhat : PParabolic.Space n × ℝ → ℝ := fun y =>
    if ht : y.2 ∈ Ioo b T then f (y.1, ⟨y.2, ht⟩) else 0
  have hpull : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      fhat (y.1, y.2.val)) = f := by
    funext y
    dsimp [fhat]
    rw [dif_pos y.2.property]
  have hf_sub : MemLp
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        fhat (y.1, y.2.val)) ⊤
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    rw [hpull]
    exact hf
  have hfhat_raw : MemLp fhat ⊤
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff
      (D := D) (b := b) (T := T) (f := fhat)).mp hf_sub
  have hfhat_nonneg_sub :
      ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
        0 ≤ fhat (y.1, y.2.val) := by
    filter_upwards [hf_nonneg] with y hy
    rw [congrFun hpull y]
    exact hy
  have hfhat_nonneg :
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        0 ≤ fhat y :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D) (b := b) (T := T)
      (P := fun y => 0 ≤ fhat y)).mp hfhat_nonneg_sub
  have hjoint := PParabolic.Regularity.Internal.Necessity.fullEnergy_forced_joint_equation
    hn p ho hb
    (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
    hbt u z d hfull f hf hforced A G hEnergy hshare
  have hraw :
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation
        p D b T A fhat G := by
    intro φ
    calc
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p A G φ y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
        ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p A G φ
            (y.1, y.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
        (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
          D b T (fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p A G φ y)).symm
      _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
          f y * φ.val (y.1, y.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := hjoint φ
      _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
          fhat (y.1, y.2.val) * φ.val (y.1, y.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
        apply integral_congr_ae
        filter_upwards with y
        rw [congrFun hpull y]
      _ = ∫ y, fhat y * φ.val y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
          D b T (fun y => fhat y * φ.val y)
  exact ⟨hraw, hfhat_raw, hfhat_nonneg⟩

end
