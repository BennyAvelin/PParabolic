/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Barriers.Degenerate.Reception.EarlierMassComposition
public import PParabolic.Boundary.Reception.CapacitaryReceptionDegenerateEarlierMass
public import PParabolic.Boundary.Reception.CapacitaryReceptionOuterObstacles
public import PParabolic.Regularity.Singular.Reception.Estimate
public import PParabolic.Obstacle.Reception.Singular.CapacitaryReceptionEarlierMass
public import PParabolic.Obstacle.Penalty.LiteralPenaltyTransfer
public import PParabolic.Regularity.Singular.Lower.RawOrder
public import PParabolic.Existence.Reaction.IntervalInvariance
public import PParabolic.Obstacle.Penalty.Sufficiency.PositivePartContinuation
import PParabolic.Regularity.Singular.Reception.BeforeSource
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate
namespace Wiener.LocalEnergy.Degenerate.Reception
end Wiener.LocalEnergy.Degenerate.Reception
namespace Wiener.Reception
end Wiener.Reception
namespace Wiener.Reception.Degenerate
end Wiener.Reception.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy
open Wiener.LocalEnergy.Upper.Continuous.Degenerate
open scoped Topology ENNReal ContDiff
namespace Wiener.LocalEnergy.Degenerate.Reception

private theorem spatialLength_sub_triangle {n : ℕ} (x y : PParabolic.Space n) :
    PParabolic.spatialLength x ≤ PParabolic.spatialLength (x-y) + PParabolic.spatialLength y := by
  have hof : PParabolic.HilbertVec.ofVec x =
      PParabolic.HilbertVec.ofVec (x-y) + PParabolic.HilbertVec.ofVec y := by
    ext i
    simp [PParabolic.HilbertVec.ofVec]
  calc
    PParabolic.spatialLength x = ‖PParabolic.HilbertVec.ofVec x‖ := PParabolic.Analysis.spatialLength_eq_norm _
    _ = ‖PParabolic.HilbertVec.ofVec (x-y) + PParabolic.HilbertVec.ofVec y‖ := by rw [hof]
    _ ≤ ‖PParabolic.HilbertVec.ofVec (x-y)‖ + ‖PParabolic.HilbertVec.ofVec y‖ := norm_add_le _ _
    _ = PParabolic.spatialLength (x-y) + PParabolic.spatialLength y := by rw [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.Analysis.spatialLength_eq_norm]

/-- Source-free localization on each fixed annular cylinder. The ball radius is
fixed before the cylinder is selected. -/
private theorem original_penalty_source_free_annular_cylinder
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (L : ℝ) (hL : 4 < L) (a : ℝ) (ha : 0 ≤ a) (N : ℕ)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (_hcψ : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ PParabolic.euclideanBall (9/8) ×ˢ Icc (-33/8) (-15/8))
    (hψbound : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L)) (-5) 1)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
      (PParabolic.Analysis.isBounded_euclideanBall (8*L)) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
      (by norm_num : (-5:ℝ)<1) 0
      (fun x t z => (N:ℝ)*max (ψ (x,t.val)-z) 0) P)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hushare : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
        (P t : PParabolic.Space n → ℝ))
    (hubound : ∀ y ∈ PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1,
      0 ≤ u y ∧ u y ≤ a)
    (xi : PParabolic.Space n) (hxi : 19/16 ≤ PParabolic.spatialLength xi ∧ PParabolic.spatialLength xi ≤ 29/16)
    (t0 τ : ℝ) (hwindow : Icc t0 (t0+τ) ⊆ Icc (-9/2:ℝ) (-3/2))
    (hτ : 0 < τ) :
    ∃ w : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)))
        t0 (t0+τ) w G ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5:ℝ) 1,
        (fun x => w (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)))]
          (P.interior t : PParabolic.Space n → ℝ) := by
  have hρ : 0 < (1:ℝ)/256 := by norm_num
  have hdiam : (2:ℝ)*(1/256) < 1/16 := by norm_num
  have hUD : PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)) ⊆ PParabolic.euclideanBall (8*L) := by
    intro x hx
    change PParabolic.spatialLength x < 8*L
    have htri := spatialLength_sub_triangle x xi
    have hxiBound : PParabolic.spatialLength xi < 2 := by linarith [hxi.2]
    calc
      PParabolic.spatialLength x ≤ PParabolic.spatialLength (x-xi)+PParabolic.spatialLength xi := htri
      _ < 2*(1/256) + 29/16 := add_lt_add_of_lt_of_le hx hxi.2
      _ < 2 := by norm_num
      _ < 8*L := by nlinarith [hL]
  have hlow (x : PParabolic.Space n) (hx : x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256))) :
      9/8 < PParabolic.spatialLength x := by
    have htri := spatialLength_sub_triangle xi x
    have hrev : PParabolic.spatialLength xi ≤ PParabolic.spatialLength (x-xi) + PParabolic.spatialLength x := by
      have hneg : PParabolic.HilbertVec.ofVec (xi-x) = -PParabolic.HilbertVec.ofVec (x-xi) := by
        ext i
        simp [PParabolic.HilbertVec.ofVec]
      have hnrev : PParabolic.spatialLength (xi-x) = PParabolic.spatialLength (x-xi) := by
        rw [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.Analysis.spatialLength_eq_norm,hneg,norm_neg]
      simpa only [hnrev] using htri
    have hxsmall : PParabolic.spatialLength (x-xi) < 1/16 := by
      exact lt_trans hx hdiam
    linarith [hxi.1]
  have hzero : ∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)),
      ∀ t ∈ Ioo t0 (t0+τ), ψ (x,t) = 0 := by
    intro x hx t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    rcases hψsupport hmem with ⟨hcorex,hcoret⟩
    change PParabolic.spatialLength x < 9/8 at hcorex
    exact (not_lt_of_ge (le_of_lt (hlow x hx))) hcorex
  have hPbound : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L)),
        0 ≤ P t x ∧ P t x ≤ a := by
    intro t
    filter_upwards [hushare t,
      ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (8*L)).measurableSet] with x hshare hx
    have hu := hubound (x,t.val) ⟨hx,⟨t.property.1,t.property.2⟩⟩
    rw [← hshare]
    exact hu
  have htleft : -5 ≤ t0 := by
    have h := hwindow (show t0 ∈ Icc t0 (t0+τ) from
      ⟨le_rfl,le_of_lt (lt_add_of_pos_right t0 hτ)⟩)
    linarith [h.1]
  have htright : t0+τ ≤ 1 := by
    have h := hwindow (show t0+τ ∈ Icc t0 (t0+τ) from
      ⟨(le_of_lt (lt_add_of_pos_right t0 hτ)),le_rfl⟩)
    linarith [h.2]
  exact PParabolic.Boundary.Internal.LocalEnergy.Degenerate.Reception.original_penalty_source_free_local_solution hn p hp2 L a ha N ψ hψ
    hψbound P hP hPbound hUD htleft htright hzero


private theorem sourcefree_value_eq_original_ae
    {n : ℕ} {p : PParabolic.Exponent} {L : ℝ} {U : Set (PParabolic.Space n)} {t0 τ : ℝ}
    {P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L)) (-5) 1}
    {u w : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hsol : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p U t0 (t0+τ) w G)
    (hsourceShare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5:ℝ) 1,
      (fun x => w (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] (P.interior t : PParabolic.Space n → ℝ))
    (huserShare : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
        (P t : PParabolic.Space n → ℝ))
    (hucont : ContinuousOn u (PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1))
    (hUopen : IsOpen U) (hUD : U ⊆ PParabolic.euclideanBall (8*L))
    (htwindow : Icc t0 (t0+τ) ⊆ Icc (-9/2:ℝ) (-3/2)) :
    w =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U t0 (t0+τ)] u := by
  have hinterval : Ioo t0 (t0+τ) ⊆ Ioo (-5:ℝ) 1 := by
    intro t ht
    have htcc : t ∈ Icc t0 (t0+τ) := ⟨ht.1.le,ht.2.le⟩
    have h := htwindow htcc
    constructor <;> linarith [h.1,h.2]
  let Q : ℝ → Prop := fun t =>
    if ht : t ∈ Ioo (-5:ℝ) 1 then
      (fun x => w (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
        (P.interior ⟨t,ht.1,ht.2⟩ : PParabolic.Space n → ℝ)
    else True
  have hsourceTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5:ℝ) 1, Q t.val := by
    filter_upwards [hsourceShare] with t ht
    simpa only [Q,dif_pos t.property] using ht
  have hsourceReal := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff).mp hsourceTime
  have hsourceLocal := ae_mono (Measure.restrict_mono hinterval le_rfl) hsourceReal
  have hsections : ∀ᵐ t ∂volume.restrict (Ioo t0 (t0+τ)),
      ∀ᵐ x ∂volume.restrict U, w (x,t) = u (x,t) := by
    filter_upwards [hsourceLocal,ae_restrict_mem measurableSet_Ioo] with t hwt ht
    have htcc : t ∈ Icc t0 (t0+τ) := ⟨ht.1.le,ht.2.le⟩
    have hwindow := htwindow htcc
    have hbig : t ∈ Ioo (-5:ℝ) 1 := by constructor <;> linarith [hwindow.1,hwindow.2]
    have hwt' : (fun x => w (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
        (P.interior ⟨t,hbig.1,hbig.2⟩ : PParabolic.Space n → ℝ) := by
      simpa only [Q,dif_pos hbig] using hwt
    let tc : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1 := ⟨t,by linarith [hwindow.1],by linarith [hwindow.2]⟩
    have huser := ae_mono (Measure.restrict_mono hUD le_rfl) (huserShare tc)
    have htimeVal : (P.interior ⟨t,hbig.1,hbig.2⟩ : PParabolic.Space n → ℝ) =
        (P tc : PParabolic.Space n → ℝ) := by rfl
    filter_upwards [hwt',huser] with x hxw hxu
    exact hxw.trans ((congrFun htimeVal x).trans hxu.symm)
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U t0 (t0+τ) =
      (volume.restrict U).prod (volume.restrict (Ioo t0 (t0+τ))) := rfl
  have hwmeas : AEStronglyMeasurable w
      ((volume.restrict U).prod (volume.restrict (Ioo t0 (t0+τ)))) := by
    rw [← hμ]
    exact hsol.toHasLocalEnergy.value_aestronglyMeasurable
  have hucontLocal : ContinuousOn u (U ×ˢ Ioo t0 (t0+τ)) := by
    apply hucont.mono
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    refine ⟨hUD hx,?_⟩
    have htcc : t ∈ Icc t0 (t0+τ) := ⟨ht.1.le,ht.2.le⟩
    have h := htwindow htcc
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have humeas : AEStronglyMeasurable u
      ((volume.restrict U).prod (volume.restrict (Ioo t0 (t0+τ)))) := by
    have hset : MeasurableSet (U ×ˢ Ioo t0 (t0+τ)) :=
      hUopen.measurableSet.prod isOpen_Ioo.measurableSet
    have hcontMeas : AEStronglyMeasurable u
        (volume.restrict (U ×ˢ Ioo t0 (t0+τ))) :=
      hucontLocal.aestronglyMeasurable hset
    have hmeasure : (volume.restrict U).prod (volume.restrict (Ioo t0 (t0+τ))) =
        volume.restrict (U ×ˢ Ioo t0 (t0+τ)) := by
      rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    rw [← hmeasure] at hcontMeas
    exact hcontMeas
  have hprod := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections hwmeas humeas hsections
  rw [hμ]
  exact hprod


private theorem physicalBall_toReal_ratio {n : ℕ} (xi : PParabolic.Space n)
    {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    (volume (PParabolic.euclideanBall (n := n) L)).toReal /
      (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*r))).toReal = (L/(2*r))^n := by
  rw [← PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero (n := n) L,
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal (0 : PParabolic.Space n) hL,
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal xi (mul_pos (by norm_num : (0:ℝ)<2) hr),
    div_pow]
  have hv : (volume (PParabolic.euclideanBall (n := n) 1)).toReal ≠ 0 := by
    exact ne_of_gt (by
      simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
        PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos (0 : PParabolic.Space n) (by norm_num : (0:ℝ)<1))
  field_simp

private theorem original_degenerate_local_average_bound
    {n : ℕ} (L : ℝ) (hL : 4 < L) (a : ℝ) (ha : 0 ≤ a)
    (A : ℝ) (_hA : 0 ≤ A) (u : PParabolic.Space n × ℝ → ℝ)
    (hucont : ContinuousOn u (PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1))
    (hubound : ∀ y ∈ PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1,
      0 ≤ u y ∧ u y ≤ a)
    (hglobal : ∀ t ∈ Icc (-17/4:ℝ) (-7/4),
      (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2)).toReal⁻¹ *
        ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2, u (x,t) ≤ A)
    (xi : PParabolic.Space n) (hxi : 19/16 ≤ PParabolic.spatialLength xi ∧ PParabolic.spatialLength xi ≤ 29/16)
    (t0 τ : ℝ) (hwindow : Icc t0 (t0+τ) ⊆ Icc (-17/4:ℝ) (-7/4))
    (hτ : 0 < τ) (w : PParabolic.Space n × ℝ → ℝ)
    (hwu : w =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256))) t0 (t0+τ)] u) :
    (∀ᵐ t ∂volume.restrict (Ioo t0 (t0+τ)),
      (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)))).toReal⁻¹ *
        ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)), w (x,t) ≤ A*(2/(2*(1/256)))^n) ∧
    (∀ᵐ t ∂volume.restrict (Ioo t0 (t0+τ)),
      0 ≤ (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)))).toReal⁻¹ *
        ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)), w (x,t)) ∧
    essSup (fun t => (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)))).toReal⁻¹ *
      ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)), w (x,t))
      (volume.restrict (Ioo t0 (t0+τ))) ≤ A*(2/(2*(1/256)))^n := by
  let B : Set (PParabolic.Space n) := PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256))
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall 2
  have hBsubset : B ⊆ D := by
    intro x hx
    change PParabolic.spatialLength x < 2
    have htri := spatialLength_sub_triangle x xi
    calc
      PParabolic.spatialLength x ≤ PParabolic.spatialLength (x-xi)+PParabolic.spatialLength xi := htri
      _ < 2*(1/256)+29/16 := add_lt_add_of_lt_of_le hx hxi.2
      _ < 2 := by norm_num
  have hDsubset : D ⊆ PParabolic.euclideanBall (8*L) := by
    intro x hx
    change PParabolic.spatialLength x < 2 at hx
    change PParabolic.spatialLength x < 8*L
    exact hx.trans (by linarith only [hL])
  have hVglobal : 0 < (volume D).toReal := by
    change 0 < (volume (PParabolic.euclideanBall (n := n) 2)).toReal
    rw [← PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero (n := n) 2]
    exact PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos (0 : PParabolic.Space n) (by norm_num : (0:ℝ)<2)
  have hVsmall : 0 < (volume B).toReal := by
    change 0 < (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)))).toReal
    exact PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos xi (by norm_num : (0:ℝ)<2*(1/256))
  have hratio := physicalBall_toReal_ratio xi (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<1/256)
  have hmeasure : volume.restrict B ≤ volume.restrict D :=
    Measure.restrict_mono hBsubset le_rfl
  have hsections := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hwu
  have htimeMass (t : ℝ) (ht : t ∈ Ioo t0 (t0+τ)) :
      t ∈ Icc (-17/4:ℝ) (-7/4) := hwindow ⟨ht.1.le,ht.2.le⟩
  have hglobalInt (t : ℝ) (ht : t ∈ Icc (-17/4:ℝ) (-7/4)) :
      Integrable (fun x => u (x,t)) (volume.restrict D) := by
    let : IsFiniteMeasure (volume.restrict D) :=
      isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall 2).measure_lt_top.ne
    have hcontSlice : ContinuousOn (fun x => u (x,t)) D := by
      apply hucont.comp (continuousOn_id.prodMk continuousOn_const)
      intro x hx
      have ht5 : t ∈ Icc (-5:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
      exact ⟨hDsubset hx,ht5⟩
    have hsm : AEStronglyMeasurable (fun x => u (x,t)) (volume.restrict D) :=
      hcontSlice.aestronglyMeasurable (PParabolic.Analysis.isOpen_euclideanBall 2).measurableSet
    have hboundAE : ∀ᵐ x ∂volume.restrict D, ‖u (x,t)‖ ≤ a := by
      filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall 2).measurableSet] with x hx
      have hu := hubound (x,t) ⟨hDsubset hx, by
        constructor <;> linarith [ht.1,ht.2]⟩
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [ha,hu.1],hu.2⟩
    exact Integrable.of_bound hsm a hboundAE
  have hmassSmall (t : ℝ) (ht : t ∈ Icc (-17/4:ℝ) (-7/4)) :
      ∫ x in B, u (x,t) ≤ A*(volume D).toReal := by
    have hmass0 := hglobal t ht
    have hmassD : (volume D).toReal⁻¹ * ∫ x in D, u (x,t) ≤ A := by
      dsimp only [D]
      rw [show PParabolic.euclideanBall (n := n) 2 = PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 from
        (PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq (n := n) 2).symm]
      exact hmass0
    have hnonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,t) := by
      filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall 2).measurableSet] with x hx
      exact (hubound (x,t) ⟨hDsubset hx,by constructor <;> linarith [ht.1,ht.2]⟩).1
    have hIsmall := integral_mono_measure hmeasure hnonneg (hglobalInt t ht)
    have hId := (inv_mul_le_iff₀ hVglobal).mp hmassD
    exact hIsmall.trans (by simpa only [mul_comm A] using hId)
  have hAvgBound : ∀ᵐ t ∂volume.restrict (Ioo t0 (t0+τ)),
      (volume B).toReal⁻¹ * ∫ x in B, w (x,t) ≤ A*(2/(2*(1/256)))^n := by
    filter_upwards [hsections,ae_restrict_mem measurableSet_Ioo] with t hsection ht
    have htglobal := htimeMass t ht
    have hEq : (∫ x in B, w (x,t)) = ∫ x in B, u (x,t) :=
      integral_congr_ae hsection
    rw [hEq]
    calc
      (volume B).toReal⁻¹ * ∫ x in B, u (x,t) ≤
          (volume B).toReal⁻¹ * (A*(volume D).toReal) :=
        mul_le_mul_of_nonneg_left (hmassSmall t htglobal) (inv_nonneg.mpr hVsmall.le)
      _ = A*((volume D).toReal/(volume B).toReal) := by rw [div_eq_mul_inv]; ring
      _ = A*(2/(2*(1/256)))^n := by rw [hratio]
  have hAvgNonneg : ∀ᵐ t ∂volume.restrict (Ioo t0 (t0+τ)),
      0 ≤ (volume B).toReal⁻¹ * ∫ x in B, w (x,t) := by
    filter_upwards [hsections,ae_restrict_mem measurableSet_Ioo] with t hsection ht
    have htglobal := htimeMass t ht
    have hu0 : ∀ᵐ x ∂volume.restrict B, 0 ≤ u (x,t) := by
      filter_upwards [ae_restrict_mem (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall xi (2*(1/256))).measurableSet] with x hx
      exact (hubound (x,t) ⟨hDsubset (hBsubset hx),by constructor <;> linarith [htglobal.1,htglobal.2]⟩).1
    have hwi := integral_congr_ae hsection
    rw [hwi]
    exact mul_nonneg (inv_nonneg.mpr hVsmall.le)
      (integral_nonneg_of_ae hu0)
  have htimeNe : volume.restrict (Ioo t0 (t0+τ)) ≠ 0 := by
    intro hz
    have hzero := Measure.restrict_eq_zero.mp hz
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hzero
    exact (sub_pos.mpr (lt_add_of_pos_right t0 hτ)).not_ge hzero
  let : NeBot (ae (volume.restrict (Ioo t0 (t0+τ)))) := ae_neBot.mpr htimeNe
  refine ⟨hAvgBound,hAvgNonneg,?_⟩
  exact essSup_le_of_ae_le _ hAvgBound
    (isCoboundedUnder_le_of_eventually_le (ae (volume.restrict (Ioo t0 (t0+τ)))) hAvgNonneg)





theorem _root_.PParabolic.Boundary.Internal.LocalEnergy.Degenerate.Reception.reception_e13_from_earlier_mass
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (L A : ℝ) (hL : 4 < L) (hA : 0 ≤ A) :
    ∃ C0 K : ℝ, 0 < C0 ∧ 0 ≤ K ∧
      ∀ (a : ℝ), 0 ≤ a → ∀ (N : ℕ), 1 ≤ N →
      ∀ (ψ : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ →
        HasCompactSupport ψ →
        tsupport ψ ⊆ PParabolic.euclideanBall (9/8) ×ˢ Icc (-33/8) (-15/8) →
        (∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) →
        ∀ (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L)) (-5) 1),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
          (PParabolic.Analysis.isBounded_euclideanBall (8*L)) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
          (by norm_num : (-5:ℝ)<1) 0
          (fun x t z => (N:ℝ)*max (ψ (x,t.val)-z) 0) P →
        ∀ (u : PParabolic.Space n × ℝ → ℝ),
        ContinuousOn u (PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1) →
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
          (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
            (P t : PParabolic.Space n → ℝ)) →
        (∀ y ∈ PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1,
          0 ≤ u y ∧ u y ≤ a) →
        (∀ t ∈ Icc (-17/4:ℝ) (-7/4),
          (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2)).toReal⁻¹ *
            ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2, u (x,t) ≤ A) →
        ∀ (xi : PParabolic.Space n), 19/16 ≤ PParabolic.spatialLength xi → PParabolic.spatialLength xi ≤ 29/16 →
        ∀ (t0 τ : ℝ), Icc t0 (t0+τ) ⊆ Icc (-17/4:ℝ) (-7/4) → 0 < τ →
        essSup u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (1/256))
          (t0+τ/2) (t0+τ)) ≤
          C0*((1/256)^p.val/τ)^(1/(p.val-2)) +
            C0*τ/(1/256)^p.val*K^(p.val-1) := by
  obtain ⟨C0,hC0,hE13⟩ :=
    PParabolic.IsWeakSubsolution.localUpperBound_degenerate n hn p hp2
  let K : ℝ := A*(2/(2*(1/256)))^n
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨C0,K,hC0,hK,?_⟩
  intro a ha N _hN ψ hψ hcψ hψsupport hψbound P hP u hucont hushare hubound hglobal
    xi hxiLower hxiUpper t0 τ hwindow hτ
  have hxi : 19/16 ≤ PParabolic.spatialLength xi ∧ PParabolic.spatialLength xi ≤ 29/16 :=
    ⟨hxiLower,hxiUpper⟩
  have hwideWindow : Icc t0 (t0+τ) ⊆ Icc (-9/2:ℝ) (-3/2) := by
    intro s hs
    have hsI := hwindow hs
    exact ⟨by linarith only [hsI.1], by linarith only [hsI.2]⟩
  obtain ⟨w,G,hsol,hsourceShare⟩ :=
    Wiener.LocalEnergy.Degenerate.Reception.original_penalty_source_free_annular_cylinder n hn p hp2 L hL a ha N ψ hψ
      hcψ hψsupport hψbound P hP u hushare hubound xi hxi t0 τ hwideWindow hτ
  let U : Set (PParabolic.Space n) := PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256))
  have hUopen : IsOpen U := PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall xi (2*(1/256))
  have hUD : U ⊆ PParabolic.euclideanBall (8*L) := by
    intro x hx
    change PParabolic.spatialLength x < 8*L
    have htri := Wiener.LocalEnergy.Degenerate.Reception.spatialLength_sub_triangle x xi
    calc
      PParabolic.spatialLength x ≤ PParabolic.spatialLength (x-xi)+PParabolic.spatialLength xi := htri
      _ < 2*(1/256)+29/16 := add_lt_add_of_lt_of_le hx hxiUpper
      _ < 2 := by norm_num
      _ < 8*L := by nlinarith [hL]
  have hwu := Wiener.LocalEnergy.Degenerate.Reception.sourcefree_value_eq_original_ae hsol hsourceShare hushare hucont
    hUopen hUD hwideWindow
  have hmu : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U t0 (t0+τ) =
      volume.restrict (U ×ˢ Ioo t0 (t0+τ)) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  have hboundU : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U t0 (t0+τ),
      0 ≤ u y ∧ u y ≤ a := by
    rw [hmu]
    filter_upwards [ae_restrict_mem (hUopen.prod isOpen_Ioo).measurableSet] with y hy
    rcases y with ⟨x,t⟩
    rcases hy with ⟨hx,ht⟩
    have htOrig : t ∈ Icc (-5:ℝ) 1 := by
      have h := hwindow ⟨ht.1.le,ht.2.le⟩
      constructor <;> linarith [h.1,h.2]
    exact hubound (x,t) ⟨hUD hx,htOrig⟩
  have hboundW : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U t0 (t0+τ),
      0 ≤ w y ∧ w y ≤ a := by
    filter_upwards [hwu,hboundU] with y hyw hy
    rw [hyw]
    exact hy
  have hAvg := Wiener.LocalEnergy.Degenerate.Reception.original_degenerate_local_average_bound L hL a ha A hA u
    hucont hubound hglobal xi hxi t0 τ hwindow hτ w hwu
  rcases hAvg with ⟨hAvgBound,hAvgNonneg,hAvgSup⟩
  have htimeNe : volume.restrict (Ioo t0 (t0+τ)) ≠ 0 := by
    intro hz
    have hzero := Measure.restrict_eq_zero.mp hz
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hzero
    exact (sub_pos.mpr (lt_add_of_pos_right t0 hτ)).not_ge hzero
  let : NeBot (ae (volume.restrict (Ioo t0 (t0+τ)))) := ae_neBot.mpr htimeNe
  have hboundedUnder := isBoundedUnder_of_eventually_le hAvgBound
  have haeSup := ae_le_essSup hboundedUnder
  obtain ⟨t,htnonneg,htsup⟩ := (hAvgNonneg.and haeSup).exists
  have hAvgSup0 : 0 ≤ essSup
      (fun t => (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)))).toReal⁻¹ *
        ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)), w (x,t))
      (volume.restrict (Ioo t0 (t0+τ))) := htnonneg.trans htsup
  have hq : 0 < p.val-1 := sub_pos.mpr p.one_lt
  have hpow := Real.rpow_le_rpow hAvgSup0 hAvgSup hq.le
  have hlocal := (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.toSubsolution (h := hsol))
  have hE13 := hE13 xi t0 (1/256) τ τ (by norm_num : (0:ℝ)<1/256) hτ le_rfl
    w G hlocal a hboundW
  have hcoef : 0 ≤ C0*τ/(1/256)^p.val :=
    div_nonneg (mul_nonneg hC0.le hτ.le)
      (Real.rpow_nonneg (by norm_num : (0:ℝ)≤1/256) _)
  have hboundWsup : essSup w
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (1/256))
        (t0+τ/2) (t0+τ)) ≤
        C0*((1/256)^p.val/τ)^(1/(p.val-2)) +
          C0*τ/(1/256)^p.val*K^(p.val-1) := by
    calc
      essSup w
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (1/256))
            (t0+τ/2) (t0+τ)) ≤
          C0*((1/256)^p.val/τ)^(1/(p.val-2)) +
            C0*τ/(1/256)^p.val *
              (essSup (fun t => (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)))).toReal⁻¹ *
                ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall xi (2*(1/256)), w (x,t))
                (volume.restrict (Ioo t0 (t0+τ))))^(p.val-1) := hE13
      _ ≤ C0*((1/256)^p.val/τ)^(1/(p.val-2)) +
            C0*τ/(1/256)^p.val*K^(p.val-1) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow hcoef)
  have hballSub : PParabolic.FunctionSpaces.quantitativePhysicalBall xi (1/256) ⊆ U := by
    intro x hx
    change PParabolic.spatialLength (x-xi) < 2*(1/256)
    exact lt_of_lt_of_le hx (by norm_num)
  have htimeSub : Ioo (t0+τ/2) (t0+τ) ⊆ Ioo t0 (t0+τ) := by
    intro t ht
    exact ⟨by nlinarith [hτ,ht.1],ht.2⟩
  have hwuReceiver := ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hballSub htimeSub) hwu
  rw [essSup_congr_ae hwuReceiver] at hboundWsup
  exact hboundWsup


private theorem pointwise_bound_of_receiver_essSup
    {n : ℕ} (u : PParabolic.Space n × ℝ → ℝ) (L a : ℝ)
    (hucont : ContinuousOn u (PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1))
    (hubound : ∀ y ∈ PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1,
      0 ≤ u y ∧ u y ≤ a)
    (xi : PParabolic.Space n) (r b c M : ℝ)
    (hball : PParabolic.FunctionSpaces.quantitativePhysicalBall xi r ⊆ PParabolic.euclideanBall (8*L))
    (htime : Ioo b c ⊆ Icc (-5:ℝ) 1)
    (hess : essSup u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall xi r) b c) ≤ M) :
    ∀ y ∈ PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall xi r) b c, u y ≤ M := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall xi r) b c =
      volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall xi r ×ˢ Ioo b c) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  have hupper : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall xi r) b c,
      u y ≤ a := by
    rw [hμ]
    filter_upwards [ae_restrict_mem
      ((PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall xi r).prod isOpen_Ioo).measurableSet] with y hy
    rcases y with ⟨x,t⟩
    rcases hy with ⟨hx,ht⟩
    exact (hubound (x,t) ⟨hball hx,htime ht⟩).2
  have haeSup := ae_le_essSup (isBoundedUnder_of_eventually_le hupper)
  have hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall xi r) b c,
      u y ≤ M := haeSup.mono (fun _ hy => hy.trans hess)
  have hcont : ContinuousOn u
      (PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall xi r) b c) := by
    apply hucont.mono
    intro y hy
    exact ⟨hball hy.1,htime hy.2⟩
  exact PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.pointwise_le_of_ae
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall xi r) hcont hbound


theorem _root_.PParabolic.Boundary.Internal.LocalEnergy.Degenerate.Reception.reception_annular_height_from_earlier_mass
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (L A : ℝ) (hL : 4 < L) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : ℝ), 0 ≤ a → ∀ (N : ℕ), 1 ≤ N →
      ∀ (ψ : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ →
        HasCompactSupport ψ →
        tsupport ψ ⊆ PParabolic.euclideanBall (9/8) ×ˢ Icc (-33/8) (-15/8) →
        (∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) →
        ∀ (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L)) (-5) 1),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
          (PParabolic.Analysis.isBounded_euclideanBall (8*L)) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
          (by norm_num : (-5:ℝ)<1) 0
          (fun x t z => (N:ℝ)*max (ψ (x,t.val)-z) 0) P →
        ∀ (u : PParabolic.Space n × ℝ → ℝ),
        ContinuousOn u (PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1) →
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
          (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
            (P t : PParabolic.Space n → ℝ)) →
        (∀ y ∈ PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1,
          0 ≤ u y ∧ u y ≤ a) →
        (∀ t ∈ Icc (-17/4:ℝ) (-7/4),
          (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2)).toReal⁻¹ *
            ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2, u (x,t) ≤ A) →
        ∀ y ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n ×ˢ
            PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime, u y ≤ C := by
  obtain ⟨C0,K,hC0,hK,hCylinder⟩ :=
    PParabolic.Boundary.Internal.LocalEnergy.Degenerate.Reception.reception_e13_from_earlier_mass n hn p hp2 L A hL hA
  let ρ : ℝ := 1/256
  let h : ℝ := ρ^p.val
  let C : ℝ := C0*(1/4)^(1/(p.val-2)) + 4*C0*K^(p.val-1)
  have hρ : 0 < ρ := by norm_num [ρ]
  have hρle : ρ ≤ 1 := by norm_num [ρ]
  have hhpow : h ≤ (1/256:ℝ)^(2:ℝ) := by
    dsimp only [h,ρ]
    exact Real.rpow_le_rpow_of_exponent_ge
      (by norm_num : (0:ℝ)<1/256) (by norm_num : (1/256:ℝ)≤1)
      (by linarith [hp2] : (2:ℝ)≤p.val)
  have hhsmall : 4*h < 1/32 := by
    dsimp only [h]
    calc
      4*(ρ^p.val) ≤ 4*(1/256:ℝ)^2 := mul_le_mul_of_nonneg_left hhpow (by norm_num)
      _ < 1/32 := by norm_num
  have hh : 0 < h := Real.rpow_pos_of_pos hρ _
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨C,hC,?_⟩
  intro a ha N hN ψ hψ hcψ hψsupport hψbound P hP u hucont hushare hubound hglobal
  let Ω : Set (PParabolic.Space n × ℝ) :=
    PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n ×ˢ
      PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime
  have hΩcompact : IsCompact Ω := by
    exact (PParabolic.Regularity.Internal.LocalEnergy.Annular.isCompact_closedOuterAnnulus n).prod isCompact_Icc
  let V : Ω → Set (PParabolic.Space n × ℝ) := fun z =>
    PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall z.val.1 ρ) (z.val.2-h) (z.val.2+h)
  have hVopen (z : Ω) : IsOpen (V z) :=
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall z.val.1 ρ).prod isOpen_Ioo
  have hVcover : Ω ⊆ ⋃ z : Ω, V z := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⟨y,hy⟩,?_⟩
    change y.1 ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y.1 ρ ∧
      y.2 ∈ Ioo (y.2-h) (y.2+h)
    constructor
    · change PParabolic.spatialLength (y.1-y.1) < ρ
      simpa [PParabolic.Analysis.spatialLength_eq_norm] using hρ
    · constructor <;> linarith [hh]
  obtain ⟨S,hS⟩ := hΩcompact.elim_finite_subcover V hVopen hVcover
  intro y hy
  obtain ⟨z,hzS,hyV⟩ := Set.mem_iUnion₂.mp (hS hy)
  have hxiSet : z.val.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n := z.property.1
  have htSet : z.val.2 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime := z.property.2
  let xi : PParabolic.Space n := z.val.1
  let t : ℝ := z.val.2
  have htBounds : (-67/16:ℝ) ≤ t ∧ t ≤ -57/32 := htSet
  have hwindow : Icc (t-3*h) (t+h) ⊆ Icc (-17/4:ℝ) (-7/4) := by
    intro s hs
    exact ⟨by linarith only [htBounds.1, hhsmall, hs.1],
      by linarith only [htBounds.2, hhsmall, hs.2]⟩
  have hwindow' : Icc (t-3*h) ((t-3*h)+4*h) ⊆ Icc (-17/4:ℝ) (-7/4) := by
    simpa only [show (t-3*h)+4*h=t+h by ring] using hwindow
  have hE13 : essSup u
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall xi ρ) (t-h) (t+h)) ≤ C := by
    have hτ : 0 < 4*h := mul_pos (by norm_num) hh
    have hlocal := hCylinder a ha N hN ψ hψ hcψ hψsupport hψbound P hP
      u hucont hushare hubound hglobal xi hxiSet.1 hxiSet.2 (t-3*h) (4*h) hwindow' hτ
    have hstart : (t-3*h)+(4*h)/2 = t-h := by ring
    have hend : (t-3*h)+4*h = t+h := by ring
    have hfirst : (1/256:ℝ)^p.val/(4*h) = 1/4 := by
      dsimp only [h,ρ]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<1/256) p.val)]
    have hsecond : (4*h)/(1/256:ℝ)^p.val = 4 := by
      dsimp only [h,ρ]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<1/256) p.val)]
    have hrhs : C0*((1/256:ℝ)^p.val/(4*h))^(1/(p.val-2)) +
        C0*(4*h)/(1/256:ℝ)^p.val*K^(p.val-1) = C := by
      dsimp only [C]
      rw [hfirst]
      have hsecondTerm : C0 * (4*h) / (1/256:ℝ)^p.val * K^(p.val-1) =
          4*C0*K^(p.val-1) := by
        calc
          C0 * (4*h) / (1/256:ℝ)^p.val * K^(p.val-1) =
              C0 * ((4*h)/(1/256:ℝ)^p.val) * K^(p.val-1) := by ring
          _ = C0 * 4 * K^(p.val-1) := by rw [hsecond]
          _ = 4*C0*K^(p.val-1) := by ring
      rw [hsecondTerm]
    rw [← hstart,← hend]
    calc
      _ ≤ C0*((1/256:ℝ)^p.val/(4*h))^(1/(p.val-2)) +
          C0*(4*h)/(1/256:ℝ)^p.val*K^(p.val-1) := hlocal
      _ = C := hrhs
  have hball : PParabolic.FunctionSpaces.quantitativePhysicalBall xi ρ ⊆ PParabolic.euclideanBall (8*L) := by
    intro x hx
    change PParabolic.spatialLength x < 8*L
    have htri := Wiener.LocalEnergy.Degenerate.Reception.spatialLength_sub_triangle x xi
    calc
      PParabolic.spatialLength x ≤ PParabolic.spatialLength (x-xi)+PParabolic.spatialLength xi := htri
      _ < ρ+29/16 := add_lt_add_of_lt_of_le hx hxiSet.2
      _ < 2 := by norm_num [ρ]
      _ < 8*L := by nlinarith [hL]
  have htime : Ioo (t-h) (t+h) ⊆ Icc (-5:ℝ) 1 := by
    intro s hs
    have hsI := hwindow ⟨by linarith only [hs.1, hh], hs.2.le⟩
    exact ⟨by linarith only [hsI.1], by linarith only [hsI.2]⟩
  have hpoint := Wiener.LocalEnergy.Degenerate.Reception.pointwise_bound_of_receiver_essSup u L a hucont hubound
    xi ρ (t-h) (t+h) C hball htime hE13
  exact hpoint y hyV

end Wiener.LocalEnergy.Degenerate.Reception

namespace Wiener.Reception.Degenerate
open Evolution Wiener.Reception.Singular

private theorem reception_degenerate_temporal_mass_bound {n : ℕ} (L : ℝ) (hL : 4 < L) {B Kt : ℝ} (hB : 0 ≤ B) (hKt : 0 ≤ Kt)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (8*L)) (-5) 1)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 → ℝ)
    (hUi : Integrable U (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (8*L)) (-5) 1))
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
      (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))] u.interior t)
    (hnonneg : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L)), 0 ≤ u t x)
    (hmass : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1, t.val ∈ Icc (-17/4:ℝ) (-7/4) →
      (∫ x in PParabolic.euclideanBall 2, u t x) ≤ B)
    (φ : PParabolic.Space n → ℝ) (ζ : ℝ → ℝ)
    (hφ : Continuous φ) (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hsφ : tsupport φ ⊆ PParabolic.euclideanBall (7/4))
    (hd : ∀ t, |deriv ζ t| ≤ Kt)
    (hdloc : ∀ t, deriv ζ t ≠ 0 → t ∈ Icc (-17/4:ℝ) (-7/4))
    (htemp : Integrable (fun y => U y * φ y.1 * deriv ζ y.2.val)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (8*L)) (-5) 1)) :
    -(∫ y, U y * φ y.1 * deriv ζ y.2.val
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (8*L)) (-5) 1) ≤ 6 * (B * Kt) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (8*L))) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (8*L)).measure_lt_top.ne
  have hpoint : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
      -(∫ x, U (x,t) * φ x * deriv ζ t.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))) ≤ B*Kt := by
    filter_upwards [hshare,hUi.prod_left_ae] with t ht hi
    by_cases hd0 : deriv ζ t.val = 0
    · simp only [hd0,mul_zero,integral_zero,neg_zero]
      exact mul_nonneg hB hKt
    have htI := hdloc t.val hd0
    have hiφ : Integrable (fun x => U (x,t)*φ x) (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))) :=
      hi.mul_bdd hφ.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hφ01 x).1]
        exact (hφ01 x).2)
    have hw : Integrable (u.interior t : PParabolic.Space n → ℝ) (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))) :=
      (Lp.memLp (u.interior t)).integrable (by norm_num)
    have hA0 : 0 ≤ ∫ x, U (x,t)*φ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L)) := by
      apply integral_nonneg_of_ae
      filter_upwards [ht,hnonneg (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hu0
      rw [hx]
      exact mul_nonneg hu0 (hφ01 x).1
    have hA : (∫ x, U (x,t)*φ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))) ≤ B := by
      calc
        _ = ∫ x in PParabolic.euclideanBall 2, U (x,t)*φ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L)) := by
          symm
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro x hx
          have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => by
            apply hx
            have h := hsφ hmem
            change PParabolic.spatialLength x < 2
            change PParabolic.spatialLength x < 7/4 at h
            linarith only [h])
          rw [hφ0,mul_zero]
        _ ≤ ∫ x in PParabolic.euclideanBall 2, u.interior t x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L)) := by
          apply integral_mono_ae hiφ.integrableOn hw.integrableOn
          filter_upwards [ae_restrict_of_ae ht,ae_restrict_of_ae (hnonneg (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))]
            with x hx hu0
          rw [hx]
          exact mul_le_of_le_one_right hu0 (hφ01 x).2
        _ = ∫ x in PParabolic.euclideanBall 2, u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x := by
          change (∫ x, u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x
            ∂(volume.restrict (PParabolic.euclideanBall (8*L))).restrict (PParabolic.euclideanBall 2)) = _
          rw [Measure.restrict_restrict (PParabolic.Analysis.isOpen_euclideanBall 2).measurableSet,
            inter_eq_left.mpr (by
              intro x hx
              change PParabolic.spatialLength x < 8*L
              change PParabolic.spatialLength x < 2 at hx
              nlinarith only [hx, hL])]
        _ ≤ B := hmass (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) htI
    rw [integral_mul_const]
    calc
      _ = (∫ x, U (x,t)*φ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))) * (-deriv ζ t.val) := by ring
      _ ≤ (∫ x, U (x,t)*φ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))) * Kt :=
        mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hd t.val)) hA0
      _ ≤ B*Kt := mul_le_mul_of_nonneg_right hA hKt
  have htime : (PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1).real univ = (6:ℝ) := by
    rw [Measure.real,PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ,Real.volume_Ioo]
    norm_num
  calc
    _ = ∫ t, -(∫ x, U (x,t)*φ x*deriv ζ t.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L)))
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1 := by
      exact (congrArg Neg.neg (integral_prod_symm _ htemp)).trans (integral_neg _).symm
    _ ≤ ∫ _t : PParabolic.FunctionSpaces.Evolution.Time (-5) 1, B*Kt ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1 :=
      integral_mono_ae htemp.integral_prod_right.neg (integrable_const _) hpoint
    _ = 6*(B*Kt) := by rw [integral_const,smul_eq_mul,htime]

private theorem reception_degenerate_annular_flux_bound {n : ℕ} (L : ℝ) (p : PParabolic.Exponent)
    {G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 → PParabolic.HilbertVec n}
    (hG : MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (8*L)) (-5) 1))
    (hzero : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (8*L)) (-5) 1,
      y.2.val ≤ (-33/8:ℝ) → G y = 0)
    {φ : PParabolic.Space n → ℝ} {ζ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hζ : Continuous ζ)
    (hζ01 : ∀ t, 0 ≤ ζ t ∧ ζ t ≤ 1)
    (hsζ : tsupport ζ ⊆ Ioo (-17/4) (-29/16))
    (hgradloc : ∀ x, PParabolic.FunctionSpaces.smoothSpatialGradient φ x ≠ 0 → x ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerAnnulus n)
    {Kx E : ℝ} (hKx : 0 ≤ Kx)
    (hgrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖ ≤ Kx)
    (henergy : (∫ y in {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 |
        y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerAnnulus n ∧ y.2.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerTime},
      ‖G y‖^p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (8*L)) (-5) 1) ≤ E) :
    |∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1) * ζ y.2.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (8*L)) (-5) 1| ≤
      Kx * E^((p.val-1)/p.val) *
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) (8*L)) (-5) 1).real univ ^ (1/p.val) := by
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) (8*L)) (-5) 1
  let S := {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 |
    y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerAnnulus n ∧ y.2.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerTime}
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (8*L))) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (8*L)).measure_lt_top.ne
  let : IsFiniteMeasure μ := by dsimp only [μ,PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure]; infer_instance
  have hloc : (∫ y in S, inner ℝ (PParabolic.Equation.pFlux p (G y))
        (PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1) * ζ y.2.val ∂μ) =
      ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1) * ζ y.2.val ∂μ := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hzero] with y hy hout
    by_cases hgrad0 : PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1 = 0
    · rw [hgrad0,inner_zero_right,zero_mul]
    by_cases hζ0 : ζ y.2.val = 0
    · rw [hζ0,mul_zero]
    have ht := hsζ (subset_tsupport ζ hζ0)
    have hlow : y.2.val ≤ (-33/8:ℝ) := by
      by_contra hlt
      apply hout
      exact ⟨hgradloc y.1 hgrad0,not_le.mp hlt,ht.2⟩
    rw [hy hlow,PParabolic.Equation.Internal.pFlux_zero,inner_zero_left,zero_mul]
  have htest : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 => ζ y.2.val • PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1)
      (μ.restrict S) :=
    ((hζ.comp (continuous_subtype_val.comp continuous_snd)).smul
      ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hφ.of_le (by norm_num))).comp
        continuous_fst)).aestronglyMeasurable
  have hbound : ∀ᵐ y ∂μ.restrict S, ‖ζ y.2.val • PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1‖ ≤ Kx := by
    filter_upwards with y
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hζ01 y.2.val).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hζ01 y.2.val).2).trans (hgrad y.1)
  have hh := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_flux_holder p
    (hG.mono_measure Measure.restrict_le_self) htest hKx hbound
  have heq : (∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (ζ y.2.val • PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1)
      ∂μ.restrict S) =
      ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1) * ζ y.2.val ∂μ.restrict S := by
    apply integral_congr_ae
    filter_upwards with y
    rw [inner_smul_right,mul_comm]
  rw [heq,hloc] at hh
  have hα : 0 ≤ (p.val-1)/p.val := div_nonneg (sub_pos.mpr p.one_lt).le p.pos.le
  have hI0 : 0 ≤ ∫ y in S, ‖G y‖^p.val ∂μ :=
    integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _
  have hμ : (μ.restrict S).real univ ≤ μ.real univ := by
    simp only [Measure.real,Measure.restrict_apply_univ]
    exact ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ S))
  calc
    _ ≤ Kx * (∫ y in S, ‖G y‖^p.val ∂μ)^((p.val-1)/p.val) *
        (μ.restrict S).real univ^(1/p.val) := hh
    _ ≤ Kx * E^((p.val-1)/p.val) * μ.real univ^(1/p.val) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hI0 henergy hα) hKx)
        (Real.rpow_le_rpow (measureReal_nonneg) hμ (one_div_nonneg.mpr p.pos.le))
        (Real.rpow_nonneg (measureReal_nonneg) _) (mul_nonneg hKx (Real.rpow_nonneg
          (hI0.trans henergy) _))

private theorem zero_before_to_zero_le {n : ℕ} (L : ℝ)
    {G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 → PParabolic.HilbertVec n}
    (hzero : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (8*L)) (-5) 1,
      y.2.val < (-33/8:ℝ) → G y = 0) :
    ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (8*L)) (-5) 1,
      y.2.val ≤ (-33/8:ℝ) → G y = 0 := by
  have hne : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1, t.val ≠ (-33/8:ℝ) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr (ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) (-33/8:ℝ)))
  have hneprod : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) (8*L)) (-5) 1,
      y.2.val ≠ (-33/8:ℝ) :=
    Measure.quasiMeasurePreserving_snd.ae hne
  filter_upwards [hzero,hneprod] with y hy hne ht
  exact hy (lt_of_le_of_ne ht hne)


/-- The actual forcing mass is bounded by its earlier slice mass and annular height. -/
private theorem reception_forcing_mass_from_earlier_and_annular
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (L B M : ℝ) (hL : 4 < L) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ Cmass : ℝ, 0 < Cmass ∧
    ∀ (Mu Mf : ℝ) (f : PParabolic.Space n × ℝ → ℝ)
      (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (8*L)) (-5) 1),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L)) (PParabolic.Analysis.isBounded_euclideanBall (8*L))
        (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2) (by norm_num : (-5:ℝ)<1) 0
        (fun x t _ => f (x,t.val)) u →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L)), 0 ≤ u t x ∧ u t x ≤ Mu) →
      AEStronglyMeasurable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (8*L)) (-5) 1) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (8*L)) (-5) 1, 0 ≤ f y ∧ f y ≤ Mf) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (8*L)) (-5) 1,
        ¬ (PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧ y.2 ∈ Icc (-33/8:ℝ) (-15/8)) → f y = 0) →
    ∀ (U : PParabolic.Space n × ℝ → ℝ),
      AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (8*L)) (-5) 1) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))] u.interior t) →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1, t.val ∈ Icc (-17/4:ℝ) (-7/4) →
        (∫ x in PParabolic.euclideanBall 2, u t x) ≤ B) →
      (∀ y ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n ×ˢ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime, |U y| ≤ M) →
      (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (8*L)) (-5) 1) ≤ Cmass := by

  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (8*L))) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (8*L)).measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) (8*L)) (-5) 1) := by
    unfold PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
    infer_instance
  have hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
  obtain ⟨Ce,hCe,henergy⟩ := PParabolic.Regularity.Internal.LocalEnergy.Annular.exists_annular_gradient_energy_constant n hn p hp
  obtain ⟨φ,ζ,Kx,Kt,hKx,hKt,hφ,hcφ,hsφ,hφ01,hφ1,hgrad,hgradloc,
    hζ,hcζ,hsζ,hζ01,hζ1,hderiv,hderivloc⟩ := PParabolic.Regularity.Internal.Reception.Singular.exists_flux_cutoffs n
  let E := Ce*(M^p.val+M^2)
  let V := (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) (8*L)) (-5) 1).real univ
  let J := 6*(B*Kt)+Kx*E^((p.val-1)/p.val)*V^(1/p.val)
  have hE : 0 ≤ E := mul_nonneg hCe.le
    (add_nonneg (Real.rpow_nonneg hM _) (sq_nonneg M))
  have hJ : 0 ≤ J := add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hB hKt.le))
    (mul_nonneg (mul_nonneg hKx.le (Real.rpow_nonneg hE _))
      (Real.rpow_nonneg measureReal_nonneg _))
  refine ⟨J+1,add_pos_of_nonneg_of_pos hJ zero_lt_one,?_⟩
  intro Mu Mf f u hu hub hf hfb hsupport U hU hshare hmass hlocal
  obtain ⟨z,d,hw⟩ := hu.2
  let zs := fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)
  have hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
      (PParabolic.Analysis.isBounded_euclideanBall (8*L)) hp u zs d := hw.toFullEnergyWitness hp
  let F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 → ℝ := fun y => f (y.1,y.2.val)
  let Us : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 → ℝ := fun y => U (y.1,y.2.val)
  have heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
      (PParabolic.Analysis.isBounded_euclideanBall (8*L)) hp F zs d := by
    filter_upwards [hw.2.2.2.2] with t ht
    intro v
    simpa only [zs,F,PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht v
  have hUs : AEStronglyMeasurable Us (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (8*L)) (-5) 1) :=
    hU.comp_measurePreserving ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (-5) 1).measurable,
      PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure _ (-5) 1⟩
  have hF : AEStronglyMeasurable F (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (8*L)) (-5) 1) :=
    hf.comp_measurePreserving ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (-5) 1).measurable,
      PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure _ (-5) 1⟩
  have hFb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (8*L)) (-5) 1, |F y| ≤ |Mf| :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr
      (hfb.mono fun _ hy => (abs_of_nonneg hy.1).trans_le (hy.2.trans (le_abs_self Mf)))
  have hs : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (8*L)) (-5) 1,
      ¬ (PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧ y.2.val ∈ Icc (-33/8) (-15/8)) → F y = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hsupport
  have hrange := PParabolic.Existence.Internal.Evolution.ae_spaceTime_interval_of_slices (PParabolic.Analysis.isBounded_euclideanBall (8*L)) u Mu hUs hshare
    (Eventually.of_forall fun t => hub (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  have hUb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (8*L)) (-5) 1, |Us y| ≤ |Mu| :=
    hrange.mono fun _ hy => (abs_of_nonneg hy.1).trans_le (hy.2.trans (le_abs_self Mu))
  have hlocal' : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (8*L)) (-5) 1,
      y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n → y.2.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime → |Us y| ≤ M :=
    Filter.Eventually.of_forall (fun y hx ht => hlocal (y.1,y.2.val) ⟨hx,ht⟩)
  have hUD : PParabolic.Regularity.Internal.LocalEnergy.Annular.outerAnnulus n ⊆ PParabolic.euclideanBall (8*L) := by
    intro x hx
    change PParabolic.spatialLength x < 8*L
    nlinarith only [hx.2,hL]
  have hsource : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (8*L)) (-5) 1,
      y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.outerAnnulus n → y.2.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.outerTime → F y = 0 := by
    filter_upwards [hs] with y hy hx _
    apply hy
    intro hbox
    linarith only [hx.1,hbox.1]
  obtain ⟨a,ha,_hai,haenergy⟩ := henergy (PParabolic.euclideanBall (8*L)) (PParabolic.Analysis.isOpen_euclideanBall (8*L))
    (PParabolic.Analysis.isBounded_euclideanBall (8*L)) hUD (-5) 1 (by norm_num) (by norm_num)
    u zs d Us F |Mu| |Mf| hfull heq hUs hshare hUb hF hFb hsource M hM hlocal'
  have hprefix : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (8*L)) (-5) 1,
      y.2.val < (-33/8:ℝ) → F y = 0 := by
    filter_upwards [hs] with y hy ht
    apply hy
    intro hbox
    exact (not_lt_of_ge hbox.2.1) ht
  have haoriginal : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
      (fun x => a (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))] (z t).gradientLp := by
    simpa only [zs,PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ha
  have hazero := PParabolic.Regularity.Internal.Reception.Singular.joint_gradient_zero_before_forcing hp (by norm_num : (-5:ℝ)< -33/8)
    (by norm_num : (-33/8:ℝ)<1) hw hu.1 hprefix (Lp.aestronglyMeasurable a) haoriginal
  have hazeroLE := zero_before_to_zero_le L hazero
  have hsφD : tsupport φ ⊆ PParabolic.euclideanBall (8*L) := hsφ.trans (by
    intro x hx
    change PParabolic.spatialLength x < 8*L
    change PParabolic.spatialLength x < 7/4 at hx
    nlinarith only [hx,hL])
  have hsζT : tsupport ζ ⊆ Ioo (-5:ℝ) 1 := hsζ.trans (by
    intro t ht
    constructor <;> linarith only [ht.1,ht.2])
  obtain ⟨htemp,hflux,hid⟩ := PParabolic.Regularity.Internal.Reception.Singular.forced_separable_test_identity hp |Mf| hfull heq hUs hshare
    hF hFb (Lp.memLp a) ha φ ζ hφ hcφ hsφD hζ hcζ hsζT
  have hweighted : (∫ y, F y*φ y.1*ζ y.2.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (8*L)) (-5) 1) =
      ∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (8*L)) (-5) 1 := by
    apply integral_congr_ae
    filter_upwards [hs] with y hy
    by_cases hbox : PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧ y.2.val ∈ Icc (-33/8) (-15/8)
    · rw [hφ1 y.1 (by linarith only [hbox.1]),hζ1 y.2.val hbox.2,mul_one,mul_one]
    · rw [hy hbox,zero_mul,zero_mul]
  have hmassid : (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (8*L)) (-5) 1) =
      -(∫ y, Us y*φ y.1*deriv ζ y.2.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (8*L)) (-5) 1) +
      ∫ y, inner ℝ (PParabolic.Equation.pFlux p (a y)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1)*ζ y.2.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (8*L)) (-5) 1 := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure (PParabolic.euclideanBall (8*L)) (-5) 1 f]
    exact hweighted.symm.trans hid
  have hderivI : ∀ t, deriv ζ t ≠ 0 → t ∈ Icc (-17/4:ℝ) (-7/4) := by
    intro t ht
    rcases hderivloc t ht with ht | ht
    · constructor <;> linarith only [ht.1,ht.2]
    · constructor <;> linarith only [ht.1,ht.2]
  have hUi := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.full_raw_value_memLp hp hfull hUs hshare).integrable p.q_one_lt.le
  have htbound := reception_degenerate_temporal_mass_bound L hL hB hKt.le u Us hUi hshare
    (fun t => (hub t).mono fun _ hx => hx.1) hmass φ ζ hφ.continuous hφ01 hsφ hderiv hderivI htemp
  have hfbound := reception_degenerate_annular_flux_bound L p (Lp.memLp a) hazeroLE hφ hζ.continuous hζ01 hsζ
    hgradloc hKx.le hgrad haenergy
  calc
    _ = _ := hmassid
    _ ≤ 6*(B*Kt)+Kx*E^((p.val-1)/p.val)*V^(1/p.val) :=
      add_le_add htbound ((le_abs_self _).trans hfbound)
    _ ≤ J+1 := le_add_of_nonneg_right zero_le_one

end Wiener.Reception.Degenerate

namespace Wiener.Reception.Degenerate
open Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Singular.Lower Wiener.Reception.Singular

private theorem reception_degenerate_literal_source_inputs
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp2 : 2 < p.val) (L : ℝ)
    (a : ℝ) (ha : 0 ≤ a) (N : ℕ) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsψ : tsupport ψ ⊆ {y : PParabolic.Space n × ℝ | PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧
      y.2 ∈ Icc (-33/8:ℝ) (-15/8)})
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (8*L)) (-5) 1)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L)) (PParabolic.Analysis.isBounded_euclideanBall (8*L))
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2) (by norm_num : (-5:ℝ)<1) 0
      (fun x t s => (N:ℝ)*max (ψ (x,t.val)-s) 0) u)
    (U : PParabolic.Space n × ℝ → ℝ)
    (hUcont : ContinuousOn U (PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1))
    (hshare : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
        (u t : PParabolic.Space n → ℝ)) :
    let f : PParabolic.Space n × ℝ → ℝ := fun y => (N:ℝ)*max (ψ y-U y) 0
    AEStronglyMeasurable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (8*L)) (-5) 1) ∧
    (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (8*L)) (-5) 1,
      0 ≤ f y ∧ f y ≤ (N:ℝ)*a) ∧
    (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (8*L)) (-5) 1,
      y ∉ {y : PParabolic.Space n × ℝ | PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧
        y.2 ∈ Icc (-33/8:ℝ) (-15/8)} → f y = 0) ∧
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L)) (PParabolic.Analysis.isBounded_euclideanBall (8*L))
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2) (by norm_num : (-5:ℝ)<1) 0
      (fun x t _ => f (x,t.val)) u ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L)),
      0 ≤ u t x ∧ u t x ≤ a) := by
  dsimp only
  let hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (8*L)
  let f : PParabolic.Space n × ℝ → ℝ := fun y => (N:ℝ)*max (ψ y-U y) 0
  have hUopen : ContinuousOn U (PParabolic.spaceTimeCylinder D (-5) 1) := by
    apply hUcont.mono
    intro z hz
    exact ⟨hz.1,hz.2.1.le,hz.2.2.le⟩
  have hfcont : ContinuousOn f (PParabolic.spaceTimeCylinder D (-5) 1) := by
    exact continuousOn_const.mul (continuous_max.comp_continuousOn
      ((hψ.continuous.continuousOn.sub hUopen).prodMk continuousOn_const))
  have hf : AEStronglyMeasurable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1) := by
    rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
    exact hfcont.aestronglyMeasurable ((PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioo).measurableSet
  have hclip := PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped hn p D (PParabolic.Analysis.isOpen_euclideanBall (8*L))
    (PParabolic.Analysis.isBounded_euclideanBall (8*L)) hp (-5) 1 (by norm_num) N ψ u hu
  have hg := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := (-5:ℝ)) (T := (1:ℝ))
    N a ha ψ hψ.continuous hψbounds
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x ∧ (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ a := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x = (0:ℝ) at hx
    rw [hx]
    exact ⟨le_rfl,ha⟩
  have hbound := hclip.2.interval_invariant hp (by norm_num : (-5:ℝ)<1) hg hi
    (Eventually.of_forall fun y => (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_source_bound N a ha ψ hψbounds y.1 y.2 0).1)
    (Eventually.of_forall fun y => by
      unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
      rw [max_eq_left ha, max_eq_right (by linarith [(hψbounds (y.1,y.2.val)).2])]
      simp only [mul_zero,le_refl])
  have hshareAE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [] with t
    exact hshare (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hUmeas : AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1) := by
    rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
    exact hUopen.aestronglyMeasurable ((PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioo).measurableSet
  have hUlower : (fun _ : PParabolic.Space n × ℝ => (0:ℝ)) ≤ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1] U := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.ae_le_of_spatial_sections aestronglyMeasurable_const hUmeas
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hshareAE] with t ht
    filter_upwards [ht,hbound (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hb
    exact hx.symm ▸ hb.1
  have hfb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1,
      0 ≤ f y ∧ f y ≤ (N:ℝ)*a := by
    filter_upwards [hUlower] with y hy
    constructor
    · exact mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _)
    · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
      exact max_le (by linarith [(hψbounds y).2]) ha
  have hfs : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1,
      y ∉ {y : PParabolic.Space n × ℝ | PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧
        y.2 ∈ Icc (-33/8:ℝ) (-15/8)} → f y = 0 := by
    filter_upwards [hUlower] with y hy hout
    have hψzero : ψ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hout (hsψ h))
    dsimp [f]
    rw [hψzero, zero_sub, max_eq_right (by linarith : -U y ≤ 0),mul_zero]
  have hforced : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L)) (PParabolic.Analysis.isBounded_euclideanBall (8*L))
      hp (by norm_num : (-5:ℝ)<1) 0 (fun x t _ => f (x,t.val)) u := by
    obtain ⟨hinit,z,d,hw⟩ := hu
    refine ⟨hinit,z,d,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,?_⟩
    filter_upwards [hw.2.2.2.2,hshareAE] with t ht hslice
    intro w
    rw [ht w]
    apply integral_congr_ae
    filter_upwards [hslice] with x hx
    dsimp [f]
    rw [hx]
  exact ⟨hf,hfb,hfs,hforced,hbound⟩

theorem _root_.PParabolic.Boundary.Internal.Reception.Degenerate.reception_degenerate_source_mass_halfline_eq
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (L : ℝ)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (N : ℕ) (ψ U : PParabolic.Space n × ℝ → ℝ)
    (hsψ : tsupport ψ ⊆ {y : PParabolic.Space n × ℝ | PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧
      y.2 ∈ Icc (-33/8:ℝ) (-15/8)})
    (P : (T : ℝ) → (hT : (-5:ℝ)<T) → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (8*L)) (-5) T)
    (hsol : ∀ T hT, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
      (PParabolic.Analysis.isBounded_euclideanBall (8*L)) hp hT 0
      (fun x t v => (N:ℝ)*max (ψ (x,t.val)-v) 0) (P T hT))
    (hUcont : ∀ (T : ℝ), (-5:ℝ) < T → ContinuousOn U (PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) T))
    (hshare : ∀ T hT (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) T),
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
        (P T hT t : PParabolic.Space n → ℝ)) :
    (∫ y, (N:ℝ)*max (ψ y-U y) 0
      ∂volume.restrict (PParabolic.euclideanBall (8*L) ×ˢ Ioi (-5:ℝ))) =
    (∫ y, (N:ℝ)*max (ψ y-U y) 0
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (8*L)) (-5) 1) := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (8*L)
  let f : PParabolic.Space n × ℝ → ℝ := fun y => (N:ℝ)*max (ψ y-U y) 0
  have hUpositive : ∀ x ∈ D, ∀ t : ℝ, -5 < t → 0 ≤ U (x,t) := by
    intro x hx t ht
    let T := t+1
    have hT : (-5:ℝ) < T := by dsimp only [T]; linarith
    have htT : t < T := by dsimp only [T]; linarith
    have hcont : ContinuousOn U (PParabolic.spaceTimeCylinder D (-5) T) := by
      apply (hUcont T hT).mono
      intro y hy
      exact ⟨hy.1,hy.2.1.le,hy.2.2.le⟩
    have hmeas : AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) T) := by
      rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
      exact hcont.aestronglyMeasurable ((PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioo).measurableSet
    have hPnon := (PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped hn p D (PParabolic.Analysis.isOpen_euclideanBall (8*L))
      (PParabolic.Analysis.isBounded_euclideanBall (8*L)) hp (-5) T hT N ψ (P T hT) (hsol T hT)).1
    have hUlower : (fun _ : PParabolic.Space n × ℝ => (0:ℝ)) ≤ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) T] U := by
      apply PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.ae_le_of_spatial_sections aestronglyMeasurable_const hmeas
      apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
      filter_upwards [] with q
      filter_upwards [hshare T hT (PParabolic.FunctionSpaces.Evolution.Time.toClosed q),hPnon (PParabolic.FunctionSpaces.Evolution.Time.toClosed q)] with x hxq hPq
      exact hxq.symm ▸ hPq
    have hneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) T, -U y ≤ 0 :=
      hUlower.mono fun _ hy => neg_nonpos.mpr hy
    have hpoint := PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.pointwise_le_of_ae
      (PParabolic.Analysis.isOpen_euclideanBall (8*L)) hcont.neg hneg
    exact neg_nonpos.mp (hpoint (x,t) ⟨hx,ht,htT⟩)
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo (-5:ℝ) 1
  let Qall : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioi (-5:ℝ)
  have hzero : ∀ᵐ y ∂volume.restrict Qall, y ∉ Q → f y = 0 := by
    filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioi).measurableSet]
      with y hy hout
    have ht1 : 1 ≤ y.2 := by
      by_contra hnot
      exact hout ⟨hy.1,hy.2,lt_of_not_ge hnot⟩
    have hψzero : ψ y = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      have ht := (hsψ hm).2.2
      linarith only [ht1,ht]
    have hu := hUpositive y.1 hy.1 y.2 hy.2
    dsimp only [f]
    rw [hψzero,zero_sub,max_eq_right (neg_nonpos.mpr hu),mul_zero]
  have hsub : Q ⊆ Qall := by
    intro y hy
    exact ⟨hy.1,hy.2.1⟩
  have hμ : (volume.restrict Qall).restrict Q = volume.restrict Q := by
    rw [Measure.restrict_restrict ((PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioo).measurableSet,
      Set.inter_eq_left.mpr hsub]
  have hint := setIntegral_eq_integral_of_ae_compl_eq_zero hzero
  change (∫ y, f y ∂volume.restrict Qall) =
    ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1
  rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
  change (∫ y, f y ∂volume.restrict Qall) = ∫ y, f y ∂volume.restrict Q
  rw [← hμ]
  exact hint.symm

end Wiener.Reception.Degenerate

namespace Wiener.Reception.Degenerate
open Wiener.LocalEnergy.Degenerate.Reception Wiener.LocalEnergy.Singular.Lower Wiener.Reception.Singular

private theorem reception_fixed_support_interior {n : ℕ} :
    interior ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ (9/8:ℝ)} ×ˢ
      Icc (-33/8:ℝ) (-15/8)) =
      PParabolic.euclideanBall (9/8) ×ˢ Ioo (-33/8:ℝ) (-15/8) := by
  rw [interior_prod_eq, interior_Icc]
  congr 1
  let e : PParabolic.Space n ≃ₜ PParabolic.HilbertVec n := (PParabolic.HilbertVec.continuousLinearEquivVec n).symm.toHomeomorph
  have he : {x : PParabolic.Space n | PParabolic.spatialLength x ≤ (9/8:ℝ)} =
      e ⁻¹' Metric.closedBall (0 : PParabolic.HilbertVec n) (9/8) := by
    ext x
    change PParabolic.spatialLength x ≤ (9/8:ℝ) ↔ dist (e x) 0 ≤ (9/8:ℝ)
    rw [dist_zero_right,PParabolic.Analysis.spatialLength_eq_norm]
    rfl
  rw [he, ← Homeomorph.preimage_interior, interior_closedBall _ (by norm_num : (9/8:ℝ) ≠ 0)]
  ext x
  change dist (e x) 0 < (9/8:ℝ) ↔ PParabolic.spatialLength x < (9/8:ℝ)
  rw [dist_zero_right,PParabolic.Analysis.spatialLength_eq_norm]
  rfl

/-- In Step 2 of `lem:reception`, a bound on the earlier masses on the ball of
radius two gives a uniform mass bound for the actual half-line penalty source. -/
theorem _root_.PParabolic.Boundary.Internal.Reception.Degenerate.reception_degenerate_source_mass_transfer
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (L C : ℝ) (hL : 4 < L) (hC : 0 < C) :
    ∃ Cmass : ℝ, 0 < Cmass ∧
      ∀ (a : ℝ), 0 ≤ a → ∀ (N : ℕ), 1 ≤ N →
      ∀ (ψ U : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ →
      ∀ (F : Set (PParabolic.Space n × ℝ)), IsCompact F →
        F ⊆ interior ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ (9/8:ℝ)} ×ˢ
          Icc (-33/8:ℝ) (-15/8)) → tsupport ψ ⊆ F →
        (∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) →
      ∀ (P : (T : ℝ) → (hT : (-5:ℝ)<T) → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (8*L)) (-5) T),
      (∀ T hT, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
        (PParabolic.Analysis.isBounded_euclideanBall (8*L)) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2) hT 0
        (fun x t v => (N:ℝ)*max (ψ (x,t.val)-v) 0) (P T hT)) →
      (∀ T, (-5:ℝ)<T → ContinuousOn U (PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) T)) →
      (∀ T hT (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) T),
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
          (P T hT t : PParabolic.Space n → ℝ)) →
      (∀ t ∈ Icc (-17/4:ℝ) (-7/4),
        (∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2, U (x,t)) ≤ C) →
      (∫ y, (N:ℝ)*max (ψ y-U y) 0
        ∂volume.restrict (PParabolic.euclideanBall (8*L) ×ˢ Ioi (-5:ℝ))) ≤ Cmass := by
  let A : ℝ := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2)).toReal⁻¹ * C
  have hA : 0 ≤ A := mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hC.le
  obtain ⟨M,hM,hheight⟩ :=
    PParabolic.Boundary.Internal.LocalEnergy.Degenerate.Reception.reception_annular_height_from_earlier_mass n hn p hp2 L A hL hA
  obtain ⟨Cmass,hCmass,hMass⟩ :=
    Wiener.Reception.Degenerate.reception_forcing_mass_from_earlier_and_annular n hn p hp2 L C M hL hC.le hM.le
  refine ⟨Cmass,hCmass,?_⟩
  intro a ha N hN ψ U hψ F hF hFint hψF hψbounds P hsol hUcont hshare hmass
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (8*L)
  let P1 : PParabolic.FunctionSpaces.Evolution.HPath D (-5) 1 := P 1 (by norm_num)
  have hcψ : HasCompactSupport ψ := hF.of_isClosed_subset (isClosed_tsupport ψ) hψF
  have hopenF : F ⊆ PParabolic.euclideanBall (9/8) ×ˢ Ioo (-33/8:ℝ) (-15/8) := by
    simpa only [Wiener.Reception.Degenerate.reception_fixed_support_interior] using hFint
  have hsψ : tsupport ψ ⊆ {y : PParabolic.Space n × ℝ | PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧
      y.2 ∈ Icc (-33/8:ℝ) (-15/8)} := by
    intro y hy
    have hy' := hopenF (hψF hy)
    exact ⟨hy'.1.le,hy'.2.1.le,hy'.2.2.le⟩
  have hopenψ : tsupport ψ ⊆ PParabolic.euclideanBall (9/8) ×ˢ Icc (-33/8:ℝ) (-15/8) := by
    intro y hy
    have hy' := hopenF (hψF hy)
    exact ⟨hy'.1,hy'.2.1.le,hy'.2.2.le⟩
  have hP1 : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
      (PParabolic.Analysis.isBounded_euclideanBall (8*L)) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
      (by norm_num : (-5:ℝ)<1) 0
      (fun x t v => (N:ℝ)*max (ψ (x,t.val)-v) 0) P1 := hsol 1 (by norm_num)
  have hcont1 : ContinuousOn U (D ×ˢ Icc (-5:ℝ) 1) := hUcont 1 (by norm_num)
  have hshare1 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P1 t : PParabolic.Space n → ℝ) :=
    hshare 1 (by norm_num)
  obtain ⟨hf,hfb,hfs,hforced,hPbound⟩ :=
    Wiener.Reception.Degenerate.reception_degenerate_literal_source_inputs n hn p hp2 L a ha N ψ hψ hsψ hψbounds
      P1 hP1 U hcont1 hshare1
  have hUbound : ∀ y ∈ D ×ˢ Icc (-5:ℝ) 1, 0 ≤ U y ∧ U y ≤ a := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    let tc : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1 := ⟨t,ht⟩
    have hc : ContinuousOn (fun x => U (x,t)) D := by
      exact hcont1.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx' => ⟨hx',ht⟩)
    have hlo : (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => max (U (x,t)) 0) := by
      filter_upwards [hshare1 tc,hPbound tc] with x hx' hb
      have h0 : 0 ≤ U (x,t) := by rw [hx']; exact hb.1
      exact (max_eq_left h0).symm
    have hhi : (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => min (U (x,t)) a) := by
      filter_upwards [hshare1 tc,hPbound tc] with x hx' hb
      have ha' : U (x,t) ≤ a := by rw [hx']; exact hb.2
      exact (min_eq_left ha').symm
    have h0 := Measure.eqOn_open_of_ae_eq hlo (PParabolic.Analysis.isOpen_euclideanBall (8*L))
      hc (hc.sup continuousOn_const) hx
    have h1 := Measure.eqOn_open_of_ae_eq hhi (PParabolic.Analysis.isOpen_euclideanBall (8*L))
      hc (hc.inf continuousOn_const) hx
    change U (x,t) = max (U (x,t)) 0 at h0
    change U (x,t) = min (U (x,t)) a at h1
    constructor
    · rw [h0]; exact le_max_right _ _
    · rw [h1]; exact min_le_right _ _
  have hglobal : ∀ t ∈ Icc (-17/4:ℝ) (-7/4),
      (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2)).toReal⁻¹ *
        ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2, U (x,t) ≤ A := by
    intro t ht
    exact mul_le_mul_of_nonneg_left (hmass t ht) (inv_nonneg.mpr ENNReal.toReal_nonneg)
  have hheightU := hheight a ha N hN ψ hψ hcψ hopenψ hψbounds P1 hP1 U hcont1 hshare1 hUbound hglobal
  have hlocal : ∀ y ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n ×ˢ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime, |U y| ≤ M := by
    intro y hy
    have hx : y.1 ∈ D := by
      change PParabolic.spatialLength y.1 < 8*L
      have h := hy.1.2
      nlinarith only [h,hL]
    have ht : y.2 ∈ Icc (-5:ℝ) 1 := by
      constructor <;> linarith only [hy.2.1,hy.2.2]
    rw [abs_of_nonneg (hUbound y ⟨hx,ht⟩).1]
    exact hheightU y hy
  have hUopen : ContinuousOn U (PParabolic.spaceTimeCylinder D (-5) 1) := by
    exact hcont1.mono (fun y hy => ⟨hy.1,hy.2.1.le,hy.2.2.le⟩)
  have hUmeas : AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1) := by
    rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
    exact hUopen.aestronglyMeasurable ((PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioo).measurableSet
  have hshareAE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] P1.interior t := by
    filter_upwards [] with t
    exact hshare1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hsub : PParabolic.euclideanBall (n := n) 2 ⊆ D := by
    intro x hx
    change PParabolic.spatialLength x < 8*L
    change PParabolic.spatialLength x < 2 at hx
    nlinarith only [hx,hL]
  have hmassP : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1, t.val ∈ Icc (-17/4:ℝ) (-7/4) →
      (∫ x in PParabolic.euclideanBall 2, P1 t x) ≤ C := by
    intro t ht
    have heq : (∫ x in PParabolic.euclideanBall 2, P1 t x) = ∫ x in PParabolic.euclideanBall 2, U (x,t.val) := by
      apply integral_congr_ae
      filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (hshare1 t)] with x hx
      exact hx.symm
    rw [heq, ← PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
    exact hmass t.val ht
  have hfinite := hMass a ((N:ℝ)*a) (fun y => (N:ℝ)*max (ψ y-U y) 0)
    P1 hforced hPbound hf hfb hfs U hUmeas hshareAE hmassP hlocal
  have hhalf := PParabolic.Boundary.Internal.Reception.Degenerate.reception_degenerate_source_mass_halfline_eq hn p L
    (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2) N ψ U hsψ P hsol hUcont hshare
  rw [hhalf]
  exact hfinite

/-- Degenerate Step 4 for the actual outer-obstacle penalty family. -/
private theorem reception_degenerate_step4_outer_family
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ κ L Cmass : ℝ, 0 < κ ∧ 4 < L ∧
      4 ≤ κ*(2:ℝ)^(2-p.val)*(4*L)^p.val ∧
      2 ≤ κ*(2*L)^p.val ∧ 0 < Cmass ∧
    ∀ (K : Set (PParabolic.Space n × ℝ)), IsCompact K →
      K ⊆ closure (PParabolic.euclideanBall 1 ×ˢ Ioo (-4:ℝ) (-2)) →
    ∀ (a : ℝ), 0 < a →
    ∃ (χ : ℕ → PParabolic.Space n × ℝ → ℝ) (F : ℕ → Set (PParabolic.Space n × ℝ))
      (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j, IsCompact (F j) ∧
        F j ⊆ interior ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ (9/8:ℝ)} ×ˢ
          Icc (-33/8:ℝ) (-15/8)) ∧ K ⊆ interior (F j) ∧
        ContDiff ℝ (⊤ : ℕ∞) (χ j) ∧ HasCompactSupport (χ j) ∧
        tsupport (χ j) ⊆ F j ∧ K ⊆ interior {z | χ j z = 1} ∧
        ∀ z, 0 ≤ χ j z ∧ χ j z ≤ 1) ∧
      Antitone F ∧ (⋂ j, F j) = K ∧
      (∀ V : Set (PParabolic.Space n × ℝ), IsOpen V → K ⊆ V →
        ∀ᶠ j in atTop, F j ⊆ V) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ F j ∧
        tsupport (ψ j) ⊆ {y : PParabolic.Space n × ℝ | PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧
          y.2 ∈ Icc (-33/8:ℝ) (-15/8)} ∧
        (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ a) ∧
        (∀ z ∈ K, ψ j z = a) ∧
        ∀ z, ψ j z = a * ∏ i ∈ Finset.range (j+1), χ i z) ∧
      (∀ z, Antitone (fun j => ψ j z)) ∧
      (∀ z, Tendsto (fun j => ψ j z) atTop (𝓝 (K.indicator (fun _ => a) z))) ∧
      ∀ j (N : ℕ), 1 ≤ N →
        ∃ (P : (T : ℝ) → (hT : (-5:ℝ)<T) → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L)) (-5) T)
          (U f : PParabolic.Space n × ℝ → ℝ) (m : ℝ),
          (∀ T hT, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
            (PParabolic.Analysis.isBounded_euclideanBall (8*L)) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2) hT 0
            (fun x t v => (N:ℝ)*max (ψ j (x,t.val)-v) 0) (P T hT)) ∧
          ContinuousOn U (closure (PParabolic.euclideanBall (8*L)) ×ˢ Ici (-5:ℝ)) ∧
          (∀ T hT (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) T),
            (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
              (P T hT t : PParabolic.Space n → ℝ)) ∧
          (∀ x ∈ closure (PParabolic.euclideanBall (8*L)), U (x,-5)=0) ∧
          (∀ x ∈ frontier (PParabolic.euclideanBall (8*L)), ∀ t ∈ Ici (-5:ℝ), U (x,t)=0) ∧
          (∀ y ∈ PParabolic.euclideanBall (8*L) ×ˢ Ioi (-5:ℝ), 0 ≤ U y ∧ U y ≤ a) ∧
          (∀ x ∈ PParabolic.euclideanBall (8*L), ∀ t ∈ Icc (-5:ℝ) (-33/8), U (x,t)=0) ∧
          f = (fun y => (N:ℝ)*max (ψ j y-U y) 0) ∧
          m = ∫ y, f y ∂volume.restrict (PParabolic.euclideanBall (8*L) ×ˢ Ioi (-5:ℝ)) ∧
          Integrable f (volume.restrict (PParabolic.euclideanBall (8*L) ×ˢ Ioi (-5:ℝ))) ∧
          (∀ y ∈ PParabolic.euclideanBall (8*L) ×ˢ Ioi (-5:ℝ),
            0 ≤ f y ∧ f y ≤ (N:ℝ)*a ∧ (y ∉ tsupport (ψ j) → f y=0)) ∧
          ∀ Cstar : ℝ, Cmass < Cstar → Cstar < m →
            (¬ (sInf ((fun x : PParabolic.Space n => U (x,-1)) '' PParabolic.euclideanBall (2*L)) ≤ 1)) ∧
            (∀ x ∈ PParabolic.euclideanBall (2*L), 1 < U (x,-1)) ∧
            (∀ x ∈ PParabolic.euclideanBall (2*L),
              Tendsto (fun t : ℝ => U (x,t)) (𝓝[>] (-1:ℝ)) (𝓝 (U (x,-1)))) ∧
            (∀ x ∈ PParabolic.euclideanBall L, ∀ t ∈ Icc (-1:ℝ) (1/2), 1 ≤ U (x,t)) := by
  obtain ⟨κ,L,C1,C2,Astar,C,hκ,hprovider,hL,hclock1,hclock2,_hC1,_hC2,_hAstar1,_hAstar2,hC,hStep2⟩ :=
    PParabolic.Boundary.Internal.Reception.Degenerate.reception_step2_degenerate_neighborhood_source n hn p hp2
  obtain ⟨Cmass,hCmass,htransfer⟩ := PParabolic.Boundary.Internal.Reception.Degenerate.reception_degenerate_source_mass_transfer n hn p hp2 L C hL hC
  refine ⟨κ,L,Cmass,hκ,hL,hclock1,hclock2,hCmass,?_⟩
  intro K hK hKsource a ha
  let hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
  obtain ⟨χ,F,ψ,hχ,hF,hFi,hFe,hψ,hanti,hlim,hpenalty⟩ :=
    PParabolic.Boundary.Internal.Reception.reception_outer_obstacles_and_penalties n hn p hp L hL K hK hKsource a ha
  refine ⟨χ,F,ψ,hχ,hF,hFi,hFe,hψ,hanti,hlim,?_⟩
  intro j N hN
  obtain ⟨P,U,f,m,hsol,hcont,hshare,hbottom,hboundary,hbounds,hearly,hf,hm,hint,hfbound⟩ :=
    hpenalty j N hN
  refine ⟨P,U,f,m,hsol,hcont,hshare,hbottom,hboundary,hbounds,hearly,hf,hm,hint,hfbound,?_⟩
  intro Cstar hstar hmass
  let ϕ := ψ j
  have hψsupport : tsupport ϕ ⊆ {y : PParabolic.Space n × ℝ | PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧
      y.2 ∈ Icc (-33/8:ℝ) (-15/8)} := (hψ j).2.2.2.1
  let P1 : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (8*L)) (-5) 1 := P 1 (by norm_num)
  have hP1 : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
      (PParabolic.Analysis.isBounded_euclideanBall (8*L)) hp (by norm_num : (-5:ℝ)<1) 0
      (fun x t v => (N:ℝ)*max (ϕ (x,t.val)-v) 0) P1 := hsol 1 (by norm_num)
  have hcont1 : ContinuousOn U (PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1) := by
    apply hcont.mono
    intro y hy
    exact ⟨subset_closure hy.1,hy.2.1⟩
  have hshare1 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
        (P1 t : PParabolic.Space n → ℝ) := hshare 1 (by norm_num)
  have hUbound : ∀ y ∈ PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1,
      0 ≤ U y ∧ U y ≤ a := by
    intro y hy
    by_cases ht : y.2 = -5
    · have hz := hbottom y.1 (subset_closure hy.1)
      have heq : U y = 0 := by rcases y with ⟨x,t⟩; simp only at ht; subst t; exact hz
      rw [heq]
      exact ⟨le_rfl,ha.le⟩
    · have ht' : (-5:ℝ) < y.2 := lt_of_le_of_ne hy.2.1 (Ne.symm ht)
      exact hbounds y ⟨hy.1,ht'⟩
  obtain ⟨_V,_hVc,_hVs,_hEq,_hdisp,_hsteps,hsmallmass⟩ :=
    hStep2 a ha.le N hN ϕ (hψ j).1 (F j) (hχ j).1 (hχ j).2.1
      (hψ j).2.2.1 (hψ j).2.2.2.2.1 P1 hP1 U hcont1 hshare1
  have hreceiverSmallImpliesMass :
      sInf ((fun x : PParabolic.Space n => U (x,-1)) '' PParabolic.euclideanBall (2*L)) ≤ 1 →
      (∫ y, (N:ℝ)*max (ϕ y-U y) 0
        ∂volume.restrict (PParabolic.euclideanBall (8*L) ×ˢ Ioi (-5:ℝ))) ≤ Cmass := by
    intro hsmall
    apply htransfer a ha.le N hN ϕ U (hψ j).1 (F j) (hχ j).1 (hχ j).2.1
      (hψ j).2.2.1 (hψ j).2.2.2.2.1 P hsol
    · intro T hT
      exact hcont.mono (fun y hy => ⟨subset_closure hy.1,hy.2.1⟩)
    · exact hshare
    · intro t ht
      have htOld : t ∈ Icc (-9/2:ℝ) (-3/2) :=
        ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
      have htSlab : t ∈ Icc (-5:ℝ) 1 :=
        ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
      have hball : PParabolic.euclideanBall (n := n) L ⊆ PParabolic.euclideanBall (8*L) := by
        intro x hx
        change PParabolic.spatialLength x < 8*L
        exact hx.trans (by linarith only [hL] : L < 8*L)
      have hopen := PParabolic.Analysis.isOpen_euclideanBall (n := n) L
      have hslice : ContinuousOn (fun x => U (x,t)) (PParabolic.euclideanBall L) :=
        hcont1.comp (continuousOn_id.prodMk continuousOn_const)
          (fun x hx => ⟨hball hx,htSlab⟩)
      let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) L)) :=
        isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall L).measure_lt_top.ne
      have hbound : ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall L), 0 ≤ U (x,t) ∧ U (x,t) ≤ a := by
        filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
        exact hUbound (x,t) ⟨hball hx,htSlab⟩
      have hInt : IntegrableOn (fun x => U (x,t)) (PParabolic.euclideanBall L) := by
        apply Integrable.of_bound (hslice.aestronglyMeasurable hopen.measurableSet) a
        filter_upwards [hbound] with x hx
        simpa only [Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2
      have hsub : PParabolic.euclideanBall (n := n) 2 ⊆ PParabolic.euclideanBall L := by
        intro x hx
        change PParabolic.spatialLength x < L
        exact hx.trans (by linarith only [hL] : (2:ℝ) < L)
      rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
      calc
        _ ≤ ∫ x in PParabolic.euclideanBall L, U (x,t) :=
          setIntegral_mono_set hInt (hbound.mono fun _ hx => hx.1)
            (Eventually.of_forall fun _ hx => hsub hx)
        _ ≤ C := by
          rw [← PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
          exact hsmallmass hsmall t htOld
  have hnotSmall : ¬ (sInf ((fun x : PParabolic.Space n => U (x,-1)) '' PParabolic.euclideanBall (2*L)) ≤ 1) := by
    intro hsmall
    have hmassle := hreceiverSmallImpliesMass hsmall
    rw [hm,hf] at hmass
    change Cstar < ∫ y, (N:ℝ)*max (ϕ y-U y) 0
      ∂volume.restrict (PParabolic.euclideanBall (8*L) ×ˢ Ioi (-5:ℝ)) at hmass
    linarith only [hstar,hmass,hmassle]
  have hrecv : ∀ x ∈ PParabolic.euclideanBall (n := n) (2*L), 1 < U (x,-1) := by
    intro x hx
    by_contra hnot
    have hxle : U (x,-1) ≤ 1 := le_of_not_gt hnot
    have hbd : BddBelow ((fun x : PParabolic.Space n => U (x,-1)) '' PParabolic.euclideanBall (2*L)) := by
      refine ⟨0,?_⟩
      rintro y ⟨z,hz,rfl⟩
      apply (hUbound (z,-1) ⟨?_,by norm_num⟩).1
      exact hz.trans (by linarith only [hL] : 2*L < 8*L)
    have hsmall : sInf ((fun x : PParabolic.Space n => U (x,-1)) '' PParabolic.euclideanBall (2*L)) ≤ 1 :=
      (csInf_le hbd ⟨x,hx,rfl⟩).trans hxle
    have hmassle := hreceiverSmallImpliesMass hsmall
    rw [hm,hf] at hmass
    change Cstar < ∫ y, (N:ℝ)*max (ϕ y-U y) 0
      ∂volume.restrict (PParabolic.euclideanBall (8*L) ×ˢ Ioi (-5:ℝ)) at hmass
    linarith only [hstar,hmass,hmassle]
  have htrace : ∀ x ∈ PParabolic.euclideanBall (n := n) (2*L),
      Tendsto (fun t : ℝ => U (x,t)) (𝓝[>] (-1:ℝ)) (𝓝 (U (x,-1))) := by
    intro x hx
    have hxD : x ∈ PParabolic.euclideanBall (n := n) (8*L) :=
      hx.trans (by linarith only [hL] : 2*L < 8*L)
    have hopen : IsOpen (PParabolic.euclideanBall (n := n) (8*L) ×ˢ Ioo (-5:ℝ) 1) :=
      (PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo
    have hlocal : ContinuousOn U (PParabolic.euclideanBall (n := n) (8*L) ×ˢ Ioo (-5:ℝ) 1) :=
      hcont1.mono (fun y hy => ⟨hy.1,hy.2.1.le,hy.2.2.le⟩)
    have hc : ContinuousAt U (x,-1) :=
      (hlocal (x,-1) ⟨hxD,by norm_num⟩).continuousAt (hopen.mem_nhds ⟨hxD,by norm_num⟩)
    have ht : ContinuousAt (fun t : ℝ => U (x,t)) (-1) :=
      hc.comp (continuousAt_const.prodMk continuousAt_id)
    exact ht.tendsto.mono_left nhdsWithin_le_nhds
  have hclip := PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped hn p (PParabolic.euclideanBall (8*L))
    (PParabolic.Analysis.isOpen_euclideanBall (8*L)) (PParabolic.Analysis.isBounded_euclideanBall (8*L)) hp (-5) 1
    (by norm_num) N ϕ P1 hP1
  have hpen : PParabolic.Boundary.Internal.LocalEnergy.IsContinuousZeroDataPenalty hn p (PParabolic.euclideanBall (8*L))
      (PParabolic.Analysis.isOpen_euclideanBall (8*L)) (PParabolic.Analysis.isBounded_euclideanBall (8*L)) hp (-5) 1
      (by norm_num) N ϕ U := ⟨hcont1,P1,hclip.2,hshare1⟩
  have hzero : ∀ x : PParabolic.Space n, ∀ t ∈ Ioo (-1:ℝ) 1, ϕ (x,t) = 0 := by
    intro x t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hh := (hψsupport hmem).2.2
    linarith only [ht.1,hh]
  obtain ⟨Pr,z,d,hw,hrestartShare⟩ := PParabolic.Boundary.Internal.LocalEnergy.continuous_penalty_homogeneous_after hn p
    (PParabolic.euclideanBall (8*L)) (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall _) hp
    (-5) 1 (by norm_num) (N:ℝ) ϕ U hpen (-1) (by norm_num) hzero
  have hC : ContinuousOn U (PParabolic.euclideanBall (n := n) (8*L) ×ˢ Ioo (-1:ℝ) 1) :=
    hcont1.mono (fun y hy => ⟨hy.1,by linarith only [hy.2.1],hy.2.2.le⟩)
  have hmeas : AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (PParabolic.euclideanBall (n := n) (8*L)) (-1) 1) := by
    rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
    exact hC.aestronglyMeasurable ((PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo).measurableSet
  obtain ⟨G,hraw,hpaths⟩ := PParabolic.Regularity.Internal.LocalEnergy.raw_data_of_shared_homogeneous_witness hn p
    (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall _) hp (by norm_num)
    Pr z d hw U hmeas hrestartShare
  have hsmall : PParabolic.euclideanBall (n := n) (2*L) ⊆ PParabolic.euclideanBall (8*L) := by
    intro x hx
    exact hx.trans (by linarith only [hL] : 2*L < 8*L)
  have hraw' := PParabolic.IsWeakSupersolutionWith.restrict_open hraw
    (Set.prod_mono hsmall subset_rfl)
    ((PParabolic.Analysis.isOpen_euclideanBall (n := n) (2*L)).prod isOpen_Ioo)
  have hpaths' : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hp
      (PParabolic.euclideanBall (n := n) (2*L)) (-1) 1 U G := by
    intro E hoE hbE hcE hE a c hsa hac hcS
    exact hpaths E hoE hbE hcE (hE.trans hsmall) a c hsa hac hcS
  have hL2 := PParabolic.Regularity.Internal.LocalEnergy.localL2Path_of_shared_hpath Pr U hsmall le_rfl le_rfl
    (fun t => (hrestartShare t).symm)
  have hbnd : ∃ M : ℝ, ∀ᵐ y ∂volume.restrict
      (PParabolic.euclideanBall (n := n) (2*L) ×ˢ Ioo (-1:ℝ) 1), 0 ≤ U y ∧ U y ≤ M := by
    refine ⟨a,?_⟩
    filter_upwards [ae_restrict_mem
      ((PParabolic.Analysis.isOpen_euclideanBall (n := n) (2*L)).prod isOpen_Ioo).measurableSet] with y hy
    exact hUbound y ⟨hsmall hy.1,by linarith only [hy.2.1],hy.2.2.le⟩
  have hinit : ∀ r : ℝ, 0 < r → r < 2*L →
      ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) r), 1 ≤ U (x,-1) := by
    intro r _hr hrL
    filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) r).measurableSet] with x hx
    exact (hrecv x (hx.trans hrL)).le
  obtain ⟨_hae,_hslices,hcanonical⟩ := hprovider (2*L) (-1) 1 1 (by linarith only [hL])
    (by norm_num) (by norm_num) U G hraw' hpaths' hL2 hbnd hinit
  have hstop : min (1:ℝ) (-1+κ*1^(2-p.val)*(2*L)^p.val) = 1 := by
    rw [Real.one_rpow,mul_one,min_eq_left]
    linarith only [hclock2]
  have hpoint : ∀ x ∈ PParabolic.euclideanBall (n := n) L, ∀ t ∈ Ioo (-1:ℝ) 1,
      1 ≤ U (x,t) := by
    intro x hx t ht
    have hx2 : x ∈ PParabolic.euclideanBall (n := n) (2*L) :=
      hx.trans (by linarith only [hL] : L < 2*L)
    let y : PParabolic.euclideanBall (n := n) (2*L) ×ˢ Ioo (-1:ℝ) 1 := ⟨(x,t),hx2,ht⟩
    have hrec : y.val ∈ PParabolic.euclideanBall ((2*L)/2) ×ˢ
        Ioo (-1:ℝ) (min 1 (-1+κ*1^(2-p.val)*(2*L)^p.val)) := by
      rw [hstop,show (2*L)/2=L by ring]
      exact ⟨hx,ht⟩
    have hh := hcanonical y hrec
    have hC' : ContinuousOn U (PParabolic.euclideanBall (n := n) (2*L) ×ˢ Ioo (-1:ℝ) 1) :=
      hC.mono (Set.prod_mono hsmall subset_rfl)
    have hOpen : IsOpen (PParabolic.euclideanBall (n := n) (2*L) ×ˢ Ioo (-1:ℝ) 1) :=
      (PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo
    rw [PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt _ hOpen U y
      ((hC' y.val y.property).continuousAt (hOpen.mem_nhds y.property))] at hh
    exact EReal.coe_le_coe_iff.mp hh
  have hclosed : ∀ x ∈ PParabolic.euclideanBall (n := n) L, ∀ t ∈ Icc (-1:ℝ) (1/2), 1 ≤ U (x,t) := by
    intro x hx t ht
    rcases eq_or_lt_of_le ht.1 with heq | hlt
    · subst t
      exact (hrecv x (hx.trans (by linarith only [hL] : L < 2*L))).le
    · exact hpoint x hx t ⟨hlt,lt_of_le_of_lt ht.2 (by norm_num)⟩
  exact ⟨hnotSmall,hrecv,htrace,hclosed⟩
end Wiener.Reception.Degenerate
end
