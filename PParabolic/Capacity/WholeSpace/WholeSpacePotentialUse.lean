/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.ContinuousBallObstacle
public import PParabolic.Capacity.WholeSpace.WholeSpaceStabilization
public import PParabolic.Obstacle.Penalty.Degenerate.PenaltyStabilization
import PParabolic.Obstacle.Penalty.ContinuationObstacle
import PParabolic.Supersolutions.Comparison.IntrinsicTransport
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section

open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped Topology ENNReal

namespace Wiener.Necessity
open Wiener.Evolution.Penalty Wiener.Comparison Wiener.LocalEnergy.Degenerate

private theorem ae_cylinder_le_of_sections {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (x,t.val) ≤ w (x,t.val)) :
    ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), v z ≤ w z := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hvm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hv
  have hwm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hw
  have hprod := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => v (y.1,y.2.val)) (fun y => w (y.1,y.2.val)) hvm hwm hs
  rw [← hμ]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hprod

private theorem time_shift_superparabolic {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (s : ℝ) (u : PParabolic.Space n × ℝ → EReal) :
    PParabolic.IsSuperparabolic p U u ↔
      PParabolic.IsSuperparabolic p ((fun z : PParabolic.Space n × ℝ => (z.1, s + z.2)) ⁻¹' U)
        (fun z => u (z.1, s + z.2)) := by
  have h := PParabolic.Supersolutions.Internal.Comparison.intrinsic_superparabolic_transport_source hn p hp U hU 1 1 s
    (by norm_num) (by norm_num) u
  have hT : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) s 1 1 =
      (fun z : PParabolic.Space n × ℝ => (z.1, s + z.2)) := by
    funext z
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime, zero_add, one_smul, one_mul]
  simp only [Real.one_rpow, mul_one, inv_one, EReal.coe_one, one_mul] at h
  rw [hT] at h
  exact h

private theorem constant_future_subparabolic {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (v : PParabolic.Space n × ℝ → EReal) (m M : ℝ)
    (hv : PParabolic.IsSubparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) v)
    (hb : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, (m : EReal) ≤ v z ∧ v z ≤ (M : EReal)) :
    PParabolic.IsSubparabolic p Θ (PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m) := by
  have hstruct := PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_negative_lsc_and_finite p Θ hΘ v m M hv hb
  refine ⟨hstruct.1, hstruct.2.1, hstruct.2.2, ?_⟩
  intro a b s t hab hst hbox h hc hp hbd
  by_cases ht : t < 0
  · exact PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_compare_negative_box p Θ v m hv a b s t hab hst
      ht hbox h hc hp hbd
  · by_cases hs : 0 ≤ s
    · exact PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_compare_future_box p Θ hΘ v m M hb a b s t hst hs
        hbox h hc hp hbd
    · have hspast : s < 0 := lt_of_not_ge hs
      have htfuture : 0 ≤ t := le_of_not_gt ht
      exact PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_compare_crossing_box p Θ hΘ v m M hv hb a b s t hab
        hspast htfuture hbox h hc hp hbd

/-- A continuous obstacle supported before the top has the same canonical
reduction on the finite cylinder and its continuation cylinder. -/
private theorem finite_reduction_eq_continuation {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b T a : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    ∀ z ∈ Q, PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ z = PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ z ∧
      PParabolic.Analysis.Comparison.lowerRegularization Q (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ) z =
        PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ) z := by
  classical
  dsimp only
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQΩ : Q ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hsΩ : tsupport ψ ⊆ Ω := hsψ.trans hQΩ
  obtain ⟨U,_hUc,_hUw,hUb,_hBottom,_hLat,_hTrace,_hSol,_hOff,_hWeakMin,hUs,hUmin,hUred⟩ :=
    PParabolic.Obstacle.Internal.Comparison.continuous_ball_obstacle_source hn p hp R b T a hR hbT ha ψ hψ hcψ hsψ hbψ
  obtain ⟨V,_hVc,_hVw,hVb,_hBottom',_hLat',_hTrace',_hSol',_hOff',hVs,hVmin,hVred,_⟩ :=
    PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p hp R b a hR ha ψ hψ hcψ hsΩ hbψ
  let Θ : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioi (b - T)
  let v : PParabolic.Space n × ℝ → EReal := fun z => -((U (z.1, T + z.2)) : EReal)
  have hΘopen : IsOpen Θ := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hpre : ((fun z : PParabolic.Space n × ℝ => (z.1, T + z.2)) ⁻¹' Q) = PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ := by
    ext z
    simp only [mem_preimage, Q, Θ, PParabolic.spaceTimeCylinder, PParabolic.Supersolutions.Internal.Comparison.negativeTimePart,
      mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨hx,hb,ht⟩
      exact ⟨⟨hx,by linarith only [hb]⟩,by linarith only [ht]⟩
    · rintro ⟨⟨hx,hb⟩,ht⟩
      exact ⟨hx,by linarith only [hb],by linarith only [ht]⟩
  have hshift := (time_shift_superparabolic hn p hp Q hQopen T
    (fun z => (U z : EReal))).1 hUs
  rw [hpre] at hshift
  have hv : PParabolic.IsSubparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) v := by
    change PParabolic.IsSuperparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) (fun z => -v z)
    simpa only [v,neg_neg] using hshift
  have hbnd : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, ((-a : ℝ) : EReal) ≤ v z ∧ v z ≤ (0 : EReal) := by
    intro z hz
    have hzQ : (z.1,T+z.2) ∈ Q := by
      have hzpre : z ∈ ((fun z : PParabolic.Space n × ℝ => (z.1,T+z.2)) ⁻¹' Q) := by
        rw [hpre]
        exact hz
      exact hzpre
    have hu := hUb (z.1,T+z.2) ⟨subset_closure hzQ.1,hzQ.2.1.le,hzQ.2.2.le⟩
    constructor
    · simpa only [v,EReal.coe_neg] using EReal.coe_le_coe_iff.mpr (neg_le_neg hu.2.1)
    · simpa only [v,EReal.coe_neg,EReal.coe_zero] using EReal.coe_le_coe_iff.mpr (neg_nonpos.mpr hu.1)
  let w : PParabolic.Space n × ℝ → EReal := fun z => -PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v (-a) z
  have hw : PParabolic.IsSuperparabolic p Θ w := constant_future_subparabolic p Θ hΘopen v (-a) 0 hv hbnd
  let W : PParabolic.Space n × ℝ → EReal := fun z => w (z.1,-T+z.2)
  have hpreΩ : ((fun z : PParabolic.Space n × ℝ => (z.1,-T+z.2)) ⁻¹' Θ) = Ω := by
    ext z
    simp only [mem_preimage, Θ, Ω, PParabolic.Analysis.Comparison.continuationCylinder, mem_prod, mem_Ioi]
    constructor <;> rintro ⟨hx,ht⟩ <;> exact ⟨hx,by linarith only [ht]⟩
  have hW := (time_shift_superparabolic hn p hp Θ hΘopen (-T) w).1 hw
  rw [hpreΩ] at hW
  have hWvalue (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) : W z = (U z : EReal) := by
    have ht : -T+z.2 < 0 := by linarith only [hz.2.2]
    have htime : T+(-T+z.2) = z.2 := by ring
    simp only [W,w,PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension,if_pos ht,v,neg_neg,htime,Prod.eta]
  have hWmajor : W ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ := by
    refine ⟨hW,?_⟩
    intro z hz
    have hzΘ : (z.1,-T+z.2) ∈ Θ := by
      have hzpre : z ∈ ((fun z : PParabolic.Space n × ℝ => (z.1,-T+z.2)) ⁻¹' Θ) := by
        rw [hpreΩ]
        exact hz
      exact hzpre
    have hm : max (-a) (0:ℝ) = 0 := max_eq_right (neg_nonpos.mpr ha)
    have hupper := (PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_bounds Θ hΘopen v (-a) 0 hbnd (z.1,-T+z.2) hzΘ).2
    rw [hm] at hupper
    have hnonneg : 0 ≤ W z := by
      have h := EReal.neg_le_neg_iff.mpr hupper
      simpa only [W,w,EReal.coe_zero,neg_zero] using h
    refine ⟨hnonneg,?_⟩
    by_cases hzT : z.2 < T
    · have hzQ : z ∈ Q := ⟨hz.1,hz.2,hzT⟩
      rw [hWvalue z hzQ]
      exact EReal.coe_le_coe_iff.mpr (hUb z ⟨subset_closure hzQ.1,hzQ.2.1.le,hzQ.2.2.le⟩).2.2
    · have hnot : z ∉ tsupport ψ := fun h => hzT (hsψ h).2.2
      have hzero : ψ z = 0 := image_eq_zero_of_notMem_tsupport hnot
      rw [hzero]
      simpa only [EReal.coe_zero] using hnonneg
  have hVshort : PParabolic.IsSuperparabolic p Q (fun z => (V z : EReal)) := by
    refine ⟨hVs.1.mono hQΩ,fun z hz => hVs.2.1 z (hQΩ hz),?_,?_⟩
    · intro z hz
      exact subset_closure ⟨hz,EReal.coe_ne_top _⟩
    · intro x y s t hxy hst hbox h hh hp' hb z hz
      exact hVs.2.2.2 x y s t hxy hst (hbox.trans hQΩ) h hh hp' hb z hz
  have hVmajor : (fun z => (V z : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ := by
    refine ⟨hVshort,?_⟩
    intro z hz
    have hvz := hVb z (hQΩ hz)
    exact ⟨by simpa only [EReal.coe_zero] using EReal.coe_le_coe_iff.mpr hvz.1,
      EReal.coe_le_coe_iff.mpr hvz.2.2⟩
  intro z hz
  have hleft : (U z : EReal) ≤ (V z : EReal) := hUmin _ hVmajor z hz
  have hright : (V z : EReal) ≤ (U z : EReal) := by
    have h := hVmin W hWmajor z (hQΩ hz)
    rwa [hWvalue z hz] at h
  have huv : U z = V z := EReal.coe_injective (le_antisymm hleft hright)
  exact ⟨(hUred z hz).1.trans (by rw [huv]; exact (hVred z (hQΩ hz)).1.symm),
    (hUred z hz).2.trans (by rw [huv]; exact (hVred z (hQΩ hz)).2.symm)⟩

private theorem finite_potential_identifies_continuation_through_top {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b T a : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) (U : PParabolic.Space n × ℝ → ℝ)
    (hUc : ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Icc b T))
    (hUred : ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ψ z = (U z : EReal)) :
    ∀ z ∈ PParabolic.euclideanBall R ×ˢ Ioc b T,
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ z = (U z : EReal) ∧
      PParabolic.balayage p R b ψ z = (U z : EReal) ∧
      0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z := by
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hQΩ : Q ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
  obtain ⟨V,hVc,_hVw,hVb,_hBottom,_hLat,_hTrace,_hSol,_hOff,_hVs,_hVmin,hVred,_⟩ :=
    PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p hp R b a hR ha ψ hψ hcψ (hsψ.trans hQΩ) hbψ
  have hconv := finite_reduction_eq_continuation hn p hp R b T a hR hbT ha ψ hψ hcψ hsψ hbψ
  have hinner : EqOn U V Q := by
    intro z hz
    apply EReal.coe_injective
    calc
      (U z : EReal) = PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ z := (hUred z hz).symm
      _ = PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ z := (hconv z hz).1
      _ = (V z : EReal) := (hVred z (hQΩ hz)).1
  have hclosure : closure Q = closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
    dsimp only [Q,PParabolic.spaceTimeCylinder]
    rw [closure_prod_eq,closure_Ioo hbT.ne]
  have hVshort : ContinuousOn V (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) :=
    hVc.mono (fun _ hz => ⟨hz.1,hz.2.1⟩)
  have heq : EqOn U V (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) :=
    hinner.of_subset_closure hUc hVshort
      (by rw [← hclosure]; exact subset_closure) (by rw [← hclosure])
  intro z hz
  have hzΩ : z ∈ Ω := ⟨hz.1,hz.2.1⟩
  have hzC : z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T :=
    ⟨subset_closure hz.1,hz.2.1.le,hz.2.2⟩
  have hv := hVred z hzΩ
  have hb := hVb z hzΩ
  rw [← heq hzC] at hv hb
  exact ⟨hv.1,hv.2,hb.1,hb.2.1,hb.2.2⟩

/-- The compact obstacle has a finite-cylinder potential equal to its
continuation reduction, with the stated stabilization for every larger ball. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.nproof_whole_space_continuous_stabilized_potential_use_site_source
    {n : ℕ} (hn : 2 ≤ n) (p : {p : PParabolic.Exponent // 2 < p.val})
    (R b t₁ t₂ T a : ℝ) (hR : 0 < R)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 3
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn U (closure (PParabolic.euclideanBall L) ×ˢ Icc b T) ∧
      PParabolic.IsWeakSupersolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T) U ∧
      (∀ z ∈ closure (PParabolic.euclideanBall L) ×ˢ Icc b T,
        0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z) ∧
      (∀ x ∈ closure (PParabolic.euclideanBall L), U (x,b) = 0) ∧
      (∀ x ∈ frontier (PParabolic.euclideanBall L), ∀ t ∈ Icc b T, U (x,t) = 0) ∧
      (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p.val (PParabolic.Analysis.isOpen_euclideanBall (n := n) L),
        MemLp w p.val.q (volume.restrict (Ioo b T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall L)]
            fun x => U (x,t)) ∧
      PParabolic.IsWeakSolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T ∩ {z | ψ z < U z}) U ∧
      PParabolic.IsWeakSolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T \ tsupport ψ) U ∧
      (∀ v : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p.val
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T) v →
        (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T),
          0 ≤ v z ∧ ψ z ≤ v z) →
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val (PParabolic.euclideanBall L) b T v G) →
        ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T),
          U z ≤ v z) ∧
      PParabolic.IsSuperparabolic p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T) (fun z => (U z : EReal)) ∧
      (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p.val
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T) ψ,
        ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T, (U z : EReal) ≤ v z) ∧
      (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T)
            ψ z = (U z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T)
            (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
              (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T) ψ) z = (U z : EReal)) ∧
      (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b T,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z =
          (U z : EReal) ∧
        PParabolic.balayage p.val L b ψ z = (U z : EReal) ∧
        0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z) ∧
      ∀ L' : ℝ, L ≤ L' →
        ∃ V : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn V (closure (PParabolic.euclideanBall L') ×ˢ Icc b T) ∧
          (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) ψ z = (V z : EReal) ∧
            PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T)
                (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                  (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) ψ) z = (V z : EReal)) ∧
          (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b T,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (V z : EReal) ∧
            PParabolic.balayage p.val L' b ψ z = (V z : EReal) ∧
            0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
          ∀ t ∈ Icc b T,
            (PParabolic.euclideanBall L).indicator (fun x => U (x,t)) =
              (PParabolic.euclideanBall L').indicator (fun x => V (x,t)) := by
  classical
  dsimp only
  let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 3
  have hbt : b < T := hbt₁.trans (ht₁t₂.trans_lt ht₂T)
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  have hd := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower
    p.val p.property R a b T ha hbt.le
  have hLR : R < L := by dsimp [L]; linarith
  have hLpos : 0 < L := hR.trans hLR
  have hψcompact : HasCompactSupport ψ := by
    apply Metric.isCompact_of_isClosed_isBounded isClosed_closure
    exact ((PParabolic.Analysis.isBounded_euclideanBall (n := n) R).prod
      (Metric.isBounded_Icc t₁ t₂)).subset hψs
  have hψsL : tsupport ψ ⊆ PParabolic.euclideanBall L ×ˢ Ioo b T := by
    intro z hz
    have hz' := hψs hz
    exact ⟨lt_trans hz'.1 hLR, hbt₁.trans_le hz'.2.1,
      hz'.2.2.trans_lt ht₂T⟩
  have hpRange :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val.val ∧ p.val.val < 2) ∨
        2 < p.val.val := Or.inr p.property
  obtain ⟨U, hUc, hUw, hUr, hUb, hUl, hUtrace, hUcontact, hUoff,
      hUweakmin, hUsp, hUmin, hUred⟩ :=
    PParabolic.Obstacle.Internal.Comparison.continuous_ball_obstacle_source hn p.val hpRange
      L b T a hLpos hbt ha ψ hψc hψcompact hψsL hψb
  have hUcontid := Wiener.Necessity.finite_potential_identifies_continuation_through_top
    hn p.val hpRange L b T a hLpos hbt ha ψ hψc hψcompact hψsL hψb U hUc
    (fun z hz => (hUred z hz).1)
  refine ⟨U, hUc, hUw, hUr, hUb, hUl, hUtrace, hUcontact, hUoff,
    hUweakmin, hUsp, hUmin, hUred, hUcontid, ?_⟩
  intro L' hLL'
  have hL'pos : 0 < L' := hLpos.trans_le hLL'
  have hRS : R < L' := hLR.trans_le hLL'
  have hψsL' : tsupport ψ ⊆ PParabolic.euclideanBall L' ×ˢ Ioo b T := by
    intro z hz
    have hz' := hψs hz
    exact ⟨lt_of_lt_of_le hz'.1 hRS.le, hbt₁.trans_le hz'.2.1,
      hz'.2.2.trans_lt ht₂T⟩
  obtain ⟨V, hVc, _hVw, _hVr, hVb, _hVl, _hVtrace, _hVcontact, _hVoff,
      _hVweakmin, _hVsp, _hVmin, hVred⟩ :=
    PParabolic.Obstacle.Internal.Comparison.continuous_ball_obstacle_source hn p.val hpRange
      L' b T a hL'pos hbt ha ψ hψc hψcompact hψsL' hψb
  have hVcontid := Wiener.Necessity.finite_potential_identifies_continuation_through_top
    hn p.val hpRange L' b T a hL'pos hbt ha ψ hψc hψcompact hψsL' hψb V hVc
    (fun z hz => (hVred z hz).1)
  obtain ⟨_hFamily, _hFiniteHorizon, _hLongerHorizon, _hFinitePotential,
      hStabilized⟩ :=
    PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_source hn p R L L' a b t₁ t₂ T
      hR hbt₁ ht₁t₂ ht₂T (by dsimp [L]; linarith) hLL' ψ hψc hψb hψs
  obtain ⟨U₀, V₀, _hU₀cont, _hV₀cont, hU₀red, hV₀red, hStable⟩ := hStabilized
  have hSame₀ : ∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b T, U₀ z = U z := by
    intro z hz
    have hzΩ : z ∈ PParabolic.Analysis.Comparison.continuationCylinder L b := by
      change z.1 ∈ PParabolic.euclideanBall L ∧ b < z.2
      exact ⟨hz.1, hz.2.1⟩
    have hcast := (hU₀red z hz).1.symm.trans (hUcontid z hz).1
    exact_mod_cast hcast
  have hSame' : ∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b T, V₀ z = V z := by
    intro z hz
    have hzΩ : z ∈ PParabolic.Analysis.Comparison.continuationCylinder L' b := by
      change z.1 ∈ PParabolic.euclideanBall L' ∧ b < z.2
      exact ⟨hz.1, hz.2.1⟩
    have hcast := (hV₀red z hz).1.symm.trans (hVcontid z hz).1
    exact_mod_cast hcast
  refine ⟨V, hVc, hVred, hVcontid, ?_⟩
  intro t ht
  by_cases hbt' : t = b
  · subst t
    ext x
    by_cases hxL : x ∈ PParabolic.euclideanBall L
    · have hxL' : x ∈ PParabolic.euclideanBall L' := lt_of_lt_of_le hxL hLL'
      change (if x ∈ PParabolic.euclideanBall L then U (x,b) else 0) =
        (if x ∈ PParabolic.euclideanBall L' then V (x,b) else 0)
      rw [if_pos hxL, if_pos hxL']
      rw [hUb x (subset_closure hxL), hVb x (subset_closure hxL')]
    · by_cases hxL' : x ∈ PParabolic.euclideanBall L'
      · change (if x ∈ PParabolic.euclideanBall L then U (x,b) else 0) =
          (if x ∈ PParabolic.euclideanBall L' then V (x,b) else 0)
        rw [if_neg hxL, if_pos hxL']
        rw [hVb x (subset_closure hxL')]
      · change (if x ∈ PParabolic.euclideanBall L then U (x,b) else 0) =
          (if x ∈ PParabolic.euclideanBall L' then V (x,b) else 0)
        rw [if_neg hxL, if_neg hxL']
  · have hbt'' : b < t := lt_of_le_of_ne ht.1 (Ne.symm hbt')
    have hleft :
        (PParabolic.euclideanBall L).indicator (fun x => U (x,t)) =
          (PParabolic.euclideanBall L).indicator (fun x => U₀ (x,t)) := by
      ext x
      by_cases hx : x ∈ PParabolic.euclideanBall L
      · have hEq := hSame₀ (x,t) ⟨hx, ⟨hbt'', ht.2⟩⟩
        simp [Set.indicator, hx, hEq]
      · simp [Set.indicator, hx]
    have hright :
        (PParabolic.euclideanBall L').indicator (fun x => V₀ (x,t)) =
          (PParabolic.euclideanBall L').indicator (fun x => V (x,t)) := by
      ext x
      by_cases hx : x ∈ PParabolic.euclideanBall L'
      · have hEq := hSame' (x,t) ⟨hx, ⟨hbt'', ht.2⟩⟩
        simp [Set.indicator, hx, hEq]
      · simp [Set.indicator, hx]
    calc
      (PParabolic.euclideanBall L).indicator (fun x => U (x,t)) =
          (PParabolic.euclideanBall L).indicator (fun x => U₀ (x,t)) := hleft
      _ = (PParabolic.euclideanBall L').indicator (fun x => V₀ (x,t)) := hStable t ht
      _ = (PParabolic.euclideanBall L').indicator (fun x => V (x,t)) := hright

end Wiener.Necessity
