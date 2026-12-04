/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.ReductionAndPenaltyConvergence
import PParabolic.Supersolutions.Comparison.IntrinsicTransport
import PParabolic.Existence.Reaction.HorizonCompatibilityProvider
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

private theorem continuous_obstacle_horizon_family {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R b a N : ℝ) (hR : 0 < R)
    (ha : 0 ≤ a) (hN : 0 ≤ N) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψc : Continuous ψ) (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    ∃ P : (S : ℝ) → b < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S,
      (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property) hS 0
        (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) (P S hS)) ∧
      (∀ S hS (P' : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property) hS 0
          (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) P' → P' = P S hS) ∧
      ∀ S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hS : S₁ ≤ S₂)
        (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
        P S₁ hS₁ t = P S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hS⟩ := by
  have hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val.val := by
    have hden : (0 : ℝ) < (n:ℝ)+1 := by positivity
    have hfrac : 2*(n:ℝ)/((n:ℝ)+1) < 2 := by
      rw [div_lt_iff₀ hden]
      linarith
    exact hfrac.trans p.property
  have hex (S : ℝ) (hS : b < S) :
      ∃ P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property) hS 0
          (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) P ∧
        ∀ P' : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property) hS 0
            (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) P' → P' = P := by
    exact (PParabolic.Obstacle.Internal.Evolution.continuous_obstacle_clipped_evolution n hn p.val hpc (PParabolic.euclideanBall R)
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
      b S hS N a hN ha (fun x t => ψ (x,t.val))
      (hψc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      (Eventually.of_forall (fun y => hψb (y.1,y.2.val)))).2.2
  choose P hP huniq using hex
  refine ⟨P,hP,huniq,?_⟩
  intro S₁ S₂ hS₁ hS₂ hS t
  let g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b S₂ → ℝ → ℝ := fun x s q => N * max (ψ (x,s.val)-max q 0) 0
  have hg := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_clipped_reaction_bounded (PParabolic.euclideanBall (n := n) R) b S₂ N a hN ha ψ hψc hψb
  exact PParabolic.Existence.Internal.Evolution.HorizonCompatibilityProvider.reaction_evolution_horizon_compatible
    n hn p.val (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property) (PParabolic.euclideanBall R)
    (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
    b S₁ S₂ hS₁ hS (N*a) g hg 0 (P S₁ hS₁) (P S₂ hS₂) (hP S₁ hS₁) (hP S₂ hS₂) t

/-- The canonical continuous obstacle potentials on the two balls agree after
zero extension, and the finite penalty paths agree on every larger ball. -/
private theorem finite_cylinder_stabilization {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R L L' a b t₁ t₂ T : ℝ) (hR : 0 < R)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T)
    (hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L) (hLL' : L ≤ L')
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    (∀ N : ℝ, 0 ≤ N →
      ∃ P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
          (PParabolic.Analysis.isBounded_euclideanBall L) (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
          (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
          (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) P ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
          (PParabolic.Analysis.isBounded_euclideanBall L') (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
          (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
          (fun x t s => N * max (ψ (x,t.val)-max s 0) 0)
          (P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
            (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
        ∀ Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L') b T,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
            (PParabolic.Analysis.isBounded_euclideanBall L') (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
            (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
            (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) Q →
          P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
            (fun _ hx => lt_of_lt_of_le hx hLL') = Q ∧
          ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
            (PParabolic.euclideanBall L).indicator (P t : PParabolic.Space n → ℝ) =ᵐ[volume]
              (PParabolic.euclideanBall L').indicator (Q t : PParabolic.Space n → ℝ)) ∧
    ∃ U V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn U (closure (PParabolic.euclideanBall L) ×ˢ Icc b T) ∧
      ContinuousOn V (closure (PParabolic.euclideanBall L') ×ˢ Icc b T) ∧
      (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T) ψ z = (U z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T)
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T) ψ) z = (U z : EReal)) ∧
      (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) ψ z = (V z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T)
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) ψ) z = (V z : EReal)) ∧
      ∀ t ∈ Icc b T,
        (PParabolic.euclideanBall L).indicator (fun x => U (x,t)) =
          (PParabolic.euclideanBall L').indicator (fun x => V (x,t)) := by
  classical
  have hbt : b < T := hbt₁.trans (ht₁t₂.trans_lt ht₂T)
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  have hd := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R a b T ha hbt.le
  have hLR : R < L := by linarith
  have hLpos : 0 < L := hR.trans hLR
  have hL'pos : 0 < L' := hLpos.trans_le hLL'
  have hψcompact : HasCompactSupport ψ := by
    apply Metric.isCompact_of_isClosed_isBounded isClosed_closure
    exact ((PParabolic.Analysis.isBounded_euclideanBall (n := n) R).prod (Metric.isBounded_Icc t₁ t₂)).subset hψs
  let c := (t₂ + T) / 2
  have ht₂c : t₂ < c := by dsimp [c]; linarith
  have hcT : c < T := by dsimp [c]; linarith
  have hbc : b < c := hbt₁.trans (ht₁t₂.trans_lt ht₂c)
  have hsub : PParabolic.euclideanBall (n := n) L ⊆ PParabolic.euclideanBall L' := fun _ hx => lt_of_lt_of_le hx hLL'
  have hsL : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c := by
    intro z hz
    obtain ⟨hx,ht⟩ := hψs hz
    exact ⟨lt_trans hx hLR, hbt₁.trans_le ht.1, ht.2.trans_lt ht₂c⟩
  have hsL' : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b c := by
    intro z hz
    have hz' := hsL hz
    exact ⟨hsub hz'.1,hz'.2⟩
  have hpRange : (2*(n:ℝ)/((n:ℝ)+1) < p.val.val ∧ p.val.val < 2) ∨ 2 < p.val.val := Or.inr p.property
  obtain ⟨U,hUc,_hEnv,_hEnvAE,hred,hpE,P,v,G,H,ν,μ,hP,hraw,hshare,_hsrc,_hrawLim,hSup,_⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.continuous_penalty_e8_source_identification hn p.val hpRange L b c a T hLpos hbc ha hbt hcT ψ hψc hψcompact hsL hψb
  obtain ⟨V,hVc,_hEnv',_hEnvAE',hred',hpE',Q,w,J,K,ν',μ',hQ,hraw',hshare',_hsrc',_hrawLim',hSup',_⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.continuous_penalty_e8_source_identification hn p.val hpRange L' b c a T hL'pos hbc ha hbt hcT ψ hψc hψcompact hsL' hψb
  let D := PParabolic.euclideanBall (n := n) L
  let D' := PParabolic.euclideanBall (n := n) L'
  let c₀ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 1
  have hcL : c₀ < L := by dsimp [c₀]; linarith
  let E : Set (PParabolic.Space n) := D' ∩ {x | c₀ < PParabolic.spatialLength x}
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hEopen : IsOpen E := (PParabolic.Analysis.isOpen_euclideanBall L').inter (isOpen_lt continuous_const hlen)
  have hED' : E ⊆ D' := inter_subset_left
  have hDQ : PParabolic.spaceTimeCylinder D b T ⊆ PParabolic.spaceTimeCylinder D' b T := by
    intro z hz
    exact ⟨hsub hz.1,hz.2⟩
  have hEQ : PParabolic.spaceTimeCylinder E b T ⊆ PParabolic.spaceTimeCylinder D' b T := by
    intro z hz
    exact ⟨hED' hz.1,hz.2⟩
  have hreaction (j : ℕ) :
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) =
        (fun x t s => (((j+1:ℕ):ℝ)) * max (ψ (x,t.val)-max s 0) 0) := by
    funext x t s
    rfl
  have hpaths (j : ℕ) := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.finite_horizon_penalty_stabilization hn p R L L' a b t₁ t₂ T hR
    hbt₁ ht₁t₂ ht₂T hL hLL' (((j+1:ℕ):ℝ)) (by positivity) ψ hψc hψb hψs (P j) (Q j)
    (by rw [← hreaction j]; exact hP j)
    (by rw [← hreaction j]; exact hQ j)
  have hpaths' (j : ℕ) := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.finite_horizon_penalty_stabilization hn p R L' L' a b t₁ t₂ T hR
    hbt₁ ht₁t₂ ht₂T (lt_of_lt_of_le hL hLL') le_rfl (((j+1:ℕ):ℝ)) (by positivity)
    ψ hψc hψb hψs (Q j) (Q j)
    (by rw [← hreaction j]; exact hQ j)
    (by rw [← hreaction j]; exact hQ j)
  have hvw (j : ℕ) : v j =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)] w j := by
    have hv := (hraw j).1.1
    have hw := (hraw' j).1.1.mono_measure (Measure.restrict_mono hDQ le_rfl)
    have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v j (x,t.val) = w j (x,t.val) := by
      filter_upwards [hshare j,hshare' j] with t ht ht'
      have ht'' := ht'.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
      have heq : (PParabolic.euclideanBall L).indicator (P j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (PParabolic.euclideanBall L').indicator (Q j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.Space n → ℝ) :=
        ((hpaths j).2.2.2.2.2.2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).filter_mono (ae_mono Measure.restrict_le_self)
      filter_upwards [ht,ht'',heq,ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall L).measurableSet] with x hx hy he hxD
      rw [indicator_of_mem hxD,indicator_of_mem (hsub hxD)] at he
      exact hx.trans (he.trans hy.symm)
    have hlo := ae_cylinder_le_of_sections D b T (v j) (w j) hv hw (hs.mono fun _ h => h.mono fun _ he => he.le)
    have hhi := ae_cylinder_le_of_sections D b T (w j) (v j) hw hv (hs.mono fun _ h => h.mono fun _ he => he.ge)
    filter_upwards [hlo,hhi] with z hz hz'
    exact le_antisymm hz hz'
  have hwzero (j : ℕ) : w j =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder E b T)] (fun _ => 0) := by
    have hw := (hraw' j).1.1.mono_measure (Measure.restrict_mono hEQ le_rfl)
    have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure E, w j (x,t.val) = 0 := by
      filter_upwards [hshare' j] with t ht
      have ht' := ht.filter_mono (ae_mono (Measure.restrict_mono hED' le_rfl))
      have hz := ((hpaths' j).2.2.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).filter_mono
        (ae_mono (Measure.restrict_mono hED' le_rfl))
      filter_upwards [ht',hz,ae_restrict_mem hEopen.measurableSet] with x hx hy hxE
      exact hx.trans (hy hxE.2.le)
    have hlo := ae_cylinder_le_of_sections E b T (w j) (fun _ => 0) hw aestronglyMeasurable_const (hs.mono fun _ h => h.mono fun _ he => he.le)
    have hhi := ae_cylinder_le_of_sections E b T (fun _ => 0) (w j) aestronglyMeasurable_const hw (hs.mono fun _ h => h.mono fun _ he => he.ge)
    filter_upwards [hlo,hhi] with z hz hz'
    exact le_antisymm hz hz'
  have hUV : U =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)] V := by
    filter_upwards [hSup, hSup'.filter_mono (ae_mono (Measure.restrict_mono hDQ le_rfl)), ae_all_iff.mpr hvw] with z hz hz' hseq
    have he : (fun j => v j z) = (fun j => w j z) := funext hseq
    exact hz.symm.trans (he ▸ hz')
  have hVzero : V =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder E b T)] (fun _ => 0) := by
    filter_upwards [hSup'.filter_mono (ae_mono (Measure.restrict_mono hEQ le_rfl)), ae_all_iff.mpr hwzero] with z hz hseq
    have he : (fun j => w j z) = (fun _ => (0:ℝ)) := funext hseq
    simpa only [he, Set.range_const, csSup_singleton] using hz.symm
  have hDopen : IsOpen (PParabolic.spaceTimeCylinder D b T) := (PParabolic.Analysis.isOpen_euclideanBall L).prod isOpen_Ioo
  have hEQopen : IsOpen (PParabolic.spaceTimeCylinder E b T) := hEopen.prod isOpen_Ioo
  have hUcont : ContinuousOn U (PParabolic.spaceTimeCylinder D b T) := hUc.mono (fun _ hz => ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩)
  have hVcontD : ContinuousOn V (PParabolic.spaceTimeCylinder D b T) := hVc.mono (fun _ hz => ⟨subset_closure (hsub hz.1),hz.2.1.le,hz.2.2.le⟩)
  have hVcontE : ContinuousOn V (PParabolic.spaceTimeCylinder E b T) := hVc.mono (fun _ hz => ⟨subset_closure (hED' hz.1),hz.2.1.le,hz.2.2.le⟩)
  have hpoint := Measure.eqOn_open_of_ae_eq hUV hDopen hUcont hVcontD
  have hpointzero := Measure.eqOn_open_of_ae_eq hVzero hEQopen hVcontE continuousOn_const
  refine ⟨?_,U,V,hUc,hVc,hred,hred',?_⟩
  · intro N hN
    obtain ⟨P₀,hP₀,_hsupp,_hclip,_hcoll,hstable⟩ :=
      PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.exists_stabilized_penalty_on_large_balls hn p R L a b t₁ t₂ T hR hbt₁ ht₁t₂ ht₂T hL N hN ψ hψc hψb hψs
    exact ⟨P₀,hP₀,(hstable L' hLL').1,(hstable L' hLL').2⟩
  · have heqOpen : ∀ t ∈ Ioo b T,
        (PParabolic.euclideanBall L).indicator (fun x => U (x,t)) =
          (PParabolic.euclideanBall L').indicator (fun x => V (x,t)) := by
      intro t ht
      funext x
      by_cases hx : x ∈ D
      · rw [indicator_of_mem hx,indicator_of_mem (hsub hx)]
        exact hpoint ⟨hx,ht⟩
      · rw [indicator_of_notMem hx]
        by_cases hx' : x ∈ D'
        · rw [indicator_of_mem hx']
          have hcx : c₀ < PParabolic.spatialLength x := hcL.trans_le (le_of_not_gt hx)
          have hzE : (x,t) ∈ PParabolic.spaceTimeCylinder E b T := ⟨⟨hx',hcx⟩,ht⟩
          exact (hpointzero hzE).symm
        · rw [indicator_of_notMem hx']
    intro t ht
    funext x
    let f : ℝ → ℝ := fun s => (PParabolic.euclideanBall L).indicator (fun y => U (y,s)) x
    let g : ℝ → ℝ := fun s => (PParabolic.euclideanBall L').indicator (fun y => V (y,s)) x
    have hf : ContinuousOn f (Icc b T) := by
      by_cases hx : x ∈ PParabolic.euclideanBall (n := n) L
      · have hc := hUc.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hs => ⟨subset_closure hx,hs⟩)
        change ContinuousOn (fun s : ℝ => U (x,s)) (Icc b T) at hc
        simpa only [f,indicator_of_mem hx] using hc
      · simpa only [f,indicator_of_notMem hx] using
          (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc b T))
    have hg : ContinuousOn g (Icc b T) := by
      by_cases hx : x ∈ PParabolic.euclideanBall (n := n) L'
      · have hc := hVc.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hs => ⟨subset_closure hx,hs⟩)
        change ContinuousOn (fun s : ℝ => V (x,s)) (Icc b T) at hc
        simpa only [g,indicator_of_mem hx] using hc
      · simpa only [g,indicator_of_notMem hx] using
          (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc b T))
    let A : Set (Icc b T) := {s | f s.val = g s.val}
    have hAc : IsClosed A := isClosed_eq
      (hf.comp_continuous continuous_subtype_val (fun s => s.property))
      (hg.comp_continuous continuous_subtype_val (fun s => s.property))
    have hclosed : IsClosed ((Subtype.val : Icc b T → ℝ) '' A) :=
      isClosed_Icc.isClosedMap_subtype_val A hAc
    have hsubA : Ioo b T ⊆ (Subtype.val : Icc b T → ℝ) '' A := by
      intro s hs
      refine ⟨⟨s,hs.1.le,hs.2.le⟩, ?_, rfl⟩
      exact congrFun (heqOpen s hs) x
    have hcl := hclosed.closure_subset_iff.mpr hsubA
    rw [closure_Ioo (ne_of_lt hbt)] at hcl
    obtain ⟨s,hs,hst⟩ := hcl ht
    change f s.val = g s.val at hs
    simpa only [hst,f,g] using hs
/-- Finite-horizon stabilization on the original continuous obstacle, with the
limits identified as the continuation-cylinder reduced potentials. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_source {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R L L' a b t₁ t₂ T : ℝ) (hR : 0 < R)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T)
    (hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L) (hLL' : L ≤ L')
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    (∀ N : ℝ, 0 ≤ N →
      ∃ P : (S : ℝ) → b < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b S,
      ∃ Q : (S : ℝ) → b < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L') b S,
        (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
          (PParabolic.Analysis.isBounded_euclideanBall L) (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property) hS 0
          (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) (P S hS)) ∧
        (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
          (PParabolic.Analysis.isBounded_euclideanBall L') (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property) hS 0
          (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) (Q S hS)) ∧
        (∀ S hS (P' : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b S),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
            (PParabolic.Analysis.isBounded_euclideanBall L) (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property) hS 0
            (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) P' → P' = P S hS) ∧
        (∀ S hS (Q' : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L') b S),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
            (PParabolic.Analysis.isBounded_euclideanBall L') (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property) hS 0
            (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) Q' → Q' = Q S hS) ∧
        (∀ S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hS : S₁ ≤ S₂) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
          P S₁ hS₁ t = P S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hS⟩) ∧
        (∀ S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hS : S₁ ≤ S₂) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
          Q S₁ hS₁ t = Q S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hS⟩)) ∧
    (∀ N : ℝ, 0 ≤ N →
      ∃ P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
          (PParabolic.Analysis.isBounded_euclideanBall L) (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
          (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
          (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) P ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
          (PParabolic.Analysis.isBounded_euclideanBall L') (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
          (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
          (fun x t s => N * max (ψ (x,t.val)-max s 0) 0)
          (P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
            (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
        ∀ Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L') b T,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
            (PParabolic.Analysis.isBounded_euclideanBall L') (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
            (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
            (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) Q →
          P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
            (fun _ hx => lt_of_lt_of_le hx hLL') = Q ∧
          ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
            (PParabolic.euclideanBall L).indicator (P t : PParabolic.Space n → ℝ) =ᵐ[volume]
              (PParabolic.euclideanBall L').indicator (Q t : PParabolic.Space n → ℝ)) ∧
    (∀ (S : ℝ) (hTS : T ≤ S) (N : ℝ), 0 ≤ N →
      ∀ (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b S) (Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L') b S),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
          (PParabolic.Analysis.isBounded_euclideanBall L) (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
          ((hbt₁.trans (ht₁t₂.trans_lt ht₂T)).trans_le hTS) 0
          (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) P →
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
          (PParabolic.Analysis.isBounded_euclideanBall L') (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
          ((hbt₁.trans (ht₁t₂.trans_lt ht₂T)).trans_le hTS) 0
          (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) Q →
        (P.restrictHorizon hTS).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
          (fun _ hx => lt_of_lt_of_le hx hLL') = Q.restrictHorizon hTS ∧
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
          (PParabolic.euclideanBall L).indicator (P (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hTS t) : PParabolic.Space n → ℝ) =ᵐ[volume]
            (PParabolic.euclideanBall L').indicator (Q (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hTS t) : PParabolic.Space n → ℝ)) ∧
    (∀ (N : ℝ), 0 ≤ N →
      ∀ (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T) (Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L') b T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
          (PParabolic.Analysis.isBounded_euclideanBall L) (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
          (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
          (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) P →
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
          (PParabolic.Analysis.isBounded_euclideanBall L') (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
          (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
          (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) Q →
        ∀ u v : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn u (PParabolic.euclideanBall L ×ˢ Icc b T) →
          ContinuousOn v (PParabolic.euclideanBall L' ×ˢ Icc b T) →
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (P t : PParabolic.Space n → ℝ)) →
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')] (Q t : PParabolic.Space n → ℝ)) →
          ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
            (PParabolic.euclideanBall L).indicator (fun x => u (x,t.val)) =
              (PParabolic.euclideanBall L').indicator (fun x => v (x,t.val))) ∧
    ∃ U V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn U (closure (PParabolic.euclideanBall L) ×ˢ Icc b T) ∧
      ContinuousOn V (closure (PParabolic.euclideanBall L') ×ˢ Icc b T) ∧
      (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b T,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z = (U z : EReal) ∧
        PParabolic.balayage p.val L b ψ z = (U z : EReal) ∧
        0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z) ∧
      (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b T,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (V z : EReal) ∧
        PParabolic.balayage p.val L' b ψ z = (V z : EReal) ∧
        0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
      ∀ t ∈ Icc b T,
        (PParabolic.euclideanBall L).indicator (fun x => U (x,t)) =
          (PParabolic.euclideanBall L').indicator (fun x => V (x,t)) := by
  classical
  have hbt : b < T := hbt₁.trans (ht₁t₂.trans_lt ht₂T)
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  have hd := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R a b T ha hbt.le
  have hLR : R < L := by linarith
  have hLpos : 0 < L := hR.trans hLR
  have hL'pos : 0 < L' := hLpos.trans_le hLL'
  have hψcompact : HasCompactSupport ψ := by
    apply Metric.isCompact_of_isClosed_isBounded isClosed_closure
    exact ((PParabolic.Analysis.isBounded_euclideanBall (n := n) R).prod (Metric.isBounded_Icc t₁ t₂)).subset hψs
  have hsL : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T := by
    intro z hz
    obtain ⟨hx,ht⟩ := hψs hz
    exact ⟨lt_trans hx hLR,hbt₁.trans_le ht.1,ht.2.trans_lt ht₂T⟩
  have hsL' : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T := by
    intro z hz
    have hz' := hsL hz
    exact ⟨lt_of_lt_of_le hz'.1 hLL',hz'.2⟩
  have hpRange : (2*(n:ℝ)/((n:ℝ)+1) < p.val.val ∧ p.val.val < 2) ∨ 2 < p.val.val := Or.inr p.property
  obtain ⟨hfinite,U,V,hUc,hVc,hred,hred',hext⟩ :=
    Wiener.Necessity.finite_cylinder_stabilization hn p R L L' a b t₁ t₂ T hR hbt₁ ht₁t₂ ht₂T hL hLL' ψ hψc hψb hψs
  refine ⟨?_,hfinite,?_,?_,U,V,hUc,hVc,?_,?_,hext⟩
  · intro N hN
    obtain ⟨P,hP,hPuniq,hPcompat⟩ :=
      Wiener.Necessity.continuous_obstacle_horizon_family hn p L b a N hLpos ha hN ψ hψc hψb
    obtain ⟨Q,hQ,hQuniq,hQcompat⟩ :=
      Wiener.Necessity.continuous_obstacle_horizon_family hn p L' b a N hL'pos ha hN ψ hψc hψb
    exact ⟨P,Q,hP,hQ,hPuniq,hQuniq,hPcompat,hQcompat⟩
  · intro S hTS N hN P Q hP hQ
    exact PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.longer_horizon_penalty_stabilization hn p R L L' a b t₁ t₂ T S hR hbt₁ ht₁t₂ ht₂T hTS hL hLL' N hN ψ hψc hψb hψs P Q hP hQ
  · intro N hN P Q hP hQ u v hu hv hurep hvrep
    exact PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.finite_horizon_penalty_stabilization_continuous hn p R L L' a b t₁ t₂ T hR hbt₁ ht₁t₂ ht₂T hL hLL' N hN ψ hψc hψb hψs P Q hP hQ u v hu hv hurep hvrep
  · exact Wiener.Necessity.finite_potential_identifies_continuation_through_top hn p.val hpRange L b T a hLpos hbt ha ψ hψc hψcompact hsL hψb U hUc (fun z hz => (hred z hz).1)
  · exact Wiener.Necessity.finite_potential_identifies_continuation_through_top hn p.val hpRange L' b T a hL'pos hbt ha ψ hψc hψcompact hsL' hψb V hVc (fun z hz => (hred' z hz).1)

end Wiener.Necessity
