/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.ReductionAndPenaltyConvergence
public import PParabolic.Capacity.Necessity.ContinuousPenaltySupremumIndex
public import PParabolic.Perron.Capacity.BoundedCanonicalBridge
import PParabolic.Supersolutions.Comparison.IntrinsicTransport
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped Topology ENNReal NNReal
namespace Wiener.Necessity
open Wiener.Evolution.Penalty Wiener.Comparison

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

private theorem superparabolic_congr_on {n : ℕ} {p : PParabolic.Exponent}
    {Ω : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p Ω v) (he : EqOn v w Ω) :
    PParabolic.IsSuperparabolic p Ω w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfin⟩
    exact ⟨hz, he hz ▸ hfin⟩
  · intro lo hi s t hlohi hst hbox h hcont hpar hbd z hz
    rw [← he (hbox (subset_closure hz))]
    apply hv.2.2.2 lo hi s t hlohi hst hbox h hcont hpar ?_ z hz
    intro y hy
    rw [he (hbox (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box
      lo hi s t hst hy))]
    exact hbd y hy

private theorem real_coe_sup_range {ι : Type*} [Nonempty ι] (f : ι → ℝ)
    (hb : BddAbove (range f)) :
    ((sSup (range f) : ℝ) : EReal) = ⨆ i, (f i : EReal) := by
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    obtain ⟨c, hc, hc'⟩ := EReal.exists_between_coe_real h
    have hcle : sSup (range f) ≤ c := by
      apply csSup_le (range_nonempty f)
      rintro y ⟨i, rfl⟩
      exact EReal.coe_le_coe_iff.mp ((le_iSup (fun i => (f i : EReal)) i).trans hc.le)
    exact (not_lt_of_ge hcle) (EReal.coe_lt_coe_iff.mp hc')
  · exact iSup_le fun i => EReal.coe_le_coe_iff.mpr (le_csSup hb ⟨i, rfl⟩)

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

/-- The original continuous-obstacle penalty sequence converges locally
uniformly to the source continuous reduced potential. -/
private theorem continuous_penalty_local_uniform_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (R b c T a : ℝ) (hR : 0 < R) (hbc : b < c)
    (hcT : c < T) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
    ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ, ∃ U : PParabolic.Space n × ℝ → ℝ,
      (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hpE hS 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
      (∀ j, ContinuousOn (u j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T)) ∧
      (∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          ((paths j T (hbc.trans hcT)).interior t : PParabolic.Space n → ℝ)) ∧
      (∀ z ∈ Q, Monotone (fun j => u j z)) ∧
      ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
      (∀ z ∈ Q, PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ z = (U z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization Q (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ) z = (U z : EReal)) ∧
      (∀ z ∈ Q, ((sSup (range (fun j => u j z)) : ℝ) : EReal) = (U z : EReal)) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Q → TendstoUniformlyOn u U atTop K) := by
  classical
  dsimp only
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hbt : b < T := hbc.trans hcT
  have hpRange : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inr hp
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQΩ : Q ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hQC : Q ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := fun _ hz => ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  obtain ⟨hpE,paths,hpaths,u,hcont,hweak,hbounds,hmono,hrep,W,hW,hWlsc,hWbounds,hWsuper,hindex⟩ :=
    PParabolic.Capacity.Internal.Necessity.continuous_penalty_original_sequence_common_index_source hn p hpRange R hR b c a hbc ha ψ hψ hcψ hsψ hψb
      (fun hpLow => (not_lt_of_ge hp.le hpLow).elim)
  obtain ⟨U,hUc,_hEnv,_hEnvAE,hred,hpE',P,v,G,H,ν,μ,hP,hraw,hshare,_hsource,_hrawSup,hSup,_⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.continuous_penalty_e8_source_identification hn p hpRange R b c a T hR hbc ha hbt hcT ψ hψ hcψ hsψ hψb
  have hpeq (j : ℕ) : paths j T hbt = P j := by
    apply PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hpE hbt (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall R) (b := b) (T := T) (j+1) a ha ψ hψ hψb)
    · exact hpaths j T hbt
    · exact hP j
  have hvu (j : ℕ) : u j =ᵐ[volume.restrict Q] v j := by
    have hu : AEStronglyMeasurable (u j) (volume.restrict Q) :=
      ((hcont j).mono hQΩ).aestronglyMeasurable hQopen.measurableSet
    have hv := (hraw j).1.1
    have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), u j (x,t.val) = v j (x,t.val) := by
      filter_upwards [(hrep j T hbt).2,hshare j] with t ht ht'
      have hpath := congrArg (fun z : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T => z.interior t) (hpeq j)
      rw [hpath] at ht
      filter_upwards [ht,ht'] with x hx hy
      exact hx.trans hy.symm
    have hlo := ae_cylinder_le_of_sections (PParabolic.euclideanBall R) b T (u j) (v j) hu hv (hs.mono fun _ h => h.mono fun _ he => he.le)
    have hhi := ae_cylinder_le_of_sections (PParabolic.euclideanBall R) b T (v j) (u j) hv hu (hs.mono fun _ h => h.mono fun _ he => he.ge)
    filter_upwards [hlo,hhi] with z hz hz'
    exact le_antisymm hz hz'
  let Z : PParabolic.Space n × ℝ → ℝ := fun z => (W z).toReal
  have hWcoe (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : (Z z : EReal) = W z := by
    apply EReal.coe_toReal
    · exact ((hWbounds z hz).2.trans_lt (EReal.coe_lt_top a)).ne
    · exact ((EReal.bot_lt_coe 0).trans_le (hWbounds z hz).1).ne'
  have hZsuper : PParabolic.IsSuperparabolic p Q (fun z => (Z z : EReal)) := by
    have hWsuperQ : PParabolic.IsSuperparabolic p Q W := by
      refine ⟨hWsuper.1.mono hQΩ,fun z hz => hWsuper.2.1 z (hQΩ hz),?_,?_⟩
      · intro z hz
        have hfin : W z ≠ ⊤ := ((hWbounds z (hQΩ hz)).2.trans_lt (EReal.coe_lt_top a)).ne
        exact subset_closure ⟨hz,hfin⟩
      · intro x y s t hxy hst hbox h hh hp' hb z hz
        exact hWsuper.2.2.2 x y s t hxy hst (hbox.trans hQΩ) h hh hp' hb z hz
    exact superparabolic_congr_on hWsuperQ (fun z hz => (hWcoe z (hQΩ hz)).symm)
  have hZbounds (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) : 0 ≤ Z z ∧ Z z ≤ a := by
    have h := hWbounds z (hQΩ hz)
    rw [← hWcoe z (hQΩ hz)] at h
    exact ⟨EReal.coe_le_coe_iff.mp (by simpa only [EReal.coe_zero] using h.1),EReal.coe_le_coe_iff.mp h.2⟩
  have hZeq : Z =ᵐ[volume.restrict Q] U := by
    filter_upwards [hSup,ae_all_iff.mpr hvu,ae_restrict_mem hQopen.measurableSet] with z hz hseq hzQ
    have hbdd : BddAbove (range fun j => u j z) := ⟨a,by rintro y ⟨j,rfl⟩; exact (hbounds j z (hQΩ hzQ)).2⟩
    have heqseq : (fun j => u j z) = (fun j => v j z) := funext hseq
    have hs : sSup (range fun j => u j z) = U z := by rw [heqseq]; exact hz
    have hc := real_coe_sup_range (fun j => u j z) hbdd
    rw [← congrFun hW z] at hc
    rw [hs] at hc
    exact EReal.coe_injective ((hWcoe z (hQΩ hzQ)).trans hc.symm)
  have hcan := (PParabolic.Perron.Internal.Comparison.bounded_canonical_bridge_source hn p hpRange Q hQopen).1 Z hZsuper
    ⟨a,fun z hz => by rw [abs_of_nonneg (hZbounds z hz).1]; exact (hZbounds z hz).2⟩
  have hpoint (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) : Z z = U z := by
    have hAt : ContinuousAt U z := (hUc.mono hQC).continuousAt (hQopen.mem_nhds hz)
    have hcanon := PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_congr_ae Q hZeq ⟨z,hz⟩
    have hu := PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt Q hQopen U ⟨z,hz⟩ hAt
    exact EReal.coe_injective ((hcan.2 ⟨z,hz⟩).symm.trans (hcanon.trans hu))
  have hsupPoint (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
      ((sSup (range (fun j => u j z)) : ℝ) : EReal) = (U z : EReal) := by
    have hbdd : BddAbove (range fun j => u j z) := ⟨a,by rintro y ⟨j,rfl⟩; exact (hbounds j z (hQΩ hz)).2⟩
    rw [real_coe_sup_range _ hbdd, ← congrFun hW z, ← hWcoe z (hQΩ hz), hpoint z hz]
  have hle (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) : u j z ≤ U z := by
    have he := (le_iSup (fun j => (u j z : EReal)) j).trans_eq (by rw [← congrFun hW z, ← hWcoe z (hQΩ hz), hpoint z hz])
    exact EReal.coe_le_coe_iff.mp he
  refine ⟨hpE,paths,u,U,hpaths,fun j => (hrep j T hbt).1,fun j => (hrep j T hbt).2,fun z hz => hmono z (hQΩ hz),hUc,hred,hsupPoint,?_⟩
  intro K hK hKQ
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := hindex K hK (hKQ.trans hQΩ) U ((hUc.mono hQC).mono hKQ)
    (fun z hz => by rw [← hWcoe z (hQΩ (hKQ hz)), hpoint z (hKQ hz)]) (ε/2) (by linarith)
  refine eventually_atTop.2 ⟨N,?_⟩
  intro j hj z hz
  have hlower := (hN z hz).trans_le (hmono z (hQΩ (hKQ hz)) hj)
  have hupper := hle j z (hKQ hz)
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith
private theorem zero_collar_uniform_extension {n : ℕ}
    (L c₀ b T : ℝ) (hcL : c₀ < L)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ) (U : PParabolic.Space n × ℝ → ℝ)
    (hzero : ∀ j z, z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T →
      c₀ < PParabolic.spatialLength z.1 → u j z = 0)
    (hUzero : ∀ z, z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T →
      c₀ < PParabolic.spatialLength z.1 → U z = 0)
    (huniform : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
      K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T → TendstoUniformlyOn u U atTop K) :
    ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T →
      TendstoUniformlyOn (fun j z => (PParabolic.euclideanBall L).indicator (fun x => u j (x,z.2)) z.1)
        (fun z => (PParabolic.euclideanBall L).indicator (fun x => U (x,z.2)) z.1) atTop K := by
  intro K hK hKt
  let r := (c₀ + L)/2
  have hcr : c₀ < r := by dsimp [r]; linarith
  have hrL : r < L := by dsimp [r]; linarith
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
  let C : Set (PParabolic.Space n × ℝ) := {z | PParabolic.spatialLength z.1 ≤ r}
  have hC : IsClosed C := isClosed_le (hlen.comp continuous_fst) continuous_const
  let K' := K ∩ C
  have hK' : IsCompact K' := hK.inter_right hC
  have hK'Q : K' ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T := by
    intro z hz
    have hzK := hz.1
    have hzC : PParabolic.spatialLength z.1 ≤ r := hz.2
    exact ⟨hzC.trans_lt hrL,(hKt hzK).2⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (huniform K' hK' hK'Q)) ε hε] with j hj
  intro z hz
  by_cases hx : z.1 ∈ PParabolic.euclideanBall L
  · rw [indicator_of_mem hx,indicator_of_mem hx]
    by_cases hz' : z ∈ K'
    · exact hj z hz'
    · have hlenz : c₀ < PParabolic.spatialLength z.1 := by
        have hrz : r < PParabolic.spatialLength z.1 := lt_of_not_ge (fun hh => hz' ⟨hz,hh⟩)
        exact hcr.trans hrz
      have hzQ : z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T := ⟨hx,(hKt hz).2⟩
      rw [hzero j z hzQ hlenz,hUzero z hzQ hlenz,dist_self]
      exact hε
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,dist_self]
    exact hε

/-- The original penalty sequences converge locally uniformly to the actual
continuation obstacle potentials, with a common collar and exact stabilization. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_limit_step_source {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R L L' a b t₁ t₂ T : ℝ) (hR : 0 < R)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T)
    (hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L)
    (hLL' : L ≤ L') (ψ : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T
    let Q' := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T
    let c₀ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 1
    ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val.val,
    ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T) (Qpath : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L') b T)
      (u v : ℕ → PParabolic.Space n × ℝ → ℝ) (U V : PParabolic.Space n × ℝ → ℝ),
      (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
        (PParabolic.Analysis.isBounded_euclideanBall L) hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (P j)) ∧
      (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
        (PParabolic.Analysis.isBounded_euclideanBall L') hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (Qpath j)) ∧
      (∀ j, ContinuousOn (u j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b T) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
          ((P j).interior t : PParabolic.Space n → ℝ)) ∧
      (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall L') ×ˢ Icc b T) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
          ((Qpath j).interior t : PParabolic.Space n → ℝ)) ∧
      ContinuousOn U (closure (PParabolic.euclideanBall L) ×ˢ Icc b T) ∧
      ContinuousOn V (closure (PParabolic.euclideanBall L') ×ˢ Icc b T) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Q → TendstoUniformlyOn u U atTop K) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Q' → TendstoUniformlyOn v V atTop K) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T →
        TendstoUniformlyOn (fun j z => (PParabolic.euclideanBall L).indicator (fun x => u j (x,z.2)) z.1)
          (fun z => (PParabolic.euclideanBall L).indicator (fun x => U (x,z.2)) z.1) atTop K) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T →
        TendstoUniformlyOn (fun j z => (PParabolic.euclideanBall L').indicator (fun x => v j (x,z.2)) z.1)
          (fun z => (PParabolic.euclideanBall L').indicator (fun x => V (x,z.2)) z.1) atTop K) ∧
      (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b T,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z = (U z : EReal) ∧
        PParabolic.balayage p.val L b ψ z = (U z : EReal) ∧
        0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z) ∧
      (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b T,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (V z : EReal) ∧
        PParabolic.balayage p.val L' b ψ z = (V z : EReal) ∧
        0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
      (∀ j z, z ∈ Q → c₀ < PParabolic.spatialLength z.1 → u j z = 0) ∧
      (∀ j z, z ∈ Q' → c₀ < PParabolic.spatialLength z.1 → v j z = 0) ∧
      (∀ j t, t ∈ Ioo b T →
        (PParabolic.euclideanBall L).indicator (fun x => u j (x,t)) =
          (PParabolic.euclideanBall L').indicator (fun x => v j (x,t))) ∧
      ∀ t ∈ Icc b T,
        (PParabolic.euclideanBall L).indicator (fun x => U (x,t)) =
          (PParabolic.euclideanBall L').indicator (fun x => V (x,t)) := by
  classical
  dsimp only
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
  let D := PParabolic.euclideanBall (n := n) L
  let D' := PParabolic.euclideanBall (n := n) L'
  have hsub : D ⊆ D' := fun _ hx => lt_of_lt_of_le hx hLL'
  have hsL : tsupport ψ ⊆ PParabolic.spaceTimeCylinder D b c := by
    intro z hz
    obtain ⟨hx,ht⟩ := hψs hz
    exact ⟨lt_trans hx hLR,hbt₁.trans_le ht.1,ht.2.trans_lt ht₂c⟩
  have hsL' : tsupport ψ ⊆ PParabolic.spaceTimeCylinder D' b c := by
    intro z hz
    have hz' := hsL hz
    exact ⟨hsub hz'.1,hz'.2⟩
  obtain ⟨hpE,paths,u,U,hP,huc,hshare,_hmono,hUc,hred,hSup,huniform⟩ :=
    Wiener.Necessity.continuous_penalty_local_uniform_source hn p.val p.property L b c T a hLpos hbc hcT ha ψ hψc hψcompact hsL hψb
  obtain ⟨hpE',paths',v,V,hQ,hvc,hshare',_hmono',hVc,hred',hSup',huniform'⟩ :=
    Wiener.Necessity.continuous_penalty_local_uniform_source hn p.val p.property L' b c T a hL'pos hbc hcT ha ψ hψc hψcompact hsL' hψb
  let P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D b T := fun j => paths j T hbt
  let Qpath : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D' b T := fun j => paths' j T hbt
  let c₀ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 1
  have hcL : c₀ < L := by dsimp [c₀]; linarith
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
  let E : Set (PParabolic.Space n) := D ∩ {x | c₀ < PParabolic.spatialLength x}
  let E' : Set (PParabolic.Space n) := D' ∩ {x | c₀ < PParabolic.spatialLength x}
  have hEopen : IsOpen E := (PParabolic.Analysis.isOpen_euclideanBall L).inter (isOpen_lt continuous_const hlen)
  have hE'open : IsOpen E' := (PParabolic.Analysis.isOpen_euclideanBall L').inter (isOpen_lt continuous_const hlen)
  have hED : E ⊆ D := inter_subset_left
  have hE'D' : E' ⊆ D' := inter_subset_left
  have hDQ : PParabolic.spaceTimeCylinder D b T ⊆ PParabolic.spaceTimeCylinder D' b T := fun _ hz => ⟨hsub hz.1,hz.2⟩
  have hEQ : PParabolic.spaceTimeCylinder E b T ⊆ PParabolic.spaceTimeCylinder D b T := fun _ hz => ⟨hED hz.1,hz.2⟩
  have hE'Q : PParabolic.spaceTimeCylinder E' b T ⊆ PParabolic.spaceTimeCylinder D' b T := fun _ hz => ⟨hE'D' hz.1,hz.2⟩
  have hQopen : IsOpen (PParabolic.spaceTimeCylinder D b T) := (PParabolic.Analysis.isOpen_euclideanBall L).prod isOpen_Ioo
  have hQ'open : IsOpen (PParabolic.spaceTimeCylinder D' b T) := (PParabolic.Analysis.isOpen_euclideanBall L').prod isOpen_Ioo
  have hEQopen : IsOpen (PParabolic.spaceTimeCylinder E b T) := hEopen.prod isOpen_Ioo
  have hE'Qopen : IsOpen (PParabolic.spaceTimeCylinder E' b T) := hE'open.prod isOpen_Ioo
  have hucont (j : ℕ) : ContinuousOn (u j) (PParabolic.spaceTimeCylinder D b T) :=
    (huc j).mono (fun _ hz => ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩)
  have hvcont (j : ℕ) : ContinuousOn (v j) (PParabolic.spaceTimeCylinder D' b T) :=
    (hvc j).mono (fun _ hz => ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩)
  have hreaction (j : ℕ) :
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) =
        (fun x t s => (((j+1:ℕ):ℝ)) * max (ψ (x,t.val)-max s 0) 0) := by
    funext x t s
    rfl
  have hpaths (j : ℕ) := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.finite_horizon_penalty_stabilization hn p R L L' a b t₁ t₂ T hR
    hbt₁ ht₁t₂ ht₂T hL hLL' (((j+1:ℕ):ℝ)) (by positivity) ψ hψc hψb hψs (P j) (Qpath j)
    (by rw [← hreaction j]; exact hP j T hbt)
    (by rw [← hreaction j]; exact hQ j T hbt)
  have hpaths' (j : ℕ) := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.finite_horizon_penalty_stabilization hn p R L' L' a b t₁ t₂ T hR
    hbt₁ ht₁t₂ ht₂T (lt_of_lt_of_le hL hLL') le_rfl (((j+1:ℕ):ℝ)) (by positivity) ψ hψc hψb hψs
    (Qpath j) (Qpath j) (by rw [← hreaction j]; exact hQ j T hbt) (by rw [← hreaction j]; exact hQ j T hbt)
  have huvm (j : ℕ) : u j =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)] v j := by
    have hu : AEStronglyMeasurable (u j) (volume.restrict (PParabolic.spaceTimeCylinder D b T)) :=
      (hucont j).aestronglyMeasurable hQopen.measurableSet
    have hv : AEStronglyMeasurable (v j) (volume.restrict (PParabolic.spaceTimeCylinder D b T)) :=
      ((hvcont j).aestronglyMeasurable hQ'open.measurableSet).mono_measure (Measure.restrict_mono hDQ le_rfl)
    have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, u j (x,t.val) = v j (x,t.val) := by
      filter_upwards [hshare j,hshare' j] with t ht ht'
      have ht'' := ht'.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
      have heq : (PParabolic.euclideanBall L).indicator (P j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (PParabolic.euclideanBall L').indicator (Qpath j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.Space n → ℝ) :=
        ((hpaths j).2.2.2.2.2.2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).filter_mono (ae_mono Measure.restrict_le_self)
      filter_upwards [ht,ht'',heq,ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall L).measurableSet] with x hx hy he hxD
      rw [indicator_of_mem hxD,indicator_of_mem (hsub hxD)] at he
      exact hx.trans (he.trans hy.symm)
    have hlo := Wiener.Necessity.ae_cylinder_le_of_sections D b T (u j) (v j) hu hv (hs.mono fun _ h => h.mono fun _ he => he.le)
    have hhi := Wiener.Necessity.ae_cylinder_le_of_sections D b T (v j) (u j) hv hu (hs.mono fun _ h => h.mono fun _ he => he.ge)
    filter_upwards [hlo,hhi] with z hz hz'
    exact le_antisymm hz hz'
  have huzerom (j : ℕ) : u j =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder E b T)] (fun _ => 0) := by
    have hu : AEStronglyMeasurable (u j) (volume.restrict (PParabolic.spaceTimeCylinder E b T)) :=
      ((hucont j).aestronglyMeasurable hQopen.measurableSet).mono_measure (Measure.restrict_mono hEQ le_rfl)
    have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure E, u j (x,t.val) = 0 := by
      filter_upwards [hshare j] with t ht
      have ht' := ht.filter_mono (ae_mono (Measure.restrict_mono hED le_rfl))
      have hz := ((hpaths j).2.2.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).filter_mono (ae_mono (Measure.restrict_mono hED le_rfl))
      filter_upwards [ht',hz,ae_restrict_mem hEopen.measurableSet] with x hx hy hxE
      exact hx.trans (hy hxE.2.le)
    have hlo := Wiener.Necessity.ae_cylinder_le_of_sections E b T (u j) (fun _ => 0) hu aestronglyMeasurable_const (hs.mono fun _ h => h.mono fun _ he => he.le)
    have hhi := Wiener.Necessity.ae_cylinder_le_of_sections E b T (fun _ => 0) (u j) aestronglyMeasurable_const hu (hs.mono fun _ h => h.mono fun _ he => he.ge)
    filter_upwards [hlo,hhi] with z hz hz'
    exact le_antisymm hz hz'
  have hvzerom (j : ℕ) : v j =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder E' b T)] (fun _ => 0) := by
    have hv : AEStronglyMeasurable (v j) (volume.restrict (PParabolic.spaceTimeCylinder E' b T)) :=
      ((hvcont j).aestronglyMeasurable hQ'open.measurableSet).mono_measure (Measure.restrict_mono hE'Q le_rfl)
    have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure E', v j (x,t.val) = 0 := by
      filter_upwards [hshare' j] with t ht
      have ht' := ht.filter_mono (ae_mono (Measure.restrict_mono hE'D' le_rfl))
      have hz := ((hpaths' j).2.2.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).filter_mono (ae_mono (Measure.restrict_mono hE'D' le_rfl))
      filter_upwards [ht',hz,ae_restrict_mem hE'open.measurableSet] with x hx hy hxE
      exact hx.trans (hy hxE.2.le)
    have hlo := Wiener.Necessity.ae_cylinder_le_of_sections E' b T (v j) (fun _ => 0) hv aestronglyMeasurable_const (hs.mono fun _ h => h.mono fun _ he => he.le)
    have hhi := Wiener.Necessity.ae_cylinder_le_of_sections E' b T (fun _ => 0) (v j) aestronglyMeasurable_const hv (hs.mono fun _ h => h.mono fun _ he => he.ge)
    filter_upwards [hlo,hhi] with z hz hz'
    exact le_antisymm hz hz'
  have huve (j : ℕ) : EqOn (u j) (v j) (PParabolic.spaceTimeCylinder D b T) :=
    Measure.eqOn_open_of_ae_eq (huvm j) hQopen (hucont j) ((hvcont j).mono hDQ)
  have huzero (j : ℕ) : EqOn (u j) (fun _ => 0) (PParabolic.spaceTimeCylinder E b T) :=
    Measure.eqOn_open_of_ae_eq (huzerom j) hEQopen ((hucont j).mono hEQ) continuousOn_const
  have hvzero (j : ℕ) : EqOn (v j) (fun _ => 0) (PParabolic.spaceTimeCylinder E' b T) :=
    Measure.eqOn_open_of_ae_eq (hvzerom j) hE'Qopen ((hvcont j).mono hE'Q) continuousOn_const
  have hUV : EqOn U V (PParabolic.spaceTimeCylinder D b T) := by
    intro z hz
    apply EReal.coe_injective
    calc
      (U z : EReal) = ((sSup (range fun j => u j z) : ℝ) : EReal) := (hSup z hz).symm
      _ = ((sSup (range fun j => v j z) : ℝ) : EReal) := by
        rw [show (fun j => u j z) = (fun j => v j z) from funext (fun j => huve j hz)]
      _ = (V z : EReal) := hSup' z (hDQ hz)
  have hUzero : EqOn U (fun _ => 0) (PParabolic.spaceTimeCylinder E b T) := by
    intro z hz
    apply EReal.coe_injective
    calc
      (U z : EReal) = ((sSup (range fun j => u j z) : ℝ) : EReal) := (hSup z (hEQ hz)).symm
      _ = (0 : EReal) := by
        rw [show (fun j => u j z) = (fun _ : ℕ => (0:ℝ)) from funext (fun j => huzero j hz)]
        simp
  have hVzero : EqOn V (fun _ => 0) (PParabolic.spaceTimeCylinder E' b T) := by
    intro z hz
    apply EReal.coe_injective
    calc
      (V z : EReal) = ((sSup (range fun j => v j z) : ℝ) : EReal) := (hSup' z (hE'Q hz)).symm
      _ = (0 : EReal) := by
        rw [show (fun j => v j z) = (fun _ : ℕ => (0:ℝ)) from funext (fun j => hvzero j hz)]
        simp
  have heqOpen : ∀ t ∈ Ioo b T,
      (PParabolic.euclideanBall L).indicator (fun x => U (x,t)) = (PParabolic.euclideanBall L').indicator (fun x => V (x,t)) := by
    intro t ht
    funext x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx,indicator_of_mem (hsub hx)]
      exact hUV ⟨hx,ht⟩
    · rw [indicator_of_notMem hx]
      by_cases hx' : x ∈ D'
      · rw [indicator_of_mem hx']
        have hcx : c₀ < PParabolic.spatialLength x := hcL.trans_le (le_of_not_gt hx)
        have hzE : (x,t) ∈ PParabolic.spaceTimeCylinder E' b T := ⟨⟨hx',hcx⟩,ht⟩
        exact (hVzero hzE).symm
      · rw [indicator_of_notMem hx']
  have hext : ∀ t ∈ Icc b T,
      (PParabolic.euclideanBall L).indicator (fun x => U (x,t)) = (PParabolic.euclideanBall L').indicator (fun x => V (x,t)) := by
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
    have hclosed : IsClosed ((Subtype.val : Icc b T → ℝ) '' A) := isClosed_Icc.isClosedMap_subtype_val A hAc
    have hsubA : Ioo b T ⊆ (Subtype.val : Icc b T → ℝ) '' A := by
      intro s hs
      refine ⟨⟨s,hs.1.le,hs.2.le⟩, ?_, rfl⟩
      exact congrFun (heqOpen s hs) x
    have hcl := hclosed.closure_subset_iff.mpr hsubA
    rw [closure_Ioo (ne_of_lt hbt)] at hcl
    obtain ⟨s,hs,hst⟩ := hcl ht
    change f s.val = g s.val at hs
    simpa only [hst,f,g] using hs
  have hpRange : (2*(n:ℝ)/((n:ℝ)+1) < p.val.val ∧ p.val.val < 2) ∨ 2 < p.val.val := Or.inr p.property
  have hsLT : tsupport ψ ⊆ PParabolic.spaceTimeCylinder D b T := fun z hz =>
    ⟨(hsL hz).1,(hsL hz).2.1,(hsL hz).2.2.trans hcT⟩
  have hsL'T : tsupport ψ ⊆ PParabolic.spaceTimeCylinder D' b T := fun z hz =>
    ⟨(hsL' hz).1,(hsL' hz).2.1,(hsL' hz).2.2.trans hcT⟩
  refine ⟨hpE,P,Qpath,u,v,U,V,fun j => hP j T hbt,fun j => hQ j T hbt,
    fun j => ⟨huc j,hshare j⟩,fun j => ⟨hvc j,hshare' j⟩,hUc,hVc,huniform,huniform',?_,?_,?_,?_,?_,?_,?_,hext⟩
  · exact Wiener.Necessity.zero_collar_uniform_extension L c₀ b T hcL u U
      (fun j z hz hh => huzero j ⟨⟨hz.1,hh⟩,hz.2⟩)
      (fun z hz hh => hUzero ⟨⟨hz.1,hh⟩,hz.2⟩) huniform
  · exact Wiener.Necessity.zero_collar_uniform_extension L' c₀ b T (hcL.trans_le hLL') v V
      (fun j z hz hh => hvzero j ⟨⟨hz.1,hh⟩,hz.2⟩)
      (fun z hz hh => hVzero ⟨⟨hz.1,hh⟩,hz.2⟩) huniform'
  · exact Wiener.Necessity.finite_potential_identifies_continuation_through_top hn p.val hpRange L b T a hLpos hbt ha ψ hψc hψcompact hsLT hψb U hUc (fun z hz => (hred z hz).1)
  · exact Wiener.Necessity.finite_potential_identifies_continuation_through_top hn p.val hpRange L' b T a hL'pos hbt ha ψ hψc hψcompact hsL'T hψb V hVc (fun z hz => (hred' z hz).1)
  · intro j z hz hlenz
    exact huzero j ⟨⟨hz.1,hlenz⟩,hz.2⟩
  · intro j z hz hlenz
    exact hvzero j ⟨⟨hz.1,hlenz⟩,hz.2⟩
  · intro j t ht
    funext x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx,indicator_of_mem (hsub hx)]
      exact huve j ⟨hx,ht⟩
    · rw [indicator_of_notMem hx]
      by_cases hx' : x ∈ D'
      · rw [indicator_of_mem hx']
        have hcx : c₀ < PParabolic.spatialLength x := hcL.trans_le (le_of_not_gt hx)
        have hzE : (x,t) ∈ PParabolic.spaceTimeCylinder E' b T := ⟨⟨hx',hcx⟩,ht⟩
        exact (hvzero j hzE).symm
      · rw [indicator_of_notMem hx']
end Wiener.Necessity
