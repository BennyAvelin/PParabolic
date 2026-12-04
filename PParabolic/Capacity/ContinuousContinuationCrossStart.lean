/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.ContinuousCrossStart
import PParabolic.Obstacle.Penalty.ContinuousBallObstacle
import PParabolic.Obstacle.Penalty.ContinuationObstacle
import PParabolic.Supersolutions.Comparison.IntrinsicTransport
import PParabolic.Supersolutions.ConstantFutureExtension
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped Topology ENNReal
namespace Wiener.Capacity
open Wiener.Evolution.Penalty Wiener.Comparison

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


/-- A continuous compact obstacle has the same continuation potential when
the zero-data start is moved earlier than its support. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.continuous_obstacle_continuation_cross_start {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b₀ b c a : ℝ) (hR : 0 < R) (hbb : b₀ ≤ b) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψa : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
      PParabolic.balayage p R b₀ ψ z = PParabolic.balayage p R b ψ z := by
  intro z hz
  by_cases he : b₀ = b
  · subst b₀
    rfl
  · have hlt : b₀ < b := lt_of_le_of_ne hbb he
    let T := max c z.2 + 1
    have hcT : c < T := by dsimp [T]; linarith [le_max_left c z.2]
    have hzT : z.2 < T := by dsimp [T]; linarith [le_max_right c z.2]
    have hbT : b < T := hbc.trans hcT
    have hb₀c : b₀ < c := hlt.trans hbc
    have hb₀T : b₀ < T := hlt.trans hbT
    have hsT : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T := by
      intro y hy
      have hy' := hsψ hy
      exact ⟨hy'.1,hy'.2.1,hy'.2.2.trans hcT⟩
    have hs₀T : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b₀ T := by
      intro y hy
      have hy' := hsT hy
      exact ⟨hy'.1,hlt.trans hy'.2.1,hy'.2.2⟩
    have hzQ : z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T := ⟨hz.1,hz.2,hzT⟩
    have hzQ₀ : z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b₀ T :=
      ⟨hz.1,hlt.trans hz.2,hzT⟩
    have hfinite := PParabolic.Capacity.Internal.Capacity.continuous_obstacle_finite_cross_start hn p hp R b₀ b c T a
      hR hlt hbc hcT ha ψ hψ hcψ hsψ hψa z hzQ
    have hcont₀ := Wiener.Capacity.finite_reduction_eq_continuation hn p hp R b₀ T a hR hb₀T ha ψ hψ hcψ hs₀T hψa z hzQ₀
    have hcont := Wiener.Capacity.finite_reduction_eq_continuation hn p hp R b T a hR hbT ha ψ hψ hcψ hsT hψa z hzQ
    obtain ⟨U₀,_hc₀,_hb₀,_hae₀,hred₀,_⟩ :=
      PParabolic.Capacity.Internal.Evolution.Penalty.continuous_penalty_e8_source_identification hn p hp R b₀ c a T hR hb₀c ha hb₀T hcT ψ hψ hcψ
        (by intro y hy; have h := hsψ hy; exact ⟨h.1,hlt.trans h.2.1,h.2.2⟩) hψa
    obtain ⟨U,_hc,_hb,_hae,hred,_⟩ :=
      PParabolic.Capacity.Internal.Evolution.Penalty.continuous_penalty_e8_source_identification hn p hp R b c a T hR hbc ha hbT hcT ψ hψ hcψ hsψ hψa
    change PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Analysis.Comparison.continuationCylinder R b₀)
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b₀) ψ) z =
      PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Analysis.Comparison.continuationCylinder R b)
        (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ) z
    calc
      _ = PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b₀ T)
            (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b₀ T) ψ) z := hcont₀.2.symm
      _ = PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b₀ T) ψ z :=
        (hred₀ z hzQ₀).2.trans (hred₀ z hzQ₀).1.symm
      _ = PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ψ z := hfinite
      _ = PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
            (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ψ) z :=
        (hred z hzQ).1.trans (hred z hzQ).2.symm
      _ = _ := hcont.2

end Wiener.Capacity
