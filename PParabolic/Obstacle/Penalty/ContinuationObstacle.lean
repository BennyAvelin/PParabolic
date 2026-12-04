/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.CanonicalRepresentativePrelude
public import PParabolic.Supersolutions.LocalRestriction
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
import PParabolic.Obstacle.Penalty.ContinuousBallObstacle
import PParabolic.Obstacle.Penalty.RadialBoundaryCap
import PParabolic.Supersolutions.Classes
import PParabolic.Obstacle.Penalty.SmoothTranslations
import PParabolic.Obstacle.Penalty.SpatialTranslation
import PParabolic.Elliptic.EllipticBoundaryCaps
import PParabolic.Obstacle.Penalty.LiteralPenaltySource
import PParabolic.Obstacle.Penalty.ZeroObstacle
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.Equation.Weak.Basic.DownwardJump
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import PParabolic.Supersolutions.Properties
import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Supersolutions.Comparison.IntrinsicTransport
public import PParabolic.Obstacle.Reduction.BoundedReduction
public import PParabolic.Analysis.Series.AdmissibleIncrementChoice
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff

namespace Wiener.Comparison

open Wiener.Evolution

/-- Restrict a superparabolic function to an open subset. -/
private theorem superparabolic_restrict_open {n : ℕ} (p : PParabolic.Exponent)
    (U V : Set (PParabolic.Space n × ℝ)) (hV : IsOpen V) (hVU : V ⊆ U)
    (v : PParabolic.Space n × ℝ → EReal) (hv : PParabolic.IsSuperparabolic p U v) :
    PParabolic.IsSuperparabolic p V v := by
  refine ⟨hv.1.mono hVU, fun z hz => hv.2.1 z (hVU hz), ?_, ?_⟩
  · intro z hz
    apply mem_closure_iff_nhds.mpr
    intro S hS
    have hSV : S ∩ V ∈ 𝓝 z := inter_mem hS (hV.mem_nhds hz)
    obtain ⟨y, hySV, hy⟩ := (mem_closure_iff_nhds.mp (hv.2.2.1 (hVU hz))) (S ∩ V) hSV
    exact ⟨y, hySV.1, hySV.2, hy.2⟩
  · intro a d s t had hst hbox h hc hp hb z hz
    exact hv.2.2.2 a d s t had hst (hbox.trans hVU) h hc hp hb z hz

/-- A continuous-valued least superparabolic majorant is both reductions. -/
private theorem reduction_eq_of_superparabolic_minimality {n : ℕ} (p : PParabolic.Exponent)
    (Ω : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω) (ψ u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p Ω (fun z => (u z : EReal)))
    (hbound : ∀ z ∈ Ω, 0 ≤ u z ∧ ψ z ≤ u z)
    (hmin : ∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ, ∀ z ∈ Ω, (u z : EReal) ≤ v z) :
    ∀ z ∈ Ω, PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ z = (u z : EReal) ∧
      PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ) z = (u z : EReal) := by
  have hself : (fun z => (u z : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ := by
    refine ⟨hu, ?_⟩
    intro z hz
    refine ⟨?_, EReal.coe_le_coe_iff.mpr (hbound z hz).2⟩
    simpa only [EReal.coe_zero] using EReal.coe_le_coe_iff.mpr (hbound z hz).1
  have hred (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ z = (u z : EReal) := by
    apply le_antisymm
    · change (⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ, v.val z) ≤ (u z : EReal)
      exact iInf_le_of_le (⟨fun y => (u y : EReal), hself⟩ : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ) le_rfl
    · change (u z : EReal) ≤ ⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ, v.val z
      exact le_iInf fun v => hmin v.val v.property z hz
  intro z hz
  have hreg := PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope Ω hΩ (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ)
  have hlower := hreg.2.2 (fun y => (u y : EReal)) hu.1
    (fun y hy => (hred y hy).symm.le) z hz
  have hupper := hreg.2.1 z hz
  rw [hred z hz] at hupper
  exact ⟨hred z hz, le_antisymm hupper hlower⟩

/-- Time translation preserves the literal superparabolic carrier. -/
private theorem continuation_superparabolic_time_shift {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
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

/-- Pointwise minimality identifies finite potentials on overlapping
horizons after the entire obstacle support. -/
private theorem finite_obstacle_overlap {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b S T a : ℝ) (ha : 0 ≤ a) (hbS : b < S) (hST : S < T)
    (ψ U V : PParabolic.Space n × ℝ → ℝ)
    (hψs : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S)
    (hUcont : ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Icc b S))
    (hVcont : ContinuousOn V (closure (PParabolic.euclideanBall R) ×ˢ Icc b T))
    (hUrange : ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S,
      0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z)
    (hVrange : ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
      0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z)
    (hUsuper : PParabolic.IsSuperparabolic p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S)
      (fun z => (U z : EReal)))
    (hVsuper : PParabolic.IsSuperparabolic p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (fun z => (V z : EReal)))
    (hUmin : ∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S) ψ,
      ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S, (U z : EReal) ≤ v z)
    (hVmin : ∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ψ,
      ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T, (V z : EReal) ≤ v z) :
    ∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b S, U z = V z := by
  let Qs : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S
  let Qt : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  let Θ : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioo (b - S) (T - S)
  let v : PParabolic.Space n × ℝ → EReal := fun z => -((U (z.1, S + z.2)) : EReal)
  have hQsOpen : IsOpen Qs := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hΘOpen : IsOpen Θ := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hΘbounded : Bornology.IsBounded Θ :=
    (PParabolic.Analysis.isBounded_euclideanBall R).prod (Metric.isBounded_Ioo _ _)
  have hQsQt : Qs ⊆ Qt := by
    intro z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.trans hST⟩
  have hpre : ((fun z : PParabolic.Space n × ℝ => (z.1, S + z.2)) ⁻¹' Qs) =
      PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ := by
    ext z
    simp only [mem_preimage, Qs, Θ, PParabolic.spaceTimeCylinder, PParabolic.Supersolutions.Internal.Comparison.negativeTimePart,
      mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ioo]
    constructor
    · rintro ⟨hx, hb, hs⟩
      exact ⟨⟨hx, by linarith only [hb], by linarith only [hs, hST]⟩,
        by linarith only [hs]⟩
    · rintro ⟨⟨hx, hb, _ht⟩, hs⟩
      exact ⟨hx, by linarith only [hb], by linarith only [hs]⟩
  have hshift := (continuation_superparabolic_time_shift hn p hp Qs hQsOpen S
    (fun z => (U z : EReal))).1 hUsuper
  rw [hpre] at hshift
  have hv : PParabolic.IsSubparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) v := by
    change PParabolic.IsSuperparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) (fun z => -v z)
    simpa only [v, neg_neg] using hshift
  have hbnd : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, ((-a : ℝ) : EReal) ≤ v z ∧ v z ≤ (0 : EReal) := by
    intro z hz
    have hzQs : (z.1, S + z.2) ∈ Qs := by
      have hzpre : z ∈ ((fun z : PParabolic.Space n × ℝ => (z.1, S + z.2)) ⁻¹' Qs) := by
        rw [hpre]
        exact hz
      exact hzpre
    have hu := hUrange (z.1, S + z.2) hzQs
    constructor
    · simpa only [v, EReal.coe_neg] using EReal.coe_le_coe_iff.mpr (neg_le_neg hu.2.1)
    · simpa only [v, EReal.coe_neg, EReal.coe_zero] using EReal.coe_le_coe_iff.mpr (neg_nonpos.mpr hu.1)
  have hext := PParabolic.Supersolutions.Internal.Comparison.constant_future_extension_joining_and_boundary p Θ hΘOpen hΘbounded v (-a) 0 hv hbnd
  let w : PParabolic.Space n × ℝ → EReal := fun z => -PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v (-a) z
  have hw : PParabolic.IsSuperparabolic p Θ w := hext.2.2.1
  let W : PParabolic.Space n × ℝ → EReal := fun z => w (z.1, -S + z.2)
  have hpreT : ((fun z : PParabolic.Space n × ℝ => (z.1, -S + z.2)) ⁻¹' Θ) = Qt := by
    ext z
    simp only [mem_preimage, Θ, Qt, PParabolic.spaceTimeCylinder, mem_prod, mem_Ioo]
    constructor
    · rintro ⟨hx, hb, ht⟩
      exact ⟨hx, by linarith only [hb], by linarith only [ht]⟩
    · rintro ⟨hx, hb, ht⟩
      exact ⟨hx, by linarith only [hb], by linarith only [ht]⟩
  have hW := (continuation_superparabolic_time_shift hn p hp Θ hΘOpen (-S) w).1 hw
  rw [hpreT] at hW
  have hWvalue (z : PParabolic.Space n × ℝ) (hz : z ∈ Qs) : W z = (U z : EReal) := by
    have ht : -S + z.2 < 0 := by linarith only [hz.2.2]
    have htime : S + (-S + z.2) = z.2 := by ring
    simp only [W, w, PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension, if_pos ht, v, neg_neg, htime, Prod.eta]
  have hWmajor : W ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Qt ψ := by
    refine ⟨hW, ?_⟩
    intro z hz
    have hzΘ : (z.1, -S + z.2) ∈ Θ := by
      have hzpre : z ∈ ((fun z : PParabolic.Space n × ℝ => (z.1, -S + z.2)) ⁻¹' Θ) := by
        rw [hpreT]
        exact hz
      exact hzpre
    have hm : max (-a) (0 : ℝ) = 0 := max_eq_right (neg_nonpos.mpr ha)
    have hupper := (hext.2.2.2.1 (z.1, -S + z.2) hzΘ).2
    rw [hm] at hupper
    have hnonneg : 0 ≤ W z := by
      have h := EReal.neg_le_neg_iff.mpr hupper
      simpa only [W, w, EReal.coe_zero, neg_zero] using h
    refine ⟨hnonneg, ?_⟩
    by_cases hzS : z.2 < S
    · have hzQs : z ∈ Qs := ⟨hz.1, hz.2.1, hzS⟩
      rw [hWvalue z hzQs]
      exact EReal.coe_le_coe_iff.mpr (hUrange z hzQs).2.2
    · have hnot : z ∉ tsupport ψ := fun h => hzS (hψs h).2.2
      have hzero : ψ z = 0 := image_eq_zero_of_notMem_tsupport hnot
      rw [hzero]
      simpa only [EReal.coe_zero] using hnonneg
  have hVshort : PParabolic.IsSuperparabolic p Qs (fun z => (V z : EReal)) := by
    refine ⟨hVsuper.1.mono hQsQt, fun z hz => hVsuper.2.1 z (hQsQt hz), ?_, ?_⟩
    · intro z hz
      exact subset_closure ⟨hz, EReal.coe_ne_top _⟩
    · intro x y s t hxy hst hbox h hh hp' hb z hz
      exact hVsuper.2.2.2 x y s t hxy hst (hbox.trans hQsQt) h hh hp' hb z hz
  have hVmajor : (fun z => (V z : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Qs ψ := by
    refine ⟨hVshort, ?_⟩
    intro z hz
    have hvz := hVrange z (hQsQt hz)
    refine ⟨?_, EReal.coe_le_coe_iff.mpr hvz.2.2⟩
    simpa only [EReal.coe_zero] using EReal.coe_le_coe_iff.mpr hvz.1
  have hinner : EqOn U V Qs := by
    intro z hz
    have hleft : (U z : EReal) ≤ (V z : EReal) := hUmin _ hVmajor z hz
    have hright : (V z : EReal) ≤ (U z : EReal) := by
      have h := hVmin W hWmajor z (hQsQt hz)
      rwa [hWvalue z hz] at h
    exact le_antisymm (EReal.coe_le_coe_iff.mp hleft) (EReal.coe_le_coe_iff.mp hright)
  have hclosure : closure Qs = closure (PParabolic.euclideanBall R) ×ˢ Icc b S := by
    dsimp only [Qs, PParabolic.spaceTimeCylinder]
    rw [closure_prod_eq, closure_Ioo hbS.ne]
  have hVshort : ContinuousOn V (closure (PParabolic.euclideanBall R) ×ˢ Icc b S) :=
    hVcont.mono (fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hST.le⟩)
  exact hinner.of_subset_closure hUcont hVshort
    (by rw [← hclosure]; exact subset_closure) (by rw [← hclosure])

/-- Compatible finite closed-cylinder representatives glue continuously on
the closed continuation cylinder. -/
private theorem compatible_finite_continuous_glue {n : ℕ} (D : Set (PParabolic.Space n))
    (b c : ℝ) (U : (T : ℝ) → c ≤ T → PParabolic.Space n × ℝ → ℝ)
    (hcont : ∀ T hT, ContinuousOn (U T hT) (closure D ×ˢ Icc b T))
    (hcompat : ∀ S T (hS : c ≤ S) (hT : c ≤ T), S ≤ T →
      EqOn (U S hS) (U T hT) (closure D ×ˢ Icc b S)) :
    ∃ u : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn u (closure D ×ˢ Ici b) ∧
      ∀ T (hT : c ≤ T), EqOn u (U T hT) (closure D ×ˢ Icc b T) := by
  let H : PParabolic.Space n × ℝ → ℝ := fun z => max c z.2 + 1
  have hH (z : PParabolic.Space n × ℝ) : c ≤ H z := by
    dsimp only [H]
    linarith only [le_max_left c z.2]
  have hHt (z : PParabolic.Space n × ℝ) : z.2 < H z := by
    dsimp only [H]
    linarith only [le_max_right c z.2]
  let u : PParabolic.Space n × ℝ → ℝ := fun z => U (H z) (hH z) z
  have hvalue (T : ℝ) (hT : c ≤ T) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ closure D ×ˢ Icc b T) : u z = U T hT z := by
    by_cases hTH : T ≤ H z
    · exact (hcompat T (H z) hT (hH z) hTH hz).symm
    · have hHT : H z ≤ T := le_of_not_ge hTH
      have hzH : z ∈ closure D ×ˢ Icc b (H z) := ⟨hz.1, hz.2.1, (hHt z).le⟩
      exact hcompat (H z) T (hH z) hT hHT hzH
  refine ⟨u, ?_, ?_⟩
  · intro z hz
    let T := H z
    have hzT : z ∈ closure D ×ˢ Icc b T := ⟨hz.1, hz.2, (hHt z).le⟩
    have hnear : closure D ×ˢ Icc b T ∈ 𝓝[closure D ×ˢ Ici b] z := by
      have hlt : ∀ᶠ y : PParabolic.Space n × ℝ in 𝓝 z, y.2 < T :=
        (isOpen_lt continuous_snd continuous_const).mem_nhds (hHt z)
      filter_upwards [self_mem_nhdsWithin, hlt.filter_mono nhdsWithin_le_nhds] with y hy hyt
      exact ⟨hy.1, hy.2, hyt.le⟩
    have hc := ((hcont T (hH z)) z hzT).mono_of_mem_nhdsWithin hnear
    have heq : u =ᶠ[𝓝[closure D ×ˢ Ici b] z] U T (hH z) := by
      filter_upwards [hnear] with y hy
      exact hvalue T (hH z) y hy
    exact hc.congr_of_eventuallyEq heq (hvalue T (hH z) z hzT)
  · intro T hT z hz
    exact hvalue T hT z hz

/-- Finite superparabolic minimality passes to the continuation cylinder,
including both pointwise reduction identities. -/
private theorem continuation_superparabolic_reduction_glue {n : ℕ} (p : PParabolic.Exponent)
    (R b c : ℝ) (ψ u : PParabolic.Space n × ℝ → ℝ)
    (U : (T : ℝ) → c ≤ T → PParabolic.Space n × ℝ → ℝ)
    (hucont : ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hagree : ∀ T hT, EqOn u (U T hT) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T))
    (hurange : ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u z ∧ ψ z ≤ u z)
    (hUsuper : ∀ T hT, PParabolic.IsSuperparabolic p
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) (fun z => (U T hT z : EReal)))
    (hUmin : ∀ T hT, ∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ψ,
      ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T, (U T hT z : EReal) ≤ v z) :
    PParabolic.IsSuperparabolic p (PParabolic.Analysis.Comparison.continuationCylinder R b) (fun z => (u z : EReal)) ∧
    (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ,
      ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, (u z : EReal) ≤ v z) ∧
    ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ z = (u z : EReal) ∧
      PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Analysis.Comparison.continuationCylinder R b)
        (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ) z = (u z : EReal) := by
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let Q : ℝ → Set (PParabolic.Space n × ℝ) := fun T => PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  have hΩopen : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hQopen (T : ℝ) : IsOpen (Q T) := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQΩ (T : ℝ) : Q T ⊆ Ω := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hQclosed (T : ℝ) : Q T ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T :=
    fun _ hz => ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have huSuper : PParabolic.IsSuperparabolic p Ω (fun z => (u z : EReal)) := by
    refine ⟨(continuous_coe_real_ereal.comp_continuousOn hucont).lowerSemicontinuousOn,
      ?_, ?_, ?_⟩
    · intro z _hz
      exact EReal.coe_ne_bot _
    · intro z hz
      exact subset_closure ⟨hz, EReal.coe_ne_top _⟩
    · intro lo hi s t hlohi hst hbox h hh hp hb z hz
      let T : ℝ := max c t + 1
      have hcT : c ≤ T := by dsimp only [T]; linarith only [le_max_left c t]
      have htT : t < T := by dsimp only [T]; linarith only [le_max_right c t]
      have hboxQ : closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) ⊆ Q T := by
        intro y hy
        have hyΩ := hbox hy
        have hyt : y.2 ≤ t := by
          rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hst] at hy
          exact hy.2.2
        exact ⟨hyΩ.1, hyΩ.2, hyt.trans_lt htT⟩
      have hbd : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t,
          (h y : EReal) ≤ (U T hcT y : EReal) := by
        intro y hy
        have hyQ := hboxQ (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box lo hi s t hst hy)
        have heq := hagree T hcT (hQclosed T hyQ)
        rw [← heq]
        exact hb y hy
      have hval := (hUsuper T hcT).2.2.2 lo hi s t hlohi hst hboxQ h hh hp hbd z hz
      have hzQ := hboxQ (subset_closure hz)
      have heq := hagree T hcT (hQclosed T hzQ)
      change (h z : EReal) ≤ (u z : EReal)
      rw [heq]
      exact hval
  have hglobal : ∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ, ∀ z ∈ Ω, (u z : EReal) ≤ v z := by
    intro v hv z hz
    let T : ℝ := max c z.2 + 1
    have hcT : c ≤ T := by dsimp only [T]; linarith only [le_max_left c z.2]
    have htT : z.2 < T := by dsimp only [T]; linarith only [le_max_right c z.2]
    have hzQ : z ∈ Q T := ⟨hz.1, hz.2, htT⟩
    have hvQ : v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (Q T) ψ :=
      ⟨superparabolic_restrict_open p Ω (Q T) (hQopen T) (hQΩ T) v hv.1,
        fun y hy => hv.2 y (hQΩ T hy)⟩
    have h := hUmin T hcT v hvQ z hzQ
    have heq := hagree T hcT (hQclosed T hzQ)
    rw [heq]
    exact h
  exact ⟨huSuper, hglobal,
    reduction_eq_of_superparabolic_minimality p Ω hΩopen ψ u huSuper hurange hglobal⟩

/-- Pointwise bounds, zero boundary values, and every finite zero-trace
witness pass through the compatible family. -/
private theorem continuation_finite_properties_glue {n : ℕ} (p : PParabolic.Exponent)
    (R b c a : ℝ) (hc : b < c) (ψ u : PParabolic.Space n × ℝ → ℝ)
    (U : (T : ℝ) → c ≤ T → PParabolic.Space n × ℝ → ℝ)
    (hagree : ∀ T hT, EqOn u (U T hT) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T))
    (hUrange : ∀ T hT, ∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T,
      0 ≤ U T hT z ∧ U T hT z ≤ a ∧ ψ z ≤ U T hT z)
    (hUbottom : ∀ T hT, ∀ x ∈ closure (PParabolic.euclideanBall R), U T hT (x, b) = 0)
    (hUlateral : ∀ T hT, ∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b T, U T hT (x, t) = 0)
    (hUtrace : ∀ T hT, ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
      MemLp w p.q (volume.restrict (Ioo b T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
          fun x => U T hT (x, t)) :
    (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u z ∧ u z ≤ a ∧ ψ z ≤ u z) ∧
    (∀ x ∈ closure (PParabolic.euclideanBall R), u (x, b) = 0) ∧
    (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Ici b, u (x, t) = 0) ∧
    (∀ T : ℝ, b < T →
      ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
        MemLp w p.q (volume.restrict (Ioo b T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
            fun x => u (x, t)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    let T := max c z.2 + 1
    have hcT : c ≤ T := by dsimp only [T]; linarith only [le_max_left c z.2]
    have hzT : z.2 ≤ T := by dsimp only [T]; linarith only [le_max_right c z.2]
    have hzC : z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T :=
      ⟨subset_closure hz.1, hz.2.le, hzT⟩
    rw [hagree T hcT hzC]
    exact hUrange T hcT z hzC
  · intro x hx
    rw [hagree c le_rfl ⟨hx, le_rfl, hc.le⟩]
    exact hUbottom c le_rfl x hx
  · intro x hx t ht
    let T := max c t + 1
    have hcT : c ≤ T := by dsimp only [T]; linarith only [le_max_left c t]
    have htT : t ≤ T := by dsimp only [T]; linarith only [le_max_right c t]
    have hbt : b ≤ t := ht
    have he : u (x, t) = U T hcT (x, t) :=
      hagree T hcT ⟨frontier_subset_closure hx, hbt, htT⟩
    rw [he]
    exact hUlateral T hcT x hx t ⟨hbt, htT⟩
  · intro T hbt
    let S := max c T + 1
    have hcS : c ≤ S := by dsimp only [S]; linarith only [le_max_left c T]
    have hTS : T < S := by dsimp only [S]; linarith only [le_max_right c T]
    obtain ⟨w, hw, heq⟩ := hUtrace S hcS
    have hsub : Ioo b T ⊆ Ioo b S := fun _ ht => ⟨ht.1, ht.2.trans hTS⟩
    have hμ : volume.restrict (Ioo b T) ≤ volume.restrict (Ioo b S) :=
      Measure.restrict_mono hsub le_rfl
    refine ⟨w, hw.mono_measure hμ, ?_⟩
    filter_upwards [heq.filter_mono (ae_mono hμ), ae_restrict_mem measurableSet_Ioo] with t ht htI
    filter_upwards [ht, ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet] with x hx hxD
    have he : u (x, t) = U S hcS (x, t) :=
      hagree S hcS ⟨subset_closure hxD, htI.1.le, (htI.2.trans hTS).le⟩
    exact hx.trans he.symm

/-- The compatible finite supersolutions supply one local Bochner carrier on
the entire continuation cylinder. -/
private theorem continuation_local_bochner_of_finite_family {n : ℕ} (p : PParabolic.Exponent)
    (R b c : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (U : (T : ℝ) → c ≤ T → PParabolic.Space n × ℝ → ℝ)
    (hucont : ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hagree : ∀ T hT, EqOn u (U T hT) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T))
    (hUsuper : ∀ T hT, PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) (U T hT)) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.Analysis.Comparison.continuationCylinder R b) u := by
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hΩopen : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  refine ⟨hucont.aestronglyMeasurable hΩopen.measurableSet, ?_⟩
  intro D hD s t hst hcompact hsub
  let T := max c t + 1
  have hcT : c ≤ T := by dsimp only [T]; linarith only [le_max_left c t]
  have htT : t < T := by dsimp only [T]; linarith only [le_max_right c t]
  have hcl : closure (PParabolic.spaceTimeCylinder D s t) = closure D ×ˢ Icc s t := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hst.ne]
  have hQT : closure (PParabolic.spaceTimeCylinder D s t) ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T := by
    intro z hz
    have hzΩ := hsub hz
    have hzt : z.2 ≤ t := by rw [hcl] at hz; exact hz.2.2
    exact ⟨hzΩ.1, hzΩ.2, hzt.trans_lt htT⟩
  obtain ⟨w, hw, he⟩ := (hUsuper T hcT).1.2 D hD s t hst hcompact hQT
  refine ⟨w, hw, ?_⟩
  filter_upwards [he, ae_restrict_mem measurableSet_Ioo] with τ hτ hτI
  filter_upwards [hτ, ae_restrict_mem hD.measurableSet] with x hx hxD
  have hzQT : (x, τ) ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T :=
    hQT (subset_closure ⟨hxD, hτI⟩)
  have heq : u (x, τ) = U T hcT (x, τ) :=
    hagree T hcT ⟨subset_closure hzQT.1, hzQT.2.1.le, hzQT.2.2.le⟩
  exact hx.trans heq.symm

/-- The local finite inequalities assemble into one weak supersolution with
one coherent gradient on the continuation cylinder. -/
private theorem continuation_weak_supersolution_glue {n : ℕ} (p : PParabolic.Exponent)
    (R b c : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (U : (T : ℝ) → c ≤ T → PParabolic.Space n × ℝ → ℝ)
    (hucont : ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hagree : ∀ T hT, EqOn u (U T hT) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T))
    (hUsuper : ∀ T hT, PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) (U T hT)) :
    PParabolic.IsWeakSupersolution p (PParabolic.Analysis.Comparison.continuationCylinder R b) u := by
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let Q : ℝ → Set (PParabolic.Space n × ℝ) := fun T => PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  have hΩopen : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hQopen (T : ℝ) : IsOpen (Q T) := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQΩ (T : ℝ) : Q T ⊆ Ω := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hQclosed (T : ℝ) : Q T ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T :=
    fun _ hz => ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hlocal := continuation_local_bochner_of_finite_family p R b c u U hucont hagree hUsuper
  obtain ⟨G, hGm, hGE, _hGint, _hGuniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hΩopen u hlocal
  refine ⟨hlocal, G, ⟨hGm, ?_⟩, ?_⟩
  · intro D hD s t hst hcompact hsub
    exact (hGE D hD s t hst hcompact hsub).1
  · intro φ hφ
    obtain ⟨M, hM⟩ := (φ.property.2.1.image continuous_snd).bddAbove
    let T := max c M + 1
    have hcT : c ≤ T := by dsimp only [T]; linarith only [le_max_left c M]
    have hMT : M < T := by dsimp only [T]; linarith only [le_max_right c M]
    have hφT : tsupport φ.val ⊆ Q T := by
      intro z hz
      have hzΩ := φ.property.2.2 hz
      have hzM : z.2 ≤ M := hM (mem_image_of_mem Prod.snd hz)
      exact ⟨hzΩ.1, hzΩ.2, hzM.trans_lt hMT⟩
    obtain ⟨GT, hGT, hsign⟩ := (hUsuper T hcT).2
    have hGcohT : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (Q T) (U T hcT) G := by
      refine ⟨hGm.mono_measure (Measure.restrict_mono (hQΩ T) le_rfl), ?_⟩
      intro D hD s t hst hcompact hsub
      have hE := (hGE D hD s t hst hcompact (hsub.trans (hQΩ T))).1
      apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hE) _ EventuallyEq.rfl)
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      filter_upwards [ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet] with z hz
      exact hagree T hcT (hQclosed T (hsub (subset_closure hz)))
    obtain ⟨H, _hHm, _hHE, _hHint, huniq⟩ :=
      PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p (hQopen T)
        (U T hcT) (hUsuper T hcT).1
    have hHG := (huniq G hGcohT.1 hGcohT.2).1
    have hHGT := (huniq GT hGT.1 hGT.2).1
    have hGGT : G =ᵐ[volume.restrict (Q T)] GT := hHG.symm.trans hHGT
    have hUeq : u =ᵐ[volume.restrict (Q T)] U T hcT := by
      filter_upwards [ae_restrict_mem (hQopen T).measurableSet] with z hz
      exact hagree T hcT (hQclosed T hz)
    let φT : PParabolic.Analysis.smoothTestSubmodule (Q T) :=
      ⟨φ.val, φ.property.1, φ.property.2.1, hφT⟩
    have hpair : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val =ᵐ[volume.restrict (Q T)]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U T hcT) GT φT.val := by
      filter_upwards [hUeq, hGGT] with z hu hG
      change PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z =
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U T hcT) GT φ.val z
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hu, hG]
    have htransport : (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
        ∫ z in Q T, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
        PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
          (fun h => hz (φ.property.2.2 h))),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
        PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
          (fun h => hz (hφT h)))]
    calc
      0 ≤ ∫ z in Q T, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U T hcT) GT φT.val z :=
        hsign φT hφ
      _ = ∫ z in Q T, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z :=
        (integral_congr_ae hpair).symm
      _ = ∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := htransport.symm

/-- Signed finite-cylinder equations assemble on any open subset of the
continuation cylinder when their restrictions agree with the glued value. -/
private theorem continuation_weak_solution_glue {n : ℕ} (p : PParabolic.Exponent)
    (R b c : ℝ) (V : Set (PParabolic.Space n × ℝ)) (hVopen : IsOpen V)
    (hVΩ : V ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b) (u : PParabolic.Space n × ℝ → ℝ)
    (U : (T : ℝ) → c ≤ T → PParabolic.Space n × ℝ → ℝ)
    (hagree : ∀ T hT, EqOn u (U T hT) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T))
    (huSuper : PParabolic.IsWeakSupersolution p (PParabolic.Analysis.Comparison.continuationCylinder R b) u)
    (hUsolution : ∀ T hT, PParabolic.IsWeakSolution p
      (V ∩ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) (U T hT)) :
    PParabolic.IsWeakSolution p V u := by
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let Q : ℝ → Set (PParabolic.Space n × ℝ) := fun T => PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  have hQopen (T : ℝ) : IsOpen (Q T) := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQclosed (T : ℝ) : Q T ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T :=
    fun _ hz => ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  obtain ⟨hlocal, G, hG, _hsign⟩ := huSuper
  refine ⟨⟨hlocal.1.mono_measure (Measure.restrict_mono hVΩ le_rfl), ?_⟩,
    G, ⟨hG.1.mono_measure (Measure.restrict_mono hVΩ le_rfl), ?_⟩, ?_⟩
  · intro D hD s t hst hcompact hsub
    exact hlocal.2 D hD s t hst hcompact (hsub.trans hVΩ)
  · intro D hD s t hst hcompact hsub
    exact hG.2 D hD s t hst hcompact (hsub.trans hVΩ)
  · intro φ
    obtain ⟨M, hM⟩ := (φ.property.2.1.image continuous_snd).bddAbove
    let T := max c M + 1
    have hcT : c ≤ T := by dsimp only [T]; linarith only [le_max_left c M]
    have hMT : M < T := by dsimp only [T]; linarith only [le_max_right c M]
    let W : Set (PParabolic.Space n × ℝ) := V ∩ Q T
    have hWopen : IsOpen W := hVopen.inter (hQopen T)
    have hWΩ : W ⊆ Ω := inter_subset_left.trans hVΩ
    have hφW : tsupport φ.val ⊆ W := by
      intro z hz
      have hzV := φ.property.2.2 hz
      have hzΩ := hVΩ hzV
      have hzM : z.2 ≤ M := hM (mem_image_of_mem Prod.snd hz)
      exact ⟨hzV, hzΩ.1, hzΩ.2, hzM.trans_lt hMT⟩
    obtain ⟨GT, hGT, heq⟩ := (hUsolution T hcT).2
    have hGcohW : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p W (U T hcT) G := by
      refine ⟨hG.1.mono_measure (Measure.restrict_mono hWΩ le_rfl), ?_⟩
      intro D hD s t hst hcompact hsub
      have hE := hG.2 D hD s t hst hcompact (hsub.trans hWΩ)
      apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hE) _ EventuallyEq.rfl)
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      filter_upwards [ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet] with z hz
      exact hagree T hcT (hQclosed T ((hsub (subset_closure hz)).2))
    obtain ⟨H, _hHm, _hHE, _hHint, huniq⟩ :=
      PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hWopen (U T hcT) (hUsolution T hcT).1
    have hHG := (huniq G hGcohW.1 hGcohW.2).1
    have hHGT := (huniq GT hGT.1 hGT.2).1
    have hGGT : G =ᵐ[volume.restrict W] GT := hHG.symm.trans hHGT
    have hUeq : u =ᵐ[volume.restrict W] U T hcT := by
      filter_upwards [ae_restrict_mem hWopen.measurableSet] with z hz
      exact hagree T hcT (hQclosed T hz.2)
    let φT : PParabolic.Analysis.smoothTestSubmodule W := ⟨φ.val, φ.property.1, φ.property.2.1, hφW⟩
    have hpair : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val =ᵐ[volume.restrict W]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U T hcT) GT φT.val := by
      filter_upwards [hUeq, hGGT] with z hu hGz
      change PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z =
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U T hcT) GT φ.val z
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hu, hGz]
    have htransport : (∫ z in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
        ∫ z in W, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
        PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
          (fun h => hz (φ.property.2.2 h))),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
        PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
          (fun h => hz (hφW h)))]
    calc
      (∫ z in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
          ∫ z in W, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := htransport
      _ = ∫ z in W, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U T hcT) GT φT.val z :=
        integral_congr_ae hpair
      _ = 0 := heq φT

/-- Both signed equations pass from the compatible finite potentials to the
literal noncontact and off-support domains. -/
private theorem continuation_noncontact_offsupport_glue {n : ℕ} (p : PParabolic.Exponent)
    (R b c : ℝ) (ψ u : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (U : (T : ℝ) → c ≤ T → PParabolic.Space n × ℝ → ℝ)
    (hucont : ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hagree : ∀ T hT, EqOn u (U T hT) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T))
    (huSuper : PParabolic.IsWeakSupersolution p (PParabolic.Analysis.Comparison.continuationCylinder R b) u)
    (hUcontact : ∀ T hT, PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ∩ {z | ψ z < U T hT z}) (U T hT))
    (hUoff : ∀ T hT, PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T \ tsupport ψ) (U T hT)) :
    PParabolic.IsWeakSolution p
      (PParabolic.Analysis.Comparison.continuationCylinder R b ∩ {z | ψ z < u z}) u ∧
    PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.continuationCylinder R b \ tsupport ψ) u := by
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let Q : ℝ → Set (PParabolic.Space n × ℝ) := fun T => PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  let V : Set (PParabolic.Space n × ℝ) := Ω ∩ {z | ψ z < u z}
  let W : Set (PParabolic.Space n × ℝ) := Ω \ tsupport ψ
  have hΩopen : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hQΩ (T : ℝ) : Q T ⊆ Ω := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hQclosed (T : ℝ) : Q T ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T :=
    fun _ hz => ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hVopen : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have huAt : ContinuousAt u z := (hucont z hz.1).continuousAt (hΩopen.mem_nhds hz.1)
    have hpair : ContinuousAt (fun y : PParabolic.Space n × ℝ => (ψ y, u y)) z :=
      hψ.continuousAt.prodMk huAt
    have hlt : {y : PParabolic.Space n × ℝ | ψ y < u y} ∈ 𝓝 z :=
      hpair.preimage_mem_nhds ((isOpen_lt continuous_fst continuous_snd).mem_nhds hz.2)
    exact inter_mem (hΩopen.mem_nhds hz.1) hlt
  have hWopen : IsOpen W := hΩopen.sdiff (isClosed_tsupport ψ)
  have hVfinite : ∀ T hT, PParabolic.IsWeakSolution p (V ∩ Q T) (U T hT) := by
    intro T hT
    have hsets : V ∩ Q T = Q T ∩ {z | ψ z < U T hT z} := by
      ext z
      constructor
      · rintro ⟨⟨_hzΩ, hlt⟩, hzQ⟩
        refine ⟨hzQ, ?_⟩
        change ψ z < U T hT z
        change ψ z < u z at hlt
        rw [← hagree T hT (hQclosed T hzQ)]
        exact hlt
      · rintro ⟨hzQ, hlt⟩
        refine ⟨⟨hQΩ T hzQ, ?_⟩, hzQ⟩
        change ψ z < u z
        change ψ z < U T hT z at hlt
        rw [hagree T hT (hQclosed T hzQ)]
        exact hlt
    rw [hsets]
    exact hUcontact T hT
  have hWfinite : ∀ T hT, PParabolic.IsWeakSolution p (W ∩ Q T) (U T hT) := by
    intro T hT
    have hsets : W ∩ Q T = Q T \ tsupport ψ := by
      ext z
      constructor
      · rintro ⟨⟨_hzΩ, hzψ⟩, hzQ⟩
        exact ⟨hzQ, hzψ⟩
      · rintro ⟨hzQ, hzψ⟩
        exact ⟨⟨hQΩ T hzQ, hzψ⟩, hzQ⟩
    rw [hsets]
    exact hUoff T hT
  exact ⟨continuation_weak_solution_glue p R b c V hVopen inter_subset_left u U hagree huSuper hVfinite,
    continuation_weak_solution_glue p R b c W hWopen sdiff_subset u U hagree huSuper hWfinite⟩

/-- A compact obstacle on the continuation cylinder is supported inside
one finite cylinder, without changing the obstacle. -/
private theorem continuation_obstacle_finite_support {n : ℕ} (R b : ℝ)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b) :
    ∃ T : ℝ, b < T ∧
      tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T := by
  classical
  by_cases hne : (tsupport ψ).Nonempty
  · let g : PParabolic.Space n × ℝ → ℝ := fun z => -z.2
    have hg : Continuous g := continuous_neg.comp continuous_snd
    obtain ⟨z, _hz, hmin⟩ := hcψ.exists_isMinOn hne hg.continuousOn
    have hbound (y : PParabolic.Space n × ℝ) (hy : y ∈ tsupport ψ) : y.2 ≤ z.2 := by
      have h := hmin hy
      change -z.2 ≤ -y.2 at h
      linarith only [h]
    let T : ℝ := max b z.2 + 1
    refine ⟨T, ?_, ?_⟩
    · dsimp only [T]
      linarith only [le_max_left b z.2]
    · intro y hy
      have hyΩ : y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b := hsψ hy
      change y.1 ∈ PParabolic.euclideanBall R ∧ b < y.2 at hyΩ
      change y.1 ∈ PParabolic.euclideanBall R ∧ b < y.2 ∧ y.2 < T
      refine ⟨hyΩ.1, hyΩ.2, ?_⟩
      dsimp only [T]
      linarith only [hbound y hy, le_max_right b z.2]
  · refine ⟨b + 1, by linarith, ?_⟩
    intro y hy
    exact (hne ⟨y, hy⟩).elim

/-- The same finite horizon also supplies an obstacle-free initial strip. -/
private theorem continuation_obstacle_initial_support_strip {n : ℕ} (R b : ℝ)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b) :
    ∃ T δ : ℝ, b < T ∧ 0 < δ ∧ b + 2 * δ < T ∧
      tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ∧
      ∀ x, ∀ t ∈ Icc b (b + 2 * δ), ψ (x, t) = 0 := by
  obtain ⟨T, hT, hsT⟩ := continuation_obstacle_finite_support R b ψ hcψ hsψ
  obtain ⟨δ, hδ, hδT, hzero⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.compact_obstacle_initial_zero_strip (PParabolic.euclideanBall R)
      b T hT ψ hcψ hsT
  exact ⟨T, δ, hT, hδ, hδT, hsT, hzero⟩

/-- Every later horizon contains the same compact original obstacle. -/
private theorem continuation_obstacle_support_on_later_horizons {n : ℕ} (R b : ℝ)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b) :
    ∃ c : ℝ, b < c ∧ ∀ T : ℝ, c ≤ T →
      tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T := by
  obtain ⟨c, hc, hsc⟩ := continuation_obstacle_finite_support R b ψ hcψ hsψ
  refine ⟨c, hc, ?_⟩
  intro T hcT z hz
  have h := hsc hz
  change z.1 ∈ PParabolic.euclideanBall R ∧ b < z.2 ∧ z.2 < c at h
  change z.1 ∈ PParabolic.euclideanBall R ∧ b < z.2 ∧ z.2 < T
  exact ⟨h.1, h.2.1, h.2.2.trans_le hcT⟩

/-- One smaller spatial ball contains the original obstacle on every
sufficiently large horizon. -/
private theorem continuation_obstacle_inner_support_on_later_horizons {n : ℕ}
    (R b : ℝ) (hR : 0 < R) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b) :
    ∃ r c : ℝ, 0 < r ∧ r < R ∧ b < c ∧
      ∀ T : ℝ, c ≤ T → tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T := by
  obtain ⟨c, hc, hsc⟩ := continuation_obstacle_finite_support R b ψ hcψ hsψ
  obtain ⟨r, hr, hrR, hsr⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.continuous_obstacle_inner_support_radius R b c hR ψ hcψ hsc
  refine ⟨r, c + 1, hr, hrR, by linarith only [hc], ?_⟩
  intro T hcT z hz
  obtain ⟨hx, ht⟩ := hsr hz
  exact ⟨hx, ht.1, ht.2.trans_le hcT⟩

/-- The stationary radial cap has its actual finite-cylinder energy and
physical gradient on every finite time interval. -/
private theorem continuation_boundary_cap_has_energy {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (a r R : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (b T : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn (n := n) p (PParabolic.euclideanBall R) b T
      (fun z => PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R z.1)
      (fun z => PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapGradient p a r R z.1) := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let F : PParabolic.Space n → ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R
  let G : PParabolic.Space n → PParabolic.HilbertVec n := PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapGradient p a r R
  have hprops := PParabolic.Obstacle.Internal.Evolution.Penalty.boundary_cap_explicit_properties hn p a r R ha hr hrR
  obtain ⟨_, _, _, _, _, _, _, _, hgrad, hMF, hMG, _, _, _, _, _, _, _⟩ := hprops
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall R).measure_lt_top.ne
  have hFq : MemLp F p.q (volume.restrict D) := hMF.mono_exponent le_top
  have hGq : MemLp G p.q (volume.restrict D) := hMG.mono_exponent le_top
  have hgradNeg : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => -F x) (fun x i => (-G x) i) := by
    simpa only [Pi.smul_apply, smul_eq_mul, neg_one_mul, PiLp.neg_apply] using
      PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1 : ℝ) hgrad
  have hE := PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy_interval p D (PParabolic.Analysis.isOpen_euclideanBall R)
    (PParabolic.Analysis.isBounded_euclideanBall R) (fun x => -F x) (fun x => -G x)
    hFq.neg hGq.neg hgradNeg 0 0 b T
  simpa only [zero_sub, neg_neg, zero_mul, add_zero, F, G, D] using hE

/-- The same cap is a weak supersolution on every finite horizon. -/
private theorem continuation_boundary_cap_weak_supersolution {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (a r R : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (b T : ℝ) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    PParabolic.IsWeakSupersolution p
      (PParabolic.euclideanBall (n := n) R ×ˢ Ioo b T)
      (fun z => PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R z.1) := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  obtain ⟨u, huzero, hu⟩ := PParabolic.Obstacle.Internal.Evolution.zero_obstacle_penalty_solution n hn p D
    (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) b T hbt hp 1
  have huLit : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
      (fun (_ : PParabolic.Space n) (_ : PParabolic.FunctionSpaces.Evolution.Time b T) s => (1 : ℝ) * max (0 - s) 0) u := by
    obtain ⟨hinit, z, d, hw⟩ := hu
    refine ⟨hinit, z, d, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, ?_⟩
    filter_upwards [hw.2.2.2.2] with t ht
    intro v
    have hu0 : PParabolic.FunctionSpaces.Evolution.HPath.interior u t = (0 : PParabolic.FunctionSpaces.ValueLp D) := by
      change u ⟨t.val, t.property.1.le, t.property.2.le⟩ = 0
      exact huzero _
    have hu0ae : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, PParabolic.FunctionSpaces.Evolution.HPath.interior u t x = 0 := by
      rw [hu0]
      exact Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
    have he : (fun x => (1 : ℝ) * max (0 - PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) 0 *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => (1 : ℝ) * max (0 - max (PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) 0) 0 *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x) := by
      filter_upwards [hu0ae] with x hx
      rw [hx]
      simp only [sub_self, max_self]
    rw [integral_congr_ae he]
    exact ht v
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) := contDiff_const
  have hcψ : HasCompactSupport (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) := by
    refine HasCompactSupport.intro isCompact_empty ?_
    intro z _hz
    rfl
  have hsψ : tsupport (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) ⊆
      PParabolic.euclideanBall r ×ˢ Ioo b T := by
    change tsupport (0 : PParabolic.Space n × ℝ → ℝ) ⊆ _
    simp only [tsupport_zero, empty_subset]
  have hbψ : ∀ z : PParabolic.Space n × ℝ, 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ a :=
    fun _ => ⟨le_rfl, ha⟩
  have huLit' : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
      (fun x t s => ((1 : ℕ) : ℝ) * max ((fun _ : PParabolic.Space n × ℝ => (0 : ℝ))
        (x, t.val) - s) 0) u := by
    simpa only [Nat.cast_one] using huLit
  have hcap := PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_cap_reaction_and_comparison
    hn p a r R b T ha hr hrR hbt hp (fun _ => 0) hψ hcψ hsψ hbψ 1 (by norm_num) u huLit'
  exact (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hcap.2.1))

/-- The zero-to-ceiling time step is an energy supersolution; its upward
jump is retained in the weak distributional inequality. -/
private theorem continuation_zero_then_ceiling_supersolution {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b T : ℝ) (hbt : b < T) (s a : ℝ) (ha : 0 ≤ a) :
    let v : PParabolic.Space n × ℝ → ℝ := fun z => -PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep s 0 (-a) z
    PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) v ∧
    (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G) ∧
    (∀ z, z.2 ≤ s → v z = 0) ∧ (∀ z, s < z.2 → v z = a) := by
  let v : PParabolic.Space n × ℝ → ℝ := fun z => -PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep s 0 (-a) z
  have hsub := PParabolic.Equation.Internal.LocalEnergy.Weak.isLocalWeakSubsolution_downwardStep p ho hbt
    s 0 (-a) (neg_nonpos.mpr ha)
  have hsup : PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder D b T) v := by
    apply (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p (PParabolic.spaceTimeCylinder D b T) v).2
    simpa only [v, neg_neg] using (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.toOpenDomain (h := hsub))
  have hlocal := PParabolic.Equation.Internal.LocalEnergy.Weak.hasLocalEnergy_downwardStep p
    (Set.univ : Set (PParabolic.Space n)) (b - 1) (T + 1) s 0 (-a)
  have hE := hlocal.localEnergy D ho hb.isCompact_closure (subset_univ (closure D)) b T
    (by linarith) hbt (by linarith)
  have hEneg : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v (fun _ => 0) := by
    simpa only [v, neg_zero] using (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := hE))
  refine ⟨hsup, ⟨fun _ => 0, hEneg⟩, ?_, ?_⟩
  · intro z hz
    change -PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep s 0 (-a) z = 0
    unfold PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep
    rw [indicator_of_mem (show z.2 ∈ Iic s from hz)]
    simp only [zero_sub, neg_neg, neg_add_cancel, neg_zero]
  · intro z hz
    change -PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep s 0 (-a) z = a
    unfold PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep
    rw [indicator_of_notMem (show z.2 ∉ Iic s from not_le_of_gt hz)]
    simp only [add_zero, neg_neg]

/-- The finite energy-minimality clause compares a continuous potential with
the stationary cap pointwise. -/
private theorem finite_obstacle_le_boundary_cap {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (a r R b T : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ U : PParabolic.Space n × ℝ → ℝ)
    (hcont : ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Icc b T))
    (hdom : ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
      ψ z ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R z.1)
    (hmin : ∀ v : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsWeakSupersolution p
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) v →
      (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
        0 ≤ v z ∧ ψ z ≤ v z) →
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T v G) →
      ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T), U z ≤ v z) :
    ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
      U z ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R z.1 := by
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  let F : PParabolic.Space n → ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hprops := PParabolic.Obstacle.Internal.Evolution.Penalty.boundary_cap_explicit_properties hn p a r R ha hr hrR
  obtain ⟨hFcont, _, _, _, _, _, _, _, _, _, _, _, _, hrange, _, _, _, _⟩ := hprops
  have hsuper : PParabolic.IsWeakSupersolution p Q (fun z => F z.1) :=
    continuation_boundary_cap_weak_supersolution hn p a r R ha hr hrR b T hbt hp
  have henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T
      (fun z => F z.1) (fun z => PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapGradient p a r R z.1) :=
    continuation_boundary_cap_has_energy hn p a r R ha hr hrR b T
  have hmajorant : ∀ᵐ z ∂volume.restrict Q, 0 ≤ F z.1 ∧ ψ z ≤ F z.1 := by
    filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
    have hx : PParabolic.spatialLength z.1 < R := hz.1
    exact ⟨(hrange z.1 hx.le).1, hdom z hz⟩
  have horder := hmin (fun z => F z.1) hsuper hmajorant ⟨_, henergy⟩
  have hUC : ContinuousOn U Q := hcont.mono (fun z hz =>
    ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)
  have hFC : ContinuousOn (fun z : PParabolic.Space n × ℝ => F z.1) Q :=
    hFcont.comp continuous_fst.continuousOn (fun z hz => (show PParabolic.spatialLength z.1 < R from hz.1).le)
  have hpair : ContinuousOn (fun z : PParabolic.Space n × ℝ => (U z - F z.1, (0 : ℝ))) Q :=
    (hUC.sub hFC).prodMk continuousOn_const
  have hPC : ContinuousOn (fun z => max (U z - F z.1) 0) Q :=
    continuous_max.continuousOn.comp hpair (by intro _z _hz; exact Set.mem_univ _)
  have hPzero : (fun z => max (U z - F z.1) 0) =ᵐ[volume.restrict Q] (fun _ => 0) := by
    filter_upwards [horder] with z hz
    exact max_eq_right (sub_nonpos.mpr hz)
  intro z hz
  have hzero := Measure.eqOn_open_of_ae_eq hPzero hQopen hPC continuousOn_const hz
  exact sub_nonpos.mp ((le_max_left (U z - F z.1) 0).trans hzero.le)

/-- A single radial cap majorizes the original obstacle and tends to zero
uniformly at the lateral boundary. -/
private theorem continuation_obstacle_common_boundary_cap {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (R b a : ℝ) (hR : 0 < R) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    ∃ r c : ℝ, 0 < r ∧ r < R ∧ b < c ∧
      (∀ T : ℝ, c ≤ T → tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
        ψ z ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R z.1) ∧
      (∀ x : PParabolic.Space n, x ∈ PParabolic.euclideanBall R →
        0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x ∧
          PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x ≤ a) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x : PParabolic.Space n, x ∈ PParabolic.euclideanBall R → R - δ < PParabolic.spatialLength x →
          |PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x| < ε) ∧
      (∀ T : ℝ, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn (n := n) p (PParabolic.euclideanBall R) b T
        (fun z => PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R z.1)
        (fun z => PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapGradient p a r R z.1)) := by
  obtain ⟨r, c, hr, hrR, hc, hs⟩ :=
    continuation_obstacle_inner_support_on_later_horizons R b hR ψ hcψ hsψ
  have hprops := PParabolic.Obstacle.Internal.Evolution.Penalty.boundary_cap_explicit_properties hn p a r R ha hr hrR
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hplateau, _, hrange, _, _, _, _⟩ := hprops
  refine ⟨r, c, hr, hrR, hc, hs, ?_, ?_, ?_, ?_⟩
  · intro z hz
    change z.1 ∈ PParabolic.euclideanBall R ∧ b < z.2 at hz
    by_cases hx : z.1 ∈ PParabolic.euclideanBall r
    · change PParabolic.spatialLength z.1 < r at hx
      rw [hplateau z.1 hx.le]
      exact (hbψ z).2
    · have hnot : z ∉ tsupport ψ := fun h => hx ((hs c le_rfl h).1)
      have hzero : ψ z = 0 := image_eq_zero_of_notMem_tsupport hnot
      rw [hzero]
      have hxR : PParabolic.spatialLength z.1 < R := hz.1
      exact (hrange z.1 hxR.le).1
  · intro x hx
    change PParabolic.spatialLength x < R at hx
    exact hrange x hx.le
  · intro ε hε
    let L : ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R
    let K : ℝ := |L| + 1
    have hK : 0 < K := by dsimp only [K]; positivity
    have hLK : L ≤ K := by dsimp only [K]; linarith only [le_abs_self L]
    refine ⟨ε / K, div_pos hε hK, ?_⟩
    intro x hx hnear
    change PParabolic.spatialLength x < R at hx
    have hdist : 0 ≤ R - PParabolic.spatialLength x := sub_nonneg.mpr hx.le
    have hsmall : R - PParabolic.spatialLength x < ε / K :=
      (sub_lt_iff_lt_add).2 (by simpa only [add_comm] using (sub_lt_iff_lt_add).1 hnear)
    have hF := PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap_linear_shell_bound hn p a r R ha hr hrR x hx.le
    have hF' : PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x ≤
        K * (R - PParabolic.spatialLength x) :=
      hF.trans (mul_le_mul_of_nonneg_right hLK hdist)
    have heq : K * (ε / K) = ε := by field_simp [ne_of_gt hK]
    have hprod : K * (R - PParabolic.spatialLength x) < ε := by
      calc
        _ < K * (ε / K) := mul_lt_mul_of_pos_left hsmall hK
        _ = ε := heq
    rw [abs_of_nonneg (hrange x hx.le).1]
    exact hF'.trans_lt hprod
  · intro T
    exact continuation_boundary_cap_has_energy hn p a r R ha hr hrR b T

/-- The lateral collar is independent of the finite horizon and of the
finite minimal potential chosen there. -/
private theorem finite_obstacles_uniform_lateral_collar {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (R b a : ℝ) (hR : 0 < R) (ha : 0 ≤ a)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ T : ℝ, b < T → ∀ U : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) →
        (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T, 0 ≤ U z) →
        (∀ v : PParabolic.Space n × ℝ → ℝ,
          PParabolic.IsWeakSupersolution p
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) v →
          (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
            0 ≤ v z ∧ ψ z ≤ v z) →
          (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T v G) →
          ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T), U z ≤ v z) →
        ∀ x ∈ PParabolic.euclideanBall R, R - δ < PParabolic.spatialLength x →
          ∀ t ∈ Ioo b T, |U (x, t)| < ε := by
  obtain ⟨r, _c, hr, hrR, _hc, _hs, hdom, hrange, hcollar, _henergy⟩ :=
    continuation_obstacle_common_boundary_cap hn p R b a hR ha ψ hcψ hsψ hbψ
  intro ε hε
  obtain ⟨δ, hδ, hδcap⟩ := hcollar ε hε
  refine ⟨δ, hδ, ?_⟩
  intro T hT U hcont hU0 hmin
  have hdomT : ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
      ψ z ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R z.1 := by
    intro z hz
    exact hdom z ⟨hz.1, hz.2.1⟩
  have horder := finite_obstacle_le_boundary_cap hn p a r R b T ha hr hrR hT hp
    ψ U hcont hdomT hmin
  intro x hx hxδ t ht
  have hz : (x, t) ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T := ⟨hx, ht⟩
  rw [abs_of_nonneg (hU0 (x, t) hz)]
  have hcap := hδcap x hx hxδ
  rw [abs_of_nonneg (hrange x hx).1] at hcap
  exact (horder (x, t) hz).trans_lt hcap

/-- The same obstacle-free strip forces every later finite minimal potential
to vanish there. -/
private theorem finite_obstacles_uniform_initial_zero {n : ℕ} (p : PParabolic.Exponent)
    (R b a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    ∃ ε c : ℝ, 0 < ε ∧ b < c ∧
      ∀ T : ℝ, c ≤ T → ∀ U : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) →
        (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T, 0 ≤ U z) →
        (∀ v : PParabolic.Space n × ℝ → ℝ,
          PParabolic.IsWeakSupersolution p
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) v →
          (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
            0 ≤ v z ∧ ψ z ≤ v z) →
          (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T v G) →
          ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T), U z ≤ v z) →
        ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Ioo b (b + ε), U (x, t) = 0 := by
  obtain ⟨c, δ, hc, hδ, hδc, _hs, hψzero⟩ :=
    continuation_obstacle_initial_support_strip R b ψ hcψ hsψ
  refine ⟨2 * δ, c, by positivity, hc, ?_⟩
  intro T hcT U hcont hU0 hmin
  have hbt : b < T := hc.trans_le hcT
  have hsT : b + 2 * δ < T := hδc.trans_le hcT
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b T
  let V : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b (b + 2 * δ)
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    -PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep (b + 2 * δ) 0 (-a) z
  obtain ⟨hvs, hve, hvbefore, hvafter⟩ :=
    continuation_zero_then_ceiling_supersolution p D (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) b T hbt (b + 2 * δ) a ha
  have hvbefore' (z : PParabolic.Space n × ℝ) (hz : z.2 ≤ b + 2 * δ) : v z = 0 := hvbefore z hz
  have hvafter' (z : PParabolic.Space n × ℝ) (hz : b + 2 * δ < z.2) : v z = a := hvafter z hz
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hVopen : IsOpen V := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hVQ : V ⊆ Q := by
    intro z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.trans hsT⟩
  have hmajor : ∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ ψ z ≤ v z := by
    filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
    by_cases hzs : z.2 ≤ b + 2 * δ
    · rw [hvbefore' z hzs]
      have hzero : ψ z = 0 := hψzero z.1 z.2 ⟨hz.2.1.le, hzs⟩
      rw [hzero]
      exact ⟨le_rfl, le_rfl⟩
    · rw [hvafter' z (lt_of_not_ge hzs)]
      exact ⟨ha, (hbψ z).2⟩
  have horder := hmin v hvs hmajor hve
  have hzeroAE : U =ᵐ[volume.restrict V] (fun _ => 0) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVQ horder,
      ae_restrict_mem hVopen.measurableSet] with z hle hz
    rw [hvbefore' z hz.2.2.le] at hle
    exact le_antisymm hle (hU0 z (hVQ hz))
  have hUC : ContinuousOn U V := hcont.mono (fun z hz =>
    ⟨subset_closure hz.1, hz.2.1.le, (hz.2.2.trans hsT).le⟩)
  have hpoint := Measure.eqOn_open_of_ae_eq hzeroAE hVopen hUC continuousOn_const
  intro x hx t ht
  exact hpoint ⟨hx, ht⟩


theorem _root_.PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b a : ℝ) (hR : 0 < R) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Ici b) ∧
      PParabolic.IsWeakSupersolution p Ω U ∧
      (∀ z ∈ Ω, 0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z) ∧
      (∀ x ∈ closure (PParabolic.euclideanBall R), U (x,b) = 0) ∧
      (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Ici b, U (x,t) = 0) ∧
      (∀ T : ℝ, b < T →
        ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
          MemLp w p.q (volume.restrict (Ioo b T)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo b T),
            ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
              fun x => U (x,t)) ∧
      PParabolic.IsWeakSolution p (Ω ∩ {z | ψ z < U z}) U ∧
      PParabolic.IsWeakSolution p (Ω \ tsupport ψ) U ∧
      PParabolic.IsSuperparabolic p Ω (fun z => (U z : EReal)) ∧
      (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ, ∀ z ∈ Ω, (U z : EReal) ≤ v z) ∧
      (∀ z ∈ Ω, PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ z = (U z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ) z = (U z : EReal)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Ioo b (b+ε), U (x,t) = 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ PParabolic.euclideanBall R, R-δ < PParabolic.spatialLength x →
          ∀ t : ℝ, b < t → |U (x,t)| < ε) := by
  classical
  obtain ⟨c, hc, hψc⟩ := Wiener.Comparison.continuation_obstacle_support_on_later_horizons R b ψ hcψ hsψ
  let U : (T : ℝ) → c ≤ T → PParabolic.Space n × ℝ → ℝ := fun T hT =>
    (PParabolic.Obstacle.Internal.Comparison.continuous_ball_obstacle_source hn p hp R b T a hR (hc.trans_le hT) ha ψ hψ hcψ (hψc T hT) hbψ).choose
  have hdata (T : ℝ) (hT : c ≤ T) :=
    (PParabolic.Obstacle.Internal.Comparison.continuous_ball_obstacle_source hn p hp R b T a hR (hc.trans_le hT) ha ψ hψ hcψ (hψc T hT) hbψ).choose_spec
  have hUcont (T : ℝ) (hT : c ≤ T) := (hdata T hT).1
  have hUweak (T : ℝ) (hT : c ≤ T) := (hdata T hT).2.1
  have hUrange (T : ℝ) (hT : c ≤ T) := (hdata T hT).2.2.1
  have hUbottom (T : ℝ) (hT : c ≤ T) := (hdata T hT).2.2.2.1
  have hUlateral (T : ℝ) (hT : c ≤ T) := (hdata T hT).2.2.2.2.1
  have hUtrace (T : ℝ) (hT : c ≤ T) := (hdata T hT).2.2.2.2.2.1
  have hUcontact (T : ℝ) (hT : c ≤ T) := (hdata T hT).2.2.2.2.2.2.1
  have hUoff (T : ℝ) (hT : c ≤ T) := (hdata T hT).2.2.2.2.2.2.2.1
  have hUminE (T : ℝ) (hT : c ≤ T) := (hdata T hT).2.2.2.2.2.2.2.2.1
  have hUsp (T : ℝ) (hT : c ≤ T) := (hdata T hT).2.2.2.2.2.2.2.2.2.1
  have hUmin (T : ℝ) (hT : c ≤ T) := (hdata T hT).2.2.2.2.2.2.2.2.2.2.1
  have hcompat : ∀ S T (hS : c ≤ S) (hT : c ≤ T), S ≤ T →
      EqOn (U S hS) (U T hT) (closure (PParabolic.euclideanBall R) ×ˢ Icc b S) := by
    intro S T hS hT hST
    by_cases heq : S = T
    · subst T
      intro z _hz
      rfl
    · have hST' : S < T := lt_of_le_of_ne hST heq
      have hrangeS : ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S,
          0 ≤ U S hS z ∧ U S hS z ≤ a ∧ ψ z ≤ U S hS z := by
        intro z hz
        exact hUrange S hS z ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
      have hrangeT : ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
          0 ≤ U T hT z ∧ U T hT z ≤ a ∧ ψ z ≤ U T hT z := by
        intro z hz
        exact hUrange T hT z ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
      exact Wiener.Comparison.finite_obstacle_overlap hn p hp R b S T a ha (hc.trans_le hS) hST' ψ
        (U S hS) (U T hT) (hψc S hS) (hUcont S hS) (hUcont T hT)
        hrangeS hrangeT (hUsp S hS) (hUsp T hT) (hUmin S hS) (hUmin T hT)
  obtain ⟨u, hucont, hagree⟩ :=
    Wiener.Comparison.compatible_finite_continuous_glue (PParabolic.euclideanBall R) b c U hUcont hcompat
  have hucontΩ : ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b) :=
    hucont.mono (fun z hz => ⟨subset_closure hz.1, (show b < z.2 from hz.2).le⟩)
  obtain ⟨hurange, hubottom, hulateral, hutrace⟩ :=
    Wiener.Comparison.continuation_finite_properties_glue p R b c a hc ψ u U hagree hUrange hUbottom hUlateral hUtrace
  have hurange' : ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u z ∧ ψ z ≤ u z := by
    intro z hz
    exact ⟨(hurange z hz).1, (hurange z hz).2.2⟩
  have huweak := Wiener.Comparison.continuation_weak_supersolution_glue p R b c u U hucontΩ hagree hUweak
  obtain ⟨hucontact, huoff⟩ := Wiener.Comparison.continuation_noncontact_offsupport_glue p R b c ψ u hψ U
    hucontΩ hagree huweak hUcontact hUoff
  obtain ⟨husuper, humin, hured⟩ := Wiener.Comparison.continuation_superparabolic_reduction_glue p R b c ψ u U
    hucontΩ hagree hurange' hUsp hUmin
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hpc2 : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 :=
    (div_lt_iff₀ hd1).2 (by nlinarith)
  have hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    rcases hp with hp | hp
    · exact hp.1
    · exact hpc2.trans hp
  have hHcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) < 2 * (n : ℝ) / ((n : ℝ) + 1) :=
    (div_lt_div_iff₀ hd2 hd1).2 (by nlinarith)
  have hpH : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := hHcmp.trans hpc
  have hinitial : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ PParabolic.euclideanBall R,
      ∀ t ∈ Ioo b (b + ε), u (x, t) = 0 := by
    obtain ⟨ε, c₀, hε, _hc₀, hzero⟩ :=
      Wiener.Comparison.finite_obstacles_uniform_initial_zero p R b a ha ψ hcψ hsψ hbψ
    refine ⟨ε, hε, ?_⟩
    intro x hx t ht
    let T : ℝ := max (max c c₀) t + 1
    have hcT : c ≤ T := by
      dsimp only [T]
      linarith only [le_max_left c c₀, le_max_left (max c c₀) t]
    have hc₀T : c₀ ≤ T := by
      dsimp only [T]
      linarith only [le_max_right c c₀, le_max_left (max c c₀) t]
    have htT : t < T := by dsimp only [T]; linarith only [le_max_right (max c c₀) t]
    have hU0 : ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T, 0 ≤ U T hcT z := by
      intro z hz
      exact (hUrange T hcT z ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩).1
    have hzeroT := hzero T hc₀T (U T hcT) (hUcont T hcT) hU0 (hUminE T hcT) x hx t ht
    have heq : u (x, t) = U T hcT (x, t) :=
      hagree T hcT ⟨subset_closure hx, ht.1.le, htT.le⟩
    exact heq.trans hzeroT
  have hlateral : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ PParabolic.euclideanBall R, R - δ < PParabolic.spatialLength x → ∀ t : ℝ, b < t → |u (x, t)| < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hcollar⟩ :=
      Wiener.Comparison.finite_obstacles_uniform_lateral_collar hn p R b a hR ha hpH ψ hcψ hsψ hbψ ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx hxδ t ht
    let T : ℝ := max c t + 1
    have hcT : c ≤ T := by dsimp only [T]; linarith only [le_max_left c t]
    have htT : t < T := by dsimp only [T]; linarith only [le_max_right c t]
    have hU0 : ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T, 0 ≤ U T hcT z := by
      intro z hz
      exact (hUrange T hcT z ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩).1
    have hbound := hcollar T (hc.trans_le hcT) (U T hcT) (hUcont T hcT)
      hU0 (hUminE T hcT) x hx hxδ t ⟨ht, htT⟩
    have heq : u (x, t) = U T hcT (x, t) :=
      hagree T hcT ⟨subset_closure hx, ht.le, htT.le⟩
    rw [heq]
    exact hbound
  exact ⟨u, hucont, huweak, hurange, hubottom, hulateral, hutrace,
    hucontact, huoff, husuper, humin, hured, hinitial, hlateral⟩

end Wiener.Comparison
