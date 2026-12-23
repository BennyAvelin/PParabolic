/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.ReceiverLocalWeakSupersolution
public import PParabolic.FunctionSpaces.Sobolev.Poincare.L1Carrier
public import PParabolic.Regularity.Degenerate.MeasureToPointBackwardEnergy
import PParabolic.Regularity.Continuity.LowerTruncationEnergy
import PParabolic.Regularity.Continuity.ZeroSetPoincareOnCube
import PParabolic.Regularity.Continuity.RawTruncationEnergy
import PParabolic.Regularity.Continuity.BackwardMeasureToPoint
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import PParabolic.Equation.Weak.TruncatedEnergy
import PParabolic.Regularity.Degenerate.MeasureToPoint.CylinderGeometry
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
noncomputable section

namespace Wiener.Resolutivity.Regularity

open Set MeasureTheory
open scoped ENNReal

private theorem dr7_ae_of_local_open_cover {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α]
    [HereditarilyLindelofSpace α] (μ : Measure α) (A : Set α)
    (C : (x : A) → Set α) (hopen : ∀ x, IsOpen (C x))
    (hcenter : ∀ x, (x : α) ∈ C x) (P : α → Prop)
    (hlocal : ∀ x, ∀ᵐ y ∂μ.restrict (C x), P y) :
    ∀ᵐ y ∂μ.restrict A, P y := by
  obtain ⟨s,hs,hsub⟩ :=
    (HereditarilyLindelofSpace.isLindelof A).elim_countable_subcover
      C hopen (by
        intro z hz
        exact mem_iUnion.mpr ⟨⟨z,hz⟩,hcenter ⟨z,hz⟩⟩)
  let : Countable ↥s := hs.to_subtype
  have hcover : A = A ∩ ⋃ x : ↥s, C x.1 := by
    apply Set.Subset.antisymm
    · intro z hz
      refine ⟨hz,?_⟩
      obtain ⟨x,hx⟩ := mem_iUnion.mp (hsub hz)
      obtain ⟨hxs,hCx⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨x,hxs⟩,hCx⟩
    · intro z hz
      exact hz.1
  change ∀ᵐ y ∂μ.restrict A, P y
  rw [hcover, Set.inter_iUnion, ae_restrict_iUnion_iff]
  intro x
  have hloc := hlocal x.1
  have hsubx : A ∩ C x.1 ⊆ C x.1 := inter_subset_right
  exact ae_mono (Measure.restrict_mono hsubx le_rfl) hloc

private theorem dr7_countable_open_subcover {α : Type*}
    [TopologicalSpace α] [HereditarilyLindelofSpace α]
    {A : Set α} (C : (x : A) → Set α)
    (hopen : ∀ x, IsOpen (C x)) (hcenter : ∀ x, (x : α) ∈ C x) :
    ∃ s : Set A, Countable ↥s ∧
      ∀ z : A, ∃ w : s, (z : α) ∈ C w.1 := by
  obtain ⟨s,hs,hsub⟩ :=
    (HereditarilyLindelofSpace.isLindelof A).elim_countable_subcover
      C hopen (by
        intro z hz
        exact mem_iUnion.mpr ⟨⟨z,hz⟩,hcenter ⟨z,hz⟩⟩)
  let : Countable ↥s := hs.to_subtype
  refine ⟨s, inferInstance, ?_⟩
  intro z
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hsub z.2)
  obtain ⟨hxs,hCx⟩ := mem_iUnion.mp hx
  exact ⟨⟨x,hxs⟩,hCx⟩

set_option linter.dupNamespace false in
@[expose] def _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_radius (n : ℕ) (S : ℝ) : ℝ :=
  min (1/(4*Real.sqrt n)) (Real.sqrt S/8)

set_option linter.dupNamespace false in
@[expose] def _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_time (h t S : ℝ) : ℝ := min (t+h^2/4) S

private theorem dr7_positive_scalar_supersolution {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution
      (⟨2, by norm_num⟩ : PParabolic.Exponent) U u)
    (q : ℝ) (hq : 0 < q) :
    PParabolic.IsWeakSupersolution
      (⟨2, by norm_num⟩ : PParabolic.Exponent) U (fun z => q⁻¹*u z) := by
  obtain ⟨G,hG,hraw⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.raw_weak_of_open_domain_supersolution hu
  obtain ⟨μ,hμlocal,hμregular,hμrep⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.exists_riesz_measure (hu := hraw) hU)
  have hidentity :
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 1 = id := by
    funext z
    rcases z with ⟨x,t⟩
    simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime]
  have hscaled := @PParabolic.Equation.Internal.LocalEnergy.Weak.intrinsic_scaling_open_measure
    n (⟨2, by norm_num⟩ : PParabolic.Exponent) U hU u hu G hG μ hμlocal
      (fun φ => (hμrep φ).2.2) q 1 0 hq (by norm_num)
  simpa [hidentity, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue] using hscaled.1

private theorem dr7_dr4a_half_threshold {n : ℕ} (hn : 1 ≤ n) :
    ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧
      ∀ {U : Set (PParabolic.Space n × ℝ)}, IsOpen U →
        ∀ (r : ℝ), 0 < r →
        ∀ (x₀ : PParabolic.Space n) (t₀ : ℝ),
        closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
          x₀ t₀ r (⟨2,by norm_num⟩ : PParabolic.Exponent)) ⊆ U →
        ∀ (w : PParabolic.Space n × ℝ → ℝ),
        PParabolic.IsWeakSupersolution
          (⟨2,by norm_num⟩ : PParabolic.Exponent) U w →
        (∀ᵐ y ∂volume.restrict
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
            x₀ t₀ r (⟨2,by norm_num⟩ : PParabolic.Exponent)), 0 ≤ w y) →
        volume {y | y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
          x₀ t₀ r (⟨2,by norm_num⟩ : PParabolic.Exponent) ∧ w y ≤ 1} ≤
          ENNReal.ofReal ν * volume
            (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
              x₀ t₀ r (⟨2,by norm_num⟩ : PParabolic.Exponent)) →
        ∀ᵐ y ∂volume.restrict
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
            x₀ t₀ (3*r/4) (⟨2,by norm_num⟩ : PParabolic.Exponent)),
          1/2 ≤ w y := by
  obtain ⟨ν,hν,hν1,hparent⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr4a_parent n hn
    (⟨2,by norm_num⟩ : PParabolic.Exponent) (1/2:ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ν,hν,hν1,?_⟩
  intro U hU r hr x₀ t₀ hQ w hw hfloor hsmall
  have hsmall' : volume {y | y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
      x₀ t₀ r (⟨2,by norm_num⟩ : PParabolic.Exponent) ∧ w y ≤ 0+1} ≤
      ENNReal.ofReal ν * volume
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
          x₀ t₀ r (⟨2,by norm_num⟩ : PParabolic.Exponent)) := by
    simpa only [zero_add, one_mul] using hsmall
  have h := hparent r hr x₀ t₀ 0 U hU hQ w hw hfloor hsmall'
  simpa using h

private theorem dr7_receiver_point_geometry {n : ℕ} (hn : 1 ≤ n)
    {S : ℝ} (hS : 0 < S) (x : PParabolic.Space n) (t : ℝ)
    (hx : ∀ i, |x i| < 2) (ht : t ∈ Ioo (S/2) S) :
    let h := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_radius n S
    let t0 := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_time h t S
    t < t0 ∧ t0 ≤ S ∧
      (x,t) ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
        x t0 (3*h/4) (⟨2,by norm_num⟩ : PParabolic.Exponent) ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
        x t0 h (⟨2,by norm_num⟩ : PParabolic.Exponent) ⊆
          PParabolic.spaceTimeCylinder
            (Metric.ball (0:PParabolic.Space n) 4) (S/8) S ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
        x t0 h (⟨2,by norm_num⟩ : PParabolic.Exponent) ⊆
          PParabolic.spaceTimeCylinder
            {y : PParabolic.Space n | ∀ i, |y i| < (16:ℝ)} 0 S := by
  dsimp only
  let h := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_radius n S
  let t0 := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_time h t S
  have hnR : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hsqrtN : 1 ≤ Real.sqrt n := by
    exact (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1)
      (by positivity : (0:ℝ) ≤ (n:ℝ))).2 (by nlinarith)
  have hpos : 0 < h := by
    dsimp [h,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_radius]
    exact lt_min (by positivity) (div_pos (Real.sqrt_pos.2 hS) (by norm_num))
  have hleN : h ≤ 1/(4*Real.sqrt n) := min_le_left _ _
  have hleS : h ≤ Real.sqrt S/8 := min_le_right _ _
  have hsmall : h ≤ 1/4 := by
    calc
      h ≤ 1/(4*Real.sqrt n) := hleN
      _ ≤ 1/4 := by
        apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
        nlinarith
  have hhS : h^2 ≤ S/64 := by
    have hsqrt : (Real.sqrt S/8)^2 = S/64 := by
      rw [div_pow, Real.sq_sqrt hS.le]
      norm_num
    nlinarith [sq_nonneg (Real.sqrt S/8-h)]
  have ht0ge : t ≤ t0 := by
    dsimp [t0,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_time]
    apply le_min
    · nlinarith [sq_nonneg h]
    · linarith [ht.2]
  have ht0gt : t < t0 := by
    have hinc : t < t+h^2/4 := by nlinarith [sq_pos_of_pos hpos]
    dsimp [t0,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_time]
    exact lt_min hinc ht.2
  have ht0le : t0 ≤ S := by
    dsimp [t0,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_time]
    exact min_le_right _ _
  have htimeLower : S/8 < t0-h^2 := by
    have htmp : S/8 < t-h^2 := by nlinarith [ht.1,hhS]
    linarith [ht0ge]
  have hsmalltime : t0-(3*h/4)^2 < t := by
    have hgap : h^2/4 < (3*h/4)^2 := by nlinarith [sq_pos_of_pos hpos]
    have hdiff : t0-t ≤ h^2/4 := by
      change min (t+h^2/4) S-t ≤ h^2/4
      calc
        min (t+h^2/4) S-t ≤ (t+h^2/4)-t :=
          sub_le_sub_right (min_le_left _ _) t
        _ = h^2/4 := by ring
    linarith
  have hrpow : Real.rpow h (2:ℝ) = h^2 := Real.rpow_natCast h 2
  refine ⟨ht0gt,ht0le,?_,?_,?_⟩
  · change x ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x (3*h/4) ∧
      t ∈ Ioo (t0-Real.rpow (3*h/4) (2:ℝ)) t0
    refine ⟨?_,?_⟩
    · intro i
      simp
      positivity
    · constructor
      · simpa [Real.rpow_natCast] using hsmalltime
      · exact ht0gt
  · intro z hz
    change z.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x h ∧
      z.2 ∈ Ioo (t0-Real.rpow h (2:ℝ)) t0 at hz
    change z.1 ∈ Metric.ball (0:PParabolic.Space n) 4 ∧ z.2 ∈ Ioo (S/8) S
    have hcube : z.1 ∈ {y : PParabolic.Space n | ∀ i, |y i| < (4:ℝ)} := by
      intro i
      have hzi := abs_lt.mp (hz.1 i)
      have hxi := abs_lt.mp (hx i)
      have heq : z.1 i = (z.1 i-x i)+x i := by ring
      rw [heq]
      apply abs_lt.mpr
      constructor <;> nlinarith [hsmall]
    have hspace : {y : PParabolic.Space n | ∀ i, |y i| < (4:ℝ)} =
        Metric.ball (0:PParabolic.Space n) 4 :=
      by
        ext y
        simp only [Metric.mem_ball, dist_pi_lt_iff (by norm_num : (0:ℝ) < 4),
          Real.dist_eq, Pi.zero_apply, sub_zero, mem_ofPred_eq]
    refine ⟨?_,?_⟩
    · simpa [hspace] using hcube
    · constructor
      · have htimeLower' : S/8 < t0-Real.rpow h (2:ℝ) := by
          rw [hrpow]
          exact htimeLower
        have htzi := hz.2.1
        linarith
      · exact lt_of_lt_of_le hz.2.2 ht0le
  · intro z hz
    change z.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x h ∧
      z.2 ∈ Ioo (t0-Real.rpow h (2:ℝ)) t0 at hz
    change (∀ i, |z.1 i| < 16) ∧ z.2 ∈ Ioo 0 S
    have hcube : ∀ i, |z.1 i| < 16 := by
      intro i
      have hzi := abs_lt.mp (hz.1 i)
      have hxi := abs_lt.mp (hx i)
      have heq : z.1 i = (z.1 i-x i)+x i := by ring
      rw [heq]
      apply abs_lt.mpr
      constructor <;> nlinarith [hsmall]
    refine ⟨hcube,?_⟩
    constructor
    · have htimeLower' : S/8 < t0-Real.rpow h (2:ℝ) := by
        rw [hrpow]
        exact htimeLower
      have : 0 < S/8 := by positivity
      have htzi := hz.2.1
      linarith
    · exact lt_of_lt_of_le hz.2.2 ht0le

private theorem dr7_normalized_receiver_bound {n : ℕ} (hn : 1 ≤ n)
    {S L C : ℝ} (hS : 0 < S) (_hS1 : S < 1) (hL : 0 < L) (_hC : 0 < C)
    (ν : ℝ) (_hν : 0 < ν) (_hν1 : ν < 1)
    (hdr4a : ∀ {U : Set (PParabolic.Space n × ℝ)}, IsOpen U →
      ∀ (r : ℝ), 0 < r →
      ∀ (x₀ : PParabolic.Space n) (t₀ : ℝ),
        closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
          x₀ t₀ r (⟨2,by norm_num⟩ : PParabolic.Exponent)) ⊆ U →
        ∀ (w : PParabolic.Space n × ℝ → ℝ),
          PParabolic.IsWeakSupersolution
            (⟨2,by norm_num⟩ : PParabolic.Exponent) U w →
          (∀ᵐ y ∂volume.restrict
            (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
              x₀ t₀ r (⟨2,by norm_num⟩ : PParabolic.Exponent)), 0 ≤ w y) →
          volume {y | y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
            x₀ t₀ r (⟨2,by norm_num⟩ : PParabolic.Exponent) ∧ w y ≤ 1} ≤
            ENNReal.ofReal ν *
              volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
                x₀ t₀ r (⟨2,by norm_num⟩ : PParabolic.Exponent)) →
          ∀ᵐ y ∂volume.restrict
            (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
              x₀ t₀ (3*r/4) (⟨2,by norm_num⟩ : PParabolic.Exponent)), 1/2 ≤ w y)
    (m : ℕ) (hmpos : 0 < m)
    (hsmall : ∀ (x₀ : PParabolic.Space n) (t₀ : ℝ),
      ENNReal.ofReal (C/(m:ℝ)^(1/2:ℝ)) ≤ ENNReal.ofReal ν *
        volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
          x₀ t₀ (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_radius n S) (⟨2,by norm_num⟩ : PParabolic.Exponent)))
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (hcover : closure (PParabolic.spaceTimeCylinder
      {x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} 0 S) ⊆ U)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hweak : PParabolic.IsWeakSupersolution
      (⟨2,by norm_num⟩ : PParabolic.Exponent) U v)
    (hnonneg : ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} ×ˢ Ioo (0:ℝ) S), 0 ≤ v z)
    (hLow : ∀ m : ℕ, 0 < m →
      (volume.restrict (PParabolic.spaceTimeCylinder
        (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)).real
          {z | v z ≤ L/(2:ℝ)^m} ≤ C/(m:ℝ)^(1/2:ℝ)) :
    PParabolic.IsWeakSupersolution
      (⟨2,by norm_num⟩ : PParabolic.Exponent) U
      (fun y => (L/(2:ℝ)^m)⁻¹*v y) ∧
    (∀ (x : PParabolic.Space n) (t : ℝ), (∀ i, |x i| < (2:ℝ)) → t ∈ Ioo (S/2) S →
      let t₀ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_time (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_radius n S) t S
      let B := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x t₀
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_radius n S) (⟨2,by norm_num⟩ : PParabolic.Exponent)
      let Csmall := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x t₀
        (3*PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_radius n S/4) (⟨2,by norm_num⟩ : PParabolic.Exponent)
      closure B ⊆ U ∧
      (∀ᵐ y ∂volume.restrict B, 0 ≤ (L/(2:ℝ)^m)⁻¹*v y) ∧
      volume {y | y ∈ B ∧ v y ≤ L/(2:ℝ)^m} ≤
        volume {y | y ∈ PParabolic.spaceTimeCylinder
          (Metric.ball (0:PParabolic.Space n) 4) (S/8) S ∧ v y ≤ L/(2:ℝ)^m} ∧
      volume {y | y ∈ B ∧ (L/(2:ℝ)^m)⁻¹*v y ≤ 1} ≤
        ENNReal.ofReal ν * volume B ∧
      (∀ᵐ y ∂volume.restrict Csmall,
        1/2 ≤ (L/(2:ℝ)^m)⁻¹*v y) ∧
      ∀ᵐ y ∂volume.restrict Csmall, L/(2:ℝ)^(m+1) ≤ v y) ∧
    ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i| < (2:ℝ)} ×ˢ Ioo (S/2) S),
      L/(2:ℝ)^(m+1) ≤ v z := by
  let h := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_radius n S
  have hhpos : 0 < h := by
    dsimp [h,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_radius]
    exact lt_min (by positivity) (div_pos (Real.sqrt_pos.2 hS) (by norm_num))
  let Q : Set (PParabolic.Space n × ℝ) :=
    PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) (S/8) S
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  have hQbounded : Bornology.IsBounded Q := by
    dsimp [Q,PParabolic.spaceTimeCylinder]
    exact Metric.isBounded_ball.prod (Metric.isBounded_Ioo (S/8) S)
  have hQfinite : volume Q < ⊤ := hQbounded.measure_lt_top
  have hμtotal : μ Set.univ < ⊤ := by
    dsimp [μ]
    rw [Measure.restrict_apply_univ]
    exact hQfinite
  let km : ℝ := L/(2:ℝ)^m
  have hkm : 0 < km := by dsimp [km]; positivity
  have hweakScaled := dr7_positive_scalar_supersolution hU v hweak km hkm
  have hLowE : μ {z | v z ≤ L/(2:ℝ)^m} ≤
      ENNReal.ofReal (C/(m:ℝ)^(1/2:ℝ)) := by
    have hLowReal := hLow m hmpos
    change (μ {z | v z ≤ L/(2:ℝ)^m}).toReal ≤
      C/(m:ℝ)^(1/2:ℝ) at hLowReal
    have hμset : μ {z | v z ≤ L/(2:ℝ)^m} < ⊤ :=
      (measure_mono (subset_univ {z | v z ≤ L/(2:ℝ)^m})).trans_lt hμtotal
    rw [← ENNReal.ofReal_toReal hμset.ne]
    exact ENNReal.ofReal_le_ofReal hLowReal
  have hreceiverOpen : IsOpen
      ({x : PParabolic.Space n | ∀ i, |x i| < (2:ℝ)} ×ˢ Ioo (S/2) S) := by
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact
      (n := n) (R := (2:ℝ)) (by norm_num)).1.prod isOpen_Ioo
  let A : Set (PParabolic.Space n × ℝ) :=
    {x : PParabolic.Space n | ∀ i, |x i| < (2:ℝ)} ×ˢ Ioo (S/2) S
  let Csmall (z : A) : Set (PParabolic.Space n × ℝ) :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder z.1.1
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_time h z.1.2 S) (3*h/4)
      (⟨2,by norm_num⟩ : PParabolic.Exponent)
  have hopen : ∀ z : A, IsOpen (Csmall z) := by
    intro z
    exact (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_open_compact
      z.1.1 (by positivity)).1.prod isOpen_Ioo
  have hcenter : ∀ z : A, (z:PParabolic.Space n × ℝ) ∈ Csmall z := by
    intro z
    have hg := dr7_receiver_point_geometry hn hS z.1.1 z.1.2 z.2.1 z.2.2
    simpa [Csmall,h] using hg.2.2.1
  have hlocal : ∀ z : A,
      (closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
          z.1.1 (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_time h z.1.2 S) h
          (⟨2,by norm_num⟩ : PParabolic.Exponent)) ⊆ U) ∧
      (∀ᵐ y ∂volume.restrict
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
          z.1.1 (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_time h z.1.2 S) h
          (⟨2,by norm_num⟩ : PParabolic.Exponent)), 0 ≤ km⁻¹*v y) ∧
      volume {y | y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
          z.1.1 (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_time h z.1.2 S) h
          (⟨2,by norm_num⟩ : PParabolic.Exponent) ∧ v y ≤ L/(2:ℝ)^m} ≤
        volume {y | y ∈ Q ∧ v y ≤ L/(2:ℝ)^m} ∧
      volume {y | y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
          z.1.1 (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_time h z.1.2 S) h
          (⟨2,by norm_num⟩ : PParabolic.Exponent) ∧ km⁻¹*v y ≤ 1} ≤
        ENNReal.ofReal ν * volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
          z.1.1 (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_time h z.1.2 S) h
          (⟨2,by norm_num⟩ : PParabolic.Exponent)) ∧
      (∀ᵐ y ∂volume.restrict (Csmall z), 1/2 ≤ km⁻¹*v y) ∧
      ∀ᵐ y ∂volume.restrict (Csmall z), L/(2:ℝ)^(m+1) ≤ v y := by
    intro z
    have hg := dr7_receiver_point_geometry hn hS z.1.1 z.1.2 z.2.1 z.2.2
    rcases hg with ⟨ht0,ht0le,hpoint,hbigQ,hbigOuter⟩
    let t0 := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_time h z.1.2 S
    let B := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
      z.1.1 t0 h (⟨2,by norm_num⟩ : PParabolic.Exponent)
    have hbigU : B ⊆ U := by
      calc
        B ⊆ PParabolic.spaceTimeCylinder
          {x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} 0 S := by
            simpa [B,t0] using hbigOuter
        _ ⊆ closure (PParabolic.spaceTimeCylinder
          {x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} 0 S) :=
            subset_closure
        _ ⊆ U := hcover
    have hfloorV : ∀ᵐ y ∂volume.restrict B, 0 ≤ km⁻¹*v y := by
      have hnonnegOuter : ∀ᵐ y ∂volume.restrict
          (PParabolic.spaceTimeCylinder
            {x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} 0 S), 0 ≤ v y := by
        simpa [PParabolic.spaceTimeCylinder] using hnonneg
      have hnonnegB := ae_mono
        (Measure.restrict_mono hbigOuter le_rfl) hnonnegOuter
      filter_upwards [hnonnegB] with y hy
      exact mul_nonneg (inv_pos.mpr hkm).le hy
    have hbigToQ : B ⊆ Q := by
      have := hbigQ
      simpa [B,Q] using this
    have hlowSet : volume {y | y ∈ B ∧ v y ≤ L/(2:ℝ)^m} ≤
        volume {y | y ∈ Q ∧ v y ≤ L/(2:ℝ)^m} := by
      apply measure_mono
      intro y hy
      exact ⟨hbigToQ hy.1,hy.2⟩
    have hnull : NullMeasurableSet {y | km⁻¹*v y ≤ 1}
        (volume.restrict B) :=
      nullMeasurableSet_le
        (hweakScaled.1.1.mono_measure
          (Measure.restrict_mono hbigU le_rfl)).aemeasurable
        measurable_const.aemeasurable
    have hset : {y : PParabolic.Space n × ℝ | y ∈ B ∧ km⁻¹*v y ≤ 1} =
        {y | km⁻¹*v y ≤ 1} ∩ B := by
      ext y
      simp only [Set.mem_ofPred_eq,Set.mem_inter_iff]
      exact and_comm
    have hsetLow : {y : PParabolic.Space n × ℝ | km⁻¹*v y ≤ 1} ⊆
        {y | v y ≤ km} := by
      intro y hy
      change km⁻¹*v y ≤ 1 at hy
      change v y ≤ km
      have heq : km*(km⁻¹*v y)=v y := by field_simp [ne_of_gt hkm]
      rw [← heq]
      nlinarith [mul_le_mul_of_nonneg_left hy hkm.le]
    have hsmallRestrict :
        (volume.restrict B) {y | km⁻¹*v y ≤ 1} ≤
          ENNReal.ofReal ν * volume B := by
      calc
        (volume.restrict B) {y | km⁻¹*v y ≤ 1} ≤
            μ {y | v y ≤ km} := by
          exact (Measure.restrict_mono hbigToQ le_rfl) _ |>.trans
            (measure_mono hsetLow)
        _ ≤ ENNReal.ofReal (C/(m:ℝ)^(1/2:ℝ)) := by
          simpa [μ,km] using hLowE
        _ ≤ ENNReal.ofReal ν * volume B := by
          simpa [B] using hsmall z.1.1 t0
    have hsmallVolume :
        volume {y : PParabolic.Space n × ℝ | y ∈ B ∧ km⁻¹*v y ≤ 1} ≤
          ENNReal.ofReal ν * volume B := by
      calc
        volume {y : PParabolic.Space n × ℝ | y ∈ B ∧ km⁻¹*v y ≤ 1} =
            volume ({y | km⁻¹*v y ≤ 1} ∩ B) := by rw [hset]
        _ = (volume.restrict B) {y | km⁻¹*v y ≤ 1} := by
          rw [Measure.restrict_apply₀ hnull]
        _ ≤ ENNReal.ofReal ν * volume B := hsmallRestrict
    have hbigClosed : closure B ⊆ U := by
      calc
        closure B ⊆ closure (PParabolic.spaceTimeCylinder
          {x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} 0 S) := closure_mono hbigOuter
        _ ⊆ U := hcover
    have hlocalScaled := hdr4a hU h hhpos z.1.1 t0 hbigClosed
      (fun y => km⁻¹*v y) hweakScaled hfloorV hsmallVolume
    have hKmHalf : km/2 = L/(2:ℝ)^(m+1) := by
      dsimp [km]
      rw [pow_succ]
      ring
    have hlocalValue : ∀ᵐ y ∂volume.restrict (Csmall z),
        L/(2:ℝ)^(m+1) ≤ v y := by
      filter_upwards [hlocalScaled] with y hy
      have heq : km*(km⁻¹*v y)=v y := by field_simp [ne_of_gt hkm]
      rw [← hKmHalf]
      calc
        km/2 = km*(1/2) := by ring
        _ ≤ km*(km⁻¹*v y) :=
          mul_le_mul_of_nonneg_left hy hkm.le
        _ = v y := heq
    exact ⟨hbigClosed,hfloorV,hlowSet,hsmallVolume,hlocalScaled,hlocalValue⟩
  have hglobal : ∀ᵐ y ∂volume.restrict A, L/(2:ℝ)^(m+1) ≤ v y :=
    dr7_ae_of_local_open_cover volume A Csmall hopen hcenter
      (fun y => L/(2:ℝ)^(m+1) ≤ v y) (fun z => (hlocal z).2.2.2.2.2)
  have hlocalExplicit : ∀ (x : PParabolic.Space n) (t : ℝ),
      (∀ i, |x i| < (2:ℝ)) → t ∈ Ioo (S/2) S →
      let t₀ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_time (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_radius n S) t S
      let B := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x t₀
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_radius n S) (⟨2,by norm_num⟩ : PParabolic.Exponent)
      let Csmall := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x t₀
        (3*PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_radius n S/4) (⟨2,by norm_num⟩ : PParabolic.Exponent)
      closure B ⊆ U ∧
      (∀ᵐ y ∂volume.restrict B, 0 ≤ (L/(2:ℝ)^m)⁻¹*v y) ∧
      volume {y | y ∈ B ∧ v y ≤ L/(2:ℝ)^m} ≤
        volume {y | y ∈ PParabolic.spaceTimeCylinder
          (Metric.ball (0:PParabolic.Space n) 4) (S/8) S ∧ v y ≤ L/(2:ℝ)^m} ∧
      volume {y | y ∈ B ∧ (L/(2:ℝ)^m)⁻¹*v y ≤ 1} ≤
        ENNReal.ofReal ν * volume B ∧
      (∀ᵐ y ∂volume.restrict Csmall, 1/2 ≤ (L/(2:ℝ)^m)⁻¹*v y) ∧
      ∀ᵐ y ∂volume.restrict Csmall, L/(2:ℝ)^(m+1) ≤ v y := by
    intro x t hx ht
    let z : A := ⟨(x,t),⟨hx,ht⟩⟩
    have hz := hlocal z
    simpa [z,Csmall,h,km] using hz
  refine ⟨hweakScaled, hlocalExplicit,?_⟩
  simpa [A] using hglobal

/-- In dimension at least one, for a nonnegative p = 2 weak supersolution on an open domain
containing the closed buffered cylinder, the affine pullback transfers the weak supersolution,
raw right trace of the integrable initial slice, and positive initial fraction to the
unit-cylinder persistence estimate. -/
private theorem dr7_step1_claim1 {n : ℕ} (hn : 1 ≤ n) (alpha : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) :
    ∃ S L beta : ℝ, 0 < S ∧ S < 1 ∧ 0 < L ∧ 0 < beta ∧ beta ≤ 1/2 ∧
      ∀ (M rho : ℝ) (y : PParabolic.Space n) (s : ℝ)
        (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ),
        0 < M → 0 < rho →
        PParabolic.IsWeakSupersolution
          (⟨2, by norm_num⟩ : PParabolic.Exponent) U u →
        IsOpen U →
        closure (PParabolic.spaceTimeCylinder
          {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} s
          (s+rho^(2:ℝ)*S)) ⊆ U →
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ
            Ioo s (s+rho^(2:ℝ)*S)),
          0 ≤ u z) →
        Integrable (fun x : PParabolic.Space n => u (x,s))
          (volume.restrict {x | ∀ i, |x i-y i| < rho}) →
        (∀ epsilon > 0, ∃ delta > 0, ∀ h : ℝ, 0 < h → h < delta →
          (∫ t in Ioo s (s+h), ∫ x in {x : PParabolic.Space n | ∀ i, |x i-y i| < rho},
            |u (x,t)-u (x,s)|) < epsilon*h) →
        ENNReal.ofReal alpha *
            volume {x : PParabolic.Space n | ∀ i, |x i-y i| < rho} ≤
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < rho})
            {x | M ≤ u (x,s)} →
        let tau : ℝ := M^((2:ℝ)-(2:ℝ))*rho^(2:ℝ)
        let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
          PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s rho tau
        let v : PParabolic.Space n × ℝ → ℝ :=
          PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s rho tau M u
        PParabolic.IsWeakSupersolution
          (⟨2, by norm_num⟩ : PParabolic.Exponent) (F ⁻¹' U) v ∧
        (∀ epsilon > 0, ∃ delta > 0, ∀ h : ℝ, 0 < h → h < delta →
          (∫ t in Ioo (0:ℝ) h, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
            |v (x,t)-M⁻¹*u
              (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,s)|) < epsilon*h) ∧
        Integrable (fun x : PParabolic.Space n => M⁻¹*u
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,s))
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1}) ∧
        ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
          ENNReal.ofReal beta * volume {x : PParabolic.Space n | ∀ i, |x i| < 4} ≤
            volume {x | x ∈ {x : PParabolic.Space n | ∀ i, |x i| < 4} ∧
              L < v (x,t)} := by
  obtain ⟨S,L,beta,hS,hS1,hL,hbeta,hbeta1,hsource⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr72_source_parent hn (⟨2, by norm_num⟩ : PParabolic.Exponent) (by norm_num)
      alpha halpha halpha1
  refine ⟨S,L,beta,hS,hS1,hL,hbeta,hbeta1,?_⟩
  intro M rho y s U u hM hrho hu hU hcover hnon hu0 htrace hdonor
  let tau : ℝ := M^((2:ℝ)-(2:ℝ))*rho^(2:ℝ)
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s rho tau
  let v : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s rho tau M u
  let Kphys1 : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < rho}
  let Kphys16 : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < 16*rho}
  let Iphys : Set ℝ := Ioo s (s+tau*S)
  let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
  have htau : 0 < tau := by
    dsimp [tau]
    positivity
  have htrans := PParabolic.Regularity.Internal.LocalEnergy.Weak.intrinsic_affine_carrier_trace
    (⟨2, by norm_num⟩ : PParabolic.Exponent) U u hu y s M rho hM hrho
  rcases htrans with
    ⟨hweak,hprofile,_hslice,_hae,_herr,_haverage,_hinterval,hright,_htwo,
      hdonorScale,_hcube,_hcubeVol,_hdonorExact,_hspaceTimeVol,_hnull,
      haeCylinder⟩
  have hu0n : Integrable (fun x : PParabolic.Space n => M⁻¹*u
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,s))
      (volume.restrict K1) := by
    have h := hprofile (fun x => u (x,s)) hu0
    change Integrable (fun x => M⁻¹*u
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,s))
      (volume.restrict K1) at h
    exact h
  have htraceN : ∀ epsilon > 0, ∃ delta > 0, ∀ h : ℝ,
      0 < h → h < delta →
        (∫ t in Ioo (0:ℝ) h, ∫ x in K1,
          |v (x,t)-M⁻¹*u
            (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,s)|) < epsilon*h := by
    simpa [v, tau, Real.rpow_zero] using
      hright (fun x => u (x,s)) htrace
  have hv0eq (x : PParabolic.Space n) :
      v (x,0) = M⁻¹*u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,s) := by
    simp [v,tau,PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      Real.rpow_zero]
  have hv0int : Integrable (fun x : PParabolic.Space n => v (x,0))
      (volume.restrict K1) := by
    have heq : (fun x : PParabolic.Space n => v (x,0)) =
        (fun x => M⁻¹*u
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,s)) := by
      funext x
      exact hv0eq x
    rw [heq]
    exact hu0n
  have htraceNActual : ∀ epsilon > 0, ∃ delta > 0, ∀ h : ℝ,
      0 < h → h < delta →
        (∫ t in Ioo (0:ℝ) h, ∫ x in K1,
          |v (x,t)-v (x,0)|) < epsilon*h := by
    simpa only [hv0eq] using htraceN
  have hlevelNull : NullMeasurableSet
      {x : PParabolic.Space n | M ≤ u (x,s)} (volume.restrict Kphys1) := by
    exact nullMeasurableSet_le measurable_const.aemeasurable
      hu0.aestronglyMeasurable.aemeasurable
  have hdonorPlain : ENNReal.ofReal alpha * volume Kphys1 ≤
      volume {x | x ∈ Kphys1 ∧ M ≤ u (x,s)} := by
    have h := hdonor
    rw [MeasureTheory.Measure.restrict_apply₀ hlevelNull] at h
    have hset : {x : PParabolic.Space n | x ∈ Kphys1 ∧ M ≤ u (x,s)} =
        {x | M ≤ u (x,s)} ∩ Kphys1 := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact and_comm
    rw [← hset] at h
    exact h
  have hdonorNPlain := hdonorScale (fun x => u (x,s)) alpha hdonorPlain
  have hlevelNullN : NullMeasurableSet
      {x : PParabolic.Space n | 1 ≤ M⁻¹*u
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,s)}
      (volume.restrict K1) := by
    exact nullMeasurableSet_le measurable_const.aemeasurable
      hu0n.aestronglyMeasurable.aemeasurable
  have hdonorN : ENNReal.ofReal alpha * volume K1 ≤
      (volume.restrict K1) {x | 1 ≤ M⁻¹*u
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,s)} := by
    rw [MeasureTheory.Measure.restrict_apply₀ hlevelNullN]
    have hset : {x : PParabolic.Space n | x ∈ K1 ∧ 1 ≤ M⁻¹*u
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,s)} =
        {x | 1 ≤ M⁻¹*u
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,s)} ∩ K1 := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact and_comm
    rw [← hset]
    exact hdonorNPlain
  have hdonorNActual : ENNReal.ofReal alpha * volume K1 ≤
      (volume.restrict K1) {x | 1 ≤ v (x,0)} := by
    simpa only [hv0eq] using hdonorN
  have hv0intSource : Integrable (fun x : PParabolic.Space n => v (x,0))
      (volume.restrict {x | ∀ i, |x i-(0:PParabolic.Space n) i| < (1:ℝ)}) := by
    simpa [K1] using hv0int
  have htraceNActualSource : ∀ epsilon > 0, ∃ delta > 0, ∀ h : ℝ,
      0 < h → h < delta →
        (∫ t in Ioo (0:ℝ) (0+h), ∫ x in
          {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < (1:ℝ)},
            |v (x,t)-v (x,0)|) < epsilon*h := by
    simpa [K1] using htraceNActual
  have hdonorNActualSource : ENNReal.ofReal alpha *
      volume {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < (1:ℝ)} ≤
        (volume.restrict
          {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < (1:ℝ)})
          {x | 1 ≤ v (x,0)} := by
    simpa [K1] using hdonorNActual
  have hnon' : ∀ᵐ z ∂volume.restrict (Kphys16 ×ˢ Iphys), 0 ≤ u z := by
    simpa [Kphys16,Iphys,tau,Real.rpow_zero] using hnon
  have hsourceNon : ∀ᵐ z ∂volume.restrict (Kphys16 ×ˢ Iphys),
      0 ≤ M⁻¹*u z := by
    filter_upwards [hnon'] with z hz
    exact mul_nonneg (inv_pos.mpr hM).le hz
  have hnonN0 := (haeCylinder Kphys16 Iphys
    (fun z : PParabolic.Space n × ℝ => 0 ≤ M⁻¹*u z)).2 hsourceNon
  have hpre16 := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr72_affine_preimage_scaled_cube y rho hrho 16
  have htimePre :
      PParabolic.Equation.LocalEnergy.Scaling.affineTime s tau ⁻¹' Iphys = Ioo (0:ℝ) S := by
    dsimp [Iphys]
    calc
      PParabolic.Equation.LocalEnergy.Scaling.affineTime s tau ⁻¹'
          Ioo s (s+tau*S) =
        PParabolic.Equation.LocalEnergy.Scaling.affineTime s tau ⁻¹'
          Ioo (s+tau*0) (s+tau*S) := by simp
      _ = Ioo 0 S :=
        PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo s htau 0 S
  have hnonN : ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S), 0 ≤ v z := by
    simpa only [Kphys16,Iphys,tau,htimePre,hpre16,v,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime,
      PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue] using hnonN0
  have hU' : IsOpen (F ⁻¹' U) := by
    exact hU.preimage
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph y s hrho htau).continuous
  have himage16 : PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho ''
      {x : PParabolic.Space n | ∀ i, |x i| < 16} = Kphys16 := by
    have h := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hrho).image_preimage
      Kphys16
    simpa only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceHomeomorph,
      Kphys16,hpre16] using h
  have hCylImage : F '' PParabolic.spaceTimeCylinder
      {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S =
      PParabolic.spaceTimeCylinder Kphys16 s (s+tau*S) := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_cylinder_image
      y s rho tau hrho htau {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S]
    simp only [himage16,mul_zero,add_zero]
  have hcover' : closure (PParabolic.spaceTimeCylinder Kphys16 s
      (s+tau*S)) ⊆ U := by
    simpa [Kphys16,tau,Real.rpow_zero] using hcover
  have hcoverN : closure (PParabolic.spaceTimeCylinder
      {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S) ⊆ F ⁻¹' U := by
    intro z hz
    let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph y s hrho htau
    have hF : F z ∈ closure
        (F '' PParabolic.spaceTimeCylinder
          {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S) := by
      change e z ∈ closure (e '' PParabolic.spaceTimeCylinder
        {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S)
      rw [← e.image_closure]
      exact ⟨z,hz,rfl⟩
    have hF' : F z ∈ closure
        (PParabolic.spaceTimeCylinder Kphys16 s (s+tau*S)) := by
      simpa only [hCylImage] using hF
    exact hcover' hF'
  have hcoverNsource : closure (PParabolic.spaceTimeCylinder
      {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 16*(1:ℝ)} 0
        (0+(1:ℝ)^((2:ℝ)-(2:ℝ))*(1:ℝ)^(2:ℝ)*S)) ⊆ F ⁻¹' U := by
    simpa [mul_one, sub_zero, Real.rpow_zero] using hcoverN
  have hnonNsource : ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 16*(1:ℝ)} ×ˢ
        Ioo (0:ℝ) (0+(1:ℝ)^((2:ℝ)-(2:ℝ))*(1:ℝ)^(2:ℝ)*S)), 0 ≤ v z := by
    simpa [mul_one, sub_zero, Real.rpow_zero] using hnonN
  have hresult := hsource 1 1 (0 : PParabolic.Space n) 0 (F ⁻¹' U) v
    (by norm_num) (by norm_num) hweak hU' hcoverNsource hnonNsource
    hv0intSource htraceNActualSource hdonorNActualSource
  have hfinal : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
      ENNReal.ofReal beta * volume K4 ≤
        volume {x | x ∈ K4 ∧ L < v (x,t)} := by
    simpa [K4, Real.rpow_zero] using hresult
  exact ⟨hweak,htraceN,hu0n,hfinal⟩

private theorem dr7_spatial_cutoff {n : ℕ} :
    ∃ (χ : PParabolic.Space n → ℝ) (Lχ : NNReal),
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 8} ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, (∀ i, |x i| < 4) → χ x = 1) ∧ LipschitzWith Lχ χ := by
  let D4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < (4 : ℝ)}
  let D8 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < (8 : ℝ)}
  have hD4 : IsCompact (closure D4) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n) (R := 4) (by norm_num)).2
  have hD8 : IsOpen D8 :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n) (R := 8) (by norm_num)).1
  have hclosed : IsClosed {x : PParabolic.Space n | ∀ i, |x i| ≤ (4 : ℝ)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_apply i).abs continuous_const
  have hD4closed : D4 ⊆ {x : PParabolic.Space n | ∀ i, |x i| ≤ (4 : ℝ)} := by
    intro x hx
    exact fun i => (hx i).le
  have hclosureBound : closure D4 ⊆ {x : PParabolic.Space n | ∀ i, |x i| ≤ (4 : ℝ)} :=
    closure_minimal hD4closed hclosed
  have hKD : closure D4 ⊆ D8 := by
    intro x hx i
    have hxi := hclosureBound hx i
    linarith
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hχnear⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hD4 hD8 hKD
  have hone (x : PParabolic.Space n) (hx : x ∈ closure D4) : χ x = 1 :=
    (eventually_nhdsSet_iff_forall.1 hχnear x hx).self_of_nhds
  have hLipDiff : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  obtain ⟨Lχ,hLipχ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    hcχ hLipDiff (by simp)
  refine ⟨χ,Lχ,hχ,hcχ,?_,hχ01,?_,hLipχ⟩
  · simpa only [D8] using hsχ
  · intro x hx
    exact hone x (subset_closure hx)

private noncomputable def dr7_fixed_spatial_cutoff {n : ℕ} : PParabolic.Space n → ℝ :=
  Classical.choose (dr7_spatial_cutoff (n := n))

private noncomputable def dr7_fixed_spatial_lipschitz {n : ℕ} : NNReal :=
  Classical.choose (Classical.choose_spec (dr7_spatial_cutoff (n := n)))

private theorem dr7_fixed_spatial_cutoff_spec {n : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (dr7_fixed_spatial_cutoff (n := n)) ∧
    HasCompactSupport (dr7_fixed_spatial_cutoff (n := n)) ∧
    tsupport (dr7_fixed_spatial_cutoff (n := n)) ⊆
      {x : PParabolic.Space n | ∀ i, |x i| < 8} ∧
    (∀ x : PParabolic.Space n, 0 ≤ dr7_fixed_spatial_cutoff (n := n) x ∧
      dr7_fixed_spatial_cutoff (n := n) x ≤ 1) ∧
    (∀ x : PParabolic.Space n, (∀ i, |x i| < 4) → dr7_fixed_spatial_cutoff (n := n) x = 1) ∧
    LipschitzWith (dr7_fixed_spatial_lipschitz (n := n))
      (dr7_fixed_spatial_cutoff (n := n)) := by
  simpa only [dr7_fixed_spatial_cutoff,dr7_fixed_spatial_lipschitz] using
    (Classical.choose_spec
      (Classical.choose_spec (dr7_spatial_cutoff (n := n))))

private theorem lipschitz_dist_bound {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] {K : NNReal} {f : α → β}
    (h : LipschitzWith K f) (x y : α) :
    dist (f x) (f y) ≤ (K : ℝ) * dist x y := by
  have he := h.edist_le_mul x y
  rw [edist_dist, edist_dist, ENNReal.coe_nnreal_eq] at he
  have hmul := ENNReal.ofReal_mul (p := (K : ℝ))
    (q := dist x y) K.property
  have he' : ENNReal.ofReal (dist (f x) (f y)) ≤
      ENNReal.ofReal ((K : ℝ) * dist x y) := by
    rw [hmul]
    exact he
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg K.property dist_nonneg)).mp he'

private theorem dr7_product_cutoff {n : ℕ} (S : ℝ)
    (hS : 0 < S) (_hS1 : S < 1) :
    ∃ (ζ : PParabolic.Space n × ℝ → ℝ) (L Lspace : NNReal),
      LipschitzWith L ζ ∧
      (∃ (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ),
        ∀ x t, ζ (x,t) = χ x * θ t) ∧
      (∀ t, LipschitzWith Lspace (fun x => ζ (x,t))) ∧
      Lspace = dr7_fixed_spatial_lipschitz (n := n) ∧
      (∀ x, LipschitzWith ((16/S).toNNReal) (fun t => ζ (x,t))) ∧
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧
      (∀ t ∈ Icc (S/16) S,
        tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
          closure {x : PParabolic.Space n | ∀ i, |x i| < (8 : ℝ)}) ∧
      (∀ t, tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        {x : PParabolic.Space n | ∀ i, |x i| < (8 : ℝ)}) ∧
      (∀ x, ζ (x,S/16) = 0) ∧
      (∀ x t, t ≤ S/16 → ζ (x,t) = 0) ∧
      (∀ x t, (∀ i, |x i| < 4) → t ∈ Icc (S/8) S → ζ (x,t) = 1) := by
  let χ : PParabolic.Space n → ℝ := dr7_fixed_spatial_cutoff (n := n)
  let Lχ : NNReal := dr7_fixed_spatial_lipschitz (n := n)
  obtain ⟨hχ,hcχ,hsχ,hχ01,hχ4,hLipχ⟩ :=
    dr7_fixed_spatial_cutoff_spec (n := n)
  let c : ℝ := 16/S
  have hc : 0 < c := by dsimp [c]; positivity
  let C : NNReal := c.toNNReal
  have hC : (C : ℝ) = c := by
    dsimp [C]
    exact Real.coe_toNNReal c hc.le
  let ramp : ℝ → ℝ := fun t => min 1 (max 0 (c*(t-S/16)))
  have hlin : LipschitzWith C (fun t : ℝ => c*(t-S/16)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc
      dist (c*(x-S/16)) (c*(y-S/16)) =
          |c*(x-S/16)-c*(y-S/16)| := Real.dist_eq _ _
      _ = c*|x-y| := by
        rw [show c*(x-S/16)-c*(y-S/16)=c*(x-y) by ring,
          abs_mul, abs_of_pos hc]
      _ = (C : ℝ) * |x-y| := by rw [hC]
      _ = (C : ℝ) * dist x y := by rw [Real.dist_eq]
      _ ≤ (C : ℝ) * dist x y := le_rfl
  have hrampLip : LipschitzWith C ramp :=
    (hlin.const_max 0).const_min 1
  have hramp01 (t : ℝ) : 0 ≤ ramp t ∧ ramp t ≤ 1 := by
    dsimp [ramp]
    constructor <;> simp
  have hrampZero : ramp (S/16) = 0 := by
    simp [ramp]
  have hrampOne {t : ℝ} (ht : t ∈ Icc (S/8) S) : ramp t = 1 := by
    have harg : 1 ≤ c*(t-S/16) := by
      have ht' : S/16 ≤ t-S/16 := by linarith [ht.1]
      dsimp [c]
      field_simp
      nlinarith [ht']
    have harg0 : 0 ≤ c*(t-S/16) := le_trans (by norm_num) harg
    change min 1 (max 0 (c*(t-S/16))) = 1
    rw [max_eq_right harg0, min_eq_left harg]
  let ζ : PParabolic.Space n × ℝ → ℝ := fun z => χ z.1 * ramp z.2
  have hζLip : LipschitzWith (Lχ+C) ζ := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [Real.dist_eq, Prod.dist_eq]
    have hχb := hχ01 z.1
    have hχc := hχ01 w.1
    have hηb := hramp01 z.2
    calc
      |χ z.1*ramp z.2-χ w.1*ramp w.2| =
          |(χ z.1-χ w.1)*ramp z.2 + χ w.1*(ramp z.2-ramp w.2)| := by
            congr 1
            ring
      _ ≤ abs ((χ z.1-χ w.1)*ramp z.2)+
          abs (χ w.1*(ramp z.2-ramp w.2)) := abs_add_le _ _
      _ = (abs (χ z.1-χ w.1) * abs (ramp z.2))+
          (abs (χ w.1) * abs (ramp z.2-ramp w.2)) := by rw [abs_mul,abs_mul]
      _ ≤ (Lχ : ℝ)*dist z.1 w.1 + (C : ℝ)*dist z.2 w.2 := by
          have hχdiff : |χ z.1-χ w.1| ≤ (Lχ : ℝ)*dist z.1 w.1 := by
            simpa only [Real.dist_eq] using lipschitz_dist_bound hLipχ z.1 w.1
          have hηdiff : |ramp z.2-ramp w.2| ≤ (C : ℝ)*dist z.2 w.2 := by
            simpa only [Real.dist_eq] using lipschitz_dist_bound hrampLip z.2 w.2
          have hχabs : |χ w.1| ≤ 1 := abs_le.mpr ⟨by linarith [hχc.1,hχc.2],
            by linarith [hχc.1,hχc.2]⟩
          have hηabs : |ramp z.2| ≤ 1 := abs_le.mpr ⟨by linarith [hηb.1,hηb.2],
            by linarith [hηb.1,hηb.2]⟩
          have hfirst : abs (χ z.1-χ w.1) * abs (ramp z.2) ≤
              (Lχ : ℝ)*dist z.1 w.1 := by
            calc
              _ ≤ abs (χ z.1-χ w.1)*1 :=
                mul_le_mul_of_nonneg_left hηabs (abs_nonneg _)
              _ ≤ (Lχ : ℝ)*dist z.1 w.1 := by simpa using hχdiff
          have hsecond : abs (χ w.1) * abs (ramp z.2-ramp w.2) ≤
              (C : ℝ)*dist z.2 w.2 := by
            calc
              _ ≤ 1*abs (ramp z.2-ramp w.2) :=
                mul_le_mul_of_nonneg_right hχabs (abs_nonneg _)
              _ ≤ (C : ℝ)*dist z.2 w.2 := by simpa using hηdiff
          exact add_le_add hfirst hsecond
      _ ≤ ((Lχ : ℝ)+(C : ℝ))*max (dist z.1 w.1) (dist z.2 w.2) := by
          have hLχ : 0 ≤ (Lχ : ℝ) := Lχ.property
          have hC : 0 ≤ (C : ℝ) := C.property
          calc
            _ ≤ (Lχ : ℝ)*max (dist z.1 w.1) (dist z.2 w.2) +
                (C : ℝ)*max (dist z.1 w.1) (dist z.2 w.2) :=
              add_le_add
                (mul_le_mul_of_nonneg_left (le_max_left _ _) hLχ)
                (mul_le_mul_of_nonneg_left (le_max_right _ _) hC)
            _ = _ := by ring
  refine ⟨ζ,Lχ+C,Lχ,hζLip,⟨χ,ramp,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x t
    rfl
  · intro t
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    have hdiff : |χ x - χ y| ≤ (Lχ:ℝ) * dist x y := by
      simpa only [Real.dist_eq] using lipschitz_dist_bound hLipχ x y
    have hr := hramp01 t
    have habs : |ramp t| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1],hr.2⟩
    calc
      |χ x * ramp t - χ y * ramp t| = |χ x - χ y| * |ramp t| := by
        rw [← sub_mul, abs_mul]
      _ ≤ |χ x - χ y| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ ≤ (Lχ:ℝ)*dist x y := by simpa using hdiff
  · rfl
  · intro x
    apply LipschitzWith.of_dist_le_mul
    intro t s
    rw [Real.dist_eq]
    have hdiff : |ramp t - ramp s| ≤ (C:ℝ) * dist t s := by
      simpa only [Real.dist_eq] using lipschitz_dist_bound hrampLip t s
    have hχ := hχ01 x
    have habs : |χ x| ≤ 1 := abs_le.mpr ⟨by linarith [hχ.1],hχ.2⟩
    calc
      |χ x * ramp t - χ x * ramp s| = |χ x| * |ramp t - ramp s| := by
        rw [← mul_sub, abs_mul]
      _ ≤ (1:ℝ)*((C:ℝ)*dist t s) :=
        mul_le_mul habs hdiff (abs_nonneg _) (by positivity)
      _ = ((16/S).toNNReal:ℝ) * dist t s := by
        have htime : ((16/S).toNNReal:ℝ) = 16/S :=
          Real.coe_toNNReal (16/S) (by positivity)
        have hC' : (C:ℝ) = 16/S := by simpa [c] using hC
        rw [hC', htime.symm]
        ring
  · intro z
    have hχz := hχ01 z.1
    have hηz := hramp01 z.2
    constructor
    · exact mul_nonneg hχz.1 hηz.1
    · calc
        χ z.1 * ramp z.2 ≤ 1 * ramp z.2 :=
          mul_le_mul_of_nonneg_right hχz.2 hηz.1
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hηz.2 (by norm_num)
        _ = 1 := by ring
  · intro t ht
    apply closure_mono
    intro x hx
    have hxχ : χ x ≠ 0 := by
      intro hz
      exact hx (by simp [ζ,hz])
    have hxS : x ∈ tsupport χ :=
      (subset_tsupport χ) (Function.mem_support.mpr hxχ)
    exact hsχ hxS
  · intro t
    have hsupport : Function.support (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        tsupport χ := by
      intro x hx
      have hxχ : χ x ≠ 0 := by
        intro hz
        exact hx (by simp [ζ,hz])
      exact (subset_tsupport χ) (Function.mem_support.mpr hxχ)
    have hclosed : IsClosed (tsupport χ) := hcχ.isClosed
    have htsupport : tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        tsupport χ := by
      change closure (Function.support (fun x : PParabolic.Space n => ζ (x,t))) ⊆
        tsupport χ
      exact closure_minimal hsupport hclosed
    exact htsupport.trans hsχ
  · intro x
    simp [ζ,hrampZero]
  · intro x t ht
    have harg : c*(t-S/16) ≤ 0 := by
      have hdiff : t-S/16 ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos hc.le hdiff
    have hr : ramp t = 0 := by
      dsimp [ramp]
      rw [max_eq_left harg]
      norm_num
    simp [ζ,hr]
  · intro x t hx ht
    have hx4 : χ x = 1 := by simpa [χ] using hχ4 x hx
    simp [ζ,hx4,hrampOne ht]

private theorem dr7_lipschitz_test_derivative_bounds {n : ℕ}
    {ζ : PParabolic.Space n × ℝ → ℝ} {L : NNReal} (hLip : LipschitzWith L ζ) (z : PParabolic.Space n × ℝ) :
    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ (n:ℝ)*(L:ℝ) ∧
    |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ (L:ℝ) := by
  have hDf : ‖fderiv ℝ ζ z‖ ≤ (L:ℝ) := norm_fderiv_le_of_lipschitz ℝ hLip
  have hcoord (i : Fin n) : |fderiv ℝ ζ z (PParabolic.FunctionSpaces.Internal.basisVec i,(0:ℝ))| ≤ (L:ℝ) := by
    have hdir : ‖(PParabolic.FunctionSpaces.Internal.basisVec i,(0:ℝ))‖ ≤ 1 := by simp [PParabolic.FunctionSpaces.Internal.basisVec,Pi.norm_single]
    calc
      |fderiv ℝ ζ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)| =
          ‖fderiv ℝ ζ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ ζ z‖ * ‖(PParabolic.FunctionSpaces.Internal.basisVec i,0)‖ := (fderiv ℝ ζ z).le_opNorm _
      _ ≤ (L:ℝ)*1 := mul_le_mul hDf hdir (norm_nonneg _) (by positivity)
      _ = (L:ℝ) := by ring
  have hspace : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ (n:ℝ)*(L:ℝ) := by
    calc
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ =
          ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ ζ z (PParabolic.FunctionSpaces.Internal.basisVec i,0))‖ := rfl
      _ ≤ ∑ i : Fin n, |fderiv ℝ ζ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)| := PParabolic.FunctionSpaces.Internal.norm_ofVec_le_sum_abs _
      _ ≤ ∑ _i : Fin n, (L:ℝ) := Finset.sum_le_sum fun i _ => hcoord i
      _ = (n:ℝ)*(L:ℝ) := by simp
  have hdir : ‖((0:PParabolic.Space n),(1:ℝ))‖ ≤ 1 := by simp
  have htime' : ‖fderiv ℝ ζ z ((0:PParabolic.Space n),(1:ℝ))‖ ≤ (L:ℝ) := by
    calc
      _ ≤ ‖fderiv ℝ ζ z‖ * ‖((0:PParabolic.Space n),(1:ℝ))‖ := (fderiv ℝ ζ z).le_opNorm _
      _ ≤ (L:ℝ)*1 := mul_le_mul hDf hdir (norm_nonneg _) (by positivity)
      _ = (L:ℝ) := by ring
  exact ⟨hspace,by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,Real.norm_eq_abs] using htime'⟩

private theorem dr7_capped_slice_w11 {n : ℕ} {a b : ℝ} (hab : a < b)
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen
      (⟨2, by norm_num⟩ : PParabolic.Exponent) U v G)
    (hDopen : IsOpen {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)})
    (hDcompact : IsCompact (closure {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)}))
    (hcontain : closure {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} ×ˢ Icc a b ⊆ U)
    (k M : ℝ) (hM : 0 < M) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ w : PParabolic.FunctionSpaces.Internal.W11Function {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)},
        w.toFun = (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-v (x,t))) ∧
        (∀ x i, w.grad x i =
          (if k-M < v (x,t) ∧ v (x,t) < k then -G (x,t) i else 0)) ∧
        AEStronglyMeasurable (fun x => v (x,t))
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)}) := by
  let D : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)}
  have hfinite : volume D < ⊤ := by
    calc
      volume D ≤ volume (closure D) := measure_mono subset_closure
      _ < ⊤ := hDcompact.measure_lt_top
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hfinite.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod
      (volume.restrict (Ioo a b))))
  have hcap := hraw.capped_lower k M hM
  have hsection := hcap.2.2 D hDopen hDcompact a b hab hcontain
  have hbase := hraw.2.2 D hDopen hDcompact a b hab hcontain
  let p2 : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hq : (1:ℝ≥0∞) ≤ p2.q := by norm_num [p2, PParabolic.Exponent.q]
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p2 hsection.value_memLp,
      PParabolic.Analysis.Internal.ae_memLp_sections p2 hsection.gradient_memLp,
      hsection.weakGradient, PParabolic.Analysis.Internal.ae_memLp_sections p2 hbase.value_memLp]
      with t hval2 hgrad2 hweak hbaseval
  let w : PParabolic.FunctionSpaces.Internal.W11Function D :=
    { toFun := fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-v (x,t))
      grad := fun x i =>
        ((if k-M < v (x,t) ∧ v (x,t) < k then -G (x,t) else 0) : PParabolic.HilbertVec n).ofLp i
      memLp := hval2.mono_exponent hq
      gradMemLp := by
        intro i
        have hcoord := hgrad2.eval_piLp i
        exact hcoord.mono_exponent hq
      hasWeakGradient := hweak }
  refine ⟨w, rfl, ?_, hbaseval.1⟩
  intro x i
  by_cases h : k-M < v (x,t) ∧ v (x,t) < k <;> simp [w,h]

private theorem dr7_zero_set_slice_bound {n : ℕ} (hn : 1 ≤ n)
    {a b : ℝ} (hab : a < b) {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen
      (⟨2, by norm_num⟩ : PParabolic.Exponent) U v G)
    (hDopen : IsOpen {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)})
    (hDcompact : IsCompact (closure {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)}))
    (hcontain : closure {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} ×ˢ Icc a b ⊆ U)
    (L β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hhigh : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ENNReal.ofReal β * volume {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} ≤
        volume {x | x ∈ {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} ∧ L < v (x,t)})
    (k M : ℝ) (hM : 0 < M) (hkL : k ≤ L) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ w : PParabolic.FunctionSpaces.Internal.W11Function {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)},
        w.toFun = (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-v (x,t))) ∧
        (∀ x i, w.grad x i =
          (if k-M < v (x,t) ∧ v (x,t) < k then -G (x,t) i else 0)) ∧
        AEStronglyMeasurable (fun x => v (x,t))
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)}) ∧
        (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)},
          |w.toFun x|) ≤ 8*(1+β⁻¹) * ∑ i : Fin n,
            ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)}, |w.grad x i| := by
  let D : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)}
  have hDfinite : volume D < ⊤ := by
    calc
      volume D ≤ volume (closure D) := measure_mono subset_closure
      _ < ⊤ := hDcompact.measure_lt_top
  have hDvolfinite : volume D ≠ ⊤ := hDfinite.ne
  let hDopen' : IsOpen D := by simpa [D] using hDopen
  have hW11 := dr7_capped_slice_w11 hab hraw hDopen hDcompact hcontain k M hM
  filter_upwards [hW11, hhigh] with t ⟨w, hwfun, hwgrad, hvmeas⟩ hhigh_t
  let vRep : PParabolic.Space n → ℝ := hvmeas.mk (fun x => v (x,t))
  have hvRepMeas : Measurable vRep := hvmeas.measurable_mk
  have hvRepAE : (fun x : PParabolic.Space n => v (x,t)) =ᵐ[volume.restrict D] vRep :=
    hvmeas.ae_eq_mk
  let Erep : Set (PParabolic.Space n) := D ∩ {x | L < vRep x}
  have hErepMeas : MeasurableSet Erep :=
    hDopen'.measurableSet.inter (measurableSet_lt measurable_const hvRepMeas)
  have hErepSub : Erep ⊆ D := Set.inter_subset_left
  let Esource : Set (PParabolic.Space n) := {x | x ∈ D ∧ L < v (x,t)}
  have hEae : Erep =ᵐ[volume.restrict D] {x | L < v (x,t)} := by
    filter_upwards [ae_restrict_mem hDopen'.measurableSet, hvRepAE] with x hxD hxv
    apply propext
    change (x ∈ D ∧ L < vRep x) ↔ L < v (x,t)
    rw [hxv]
    simp [hxD]
  have hErepVolume : volume Erep = volume Esource := by
    calc
      volume Erep = (volume.restrict D) Erep := by
        rw [Measure.restrict_apply' hDopen'.measurableSet,
          inter_eq_left.mpr hErepSub]
      _ = (volume.restrict D) {x | L < v (x,t)} := measure_congr hEae
      _ = volume Esource := by
        rw [Measure.restrict_apply' hDopen'.measurableSet]
        congr 1
        ext x
        simp [Esource, and_comm]
  have hEfinite : volume Erep < ⊤ := by
    calc
      volume Erep ≤ volume D := measure_mono hErepSub
      _ < ⊤ := hDfinite
  have hsizeENN : ENNReal.ofReal (β*(volume D).toReal) ≤
      ENNReal.ofReal ((volume Erep).toReal) := by
    calc
      ENNReal.ofReal (β*(volume D).toReal) = ENNReal.ofReal β * volume D := by
        rw [ENNReal.ofReal_mul hβ.le, ENNReal.ofReal_toReal hDvolfinite]
      _ ≤ volume Esource := hhigh_t
      _ = volume Erep := hErepVolume.symm
      _ = ENNReal.ofReal ((volume Erep).toReal) :=
        (ENNReal.ofReal_toReal hEfinite.ne).symm
  have hsize : β*(volume D).toReal ≤ (volume Erep).toReal :=
    (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hsizeENN
  have hEzero : ∀ᵐ x ∂volume.restrict D,
      x ∈ Erep → w.toFun x = 0 := by
    filter_upwards [hEae] with x hx
    intro hxE
    have hxhigh : L < v (x,t) := hx.mp hxE
    rw [hwfun]
    have harg : k-v (x,t) ≤ 0 := by linarith
    simp [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart, max_eq_right harg, hM.le]
  have hzero : ∀ᵐ x ∂volume.restrict Erep, w.toFun x = 0 := by
    filter_upwards [ae_restrict_mem hErepMeas,
      ae_mono (Measure.restrict_mono hErepSub le_rfl) hEzero] with x hxE hx
    exact hx hxE
  have hpoin := PParabolic.Regularity.Internal.dr6_1_zero_set_poincare hn (by norm_num : (0:ℝ)<4)
    hβ hβ1 w Erep hErepMeas hErepSub hsize hzero
  refine ⟨w, hwfun, hwgrad, hvmeas, ?_⟩
  simpa only [D, show (2:ℝ)*4 = 8 by norm_num] using hpoin

private theorem dr7_dr1_inner_energy_bound {n : ℕ} (hn : 1 ≤ n)
    {S : ℝ} (hS : 0 < S) (hS1 : S < 1) :
    ∃ (ζ : PParabolic.Space n × ℝ → ℝ) (Lζ Lspace : NNReal) (E : ℝ),
      LipschitzWith Lζ ζ ∧
      (∃ (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ),
        ∀ x t, ζ (x,t) = χ x * θ t) ∧
      (∀ t, LipschitzWith Lspace (fun x => ζ (x,t))) ∧
      Lspace = dr7_fixed_spatial_lipschitz (n := n) ∧
      (∀ x, LipschitzWith ((16/S).toNNReal) (fun t => ζ (x,t))) ∧
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧
      (∀ t ∈ Icc (S/16) S, tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i| < (8:ℝ)}) ∧
      (∀ t, tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        {x : PParabolic.Space n | ∀ i, |x i| < (8:ℝ)}) ∧
      (∀ x, ζ (x,S/16) = 0) ∧
      (∀ x t, t ≤ S/16 → ζ (x,t) = 0) ∧
      (∀ x t, (∀ i, |x i| < 4) → t ∈ Icc (S/8) S → ζ (x,t) = 1) ∧
      0 < E ∧ ∀ k : ℝ, 0 < k →
      ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith
        (⟨2, by norm_num⟩ : PParabolic.Exponent)
        (PParabolic.spaceTimeCylinder
          {x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} 0 S) v G →
      (∀ᵐ z ∂volume.restrict
        (PParabolic.spaceTimeCylinder
          {x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} 0 S), 0 ≤ v z) →
      (∫⁻ z, ENNReal.ofReal
        (‖if v z < k then -G z else 0‖^(2:ℝ))
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} (S/8) S) ≤
      ENNReal.ofReal (E*k^2) := by
  let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < (16:ℝ)}
  let K8 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < (8:ℝ)}
  let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < (4:ℝ)}
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder K16 0 S
  have hUopen : IsOpen U := by
    have h16 : IsOpen K16 := by
      simpa [K16] using (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact
        (n := n) (R := (16:ℝ)) (by norm_num)).1
    exact h16.prod isOpen_Ioo
  have h8open : IsOpen K8 := by
    simpa [K8] using (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact
      (n := n) (R := (8:ℝ)) (by norm_num)).1
  have h8positive : (0:ℝ) < 8 := by norm_num
  have hK8compact : IsCompact (closure K8) := by
    simpa [K8] using (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact
      (n := n) (R := (8:ℝ)) (by norm_num)).2
  have hK8vol : volume K8 < ⊤ := by
    calc
      volume K8 ≤ volume (closure K8) := measure_mono subset_closure
      _ < ⊤ := hK8compact.measure_lt_top
  let : IsFiniteMeasure (volume.restrict K8) :=
    isFiniteMeasure_restrict.mpr hK8vol.ne
  let : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) S)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 0 S) :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict K8).prod
      (volume.restrict (Ioo (0:ℝ) S))))
  have hUmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 0 S =
      volume.restrict (K8 ×ˢ Ioo (0:ℝ) S) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
      ← Measure.volume_eq_prod]
  have hK8subset : K8 ⊆ K16 := by
    intro x hx i
    exact lt_trans (hx i) (by norm_num)
  have hUsubset : PParabolic.spaceTimeCylinder K8 0 S ⊆ U := by
    intro z hz
    exact ⟨hK8subset hz.1, hz.2⟩
  obtain ⟨ζ,Lζ,Lspace,hζLip,⟨χ,θ,hζproduct⟩,hζspace,_hLspaceFixed,hζtime,hζ01,hζsupportS,
      hζsupportOpen,hζbottomS,hζzero,hζone⟩ :=
    dr7_product_cutoff (n := n) S hS hS1
  have hζsupport : ∀ t ∈ Icc (0:ℝ) S,
      tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆ closure K8 := by
    intro t ht
    by_cases hlow : t ≤ S/16
    · have hfun : (fun x : PParabolic.Space n => ζ (x,t)) = fun _ => 0 := by
        funext x
        exact hζzero x t hlow
      rw [hfun]
      simp
    · apply hζsupportS t ⟨le_of_not_ge hlow,ht.2⟩
  have hζbottom : ∀ x : PParabolic.Space n, ζ (x,0) = 0 := by
    intro x
    exact hζzero x 0 (by linarith [hS])
  have hQ : {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < (8:ℝ)} ×ˢ
      Ioo (0:ℝ) S ⊆ U := by
    intro z hz
    refine ⟨?_,hz.2⟩
    intro i
    have hi := hz.1 i
    have hi' : |z.1 i| < 8 := by simpa using hi
    exact lt_trans hi' (by norm_num)
  let p2 : PParabolic.Exponent := ⟨2, by norm_num⟩
  obtain ⟨Cdr1,hCdr1,hDR1⟩ := PParabolic.Regularity.Internal.dr1_lower_truncation_energy p2 2
    (by norm_num [p2,PParabolic.Exponent.q])
  have hgradBound (z : PParabolic.Space n × ℝ) :
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ (n:ℝ)*(Lζ:ℝ) :=
    (dr7_lipschitz_test_derivative_bounds hζLip z).1
  have htimeBound (z : PParabolic.Space n × ℝ) :
      |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ (Lζ:ℝ) :=
    (dr7_lipschitz_test_derivative_bounds hζLip z).2
  let A : ℝ := ((n:ℝ)*(Lζ:ℝ))^2+(Lζ:ℝ)
  have hA : 0 ≤ A := by positivity
  let μ : Measure (PParabolic.Space n × ℝ) := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 0 S
  have hμuniv : μ Set.univ < ⊤ := by
    dsimp [μ]
    exact IsFiniteMeasure.measure_univ_lt_top
  let E : ℝ := Cdr1*A*(μ Set.univ).toReal+1
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨ζ,Lζ,Lspace,E,hζLip,⟨χ,θ,hζproduct⟩,hζspace,_hLspaceFixed,hζtime,hζ01,hζsupportS,
    hζsupportOpen,hζbottomS,hζzero,hζone,hE,?_⟩
  intro k hk v G hraw hnonneg
  have hnonneg8 : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 0 S,
      0 ≤ v z := by
    rw [hUmeasure]
    exact ae_mono (Measure.restrict_mono hUsubset le_rfl) hnonneg
  have hζsupport' : ∀ t ∈ Icc (0:ℝ) S,
      tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < (8:ℝ)} := by
    simpa [K8,sub_zero] using hζsupport
  have hζbottom' : ∀ x : PParabolic.Space n, ζ (x,0) = 0 := hζbottom
  have hresult := hDR1 n hn U hUopen v G hraw 0 8 0 S k
    (by norm_num) (by linarith) hQ ζ Lζ hζLip hζ01 hζsupport' hζbottom'
  have hineq := hresult.2
  have hnonnegCutoff (z : PParabolic.Space n × ℝ) := hζ01 z
  have hrhsPoint : ∀ᵐ z ∂μ,
      ENNReal.ofReal
        ((max (k-v z) 0)^p2.val * ζ z^(2-p2.val) *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p2.val +
         (max (k-v z) 0)^2 * ζ z^(2-1) *
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|) ≤
      ENNReal.ofReal (k^2*A) := by
    filter_upwards [hnonneg8] with z hz
    have hzeta := hnonnegCutoff z
    have hmax : 0 ≤ max (k-v z) 0 ∧ max (k-v z) 0 ≤ k := by
      constructor
      · exact le_max_right _ _
      · exact max_le (by linarith) (le_of_lt hk)
    have hmaxSq : (max (k-v z) 0)^2 ≤ k^2 := by nlinarith [hmax.2]
    have hspaceSq : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^2 ≤
        ((n:ℝ)*(Lζ:ℝ))^2 := by
      nlinarith [hgradBound z, norm_nonneg (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z)]
    have htimeAbs : |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ (Lζ:ℝ) := htimeBound z
    have htimeNon : 0 ≤ |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| := abs_nonneg _
    have hfirst : (max (k-v z) 0)^2 *
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^2 ≤
        k^2*((n:ℝ)*(Lζ:ℝ))^2 :=
      mul_le_mul hmaxSq hspaceSq (sq_nonneg _) (sq_nonneg _)
    have hsecond : (max (k-v z) 0)^2 * ζ z *
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ k^2*(Lζ:ℝ) := by
      calc
        _ ≤ (max (k-v z) 0)^2 * 1 *
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| := by
              gcongr
              exact hzeta.2
        _ ≤ k^2 * 1 * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| := by
              gcongr
        _ ≤ k^2 * 1 * (Lζ:ℝ) := by gcongr
        _ = k^2*(Lζ:ℝ) := by ring
    have hreal' :
        (max (k-v z) 0)^2 *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^2 +
          (max (k-v z) 0)^2 * ζ z *
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ k^2*A := by
      calc
        _ ≤ k^2*((n:ℝ)*(Lζ:ℝ))^2+k^2*(Lζ:ℝ) := add_le_add hfirst hsecond
        _ = k^2*A := by dsimp [A]; ring
    have hreal :
        (max (k-v z) 0)^p2.val * ζ z^(2-p2.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p2.val +
          (max (k-v z) 0)^2 * ζ z^(2-1) *
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ k^2*A := by
      simpa [p2,PParabolic.Exponent.val,Real.rpow_zero,Real.rpow_one] using hreal'
    exact ENNReal.ofReal_le_ofReal hreal
  have hRHS :
      (∫⁻ z, ENNReal.ofReal
        ((max (k-v z) 0)^p2.val * ζ z^(2-p2.val) *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p2.val +
         (max (k-v z) 0)^2 * ζ z^(2-1) *
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|) ∂μ) ≤
      ENNReal.ofReal (k^2*A) * μ Set.univ := by
    calc
      _ ≤ ∫⁻ _ : PParabolic.Space n × ℝ, ENNReal.ofReal (k^2*A) ∂μ :=
        lintegral_mono_ae hrhsPoint
      _ = ENNReal.ofReal (k^2*A) * μ Set.univ := by simp
  have hgradWhole :
      (∫⁻ z, ENNReal.ofReal
        (ζ z^2 * ‖if v z < k then -G z else 0‖^p2.val) ∂μ) ≤
      ENNReal.ofReal Cdr1 *
        (∫⁻ z, ENNReal.ofReal
          ((max (k-v z) 0)^p2.val * ζ z^(2-p2.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p2.val +
           (max (k-v z) 0)^2 * ζ z^(2-1) *
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|) ∂μ) := by
    have hineqK :
        essSup (fun t => ∫⁻ x in K8,
          ENNReal.ofReal (ζ (x,t)^p2.val * (max (k-v (x,t)) 0)^2))
          (volume.restrict (Ioo (0:ℝ) S)) +
        (∫⁻ z, ENNReal.ofReal
          (ζ z^2 * ‖if v z < k then -G z else 0‖^p2.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 0 S) ≤
        ENNReal.ofReal Cdr1 *
        (∫⁻ z, ENNReal.ofReal
          ((max (k-v z) 0)^p2.val * ζ z^(2-p2.val) *
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p2.val +
           (max (k-v z) 0)^2 * ζ z^(2-1) *
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 0 S) := by
      norm_num [K8,p2,PParabolic.Exponent.val,sub_zero] at hineq ⊢
      exact hineq
    dsimp [μ] at hineqK ⊢
    have hess : 0 ≤ essSup (fun t => ∫⁻ x in K8,
        ENNReal.ofReal (ζ (x,t)^p2.val * (max (k-v (x,t)) 0)^2))
        (volume.restrict (Ioo (0:ℝ) S)) := bot_le
    have hle :
      (∫⁻ z, ENNReal.ofReal
        (ζ z^2 * ‖if v z < k then -G z else 0‖^p2.val) ∂
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 0 S) ≤
      essSup (fun t => ∫⁻ x in K8,
        ENNReal.ofReal (ζ (x,t)^p2.val * (max (k-v (x,t)) 0)^2))
        (volume.restrict (Ioo (0:ℝ) S)) +
      (∫⁻ z, ENNReal.ofReal
        (ζ z^2 * ‖if v z < k then -G z else 0‖^p2.val) ∂
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 0 S) := by
      exact le_add_of_nonneg_left hess
    exact le_trans hle hineqK
  have hgradWhole' :
      (∫⁻ z, ENNReal.ofReal
        (ζ z^2 * ‖if v z < k then -G z else 0‖^(2:ℝ)) ∂μ) ≤
      ENNReal.ofReal Cdr1 * (ENNReal.ofReal (k^2*A) * μ Set.univ) := by
    simpa only [show p2.val = (2:ℝ) by rfl] using
      hgradWhole.trans (mul_le_mul_of_nonneg_left hRHS bot_le)
  let inner : Set (PParabolic.Space n × ℝ) := K4 ×ˢ Ioo (S/8) S
  have hinnerSub : inner ⊆ K8 ×ˢ Ioo (0:ℝ) S := by
    intro z hz
    refine ⟨?_, ⟨?_,hz.2.2⟩⟩
    · intro i
      have h := hz.1 i
      change |z.1 i| < 8
      linarith
    · linarith [hz.2.1]
  have hinnerMeas : MeasurableSet inner := by
    dsimp [inner]
    exact ((PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact
      (n := n) (R := (4:ℝ)) (by norm_num)).1.measurableSet).prod measurableSet_Ioo
  have hmuInner :
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 0 S).restrict inner =
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K4 (S/8) S := by
    exact PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_restrict_inner hinnerSub
  have hgradInner :
      (∫⁻ z, ENNReal.ofReal
        (‖if v z < k then -G z else 0‖^(2:ℝ))
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K4 (S/8) S) ≤
      (∫⁻ z, ENNReal.ofReal
        (ζ z^2 * ‖if v z < k then -G z else 0‖^(2:ℝ)) ∂μ) := by
    rw [← hmuInner]
    calc
      (∫⁻ z, ENNReal.ofReal
          (‖if v z < k then -G z else 0‖^(2:ℝ))
          ∂(PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 0 S).restrict inner) =
        ∫⁻ z, ENNReal.ofReal
          (ζ z^2 * ‖if v z < k then -G z else 0‖^(2:ℝ))
          ∂(PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 0 S).restrict inner := by
            apply lintegral_congr_ae
            filter_upwards [ae_restrict_mem hinnerMeas] with z hz
            rcases hz with ⟨hx,ht⟩
            have hone := hζone z.1 z.2 hx ⟨le_of_lt ht.1,le_of_lt ht.2⟩
            simp [hone]
      _ ≤ ∫⁻ z, ENNReal.ofReal
          (ζ z^2 * ‖if v z < k then -G z else 0‖^(2:ℝ)) ∂μ := by
            apply lintegral_mono' Measure.restrict_le_self
            intro z
            exact le_rfl
  have htoReal :
      ENNReal.ofReal (Cdr1*(k^2*A)*(μ Set.univ).toReal) ≤
        ENNReal.ofReal (E*k^2) := by
    apply ENNReal.ofReal_le_ofReal
    dsimp [E]
    calc
      Cdr1*(k^2*A)*(μ Set.univ).toReal =
          (Cdr1*A*(μ Set.univ).toReal)*k^2 := by ring
      _ ≤ (Cdr1*A*(μ Set.univ).toReal+1)*k^2 :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)) (sq_nonneg k)
  have hproduct :
      ENNReal.ofReal Cdr1 * (ENNReal.ofReal (k^2*A) * μ Set.univ) =
        ENNReal.ofReal (Cdr1*(k^2*A)*(μ Set.univ).toReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hμuniv.ne]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ k^2*A)]
    rw [← ENNReal.ofReal_mul hCdr1.le]
    congr 1
    ring
  exact hgradInner.trans (hgradWhole'.trans (hproduct.le.trans htoReal))

private theorem dr7_level_energy_for_dr87 {n : ℕ} (hn : 1 ≤ n)
    {S : ℝ} (hS : 0 < S) (hS1 : S < 1) :
    ∃ (ζ : PParabolic.Space n × ℝ → ℝ) (Lζ Lspace : NNReal) (Cenergy : ℝ),
      LipschitzWith Lζ ζ ∧
      (∃ (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ),
        ∀ x t, ζ (x,t) = χ x * θ t) ∧
      (∀ t, LipschitzWith Lspace (fun x => ζ (x,t))) ∧
      Lspace = dr7_fixed_spatial_lipschitz (n := n) ∧
      (∀ x, LipschitzWith ((16/S).toNNReal) (fun t => ζ (x,t))) ∧
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧
      (∀ t ∈ Icc (S/16) S, tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i| < (8:ℝ)}) ∧
      (∀ t, tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        {x : PParabolic.Space n | ∀ i, |x i| < (8:ℝ)}) ∧
      (∀ x, ζ (x,S/16) = 0) ∧
      (∀ x t, t ≤ S/16 → ζ (x,t) = 0) ∧
      (∀ x t, (∀ i, |x i| < 4) → t ∈ Icc (S/8) S → ζ (x,t) = 1) ∧
      0 < Cenergy ∧ ∀ k : ℝ, 0 < k →
      ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith
        (⟨2, by norm_num⟩ : PParabolic.Exponent)
        (PParabolic.spaceTimeCylinder
          {x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} 0 S) v G →
      (∀ᵐ z ∂volume.restrict
        (PParabolic.spaceTimeCylinder
          {x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} 0 S), 0 ≤ v z) →
      Integrable (fun z : PParabolic.Space n × ℝ =>
        ‖(if v z < k then -G z else 0)‖^(⟨2, by norm_num⟩ : PParabolic.Exponent).val)
        (volume.restrict (PParabolic.spaceTimeCylinder
          {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} (S/8) S)) ∧
      (∫ z : PParabolic.Space n × ℝ,
        ‖(if v z < k then -G z else 0)‖^(⟨2, by norm_num⟩ : PParabolic.Exponent).val ∂
        volume.restrict (PParabolic.spaceTimeCylinder
          {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} (S/8) S)) ≤
        Cenergy*k^2 * (volume.restrict (PParabolic.spaceTimeCylinder
          {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} (S/8) S)).real Set.univ := by
  classical
  obtain ⟨ζ,Lζ,Lspace,E,hζLip,⟨χ,θ,hζproduct⟩,hζspace,_hLspaceFixed,
      hζtime,hζ01,hζsupportS,hζsupportOpen,hζbottomS,hζzero,hζone,
      hE,hEnergyUniform⟩ := dr7_dr1_inner_energy_bound hn hS hS1
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < (4:ℝ)}
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D (S/8) S
  let μ : Measure (PParabolic.Space n × ℝ) := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (S/8) S
  have hDopen : IsOpen D := by
    simpa [D] using (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact
      (n := n) (R := (4:ℝ)) (by norm_num)).1
  have hDcompact : IsCompact (closure D) := by
    simpa [D] using (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact
      (n := n) (R := (4:ℝ)) (by norm_num)).2
  have hQopen : IsOpen Q := by
    dsimp [Q,PParabolic.spaceTimeCylinder]
    exact hDopen.prod isOpen_Ioo
  have hQbounded : Bornology.IsBounded Q := by
    have hDbounded : Bornology.IsBounded D := by
      exact hDcompact.isBounded.subset subset_closure
    exact hDbounded.prod (Metric.isBounded_Ioo (S/8) S)
  have hQnonempty : ∃ z : PParabolic.Space n × ℝ, z ∈ Q := by
    refine ⟨(0,(S/8+S)/2),?_⟩
    refine ⟨?_,?_⟩
    · intro i
      simp
    · constructor <;> dsimp <;> linarith
  have hQpos : 0 < volume Q := hQopen.measure_pos volume hQnonempty
  have hQfinite : volume Q < ⊤ := hQbounded.measure_lt_top
  have hμeq : μ = volume.restrict Q := by
    dsimp [μ,Q,PParabolic.spaceTimeCylinder]
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,
      ← Measure.volume_eq_prod]
  have hμrealpos : 0 < μ.real Set.univ := by
    change 0 < (μ Set.univ).toReal
    rw [hμeq,Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (ne_comm.mp hQpos.ne) hQfinite.ne
  let Cenergy : ℝ := E / (μ.real Set.univ)
  have hCenergy : 0 < Cenergy := by
    dsimp [Cenergy]
    positivity
  refine ⟨ζ,Lζ,Lspace,Cenergy,hζLip,⟨χ,θ,hζproduct⟩,hζspace,_hLspaceFixed,hζtime,hζ01,hζsupportS,
    hζsupportOpen,hζbottomS,hζzero,hζone,hCenergy,?_⟩
  intro k hk v G hraw hnonneg
  have hlin := hEnergyUniform k hk v G hraw hnonneg
  let T : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    if v z < k then -G z else 0
  have hmeas := (PParabolic.IsWeakSupersolutionWith.Internal.source_cylinder_measurable (hu := hraw) (D := D) (a := S/8) (b := S) (by
    intro z hz
    rcases hz with ⟨hx,ht⟩
    refine ⟨?_,⟨?_,ht.2⟩⟩
    · intro i
      have hx' := hx
      change ∀ i, |z.1 i| < (4:ℝ) at hx'
      exact lt_trans (hx' i) (by norm_num)
    · linarith [hS,ht.1]))
  have hV : AEStronglyMeasurable v μ := by
    simpa [μ] using hmeas.1
  have hG : AEStronglyMeasurable G μ := by
    simpa [μ] using hmeas.2
  have hTset : NullMeasurableSet {z | v z < k} μ :=
    hV.aemeasurable.nullMeasurableSet_preimage measurableSet_Iio
  have hTsm : AEStronglyMeasurable T μ := by
    have heq : T = ({z | v z < k}).indicator (fun z => -G z) := by
      funext z
      by_cases hz : v z < k <;> simp [T,hz]
    rw [heq]
    exact hG.neg.indicator₀ hTset
  have hpowSm : AEStronglyMeasurable (fun z => ‖T z‖^2) μ := by
    have hprod : AEStronglyMeasurable (fun z => ‖T z‖ * ‖T z‖) μ :=
      hTsm.norm.mul hTsm.norm
    simpa only [pow_two] using hprod
  have hpow0 : ∀ᵐ z ∂μ, 0 ≤ ‖T z‖^2 :=
    ae_of_all μ (fun z => sq_nonneg _)
  have hfin : (∫⁻ z, ENNReal.ofReal (‖T z‖^2) ∂μ) < ⊤ := by
    have hbound : (∫⁻ z, ENNReal.ofReal (‖T z‖^2) ∂μ) ≤ ENNReal.ofReal (E*k^2) := by
      simpa [T,μ,Real.rpow_natCast] using hlin
    exact lt_of_le_of_lt hbound (ENNReal.ofReal_lt_top)
  have hInt : Integrable (fun z => ‖T z‖^2) μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_of_nonneg_lintegral_ne_top hpowSm hpow0 hfin.ne
  have hIntReal : Integrable (fun z => ‖T z‖^2) (volume.restrict Q) := by
    rw [← hμeq]
    exact hInt
  let p2 : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hboundENN : ENNReal.ofReal (∫ z, ‖T z‖^2 ∂μ) ≤ ENNReal.ofReal (E*k^2) := by
    calc
      ENNReal.ofReal (∫ z, ‖T z‖^2 ∂μ) =
          ∫⁻ z, ENNReal.ofReal (‖T z‖^2) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hInt hpow0
      _ ≤ ENNReal.ofReal (E*k^2) := by
        simpa [T,μ,Real.rpow_natCast] using hlin
  have hboundReal : (∫ z, ‖T z‖^2 ∂μ) ≤ E*k^2 :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hE.le (sq_nonneg k))).mp hboundENN
  have hpowEq : (fun z => ‖T z‖^(2:ℝ)) = (fun z => ‖T z‖^2) := by
    funext z
    exact Real.rpow_natCast _ 2
  have hIntDR : Integrable (fun z => ‖T z‖^p2.val)
      (volume.restrict Q) := by
    change Integrable (fun z => ‖T z‖^(2:ℝ)) (volume.restrict Q)
    rw [hpowEq]
    exact hIntReal
  have hboundDR : (∫ z, ‖T z‖^p2.val
      ∂volume.restrict Q) ≤ E*k^2 := by
    simpa only [p2,hpowEq,hμeq] using hboundReal
  have hboundSource : (∫ z, ‖T z‖^p2.val
      ∂volume.restrict Q) ≤ Cenergy*k^2*(volume.restrict Q).real Set.univ := by
    calc
      _ ≤ E*k^2 := hboundDR
      _ = Cenergy*k^2*(volume.restrict Q).real Set.univ := by
        have hmass : (volume.restrict Q).real Set.univ = μ.real Set.univ := by
          simp [hμeq]
        rw [hmass]
        have hC : Cenergy*(μ.real Set.univ) = E := by
          dsimp [Cenergy]
          exact div_mul_cancel₀ E (ne_of_gt hμrealpos)
        rw [← hC]
        ring
  refine ⟨?_,?_⟩
  · simpa only [T,Q,D,p2] using hIntDR
  · simpa only [T,Q,D,p2] using hboundSource

private noncomputable def dr7_energy_constant (n : ℕ) (hn : 1 ≤ n) (S : ℝ)
    (hS : 0 < S) (hS1 : S < 1) : ℝ := by
  let hmain := dr7_level_energy_for_dr87 hn hS hS1
  let hζ := Classical.choose_spec hmain
  let hLζ := Classical.choose_spec hζ
  let hLspace := Classical.choose_spec hLζ
  exact Classical.choose hLspace

private theorem dr7_zero_cube_eq_metric_ball {n : ℕ} {r : ℝ} (hr : 0 < r) :
    {x : PParabolic.Space n | ∀ i, |x i| < r} = Metric.ball (0 : PParabolic.Space n) r := by
  ext x
  simp only [Metric.mem_ball, dist_pi_lt_iff hr, Real.dist_eq,
    Pi.zero_apply, sub_zero, mem_ofPred_eq]

private theorem dr7_level_slice_estimate {n : ℕ} (hn : 1 ≤ n)
    {S L beta : ℝ} (hS : 0 < S) (_hS1 : S < 1) (hL : 0 < L)
    (hbeta : 0 < beta) (hbeta1 : beta ≤ 1/2)
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hraw : PParabolic.IsWeakSupersolutionWith
      (⟨2, by norm_num⟩ : PParabolic.Exponent) U v G)
    (hcover : closure (PParabolic.spaceTimeCylinder
      {x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} 0 S) ⊆ U)
    (hhigh : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
      ENNReal.ofReal beta * volume {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} ≤
        volume {x | x ∈ {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} ∧ L < v (x,t)})
    (J : ℕ) :
    ∀ j < J, ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
      (((L / (2:ℝ)^j / 2) *
          (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)).real
            {x | v (x,t) ≤ L / (2:ℝ)^(j+1)} ≤
        (8*(1+beta⁻¹)*(n:ℝ)) *
          ∫ x in {x | L / (2:ℝ)^(j+1) < v (x,t) ∧
            v (x,t) < L / (2:ℝ)^j}, ‖G (x,t)‖
          ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)) ∧
      ((L / (2:ℝ)^j / 2) *
          (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)).real
            {x | v (x,t) < L / (2:ℝ)^(j+1)} ≤
        (8*(1+beta⁻¹)*(n:ℝ)) *
          ∫ x in {x | L / (2:ℝ)^(j+1) ≤ v (x,t) ∧
            v (x,t) < L / (2:ℝ)^j}, ‖G (x,t)‖
          ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4))) ∧
      (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)},
        |PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart
          ((L/(2:ℝ)^j)/2) (L/(2:ℝ)^j-v (x,t))|) ≤
        (8*(1+beta⁻¹)*(n:ℝ)) *
          ∫ x in {x | L/(2:ℝ)^(j+1) < v (x,t) ∧
            v (x,t) < L/(2:ℝ)^j}, ‖G (x,t)‖
          ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4) := by
  classical
  let D4 : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)}
  let D16 : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)}
  let D4closed : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| ≤ (4:ℝ)}
  have hD4open : IsOpen D4 := by
    simpa [D4] using (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact
      (n := n) (R := (4:ℝ)) (by norm_num)).1
  have hD4compact : IsCompact (closure D4) := by
    simpa [D4] using (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact
      (n := n) (R := (4:ℝ)) (by norm_num)).2
  have hD4closedSet : IsClosed D4closed := by
    simp only [D4closed, Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_apply i).abs continuous_const
  have hD4subclosed : D4 ⊆ D4closed := by
    intro x hx i
    exact (hx i).le
  have hclosureD4 : closure D4 ⊆ D4closed :=
    closure_minimal hD4subclosed hD4closedSet
  have hD4to16 : closure D4 ⊆ D16 := by
    intro x hx i
    have hi := hclosureD4 hx i
    change |x i| < 16
    linarith
  have hsourceClosure :
      closure (PParabolic.spaceTimeCylinder D16 0 S) = closure D16 ×ˢ Icc 0 S := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hS.ne]
  have hcover' : closure D16 ×ˢ Icc 0 S ⊆ U := by
    rw [← hsourceClosure]
    exact hcover
  have hcontain : closure D4 ×ˢ Icc 0 S ⊆ U := by
    intro z hz
    exact hcover' ⟨subset_closure (hD4to16 hz.1), hz.2⟩
  have hD4finite : volume D4 < ⊤ := by
    calc
      volume D4 ≤ volume (closure D4) := measure_mono subset_closure
      _ < ⊤ := hD4compact.measure_lt_top
  let : IsFiniteMeasure (volume.restrict D4) :=
    isFiniteMeasure_restrict.mpr hD4finite.ne
  have henergyD : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn
      (⟨2, by norm_num⟩ : PParabolic.Exponent) D4 0 S v G :=
    hraw.1.2.2 D4 hD4open hD4compact 0 S hS hcontain
  have hGsections := PParabolic.Analysis.Internal.ae_memLp_sections (⟨2, by norm_num⟩ : PParabolic.Exponent)
    henergyD.gradient_memLp
  let p2 : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hball : D4 = Metric.ball (0:PParabolic.Space n) 4 := by
    simpa only [D4] using (dr7_zero_cube_eq_metric_ball
      (n := n) (r := (4:ℝ)) (by norm_num))
  let H : ℝ := 8*(1+beta⁻¹)*(n:ℝ)
  have hH : 0 < H := by
    dsimp [H]
    positivity
  intro j hj
  let kj : ℝ := L/(2:ℝ)^j
  have hkj : 0 < kj := by dsimp [kj]; positivity
  have hpow : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have hkjL : kj ≤ L := by
    dsimp [kj]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left hpow hL.le]
  have hlow : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
      ∃ w : PParabolic.FunctionSpaces.Internal.W11Function D4,
        w.toFun = (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (kj/2)
          (kj-v (x,t))) ∧
        (∀ x i, w.grad x i =
          (if kj-(kj/2) < v (x,t) ∧ v (x,t) < kj then -G (x,t) i else 0)) ∧
        AEStronglyMeasurable (fun x => v (x,t))
          (volume.restrict D4) ∧
        (∫ x in D4, |w.toFun x|) ≤ 8*(1+beta⁻¹) * ∑ i : Fin n,
          ∫ x in D4, |w.grad x i| := by
    exact dr7_zero_set_slice_bound hn (by linarith) hraw.1 hD4open
      hD4compact hcontain L beta hbeta (le_trans hbeta1 (by norm_num)) hhigh kj (kj/2)
      (by positivity) hkjL
  filter_upwards [hlow,hGsections] with t ⟨w,hwfun,hwgrad,hvmeas,hPoincare⟩ hGsec
  let μx : Measure (PParabolic.Space n) := volume.restrict D4
  have hμxfinite : IsFiniteMeasure μx := by
    exact isFiniteMeasure_restrict.mpr hD4finite.ne
  let A : Set (PParabolic.Space n) := {x | v (x,t) ≤ kj/2}
  let B : Set (PParabolic.Space n) := {x | kj/2 < v (x,t) ∧ v (x,t) < kj}
  have hA : NullMeasurableSet A μx := by
    exact hvmeas.aemeasurable.nullMeasurableSet_preimage measurableSet_Iic
  have hB : NullMeasurableSet B μx := by
    exact (hvmeas.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi).inter
      (hvmeas.aemeasurable.nullMeasurableSet_preimage measurableSet_Iio)
  let vRep : PParabolic.Space n → ℝ := hvmeas.mk (fun x => v (x,t))
  have hvRepMeas : Measurable vRep := hvmeas.measurable_mk
  have hvRepAE : (fun x : PParabolic.Space n => v (x,t)) =ᵐ[μx] vRep := hvmeas.ae_eq_mk
  let Abar : Set (PParabolic.Space n) := {x | vRep x ≤ kj/2}
  let Bbar : Set (PParabolic.Space n) := {x | kj/2 < vRep x ∧ vRep x < kj}
  have hAbar : MeasurableSet Abar := measurableSet_Iic.preimage hvRepMeas
  have hBbar : MeasurableSet Bbar := by
    exact (measurableSet_Ioi.preimage hvRepMeas).inter
      (measurableSet_Iio.preimage hvRepMeas)
  have hAbarAE : Abar =ᵐ[μx] A := by
    filter_upwards [hvRepAE] with x hx
    apply propext
    change (vRep x ≤ kj/2) ↔ (v (x,t) ≤ kj/2)
    rw [← hx]
  have hBbarAE : Bbar =ᵐ[μx] B := by
    filter_upwards [hvRepAE] with x hx
    apply propext
    change (kj/2 < vRep x ∧ vRep x < kj) ↔
      (kj/2 < v (x,t) ∧ v (x,t) < kj)
    rw [← hx]
  have hAbarMeasure : μx.real Abar = μx.real A := by
    unfold Measure.real
    congr 1
    exact measure_congr hAbarAE
  have hwInt : Integrable w.toFun μx := by
    apply (memLp_one_iff_integrable (μ := μx) (f := w.toFun)).mp
    exact w.memLp
  have hwabsInt : Integrable (fun x => |w.toFun x|) μx := by
    simpa only [Real.norm_eq_abs] using hwInt.norm
  have hAInt : Integrable (Abar.indicator (fun _ => kj/2)) μx :=
    (integrable_const (kj/2)).indicator hAbar
  have hlowPoint : ∀ᵐ x ∂μx,
      Abar.indicator (fun _ => kj/2) x ≤ |w.toFun x| := by
    filter_upwards [hvRepAE] with x hx
    by_cases hxbar : x ∈ Abar
    · rw [Set.indicator_of_mem hxbar, hwfun]
      have harg : kj/2 ≤ kj-v (x,t) := by
        have hx' : v (x,t) ≤ kj/2 := by
          change vRep x ≤ kj/2 at hxbar
          rw [hx]
          exact hxbar
        have harg : kj/2 ≤ kj-v (x,t) := by linarith
        linarith
      have harg0 : 0 ≤ kj-v (x,t) := le_trans (by positivity) harg
      simp [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart, max_eq_left harg0,
        min_eq_left harg, abs_of_pos (by positivity : (0:ℝ)<kj/2)]
    · simp [Set.indicator_of_notMem hxbar, abs_nonneg]
  have hlowIntegral :
      (kj/2) * μx.real A ≤ ∫ x, |w.toFun x| ∂μx := by
    have hmono := integral_mono_ae hAInt hwabsInt hlowPoint
    have hconst :
        (∫ x, Abar.indicator (fun _ => kj/2) x ∂μx) = (kj/2)*μx.real Abar := by
      rw [show (fun x => Abar.indicator (fun _ => kj/2) x) =
          fun x => (kj/2) * Abar.indicator (fun _ => (1:ℝ)) x by
            funext x
            by_cases hx : x ∈ Abar <;> simp [hx]]
      rw [integral_const_mul, integral_indicator₀ hAbar.nullMeasurableSet]
      simp [Measure.real, smul_eq_mul]
    rw [← hAbarMeasure]
    rw [← hconst]
    exact hmono
  have hgrad1 : MemLp (fun x => G (x,t)) 1 μx :=
    hGsec.mono_exponent (by norm_num [p2,PParabolic.Exponent.q])
  have hGint : Integrable (fun x => G (x,t)) μx :=
    MemLp.integrable (Fact.out : (1:ℝ≥0∞) ≤ 1) hgrad1
  have hGnormInt : Integrable (fun x => ‖G (x,t)‖) μx := hGint.norm
  have hBbarInt : Integrable (Bbar.indicator (fun x => ‖G (x,t)‖)) μx :=
    hGnormInt.indicator hBbar
  have hBindicatorAE : Bbar.indicator (fun x => ‖G (x,t)‖) =ᵐ[μx]
      B.indicator (fun x => ‖G (x,t)‖) := by
    filter_upwards [hBbarAE] with x hx
    have hx' : Bbar x ↔ B x := Iff.of_eq hx
    simp only [Set.indicator_apply]
    by_cases hxb : x ∈ Bbar
    · have hxb' : x ∈ B := hx'.mp hxb
      simp [hxb,hxb']
    · have hxb' : x ∉ B := fun hh => hxb (hx'.mpr hh)
      simp [hxb,hxb']
  have hBint : Integrable (B.indicator (fun x => ‖G (x,t)‖)) μx :=
    hBbarInt.congr hBindicatorAE
  have hgradInt (i : Fin n) : Integrable (fun x => w.grad x i) μx := by
    apply (memLp_one_iff_integrable (μ := μx) (f := fun x => w.grad x i)).mp
    exact w.gradMemLp i
  have hgradAbsInt (i : Fin n) : Integrable (fun x => |w.grad x i|) μx :=
    (hgradInt i).abs
  have hcoordG (x : PParabolic.Space n) (i : Fin n) : |G (x,t) i| ≤ ‖G (x,t)‖ := by
    have hsum := PParabolic.HilbertVec.norm_sq_eq_sum_sq (G (x,t))
    have hi := Finset.single_le_sum (fun j _ => sq_nonneg (G (x,t) j))
      (Finset.mem_univ i)
    rw [← hsum] at hi
    have habs : |G (x,t) i|^2 ≤ ‖G (x,t)‖^2 := by
      simpa only [sq_abs] using hi
    nlinarith [abs_nonneg (G (x,t) i), norm_nonneg (G (x,t))]
  have hgradPoint (x : PParabolic.Space n) (i : Fin n) :
      |w.grad x i| ≤ B.indicator (fun x => ‖G (x,t)‖) x := by
    by_cases hg : kj-(kj/2) < v (x,t) ∧ v (x,t) < kj
    · have hband : x ∈ B := by
        dsimp [B]
        constructor <;> nlinarith [hg.1]
      rw [Set.indicator_of_mem hband, hwgrad x i]
      have hif : (if kj-(kj/2) < v (x,t) ∧ v (x,t) < kj
          then -G (x,t) i else 0) = -G (x,t) i := if_pos hg
      rw [hif]
      simpa only [abs_neg] using hcoordG x i
    · rw [hwgrad x i]
      by_cases hb : x ∈ B
      · rw [Set.indicator_of_mem hb]
        simp [hg]
      · rw [Set.indicator_of_notMem hb]
        simp [hg]
  have hgradBound (i : Fin n) :
      (∫ x, |w.grad x i| ∂μx) ≤ ∫ x, B.indicator
        (fun x => ‖G (x,t)‖) x ∂μx :=
    integral_mono_ae (hgradAbsInt i) hBint
      (ae_of_all μx (fun x => hgradPoint x i))
  have hBandIntegral :
      (∫ x, B.indicator (fun x => ‖G (x,t)‖) x ∂μx) =
        ∫ x in B, ‖G (x,t)‖ ∂μx := integral_indicator₀ hB
  let Bclosed : Set (PParabolic.Space n) :=
    {x | kj/2 ≤ v (x,t) ∧ v (x,t) < kj}
  have hBclosed : NullMeasurableSet Bclosed μx := by
    exact (hvmeas.aemeasurable.nullMeasurableSet_preimage measurableSet_Ici).inter
      (hvmeas.aemeasurable.nullMeasurableSet_preimage measurableSet_Iio)
  let BclosedBar : Set (PParabolic.Space n) :=
    {x | kj/2 ≤ vRep x ∧ vRep x < kj}
  have hBclosedBarMeas : MeasurableSet BclosedBar := by
    exact (measurableSet_Ici.preimage hvRepMeas).inter
      (measurableSet_Iio.preimage hvRepMeas)
  have hBclosedBarAE : BclosedBar =ᵐ[μx] Bclosed := by
    filter_upwards [hvRepAE] with x hx
    apply propext
    change (kj/2 ≤ vRep x ∧ vRep x < kj) ↔
      (kj/2 ≤ v (x,t) ∧ v (x,t) < kj)
    rw [← hx]
  have hBclosedBarInt :
      Integrable (BclosedBar.indicator (fun x => ‖G (x,t)‖)) μx :=
    hGnormInt.indicator hBclosedBarMeas
  have hBclosedIndicatorAE :
      (BclosedBar.indicator (fun x => ‖G (x,t)‖)) =ᵐ[μx]
        Bclosed.indicator (fun x => ‖G (x,t)‖) := by
    filter_upwards [hBclosedBarAE] with x hx
    have hx' : BclosedBar x ↔ Bclosed x := Iff.of_eq hx
    simp only [Set.indicator_apply]
    by_cases hxb : x ∈ BclosedBar
    · have hxb' : x ∈ Bclosed := hx'.mp hxb
      simp [hxb,hxb']
    · have hxb' : x ∉ Bclosed := fun hh => hxb (hx'.mpr hh)
      simp [hxb,hxb']
  have hBclosedInt : Integrable (Bclosed.indicator (fun x => ‖G (x,t)‖)) μx :=
    hBclosedBarInt.congr hBclosedIndicatorAE
  have hbandPoint (x : PParabolic.Space n) :
      B.indicator (fun x => ‖G (x,t)‖) x ≤
        Bclosed.indicator (fun x => ‖G (x,t)‖) x := by
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (by
        change kj/2 ≤ v (x,t) ∧ v (x,t) < kj
        exact ⟨le_of_lt hx.1,hx.2⟩)]
    · rw [Set.indicator_of_notMem hx]
      by_cases hxc : x ∈ Bclosed
      · rw [Set.indicator_of_mem hxc]
        exact norm_nonneg _
      · rw [Set.indicator_of_notMem hxc]
  have hbandIntegralLe :
      (∫ x in B, ‖G (x,t)‖ ∂μx) ≤
        ∫ x in Bclosed, ‖G (x,t)‖ ∂μx := by
    have hmono := integral_mono_ae hBint hBclosedInt
      (ae_of_all μx hbandPoint)
    rw [hBandIntegral, integral_indicator₀ hBclosed] at hmono
    exact hmono
  have hsumGrad :
      (∑ i : Fin n, ∫ x in D4, |w.grad x i|) ≤
        (n:ℝ) * ∫ x in B, ‖G (x,t)‖ ∂μx := by
    calc
      _ = ∑ i : Fin n, ∫ x, |w.grad x i| ∂μx := by
        rfl
      _ ≤ ∑ _i : Fin n, ∫ x, B.indicator
          (fun x => ‖G (x,t)‖) x ∂μx := by
        apply Finset.sum_le_sum
        intro i hi
        exact hgradBound i
      _ = (n:ℝ) * ∫ x in B, ‖G (x,t)‖ ∂μx := by
        calc
          _ = ∑ _i : Fin n, ∫ x in B, ‖G (x,t)‖ ∂μx := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hBandIntegral]
          _ = (n:ℝ) * ∫ x in B, ‖G (x,t)‖ ∂μx := by simp
  have hPoincare' :
      (∫ x, |w.toFun x| ∂μx) ≤ 8*(1+beta⁻¹) *
        ∑ i : Fin n, ∫ x in D4, |w.grad x i| := by
    simpa [μx] using hPoincare
  have hresult :
      (kj/2) * μx.real A ≤ H * ∫ x in B, ‖G (x,t)‖ ∂μx := by
    calc
      _ ≤ ∫ x, |w.toFun x| ∂μx := hlowIntegral
      _ ≤ 8*(1+beta⁻¹) *
          ∑ i : Fin n, ∫ x in D4, |w.grad x i| := hPoincare'
      _ ≤ 8*(1+beta⁻¹) * ((n:ℝ) * ∫ x in B, ‖G (x,t)‖ ∂μx) := by
        exact mul_le_mul_of_nonneg_left hsumGrad (by positivity)
      _ = H * ∫ x in B, ‖G (x,t)‖ ∂μx := by
        dsimp [H]
        ring
  have hresultSource :
      (kj/2) * (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)).real
          {x | v (x,t) ≤ kj/2} ≤
        H * ∫ x in {x | kj/2 < v (x,t) ∧ v (x,t) < kj},
          ‖G (x,t)‖ ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4) := by
    simpa only [A,B,μx,hball,PParabolic.FunctionSpaces.spatialMeasure] using hresult
  have hstrictLowMeasure :
      (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)).real
          {x | v (x,t) < kj/2} ≤
        (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)).real
          {x | v (x,t) ≤ kj/2} := by
    have hμmono : μx.real {x | v (x,t) < kj/2} ≤
        μx.real {x | v (x,t) ≤ kj/2} :=
      measureReal_mono (μ := μx) (by
        intro x hx
        change v (x,t) < kj/2 at hx
        exact hx.le) (lt_of_le_of_lt (measure_mono (subset_univ _))
          hμxfinite.measure_univ_lt_top).ne
    simpa only [μx,hball,PParabolic.FunctionSpaces.spatialMeasure] using hμmono
  have hresultOld :
      (kj/2) * (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)).real
          {x | v (x,t) < kj/2} ≤
        H * ∫ x in {x | kj/2 ≤ v (x,t) ∧ v (x,t) < kj},
          ‖G (x,t)‖ ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4) := by
    calc
      _ ≤ (kj/2) * (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)).real
          {x | v (x,t) ≤ kj/2} :=
        mul_le_mul_of_nonneg_left hstrictLowMeasure (by positivity)
      _ ≤ H * ∫ x in {x | kj/2 < v (x,t) ∧ v (x,t) < kj},
          ‖G (x,t)‖ ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4) := hresultSource
      _ ≤ H * ∫ x in {x | kj/2 ≤ v (x,t) ∧ v (x,t) < kj},
          ‖G (x,t)‖ ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4) := by
        apply mul_le_mul_of_nonneg_left _ hH.le
        simpa only [Bclosed,μx,hball,PParabolic.FunctionSpaces.spatialMeasure] using hbandIntegralLe
  have hsourcePoincare :
      (∫ x, |w.toFun x| ∂μx) ≤
        (8*(1+beta⁻¹)*(n:ℝ)) *
          ∫ x in B, ‖G (x,t)‖ ∂μx := by
    calc
      _ ≤ 8*(1+beta⁻¹) *
          ∑ i : Fin n, ∫ x in D4, |w.grad x i| := hPoincare'
      _ ≤ 8*(1+beta⁻¹) *
          ((n:ℝ) * ∫ x in B, ‖G (x,t)‖ ∂μx) :=
        mul_le_mul_of_nonneg_left hsumGrad (by positivity)
      _ = (8*(1+beta⁻¹)*(n:ℝ)) *
          ∫ x in B, ‖G (x,t)‖ ∂μx := by ring
  have hsourcePoincare' :
      (∫ x in D4,
        |PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (kj/2) (kj-v (x,t))|) ≤
        (8*(1+beta⁻¹)*(n:ℝ)) *
          ∫ x in {x | kj/2 < v (x,t) ∧ v (x,t) < kj},
            ‖G (x,t)‖ ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4) := by
    simpa [hwfun, B, μx, hball, PParabolic.FunctionSpaces.spatialMeasure] using hsourcePoincare
  have hnext : L/(2:ℝ)^(j+1) = kj/2 := by
    dsimp [kj]
    rw [pow_succ]
    ring
  refine ⟨?_,?_⟩
  · constructor
    · simpa only [hnext,kj,H] using hresultSource
    · simpa only [hnext,kj,H] using hresultOld
  · simpa only [hnext,kj] using hsourcePoincare'

private theorem dr7_raw_energy_restrict {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hVU : V ⊆ U)
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V u G := by
  refine ⟨hu.1.mono_measure (Measure.restrict_mono hVU le_rfl),
    hu.2.1.mono_measure (Measure.restrict_mono hVU le_rfl),?_⟩
  intro D hD hDc a b hab hbox
  exact hu.2.2 D hD hDc a b hab (hbox.trans hVU)

private theorem dr7_normalized_strict_low_bound {n : ℕ} (hn : 1 ≤ n)
    {S L beta : ℝ} (hS : 0 < S) (hS1 : S < 1) (hL : 0 < L)
    (hbeta : 0 < beta) (hbeta1 : beta ≤ 1/2) :
    ∃ (ζ : PParabolic.Space n × ℝ → ℝ) (Lζ Lspace : NNReal) (H E : ℝ),
      LipschitzWith Lζ ζ ∧
      (∃ (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ),
        ∀ x t, ζ (x,t) = χ x * θ t) ∧
      (∀ t, LipschitzWith Lspace (fun x => ζ (x,t))) ∧
      Lspace = dr7_fixed_spatial_lipschitz (n := n) ∧
      (∀ x, LipschitzWith ((16/S).toNNReal) (fun t => ζ (x,t))) ∧
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧
      (∀ t ∈ Icc (S/16) S, tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i| < (8:ℝ)}) ∧
      (∀ t, tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        {x : PParabolic.Space n | ∀ i, |x i| < (8:ℝ)}) ∧
      (∀ x, ζ (x,S/16) = 0) ∧
      (∀ x t, t ≤ S/16 → ζ (x,t) = 0) ∧
      (∀ x t, (∀ i, |x i| < 4) → t ∈ Icc (S/8) S → ζ (x,t) = 1) ∧
      0 < H ∧ H = 8*(1+beta⁻¹)*(n:ℝ) ∧ 0 < E ∧
      (∀ (hS' : 0 < S) (hS1' : S < 1),
        E = dr7_energy_constant n hn S hS' hS1') ∧
      (∀ (U : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.IsWeakSupersolutionWith
          (⟨2, by norm_num⟩ : PParabolic.Exponent) U v G →
        closure (PParabolic.spaceTimeCylinder
          {x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} 0 S) ⊆ U →
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} ×ˢ Ioo (0:ℝ) S), 0 ≤ v z) →
        ∀ k : ℝ, 0 < k →
          Integrable (fun z => ‖(if v z < k then -G z else 0)‖ ^
              (⟨2, by norm_num⟩ : PParabolic.Exponent).val)
            (volume.restrict (PParabolic.spaceTimeCylinder
              (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)) ∧
          (∫ z, ‖(if v z < k then -G z else 0)‖ ^
              (⟨2, by norm_num⟩ : PParabolic.Exponent).val
              ∂volume.restrict (PParabolic.spaceTimeCylinder
                (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)) ≤
            E*k^2 * (volume.restrict (PParabolic.spaceTimeCylinder
              (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)).real Set.univ) ∧
      ∀ (U : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith
        (⟨2, by norm_num⟩ : PParabolic.Exponent) U v G →
      closure (PParabolic.spaceTimeCylinder
        {x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} 0 S) ⊆ U →
      (∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} ×ˢ Ioo (0:ℝ) S), 0 ≤ v z) →
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
        ENNReal.ofReal beta * volume {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} ≤
          volume {x | x ∈ {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} ∧ L < v (x,t)}) →
      ∀ (J : ℕ), 0 < J →
      let Q : Set (PParabolic.Space n × ℝ) :=
        PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) (S/8) S
      let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
      μ.real {z | v z < L/(2:ℝ)^J} ≤
        (((2*H)^(2:ℝ) * E)/(J:ℝ))^(1/2:ℝ) * μ.real Set.univ := by
  classical
  let hmain := dr7_level_energy_for_dr87 hn hS hS1
  let ζ := Classical.choose hmain
  have hζspec := Classical.choose_spec hmain
  let Lζ := Classical.choose hζspec
  have hLζspec := Classical.choose_spec hζspec
  let Lspace := Classical.choose hLζspec
  have hLspacespec := Classical.choose_spec hLζspec
  let E := Classical.choose hLspacespec
  rcases Classical.choose_spec hLspacespec with
    ⟨hζLip,⟨χ,θ,hζproduct⟩,hζspace,_hLspaceFixed,hζtime,hζ01,
      hζsupportS,hζsupportOpen,hζbottomS,hζzero,hζone,hE,hEnergyUniform⟩
  let Hslice : ℝ := 8*(1+beta⁻¹)*(n:ℝ)
  have hHslice : 0 < Hslice := by dsimp [Hslice]; positivity
  have hEconst : E = dr7_energy_constant n hn S hS hS1 := by
    rfl
  have hEconstAll : ∀ (hS' : 0 < S) (hS1' : S < 1),
      E = dr7_energy_constant n hn S hS' hS1' := by
    intro hS' hS1'
    exact hEconst
  refine ⟨ζ,Lζ,Lspace,Hslice,E,hζLip,⟨χ,θ,hζproduct⟩,hζspace,_hLspaceFixed,hζtime,hζ01,hζsupportS,
    hζsupportOpen,hζbottomS,hζzero,hζone,hHslice,rfl,hE,hEconstAll,?_⟩
  constructor
  · intro U v G hraw hcover hnonneg k hk
    let K16 : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)}
    let W : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder K16 0 S
    have hWopen : IsOpen W := by
      dsimp [W,PParabolic.spaceTimeCylinder]
      exact (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact
        (n := n) (R := (16:ℝ)) (by norm_num)).1.prod isOpen_Ioo
    have hWU : W ⊆ U := by
      intro z hz
      exact hcover (subset_closure hz)
    have hraw16 : PParabolic.IsWeakSupersolutionWith
        (⟨2, by norm_num⟩ : PParabolic.Exponent) W v G :=
      PParabolic.Regularity.Internal.Resolutivity.Regularity.raw_weak_supersolution_restrict_open hWopen hWU hraw
    have hnonneg16 : ∀ᵐ z ∂volume.restrict W, 0 ≤ v z := by
      simpa [W,K16,PParabolic.spaceTimeCylinder] using hnonneg
    have henergy := hEnergyUniform k hk v G hraw16 hnonneg16
    have hD4ball : {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} =
        Metric.ball (0:PParabolic.Space n) 4 :=
      dr7_zero_cube_eq_metric_ball (n := n) (r := (4:ℝ)) (by norm_num)
    simpa only [E,hD4ball, PParabolic.Exponent.val] using henergy
  · intro U v G hraw hcover hnonneg hhigh J hJ
    let K16 : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)}
    let W : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder K16 0 S
    have hWopen : IsOpen W := by
      dsimp [W,PParabolic.spaceTimeCylinder]
      exact (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact
        (n := n) (R := (16:ℝ)) (by norm_num)).1.prod isOpen_Ioo
    have hWU : W ⊆ U := by
      intro z hz
      exact hcover (subset_closure hz)
    have hraw16 : PParabolic.IsWeakSupersolutionWith
        (⟨2, by norm_num⟩ : PParabolic.Exponent) W v G :=
      PParabolic.Regularity.Internal.Resolutivity.Regularity.raw_weak_supersolution_restrict_open hWopen hWU hraw
    have hEnergyBound : ∀ k : ℝ, 0 < k →
        Integrable (fun z => ‖(if v z < k then -G z else 0)‖ ^
            (⟨2, by norm_num⟩ : PParabolic.Exponent).val)
          (volume.restrict (PParabolic.spaceTimeCylinder
            {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} (S/8) S)) ∧
        (∫ z, ‖(if v z < k then -G z else 0)‖ ^
            (⟨2, by norm_num⟩ : PParabolic.Exponent).val ∂volume.restrict
            (PParabolic.spaceTimeCylinder
              {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} (S/8) S)) ≤
          E * k^2 * (volume.restrict (PParabolic.spaceTimeCylinder
            {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} (S/8) S)).real Set.univ := by
      intro k hk
      simpa only [PParabolic.Exponent.val, Real.rpow_natCast] using
        hEnergyUniform k hk v G hraw16 hnonneg
    have hD4ball : {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} =
        Metric.ball (0:PParabolic.Space n) 4 :=
      dr7_zero_cube_eq_metric_ball (n := n) (r := (4:ℝ)) (by norm_num)
    have hSlice := dr7_level_slice_estimate
      hn hS hS1 hL hbeta hbeta1 hraw hcover hhigh J
    have hballSub : Metric.ball (0:PParabolic.Space n) 4 ⊆ K16 := by
      intro x hx
      have hx4 : x ∈ {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} := by
        rw [hD4ball]
        exact hx
      intro i
      exact lt_trans (hx4 i) (by norm_num)
    have hQsub : PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4)
        (S/8) S ⊆ W := by
      intro z hz
      refine ⟨hballSub hz.1,?_⟩
      exact ⟨by linarith [hz.2.1],hz.2.2⟩
    have hrawBall : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen
        (⟨2, by norm_num⟩ : PParabolic.Exponent)
        (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) (S/8) S) v G :=
      dr7_raw_energy_restrict hQsub hraw16.1
    have hnonnegBall : ∀ᵐ z ∂volume.restrict
        (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) (S/8) S),
          0 ≤ v z :=
      ae_mono (Measure.restrict_mono hQsub le_rfl) hnonneg
    have hSliceQ : ∀ j < J, ∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
        (L / (2:ℝ)^j / 2) *
            (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)).real
              {x | v (x,t) < L / (2:ℝ)^(j+1)} ≤
          Hslice * ∫ x in {x | L / (2:ℝ)^(j+1) ≤ v (x,t) ∧
              v (x,t) < L / (2:ℝ)^j}, ‖G (x,t)‖
            ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4) := by
      intro j hj
      have htime : Ioo (S/8) S ⊆ Ioo (0:ℝ) S := by
        intro t ht
        exact ⟨by linarith [ht.1,hS],ht.2⟩
      have hsOld : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
          (L / (2:ℝ)^j / 2) *
              (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)).real
                {x | v (x,t) < L / (2:ℝ)^(j+1)} ≤
            Hslice * ∫ x in {x | L / (2:ℝ)^(j+1) ≤ v (x,t) ∧
                v (x,t) < L / (2:ℝ)^j}, ‖G (x,t)‖
              ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4) := by
        exact (hSlice j hj).mono fun t ht => ht.1.2
      exact ae_mono (Measure.restrict_mono htime le_rfl) hsOld
    let Qcoord : Set (PParabolic.Space n × ℝ) :=
      PParabolic.spaceTimeCylinder {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} (S/8) S
    let Qball : Set (PParabolic.Space n × ℝ) :=
      PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) (S/8) S
    have hQeq : Qcoord = Qball := by
      change PParabolic.spaceTimeCylinder
          {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} (S/8) S =
        PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) (S/8) S
      rw [hD4ball]
    have hEnergy : ∀ j < J,
        Integrable (fun z => ‖(if v z < L/(2:ℝ)^j then -G z else 0)‖ ^
            (⟨2, by norm_num⟩ : PParabolic.Exponent).val)
          (volume.restrict (PParabolic.spaceTimeCylinder
            (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)) ∧
        (∫ z, ‖(if v z < L/(2:ℝ)^j then -G z else 0)‖ ^
            (⟨2, by norm_num⟩ : PParabolic.Exponent).val ∂volume.restrict
            (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)) ≤
          E * (L/(2:ℝ)^j)^((⟨2, by norm_num⟩ : PParabolic.Exponent).val) *
            (volume.restrict (PParabolic.spaceTimeCylinder
              (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)).real Set.univ := by
      intro j hj
      have h := hEnergyBound (L/(2:ℝ)^j) (by positivity)
      have hInt : Integrable (fun z => ‖(if v z < L/(2:ℝ)^j then -G z else 0)‖ ^
          (⟨2, by norm_num⟩ : PParabolic.Exponent).val) (volume.restrict Qball) := by
        rw [← hQeq]
        exact h.1
      have hmass : (volume.restrict Qball).real Set.univ =
          (volume.restrict Qcoord).real Set.univ := by
        rw [← hQeq]
      have hbound : (∫ z, ‖(if v z < L/(2:ℝ)^j then -G z else 0)‖ ^
          (⟨2, by norm_num⟩ : PParabolic.Exponent).val ∂volume.restrict Qball) ≤
          E * (L/(2:ℝ)^j)^((⟨2, by norm_num⟩ : PParabolic.Exponent).val) *
            (volume.restrict Qball).real Set.univ := by
        dsimp [Qball, Qcoord]
        rw [← hD4ball]
        calc
          _ ≤ E * (L/(2:ℝ)^j)^2 *
              (volume.restrict (PParabolic.spaceTimeCylinder
                {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} (S/8) S)).real Set.univ := h.2
          _ = E * (L/(2:ℝ)^j)^((⟨2, by norm_num⟩ : PParabolic.Exponent).val) *
              (volume.restrict (PParabolic.spaceTimeCylinder
                {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} (S/8) S)).real Set.univ := by
            congr 2
            exact (Real.rpow_natCast (L/(2:ℝ)^j) 2).symm
      exact ⟨hInt,hbound⟩
    have hRes := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr87_step1_claim2
      hn (⟨2, by norm_num⟩ : PParabolic.Exponent) (0:PParabolic.Space n) 4 (S/8) S L Hslice E
      (by norm_num) (by linarith) hL hHslice hE J hJ v G hrawBall
      hnonnegBall hSliceQ hEnergy
    have hqdiv : (2:ℝ)/(2-1) = 2 := by norm_num
    have hqone : (1:ℝ)/(2-1) = 1 := by norm_num
    have hqexp : (2-1)/2 = (1:ℝ)/2 := by norm_num
    simpa only [hqdiv,hqone,Real.rpow_one,hqexp] using hRes.2.2

private theorem dr7_strict_to_inclusive_low_bound {n : ℕ}
    {S L beta H E : ℝ} (hS : 0 < S) (hS1 : S < 1) (hL : 0 < L)
    (hH : 0 < H) (hE : 0 < E)
    (hLowAll : ∀ (U : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith
        (⟨2, by norm_num⟩ : PParabolic.Exponent) U v G →
      closure (PParabolic.spaceTimeCylinder
        {x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} 0 S) ⊆ U →
      (∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} ×ˢ Ioo (0:ℝ) S), 0 ≤ v z) →
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
        ENNReal.ofReal beta * volume {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} ≤
          volume {x | x ∈ {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} ∧ L < v (x,t)}) →
      ∀ (J : ℕ), 0 < J →
        let Q : Set (PParabolic.Space n × ℝ) :=
          PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) (S/8) S
        let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
        μ.real {z | v z < L/(2:ℝ)^J} ≤
          (((2*H)^(2:ℝ) * E)/(J:ℝ))^(1/2:ℝ) * μ.real Set.univ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (U : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.IsWeakSupersolutionWith
          (⟨2, by norm_num⟩ : PParabolic.Exponent) U v G →
        closure (PParabolic.spaceTimeCylinder
          {x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} 0 S) ⊆ U →
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} ×ˢ Ioo (0:ℝ) S), 0 ≤ v z) →
        (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
          ENNReal.ofReal beta * volume {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} ≤
            volume {x | x ∈ {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} ∧ L < v (x,t)}) →
        ∀ m : ℕ, 0 < m →
          let Q : Set (PParabolic.Space n × ℝ) :=
            PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) (S/8) S
          let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
          μ.real {z | v z ≤ L/(2:ℝ)^m} ≤ C / (m:ℝ)^(1/2:ℝ) := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) :=
    PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) (S/8) S
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  have hQopen : IsOpen Q := by
    dsimp [Q,PParabolic.spaceTimeCylinder]
    exact Metric.isOpen_ball.prod isOpen_Ioo
  have hQbounded : Bornology.IsBounded Q := by
    dsimp [Q,PParabolic.spaceTimeCylinder]
    exact Metric.isBounded_ball.prod (Metric.isBounded_Ioo (S/8) S)
  have hQnonempty : ∃ z : PParabolic.Space n × ℝ, z ∈ Q := by
    refine ⟨(0,(S/8+S)/2),?_⟩
    refine ⟨Metric.mem_ball.mpr (by simp),?_⟩
    constructor <;> dsimp <;> linarith
  have hQpos : 0 < volume Q := hQopen.measure_pos volume hQnonempty
  have hQfinite : volume Q < ⊤ := hQbounded.measure_lt_top
  have hμfinite : μ Set.univ < ⊤ := by
    rw [show μ Set.univ = volume Q by simp [μ]]
    exact hQfinite
  have hμrealpos : 0 < μ.real Set.univ := by
    change 0 < (μ Set.univ).toReal
    rw [show μ Set.univ = volume Q by simp [μ]]
    exact ENNReal.toReal_pos (ne_comm.mp hQpos.ne) hQfinite.ne
  let A : ℝ := (2*H)^(2:ℝ) * E
  have hA : 0 < A := by dsimp [A]; positivity
  let C : ℝ := (1+Real.sqrt (2*A)) * μ.real Set.univ
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro U v G hraw hcover hnonneg hhigh m hm
  have hμdef : (volume.restrict Q).real Set.univ = μ.real Set.univ := by rfl
  by_cases hmone : m = 1
  · subst m
    have hmono : μ.real {z | v z ≤ L/(2:ℝ)^1} ≤ μ.real Set.univ := by
      change (μ {z | v z ≤ L/(2:ℝ)^1}).toReal ≤ (μ Set.univ).toReal
      apply ENNReal.toReal_mono hμfinite.ne
      exact measure_mono (Set.subset_univ _)
    have hcoeff : 1 ≤ 1+Real.sqrt (2*A) := by
      nlinarith [Real.sqrt_nonneg (2*A)]
    have hmu : 0 ≤ μ.real Set.univ := le_of_lt hμrealpos
    have hCbig : μ.real Set.univ ≤ C := by
      dsimp [C]
      nlinarith [mul_le_mul_of_nonneg_right hcoeff hmu]
    simpa [C] using hmono.trans hCbig
  · have hm2 : 2 ≤ m := by omega
    have hmpos : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hmonepos : 0 < (m:ℝ)-1 := by
      have hm2' : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm2
      linarith
    have hratio : (m:ℝ) ≤ 2*((m:ℝ)-1) := by
      have hm2' : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm2
      linarith
    have hfrac : A/((m:ℝ)-1) ≤ (2*A)/(m:ℝ) := by
      apply (div_le_div_iff₀ hmonepos hmpos).2
      calc
        A*(m:ℝ) ≤ A*(2*((m:ℝ)-1)) :=
          mul_le_mul_of_nonneg_left hratio hA.le
        _ = (2*A)*((m:ℝ)-1) := by ring
    have hpow : (2:ℝ)^m = (2:ℝ)^(m-1)*2 := by
      calc
        (2:ℝ)^m = (2:ℝ)^(m-1+1) := by congr 1; omega
        _ = (2:ℝ)^(m-1)*2 := by rw [pow_succ]
    have hthreshold : L/(2:ℝ)^m < L/(2:ℝ)^(m-1) := by
      rw [hpow]
      have hd : 0 < (2:ℝ)^(m-1) := by positivity
      have hratio : L / ((2:ℝ)^(m-1)*2) = (L/(2:ℝ)^(m-1))/2 := by
        field_simp [ne_of_gt hd]
      rw [hratio]
      exact div_lt_self (div_pos hL hd) (by norm_num)
    have hsubset : {z : PParabolic.Space n × ℝ | v z ≤ L/(2:ℝ)^m} ⊆
        {z | v z < L/(2:ℝ)^(m-1)} := by
      intro z hz
      exact lt_of_le_of_lt hz hthreshold
    have hstrict := hLowAll U v G hraw hcover hnonneg hhigh
      (m-1) (by omega)
    have hstrictBound : μ.real {z | v z < L/(2:ℝ)^(m-1)} ≤
        (((2*H)^(2:ℝ)*E)/((m-1:ℕ):ℝ))^(1/2:ℝ)*μ.real Set.univ := by
      simpa [Q,μ] using hstrict
    have hmono : μ.real {z | v z ≤ L/(2:ℝ)^m} ≤
        μ.real {z | v z < L/(2:ℝ)^(m-1)} := by
      change (μ {z | v z ≤ L/(2:ℝ)^m}).toReal ≤
        (μ {z | v z < L/(2:ℝ)^(m-1)}).toReal
      apply ENNReal.toReal_mono ?_ (measure_mono hsubset)
      exact ne_of_lt (lt_of_le_of_lt
        (measure_mono (Set.subset_univ _)) hμfinite)
    have hroot : (A/((m:ℝ)-1))^(1/2:ℝ) ≤
        (2*A/(m:ℝ))^(1/2:ℝ) :=
      Real.rpow_le_rpow (div_nonneg hA.le hmonepos.le) hfrac (by norm_num)
    have hmcast : ((m-1:ℕ):ℝ) = (m:ℝ)-1 := by
      have hcast : ((m-1:ℕ):ℝ)+1 = (m:ℝ) := by
        exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ m))
      linarith
    have hboundRoot :
        ((2*A)/(m:ℝ))^(1/2:ℝ) ≤ Real.sqrt (2*A)/Real.sqrt (m:ℝ) := by
      rw [← Real.sqrt_eq_rpow ((2*A)/(m:ℝ))]
      apply Real.sqrt_le_iff.mpr
      constructor
      · exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · have hnum : Real.sqrt (2*A)^2 = 2*A := Real.sq_sqrt (by positivity)
        have hden : Real.sqrt (m:ℝ)^2 = (m:ℝ) := Real.sq_sqrt hmpos.le
        have hdiv : (Real.sqrt (2*A)/Real.sqrt (m:ℝ))^2 = (2*A)/(m:ℝ) := by
          rw [div_pow,hnum,hden]
        rw [hdiv]
    have hrootBound :
        ((A/((m:ℝ)-1))^(1/2:ℝ)) ≤ Real.sqrt (2*A)/Real.sqrt (m:ℝ) :=
      hroot.trans hboundRoot
    have hmulBound :
        ((A/((m:ℝ)-1))^(1/2:ℝ))*μ.real Set.univ ≤
          (Real.sqrt (2*A)/Real.sqrt (m:ℝ))*μ.real Set.univ :=
      mul_le_mul_of_nonneg_right hrootBound hμrealpos.le
    have hCroot :
        (Real.sqrt (2*A)/Real.sqrt (m:ℝ))*μ.real Set.univ ≤
          C/(m:ℝ)^(1/2:ℝ) := by
      have hsqrtm : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.2 hmpos
      have hsqrtmEq : Real.sqrt (m:ℝ) = (m:ℝ)^(1/2:ℝ) := Real.sqrt_eq_rpow _
      rw [← hsqrtmEq]
      dsimp [C]
      have hcoef : Real.sqrt (2*A) ≤ 1+Real.sqrt (2*A) := by
        linarith
      have hcoefμ : Real.sqrt (2*A)*μ.real Set.univ ≤
          (1+Real.sqrt (2*A))*μ.real Set.univ :=
        mul_le_mul_of_nonneg_right hcoef hμrealpos.le
      calc
        (Real.sqrt (2*A)/Real.sqrt (m:ℝ))*μ.real Set.univ =
            (Real.sqrt (2*A)*μ.real Set.univ)/Real.sqrt (m:ℝ) := by ring
        _ ≤ ((1+Real.sqrt (2*A))*μ.real Set.univ)/Real.sqrt (m:ℝ) :=
          div_le_div_of_nonneg_right hcoefμ (le_of_lt hsqrtm)
    calc
      μ.real {z | v z ≤ L/(2:ℝ)^m} ≤
          μ.real {z | v z < L/(2:ℝ)^(m-1)} := hmono
      _ ≤ (((2*H)^(2:ℝ)*E)/((m-1:ℕ):ℝ))^(1/2:ℝ)*μ.real Set.univ := hstrictBound
      _ = (A/((m:ℝ)-1))^(1/2:ℝ)*μ.real Set.univ := by
        simp only [A,hmcast]
      _ ≤ (Real.sqrt (2*A)/Real.sqrt (m:ℝ))*μ.real Set.univ := hmulBound
      _ ≤ C/(m:ℝ)^(1/2:ℝ) := hCroot

private theorem dr7_level_truncation_family {n : ℕ} (hn : 1 ≤ n)
    {S L beta : ℝ} (hS : 0 < S) (hS1 : S < 1) (hL : 0 < L)
    (hbeta : 0 < beta) (hbeta1 : beta ≤ 1/2)
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hraw : PParabolic.IsWeakSupersolutionWith
      (⟨2, by norm_num⟩ : PParabolic.Exponent) U v G)
    (hcover : closure (PParabolic.spaceTimeCylinder
      {x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} 0 S) ⊆ U)
    (hhigh : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
      ENNReal.ofReal beta * volume {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} ≤
        volume {x | x ∈ {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} ∧ L < v (x,t)}) :
    ∀ j : ℕ, ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
      ∃ w : PParabolic.FunctionSpaces.Internal.W11Function {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)},
        w.toFun = (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart
          ((L/(2:ℝ)^j)/2) (L/(2:ℝ)^j-v (x,t))) ∧
        (∀ x i, w.grad x i =
          (if L/(2:ℝ)^(j+1) < v (x,t) ∧ v (x,t) < L/(2:ℝ)^j
            then -G (x,t) i else 0)) ∧
        AEStronglyMeasurable (fun x => v (x,t))
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)}) ∧
        (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)}, |w.toFun x|) ≤
          8*(1+beta⁻¹) * ∑ i : Fin n,
            ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)}, |w.grad x i| ∧
        ∀ x, L < v (x,t) → w.toFun x = 0 := by
  classical
  let D4 : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)}
  let D16 : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)}
  have hD4open : IsOpen D4 := by
    simpa [D4] using (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact
      (n := n) (R := (4:ℝ)) (by norm_num)).1
  have hD4compact : IsCompact (closure D4) := by
    simpa [D4] using (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact
      (n := n) (R := (4:ℝ)) (by norm_num)).2
  have hD16open : IsOpen D16 := by
    simpa [D16] using (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact
      (n := n) (R := (16:ℝ)) (by norm_num)).1
  have hD16compact : IsCompact (closure D16) := by
    simpa [D16] using (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact
      (n := n) (R := (16:ℝ)) (by norm_num)).2
  have hD4to16 : closure D4 ⊆ D16 := by
    have hclosed : IsClosed {x : PParabolic.Space n | ∀ i, |x i| ≤ (4:ℝ)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i =>
        isClosed_le (continuous_apply i).abs continuous_const
    have hsub : D4 ⊆ {x : PParabolic.Space n | ∀ i, |x i| ≤ (4:ℝ)} := by
      intro x hx i
      exact (hx i).le
    intro x hx i
    have hi : |x i| ≤ 4 := (closure_minimal hsub hclosed) hx i
    change |x i| < 16
    linarith
  have hsourceClosure :
      closure (PParabolic.spaceTimeCylinder D16 0 S) = closure D16 ×ˢ Icc 0 S := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hS.ne]
  have hcontain : closure D4 ×ˢ Icc 0 S ⊆ U := by
    have hcover' : closure D16 ×ˢ Icc 0 S ⊆ U := by
      rw [← hsourceClosure]
      exact hcover
    intro z hz
    exact hcover' ⟨subset_closure (hD4to16 hz.1),hz.2⟩
  intro j
  let kj : ℝ := L/(2:ℝ)^j
  have hkj : 0 < kj := by dsimp [kj]; positivity
  have hkjL : kj ≤ L := by
    dsimp [kj]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) : (1:ℝ) ≤ (2:ℝ)^j) hL.le]
  have hlow := dr7_zero_set_slice_bound hn (by linarith) hraw.1
    hD4open hD4compact hcontain L beta hbeta
    (le_trans hbeta1 (by norm_num)) hhigh kj (kj/2) (by positivity) hkjL
  filter_upwards [hlow] with t ⟨w,hwfun,hwgrad,hvmeas,hPoincare⟩
  refine ⟨w,hwfun,?_,hvmeas,hPoincare,?_⟩
  · intro x i
    have hnext : L/(2:ℝ)^(j+1) = kj/2 := by
      dsimp [kj]
      rw [pow_succ]
      ring
    have hhalf : kj-kj/2 = kj/2 := by ring
    simpa only [hnext,hhalf,kj] using hwgrad x i
  · intro x hx
    rw [hwfun]
    have harg : kj-v (x,t) ≤ 0 := by
      dsimp [kj] at hkjL
      linarith
    simp [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart, max_eq_right harg,
      (by positivity : 0 ≤ kj/2)]

private theorem dr7_memLp_bound_finite {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (f : α → ℝ)
    (hf : AEStronglyMeasurable f μ) (C : ℝ)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : MemLp f 1 μ :=
  MemLp.of_bound hf C hbound

private theorem dr7_integrated_open_band_step {n : ℕ}
    {S L H E : ℝ} (hL : 0 < L) (hH : 0 < H)
    {v : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen
      (⟨2, by norm_num⟩ : PParabolic.Exponent)
      (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)
      v G)
    (hSlice : ∀ (J : ℕ), ∀ j < J, ∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
      (L / (2:ℝ)^j / 2) *
          (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)).real
            {x | v (x,t) ≤ L / (2:ℝ)^(j+1)} ≤
        H * ∫ x in {x | L / (2:ℝ)^(j+1) < v (x,t) ∧
            v (x,t) < L / (2:ℝ)^j}, ‖G (x,t)‖
            ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4))
    (hEnergy : ∀ (J : ℕ), ∀ j < J,
      Integrable (fun z => ‖(if v z < L/(2:ℝ)^j then -G z else 0)‖^2)
        (volume.restrict (PParabolic.spaceTimeCylinder
          (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)) ∧
      (∫ z, ‖(if v z < L/(2:ℝ)^j then -G z else 0)‖^2
        ∂volume.restrict (PParabolic.spaceTimeCylinder
          (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)) ≤
        E * (L/(2:ℝ)^j)^2 *
          (volume.restrict (PParabolic.spaceTimeCylinder
            (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)).real Set.univ) :
    ∀ (m j : ℕ), j < m →
      (volume.restrict (PParabolic.spaceTimeCylinder
        (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)).real
          {z | v z ≤ L/(2:ℝ)^m} ≤
        (2*H*(E * (volume.restrict (PParabolic.spaceTimeCylinder
          (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)).real Set.univ)^(1/2:ℝ)) *
          ((volume.restrict (PParabolic.spaceTimeCylinder
            (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)).real
            {z | L/(2:ℝ)^(j+1) < v z ∧ v z < L/(2:ℝ)^j})^(1/2:ℝ) := by
  classical
  intro m j hj
  let Q : Set (PParabolic.Space n × ℝ) :=
    PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) (S/8) S
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let μx : Measure (PParabolic.Space n) := PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)
  let μt : Measure ℝ := volume.restrict (Ioo (S/8) S)
  let μprod : Measure (PParabolic.Space n × ℝ) := μx.prod μt
  let kj : ℝ := L/(2:ℝ)^j
  let knext : ℝ := L/(2:ℝ)^(j+1)
  let A : Set (PParabolic.Space n × ℝ) := {z | v z ≤ knext}
  let B : Set (PParabolic.Space n × ℝ) :=
    {z | knext < v z ∧ v z < kj}
  let T : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    fun z => if v z < kj then -G z else 0
  have hQbounded : Bornology.IsBounded Q := by
    dsimp [Q, PParabolic.spaceTimeCylinder]
    exact Metric.isBounded_ball.prod (Metric.isBounded_Ioo (S/8) S)
  have hμfinite : IsFiniteMeasure μ := by
    apply isFiniteMeasure_restrict.mpr
    exact hQbounded.measure_lt_top.ne
  have hkj : 0 < kj := by dsimp [kj]; positivity
  have hknext : 0 < knext := by dsimp [knext]; positivity
  have hknextkj : knext < kj := by
    dsimp [knext,kj]
    rw [pow_succ]
    have hp : 0 < (2:ℝ)^j := by positivity
    have hratio : L / ((2:ℝ)^j * 2) = (L/(2:ℝ)^j)/2 := by
      field_simp [ne_of_gt hp]
    rw [hratio]
    exact div_lt_self (by positivity) (by norm_num)
  have hV : AEStronglyMeasurable v μ := by
    simpa only [μ,Q] using hraw.1
  have hA : NullMeasurableSet A μ :=
    hV.aemeasurable.nullMeasurableSet_preimage measurableSet_Iic
  have hB : NullMeasurableSet B μ := by
    apply NullMeasurableSet.inter
    · exact hV.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
    · exact hV.aemeasurable.nullMeasurableSet_preimage measurableSet_Iio
  have hAindicator : Integrable (A.indicator (fun _ => (1:ℝ))) μ := by
    have hsm : AEStronglyMeasurable (A.indicator (fun _ => (1:ℝ))) μ :=
      aestronglyMeasurable_const.indicator₀ hA
    have hbound : ∀ᵐ z ∂μ,
        ‖A.indicator (fun _ => (1:ℝ)) z‖ ≤ 1 := by
      filter_upwards [] with z
      by_cases hz : z ∈ A <;> simp [hz]
    have hmem : MemLp (A.indicator (fun _ => (1:ℝ))) 1 μ :=
      @dr7_memLp_bound_finite _ _ μ hμfinite _ hsm 1 hbound
    exact hmem.integrable (by norm_num)
  have hBindicator : Integrable (B.indicator (fun _ => (1:ℝ))) μ := by
    have hsm : AEStronglyMeasurable (B.indicator (fun _ => (1:ℝ))) μ :=
      aestronglyMeasurable_const.indicator₀ hB
    have hbound : ∀ᵐ z ∂μ,
        ‖B.indicator (fun _ => (1:ℝ)) z‖ ≤ 1 := by
      filter_upwards [] with z
      by_cases hz : z ∈ B <;> simp [hz]
    have hmem : MemLp (B.indicator (fun _ => (1:ℝ))) 1 μ :=
      @dr7_memLp_bound_finite _ _ μ hμfinite _ hsm 1 hbound
    exact hmem.integrable (by norm_num)
  have hEnergyT : Integrable (fun z => ‖T z‖^2) μ := by
    simpa only [T,μ,Q] using (hEnergy m j hj).1
  have hT0 : ∀ᵐ z ∂μ, 0 ≤ ‖T z‖^2 := by
    filter_upwards [] with z
    exact sq_nonneg _
  have hB0 : ∀ᵐ z ∂μ, 0 ≤ B.indicator (fun _ => (1:ℝ)) z := by
    filter_upwards [] with z
    by_cases hz : z ∈ B <;> simp [hz]
  have hBandIntegrable : Integrable (B.indicator (fun z => ‖G z‖)) μ := by
    have hpow := PParabolic.Regularity.Internal.LocalEnergy.Entropy.integrable_rpow_mul_rpow
      (μ := μ) (f := fun z => ‖T z‖^2)
      (g := B.indicator (fun _ => (1:ℝ))) (a := (1:ℝ)/2)
      (by norm_num) (by norm_num) hT0 hB0 hEnergyT hBindicator
    have hExp : 0 < 1-(1:ℝ)/2 := by norm_num
    have heq : (fun z => (‖T z‖^2)^(1/2:ℝ) *
        (B.indicator (fun _ : PParabolic.Space n × ℝ => (1:ℝ)) z)^(1-(1:ℝ)/2)) =ᵐ[μ]
        B.indicator (fun z => ‖G z‖) := by
      filter_upwards [] with z
      by_cases hz : z ∈ B
      · have hlt : v z < kj := hz.2
        have hTz : T z = -G z := by simp [T,hlt]
        rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz,hTz,norm_neg]
        have hpow : (‖G z‖^2)^(1/2:ℝ) = ‖G z‖ := by
          rw [← Real.sqrt_eq_rpow (‖G z‖^2), Real.sqrt_sq_eq_abs,
            abs_of_nonneg (norm_nonneg (G z))]
        rw [hpow]
        norm_num
      · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem hz]
        rw [Real.zero_rpow hExp.ne']
        simp
    exact hpow.congr heq
  let f : PParabolic.Space n × ℝ → ℝ := fun z => (kj/2) * A.indicator (fun _ => (1:ℝ)) z
  let q : PParabolic.Space n × ℝ → ℝ := fun z => H * B.indicator (fun z => ‖G z‖) z
  have hf : Integrable f μ := hAindicator.const_mul (kj/2)
  have hq : Integrable q μ := hBandIntegrable.const_mul H
  have hprod : μprod = μ := by
    dsimp only [μprod,μx,μt,μ,Q,PParabolic.FunctionSpaces.spatialMeasure]
    rw [PParabolic.spaceTimeCylinder, Measure.prod_restrict,
      ← Measure.volume_eq_prod]
  have hVprod : AEStronglyMeasurable v μprod := by
    rw [hprod]
    exact hraw.1
  have hfprod : Integrable f μprod := by rw [hprod]; exact hf
  have hqprod : Integrable q μprod := by rw [hprod]; exact hq
  have hVsections := hVprod.prodMk_right
  have hle : ∀ᵐ t ∂μt, (∫ x, f (x,t) ∂μx) ≤ ∫ x, q (x,t) ∂μx := by
    filter_upwards [hSlice m j hj,hVsections] with t hs hv
    let Asec : Set (PParabolic.Space n) := {x | v (x,t) ≤ knext}
    let Bsec : Set (PParabolic.Space n) := {x | knext < v (x,t) ∧ v (x,t) < kj}
    have hAsec : NullMeasurableSet Asec μx :=
      hv.aemeasurable.nullMeasurableSet_preimage measurableSet_Iic
    have hBsec : NullMeasurableSet Bsec μx := by
      apply NullMeasurableSet.inter
      · exact hv.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
      · exact hv.aemeasurable.nullMeasurableSet_preimage measurableSet_Iio
    have hleft : (∫ x, f (x,t) ∂μx) = (kj/2)*μx.real Asec := by
      change (∫ x, (kj/2)*A.indicator (fun _ => (1:ℝ)) (x,t) ∂μx) = _
      rw [integral_const_mul]
      congr 1
      calc
        (∫ x, A.indicator (fun _ => (1:ℝ)) (x,t) ∂μx) =
            ∫ x in Asec, (1:ℝ) ∂μx := by
          calc
            _ = ∫ x, Asec.indicator (fun _ => (1:ℝ)) x ∂μx := by
              apply integral_congr_ae
              filter_upwards [] with x
              change (if v (x,t) ≤ knext then (1:ℝ) else 0) =
                (if v (x,t) ≤ knext then (1:ℝ) else 0)
              rfl
            _ = _ := integral_indicator₀ hAsec
        _ = μx.real Asec := by simp [Measure.real,smul_eq_mul]
    have hright : (∫ x, q (x,t) ∂μx) =
        H * ∫ x in Bsec, ‖G (x,t)‖ ∂μx := by
      change (∫ x, H*B.indicator (fun z => ‖G z‖) (x,t) ∂μx) = _
      rw [integral_const_mul]
      congr 1
      rw [← integral_indicator₀ hBsec]
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, B, Bsec]
    rw [hleft,hright]
    simpa [Asec,Bsec,kj,knext,μx,PParabolic.FunctionSpaces.spatialMeasure] using hs
  have hfi := hfprod.integral_prod_right
  have hqi := hqprod.integral_prod_right
  have hprodle : (∫ z, f z ∂μprod) ≤ ∫ z, q z ∂μprod := by
    calc
      _ = ∫ t, ∫ x, f (x,t) ∂μx ∂μt := integral_prod_symm _ hfprod
      _ ≤ ∫ t, ∫ x, q (x,t) ∂μx ∂μt := integral_mono_ae hfi hqi hle
      _ = _ := (integral_prod_symm _ hqprod).symm
  have hleftGlobal : (∫ z, f z ∂μ) = (kj/2)*μ.real A := by
    change (∫ z, (kj/2)*A.indicator (fun _ => (1:ℝ)) z ∂μ) = _
    rw [integral_const_mul,integral_indicator₀ hA]
    simp [Measure.real,smul_eq_mul]
  have hrightGlobal : (∫ z, q z ∂μ) = H*∫ z in B, ‖G z‖ ∂μ := by
    change (∫ z, H*B.indicator (fun z => ‖G z‖) z ∂μ) = _
    rw [integral_const_mul,integral_indicator₀ hB]
  rw [hprod] at hprodle
  rw [hleftGlobal,hrightGlobal] at hprodle
  have hlowIntegrated : (kj/2)*μ.real A ≤ H*∫ z in B, ‖G z‖ ∂μ := hprodle
  have hHolder := PParabolic.Regularity.Internal.LocalEnergy.Entropy.integral_rpow_mul_rpow_le
    (μ := μ) (f := fun z => ‖T z‖^2)
    (g := B.indicator (fun _ : PParabolic.Space n × ℝ => (1:ℝ)))
    (a := (1:ℝ)/2) (by norm_num) (by norm_num) hT0 hB0 hEnergyT hBindicator
  have hHolderEq : (∫ z, (‖T z‖^2)^(1/2:ℝ) *
      (B.indicator (fun _ : PParabolic.Space n × ℝ => (1:ℝ)) z)^(1-(1:ℝ)/2) ∂μ) =
        ∫ z in B, ‖G z‖ ∂μ := by
    have hExp : 0 < 1-(1:ℝ)/2 := by norm_num
    have heq : (fun z => (‖T z‖^2)^(1/2:ℝ) *
        (B.indicator (fun _ : PParabolic.Space n × ℝ => (1:ℝ)) z)^(1-(1:ℝ)/2)) =ᵐ[μ]
        B.indicator (fun z => ‖G z‖) := by
      filter_upwards [] with z
      by_cases hz : z ∈ B
      · have hlt : v z < kj := hz.2
        have hTz : T z = -G z := by simp [T,hlt]
        rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz,hTz,norm_neg]
        have hpow : (‖G z‖^2)^(1/2:ℝ) = ‖G z‖ := by
          rw [← Real.sqrt_eq_rpow (‖G z‖^2), Real.sqrt_sq_eq_abs,
            abs_of_nonneg (norm_nonneg (G z))]
        rw [hpow]
        norm_num
      · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem hz]
        rw [Real.zero_rpow hExp.ne']
        simp
    calc
      _ = ∫ z, B.indicator (fun z => ‖G z‖) z ∂μ := integral_congr_ae heq
      _ = _ := integral_indicator₀ hB
  have hMeasureEq :
      (∫ z, B.indicator (fun _ : PParabolic.Space n × ℝ => (1:ℝ)) z ∂μ) = μ.real B := by
    rw [integral_indicator₀ hB]
    simp [Measure.real,smul_eq_mul]
  have hHolderBand : (∫ z in B, ‖G z‖ ∂μ) ≤
      (E*kj^2*μ.real Set.univ)^(1/2:ℝ) * (μ.real B)^(1/2:ℝ) := by
    calc
      _ = ∫ z, (‖T z‖^2)^(1/2:ℝ) *
          (B.indicator (fun _ : PParabolic.Space n × ℝ => (1:ℝ)) z)^(1-(1:ℝ)/2) ∂μ :=
        hHolderEq.symm
      _ ≤ (∫ z, ‖T z‖^2 ∂μ)^(1/2:ℝ) *
          (∫ z, B.indicator (fun _ : PParabolic.Space n × ℝ => (1:ℝ)) z ∂μ)^(1/2:ℝ) := by
        simpa only [show 1-(1:ℝ)/2 = (1:ℝ)/2 by norm_num] using hHolder
      _ ≤ (E*kj^2*μ.real Set.univ)^(1/2:ℝ) * (μ.real B)^(1/2:ℝ) := by
        have henergyBound : (∫ z, ‖T z‖^2 ∂μ) ≤ E*kj^2*μ.real Set.univ := by
          simpa only [T,μ,Q] using (hEnergy m j hj).2
        have hroot : (∫ z, ‖T z‖^2 ∂μ)^(1/2:ℝ) ≤
            (E*kj^2*μ.real Set.univ)^(1/2:ℝ) := Real.rpow_le_rpow
          (integral_nonneg fun z => sq_nonneg (‖T z‖)) henergyBound
          (by norm_num : (0:ℝ) ≤ (1:ℝ)/2)
        have hmass0 : 0 ≤ ∫ z, B.indicator
            (fun _ : PParabolic.Space n × ℝ => (1:ℝ)) z ∂μ := integral_nonneg_of_ae hB0
        have hmassRoot : 0 ≤ (∫ z, B.indicator
            (fun _ : PParabolic.Space n × ℝ => (1:ℝ)) z ∂μ)^(1/2:ℝ) :=
          Real.rpow_nonneg hmass0 _
        calc
          _ ≤ (E*kj^2*μ.real Set.univ)^(1/2:ℝ) *
              (∫ z, B.indicator (fun _ : PParabolic.Space n × ℝ => (1:ℝ)) z ∂μ)^(1/2:ℝ) :=
            mul_le_mul_of_nonneg_right hroot hmassRoot
          _ = _ := by rw [hMeasureEq]
  have hfinal : (kj/2)*μ.real A ≤
      H*(E*kj^2*μ.real Set.univ)^(1/2:ℝ)*(μ.real B)^(1/2:ℝ) := by
    calc
      _ ≤ H*∫ z in B, ‖G z‖ ∂μ := hlowIntegrated
      _ ≤ H*((E*kj^2*μ.real Set.univ)^(1/2:ℝ)*(μ.real B)^(1/2:ℝ)) :=
        mul_le_mul_of_nonneg_left hHolderBand hH.le
      _ = _ := by ring
  have hfactor : (E*kj^2*μ.real Set.univ)^(1/2:ℝ) =
      kj*(E*μ.real Set.univ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow (E*kj^2*μ.real Set.univ),
      ← Real.sqrt_eq_rpow (E*μ.real Set.univ)]
    rw [show E*kj^2*μ.real Set.univ = kj^2*(E*μ.real Set.univ) by ring]
    rw [Real.sqrt_mul (sq_nonneg kj),Real.sqrt_sq hkj.le]
  have hpow : (2:ℝ)^(j+1) ≤ (2:ℝ)^m :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hlevel : L/(2:ℝ)^m ≤ knext := by
    dsimp [knext]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    exact mul_le_mul_of_nonneg_left hpow hL.le
  have hAsub : {z | v z ≤ L/(2:ℝ)^m} ⊆ A := by
    intro z hz
    exact hz.trans hlevel
  have hAfinite : μ A ≠ ∞ := ne_of_lt
    (lt_of_le_of_lt (measure_mono (Set.subset_univ A))
      hμfinite.measure_univ_lt_top)
  have hAmono : μ.real {z | v z ≤ L/(2:ℝ)^m} ≤ μ.real A := by
    change (μ {z | v z ≤ L/(2:ℝ)^m}).toReal ≤ (μ A).toReal
    exact ENNReal.toReal_mono hAfinite (measure_mono hAsub)
  have hscaled : (kj/2)*μ.real {z | v z ≤ L/(2:ℝ)^m} ≤
      (kj/2)*(2*H*(E*μ.real Set.univ)^(1/2:ℝ)*(μ.real B)^(1/2:ℝ)) := by
    calc
      _ ≤ (kj/2)*μ.real A := mul_le_mul_of_nonneg_left hAmono (by positivity)
      _ ≤ H*(E*kj^2*μ.real Set.univ)^(1/2:ℝ)*(μ.real B)^(1/2:ℝ) := hfinal
      _ = _ := by rw [hfactor]; ring
  have hcancel : μ.real {z | v z ≤ L/(2:ℝ)^m} ≤
      2*H*(E*μ.real Set.univ)^(1/2:ℝ)*(μ.real B)^(1/2:ℝ) :=
    le_of_mul_le_mul_left hscaled (by positivity)
  simpa only [μ,Q,B,kj] using hcancel

private theorem dr7_step1 {n : ℕ} (hn : 1 ≤ n) (alpha : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) :
    ∃ S L beta : ℝ, ∃ (ζ : PParabolic.Space n × ℝ → ℝ) (Lζ Lspace : NNReal),
      ∃ H E C : ℝ,
      0 < S ∧ S < 1 ∧ 0 < L ∧ 0 < beta ∧ beta ≤ 1/2 ∧
      LipschitzWith Lζ ζ ∧
      (∃ (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ),
        ∀ x t, ζ (x,t) = χ x * θ t) ∧
      (∀ t, LipschitzWith Lspace (fun x => ζ (x,t))) ∧
      Lspace = dr7_fixed_spatial_lipschitz (n := n) ∧
      (∀ x, LipschitzWith ((16/S).toNNReal) (fun t => ζ (x,t))) ∧
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧
      (∀ t ∈ Icc (S/16) S, tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i| < (8:ℝ)}) ∧
      (∀ t, tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        {x : PParabolic.Space n | ∀ i, |x i| < (8:ℝ)}) ∧
      (∀ x, ζ (x,S/16) = 0) ∧
      (∀ x t, t ≤ S/16 → ζ (x,t) = 0) ∧
      (∀ x t, (∀ i, |x i| < 4) → t ∈ Icc (S/8) S → ζ (x,t) = 1) ∧
      0 < H ∧ H = 8*(1+beta⁻¹)*(n:ℝ) ∧ 0 < E ∧
      (∀ (hS' : 0 < S) (hS1' : S < 1),
        E = dr7_energy_constant n hn S hS' hS1') ∧ 0 < C ∧
      ∀ (M rho : ℝ) (y : PParabolic.Space n) (s : ℝ)
        (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ),
        0 < M → 0 < rho →
        PParabolic.IsWeakSupersolution
          (⟨2, by norm_num⟩ : PParabolic.Exponent) U u →
        IsOpen U →
        closure (PParabolic.spaceTimeCylinder
          {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} s
          (s+rho^(2:ℝ)*S)) ⊆ U →
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ
            Ioo s (s+rho^(2:ℝ)*S)), 0 ≤ u z) →
        Integrable (fun x : PParabolic.Space n => u (x,s))
          (volume.restrict {x | ∀ i, |x i-y i| < rho}) →
        (∀ epsilon > 0, ∃ delta > 0, ∀ h : ℝ, 0 < h → h < delta →
          (∫ t in Ioo s (s+h), ∫ x in
            {x : PParabolic.Space n | ∀ i, |x i-y i| < rho},
            |u (x,t)-u (x,s)|) < epsilon*h) →
        ENNReal.ofReal alpha *
            volume {x : PParabolic.Space n | ∀ i, |x i-y i| < rho} ≤
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < rho})
            {x | M ≤ u (x,s)} →
        let tau : ℝ := M^((2:ℝ)-(2:ℝ))*rho^(2:ℝ)
        let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
          PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s rho tau
        let v : PParabolic.Space n × ℝ → ℝ :=
          PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s rho tau M u
        PParabolic.IsWeakSupersolution
            (⟨2, by norm_num⟩ : PParabolic.Exponent) (F ⁻¹' U) v ∧
        (∀ epsilon > 0, ∃ delta > 0, ∀ h : ℝ, 0 < h → h < delta →
          (∫ t in Ioo (0:ℝ) h, ∫ x in
            {x : PParabolic.Space n | ∀ i, |x i| < 1},
            |v (x,t)-M⁻¹*u
              (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,s)|) < epsilon*h) ∧
        Integrable (fun x : PParabolic.Space n => M⁻¹*u
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho x,s))
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1}) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
          ENNReal.ofReal beta * volume
            {x : PParabolic.Space n | ∀ i, |x i| < 4} ≤
          volume {x | x ∈ {x : PParabolic.Space n | ∀ i, |x i| < 4} ∧
            L < v (x,t)}) ∧
        (∀ j : ℕ, ∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i| < (8:ℝ)} ×ˢ Ioo (S/16) S),
          0 ≤ max (L/(2:ℝ)^j-v z) 0 ∧
          max (L/(2:ℝ)^j-v z) 0 ≤ L/(2:ℝ)^j) ∧
        ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient
              (⟨2, by norm_num⟩ : PParabolic.Exponent) (F ⁻¹' U) v G ∧
          PParabolic.IsWeakSupersolutionWith
              (⟨2, by norm_num⟩ : PParabolic.Exponent) (F ⁻¹' U) v G ∧
          (∀ k : ℝ, 0 < k →
            Integrable (fun z => ‖(if v z < k then -G z else 0)‖ ^
                (⟨2, by norm_num⟩ : PParabolic.Exponent).val)
              (volume.restrict (PParabolic.spaceTimeCylinder
                (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)) ∧
            (∫ z, ‖(if v z < k then -G z else 0)‖ ^
                (⟨2, by norm_num⟩ : PParabolic.Exponent).val
                ∂volume.restrict (PParabolic.spaceTimeCylinder
                  (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)) ≤
              E*k^2 * (volume.restrict (PParabolic.spaceTimeCylinder
                (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)).real Set.univ) ∧
          ∀ m : ℕ, 0 < m →
            let Q : Set (PParabolic.Space n × ℝ) :=
              PParabolic.spaceTimeCylinder
                (Metric.ball (0:PParabolic.Space n) 4) (S/8) S
            let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
            μ.real {z | v z ≤ L/(2:ℝ)^m} ≤
              C / (m:ℝ)^(1/2:ℝ) ∧
          (∀ j : ℕ, ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
            ∃ w : PParabolic.FunctionSpaces.Internal.W11Function {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)},
              w.toFun = (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart
                ((L/(2:ℝ)^j)/2) (L/(2:ℝ)^j-v (x,t))) ∧
              (∀ x i, w.grad x i =
                (if L/(2:ℝ)^(j+1) < v (x,t) ∧ v (x,t) < L/(2:ℝ)^j
                  then -G (x,t) i else 0)) ∧
              AEStronglyMeasurable (fun x => v (x,t))
                (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)}) ∧
              (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)}, |w.toFun x|) ≤
                8*(1+beta⁻¹) * ∑ i : Fin n,
                  ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)}, |w.grad x i| ∧
              ∀ x, L < v (x,t) → w.toFun x = 0) ∧
          (∀ J : ℕ, ∀ j < J, ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
            (L / (2:ℝ)^j / 2) *
                (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)).real
                  {x | v (x,t) ≤ L / (2:ℝ)^(j+1)} ≤
              (8*(1+beta⁻¹)*(n:ℝ)) *
                ∫ x in {x | L / (2:ℝ)^(j+1) < v (x,t) ∧
                  v (x,t) < L / (2:ℝ)^j}, ‖G (x,t)‖
                ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)) ∧
          (∀ j : ℕ, ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
            (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)},
              |PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart
                ((L/(2:ℝ)^j)/2) (L/(2:ℝ)^j-v (x,t))|) ≤
            (8*(1+beta⁻¹)*(n:ℝ)) *
              ∫ x in {x | L/(2:ℝ)^(j+1) < v (x,t) ∧
                v (x,t) < L/(2:ℝ)^j}, ‖G (x,t)‖
              ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)) ∧
          (∀ i j : ℕ, i ≠ j →
            Disjoint
              {z : PParabolic.Space n × ℝ | z ∈ PParabolic.spaceTimeCylinder
                  (Metric.ball (0:PParabolic.Space n) 4) (S/8) S ∧
                L/(2:ℝ)^(i+1) < v z ∧ v z < L/(2:ℝ)^i}
              {z : PParabolic.Space n × ℝ | z ∈ PParabolic.spaceTimeCylinder
                  (Metric.ball (0:PParabolic.Space n) 4) (S/8) S ∧
                L/(2:ℝ)^(j+1) < v z ∧ v z < L/(2:ℝ)^j}) ∧
          (∀ m j : ℕ, j < m →
            (volume.restrict (PParabolic.spaceTimeCylinder
              (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)).real
              {z | v z ≤ L/(2:ℝ)^m} ≤
            (2*(8*(1+beta⁻¹)*(n:ℝ))*(E*(volume.restrict (PParabolic.spaceTimeCylinder
              (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)).real Set.univ)^(1/2:ℝ)) *
              ((volume.restrict (PParabolic.spaceTimeCylinder
                (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)).real
                {z | L/(2:ℝ)^(j+1) < v z ∧ v z < L/(2:ℝ)^j})^(1/2:ℝ)) := by
  obtain ⟨S,L,beta,hS,hS1,hL,hbeta,hbeta1,hclaim1⟩ :=
    dr7_step1_claim1 hn alpha halpha halpha1
  obtain ⟨ζ,Lζ,Lspace,H,E,hζLip,⟨χ,θ,hζproduct⟩,hζspace,hLspaceFixed,hζtime,hζ01,hζsupportS,
      hζsupportOpen,hζbottomS,hζzero,hζone,
      hH,hHformula,hE,hEformula,hLowAll⟩ :=
    dr7_normalized_strict_low_bound hn hS hS1 hL hbeta hbeta1
  rcases hLowAll with ⟨hEnergyAll,hStrictAll⟩
  obtain ⟨C,hC,hInclusive⟩ := dr7_strict_to_inclusive_low_bound
    hS hS1 hL hH hE hStrictAll
  refine ⟨S,L,beta,ζ,Lζ,Lspace,H,E,C,hS,hS1,hL,hbeta,hbeta1,
    hζLip,⟨χ,θ,hζproduct⟩,hζspace,hLspaceFixed,hζtime,hζ01,hζsupportS,
    hζsupportOpen,hζbottomS,hζzero,hζone,hH,hHformula,hE,hEformula,hC,?_⟩
  intro M rho y s U u hM hrho hu hU hcover hnon hu0 htrace hdonor
  let tau : ℝ := M^((2:ℝ)-(2:ℝ))*rho^(2:ℝ)
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s rho tau
  let v : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s rho tau M u
  let Kphys16 : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < 16*rho}
  let Iphys : Set ℝ := Ioo s (s+tau*S)
  rcases hclaim1 M rho y s U u hM hrho hu hU hcover hnon hu0 htrace hdonor with
    ⟨hweak,htraceN,hprofileN,hhigh⟩
  have htau : 0 < tau := by
    dsimp [tau]
    positivity
  have htrans := PParabolic.Regularity.Internal.LocalEnergy.Weak.intrinsic_affine_carrier_trace
    (⟨2, by norm_num⟩ : PParabolic.Exponent) U u hu y s M rho hM hrho
  rcases htrans with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,haeCylinder⟩
  have hnon' : ∀ᵐ z ∂volume.restrict (Kphys16 ×ˢ Iphys), 0 ≤ u z := by
    simpa [Kphys16,Iphys,tau,Real.rpow_zero] using hnon
  have hsourceNon : ∀ᵐ z ∂volume.restrict (Kphys16 ×ˢ Iphys),
      0 ≤ M⁻¹*u z := by
    filter_upwards [hnon'] with z hz
    exact mul_nonneg (inv_pos.mpr hM).le hz
  have hnonN0 := (haeCylinder Kphys16 Iphys
    (fun z : PParabolic.Space n × ℝ => 0 ≤ M⁻¹*u z)).2 hsourceNon
  have hpre16 := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr72_affine_preimage_scaled_cube y rho hrho 16
  have htimePre :
      PParabolic.Equation.LocalEnergy.Scaling.affineTime s tau ⁻¹' Iphys = Ioo (0:ℝ) S := by
    dsimp [Iphys]
    calc
      PParabolic.Equation.LocalEnergy.Scaling.affineTime s tau ⁻¹'
          Ioo s (s+tau*S) =
        PParabolic.Equation.LocalEnergy.Scaling.affineTime s tau ⁻¹'
          Ioo (s+tau*0) (s+tau*S) := by simp
      _ = Ioo 0 S :=
        PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo s htau 0 S
  have hnonN : ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S), 0 ≤ v z := by
    simpa only [Kphys16,Iphys,tau,htimePre,hpre16,v,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime,
      PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue] using hnonN0
  have hweakRaw := PParabolic.Regularity.Internal.Resolutivity.Regularity.raw_weak_of_open_domain_supersolution hweak
  rcases hweakRaw with ⟨G,hcoherent,hraw⟩
  have hU' : IsOpen (F ⁻¹' U) := by
    exact hU.preimage
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph y s hrho htau).continuous
  have himage16 : PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho ''
      {x : PParabolic.Space n | ∀ i, |x i| < 16} = Kphys16 := by
    have h := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hrho).image_preimage
      Kphys16
    simpa only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceHomeomorph,
      Kphys16,hpre16] using h
  have hCylImage : F '' PParabolic.spaceTimeCylinder
      {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S =
      PParabolic.spaceTimeCylinder Kphys16 s (s+tau*S) := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_cylinder_image
      y s rho tau hrho htau {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S]
    simp only [himage16,mul_zero,add_zero]
  have hcover' : closure (PParabolic.spaceTimeCylinder Kphys16
      s (s+tau*S)) ⊆ U := by
    simpa [Kphys16,tau,Real.rpow_zero] using hcover
  have hcoverN : closure (PParabolic.spaceTimeCylinder
      {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S) ⊆ F ⁻¹' U := by
    intro z hz
    let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph y s hrho htau
    have hF : F z ∈ closure
        (F '' PParabolic.spaceTimeCylinder
          {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S) := by
      change e z ∈ closure (e '' PParabolic.spaceTimeCylinder
        {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S)
      rw [← e.image_closure]
      exact ⟨z,hz,rfl⟩
    have hF' : F z ∈ closure
        (PParabolic.spaceTimeCylinder Kphys16 s (s+tau*S)) := by
      simpa only [hCylImage] using hF
    exact hcover' hF'
  refine ⟨hweak,htraceN,hprofileN,hhigh,?_,G,hcoherent,hraw,?_,?_⟩
  · intro j
    let K8 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < (8:ℝ)}
    let Qsupport : Set (PParabolic.Space n × ℝ) := K8 ×ˢ Ioo (S/16) S
    have hQsub : Qsupport ⊆
        ({x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} ×ˢ Ioo (0:ℝ) S) := by
      rintro z ⟨hx,ht⟩
      refine ⟨?_,⟨?_,ht.2⟩⟩
      · intro i
        exact lt_trans (hx i) (by norm_num)
      · linarith [hS,ht.1]
    have hnonQ : ∀ᵐ z ∂volume.restrict Qsupport, 0 ≤ v z :=
      ae_mono (Measure.restrict_mono hQsub le_rfl) hnonN
    filter_upwards [hnonQ] with z hz
    have hkj : 0 ≤ L/(2:ℝ)^j := by positivity
    exact ⟨le_max_right _ _, max_le (sub_le_self _ hz) hkj⟩
  · intro k hk
    exact hEnergyAll (F ⁻¹' U) v G hraw hcoverN hnonN k hk
  · intro m hm
    constructor
    · exact hInclusive (F ⁻¹' U) v G hraw hcoverN hnonN hhigh m hm
    · constructor
      · intro j
        exact dr7_level_truncation_family hn hS hS1 hL hbeta hbeta1
          hraw hcoverN hhigh j
      · constructor
        · intro J j hj
          have hSlices := dr7_level_slice_estimate hn hS hS1 hL hbeta hbeta1
            hraw hcoverN hhigh J
          exact (hSlices j hj).mono fun t ht => ht.1.1
        · constructor
          · intro j
            have hSlices := dr7_level_slice_estimate hn hS hS1 hL hbeta hbeta1
              hraw hcoverN hhigh (j+1)
            have hj : j < j+1 := by omega
            exact (hSlices j hj).mono fun t ht => ht.2
          · constructor
            · intro i j hij
              apply Set.disjoint_left.mpr
              intro z hzi hzj
              rcases lt_or_gt_of_ne hij with hij' | hji
              · have hpow : (2:ℝ)^(i+1) ≤ (2:ℝ)^j :=
                  pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
                have hlevel : L/(2:ℝ)^j ≤ L/(2:ℝ)^(i+1) := by
                  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
                  exact mul_le_mul_of_nonneg_left hpow hL.le
                have hzj' : v z < L/(2:ℝ)^j := hzj.2.2
                have hzi' : L/(2:ℝ)^(i+1) < v z := hzi.2.1
                linarith
              · have hpow : (2:ℝ)^(j+1) ≤ (2:ℝ)^i :=
                  pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
                have hlevel : L/(2:ℝ)^i ≤ L/(2:ℝ)^(j+1) := by
                  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
                  exact mul_le_mul_of_nonneg_left hpow hL.le
                have hzi' : v z < L/(2:ℝ)^i := hzi.2.2
                have hzj' : L/(2:ℝ)^(j+1) < v z := hzj.2.1
                linarith
            · intro m j hj
              let K16 : Set (PParabolic.Space n) :=
                {x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)}
              let W : Set (PParabolic.Space n × ℝ) :=
                PParabolic.spaceTimeCylinder K16 0 S
              have hWopen : IsOpen W := by
                dsimp [W,K16,PParabolic.spaceTimeCylinder]
                exact (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact
                  (n := n) (R := (16:ℝ)) (by norm_num)).1.prod isOpen_Ioo
              have hWU : W ⊆ F ⁻¹' U := by
                intro z hz
                exact hcoverN (subset_closure hz)
              have hraw16 := PParabolic.Regularity.Internal.Resolutivity.Regularity.raw_weak_supersolution_restrict_open
                hWopen hWU hraw
              have hD4ball : {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} =
                  Metric.ball (0:PParabolic.Space n) 4 :=
                dr7_zero_cube_eq_metric_ball (n := n) (r := (4:ℝ))
                  (by norm_num)
              have hballSub : Metric.ball (0:PParabolic.Space n) 4 ⊆ K16 := by
                intro x hx
                have hx4 : x ∈ {x : PParabolic.Space n | ∀ i, |x i| < (4:ℝ)} := by
                  rw [hD4ball]
                  exact hx
                intro i
                exact lt_trans (hx4 i) (by norm_num)
              have hQsub : PParabolic.spaceTimeCylinder
                  (Metric.ball (0:PParabolic.Space n) 4) (S/8) S ⊆ W := by
                intro z hz
                refine ⟨hballSub hz.1,?_⟩
                exact ⟨by linarith [hz.2.1,hS],hz.2.2⟩
              have hrawBall := dr7_raw_energy_restrict hQsub hraw16.1
              have hSliceIntegrated :
                  ∀ (J : ℕ), ∀ j < J,
                  ∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
                    (L/(2:ℝ)^j/2) *
                        (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)).real
                          {x | v (x,t) ≤ L/(2:ℝ)^(j+1)} ≤
                      (8*(1+beta⁻¹)*(n:ℝ)) *
                        ∫ x in {x | L/(2:ℝ)^(j+1) < v (x,t) ∧
                          v (x,t) < L/(2:ℝ)^j}, ‖G (x,t)‖
                        ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4) := by
                intro J j hj
                have hSlices := dr7_level_slice_estimate
                  hn hS hS1 hL hbeta hbeta1 hraw hcoverN hhigh J
                have htime : Ioo (S/8) S ⊆ Ioo (0:ℝ) S := by
                  intro t ht
                  exact ⟨by linarith [ht.1,hS],ht.2⟩
                exact ae_mono (Measure.restrict_mono htime le_rfl)
                  ((hSlices j hj).mono fun t ht => ht.1.1)
              have hEnergyIntegrated : ∀ (J : ℕ), ∀ j < J,
                  Integrable (fun z =>
                      ‖(if v z < L/(2:ℝ)^j then -G z else 0)‖^2)
                    (volume.restrict (PParabolic.spaceTimeCylinder
                      (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)) ∧
                  (∫ z, ‖(if v z < L/(2:ℝ)^j then -G z else 0)‖^2
                    ∂volume.restrict (PParabolic.spaceTimeCylinder
                      (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)) ≤
                    E*(L/(2:ℝ)^j)^2 *
                      (volume.restrict (PParabolic.spaceTimeCylinder
                        (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)).real Set.univ := by
                intro J j hj
                have h := hEnergyAll (F ⁻¹' U) v G hraw hcoverN hnonN
                  (L/(2:ℝ)^j) (by positivity)
                have hpowAE :
                    (fun z => ‖(if v z < L/(2:ℝ)^j then -G z else 0)‖^(2:ℝ)) =ᵐ[
                      volume.restrict (PParabolic.spaceTimeCylinder
                        (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)]
                    (fun z => ‖(if v z < L/(2:ℝ)^j then -G z else 0)‖^2) := by
                  filter_upwards [] with z
                  exact Real.rpow_natCast _ 2
                refine ⟨h.1.congr hpowAE,?_⟩
                calc
                  _ = ∫ z, ‖(if v z < L/(2:ℝ)^j then -G z else 0)‖^(2:ℝ)
                      ∂volume.restrict (PParabolic.spaceTimeCylinder
                        (Metric.ball (0:PParabolic.Space n) 4) (S/8) S) :=
                    (integral_congr_ae hpowAE).symm
                  _ ≤ E*(L/(2:ℝ)^j)^2 *
                      (volume.restrict (PParabolic.spaceTimeCylinder
                        (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)).real Set.univ := h.2
              have hHslice : 0 < 8*(1+beta⁻¹)*(n:ℝ) := by positivity
              exact dr7_integrated_open_band_step hL hHslice
                hrawBall hSliceIntegrated hEnergyIntegrated m j hj

private abbrev dr7_step1_claim2 {n : ℕ} (hn : 1 ≤ n) (alpha : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) :=
  dr7_step1 hn alpha halpha halpha1

private theorem dr7_step2_claim1 {n : ℕ} (hn : 1 ≤ n) (alpha : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) :
    ∃ S L beta C : ℝ,
      ∃ ν : ℝ, ∃ m : ℕ,
      0 < S ∧ S < 1 ∧ 0 < L ∧ 0 < beta ∧ beta ≤ 1/2 ∧ 0 < C ∧
      0 < ν ∧ ν < 1 ∧
      (∀ {U : Set (PParabolic.Space n × ℝ)}, IsOpen U →
        ∀ (r : ℝ), 0 < r →
        ∀ (x₀ : PParabolic.Space n) (t₀ : ℝ),
        closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
          x₀ t₀ r (⟨2,by norm_num⟩ : PParabolic.Exponent)) ⊆ U →
        ∀ (w : PParabolic.Space n × ℝ → ℝ),
        PParabolic.IsWeakSupersolution
          (⟨2,by norm_num⟩ : PParabolic.Exponent) U w →
        (∀ᵐ y ∂volume.restrict
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
            x₀ t₀ r (⟨2,by norm_num⟩ : PParabolic.Exponent)), 0 ≤ w y) →
        volume {y | y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
          x₀ t₀ r (⟨2,by norm_num⟩ : PParabolic.Exponent) ∧ w y ≤ 1} ≤
          ENNReal.ofReal ν * volume
            (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
              x₀ t₀ r (⟨2,by norm_num⟩ : PParabolic.Exponent)) →
        ∀ᵐ y ∂volume.restrict
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
            x₀ t₀ (3*r/4) (⟨2,by norm_num⟩ : PParabolic.Exponent)),
          1/2 ≤ w y) ∧
      0 < m ∧
      let h : ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_radius n S
      let V : ℝ := (2*h)^n*h^2
      let A : Set (PParabolic.Space n × ℝ) :=
        {x : PParabolic.Space n | ∀ i, |x i| < (2:ℝ)} ×ˢ Ioo (S/2) S
      let Csmall : (z : A) → Set (PParabolic.Space n × ℝ) := fun z =>
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder z.1.1
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_time h z.1.2 S) (3*h/4)
          (⟨2,by norm_num⟩ : PParabolic.Exponent)
      (∀ (x : PParabolic.Space n) (t : ℝ), (∀ i, |x i| < (2:ℝ)) → t ∈ Ioo (S/2) S →
        let t0 := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_time h t S
        t < t0 ∧ t0 ≤ S ∧
        (x,t) ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
          x t0 (3*h/4) (⟨2,by norm_num⟩ : PParabolic.Exponent) ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
          x t0 h (⟨2,by norm_num⟩ : PParabolic.Exponent) ⊆
          PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) (S/8) S ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
          x t0 h (⟨2,by norm_num⟩ : PParabolic.Exponent) ⊆
          PParabolic.spaceTimeCylinder
            {x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} 0 S) ∧
      (∀ (x₀ : PParabolic.Space n) (t₀ : ℝ),
        volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
          x₀ t₀ h (⟨2,by norm_num⟩ : PParabolic.Exponent)) = ENNReal.ofReal V) ∧
      C/(m:ℝ)^(1/2:ℝ) < ν*V ∧
      (∃ s : Set A, Countable ↥s ∧
        ∀ z : A, ∃ w : s, (z : PParabolic.Space n × ℝ) ∈ Csmall w.1) ∧
      ∀ (M rho : ℝ) (y : PParabolic.Space n) (s : ℝ)
        (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ),
        0 < M → 0 < rho →
        PParabolic.IsWeakSupersolution
          (⟨2,by norm_num⟩ : PParabolic.Exponent) U u →
        IsOpen U →
        closure (PParabolic.spaceTimeCylinder
          {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} s
          (s+rho^(2:ℝ)*S)) ⊆ U →
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ
            Ioo s (s+rho^(2:ℝ)*S)), 0 ≤ u z) →
        Integrable (fun x : PParabolic.Space n => u (x,s))
          (volume.restrict {x | ∀ i, |x i-y i| < rho}) →
        (∀ epsilon > 0, ∃ delta > 0, ∀ h : ℝ, 0 < h → h < delta →
          (∫ t in Ioo s (s+h), ∫ x in
            {x : PParabolic.Space n | ∀ i, |x i-y i| < rho},
              |u (x,t)-u (x,s)|) < epsilon*h) →
        ENNReal.ofReal alpha *
            volume {x : PParabolic.Space n | ∀ i, |x i-y i| < rho} ≤
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < rho})
            {x | M ≤ u (x,s)} →
        let tau : ℝ := M^((2:ℝ)-(2:ℝ))*rho^(2:ℝ)
        let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
          PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s rho tau
        let v : PParabolic.Space n × ℝ → ℝ :=
          PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s rho tau M u
        (∀ m' : ℕ, 0 < m' →
          (volume.restrict (PParabolic.spaceTimeCylinder
            (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)).real
            {z | v z ≤ L/(2:ℝ)^m'} ≤ C/(m':ℝ)^(1/2:ℝ)) ∧
        PParabolic.IsWeakSupersolution
          (⟨2,by norm_num⟩ : PParabolic.Exponent) (F ⁻¹' U)
          (fun z => (L/(2:ℝ)^m)⁻¹*v z) ∧
        (∀ (x : PParabolic.Space n) (t : ℝ), (∀ i, |x i| < (2:ℝ)) → t ∈ Ioo (S/2) S →
          let t0 := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_time h t S
          let B := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x t0 h
            (⟨2,by norm_num⟩ : PParabolic.Exponent)
          let Csmall := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x t0
            (3*h/4) (⟨2,by norm_num⟩ : PParabolic.Exponent)
          closure B ⊆ F ⁻¹' U ∧
          (∀ᵐ z ∂volume.restrict B, 0 ≤ (L/(2:ℝ)^m)⁻¹*v z) ∧
          volume {z | z ∈ B ∧ v z ≤ L/(2:ℝ)^m} ≤
            volume {z | z ∈ PParabolic.spaceTimeCylinder
              (Metric.ball (0:PParabolic.Space n) 4) (S/8) S ∧ v z ≤ L/(2:ℝ)^m} ∧
          volume {z | z ∈ B ∧ (L/(2:ℝ)^m)⁻¹*v z ≤ 1} ≤
            ENNReal.ofReal ν * volume B ∧
          (∀ᵐ z ∂volume.restrict Csmall,
            1/2 ≤ (L/(2:ℝ)^m)⁻¹*v z) ∧
          ∀ᵐ z ∂volume.restrict Csmall, L/(2:ℝ)^(m+1) ≤ v z) ∧
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i| < (2:ℝ)} ×ˢ Ioo (S/2) S),
          L/(2:ℝ)^(m+1) ≤ v z) ∧
        ∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < 2*rho} ×ˢ
            Ioo (s+rho^(2:ℝ)*S/2) (s+rho^(2:ℝ)*S)),
          min (L/(2:ℝ)^(m+1)) (1/2) * M ≤ u z := by
  obtain ⟨S,L,beta,ζ,Lζ,Lspace,H,E,C,hS,hS1,hL,hbeta,hbeta1,
      _,_,_,_,_,_,_,_,_,_,_,hH,_hHformula,hE,_hEformula,hC,hdata⟩ :=
    dr7_step1_claim2 hn alpha halpha halpha1
  obtain ⟨ν,hν,hν1,hdr4a⟩ := dr7_dr4a_half_threshold hn
  let h := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_radius n S
  have hhpos : 0 < h := by
    dsimp [h,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_radius]
    exact lt_min (by positivity) (div_pos (Real.sqrt_pos.2 hS) (by norm_num))
  let V : ℝ := (2*h)^n*h^2
  have hVpos : 0 < V := by
    dsimp [V]
    positivity
  let R : ℝ := (C/(ν*V))^2
  obtain ⟨m,hmR⟩ := exists_nat_gt R
  have hmpos : 0 < m := by
    have hRpos : 0 < R := by dsimp [R]; positivity
    exact_mod_cast lt_trans hRpos hmR
  have hroot : C/(ν*V) < Real.sqrt (m:ℝ) := by
    apply (Real.lt_sqrt (by positivity : 0 ≤ C/(ν*V))).2
    exact_mod_cast hmR
  have hCsmall : C/(m:ℝ)^(1/2:ℝ) < ν*V := by
    have hmreal : 0 < (m:ℝ) := by exact_mod_cast hmpos
    have hsqrt : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.2 hmreal
    have hmul : C < (ν*V) * Real.sqrt (m:ℝ) := by
      calc
        C = (C/(ν*V))*(ν*V) := by field_simp [ne_of_gt (mul_pos hν hVpos)]
        _ < Real.sqrt (m:ℝ)*(ν*V) :=
          mul_lt_mul_of_pos_right hroot (mul_pos hν hVpos)
        _ = (ν*V)*Real.sqrt (m:ℝ) := by ring
    have hdiv := (div_lt_iff₀ hsqrt).2 hmul
    simpa only [Real.sqrt_eq_rpow] using hdiv
  have hsmall : ∀ (x₀ : PParabolic.Space n) (t₀ : ℝ),
      ENNReal.ofReal (C/(m:ℝ)^(1/2:ℝ)) ≤ ENNReal.ofReal ν *
        volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
          x₀ t₀ h (⟨2,by norm_num⟩ : PParabolic.Exponent)) := by
    have hrpow : Real.rpow h (2:ℝ) = h^2 := Real.rpow_natCast h 2
    intro x₀ t₀
    have hvol : volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
        x₀ t₀ h (⟨2,by norm_num⟩ : PParabolic.Exponent)) = ENNReal.ofReal V := by
      rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder_volume
        (⟨2,by norm_num⟩ : PParabolic.Exponent) x₀ t₀ hhpos.le]
      congr 1
      change (2*h)^n * Real.rpow h (2:ℝ) = (2*h)^n * h^2
      rw [hrpow]
    rw [hvol]
    calc
      ENNReal.ofReal (C/(m:ℝ)^(1/2:ℝ)) ≤ ENNReal.ofReal (ν*V) :=
        ENNReal.ofReal_le_ofReal hCsmall.le
      _ = ENNReal.ofReal ν * ENNReal.ofReal V :=
        ENNReal.ofReal_mul hν.le
  have hgeometry : ∀ (x : PParabolic.Space n) (t : ℝ),
      (∀ i, |x i| < (2:ℝ)) → t ∈ Ioo (S/2) S →
      let t0 := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_time h t S
      t < t0 ∧ t0 ≤ S ∧
        (x,t) ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
          x t0 (3*h/4) (⟨2,by norm_num⟩ : PParabolic.Exponent) ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
          x t0 h (⟨2,by norm_num⟩ : PParabolic.Exponent) ⊆
          PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) (S/8) S ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
          x t0 h (⟨2,by norm_num⟩ : PParabolic.Exponent) ⊆
          PParabolic.spaceTimeCylinder
            {x : PParabolic.Space n | ∀ i, |x i| < (16:ℝ)} 0 S := by
    intro x t hx ht
    simpa [h] using dr7_receiver_point_geometry hn hS x t hx ht
  have hvolAll : ∀ (x₀ : PParabolic.Space n) (t₀ : ℝ),
      volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder
        x₀ t₀ h (⟨2,by norm_num⟩ : PParabolic.Exponent)) = ENNReal.ofReal V := by
    have hrpow : Real.rpow h (2:ℝ) = h^2 := Real.rpow_natCast h 2
    intro x₀ t₀
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder_volume
      (⟨2,by norm_num⟩ : PParabolic.Exponent) x₀ t₀ hhpos.le]
    congr 1
    change (2*h)^n * Real.rpow h (2:ℝ) = (2*h)^n * h^2
    rw [hrpow]
  let A : Set (PParabolic.Space n × ℝ) :=
    {x : PParabolic.Space n | ∀ i, |x i| < (2:ℝ)} ×ˢ Ioo (S/2) S
  let Csmall (z : A) : Set (PParabolic.Space n × ℝ) :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder z.1.1
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_receiver_time h z.1.2 S) (3*h/4)
      (⟨2,by norm_num⟩ : PParabolic.Exponent)
  have hopen : ∀ z : A, IsOpen (Csmall z) := by
    intro z
    exact (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_open_compact
      z.1.1 (by positivity)).1.prod isOpen_Ioo
  have hcenter : ∀ z : A, (z:PParabolic.Space n × ℝ) ∈ Csmall z := by
    intro z
    have hg := dr7_receiver_point_geometry hn hS z.1.1 z.1.2 z.2.1 z.2.2
    simpa [Csmall,h] using hg.2.2.1
  have hcount : ∃ s : Set A, Countable ↥s ∧
      ∀ z : A, ∃ w : s, (z : PParabolic.Space n × ℝ) ∈ Csmall w.1 :=
    dr7_countable_open_subcover (A := A) Csmall hopen hcenter
  refine ⟨S,L,beta,C,ν,m,hS,hS1,hL,hbeta,hbeta1,hC,hν,hν1,hdr4a,hmpos,
    hgeometry,hvolAll,hCsmall,hcount,?_⟩
  intro M rho y s U u hM hrho hu hU hcover hnon hu0 htrace hdonor
  let tau : ℝ := M^((2:ℝ)-(2:ℝ))*rho^(2:ℝ)
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s rho tau
  let v : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s rho tau M u
  let Kphys16 : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < 16*rho}
  let Iphys : Set ℝ := Ioo s (s+tau*S)
  have htau : 0 < tau := by
    dsimp [tau]
    positivity
  have htrans := PParabolic.Regularity.Internal.LocalEnergy.Weak.intrinsic_affine_carrier_trace
    (⟨2,by norm_num⟩ : PParabolic.Exponent) U u hu y s M rho hM hrho
  rcases htrans with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,haeCylinder⟩
  have hnon' : ∀ᵐ z ∂volume.restrict (Kphys16 ×ˢ Iphys), 0 ≤ u z := by
    simpa [Kphys16,Iphys,tau,Real.rpow_zero] using hnon
  have hsourceNon : ∀ᵐ z ∂volume.restrict (Kphys16 ×ˢ Iphys),
      0 ≤ M⁻¹*u z := by
    filter_upwards [hnon'] with z hz
    exact mul_nonneg (inv_pos.mpr hM).le hz
  have hnonN0 := (haeCylinder Kphys16 Iphys
    (fun z : PParabolic.Space n × ℝ => 0 ≤ M⁻¹*u z)).2 hsourceNon
  have hpre16 := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr72_affine_preimage_scaled_cube y rho hrho 16
  have htimePre :
      PParabolic.Equation.LocalEnergy.Scaling.affineTime s tau ⁻¹' Iphys = Ioo (0:ℝ) S := by
    dsimp [Iphys]
    calc
      PParabolic.Equation.LocalEnergy.Scaling.affineTime s tau ⁻¹'
          Ioo s (s+tau*S) =
        PParabolic.Equation.LocalEnergy.Scaling.affineTime s tau ⁻¹'
          Ioo (s+tau*0) (s+tau*S) := by simp
      _ = Ioo 0 S :=
        PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo s htau 0 S
  have hnonN : ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S), 0 ≤ v z := by
    simpa only [Kphys16,Iphys,tau,htimePre,hpre16,v,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime,
      PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue] using hnonN0
  have hU' : IsOpen (F ⁻¹' U) := by
    exact hU.preimage
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph y s hrho htau).continuous
  have himage16 : PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho ''
      {x : PParabolic.Space n | ∀ i, |x i| < 16} = Kphys16 := by
    have h := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hrho).image_preimage
      Kphys16
    simpa only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceHomeomorph,
      Kphys16,hpre16] using h
  have hCylImage : F '' PParabolic.spaceTimeCylinder
      {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S =
      PParabolic.spaceTimeCylinder Kphys16 s (s+tau*S) := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_cylinder_image
      y s rho tau hrho htau {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S]
    simp only [himage16,mul_zero,add_zero]
  have hcover' : closure (PParabolic.spaceTimeCylinder Kphys16
      s (s+tau*S)) ⊆ U := by
    simpa [Kphys16,tau,Real.rpow_zero] using hcover
  have hcoverN : closure (PParabolic.spaceTimeCylinder
      {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S) ⊆ F ⁻¹' U := by
    intro z hz
    let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph y s hrho htau
    have hF : F z ∈ closure
        (F '' PParabolic.spaceTimeCylinder
          {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S) := by
      change e z ∈ closure (e '' PParabolic.spaceTimeCylinder
        {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S)
      rw [← e.image_closure]
      exact ⟨z,hz,rfl⟩
    have hF' : F z ∈ closure
        (PParabolic.spaceTimeCylinder Kphys16 s (s+tau*S)) := by
      simpa only [hCylImage] using hF
    exact hcover' hF'
  rcases hdata M rho y s U u hM hrho hu hU hcover hnon hu0 htrace hdonor with
    ⟨hweakN,_,_,_,_,G,_,_,_,hmore⟩
  have hLow : ∀ m : ℕ, 0 < m →
      (volume.restrict (PParabolic.spaceTimeCylinder
        (Metric.ball (0:PParabolic.Space n) 4) (S/8) S)).real
          {z | v z ≤ L/(2:ℝ)^m} ≤ C/(m:ℝ)^(1/2:ℝ) := by
    intro m hm
    simpa only [PParabolic.spaceTimeCylinder] using (hmore m hm).1
  rcases dr7_normalized_receiver_bound hn hS hS1 hL hC ν hν hν1 hdr4a
      m hmpos hsmall hU' hcoverN v hweakN hnonN hLow with
    ⟨hweakScaled,hlocalFull,hglobal⟩
  refine ⟨hLow,hweakScaled,?_,?_⟩
  have hcoeff : (2:ℝ)^m/L = (L/(2:ℝ)^m)⁻¹ := by
    field_simp [ne_of_gt hL]
  · intro x t hx ht
    simpa only [hcoeff] using hlocalFull x t hx ht
  · refine ⟨?_,?_⟩
    · simpa only [A] using hglobal
    · let eta : ℝ := min (L/(2:ℝ)^(m+1)) (1/2)
      let K2 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < (2:ℝ)}
      let Kphys2 : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < 2*rho}
      let Iphys2 : Set ℝ := Ioo (s+tau*(S/2)) (s+tau*S)
      have hrec : ∀ᵐ z ∂volume.restrict (K2 ×ˢ Ioo (S/2) S),
          L/(2:ℝ)^(m+1) ≤ v z := by
        simpa only [A] using hglobal
      have hnorm : ∀ᵐ z ∂volume.restrict (K2 ×ˢ Ioo (S/2) S),
          eta*M ≤ u (F z) := by
        filter_upwards [hrec] with z hz
        have hlevel : eta ≤ v z := le_trans (min_le_left _ _) hz
        have hscaled : eta ≤ M⁻¹*u (F z) := by
          simpa [v,F,tau,PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,
            PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
            PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
            PParabolic.Equation.LocalEnergy.Scaling.affineTime,Real.rpow_zero] using hlevel
        have hmul := mul_le_mul_of_nonneg_left hscaled hM.le
        have heq : M*(M⁻¹*u (F z)) = u (F z) := by
          field_simp [ne_of_gt hM]
        rw [heq] at hmul
        nlinarith [hmul]
      have hpre2 : PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho ⁻¹' Kphys2 = K2 := by
        simpa only [Kphys2,K2] using
          PParabolic.Regularity.Internal.Resolutivity.Regularity.dr72_affine_preimage_scaled_cube y rho hrho 2
      have htimePre : PParabolic.Equation.LocalEnergy.Scaling.affineTime s tau ⁻¹' Iphys2 =
          Ioo (S/2) S := by
        simpa [Iphys2] using
          PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo s htau (S/2) S
      have hnormPre : ∀ᵐ z ∂volume.restrict
          ((PParabolic.Equation.LocalEnergy.Scaling.affineSpace y rho ⁻¹' Kphys2) ×ˢ
            (PParabolic.Equation.LocalEnergy.Scaling.affineTime s tau ⁻¹' Iphys2)),
          eta*M ≤ u (F z) := by
        simpa only [hpre2,htimePre] using hnorm
      have hphysical :=
        (haeCylinder Kphys2 Iphys2 (fun z : PParabolic.Space n × ℝ => eta*M ≤ u z)).1 hnormPre
      have htimeEq : Ioo (s+rho^(2:ℝ)*(S/2)) (s+rho^(2:ℝ)*S) =
          Ioo (s+rho^(2:ℝ)*S/2) (s+rho^(2:ℝ)*S) := by
        congr 2
        ring
      have hphysical' : ∀ᵐ z ∂volume.restrict
          (Kphys2 ×ˢ Ioo (s+rho^(2:ℝ)*(S/2)) (s+rho^(2:ℝ)*S)),
          eta*M ≤ u z := by
        simpa [Kphys2,Iphys2,tau,Real.rpow_zero] using hphysical
      rw [htimeEq] at hphysical'
      simpa only [eta,Kphys2] using hphysical'

set_option linter.dupNamespace false in
/-- In dimension at least one, a nonnegative p = 2 weak supersolution on an open domain containing
the closed buffered cylinder has an almost-everywhere lower bound on the terminal part of the
radius-2ρ cube, given an integrable initial slice with a raw right trace and the prescribed
positive initial fraction. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_parent {n : ℕ} (hn : 1 ≤ n) (alpha : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) :
    ∃ eta delta epsilon b : ℝ,
      0 < eta ∧ eta < 1 ∧ 0 < delta ∧ delta < 1 ∧
      0 < epsilon ∧ epsilon < 1 ∧ 1 < b ∧
      ∀ (y : PParabolic.Space n) (s M rho : ℝ) (U : Set (PParabolic.Space n × ℝ))
        (u : PParabolic.Space n × ℝ → ℝ),
        0 < M → 0 < rho →
        PParabolic.IsWeakSupersolution
          (⟨2,by norm_num⟩ : PParabolic.Exponent) U u →
        IsOpen U →
        closure (PParabolic.spaceTimeCylinder
          {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} s
          (s+rho^(2:ℝ)*delta)) ⊆ U →
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ
            Ioo s (s+rho^(2:ℝ)*delta)), 0 ≤ u z) →
        Integrable (fun x : PParabolic.Space n => u (x,s))
          (volume.restrict {x | ∀ i, |x i-y i| < rho}) →
        (∀ epsilon' > 0, ∃ delta' > 0, ∀ h : ℝ, 0 < h → h < delta' →
          (∫ t in Ioo s (s+h), ∫ x in
            {x : PParabolic.Space n | ∀ i, |x i-y i| < rho},
              |u (x,t)-u (x,s)|) < epsilon'*h) →
        ENNReal.ofReal alpha *
            volume {x : PParabolic.Space n | ∀ i, |x i-y i| < rho} ≤
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < rho})
            {x | M ≤ u (x,s)} →
        ∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < 2*rho} ×ˢ
            Ioo (s+rho^(2:ℝ)*delta/2) (s+rho^(2:ℝ)*delta)),
          eta*M ≤ u z := by
  obtain ⟨S,L,beta,C,nu,m,hS,hS1,hL,hbeta,hbeta1,hC,
      hnu,hnu1,hdr4a,hmpos,_hgeometry,_hvolume,_hthreshold,_hcount,hreceiver⟩ :=
    Wiener.Resolutivity.Regularity.dr7_step2_claim1 hn alpha halpha halpha1
  let eta : ℝ := min (L/(2:ℝ)^(m+1)) (1/2)
  have heta : 0 < eta := by
    dsimp [eta]
    exact lt_min (by positivity) (by norm_num)
  have heta1 : eta < 1 := by
    dsimp [eta]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨eta,S,1/2,2,heta,heta1,hS,hS1,by norm_num,by norm_num,by norm_num,?_⟩
  intro y s M rho U u hM hrho hu hU hcover hnon hu0 htrace hdonor
  have hcombined :=
    hreceiver M rho y s U u hM hrho hu hU hcover hnon hu0 htrace hdonor
  simpa only [eta] using hcombined.2.2.2.2

private abbrev dr7_step2_claim2 {n : ℕ} (hn : 1 ≤ n) (alpha : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) :=
  dr7_step2_claim1 hn alpha halpha halpha1

private abbrev dr7_step2 {n : ℕ} (hn : 1 ≤ n) (alpha : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) :=
  dr7_step2_claim1 hn alpha halpha halpha1

end Wiener.Resolutivity.Regularity
end
