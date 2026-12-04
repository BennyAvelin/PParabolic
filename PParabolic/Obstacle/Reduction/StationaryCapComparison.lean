/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.Poisson
public import PParabolic.GeneralReference.Balayage
import PParabolic.Analysis.Geometry.ComparisonTopology
import PParabolic.Elliptic.Capacity.StationaryMajorant
import PParabolic.Obstacle.Reduction.BoundedReduction
import PParabolic.Obstacle.Reduction.ContinuousEnvelope

/-! Comparison of the continuation balayage with a stationary elliptic cap. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory
open scoped Topology ENNReal

namespace PParabolic.GeneralReference

/-- (manuscript, `def:reduction`; `subsec:capacity-foundations`): choose the same canonical weak
representative and continuous stationary Poisson cap, and compare them throughout the
continuation by placing the cap in the full majorant class and regularizing. -/
theorem obstacle_cap_comparison {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b) :
    ∃ u : Space n × ℝ → ℝ,
      (∀ z : GeneralReference.continuation D b,
        (u z.val : EReal) = GeneralReference.balayage p D b ψ z) ∧
      IsSuperparabolic p (GeneralReference.continuation D b)
        (fun z => (u z : EReal)) ∧
      IsWeakSupersolution p (GeneralReference.continuation D b) u ∧
      (∀ z : GeneralReference.continuation D b, 0 ≤ u z.val) ∧
      (∀ c : ℝ, (∀ y : Space n × ℝ, ψ.function y ≤ c) →
        ∀ z : GeneralReference.continuation D b, u z.val ≤ c) ∧
      ∃ a : ℝ, 0 ≤ a ∧ (∀ y : Space n × ℝ, ψ.function y ≤ a) ∧
      ∃ (B : FunctionSpaces.W1pFunction D.carrier p.q)
        (v : Space n → ℝ) (c : ℝ)
        (W : Space n × ℝ → EReal),
        Elliptic.Internal.Comparison.HasAffineTrace p D.carrier
          (fun _ => 0) B ∧
        Elliptic.Internal.Comparison.PoissonEquation p D.carrier D.geometry.1
          D.geometry.2.2.1 D.geometry.2.2.2 B ∧
        v =ᵐ[volume.restrict D.carrier] B.toFun ∧
        ContinuousOn v (closure D.carrier) ∧
        (∀ x ∈ frontier D.carrier, v x = 0) ∧
        (∀ x ∈ closure D.carrier, 0 ≤ v x) ∧
        (∀ x ∈ D.carrier, 0 < v x) ∧
        0 ≤ c ∧
        W = (fun z => ((min a (c * v z.1) : ℝ) : EReal)) ∧
        IsWeakSupersolution p (D.carrier ×ˢ Ioi b)
          (fun z => min a (c * v z.1)) ∧
        ContinuousOn (fun x => min a (c * v x)) (closure D.carrier) ∧
        IsSuperparabolic p (GeneralReference.continuation D b) W ∧
        (∀ z ∈ GeneralReference.continuation D b, (0 : EReal) ≤ W z) ∧
        (∀ z ∈ tsupport ψ.function, (a : EReal) ≤ W z) ∧
        (∀ x ∈ frontier D.carrier, ∀ t : ℝ, W (x, t) = 0) ∧
        (∀ z : GeneralReference.continuation D b,
          (0 : EReal) ≤ (u z.val : EReal) ∧
            (u z.val : EReal) ≤ W z.val) := by
  obtain ⟨u, huEq, huSuper, huWeak, huNonneg, huBound⟩ :=
    exists_bounded_weakSupersolution_eq_balayage hn p hp D b ψ
  obtain ⟨M, hM⟩ := ψ.bounded
  let a : ℝ := max 0 M
  have ha : 0 ≤ a := le_max_left _ _
  have hψa (y : Space n × ℝ) : ψ.function y ≤ a :=
    (hM (mem_range_self y)).trans (le_max_right _ _)
  let U : Set (Space n × ℝ) := GeneralReference.continuation D b
  have hU : IsOpen U := by
    change IsOpen (D.carrier ×ˢ Ioi b)
    exact D.geometry.1.prod isOpen_Ioi
  let K : Set (Space n × ℝ) := tsupport ψ.function
  have hK : IsCompact K := ψ.compactSupport.isCompact
  have hKU : K ⊆ GeneralReference.continuation D b := ψ.support_subset
  obtain ⟨B, v, c, W, htrace, hpoisson, hva, hvcont, hvboundary,
      hvnonneg, hvpos, hc, hWform, hWweak, hWcont, hWsuper, hWnonneg,
      hWdom, hWboundary⟩ :=
    PParabolic.Elliptic.Internal.exists_stationary_poisson_majorant
      hn p hp D b K hK hKU a ha
  have hψU : ∀ z ∈ U, 0 ≤ ψ.function z ∧ ψ.function z ≤ a := by
    intro z hz
    exact ⟨ψ.nonneg z, hψa z⟩
  have hFormula :=
    Obstacle.Internal.Comparison.bounded_reduction_source p U hU a ha
      ψ.function hψU
  have hWmember : W ∈ Supersolutions.Comparison.pointwiseMajorants p U ψ.function := by
    refine ⟨hWsuper, ?_⟩
    intro z hz
    refine ⟨hWnonneg z hz, ?_⟩
    by_cases hKz : z ∈ K
    · exact (EReal.coe_le_coe_iff.mpr (hψa z)).trans (hWdom z hKz)
    · have hψzero : ψ.function z = 0 := by
        by_contra hne
        have hzK : z ∈ tsupport ψ.function := by
          change z ∈ closure {y | ψ.function y ≠ 0}
          exact subset_closure hne
        exact hKz hzK
      rw [hψzero]
      exact hWnonneg z hz
  have hWbounded := hFormula.2.1 W hWmember
  have hredLeW (z : Space n × ℝ) (hz : z ∈ U) :
      Supersolutions.Comparison.pointwiseReduction p U ψ.function z ≤ W z := by
    rw [← hFormula.2.2.1 z hz]
    change (⨅ w : Obstacle.Internal.Comparison.boundedPointwiseMajorants
      p U ψ.function a, w.val z) ≤ W z
    calc
      (⨅ w : Obstacle.Internal.Comparison.boundedPointwiseMajorants
        p U ψ.function a, w.val z) ≤ min (W z) (a : EReal) :=
          iInf_le_of_le ⟨fun y => min (W y) (a : EReal), hWbounded⟩ le_rfl
      _ ≤ W z := min_le_left _ _
  have hWcontinuous : ContinuousOn W U := by
    rw [hWform]
    apply continuous_coe_real_ereal.comp_continuousOn
    exact hWcont.comp continuous_fst.continuousOn (by
      intro z hz
      exact subset_closure hz.1)
  have hWlsc : LowerSemicontinuousOn W U := hWcontinuous.lowerSemicontinuousOn
  have hregW :=
    Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hU W
  have hregWeq (z : Space n × ℝ) (hz : z ∈ U) :
      Analysis.Comparison.lowerRegularization U W z = W z := by
    apply le_antisymm
    · exact hregW.2.1 z hz
    · exact hregW.2.2 W hWlsc (fun y _ => le_rfl) z hz
  have hbalLeW (z : GeneralReference.continuation D b) :
      GeneralReference.balayage p D b ψ z ≤ W z.val := by
    change Analysis.Comparison.lowerRegularization U
      (Supersolutions.Comparison.pointwiseReduction p U ψ.function) z.val ≤ W z.val
    calc
      Analysis.Comparison.lowerRegularization U
          (Supersolutions.Comparison.pointwiseReduction p U ψ.function) z.val ≤
          Analysis.Comparison.lowerRegularization U W z.val :=
        Analysis.Comparison.lowerRegularization_mono_on U _ _ hredLeW z.val
      _ = W z.val := hregWeq z.val z.property
  refine ⟨u, huEq, huSuper, huWeak, huNonneg, huBound,
    a, ha, hψa, B, v, c, W, htrace, hpoisson, hva, hvcont, hvboundary,
    hvnonneg, hvpos, hc, hWform, hWweak, hWcont, hWsuper, hWnonneg,
    hWdom, hWboundary, ?_⟩
  intro z
  refine ⟨?_, ?_⟩
  · simpa only [EReal.coe_zero] using EReal.coe_le_coe_iff.mpr (huNonneg z)
  · exact (huEq z).trans_le (hbalLeW z)


end PParabolic.GeneralReference
