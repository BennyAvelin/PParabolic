/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Order.Filter.Defs
public import PParabolic.Equation.Scaling.Definitions
public import PParabolic.Equation.Scaling.Geometry
public import PParabolic.Regularity.Degenerate.MeasureToPointBackwardEnergy
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PParabolic.Equation.Weak.JointTest
public import PParabolic.Regularity.Continuity.StrictBandEnergy.StrictSliceVectorBands
import PParabolic.Regularity.Continuity.StrictBandEnergy.EndpointEnergyEstimate
import PParabolic.Regularity.Continuity.StrictBandEnergy.Terminal
import PParabolic.Regularity.Continuity.StrictBandEnergy.FixedCutoffEnergyComparison
import PParabolic.Regularity.Continuity.StrictBandEnergy.FixedCutoffAndTerminalEnergy
import PParabolic.Regularity.Continuity.StrictBandEnergy.BandConstant
import PParabolic.Regularity.Continuity.StrictBandEnergy.ConstantsFirst
import Mathlib.Tactic
namespace Wiener
end Wiener


public section

open Set MeasureTheory
open Filter
open scoped ENNReal NNReal Topology

namespace Wiener

private theorem dr64_restricted_real_bound_to_volume
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (Q : Set α)
    (hQ : MeasurableSet Q) (hQfinite : μ Q ≠ ∞)
    (w : α → ℝ) (k B : ℝ) (hw : AEStronglyMeasurable w (μ.restrict Q))
    (hB : 0 ≤ B)
    (hbound : (μ.restrict Q).real {x | w x ≤ k} ≤ B) :
    μ {x | x ∈ Q ∧ w x ≤ k} ≤ ENNReal.ofReal B := by
  let wM : α → ℝ := AEMeasurable.mk w hw.aemeasurable
  let L : Set α := {x | w x ≤ k}
  let LM : Set α := {x | wM x ≤ k}
  have hwM : Measurable wM := hw.aemeasurable.measurable_mk
  have hLM : MeasurableSet LM := by
    dsimp [LM, wM]
    exact measurableSet_le hwM measurable_const
  have hL : L =ᵐ[μ.restrict Q] LM := by
    filter_upwards [hw.aemeasurable.ae_eq_mk] with x hx
    apply propext
    change (w x ≤ k) ↔ (wM x ≤ k)
    rw [hx]
  have hLfinite : (μ.restrict Q) L ≠ ∞ :=
    measure_ne_top_of_subset (subset_univ L)
      (by simpa [Measure.restrict_apply_univ] using hQfinite)
  have hBoundENN : (μ.restrict Q) L ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal hLfinite]
    exact (ENNReal.ofReal_le_ofReal_iff hB).2 hbound
  have hLpred : ∀ᵐ x ∂μ.restrict Q, x ∈ L ↔ x ∈ LM := by
    filter_upwards [hL] with x hx
    change L x ↔ LM x
    rw [hx]
  have hAEall : ∀ᵐ x ∂μ, x ∈ Q → (x ∈ L ↔ x ∈ LM) :=
    (ae_restrict_iff' hQ).mp hLpred
  have hInter : {x | x ∈ Q ∧ x ∈ L} =ᵐ[μ]
      {x | x ∈ Q ∧ x ∈ LM} := by
    filter_upwards [hAEall] with x hx
    apply propext
    constructor
    · rintro ⟨hxQ, hxL⟩
      exact ⟨hxQ, (hx hxQ).mp hxL⟩
    · rintro ⟨hxQ, hxLM⟩
      exact ⟨hxQ, (hx hxQ).mpr hxLM⟩
  calc
    μ {x | x ∈ Q ∧ x ∈ L} = μ {x | x ∈ Q ∧ x ∈ LM} := measure_congr hInter
    _ = (μ.restrict Q) LM := by
      rw [Measure.restrict_apply hLM]
      congr 1
      ext x
      exact and_comm
    _ = (μ.restrict Q) L := (measure_congr hL).symm
    _ ≤ ENNReal.ofReal B := hBoundENN


private theorem dr64_claim13_structural_first {n : ℕ} (hn : 1 ≤ n) :
    ∃ (η : PParabolic.Space n → ℝ) (θ : ℝ → ℝ) (Lη Lθ : ℝ≥0),
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 8} ∧
      (∀ x, η x ∈ Icc 0 1) ∧
      (∀ x ∈ closure {x : PParabolic.Space n | ∀ i, |x i| < 4}, η x = 1) ∧
      LipschitzWith Lη η ∧
      (∀ x i, |fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤ (Lη:ℝ)) ∧
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ Ioo (1/16:ℝ) 2 ∧
      (∀ t, θ t ∈ Icc 0 1) ∧
      (∀ t ∈ Icc (1/8:ℝ) 1, θ t = 1) ∧
      LipschitzWith Lθ θ ∧ (∀ t, |deriv θ t| ≤ (Lθ:ℝ)) ∧
      ∀ (p : PParabolic.Exponent), 2 < p.val → ∃ νb : ℝ, 0 < νb ∧ νb < 1 ∧
      ∃ (Cdr1 C C8 : ℝ), 0 < Cdr1 ∧ 0 < C ∧ 0 < C8 ∧
      ∀ (β : ℝ), 0 < β → β ≤ 1 →
      ∃ (Cband : ℝ) (m0 : ℕ),
        0 < Cband ∧ C ≤ Cband ∧ (C8/Cdr1)*C ≤ Cband ∧ 1 ≤ m0 ∧
      (∀ m : ℕ, m0 ≤ m → 8*Cband*(m:ℝ)^(-((p.val-1)/p.val)) <
        νb*((2*(min (1/4:ℝ) (4^(-1/p.val))))^n*(min (1/4:ℝ) (4^(-1/p.val)))^p.val)) ∧
      (∀ (x : PParabolic.Space n) (t : ℝ), (∀ i, |x i| < 2) → 6 < t → t < 8 →
        let hh : ℝ := min (1/4:ℝ) (4^(-1/p.val))
        let t₀ := min (t+hh^p.val*(3/4)^p.val/2) ((t+8)/2)
        t < t₀ ∧ t₀ < 8 ∧
        closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x t₀ hh p) ⊆
          ({y : PParabolic.Space n | ∀ i, |y i| < 4} ×ˢ Ioo (1:ℝ) 8) ∧
        (x,t) ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x t₀ (3*hh/4) p) ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (L0 : ℝ), 0 < L0 →
      ∀ (S : ℝ), S = 8*(L0/(2:ℝ)^m)^(2-p.val) →
      let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
              let K8 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 8}
              let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
              let Z : PParabolic.Space n × ℝ → ℝ :=
                PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest η (fun t => θ (S⁻¹*t))
              (∀ z, Z z ∈ Icc 0 1) ∧
              LipschitzWith (Lη + Lθ*‖S⁻¹‖₊) Z ∧
              (∀ t, tsupport (fun x : PParabolic.Space n => Z (x,t)) ⊆ closure K8) ∧
              (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖ ≤ (n:ℝ)*(Lη:ℝ)) ∧
              (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z| ≤ (Lθ:ℝ)/S) ∧
              (∀ x ∈ closure K4, ∀ t ∈ Icc (S/8) S, Z (x,t)=1) ∧
              (∀ a, a < S/16 → ∀ x, Z (x,a)=0) ∧
              (∀ a S' : ℝ, 0 < a → a < S/16 → S/8 < S' → S' < S →
                IsCompact (closure (K8 ×ˢ Ioo a S')) ∧
                closure (K8 ×ˢ Ioo a S') ⊆ K16 ×ˢ Ioo (0:ℝ) S) ∧
              ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U → K16 ×ˢ Ioo (0:ℝ) S ⊆ U →
              ∀ (w : PParabolic.Space n × ℝ → ℝ),
                PParabolic.IsWeakSupersolution p U w →
                (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 0 S, 0 ≤ w z) →
                (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
                  β*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
                    (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) →
                ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                  PParabolic.IsWeakSupersolutionWith p U w G ∧
                  (
                      let K4 : Set (PParabolic.Space n) := Metric.ball (0:PParabolic.Space n) 4
                      let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder K4 (S/8) S
                      let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
                      let A : Set (PParabolic.Space n × ℝ) := {z | z ∈ Q ∧ w z ≤ L0/(2:ℝ)^m}
                      let D : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
                        {z | z ∈ Q ∧ L0/(2:ℝ)^(j+1) < w z ∧ w z < L0/(2:ℝ)^j}
                      A = {z | w z ≤ L0/(2:ℝ)^m} ∩ Q ∧
                      (∀ (j : ℕ), j < m → D j =
                        {z | L0/(2:ℝ)^(j+1) < w z} ∩ {z | w z < L0/(2:ℝ)^j} ∩ Q) ∧
                      (∀ (i : ℕ), i < m → ∀ (j : ℕ), j < m → i ≠ j → Disjoint (D i) (D j)) ∧
                      (∀ (j : ℕ), j < m → μ (D j) = volume (D j)) ∧
                      (∑ j ∈ Finset.range m, volume (D j)) ≤ volume K4 * ENNReal.ofReal S ∧
                      (let r : ℝ := (p.val-1)/p.val
                       ∀ (j : ℕ), j < m →
                         μ.real A ≤ Cband * S^(1/p.val) * (μ.real (D j))^r) ∧
                      (let r : ℝ := (p.val-1)/p.val
                       μ.real A ≤ Cband * S * (m:ℝ)^(-r))) ∧
                  (
                      PParabolic.IsWeakSupersolutionWith p U w G ∧
                        (∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
                          β*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
                            (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) ∧
                        (∀ᵐ t ∂volume.restrict (Ioo (S/8) S), ∀ j < m,
                          (∀ x, L0 < w (x,t) →
                            min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2) = 0) ∧
                          (∀ x, w (x,t) ≤ (L0/(2:ℝ)^j)/2 →
                            min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2) =
                              (L0/(2:ℝ)^j)/2) ∧
                          PParabolic.FunctionSpaces.HasWeakGradientOn {x : PParabolic.Space n | ∀ i, |x i| < 4}
                            (fun x => min (max (L0/(2:ℝ)^j-w (x,t)) 0) ((L0/(2:ℝ)^j)/2))
                            (fun x => (if (L0/(2:ℝ)^j)/2 < w (x,t) ∧
                                w (x,t) < L0/(2:ℝ)^j then -G (x,t) else 0).toVec) ∧
                          ((L0/(2:ℝ)^j)/2 *
                            (volume {x : PParabolic.Space n | (∀ i, |x i| < 4) ∧
                              w (x,t) ≤ (L0/(2:ℝ)^j)/2}).toReal ≤
                            8*(1+β⁻¹) * ∑ i : Fin n,
                              ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 4},
                                |if (L0/(2:ℝ)^j)/2 < w (x,t) ∧
                                  w (x,t) < L0/(2:ℝ)^j then -G (x,t) i else 0|))
) ∧
                  (
                      ∀ᵐ t ∂volume.restrict (Ioo (S/8) S), ∀ j < m,
                        ((L0/(2:ℝ)^j)/2 *
                          (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4)).real
                            {x | w (x,t) ≤ L0/(2:ℝ)^(j+1)} ≤
                          (8*(1+β⁻¹)*(n:ℝ)) *
                            ∫ x in {x | L0/(2:ℝ)^(j+1) < w (x,t) ∧
                              w (x,t) < L0/(2:ℝ)^j}, ‖G (x,t)‖
                                ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 4))
) ∧
                  (let k : ℝ := L0/(2:ℝ)^m
                      let τ := k^(2-p.val)
                      let F := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 τ
                      let z := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1 τ k w
                      let U' := F ⁻¹' U
                      let B := {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (1:ℝ) 8
                      PParabolic.IsWeakSupersolutionWith p U w G ∧
                        PParabolic.IsWeakSupersolutionWith p U' z
                          (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 0 1 τ k G) ∧
                        PParabolic.IsWeakSupersolution p U' z ∧
                        B ⊆ U' ∧
                        (∀ᵐ y ∂volume.restrict B, 0 ≤ z y) ∧
                        volume {y : PParabolic.Space n × ℝ | y ∈ PParabolic.spaceTimeCylinder
                            (Metric.ball (0 : PParabolic.Space n) 4) 1 8 ∧ z y ≤ 1} ≤
                          ENNReal.ofReal (8*Cband*(m:ℝ)^(-((p.val-1)/p.val)))
) ∧
                  (m0 ≤ m → let k : ℝ := L0/(2:ℝ)^m
                            ∃ I : Set {q : PParabolic.Space n × ℝ // q ∈ PParabolic.Regularity.Internal.dr64ReceiverTarget n}, I.Countable ∧
                              PParabolic.Regularity.Internal.dr64ReceiverTarget n ⊆
                                ⋃ q : PParabolic.Space n × ℝ, ⋃ hq : q ∈ PParabolic.Regularity.Internal.dr64ReceiverTarget n,
                                  ⋃ _hqI : (⟨q,hq⟩ ∈ I), PParabolic.Regularity.Internal.dr64ReceiverRegion p ⟨q,hq⟩ ∧
                              (∀ q ∈ I,
                                closure (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q) ⊆
                                  (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1
                                    (k^(2-p.val))) ⁻¹' U ∧
                                (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q),
                                  0 ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                                    (k^(2-p.val)) k w y) ∧
                                volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q) =
                                  ENNReal.ofReal ((2*(min (1/4:ℝ) (4^(-1/p.val))))^n *
                                    (min (1/4:ℝ) (4^(-1/p.val)))^p.val) ∧
                                volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q ∩
                                  {y | PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                                    (k^(2-p.val)) k w y ≤ 1}) ≤
                                  ENNReal.ofReal νb * volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q) ∧
                                ∀ᵐ y ∂volume.restrict (PParabolic.Regularity.Internal.dr64ReceiverRegion p q),
                                  (1/2:ℝ) ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                                    (k^(2-p.val)) k w y) ∧
                              (∀ q ∈ I,
                                PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q ∩
                                  {y | PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                                    (k^(2-p.val)) k w y ≤ 1} ⊆
                                  {y | y ∈ PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) 1 8 ∧
                                    PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1 (k^(2-p.val)) k w y ≤ 1} ∧
                                volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q ∩
                                  {y | PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                                    (k^(2-p.val)) k w y ≤ 1}) <
                                  ENNReal.ofReal νb * volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q)) ∧
                              (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.Internal.dr64ReceiverTarget n),
                                (1/2:ℝ) ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                                  (k^(2-p.val)) k w y) ∧
                              ∀ᵐ y ∂volume.restrict
                                ({x : PParabolic.Space n | ∀ i, |x i| < 2} ×ˢ Ioo (3*S/4) S), k/2 ≤ w y) ∧
                  (∀ j ≤ m,
                    (∫⁻ z in K4 ×ˢ Ioo (S/8) S,
                      ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val)
                        ∂volume ≤ ENNReal.ofReal (Cband*((L0/(2:ℝ)^j)^p.val*S+
                          (L0/(2:ℝ)^j)^2))) ∧
                    (∫⁻ z in K4 ×ˢ Ioo (S/8) S,
                      ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val)
                        ∂volume ≤ ENNReal.ofReal (Cband*(L0/(2:ℝ)^j)^p.val*S)) ∧
                    (Cband*((L0/(2:ℝ)^j)^p.val*S+(L0/(2:ℝ)^j)^2) ≤
                      (2*Cband)*((L0/(2:ℝ)^j)^p.val*S)) ∧
                    ∀ a S' : ℝ, 0 < a → a < S/16 → S/8 < S' → S' < S →
                      ENNReal.ofReal C8 * (∫⁻ z, ENNReal.ofReal
                        ((max (L0/(2:ℝ)^j-w z) 0)^p.val * Z z^(p.val-p.val) *
                          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
                         (max (L0/(2:ℝ)^j-w z) 0)^2 * Z z^(p.val-1) *
                          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
                        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 a S') ≤
                      ENNReal.ofReal (Cband*((L0/(2:ℝ)^j)^p.val*S+(L0/(2:ℝ)^j)^2))) ∧
                  ∀ j ≤ m,
                    (∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
                      PParabolic.FunctionSpaces.HasWeakGradientOn K4
                        (fun x => max (L0/(2:ℝ)^j-w (x,t)) 0)
                        (fun x i => if w (x,t)<L0/(2:ℝ)^j then -G (x,t) i else 0)) ∧
                    (L0/(2:ℝ)^j)^(2-p.val) ≤ S ∧
                    (∫⁻ z in K4 ×ˢ Ioo (S/8) S,
                      ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val)
                        ∂volume ≤ ENNReal.ofReal (C*((L0/(2:ℝ)^j)^p.val*S+
                          (L0/(2:ℝ)^j)^2)) ∧
                    (∫⁻ z in K4 ×ˢ Ioo (S/8) S,
                      ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val)
                        ∂volume ≤ ENNReal.ofReal (C*(L0/(2:ℝ)^j)^p.val*S)) ∧
                    Tendsto (fun s : ℝ => ∫⁻ z in K4 ×ˢ Ioo (S/8) s,
                      ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val) ∂volume)
                      (nhdsWithin S (Iio S))
                      (𝓝 (∫⁻ z in K4 ×ˢ Ioo (S/8) S,
                        ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val) ∂volume)) ∧
                    (C*((L0/(2:ℝ)^j)^p.val*S+(L0/(2:ℝ)^j)^2) ≤
                      (2*C)*((L0/(2:ℝ)^j)^p.val*S)) ∧
                    (∀ a S' : ℝ, 0 < a → a < S/16 → S/8 < S' → S' < S →
                      ENNReal.ofReal Cdr1 * (∫⁻ z, ENNReal.ofReal
                        ((max (L0/(2:ℝ)^j-w z) 0)^p.val * Z z^(p.val-p.val) *
                          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
                         (max (L0/(2:ℝ)^j-w z) 0)^2 * Z z^(p.val-1) *
                          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
                        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 a S') ≤
                      ENNReal.ofReal (C*((L0/(2:ℝ)^j)^p.val*S+(L0/(2:ℝ)^j)^2))) ∧
                    (∀ a S' : ℝ, 0 < a → a < S/16 → S/8 < S' → S' < S →
                      ENNReal.ofReal C8 * (∫⁻ z, ENNReal.ofReal
                        ((max (L0/(2:ℝ)^j-w z) 0)^p.val * Z z^(p.val-p.val) *
                          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
                         (max (L0/(2:ℝ)^j-w z) 0)^2 * Z z^(p.val-1) *
                          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
                        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 a S') ≤
                      ENNReal.ofReal ((C8/Cdr1)*C*((L0/(2:ℝ)^j)^p.val*S+(L0/(2:ℝ)^j)^2))) ∧
                    (∀ a S' : ℝ, 0 < a → a < S/16 → S/8 < S' → S' < S →
                      let k : ℝ := L0/(2:ℝ)^j
              let K8 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 8}
              (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 a S', max (k-w z) 0 ≤ k) ∧
              (essSup (fun t => ∫⁻ x in K8,
                ENNReal.ofReal (Z (x,t)^p.val * (max (k-w (x,t)) 0)^2))
                  (volume.restrict (Ioo a S')) +
               ∫⁻ z, ENNReal.ofReal (Z z^p.val * ‖if w z < k then -G z else 0‖^p.val)
                  ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 a S' ≤
               ENNReal.ofReal C8 * ∫⁻ z, ENNReal.ofReal
                ((max (k-w z) 0)^p.val * Z z^(p.val-p.val) *
                    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
                  (max (k-w z) 0)^2 * Z z^(p.val-1) *
                    |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
                  ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 a S')) ∧
            ∀ a S' : ℝ, 0 < a → a < S/16 → S/8 < S' → S' < S →
              (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a S',
                max (L0/(2:ℝ)^j-w z) 0 ≤ L0/(2:ℝ)^j) ∧
              (let D : Set (PParabolic.Space n) :=
                  {x | ∀ i, |x i - (0:PParabolic.Space n) i| < 16};
                essSup (fun t => ∫⁻ x in D,
                  ENNReal.ofReal (Z (x,t)^p.val *
                    (max (L0/(2:ℝ)^j-w (x,t)) 0)^2))
                    (volume.restrict (Ioo a S')) +
                ∫⁻ z, ENNReal.ofReal
                  (Z z^p.val *
                    ‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val)
                  ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a S' ≤
                ENNReal.ofReal Cdr1 *
                ∫⁻ z, ENNReal.ofReal
                  ((max (L0/(2:ℝ)^j-w z) 0)^p.val * Z z^(p.val-p.val) *
                    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
                   (max (L0/(2:ℝ)^j-w z) 0)^2 * Z z^(p.val-1) *
                    |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
                  ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a S') ∧
              (ENNReal.ofReal Cdr1 *
                (∫⁻ z, ENNReal.ofReal
                  ((max (L0/(2:ℝ)^j-w z) 0)^p.val * Z z^(p.val-p.val) *
                    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
                   (max (L0/(2:ℝ)^j-w z) 0)^2 * Z z^(p.val-1) *
                    |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
                  ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a S')) ≤
                ENNReal.ofReal (C*((L0/(2:ℝ)^j)^p.val*S+
                  (L0/(2:ℝ)^j)^2))) := by
  obtain ⟨η,θ,Lη,Lθ,hη,hcη,hsη,hη01,hηone,hηlip,hηderiv,
    hθ,hcθ,hsθ,hθ01,hθone,hθlip,hθderiv,hP⟩ := PParabolic.Regularity.Internal.dr64_claim13_constants_first hn
  refine ⟨η,θ,Lη,Lθ,hη,hcη,hsη,hη01,hηone,hηlip,hηderiv,
    hθ,hcθ,hsθ,hθ01,hθone,hθlip,hθderiv,?_⟩
  intro p hp
  obtain ⟨νb,hν,hν1,hReceiver⟩ := PParabolic.Regularity.Internal.dr64_step1_claim5_source_application hn p hp
  obtain ⟨Cdr1,C,C8,hCdr1,hC,hC8,hBeta⟩ := hP p hp
  refine ⟨νb,hν,hν1,Cdr1,C,C8,hCdr1,hC,hC8,?_⟩
  intro β hβ hβ1
  obtain ⟨Cband,hCband,hdom,hdomRatio,hAll⟩ := hBeta β hβ hβ1
  let r : ℝ := (p.val-1)/p.val
  let hh : ℝ := min (1/4:ℝ) (4^(-1/p.val))
  let V : ℝ := (2*hh)^n*hh^p.val
  have hr : 0 < r := by dsimp [r]; exact div_pos (by linarith) (by linarith)
  have hV : 0 < V := by dsimp [V,hh]; positivity
  have htarget : 0 < νb*V/(8*Cband) := by positivity
  have htend : Tendsto (fun m : ℕ => (m:ℝ)^(-r)) atTop (𝓝 (0:ℝ)) :=
    (tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ m : ℕ in atTop, (m:ℝ)^(-r) < νb*V/(8*Cband) :=
    htend.eventually (Iio_mem_nhds htarget)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hevent
  let m0 : ℕ := max N 1
  have hm0 : 1 ≤ m0 := le_max_right N 1
  have hsmall : ∀ m : ℕ, m0 ≤ m → 8*Cband*(m:ℝ)^(-r) < νb*V := by
    intro m hm
    have hmN : N ≤ m := le_trans (le_max_left N 1) hm
    have hmul := mul_lt_mul_of_pos_left (hN m hmN) (by positivity : 0 < 8*Cband)
    have hid : 8*Cband*(νb*V/(8*Cband)) = νb*V := by field_simp
    linarith
  refine ⟨Cband,m0,hCband,hdom,hdomRatio,hm0,?_,?_,?_⟩
  · simpa only [r,hh,V] using hsmall
  · intro x t hx ht1 ht2
    have hg := PParabolic.Regularity.Internal.dr64_step1_claim5_receiver_geometry p hp x t hx ⟨ht1,ht2⟩
    exact ⟨hg.2.2.2.1,hg.2.2.2.2.1,hg.2.2.2.2.2⟩
  · intro m hm L0 hL0 S hS
    have hm1 : 1 ≤ m := hm
    have hSpos : 0 < S := by rw [hS]; positivity
    have hk : 0 < L0/(2:ℝ)^m := by positivity
    obtain ⟨hZ01,hZlip,hZsupport,hZsp,hZtime,hZone,hZbottom,hEndpoints,hData⟩ :=
      hAll m hm1 L0 hL0 S hS
    refine ⟨hZ01,hZlip,hZsupport,hZsp,hZtime,hZone,hZbottom,hEndpoints,?_⟩
    intro U hU hcontain w hw hnon hfrac
    obtain ⟨G,hRaw,hClaims,hLevels⟩ := hData U hU hcontain w hw hnon hfrac
    rcases hClaims with ⟨hA,hD,hdis,hmeas,hsum,hband,hfinal⟩
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) (S/8) S
    have hQmeas : MeasurableSet Q := by
      dsimp [Q,PParabolic.spaceTimeCylinder]
      exact measurableSet_ball.prod measurableSet_Ioo
    have hQfinite : volume Q ≠ ∞ := by
      dsimp [Q,PParabolic.spaceTimeCylinder]
      exact (Metric.isBounded_ball.prod (Metric.isBounded_Ioo (S/8) S)).measure_lt_top.ne
    have hQsub : Q ⊆ U := by
      intro z hz
      change z.1 ∈ Metric.ball (0:PParabolic.Space n) 4 ∧ z.2 ∈ Ioo (S/8) S at hz
      have hx : z.1 ∈ {x : PParabolic.Space n | ∀ i, |x i| < 4} := by
        simpa [PParabolic.Regularity.Internal.dr64_coordinate_cube_eq_ball_export 4 (by norm_num)] using hz.1
      exact hcontain ⟨by intro i; exact lt_trans (hx i) (by norm_num : (4:ℝ)<16),
        ⟨by linarith [hz.2.1],hz.2.2⟩⟩
    have hwmeas : AEStronglyMeasurable w (volume.restrict Q) :=
      hRaw.1.1.mono_measure (Measure.restrict_mono hQsub le_rfl)
    have hAE : {z : PParabolic.Space n × ℝ | z ∈ Q ∧ w z ≤ L0/(2:ℝ)^m} =ᵐ[volume.restrict Q]
        {z | w z ≤ L0/(2:ℝ)^m} := by
      filter_upwards [ae_restrict_mem hQmeas] with z hz
      apply propext
      change (z ∈ Q ∧ w z ≤ L0/(2:ℝ)^m) ↔ w z ≤ L0/(2:ℝ)^m
      simp [hz]
    have hreal : (volume.restrict Q).real {z | w z ≤ L0/(2:ℝ)^m} ≤
        Cband*S*(m:ℝ)^(-r) := by
      have heq := measure_congr hAE
      simpa only [Measure.real,heq,Q,r] using hfinal
    have hB : 0 ≤ Cband*S*(m:ℝ)^(-r) := by positivity
    have hvol := dr64_restricted_real_bound_to_volume volume Q hQmeas hQfinite w
      (L0/(2:ℝ)^m) (Cband*S*(m:ℝ)^(-r)) hwmeas hB hreal
    have hclaim2 := PParabolic.Regularity.Internal.dr64_step1_claim2_fixed_raw hn hp m L0 β S hL0 hβ hβ1 hS
      U hcontain w G hRaw hfrac
    have hvector := PParabolic.Regularity.Internal.dr64_claim2_to_strict_vector_bands hn hp m L0 β S hL0 hβ hβ1 hS
      U hcontain w G hRaw hfrac
    have hclaim4 := PParabolic.Regularity.Internal.dr64_step1_claim4_fully_exported p (L0/(2:ℝ)^m) S Cband m hk hS
      U hcontain w G hRaw hnon (by simpa only [Q,r] using hvol)
    have hcommon : ∀ j ≤ m,
        (∫⁻ z in {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S,
          ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val) ∂volume ≤
          ENNReal.ofReal (Cband*((L0/(2:ℝ)^j)^p.val*S+(L0/(2:ℝ)^j)^2))) ∧
        (∫⁻ z in {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S,
          ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val) ∂volume ≤
          ENNReal.ofReal (Cband*(L0/(2:ℝ)^j)^p.val*S)) ∧
        (Cband*((L0/(2:ℝ)^j)^p.val*S+(L0/(2:ℝ)^j)^2) ≤
          (2*Cband)*((L0/(2:ℝ)^j)^p.val*S)) ∧
        ∀ a S' : ℝ, 0 < a → a < S/16 → S/8 < S' → S' < S →
          ENNReal.ofReal C8 * (∫⁻ z, ENNReal.ofReal
            ((max (L0/(2:ℝ)^j-w z) 0)^p.val *
              (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest η (fun t => θ (S⁻¹*t)) z)^(p.val-p.val) *
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest η (fun t => θ (S⁻¹*t))) z‖^p.val +
             (max (L0/(2:ℝ)^j-w z) 0)^2 *
              (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest η (fun t => θ (S⁻¹*t)) z)^(p.val-1) *
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest η (fun t => θ (S⁻¹*t))) z|)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < 8} a S') ≤
          ENNReal.ofReal (Cband*((L0/(2:ℝ)^j)^p.val*S+(L0/(2:ℝ)^j)^2)) := by
      intro j hj
      rcases hLevels j hj with ⟨_hgrad,hscale,hbound1,hbound2,_hlim,_hcomparison,_hK8bound,hK8boundC8,_hK8,_hendpoints⟩
      have hpos : 0 ≤ (L0/(2:ℝ)^j)^p.val*S := by positivity
      have hsumPos : 0 ≤ (L0/(2:ℝ)^j)^p.val*S+(L0/(2:ℝ)^j)^2 := by positivity
      refine ⟨hbound1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hdom hsumPos)),?_,?_,?_⟩
      · exact hbound2.trans (ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_right hdom hpos]))
      · nlinarith [mul_nonneg hCband.le (sub_nonneg.mpr hscale)]
      · intro a S' ha ha16 hb8 hbS
        exact (hK8boundC8 a S' ha ha16 hb8 hbS).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hdomRatio hsumPos))
    have hreceiver : m0 ≤ m → let k : ℝ := L0/(2:ℝ)^m
                            ∃ I : Set {q : PParabolic.Space n × ℝ // q ∈ PParabolic.Regularity.Internal.dr64ReceiverTarget n}, I.Countable ∧
                              PParabolic.Regularity.Internal.dr64ReceiverTarget n ⊆
                                ⋃ q : PParabolic.Space n × ℝ, ⋃ hq : q ∈ PParabolic.Regularity.Internal.dr64ReceiverTarget n,
                                  ⋃ _hqI : (⟨q,hq⟩ ∈ I), PParabolic.Regularity.Internal.dr64ReceiverRegion p ⟨q,hq⟩ ∧
                              (∀ q ∈ I,
                                closure (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q) ⊆
                                  (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1
                                    (k^(2-p.val))) ⁻¹' U ∧
                                (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q),
                                  0 ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                                    (k^(2-p.val)) k w y) ∧
                                volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q) =
                                  ENNReal.ofReal ((2*(min (1/4:ℝ) (4^(-1/p.val))))^n *
                                    (min (1/4:ℝ) (4^(-1/p.val)))^p.val) ∧
                                volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q ∩
                                  {y | PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                                    (k^(2-p.val)) k w y ≤ 1}) ≤
                                  ENNReal.ofReal νb * volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q) ∧
                                ∀ᵐ y ∂volume.restrict (PParabolic.Regularity.Internal.dr64ReceiverRegion p q),
                                  (1/2:ℝ) ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                                    (k^(2-p.val)) k w y) ∧
                              (∀ q ∈ I,
                                PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q ∩
                                  {y | PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                                    (k^(2-p.val)) k w y ≤ 1} ⊆
                                  {y | y ∈ PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) 1 8 ∧
                                    PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1 (k^(2-p.val)) k w y ≤ 1} ∧
                                volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q ∩
                                  {y | PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                                    (k^(2-p.val)) k w y ≤ 1}) <
                                  ENNReal.ofReal νb * volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q)) ∧
                              (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.Internal.dr64ReceiverTarget n),
                                (1/2:ℝ) ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                                  (k^(2-p.val)) k w y) ∧
                              ∀ᵐ y ∂volume.restrict
                                ({x : PParabolic.Space n | ∀ i, |x i| < 2} ×ˢ Ioo (3*S/4) S), k/2 ≤ w y := by
      intro hmLarge
      obtain ⟨I,hI,hcov,hlocal,hscaled,hphysical⟩ :=
        hReceiver (L0/(2:ℝ)^m) S Cband m hk hS hCband hm1 U hU hcontain w hw hnon
          (by simpa only [Q,r] using hvol)
          (by simpa only [r,hh,V] using (le_of_lt (hsmall m hmLarge)))
      have hglobal := hclaim4.2.2.2.2.2
      have hstrict : ∀ q ∈ I,
          PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q ∩
            {y | PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
              ((L0/(2:ℝ)^m)^(2-p.val)) (L0/(2:ℝ)^m) w y ≤ 1} ⊆
            {y | y ∈ PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) 1 8 ∧
              PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                ((L0/(2:ℝ)^m)^(2-p.val)) (L0/(2:ℝ)^m) w y ≤ 1} ∧
          volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q ∩
            {y | PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
              ((L0/(2:ℝ)^m)^(2-p.val)) (L0/(2:ℝ)^m) w y ≤ 1}) <
            ENNReal.ofReal νb * volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q) := by
        intro q hq
        have hqtarget := q.property
        change (∀ i, |q.val.1 i| < 2) ∧ q.val.2 ∈ Ioo (6:ℝ) 8 at hqtarget
        have hgeom := PParabolic.Regularity.Internal.dr64_step1_claim5_receiver_geometry p hp q.val.1 q.val.2 hqtarget.1 hqtarget.2
        rcases hgeom with ⟨_,_,_,_,_,hcl,_⟩
        have hsub : PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q ⊆
            {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (1:ℝ) 8 := by
          apply subset_closure.trans
          simpa [PParabolic.Regularity.Internal.dr64ReceiverLargeRegion] using hcl
        have hset : PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q ∩
            {y | PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
              ((L0/(2:ℝ)^m)^(2-p.val)) (L0/(2:ℝ)^m) w y ≤ 1} ⊆
            {y | y ∈ PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) 1 8 ∧
              PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                ((L0/(2:ℝ)^m)^(2-p.val)) (L0/(2:ℝ)^m) w y ≤ 1} := by
          intro y hy
          refine ⟨?_,hy.2⟩
          have hy' := hsub hy.1
          simpa [PParabolic.spaceTimeCylinder,PParabolic.Regularity.Internal.dr64_coordinate_cube_eq_ball_export 4 (by norm_num)] using hy'
        refine ⟨hset,?_⟩
        rcases hlocal q hq with ⟨_,_,hvolume,_,_⟩
        have hlim : ENNReal.ofReal (8*Cband*(m:ℝ)^(-r)) < ENNReal.ofReal (νb*V) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (hsmall m hmLarge)
        calc
          _ ≤ volume {y | y ∈ PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 4) 1 8 ∧
              PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 1
                ((L0/(2:ℝ)^m)^(2-p.val)) (L0/(2:ℝ)^m) w y ≤ 1} := measure_mono hset
          _ ≤ ENNReal.ofReal (8*Cband*(m:ℝ)^(-r)) := by simpa only [r] using hglobal
          _ < ENNReal.ofReal (νb*V) := hlim
          _ = ENNReal.ofReal νb * volume (PParabolic.Regularity.Internal.dr64ReceiverLargeRegion p q) := by
            rw [hvolume, ← ENNReal.ofReal_mul hν.le]
      exact ⟨I,hI,hcov,hlocal,hstrict,hscaled,hphysical⟩
    exact ⟨G,hRaw,⟨hA,hD,hdis,hmeas,hsum,hband,hfinal⟩,hclaim2,hvector,hclaim4,hreceiver,hcommon,hLevels⟩

end Wiener

namespace Wiener

theorem _root_.PParabolic.Regularity.Internal.dr64_parent_from_structural_first {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (L0 β : ℝ)
    (hL0 : 0 < L0) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ m0 : ℕ, 1 ≤ m0 ∧
      ∀ m : ℕ, m0 ≤ m →
        ∃ k S : ℝ, k = L0/(2:ℝ)^m ∧ S = 8*k^(2-p.val) ∧
          0 < k ∧ 0 < S ∧
          ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
            {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U →
            ∀ (w : PParabolic.Space n × ℝ → ℝ),
              PParabolic.IsWeakSupersolution p U w →
              (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w z) →
              (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
                β*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
                  (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) →
              ∀ᵐ z ∂volume.restrict
                ({x : PParabolic.Space n | ∀ i, |x i| < 2} ×ˢ Ioo (3*S/4) S),
                k/2 ≤ w z := by
  obtain ⟨η,θ,Lη,Lθ,hη,hcη,hsη,hη01,hηone,hηlip,hηderiv,
    hθ,hcθ,hsθ,hθ01,hθone,hθlip,hθderiv,hP⟩ := Wiener.dr64_claim13_structural_first hn
  obtain ⟨νb,hν,hν1,Cdr1,C,C8,hCdr1,hC,hC8,hBeta⟩ := hP p hp
  obtain ⟨Cband,m0,hCband,hdom,hdomRatio,hm0,hsmall,hgeo,hAll⟩ := hBeta β hβ hβ1
  refine ⟨m0,hm0,?_⟩
  intro m hm
  let k : ℝ := L0/(2:ℝ)^m
  let S : ℝ := 8*k^(2-p.val)
  have hk : 0 < k := by dsimp [k]; positivity
  have hSpos : 0 < S := by dsimp [S]; positivity
  have hSsource : S = 8*(L0/(2:ℝ)^m)^(2-p.val) := rfl
  refine ⟨k,S,rfl,rfl,hk,hSpos,?_⟩
  intro U hU hcontain w hw hnon hfrac
  obtain ⟨hZ01,hZlip,hZsupport,hZsp,hZtime,hZone,hZbottom,hEndpoints,hData⟩ :=
    hAll m (le_trans hm0 hm) L0 hL0 S hSsource
  obtain ⟨G,hRaw,hBand,hClaim2,hVector,hClaim4,hReceiver,hCommon,hLevels⟩ :=
    hData U hU hcontain w hw hnon hfrac
  obtain ⟨I,hI,hcover,hlocal,hstrict,hscaled,hphysical⟩ := hReceiver hm
  exact hphysical

end Wiener
