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
import PParabolic.Regularity.Continuity.StrictBandEnergy.StrictSliceVectorBands
import PParabolic.Regularity.Continuity.StrictBandEnergy.EndpointEnergyEstimate
import PParabolic.Regularity.Continuity.StrictBandEnergy.Terminal
import PParabolic.Regularity.Continuity.StrictBandEnergy.FixedCutoffEnergyComparison
import Mathlib.Tactic
namespace Wiener
end Wiener


public section

open Set MeasureTheory
open Filter
open scoped ENNReal NNReal Topology

namespace Wiener

theorem _root_.PParabolic.Regularity.Internal.dr64_claim1_k8_and_terminal {n : ℕ} (hn : 1 ≤ n) :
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
      ∀ (p : PParabolic.Exponent), 2 < p.val → ∃ (Cdr1 C C8 : ℝ), 0 < Cdr1 ∧ 0 < C ∧ 0 < C8 ∧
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
                ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                  PParabolic.IsWeakSupersolutionWith p U w G ∧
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
    hθ,hcθ,hsθ,hθ01,hθone,hθlip,hθderiv,hAll⟩ := PParabolic.Regularity.Internal.dr64_step1_claim1_all_endpoints_fixed hn
  refine ⟨η,θ,Lη,Lθ,hη,hcη,hsη,hη01,hηone,hηlip,hηderiv,
    hθ,hcθ,hsθ,hθ01,hθone,hθlip,hθderiv,?_⟩
  intro p hp
  obtain ⟨C8,hC8,hDR8⟩ := PParabolic.Regularity.Internal.dr64_dr1_k8_fixed_cutoff hn p hp
  obtain ⟨Cdr1,C,hCdr1,hC,hAll⟩ := hAll p hp
  refine ⟨Cdr1,C,C8,hCdr1,hC,hC8,?_⟩
  intro m hm L0 hL0 S hS
  have hSpos : 0 < S := by rw [hS]; positivity
  let Z : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest η (fun t => θ (S⁻¹*t))
  obtain ⟨hZ01,hZlip,hZsupport,hZsp,hZtime,hZone,hZbottom,hEndpoints,hData⟩ :=
    hAll m hm L0 hL0 S hS
  refine ⟨hZ01,hZlip,hZsupport,hZsp,hZtime,hZone,hZbottom,hEndpoints,?_⟩
  intro U hU hcontain w hw hnon
  obtain ⟨G,hRaw,hLevels⟩ := hData U hU hcontain w hw hnon
  have hsub : {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S ⊆ U := by
    intro z hz
    apply hcontain
    refine ⟨?_,?_⟩
    · intro i
      exact lt_trans (hz.1 i) (by norm_num : (4:ℝ) < 16)
    · exact ⟨by linarith [hz.2.1],hz.2.2⟩
  have hwmeas := hRaw.1.1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hGmeas := hRaw.1.2.1.mono_measure (Measure.restrict_mono hsub le_rfl)
  refine ⟨G,hRaw,?_⟩
  intro j hj
  let k : ℝ := L0/(2:ℝ)^j
  have hset : NullMeasurableSet {z | w z < k}
      (volume.restrict ({x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S)) :=
    hwmeas.nullMeasurableSet_lt aestronglyMeasurable_const
  have hfun : AEMeasurable (fun z => if w z < k then -G z else 0)
      (volume.restrict ({x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S)) := by
    have h := hGmeas.aemeasurable.neg.indicator₀ hset
    have heq : (fun z => if w z < k then -G z else 0) =
        {z | w z < k}.indicator (fun z => -G z) := by
      funext z
      by_cases hz : w z < k <;> simp [hz]
    rw [heq]
    exact h
  have hFm : AEMeasurable (fun z => ENNReal.ofReal
      (‖if w z < k then -G z else 0‖^p.val))
      (volume.restrict ({x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hfun.norm.pow_const p.val)
  have hlim := PParabolic.Regularity.Internal.dr64_terminal_lintegral_tendsto hSpos _ hFm
  rcases hLevels j hj with ⟨hgrad,hscale,hbound1,hbound2,hendpoints⟩
  have hK8 : ∀ a S' : ℝ, 0 < a → a < S/16 → S/8 < S' → S' < S →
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
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 a S') := by
    intro a S' ha ha16 hb8 hbS
    have hk : 0 < L0/(2:ℝ)^j := by positivity
    exact hDR8 S a S' (L0/(2:ℝ)^j) hSpos ha ha16 hb8 hbS hk
      U hU hcontain w G hRaw hnon Z (Lη+Lθ*‖S⁻¹‖₊) hZlip
      (fun z => hZ01 z) (fun t _ => hZsupport t) (hZbottom a ha16)
  have hcomparison := PParabolic.Regularity.Internal.dr64_k8_energy_rhs_comparison p hp m j hj L0 S C Cdr1
    hL0 hS hC.le 0 0 Z w
  have hK8bound : ∀ a S' : ℝ, 0 < a → a < S/16 → S/8 < S' → S' < S →
      ENNReal.ofReal Cdr1 * (∫⁻ z, ENNReal.ofReal
        ((max (L0/(2:ℝ)^j-w z) 0)^p.val * Z z^(p.val-p.val) *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
         (max (L0/(2:ℝ)^j-w z) 0)^2 * Z z^(p.val-1) *
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < 8} a S') ≤
      ENNReal.ofReal (C*((L0/(2:ℝ)^j)^p.val*S+(L0/(2:ℝ)^j)^2)) := by
    intro a S' ha ha16 hb8 hbS
    have hc := PParabolic.Regularity.Internal.dr64_k8_energy_rhs_comparison p hp m j hj L0 S C Cdr1
      hL0 hS hC.le a S' Z w
    exact hc.1.trans (hendpoints a S' ha ha16 hb8 hbS).2.2
  have hK8boundC8 : ∀ a S' : ℝ, 0 < a → a < S/16 → S/8 < S' → S' < S →
      ENNReal.ofReal C8 * (∫⁻ z, ENNReal.ofReal
        ((max (L0/(2:ℝ)^j-w z) 0)^p.val * Z z^(p.val-p.val) *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
         (max (L0/(2:ℝ)^j-w z) 0)^2 * Z z^(p.val-1) *
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < 8} a S') ≤
      ENNReal.ofReal ((C8/Cdr1)*C*((L0/(2:ℝ)^j)^p.val*S+(L0/(2:ℝ)^j)^2)) := by
    intro a S' ha ha16 hb8 hbS
    have hratio : 0 ≤ C8/Cdr1 := by positivity
    have hmul := mul_le_mul_left (hK8bound a S' ha ha16 hb8 hbS) (ENNReal.ofReal (C8/Cdr1))
    have hid : (C8/Cdr1)*Cdr1 = C8 := by field_simp
    have hfac : ENNReal.ofReal C8 = ENNReal.ofReal (C8/Cdr1)*ENNReal.ofReal Cdr1 := by
      rw [← ENNReal.ofReal_mul hratio, hid]
    have hrhs : ENNReal.ofReal ((C8/Cdr1)*C*((L0/(2:ℝ)^j)^p.val*S+(L0/(2:ℝ)^j)^2)) =
        ENNReal.ofReal (C8/Cdr1) * ENNReal.ofReal (C*((L0/(2:ℝ)^j)^p.val*S+(L0/(2:ℝ)^j)^2)) := by
      rw [← ENNReal.ofReal_mul hratio]
      congr 1
      ring
    rw [hfac, mul_assoc, hrhs]
    simpa only [mul_comm] using hmul

  exact ⟨hgrad,hscale,hbound1,hbound2,hlim,hcomparison.2.2,hK8bound,hK8boundC8,hK8,hendpoints⟩

end Wiener
