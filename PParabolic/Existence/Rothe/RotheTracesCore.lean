/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerScheme
public import PParabolic.Existence.Rothe.RotheTracesBase
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Abstract trace extraction from common weak limits of Euler paths. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Wiener.Evolution Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheEvolutionAbstractTrace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
    letI : NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ inferInstance
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
    letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
      PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) :=
      PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
    letI : NormedSpace ℝ
      (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
        ⟨p.dual.q_one_lt.le⟩
    let J : d.V →L[ℝ] d.H := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    ∀ (u : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
      (f : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
      (us : ℕ → Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
      (fs : ℕ → Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
      (A : ℕ → C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H)) (B : ℝ),
      (∀ j t, ‖A j t‖ ≤ B) →
      (∀ j, (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => J (us j t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        (fun t => A j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) →
      (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) (v : d.V),
        inner ℝ (A j t) (J v) =
          ∫ τ, fs j τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) →
      (∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
        Tendsto (fun j => L (us j)) atTop (𝓝 (L u))) →
      (∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
        Tendsto (fun j => L (fs j)) atTop (𝓝 (L f))) →
      (∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ → tsupport φ ⊆ Ioo 0 d.T →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ (J (u t)) (J v) * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) →
      ∃ U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H),
        (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => J (u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
          (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
        U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
        (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
          inner ℝ (U t) (J v) =
            ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) ∧
        (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
          Tendsto (fun j => inner ℝ (A j t) (J v)) atTop
            (𝓝 (∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t))) ∧
        (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
          Tendsto (fun j => inner ℝ (A j t) (J v)) atTop
            (𝓝 (inner ℝ (U t) (J v)))) ∧
        (∀ w : d.H, Tendsto
          (fun j => inner ℝ (A j (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)) w) atTop
          (𝓝 (inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)) w))) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
          ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 ≤
            ‖A j (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 + ε) ∧
        ((‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 : ℝ) : EReal) ≤
          Filter.liminf
            (fun j => ((‖A j (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 : ℝ) : EReal)) atTop := by
  intro J u f us fs A B hbound hA hformula huweak hfweak hderiv
  exact @PParabolic.Existence.Internal.Existence.Rothe.rothe_abstract_trace_limits d.V d.H
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance inferInstance inferInstance J
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_dense p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d))
    p d.T d.T_pos u f us fs A B hbound hA hformula huweak hfweak hderiv

end Wiener.Existence.Rothe
end
