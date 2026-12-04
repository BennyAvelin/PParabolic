/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheTracesBase
import PParabolic.Existence.Rothe.RotheTracesCore
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Endpoint identification from the weak limits of one Euler subsequence. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Wiener.Evolution Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

/-- Endpoint identification for the generic source Euler family on a common
subsequence carrying its weak limits and knot bound. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_cData_trace_of_limits {n : ℕ} {p : PParabolic.Exponent}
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
    ∀ (N : ℕ → ℕ) (hN : ∀ j, 1 ≤ N j)
      (knots : (j : ℕ) → Fin (N j + 1) → d.V) (B : ℝ),
      (∀ j, knots j 0 = 0) →
      (∀ j k, ‖J (knots j k)‖ ≤ B) →
      ∀ (u : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
        (f : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)),
        (∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
          Tendsto (fun j => L (@PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
            (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
            (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
            p d.T d.T_pos (N j) (by have hj := hN j; omega) (knots j)))
            atTop (𝓝 (L u))) →
        (∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
          Tendsto (fun j => L (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d (N j) (hN j) (knots j)))
            atTop (𝓝 (L f))) →
        (∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
          HasCompactSupport φ → tsupport φ ⊆ Ioo 0 d.T →
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
            -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ (J (u t)) (J v) * deriv φ t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) →
        ∃ U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H),
          (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => J (u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
            (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
          U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
          (∀ j, PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (knots j) 0 = 0) ∧
          (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
            inner ℝ (U t) (J v) =
              ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) ∧
          (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
            Tendsto (fun j => inner ℝ
              (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (knots j) t.val) (J v)) atTop
              (𝓝 (inner ℝ (U t) (J v)))) ∧
          (∀ w : d.H, Tendsto
            (fun j => inner ℝ (J (knots j (Fin.last (N j)))) w) atTop
            (𝓝 (inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)) w))) ∧
          ((‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 : ℝ) : EReal) ≤
            Filter.liminf
              (fun j => ((‖J (knots j (Fin.last (N j)))‖ ^ 2 : ℝ) : EReal))
              atTop := by
  intro J N hN knots B hzero hbound u f huweak hfweak hderiv
  letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
    (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
    (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
  have hK : ∀ j, 0 < N j := fun j => Nat.lt_of_lt_of_le (by decide) (hN j)
  have hformula (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) (v : d.V) :
      inner ℝ (PParabolic.FunctionSpaces.Internal.Evolution.affinePath d.T_pos (hK j) (fun k => J (knots j k)) t)
          (J v) =
        ∫ τ, PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d (N j) (hN j) (knots j) τ v
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t := by
    exact PParabolic.Existence.Internal.Existence.Rothe.rothe_euler_source_primitive d (N j) (hN j) (knots j)
      (hzero j) v t
  have hdense : DenseRange J :=
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_dense p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d)
  letI : CompleteSpace d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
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
  letI : NormedSpace ℝ
      (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
    @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
      ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
      ⟨p.dual.q_one_lt.le⟩
  let us := fun j => @PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    p d.T d.T_pos (N j) (hK j) (knots j)
  let A := fun j => PParabolic.FunctionSpaces.Internal.Evolution.affinePath d.T_pos (hK j) (fun k => J (knots j k))
  let fs := fun j => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d (N j) (hN j) (knots j)
  have hA (j : ℕ) :
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => J (us j t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        (fun t => A j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) :=
    PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp_inclusion J p d.T_pos (hK j) (knots j)
  have hb (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : ‖A j t‖ ≤ B :=
    PParabolic.FunctionSpaces.Internal.Evolution.norm_affineProfile_le d.T_pos (hK j) _ (hbound j) t
  have hV : ∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
      Tendsto (fun j => L (us j)) atTop (𝓝 (L u)) := huweak
  have hF : ∀ L : Lp (StrongDual ℝ d.V) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
      Tendsto (fun j => L (fs j)) atTop (𝓝 (L f)) := hfweak
  let traceResult := PParabolic.Existence.Internal.Existence.Rothe.rotheEvolutionAbstractTrace d u f us fs A B
  have ht := traceResult hb hA hformula hV hF hderiv
  obtain ⟨U, hU, hU0, hrepr, _, hpoint, hterm, _, hliminf⟩ := ht
  refine ⟨U, hU, hU0, ?_, hrepr, ?_, ?_, ?_⟩
  · intro j
    exact PParabolic.Existence.Internal.Existence.Rothe.rothe_euler_affine_initial_zero d (N j) (hN j) (knots j)
      (hzero j)
  · intro v t
    have heq (j : ℕ) : A j t = PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j)
        (knots j) t.val :=
      PParabolic.Existence.Internal.Existence.Rothe.rothe_euler_affine_source_eq d (N j) (hN j) (knots j) t
    exact (hpoint v t).congr (fun j =>
      congrArg (fun z : d.H => inner ℝ z (J v)) (heq j))
  · simpa only [A, PParabolic.FunctionSpaces.Internal.Evolution.affinePath_terminal] using hterm
  · simpa only [A, PParabolic.FunctionSpaces.Internal.Evolution.affinePath_terminal] using hliminf

end Wiener.Existence.Rothe
end
