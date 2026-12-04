/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheTraceEndpoint
public import PParabolic.Existence.Rothe.RotheUniqueEuler
public import PParabolic.Existence.Rothe.RotheTracesQ
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.Affine
public import PParabolic.Existence.Rothe.RotheAffineObservationAE
public import PParabolic.Existence.Rothe.RotheSourceObservation
public import PParabolic.Existence.Rothe.RotheSourceObservationAE
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.KnotBound
public import PParabolic.Existence.Rothe.RotheExtractionSource
import PParabolic.Existence.Rothe.Legacy.RothePairingLimits
import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Wiener.Evolution Wiener.Resolutivity.Obstacle
namespace Wiener.Existence.Rothe

/-- The Rothe trace conclusion, for the single extracted source Euler family. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_traces_source {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) (d : PParabolic.RotheData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
    letI : NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
    letI : NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) ⟨p.dual.q_one_lt.le⟩
    let J : d.V →L[ℝ] d.H := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    ∀ (epsilon : ℝ) (he : 0 < epsilon),
    let family := PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he
    ∃ (N : ℕ → ℕ) (hN : ∀ j, 1 ≤ N j)
      (u : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
      (f b : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)),
      StrictMono N ∧
      (∃ M : ℝ, ∀ j, ‖@PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j))‖ ≤ M) ∧
      Tendsto (fun j => lpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
        PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val -
        J (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (N j) (hN j) (family (N j) (hN j)) t.val))
        2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) atTop (𝓝 0) ∧
      (∀ j, PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d (N j) (hN j) (family (N j) (hN j)) +
        PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (N j) (hN j) (family (N j) (hN j)) =
          PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage d (N j) (hN j)) ∧
      Tendsto (fun j => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage d (N j) (hN j)) atTop
        (𝓝 (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQRestricted d)) ∧
      (∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
        Tendsto (fun j => L (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j)))) atTop (𝓝 (L u))) ∧
      (∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
        Tendsto (fun j => L (@PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j)))) atTop (𝓝 (L u))) ∧
      (∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
        Tendsto (fun j => L (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d (N j) (hN j) (family (N j) (hN j)))) atTop (𝓝 (L f))) ∧
      (∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
        Tendsto (fun j => L (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (N j) (hN j) (family (N j) (hN j)))) atTop (𝓝 (L b))) ∧
      f + b = PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQRestricted d ∧
      (∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo 0 d.T →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ (J (u t)) (J v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) ∧
      (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) (g : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)),
        (∀ j, ‖PParabolic.Existence.Internal.Existence.Rothe.rot144UniformTimeAverageLp hq d.T_pos (show 0 < j + 1 by omega) g‖ ≤ ‖g‖) ∧
        Tendsto (fun j => PParabolic.Existence.Internal.Existence.Rothe.rot144UniformTimeAverageLp hq d.T_pos
          (show 0 < j + 1 by omega) g) atTop (𝓝 g)) ∧
      (∃ B : ℝ, ∀ j,
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val‖ ≤ B) ∧
        (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
          inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val) (J v) =
          inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) 0) (J v) +
          ∫ τ, PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d (N j) (hN j) (family (N j) (hN j)) τ.val v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t)) ∧
      (∀ v : d.V,
        (∀ j, (@PParabolic.Existence.Internal.Existence.Rothe.rothePairObservation d.V d.H
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          inferInstance inferInstance J p d.T v
          (@PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
            (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
            (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
            p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j))) : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ)
          =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => inner ℝ
            (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val) (J v))) ∧
        ((@PParabolic.Existence.Internal.Existence.Rothe.rothePairObservation d.V d.H
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          inferInstance inferInstance J p d.T v u : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
          (fun t => inner ℝ (J (u t)) (J v))) ∧
        (∀ K : Lp ℝ 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
          Tendsto (fun j => K (@PParabolic.Existence.Internal.Existence.Rothe.rothePairObservation d.V d.H
            (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
            (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
            inferInstance inferInstance J p d.T v
            (@PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
              (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
              (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
              p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j))))) atTop
          (𝓝 (K (@PParabolic.Existence.Internal.Existence.Rothe.rothePairObservation d.V d.H
            (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
            (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
            inferInstance inferInstance J p d.T v u))))) ∧
      ∃ U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H),
        (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => J (u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
        U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
        (∀ j, PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) 0 = 0) ∧
        (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T), inner ℝ (U t) (J v) =
          ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) ∧
        (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
          Tendsto (fun j => inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val) (J v)) atTop
            (𝓝 (∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t))) ∧
        (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
          Tendsto (fun j => ∫ τ, PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d (N j) (hN j)
            (family (N j) (hN j)) τ.val v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) atTop
            (𝓝 (∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t))) ∧
        (∀ v : d.V, (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => inner ℝ (J (u t)) (J v)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
          (fun t => ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
        (∀ v : d.V, Tendsto (fun j => inner ℝ (J (family (N j) (hN j) (Fin.last (N j)))) (J v)) atTop
          (𝓝 (inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)) (J v)))) ∧
        (∀ w : d.H, Tendsto (fun j => inner ℝ (J (family (N j) (hN j) (Fin.last (N j)))) w) atTop
          (𝓝 (inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)) w))) ∧
        ((‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 : ℝ) : EReal) ≤
          Filter.liminf (fun j => ((‖J (family (N j) (hN j) (Fin.last (N j)))‖ ^ 2 : ℝ) : EReal)) atTop := by
  intro J epsilon he family
  have hextract := (PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_source hn d) epsilon he
  have hfamily (N : ℕ) (hN : 1 ≤ N) :
      PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN (family N hN) :=
    PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots_relation hn d epsilon he N hN
  obtain ⟨N, hN, u, f, b, hmono, hboundX, hgap, hcell, hqconv, hbar, hhat, hd, hb, heq, hderiv⟩ := hextract
  have hsource := PParabolic.Existence.Internal.Existence.Rothe.c6_euler_affine_bound_pairing d
  have hknots := PParabolic.Existence.Internal.Existence.Rothe.c6_every_euler_family_knot_bound d
  obtain ⟨B, hB⟩ := hknots
  let knots := fun j => family (N j) (hN j)
  have hz (j : ℕ) : knots j 0 = 0 := (hfamily (N j) (hN j)).initial_eq
  have hbound (j : ℕ) (k : Fin (N j + 1)) : ‖J (knots j k)‖ ≤ B :=
    hB epsilon he (N j) (hN j) (knots j) (hfamily (N j) (hN j)) k
  let trace0 := PParabolic.Existence.Internal.Existence.Rothe.rothe_cData_trace_of_limits d
  let trace1 := trace0 N hN knots B hz hbound
  have ht := trace1 u f hhat hd hderiv
  obtain ⟨U, hU, hU0, hinit, hrepr, hpoint, hterm, hliminf⟩ := ht
  refine ⟨N, hN, u, f, b, hmono, hboundX, hgap, hcell, hqconv, hbar, hhat, hd, hb, heq, hderiv, ?_, ?_, ?_, ?_⟩
  · intro E hEadd hEspace hEcomplete q hq hqtop g
    exact PParabolic.Existence.Internal.Existence.Rothe.rothe_uniformTimeAverageProfile_tendsto hqtop d.T_pos
      (fun j => j + 1) (fun _ => by omega)
      (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.tendsto_uniformStep_succ 0 d.T) g
  · obtain ⟨B, hB⟩ := hsource
    exact ⟨B, fun j => hB epsilon he (N j) (hN j) (family (N j) (hN j)) (hfamily (N j) (hN j))⟩
  · intro v
    refine ⟨?_, ?_, ?_⟩
    · intro j
      exact PParabolic.Existence.Internal.Existence.Rothe.rothe_source_affine_observation_ae d (N j) (hN j) (family (N j) (hN j)) v
    · exact PParabolic.Existence.Internal.Existence.Rothe.rothe_source_observation_ae d u v
    · intro K
      exact PParabolic.Existence.Internal.Existence.Rothe.rothe_source_observation_weak d u _ hhat v K
  ·
    refine ⟨U, hU, hU0, hinit, hrepr, ?_, ?_, ?_, ?_, hterm, hliminf⟩
    · intro v t
      exact PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_scalar_limit_of_eq _ (hrepr v t) (hpoint v t)
    · intro v t
      have hp := PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_scalar_limit_of_eq _ (hrepr v t) (hpoint v t)
      exact hp.congr (fun j => PParabolic.Existence.Internal.Existence.Rothe.rothe_euler_primitive_zero d (N j) (hN j)
        (family (N j) (hN j)) (hfamily (N j) (hN j)).initial_eq v t)
    · intro v
      exact PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_ae_pairing_of_rep (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) _ _ (J v) _
        hU (fun t => hrepr v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    · intro v
      exact hterm (J v)

end Wiener.Existence.Rothe
end
