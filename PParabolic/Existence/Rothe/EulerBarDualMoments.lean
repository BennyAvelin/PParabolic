/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerDualBudgetAverages
import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Cell averaging and discrete dual identities for the generic Euler family. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Wiener.Existence.Rothe
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

/-- Cell averaging is contractive in the time `Lᵖ` norm of a dual-valued path. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_norm_contraction {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
    ∀ (N : ℕ) (hN : 1 ≤ N) (r : PParabolic.Exponent) (f : ℝ → StrongDual ℝ d.V),
      MemLp f r.q (PParabolic.FunctionSpaces.timeMeasure d.T) →
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN f t.val)
        r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) r.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  intro N hN r f hf
  let emb := MeasurableEmbedding.subtype_coe
    (s := Set.Ioo (0 : ℝ) d.T) measurableSet_Ioo
  have hmap : (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T).map
      (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) = PParabolic.FunctionSpaces.timeMeasure d.T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
    rfl
  have hf' : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) r.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    rw [← hmap, emb.memLp_map_measure_iff] at hf
    exact hf
  have h := @PParabolic.Existence.Internal.Existence.Rothe.eulerUniformAverageNormContraction (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) inferInstance d.T d.T_pos N hN r
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) hf'
  have he : eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN f t.val)
      r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
    eLpNorm (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) 0 d.T d.T_pos N hN
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val)) r.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    apply eLpNorm_congr_ae
    exact Filter.Eventually.of_forall (PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_eq_uniform d N hN f)
  exact he.le.trans h

/-- Integrands that agree on one Euler cell have the same cell average. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellMean_congr {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (f g : ℝ → E)
    (hfg : ∀ t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k, f t = g t) :
    (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ •
      (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k, f t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
    (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ •
      (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k, g t ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
  apply congrArg (fun x : E => (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • x)
  exact setIntegral_congr_fun (by unfold PParabolic.Existence.Internal.Existence.Rothe.eulerCell; exact measurableSet_Ioc) hfg

/-- The operator value on a cell agrees with the average of its path representative. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBar_cellAverage {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
    ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
      (u : Fin (N+1) → d.V) (k : Fin N),
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) k =
        PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k := by
  intro epsilon he N hN u k
  exact @PParabolic.Existence.Internal.Existence.Rothe.eulerCellMean_congr (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) n p d N hN k
    (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ))
    (fun t ht => PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath_cell d epsilon he N hN u k t ht)

/-- The dual norm of the averaged Euler operator path. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (t : ℝ) : ℝ := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  exact ‖PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) t‖

/-- The actual Euler operator on the step path has uniform time growth. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformBarOperatorGrowth {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon)
      (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm d epsilon he N hN u t ≤
          M * (1 + ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t‖ ^ (p.val - 1)) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarUniformGrowth d

/-- The conjugate-power integral of the actual Euler operator is controlled
by the `p`-power integral of the graph path. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformBAtBarIntegralGrowth {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon)
      (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V),
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
        C * (d.T + ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarIntegralGrowth d

/-- Cell averaging transfers the operator integral growth bound to the
averaged operator path. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarIntegralGrowth {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon)
      (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V),
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
        C * (d.T + ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  obtain ⟨C, hC, hgrowth⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerUniformBAtBarIntegralGrowth d
  refine ⟨C, hC, ?_⟩
  intro epsilon he N hN u
  have hp := PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_power_contraction d N hN p.dual
    (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u)
    (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBar_memLp d epsilon he N hN u)
  have hp' : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
    simpa only [PParabolic.Exponent.dual_val, PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm, PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm] using hp
  exact hp'.trans (hgrowth epsilon he N hN u)

private theorem eulerDerivativePairingFromCells {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V)
    (hstep : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k)
    (k : Fin N) (t : Set.Ioc (0 : ℝ) d.T)
    (hk : t.val ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) (w : d.V) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerDSource d N hN u t w =
      PParabolic.Existence.Internal.Existence.Rothe.eulerPSource d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) t w -
      PParabolic.Existence.Internal.Existence.Rothe.eulerBSource d epsilon he N hN u t w := by
  have hd : PParabolic.Existence.Internal.Existence.Rothe.eulerDSource d N hN u t = PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k :=
    PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath_cell d N hN u k t.val hk
  have hb := PParabolic.Existence.Internal.Existence.Rothe.eulerBSource_cell d epsilon he N hN u k t hk
  have hq := PParabolic.Existence.Internal.Existence.Rothe.eulerPSource_cell d N hN
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k t hk
  have hs := congrArg (fun L : StrongDual ℝ d.V => L w) (hstep k)
  have hmean := PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBar_cellAverage d epsilon he N hN u k
  have hdw := congrArg (fun L : StrongDual ℝ d.V => L w) hd
  have hbw := congrArg (fun L : StrongDual ℝ d.V => L w) hb
  have hew := congrArg (fun L : StrongDual ℝ d.V => L w) hmean
  have hqw := congrArg (fun L : StrongDual ℝ d.V => L w) hq
  change PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k w + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k w = _ at hs
  linarith only [hs, hdw, hbw, hew, hqw]

private theorem eulerDerivativePairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V)
    (hstep : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k)
    (t : Set.Ioc (0 : ℝ) d.T) (w : d.V) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerDSource d N hN u t w =
      PParabolic.Existence.Internal.Existence.Rothe.eulerPSource d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) t w -
      PParabolic.Existence.Internal.Existence.Rothe.eulerBSource d epsilon he N hN u t w := by
  have hex := @PParabolic.Existence.Internal.Existence.Rothe.eulerCell_cover_Ioc n p d N hN t
  obtain ⟨k, hk⟩ := hex
  exact eulerDerivativePairingFromCells d epsilon he N hN u hstep k t hk w

/-- Subtraction in the canonical graph-dual structure. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDualDifference {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (a b : StrongDual ℝ d.V) : StrongDual ℝ d.V := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  exact a - b

/-- The cellwise Euler equation identifies the discrete derivative as source
minus operator in the graph dual. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDerivativeIdentity {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V)
    (hstep : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k)
    (t : Set.Ioc (0 : ℝ) d.T) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerDSource d N hN u t =
      PParabolic.Existence.Internal.Existence.Rothe.eulerDualDifference d
        (PParabolic.Existence.Internal.Existence.Rothe.eulerPSource d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) t)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerBSource d epsilon he N hN u t) := by
  apply ContinuousLinearMap.ext
  intro w
  exact Wiener.Existence.Rothe.eulerDerivativePairing d epsilon he N hN u hstep t w

/-- The graph-dual norm of the discrete derivative path. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDStepNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (t : ℝ) : ℝ := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  exact ‖PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t‖

/-- The source path represented by the data's time-dual section. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerQSourcePath {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    ℝ → StrongDual ℝ d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)

/-- The norm of the averaged source path. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerQAverageNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (t : ℝ) : ℝ := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  exact ‖PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerQSourcePath d) t‖

/-- The graph-dual norm used by the discrete derivative budget. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDualNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (a : StrongDual ℝ d.V) : ℝ := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  exact ‖a‖

end Wiener.Existence.Rothe
end
