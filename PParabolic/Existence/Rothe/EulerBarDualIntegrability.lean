/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerBarDualMoments
import PParabolic.FunctionSpaces.TimeDependent.StepProfiles
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import PParabolic.FunctionSpaces.TimeDependent.UniformPartition
import PParabolic.Existence.HomogeneousReplacement.Degenerate.CellAverages
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Integrability and derivative budgets for the actual abstract Euler family. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

/-- The graph-dual norm satisfies the triangle inequality for subtraction. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDualNorm_difference {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (a b : StrongDual ℝ d.V) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerDualNorm d (PParabolic.Existence.Internal.Existence.Rothe.eulerDualDifference d a b) ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerDualNorm d a + PParabolic.Existence.Internal.Existence.Rothe.eulerDualNorm d b := by
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  exact norm_sub_le a b

/-- The discrete derivative norm is bounded by the source and averaged operator norms
whenever the averaged Euler equations hold. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDStepNorm_le {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V)
    (hstep : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k)
    (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerDStepNorm d N hN u t.val ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerQAverageNorm d N hN t.val +
      PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm d epsilon he N hN u t.val := by
  let tt : Set.Ioc (0 : ℝ) d.T := ⟨t.val, ⟨t.property.1, t.property.2.le⟩⟩
  have h := PParabolic.Existence.Internal.Existence.Rothe.eulerDerivativeIdentity d epsilon he N hN u hstep tt
  have heq := congrArg (PParabolic.Existence.Internal.Existence.Rothe.eulerDualNorm d) h
  have hle := PParabolic.Existence.Internal.Existence.Rothe.eulerDualNorm_difference d
    (PParabolic.Existence.Internal.Existence.Rothe.eulerPSource d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) tt)
    (PParabolic.Existence.Internal.Existence.Rothe.eulerBSource d epsilon he N hN u tt)
  change PParabolic.Existence.Internal.Existence.Rothe.eulerDStepNorm d N hN u t.val = _ at heq
  change _ ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerQAverageNorm d N hN t.val + PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm d epsilon he N hN u t.val at hle
  exact heq.le.trans hle

/-- The norm of the source path in the graph dual. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) (t : ℝ) : ℝ := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  exact ‖PParabolic.Existence.Internal.Existence.Rothe.eulerQSourcePath d t‖

/-- Averaging the source path does not increase its conjugate-power integral. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerQAverageIntegral_le {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerQAverageNorm d N hN t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  have hmem := Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d))
  have h := PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_power_contraction d N hN p.dual (PParabolic.Existence.Internal.Existence.Rothe.eulerQSourcePath d) hmem
  simpa only [PParabolic.Exponent.dual_val, PParabolic.Existence.Internal.Existence.Rothe.eulerQAverageNorm, PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm] using h

/-- A finite sum of constant functions restricted to Euler cells belongs to every `Lᵖ`. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerFiniteIndicatorMemLp {E : Type*} [NormedAddCommGroup E]
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (q : ℝ≥0∞) (v : Fin N → E) :
    MemLp (fun t => ∑ k : Fin N, (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k).indicator
      (fun _ : ℝ => v k) t) q (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  classical
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  apply memLp_finsetSum
  intro k _
  exact (memLp_const (v k)).indicator (by unfold PParabolic.Existence.Internal.Existence.Rothe.eulerCell; exact measurableSet_Ioc.nullMeasurableSet)

/-- The discrete derivative path belongs to the conjugate time space. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDStep_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
    MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  exact @PParabolic.Existence.Internal.Existence.Rothe.eulerFiniteIndicatorMemLp (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) n p d N hN p.dual.q
    (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k)

/-- The path of cell averages belongs to the conjugate time space. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (f : ℝ → StrongDual ℝ d.V) :
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
    MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN f) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  exact @PParabolic.Existence.Internal.Existence.Rothe.eulerFiniteIndicatorMemLp (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) n p d N hN p.dual.q
    (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN f k)

private theorem eulerDStepPower_integrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.Existence.Internal.Existence.Rothe.eulerDStepNorm d N hN u t.val ^ p.conjugate)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  have h := PParabolic.Existence.Internal.Existence.Rothe.eulerDStep_memLp d N hN u
  have hq0 : p.dual.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.dual.pos).ne'
  have hpow := h.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  rw [PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val] at hpow
  let emb := MeasurableEmbedding.subtype_coe
    (s := Set.Ioo (0 : ℝ) d.T) measurableSet_Ioo
  have hmap : (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T).map
      (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) = PParabolic.FunctionSpaces.timeMeasure d.T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
    rfl
  rw [← hmap, emb.integrable_map_iff] at hpow
  exact hpow

private theorem eulerPAtBarPower_integrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  have h := PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_memLp d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u)
  have hq0 : p.dual.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.dual.pos).ne'
  have hpow := h.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  rw [PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val] at hpow
  let emb := MeasurableEmbedding.subtype_coe
    (s := Set.Ioo (0 : ℝ) d.T) measurableSet_Ioo
  have hmap : (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T).map
      (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) = PParabolic.FunctionSpaces.timeMeasure d.T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
    rfl
  rw [← hmap, emb.integrable_map_iff] at hpow
  exact hpow

private theorem eulerQAveragePower_integrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.Existence.Internal.Existence.Rothe.eulerQAverageNorm d N hN t.val ^ p.conjugate)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  have h := PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_memLp d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerQSourcePath d)
  have hq0 : p.dual.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.dual.pos).ne'
  have hpow := h.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  rw [PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val] at hpow
  let emb := MeasurableEmbedding.subtype_coe
    (s := Set.Ioo (0 : ℝ) d.T) measurableSet_Ioo
  have hmap : (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T).map
      (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) = PParabolic.FunctionSpaces.timeMeasure d.T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
    rfl
  rw [← hmap, emb.integrable_map_iff] at hpow
  exact hpow

set_option maxHeartbeats 2000000 in
/-- The time integral of the discrete derivative's conjugate power is bounded by
the source and averaged-operator budgets. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDStepIntegralGrowth {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon)
      (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V),
      (∀ k : Fin N,
        PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
          PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.Existence.Internal.Existence.Rothe.eulerDStepNorm d N hN u t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      (2 : ℝ) ^ p.conjugate *
        ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) + C *
          (d.T + ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val‖ ^ p.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) := by
  obtain ⟨C, hC, hg⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarIntegralGrowth d
  refine ⟨C, hC, ?_⟩
  intro epsilon he N hN u hs
  letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  letI dualSeminorm : SeminormedAddGroup (StrongDual ℝ d.V) :=
    @SeminormedAddCommGroup.toSeminormedAddGroup _
      (@NormedAddCommGroup.toSeminormedAddCommGroup _
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d))
  have hD := Wiener.Existence.Rothe.eulerDStepPower_integrable d N hN u
  have hQ := Wiener.Existence.Rothe.eulerQAveragePower_integrable d N hN
  have hB := Wiener.Existence.Rothe.eulerPAtBarPower_integrable d epsilon he N hN u
  have hmaj := (hQ.add hB).const_mul ((2 : ℝ) ^ p.conjugate)
  have hr : 0 < p.conjugate := lt_trans zero_lt_one p.one_lt_conjugate
  have h2 : 0 ≤ (2 : ℝ) ^ p.conjugate := Real.rpow_nonneg (by norm_num) _
  have hpoint : ∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDStepNorm d N hN u t.val ^ p.conjugate ≤
        (2 : ℝ) ^ p.conjugate *
          (PParabolic.Existence.Internal.Existence.Rothe.eulerQAverageNorm d N hN t.val ^ p.conjugate +
            PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate) := by
    intro t
    have hD0 : 0 ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerDStepNorm d N hN u t.val := by
      unfold PParabolic.Existence.Internal.Existence.Rothe.eulerDStepNorm
      exact @norm_nonneg _ dualSeminorm
        (PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t.val)
    have hQ0 : 0 ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerQAverageNorm d N hN t.val := by
      unfold PParabolic.Existence.Internal.Existence.Rothe.eulerQAverageNorm
      exact norm_nonneg _
    have hB0 : 0 ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm d epsilon he N hN u t.val := by
      unfold PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm
      exact norm_nonneg _
    exact (Real.rpow_le_rpow hD0 (PParabolic.Existence.Internal.Existence.Rothe.eulerDStepNorm_le d epsilon he N hN u hs t) hr.le).trans
      (PParabolic.Existence.Internal.Existence.Rothe.eulerRpowSum p.conjugate _ _ hr hQ0 hB0)
  have hint := integral_mono_ae hD hmaj (Filter.Eventually.of_forall hpoint)
  calc
    _ ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        (2 : ℝ) ^ p.conjugate *
          (PParabolic.Existence.Internal.Existence.Rothe.eulerQAverageNorm d N hN t.val ^ p.conjugate +
            PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := hint
    _ = (2 : ℝ) ^ p.conjugate *
        ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Existence.Internal.Existence.Rothe.eulerQAverageNorm d N hN t.val ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
          ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
      rw [integral_const_mul, integral_add hQ hB]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (PParabolic.Existence.Internal.Existence.Rothe.eulerQAverageIntegral_le d N hN)
        (hg epsilon he N hN u)) h2

/-- The source time-dual section belongs to the conjugate time space. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerQSourcePath_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
    MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerQSourcePath d) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  exact Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d))

/-- The source norm has integrable conjugate power on the finite time interval. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerQNormPower_integrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  have h := PParabolic.Existence.Internal.Existence.Rothe.eulerQSourcePath_memLp d
  have hq0 : p.dual.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.dual.pos).ne'
  have hpow := h.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  rw [PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val] at hpow
  let emb := MeasurableEmbedding.subtype_coe
    (s := Set.Ioo (0 : ℝ) d.T) measurableSet_Ioo
  have hmap : (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T).map
      (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) = PParabolic.FunctionSpaces.timeMeasure d.T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
    rfl
  rw [← hmap, emb.integrable_map_iff] at hpow
  exact hpow

/-- Uniform time averaging is contractive in the integral norm. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformAverageL1 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N)
    (f : PParabolic.FunctionSpaces.Evolution.Time 0 T → E)
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN f t‖
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ≤
    ∫ t, ‖f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
  have htau := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hT hN
  have hcell : ∀ k : Fin N,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N *
        ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN f k‖ ≤
      ∫ t, ‖f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ) := by
    intro k
    have hn := norm_integral_le_integral_norm (μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ)) f
    calc
      _ = ‖∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ)‖ := by
        rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr htau.le)]
        rw [← mul_assoc, mul_inv_cancel₀ htau.ne', one_mul]
      _ ≤ _ := hn
  have hs := Finset.sum_le_sum (s := Finset.univ) fun k _ => hcell k
  have hsum : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N *
      (∑ k : Fin N, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN f k‖) ≤
      ∫ t, ‖f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
    rw [Finset.mul_sum]
    rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_eq_sum_timeSlice hT hN _ hf.norm]
    exact hs
  have heq := PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile hT hN
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN f) (1 : ℝ)
  simp only [Real.rpow_one] at heq
  change (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hT hN
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN f) t‖
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ≤ _
  rw [heq]
  exact hsum

/-- Uniform time averaging is contractive in the essential-supremum norm. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformAverageLinf {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N)
    (f : PParabolic.FunctionSpaces.Evolution.Time 0 T → E)
    (hf : MemLp f (∞ : ℝ≥0∞) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    eLpNorm (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN f) ∞
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ≤
      eLpNorm f ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T
  let K := (eLpNorm f ∞ μ).toReal
  have htop : eLpNorm f ∞ μ ≠ ∞ := hf.eLpNorm_ne_top
  have hnorm : ∀ᵐ t ∂μ, ‖f t‖ ≤ K := by
    have heq : eLpNormEssSup f μ = ENNReal.ofReal K := by
      calc
        eLpNormEssSup f μ = eLpNorm f ∞ μ := (eLpNorm_exponent_top hf.aestronglyMeasurable).symm
        _ = ENNReal.ofReal K := (ENNReal.ofReal_toReal htop).symm
    filter_upwards [enorm_ae_le_eLpNormEssSup (f := f) μ] with t ht
    have ht' : ENNReal.ofReal ‖f t‖ ≤ ENNReal.ofReal K := by
      simpa only [ofReal_norm, heq] using ht
    exact (ENNReal.ofReal_le_ofReal_iff
      (show 0 ≤ K from ENNReal.toReal_nonneg)).mp ht'
  have hcell : ∀ k : Fin N,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN f k‖ ≤ K := by
    intro k
    let ν := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ)
    let _ : IsFiniteMeasure ν := by
      dsimp [ν, PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
      infer_instance
    have htau := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hT hN
    have hmass := PParabolic.FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hT hN k).le
    rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub] at hmass
    have ha : ∀ᵐ t ∂ν, ‖f t‖ ≤ K := ae_restrict_of_ae hnorm
    calc
      _ = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N)⁻¹ * ‖∫ t, f t ∂ν‖ := by
        rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr htau.le)]
      _ ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N)⁻¹ *
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N * K) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr htau.le)
        simpa only [ν, hmass, mul_comm K] using
          norm_integral_le_of_norm_le_const (μ := ν) ha
      _ = K := inv_mul_cancel_left₀ htau.ne' K
  have hprofile : ∀ t,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN f t‖ ≤ K := by
    intro t
    exact hcell (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hT hN t)
  have hm : AEStronglyMeasurable
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN f) μ :=
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hT hN
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN f)).aestronglyMeasurable
  rw [eLpNorm_exponent_top hm]
  have hs : eLpNormEssSup
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN f) μ ≤ ENNReal.ofReal K :=
    eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall hprofile)
  exact hs.trans_eq (ENNReal.ofReal_toReal htop)

end Wiener.Existence.Rothe
end
