/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Monotone.Nemytskii.AEAdapter
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Obstacle

noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheLpNemytskiiMap
    {Ω D F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup D] [NormedAddCommGroup F]
    {μ : Measure Ω} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f : Ω → D → F)
    (hmem : ∀ u : Lp D p μ, MemLp (fun x => f x (u x)) q μ) :
    Lp D p μ → Lp F q μ := fun u => (hmem u).toLp _

/-- Strong continuity of the Lp map induced by a Carathéodory superposition,
under the direct growth and section measurability assumptions supplied by the
source coefficient data. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheLpNemytskiiMap_continuous
    {Ω D F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup D] [NormedAddCommGroup F]
    [NormedSpace ℝ D] [NormedSpace ℝ F]
    {μ : Measure Ω} [IsFiniteMeasure μ] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f : Ω → D → F)
    (hf : ∀ x : D, AEStronglyMeasurable (f · x) μ)
    (hc : ∀ᵐ ω ∂μ, Continuous (f ω))
    (h1p : 1 ≤ p) (hp : p ≠ ∞) (h1q : 1 ≤ q) (hq : q ≠ ∞)
    (a : Lp ℝ q μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ ω ∂μ, ∀ x : D,
      ‖f ω x‖ ≤ |a ω| + C * ‖x‖ ^ (p / q).toReal)
    (hmem : ∀ u : Lp D p μ, MemLp (fun x => f x (u x)) q μ) :
    Continuous (PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheLpNemytskiiMap f hmem) := by
  let N := PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheLpNemytskiiMap f hmem
  apply continuous_iff_seqContinuous.mpr
  intro us u hus
  have hdist : Tendsto
      (fun j => eLpNorm ((us j : Ω → D) - (u : Ω → D)) p μ) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' us u).mp hus
  have hu : PParabolic.Analysis.Internal.Function.ConvergesTo
      (fun j : ℕ => (us j : Ω → D)) (u : Ω → D) p μ := hdist
  have hdonor : (PParabolic.Analysis.Internal.Function.ConvergesTo (f := (fun j : ℕ => fun x : Ω => f x ((us j) x)))
      (fun x : Ω => f x (u x)) q μ) :=
    PParabolic.Analysis.Internal.seqContinuous_nemytskii_of_aeStronglyMeasurable
      (f := f) hf hc h1p hp h1q hq
      (Lp.memLp a) hC hbound (fun j => Lp.aestronglyMeasurable (us j))
      (Lp.memLp u) hu
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun j => N (us j)) (N u)).mpr
  unfold PParabolic.Analysis.Internal.Function.ConvergesTo at hdonor
  convert hdonor using 1
  funext j
  apply eLpNorm_congr_ae
  filter_upwards [(hmem (us j)).coeFn_toLp, (hmem u).coeFn_toLp] with x h1 h2
  dsimp only [N, PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheLpNemytskiiMap, Pi.sub_apply]
  rw [h1, h2]

end Wiener.Resolutivity.Obstacle
end
