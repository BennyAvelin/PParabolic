/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.PhysicalPairing
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter Function MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.physicalPairNAG {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.physicalPairNS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.physicalPairCS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    CompleteSpace (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

/-- The dual pairing of the fixed cutoff test has the same inner and physical-time integrals. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_physical_pairing_integral {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a T ρ : ℝ} (hρ : 0 < ρ)
    (φ : PParabolic.Space n × ℝ → ℝ) (hsφ : tsupport φ ⊆ univ ×ˢ Ioo (a+ρ) (a+T-ρ))
    (g : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hg : MemLp g p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD)
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (v : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.Space n → ℝ)
    (hwv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ (x,a+t.val) * v t x) :
    let G : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ := fun t => g t (w t)
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => G (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), G (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ), PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ) := by
  let G : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ := fun t => g t (w t)
  have hi : Integrable (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ G) (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) := by
    change Integrable (fun t => g (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t) (w (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t))) _
    exact PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hρ hg) (PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hρ hw)
  have hz : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, t.val ∉ Ioo (0+ρ) (T-ρ) → G t = 0 := by
    filter_upwards [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_test_vanishes_outside_window p hD hρ φ hsφ w v hwv] with t ht hnot
    simp [G, ht hnot]
  obtain ⟨hG,hint⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_inner_window_full_integral hρ G hi hz
  constructor
  · exact memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.Reception.TimeTranslation.memLp_unshiftTime a
      (memLp_one_iff_integrable.mpr hG))
  · calc
      _ = ∫ t, G t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := PParabolic.Equation.Internal.Reception.TimeTranslation.integral_unshiftTime a hG
      _ = _ := hint
end Wiener.Resolutivity.Dirichlet
end
