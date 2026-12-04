/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.AffineTraceTransfer
public import PParabolic.Regularity.Degenerate.TimeRepresentativeExhaustion
import Mathlib.Tactic
/-! These lemmas construct the affine-shift and affine-complement data needed
for the Harnack argument directly from the original forced solution. -/
public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak
/-- The affine shift supplies the Harnack data from the original forced solution. -/
private theorem exists_degenerate_shift_harnack_input {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (x0 : PParabolic.Space n) {R s H : ℝ}
    (hR : 0 < R) (hH : 0 < H)
    {u f : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) s (s+H) u G)
    (m M F : ℝ) (hF0 : 0 ≤ F)
    (hfm : AEStronglyMeasurable f (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H))))
    (hf : ∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H)), |f y| ≤ F)
    (hEq : ∀ Φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H)),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val) (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H))) ∧
      Integrable (fun y => f y*Φ.val y) (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H))) ∧
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H))) =
        ∫ y, f y*Φ.val y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H)))
    (hbound : ∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H)), m ≤ u y ∧ u y ≤ M)
    (hgood : ∀ r : ℝ, 0 < r → r < 8*R →
      MemLp (fun x => u (x,s)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ t in Ioo s (s+h), eLpNorm (fun x => u (x,t)-u (x,s)) 2
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[>] 0) (𝓝 0)) :
    ∃ W : PParabolic.Space n × ℝ → ℝ,
      W =ᵐ[volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H))] (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s) ∧
      (PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H)) W G ∧
        (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H)), 0 ≤ W y) ∧
        MemLp W ∞ (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H))) ∧
        PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) s (s+H) W G ∧
        ∀ r : ℝ, 0 < r → r < 8*R → ∀ t ∈ Ioo s (s+H),
          MemLp (fun x => W (x,t)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
          Tendsto (fun a => eLpNorm (fun x => W (x,a)-W (x,t)) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[Ioo s (s+H)] t) (𝓝 0)) ∧
      (∀ r : ℝ, 0 < r → r < 8*R →
        MemLp (fun x => (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s) (x,s)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
        Tendsto (fun a => eLpNorm (fun x => W (x,a)-(PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s) (x,s)) 2
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s (s+H)) (𝓝 0)) := by
  have hballBound (r : ℝ) : Bornology.IsBounded (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r) := by
    simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall,PParabolic.FunctionSpaces.Internal.poincareBall,PParabolic.Analysis.spatialLength_eq_norm] using PParabolic.FunctionSpaces.Internal.isBounded_poincareBall x0 r
  have hbounds := PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_affine_bounds_on_clock (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall x0 (8*R)) hF0 hbound
  have hraw := PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_affine_raw_supersolutions hH hE m M F hf hEq
  have hforced := PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_affine_forced_equations m M F hEq
  have hfull : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) s (s+H) (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s) G := by
    apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_timeAffine (hE := hE) (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall x0 (8*R)) (hballBound (8*R)) (-m) F s))) _ EventuallyEq.rfl)
    exact Eventually.of_forall fun z => by dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift]; ring
  have htrace : ∀ r : ℝ, 0 < r → r < 8*R →
      MemLp (fun x => (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s) (x,s)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ t in Ioo s (s+h),
        eLpNorm (fun x => (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s) (x,t)-(PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s) (x,s)) 2
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[>] 0) (𝓝 0) := by
    intro r hr hrR
    have hsub : PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) := fun _ hx => hx.trans hrR
    exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_affine_initial_traces (hballBound r) hH ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hE) hsub subset_rfl))
      m M F (hgood r hr hrR)).1
  have hforce : ∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H)), |f y+F| ≤ 2*F := by
    filter_upwards [hf] with y hy
    calc
      _ ≤ |f y|+|F| := abs_add_le _ _
      _ ≤ F+F := add_le_add hy (le_of_eq (abs_of_nonneg hF0))
      _ = 2*F := by ring
  exact PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.exists_forced_harnack_input hn p hp x0 hR hH hfull hraw.1 (M-m+F*H) (2*F)
    (hfm.add aestronglyMeasurable_const) hforce hforced.1 hbounds.1
    (fun x => PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s (x,s)) htrace


/-- The affine complement supplies the Harnack data from the original forced solution. -/
private theorem exists_degenerate_complement_harnack_input {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (x0 : PParabolic.Space n) {R s H : ℝ}
    (hR : 0 < R) (hH : 0 < H)
    {u f : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) s (s+H) u G)
    (m M F : ℝ) (hF0 : 0 ≤ F)
    (hfm : AEStronglyMeasurable f (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H))))
    (hf : ∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H)), |f y| ≤ F)
    (hEq : ∀ Φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H)),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val) (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H))) ∧
      Integrable (fun y => f y*Φ.val y) (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H))) ∧
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H))) =
        ∫ y, f y*Φ.val y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H)))
    (hbound : ∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H)), m ≤ u y ∧ u y ≤ M)
    (hgood : ∀ r : ℝ, 0 < r → r < 8*R →
      MemLp (fun x => u (x,s)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ t in Ioo s (s+h), eLpNorm (fun x => u (x,t)-u (x,s)) 2
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[>] 0) (𝓝 0)) :
    ∃ W : PParabolic.Space n × ℝ → ℝ,
      W =ᵐ[volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H))] (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s) ∧
      (PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H)) W (fun z => -G z) ∧
        (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H)), 0 ≤ W y) ∧
        MemLp W ∞ (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H))) ∧
        PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) s (s+H) W (fun z => -G z) ∧
        ∀ r : ℝ, 0 < r → r < 8*R → ∀ t ∈ Ioo s (s+H),
          MemLp (fun x => W (x,t)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
          Tendsto (fun a => eLpNorm (fun x => W (x,a)-W (x,t)) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[Ioo s (s+H)] t) (𝓝 0)) ∧
      (∀ r : ℝ, 0 < r → r < 8*R →
        MemLp (fun x => (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s) (x,s)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
        Tendsto (fun a => eLpNorm (fun x => W (x,a)-(PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s) (x,s)) 2
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s (s+H)) (𝓝 0)) := by
  have hballBound (r : ℝ) : Bornology.IsBounded (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r) := by
    simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall,PParabolic.FunctionSpaces.Internal.poincareBall,PParabolic.Analysis.spatialLength_eq_norm] using PParabolic.FunctionSpaces.Internal.isBounded_poincareBall x0 r
  have hbounds := PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_affine_bounds_on_clock (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall x0 (8*R)) hF0 hbound
  have hraw := PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_affine_raw_supersolutions hH hE m M F hf hEq
  have hforced := PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_affine_forced_equations m M F hEq
  have hfull : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) s (s+H) (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s) (fun z => -G z) := by
    apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_timeAffine (hE := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := hE))) (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall x0 (8*R)) (hballBound (8*R)) M F s))) _ EventuallyEq.rfl)
    exact Eventually.of_forall fun z => by dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement]; ring
  have htrace : ∀ r : ℝ, 0 < r → r < 8*R →
      MemLp (fun x => (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s) (x,s)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ t in Ioo s (s+h),
        eLpNorm (fun x => (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s) (x,t)-(PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s) (x,s)) 2
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[>] 0) (𝓝 0) := by
    intro r hr hrR
    have hsub : PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) := fun _ hx => hx.trans hrR
    exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_affine_initial_traces (hballBound r) hH ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hE) hsub subset_rfl))
      m M F (hgood r hr hrR)).2
  have hforce : ∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H)), |F-f y| ≤ 2*F := by
    filter_upwards [hf] with y hy
    calc
      _ ≤ |F|+|f y| := abs_sub _ _
      _ ≤ F+F := add_le_add (le_of_eq (abs_of_nonneg hF0)) hy
      _ = 2*F := by ring
  exact PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.exists_forced_harnack_input hn p hp x0 hR hH hfull hraw.2 (M-m+F*H) (2*F)
    (aestronglyMeasurable_const.sub hfm) hforce hforced.2 hbounds.2
    (fun x => PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s (x,s)) htrace

end Wiener.LocalEnergy.Weak
