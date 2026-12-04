/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.EuclideanMidpointCauchy
public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
namespace Wiener
end Wiener


/-!
# Euclidean midpoint consumers for the Euler gradient classes

The quantitative estimate is `2*K*ε + (C/2)*(e₁+e₂)`. Defect and energy
bounds are hypotheses of the criteria; a minimization argument must establish
them before applying the estimates.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener

/-- The normalized Hilbert-vector energy is exactly the spatial Euclidean
energy of the manuscript's coordinate vector. -/
private theorem euclidean_p_energy_ofVec {n : ℕ} (p : PParabolic.Exponent) (a : PParabolic.Space n) :
    PParabolic.Analysis.Internal.euclideanPEnergy p (PParabolic.HilbertVec.ofVec a) = PParabolic.spatialLength a ^ p.val / p.val := by
  rw [PParabolic.Analysis.spatialLength_eq_norm]
  rfl

/-- The actual midpoint defect preserves the manuscript's spatial norm and 1/p
normalization under the coordinate-to-Hilbert identification. -/
private theorem euclidean_midpoint_defect_ofVec {n : ℕ} (p : PParabolic.Exponent) (a b : PParabolic.Space n) :
    PParabolic.Analysis.Internal.euclideanMidpointDefect p (PParabolic.HilbertVec.ofVec a) (PParabolic.HilbertVec.ofVec b) =
      (PParabolic.spatialLength a ^ p.val / p.val + PParabolic.spatialLength b ^ p.val / p.val) / 2 -
        PParabolic.spatialLength ((1 / 2 : ℝ) • (a + b)) ^ p.val / p.val := by
  have hmid : PParabolic.HilbertVec.ofVec ((1 / 2 : ℝ) • (a + b)) =
      (1 / 2 : ℝ) • (PParabolic.HilbertVec.ofVec a + PParabolic.HilbertVec.ofVec b) := by
    rfl
  simp only [PParabolic.Analysis.Internal.euclideanMidpointDefect, PParabolic.Analysis.Internal.euclideanPEnergy, PParabolic.Analysis.spatialLength_eq_norm, hmid]

/-- Null-set changes of either gradient representative preserve its integrated
midpoint defect. -/
private theorem integral_euclidean_midpoint_defect_congr_ae
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) {f f' g g' : α → PParabolic.HilbertVec n}
    (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    (∫ x, PParabolic.Analysis.Internal.euclideanMidpointDefect p (f x) (g x) ∂μ) =
      ∫ x, PParabolic.Analysis.Internal.euclideanMidpointDefect p (f' x) (g' x) ∂μ := by
  apply integral_congr_ae
  filter_upwards [hf, hg] with x hfx hgx
  rw [hfx, hgx]

/-- The actual gradient-class norm is the Euclidean difference energy. -/
theorem _root_.PParabolic.Existence.Internal.gradient_lp_norm_rpow_sub_eq_integral
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (a b : PParabolic.FunctionSpaces.GradientLp p D) :
    ‖a - b‖ ^ p.val = ∫ x, ‖a x - b x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  simpa only [Lp.toLp_coeFn, dist_eq_norm] using
    PParabolic.Analysis.Internal.euclidean_lp_distance_rpow_eq_integral p (Lp.memLp a) (Lp.memLp b)

/-- The exact quantitative gradient estimate, with C chosen before the domain,
gradients, energy bound and two minimization errors. -/
theorem _root_.PParabolic.Existence.Internal.exists_gradient_midpoint_estimate
    {n : ℕ} (p : PParabolic.Exponent) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Set (PParabolic.Space n)) (a b : PParabolic.FunctionSpaces.GradientLp p D)
      (K e₁ e₂ : ℝ),
      (∫ x, ‖a x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ K →
      (∫ x, ‖b x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ K →
      (∫ x, PParabolic.Analysis.Internal.euclideanMidpointDefect p (a x) (b x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
        (e₁ + e₂) / 2 →
      ‖a - b‖ ^ p.val ≤ 2 * K * ε + (C / 2) * (e₁ + e₂) := by
  obtain ⟨C, hC, hmod⟩ := PParabolic.Analysis.Internal.exists_integrated_euclidean_midpoint_modulus (n := n) p ε hε
  refine ⟨C, hC, ?_⟩
  intro D a b K e₁ e₂ ha hb hd
  rw [PParabolic.Existence.Internal.gradient_lp_norm_rpow_sub_eq_integral]
  calc
    _ ≤ ε * ((∫ x, ‖a x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) +
        ∫ x, ‖b x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) +
        C * ∫ x, PParabolic.Analysis.Internal.euclideanMidpointDefect p (a x) (b x) ∂PParabolic.FunctionSpaces.spatialMeasure D :=
      hmod (PParabolic.FunctionSpaces.spatialMeasure D) (fun x => a x) (fun x => b x) (Lp.memLp a) (Lp.memLp b)
    _ ≤ ε * (K + K) + C * ((e₁ + e₂) / 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add ha hb) hε.le)
        (mul_le_mul_of_nonneg_left hd hC)
    _ = _ := by ring

/-- A uniform energy bound and vanishing normalized midpoint defects make the
actual Euler gradient classes Cauchy for every p>1. -/
private theorem cauchySeq_gradient_of_euclidean_midpoint_defect_tendsto_zero
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (g : ℕ → PParabolic.FunctionSpaces.GradientLp p D)
    (hEnergyBound : ∃ B : ℝ, ∀ k, ∫ x, ‖g k x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D ≤ B)
    (hDefect : Tendsto (fun kl : ℕ × ℕ =>
      ∫ x, PParabolic.Analysis.Internal.euclideanMidpointDefect p (g kl.1 x) (g kl.2 x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      (atTop ×ˢ atTop) (𝓝 0)) : CauchySeq g :=
  PParabolic.Analysis.Internal.cauchySeq_lp_of_euclidean_midpoint_defect_tendsto_zero p g hEnergyBound hDefect

/-- The same criterion applies to gradients of genuine zero-trace energy
classes, without choosing approximation sequences as part of equality. -/
theorem _root_.PParabolic.Existence.Internal.cauchySeq_energy_gradient_of_euclidean_midpoint_defect_tendsto_zero
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (w : ℕ → PParabolic.FunctionSpaces.EnergySpace p D)
    (hEnergyBound : ∃ B : ℝ, ∀ k,
      ∫ x, ‖(w k).gradient x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D ≤ B)
    (hDefect : Tendsto (fun kl : ℕ × ℕ =>
      ∫ x, PParabolic.Analysis.Internal.euclideanMidpointDefect p ((w kl.1).gradient x) ((w kl.2).gradient x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) (atTop ×ˢ atTop) (𝓝 0)) :
    CauchySeq (fun k => (w k).gradient) :=
  Wiener.cauchySeq_gradient_of_euclidean_midpoint_defect_tendsto_zero p
    (fun k => (w k).gradient) hEnergyBound hDefect

end Wiener
