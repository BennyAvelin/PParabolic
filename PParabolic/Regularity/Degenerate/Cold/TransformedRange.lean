/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Degenerate.ColdTailMoment
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
import PParabolic.Regularity.Degenerate.Cold.NegativeEnergy
import PParabolic.Regularity.Degenerate.Cold.SpatialGN
import PParabolic.Analysis.Exponent
import PParabolic.Analysis.Euclidean
import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Bornology.Basic
import PParabolic.Regularity.Degenerate.Cold.ParabolicGN
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Degenerate

/-- The transformed lower moment is bounded on the actual inner cylinder from
only the original space-time range and the cutoff's literal range.  Its finite
essential moment is consequently a derived fact, not a supplied output bound. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_transformed_range_and_moment_from_original {n : ℕ}
    (p : PParabolic.Exponent) (hp : 2 < p.val) {epsilon : ℝ}
    (he0 : -1 < epsilon) (he1 : epsilon < 0)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDbounded : Bornology.IsBounded D)
    {a b : ℝ} {v phi : PParabolic.Space n × ℝ → ℝ}
    (hsourceRange : ∃ L : ℝ, ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 ((2 : ℝ)^p.val)),
        1 ≤ v z ∧ v z ≤ L)
    (hsub : D ×ˢ Ioo a b ⊆
      PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 ((2 : ℝ)^p.val))
    (hphi : ∀ z ∈ D ×ˢ Ioo a b, 0 ≤ phi z ∧ phi z ≤ 1) :
    let f : PParabolic.Space n × ℝ → ℝ := fun z =>
      (v z)^((p.val-1+epsilon)/p.val) *
        (phi z)^((p.val*(p.val-1+epsilon)/(1+epsilon))/p.val)
    ∃ B0 : ℝ, 0 ≤ B0 ∧
      (∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b),
        0 ≤ f z ∧ f z ≤ B0) ∧
      essSup (fun t => ∫⁻ x, ‖f (x,t)‖ₑ^(p.val*(1+epsilon)/(p.val-1+epsilon))
        ∂volume.restrict D) (volume.restrict (Ioo a b)) ≠ ⊤ := by
  dsimp only
  obtain ⟨L,hL⟩ := hsourceRange
  let B : ℝ := max L 1
  let A : ℝ := B^((p.val-1+epsilon)/p.val)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hα : 0 < p.val-1+epsilon := by linarith
  have hαp : 0 < (p.val-1+epsilon)/p.val := div_pos hα p.pos
  have hβ : 1 < (p.val*(p.val-1+epsilon)/(1+epsilon))/p.val := by
    have he : 0 < 1+epsilon := by linarith
    have hαid : p.val-1+epsilon = (1+epsilon)+(p.val-2) := by ring
    have hdiv : (p.val*(p.val-1+epsilon)/(1+epsilon))/p.val =
        (p.val-1+epsilon)/(1+epsilon) := by field_simp [p.pos.ne']
    rw [hdiv]
    rw [hαid]
    apply (one_lt_div he).2
    linarith
  have hd : 0 < p.val*(1+epsilon)/(p.val-1+epsilon) := by
    apply div_pos
    · exact mul_pos p.pos (by linarith)
    · exact hα
  have hQ : MeasurableSet (D ×ˢ Ioo a b) := hD.measurableSet.prod measurableSet_Ioo
  have hLQ : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b),
      1 ≤ v z ∧ v z ≤ L :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hL
  let f : PParabolic.Space n × ℝ → ℝ := fun z =>
    (v z)^((p.val-1+epsilon)/p.val) *
      (phi z)^((p.val*(p.val-1+epsilon)/(1+epsilon))/p.val)
  have hf : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b),
      0 ≤ f z ∧ f z ≤ A := by
    filter_upwards [hLQ, ae_restrict_mem hQ] with z hz hzm
    have hφ := hphi z hzm
    have hv0 : 0 ≤ v z := by linarith
    have hvB : v z ≤ B := le_trans hz.2 (le_max_left L 1)
    have hpowv : (v z)^((p.val-1+epsilon)/p.val) ≤ A := by
      dsimp [A]
      exact Real.rpow_le_rpow hv0 hvB hαp.le
    have hpowφ : (phi z)^((p.val*(p.val-1+epsilon)/(1+epsilon))/p.val) ≤ 1 :=
      (Real.rpow_le_one hφ.1 hφ.2 (by linarith))
    refine ⟨mul_nonneg (Real.rpow_nonneg hv0 _) (Real.rpow_nonneg hφ.1 _), ?_⟩
    calc
      f z ≤ A * (phi z)^((p.val*(p.val-1+epsilon)/(1+epsilon))/p.val) :=
        mul_le_mul_of_nonneg_right hpowv (Real.rpow_nonneg hφ.1 _)
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left hpowφ (Real.rpow_nonneg hB0 _)
      _ = A := by ring
  have hprod : ∀ᵐ z ∂(volume.restrict D).prod (volume.restrict (Ioo a b)),
      0 ≤ f z ∧ f z ≤ A := by
    simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod] using hf
  have hsections : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∀ᵐ x ∂volume.restrict D, 0 ≤ f (x,t) ∧ f (x,t) ≤ A :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hprod
  have hfinite := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_essSup_moment_finite_of_bounded_slices hDbounded
    (p.val*(1+epsilon)/(p.val-1+epsilon)) A hd (by dsimp [A]; positivity)
    (volume.restrict (Ioo a b)) (fun t x => f (x,t)) hsections
  exact ⟨A, by dsimp [A]; positivity, hf, hfinite⟩

end Wiener.LocalEnergy.Degenerate
