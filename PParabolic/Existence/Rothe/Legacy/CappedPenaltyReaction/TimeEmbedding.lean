/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

/-- The source value embeds continuously into product Lp, with norm at most one. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimePValue_embedding {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (T : ℝ) :
    ∃ F : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T →L[ℝ]
        Lp ℝ p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)),
      (∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        F u (x, t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u t) x) ∧
      (∀ u, ‖F u‖ ≤ ‖u‖) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.timeMeasure T
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (hDb.measure_lt_top (μ := volume)).ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hEquiv : ∃ e : Lp ℝ p.q (μ.prod ν) ≃ₗᵢ[ℝ]
      Lp (Lp ℝ p.q μ) p.q ν,
      (∀ f, ∀ᵐ t ∂ν, (e f t : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => f (x, t)) ∧
      (∀ g, ∀ᵐ t ∂ν, (g t : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => e.symm g (x, t)) :=
    PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse p
  obtain ⟨e, _, hinverse⟩ := hEquiv
  let j := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD
  let F : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T →L[ℝ] Lp ℝ p.q (μ.prod ν) :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (j.compLpL p.q ν)
  have hj (v : PParabolic.MixedGraph p hD) : ‖j v‖ ≤ ‖v‖ := by
    rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue_apply]
    calc
      ‖v.val.fst.val.fst‖ ≤ ‖v.val.fst‖ := WithLp.norm_fst_le _ _
      _ ≤ ‖v.val.fst‖ + ‖v.val.snd‖ := le_add_of_nonneg_right (norm_nonneg _)
      _ = ‖v‖ := by rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm]
  have hnorm (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) : ‖F u‖ ≤ ‖u‖ := by
    have htime_ae : ∀ᵐ t ∂ν, ‖(j.compLpL p.q ν u) t‖ ≤ ‖u t‖ := by
      filter_upwards [j.coeFn_compLpL u] with t ht
      calc
        ‖(j.compLpL p.q ν u) t‖ = ‖j (u t)‖ :=
          congrArg (fun w : Lp ℝ p.q μ => ‖w‖) ht
        _ ≤ ‖u t‖ := hj (u t)
    have htime : ‖j.compLpL p.q ν u‖ ≤ ‖u‖ := Lp.norm_le_norm_of_ae_le htime_ae
    exact (e.symm.norm_map _).le.trans htime
  refine ⟨F, ?_, hnorm⟩
  intro u
  filter_upwards [hinverse (j.compLpL p.q ν u), j.coeFn_compLpL u] with t ht hju
  have hjuae : ((j.compLpL p.q ν u) t : PParabolic.Space n → ℝ) =ᵐ[μ]
      (j (u t) : PParabolic.Space n → ℝ) := Filter.EventuallyEq.of_eq
        (congrArg (fun q : Lp ℝ p.q μ => (q : PParabolic.Space n → ℝ)) hju)
  filter_upwards [ht, hjuae] with x hx hjx
  exact hx.symm.trans hjx

end Wiener.Resolutivity.Obstacle
end
