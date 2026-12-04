/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Upper.Continuous.Degenerate
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Continuous
end Wiener.LocalEnergy.Upper.Continuous
namespace Wiener.LocalEnergy.Upper.Continuous.Degenerate
end Wiener.LocalEnergy.Upper.Continuous.Degenerate


/-! The real-average form of the finite continuous local upper bound, together
with the identity between the maximal average and the time supremum. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Upper.Continuous.Degenerate

/-- Assuming continuity (`hu`), nonnegativity (`hu0`), `τ ≤ T` (`hτT`), and
finiteness (`hA`), the extended maximal average equals the real time supremum
of spatial averages. -/
private theorem maximalAverage_toReal_of_continuousOn {n : ℕ} (x0 : PParabolic.Space n)
    (r t0 T τ : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : ContinuousOn u (PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r) t0 (t0+T)))
    (hu0 : ∀ y ∈ PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r) t0 (t0+T), 0 ≤ u y)
    (hτT : τ ≤ T) (hA : PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.maximalAverage x0 r t0 (t0+τ) u ≠ ⊤) :
    (PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.maximalAverage x0 r t0 (t0+τ) u).toReal =
      essSup (fun t => (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r)).toReal⁻¹ *
        ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r, u (x,t))
        (volume.restrict (Ioo t0 (t0+τ))) := by
  have hs := ENNReal.ae_le_essSup (PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.spatialAverage x0 r u)
    (μ := volume.restrict (Ioo t0 (t0+τ)))
  have hf : ∀ᵐ t ∂volume.restrict (Ioo t0 (t0+τ)), PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.spatialAverage x0 r u t ≠ ⊤ :=
    hs.mono (fun _ ht => ne_top_of_le_ne_top hA ht)
  have hb : IsBoundedUnder (· ≤ ·) (ae (volume.restrict (Ioo t0 (t0+τ))))
      (fun t => (PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.spatialAverage x0 r u t).toReal) :=
    ⟨(PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.maximalAverage x0 r t0 (t0+τ) u).toReal,
      hs.mono (fun _ ht => ENNReal.toReal_mono hA ht)⟩
  change (essSup (PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.spatialAverage x0 r u) (volume.restrict (Ioo t0 (t0+τ)))).toReal = _
  rw [ENNReal.toReal_essSup hf hb]
  apply essSup_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hslice : ContinuousOn (fun x => u (x,t)) (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r) :=
    hu.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ hx => ⟨hx, ht.1, ht.2.trans_le (add_le_add le_rfl hτT)⟩)
  have hn : ∀ᵐ x ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r), 0 ≤ u (x,t) := by
    filter_upwards [ae_restrict_mem (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 r).measurableSet] with x hx
    exact hu0 (x,t) ⟨hx, ht.1, ht.2.trans_le (add_le_add le_rfl hτT)⟩
  exact PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.spatialAverage_toReal x0 r u t hn
    (hslice.aestronglyMeasurable (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 r).measurableSet)

/-- For a nonnegative continuous local weak solution, finiteness of the maximal
spatial average gives the upper estimate in terms of real spatial averages and
their time supremum. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.exists_literal_upper_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x0 : PParabolic.Space n) (t0 R T : ℝ), 0 < R → 0 < T →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R))
        t0 (t0+T) u g →
      ContinuousOn u (PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R)) t0 (t0+T)) →
      (∀ y ∈ PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R)) t0 (t0+T), 0 ≤ u y) →
      ∀ τ : ℝ, 0 < τ → τ ≤ T →
      PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.maximalAverage x0 (2*R) t0 (t0+τ) u ≠ ⊤ →
      ∀ y ∈ PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) (t0+τ/2) (t0+τ),
      u y ≤ C * (R^p.val/τ)^(1/(p.val-2)) +
        (C*τ/R^p.val) * (essSup (fun t => (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R))).toReal⁻¹ *
          ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R), u (x,t))
          (volume.restrict (Ioo t0 (t0+τ)))) ^ (p.val-1) := by
  obtain ⟨C,hC,Hmain⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.exists_finite_upper_constant n hn p hp
  refine ⟨C,hC,?_⟩
  intro x0 t0 R T hR hT u g H hu hu0 τ hτ hτT hA y hy
  have heq := Wiener.LocalEnergy.Upper.Continuous.Degenerate.maximalAverage_toReal_of_continuousOn x0 (2*R) t0 T τ u hu hu0 hτT hA
  simpa only [heq] using Hmain x0 t0 R T hR hT u g H hu hu0 τ hτ hτT hA y hy

end Wiener.LocalEnergy.Upper.Continuous.Degenerate
