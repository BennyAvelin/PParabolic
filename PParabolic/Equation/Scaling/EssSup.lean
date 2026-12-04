/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Scaling.Measure
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Scaling
end Wiener.LocalEnergy.Scaling


/-! Essential suprema under affine transport, with explicit real-supremum side conditions. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Scaling

private theorem essSup_comp_equiv {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [ConditionallyCompleteLattice γ] (e : α ≃ᵐ β) (μ : Measure α) (f : β → γ) :
    essSup (f ∘ e) μ = essSup f (Measure.map e μ) := by
  unfold essSup Filter.limsup
  rw [← e.map_ae μ, Filter.map_map]

private theorem essSup_affineSpace {n : ℕ} {E : Type*} [ConditionallyCompleteLattice E]
    (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) (D : Set (PParabolic.Space n)) (f : PParabolic.Space n → E) :
    essSup (f ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R) (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)) =
      essSup f (volume.restrict D) := by
  have hm := essSup_comp_equiv (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceEquiv x0 hR)
    (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)) f
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceEquiv, PParabolic.Equation.LocalEnergy.Scaling.map_affineSpace_restrict x0 hR] at hm
  rw [essSup_ennreal_smul_measure (by positivity)] at hm
  exact hm

/-- Time-only essential suprema of spatial averages. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.essSup_affineTime {E : Type*} [ConditionallyCompleteLattice E]
    (t0 : ℝ) {T : ℝ} (hT : 0 < T) (I : Set ℝ) (f : ℝ → E) :
    essSup (f ∘ PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T) (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' I)) =
      essSup f (volume.restrict I) := by
  have hm := Wiener.LocalEnergy.Scaling.essSup_comp_equiv (PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeEquiv t0 hT)
    (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' I)) f
  simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.coe_affineTimeEquiv, PParabolic.Equation.Internal.LocalEnergy.Scaling.map_affineTime_restrict t0 hT] at hm
  rw [essSup_ennreal_smul_measure (by positivity)] at hm
  exact hm

private theorem essSup_affineSpaceTime {n : ℕ} {E : Type*} [ConditionallyCompleteLattice E]
    (x0 : PParabolic.Space n) (t0 : ℝ) {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (D : Set (PParabolic.Space n)) (I : Set ℝ) (f : PParabolic.Space n × ℝ → E) :
    essSup (f ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T)
      ((volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)).prod
        (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' I))) =
      essSup f ((volume.restrict D).prod (volume.restrict I)) := by
  have hm := essSup_comp_equiv (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv x0 t0 hR hT)
    ((volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)).prod
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' I))) f
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv, PParabolic.Equation.LocalEnergy.Scaling.map_affineSpaceTime_restrict x0 t0 hR hT] at hm
  rw [essSup_ennreal_smul_measure (by positivity)] at hm
  exact hm

private theorem essSup_const_mul_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : ℝ} (hA : 0 < A) (f : α → ℝ) (hμ : μ ≠ 0)
    (hf0 : ∀ᵐ z ∂μ, 0 ≤ f z) (hf : ∃ M : ℝ, ∀ᵐ z ∂μ, f z ≤ M) :
    essSup (fun z => A * f z) μ = A * essSup f μ := by
  have : NeZero μ := ⟨hμ⟩
  obtain ⟨M, hM⟩ := hf
  have hb : IsBoundedUnder (· ≤ ·) (ae μ) f := ⟨M, hM⟩
  have hc : IsCoboundedUnder (· ≤ ·) (ae μ) f :=
    isCoboundedUnder_le_of_eventually_le (ae μ) hf0
  have hab : IsBoundedUnder (· ≤ ·) (ae μ) (fun z => A * f z) :=
    ⟨A * M, hM.mono fun _ hz => mul_le_mul_of_nonneg_left hz hA.le⟩
  have hac : IsCoboundedUnder (· ≤ ·) (ae μ) (fun z => A * f z) :=
    isCoboundedUnder_le_of_eventually_le (ae μ)
      (hf0.mono fun _ hz => mul_nonneg hA.le hz)
  exact (OrderIso.essSup_apply f μ (OrderIso.mulLeft₀ A hA) hb hc hab hac).symm

/-- Positive amplitudes and time rescaling preserve the literal real time supremum. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.essSup_affineTime_mul (t0 : ℝ) {T A : ℝ} (hT : 0 < T) (hA : 0 < A)
    (I : Set ℝ) (f : ℝ → ℝ) (hμ : volume.restrict I ≠ 0)
    (hf0 : ∀ᵐ t ∂volume.restrict I, 0 ≤ f t)
    (hf : ∃ M : ℝ, ∀ᵐ t ∂volume.restrict I, f t ≤ M) :
    essSup (fun s => A*f (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T s))
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' I)) = A*essSup f (volume.restrict I) := by
  exact (PParabolic.Equation.Internal.LocalEnergy.Scaling.essSup_affineTime t0 hT I (fun t => A*f t)).trans
    (Wiener.LocalEnergy.Scaling.essSup_const_mul_real hA f hμ hf0 hf)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.essSup_affineSpaceTime_mul {n : ℕ} (x0 : PParabolic.Space n) (t0 : ℝ)
    {R T A : ℝ} (hR : 0 < R) (hT : 0 < T) (hA : 0 < A)
    (D : Set (PParabolic.Space n)) (I : Set ℝ) (f : PParabolic.Space n × ℝ → ℝ)
    (hμ : (volume.restrict D).prod (volume.restrict I) ≠ 0)
    (hf0 : ∀ᵐ z ∂((volume.restrict D).prod (volume.restrict I)), 0 ≤ f z)
    (hf : ∃ M : ℝ, ∀ᵐ z ∂((volume.restrict D).prod (volume.restrict I)), f z ≤ M) :
    essSup (fun z => A * f (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T z))
      ((volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)).prod
        (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' I))) =
      A * essSup f ((volume.restrict D).prod (volume.restrict I)) := by
  have hm := Wiener.LocalEnergy.Scaling.essSup_affineSpaceTime x0 t0 hR hT D I (fun z => A * f z)
  exact hm.trans (Wiener.LocalEnergy.Scaling.essSup_const_mul_real hA f hμ hf0 hf)

end Wiener.LocalEnergy.Scaling
