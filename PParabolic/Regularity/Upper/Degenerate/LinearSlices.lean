/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Degenerate.SourceSlices
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.CutoffMap
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Degenerate
end Wiener.LocalEnergy.Upper.Degenerate


/-! The literal localized state and its genuine product gradient and zero trace. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Upper.Degenerate

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.localizedValue {n : ℕ} (v phi : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n × ℝ) : ℝ :=
  v y * phi y

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.localizedGradient {n : ℕ} (v : PParabolic.Space n × ℝ → ℝ)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (phi : PParabolic.Space n × ℝ → ℝ)
    (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  phi y • g y + v y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y

/-- Original local energy yields actual W10p slices for v times phi. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.localized_w10_slices {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D U : Set (PParabolic.Space n)} {t0 T a c : ℝ}
    {v phi : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D t0 T v g)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUD : closure U ⊆ D)
    (hta : t0 < a) (hac : a < c) (hcT : c < T)
    (hphi : ContDiffOn ℝ (⊤ : ℕ∞) phi (univ ×ˢ Ioo a c))
    (hsphi : ∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U) :
    ∀ᵐ t ∂volume.restrict (Ioo a c), ∃ u : PParabolic.FunctionSpaces.W10pFunction U p.q,
      (fun x => PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.localizedValue v phi (x,t)) =ᵐ[volume.restrict U] u.toFun ∧
      (fun x => PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.localizedGradient v g phi (x,t)) =ᵐ[volume.restrict U]
        (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) := by
  have hb := hUc.isBounded.subset (subset_closure : U ⊆ closure U)
  obtain ⟨z, _, hz⟩ := H.exists_profile U hU hUc hUD a c hta hac hcT
  filter_upwards [hz, ae_restrict_mem measurableSet_Ioo] with t hzt ht
  have hslice : ContDiff ℝ (⊤ : ℕ∞) (fun x => phi (x,t)) := by
    apply hphi.comp_contDiff (contDiff_id.prodMk contDiff_const)
    intro x
    exact ⟨mem_univ x, ht⟩
  have hc : HasCompactSupport (fun x => phi (x,t)) :=
    hUc.of_isClosed_subset isClosed_closure ((hsphi t ht).trans subset_closure)
  let w := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement hn hb (fun x => phi (x,t))
    (hslice.of_le (by norm_num)) hc (hsphi t ht) (z t)
  have hwv := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae hn hb (fun x => phi (x,t))
    (hslice.of_le (by norm_num)) hc (hsphi t ht) (z t)
  have hwg := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_gradient_ae hn hb (fun x => phi (x,t))
    (hslice.of_le (by norm_num)) hc (hsphi t ht) (z t)
  obtain ⟨u, huv, hug⟩ := w.toClass.property
  refine ⟨u, ?_, ?_⟩
  · apply EventuallyEq.trans _ huv
    filter_upwards [hwv, hzt.1] with x hw hx
    change PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.localizedValue v phi (x,t) = w.scalarLp x
    rw [hw, hx]
    exact mul_comm _ _
  · apply EventuallyEq.trans _ hug
    filter_upwards [hwg, hzt.1, hzt.2] with x hw hx hg
    change PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.localizedGradient v g phi (x,t) = w.gradientLp x
    rw [hw, hx, hg]
    have hd : DifferentiableAt ℝ phi (x,t) :=
      (hphi.differentiableOn (by norm_num)).differentiableAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ x, ht⟩)
    rw [PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice hd]
    rfl

end Wiener.LocalEnergy.Upper.Degenerate
