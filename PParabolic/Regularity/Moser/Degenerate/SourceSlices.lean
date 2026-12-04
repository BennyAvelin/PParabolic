/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Degenerate.SpatialPower
public import PParabolic.Regularity.Power.JointCutoff
public import PParabolic.Equation.Weak.Basic.Profiles
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Degenerate
end Wiener.LocalEnergy.Moser.Degenerate


/-! The literal original energy data produce the nonlinear zero-trace slices. -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace Wiener.LocalEnergy.Moser.Degenerate

/-- No Sobolev, trace, chain, product, or time-continuity witness is supplied:
all zero-trace nonlinear slice identities follow from the raw local energy. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_localized_power_slices {n : ℕ} (hn : 2 ≤ n) (p bpower : PParabolic.Exponent)
    {D U : Set (PParabolic.Space n)} {t0 T a c M gamma : ℝ}
    {v phi : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D t0 T v g)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUD : closure U ⊆ D)
    (hta : t0 < a) (hac : a < c) (hcT : c < T)
    (hgamma : 0 < gamma)
    (hrange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D t0 T,
      1 ≤ v y ∧ v y ≤ M)
    (hphi : ContDiffOn ℝ (⊤ : ℕ∞) phi (univ ×ˢ Ioo a c))
    (hsphi : ∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U)
    (hphi0 : ∀ x t, t ∈ Ioo a c → 0 ≤ phi (x,t)) :
    ∀ᵐ t ∂volume.restrict (Ioo a c),
      ∃ w : PParabolic.FunctionSpaces.DirichletSpace hn p hU (hUc.isBounded.subset subset_closure),
        ((w.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
          fun x => v (x,t)^gamma * phi (x,t)^bpower.val) ∧
        ((w.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
          fun x => (gamma*v (x,t)^(gamma-1)*phi (x,t)^bpower.val) • g (x,t) +
            (bpower.val*v (x,t)^gamma*phi (x,t)^(bpower.val-1)) •
              PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (x,t)) := by
  have hb := hUc.isBounded.subset (subset_closure : U ⊆ closure U)
  obtain ⟨z, _, hz⟩ := h.exists_profile U hU hUc hUD a c hta hac hcT
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D t0 T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
      (fun _ ht => ⟨hta.trans ht.1, ht.2.trans hcT⟩)
  have hr := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections (ae_mono hmeasure hrange)
  filter_upwards [hz, hr, ae_restrict_mem measurableSet_Ioo] with t hzt hrt ht
  have hslice : ContDiff ℝ (⊤ : ℕ∞) (fun x => phi (x,t)) := by
    apply hphi.comp_contDiff (contDiff_id.prodMk contDiff_const)
    intro x
    exact ⟨mem_univ x, ht⟩
  have hc : HasCompactSupport (fun x => phi (x,t)) :=
    hUc.of_isClosed_subset isClosed_closure ((hsphi t ht).trans subset_closure)
  have hrz : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 1 ≤ (z t).val.fst x ∧ (z t).val.fst x ≤ M := by
    filter_upwards [hzt.1, hrt] with x hx hxr
    rw [hx]
    exact hxr
  obtain ⟨w, hwv, hwg, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.exists_localized_power hn p bpower hU hb
    (z t) hgamma hrz (fun x => phi (x,t)) hslice hc (hsphi t ht)
    (fun x => hphi0 x t ht)
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [hwv, hzt.1] with x hw hx
    rw [hw, hx]
  · filter_upwards [hwg, hzt.1, hzt.2] with x hw hx hg
    rw [hw, hx, hg]
    have hd : DifferentiableAt ℝ phi (x,t) :=
      (hphi.differentiableOn (by norm_num)).differentiableAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ x, ht⟩)
    rw [PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice hd]

end Wiener.LocalEnergy.Moser.Degenerate
