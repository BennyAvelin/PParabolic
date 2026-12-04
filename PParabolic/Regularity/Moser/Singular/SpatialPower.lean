/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Singular.Gradient
public import PParabolic.Regularity.Power.Extension
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Test
public import PParabolic.Equation.Weak.Basic.Profiles
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Singular
end Wiener.LocalEnergy.Moser.Singular


/-! Genuine zero-trace localization for the singular Moser Sobolev function. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal ContDiff Topology

namespace Wiener.LocalEnergy.Moser.Singular

/-- The actual zero-trace Sobolev function with cutoff power exactly one.
Its product gradient follows from the existing compact C1 multiplier. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.exists_localized_power {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (z : PParabolic.Sobolev p ho) {q M : ℝ} (hq : 0 < q)
    (hrange : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 1 ≤ z.val.fst x ∧ z.val.fst x ≤ M)
    (phi : PParabolic.Space n → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (hcphi : HasCompactSupport phi) (hsphi : tsupport phi ⊆ D) :
    ∃ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      ((w.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => phi x * z.val.fst x ^ q) ∧
      ((w.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (q * z.val.fst x ^ (q-1) * phi x) • z.val.snd x +
          z.val.fst x ^ q • PParabolic.FunctionSpaces.smoothSpatialGradient phi x) := by
  obtain ⟨J, G, A, _, hG, _, _, _, hA, hagree⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_extension hq (le_max_left 1 M)
  let w := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb phi (hphi.of_le (by simp)) hcphi hsphi G hG hA z
  have hv := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_value_ae hn hb phi (hphi.of_le (by simp)) hcphi hsphi G hG hA z
  have hg := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_gradient_ae hn hb phi (hphi.of_le (by simp)) hcphi hsphi G hG hA z
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [hv, hrange] with x hx hxr
    change w.scalarLp x = _ at hx
    rw [hx, (hagree _ ⟨hxr.1, hxr.2.trans (le_max_right 1 M)⟩).2.1]
  · filter_upwards [hg, hrange] with x hx hxr
    change w.gradientLp x = _ at hx
    have ha := hagree _ ⟨hxr.1, hxr.2.trans (le_max_right 1 M)⟩
    rw [hx, ha.2.1, ha.2.2]
    rw [show phi x * (q * z.val.fst x ^ (q-1)) = q * z.val.fst x ^ (q-1) * phi x by ring]

/-- Original raw spatial energy gives actual W10 witnesses for the literal
transformed function and gradient, on a common full-measure set of times. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localized_power_slices {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n)} (hU : IsOpen U) (hcU : IsCompact (closure U))
    {a c m M : ℝ} {w phi : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hm : 2 ≤ m) (H : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p U a c w g)
    (hrange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c, 1 ≤ w y ∧ w y ≤ M)
    (hphi : ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c))
    (hsphi : ∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U) :
    ∀ᵐ t ∂volume.restrict (Ioo a c), ∃ u : PParabolic.FunctionSpaces.W10pFunction U p.q,
      (fun x => PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedPower p.val m w phi (x,t)) =ᵐ[volume.restrict U] u.toW1pFunction.toFun ∧
      (fun x => PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedGradient p.val m w g phi (x,t)) =ᵐ[volume.restrict U]
        (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) := by
  let hbU := hcU.isBounded.subset subset_closure
  obtain ⟨z, _, hz⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := H) hU hbU)
  filter_upwards [hz, PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hrange, ae_restrict_mem measurableSet_Ioo]
    with t ht hrt htI
  have hrz : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 1 ≤ (z t).val.fst x ∧ (z t).val.fst x ≤ M := by
    filter_upwards [ht.1, hrt] with x hx hxr
    rw [hx]
    exact hxr
  have hphis : ContDiff ℝ ∞ (fun x => phi (x,t)) := by
    apply hphi.comp_contDiff (contDiff_id.prodMk contDiff_const)
    intro x
    exact ⟨mem_univ x, htI⟩
  have hcphis : HasCompactSupport (fun x => phi (x,t)) :=
    hcU.of_isClosed_subset isClosed_closure ((hsphi t htI).trans subset_closure)
  obtain ⟨v, hv, hg⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.exists_localized_power hn p hU hbU (z t)
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma_pos p.pos hm) hrz (fun x => phi (x,t)) hphis hcphis (hsphi t htI)
  obtain ⟨u, huv, hug⟩ := v.toClass.property
  refine ⟨u, ?_, ?_⟩
  · filter_upwards [ht.1, hv, huv] with x hx hvx hux
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedPower]
    rw [← hx, ← hvx]
    exact hux
  · filter_upwards [ht.1, ht.2, hg, hug] with x hx hrawgx hgx hux
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedGradient]
    rw [← hx, ← hrawgx]
    have hd : DifferentiableAt ℝ phi (x,t) :=
      (hphi.differentiableOn (by simp)).differentiableAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ x, htI⟩)
    rw [← PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice hd, ← hgx]
    exact hux

end Wiener.LocalEnergy.Moser.Singular
