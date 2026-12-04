/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.EllipticCapacity
import PParabolic.Regularity.Power.PowerFamily
import PParabolic.GeneralReference.Capacity.EllipticCapacityLtTop
import Mathlib.Data.ENNReal.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Comparison estimates for elliptic capacity. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace PParabolic.GeneralReference

/-- The whole-space and relative gradient integrals agree when the gradient's
topological support lies in the reference set. -/
private theorem whole_space_lintegral_eq_relative
    {n : ℕ} (G : Set (PParabolic.Space n)) (hG : IsOpen G)
    (q : ℝ) (hq : 0 < q) (f : PParabolic.Space n → ℝ)
    (hfs : tsupport (PParabolic.FunctionSpaces.smoothSpatialGradient f) ⊆ G) :
    ∫⁻ x in (Set.univ : Set (PParabolic.Space n)),
        ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ ^ q ∂volume =
      ∫⁻ x in G,
        ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ ^ q ∂volume := by
  let energy : PParabolic.Space n → ℝ≥0∞ := fun x =>
    ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ ^ q
  change ∫⁻ x in (Set.univ : Set (PParabolic.Space n)), energy x ∂volume =
    ∫⁻ x in G, energy x ∂volume
  have hout : ∫⁻ x in Gᶜ, energy x ∂volume = 0 := by
    apply MeasureTheory.setLIntegral_eq_zero hG.measurableSet.compl
    intro x hx
    have hnot : x ∉ tsupport (PParabolic.FunctionSpaces.smoothSpatialGradient f) :=
      fun hs => hx (hfs hs)
    have hzero : PParabolic.FunctionSpaces.smoothSpatialGradient f x = 0 :=
      image_eq_zero_of_notMem_tsupport hnot
    change ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ ^ q = 0
    rw [hzero]
    simp [hq]
  calc
    ∫⁻ x in (Set.univ : Set (PParabolic.Space n)), energy x ∂volume =
        ∫⁻ x, energy x ∂volume := by simp
    _ = (∫⁻ x in G, energy x ∂volume) + ∫⁻ x in Gᶜ, energy x ∂volume :=
      (MeasureTheory.lintegral_add_compl (μ := volume) energy hG.measurableSet).symm
    _ = ∫⁻ x in G, energy x ∂volume := by rw [hout, add_zero]

/-- Whole-space elliptic capacity is bounded by relative capacity in any open
reference. (manuscript, `prop:g-rough-divergence`). -/
theorem elliptic_capacity_univ_le
    {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (G : Set (PParabolic.Space n)) (hG : IsOpen G)
    (H : Set (PParabolic.Space n)) (hH : IsCompact H) (hHG : H ⊆ G) :
    PParabolic.GeneralReference.ellipticCapacity p hp
      (Set.univ : Set (PParabolic.Space n)) isOpen_univ H hH (subset_univ H) ≤
    PParabolic.GeneralReference.ellipticCapacity p hp G hG H hH hHG := by
  classical
  unfold PParabolic.GeneralReference.ellipticCapacity
  apply le_iInf
  intro φ
  rcases φ.property with ⟨hφsmooth, hφcompact, hφsupport, hφobstacle⟩
  have hgradSupport :
      tsupport (PParabolic.FunctionSpaces.smoothSpatialGradient φ.val) ⊆ G :=
    (PParabolic.Regularity.Internal.LocalEnergy.Power.tsupport_smoothSpatialGradient_subset
      φ.val).trans hφsupport
  let ψ : {f : PParabolic.Space n → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ (Set.univ : Set (PParabolic.Space n)) ∧
        ∀ x ∈ H, 1 ≤ f x} :=
    ⟨φ.val, hφsmooth, hφcompact, subset_univ _, hφobstacle⟩
  calc
    (⨅ ψ : {f : PParabolic.Space n → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ (Set.univ : Set (PParabolic.Space n)) ∧
          ∀ x ∈ H, 1 ≤ f x},
        ∫⁻ x in (Set.univ : Set (PParabolic.Space n)),
          ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient ψ.val x‖ ^ p.val ∂volume) ≤
      ∫⁻ x in (Set.univ : Set (PParabolic.Space n)),
        ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient ψ.val x‖ ^ p.val ∂volume :=
      iInf_le _ ψ
    _ = ∫⁻ x in G,
        ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ.val x‖ ^ p.val ∂volume := by
      exact whole_space_lintegral_eq_relative G hG p.val (lt_trans zero_lt_two hp)
        φ.val hgradSupport

/-- Whole-space elliptic capacity and its real conversion are monotone under
compact inclusion. (manuscript, `prop:g-rough-divergence`). -/
theorem elliptic_capacity_univ_mono
    {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (K H : Set (PParabolic.Space n)) (hK : IsCompact K) (hH : IsCompact H)
    (hKH : K ⊆ H) :
    PParabolic.GeneralReference.ellipticCapacity p hp univ isOpen_univ K hK
        (subset_univ K) ≤
      PParabolic.GeneralReference.ellipticCapacity p hp univ isOpen_univ H hH
        (subset_univ H) ∧
    (PParabolic.GeneralReference.ellipticCapacity p hp univ isOpen_univ K hK
        (subset_univ K)).toReal ≤
      (PParabolic.GeneralReference.ellipticCapacity p hp univ isOpen_univ H hH
        (subset_univ H)).toReal := by
  have hmono :
      PParabolic.GeneralReference.ellipticCapacity p hp univ isOpen_univ K hK
          (subset_univ K) ≤
        PParabolic.GeneralReference.ellipticCapacity p hp univ isOpen_univ H hH
          (subset_univ H) := by
    unfold PParabolic.GeneralReference.ellipticCapacity
    apply le_iInf
    intro φ
    let φK : {f : PParabolic.Space n → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ (univ : Set (PParabolic.Space n)) ∧
          ∀ x ∈ K, 1 ≤ f x} :=
      ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.1,
        fun x hx => φ.property.2.2.2 x (hKH hx)⟩
    exact iInf_le _ φK
  have hHtop :
      PParabolic.GeneralReference.ellipticCapacity p hp univ isOpen_univ H hH
          (subset_univ H) < ⊤ :=
    PParabolic.GeneralReference.ellipticCapacity_lt_top p hp univ isOpen_univ
      H hH (subset_univ H)
  exact ⟨hmono, ENNReal.toReal_mono hHtop.ne hmono⟩

end PParabolic.GeneralReference
