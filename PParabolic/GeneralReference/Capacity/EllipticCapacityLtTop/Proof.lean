/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.EllipticCapacity
public import PParabolic.Elliptic.Capacity.SmoothCutoff

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC

/-- The literal elliptic capacity infimum is bounded by the fixed finite-energy smooth cutoff. (manuscript, `def:elliptic-capacity`) -/
theorem ellipticCapacity_lt_top {n : ℕ} (p : Exponent) (hp : 2 < p.val)
    (G : Set (Space n)) (hG : IsOpen G)
    (H : Set (Space n)) (hH : IsCompact H) (hHG : H ⊆ G) :
    PParabolic.GeneralReference.ellipticCapacity p hp G hG H hH hHG < ⊤ := by
  obtain ⟨φ, hφ, hcφ, hsφ, hφH, _hgradC, _hgradCompact, henergy⟩ :=
    PParabolic.GeneralReference.ellipticCapacity_cutoff_lintegral_gradient_rpow_lt_top p hp G hG H hH hHG
  let cutoff : {f : Space n → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ G ∧ ∀ x ∈ H, 1 ≤ f x} :=
    ⟨φ, hφ, hcφ, hsφ, hφH⟩
  have hle : PParabolic.GeneralReference.ellipticCapacity p hp G hG H hH hHG ≤
      ∫⁻ x in G, ENNReal.ofReal ‖FunctionSpaces.smoothSpatialGradient φ x‖ ^ p.val := by
    change (⨅ ψ : {f : Space n → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ G ∧ ∀ x ∈ H, 1 ≤ f x},
        ∫⁻ x in G, ENNReal.ofReal ‖FunctionSpaces.smoothSpatialGradient ψ.val x‖ ^ p.val) ≤ _
    exact iInf_le _ cutoff
  exact lt_of_le_of_lt hle henergy

end PParabolic.Internal.TierC
