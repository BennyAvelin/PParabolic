/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.JointCutoff

/-! Actual range exhaustion turns the source slice-wise compact cutoff into
the regular bounded-continuous family required by nonlinear testing on a slab. -/

public section
noncomputable section

open Set
open scoped Topology BoundedContinuousFunction

namespace Wiener.LocalEnergy.Power

open SobolevTruncation

/-- Construct the precise regular families from a literal jointly smooth
ambient-spatial cutoff. Uniform original support and top vanishing are absent.
The compact support is proved only after choosing a positive range threshold. -/
private theorem exists_range_power_cutoff_family {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n)} {phi : PParabolic.Space n × ℝ → ℝ} {a b d e delta : ℝ}
    (hU : IsCompact (closure U))
    (hphi : ContDiffOn ℝ (⊤ : ℕ∞) phi (univ ×ˢ Ioo a b))
    (hsupport : ∀ t ∈ Ioo a b, tsupport (fun x => phi (x,t)) ⊆ U)
    (had : a < d) (heb : e < b) (hdelta : 0 < delta) :
    ∃ (K : Set (PParabolic.Space n)) (q : PParabolic.FunctionSpaces.Evolution.ClosedTime d e → PParabolic.Space n →ᵇ ℝ)
      (dq : PParabolic.FunctionSpaces.Evolution.ClosedTime d e → PParabolic.Space n →ᵇ PParabolic.HilbertVec n),
      IsCompact K ∧ K ⊆ U ∧ Continuous q ∧ Continuous dq ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime d e,
        (q t : PParabolic.Space n → ℝ) =
          PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta (phi (x,t.val))) ∧
        (dq t : PParabolic.Space n → PParabolic.HilbertVec n) = PParabolic.FunctionSpaces.smoothSpatialGradient
          (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta (phi (x,t.val)))) ∧
        tsupport (q t : PParabolic.Space n → ℝ) ⊆ K := by
  have ht {t : ℝ} (ht : t ∈ Icc d e) : t ∈ Ioo a b :=
    ⟨had.trans_le ht.1, ht.2.trans_lt heb⟩
  have hcont : ContinuousOn phi (closure U ×ˢ Icc d e) :=
    hphi.continuousOn.mono (fun y hy => ⟨mem_univ _, ht hy.2⟩)
  obtain ⟨K, hK, hKU, hKs⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.exists_uniform_compact_support_positiveApprox
    hU isCompact_Icc hcont (fun t h => hsupport t (ht h)) hdelta
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta (phi y)) (univ ×ˢ Ioo a b) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Power.positiveApprox_contDiff 0 delta).comp_contDiffOn hphi
  obtain ⟨q, dq, hq, hdq, hform⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_cutoff_family_on_slab p
    hcomp had heb hK hKs
  refine ⟨K, q, dq, hK, hKU, hq, hdq, ?_⟩
  intro t
  refine ⟨(hform t).1, (hform t).2, ?_⟩
  rw [(hform t).1]
  exact (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.tsupport_powerCutoff_subset p _).trans (hKs t.val t.property)

end Wiener.LocalEnergy.Power
