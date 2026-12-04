/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.RangeFamily
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Actual compact C1 joint tests obtained from the source's slice-wise
spatial cutoff, smooth range truncation and a compact temporal test. -/

public section
noncomputable section

open Set Filter
open scoped Topology

namespace Wiener.LocalEnergy.Power

open SobolevTruncation

/-- Temporal localization and range truncation produce a genuine compact C1
joint power cutoff with its literal value. Noninteger powers are asserted C1,
including at zero, and are never asserted C-infinity. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.compact_range_power_cutoff {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n)} {phi : PParabolic.Space n × ℝ → ℝ} {a b delta : ℝ}
    (hU : IsCompact (closure U))
    (hphi : ContDiffOn ℝ (⊤ : ℕ∞) phi (univ ×ˢ Ioo a b))
    (hsupport : ∀ t ∈ Ioo a b, tsupport (fun x => phi (x,t)) ⊆ U)
    (hdelta : 0 < delta) {theta : ℝ → ℝ}
    (htheta : ContDiff ℝ (⊤ : ℕ∞) theta) (hctheta : HasCompactSupport theta)
    (hstheta : tsupport theta ⊆ Ioo a b) (htheta0 : ∀ t, 0 ≤ theta t) :
    ContDiff ℝ 1 (fun y : PParabolic.Space n × ℝ => theta y.2 *
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta (phi y) ^ p.val) ∧
    HasCompactSupport (fun y : PParabolic.Space n × ℝ => theta y.2 *
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta (phi y) ^ p.val) ∧
    tsupport (fun y : PParabolic.Space n × ℝ => theta y.2 *
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta (phi y) ^ p.val) ⊆ PParabolic.spaceTimeCylinder U a b ∧
    ∀ y : PParabolic.Space n × ℝ, 0 ≤ theta y.2 * PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta (phi y) ^ p.val := by
  have hcont : ContinuousOn phi (closure U ×ˢ tsupport theta) :=
    hphi.continuousOn.mono (fun y hy => ⟨mem_univ _, hstheta hy.2⟩)
  obtain ⟨K, hK, hKU, hKs⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.exists_uniform_compact_support_positiveApprox
    hU hctheta.isCompact hcont (fun t ht => hsupport t (hstheta ht)) hdelta
  let Q : PParabolic.Space n × ℝ → ℝ := fun y => theta y.2 * PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta (phi y) ^ p.val
  have hsQ : tsupport Q ⊆ K ×ˢ tsupport theta := by
    apply closure_minimal _ (hK.isClosed.prod isClosed_closure)
    intro y hy
    have htheta_ne : theta y.2 ≠ 0 := fun h => hy (by dsimp only [Q]; rw [h, zero_mul])
    have ht : y.2 ∈ tsupport theta := subset_closure htheta_ne
    have hp_ne : PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta (phi y) ≠ 0 := by
      intro h
      apply hy
      dsimp only [Q]
      rw [h, Real.zero_rpow p.pos.ne', mul_zero]
    exact ⟨hKs y.2 ht (subset_closure hp_ne), ht⟩
  have hQc : ContDiff ℝ 1 Q := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases ht : y.2 ∈ Ioo a b
    · have hsource : ContDiffAt ℝ 1 phi y :=
        (hphi.of_le (by simp)).contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, ht⟩)
      have houter : ContDiff ℝ 1 (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta) :=
        (PParabolic.Regularity.Internal.LocalEnergy.Power.positiveApprox_contDiff 0 delta).of_le (by simp)
      have hinner := houter.contDiffAt.comp y hsource
      exact ((htheta.of_le (by simp)).contDiffAt.comp y contDiffAt_snd).mul
        (hinner.rpow_const_of_le (by simpa only [Nat.cast_one] using p.one_lt.le))
    · have hnot : y.2 ∉ tsupport theta := fun h => ht (hstheta h)
      have hzero : (tsupport theta)ᶜ ∈ 𝓝 y.2 := isClosed_closure.isOpen_compl.mem_nhds hnot
      apply (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) y).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.tendsto.eventually hzero] with z hz
      dsimp only [Q]
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have hnonneg (s : ℝ) : 0 ≤ PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta s := by
    by_cases hs : 0 ≤ s
    · exact (PParabolic.Regularity.Internal.LocalEnergy.Power.positiveApprox_bounds hs).1
    · rw [PParabolic.Regularity.Internal.LocalEnergy.Power.positiveApprox_zero_of_le hdelta ((le_of_not_ge hs).trans hdelta.le)]
  refine ⟨hQc, (hK.prod hctheta.isCompact).of_isClosed_subset isClosed_closure hsQ, ?_, ?_⟩
  · intro y hy
    exact ⟨hKU (hsQ hy).1, hstheta (hsQ hy).2⟩
  · intro y
    exact mul_nonneg (htheta0 y.2) (Real.rpow_nonneg (hnonneg _) _)

end Wiener.LocalEnergy.Power
