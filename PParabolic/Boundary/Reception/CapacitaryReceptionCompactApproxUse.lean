/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Capacity.BoundedReductionEnvelope
public import PParabolic.Obstacle.Reduction.BoundedReduction
namespace Wiener
end Wiener
namespace Wiener.Reception
end Wiener.Reception

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Reception

theorem _root_.PParabolic.Boundary.Internal.Reception.compact_indicator_raw_reduction_eq_balayage_ae_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (a : ℝ) (ha : 0 ≤ a)
    (K : Set (PParabolic.Space n × ℝ)) :
    (fun z => PParabolic.Supersolutions.Comparison.pointwiseReduction p U
      (K.indicator (fun _ => a)) z) =ᵐ[volume.restrict U]
      PParabolic.boundedBalayage p U (K.indicator (fun _ => a)) a := by
  classical
  let ψK : PParabolic.Space n × ℝ → ℝ := K.indicator (fun _ => a)
  have hψK (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : 0 ≤ ψK z ∧ ψK z ≤ a := by
    by_cases hzK : z ∈ K <;> simp [ψK, hzK, ha]
  have hEnvelope :=
    PParabolic.Capacity.Internal.Legacy.Comparison.bounded_reduction_envelope_source hn p hp U hU a ha ψK hψK
  have hReduction := PParabolic.Obstacle.Internal.Comparison.bounded_reduction_source p U hU a ha ψK hψK
  filter_upwards [hEnvelope.2.1, ae_restrict_mem hU.measurableSet] with z hBal hz
  change PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψK z =
    PParabolic.boundedBalayage p U ψK a z
  calc
    PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψK z =
        PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψK a z :=
      (hReduction.2.2.1 z hz).symm
    _ = PParabolic.boundedBalayage p U ψK a z := hBal.symm

end Wiener.Reception
end
