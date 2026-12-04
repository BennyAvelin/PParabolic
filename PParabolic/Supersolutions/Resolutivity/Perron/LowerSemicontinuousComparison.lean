/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.PerronLegacy.DiscrepancyCutoff
public import PParabolic.Supersolutions.Resolutivity.Perron.DiscrepancyDistribution
public import PParabolic.Supersolutions.Resolutivity.Perron.DiscrepancyTimeLimit
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron

public section
noncomputable section

namespace Wiener.Resolutivity.Perron

open Set MeasureTheory Wiener LocalEnergy.Weak
open scoped Topology ENNReal

/-- Assuming `hu` makes `u` a weak supersolution, `hw` and `hAE` make `w` a
lower-semicontinuous representative of `u`, `hCU` places the closed cylinder
inside `U`, `hvC` and `hv` make `v` a continuous weak subsolution there, and
`hbd` orders `v` below `w` on the parabolic boundary, `v ≤ u` almost everywhere
in the cylinder. This holds for `n ≥ 1` and `1 < p < ∞`. -/
theorem _root_.PParabolic.Supersolutions.Internal.Resolutivity.Perron.d71_lower_semicontinuous_representative_comparison {n : ℕ}
    (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u) (w : PParabolic.Space n × ℝ → EReal)
    (hw : LowerSemicontinuousOn w U)
    (hAE : ∀ᵐ y ∂volume.restrict U, w y = (u y : EReal))
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (hab : a < b) (hCU : closure D ×ˢ Icc a b ⊆ U)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) v)
    (hbd : ∀ y ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      (v y : EReal) ≤ w y) :
    ∀ᵐ y ∂volume.restrict (PParabolic.spaceTimeCylinder D a b), v y ≤ u y := by
  exact (PParabolic.Supersolutions.Internal.Resolutivity.Perron.perron_discrepancy_time_limit p U hU u hu w hw hAE D hD hDb
    a b hab hCU v hvC hv hbd).2

end Wiener.Resolutivity.Perron

end
