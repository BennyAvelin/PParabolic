/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Singular.Lower.CanonicalOrder
public import PParabolic.Supersolutions.LocalRestriction
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Singular.Lower

 theorem _root_.PParabolic.Supersolutions.LocalEnergy.Singular.Lower.continuous_on_open_le_essLiminf {n : ℕ}
    (U O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O) (hOU : O ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (F : C(O, ℝ))
    (h : ∀ᵐ y ∂volume.restrict O, ∀ hy : y ∈ O, F ⟨y, hy⟩ ≤ u y) :
    ∀ (z : O), (F z : EReal) ≤ PParabolic.essLiminf U u ⟨z, hOU z.property⟩ := by
  classical
  let g : PParabolic.Space n × ℝ → ℝ := fun y => if hy : y ∈ O then F ⟨y, hy⟩ else 0
  have hg : ContinuousOn g O := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (fun z : O => g z) = F := by
      funext z
      simp [g, z.property]
    change Continuous (fun z : O => g z)
    rw [he]
    exact F.continuous
  have ha : g ≤ᵐ[volume.restrict O] u := by
    filter_upwards [h, ae_restrict_mem hO.measurableSet] with y hy hyO
    simpa [g, hyO] using hy hyO
  intro z
  have hfix : PParabolic.essLiminf O g z = (g z : EReal) :=
    PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt O hO g z
      ((hg z z.property).continuousAt (hO.mem_nhds z.property))
  have hle := PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_mono_ae O ha z
  rw [hfix] at hle
  rw [← (PParabolic.Supersolutions.Comparison.essLiminf_restrict_open U O hO hOU u z z.property
    (hOU z.property)).1]
  simpa [g, z.property] using hle
end Wiener.LocalEnergy.Singular.Lower
