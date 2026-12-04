/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.EssentialLowerLimit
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
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Singular.Lower


@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.essentialLower {n : ℕ} (O : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → EReal) (z : O) : EReal :=
  ⨆ (s : Set (PParabolic.Space n × ℝ)) (_ : s ∈ 𝓝 z.val),
    essInf u ((volume.restrict O).restrict s)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.essentialLower_order_and_continuous_barriers
    {n : ℕ} (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O)
    (u v : PParabolic.Space n × ℝ → EReal) (hu : Measurable u) (hv : Measurable v)
    (g : PParabolic.Space n × ℝ → ℝ) (hg : ContinuousOn g O) :
    ((u ≤ᵐ[volume.restrict O] v) → ∀ z : O, PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.essentialLower O u z ≤ PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.essentialLower O v z) ∧
    (∀ z : O, PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.essentialLower O (fun y => (g y : EReal)) z = (g z : EReal)) ∧
    ((∀ z : O, u z = PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.essentialLower O u z) →
      (((fun y => (g y : EReal)) ≤ᵐ[volume.restrict O] u) →
        ∀ z : O, (g z : EReal) ≤ u z) ∧
      ((u ≤ᵐ[volume.restrict O] (fun y => (g y : EReal))) →
        ∀ z : O, u z ≤ (g z : EReal))) := by
  have _hu := hu
  have _hv := hv
  have hmono (a c : PParabolic.Space n × ℝ → EReal) (hac : a ≤ᵐ[volume.restrict O] c)
      (z : O) : PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.essentialLower O a z ≤ PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.essentialLower O c z := by
    exact iSup_mono fun s => iSup_mono fun _ => essInf_mono_ae (ae_restrict_of_ae hac)
  have hfix (z : O) : PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.essentialLower O (fun y => (g y : EReal)) z = (g z : EReal) :=
    PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt O hO g z
      ((hg z z.property).continuousAt (hO.mem_nhds z.property))
  refine ⟨fun h z => hmono u v h z, hfix, ?_⟩
  intro hu'
  constructor
  · intro h z
    rw [hu' z, ← hfix z]
    exact hmono _ _ h z
  · intro h z
    rw [hu' z, ← hfix z]
    exact hmono _ _ h z

end Wiener.LocalEnergy.Singular.Lower

