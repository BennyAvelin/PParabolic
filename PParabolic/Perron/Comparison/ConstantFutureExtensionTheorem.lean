/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.Comparison.ConstantFutureExtensionParentComposition
public import PParabolic.Perron.Perron
public import PParabolic.Obstacle.Reduction.BoundedReduction
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
namespace Wiener.Comparison
open Set Filter Wiener Wiener.PotentialTheory
open scoped Topology

/-- Constant future extension and its lower Perron class membership. -/
theorem _root_.PParabolic.Perron.Internal.Comparison.constant_future_extension_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbounded : Bornology.IsBounded Θ)
    (v : PParabolic.Space n × ℝ → EReal) (m M : ℝ)
    (hv : PParabolic.IsSubparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) v)
    (hb : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, (m : EReal) ≤ v z ∧ v z ≤ (M : EReal)) :
    PParabolic.IsSubparabolic p Θ (PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m) ∧
    ∀ (g : PParabolic.Space n × ℝ → ℝ) (hg : ContinuousOn g (closure Θ)),
      (∀ z ∈ closure Θ, m ≤ g z) →
      v ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ)
        ⟨fun ζ => g ζ.1,
          (hg.mono (frontier_subset_closure.trans
            (closure_mono (show PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ ⊆ Θ from inter_subset_left)))).domRestrict⟩ →
      PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ
        ⟨fun ζ => g ζ.1, (hg.mono frontier_subset_closure).domRestrict⟩ := by
  have hparent := PParabolic.Dirichlet.Internal.Comparison.constant_future_extension_parent_source hn p hp Θ hΘ hbounded v m M hv hb
  have hprops := PParabolic.Supersolutions.Internal.Comparison.constant_future_extension_joining_and_boundary p Θ hΘ hbounded v m M hv hb
  refine ⟨hparent.1, ?_⟩
  intro g hg hm hclass
  have hpastbd : ∀ ξ ∈ frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ),
      Filter.limsup v (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ) ≤ (g ξ : EReal) := by
    intro ξ hξ
    exact hclass.2.2 ⟨ξ, hξ⟩
  change PParabolic.IsSubparabolic p Θ (PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m) ∧
    (∃ c : ℝ, ∀ z ∈ Θ, PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z ≤ (c : EReal)) ∧
    ∀ ζ : frontier Θ,
      Filter.limsup (PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m) (𝓝[Θ] (ζ : PParabolic.Space n × ℝ)) ≤
        (g ζ.1 : EReal)
  refine ⟨hparent.1, ⟨max m M, fun z hz => (hprops.2.2.2.1 z hz).2⟩, ?_⟩
  intro ζ
  exact hprops.2.2.2.2 g hg hm hpastbd ζ.1 ζ.2

end Wiener.Comparison
