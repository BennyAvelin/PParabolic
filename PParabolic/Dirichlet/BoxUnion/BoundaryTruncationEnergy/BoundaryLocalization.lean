/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.OpenDomain
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


public section
open Set
namespace Wiener.Resolutivity.Dirichlet

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.boundary_order_compact_localization {n : ℕ}
    {D : Set (PParabolic.Space n)} {a b k : ℝ}
    (F : PParabolic.Space n × ℝ → ℝ) (Q K : Set (PParabolic.Space n × ℝ))
    (hQ : IsOpen Q) (hK : IsCompact K) (hKQ : K ⊆ Q)
    (hQtime : Q ⊆ univ ×ˢ Ioo a b)
    (horder : ∀ z ∈ Q, z.1 ∈ frontier D → F z ≤ k) :
    ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ IsCompact (closure V) ∧
      K ⊆ V ∧ closure V ⊆ Q ∩ (univ ×ˢ Ioo a b) ∧
      (∀ z ∈ Q, z.1 ∈ frontier D → z.2 ∈ Icc a b → F z ≤ k) := by
  obtain ⟨V,hV,hKV,hVQ,hVc⟩ := exists_open_between_and_isCompact_closure hK hQ hKQ
  refine ⟨V,hV,hVc,hKV,?_,?_⟩
  · intro z hz
    exact ⟨hVQ hz,hQtime (hVQ hz)⟩
  · intro z hz hfront _ht
    exact horder z hz hfront

end Wiener.Resolutivity.Dirichlet
end
