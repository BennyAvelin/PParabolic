/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.BoxContact
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set Wiener
open scoped Topology
namespace Wiener.Necessity

theorem _root_.PParabolic.Capacity.Internal.Necessity.boxContact_preTop_contact_reuse {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s T amp : ℝ) (hR : 0 < R) (hbs : b < s) (hsT : s < T)
    (hamp : 0 < amp) (lo hi : PParabolic.Space n)
    (hCInterior : (interior (Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i)))).Nonempty)
    (hCball : Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ⊆
      PParabolic.euclideanBall (n := n) R) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i => Set.Icc (lo i) (hi i))
    let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
    ∀ z ∈ C ×ˢ Set.Ioo s T,
      PParabolic.balayage p R b ψ z = (amp : EReal) := by
  exact PParabolic.Capacity.Internal.Necessity.box_contact_preTop_contact_from_source_data hn p hp R b s T amp
    hR hbs hsT hamp lo hi hCInterior hCball

end Wiener.Necessity
