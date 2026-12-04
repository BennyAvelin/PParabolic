/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron
public import PParabolic.Capacity.IntrinsicCapacity
import PParabolic.Examples.Tubes.Domains
import PParabolic.Examples.Tubes.Regularity
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.PotentialTheory Wiener.Sufficiency Wiener.Selection Filter
open scoped Topology

/-- For `2<p<n`, a bounded tube with positive continuous radius
`ζ(t) = o((-t)^{1/p})` as `t ↑ 0` is regular at the origin. -/
theorem _root_.PParabolic.Examples.Internal.Legacy.Examples.small_tube_regular_degenerate {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (ζ : ℝ → ℝ)
    (hζpos : ∀ t ∈ Set.Ioo (-1 : ℝ) 0, 0 < ζ t) (hζc : ContinuousOn ζ (Set.Ioo (-1) 0))
    (hζo : Tendsto (fun t => ζ t / (-t) ^ (1 / p.val)) (𝓝[<] 0) (𝓝 0))
    (hb : Bornology.IsBounded {z : PParabolic.Space n × ℝ | PParabolic.spatialLength z.1 < ζ z.2 ∧ -1 < z.2 ∧ z.2 < 0}) :
    let Θ : Set (PParabolic.Space n × ℝ) := {z | PParabolic.spatialLength z.1 < ζ z.2 ∧ -1 < z.2 ∧ z.2 < 0}
    IsOpen Θ ∧ (0 : PParabolic.Space n × ℝ) ∈ frontier Θ ∧
      ∀ z : frontier Θ, (z : PParabolic.Space n × ℝ) = 0 → PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ z := by
  dsimp only
  let Θ : Set (PParabolic.Space n × ℝ) := {z | PParabolic.spatialLength z.1 < ζ z.2 ∧ -1 < z.2 ∧ z.2 < 0}
  obtain ⟨hopen, hbounded, hzero⟩ :=
    PParabolic.Examples.Internal.Examples.small_tube_bounded_open_boundary hn p ζ hζpos hζc hζo hb
  have hregular := PParabolic.Examples.Internal.Examples.small_tube_regular_application hn p hp hpn ζ
    hζpos hζc hζo hb
  refine ⟨hopen, hzero, ?_⟩
  intro z hz
  have hz' : z = ⟨0, hzero⟩ := by
    apply Subtype.ext
    exact hz
  rw [hz']
  exact hregular

end Wiener.Examples
