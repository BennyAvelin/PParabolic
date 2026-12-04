/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.Analysis.Euclidean
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity

public section
open Set Filter
open scoped Topology ContDiff
namespace Wiener.Resolutivity

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.compact_cutoff {n : ℕ} {K Θ : Set (PParabolic.Space n × ℝ)}
    (hK : IsCompact K) (hΘ : IsOpen Θ) (hKΘ : K ⊆ Θ) :
    ∃ η : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Θ ∧ (∀ z, η z ∈ Icc 0 1) ∧ (∀ᶠ z in 𝓝ˢ K, η z = 1) :=
  PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hΘ hKΘ
end Wiener.Resolutivity
