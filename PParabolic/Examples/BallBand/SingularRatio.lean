/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.BallBand.MassConstant
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples

/-- The positive admissibility ratio associated with the mass constant and a
fixed intrinsic threshold.
-/
@[expose] noncomputable def _root_.PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma {n : ℕ} (p sigma C_star : ℝ)
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n)
    (hσ : 0 < sigma) (hσ1 : sigma < 1) (_hC : 0 < C_star) : ℝ :=
  min (1 / 2) ((PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma p sigma hn hp hnp hσ hσ1 / C_star) ^
    (1 / (p - 1)))

/-- The ratio has the source formula, is positive, and is at most one half.
All dependence is through `n`, `p`, `sigma`, and `C_star`.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio {n : ℕ} (p sigma C_star : ℝ)
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n)
    (hσ : 0 < sigma) (hσ1 : sigma < 1) (hC : 0 < C_star) :
    PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p sigma C_star hn hp hnp hσ hσ1 hC =
      min (1 / 2) ((PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma p sigma hn hp hnp hσ hσ1 / C_star) ^
        (1 / (p - 1))) ∧
    0 < PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p sigma C_star hn hp hnp hσ hσ1 hC ∧
    PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p sigma C_star hn hp hnp hσ hσ1 hC ≤ 1 / 2 := by
  have hc : 0 < PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma p sigma hn hp hnp hσ hσ1 :=
    (PParabolic.Examples.Internal.Examples.g_ball_band_mass_constant p sigma hn hp hnp hσ hσ1).2.1
  have hratio : 0 < PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma p sigma hn hp hnp hσ hσ1 / C_star :=
    div_pos hc hC
  have hpow : 0 <
      (PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma p sigma hn hp hnp hσ hσ1 / C_star) ^ (1 / (p - 1)) :=
    Real.rpow_pos_of_pos hratio _
  refine ⟨rfl, ?_, ?_⟩
  · exact lt_min (by norm_num) hpow
  · exact min_le_left _ _


end Wiener.Examples
