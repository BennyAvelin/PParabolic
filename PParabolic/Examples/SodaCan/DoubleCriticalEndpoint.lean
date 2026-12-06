/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Examples.SodaCan.StrictSingularEndpoint
public import PParabolic.Examples.SodaCan.Irregularity
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Double-critical scalar calculus and estimates for arXiv:2610.06497v1.

The following proof blocks are adapted declaration by declaration from
Soda-can commit `e0a0e55b3934b70929110985784dc407477af8d3`:
* `formal/SodaCan/Singular/DoubleCriticalCalculus.lean`: `L`, `s`, `f`,
  `g`, `linear`, `s_derivative`, `f_derivative`, `f_second`, `g_derivative`,
  `g_second`, `critical_cancellation`, `f_smooth`, `g_smooth`, `linear_product`.
* `formal/SodaCan/Singular/DoubleCriticalEstimates.lean`: `U`, `T`, `V`,
  `M`, `epsilon`, `exp_power_uniform`, `quadratic_exp_bound`, `V_bounds`,
  `U_bounds`, `positive_bracket`, `V_uniform_top`.
* `formal/SodaCan/Singular/DoubleCriticalCoefficients.lean`: `B`,
  `f_second_bounds`, `f_linear_bound`, `g_derivative_bound`,
  `product_error_bound`.
* `formal/SodaCan/Singular/DoubleCriticalProfile.lean`: `W`, `W_bounds`,
  `U_y_derivative`, `V_y_derivative`, `W_time`, `sqrt_log_derivative`,
  `V_rho_derivative`, `W_derivative`.
* `formal/SodaCan/Singular/DoubleCriticalFirstBounds.lean`: `ct`, `cr`,
  `slope_bounds`, `first_derivative_bounds`, `Rd`, `Rd_bounds`,
  `W_derivative_signs`.
* `formal/SodaCan/Singular/DoubleCriticalSpatial.lean`: `linear_congr`,
  `linear_add`, `linear_mul`, `f_shifts`, `critical_expansion`, `lower`,
  `upper`, `lower_smooth`, `product_smooth`, `upper_smooth`, `W_linear`,
  `error`, `totalError`, `Ce`, `upper_linear`, `totalError_bound`, `J`,
  `Jnext`, `lower_derivative`, `J_derivative`, `lower_second`, `J_bounds`,
  `Cu`, `lower_linear_bound`, `Cf`, `upper_linear_bound`, `Cs`,
  `spatial_bound`.
* `formal/SodaCan/Singular/DoubleCriticalRatios.lean`: `quotient`,
  `quotient_le`, `quotient_lower`, `quotient_base`,
  `quotient_base_le_lower`, `quotient_critical`, `V_power`, `Wfactor_one`,
  `lower_log_bound`, `critical_log_bound`, `U_square`, `base_small_bound`,
  `base_large_bound`, `lower_power_bound`.
* `formal/SodaCan/Singular/DoubleCriticalDecay.lean`: `majorant`,
  `majorant_logarithmic`, `majorant_tendsto`, `majorant_uniform`.
* `formal/SodaCan/Singular/DoubleCriticalRegions.lean`:
  `logarithmic_region`, `region_constant`, `lower_regions`, `base_regions`,
  `majorant_factored`, `three_region_bound`.
* `formal/SodaCan/Singular/DoubleCriticalResidual.lean`: `K`,
  `critical_term`, `W_ratio_bound`.
* `formal/SodaCan/Singular/DoubleCriticalBoundary.lean`: the actual profile,
  its closed-domain extension, radial slice calculus, and endpoint barrier
  family, adapted here to the native profile, local radial factorization,
  and SC2 cap/paste interfaces.

The scalar arguments follow the cited source blocks at v1:1624–2481. Shared
logarithmic-coordinate calculus and the residual-amplification identity are
consumed from the landed SC4 module. The barrier family uses SC2's native
constant-minimum paste and height interfaces.


**Complete declaration-level donor map (pinned commit `e0a0e55b3934b70929110985784dc407477af8d3`).** The source sweep enumerated all 135 named declaration commands in `PParabolic/Examples/SodaCan/DoubleCriticalEndpoint.lean`. It records same-name body matches and near-identical bodies after comments and whitespace are removed, plus same-name native adaptations. Each entry gives donor path and line, donor declaration, and receiving declaration and line. The new `quotient_lower_common` implements v1 `eq:lower-contribution` by instantiating `quotient_le` with `X = Z = u + v`; `quotient_lower` consumes it in both denominator branches.
- `formal/SodaCan/PowerProfile.lean`: `14 power_derivative_quotient → power_derivative_quotient` (recv. `90`)
- `formal/SodaCan/Singular/DoubleCriticalBoundary.lean`: `12 profile → profile` (recv. `1550`); `16 V_zero → V_zero` (recv. `1555`); `20 V_continuousWithinAt → V_continuousWithinAt` (recv. `1560`); `47 W_bounds_closed → W_bounds_closed` (recv. `1593`); `89 profile_zero → profile_zero` (recv. `1681`)
- `formal/SodaCan/Singular/DoubleCriticalCalculus.lean`: `11 L → L` (recv. `111`); `13 s → s` (recv. `113`); `15 f → f` (recv. `115`); `17 g → g` (recv. `117`); `19 linear → linear` (recv. `119`); `23 s_derivative → s_derivative` (recv. `123`); `29 f_derivative → f_derivative` (recv. `129`); `38 f_second → f_second` (recv. `138`); `56 g_derivative → g_derivative` (recv. `156`); `66 g_second → g_second` (recv. `166`); `82 critical_cancellation → critical_cancellation` (recv. `182`); `92 f_smooth → f_smooth` (recv. `192`); `97 g_smooth → g_smooth` (recv. `197`); `104 linear_product → linear_product` (recv. `204`)
- `formal/SodaCan/Singular/DoubleCriticalCoefficients.lean`: `8 B → B` (recv. `362`); `11 f_second_bounds → f_second_bounds` (recv. `365`); `33 f_linear_bound → f_linear_bound` (recv. `387`); `51 g_derivative_bound → g_derivative_bound` (recv. `405`); `67 product_error_bound → product_error_bound` (recv. `421`)
- `formal/SodaCan/Singular/DoubleCriticalDecay.lean`: `10 majorant → majorant` (recv. `1288`); `16 majorant_logarithmic → majorant_logarithmic` (recv. `1294`); `36 majorant_tendsto → majorant_tendsto` (recv. `1314`); `59 majorant_uniform → majorant_uniform` (recv. `1337`)
- `formal/SodaCan/Singular/DoubleCriticalEstimates.lean`: `11 U → U` (recv. `229`); `13 T → T` (recv. `231`); `15 V → V` (recv. `233`); `17 M → M` (recv. `235`); `19 epsilon → epsilon` (recv. `237`); `22 exp_power_uniform → exp_power_uniform` (recv. `240`); `29 quadratic_exp_bound → quadratic_exp_bound` (recv. `247`); `43 V_bounds → V_bounds` (recv. `261`); `77 U_bounds → U_bounds` (recv. `295`); `87 positive_bracket → positive_bracket` (recv. `305`); `104 V_uniform_top → V_uniform_top` (recv. `322`)
- `formal/SodaCan/Singular/DoubleCriticalFirstBounds.lean`: `8 ct → ct` (recv. `556`); `10 cr → cr` (recv. `558`); `13 slope_bounds → slope_bounds` (recv. `561`); `47 first_derivative_bounds → first_derivative_bounds` (recv. `595`); `104 Rd → Rd` (recv. `652`); `108 Rd_bounds → Rd_bounds` (recv. `656`); `122 W_derivative_signs → W_derivative_signs` (recv. `670`)
- `formal/SodaCan/Singular/DoubleCriticalProfile.lean`: `8 W → W` (recv. `452`); `12 W_bounds → W_bounds` (recv. `456`); `23 U_y_derivative → U_y_derivative` (recv. `467`); `30 V_y_derivative → V_y_derivative` (recv. `474`); `43 W_time → W_time` (recv. `487`); `57 sqrt_log_derivative → sqrt_log_derivative` (recv. `501`); `65 V_rho_derivative → V_rho_derivative` (recv. `509`); `90 W_derivative → W_derivative` (recv. `534`)
- `formal/SodaCan/Singular/DoubleCriticalRatios.lean`: `10 quotient → quotient` (recv. `1055`); `13 quotient_le → quotient_le` (recv. `1058`); `21 quotient_lower → quotient_lower` (recv. `1077`) [adapted]; `35 quotient_base → quotient_base` (recv. `1114`); `44 quotient_base_le_lower → quotient_base_le_lower` (recv. `1123`); `49 quotient_critical → quotient_critical` (recv. `1128`); `57 V_power → V_power` (recv. `1136`); `67 Wfactor_one → Wfactor_one` (recv. `1146`); `74 lower_log_bound → lower_log_bound` (recv. `1153`); `92 critical_log_bound → critical_log_bound` (recv. `1171`); `116 U_square → U_square` (recv. `1195`); `125 base_small_bound → base_small_bound` (recv. `1204`); `149 base_large_bound → base_large_bound` (recv. `1228`); `170 lower_power_bound → lower_power_bound` (recv. `1249`)
- `formal/SodaCan/Singular/DoubleCriticalRegions.lean`: `8 logarithmic_region → logarithmic_region` (recv. `1352`); `33 region_constant → region_constant` (recv. `1377`); `42 lower_regions → lower_regions` (recv. `1386`); `69 base_regions → base_regions` (recv. `1413`); `83 majorant_factored → majorant_factored` (recv. `1427`); `101 three_region_bound → three_region_bound` (recv. `1445`)
- `formal/SodaCan/Singular/DoubleCriticalResidual.lean`: `8 K → K` (recv. `1465`); `11 critical_term → critical_term` (recv. `1468`); `19 W_ratio_bound → W_ratio_bound` (recv. `1476`)
- `formal/SodaCan/Singular/DoubleCriticalSpatial.lean`: `10 linear_congr → linear_congr` (recv. `691`); `15 linear_add → linear_add` (recv. `696`); `31 linear_mul → linear_mul` (recv. `712`); `37 f_shifts → f_shifts` (recv. `718`); `49 critical_expansion → critical_expansion` (recv. `730`); `63 lower → lower` (recv. `744`); `65 upper → upper` (recv. `746`); `69 lower_smooth → lower_smooth` (recv. `750`); `75 product_smooth → product_smooth` (recv. `756`); `81 upper_smooth → upper_smooth` (recv. `762`); `89 W_linear → W_linear` (recv. `770`); `109 error → error` (recv. `790`); `114 totalError → totalError` (recv. `795`); `118 Ce → Ce` (recv. `799`); `124 upper_linear → upper_linear` (recv. `805`); `158 totalError_bound → totalError_bound` (recv. `839`); `190 J → J` (recv. `871`); `192 Jnext → Jnext` (recv. `873`); `195 lower_derivative → lower_derivative` (recv. `876`); `203 J_derivative → J_derivative` (recv. `884`); `219 lower_second → lower_second` (recv. `900`); `230 J_bounds → J_bounds` (recv. `911`); `253 Cu → Cu` (recv. `934`); `256 lower_linear_bound → lower_linear_bound` (recv. `937`); `284 Cf → Cf` (recv. `965`); `287 upper_linear_bound → upper_linear_bound` (recv. `968`); `320 Cs → Cs` (recv. `1001`); `324 spatial_bound → spatial_bound` (recv. `1005`)
- `formal/SodaCan/Singular/Parameters.lean`: `11 critical_bounds → critical_bounds` (recv. `96`)
- `formal/SodaCan/Singular/Strict.lean`: `35 log_radius_cutoff → log_radius_cutoff` (recv. `1685`)
- Same-name lookalike excluded after body comparison: donor `formal/SodaCan/Singular/Strict.lean:177` `profile_continuous_nonzero`; the receiving declaration has a different statement and proof and is not copied.
- Inlined/renamed donor step: `formal/SodaCan/Singular/DoubleCriticalBoundary.lean:80` `W_smooth` → `W_contDiffAt_two` (recv. `1861`).
-/

@[expose] public section

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PParabolic.Examples.SodaCan.DoubleCriticalEndpoint
open PParabolic.Examples.SodaCan.StrictSingularEndpoint

private theorem power_derivative_quotient (a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => s ^ a) (a * r ^ a / r) r := by
  convert! Real.hasDerivAt_rpow_const (Or.inl hr.ne') using 1
  rw [Real.rpow_sub hr, Real.rpow_one]
  ring

private theorem critical_bounds {n : ℕ} (hn : 2 ≤ n) :
    1 < critical n ∧ critical n < 2 ∧
    (2 - critical n) * (((n : ℝ) + 1) / 2) = 1 ∧
    (n : ℝ) - critical n = critical n * (critical n - 1) * (((n : ℝ) + 1) / 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : (0 : ℝ) < n + 1 := by positivity
  unfold critical PParabolic.Perron.SodaCan.criticalExponent
  refine ⟨(lt_div_iff₀ hden).mpr (by linarith),
    (div_lt_iff₀ hden).mpr (by linarith), ?_, ?_⟩ <;> field_simp <;> ring


/-! Adapted scalar block from DoubleCriticalCalculus.lean. -/
/-! Actual derivatives and critical cancellation in the double-critical profile. -/

/-- The logarithm of logarithmic radius. -/
noncomputable def L (ρ : ℝ) : ℝ := Real.log ρ
/-- The time logarithm used by the critical correction. -/
noncomputable def s (p ρ t : ℝ) : ℝ := 1 - Real.log (Y p ρ t)
/-- A slowly varying coefficient. -/
noncomputable def f (κ ρ : ℝ) : ℝ := L ρ ^ (-κ)
/-- A time-logarithmic mode. -/
noncomputable def g (p β k ρ t : ℝ) : ℝ := Y p ρ t ^ β * s p ρ t ^ k
/-- The linear radial operator in logarithmic coordinates. -/
noncomputable def linear (N p : ℝ) (u : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (p - 1) * deriv (deriv u) ρ - (N - p) * deriv u ρ

/-- First derivative of the time logarithm. -/
theorem s_derivative (p : ℝ) {ρ t : ℝ} (ht : 0 < -t) :
    HasDerivAt (fun q => s p q t) (-p) ρ := by
  convert! ((Y_derivative p ρ t).log (Y_pos p ρ ht).ne').const_sub 1 using 1
  field_simp [(Y_pos p ρ ht).ne']

/-- The coefficient derivative is the negative of its weighted radial derivative. -/
theorem f_derivative (κ : ℝ) {ρ : ℝ} (hρ : 1 < ρ) :
    HasDerivAt (f κ) (-κ * f κ ρ / (ρ * L ρ)) ρ := by
  have hL := Real.log_pos hρ
  have hr : 0 < ρ := zero_lt_one.trans hρ
  convert! (power_derivative_quotient (-κ) hL).comp ρ (Real.hasDerivAt_log hr.ne') using 1
  dsimp [f, L]
  ring

/-- Actual second derivative of every slowly varying coefficient. -/
theorem f_second (κ : ℝ) {ρ : ℝ} (hρ : 1 < ρ) :
    deriv (deriv (f κ)) ρ = κ * f κ ρ / (ρ ^ 2 * L ρ) * (1 + (κ + 1) / L ρ) := by
  have hr : 0 < ρ := zero_lt_one.trans hρ
  have hL : 0 < L ρ := Real.log_pos hρ
  have he : deriv (f κ) =ᶠ[𝓝 ρ] (fun q => -κ * f κ q / (q * L q)) := by
    filter_upwards [eventually_gt_nhds hρ] with q hq
    exact (f_derivative κ hq).deriv
  have hd := ((f_derivative κ hρ).const_mul (-κ)).div
    ((hasDerivAt_id ρ).mul (Real.hasDerivAt_log hr.ne')) (mul_pos hr hL).ne'
  change HasDerivAt (fun q => -κ * f κ q / (q * L q)) _ ρ at hd
  rw [he.deriv_eq, hd.deriv]
  simp only [Pi.mul_apply, id_eq]
  change _ = κ * f κ ρ / (ρ ^ 2 * Real.log ρ) * (1 + (κ + 1) / Real.log ρ)
  dsimp only [L]
  field_simp [(Real.log_pos hρ).ne']
  ring

/-- The logarithmic mode is differentiable with an explicit logarithmic slope. -/
theorem g_derivative (p β k : ℝ) {ρ t : ℝ} (ht : 0 < -t) (hs : 0 < s p ρ t) :
    HasDerivAt (fun q => g p β k q t) (p * g p β k ρ t * (β - k / s p ρ t)) ρ := by
  have hy := (power_derivative_quotient β (Y_pos p ρ ht)).comp ρ (Y_derivative p ρ t)
  have hlog := (power_derivative_quotient k hs).comp ρ (s_derivative p ht)
  convert! hy.mul hlog using 1
  dsimp [g]
  field_simp [(Y_pos p ρ ht).ne']
  ring

/-- The second logarithmic derivative includes the derivative of the logarithmic slope. -/
theorem g_second (p β k : ℝ) {ρ t : ℝ} (ht : 0 < -t) (hs : 0 < s p ρ t) :
    deriv (deriv (fun q => g p β k q t)) ρ =
      p ^ 2 * g p β k ρ t * ((β - k / s p ρ t) ^ 2 - k / (s p ρ t) ^ 2) := by
  have hsc : ContinuousAt (fun q => s p q t) ρ := (s_derivative p ht).continuousAt
  have he : deriv (fun q => g p β k q t) =ᶠ[𝓝 ρ]
      (fun q => p * g p β k q t * (β - k / s p q t)) := by
    filter_upwards [hsc (eventually_gt_nhds hs)] with q hq
    exact (g_derivative p β k ht hq).deriv
  have hslope := ((hasDerivAt_const ρ k).div (s_derivative p ht) hs.ne').const_sub β
  have hd := ((g_derivative p β k ht hs).const_mul p).mul hslope
  change HasDerivAt (fun q => p * g p β k q t * (β - k / s p q t)) _ ρ at hd
  rw [he.deriv_eq, hd.deriv]
  simp only [Pi.div_apply]
  ring

/-- The critical relation cancels the constant term, for all three logarithmic modes. -/
theorem critical_cancellation {N p β : ℝ} (hcrit : N - p = p * (p - 1) * β)
    (k : ℝ) {ρ t : ℝ} (ht : 0 < -t) (hs : 0 < s p ρ t) :
    linear N p (fun q => g p β k q t) ρ =
      p ^ 2 * (p - 1) * g p β k ρ t *
        (k * (k - 1) / (s p ρ t) ^ 2 - β * k / s p ρ t) := by
  rw [linear, g_second p β k ht hs, (g_derivative p β k ht hs).deriv, hcrit]
  field_simp
  ring

/-- Smooth coefficients for positive double-logarithmic radius. -/
theorem f_smooth (κ : ℝ) {ρ : ℝ} (hρ : 1 < ρ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (f κ) ρ :=
  (Real.contDiffAt_log.mpr (zero_lt_one.trans hρ).ne').rpow_const_of_ne (Real.log_pos hρ).ne'

/-- Smoothness of each time-logarithmic mode in the interior. -/
theorem g_smooth (p β k t : ℝ) {ρ : ℝ} (ht : 0 < -t) (hs : 0 < s p ρ t) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q => g p β k q t) ρ := by
  have hy : ContDiffAt ℝ (⊤ : ℕ∞) (fun q => Y p q t) ρ := by unfold Y; fun_prop
  exact (hy.rpow_const_of_ne (Y_pos p ρ ht).ne').mul
    ((contDiffAt_const.sub (hy.log (Y_pos p ρ ht).ne')).rpow_const_of_ne hs.ne')

/-- The full product rule, including the factor two in the cross term. -/
theorem linear_product (N p : ℝ) {u v : ℝ → ℝ} {ρ : ℝ}
    (hu : ContDiffAt ℝ 2 u ρ) (hv : ContDiffAt ℝ 2 v ρ) :
    linear N p (fun q => u q * v q) ρ =
      u ρ * linear N p v ρ + v ρ * linear N p u ρ +
        2 * (p - 1) * deriv u ρ * deriv v ρ := by
  have hdu := (hu.differentiableAt (by norm_num)).hasDerivAt
  have hdv := (hv.differentiableAt (by norm_num)).hasDerivAt
  have hddu := ((hu.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hddv := ((hv.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have he : deriv (fun q => u q * v q) =ᶠ[𝓝 ρ] (fun q => deriv u q * v q + u q * deriv v q) := by
    filter_upwards [hu.eventually (by norm_num), hv.eventually (by norm_num)] with q hq₁ hq₂
    exact (((hq₁.differentiableAt (by norm_num)).hasDerivAt).mul
      ((hq₂.differentiableAt (by norm_num)).hasDerivAt)).deriv
  have hd := (hddu.mul hdv).add (hdu.mul hddv)
  change HasDerivAt (fun q => deriv u q * v q + u q * deriv v q) _ ρ at hd
  have hdprod := hdu.mul hdv
  change HasDerivAt (fun q => u q * v q) _ ρ at hdprod
  rw [linear, he.deriv_eq, hd.deriv, hdprod.deriv]
  dsimp [linear]
  ring

/-! Adapted scalar block from DoubleCriticalEstimates.lean. -/
/-! Uniform size and decay estimates for the double-critical correction. -/

/-- The lower correction. -/
noncomputable def U (ρ y : ℝ) : ℝ := ρ ^ (-(1 / 2 : ℝ)) * y ^ (1 / 2 : ℝ)
/-- The time-logarithmic sum in the critical correction. -/
noncomputable def T (L y : ℝ) : ℝ := Real.sqrt L + (1 - Real.log y)
/-- The critical correction including its logarithmic factor. -/
noncomputable def V (β L y : ℝ) : ℝ := y ^ β * (T L y / Real.sqrt L) ^ 2
/-- A dimension-dependent bound for the critical correction. -/
noncomputable def M (β : ℝ) : ℝ := 8 + 8 / β ^ 2
/-- The fixed coefficient makes both corrections smaller than half the base. -/
noncomputable def epsilon (β : ℝ) : ℝ := 1 / (2 * (1 + M β))

/-- Exponential decay dominates every real power, with a uniform tail. -/
theorem exp_power_uniform {c δ : ℝ} (hc : 0 < c) (k : ℝ) (hδ : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ z ≥ R, z ^ k * Real.exp (-c * z) ≤ δ := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k c hc).eventually (gt_mem_nhds hδ))
  exact ⟨max 1 R, le_max_left _ _, fun z hz => (hR z ((le_max_right _ _).trans hz)).le⟩

/-- The quadratic exponential term is uniformly bounded, including at zero. -/
theorem quadratic_exp_bound {β z : ℝ} (hβ : 0 < β) (hz : 0 ≤ z) :
    z ^ 2 * Real.exp (-β * z) ≤ 4 / β ^ 2 := by
  have hexp := Real.pow_div_factorial_le_exp (β * z) (mul_nonneg hβ.le hz) 2
  norm_num at hexp
  have hcancel : Real.exp (β * z) * Real.exp (-β * z) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hh := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-β * z)).le
  rw [hcancel] at hh
  apply (le_div_iff₀ (sq_pos_of_pos hβ)).mpr
  nlinarith only [hh]

/-- The critical correction is bounded independently of both coordinates. -/
theorem V_bounds {β L y : ℝ} (hβ : 0 < β) (hL : 1 ≤ L) (hy : 0 < y) (hy1 : y ≤ 1) :
    0 < V β L y ∧ V β L y ≤ M β := by
  let z := -Real.log y
  have hz : 0 ≤ z := neg_nonneg.mpr (Real.log_nonpos hy.le hy1)
  have hsqrt : 1 ≤ Real.sqrt L := by
    simpa using Real.sqrt_le_sqrt hL
  have hsqrt0 : 0 < Real.sqrt L := zero_lt_one.trans_le hsqrt
  have hT : T L y = Real.sqrt L + (1 + z) := by dsimp [T, z]; ring
  have hW0 : 0 < T L y / Real.sqrt L := by rw [hT]; positivity
  have hW : T L y / Real.sqrt L ≤ 2 + z := by
    apply (div_le_iff₀ hsqrt0).mpr
    rw [hT]
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hsqrt)]
  have hypow : y ^ β = Real.exp (-β * z) := by
    rw [Real.rpow_def_of_pos hy]
    congr 1
    dsimp [z]
    ring
  have he1 : Real.exp (-β * z) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hz, hβ])
  have he0 := Real.exp_pos (-β * z)
  have hquad := quadratic_exp_bound hβ hz
  have hpoly : (2 + z) ^ 2 ≤ 8 + 2 * z ^ 2 := by nlinarith [sq_nonneg (z - 2)]
  constructor
  · unfold V
    exact mul_pos (Real.rpow_pos_of_pos hy _) (sq_pos_of_pos hW0)
  · unfold V
    rw [hypow]
    have hsq := sq_le_sq₀ hW0.le (by positivity : 0 ≤ 2 + z) |>.mpr hW
    have h₁ := mul_le_mul_of_nonneg_left hsq he0.le
    have h₂ := mul_le_mul_of_nonneg_left hpoly he0.le
    dsimp [M]
    linear_combination h₁ + h₂ + 8 * he1 + 2 * hquad

/-- The lower correction is bounded by the square root of y. -/
theorem U_bounds {ρ y : ℝ} (hρ : 1 ≤ ρ) (hy : 0 < y) (hy1 : y ≤ 1) :
    0 < U ρ y ∧ U ρ y ≤ y ^ (1 / 2 : ℝ) ∧ U ρ y ≤ 1 := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have ha := Real.rpow_le_one_of_one_le_of_nonpos hρ (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have hyb := Real.rpow_le_one hy.le hy1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hb : U ρ y ≤ y ^ (1 / 2 : ℝ) := by
    simpa only [one_mul, U] using mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hy.le (1 / 2 : ℝ))
  exact ⟨by unfold U; positivity, hb, hb.trans hyb⟩

/-- The normalized profile stays between one half and one. -/
theorem positive_bracket {β ρ y : ℝ} (hβ : 0 < β) (hρ : 1 ≤ ρ)
    (hL : 1 ≤ Real.log ρ) (hy : 0 < y) (hy1 : y ≤ 1) :
    0 < epsilon β ∧ 1 / 2 ≤ 1 - epsilon β * U ρ y - epsilon β * V β (Real.log ρ) y ∧
      1 - epsilon β * U ρ y - epsilon β * V β (Real.log ρ) y ≤ 1 := by
  have hM : 0 < M β := by unfold M; positivity
  have hε : 0 < epsilon β := by unfold epsilon; positivity
  obtain ⟨hU0, _, hU⟩ := U_bounds hρ hy hy1
  obtain ⟨hV0, hV⟩ := V_bounds hβ hL hy hy1
  have hsum : epsilon β * (1 + M β) = 1 / 2 := by
    unfold epsilon
    field_simp
  have h₁ := mul_le_mul_of_nonneg_left hU hε.le
  have h₂ := mul_le_mul_of_nonneg_left hV hε.le
  exact ⟨hε, by nlinarith only [h₁, h₂, hsum],
    by nlinarith only [mul_pos hε hU0, mul_pos hε hV0]⟩

/-- A bound independent of logarithmic radius proves uniform vanishing at the top face. -/
theorem V_uniform_top {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ L ≥ 1, ∀ y, 0 < y → y ≤ η → V β L y ≤ δ := by
  have h0 : Tendsto (fun z : ℝ => Real.exp (-β * z) * (2 + z) ^ 2) atTop (𝓝 0) := by
    have hconst := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 β hβ
    have hlin := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 β hβ
    have hquad := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 β hβ
    simp only [Real.rpow_zero, one_mul] at hconst
    simp only [Real.rpow_one] at hlin
    simp only [Real.rpow_ofNat] at hquad
    convert! ((hconst.const_mul 4).add (hlin.const_mul 4)).add hquad using 1
    · ext z
      ring
    · norm_num
  obtain ⟨R, hR⟩ := eventually_atTop.mp (h0.eventually (gt_mem_nhds hδ))
  refine ⟨Real.exp (-max 0 R), Real.exp_pos _, fun L hL y hy hsmall => ?_⟩
  have hlog := (Real.log_le_iff_le_exp hy).mpr hsmall
  have hz : max 0 R ≤ -Real.log y := by linarith
  have hR' := hR (-Real.log y) ((le_max_right _ _).trans hz)
  have hz0 : 0 ≤ -Real.log y := (le_max_left _ _).trans hz
  have hsqrt : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
  have hsqrt0 : 0 < Real.sqrt L := zero_lt_one.trans_le hsqrt
  have hW0 : 0 ≤ T L y / Real.sqrt L :=
    div_nonneg (add_nonneg hsqrt0.le (by linarith)) hsqrt0.le
  have hW : T L y / Real.sqrt L ≤ 2 + -Real.log y := by
    apply (div_le_iff₀ hsqrt0).mpr
    unfold T
    nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hsqrt)]
  have hsq := (sq_le_sq₀ hW0 (by positivity : 0 ≤ 2 + -Real.log y)).mpr hW
  have he : y ^ β = Real.exp (-β * -Real.log y) := by
    rw [Real.rpow_def_of_pos hy]
    congr 1
    ring
  unfold V
  rw [he]
  exact (mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le).trans hR'.le

/-! Adapted scalar block from DoubleCriticalCoefficients.lean. -/
/-! Coefficient errors in the double-critical spatial expression. -/

/-- Uniform coefficient bound in the double-critical appendix. -/
noncomputable def B (N p κ : ℝ) : ℝ := (p - 1) * κ * (κ + 2) + (N - p) * κ

/-- The coefficient's second derivative is positive and bounded by one radial power. -/
theorem f_second_bounds {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 1 < ρ) (hL : 1 ≤ L ρ) :
    0 ≤ deriv (deriv (f κ)) ρ ∧
      deriv (deriv (f κ)) ρ ≤ κ * (κ + 2) * f κ ρ / (ρ * L ρ) := by
  have hr : 0 < ρ := zero_lt_one.trans hρ
  have hL0 : 0 < L ρ := zero_lt_one.trans_le hL
  have hf : 0 < f κ ρ := Real.rpow_pos_of_pos hL0 _
  have hratio : 1 + (κ + 1) / L ρ ≤ κ + 2 := by
    have h := div_le_self (by linarith : 0 ≤ κ + 1) hL
    linarith only [h]
  have hden : ρ * L ρ ≤ ρ ^ 2 * L ρ :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hρ] : ρ ≤ ρ ^ 2) hL0.le
  have hbase := div_le_div_of_nonneg_left (show 0 ≤ κ * f κ ρ by positivity) (mul_pos hr hL0) hden
  rw [f_second κ hρ]
  constructor
  · positivity
  · have h₁ := mul_le_mul_of_nonneg_left hratio (show 0 ≤ κ * f κ ρ / (ρ ^ 2 * L ρ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hbase (show 0 ≤ κ + 2 by linarith)
    calc
      _ ≤ κ * f κ ρ / (ρ * L ρ) * (κ + 2) := h₁.trans h₂
      _ = _ := by ring

/-- Absolute value bound on the coefficient's full linear radial expression. -/
theorem f_linear_bound {N p κ ρ : ℝ} (hp : 1 < p) (hNp : p ≤ N)
    (hκ : 0 < κ) (hρ : 1 < ρ) (hL : 1 ≤ L ρ) :
    |linear N p (f κ) ρ| ≤ B N p κ * f κ ρ / (ρ * L ρ) := by
  have hr : 0 < ρ := zero_lt_one.trans hρ
  have hL0 : 0 < L ρ := zero_lt_one.trans_le hL
  have hf : 0 < f κ ρ := Real.rpow_pos_of_pos hL0 _
  have hκf : 0 ≤ κ * f κ ρ / (ρ * L ρ) := by positivity
  obtain ⟨hdd0, hdd⟩ := f_second_bounds hκ hρ hL
  have he : linear N p (f κ) ρ = (p - 1) * deriv (deriv (f κ)) ρ +
      (N - p) * (κ * f κ ρ / (ρ * L ρ)) := by
    rw [linear, (f_derivative κ hρ).deriv]
    ring
  rw [he, abs_of_nonneg (add_nonneg (mul_nonneg (by linarith) hdd0) (mul_nonneg (sub_nonneg.mpr hNp) hκf))]
  have hh := mul_le_mul_of_nonneg_left hdd (show 0 ≤ p - 1 by linarith)
  dsimp [B]
  linear_combination hh

/-- Absolute derivative bound for a time-logarithmic mode, uniform for s≥1. -/
theorem g_derivative_bound {p β k ρ t : ℝ} (hp : 0 < p) (hβ : 0 < β) (hk : 0 ≤ k)
    (ht : 0 < -t) (hs : 1 ≤ s p ρ t) :
    |deriv (fun q => g p β k q t) ρ| ≤ p * (k + β) * g p β k ρ t := by
  have hs0 : 0 < s p ρ t := zero_lt_one.trans_le hs
  have hg : 0 < g p β k ρ t := mul_pos (Real.rpow_pos_of_pos (Y_pos p ρ ht) _) (Real.rpow_pos_of_pos hs0 _)
  have hquot : k / s p ρ t ≤ k := div_le_self hk hs
  have hquot0 : 0 ≤ k / s p ρ t := div_nonneg hk hs0.le
  have habs : |β - k / s p ρ t| ≤ β + k := by
    rw [abs_le]
    constructor <;> linarith
  rw [(g_derivative p β k ht hs0).deriv, abs_mul, abs_of_pos (mul_pos hp hg)]
  have h := mul_le_mul_of_nonneg_left habs (mul_pos hp hg).le
  nlinarith only [h]

/-- Every coefficient-derivative error in the product rule has the explicit
constant in the blueprint; no profile estimate is an extra background input. -/
theorem product_error_bound {N p κ β k ρ t : ℝ} (hp : 1 < p) (hNp : p ≤ N)
    (hκ : 0 < κ) (hβ : 0 < β) (hk : 0 ≤ k) (hρ : 1 < ρ) (hL : 1 ≤ L ρ)
    (ht : 0 < -t) (hs : 1 ≤ s p ρ t) :
    |g p β k ρ t * linear N p (f κ) ρ +
      2 * (p - 1) * deriv (f κ) ρ * deriv (fun q => g p β k q t) ρ| ≤
      (B N p κ + 2 * (p - 1) * κ * p * (k + β)) * f κ ρ * g p β k ρ t / (ρ * L ρ) := by
  have hp0 : 0 < p := by linarith
  have hr : 0 < ρ := zero_lt_one.trans hρ
  have hL0 : 0 < L ρ := zero_lt_one.trans_le hL
  have hf : 0 < f κ ρ := Real.rpow_pos_of_pos hL0 _
  have hg : 0 < g p β k ρ t := mul_pos (Real.rpow_pos_of_pos (Y_pos p ρ ht) _)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) _)
  have hf' : |deriv (f κ) ρ| = κ * f κ ρ / (ρ * L ρ) := by
    rw [(f_derivative κ hρ).deriv]
    rw [show -κ * f κ ρ / (ρ * L ρ) = -(κ * f κ ρ / (ρ * L ρ)) by ring,
      abs_neg, abs_of_pos (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_left (f_linear_bound hp hNp hκ hρ hL) hg.le
  have h₂ := mul_le_mul_of_nonneg_left (g_derivative_bound hp0 hβ hk ht hs)
    (show 0 ≤ 2 * (p - 1) * (κ * f κ ρ / (ρ * L ρ)) by positivity)
  calc
    _ ≤ |g p β k ρ t * linear N p (f κ) ρ| +
        |2 * (p - 1) * deriv (f κ) ρ * deriv (fun q => g p β k q t) ρ| := abs_add_le _ _
    _ = g p β k ρ t * |linear N p (f κ) ρ| +
        (2 * (p - 1) * (κ * f κ ρ / (ρ * L ρ))) * |deriv (fun q => g p β k q t) ρ| := by
      rw [abs_mul, abs_of_pos hg, abs_mul, abs_mul, hf', abs_of_pos (by positivity : 0 < 2 * (p - 1))]
    _ ≤ _ := by dsimp [B]; dsimp [B] at h₁; linear_combination h₁ + h₂

/-! Adapted scalar block from DoubleCriticalProfile.lean. -/
/-! The double-critical scalar profile and its first derivatives. -/

/-- The actual double-critical scalar profile in logarithmic radius and time. -/
noncomputable def W (p β ρ t : ℝ) : ℝ :=
  f (1 / 4) ρ * (1 - epsilon β * U ρ (Y p ρ t) - epsilon β * V β (L ρ) (Y p ρ t))

/-- Size bounds for the actual scalar profile. -/
theorem W_bounds {p β ρ t : ℝ} (hβ : 0 < β) (hρ : 1 < ρ) (hL : 1 ≤ L ρ)
    (ht : 0 < -t) (hy1 : Y p ρ t ≤ 1) :
    f (1 / 4) ρ / 2 ≤ W p β ρ t ∧ W p β ρ t ≤ f (1 / 4) ρ := by
  have hL0 : 0 < L ρ := zero_lt_one.trans_le hL
  have hf : 0 < f (1 / 4) ρ := Real.rpow_pos_of_pos hL0 _
  have hb := positive_bracket hβ hρ.le hL (Y_pos p ρ ht) hy1
  constructor
  · simpa only [W, L, mul_one_div] using mul_le_mul_of_nonneg_left hb.2.1 hf.le
  · simpa only [W, L, mul_one] using mul_le_mul_of_nonneg_left hb.2.2 hf.le

/-- The lower correction's y derivative. -/
theorem U_y_derivative (ρ : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (U ρ) (U ρ y / (2 * y)) y := by
  convert! (power_derivative_quotient (1 / 2) hy).const_mul (ρ ^ (-(1 / 2 : ℝ))) using 1
  dsimp [U]
  ring

/-- The critical correction's y derivative, with its logarithmic gain. -/
theorem V_y_derivative (β : ℝ) {L y : ℝ} (hL : 0 < L) (hy : 0 < y) (hT : T L y ≠ 0) :
    HasDerivAt (V β L) (V β L y / y * (β - 2 / T L y)) y := by
  have hsqrt : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hTd : HasDerivAt (T L) (-1 / y) y := by
    convert! ((Real.hasDerivAt_log hy.ne').const_sub 1).const_add (Real.sqrt L) using 1
    ring
  have hd := (power_derivative_quotient β hy).mul ((hTd.div_const (Real.sqrt L)).pow 2)
  convert! hd using 1
  dsimp [V]
  field_simp [hT, hsqrt.ne']
  ring

/-- Exact time differentiation of the double-critical profile. -/
theorem W_time (p β : ℝ) {ρ t : ℝ} (hL : 0 < L ρ) (ht : 0 < -t)
    (hT : T (L ρ) (Y p ρ t) ≠ 0) :
    HasDerivAt (fun τ => W p β ρ τ)
      (epsilon β * f (1 / 4) ρ * Real.exp (p * ρ) / Y p ρ t *
        (U ρ (Y p ρ t) / 2 + (β - 2 / T (L ρ) (Y p ρ t)) * V β (L ρ) (Y p ρ t))) t := by
  have hy : HasDerivAt (fun τ => Y p ρ τ) (-Real.exp (p * ρ)) t := by
    convert! (hasDerivAt_neg t).mul_const (Real.exp (p * ρ)) using 1
    ring
  have hu := (U_y_derivative ρ (Y_pos p ρ ht)).comp t hy
  have hv := (V_y_derivative β hL (Y_pos p ρ ht) hT).comp t hy
  convert! (((hu.const_mul (epsilon β)).const_sub 1).sub (hv.const_mul (epsilon β))).const_mul (f (1 / 4) ρ) using 1
  ring

/-- Differentiation of the square root of logarithmic radius. -/
theorem sqrt_log_derivative {ρ : ℝ} (hρ : 1 < ρ) :
    HasDerivAt (fun q => Real.sqrt (L q)) (1 / (2 * ρ * Real.sqrt (L ρ))) ρ := by
  have hr : 0 < ρ := zero_lt_one.trans hρ
  have hL : 0 < L ρ := Real.log_pos hρ
  convert! (Real.hasDerivAt_sqrt hL.ne').comp ρ (Real.hasDerivAt_log hr.ne') using 1
  ring

/-- Exact derivative of the critical correction in logarithmic radius. -/
theorem V_rho_derivative (p β : ℝ) {ρ t : ℝ} (hρ : 1 < ρ) (ht : 0 < -t)
    (hT : T (L ρ) (Y p ρ t) ≠ 0) :
    HasDerivAt (fun q => V β (L q) (Y p q t))
      (V β (L ρ) (Y p ρ t) *
        (p * β - 2 * p / T (L ρ) (Y p ρ t) - s p ρ t / (ρ * L ρ * T (L ρ) (Y p ρ t)))) ρ := by
  have hr : 0 < ρ := zero_lt_one.trans hρ
  have hL : 0 < L ρ := Real.log_pos hρ
  have hsqrt : 0 < Real.sqrt (L ρ) := Real.sqrt_pos.mpr hL
  have hTd := (sqrt_log_derivative hρ).add (s_derivative p ht)
  have hW := hTd.div (sqrt_log_derivative hρ) hsqrt.ne'
  have hy := (power_derivative_quotient β (Y_pos p ρ ht)).comp ρ (Y_derivative p ρ t)
  have hd := hy.mul (hW.pow 2)
  convert! hd using 1
  dsimp only [V]
  simp only [Pi.add_apply, Pi.div_apply, Pi.pow_apply, Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hTeq : T (L ρ) (Y p ρ t) = Real.sqrt (L ρ) + s p ρ t := rfl
  have hsquare := Real.sq_sqrt hL.le
  rw [hTeq] at hT ⊢
  field_simp [hT, hr.ne', hL.ne', hsqrt.ne', (Y_pos p ρ ht).ne']
  rw [hsquare]
  ring_nf
  rw [hsquare]
  ring

/-- Exact first radial derivative before applying the uniform slope bounds. -/
theorem W_derivative (p β : ℝ) {ρ t : ℝ} (hρ : 1 < ρ) (ht : 0 < -t)
    (hT : T (L ρ) (Y p ρ t) ≠ 0) :
    HasDerivAt (fun q => W p β q t)
      (-f (1 / 4) ρ *
        ((1 - epsilon β * U ρ (Y p ρ t) - epsilon β * V β (L ρ) (Y p ρ t)) / (4 * ρ * L ρ) +
          epsilon β * U ρ (Y p ρ t) * (p / 2 - 1 / (2 * ρ)) +
          epsilon β * V β (L ρ) (Y p ρ t) *
            (p * β - 2 * p / T (L ρ) (Y p ρ t) - s p ρ t / (ρ * L ρ * T (L ρ) (Y p ρ t))))) ρ := by
  have hu := mode_derivative p (1 / 2) (1 / 2) (zero_lt_one.trans hρ) ht
  change HasDerivAt (fun q => U q (Y p q t))
    (U ρ (Y p ρ t) * modeSlope p (1 / 2) (1 / 2) ρ) ρ at hu
  have hv := V_rho_derivative p β hρ ht hT
  have hd := (f_derivative (1 / 4) hρ).mul
    (((hu.const_mul (epsilon β)).const_sub 1).sub (hv.const_mul (epsilon β)))
  convert! hd using 1
  simp only [modeSlope, Pi.sub_apply]
  ring

/-! Adapted scalar block from DoubleCriticalFirstBounds.lean. -/
/-! Uniform lower bounds for both first derivatives of the double-critical profile. -/

/-- Lower coefficient for the positive time derivative. -/
noncomputable def ct (β : ℝ) : ℝ := epsilon β * min (1 / 2) (β / 2)
/-- Lower coefficient for the positive weighted radial derivative. -/
noncomputable def cr (p β : ℝ) : ℝ := min (1 / 8) (min (epsilon β * p / 4) (epsilon β * p * β / 2))

/-- The two logarithmic slopes have uniform positive lower bounds. -/
theorem slope_bounds {p β ρ y : ℝ} (hp : 0 < p) (hβ : 0 < β)
    (hρ : 1 < ρ) (hL : 1 ≤ L ρ) (hy : 0 < y) (hy1 : y ≤ 1)
    (hroot : 8 / β ≤ Real.sqrt (L ρ)) (hcutU : 2 / p ≤ ρ) (hcutV : 4 / (p * β) ≤ ρ) :
    0 < T (L ρ) y ∧ β / 2 ≤ β - 2 / T (L ρ) y ∧
      p / 4 ≤ p / 2 - 1 / (2 * ρ) ∧
      p * β / 2 ≤ p * β - 2 * p / T (L ρ) y - (1 - Real.log y) / (ρ * L ρ * T (L ρ) y) := by
  have hr : 0 < ρ := zero_lt_one.trans hρ
  have hL0 : 0 < L ρ := zero_lt_one.trans_le hL
  have hs : 1 ≤ 1 - Real.log y := by linarith [Real.log_nonpos hy.le hy1]
  have hT : 0 < T (L ρ) y := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by linarith)
  have hTs : 1 - Real.log y ≤ T (L ρ) y := by unfold T; linarith [Real.sqrt_nonneg (L ρ)]
  have hTroot : Real.sqrt (L ρ) ≤ T (L ρ) y := by unfold T; linarith
  have h8 : 8 ≤ β * T (L ρ) y := by
    have hh := (div_le_iff₀ hβ).mp (hroot.trans hTroot)
    nlinarith only [hh]
  have htwo : 2 / T (L ρ) y ≤ β / 4 := (div_le_iff₀ hT).mpr (by nlinarith only [h8])
  have hU : 1 / (2 * ρ) ≤ p / 4 := by
    have hh := (div_le_iff₀ hp).mp hcutU
    exact (div_le_iff₀ (by positivity : 0 < 2 * ρ)).mpr (by nlinarith only [hh])
  have hV : 1 / ρ ≤ p * β / 4 := by
    have hh := (div_le_iff₀ (mul_pos hp hβ)).mp hcutV
    exact (div_le_iff₀ hr).mpr (by nlinarith only [hh])
  have hsT : (1 - Real.log y) / T (L ρ) y ≤ 1 := (div_le_one hT).mpr hTs
  have hsTL : ((1 - Real.log y) / T (L ρ) y) / L ρ ≤ 1 := by
    exact (div_le_one hL0).mpr (hsT.trans hL)
  have hsall : (1 - Real.log y) / (ρ * L ρ * T (L ρ) y) ≤ 1 / ρ := by
    have hh := div_le_div_of_nonneg_right hsTL hr.le
    convert! hh using 1
    ring
  have hptwo := mul_le_mul_of_nonneg_left htwo hp.le
  refine ⟨hT, by linarith only [htwo, hβ], by linarith only [hU], ?_⟩
  linear_combination hptwo + hsall + hV

/-- The first derivative estimates are uniform in the time coordinate. -/
theorem first_derivative_bounds {p β ρ t : ℝ} (hp : 0 < p) (hβ : 0 < β)
    (hρ : 1 < ρ) (hL : 1 ≤ L ρ) (ht : 0 < -t) (hy1 : Y p ρ t ≤ 1)
    (hroot : 8 / β ≤ Real.sqrt (L ρ)) (hcutU : 2 / p ≤ ρ) (hcutV : 4 / (p * β) ≤ ρ) :
    0 < ct β ∧ 0 < cr p β ∧
    ct β * f (1 / 4) ρ * Real.exp (p * ρ) * (U ρ (Y p ρ t) + V β (L ρ) (Y p ρ t)) / Y p ρ t ≤
      deriv (fun τ => W p β ρ τ) t ∧
    cr p β * f (1 / 4) ρ * (1 / (ρ * L ρ) + U ρ (Y p ρ t) + V β (L ρ) (Y p ρ t)) ≤
      -deriv (fun q => W p β q t) ρ := by
  have hr : 0 < ρ := zero_lt_one.trans hρ
  have hL0 : 0 < L ρ := zero_lt_one.trans_le hL
  have hy := Y_pos p ρ ht
  have hf : 0 < f (1 / 4) ρ := Real.rpow_pos_of_pos hL0 _
  have hU := (U_bounds hρ.le hy hy1).1
  have hV := (V_bounds hβ hL hy hy1).1
  obtain ⟨hε, hbracket, _⟩ := positive_bracket hβ hρ.le hL hy hy1
  change 1 / 2 ≤ 1 - epsilon β * U ρ (Y p ρ t) - epsilon β * V β (L ρ) (Y p ρ t) at hbracket
  obtain ⟨hT, htSlope, hUSlope, hVSlope⟩ := slope_bounds hp hβ hρ hL hy hy1 hroot hcutU hcutV
  have hct : 0 < ct β := mul_pos hε (lt_min (by norm_num) (by positivity))
  have hcr : 0 < cr p β := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨hct, hcr, ?_, ?_⟩
  · rw [(W_time p β hL0 ht hT.ne').deriv]
    have hc₁ : min (1 / 2) (β / 2) ≤ (1 / 2 : ℝ) := min_le_left _ _
    have hc₂ : min (1 / 2) (β / 2) ≤ β - 2 / T (L ρ) (Y p ρ t) := (min_le_right _ _).trans htSlope
    have h₁ := mul_le_mul_of_nonneg_right hc₁ hU.le
    have h₂ := mul_le_mul_of_nonneg_right hc₂ hV.le
    have hsum : min (1 / 2) (β / 2) * (U ρ (Y p ρ t) + V β (L ρ) (Y p ρ t)) ≤
        U ρ (Y p ρ t) / 2 + (β - 2 / T (L ρ) (Y p ρ t)) * V β (L ρ) (Y p ρ t) := by
      linear_combination h₁ + h₂
    have hh := mul_le_mul_of_nonneg_left hsum
      (show 0 ≤ epsilon β * f (1 / 4) ρ * Real.exp (p * ρ) / Y p ρ t by positivity)
    dsimp [ct]
    linear_combination hh
  · rw [(W_derivative p β hρ ht hT.ne').deriv]
    have hc₀ : cr p β ≤ 1 / 8 := min_le_left _ _
    have hc₁ : cr p β ≤ epsilon β * p / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hc₂ : cr p β ≤ epsilon β * p * β / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hb := div_le_div_of_nonneg_right hbracket (show 0 ≤ 4 * ρ * L ρ by positivity)
    have hcbase := div_le_div_of_nonneg_right hc₀ (show 0 ≤ ρ * L ρ by positivity)
    have huSlope := mul_le_mul_of_nonneg_left hUSlope hε.le
    have hvSlope := mul_le_mul_of_nonneg_left hVSlope hε.le
    have hcu : cr p β ≤ epsilon β * (p / 2 - 1 / (2 * ρ)) := by nlinarith only [hc₁, huSlope]
    have hcv : cr p β ≤ epsilon β *
        (p * β - 2 * p / T (L ρ) (Y p ρ t) - (1 - Real.log (Y p ρ t)) / (ρ * L ρ * T (L ρ) (Y p ρ t))) := by
      nlinarith only [hc₂, hvSlope]
    have hu := mul_le_mul_of_nonneg_right hcu hU.le
    have hv := mul_le_mul_of_nonneg_right hcv hV.le
    have hsum : cr p β * (1 / (ρ * L ρ) + U ρ (Y p ρ t) + V β (L ρ) (Y p ρ t)) ≤
        (1 - epsilon β * U ρ (Y p ρ t) - epsilon β * V β (L ρ) (Y p ρ t)) / (4 * ρ * L ρ) +
          epsilon β * U ρ (Y p ρ t) * (p / 2 - 1 / (2 * ρ)) +
          epsilon β * V β (L ρ) (Y p ρ t) *
            (p * β - 2 * p / T (L ρ) (Y p ρ t) - s p ρ t / (ρ * L ρ * T (L ρ) (Y p ρ t))) := by
      dsimp only [s]
      linear_combination hb + hcbase + hu + hv
    have hh := mul_le_mul_of_nonneg_left hsum hf.le
    linear_combination hh

/-- The explicit radius threshold for both first derivatives. -/
noncomputable def Rd (p β : ℝ) : ℝ :=
  max (Real.exp (max 1 ((8 / β) ^ 2))) (max (2 / p) (4 / (p * β)))

/-- The single threshold supplies every scalar first-derivative hypothesis. -/
theorem Rd_bounds {p β ρ : ℝ} (hcut : Rd p β ≤ ρ) :
    1 < ρ ∧ 1 ≤ L ρ ∧ 8 / β ≤ Real.sqrt (L ρ) ∧ 2 / p ≤ ρ ∧ 4 / (p * β) ≤ ρ := by
  have he : Real.exp (max 1 ((8 / β) ^ 2)) ≤ ρ := (le_max_left _ _).trans hcut
  have hexp : 1 < Real.exp (max 1 ((8 / β) ^ 2)) :=
    Real.one_lt_exp_iff.mpr (zero_lt_one.trans_le (le_max_left _ _))
  have hr : 1 < ρ := hexp.trans_le he
  have hlog : max 1 ((8 / β) ^ 2) ≤ L ρ := by
    simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos _) he
  exact ⟨hr, (le_max_left _ _).trans hlog,
    Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hlog),
    ((le_max_left _ _).trans (le_max_right _ _)).trans hcut,
    ((le_max_right _ _).trans (le_max_right _ _)).trans hcut⟩

/-- Both actual first derivatives have the strict signs required for amplification. -/
theorem W_derivative_signs {p β ρ t : ℝ} (hp : 0 < p) (hβ : 0 < β)
    (hcut : Rd p β ≤ ρ) (ht : 0 < -t) (hy1 : Y p ρ t ≤ 1) :
    0 < deriv (fun τ => W p β ρ τ) t ∧ deriv (fun q => W p β q t) ρ < 0 := by
  obtain ⟨hρ, hL, hroot, hcutU, hcutV⟩ := Rd_bounds hcut
  obtain ⟨hct, hcr, htbound, hrbound⟩ := first_derivative_bounds hp hβ hρ hL ht hy1 hroot hcutU hcutV
  have hr : 0 < ρ := zero_lt_one.trans hρ
  have hL0 : 0 < L ρ := zero_lt_one.trans_le hL
  have hy := Y_pos p ρ ht
  have hf : 0 < f (1 / 4) ρ := Real.rpow_pos_of_pos hL0 _
  have hU := (U_bounds hρ.le hy hy1).1
  have hV := (V_bounds hβ hL hy hy1).1
  constructor
  · exact (show 0 < ct β * f (1 / 4) ρ * Real.exp (p * ρ) *
      (U ρ (Y p ρ t) + V β (L ρ) (Y p ρ t)) / Y p ρ t by positivity).trans_le htbound
  · have hh : 0 < cr p β * f (1 / 4) ρ * (1 / (ρ * L ρ) + U ρ (Y p ρ t) + V β (L ρ) (Y p ρ t)) := by positivity
    linarith only [hh, hrbound]

/-! Adapted scalar block from DoubleCriticalSpatial.lean. -/
/-! The full double-critical linear spatial estimate. -/

/-- Local equality transports the actual second-order expression. -/
theorem linear_congr (N p : ℝ) {u v : ℝ → ℝ} {ρ : ℝ} (h : u =ᶠ[𝓝 ρ] v) :
    linear N p u ρ = linear N p v ρ := by
  rw [linear, linear, h.deriv_eq, h.deriv.deriv_eq]

/-- Linearity for smooth summands. -/
theorem linear_add (N p : ℝ) {u v : ℝ → ℝ} {ρ : ℝ}
    (hu : ContDiffAt ℝ 2 u ρ) (hv : ContDiffAt ℝ 2 v ρ) :
    linear N p (fun q => u q + v q) ρ = linear N p u ρ + linear N p v ρ := by
  have he : deriv (fun q => u q + v q) =ᶠ[𝓝 ρ] (fun q => deriv u q + deriv v q) := by
    filter_upwards [hu.eventually (by norm_num), hv.eventually (by norm_num)] with q hq₁ hq₂
    exact deriv_add (hq₁.differentiableAt (by norm_num)) (hq₂.differentiableAt (by norm_num))
  have hd := (((hu.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt).add
    (((hv.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt)
  have hd₀ := ((hu.differentiableAt (by norm_num)).hasDerivAt).add ((hv.differentiableAt (by norm_num)).hasDerivAt)
  change HasDerivAt (fun q => deriv u q + deriv v q) _ ρ at hd
  change HasDerivAt (fun q => u q + v q) _ ρ at hd₀
  rw [linear, he.deriv_eq, hd.deriv, hd₀.deriv]
  dsimp [linear]
  ring

/-- Constant multiples commute with the linear radial operator. -/
theorem linear_mul (N p a : ℝ) (u : ℝ → ℝ) (ρ : ℝ) :
    linear N p (fun q => a * u q) ρ = a * linear N p u ρ := by
  simp only [linear, deriv_const_mul_field']
  ring

/-- The coefficient shifts in the expansion of the critical correction. -/
theorem f_shifts {ρ : ℝ} (hρ : 1 < ρ) :
    f (3 / 4) ρ = f (1 / 4) ρ / Real.sqrt (L ρ) ∧
      f (5 / 4) ρ = f (1 / 4) ρ / L ρ := by
  have hL : 0 < L ρ := Real.log_pos hρ
  unfold f
  constructor
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hL]
    congr 1
    norm_num
  · rw [show -(5 / 4 : ℝ) = -(1 / 4 : ℝ) - 1 by norm_num, Real.rpow_sub hL, Real.rpow_one]

/-- Exact expansion of the critical correction into the three canceled modes. -/
theorem critical_expansion (p β t : ℝ) {ρ : ℝ} (hρ : 1 < ρ) :
    f (1 / 4) ρ * V β (L ρ) (Y p ρ t) =
      f (1 / 4) ρ * g p β 0 ρ t + 2 * (f (3 / 4) ρ * g p β 1 ρ t) +
        f (5 / 4) ρ * g p β 2 ρ t := by
  have hL : 0 < L ρ := Real.log_pos hρ
  have hsqrt := Real.sqrt_pos.mpr hL
  rw [(f_shifts hρ).1, (f_shifts hρ).2]
  simp only [V, T, g, s, Real.rpow_zero, Real.rpow_one, Real.rpow_ofNat]
  field_simp [hL.ne', hsqrt.ne']
  ring_nf
  rw [Real.sq_sqrt hL.le]
  ring

/-- The lower correction as a product of two previously differentiated factors. -/
noncomputable def lower (p ρ t : ℝ) : ℝ := f (1 / 4) ρ * mode p (1 / 2) (1 / 2) ρ t
/-- The critical correction as a sum of three smooth products. -/
noncomputable def upper (p β ρ t : ℝ) : ℝ :=
  f (1 / 4) ρ * g p β 0 ρ t + 2 * (f (3 / 4) ρ * g p β 1 ρ t) + f (5 / 4) ρ * g p β 2 ρ t

/-- Smoothness of the lower product. -/
theorem lower_smooth (p t : ℝ) {ρ : ℝ} (hρ : 1 < ρ) (ht : 0 < -t) :
    ContDiffAt ℝ 2 (fun q => lower p q t) ρ :=
  ((f_smooth (1 / 4) hρ).mul (mode_smooth p (1 / 2) (1 / 2) t (zero_lt_one.trans hρ) ht)).of_le
    (WithTop.coe_le_coe.mpr le_top)

/-- Smoothness of each critical product. -/
theorem product_smooth (p β κ k t : ℝ) {ρ : ℝ} (hρ : 1 < ρ)
    (ht : 0 < -t) (hs : 0 < s p ρ t) :
    ContDiffAt ℝ 2 (fun q => f κ q * g p β k q t) ρ :=
  ((f_smooth κ hρ).mul (g_smooth p β k t ht hs)).of_le (WithTop.coe_le_coe.mpr le_top)

/-- Smoothness of the full critical correction. -/
theorem upper_smooth (p β t : ℝ) {ρ : ℝ} (hρ : 1 < ρ)
    (ht : 0 < -t) (hs : 0 < s p ρ t) :
    ContDiffAt ℝ 2 (fun q => upper p β q t) ρ :=
  ((product_smooth p β (1 / 4) 0 t hρ ht hs).add
    (contDiffAt_const.mul (product_smooth p β (3 / 4) 1 t hρ ht hs))).add
      (product_smooth p β (5 / 4) 2 t hρ ht hs)

/-- The full spatial expression is exactly the base minus the two corrections. -/
theorem W_linear (N p β : ℝ) {ρ t : ℝ} (hρ : 1 < ρ)
    (ht : 0 < -t) (hs : 0 < s p ρ t) :
    linear N p (fun q => W p β q t) ρ = linear N p (f (1 / 4)) ρ -
      epsilon β * linear N p (fun q => lower p q t) ρ -
        epsilon β * linear N p (fun q => upper p β q t) ρ := by
  have he : (fun q => W p β q t) =ᶠ[𝓝 ρ]
      (fun q => (f (1 / 4) q + (-epsilon β) * lower p q t) + (-epsilon β) * upper p β q t) := by
    filter_upwards [eventually_gt_nhds hρ] with q hq
    rw [show upper p β q t = f (1 / 4) q * V β (L q) (Y p q t) from (critical_expansion p β t hq).symm]
    dsimp [W, lower, U, mode]
    ring
  rw [linear_congr N p he, linear_add N p
    (((f_smooth (1 / 4) hρ).of_le (WithTop.coe_le_coe.mpr le_top)).add
      (contDiffAt_const.mul (lower_smooth p t hρ ht)))
    (contDiffAt_const.mul (upper_smooth p β t hρ ht hs)),
    linear_add N p ((f_smooth (1 / 4) hρ).of_le (WithTop.coe_le_coe.mpr le_top))
      (contDiffAt_const.mul (lower_smooth p t hρ ht)), linear_mul, linear_mul]
  ring

/-- The error created by differentiating a slowly varying coefficient. -/
noncomputable def error (N p β κ k ρ t : ℝ) : ℝ :=
  g p β k ρ t * linear N p (f κ) ρ +
    2 * (p - 1) * deriv (f κ) ρ * deriv (fun q => g p β k q t) ρ

/-- The three product errors. -/
noncomputable def totalError (N p β ρ t : ℝ) : ℝ :=
  error N p β (1 / 4) 0 ρ t + 2 * error N p β (3 / 4) 1 ρ t + error N p β (5 / 4) 2 ρ t

/-- One positive coefficient dominates all three product-error constants. -/
noncomputable def Ce (N p β : ℝ) : ℝ :=
  1 + (B N p (1 / 4) + 2 * (p - 1) * (1 / 4) * p * β) +
    (B N p (3 / 4) + 2 * (p - 1) * (3 / 4) * p * (1 + β)) +
      (B N p (5 / 4) + 2 * (p - 1) * (5 / 4) * p * (2 + β))

/-- The part surviving critical cancellation has an exact one-power logarithmic gain. -/
theorem upper_linear (N p β : ℝ) (hcrit : N - p = p * (p - 1) * β)
    {ρ t : ℝ} (hρ : 1 < ρ) (ht : 0 < -t) (hs : 0 < s p ρ t) :
    linear N p (fun q => upper p β q t) ρ = totalError N p β ρ t +
      2 * p ^ 2 * (p - 1) * f (1 / 4) ρ * Y p ρ t ^ β / L ρ * (1 - β * T (L ρ) (Y p ρ t)) := by
  have hf (κ : ℝ) : ContDiffAt ℝ 2 (f κ) ρ := (f_smooth κ hρ).of_le (WithTop.coe_le_coe.mpr le_top)
  have hg (k : ℝ) : ContDiffAt ℝ 2 (fun q => g p β k q t) ρ :=
    (g_smooth p β k t ht hs).of_le (WithTop.coe_le_coe.mpr le_top)
  have hL : 0 < L ρ := Real.log_pos hρ
  change linear N p (fun q => (f (1 / 4) q * g p β 0 q t +
    2 * (f (3 / 4) q * g p β 1 q t)) + f (5 / 4) q * g p β 2 q t) ρ = _
  rw [linear_add N p ((product_smooth p β (1 / 4) 0 t hρ ht hs).add
      (contDiffAt_const.mul (product_smooth p β (3 / 4) 1 t hρ ht hs)))
    (product_smooth p β (5 / 4) 2 t hρ ht hs),
    linear_add N p (product_smooth p β (1 / 4) 0 t hρ ht hs)
      (contDiffAt_const.mul (product_smooth p β (3 / 4) 1 t hρ ht hs)), linear_mul,
    linear_product N p (hf (1 / 4)) (hg 0), linear_product N p (hf (3 / 4)) (hg 1),
    linear_product N p (hf (5 / 4)) (hg 2),
    critical_cancellation hcrit 0 ht hs, critical_cancellation hcrit 1 ht hs,
    critical_cancellation hcrit 2 ht hs]
  dsimp only [totalError, error]
  simp only [mul_zero, zero_div, zero_sub, sub_self, zero_mul]
  have hmain : 2 * (f (3 / 4) ρ * (p ^ 2 * (p - 1) * g p β 1 ρ t * (-β / s p ρ t))) +
      f (5 / 4) ρ * (p ^ 2 * (p - 1) * g p β 2 ρ t * (2 / (s p ρ t) ^ 2 - β * 2 / s p ρ t)) =
      2 * p ^ 2 * (p - 1) * f (1 / 4) ρ * Y p ρ t ^ β / L ρ * (1 - β * T (L ρ) (Y p ρ t)) := by
    rw [(f_shifts hρ).1, (f_shifts hρ).2]
    simp only [g, Real.rpow_one, Real.rpow_ofNat]
    change _ = _ * (1 - β * (Real.sqrt (L ρ) + s p ρ t))
    field_simp [hs.ne', hL.ne', (Real.sqrt_pos.mpr hL).ne']
    ring_nf
    rw [Real.sq_sqrt hL.le]
    ring
  linear_combination hmain

/-- The coefficient errors are bounded by the correction itself times a0. -/
theorem totalError_bound {N p β ρ t : ℝ} (hp : 1 < p) (hNp : p ≤ N) (hβ : 0 < β)
    (hρ : 1 < ρ) (hL : 1 ≤ L ρ) (ht : 0 < -t) (hs : 1 ≤ s p ρ t) :
    0 < Ce N p β ∧ |totalError N p β ρ t| ≤ Ce N p β * upper p β ρ t / (ρ * L ρ) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hNp0 := sub_nonneg.mpr hNp
  have hr : 0 < ρ := zero_lt_one.trans hρ
  have hL0 : 0 < L ρ := zero_lt_one.trans_le hL
  have hc₀ : 0 ≤ B N p (1 / 4) + 2 * (p - 1) * (1 / 4) * p * β := by unfold B; positivity
  have hc₁ : 0 ≤ B N p (3 / 4) + 2 * (p - 1) * (3 / 4) * p * (1 + β) := by unfold B; positivity
  have hc₂ : 0 ≤ B N p (5 / 4) + 2 * (p - 1) * (5 / 4) * p * (2 + β) := by unfold B; positivity
  have hCe : 0 < Ce N p β := by unfold Ce; linarith only [hc₀, hc₁, hc₂]
  have hb (κ k : ℝ) (hκ : 0 < κ) (hk : 0 ≤ k)
      (hC : B N p κ + 2 * (p - 1) * κ * p * (k + β) ≤ Ce N p β) :
      |error N p β κ k ρ t| ≤ Ce N p β * (f κ ρ * g p β k ρ t) / (ρ * L ρ) := by
    have hf : 0 < f κ ρ := Real.rpow_pos_of_pos hL0 _
    have hg : 0 < g p β k ρ t := mul_pos (Real.rpow_pos_of_pos (Y_pos p ρ ht) _)
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) _)
    apply (product_error_bound hp hNp hκ hβ hk hρ hL ht hs).trans
    have hh := mul_le_mul_of_nonneg_right hC (show 0 ≤ f κ ρ * g p β k ρ t / (ρ * L ρ) by positivity)
    convert! hh using 1 <;> ring
  have h₀ := hb (1 / 4) 0 (by norm_num) (by norm_num) (by dsimp [Ce]; linarith only [hc₁, hc₂])
  have h₁ := hb (3 / 4) 1 (by norm_num) (by norm_num) (by dsimp [Ce]; linarith only [hc₀, hc₂])
  have h₂ := hb (5 / 4) 2 (by norm_num) (by norm_num) (by dsimp [Ce]; linarith only [hc₀, hc₁])
  refine ⟨hCe, ?_⟩
  have hab := abs_add_le (error N p β (1 / 4) 0 ρ t) (2 * error N p β (3 / 4) 1 ρ t)
  have habc := abs_add_le (error N p β (1 / 4) 0 ρ t + 2 * error N p β (3 / 4) 1 ρ t) (error N p β (5 / 4) 2 ρ t)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hab
  dsimp [totalError, upper]
  linear_combination habc + hab + h₀ + 2 * h₁ + h₂

/-- The logarithmic slope of the lower correction. -/
noncomputable def J (p ρ : ℝ) : ℝ := p / 2 - 1 / (2 * ρ) - 1 / (4 * ρ * L ρ)
/-- Its derivative. -/
noncomputable def Jnext (ρ : ℝ) : ℝ := 1 / (2 * ρ ^ 2) + 1 / (4 * ρ ^ 2 * L ρ) * (1 + 1 / L ρ)

/-- Exact derivative of the lower correction. -/
theorem lower_derivative (p : ℝ) {ρ t : ℝ} (hρ : 1 < ρ) (ht : 0 < -t) :
    HasDerivAt (fun q => lower p q t) (lower p ρ t * J p ρ) ρ := by
  convert! (f_derivative (1 / 4) hρ).mul
    (mode_derivative p (1 / 2) (1 / 2) (zero_lt_one.trans hρ) ht) using 1
  dsimp [lower, J, modeSlope]
  ring

/-- Actual derivative of the lower logarithmic slope. -/
theorem J_derivative (p : ℝ) {ρ : ℝ} (hρ : 1 < ρ) : HasDerivAt (J p) (Jnext ρ) ρ := by
  have hr : 0 < ρ := zero_lt_one.trans hρ
  have hL : 0 < L ρ := Real.log_pos hρ
  have hd₁ := ((hasDerivAt_const ρ (1 / 2)).div (hasDerivAt_id ρ) hr.ne').const_sub (p / 2)
  have hd₂ := (hasDerivAt_const ρ (1 / 4)).div
    ((hasDerivAt_id ρ).mul (Real.hasDerivAt_log hr.ne')) (mul_pos hr hL).ne'
  convert! hd₁.sub hd₂ using 1
  · ext q
    dsimp [J, L]
    ring
  · simp only [Pi.mul_apply, id_eq]
    dsimp [Jnext, L]
    field_simp [(Real.log_pos hρ).ne']
    ring

/-- Exact second derivative of the lower correction. -/
theorem lower_second (p : ℝ) {ρ t : ℝ} (hρ : 1 < ρ) (ht : 0 < -t) :
    deriv (deriv (fun q => lower p q t)) ρ = lower p ρ t * (J p ρ ^ 2 + Jnext ρ) := by
  have he : deriv (fun q => lower p q t) =ᶠ[𝓝 ρ] (fun q => lower p q t * J p q) := by
    filter_upwards [eventually_gt_nhds hρ] with q hq
    exact (lower_derivative p hq ht).deriv
  have hd := (lower_derivative p hρ ht).mul (J_derivative p hρ)
  change HasDerivAt (fun q => lower p q t * J p q) _ ρ at hd
  rw [he.deriv_eq, hd.deriv]
  ring

/-- Uniform bounds for the lower slope and its derivative. -/
theorem J_bounds {p ρ : ℝ} (hp : 0 < p) (hρ : 1 < ρ) (hL : 1 ≤ L ρ) :
    |J p ρ| ≤ p / 2 + 3 / 4 ∧ 0 ≤ Jnext ρ ∧ Jnext ρ ≤ 1 := by
  have hr : 0 < ρ := zero_lt_one.trans hρ
  have hL0 : 0 < L ρ := zero_lt_one.trans_le hL
  have hu : 0 ≤ 1 / ρ := by positivity
  have hu1 : 1 / ρ ≤ 1 := (div_le_one hr).mpr hρ.le
  have hv : 0 ≤ 1 / L ρ := by positivity
  have hv1 : 1 / L ρ ≤ 1 := (div_le_one hL0).mpr hL
  have huv : (1 / ρ) * (1 / L ρ) ≤ 1 := (mul_le_mul hu1 hv1 hv (by norm_num)).trans_eq (by norm_num)
  have hu2 : (1 / ρ) ^ 2 ≤ 1 := by nlinarith only [hu, hu1]
  have hu2v : (1 / ρ) ^ 2 * (1 / L ρ) ≤ 1 := (mul_le_mul hu2 hv1 hv (by norm_num)).trans_eq (by norm_num)
  have hv2 : (1 / ρ) ^ 2 * (1 / L ρ) * (1 + 1 / L ρ) ≤ 2 := by
    have hh := mul_le_mul hu2v (show 1 + 1 / L ρ ≤ 2 by linarith only [hv1]) (by positivity) (by norm_num : (0 : ℝ) ≤ 1)
    simpa using hh
  have he : J p ρ = p / 2 - (1 / ρ) / 2 - (1 / ρ) * (1 / L ρ) / 4 := by dsimp [J]; ring
  have he' : Jnext ρ = (1 / ρ) ^ 2 / 2 + (1 / ρ) ^ 2 * (1 / L ρ) * (1 + 1 / L ρ) / 4 := by dsimp [Jnext]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [he, abs_le]
    constructor <;> nlinarith only [hp, hu, hu1, huv, mul_nonneg hu hv]
  · rw [he']; positivity
  · rw [he']; nlinarith only [hu2, hv2]

/-- Constant controlling the lower correction's full spatial expression. -/
noncomputable def Cu (N p : ℝ) : ℝ := (p - 1) * ((p / 2 + 3 / 4) ^ 2 + 1) + (N - p) * (p / 2 + 3 / 4)

/-- The lower correction has a uniform spatial bound. -/
theorem lower_linear_bound {N p ρ t : ℝ} (hp : 1 < p) (hNp : p ≤ N)
    (hρ : 1 < ρ) (hL : 1 ≤ L ρ) (ht : 0 < -t) :
    |linear N p (fun q => lower p q t) ρ| ≤ Cu N p * lower p ρ t := by
  have hp0 : 0 < p := by linarith
  have hN := sub_nonneg.mpr hNp
  have hr := zero_lt_one.trans hρ
  have hL0 := zero_lt_one.trans_le hL
  have hu : 0 < lower p ρ t := by
    unfold lower f mode
    exact mul_pos (Real.rpow_pos_of_pos hL0 _) (mul_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos (Y_pos p ρ ht) _))
  obtain ⟨hJ, hJ0, hJ1⟩ := J_bounds hp0 hρ hL
  have hsq : J p ρ ^ 2 ≤ (p / 2 + 3 / 4) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hJ
  have hsq' : (p - 1) * (J p ρ ^ 2 + Jnext ρ) ≤ (p - 1) * ((p / 2 + 3 / 4) ^ 2 + 1) :=
    mul_le_mul_of_nonneg_left (by linarith only [hsq, hJ1]) (by linarith)
  have hlin := mul_le_mul_of_nonneg_left hJ hN
  have hab := abs_sub ((p - 1) * (J p ρ ^ 2 + Jnext ρ)) ((N - p) * J p ρ)
  rw [abs_of_nonneg (by positivity : 0 ≤ (p - 1) * (J p ρ ^ 2 + Jnext ρ)), abs_mul, abs_of_nonneg hN] at hab
  have hbound : |(p - 1) * (J p ρ ^ 2 + Jnext ρ) - (N - p) * J p ρ| ≤ Cu N p := by
    dsimp [Cu]
    linarith only [hab, hsq', hlin]
  rw [linear, lower_second p hρ ht, (lower_derivative p hρ ht).deriv,
    show (p - 1) * (lower p ρ t * (J p ρ ^ 2 + Jnext ρ)) - (N - p) * (lower p ρ t * J p ρ) =
      lower p ρ t * ((p - 1) * (J p ρ ^ 2 + Jnext ρ) - (N - p) * J p ρ) by ring,
    abs_mul, abs_of_pos hu]
  nlinarith only [mul_le_mul_of_nonneg_left hbound hu.le]

/-- Constant for the part with the slowly varying coefficients held fixed. -/
noncomputable def Cf (p β : ℝ) : ℝ := 2 * p ^ 2 * (p - 1) * (1 + β)

/-- The full critical correction has the required logarithmic gain plus coefficient errors. -/
theorem upper_linear_bound {N p β ρ t : ℝ} (hp : 1 < p) (hNp : p ≤ N) (hβ : 0 < β)
    (hcrit : N - p = p * (p - 1) * β) (hρ : 1 < ρ) (hL : 1 ≤ L ρ)
    (ht : 0 < -t) (hy1 : Y p ρ t ≤ 1) :
    |linear N p (fun q => upper p β q t) ρ| ≤
      Ce N p β * M β * f (1 / 4) ρ / (ρ * L ρ) +
        Cf p β * f (1 / 4) ρ * Y p ρ t ^ β * T (L ρ) (Y p ρ t) / L ρ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hr := zero_lt_one.trans hρ
  have hL0 := zero_lt_one.trans_le hL
  have hy := Y_pos p ρ ht
  have hs : 1 ≤ s p ρ t := by unfold s; linarith [Real.log_nonpos hy.le hy1]
  have hT : 1 ≤ T (L ρ) (Y p ρ t) := by change 1 ≤ Real.sqrt (L ρ) + s p ρ t; linarith [Real.sqrt_nonneg (L ρ)]
  have hf : 0 < f (1 / 4) ρ := Real.rpow_pos_of_pos hL0 _
  obtain ⟨hCe, herror⟩ := totalError_bound hp hNp hβ hρ hL ht hs
  have hu : upper p β ρ t ≤ f (1 / 4) ρ * M β := by
    rw [show upper p β ρ t = f (1 / 4) ρ * V β (L ρ) (Y p ρ t) from (critical_expansion p β t hρ).symm]
    exact mul_le_mul_of_nonneg_left (V_bounds hβ hL hy hy1).2 hf.le
  have herr : |totalError N p β ρ t| ≤ Ce N p β * M β * f (1 / 4) ρ / (ρ * L ρ) := by
    have hh := mul_le_mul_of_nonneg_left hu (show 0 ≤ Ce N p β / (ρ * L ρ) by positivity)
    linear_combination herror + hh
  have habs : |1 - β * T (L ρ) (Y p ρ t)| ≤ (1 + β) * T (L ρ) (Y p ρ t) := by
    rw [abs_le]
    constructor <;> nlinarith only [hT, mul_pos hβ (zero_lt_one.trans_le hT)]
  have hfac : 0 ≤ 2 * p ^ 2 * (p - 1) * f (1 / 4) ρ * Y p ρ t ^ β / L ρ := by positivity
  rw [upper_linear N p β hcrit hρ ht (zero_lt_one.trans_le hs)]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg hfac]
  have hh := mul_le_mul_of_nonneg_left habs hfac
  dsimp [Cf]
  linear_combination herr + hh

/-- One positive constant for all three spatial terms. -/
noncomputable def Cs (N p β : ℝ) : ℝ :=
  1 + B N p (1 / 4) + epsilon β * Ce N p β * M β + epsilon β * Cu N p + epsilon β * Cf p β

/-- The complete uniform linear spatial estimate for the actual profile. -/
theorem spatial_bound {N p β ρ t : ℝ} (hp : 1 < p) (hNp : p ≤ N) (hβ : 0 < β)
    (hcrit : N - p = p * (p - 1) * β) (hρ : 1 < ρ) (hL : 1 ≤ L ρ)
    (ht : 0 < -t) (hy1 : Y p ρ t ≤ 1) :
    0 < Cs N p β ∧ |linear N p (fun q => W p β q t) ρ| ≤
      Cs N p β * f (1 / 4) ρ * (1 / (ρ * L ρ) + U ρ (Y p ρ t) + Y p ρ t ^ β * T (L ρ) (Y p ρ t) / L ρ) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hN := sub_nonneg.mpr hNp
  have hr := zero_lt_one.trans hρ
  have hL0 := zero_lt_one.trans_le hL
  have hy := Y_pos p ρ ht
  have hs : 1 ≤ s p ρ t := by unfold s; linarith [Real.log_nonpos hy.le hy1]
  have hf : 0 < f (1 / 4) ρ := Real.rpow_pos_of_pos hL0 _
  have hM : 0 < M β := by unfold M; positivity
  have hε : 0 < epsilon β := by unfold epsilon; positivity
  have hCe := (totalError_bound hp hNp hβ hρ hL ht hs).1
  have hB : 0 ≤ B N p (1 / 4) := by unfold B; positivity
  have hCu : 0 ≤ Cu N p := by unfold Cu; positivity
  have hCf : 0 ≤ Cf p β := by unfold Cf; positivity
  have hCs : 0 < Cs N p β := by unfold Cs; positivity
  have hpCe : 0 ≤ epsilon β * Ce N p β * M β := by positivity
  have hpCu : 0 ≤ epsilon β * Cu N p := by positivity
  have hpCf : 0 ≤ epsilon β * Cf p β := by positivity
  have hc₀ : B N p (1 / 4) + epsilon β * Ce N p β * M β ≤ Cs N p β := by unfold Cs; linarith only [hpCu, hpCf]
  have hc₁ : epsilon β * Cu N p ≤ Cs N p β := by unfold Cs; linarith only [hB, hpCe, hpCf]
  have hc₂ : epsilon β * Cf p β ≤ Cs N p β := by unfold Cs; linarith only [hB, hpCe, hpCu]
  have hbase := f_linear_bound hp hNp (by norm_num : (0 : ℝ) < 1 / 4) hρ hL
  have hlo := lower_linear_bound hp hNp hρ hL ht
  have hhi := upper_linear_bound hp hNp hβ hcrit hρ hL ht hy1
  have hU := (U_bounds hρ.le hy hy1).1
  have hT : 0 < T (L ρ) (Y p ρ t) := by change 0 < Real.sqrt (L ρ) + s p ρ t; linarith [Real.sqrt_nonneg (L ρ)]
  have hb₀ := mul_le_mul_of_nonneg_right hc₀ (show 0 ≤ f (1 / 4) ρ / (ρ * L ρ) by positivity)
  have hb₁ := mul_le_mul_of_nonneg_right hc₁ (show 0 ≤ f (1 / 4) ρ * U ρ (Y p ρ t) by positivity)
  have hb₂ := mul_le_mul_of_nonneg_right hc₂ (show 0 ≤ f (1 / 4) ρ * Y p ρ t ^ β * T (L ρ) (Y p ρ t) / L ρ by positivity)
  have hlom := mul_le_mul_of_nonneg_left hlo hε.le
  have hhim := mul_le_mul_of_nonneg_left hhi hε.le
  refine ⟨hCs, ?_⟩
  rw [W_linear N p β hρ ht (zero_lt_one.trans_le hs)]
  have h₁ := abs_sub (linear N p (f (1 / 4)) ρ) (epsilon β * linear N p (fun q => lower p q t) ρ)
  have h₂ := abs_sub (linear N p (f (1 / 4)) ρ - epsilon β * linear N p (fun q => lower p q t) ρ)
    (epsilon β * linear N p (fun q => upper p β q t) ρ)
  rw [abs_mul, abs_of_pos hε] at h₁ h₂
  have he : lower p ρ t = f (1 / 4) ρ * U ρ (Y p ρ t) := rfl
  rw [he] at hlom
  linear_combination h₂ + h₁ + hbase + hlom + hhim + hb₀ + hb₁ + hb₂

/-! Adapted scalar block from DoubleCriticalRatios.lean. -/
/-! Scalar quotient estimates for the double-critical profile. -/

/-- The common normalized quotient. -/
noncomputable def quotient (q a u v y E : ℝ) : ℝ := y * E / ((a + u + v) ^ q * (u + v))

/-- Replacing the two positive denominator factors by lower bounds. -/
theorem quotient_le {q a u v y E X Z : ℝ} (hq : 0 ≤ q)
    (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) (hy : 0 ≤ y) (hE : 0 ≤ E)
    (hX : 0 < X) (hZ : 0 < Z) (hXS : X ≤ a + u + v) (hZS : Z ≤ u + v) :
    quotient q a u v y E ≤ y * E / (X ^ q * Z) := by
  apply div_le_div_of_nonneg_left (mul_nonneg hy hE) (mul_pos (Real.rpow_pos_of_pos hX _) hZ)
  exact mul_le_mul (Real.rpow_le_rpow hX.le hXS hq) hZS hZ.le (by positivity)

/-- The common lower-contribution bound retains both denominator factors. -/
theorem quotient_lower_common {q a u v y : ℝ} (hq : 0 ≤ q)
    (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) (hy : 0 ≤ y) :
    quotient q a u v y u ≤ y * u / (u + v) ^ (q + 1) := by
  have hsum : 0 < u + v := add_pos hu hv
  have h := quotient_le hq ha hu hv hy hu.le hsum hsum (by linarith) le_rfl
  calc
    quotient q a u v y u ≤ y * u / ((u + v) ^ q * (u + v)) := h
    _ = y * u / (u + v) ^ (q + 1) := by
      rw [Real.rpow_add hsum, Real.rpow_one]

/-- The lower-correction quotient is controlled by either positive mode. -/
theorem quotient_lower {q a u v y : ℝ} (hq : 0 ≤ q)
    (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) (hy : 0 ≤ y) :
    quotient q a u v y u ≤ y / v ^ q ∧
      quotient q a u v y u ≤ y * u / v ^ (1 + q) := by
  have hcommon := quotient_lower_common hq ha hu hv hy
  have hsum : 0 < u + v := add_pos hu hv
  have hu_le_sum : u ≤ u + v := le_add_of_nonneg_right hv.le
  have hv_le_sum : v ≤ u + v := le_add_of_nonneg_left hu.le
  have hsum_pow : 0 < (u + v) ^ (q + 1) := Real.rpow_pos_of_pos hsum _
  have hmix : y * u / (u + v) ^ (q + 1) ≤ y / (u + v) ^ q := by
    calc
      y * u / (u + v) ^ (q + 1) ≤ y * (u + v) / (u + v) ^ (q + 1) := by
        apply div_le_div_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hu_le_sum hy
        · exact hsum_pow.le
      _ = y / (u + v) ^ q := by
        have hpow : (u + v) ^ (q + 1) = (u + v) ^ q * (u + v) := by
          rw [Real.rpow_add hsum, Real.rpow_one]
        rw [hpow]
        field_simp [hsum.ne']
  have hpow_small : v ^ q ≤ (u + v) ^ q :=
    Real.rpow_le_rpow hv.le hv_le_sum hq
  have hsmall : y / (u + v) ^ q ≤ y / v ^ q :=
    div_le_div_of_nonneg_left hy (Real.rpow_pos_of_pos hv q) hpow_small
  have hpow_large : v ^ (1 + q) ≤ (u + v) ^ (q + 1) := by
    calc
      v ^ (1 + q) = v ^ (q + 1) := by congr 1; ring
      _ ≤ (u + v) ^ (q + 1) :=
        Real.rpow_le_rpow hv.le hv_le_sum (by linarith)
  have hlarge : y * u / (u + v) ^ (q + 1) ≤ y * u / v ^ (1 + q) :=
    div_le_div_of_nonneg_left (mul_nonneg hy hu.le)
      (Real.rpow_pos_of_pos hv (1 + q)) hpow_large
  constructor
  · exact hcommon.trans (hmix.trans hsmall)
  · exact hcommon.trans hlarge

/-- The base quotient can use the lower correction in its time denominator. -/
theorem quotient_base {q a u v y : ℝ} (hq : 0 ≤ q)
    (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) (hy : 0 ≤ y) :
    quotient q a u v y a ≤ y * a ^ (1 - q) / u := by
  have h := quotient_le hq ha hu hv hy ha.le ha hu (by linarith) (by linarith)
  convert! h using 1
  rw [Real.rpow_sub ha, Real.rpow_one]
  ring

/-- In the other two regions the base quotient is no larger than the lower correction. -/
theorem quotient_base_le_lower {q a u v y : ℝ} (ha : 0 < a) (hu : 0 < u) (hv : 0 < v)
    (hy : 0 ≤ y) (hau : a ≤ u) : quotient q a u v y a ≤ quotient q a u v y u := by
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hau hy) (by positivity)

/-- The critical quotient uses the critical mode in both denominator factors. -/
theorem quotient_critical {q a u v y T : ℝ} (hq : 0 ≤ q)
    (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) (hy : 0 ≤ y) (hT : 0 < T) :
    quotient q a u v y (v / T) ≤ y / (T * v ^ q) := by
  have h := quotient_le hq ha hu hv hy (div_nonneg hv.le hT.le) hv hv (by linarith) (by linarith)
  convert! h using 1
  field_simp

/-- The critical identity converts v^q into y times the logarithmic factor. -/
theorem V_power {β q L y : ℝ} (hq : β * q = 1) (hL : 0 < L) (hy : 0 < y)
    (hT : 0 < T L y) :
    V β L y ^ q = y * (T L y / Real.sqrt L) ^ (2 * q) := by
  unfold V
  rw [Real.mul_rpow (Real.rpow_nonneg hy.le _) (sq_nonneg _),
    ← Real.rpow_mul hy.le, hq, Real.rpow_one, ← Real.rpow_natCast,
    ← Real.rpow_mul (div_pos hT (Real.sqrt_pos.mpr hL)).le]
  norm_num

/-- The logarithmic factor is at least one. -/
theorem Wfactor_one {L y : ℝ} (hL : 0 < L) (hy : 0 < y) (hy1 : y ≤ 1) :
    1 ≤ T L y / Real.sqrt L := by
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hL)).mpr
  unfold T
  linarith [Real.log_nonpos hy.le hy1]

/-- The lower quotient has the logarithmic bound used near the top face. -/
theorem lower_log_bound {β q ρ y : ℝ} (hq : 0 < q) (hβq : β * q = 1)
    (hρ : 1 < ρ) (hL : 1 ≤ L ρ) (hy : 0 < y) (hy1 : y ≤ 1) :
    quotient q (1 / (ρ * L ρ)) (U ρ y) (V β (L ρ) y) y (U ρ y) ≤
      (T (L ρ) y / Real.sqrt (L ρ)) ^ (-2 * q) := by
  have hr := zero_lt_one.trans hρ
  have hL0 := zero_lt_one.trans_le hL
  have hβ : 0 < β := by nlinarith only [hq, hβq]
  have hu := (U_bounds hρ.le hy hy1).1
  have hv := (V_bounds hβ hL hy hy1).1
  have hT : 0 < T (L ρ) y := by unfold T; have := Real.log_nonpos hy.le hy1; have := Real.sqrt_pos.mpr hL0; linarith
  have h := (quotient_lower (a := 1 / (ρ * L ρ)) hq.le (by positivity) hu hv hy.le).1
  rw [V_power hβq hL0 hy hT] at h
  have hw := div_pos hT (Real.sqrt_pos.mpr hL0)
  convert! h using 1
  rw [show -2 * q = -(2 * q) by ring, Real.rpow_neg hw.le]
  field_simp

/-- The critical quotient gains one additional factor T in its denominator. -/
theorem critical_log_bound {β q ρ y : ℝ} (hq : 0 < q) (hβq : β * q = 1)
    (hρ : 1 < ρ) (hL : 1 ≤ L ρ) (hy : 0 < y) (hy1 : y ≤ 1) :
    quotient q (1 / (ρ * L ρ)) (U ρ y) (V β (L ρ) y) y
      (V β (L ρ) y / T (L ρ) y) ≤ (L ρ) ^ (-(1 / 2 : ℝ)) := by
  have hr := zero_lt_one.trans hρ
  have hL0 := zero_lt_one.trans_le hL
  have hβ : 0 < β := by nlinarith only [hq, hβq]
  have hu := (U_bounds hρ.le hy hy1).1
  have hv := (V_bounds hβ hL hy hy1).1
  have hT : 0 < T (L ρ) y := by unfold T; have := Real.log_nonpos hy.le hy1; have := Real.sqrt_pos.mpr hL0; linarith
  have h := quotient_critical (a := 1 / (ρ * L ρ)) hq.le (by positivity) hu hv hy.le hT
  rw [V_power hβq hL0 hy hT] at h
  have hw := Wfactor_one hL0 hy hy1
  have hwp : 1 ≤ (T (L ρ) y / Real.sqrt (L ρ)) ^ (2 * q) := Real.one_le_rpow hw (by positivity)
  have hroot : Real.sqrt (L ρ) ≤ T (L ρ) y := by unfold T; linarith [Real.log_nonpos hy.le hy1]
  have hden : Real.sqrt (L ρ) ≤ T (L ρ) y * (T (L ρ) y / Real.sqrt (L ρ)) ^ (2 * q) :=
    hroot.trans (by nlinarith only [hwp, hT])
  have hi := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hL0) hden
  apply h.trans
  rw [Real.rpow_neg hL0.le]
  rw [Real.sqrt_eq_rpow] at hi ⊢
  convert! hi using 1 <;> field_simp

/-- The exact square of the lower correction. -/
theorem U_square {ρ y : ℝ} (hρ : 0 < ρ) (hy : 0 < y) : (U ρ y) ^ 2 = y / ρ := by
  unfold U
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le,
    ← Real.rpow_natCast, ← Real.rpow_mul hy.le]
  norm_num
  rw [Real.rpow_neg_one]
  ring

/-- At small y, the base quotient has the uniform radial decay. -/
theorem base_small_bound {β q ρ y : ℝ} (hq : 0 ≤ q) (hβ : 0 < β)
    (hρ : 1 < ρ) (hL : 1 ≤ L ρ) (hy : 0 < y) (hy1 : y ≤ 1)
    (hsmall : y ≤ 1 / ρ) :
    quotient q (1 / (ρ * L ρ)) (U ρ y) (V β (L ρ) y) y (1 / (ρ * L ρ)) ≤
      (ρ * L ρ) ^ (-(1 - q)) := by
  have hr := zero_lt_one.trans hρ
  have hL0 := zero_lt_one.trans_le hL
  have hu := (U_bounds hρ.le hy hy1).1
  have hv := (V_bounds hβ hL hy hy1).1
  have hyU : y ≤ U ρ y := by
    have hh := mul_le_mul_of_nonneg_left hsmall hy.le
    have hs := U_square hr hy
    have hh' : y ^ 2 ≤ y / ρ := by convert! hh using 1 <;> ring
    nlinarith only [hh', hs, hy, hu]
  have hb := quotient_base (a := 1 / (ρ * L ρ)) hq (by positivity) hu hv hy.le
  have he : (1 / (ρ * L ρ)) ^ (1 - q) = (ρ * L ρ) ^ (-(1 - q)) := by
    rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  rw [he] at hb
  apply hb.trans
  apply (div_le_iff₀ hu).mpr
  have hh := mul_le_mul_of_nonneg_right hyU (show 0 ≤ (ρ * L ρ) ^ (-(1 - q)) by positivity)
  nlinarith only [hh]

/-- Outside the small-y region the base contribution is bounded by the lower correction. -/
theorem base_large_bound {β q ρ y : ℝ} (hβ : 0 < β) (hρ : 1 < ρ) (hL : 1 ≤ L ρ)
    (hy : 0 < y) (hy1 : y ≤ 1) (hlarge : 1 / ρ ≤ y) :
    quotient q (1 / (ρ * L ρ)) (U ρ y) (V β (L ρ) y) y (1 / (ρ * L ρ)) ≤
      quotient q (1 / (ρ * L ρ)) (U ρ y) (V β (L ρ) y) y (U ρ y) := by
  have hr := zero_lt_one.trans hρ
  have hL0 := zero_lt_one.trans_le hL
  have hu := (U_bounds hρ.le hy hy1).1
  have hv := (V_bounds hβ hL hy hy1).1
  apply quotient_base_le_lower (by positivity) hu hv hy.le
  have ha : 1 / (ρ * L ρ) ≤ 1 / ρ := by
    apply one_div_le_one_div_of_le hr
    nlinarith only [hL, hr]
  have hU : 1 / ρ ≤ U ρ y := by
    have hs := U_square hr hy
    have hh := div_le_div_of_nonneg_right hlarge hr.le
    have hi : 0 < 1 / ρ := by positivity
    have hh' : (1 / ρ) ^ 2 ≤ y / ρ := by convert! hh using 1; ring
    nlinarith only [hs, hh', hi, hu]
  exact ha.trans hU

/-- In the large-y region the lower quotient has an inverse-power bound. -/
theorem lower_power_bound {β q ρ y : ℝ} (hq : 0 < q) (hβq : β * q = 1)
    (hρ : 1 < ρ) (hL : 1 ≤ L ρ) (hy : 0 < y) (hy1 : y ≤ 1) :
    quotient q (1 / (ρ * L ρ)) (U ρ y) (V β (L ρ) y) y (U ρ y) ≤
      ρ ^ (-(1 / 2 : ℝ)) * y ^ (1 / 2 - β) := by
  have hr := zero_lt_one.trans hρ
  have hL0 := zero_lt_one.trans_le hL
  have hβ : 0 < β := by nlinarith only [hq, hβq]
  have hu := (U_bounds hρ.le hy hy1).1
  have hv := (V_bounds hβ hL hy hy1).1
  have hT : 0 < T (L ρ) y := by unfold T; have := Real.log_nonpos hy.le hy1; have := Real.sqrt_pos.mpr hL0; linarith
  have hw := Wfactor_one hL0 hy hy1
  have hvq := V_power hβq hL0 hy hT
  have hV : y ^ β ≤ V β (L ρ) y := by
    unfold V
    have hsq : 1 ≤ (T (L ρ) y / Real.sqrt (L ρ)) ^ 2 := by nlinarith only [hw]
    simpa using mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hy.le β)
  have hvqy : y ≤ V β (L ρ) y ^ q := by
    rw [hvq]
    have hh := Real.one_le_rpow hw (show 0 ≤ 2 * q by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hh hy.le]
  have hpow : y ^ (β + 1) ≤ V β (L ρ) y ^ (1 + q) := by
    rw [Real.rpow_add hy, Real.rpow_one, Real.rpow_add hv, Real.rpow_one]
    exact mul_le_mul hV hvqy hy.le hv.le
  have h := (quotient_lower (a := 1 / (ρ * L ρ)) hq.le (by positivity) hu hv hy.le).2
  apply h.trans
  have hh := div_le_div_of_nonneg_left (mul_pos hy hu).le (Real.rpow_pos_of_pos hy (β + 1)) hpow
  convert! hh using 1
  unfold U
  calc
    _ = ρ ^ (-(1 / 2 : ℝ)) * (y ^ (1 / 2 - β)) := rfl
    _ = y * (ρ ^ (-(1 / 2 : ℝ)) * y ^ (1 / 2 : ℝ)) / y ^ (β + 1) := by
      rw [show (1 / 2 : ℝ) - β = (1 / 2 + 1) - (β + 1) by ring,
        Real.rpow_sub hy, Real.rpow_add_one hy.ne']
      ring

/-! Adapted scalar block from DoubleCriticalDecay.lean. -/
/-! Decay of the single double-critical majorant, independent of time. -/

/-- The majorant obtained after the three scalar regions are combined. -/
noncomputable def majorant (n : ℕ) (p q ρ : ℝ) : ℝ :=
  (Real.log ρ) ^ (-p / 4) + 2 * (4 * (n : ℝ) ^ 2) ^ q * (Real.log ρ) ^ (-3 * q / 4) +
    (Real.log ρ) ^ (q / 4) * (ρ * Real.log ρ) ^ (-(p - 1)) +
      2 * (Real.log ρ) ^ (q / 4) * ρ ^ (-(1 / 4 : ℝ))

/-- Rewriting in L=log rho exposes the two exponentially decaying terms. -/
theorem majorant_logarithmic (n : ℕ) (p q : ℝ) {ρ : ℝ} (hρ : 1 < ρ) :
    majorant n p q ρ =
      (Real.log ρ) ^ (-p / 4) + 2 * (4 * (n : ℝ) ^ 2) ^ q * (Real.log ρ) ^ (-3 * q / 4) +
        (Real.log ρ) ^ (q / 4 - (p - 1)) * Real.exp (-(p - 1) * Real.log ρ) +
          2 * ((Real.log ρ) ^ (q / 4) * Real.exp (-(1 / 4 : ℝ) * Real.log ρ)) := by
  have hr : 0 < ρ := zero_lt_one.trans hρ
  have hL : 0 < Real.log ρ := Real.log_pos hρ
  have hpow (a : ℝ) : ρ ^ a = Real.exp (a * Real.log ρ) := by
    rw [Real.rpow_def_of_pos hr, mul_comm]
  unfold majorant
  rw [Real.mul_rpow hr.le hL.le]
  have he : Real.log ρ ^ (q / 4) * (ρ ^ (-(p - 1)) * Real.log ρ ^ (-(p - 1))) =
      Real.log ρ ^ (q / 4 - (p - 1)) * Real.exp (-(p - 1) * Real.log ρ) := by
    calc
      _ = (Real.log ρ ^ (q / 4) * Real.log ρ ^ (-(p - 1))) * ρ ^ (-(p - 1)) := by ring
      _ = _ := by rw [← Real.rpow_add hL, hpow]; rfl
  rw [he, hpow]
  ring

/-- Every term of the uniform majorant tends to zero. -/
theorem majorant_tendsto (n : ℕ) {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    Tendsto (majorant n p q) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun L : ℝ => L ^ (-p / 4)) atTop (𝓝 0) := by
    convert! tendsto_rpow_neg_atTop (show 0 < p / 4 by linarith) using 1
    ext L
    congr 1
    ring
  have h₂ : Tendsto (fun L : ℝ => 2 * (4 * (n : ℝ) ^ 2) ^ q * L ^ (-3 * q / 4)) atTop (𝓝 0) := by
    convert! (tendsto_rpow_neg_atTop (show 0 < 3 * q / 4 by positivity)).const_mul
      (2 * (4 * (n : ℝ) ^ 2) ^ q) using 1
    · ext L
      congr 2
      ring
    · simp
  have h₃ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q / 4 - (p - 1)) (p - 1) (by linarith : 0 < p - 1)
  have h₄ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q / 4) (1 / 4) (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 2
  have h := (((h₁.add h₂).add h₃).add h₄).comp Real.tendsto_log_atTop
  simp only [add_zero, mul_zero, Function.comp_def] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with ρ hρ
  exact (majorant_logarithmic n p q hρ).symm

/-- The final radius cutoff depends on the dimension and tolerance, never on y. -/
theorem majorant_uniform (n : ℕ) {p q K δ R₀ : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hδ : 0 < δ) :
    ∃ R : ℝ, R₀ ≤ R ∧ 1 < R ∧ ∀ ρ ≥ R, K * majorant n p q ρ ≤ δ := by
  have hlim : Tendsto (fun ρ => K * majorant n p q ρ) atTop (𝓝 0) := by
    simpa only [mul_zero] using (majorant_tendsto n hp hq).const_mul K
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨max R₀ (max 2 R), le_max_left _ _, ?_, ?_⟩
  · exact (by norm_num : (1 : ℝ) < 2).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  · intro ρ hρ
    exact (hR ρ (((le_max_right _ _).trans (le_max_right _ _)).trans hρ)).le

/-! Adapted scalar block from DoubleCriticalRegions.lean. -/
/-! The three scalar regions and their common majorant. -/

/-- Small y forces the logarithmic factor to grow at least as sqrt(log rho). -/
theorem logarithmic_region {c q ρ y : ℝ} (hc : 0 < c) (hq : 0 < q)
    (hρ : 1 < ρ) (hy : 0 < y) (hcut : y ≤ ρ ^ (-c)) :
    (T (L ρ) y / Real.sqrt (L ρ)) ^ (-2 * q) ≤ c ^ (-2 * q) * (L ρ) ^ (-q) := by
  have hr := zero_lt_one.trans hρ
  have hL : 0 < L ρ := Real.log_pos hρ
  have hsqrt := Real.sqrt_pos.mpr hL
  have hlog := Real.log_le_log hy hcut
  rw [Real.log_rpow hr] at hlog
  have hs : c * L ρ ≤ 1 - Real.log y := by dsimp [L]; linarith
  have hW : c * Real.sqrt (L ρ) ≤ T (L ρ) y / Real.sqrt (L ρ) := by
    apply (le_div_iff₀ hsqrt).mpr
    have he : c * Real.sqrt (L ρ) * Real.sqrt (L ρ) = c * L ρ := by
      calc
        _ = c * (Real.sqrt (L ρ)) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hL.le]
    rw [he]
    unfold T
    linarith only [hs, hsqrt]
  have h := Real.rpow_le_rpow_of_nonpos (mul_pos hc hsqrt) hW (show -2 * q ≤ 0 by linarith)
  apply h.trans_eq
  rw [Real.mul_rpow hc.le hsqrt.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]
  congr 2
  ring

/-- The exact coefficient from the middle region. -/
theorem region_constant {n : ℕ} (hn : 0 < n) (q : ℝ) :
    (1 / (2 * (n : ℝ))) ^ (-2 * q) = (4 * (n : ℝ) ^ 2) ^ q := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_mul,
    neg_neg, Real.rpow_mul (by positivity : 0 ≤ 2 * (n : ℝ)), Real.rpow_ofNat]
  congr 1
  ring

/-- The lower correction is uniformly controlled by the small/middle and large-y estimates. -/
theorem lower_regions {n : ℕ} (hn : 2 ≤ n) {q ρ y : ℝ} (hq : 0 < q)
    (hβq : (((n : ℝ) + 1) / 2) * q = 1) (hρ : 1 < ρ) (hL : 1 ≤ L ρ)
    (hy : 0 < y) (hy1 : y ≤ 1) :
    quotient q (1 / (ρ * L ρ)) (U ρ y) (V (((n : ℝ) + 1) / 2) (L ρ) y) y (U ρ y) ≤
      (4 * (n : ℝ) ^ 2) ^ q * (L ρ) ^ (-q) + ρ ^ (-(1 / 4 : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr := zero_lt_one.trans hρ
  have hL0 := zero_lt_one.trans_le hL
  let c : ℝ := 1 / (2 * (n : ℝ))
  have hc : 0 < c := by unfold c; positivity
  by_cases hs : y ≤ ρ ^ (-c)
  · have hh := (lower_log_bound hq hβq hρ hL hy hy1).trans (logarithmic_region hc hq hρ hy hs)
    rw [show c ^ (-2 * q) = (4 * (n : ℝ) ^ 2) ^ q from region_constant (by omega) q] at hh
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  · have h := lower_power_bound hq hβq hρ hL hy hy1
    have hexp : (1 / 2 : ℝ) - ((n : ℝ) + 1) / 2 = -(n : ℝ) / 2 := by ring
    rw [hexp] at h
    have hh := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr (-c)) (le_of_not_ge hs) (show -(n : ℝ) / 2 ≤ 0 by linarith)
    rw [← Real.rpow_mul hr.le] at hh
    have hcEq : -c * (-(n : ℝ) / 2) = 1 / 4 := by dsimp [c]; field_simp; ring
    rw [hcEq] at hh
    have hm := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hr.le (-(1 / 2 : ℝ)))
    rw [← Real.rpow_add hr] at hm
    norm_num at hm
    exact (h.trans hm).trans (le_add_of_nonneg_left (by positivity))

/-- The first region controls the base term directly; in the other two it is absorbed by U. -/
theorem base_regions {n : ℕ} (hn : 2 ≤ n) {q ρ y : ℝ} (hq : 0 < q)
    (hβq : (((n : ℝ) + 1) / 2) * q = 1) (hρ : 1 < ρ) (hL : 1 ≤ L ρ)
    (hy : 0 < y) (hy1 : y ≤ 1) :
    quotient q (1 / (ρ * L ρ)) (U ρ y) (V (((n : ℝ) + 1) / 2) (L ρ) y) y (1 / (ρ * L ρ)) ≤
      (ρ * L ρ) ^ (-(1 - q)) + ((4 * (n : ℝ) ^ 2) ^ q * (L ρ) ^ (-q) + ρ ^ (-(1 / 4 : ℝ))) := by
  have hβ : 0 < ((n : ℝ) + 1) / 2 := by positivity
  have hr := zero_lt_one.trans hρ
  have hL0 := zero_lt_one.trans_le hL
  by_cases hs : y ≤ 1 / ρ
  · exact (base_small_bound hq.le hβ hρ hL hy hy1 hs).trans (le_add_of_nonneg_right (by positivity))
  · exact ((base_large_bound hβ hρ hL hy hy1 (le_of_not_ge hs)).trans
      (lower_regions hn hq hβq hρ hL hy hy1)).trans (le_add_of_nonneg_left (by positivity))

/-- The proposed majorant is exactly the sum of the uniform scalar bounds. -/
theorem majorant_factored (n : ℕ) (p : ℝ) {ρ : ℝ} (hρ : 1 < ρ) :
    majorant n p (2 - p) ρ = (L ρ) ^ ((2 - p) / 4) *
      ((ρ * L ρ) ^ (-(1 - (2 - p))) +
        2 * ((4 * (n : ℝ) ^ 2) ^ (2 - p) * (L ρ) ^ (-(2 - p)) + ρ ^ (-(1 / 4 : ℝ))) +
          (L ρ) ^ (-(1 / 2 : ℝ))) := by
  have hL : 0 < L ρ := Real.log_pos hρ
  have he₁ : (L ρ) ^ ((2 - p) / 4) * (L ρ) ^ (-(2 - p)) = (L ρ) ^ (-3 * (2 - p) / 4) := by
    rw [← Real.rpow_add hL]; congr 1; ring
  have he₂ : (L ρ) ^ ((2 - p) / 4) * (L ρ) ^ (-(1 / 2 : ℝ)) = (L ρ) ^ (-p / 4) := by
    rw [← Real.rpow_add hL]; congr 1; ring
  have he : -(1 - (2 - p)) = -(p - 1) := by ring
  unfold majorant
  change _ = _
  dsimp only [L] at he₁ he₂ ⊢
  rw [he]
  linear_combination -2 * (4 * (n : ℝ) ^ 2) ^ (2 - p) * he₁ - he₂

/-- One bound covers all three scalar regions and is independent of y. -/
theorem three_region_bound {n : ℕ} (hn : 2 ≤ n) {p ρ y : ℝ} (hp2 : p < 2)
    (hβq : (((n : ℝ) + 1) / 2) * (2 - p) = 1) (hρ : 1 < ρ) (hL : 1 ≤ L ρ)
    (hy : 0 < y) (hy1 : y ≤ 1) :
    (L ρ) ^ ((2 - p) / 4) *
      (quotient (2 - p) (1 / (ρ * L ρ)) (U ρ y) (V (((n : ℝ) + 1) / 2) (L ρ) y) y (1 / (ρ * L ρ)) +
        quotient (2 - p) (1 / (ρ * L ρ)) (U ρ y) (V (((n : ℝ) + 1) / 2) (L ρ) y) y (U ρ y) +
        quotient (2 - p) (1 / (ρ * L ρ)) (U ρ y) (V (((n : ℝ) + 1) / 2) (L ρ) y) y
          (V (((n : ℝ) + 1) / 2) (L ρ) y / T (L ρ) y)) ≤ majorant n p (2 - p) ρ := by
  have hq : 0 < 2 - p := by linarith
  have h₀ := base_regions hn hq hβq hρ hL hy hy1
  have h₁ := lower_regions hn hq hβq hρ hL hy hy1
  have h₂ := critical_log_bound hq hβq hρ hL hy hy1
  rw [majorant_factored n p hρ]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Real.log_pos hρ).le _)
  linarith only [h₀, h₁, h₂]

/-! Adapted scalar block from DoubleCriticalResidual.lean. -/
/-! The scalar double-critical estimates imply a uniform PDE residual cutoff. -/

/-- Coefficient in the normalized spatial/time ratio. -/
noncomputable def K (N p β : ℝ) : ℝ := Cs N p β * cr p β ^ (p - 2) / ct β

/-- The critical spatial term equals V/T. -/
theorem critical_term (β : ℝ) {L y : ℝ} (hL : 0 < L) (hT : T L y ≠ 0) :
    y ^ β * T L y / L = V β L y / T L y := by
  unfold V
  have hs := Real.sqrt_pos.mpr hL
  field_simp [hs.ne', hL.ne', hT]
  rw [Real.sq_sqrt hL.le]

/-- The actual scalar spatial/time ratio is bounded by the three-region majorant. -/
theorem W_ratio_bound {n : ℕ} (hn : 2 ≤ n) {p ρ t : ℝ}
    (hp : p = critical n) (hcut : Rd p (((n : ℝ) + 1) / 2) ≤ ρ)
    (ht : 0 < -t) (hy1 : Y p ρ t ≤ 1) :
    0 < K n p (((n : ℝ) + 1) / 2) ∧
    Real.exp (p * ρ) * |deriv (fun q => W p (((n : ℝ) + 1) / 2) q t) ρ| ^ (p - 2) *
        |linear n p (fun q => W p (((n : ℝ) + 1) / 2) q t) ρ| /
          deriv (fun τ => W p (((n : ℝ) + 1) / 2) ρ τ) t ≤ K n p (((n : ℝ) + 1) / 2) * majorant n p (2 - p) ρ := by
  let β := ((n : ℝ) + 1) / 2
  have hβ : 0 < β := by dsimp [β]; positivity
  obtain ⟨hp1, hp2, hq, hcrit⟩ := critical_bounds hn
  rw [← hp] at hp1 hp2 hq hcrit
  have hβq : β * (2 - p) = 1 := by dsimp [β]; nlinarith only [hq]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hNp : p ≤ (n : ℝ) := by linarith
  obtain ⟨hρ, hL, hroot, hcutU, hcutV⟩ := Rd_bounds hcut
  have hr := zero_lt_one.trans hρ
  have hL0 := zero_lt_one.trans_le hL
  have hy := Y_pos p ρ ht
  have hf : 0 < f (1 / 4) ρ := Real.rpow_pos_of_pos hL0 _
  have hu := (U_bounds hρ.le hy hy1).1
  have hv := (V_bounds hβ hL hy hy1).1
  obtain ⟨hct, hcr, htime, hgrad⟩ := first_derivative_bounds (by linarith : 0 < p) hβ hρ hL ht hy1 hroot hcutU hcutV
  obtain ⟨hCs, hspatial⟩ := spatial_bound hp1 hNp hβ hcrit hρ hL ht hy1
  obtain ⟨htime0, hgrad0⟩ := W_derivative_signs (by linarith : 0 < p) hβ hcut ht hy1
  have hD : 0 < -deriv (fun q => W p β q t) ρ := neg_pos.mpr hgrad0
  have hK : 0 < K n p β := by unfold K; positivity
  have hT : 0 < T (L ρ) (Y p ρ t) := by change 0 < Real.sqrt (L ρ) + s p ρ t; unfold s; have := Real.log_nonpos hy.le hy1; have := Real.sqrt_pos.mpr hL0; linarith
  have hsum : 0 < 1 / (ρ * L ρ) + U ρ (Y p ρ t) + V β (L ρ) (Y p ρ t) := by positivity
  have hden : 0 < ct β * f (1 / 4) ρ * Real.exp (p * ρ) * (U ρ (Y p ρ t) + V β (L ρ) (Y p ρ t)) / Y p ρ t := by positivity
  have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos (mul_pos hcr hf) hsum) hgrad (show p - 2 ≤ 0 by linarith)
  have hnum := mul_le_mul hpow hspatial (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have hnum' := mul_le_mul_of_nonneg_left hnum (Real.exp_pos (p * ρ)).le
  have hh := (div_le_div_of_nonneg_left (show 0 ≤ Real.exp (p * ρ) * ((-deriv (fun q => W p β q t) ρ) ^ (p - 2) *
    |linear n p (fun q => W p β q t) ρ|) by positivity) hden htime).trans
      (div_le_div_of_nonneg_right hnum' hden.le)
  have hE := critical_term β hL0 hT.ne'
  rw [hE] at hh
  have heq : Real.exp (p * ρ) *
      ((cr p β * f (1 / 4) ρ * (1 / (ρ * L ρ) + U ρ (Y p ρ t) + V β (L ρ) (Y p ρ t))) ^ (p - 2) *
        (Cs n p β * f (1 / 4) ρ * (1 / (ρ * L ρ) + U ρ (Y p ρ t) + V β (L ρ) (Y p ρ t) / T (L ρ) (Y p ρ t)))) /
      (ct β * f (1 / 4) ρ * Real.exp (p * ρ) * (U ρ (Y p ρ t) + V β (L ρ) (Y p ρ t)) / Y p ρ t) =
      K n p β * (L ρ) ^ ((2 - p) / 4) *
        (quotient (2 - p) (1 / (ρ * L ρ)) (U ρ (Y p ρ t)) (V β (L ρ) (Y p ρ t)) (Y p ρ t) (1 / (ρ * L ρ)) +
          quotient (2 - p) (1 / (ρ * L ρ)) (U ρ (Y p ρ t)) (V β (L ρ) (Y p ρ t)) (Y p ρ t) (U ρ (Y p ρ t)) +
          quotient (2 - p) (1 / (ρ * L ρ)) (U ρ (Y p ρ t)) (V β (L ρ) (Y p ρ t)) (Y p ρ t)
            (V β (L ρ) (Y p ρ t) / T (L ρ) (Y p ρ t))) := by
    rw [Real.mul_rpow (mul_pos hcr hf).le hsum.le, Real.mul_rpow hcr.le hf.le]
    have hfPow : f (1 / 4) ρ ^ (p - 2) = (L ρ) ^ ((2 - p) / 4) := by
      unfold f
      rw [← Real.rpow_mul hL0.le]
      congr 1
      ring
    rw [hfPow, show (1 / (ρ * L ρ) + U ρ (Y p ρ t) + V β (L ρ) (Y p ρ t)) ^ (p - 2) =
      ((1 / (ρ * L ρ) + U ρ (Y p ρ t) + V β (L ρ) (Y p ρ t)) ^ (2 - p))⁻¹ by
        rw [show p - 2 = -(2 - p) by ring, Real.rpow_neg hsum.le]]
    dsimp [K, quotient]
    field_simp
  refine ⟨hK, ?_⟩
  rw [abs_of_neg hgrad0, mul_assoc]
  apply hh.trans
  rw [heq]
  have hm := mul_le_mul_of_nonneg_left (three_region_bound hn hp2 hβq hρ hL hy hy1) hK.le
  convert! hm using 1
  ring

/-! The space-time profile and its closed-cusp extension. These profile
blocks follow donor commit `e0a0e55b3934b70929110985784dc407477af8d3`,
`formal/SodaCan/Singular/DoubleCriticalBoundary.lean`: `profile`, `V_zero`,
`V_continuousWithinAt`, `W_bounds_closed`, `profile_smooth`, `profile_zero`,
`profile_continuous`, and `W_smooth` (adapted as `W_contDiffAt_two` below).
The native profile retains the donor's closed-cusp argument and replaces its
smoothness statement by the corresponding ambient `ContDiffAt` result. -/

/-- The double-critical profile on the space-time cusp. -/
noncomputable def profile {n : ℕ} (p β : ℝ)
    (z : PParabolic.Space n × ℝ) : ℝ :=
  W p β (-Real.log (PParabolic.spatialLength z.1)) z.2

/-- The logarithmic correction vanishes on the top face. -/
theorem V_zero {β : ℝ} (hβ : 0 < β) (L : ℝ) : V β L 0 = 0 := by
  simp [V, Real.zero_rpow hβ.ne']

/-- The logarithmic correction extends continuously to the top face when the
other positive coordinate is bounded below by one. -/
theorem V_continuousWithinAt {α : Type*} [TopologicalSpace α]
    {D : Set α} {x : α} {l y : α → ℝ} {β : ℝ} (hβ : 0 < β)
    (hl : ContinuousWithinAt l D x) (hy : ContinuousWithinAt y D x)
    (hlx : 1 ≤ l x) (_hyx : 0 ≤ y x)
    (hD : ∀ z ∈ D, 1 ≤ l z ∧ 0 ≤ y z) :
    ContinuousWithinAt (fun z => V β (l z) (y z)) D x := by
  by_cases hz : y x = 0
  · change Tendsto (fun z => V β (l z) (y z)) (𝓝[D] x)
      (𝓝 (V β (l x) (y x)))
    rw [hz, V_zero hβ]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨η, hη, hb⟩ := V_uniform_top hβ (half_pos hε)
    have hyη : ∀ᶠ z in 𝓝[D] x, y z < η :=
      hy.eventually (gt_mem_nhds (by rw [hz]; exact hη))
    filter_upwards [hyη, eventually_mem_nhdsWithin] with z hzη hzD
    have hyz := (hD z hzD).2
    have hVz : 0 ≤ V β (l z) (y z) := by unfold V; positivity
    have hbound : V β (l z) (y z) ≤ ε / 2 := by
      by_cases he : y z = 0
      · rw [he, V_zero hβ]
        positivity
      · exact hb (l z) (hD z hzD).1 (y z)
          (lt_of_le_of_ne hyz (Ne.symm he)) hzη.le
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hVz] using
      hbound.trans_lt (half_lt_self hε)
  · have hl0 : 0 < l x := zero_lt_one.trans_le hlx
    have hys : ContinuousWithinAt (fun z => T (l z) (y z)) D x :=
      hl.sqrt.add (continuousWithinAt_const.sub (hy.log hz))
    exact (hy.rpow_const (Or.inr hβ.le)).mul
      ((hys.div hl.sqrt (Real.sqrt_pos.mpr hl0).ne').pow 2)

/-- The profile bounds hold on both time faces. -/
theorem W_bounds_closed {p β ρ t : ℝ} (hβ : 0 < β) (hρ : 1 < ρ)
    (hL : 1 ≤ L ρ) (hy : 0 ≤ Y p ρ t) (hy1 : Y p ρ t ≤ 1) :
    f (1 / 4) ρ / 2 ≤ W p β ρ t ∧ W p β ρ t ≤ f (1 / 4) ρ := by
  by_cases he : Y p ρ t = 0
  · have hf : 0 < f (1 / 4) ρ :=
      Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
    have hw : W p β ρ t = f (1 / 4) ρ := by
      simp only [W, he, V_zero hβ, U,
        Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero,
        sub_zero, mul_one]
    rw [hw]
    exact ⟨by linarith, le_rfl⟩
  · have ht : 0 < -t :=
      (mul_pos_iff_of_pos_right (Real.exp_pos (p * ρ))).mp
        (lt_of_le_of_ne hy (Ne.symm he))
    exact W_bounds hβ hρ hL ht hy1

/-- The space-time profile is smooth at every nonzero interior point beyond
the logarithmic cutoff. -/
private theorem profile_contDiffAt_two {n : ℕ} {p β : ℝ} (_hp : 0 < p)
    {z : PParabolic.Space n × ℝ}
    (hr : 0 < PParabolic.spatialLength z.1)
    (hρ : 1 < -Real.log (PParabolic.spatialLength z.1))
    (ht : 0 < -z.2) : ContDiffAt ℝ 2 (profile (n := n) p β) z := by
  have hvecne : PParabolic.HilbertVec.ofVec z.1 ≠ 0 := by
    intro h
    have hh := congrArg (fun x : PParabolic.HilbertVec n => ‖x‖) h
    rw [norm_zero, ← PParabolic.Analysis.spatialLength_eq_norm] at hh
    exact hr.ne' hh
  have hlen : ContDiffAt ℝ 2
      (fun w : PParabolic.Space n × ℝ => PParabolic.spatialLength w.1) z := by
    have hv : ContDiffAt ℝ 2
        (fun w : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec w.1) z :=
      ((PParabolic.HilbertVec.ofVecL n).contDiff.comp contDiff_fst).contDiffAt
    simpa only [PParabolic.Analysis.spatialLength_eq_norm] using hv.norm ℝ hvecne
  have hrho : ContDiffAt ℝ 2
      (fun w : PParabolic.Space n × ℝ => -Real.log
        (PParabolic.spatialLength w.1)) z :=
    (hlen.log hr.ne').neg
  have hL : 0 < L (-Real.log (PParabolic.spatialLength z.1)) :=
    Real.log_pos hρ
  have hρ0 : 0 < -Real.log (PParabolic.spatialLength z.1) :=
    zero_lt_one.trans hρ
  have hy : 0 < Y p (-Real.log (PParabolic.spatialLength z.1)) z.2 :=
    Y_pos p (-Real.log (PParabolic.spatialLength z.1)) ht
  have hyc : ContDiffAt ℝ 2
      (fun w : PParabolic.Space n × ℝ =>
        Y p (-Real.log (PParabolic.spatialLength w.1)) w.2) z := by
    unfold Y
    exact contDiffAt_snd.neg.mul
      ((contDiffAt_const.mul hrho).exp)
  have hLc : ContDiffAt ℝ 2
      (fun w : PParabolic.Space n × ℝ =>
        L (-Real.log (PParabolic.spatialLength w.1))) z := hrho.log hρ0.ne'
  have hU : ContDiffAt ℝ 2
      (fun w : PParabolic.Space n × ℝ =>
        U (-Real.log (PParabolic.spatialLength w.1))
          (Y p (-Real.log (PParabolic.spatialLength w.1)) w.2)) z :=
    (hrho.rpow_const_of_ne (p := -(1 / 2 : ℝ)) hρ0.ne').mul
      (hyc.rpow_const_of_ne (p := 1 / 2) hy.ne')
  have hsqrt : ContDiffAt ℝ 2
      (fun w : PParabolic.Space n × ℝ =>
        Real.sqrt (L (-Real.log (PParabolic.spatialLength w.1)))) z :=
    hLc.sqrt hL.ne'
  have hT : ContDiffAt ℝ 2
      (fun w : PParabolic.Space n × ℝ =>
        T (L (-Real.log (PParabolic.spatialLength w.1)))
          (Y p (-Real.log (PParabolic.spatialLength w.1)) w.2)) z :=
    hsqrt.add (contDiffAt_const.sub (hyc.log hy.ne'))
  have hV : ContDiffAt ℝ 2
      (fun w : PParabolic.Space n × ℝ =>
        V β (L (-Real.log (PParabolic.spatialLength w.1)))
          (Y p (-Real.log (PParabolic.spatialLength w.1)) w.2)) z :=
    (hyc.rpow_const_of_ne (p := β) hy.ne').mul
      ((hT.div hsqrt (Real.sqrt_pos.mpr hL).ne').pow 2)
  change ContDiffAt ℝ 2 (fun w : PParabolic.Space n × ℝ =>
    f (1 / 4) (-Real.log (PParabolic.spatialLength w.1)) *
      (1 - epsilon β * U (-Real.log (PParabolic.spatialLength w.1))
          (Y p (-Real.log (PParabolic.spatialLength w.1)) w.2) -
        epsilon β * V β (L (-Real.log (PParabolic.spatialLength w.1)))
          (Y p (-Real.log (PParabolic.spatialLength w.1)) w.2))) z
  simpa only [f, epsilon] using
    (hLc.rpow_const_of_ne (p := -(1 / 4 : ℝ)) hL.ne').mul
    (((contDiffAt_const (c := (1 : ℝ))).sub
        ((contDiffAt_const (c := epsilon β)).mul hU)).sub
      ((contDiffAt_const (c := epsilon β)).mul hV))

/-- The totalized profile takes value zero at the cusp vertex. -/
theorem profile_zero {n : ℕ} (p β : ℝ) :
    profile (n := n) p β (0 : PParabolic.Space n × ℝ) = 0 := by
  simp [profile, W, f, L, PParabolic.Analysis.spatialLength_eq_norm]

private theorem log_radius_cutoff {r R : ℝ} (hr : 0 < r)
    (hcut : r ≤ Real.exp (-R)) : R ≤ -Real.log r := by
  have hlog := (Real.log_le_iff_le_exp hr).2 hcut
  linarith

/-- On the closed unit cusp beyond a cutoff, the profile is bounded by the
decaying radial factor, including at the top face. -/
private theorem profile_bounds_on_closed {n : ℕ} {p β R : ℝ}
    (hn : 2 ≤ n) (hp : 0 < p) (hβ : 0 < β) (hR : 0 < R)
    (hRcut : Rd p β ≤ R)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ closure (PParabolic.Examples.cuspDomain (n := n) p 1))
    (hcut : PParabolic.spatialLength z.1 ≤ Real.exp (-R))
    (hne : z ≠ 0) :
    f (1 / 4) (-Real.log (PParabolic.spatialLength z.1)) / 2 ≤
        profile p β z ∧
      profile p β z ≤ f (1 / 4) (-Real.log (PParabolic.spatialLength z.1)) := by
  have hc := StrictSingularEndpoint.closed_coordinates hn hp hz hne
  have hρcut := log_radius_cutoff hc.1 hcut
  have hρ := hR.trans_le hρcut
  obtain ⟨_, hL, _, _⟩ := Rd_bounds (hRcut.trans hρcut)
  exact W_bounds_closed hβ (by linarith) hL hc.2.1 hc.2.2

set_option maxHeartbeats 2000000 in
private theorem profile_continuous_nonzero {n : ℕ} {p β R : ℝ}
    (hn : 2 ≤ n) (hp : 0 < p) (hβ : 0 < β) (hR : Rd p β ≤ R)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ closure (PParabolic.Examples.cuspDomain (n := n) p 1))
    (hcut : PParabolic.spatialLength z.1 ≤ Real.exp (-R)) (hne : z ≠ 0) :
    ContinuousWithinAt (profile (n := n) p β)
      (closure (PParabolic.Examples.cuspDomain (n := n) p 1) ∩
        {w | PParabolic.spatialLength w.1 ≤ Real.exp (-R)}) z := by
  have hc := StrictSingularEndpoint.closed_coordinates hn hp hz hne
  have hρcut := log_radius_cutoff hc.1 hcut
  have hρ : 0 < -Real.log (PParabolic.spatialLength z.1) := by
    have hRd : 0 < Rd p β := by unfold Rd; positivity
    exact hRd.trans_le (hR.trans hρcut)
  have hL : 1 ≤ L (-Real.log (PParabolic.spatialLength z.1)) :=
    (Rd_bounds (hR.trans hρcut)).2.1
  have hlen : ContinuousAt PParabolic.spatialLength z.1 :=
    PParabolic.Analysis.continuous_spatialLength.continuousAt
  have hspatial : ContinuousAt
      (fun w : PParabolic.Space n × ℝ => PParabolic.spatialLength w.1) z :=
    hlen.comp continuous_fst.continuousAt
  have hρfun : ContinuousAt
      (fun w : PParabolic.Space n × ℝ => -Real.log (PParabolic.spatialLength w.1)) z :=
    (hspatial.log hc.1.ne').neg
  have hLfun : ContinuousAt
      (fun w : PParabolic.Space n × ℝ => L (-Real.log (PParabolic.spatialLength w.1))) z :=
    hρfun.log hρ.ne'
  have hyfun : ContinuousAt
      (fun w : PParabolic.Space n × ℝ =>
        Y p (-Real.log (PParabolic.spatialLength w.1)) w.2) z :=
    continuous_snd.continuousAt.neg.mul
      (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul hρfun))
  have hu : ContinuousAt
      (fun w : PParabolic.Space n × ℝ =>
        U (-Real.log (PParabolic.spatialLength w.1))
          (Y p (-Real.log (PParabolic.spatialLength w.1)) w.2)) z :=
    (hρfun.rpow_const (Or.inl hρ.ne')).mul
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.comp hyfun)
  let D := closure (PParabolic.Examples.cuspDomain (n := n) p 1) ∩
    {w | PParabolic.spatialLength w.1 ≤ Real.exp (-R)}
  have hV : ContinuousWithinAt
      (fun w : PParabolic.Space n × ℝ =>
        V β (L (-Real.log (PParabolic.spatialLength w.1)))
          (Y p (-Real.log (PParabolic.spatialLength w.1)) w.2)) (D \ {0}) z := by
    apply V_continuousWithinAt hβ hLfun.continuousWithinAt hyfun.continuousWithinAt
      hL hc.2.1
    intro w hw
    rcases hw with ⟨hwD, hwne⟩
    rcases hwD with ⟨hwcl, hwcut⟩
    have hcw := StrictSingularEndpoint.closed_coordinates hn hp hwcl
      (by simpa using hwne)
    have hwρcut := log_radius_cutoff hcw.1 hwcut
    have hwL := (Rd_bounds (hR.trans hwρcut)).2.1
    exact ⟨hwL, hcw.2.1⟩
  have hwhole : ContinuousWithinAt
      (fun w : PParabolic.Space n × ℝ =>
        L (-Real.log (PParabolic.spatialLength w.1)) ^ (-(1 / 4 : ℝ)) *
          (1 - epsilon β * U (-Real.log (PParabolic.spatialLength w.1))
              (Y p (-Real.log (PParabolic.spatialLength w.1)) w.2) -
            epsilon β * V β (L (-Real.log (PParabolic.spatialLength w.1)))
              (Y p (-Real.log (PParabolic.spatialLength w.1)) w.2))) (D \ {0}) z := by
    exact (hLfun.rpow_const (Or.inl (by
      have hL0 : 0 < L (-Real.log (PParabolic.spatialLength z.1)) :=
        zero_lt_one.trans_le hL
      exact hL0.ne'))).continuousWithinAt.mul
      ((continuousWithinAt_const.sub
          (continuousWithinAt_const.mul hu.continuousWithinAt)).sub
        (continuousWithinAt_const.mul hV))
  have hprofile : ContinuousWithinAt (profile (n := n) p β) (D \ {0}) z := by
    have hEq : profile (n := n) p β = fun w : PParabolic.Space n × ℝ =>
        L (-Real.log (PParabolic.spatialLength w.1)) ^ (-(1 / 4 : ℝ)) *
          (1 - epsilon β * U (-Real.log (PParabolic.spatialLength w.1))
              (Y p (-Real.log (PParabolic.spatialLength w.1)) w.2) -
            epsilon β * V β (L (-Real.log (PParabolic.spatialLength w.1)))
              (Y p (-Real.log (PParabolic.spatialLength w.1)) w.2)) := by
      funext w
      simp only [profile, W, f, L]
    rw [hEq]
    exact hwhole
  exact hprofile.mono_of_mem_nhdsWithin (by
    have h0 : {0}ᶜ ∈ 𝓝 z :=
      isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hne)
    exact inter_mem eventually_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds h0))

set_option maxHeartbeats 2000000 in
private theorem profile_continuous_on_cutoff {n : ℕ} {p β R : ℝ}
    (hn : 2 ≤ n) (hp : 0 < p) (hβ : 0 < β) (hR : Rd p β ≤ R) :
    ContinuousOn (profile (n := n) p β)
      (closure (PParabolic.Examples.cuspDomain (n := n) p 1) ∩
        {z | PParabolic.spatialLength z.1 ≤ Real.exp (-R)}) := by
  let D := closure (PParabolic.Examples.cuspDomain (n := n) p 1) ∩
    {z | PParabolic.spatialLength z.1 ≤ Real.exp (-R)}
  have hRpos : 0 < R := by
    have hRd : 0 < Rd p β := by unfold Rd; positivity
    exact hRd.trans_le hR
  intro z hz
  change z ∈ D at hz
  by_cases hne : z = 0
  · subst z
    apply continuousWithinAt_sdiff_self.mp
    change Tendsto (profile (n := n) p β) (𝓝[D \ {0}] 0)
      (𝓝 (profile (n := n) p β 0))
    rw [profile_zero]
    have hr : Tendsto (fun w : PParabolic.Space n × ℝ =>
        PParabolic.spatialLength w.1) (𝓝[D \ {0}] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hlen0 : PParabolic.spatialLength (0 : PParabolic.Space n) = 0 := by
          simp [PParabolic.Analysis.spatialLength_eq_norm]
        simpa only [Function.comp_def, Prod.fst_zero, hlen0] using
          (PParabolic.Analysis.continuous_spatialLength.comp
            (continuous_fst : Continuous (Prod.fst :
              PParabolic.Space n × ℝ → PParabolic.Space n))).continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds (s := D \ {0}) (a := (0 : PParabolic.Space n × ℝ)))
      · filter_upwards [eventually_mem_nhdsWithin] with w hw
        rcases hw with ⟨⟨hwcl, _hwcut⟩, hwne⟩
        exact (StrictSingularEndpoint.closed_coordinates hn hp hwcl
          (by simpa using hwne)).1
    have hupper : Tendsto
        (fun w : PParabolic.Space n × ℝ =>
          L (-Real.log (PParabolic.spatialLength w.1)) ^ (-(1 / 4 : ℝ)))
        (𝓝[D \ {0}] 0) (𝓝 0) := by
      apply (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      have hneglog : Tendsto (fun r : ℝ => -Real.log r) (𝓝[>] (0 : ℝ)) atTop :=
        tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
      exact Real.tendsto_log_atTop.comp (hneglog.comp hr)
    apply squeeze_zero' _ _ hupper
    · filter_upwards [eventually_mem_nhdsWithin] with w hw
      rcases hw with ⟨⟨hwcl, hwcut⟩, hwne⟩
      have hcoord := StrictSingularEndpoint.closed_coordinates hn hp hwcl
        (by simpa using hwne)
      have hcut := log_radius_cutoff hcoord.1 hwcut
      have hbounds := profile_bounds_on_closed hn hp hβ hRpos hR hwcl hwcut
        (by simpa using hwne)
      have hLpos : 0 ≤ L (-Real.log (PParabolic.spatialLength w.1)) := by
        have hL' := (Rd_bounds (hR.trans hcut)).2.1
        exact le_trans (by norm_num) hL'
      exact (div_nonneg (Real.rpow_nonneg hLpos _) (by norm_num)).trans hbounds.1
    · filter_upwards [eventually_mem_nhdsWithin] with w hw
      rcases hw with ⟨⟨hwcl, hwcut⟩, hwne⟩
      have hcoord := StrictSingularEndpoint.closed_coordinates hn hp hwcl
        (by simpa using hwne)
      exact (profile_bounds_on_closed hn hp hβ hRpos hR hwcl hwcut
        (by simpa using hwne)).2
  · change z ∈ closure (PParabolic.Examples.cuspDomain (n := n) p 1) ∧
      PParabolic.spatialLength z.1 ≤ Real.exp (-R) at hz
    have hnonzero := profile_continuous_nonzero hn hp hβ hR hz.1 hz.2 hne
    exact hnonzero

private noncomputable def radialSlice (p β t r : ℝ) : ℝ :=
  W p β (-Real.log r) t

private theorem W_contDiffAt_two {p β t ρ : ℝ} (hρ : 1 < ρ)
    (ht : 0 < -t) : ContDiffAt ℝ 2 (fun q => W p β q t) ρ := by
  have hL : 0 < L ρ := Real.log_pos hρ
  have hy : 0 < Y p ρ t := Y_pos p ρ ht
  unfold W f L U V T Y
  fun_prop (disch := positivity)

private theorem radialSlice_contDiffAt_two {p β t : ℝ} {r : ℝ}
    (hr : 0 < r) (hρ : 1 < -Real.log r) (ht : 0 < -t) :
    ContDiffAt ℝ 2 (radialSlice p β t) r := by
  have hlog : ContDiffAt ℝ 2 (fun s : ℝ => -Real.log s) r :=
    (contDiffAt_id.log hr.ne').neg
  have hW := W_contDiffAt_two (p := p) (β := β) (t := t) (ρ := -Real.log r) hρ ht
  change ContDiffAt ℝ 2 (fun s => W p β (-Real.log s) t) r
  exact hW.comp r hlog

private theorem testSpatialGradient_profile_eq_radial {n : ℕ}
    {p β : ℝ} (hp : 0 < p) {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x)
    (hρ : 1 < -Real.log (PParabolic.spatialLength x)) (ht : 0 < -t) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (profile (n := n) p β) (x, t) =
      PParabolic.Equation.Internal.radialSliceGradient
        (radialSlice p β t) x := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (profile (n := n) p β) (x, t)
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
    fderiv ℝ (fun y : PParabolic.Space n =>
      radialSlice p β t (PParabolic.spatialLength y)) x
      (PParabolic.FunctionSpaces.Internal.basisVec i)
  let e : PParabolic.Space n → PParabolic.Space n × ℝ := fun y => (y, t)
  have he : HasFDerivAt e
      ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0) x := by
    simpa [e] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hprof := (profile_contDiffAt_two (n := n) (p := p) (β := β)
    hp (z := (x, t)) hr hρ ht).differentiableAt (by norm_num)
  have hslice : (fun y : PParabolic.Space n =>
      radialSlice p β t (PParabolic.spatialLength y)) =
      (profile (n := n) p β) ∘ e := by
    funext y
    rfl
  rw [hslice, fderiv_comp x hprof he.differentiableAt]
  have hederiv : fderiv ℝ e x =
      (ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0 := by
    simp [e, DifferentiableAt.fderiv_prodMk]
  rw [hederiv]
  rfl

private theorem radialSlice_derivatives {p β t r : ℝ}
    (hr : 0 < r) (hρ : 1 < -Real.log r) (ht : 0 < -t) :
    deriv (radialSlice p β t) r =
        deriv (fun q => W p β q t) (-Real.log r) * (-1 / r) ∧
      deriv (deriv (radialSlice p β t)) r =
        deriv (deriv (fun q => W p β q t)) (-Real.log r) / r ^ 2 +
          deriv (fun q => W p β q t) (-Real.log r) / r ^ 2 := by
  let u : ℝ → ℝ := fun q => W p β q t
  let v : ℝ → ℝ := fun q => -Real.log q
  have hlog : ContDiffAt ℝ 2 v r := (contDiffAt_id.log hr.ne').neg
  have hW := W_contDiffAt_two (p := p) (β := β) (t := t)
    (ρ := -Real.log r) hρ ht
  have hWu : ContDiffAt ℝ 2 u (-Real.log r) := by simpa [u] using hW
  have hUdiff : DifferentiableAt ℝ u (v r) := by
    simpa [v] using hWu.differentiableAt (by norm_num)
  have hVdiff : DifferentiableAt ℝ v r := hlog.differentiableAt (by norm_num)
  have hv1 : deriv v r = -(r⁻¹) := by
    change deriv (-Real.log) r = _
    exact (Real.hasDerivAt_log hr.ne').neg.deriv
  have hfirst : deriv (radialSlice p β t) r =
      deriv u (-Real.log r) * (-1 / r) := by
    change deriv (u ∘ v) r = _
    rw [deriv_comp r hUdiff hVdiff]
    rw [hv1]
    simp only [v]
    field_simp [hr.ne']
  have hWderivCD : ContDiffAt ℝ 1 (deriv u) (-Real.log r) :=
    hWu.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hvderivCD : ContDiffAt ℝ 1 (deriv v) r :=
    hlog.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hvsecond_val : deriv (deriv v) r = (r ^ 2)⁻¹ := by
    have he : deriv v =ᶠ[𝓝 r] (fun s => (-1 : ℝ) * s⁻¹) := by
      filter_upwards [eventually_ne_nhds hr.ne'] with s hs
      have h := (Real.hasDerivAt_log hs).neg.deriv
      change deriv (-Real.log) s = _
      rw [h]
      ring
    rw [he.deriv_eq]
    change deriv (fun s : ℝ => (-1 : ℝ) * s⁻¹) r = _
    rw [deriv_const_mul (-1) (differentiableAt_inv hr.ne'), deriv_inv]
    ring
  have hecomp : deriv (radialSlice p β t) =ᶠ[𝓝 r]
      (fun s => deriv u (v s) * deriv v s) := by
    have hvcont := hlog.continuousAt
    have hρv : 1 < v r := by simpa [v] using hρ
    filter_upwards [hvcont.eventually (Ioi_mem_nhds hρv), eventually_gt_nhds hr]
      with s hρs hrs
    have hWloc := W_contDiffAt_two (p := p) (β := β) (t := t)
      (ρ := v s) hρs ht
    have hUloc : DifferentiableAt ℝ u (v s) := by
      simpa [u] using hWloc.differentiableAt (by norm_num)
    have hVloc : DifferentiableAt ℝ v s := by
      change DifferentiableAt ℝ (-Real.log) s
      exact (Real.hasDerivAt_log hrs.ne').neg.differentiableAt
    change deriv (u ∘ v) s = deriv u (v s) * deriv v s
    rw [deriv_comp s hUloc hVloc]
  have hWderivDiff : DifferentiableAt ℝ (deriv u) (v r) := by
    simpa [v] using hWderivCD.differentiableAt (by norm_num)
  have hvderivDiff := hvderivCD.differentiableAt (by norm_num)
  have hsecond : deriv (deriv (radialSlice p β t)) r =
      deriv (deriv u) (-Real.log r) / r ^ 2 + deriv u (-Real.log r) / r ^ 2 := by
    rw [hecomp.deriv_eq]
    change deriv ((deriv u ∘ v) * deriv v) r = _
    rw [deriv_mul
      (DifferentiableAt.comp r hWderivDiff hVdiff) hvderivDiff,
      deriv_comp r hWderivDiff hVdiff, hv1, hvsecond_val]
    change (deriv (deriv u) (-Real.log r) * (-(r⁻¹))) * (-(r⁻¹)) +
      deriv u (-Real.log r) * (r ^ 2)⁻¹ = _
    field_simp [hr.ne']
  exact ⟨by simpa [u, v] using hfirst, by simpa [u] using hsecond⟩

private theorem contDiffAt_testSpatialGradient {n : ℕ}
    {f : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (hf : ContDiffAt ℝ 2 f z) :
    ContDiffAt ℝ 1 (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) z := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) z :=
    hf.fderiv_right (m := 1) (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hcoords : ContDiffAt ℝ 1
      (fun y : PParabolic.Space n × ℝ => fun i : Fin n =>
        fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) z := by
    apply contDiffAt_pi.mpr
    intro i
    exact hfd.clm_apply contDiffAt_const
  change ContDiffAt ℝ 1
    (PParabolic.HilbertVec.ofVecL n ∘ fun y : PParabolic.Space n × ℝ => fun i : Fin n =>
      fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) z
  exact ((PParabolic.HilbertVec.ofVecL n).contDiff.contDiffAt.comp z hcoords)

private theorem pFlux_contDiffAt_nonzero {n : ℕ} (p : PParabolic.Exponent)
    (x : PParabolic.HilbertVec n) (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (PParabolic.Equation.pFlux p) x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : ContDiffAt ℝ 1 (fun y : PParabolic.HilbertVec n => ‖y‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt
  let r : ℝ := (p.val - 2) / 2
  have hpow : ContDiffAt ℝ 1
      (fun y : PParabolic.HilbertVec n => (‖y‖ ^ 2) ^ r) x := by
    have hxpow : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn.ne'
    exact (Real.contDiffAt_rpow_const_of_ne hxpow).comp x hsq
  have hsmul : ContDiffAt ℝ 1
      (fun y : PParabolic.HilbertVec n => (‖y‖ ^ 2) ^ r • y) x :=
    hpow.smul contDiffAt_id
  have heq : (fun y : PParabolic.HilbertVec n =>
      (‖y‖ ^ 2) ^ ((p.val - 2) / 2) • y) = PParabolic.Equation.pFlux p := by
    funext y
    have hpow : (‖y‖ ^ 2) ^ ((p.val - 2) / 2) = ‖y‖ ^ (p.val - 2) := by
      rw [← Real.rpow_natCast_mul (norm_nonneg y)]
      congr 1
      ring
    simp only [PParabolic.Equation.pFlux]
    rw [hpow]
  rw [← heq]
  exact hsmul

private theorem spaceTimeSpatialDivergence_eq_slice_local {n : ℕ}
    {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {x : PParabolic.Space n} {t : ℝ}
    (hF : ContDiffAt ℝ 1 F (x, t)) :
    PParabolic.Equation.Internal.spaceTimeSpatialDivergence F (x, t) =
      PParabolic.Equation.spatialDivergence (fun y : PParabolic.Space n => F (y, t)) x := by
  have hcomp (i : Fin n) :
      fderiv ℝ (fun y : PParabolic.Space n => F (y, t) i) x
          (PParabolic.FunctionSpaces.Internal.basisVec i) =
        fderiv ℝ (fun z : PParabolic.Space n × ℝ => F z i) (x, t)
          (PParabolic.FunctionSpaces.Internal.basisVec i, 0) := by
    let e : PParabolic.Space n → PParabolic.Space n × ℝ := fun y => (y, t)
    have he : HasFDerivAt e
        ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0) x := by
      simpa [e] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have hFiCD : ContDiffAt ℝ 1
        (fun z : PParabolic.Space n × ℝ => F z i) (x, t) := by
      change ContDiffAt ℝ 1
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i ∘ F) (x, t)
      exact (((PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i).contDiff).contDiffAt.comp
        (x, t) hF)
    have hFi := hFiCD.differentiableAt (by norm_num)
    rw [show (fun y : PParabolic.Space n => F (y, t) i) =
        (fun z : PParabolic.Space n × ℝ => F z i) ∘ e from rfl]
    rw [fderiv_comp x hFi he.differentiableAt]
    have hederiv : fderiv ℝ e x =
        (ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0 := by
      simp [e, DifferentiableAt.fderiv_prodMk]
    rw [hederiv]
    rfl
  simp only [PParabolic.Equation.Internal.spaceTimeSpatialDivergence,
    PParabolic.Equation.spatialDivergence]
  apply Finset.sum_congr rfl
  intro i hi
  exact (hcomp i).symm

private theorem profile_timeDerivative {n : ℕ} {p β : ℝ}
    {x : PParabolic.Space n} {t : ℝ}
    (hp : 0 < p) (hr : 0 < PParabolic.spatialLength x)
    (hρ : 1 < -Real.log (PParabolic.spatialLength x)) (ht : 0 < -t) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (profile (n := n) p β) (x, t) = deriv (fun τ => W p β (-Real.log
          (PParabolic.spatialLength x)) τ) t := by
  change fderiv ℝ (profile (n := n) p β) (x, t) (0, 1) = _
  let e : ℝ → PParabolic.Space n × ℝ := fun s => (x, s)
  have he : HasDerivAt e (0, 1) t := by
    simpa [e] using (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hprof := profile_contDiffAt_two (n := n) (p := p) (β := β)
    hp (z := (x, t)) hr hρ ht
  have hcomp := hprof.differentiableAt (by norm_num) |>.hasFDerivAt.comp_hasDerivAt t he
  have hslice : (fun s => profile (n := n) p β (x, s)) =
      (fun s => W p β (-Real.log (PParabolic.spatialLength x)) s) := by
    funext s
    rfl
  calc
    _ = deriv (fun s => profile (n := n) p β (x, s)) t := hcomp.deriv.symm
    _ = _ := by rw [hslice]

private theorem profile_gradient_ne_zero {n : ℕ} {p β ρ t : ℝ}
    (hp : 0 < p) (hβ : 0 < β) (hcut : Rd p β ≤ ρ)
    (ht : 0 < -t) (hy1 : Y p ρ t ≤ 1)
    {x : PParabolic.Space n} (hr : 0 < PParabolic.spatialLength x)
    (hρx : -Real.log (PParabolic.spatialLength x) = ρ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (profile (n := n) p β) (x, t) ≠ 0 := by
  have hρ : 1 < ρ := (Rd_bounds hcut).1
  have hsign := W_derivative_signs hp hβ hcut ht hy1
  have hsliceDer := radialSlice_derivatives (p := p) (β := β) (t := t)
    (r := PParabolic.spatialLength x) hr (by simpa [hρx] using hρ) ht
  have hradCD := radialSlice_contDiffAt_two (p := p) (β := β) (t := t)
    (r := PParabolic.spatialLength x) hr (by simpa [hρx] using hρ) ht
  rw [testSpatialGradient_profile_eq_radial hp hr (by simpa [hρx] using hρ) ht]
  rw [PParabolic.Equation.Internal.radialSliceGradient_eq (radialSlice p β t) x hr
    (hradCD.differentiableAt (by norm_num))]
  have hfirst : 0 < deriv (radialSlice p β t) (PParabolic.spatialLength x) := by
    rw [hsliceDer.1, hρx]
    have hneg : -1 / PParabolic.spatialLength x < 0 := by
      have hpos : 0 < 1 / PParabolic.spatialLength x := one_div_pos.mpr hr
      rw [neg_div]
      exact neg_neg_of_pos hpos
    exact mul_pos_of_neg_of_neg hsign.2 hneg
  have hvec : PParabolic.HilbertVec.ofVec x ≠ 0 := by
    intro he
    have hn := congrArg (fun v : PParabolic.HilbertVec n => ‖v‖) he
    rw [norm_zero, ← PParabolic.Analysis.spatialLength_eq_norm] at hn
    exact hr.ne' hn
  have hcoeff : deriv (radialSlice p β t) (PParabolic.spatialLength x) /
      PParabolic.spatialLength x ≠ 0 := div_ne_zero hfirst.ne' hr.ne'
  exact smul_ne_zero hcoeff hvec

private theorem radialSlice_spatial_divergence {n : ℕ} (q : PParabolic.Exponent)
    (β : ℝ) (_hn : 2 ≤ n) (hβ : 0 < β) {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x)
    (hρ : 1 < -Real.log (PParabolic.spatialLength x)) (ht : 0 < -t)
    (hy1 : Y q.val (-Real.log (PParabolic.spatialLength x)) t ≤ 1)
    (hcut : Rd q.val β ≤ -Real.log (PParabolic.spatialLength x)) :
    PParabolic.Equation.spatialDivergence
      (fun y => PParabolic.Equation.pFlux q
        (PParabolic.Equation.Internal.radialSliceGradient
          (radialSlice q.val β t) y)) x =
      PParabolic.spatialLength x ^ (-q.val) *
        |deriv (fun s => W q.val β s t) (-Real.log (PParabolic.spatialLength x))| ^
          (q.val - 2) *
        linear n q.val (fun s => W q.val β s t)
          (-Real.log (PParabolic.spatialLength x)) := by
  let r := PParabolic.spatialLength x
  let ρ := -Real.log r
  let u : ℝ → ℝ := fun s => W q.val β s t
  let f := radialSlice q.val β t
  have hrpos : 0 < r := by dsimp [r]; exact hr
  have hρpos : 0 < ρ := by
    have hRd : 0 < Rd q.val β := by unfold Rd; positivity
    exact hRd.trans_le hcut
  have hsign := W_derivative_signs q.pos hβ hcut ht hy1
  have hradCD : ContDiffAt ℝ 2 f r := by
    simpa [f, r, ρ] using radialSlice_contDiffAt_two hr hρ ht
  have hf1 : ContDiffAt ℝ 1 f r := hradCD.of_le (by norm_num)
  have hf' : ContDiffAt ℝ 1 (deriv f) r :=
    hradCD.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hsecond : HasDerivAt (deriv f) (deriv (deriv f) r) r :=
    (hf'.differentiableAt (by norm_num)).hasDerivAt
  have hderivs := radialSlice_derivatives (p := q.val) (β := β) (t := t)
    (r := r) hrpos hρ ht
  have hfirstpos : 0 < deriv f r := by
    have hneg : -1 / r < 0 := by
      have hpos : 0 < 1 / r := one_div_pos.mpr hrpos
      rw [neg_div]
      exact neg_neg_of_pos hpos
    rw [hderivs.1]
    exact mul_pos_of_neg_of_neg hsign.2 hneg
  have hrf : r * deriv f r = -deriv u ρ := by
    rw [hderivs.1]
    dsimp [u, ρ]
    field_simp [hrpos.ne']
  have hbracket :
      (q.val - 1) * (r * (deriv f r + r * deriv (deriv f) r)) +
        ((n : ℝ) - q.val) * (r * deriv f r) = linear n q.val u ρ := by
    rw [hderivs.1, hderivs.2]
    dsimp [linear]
    field_simp [hrpos.ne']
    ring
  have hdiv := PParabolic.Examples.SodaCan.StrictSingularEndpoint.radial_spatial_divergence_log_factorization
    q hf1 hrpos hsecond hfirstpos.ne'
  calc
    _ = r ^ (-q.val) * |r * deriv f r| ^ (q.val - 2) *
        ((q.val - 1) * (r * (deriv f r + r * deriv (deriv f) r)) +
          ((n : ℝ) - q.val) * (r * deriv f r)) := by simpa [f, r] using hdiv
    _ = r ^ (-q.val) * |deriv u ρ| ^ (q.val - 2) * linear n q.val u ρ := by
      rw [hbracket, hrf, abs_neg]

private theorem profile_spatial_divergence {n : ℕ} (q : PParabolic.Exponent)
    (β : ℝ) (hn : 2 ≤ n) (hβ : 0 < β) {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x)
    (hρ : 1 < -Real.log (PParabolic.spatialLength x)) (ht : 0 < -t)
    (hy1 : Y q.val (-Real.log (PParabolic.spatialLength x)) t ≤ 1)
    (hcut : Rd q.val β ≤ -Real.log (PParabolic.spatialLength x)) :
    PParabolic.Equation.Internal.spaceTimeSpatialDivergence
      (fun y => PParabolic.Equation.pFlux q
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (profile (n := n) q.val β) y)) (x, t) =
      PParabolic.spatialLength x ^ (-q.val) *
        |deriv (fun s => W q.val β s t) (-Real.log (PParabolic.spatialLength x))| ^
          (q.val - 2) *
        linear n q.val (fun s => W q.val β s t)
          (-Real.log (PParabolic.spatialLength x)) := by
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.Equation.pFlux q
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (profile (n := n) q.val β) y)
  have hprof := profile_contDiffAt_two (n := n) (p := q.val) (β := β)
    q.pos (z := (x, t)) hr hρ ht
  have hgrad := contDiffAt_testSpatialGradient hprof
  have hgradne := profile_gradient_ne_zero q.pos hβ hcut ht hy1 hr rfl
  have hF : ContDiffAt ℝ 1 F (x, t) := by
    change ContDiffAt ℝ 1
      (PParabolic.Equation.pFlux q ∘
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (profile (n := n) q.val β)) (x, t)
    exact (pFlux_contDiffAt_nonzero q _ hgradne).comp (x, t) hgrad
  have hjoint := spaceTimeSpatialDivergence_eq_slice_local hF
  have hlength : Continuous
      (fun y : PParabolic.Space n => PParabolic.spatialLength y) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,
      PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hnear : ∀ᶠ y : PParabolic.Space n in 𝓝 x,
      0 < PParabolic.spatialLength y :=
    hlength.continuousAt.eventually (Ioi_mem_nhds hr)
  have hlogNear : ∀ᶠ y : PParabolic.Space n in 𝓝 x,
      1 < -Real.log (PParabolic.spatialLength y) := by
    have hcont : ContinuousAt (fun y : PParabolic.Space n =>
        -Real.log (PParabolic.spatialLength y)) x :=
      ((Real.continuousAt_log hr.ne').comp hlength.continuousAt).neg
    exact hcont.eventually (Ioi_mem_nhds hρ)
  have hcoordinate (i : Fin n) :
      (fun y : PParabolic.Space n => F (y, t) i) =ᶠ[𝓝 x]
        (fun y => PParabolic.Equation.pFlux q
          (PParabolic.Equation.Internal.radialSliceGradient (radialSlice q.val β t) y) i) := by
    filter_upwards [hnear, hlogNear] with y hyr hyρ
    simp only [F]
    rw [testSpatialGradient_profile_eq_radial q.pos hyr hyρ ht]
  have hslice : PParabolic.Equation.spatialDivergence (fun y => F (y, t)) x =
      PParabolic.Equation.spatialDivergence
        (fun y => PParabolic.Equation.pFlux q
          (PParabolic.Equation.Internal.radialSliceGradient (radialSlice q.val β t) y)) x := by
    unfold PParabolic.Equation.spatialDivergence
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun L : PParabolic.Space n →L[ℝ] ℝ =>
      L (PParabolic.FunctionSpaces.Internal.basisVec i)) (hcoordinate i).fderiv_eq
  change PParabolic.Equation.Internal.spaceTimeSpatialDivergence F (x, t) = _
  rw [hjoint, hslice]
  exact radialSlice_spatial_divergence q β hn hβ hr hρ ht hy1 hcut

private theorem profile_residual_nonneg_local {n : ℕ} (hn : 2 ≤ n)
    (q : PParabolic.Exponent) (hp : q.val = critical n) {R : ℝ}
    (hR : Rd q.val (((n : ℝ) + 1) / 2) ≤ R)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) q.val 1 ∩
      {z | PParabolic.spatialLength z.1 < Real.exp (-R)})
    (hsmall : ∀ ρ ≥ R,
      K n q.val (((n : ℝ) + 1) / 2) * majorant n q.val (2 - q.val) ρ ≤ 1) :
    0 ≤ PParabolic.Equation.classicalResidual q
      (profile (n := n) q.val (((n : ℝ) + 1) / 2)) z := by
  let β := ((n : ℝ) + 1) / 2
  let r := PParabolic.spatialLength z.1
  let ρ := -Real.log r
  have hne : z ≠ 0 := by
    intro he
    subst z
    rcases hz.1 with ⟨ht, _, _⟩
    norm_num at ht
  have hcoord := StrictSingularEndpoint.closed_coordinates hn q.pos
    (subset_closure hz.1) hne
  have hr : 0 < r := by simpa [r] using hcoord.1
  have ht : 0 < -z.2 := by
    rcases hz.1 with ⟨ht, _, _⟩
    exact ht
  have hρR : R ≤ ρ := by
    have hlog := (Real.log_lt_iff_lt_exp hr).2 hz.2
    have : Real.log r < -R := by simpa using hlog
    dsimp [ρ]
    linarith
  have hcut : Rd q.val β ≤ ρ := by
    dsimp [β]
    exact hR.trans hρR
  have hρ : 1 < ρ := (Rd_bounds hcut).1
  have hy1 : Y q.val ρ z.2 ≤ 1 := by
    simpa [ρ, r] using hcoord.2.2
  have htimepos : 0 < deriv (fun τ => W q.val β ρ τ) z.2 :=
    (W_derivative_signs q.pos (by dsimp [β]; positivity) hcut ht hy1).1
  have hratio := (W_ratio_bound hn hp hcut ht hy1).2
  have hratio1 : Real.exp (q.val * ρ) *
      |deriv (fun s => W q.val β s z.2) ρ| ^ (q.val - 2) *
        |linear n q.val (fun s => W q.val β s z.2) ρ| /
          deriv (fun τ => W q.val β ρ τ) z.2 ≤ 1 := by
    dsimp [β] at hratio ⊢
    exact hratio.trans (hsmall ρ hρR)
  have hnumle := (div_le_one htimepos).mp hratio1
  have hcoef : 0 ≤ Real.exp (q.val * ρ) *
      |deriv (fun s => W q.val β s z.2) ρ| ^ (q.val - 2) :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _)
  have hlinear : linear n q.val (fun s => W q.val β s z.2) ρ ≤
      |linear n q.val (fun s => W q.val β s z.2) ρ| := le_abs_self _
  have hexp : r ^ (-q.val) = Real.exp (q.val * ρ) := by
    rw [Real.rpow_def_of_pos hr]
    dsimp [ρ]
    congr 1; ring
  have hdivle : r ^ (-q.val) *
      |deriv (fun s => W q.val β s z.2) ρ| ^ (q.val - 2) *
        linear n q.val (fun s => W q.val β s z.2) ρ ≤
      deriv (fun τ => W q.val β ρ τ) z.2 := by
    calc
      _ = Real.exp (q.val * ρ) *
          |deriv (fun s => W q.val β s z.2) ρ| ^ (q.val - 2) *
            linear n q.val (fun s => W q.val β s z.2) ρ := by rw [hexp]
      _ ≤ Real.exp (q.val * ρ) *
          |deriv (fun s => W q.val β s z.2) ρ| ^ (q.val - 2) *
            abs (linear n q.val (fun s => W q.val β s z.2) ρ) :=
          mul_le_mul_of_nonneg_left hlinear hcoef
      _ ≤ deriv (fun τ => W q.val β ρ τ) z.2 := hnumle
  rw [PParabolic.Equation.classicalResidual,
    profile_timeDerivative q.pos hr hρ ht,
    profile_spatial_divergence q β hn (by dsimp [β]; positivity)
      (x := z.1) (t := z.2) hr hρ ht hy1 hcut]
  exact sub_nonneg.mpr hdivle

private theorem amplified_profile_superparabolic_from_residual {n : ℕ}
    (hn : 2 ≤ n) (q : PParabolic.Exponent) (hp : q.val = critical n)
    {R : ℝ} (hR : Rd q.val (((n : ℝ) + 1) / 2) ≤ R)
    (hbaseResidual : ∀ z ∈ PParabolic.Examples.cuspDomain (n := n) q.val 1 ∩
      {z | PParabolic.spatialLength z.1 < Real.exp (-R)},
      0 ≤ PParabolic.Equation.classicalResidual q
        (profile (n := n) q.val (((n : ℝ) + 1) / 2)) z)
    {A : ℝ} (hA : 1 ≤ A) :
    PParabolic.IsSuperparabolic q
      (PParabolic.Examples.cuspDomain (n := n) q.val 1 ∩
        {z | PParabolic.spatialLength z.1 < Real.exp (-R)})
      (fun z => ((A * profile (n := n) q.val (((n : ℝ) + 1) / 2) z : ℝ) : EReal)) := by
  let β := ((n : ℝ) + 1) / 2
  let Θ := PParabolic.Examples.cuspDomain (n := n) q.val 1
  let G := Θ ∩ {z | PParabolic.spatialLength z.1 < Real.exp (-R)}
  let f := profile (n := n) q.val β
  let g : PParabolic.Space n × ℝ → ℝ := fun z => A * f z
  have hApos : 0 < A := by linarith
  have hβ : 0 < β := by dsimp [β]; positivity
  have hp2 : q.val < 2 := by
    rw [hp]
    exact (critical_bounds hn).2.1
  have hRd : 0 < Rd q.val β := by
    unfold Rd
    positivity
  have hR0 : 0 < R := hRd.trans_le hR
  have hΘopen := (PParabolic.Examples.sodaCan_geometry_all_parameters
    hn q.val 1 q.pos (by norm_num)).1
  have hlength : Continuous
      (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    exact PParabolic.Analysis.continuous_spatialLength.comp continuous_fst
  have hGopen : IsOpen G := by
    dsimp [G, Θ]
    exact hΘopen.inter (isOpen_lt hlength continuous_const)
  have hcoord {z : PParabolic.Space n × ℝ} (hz : z ∈ G) :
      0 < PParabolic.spatialLength z.1 ∧ 1 < -Real.log (PParabolic.spatialLength z.1) ∧
      0 < -z.2 ∧ Y q.val (-Real.log (PParabolic.spatialLength z.1)) z.2 ≤ 1 ∧
      R ≤ -Real.log (PParabolic.spatialLength z.1) := by
    rcases hz with ⟨hzΘ, hzsmall⟩
    have hne : z ≠ 0 := by
      intro he
      subst z
      rcases hzΘ with ⟨ht, _, _⟩
      norm_num at ht
    have hc := StrictSingularEndpoint.closed_coordinates hn q.pos
      (subset_closure hzΘ) hne
    have hcut : R ≤ -Real.log (PParabolic.spatialLength z.1) := by
      have hlog := (Real.log_lt_iff_lt_exp hc.1).2 hzsmall
      have : Real.log (PParabolic.spatialLength z.1) < -R := by simpa using hlog
      linarith
    have hRdcut : Rd q.val β ≤ -Real.log (PParabolic.spatialLength z.1) := hR.trans hcut
    have hρ := (Rd_bounds hRdcut).1
    rcases hzΘ with ⟨ht, _, _⟩
    exact ⟨hc.1, hρ, ht, hc.2.2, hcut⟩
  have hprofile_smooth {z : PParabolic.Space n × ℝ} (hz : z ∈ G) :
      ContDiffAt ℝ 2 f z := by
    rcases hcoord hz with ⟨hr, hρ, ht, _, _⟩
    exact profile_contDiffAt_two q.pos (z := z) hr hρ ht
  have hbase_flux {z : PParabolic.Space n × ℝ} (hz : z ∈ G) :
      ContDiffAt ℝ 1
        (fun w => PParabolic.Equation.pFlux q
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f w)) z := by
    rcases hcoord hz with ⟨hr, hρ, ht, hy1, hcut⟩
    have hgradne := profile_gradient_ne_zero (p := q.val) (β := β)
      (ρ := -Real.log (PParabolic.spatialLength z.1)) (t := z.2)
      q.pos hβ (hR.trans hcut) ht hy1 hr rfl
    -- The radial derivative never vanishes beyond the scalar cutoff.
    change ContDiffAt ℝ 1 (PParabolic.Equation.pFlux q ∘
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) z
    exact (pFlux_contDiffAt_nonzero q _ hgradne).comp z
      (contDiffAt_testSpatialGradient (hprofile_smooth hz))
  have hregular : ∀ z ∈ G, ContDiffAt ℝ 1 g z := by
    intro z hz
    exact (ContDiffAt.const_smul A (hprofile_smooth hz)).of_le (by norm_num)
  have hgrad_eq {z : PParabolic.Space n × ℝ} (hz : z ∈ G) :
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient g z =
        A • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z := by
    apply PiLp.ext
    intro i
    change fderiv ℝ (fun w => A * f w) z
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
    rw [fderiv_const_mul ((hprofile_smooth hz).differentiableAt (by norm_num)) A]
    rfl
  have hflux : ∀ z ∈ G,
      ContDiffAt ℝ 1
        (fun w => PParabolic.Equation.pFlux q
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient g w)) z := by
    intro z hz
    rcases hcoord hz with ⟨hr, hρ, ht, hy1, hcut⟩
    have hgradne := profile_gradient_ne_zero (p := q.val) (β := β)
      (ρ := -Real.log (PParabolic.spatialLength z.1)) (t := z.2)
      q.pos hβ (hR.trans hcut) ht hy1 hr rfl
    have hgradne' : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient g z ≠ 0 := by
      rw [hgrad_eq hz]
      exact smul_ne_zero hApos.ne' hgradne
    change ContDiffAt ℝ 1 (PParabolic.Equation.pFlux q ∘
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient g) z
    exact (pFlux_contDiffAt_nonzero q _ hgradne').comp z
      (contDiffAt_testSpatialGradient
        (ContDiffAt.const_smul A (hprofile_smooth hz)))
  have hsign : ∀ᵐ z ∂volume.restrict G,
      0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative g z -
        ∑ i : Fin n,
          fderiv ℝ (fun x : PParabolic.Space n =>
            PParabolic.Equation.pFlux q
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient g (x, z.2)) i)
            z.1 (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    apply (ae_restrict_iff' hGopen.measurableSet).2
    filter_upwards with z
    intro hz
    rcases hcoord hz with ⟨hr, hρ, ht, hy1, hcut⟩
    let k := A ^ (q.val - 1)
    have htime : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative g z =
        A * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z := by
      change fderiv ℝ (fun w => A * f w) z (0, 1) =
        A * fderiv ℝ f z (0, 1)
      rw [fderiv_const_mul ((hprofile_smooth hz).differentiableAt (by norm_num)) A]
      rfl
    have hgradEventual :
        (fun w => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient g w) =ᶠ[𝓝 z]
          (fun w => A • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f w) := by
      filter_upwards [hGopen.mem_nhds hz] with w hw
      exact hgrad_eq hw
    have hres : 0 ≤ PParabolic.Equation.classicalResidual q f z := by
      exact hbaseResidual z (by simpa [G, Θ, f, β] using hz)
    have htimePos : 0 < PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z := by
      rw [profile_timeDerivative q.pos hr hρ ht]
      exact (W_derivative_signs q.pos hβ (hR.trans hcut)
        ht hy1).1
    have hkpos : 0 < k := by dsimp [k]; positivity
    have hkle : k ≤ A := by
      dsimp [k]
      calc
        A ^ (q.val - 1) ≤ A ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA (by linarith [hp2])
        _ = A := Real.rpow_one A
    have hdtdiv := StrictSingularEndpoint.classicalResidual_amplification_identity
      q f g z hApos hgradEventual htime (hbase_flux hz)
    have hnonneg : 0 ≤ k * PParabolic.Equation.classicalResidual q f z +
        (A - k) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z :=
      add_nonneg (mul_nonneg hkpos.le hres)
        (mul_nonneg (sub_nonneg.mpr hkle) htimePos.le)
    have hresamp : 0 ≤ PParabolic.Equation.classicalResidual q g z := hdtdiv ▸ hnonneg
    rw [PParabolic.Equation.classicalResidual] at hresamp
    rw [spaceTimeSpatialDivergence_eq_slice_local (hflux z hz)] at hresamp
    simpa only [PParabolic.Equation.spatialDivergence] using hresamp
  have hweakWith := PParabolic.Equation.smooth_to_weak_supersolution
    q G hGopen g hregular hflux hsign
  have hweak : PParabolic.IsWeakSupersolution q G g :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      q G hGopen g).mpr
      ⟨PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient g, hweakWith⟩
  have hcont : ContinuousOn g G := by
    intro z hz
    exact (continuousAt_const.mul (hprofile_smooth hz).continuousAt).continuousWithinAt
  change PParabolic.IsSuperparabolic q G (fun z => ((A * f z : ℝ) : EReal))
  exact PParabolic.Boundary.Internal.Comparison.continuous_weak_supersolution_is_superparabolic
    hn q G hGopen g hcont hweak

private theorem profile_cutoff {n : ℕ} (hn : 2 ≤ n)
    (q : PParabolic.Exponent) (hp : q.val = critical n) :
    ∃ R : ℝ, Rd q.val (((n : ℝ) + 1) / 2) ≤ R ∧
      ∀ ρ ≥ R,
        K n q.val (((n : ℝ) + 1) / 2) * majorant n q.val (2 - q.val) ρ ≤ 1 := by
  have hcrit := critical_bounds hn
  have hp1 : 1 < q.val := by rw [hp]; exact hcrit.1
  have hq : 0 < 2 - q.val := by rw [hp]; linarith [hcrit.2.1]
  obtain ⟨R, hR, _, hsmall⟩ := majorant_uniform n hp1 hq
    (K := K n q.val (((n : ℝ) + 1) / 2)) (δ := 1)
    (R₀ := Rd q.val (((n : ℝ) + 1) / 2)) (by norm_num)
  exact ⟨R, hR, hsmall⟩

private theorem amplified_profile_superparabolic_near_origin {n : ℕ}
    (hn : 2 ≤ n) (q : PParabolic.Exponent) (hp : q.val = critical n)
    {R : ℝ} (hR : Rd q.val (((n : ℝ) + 1) / 2) ≤ R)
    (hsmall : ∀ ρ ≥ R,
      K n q.val (((n : ℝ) + 1) / 2) * majorant n q.val (2 - q.val) ρ ≤ 1)
    {A : ℝ} (hA : 1 ≤ A) :
    PParabolic.IsSuperparabolic q
      (PParabolic.Examples.cuspDomain (n := n) q.val 1 ∩
        {z | PParabolic.spatialLength z.1 < Real.exp (-R)})
      (fun z => ((A * profile (n := n) q.val (((n : ℝ) + 1) / 2) z : ℝ) : EReal)) := by
  have hbaseResidual : ∀ z ∈ PParabolic.Examples.cuspDomain (n := n) q.val 1 ∩
      {z | PParabolic.spatialLength z.1 < Real.exp (-R)},
      0 ≤ PParabolic.Equation.classicalResidual q
        (profile (n := n) q.val (((n : ℝ) + 1) / 2)) z := by
    intro z hz
    exact profile_residual_nonneg_local hn q hp hR hz hsmall
  exact amplified_profile_superparabolic_from_residual hn q hp hR hbaseResidual hA

private theorem profile_superparabolic_congr_on {n : ℕ} {q : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)}
    {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic q U v) (he : EqOn v w U) :
    PParabolic.IsSuperparabolic q U w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfinite⟩
    exact ⟨hz, he hz ▸ hfinite⟩
  · intro a b s t hab hst hcl h hcont hpara hbd z hz
    rw [← he (hcl (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hcl h hcont hpara _ z hz
    intro y hy
    rw [he (hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box
      a b s t hst hy))]
    exact hbd y hy

private theorem doubleCritical_profile_barrierFamily {n : ℕ} (hn : 2 ≤ n)
    (q : PParabolic.Exponent) (hp : q.val = critical n) {R : ℝ}
    (hR : Rd q.val (((n : ℝ) + 1) / 2) ≤ R)
    (hsmall : ∀ ρ ≥ R,
      K n q.val (((n : ℝ) + 1) / 2) * majorant n q.val (2 - q.val) ρ ≤ 1) :
    ∃ w : ℕ → PParabolic.Space n × ℝ → EReal,
      PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily q
        (PParabolic.Examples.cuspDomain (n := n) q.val 1) 0 w := by
  classical
  let β := ((n : ℝ) + 1) / 2
  let Θ := PParabolic.Examples.cuspDomain (n := n) q.val 1
  let Kc := closure Θ
  let r₀ := Real.exp (-R)
  let c := f (1 / 4) R / 2
  let base := profile (n := n) q.val β
  let cap : PParabolic.Space n × ℝ → ℝ := fun z =>
    if PParabolic.spatialLength z.1 < r₀ then min c (base z) else c
  have hβ : 0 < β := by dsimp [β]; positivity
  have hR0 : 0 < R := by
    have hRd : 0 < Rd q.val β := by unfold Rd; positivity
    exact hRd.trans_le hR
  have hc : 0 < c := by
    dsimp [c]
    have hL : 0 < L R := Real.log_pos (Rd_bounds hR).1
    exact div_pos (Real.rpow_pos_of_pos hL _) (by norm_num)
  have hrad : Continuous (fun z : PParabolic.Space n × ℝ =>
      PParabolic.spatialLength z.1) :=
    PParabolic.Analysis.continuous_spatialLength.comp continuous_fst
  have hgeometry := PParabolic.Examples.sodaCan_geometry_all_parameters
    hn q.val 1 q.pos (by norm_num)
  have hDopen : IsOpen Θ := by simpa [Θ] using hgeometry.1
  have hDbdd : Bornology.IsBounded Θ := by simpa [Θ] using hgeometry.2.1
  have hDne : Θ.Nonempty := by simpa [Θ] using hgeometry.2.2.1
  have hfront : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ := by
    simpa [Θ] using hgeometry.2.2.2.2
  have hcapContinuous : ContinuousOn cap Kc := by
    dsimp [cap, Kc, Θ]
    apply ContinuousOn.if
    · intro z hz
      have heq : PParabolic.spatialLength z.1 = Real.exp (-R) :=
        frontier_lt_subset_eq hrad continuous_const hz.2
      have hne : z ≠ 0 := by
        intro he
        subst z
        have hlen0 : PParabolic.spatialLength (0 : PParabolic.Space n) = 0 := by
          simp [PParabolic.Analysis.spatialLength_eq_norm]
        have heq0 : (0 : ℝ) = Real.exp (-R) := by
          simpa only [Prod.fst_zero, hlen0] using heq
        exact (ne_of_gt (Real.exp_pos (-R))) heq0.symm
      have hb := profile_bounds_on_closed hn q.pos hβ hR0 hR hz.1 heq.le hne
      have hlog : -Real.log (PParabolic.spatialLength z.1) = R := by
        rw [heq, Real.log_exp]
        ring
      rw [hlog] at hb
      have hcle : c ≤ base z := by
        dsimp [c, base]
        exact hb.1
      exact min_eq_left hcle
    · have hcont := profile_continuous_on_cutoff hn q.pos hβ hR
      exact (continuousOn_const.inf hcont).mono (by
        intro z hz
        refine ⟨hz.1, ?_⟩
        exact closure_lt_subset_le hrad continuous_const hz.2)
    · exact continuousOn_const
  have hcapZero : cap 0 = 0 := by
    have hlen0 : PParabolic.spatialLength (0 : PParabolic.Space n) = 0 := by
      simp [PParabolic.Analysis.spatialLength_eq_norm]
    have hcut0 : PParabolic.spatialLength (0 : PParabolic.Space n) < r₀ := by
      simpa [r₀, hlen0] using Real.exp_pos (-R)
    simp [cap, hcut0, base, profile_zero, le_of_lt hc]
  have hcapPos : ∀ z ∈ Kc, z ≠ 0 → 0 < cap z := by
    intro z hz hne
    have hr := StrictSingularEndpoint.closed_coordinates hn q.pos hz hne |>.1
    by_cases hlt : PParabolic.spatialLength z.1 < r₀
    · have hb := profile_bounds_on_closed hn q.pos hβ hR0 hR hz hlt.le hne
      have hρ := le_trans hR (log_radius_cutoff hr hlt.le)
      have hprof : 0 < base z := by
        have hL : 0 < L (-Real.log (PParabolic.spatialLength z.1)) :=
          Real.log_pos (Rd_bounds hρ).1
        exact (div_pos (Real.rpow_pos_of_pos hL _) (by norm_num)).trans_le hb.1
      simpa [cap, base, hlt] using lt_min hc hprof
    · simpa [cap, hlt] using hc
  have hKcompact : IsCompact Kc := hDbdd.isCompact_closure
  let dist : PParabolic.Space n × ℝ → ℝ := fun z =>
    Real.sqrt (PParabolic.spatialLength z.1 ^ 2 + z.2 ^ 2)
  have hdist : Continuous dist := by fun_prop
  have hcapOnD : ContinuousOn cap Θ := hcapContinuous.mono subset_closure
  have h0K : (0 : PParabolic.Space n × ℝ) ∈ Kc := by
    change (0 : PParabolic.Space n × ℝ) ∈ closure Θ
    exact frontier_subset_closure hfront
  let w : ℕ → PParabolic.Space n × ℝ → EReal := fun j z =>
    ((((j : ℝ) + 1) * cap z : ℝ) : EReal)
  refine ⟨w, ?_⟩
  refine ⟨?_, ?_⟩
  · intro j
    constructor
    · intro z hz
      have hne : z ≠ 0 := by
        intro he
        subst z
        rcases hz with ⟨ht, _, _⟩
        norm_num at ht
      exact EReal.coe_pos.mpr (mul_pos (by positivity) (hcapPos z (subset_closure hz) hne))
    constructor
    · let G := Θ ∩ {z | PParabolic.spatialLength z.1 < r₀}
      have hGopen : IsOpen G := hDopen.inter (isOpen_lt hrad continuous_const)
      have hGsub : G ⊆ Θ := inter_subset_left
      let paste : PParabolic.Space n × ℝ → EReal :=
        PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G
          (fun _ => ((((j : ℝ) + 1) * c : ℝ) : EReal))
          (fun z => ((((j : ℝ) + 1) * base z : ℝ) : EReal))
      have hpasteEq : EqOn paste (fun z => ((((j : ℝ) + 1) * cap z : ℝ) : EReal)) Θ := by
        intro z hz
        by_cases hlt : PParabolic.spatialLength z.1 < r₀
        · have hzG : z ∈ G := ⟨hz, hlt⟩
          simp only [paste, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum,
            if_pos hzG, cap, hlt]
          have hmul : ((j : ℝ) + 1) * min c (base z) =
              min (((j : ℝ) + 1) * c) (((j : ℝ) + 1) * base z) :=
            mul_min_of_nonneg _ _ (by positivity)
          calc
            min ((((j : ℝ) + 1) * c : ℝ) : EReal)
                ((((j : ℝ) + 1) * base z : ℝ) : EReal) =
              EReal.orderEmbedding (min (((j : ℝ) + 1) * c)
                (((j : ℝ) + 1) * base z)) :=
                  (EReal.orderEmbedding.monotone.map_min).symm
            _ = EReal.orderEmbedding (((j : ℝ) + 1) * min c (base z)) := by rw [← hmul]
        · have hzG : z ∉ G := fun hzg => hlt hzg.2
          simp [paste, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum,
            hzG, cap, hlt]
      have hLsc : LowerSemicontinuousOn paste Θ := by
        have hcont : ContinuousOn
            (fun z => ((((j : ℝ) + 1) * cap z : ℝ) : EReal)) Θ :=
          continuous_coe_real_ereal.comp_continuousOn (continuousOn_const.mul hcapOnD)
        exact (hcont.congr hpasteEq).lowerSemicontinuousOn
      have hlocal : PParabolic.IsSuperparabolic q G
          (fun z => ((((j : ℝ) + 1) * base z : ℝ) : EReal)) := by
        have hA : 1 ≤ (j : ℝ) + 1 := by
          have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
          linarith
        exact amplified_profile_superparabolic_near_origin hn q hp hR hsmall hA
      have hsuper : PParabolic.IsSuperparabolic q Θ paste :=
        PParabolic.Dirichlet.SodaCan.constant_minimum_paste_all hn q Θ G
          hDopen hGopen hGsub (((j : ℝ) + 1) * c)
          (fun z => ((((j : ℝ) + 1) * base z : ℝ) : EReal)) hlocal hLsc
      have hsuperCap : PParabolic.IsSuperparabolic q Θ
          (fun z => ((((j : ℝ) + 1) * cap z : ℝ) : EReal)) :=
        profile_superparabolic_congr_on hsuper hpasteEq
      exact hsuperCap
    · have hcapLim : Tendsto cap (𝓝[Kc] 0) (𝓝 0) := by
        simpa only [hcapZero] using (hcapContinuous 0 h0K).tendsto
      have hmLim : Tendsto (fun z => ((j : ℝ) + 1) * cap z)
          (𝓝[Kc] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul hcapLim)
      have heLim : Tendsto (fun z => ((((j : ℝ) + 1) * cap z : ℝ) : EReal))
          (𝓝[Kc] 0) (𝓝 0) :=
        (continuous_coe_real_ereal.tendsto 0).comp hmLim
      simpa only [w] using heLim.mono_left (nhdsWithin_mono _ subset_closure)
  · intro k hk
    let E := Kc ∩ {z | (1 / (k : ℝ)) ≤ dist z}
    have hEcompact : IsCompact E := hKcompact.inter_right (isClosed_le continuous_const hdist)
    obtain ⟨δ, hδ, hδE⟩ := hEcompact.exists_forall_le'
      (hcapContinuous.mono inter_subset_left) (a := 0) (by
        intro z hz
        have hne : z ≠ 0 := by
          intro he
          have hcontr : (1 / (k : ℝ)) ≤ 0 := by
            have hz0 := he ▸ hz
            change (0 : PParabolic.Space n × ℝ) ∈ Kc ∧
              (1 / (k : ℝ)) ≤ dist 0 at hz0
            simpa [dist, PParabolic.Analysis.spatialLength_eq_norm] using hz0.2
          have hkpos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
          exact (not_le_of_gt hkpos) hcontr
        exact hcapPos z hz.1 hne)
    obtain ⟨j, hj⟩ := exists_nat_gt ((k : ℝ) / (δ / 2))
    have hlarge : (k : ℝ) < (j : ℝ) * (δ / 2) :=
      (div_lt_iff₀ (by linarith : (0 : ℝ) < δ / 2)).mp hj
    refine ⟨j, ?_⟩
    intro z hzfront hdistz
    have hzK : z ∈ Kc := frontier_subset_closure hzfront
    have hdistz' : 1 / (k : ℝ) ≤ dist z := by simpa using hdistz
    have hcapz : δ ≤ cap z := hδE z ⟨hzK, hdistz'⟩
    have hev : ∀ᶠ y in 𝓝[Kc] z, δ / 2 < cap y :=
      (hcapContinuous z hzK).eventually (Ioi_mem_nhds (by linarith [hδ]))
    have hevD : ∀ᶠ y in 𝓝[Θ] z, δ / 2 < cap y :=
      hev.filter_mono (nhdsWithin_mono _ subset_closure)
    have hbound : ∀ᶠ y in 𝓝[Θ] z,
        (k : EReal) ≤ ((((j : ℝ) + 1) * cap y : ℝ) : EReal) := by
      filter_upwards [hevD] with y hy
      apply EReal.coe_le_coe_iff.mpr
      have hstep : (j : ℝ) * (δ / 2) ≤ ((j : ℝ) + 1) * (δ / 2) := by
        apply mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith
      have hstep2 : ((j : ℝ) + 1) * (δ / 2) ≤ ((j : ℝ) + 1) * cap y :=
        mul_le_mul_of_nonneg_left hy.le (by positivity)
      exact le_of_lt (hlarge.trans_le (hstep.trans hstep2))
    exact le_liminf_of_le (h := hbound)

private theorem origin_regular_doubleCritical_unit {n : ℕ} (hn : 2 ≤ n)
    (q : PParabolic.Exponent) (hp : q.val = critical n) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn q
      (PParabolic.Examples.cuspDomain (n := n) q.val 1)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn q.val 1 q.pos (by norm_num)).2.2.2.2⟩ := by
  obtain ⟨R, hR, hsmall⟩ := profile_cutoff hn q hp
  obtain ⟨w, hw⟩ := doubleCritical_profile_barrierFamily hn q hp hR hsmall
  have hgeometry := PParabolic.Examples.sodaCan_geometry_all_parameters
    hn q.val 1 q.pos (by norm_num)
  exact PParabolic.Boundary.Regular.SodaCan.barrierFamily_implies_regular_all
    hn q (PParabolic.Examples.cuspDomain (n := n) q.val 1)
    hgeometry.2.2.1 hgeometry.1 hgeometry.2.1 0 hgeometry.2.2.2.2 w hw

/-- The double-critical endpoint barrier proof gives regularity at unit height. -/
theorem doubleCritical_regular_unit {n : ℕ} (hn : 2 ≤ n)
    (q : PParabolic.Exponent) (hp : q.val = critical n) :
    PParabolic.IsRegularBoundaryPoint q
      (PParabolic.Examples.cuspDomain (n := n) q.val 1)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn q.val 1 q.pos (by norm_num)).2.2.2.2⟩ := by
  exact (PParabolic.Perron.SodaCan.sourceRegularity_iff_public hn q
    (PParabolic.Examples.cuspDomain (n := n) q.val 1)
    ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
      hn q.val 1 q.pos (by norm_num)).2.2.2.2⟩).mp
      (origin_regular_doubleCritical_unit hn q hp)

/-- The endpoint regularity transports to every positive cusp height. -/
theorem doubleCritical_regular_all_heights {n : ℕ} (hn : 2 ≤ n)
    (q : PParabolic.Exponent) (hp : q.val = critical n)
    {θ : ℝ} (hθ : 0 < θ) :
    PParabolic.IsRegularBoundaryPoint q
      (PParabolic.Examples.cuspDomain (n := n) q.val θ)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn q.val θ q.pos hθ).2.2.2.2⟩ := by
  let U₁ := PParabolic.Examples.cuspDomain (n := n) q.val 1
  let Uθ := PParabolic.Examples.cuspDomain (n := n) q.val θ
  have hpre : PParabolic.Equation.Analysis.bb26TimeDilation (1 / θ) ⁻¹' U₁ = Uθ :=
    PParabolic.Examples.SodaCan.cuspDomain_timeDilation_preimage hθ
  have hfront₁ : (0 : PParabolic.Space n × ℝ) ∈ frontier U₁ := by
    simpa [U₁] using (PParabolic.Examples.sodaCan_geometry_all_parameters
      hn q.val 1 q.pos (by norm_num)).2.2.2.2
  have hfrontθ : (0 : PParabolic.Space n × ℝ) ∈ frontier Uθ := by
    simpa [Uθ] using (PParabolic.Examples.sodaCan_geometry_all_parameters
      hn q.val θ q.pos hθ).2.2.2.2
  have hb : 0 < (1 / θ : ℝ) := one_div_pos.mpr hθ
  have hpreFront : ((0 : PParabolic.Space n × ℝ) ∈
      frontier (PParabolic.Equation.Analysis.bb26TimeDilation (1 / θ) ⁻¹' U₁)) =
        ((0 : PParabolic.Space n × ℝ) ∈ frontier Uθ) :=
    congrArg (fun U : Set (PParabolic.Space n × ℝ) =>
      (0 : PParabolic.Space n × ℝ) ∈ frontier U) hpre
  let ξpre : frontier (PParabolic.Equation.Analysis.bb26TimeDilation (1 / θ) ⁻¹' U₁) :=
    ⟨0, hpreFront.mpr hfrontθ⟩
  have htransport := PParabolic.Examples.SodaCan.isPerronRegular_spaceTimeDilation_iff
    hn q (ne_of_lt (by rw [hp]; exact (critical_bounds hn).2.1)) hb U₁ ξpre
  have himage : PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph
      (1 / θ) hb U₁ ξpre =
        ⟨0, hfront₁⟩ := by
    apply Subtype.ext
    simp [ξpre, PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph,
      PParabolic.Equation.Analysis.frontierHomeomorph,
      PParabolic.Equation.Analysis.bb26TimeDilationHomeomorph,
      PParabolic.Equation.Analysis.bb26TimeDilation]
  have hunit := origin_regular_doubleCritical_unit hn q hp
  have hbase : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn q U₁
      (PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph
        (1 / θ) hb U₁ ξpre) := by
    rw [himage]
    exact hunit
  have hpreRegular := htransport.mpr hbase
  let regularAtOrigin : Set (PParabolic.Space n × ℝ) → Prop := fun U =>
    ∀ h0 : (0 : PParabolic.Space n × ℝ) ∈ frontier U,
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn q U ⟨0, h0⟩
  have hregularPre : regularAtOrigin
      (PParabolic.Equation.Analysis.bb26TimeDilation (1 / θ) ⁻¹' U₁) := by
    intro h0
    have hξeq : (⟨(0 : PParabolic.Space n × ℝ), h0⟩ :
        frontier (PParabolic.Equation.Analysis.bb26TimeDilation (1 / θ) ⁻¹' U₁)) = ξpre := by
      apply Subtype.ext
      rfl
    rw [hξeq]
    exact hpreRegular
  have hregularθ : regularAtOrigin Uθ := hpre ▸ hregularPre
  have htarget : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn q Uθ
      ⟨0, hfrontθ⟩ := hregularθ hfrontθ
  exact (PParabolic.Perron.SodaCan.sourceRegularity_iff_public hn q Uθ
    ⟨0, hfrontθ⟩).mp htarget

/-- At the double-critical exponent, regularity holds exactly for cusp
exponents at least the critical one. -/
theorem doubleCritical_classification {n : ℕ} (hn : 2 ≤ n)
    (q : PParabolic.Exponent) (hp : q.val = critical n)
    (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    PParabolic.IsRegularBoundaryPoint q
      (PParabolic.Examples.cuspDomain (n := n) l θ)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn l θ hl hθ).2.2.2.2⟩ ↔ q.val ≤ l := by
  by_cases hle : q.val ≤ l
  · constructor
    · intro _
      exact hle
    · intro _
      by_cases heq : q.val = l
      · subst l
        exact doubleCritical_regular_all_heights hn q hp hθ
      · have hlp : q.val < l := lt_of_le_of_ne hle heq
        have hlegacy := StrictSingularEndpoint.origin_regular_singular_above
          hn q (by rw [hp]; exact (critical_bounds hn).2.1) hlp hθ
        exact (PParabolic.Perron.SodaCan.sourceRegularity_iff_public hn q
          (PParabolic.Examples.cuspDomain (n := n) l θ)
          ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
            hn l θ hl hθ).2.2.2.2⟩).mp hlegacy
  · have hlp : l < q.val := lt_of_not_ge hle
    have hp2 : q.val ≠ 2 := ne_of_lt (by rw [hp]; exact (critical_bounds hn).2.1)
    have hq2 : q.val < 2 := by rw [hp]; exact (critical_bounds hn).2.1
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hpn : q.val < (n : ℝ) := hq2.trans_le hnR
    have hnot := PParabolic.Examples.SodaCan.Irregularity.origin_irregular_all_heights
      hn q hp2 hpn hl hlp hθ
    constructor
    · intro hregular
      exact False.elim (hnot ((PParabolic.Perron.SodaCan.sourceRegularity_iff_public hn q
        (PParabolic.Examples.cuspDomain (n := n) l θ)
        ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
          hn l θ hl hθ).2.2.2.2⟩).mp hregular))
    · intro hle'
      exact False.elim (hle hle')


end PParabolic.Examples.SodaCan.DoubleCriticalEndpoint

end
