/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Operator.Flux.HolderHelper
public import PParabolic.Equation.Operator.PositiveRadiusRadialResidual
public import PParabolic.Equation.Weak.DomainLocality
public import PParabolic.Equation.Weak.WeakTruncation
public import PParabolic.Examples.SodaCan.Irregularity
public import PParabolic.Boundary.Regular.SodaCanBarrierFamily
public import PParabolic.Examples.SodaCan.CriticalDimension
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
Native heat-operator identities and the cited higher-dimensional irregularity
branch for the power soda-can proof.

The irregularity proof is adapted from Soda-can commit
`e0a0e55b3934b70929110985784dc407477af8d3`: `formal/SodaCan/Background/Providers/HeatParameters.lean`
(`polynomial_lower_bound`), `formal/SodaCan/Heat/Approach.lean`
(`directProfile_heatPath_tendsto_zero`, `exists_heatPath_profile_gap`), and
`formal/SodaCan/Heat/Boundary.lean` (`boundaryValue_continuousOn`,
`boundaryDatum`, `boundaryDatum_origin_pos`,
`boundaryDatum_eq_profile_of_time_lt`). The scalar parameter package and
profile are supplied by the existing SC4 `Irregularity.parameters` and
`Irregularity.profile_residual_formula`; the path limit uses its existing
`approachCurve_tendsto`, `approachCurve_radius`, and
`profile_approachCurve_limit`. PParabolic's `smooth_to_weak_supersolution`,
continuous-weak-to-superparabolic, lower/upper Perron duality, and the sealed
`comparison_before` discharge the donor background assumptions at their
consumed forms. The boundary datum is extended to every positive height
directly, so no height hypothesis is introduced.

The higher-dimensional regular heat profile is adapted from Soda-can commit
`e0a0e55b3934b70929110985784dc407477af8d3`. Declaration-level maps for the
kernel and ODE blocks appear at their definitions below. The profile, geometry,
and barrier-family maps name the source declarations in the integral-profile
section.

The planar heat profile and its localized residual estimates below are adapted
from Soda-can commit `e0a0e55b3934b70929110985784dc407477af8d3`,
`formal/SodaCan/Heat/Logarithmic.lean`, `LogarithmicBoundary.lean`,
`LogarithmicFamily.lean`, and `LogarithmicWeak.lean`. Their declaration-level
maps are recorded at the planar block below. In particular,
`familyMember_eventually_eq_level_of_away` and `exists_uniform_family_index`
are from `LogarithmicBoundary.lean`; `LogarithmicFamily.lean` supplies
`logarithmic_heat_barrierFamily`. The cap-and-paste, local weak cover, and
arbitrary-height Perron application are re-proved against PParabolic's native
weak-supersolution and barrier-family APIs.

For `l ≥ 2`, the integral-profile and geometry arguments follow donor commit
`e0a0e55b3934b70929110985784dc407477af8d3`,
`formal/SodaCan/Heat/IntegralProfile.lean` (`G_source_integral`,
`G_hasDerivAt_source`, and `F_bounds`), `formal/SodaCan/Heat/Profile.lean`
(`directProfile_classicalRegularity`), `formal/SodaCan/Heat/Geometry.lean`
(`norm_le_spaceTimeLength` and `isCompact_spaceTimeLength_closedBall`), and
`formal/SodaCan/Heat/IntegralFamily.lean`
(`integralProfile_barrierFamily` and
`integralProfile_regular_of_barrierSufficiency`). The native integral
barrier-family implication supplies regularity for both `n = 2` and `n ≥ 3`.


**Complete declaration-level donor map (pinned commit `e0a0e55b3934b70929110985784dc407477af8d3`).** The source sweep enumerated all 227 named declaration commands in `PParabolic/Examples/SodaCan/HeatClassification.lean`. It records same-name body matches and near-identical bodies after comments and whitespace are removed, plus same-name native adaptations. Each entry gives donor path and line, donor declaration, and receiving declaration and line.
- `formal/SodaCan/CriticalDimension/Calculus.lean`: `55 coordinates → coordinates` (recv. `3386`); `76 power_derivative_div → power_derivative_div` (recv. `3551`); `83 W_derivative → W_derivative` (recv. `3557`)
- `formal/SodaCan/Degenerate/Profile.lean`: `198 profile_superparabolic → profile_superparabolic` (recv. `4070`) [adapted]
- `formal/SodaCan/Heat/IntegralODE.lean`: `13 NonnegativeReal → NonnegativeReal` (recv. `814`); `16 integralValue → integralValue` (recv. `817`); `20 H → H` (recv. `821`); `23 kernel_integrable → kernel_integrable` (recv. `824`); `27 kernel_norm_le_affinePowerKernel → kernel_norm_le_affinePowerKernel` (recv. `828`); `53 integralValue_continuous → integralValue_continuous` (recv. `854`); `98 H_continuous → H_continuous` (recv. `899`); `104 kernelYDeriv → kernelYDeriv` (recv. `905`); `107 kernel_hasDerivAt → kernel_hasDerivAt` (recv. `908`); `119 kernelYDeriv_continuousOn → kernelYDeriv_continuousOn` (recv. `920`); `130 kernelYDeriv_norm_le_affinePowerKernel → kernelYDeriv_norm_le_affinePowerKernel` (recv. `931`); `182 integral_kernel_hasDerivAt → integral_kernel_hasDerivAt` (recv. `983`); `238 kernelYDeriv_integrableOn → kernelYDeriv_integrableOn` (recv. `1039`); `258 H_literal_hasDerivAt → H_literal_hasDerivAt` (recv. `1059`); `264 H_literal_deriv → H_literal_deriv` (recv. `1065`); `270 kernelUDeriv → kernelUDeriv` (recv. `1071`); `274 kernel_hasDerivAt_u → kernel_hasDerivAt_u` (recv. `1075`); `290 kernelUDeriv_continuousOn → kernelUDeriv_continuousOn` (recv. `1091`); `331 kernelUDeriv_integrableOn → kernelUDeriv_integrableOn` (recv. `1132`); `371 neg_kernelUDeriv_integral_eq_one → neg_kernelUDeriv_integral_eq_one` (recv. `1172`); `389 integralODE_core → integralODE_core` (recv. `1190`); `433 H_integralODE → H_integralODE` (recv. `1234`); `451 H_integrand_positive → H_integrand_positive` (recv. `1252`); `459 integralValue_positive → integralValue_positive` (recv. `1260`); `486 H_positive → H_positive` (recv. `1287`); `491 integralValue_zero → integralValue_zero` (recv. `1292`); `496 H_zero → H_zero` (recv. `1297`)
- `formal/SodaCan/Heat/IntegralODE/Kernel.lean`: `11 q → q` (recv. `645`); `14 kernel → kernel` (recv. `648`); `17 q_bounds → q_bounds` (recv. `651`); `26 kernel_continuousOn → kernel_continuousOn` (recv. `660`); `38 kernel_isBigO_exp_neg → kernel_isBigO_exp_neg` (recv. `672`); `111 kernel_integrableOn → kernel_integrableOn` (recv. `745`); `118 affinePowerKernel → affinePowerKernel` (recv. `752`); `121 affinePowerKernel_continuousOn → affinePowerKernel_continuousOn` (recv. `755`); `130 affinePowerKernel_isBigO_exp_neg → affinePowerKernel_isBigO_exp_neg` (recv. `764`); `161 affinePowerKernel_integrableOn → affinePowerKernel_integrableOn` (recv. `795`)
- `formal/SodaCan/Heat/IntegralProfile.lean`: `14 NonnegativeReal → NonnegativeReal` (recv. `1386`); `16 carrierPoint → carrierPoint` (recv. `1388`); `22 Hinterval → Hinterval` (recv. `1394`); `25 continuous_Hinterval → continuous_Hinterval` (recv. `1397`); `32 Ginterval → Ginterval` (recv. `1404`); `35 G → G` (recv. `1407`); `37 Hinterval_eq_source → Hinterval_eq_source` (recv. `1409`); `41 Ginterval_hasDerivAt → Ginterval_hasDerivAt` (recv. `1413`); `48 G_hasDerivAt → G_hasDerivAt` (recv. `1420`); `52 G_source_integral → G_source_integral` (recv. `1424`); `63 continuous_Ginterval → continuous_Ginterval` (recv. `1435`); `69 HsourceIntegrand → HsourceIntegrand` (recv. `1441`); `72 GsourceReal → GsourceReal` (recv. `1444`); `75 Gsource_eq_Ginterval → Gsource_eq_Ginterval` (recv. `1447`); `84 G_hasDerivAt_source → G_hasDerivAt_source` (recv. `1456`); `97 Hinterval_nonneg → Hinterval_nonneg` (recv. `1469`); `101 G_nonneg → G_nonneg` (recv. `1473`); `106 AttainedBounds → AttainedBounds` (recv. `1478`); `114 exists_attainedBounds → exists_attainedBounds` (recv. `1486`); `132 attainedBounds → attainedBounds` (recv. `1504`); `136 M_H → M_H` (recv. `1508`); `140 M_G → M_G` (recv. `1512`); `143 H_range_bddAbove → H_range_bddAbove` (recv. `1515`); `153 G_range_bddAbove → G_range_bddAbove` (recv. `1525`); `161 H_le_M_H → H_le_M_H` (recv. `1533`); `167 M_H_le_of_upper → M_H_le_of_upper` (recv. `1539`); `177 G_le_M_G → G_le_M_G` (recv. `1549`); `182 M_G_le_of_upper → M_G_le_of_upper` (recv. `1554`); `190 M_H_pos → M_H_pos` (recv. `1562`); `196 M_G_nonneg → M_G_nonneg` (recv. `1568`); `203 alpha → alpha` (recv. `1575`); `206 alpha_pos → alpha_pos` (recv. `1578`); `213 alpha_mul_M_G_le_quarter → alpha_mul_M_G_le_quarter` (recv. `1585`); `223 alpha_mul_control_le_quarter → alpha_mul_control_le_quarter` (recv. `1595`); `233 Finterval → Finterval` (recv. `1605`); `236 F → F` (recv. `1608`); `239 F_bounds → F_bounds` (recv. `1611`); `252 F_hasDerivAt → F_hasDerivAt` (recv. `1624`); `261 Hprime → Hprime` (recv. `1633`); `265 Hinterval_hasDerivAt → Hinterval_hasDerivAt` (recv. `1637`); `280 Hinterval_deriv_eq_Hprime → Hinterval_deriv_eq_Hprime` (recv. `1652`); `294 continuousOn_Hprime → continuousOn_Hprime` (recv. `1666`); `307 toSpanSingleton_eq_smul → toSpanSingleton_eq_smul` (recv. `1679`); `312 Hinterval_contDiffAt_one → Hinterval_contDiffAt_one` (recv. `1684`); `331 G_contDiffAt_two → G_contDiffAt_two` (recv. `1703`); `344 G_contDiffAt_two_source → G_contDiffAt_two_source` (recv. `1716`); `356 F_contDiffAt_two → F_contDiffAt_two` (recv. `1728`); `381 F_contDiffAt_two_source → F_contDiffAt_two_source` (recv. `1753`); `400 F_carrierPoint_eq_Finterval → F_carrierPoint_eq_Finterval` (recv. `1772`); `408 radialSource → radialSource` (recv. `1780`); `412 radialActual → radialActual` (recv. `1784`); `418 heatProfileRaw → heatProfileRaw` (recv. `1790`); `425 SourceCusp → SourceCusp` (recv. `1797`); `429 PositiveSimilarity → PositiveSimilarity` (recv. `1801`); `432 sourceSimilarity → sourceSimilarity` (recv. `1804`); `441 heatProfile → heatProfile` (recv. `1813`); `449 heatProfile_source_literal → heatProfile_source_literal` (recv. `1821`); `465 heatProfileRaw_eq_source → heatProfileRaw_eq_source` (recv. `1837`); `479 radialActual_eq_radialSource → radialActual_eq_radialSource` (recv. `1851`); `487 radialActual_eventually_eq_radialSource_r → radialActual_eventually_eq_radialSource_r` (recv. `1859`); `493 radialActual_eventually_eq_radialSource_t → radialActual_eventually_eq_radialSource_t` (recv. `1865`); `499 radialSource_contDiffAt_two_r → radialSource_contDiffAt_two_r` (recv. `1871`); `522 heatProfile_radial_contDiffAt_two → heatProfile_radial_contDiffAt_two` (recv. `1894`); `530 similarity_hasDerivAt_radius → similarity_hasDerivAt_radius` (recv. `2143`); `541 similarity_hasDerivAt_time → similarity_hasDerivAt_time` (recv. `2154`); `546 radialSource_hasDerivAt_radius → radialSource_hasDerivAt_radius` (recv. `2159`); `600 Binterval → Binterval` (recv. `2213`); `603 Binterval_hasDerivAt → Binterval_hasDerivAt` (recv. `2216`); `641 radialSlope → radialSlope` (recv. `2254`); `646 radialSource_deriv_eq_slope → radialSource_deriv_eq_slope` (recv. `2259`); `654 radialSource_second_deriv_formula → radialSource_second_deriv_formula` (recv. `2267`); `730 radialSource_time_deriv_formula → radialSource_time_deriv_formula` (recv. `2343`); `760 radialActual_time_deriv_formula → radialActual_time_deriv_formula` (recv. `2373`); `770 radialActual_first_deriv_formula → radialActual_first_deriv_formula` (recv. `2383`); `781 radialActual_second_deriv_formula → radialActual_second_deriv_formula` (recv. `2394`); `796 radial_residual_bracket → radial_residual_bracket` (recv. `2409`); `818 heatProfileRaw_residual_ge_half → heatProfileRaw_residual_ge_half` (recv. `2431`); `979 heatProfileRaw_residual_pos → heatProfileRaw_residual_pos` (recv. `2578`); `995 heatProfile_residual_ge_half → heatProfile_residual_ge_half` (recv. `2594`); `1011 heatProfile_residual_pos → heatProfile_residual_pos` (recv. `2610`)
- `formal/SodaCan/Heat/Logarithmic.lean`: `18 ell → ell` (recv. `3187`); `21 exponent → exponent` (recv. `3190`); `24 profile → profile` (recv. `3193`); `29 threshold → threshold` (recv. `3198`); `33 localCusp → localCusp` (recv. `3202`); `37 exponent_eq → exponent_eq` (recv. `3206`); `42 profile_eq_literal → profile_eq_literal` (recv. `3211`); `47 ell_pos → ell_pos` (recv. `3216`); `51 ell_lt_one → ell_lt_one` (recv. `3220`); `56 parameter_bounds → parameter_bounds` (recv. `3225`); `78 threshold_spec → threshold_spec` (recv. `3247`); `133 localCusp_subset → localCusp_subset` (recv. `3302`); `188 E_negative_two → E_negative_two` (recv. `3357`); `218 profile_time_positive → profile_time_positive` (recv. `3412`); `249 profile_laplacian_two → profile_laplacian_two` (recv. `3723`) [adapted]; `276 rho_ge_cutoff → rho_ge_cutoff` (recv. `3832`); `284 tail_bound → tail_bound` (recv. `3840`); `325 profile_heat_residual_local → profile_heat_residual_local` (recv. `3881`); `444 profile_heat_residual → profile_heat_residual` (recv. `4000`)
- `formal/SodaCan/Heat/LogarithmicBoundary.lean`: `22 exponent_bounds → exponent_bounds` (recv. `4119`); `39 profile_bounds_unit → profile_bounds_unit` (recv. `4134`); `69 profile_interface_strict → profile_interface_strict` (recv. `4160`); `107 profile_origin_limit → profile_origin_limit` (recv. `4195`); `148 level → level` (recv. `4250`); `151 level_eq → level_eq` (recv. `4253`); `157 level_tendsto_atTop → level_tendsto_atTop` (recv. `4258`); `169 familyMember → familyMember` (recv. `4264`); `175 familyMember_eq_level_of_radius → familyMember_eq_level_of_radius` (recv. `4268`); `198 familyMember_positive → familyMember_positive` (recv. `4274`) [adapted]; `233 familyMember_origin_limit → familyMember_origin_limit` (recv. `4299`) [adapted]; `270 separationRadius → separationRadius` (recv. `4344`); `274 separationRadius_pos → separationRadius_pos` (recv. `4347`); `282 separationRadius_le_spatialLength → separationRadius_le_spatialLength` (recv. `4353`) [adapted]; `333 exists_uniform_index → exists_uniform_index` (recv. `4409`); `355 uniform_index_level_ge → uniform_index_level_ge` (recv. `4429`)
- `formal/SodaCan/Heat/LogarithmicFamily.lean`: `25 heatExponent → heatExponent` (recv. `94`); `29 rawMember → rawMember` (recv. `4449`); `34 pastedMember → pastedMember` (recv. `4459`) [adapted]; `97 rawMember_continuousOn → rawMember_continuousOn` (recv. `4474`) [adapted]; `183 pastedMember_superparabolic → pastedMember_superparabolic` (recv. `4541`) [adapted]; `289 logarithmic_heat_barrierFamily → logarithmic_heat_barrierFamily` (recv. `4804`) [adapted]
- Same-name lookalikes excluded after body comparison: local `sodaCan` and `sodaCan_bounds` compatibility declarations (receiving lines 1294, 1296, 3127, 3130) have native carrier bodies.
- Inlined/renamed donor step: `formal/SodaCan/Heat/LogarithmicBoundary.lean:377` `familyMember_eventually_eq_level_of_away` → `logarithmic_heat_barrierFamily` (recv. `4804`).
- Inlined/renamed donor step: `formal/SodaCan/Heat/LogarithmicBoundary.lean:416` `exists_uniform_family_index` → `logarithmic_heat_barrierFamily` (recv. `4804`).
- Inlined/renamed donor step: `formal/SodaCan/Heat/LogarithmicWeak.lean:61` `profile_isWeakSupersolution` → `profile_weakSupersolutionWith` (recv. `4008`).
- Inlined/renamed donor step: `formal/SodaCan/Heat/Profile.lean:170` `directProfile_classicalRegularity` → `heat_origin_regular_integral_any` (recv. `3082`).
- Inlined/renamed donor step: `formal/SodaCan/Heat/IntegralFamily.lean:166` `integralProfile_barrierFamily` → `heat_origin_regular_integral_any` (recv. `3082`).
- Inlined/renamed donor step: `formal/SodaCan/Heat/IntegralFamily.lean:254` `integralProfile_regular_of_barrierSufficiency` → `heat_origin_regular_integral_any` (recv. `3082`).
-/

@[expose] public section

namespace PParabolic.Examples.SodaCan.HeatClassification

/-- The heat equation is the `p = 2` member of the native exponent API. -/
def heatExponent : PParabolic.Exponent := ⟨2, by norm_num⟩

/-- At the heat exponent, the nonlinear flux is the identity. -/
theorem heatFlux_identity {n : ℕ} (ξ : PParabolic.HilbertVec n) :
    PParabolic.Equation.pFlux heatExponent ξ = ξ := by
  exact PParabolic.Equation.Internal.pFlux_eq_self_of_two heatExponent rfl ξ

/-- The native radial divergence identity reduces to the usual heat
Laplacian formula at positive radius. -/
theorem heatRadialDivergence {n : ℕ} {f : ℝ → ℝ}
    {x : PParabolic.Space n}
    (hf : ContDiffAt ℝ 1 f (PParabolic.spatialLength x))
    (hr : 0 < PParabolic.spatialLength x)
    (h2 : HasDerivAt (deriv f) (deriv (deriv f) (PParabolic.spatialLength x))
      (PParabolic.spatialLength x)) :
    PParabolic.Equation.spatialDivergence
        (fun y => PParabolic.Equation.pFlux heatExponent
          (PParabolic.Equation.Internal.radialSliceGradient f y)) x =
      deriv (deriv f) (PParabolic.spatialLength x) +
        ((n : ℝ) - 1) / PParabolic.spatialLength x *
          deriv f (PParabolic.spatialLength x) := by
  simpa only [heatExponent] using
    PParabolic.Equation.spatialDivergence_pFlux_radial_heat_local hf hr h2

end PParabolic.Examples.SodaCan.HeatClassification

namespace PParabolic.Examples.SodaCan.HeatClassification

open Set Filter MeasureTheory
open scoped Topology ContDiff
open PParabolic.Examples.SodaCan

private noncomputable def sourceHeatParameters {n : ℕ} (hn : 3 ≤ n)
    {l : ℝ} (hl : 0 < l) (hl2 : l < 2) :
    Irregularity.Parameters n 2 l := by
  have hpn : (2 : ℝ) < (n : ℝ) := by
    exact_mod_cast (show 2 < n by omega)
  exact Classical.choice (Irregularity.parameters (by norm_num) hpn hl hl2)

/-- The boundary values used with the heat irregularity profile.  On the
negative-time part of the boundary this agrees with the profile; the first
term supplies the positive value at the origin on the top face. -/
noncomputable def heatBoundaryValue {n : ℕ} {l θ : ℝ}
    (P : Irregularity.Parameters n 2 l) (z : PParabolic.Space n × ℝ) : ℝ :=
  θ ^ (P.gamma / l) * (1 - PParabolic.spatialLength z.1) +
    PParabolic.spatialLength z.1 ^ (1 - P.gamma) * (-z.2) ^ (P.gamma / l) -
      P.amplitude * (-z.2) ^ P.delta

theorem heatBoundaryValue_continuous {n : ℕ} {l θ : ℝ}
    (P : Irregularity.Parameters n 2 l) (hl : 0 < l) :
    Continuous (heatBoundaryValue (l := l) (θ := θ) P) := by
  have hr : Continuous (fun z : PParabolic.Space n × ℝ =>
      PParabolic.spatialLength z.1) :=
    PParabolic.Analysis.continuous_spatialLength.comp continuous_fst
  exact ((continuous_const.mul (continuous_const.sub hr)).add
    (((Real.continuous_rpow_const (sub_pos.mpr P.gamma_lt_one).le).comp hr).mul
      ((Real.continuous_rpow_const (div_pos P.gamma_pos hl).le).comp
        continuous_snd.neg))).sub
      (continuous_const.mul
        ((Real.continuous_rpow_const P.delta_pos.le).comp continuous_snd.neg))

noncomputable def heatBoundaryDatum {n : ℕ} {l θ : ℝ}
    (P : Irregularity.Parameters n 2 l) (hl : 0 < l) (_hθ : 0 < θ) :
    ContinuousMap (frontier (PParabolic.Examples.cuspDomain (n := n) l θ)) ℝ :=
  ⟨fun z => heatBoundaryValue (l := l) (θ := θ) P z.1,
    (heatBoundaryValue_continuous P hl).comp continuous_subtype_val⟩

private theorem heatBoundaryValue_origin {n : ℕ} {l θ : ℝ}
    (P : Irregularity.Parameters n 2 l) (hl : 0 < l) (_hθ : 0 < θ) :
    heatBoundaryValue (l := l) (θ := θ) P (0 : PParabolic.Space n × ℝ) =
      θ ^ (P.gamma / l) := by
  have hγl : 0 < P.gamma / l := div_pos P.gamma_pos hl
  simp [heatBoundaryValue, PParabolic.Analysis.spatialLength_eq_norm,
    PParabolic.HilbertVec.ofVec,
    Real.zero_rpow (sub_pos.mpr P.gamma_lt_one).ne',
    Real.zero_rpow hγl.ne', Real.zero_rpow P.delta_pos.ne']

private theorem heatBoundaryValue_eq_profile {n : ℕ} (hn : 2 ≤ n)
    {l θ : ℝ} (P : Irregularity.Parameters n 2 l)
    (hl : 0 < l) (hθ : 0 < θ) {z : PParabolic.Space n × ℝ}
    (hz : z ∈ frontier (PParabolic.Examples.cuspDomain (n := n) l θ))
    (ht : z.2 < 0) :
    heatBoundaryValue (l := l) (θ := θ) P z =
      Irregularity.profile P.gamma l P.delta P.amplitude z := by
  have hfaces := PParabolic.Examples.cuspDomain_frontier_faces_all_parameters
    hn l θ hl hθ z hz
  rcases hfaces.1 with htop | hrest
  · exact (ne_of_lt ht (by linarith [htop])).elim
  · rcases hrest with hbottom | hlateral
    · have hr : 0 < PParabolic.spatialLength z.1 := by
        by_contra hnot
        have hzero : PParabolic.spatialLength z.1 = 0 :=
          le_antisymm (le_of_not_gt hnot) (Real.sqrt_nonneg _)
        have hz0 := hfaces.2 hzero
        have : z.2 = 0 := by simpa using congrArg Prod.snd hz0
        linarith
      have hs : -z.2 = θ * PParabolic.spatialLength z.1 ^ l := hbottom
      have hpow : (θ * PParabolic.spatialLength z.1 ^ l) ^ (P.gamma / l) =
          θ ^ (P.gamma / l) * PParabolic.spatialLength z.1 ^ P.gamma := by
        have hpowr : (PParabolic.spatialLength z.1 ^ l) ^ (P.gamma / l) =
            PParabolic.spatialLength z.1 ^ P.gamma := by
          calc
            (PParabolic.spatialLength z.1 ^ l) ^ (P.gamma / l) =
                PParabolic.spatialLength z.1 ^ (l * (P.gamma / l)) :=
              (Real.rpow_mul (Real.sqrt_nonneg _) l (P.gamma / l)).symm
            _ = PParabolic.spatialLength z.1 ^ P.gamma := by
              congr 1
              field_simp [hl.ne']
        calc
          (θ * PParabolic.spatialLength z.1 ^ l) ^ (P.gamma / l) =
              θ ^ (P.gamma / l) *
                (PParabolic.spatialLength z.1 ^ l) ^ (P.gamma / l) :=
            Real.mul_rpow hθ.le (Real.rpow_nonneg (Real.sqrt_nonneg _) l)
          _ = θ ^ (P.gamma / l) * PParabolic.spatialLength z.1 ^ P.gamma := by
            rw [hpowr]
      have hrad : PParabolic.spatialLength z.1 ^ (1 - P.gamma) *
          PParabolic.spatialLength z.1 ^ P.gamma = PParabolic.spatialLength z.1 := by
        rw [← Real.rpow_add hr, show 1 - P.gamma + P.gamma = 1 by ring,
          Real.rpow_one]
      have hrad' : PParabolic.spatialLength z.1 ^ P.gamma *
          PParabolic.spatialLength z.1 ^ (-P.gamma) = 1 := by
        rw [← Real.rpow_add hr, show P.gamma + -P.gamma = 0 by ring,
          Real.rpow_zero]
      change θ ^ (P.gamma / l) * (1 - PParabolic.spatialLength z.1) +
        PParabolic.spatialLength z.1 ^ (1 - P.gamma) *
          (-z.2) ^ (P.gamma / l) - P.amplitude * (-z.2) ^ P.delta =
        (-z.2) ^ (P.gamma / l) * PParabolic.spatialLength z.1 ^ (-P.gamma) -
          P.amplitude * (-z.2) ^ P.delta
      rw [hs, hpow]
      calc
        θ ^ (P.gamma / l) * (1 - PParabolic.spatialLength z.1) +
            PParabolic.spatialLength z.1 ^ (1 - P.gamma) *
              (θ ^ (P.gamma / l) * PParabolic.spatialLength z.1 ^ P.gamma) -
            P.amplitude * (θ * PParabolic.spatialLength z.1 ^ l) ^ P.delta =
          θ ^ (P.gamma / l) * (1 - PParabolic.spatialLength z.1) +
            θ ^ (P.gamma / l) *
              (PParabolic.spatialLength z.1 ^ (1 - P.gamma) *
                PParabolic.spatialLength z.1 ^ P.gamma) -
            P.amplitude * (θ * PParabolic.spatialLength z.1 ^ l) ^ P.delta := by ring
        _ = θ ^ (P.gamma / l) * (1 - PParabolic.spatialLength z.1) +
            θ ^ (P.gamma / l) * PParabolic.spatialLength z.1 -
            P.amplitude * (θ * PParabolic.spatialLength z.1 ^ l) ^ P.delta := by rw [hrad]
        _ = θ ^ (P.gamma / l) -
            P.amplitude * (θ * PParabolic.spatialLength z.1 ^ l) ^ P.delta := by ring
        _ = θ ^ (P.gamma / l) *
            (PParabolic.spatialLength z.1 ^ P.gamma *
              PParabolic.spatialLength z.1 ^ (-P.gamma)) -
            P.amplitude * (θ * PParabolic.spatialLength z.1 ^ l) ^ P.delta := by
              rw [hrad']
              ring
        _ = _ := by ring
    · have hr : PParabolic.spatialLength z.1 = 1 := by
        have hθr : PParabolic.spatialLength z.1 ^ l = 1 := by
          nlinarith [hlateral]
        by_contra hne
        have hr0 : 0 ≤ PParabolic.spatialLength z.1 := Real.sqrt_nonneg _
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hh := Real.rpow_lt_rpow hr0 hlt hl
          rw [hθr, Real.one_rpow] at hh
          linarith
        · have hh := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) hgt hl
          rw [hθr, Real.one_rpow] at hh
          linarith
      simp [heatBoundaryValue, Irregularity.profile, Irregularity.radial,
        Irregularity.phi, hr]

private theorem heatPastBoundaryLimit {n : ℕ} (hn : 2 ≤ n)
    {l θ : ℝ} (P : Irregularity.Parameters n 2 l)
    (hl : 0 < l) (hθ : 0 < θ) {z : PParabolic.Space n × ℝ}
    (hz : z ∈ frontier (PParabolic.Examples.cuspDomain (n := n) l θ))
    (ht : z.2 < 0) :
    Tendsto (fun w =>
      (Irregularity.profile P.gamma l P.delta P.amplitude w : EReal))
      (𝓝[PParabolic.Examples.cuspDomain (n := n) l θ] z)
      (𝓝 (heatBoundaryValue (l := l) (θ := θ) P z : EReal)) := by
  have hfaces := PParabolic.Examples.cuspDomain_frontier_faces_all_parameters
    hn l θ hl hθ z hz
  have hr : 0 < PParabolic.spatialLength z.1 := by
    by_contra hnot
    have hzero : PParabolic.spatialLength z.1 = 0 :=
      le_antisymm (le_of_not_gt hnot) (Real.sqrt_nonneg _)
    have hz0 := hfaces.2 hzero
    have : z.2 = 0 := by simpa using congrArg Prod.snd hz0
    linarith
  have htpos : 0 < -z.2 := by linarith
  have hcont := (Irregularity.profile_contDiffAt_two
    P.gamma l P.delta P.amplitude hr htpos).continuousAt
  have hreal : Tendsto
      (Irregularity.profile P.gamma l P.delta P.amplitude)
      (𝓝[PParabolic.Examples.cuspDomain (n := n) l θ] z)
      (𝓝 (Irregularity.profile P.gamma l P.delta P.amplitude z)) :=
    hcont.continuousWithinAt.tendsto
  rw [heatBoundaryValue_eq_profile hn P hl hθ hz ht]
  exact continuous_coe_real_ereal.continuousAt.tendsto.comp hreal

private theorem heatProfile_residual_nonneg {n : ℕ} {l : ℝ}
    (P : Irregularity.Parameters n 2 l) (hl : 0 < l)
    {z : PParabolic.Space n × ℝ}
    (hr : 0 < PParabolic.spatialLength z.1) (ht : 0 < -z.2) :
    0 ≤ PParabolic.Equation.classicalResidual heatExponent
      (Irregularity.profile P.gamma l P.delta P.amplitude) z := by
  have hφ : 0 < Irregularity.phi P.gamma l
      (PParabolic.spatialLength z.1) z.2 := by
    dsimp [Irregularity.phi]
    exact mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hr _)
  have hy : 0 ≤ Irregularity.phi P.gamma l
      (PParabolic.spatialLength z.1) z.2 / (-z.2) ^ P.delta :=
    div_nonneg hφ.le (Real.rpow_pos_of_pos ht _).le
  rw [Irregularity.profile_residual_formula heatExponent P hl hr ht]
  exact mul_nonneg (Real.rpow_nonneg ht.le _) (P.polynomial _ hy)

private theorem heat_contDiffAt_testSpatialGradient {n : ℕ}
    {f : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (hfd : ContDiffAt ℝ 2 f z) :
    ContDiffAt ℝ 1
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) z := by
  have hfd' : ContDiffAt ℝ 1 (fderiv ℝ f) z :=
    hfd.fderiv_right (m := 1) (by norm_num)
  have hcoords : ContDiffAt ℝ 1
      (fun y : PParabolic.Space n × ℝ => fun i : Fin n =>
        fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) z := by
    apply contDiffAt_pi.mpr
    intro i
    exact hfd'.clm_apply contDiffAt_const
  change ContDiffAt ℝ 1
    (PParabolic.HilbertVec.ofVecL n ∘
      fun y : PParabolic.Space n × ℝ => fun i : Fin n =>
        fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) z
  exact ((PParabolic.HilbertVec.ofVecL n).contDiff.contDiffAt.comp z hcoords)

private theorem heat_spaceTimeSpatialDivergence_eq_slice_local {n : ℕ}
    {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {x : PParabolic.Space n} {t : ℝ} (hF : ContDiffAt ℝ 1 F (x, t)) :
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
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i ∘ F)
        (x, t)
      exact (((PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i).contDiff).contDiffAt.comp (x, t) hF)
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

private theorem heatProfile_weakSupersolution {n : ℕ} (hn : 2 ≤ n)
    {l θ : ℝ} (P : Irregularity.Parameters n 2 l)
    (hl : 0 < l) (hθ : 0 < θ) :
    PParabolic.IsWeakSupersolution heatExponent
      (PParabolic.Examples.cuspDomain (n := n) l θ)
      (Irregularity.profile P.gamma l P.delta P.amplitude) := by
  let U := PParabolic.Examples.cuspDomain (n := n) l θ
  let f := Irregularity.profile (n := n) P.gamma l P.delta P.amplitude
  have hopen := (PParabolic.Examples.sodaCan_geometry_all_parameters
    hn l θ hl hθ).1
  have hregular : ∀ y ∈ U, ContDiffAt ℝ 1 f y := by
    intro y hy
    rcases hy with ⟨ht, htime, _⟩
    have hr : 0 < PParabolic.spatialLength y.1 := by
      by_contra hnot
      have hzero : PParabolic.spatialLength y.1 = 0 :=
        le_antisymm (le_of_not_gt hnot) (Real.sqrt_nonneg _)
      rw [hzero, Real.zero_rpow hl.ne'] at htime
      linarith
    exact (Irregularity.profile_contDiffAt_two P.gamma l P.delta P.amplitude hr ht).of_le
      (by norm_num)
  have hflux : ∀ y ∈ U, ContDiffAt ℝ 1
      (fun z => PParabolic.Equation.pFlux heatExponent
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z)) y := by
    intro y hy
    rcases hy with ⟨ht, htime, _⟩
    have hr : 0 < PParabolic.spatialLength y.1 := by
      by_contra hnot
      have hzero : PParabolic.spatialLength y.1 = 0 :=
        le_antisymm (le_of_not_gt hnot) (Real.sqrt_nonneg _)
      rw [hzero, Real.zero_rpow hl.ne'] at htime
      linarith
    have hprof := Irregularity.profile_contDiffAt_two P.gamma l P.delta P.amplitude hr ht
    have hgrad := heat_contDiffAt_testSpatialGradient hprof
    have hfluxId : PParabolic.Equation.pFlux heatExponent =
        (fun ξ : PParabolic.HilbertVec n => ξ) := by
      funext ξ
      exact heatFlux_identity ξ
    change ContDiffAt ℝ 1
      ((PParabolic.Equation.pFlux heatExponent) ∘
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) y
    rw [hfluxId]
    exact hgrad
  have hsign : ∀ᵐ y ∂volume.restrict U,
      0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f y -
        ∑ i : Fin n,
          fderiv ℝ (fun x : PParabolic.Space n =>
            PParabolic.Equation.pFlux heatExponent
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (x, y.2)) i)
            y.1 (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    apply (ae_restrict_iff' hopen.measurableSet).2
    filter_upwards with y
    intro hy
    have hyU := hy
    rcases hy with ⟨ht, htime, _⟩
    have hr : 0 < PParabolic.spatialLength y.1 := by
      by_contra hnot
      have hzero : PParabolic.spatialLength y.1 = 0 :=
        le_antisymm (le_of_not_gt hnot) (Real.sqrt_nonneg _)
      rw [hzero, Real.zero_rpow hl.ne'] at htime
      linarith
    have hres := heatProfile_residual_nonneg P hl hr ht
    rw [PParabolic.Equation.classicalResidual] at hres
    rw [heat_spaceTimeSpatialDivergence_eq_slice_local (hflux y hyU)] at hres
    simpa only [PParabolic.Equation.spatialDivergence] using hres
  have hweakWith := PParabolic.Equation.smooth_to_weak_supersolution
    heatExponent U hopen f hregular hflux hsign
  exact (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      heatExponent U hopen f).mpr
    ⟨PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f, hweakWith⟩

private theorem heatProfile_superparabolic {n : ℕ} (hn : 2 ≤ n)
    {l θ : ℝ} (P : Irregularity.Parameters n 2 l)
    (hl : 0 < l) (hθ : 0 < θ) :
    PParabolic.IsSuperparabolic heatExponent
      (PParabolic.Examples.cuspDomain (n := n) l θ)
      (fun z => (Irregularity.profile P.gamma l P.delta P.amplitude z : EReal)) := by
  let U := PParabolic.Examples.cuspDomain (n := n) l θ
  let f := Irregularity.profile (n := n) P.gamma l P.delta P.amplitude
  have hopen := (PParabolic.Examples.sodaCan_geometry_all_parameters
    hn l θ hl hθ).1
  have hcont : ContinuousOn f U := by
    intro z hz
    rcases hz with ⟨ht, htime, _⟩
    have hr : 0 < PParabolic.spatialLength z.1 := by
      by_contra hnot
      have hzero : PParabolic.spatialLength z.1 = 0 :=
        le_antisymm (le_of_not_gt hnot) (Real.sqrt_nonneg _)
      rw [hzero, Real.zero_rpow hl.ne'] at htime
      linarith
    have hprofSmooth := Irregularity.profile_contDiffAt_two
      P.gamma l P.delta P.amplitude hr ht
    exact hprofSmooth.continuousAt.continuousWithinAt
  exact PParabolic.Boundary.Internal.Comparison.continuous_weak_supersolution_is_superparabolic
    hn heatExponent U hopen f hcont (heatProfile_weakSupersolution hn P hl hθ)

private theorem heatLowerPerron_le_profile {n : ℕ} (hn : 2 ≤ n)
    {l θ : ℝ} (P : Irregularity.Parameters n 2 l)
    (hl : 0 < l) (hθ : 0 < θ) {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l θ) (ht : z.2 < 0) :
    PParabolic.lowerPerronEnvelope heatExponent
      (PParabolic.Examples.cuspDomain (n := n) l θ)
      (heatBoundaryDatum P hl hθ) z ≤
      (Irregularity.profile P.gamma l P.delta P.amplitude z : EReal) := by
  let U := PParabolic.Examples.cuspDomain (n := n) l θ
  let f := heatBoundaryDatum P hl hθ
  let w := fun z => (Irregularity.profile (n := n) P.gamma l P.delta P.amplitude z : EReal)
  obtain ⟨hopen, hbounded, hne, _hclosure, _hfront⟩ :=
    PParabolic.Examples.sodaCan_geometry_all_parameters hn l θ hl hθ
  have hsuper := heatProfile_superparabolic hn P hl hθ
  change (⨆ v : PParabolic.lowerPerronClass heatExponent U f, v.1 z) ≤ _
  apply iSup_le
  intro v
  have hmem : v.1 ∈ PParabolic.lowerPerronClass heatExponent U f := v.2
  have hboundary : ∀ ξ ∈ frontier U, ξ.2 < 0 →
      Filter.limsup (fun w => v.1 w) (𝓝[U] ξ) ≠ ⊤ ∧
        Filter.limsup (fun w => v.1 w) (𝓝[U] ξ) ≤
          Filter.liminf (fun w =>
            (Irregularity.profile P.gamma l P.delta P.amplitude w : EReal))
              (𝓝[U] ξ) ∧
        Filter.liminf (fun w =>
          (Irregularity.profile P.gamma l P.delta P.amplitude w : EReal))
            (𝓝[U] ξ) ≠ ⊥ := by
    intro ξ hξ hξt
    have hdatum : Filter.limsup (fun w => v.1 w) (𝓝[U] ξ) ≤
        (f ⟨ξ, hξ⟩ : EReal) := by simpa [f] using hmem.2.2 ⟨ξ, hξ⟩
    let : NeBot (𝓝[U] ξ) :=
      mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hξ)
    have hprofile := heatPastBoundaryLimit hn P hl hθ hξ hξt
    have hprofile' : Filter.liminf
        (fun w => (Irregularity.profile P.gamma l P.delta P.amplitude w : EReal))
        (𝓝[U] ξ) = (f ⟨ξ, hξ⟩ : EReal) := by
      simpa [f, heatBoundaryDatum] using hprofile.liminf_eq
    refine ⟨ne_top_of_le_ne_top (EReal.coe_ne_top (f ⟨ξ, hξ⟩)) hdatum, ?_, ?_⟩
    · rw [hprofile']
      exact hdatum
    · rw [hprofile']
      exact EReal.coe_ne_bot (f ⟨ξ, hξ⟩)
  have hcompare := PParabolic.Manuscript.SodaCan.comparison_before
    (show 1 ≤ n by omega) heatExponent U hopen hne hbounded 0 w v.1 hsuper hmem.1 hboundary
  exact hcompare z hz ht

private theorem positive_rpow_tendsto_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun s : ℝ => s ^ q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto
  simpa [Real.zero_rpow hq.ne'] using h.mono_left nhdsWithin_le_nhds

private theorem heatApproachCurve_eventually_mem {n : ℕ} {l θ : ℝ}
    (hl : 0 < l) (hl2 : l < 2) (hθ : 0 < θ) {e : PParabolic.Space n}
    (he : PParabolic.spatialLength e = 1) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      Irregularity.approachCurve 2 e s ∈
        PParabolic.Examples.cuspDomain (n := n) l θ := by
  have hhalf : 0 < l / 2 := by linarith
  have hgap : 0 < 1 - l / 2 := by linarith
  have hrad := positive_rpow_tendsto_zero hhalf
  have hgapPow := positive_rpow_tendsto_zero hgap
  have hradSmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), θ * s ^ (l / 2) < θ :=
    (tendsto_const_nhds.mul hrad).eventually
      (Iio_mem_nhds (by simpa using hθ))
  have hgapSmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ^ (1 - l / 2) < θ :=
    hgapPow.eventually (Iio_mem_nhds hθ)
  filter_upwards [eventually_mem_nhdsWithin, hradSmall, hgapSmall] with s hs hsmall hgapS
  have hs0 : 0 < s := by change 0 < s at hs; exact hs
  have hradius : PParabolic.spatialLength (Irregularity.approachCurve 2 e s).1 =
      s ^ (1 / (2 : ℝ)) := Irregularity.approachCurve_radius 2 he hs0.le
  have hrpow : (s ^ (1 / (2 : ℝ))) ^ l = s ^ (l / 2) := by
    rw [← Real.rpow_mul hs0.le]
    congr 1
    ring
  have hsprod : s = s ^ (l / 2) * s ^ (1 - l / 2) := by
    calc
      s = s ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = s ^ ((l / 2) + (1 - l / 2)) := by congr 1; ring
      _ = s ^ (l / 2) * s ^ (1 - l / 2) := Real.rpow_add hs0 _ _
  have hscale : s < θ * s ^ (l / 2) := by
    calc
      s = s ^ (l / 2) * s ^ (1 - l / 2) := hsprod
      _ < s ^ (l / 2) * θ :=
        mul_lt_mul_of_pos_left hgapS (Real.rpow_pos_of_pos hs0 _)
      _ = θ * s ^ (l / 2) := by ring
  change Irregularity.approachCurve 2 e s ∈ PParabolic.Examples.cuspDomain (n := n) l θ
  change 0 < -(Irregularity.approachCurve 2 e s).2 ∧
      -(Irregularity.approachCurve 2 e s).2 <
        θ * PParabolic.spatialLength (Irregularity.approachCurve 2 e s).1 ^ l ∧
      θ * PParabolic.spatialLength (Irregularity.approachCurve 2 e s).1 ^ l < θ
  refine ⟨?_, ?_, ?_⟩
  · simpa [Irregularity.approachCurve] using hs0
  · rw [hradius, hrpow]
    simpa [Irregularity.approachCurve] using hscale
  · rw [hradius, hrpow]
    exact hsmall

/-- In dimensions at least three, the heat origin is irregular when `l < 2`.
The profile, datum and Perron comparison are the p=2 specialization of the
donor route, with every background condition discharged by the native SC2
interfaces. -/
theorem heat_origin_irregular {n : ℕ} (hn : 3 ≤ n) {l θ : ℝ}
    (hl : 0 < l) (hl2 : l < 2) (hθ : 0 < θ) :
    ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular
      (show 2 ≤ n by omega) heatExponent
      (PParabolic.Examples.cuspDomain (n := n) l θ)
      ⟨(0 : PParabolic.Space n × ℝ),
        (PParabolic.Examples.sodaCan_geometry_all_parameters
          (show 2 ≤ n by omega) l θ hl hθ).2.2.2.2⟩ := by
  let P := sourceHeatParameters hn hl hl2
  let U := PParabolic.Examples.cuspDomain (n := n) l θ
  let ξ : frontier U := ⟨0,
    (PParabolic.Examples.sodaCan_geometry_all_parameters
      (show 2 ≤ n by omega) l θ hl hθ).2.2.2.2⟩
  let g : ContinuousMap (frontier U) ℝ := heatBoundaryDatum P hl hθ
  intro hregular
  have hupper := hregular (-g)
  change Tendsto (PParabolic.upperPerronEnvelope heatExponent U (-g))
    (𝓝[U] (0 : PParabolic.Space n × ℝ)) (𝓝 ((-g ξ : ℝ) : EReal)) at hupper
  have hdual : PParabolic.lowerPerronEnvelope heatExponent U g =
      fun z => -PParabolic.upperPerronEnvelope heatExponent U (-g) z := by
    funext z
    exact PParabolic.Perron.SodaCan.lower_eq_neg_upper heatExponent U g z
  have hvalue : g ξ = θ ^ (P.gamma / l) := by
    change heatBoundaryValue P (0 : PParabolic.Space n × ℝ) = _
    exact heatBoundaryValue_origin P hl hθ
  have hlower : Tendsto (PParabolic.lowerPerronEnvelope heatExponent U g)
      (𝓝[U] (0 : PParabolic.Space n × ℝ))
      (𝓝 ((θ ^ (P.gamma / l) : ℝ) : EReal)) := by
    have hneg := hupper.neg
    rw [← hdual] at hneg
    simpa [hvalue] using hneg
  let i0 : Fin n := ⟨0, by omega⟩
  let e : PParabolic.Space n := Pi.single i0 1
  have he : PParabolic.spatialLength e = 1 := by
    simp [PParabolic.spatialLength, e, i0, Pi.single_apply]
  have hp : 0 < (2 : ℝ) := by norm_num
  have hpath := Irregularity.approachCurve_tendsto (p := 2) hp hl hl2 he
  have hcurveMem := heatApproachCurve_eventually_mem hl hl2 hθ he
  have hpath0 := hpath.mono_right nhdsWithin_le_nhds
  have hpathθ : Tendsto (Irregularity.approachCurve 2 e)
      (𝓝[>] (0 : ℝ)) (𝓝[U] (0 : PParabolic.Space n × ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hpath0, hcurveMem⟩
  have hlowerPath := hlower.comp hpathθ
  have hprofilePath := Irregularity.profile_approachCurve_limit hp P hl hl2 he
  have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      PParabolic.lowerPerronEnvelope heatExponent U g
          (Irregularity.approachCurve 2 e s) ≤
        (Irregularity.profile P.gamma l P.delta P.amplitude
          (Irregularity.approachCurve 2 e s) : EReal) := by
    filter_upwards [hcurveMem, eventually_mem_nhdsWithin] with s hmem hs
    have hs0 : 0 < s := by change 0 < s at hs; exact hs
    have htime : (Irregularity.approachCurve 2 e s).2 < 0 := by
      simpa [Irregularity.approachCurve] using neg_lt_zero.mpr hs0
    exact heatLowerPerron_le_profile (show 2 ≤ n by omega) P hl hθ hmem htime
  have hfalse : ((θ ^ (P.gamma / l) : ℝ) : EReal) ≤ 0 :=
    le_of_tendsto_of_tendsto hlowerPath hprofilePath hle
  have hpos : 0 < θ ^ (P.gamma / l) := Real.rpow_pos_of_pos hθ _
  exact (not_le_of_gt (EReal.coe_pos.mpr hpos)) hfalse

end PParabolic.Examples.SodaCan.HeatClassification

/-! Scalar ODE providers for the regular heat profile. These blocks are
adapted declaration by declaration from Soda-can commit
`e0a0e55b3934b70929110985784dc407477af8d3`.

`formal/SodaCan/Heat/IntegralODE/Kernel.lean` supplies `q`, `kernel`,
`q_bounds`, `kernel_continuousOn`, `kernel_isBigO_exp_neg`,
`kernel_integrableOn`, `affinePowerKernel`,
`affinePowerKernel_continuousOn`, `affinePowerKernel_isBigO_exp_neg`, and
`affinePowerKernel_integrableOn`.

`formal/SodaCan/Heat/IntegralODE.lean` supplies `NonnegativeReal`,
`integralValue`, `H`, `kernel_integrable`,
`kernel_norm_le_affinePowerKernel`, `integralValue_continuous`, `H_continuous`,
`kernelYDeriv`, `integral_kernel_hasDerivAt`,
`kernelYDeriv_integrableOn`, `H_literal_hasDerivAt`, `H_literal_deriv`,
`kernelUDeriv`, `kernelUDeriv_integrableOn`,
`neg_kernelUDeriv_integral_eq_one`, `integralODE_core`, `H_integralODE`,
`H_integrand_positive`, `integralValue_positive`, `H_positive`,
`integralValue_zero`, and `H_zero`. -/


open Filter MeasureTheory Set Real Asymptotics

namespace SodaCan.Background.HeatIntegralODE

noncomputable section

/-- The exponent in the direct heat integral. -/
def q (n : ℕ) : ℝ := (n : ℝ) / 2 - 2

/-- The literal heat kernel, used only with nonnegative parameters and integration variables. -/
def kernel (n : ℕ) (y u : ℝ) : ℝ :=
  Real.exp (-u) * (1 + 4 * y * u) ^ q n

lemma q_bounds (n : ℕ) (hn : 2 ≤ n) : -1 ≤ q n ∧ q n ≤ n := by
  constructor
  · dsimp [q]
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · dsimp [q]
    have h : (0 : ℝ) ≤ n := by exact_mod_cast (Nat.zero_le n)
    linarith

lemma kernel_continuousOn (n : ℕ) (y : ℝ) (hy : 0 ≤ y) :
    ContinuousOn (kernel n y) (Ici 0) := by
  have hbase : ContinuousOn (fun u : ℝ => 1 + 4 * y * u) (Ici 0) := by fun_prop
  have hpow : ContinuousOn (fun u : ℝ => (1 + 4 * y * u) ^ q n) (Ici 0) :=
    hbase.rpow_const fun u hu => Or.inl (by
      have : 1 ≤ 1 + 4 * y * u := by
        have hmul : 0 ≤ 4 * y * u := by exact mul_nonneg (mul_nonneg (by norm_num) hy) hu
        linarith
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one this))
  exact (continuousOn_id.neg.rexp).mul hpow

/-- Exponential decay dominates the actual kernel on the infinite tail. -/
lemma kernel_isBigO_exp_neg (n : ℕ) (hn : 2 ≤ n) (y : ℝ) (hy : 0 ≤ y) :
    (kernel n y) =O[atTop] fun u : ℝ => Real.exp (-(1 / 2) * u) := by
  let qn := q n
  have hqn := q_bounds n hn
  by_cases hq : qn ≤ 0
  · apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    have hpow : (1 + 4 * y * u) ^ q n ≤ 1 := by
      calc
        (1 + 4 * y * u) ^ q n ≤ (1 : ℝ) ^ q n :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one (by
            have hmul : 0 ≤ 4 * y * u := by exact mul_nonneg (mul_nonneg (by norm_num) hy) hu
            linarith) (by simpa [qn] using hq)
        _ = 1 := one_rpow (q n)
    have hk : 0 ≤ kernel n y u := by
      dsimp [kernel]
      positivity
    change ‖kernel n y u‖ ≤ 1 * ‖Real.exp (-(1 / 2) * u)‖
    calc
      ‖kernel n y u‖ ≤ Real.exp (-u) := by
        rw [Real.norm_eq_abs, abs_of_nonneg hk]
        dsimp [kernel]
        calc
          Real.exp (-u) * (1 + 4 * y * u) ^ q n ≤ Real.exp (-u) * 1 :=
            mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
          _ = Real.exp (-u) := by ring
      _ ≤ ‖Real.exp (-(1 / 2) * u)‖ := by
        have he : Real.exp (-u) ≤ Real.exp (-(1 / 2) * u) := by
          apply Real.exp_le_exp.mpr
          nlinarith [hu]
        simpa [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le] using he
      _ = 1 * ‖Real.exp (-(1 / 2) * u)‖ := by ring
  · have hqpos : 0 < qn := lt_of_not_ge hq
    have hqle : qn ≤ (n : ℝ) := hqn.2
    have hC : 1 ≤ 1 + 4 * y := by nlinarith [hy]
    let C : ℝ := (1 + 4 * y) ^ n
    have hgamma : (fun u : ℝ => Real.exp (-u) * u ^ (n : ℝ)) =o[atTop]
        fun u : ℝ => Real.exp (-(1 / 2) * u) := by
      simpa [Real.Gamma_integrand_isLittleO] using
        (Real.Gamma_integrand_isLittleO (n : ℝ))
    have hbound : (kernel n y) =O[atTop]
        fun u : ℝ => Real.exp (-u) * u ^ (n : ℝ) := by
      apply IsBigO.of_bound C
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu0 : 0 ≤ u := by linarith
      have hb : 1 ≤ 1 + 4 * y * u := by nlinarith [hy, hu]
      have hlin : 1 + 4 * y * u ≤ (1 + 4 * y) * u := by nlinarith [hy, hu]
      have hp1 : (1 + 4 * y * u) ^ qn ≤ ((1 + 4 * y) * u) ^ qn :=
        Real.rpow_le_rpow (by positivity) hlin hqpos.le
      have hp2 : ((1 + 4 * y) * u) ^ qn ≤ ((1 + 4 * y) * u) ^ (n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by nlinarith [hC, hu]) hqle
      have hp3 : ((1 + 4 * y) * u) ^ (n : ℝ) = C * u ^ (n : ℝ) := by
        rw [Real.rpow_natCast, Real.rpow_natCast, mul_pow]
      have hbasepos : 0 < 1 + 4 * y * u := by nlinarith [hb]
      have hpos : 0 ≤ kernel n y u := by
        dsimp [kernel]
        positivity
      have hgammaPos : 0 ≤ Real.exp (-u) * u ^ (n : ℝ) := by positivity
      change ‖kernel n y u‖ ≤ C * ‖Real.exp (-u) * u ^ (n : ℝ)‖
      rw [Real.norm_eq_abs, abs_of_nonneg hpos, Real.norm_eq_abs, abs_of_nonneg hgammaPos]
      dsimp [kernel, C, q]
      calc
        Real.exp (-u) * (1 + 4 * y * u) ^ ((n : ℝ) / 2 - 2) ≤
            Real.exp (-u) * (((1 + 4 * y) * u) ^ ((n : ℝ) / 2 - 2)) :=
          mul_le_mul_of_nonneg_left hp1 (Real.exp_pos _).le
        _ ≤ Real.exp (-u) * (((1 + 4 * y) * u) ^ (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hp2 (Real.exp_pos _).le
        _ = C * (Real.exp (-u) * u ^ (n : ℝ)) := by
          rw [hp3]
          dsimp [C]
          ring
    exact hbound.trans_isLittleO hgamma |>.isBigO

lemma kernel_integrableOn (n : ℕ) (hn : 2 ≤ n) (y : ℝ) (hy : 0 ≤ y) :
    IntegrableOn (kernel n y) (Ici 0) := by
  exact integrableOn_Ici_iff_integrableOn_Ioi (by finiteness) |>.mpr <|
    integrable_of_isBigO_exp_neg (a := 0) (b := 1 / 2) (by norm_num)
      (kernel_continuousOn n y hy) (kernel_isBigO_exp_neg n hn y hy)

/-- A natural power of an affine function has an integrable exponential tail. -/
def affinePowerKernel (m : ℕ) (B u : ℝ) : ℝ :=
  Real.exp (-u) * (1 + B * u) ^ (m : ℝ)

lemma affinePowerKernel_continuousOn (m : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ContinuousOn (affinePowerKernel m B) (Ici 0) := by
  have hbase : ContinuousOn (fun u : ℝ => 1 + B * u) (Ici 0) := by fun_prop
  have hpow : ContinuousOn (fun u : ℝ => (1 + B * u) ^ (m : ℝ)) (Ici 0) :=
    hbase.rpow_const fun u hu => Or.inl (by
      have hbu : 0 ≤ B * u := mul_nonneg hB hu
      linarith)
  exact (continuousOn_id.neg.rexp).mul hpow

lemma affinePowerKernel_isBigO_exp_neg (m : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    (affinePowerKernel m B) =O[atTop] fun u : ℝ => Real.exp (-(1 / 2) * u) := by
  let C : ℝ := 1 + B
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hgamma : (fun u : ℝ => Real.exp (-u) * u ^ (m : ℝ)) =o[atTop]
      fun u : ℝ => Real.exp (-(1 / 2) * u) :=
    Real.Gamma_integrand_isLittleO (m : ℝ)
  have hbound : (affinePowerKernel m B) =O[atTop]
      fun u : ℝ => Real.exp (-u) * u ^ (m : ℝ) := by
    apply IsBigO.of_bound (C ^ m)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hlin : 1 + B * u ≤ C * u := by
      dsimp [C]
      nlinarith [hB, hu]
    have hp1 : (1 + B * u) ^ (m : ℝ) ≤ (C * u) ^ (m : ℝ) :=
      Real.rpow_le_rpow (by positivity) hlin (by positivity)
    have hp2 : (C * u) ^ (m : ℝ) = C ^ m * u ^ (m : ℝ) := by
      rw [Real.rpow_natCast, mul_pow, Real.rpow_natCast]
    have hpos : 0 ≤ affinePowerKernel m B u := by
      dsimp [affinePowerKernel]
      positivity
    have hgammapos : 0 ≤ Real.exp (-u) * u ^ (m : ℝ) := by positivity
    change ‖affinePowerKernel m B u‖ ≤ C ^ m * ‖Real.exp (-u) * u ^ (m : ℝ)‖
    rw [Real.norm_eq_abs, abs_of_nonneg hpos, Real.norm_eq_abs, abs_of_nonneg hgammapos]
    dsimp [affinePowerKernel]
    calc
      Real.exp (-u) * (1 + B * u) ^ (m : ℝ) ≤ Real.exp (-u) * (C * u) ^ (m : ℝ) :=
        mul_le_mul_of_nonneg_left hp1 (Real.exp_pos _).le
      _ = C ^ m * (Real.exp (-u) * u ^ (m : ℝ)) := by rw [hp2]; ring
  exact hbound.trans_isLittleO hgamma |>.isBigO

lemma affinePowerKernel_integrableOn (m : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    IntegrableOn (affinePowerKernel m B) (Ici 0) := by
  exact integrableOn_Ici_iff_integrableOn_Ioi (by finiteness) |>.mpr <|
    integrable_of_isBigO_exp_neg (a := 0) (b := 1 / 2) (by norm_num)
      (affinePowerKernel_continuousOn m B hB) (affinePowerKernel_isBigO_exp_neg m B hB)

end

end SodaCan.Background.HeatIntegralODE


open Filter MeasureTheory Set Real Asymptotics
open scoped Topology Filter

namespace SodaCan.Background.HeatIntegralODE

noncomputable section

/-- The actual parameter domain of the direct heat profile. -/
abbrev NonnegativeReal := {y : ℝ // 0 ≤ y}

/-- The integral defining the heat profile, with its source parameter restricted to `y ≥ 0`. -/
def integralValue (n : ℕ) (y : NonnegativeReal) : ℝ :=
  ∫ u in Ici (0 : ℝ), kernel n y.1 u

/-- The direct heat profile from the frozen B.1 calculation. -/
def H (n : ℕ) (y : NonnegativeReal) : ℝ :=
  ((n : ℝ) - 1) * integralValue n y

theorem kernel_integrable (n : ℕ) (hn : 2 ≤ n) (y : NonnegativeReal) :
    IntegrableOn (kernel n y.1) (Ici 0) :=
  kernel_integrableOn n hn y.1 y.2

lemma kernel_norm_le_affinePowerKernel (n : ℕ) (hn : 2 ≤ n) {y Y u : ℝ}
    (hy : 0 ≤ y) (hu : 0 ≤ u) (hyY : y ≤ Y) :
    ‖kernel n y u‖ ≤ affinePowerKernel n (4 * Y) u := by
  have hqle := (q_bounds n hn).2
  have hbase : 1 ≤ 1 + 4 * y * u := by
    have hmul : 0 ≤ 4 * y * u := mul_nonneg (mul_nonneg (by norm_num) hy) hu
    linarith
  have hbaseY : 0 ≤ 1 + 4 * y * u := by linarith [hbase]
  have hlin : 1 + 4 * y * u ≤ 1 + 4 * Y * u := by
    have hmul : 0 ≤ 4 * (Y - y) * u :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hyY)) hu
    nlinarith
  have hpow : (1 + 4 * y * u) ^ q n ≤ (1 + 4 * Y * u) ^ (n : ℝ) := by
    calc
      (1 + 4 * y * u) ^ q n ≤ (1 + 4 * y * u) ^ (n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hbase hqle
      _ ≤ (1 + 4 * Y * u) ^ (n : ℝ) :=
        Real.rpow_le_rpow hbaseY hlin (by exact_mod_cast (Nat.zero_le n))
  have hkpos : 0 ≤ kernel n y u := by
    dsimp [kernel]
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hbaseY _)
  rw [Real.norm_of_nonneg hkpos]
  change Real.exp (-u) * (1 + 4 * y * u) ^ q n ≤
    Real.exp (-u) * (1 + 4 * Y * u) ^ (n : ℝ)
  exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le

theorem integralValue_continuous (n : ℕ) (hn : 2 ≤ n) : Continuous (integralValue n) := by
  rw [continuous_iff_continuousAt]
  intro (y₀ : NonnegativeReal)
  let B : ℝ := 4 * (y₀.1 + 1)
  have hB : 0 ≤ B := by
    dsimp [B]
    linarith [y₀.2]
  have hmeas : ∀ y : NonnegativeReal,
      AEStronglyMeasurable (fun u : ℝ => kernel n y.1 u)
        (volume.restrict (Ici (0 : ℝ))) := by
    intro y
    exact (kernel_continuousOn n y.1 y.2).aestronglyMeasurable measurableSet_Ici
  have hbound : ∀ᶠ y in 𝓝 y₀, ∀ᵐ u ∂(volume.restrict (Ici (0 : ℝ))),
      ‖kernel n y.1 u‖ ≤ affinePowerKernel n B u := by
    filter_upwards [Metric.ball_mem_nhds y₀ (by norm_num : (0 : ℝ) < 1)] with y hy
    have hval : y.1 ≤ y₀.1 + 1 := by
      have habs : |y.1 - y₀.1| < 1 := by
        simpa [Subtype.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hy
      have := (abs_lt.mp habs).2
      linarith
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    simpa [B] using kernel_norm_le_affinePowerKernel n hn y.2 hu hval
  have hbound_int : Integrable (affinePowerKernel n B)
      (volume.restrict (Ici (0 : ℝ))) :=
    affinePowerKernel_integrableOn n B hB
  have hcont : ∀ᵐ u ∂(volume.restrict (Ici (0 : ℝ))),
      ContinuousAt (fun y : NonnegativeReal => kernel n y.1 u) y₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    have hbase : ContinuousAt (fun y : NonnegativeReal => 1 + 4 * y.1 * u) y₀ := by
      fun_prop
    have hbasepos : 0 < 1 + 4 * y₀.1 * u := by
      have hu' : 0 ≤ u := hu
      nlinarith [mul_nonneg y₀.2 hu']
    have hpow : ContinuousAt (fun y : NonnegativeReal =>
        (1 + 4 * y.1 * u) ^ q n) y₀ :=
      hbase.rpow_const (p := q n) (Or.inl hbasepos.ne')
    convert (continuousAt_const.mul hpow) using 1
    ext z
    rfl
  have h := continuousAt_of_dominated (μ := volume.restrict (Ici (0 : ℝ)))
    (Filter.Eventually.of_forall hmeas) hbound hbound_int hcont
  change ContinuousAt (fun y : NonnegativeReal =>
    ∫ u, kernel n y.1 u ∂(volume.restrict (Ici (0 : ℝ)))) y₀
  exact h

theorem H_continuous (n : ℕ) (hn : 2 ≤ n) : Continuous (H n) := by
  rw [continuous_iff_continuousAt]
  intro y
  change ContinuousAt (fun z : NonnegativeReal => ((n : ℝ) - 1) * integralValue n z) y
  exact continuousAt_const.mul (integralValue_continuous n hn).continuousAt

def kernelYDeriv (n : ℕ) (y u : ℝ) : ℝ :=
  Real.exp (-u) * (4 * u * q n * (1 + 4 * y * u) ^ (q n - 1))

lemma kernel_hasDerivAt (n : ℕ) {y u : ℝ} (hy : 0 < y) (hu : 0 ≤ u) :
  HasDerivAt (fun x : ℝ => kernel n x u) (kernelYDeriv n y u) y := by
  have hbase : HasDerivAt (fun x : ℝ => 1 + 4 * x * u) (4 * u) y := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (((hasDerivAt_id y).const_mul (4 : ℝ)).mul_const u).add_const 1
  have hbasepos : 0 < 1 + 4 * y * u := by
    have hmul : 0 ≤ 4 * y * u := mul_nonneg (mul_nonneg (by norm_num) hy.le) hu
    linarith
  have hpow := hbase.rpow_const (p := q n) (Or.inl hbasepos.ne')
  simpa [kernel, kernelYDeriv, mul_assoc, mul_left_comm, mul_comm, Pi.mul_apply] using
    hpow.const_mul (Real.exp (-u))

lemma kernelYDeriv_continuousOn (n : ℕ) {y : ℝ} (hy : 0 < y) :
    ContinuousOn (kernelYDeriv n y) (Ici 0) := by
  have hbase : ContinuousOn (fun u : ℝ => 1 + 4 * y * u) (Ici 0) := by fun_prop
  have hpow : ContinuousOn (fun u : ℝ => (1 + 4 * y * u) ^ (q n - 1)) (Ici 0) :=
    hbase.rpow_const fun u hu => Or.inl (by
      have hu' : 0 ≤ u := hu
      have hmul : 0 ≤ 4 * y * u := mul_nonneg (mul_nonneg (by norm_num) hy.le) hu'
      linarith)
  have hcoef : ContinuousOn (fun u : ℝ => 4 * u * q n) (Ici 0) := by fun_prop
  exact (continuousOn_id.neg.rexp).mul (hcoef.mul hpow)

lemma kernelYDeriv_norm_le_affinePowerKernel (n : ℕ) (hn : 2 ≤ n)
    {y Y u : ℝ} (hy : 0 < y) (hu : 0 ≤ u) (hyY : y ≤ Y) (hY : 1 ≤ 4 * Y) :
    ‖kernelYDeriv n y u‖ ≤
      (4 * |q n|) * affinePowerKernel (n + 1) (4 * Y) u := by
  have hqle : q n - 1 ≤ (n : ℝ) := by linarith [(q_bounds n hn).2]
  have hbase : 1 ≤ 1 + 4 * y * u := by
    have hmul : 0 ≤ 4 * y * u := mul_nonneg (mul_nonneg (by norm_num) hy.le) hu
    linarith
  have hlin : 1 + 4 * y * u ≤ 1 + 4 * Y * u := by
    have hmul : 0 ≤ 4 * (Y - y) * u :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hyY)) hu
    nlinarith
  have hbig : 1 ≤ 1 + 4 * Y * u := le_trans hbase hlin
  have hpow : (1 + 4 * y * u) ^ (q n - 1) ≤ (1 + 4 * Y * u) ^ (n : ℝ) := by
    calc
      (1 + 4 * y * u) ^ (q n - 1) ≤ (1 + 4 * y * u) ^ (n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hbase hqle
      _ ≤ (1 + 4 * Y * u) ^ (n : ℝ) :=
        Real.rpow_le_rpow (by linarith [hbase]) hlin (by exact_mod_cast (Nat.zero_le n))
  have hpowNonneg : 0 ≤ (1 + 4 * y * u) ^ (q n - 1) :=
    Real.rpow_nonneg (by linarith [hbase]) _
  have hu_le : u ≤ 1 + 4 * Y * u := by
    have hcompare : u ≤ 4 * Y * u := by nlinarith [hY, hu]
    linarith
  have hprod : u * (1 + 4 * y * u) ^ (q n - 1) ≤
      (1 + 4 * Y * u) ^ ((n + 1 : ℕ) : ℝ) := by
    calc
      u * (1 + 4 * y * u) ^ (q n - 1) ≤
          (1 + 4 * Y * u) * (1 + 4 * Y * u) ^ (n : ℝ) :=
        mul_le_mul hu_le hpow hpowNonneg (by linarith [hbig])
      _ = (1 + 4 * Y * u) ^ ((n + 1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, Real.rpow_natCast, pow_succ]
        ring
  have hnorm : ‖kernelYDeriv n y u‖ =
      Real.exp (-u) * (4 * u * |q n| * (1 + 4 * y * u) ^ (q n - 1)) := by
    rw [kernelYDeriv, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * u),
      abs_of_nonneg hpowNonneg]
  rw [hnorm]
  dsimp [affinePowerKernel]
  change Real.exp (-u) * (4 * u * |q n| * (1 + 4 * y * u) ^ (q n - 1)) ≤
    (4 * |q n|) * (Real.exp (-u) * (1 + 4 * Y * u) ^ ((n + 1 : ℕ) : ℝ))
  calc
    Real.exp (-u) * (4 * u * |q n| * (1 + 4 * y * u) ^ (q n - 1)) =
        Real.exp (-u) * (4 * |q n| *
          (u * (1 + 4 * y * u) ^ (q n - 1))) := by ring
    _ ≤ Real.exp (-u) * (4 * |q n| *
        (1 + 4 * Y * u) ^ ((n + 1 : ℕ) : ℝ)) := by
      gcongr
    _ = (4 * |q n|) * (Real.exp (-u) *
        (1 + 4 * Y * u) ^ ((n + 1 : ℕ) : ℝ)) := by ring

theorem integral_kernel_hasDerivAt (n : ℕ) (hn : 2 ≤ n) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x : ℝ => ∫ u in Ici (0 : ℝ), kernel n x u)
      (∫ u in Ici (0 : ℝ), kernelYDeriv n y u) y := by
  let δ : ℝ := min (y / 2) 1
  let s : Set ℝ := Metric.ball y δ
  let μ := volume.restrict (Ici (0 : ℝ))
  let B : ℝ := 4 * (y + 1)
  let bound : ℝ → ℝ := fun u => (4 * |q n|) * affinePowerKernel (n + 1) B u
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by linarith) zero_lt_one
  have hδhalf : δ ≤ y / 2 := by dsimp [δ]; exact min_le_left _ _
  have hδone : δ ≤ 1 := by dsimp [δ]; exact min_le_right _ _
  have ballBounds (x : ℝ) (hx : x ∈ s) : y / 2 < x ∧ x ≤ y + 1 := by
    have habs : |x - y| < δ := by
      simpa [s, dist_eq_norm, Real.norm_eq_abs] using hx
    rcases abs_lt.mp habs with ⟨hlo, hhi⟩
    constructor <;> linarith [hδhalf, hδone]
  have hs : s ∈ 𝓝 y := by
    dsimp [s]
    exact Metric.ball_mem_nhds _ hδpos
  have hFmeas : ∀ᶠ x in 𝓝 y,
      AEStronglyMeasurable (fun u : ℝ => kernel n x u) μ := by
    filter_upwards [Metric.ball_mem_nhds y hδpos] with x hx
    have hxpos : 0 < x := by linarith [(ballBounds x hx).1, hy]
    exact (kernel_continuousOn n x hxpos.le).aestronglyMeasurable measurableSet_Ici
  have hFint : Integrable (fun u : ℝ => kernel n y u) μ := by
    exact kernel_integrableOn n hn y hy.le
  have hF'meas : AEStronglyMeasurable (fun u : ℝ => kernelYDeriv n y u) μ :=
    (kernelYDeriv_continuousOn n hy).aestronglyMeasurable measurableSet_Ici
  have hbound : ∀ᵐ u ∂μ, ∀ x ∈ s, ‖kernelYDeriv n x u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    intro x hx
    obtain ⟨hxlo, hxhi⟩ := ballBounds x hx
    have hxpos : 0 < x := by linarith
    have hY : 1 ≤ 4 * (y + 1) := by linarith
    simpa [bound, B] using
      kernelYDeriv_norm_le_affinePowerKernel n hn hxpos hu hxhi hY
  have hboundInt : Integrable bound μ := by
    have hpoly : Integrable (affinePowerKernel (n + 1) B) μ := by
      apply affinePowerKernel_integrableOn
      dsimp [B]
      positivity
    simpa [bound] using hpoly.const_mul (4 * |q n|)
  have hdiff : ∀ᵐ u ∂μ, ∀ x ∈ s,
      HasDerivAt (fun x : ℝ => kernel n x u) (kernelYDeriv n x u) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    intro x hx
    have hxpos : 0 < x := by linarith [(ballBounds x hx).1, hy]
    exact kernel_hasDerivAt n hxpos hu
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (μ := μ) (F := fun x u => kernel n x u) (x₀ := y) (s := s)
    (bound := bound) hs hFmeas hFint hF'meas hbound hboundInt hdiff
  have hderiv := hres.2
  simpa [μ] using hderiv

theorem kernelYDeriv_integrableOn (n : ℕ) (hn : 2 ≤ n) (y : ℝ) (hy : 0 < y) :
    IntegrableOn (kernelYDeriv n y) (Ici 0) := by
  let B : ℝ := 4 * (y + 1)
  let bound : ℝ → ℝ := fun u => (4 * |q n|) * affinePowerKernel (n + 1) B u
  have hpoly : IntegrableOn (affinePowerKernel (n + 1) B) (Ici (0 : ℝ)) := by
    apply affinePowerKernel_integrableOn
    dsimp [B]
    positivity
  have hboundInt : Integrable bound (volume.restrict (Ici (0 : ℝ))) := by
    simpa [bound] using hpoly.const_mul (4 * |q n|)
  have hmeas : AEStronglyMeasurable (kernelYDeriv n y) (volume.restrict (Ici (0 : ℝ))) :=
    (kernelYDeriv_continuousOn n hy).aestronglyMeasurable measurableSet_Ici
  have hbound : ∀ᵐ u ∂(volume.restrict (Ici (0 : ℝ))),
      ‖kernelYDeriv n y u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    have hY : 1 ≤ 4 * (y + 1) := by linarith
    have h := kernelYDeriv_norm_le_affinePowerKernel n hn hy hu (by linarith) hY
    simpa [bound] using h
  exact hboundInt.mono' hmeas hbound

theorem H_literal_hasDerivAt (n : ℕ) (hn : 2 ≤ n) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x : ℝ => ((n : ℝ) - 1) *
      (∫ u in Ici (0 : ℝ), kernel n x u))
      (((n : ℝ) - 1) * (∫ u in Ici (0 : ℝ), kernelYDeriv n y u)) y := by
  simpa [Pi.mul_apply] using (integral_kernel_hasDerivAt n hn hy).const_mul ((n : ℝ) - 1)

theorem H_literal_deriv (n : ℕ) (hn : 2 ≤ n) {y : ℝ} (hy : 0 < y) :
    deriv (fun x : ℝ => ((n : ℝ) - 1) *
      (∫ u in Ici (0 : ℝ), kernel n x u)) y =
      ((n : ℝ) - 1) * (∫ u in Ici (0 : ℝ), kernelYDeriv n y u) :=
  (H_literal_hasDerivAt n hn hy).deriv

def kernelUDeriv (n : ℕ) (y u : ℝ) : ℝ :=
  -(Real.exp (-u) * (1 + 4 * y * u) ^ q n) +
    y * (4 * (Real.exp (-u) * (q n * (1 + 4 * y * u) ^ (q n - 1))))

lemma kernel_hasDerivAt_u (n : ℕ) {y u : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) :
    HasDerivAt (fun t : ℝ => kernel n y t) (kernelUDeriv n y u) u := by
  have hbase : HasDerivAt (fun t : ℝ => 1 + 4 * y * t) (4 * y) u := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (((hasDerivAt_id u).const_mul (4 : ℝ)).mul_const y).add_const 1
  have hbasepos : 0 < 1 + 4 * y * u := by
    have hmul : 0 ≤ 4 * y * u := mul_nonneg (mul_nonneg (by norm_num) hy) hu
    linarith
  have hpow := hbase.rpow_const (p := q n) (Or.inl hbasepos.ne')
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) u := by
    simpa using (hasDerivAt_id u).neg.exp
  change HasDerivAt ((fun t : ℝ => Real.exp (-t)) *
    (fun t : ℝ => (1 + 4 * y * t) ^ q n)) (kernelUDeriv n y u) u
  simpa [kernelUDeriv, kernel, mul_assoc, mul_left_comm, mul_comm, Pi.add_apply] using
    hexp.mul hpow

lemma kernelUDeriv_continuousOn (n : ℕ) (y : ℝ) (hy : 0 ≤ y) :
    ContinuousOn (kernelUDeriv n y) (Ici 0) := by
  have hbase : ContinuousOn (fun u : ℝ => 1 + 4 * y * u) (Ici 0) := by fun_prop
  have hq : ContinuousOn (fun u : ℝ => (1 + 4 * y * u) ^ q n) (Ici 0) :=
    hbase.rpow_const fun u hu => Or.inl (by
      have hmul : 0 ≤ 4 * y * u := mul_nonneg (mul_nonneg (by norm_num) hy) hu
      linarith)
  have hq1 : ContinuousOn (fun u : ℝ => (1 + 4 * y * u) ^ (q n - 1)) (Ici 0) :=
    hbase.rpow_const fun u hu => Or.inl (by
      have hmul : 0 ≤ 4 * y * u := mul_nonneg (mul_nonneg (by norm_num) hy) hu
      linarith)
  have hexp : ContinuousOn (fun u : ℝ => Real.exp (-u)) (Ici 0) :=
    continuousOn_id.neg.rexp
  have hfirst : ContinuousOn (fun u : ℝ => -(Real.exp (-u) *
      (1 + 4 * y * u) ^ q n)) (Ici 0) := by
    exact (hexp.mul hq).neg
  have hqpow : ContinuousOn (fun u : ℝ => q n *
      (1 + 4 * y * u) ^ (q n - 1)) (Ici 0) := by
    convert continuousOn_const.mul hq1 using 1
    ext u
    rfl
  have hexpqpow : ContinuousOn (fun u : ℝ => Real.exp (-u) *
      (q n * (1 + 4 * y * u) ^ (q n - 1))) (Ici 0) := by
    convert hexp.mul hqpow using 1
    ext u
    rfl
  have hfour : ContinuousOn (fun u : ℝ => 4 *
      (Real.exp (-u) * (q n * (1 + 4 * y * u) ^ (q n - 1)))) (Ici 0) := by
    convert continuousOn_const.mul hexpqpow using 1
    ext u
    rfl
  have hsecond : ContinuousOn (fun u : ℝ => y * (4 *
      (Real.exp (-u) * (q n * (1 + 4 * y * u) ^ (q n - 1))))) (Ici 0) := by
    convert continuousOn_const.mul hfour using 1
    ext u
    rfl
  change ContinuousOn (fun u : ℝ => -(Real.exp (-u) *
    (1 + 4 * y * u) ^ q n) + y * (4 *
      (Real.exp (-u) * (q n * (1 + 4 * y * u) ^ (q n - 1))))) (Ici 0)
  exact hfirst.add hsecond

theorem kernelUDeriv_integrableOn (n : ℕ) (hn : 2 ≤ n) (y : ℝ) (hy : 0 ≤ y) :
    IntegrableOn (kernelUDeriv n y) (Ici 0) := by
  let μ := volume.restrict (Ici (0 : ℝ))
  let second : ℝ → ℝ := fun u => Real.exp (-u) * (1 + 4 * y * u) ^ (q n - 1)
  have hkernel : Integrable (kernel n y) μ := kernel_integrableOn n hn y hy
  have hsecondMeas : AEStronglyMeasurable second μ := by
    have hbase : ContinuousOn (fun u : ℝ => 1 + 4 * y * u) (Ici 0) := by fun_prop
    have hpow : ContinuousOn (fun u : ℝ => (1 + 4 * y * u) ^ (q n - 1)) (Ici 0) :=
      hbase.rpow_const fun u hu => Or.inl (by
        have hmul : 0 ≤ 4 * y * u := mul_nonneg (mul_nonneg (by norm_num) hy) hu
        linarith)
    have hcont : ContinuousOn second (Ici 0) := by
      convert (continuousOn_id.neg.rexp).mul hpow using 1
      ext u
      rfl
    exact hcont.aestronglyMeasurable measurableSet_Ici
  have hsecondBound : ∀ᵐ u ∂μ, ‖second u‖ ≤ kernel n y u := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    have hu' : 0 ≤ u := hu
    have hbase : 1 ≤ 1 + 4 * y * u := by
      have hmul : 0 ≤ 4 * y * u := mul_nonneg (mul_nonneg (by norm_num) hy) hu'
      linarith
    have hpow : (1 + 4 * y * u) ^ (q n - 1) ≤ (1 + 4 * y * u) ^ q n :=
      Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
    have hsecondPos : 0 ≤ second u := by
      dsimp [second]
      positivity
    rw [Real.norm_of_nonneg hsecondPos]
    dsimp [second, kernel]
    exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
  have hsecond : Integrable second μ := hkernel.mono' hsecondMeas hsecondBound
  have hD : Integrable (fun u : ℝ => -kernel n y u + (4 * y * q n) * second u) μ :=
    hkernel.neg.add (hsecond.const_mul (4 * y * q n))
  have hEq : (fun u : ℝ => -kernel n y u + (4 * y * q n) * second u) =ᵐ[μ]
      kernelUDeriv n y := by
    filter_upwards [] with u
    dsimp [kernelUDeriv, second, kernel]
    ring
  exact hD.congr hEq

theorem neg_kernelUDeriv_integral_eq_one (n : ℕ) (hn : 2 ≤ n)
    {y : ℝ} (hy : 0 ≤ y) :
    (∫ u in Ici (0 : ℝ), -kernelUDeriv n y u) = 1 := by
  have hderivInt := kernelUDeriv_integrableOn n hn y hy
  have hderivIoi : IntegrableOn (kernelUDeriv n y) (Ioi (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mp hderivInt
  have hlimitExp : Tendsto (fun u : ℝ => Real.exp (-(1 / 2) * u)) atTop (𝓝 0) := by
    exact tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))
  have hlimit : Tendsto (kernel n y) atTop (𝓝 0) :=
    (kernel_isBigO_exp_neg n hn y hy).trans_tendsto hlimitExp
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u hu => kernel_hasDerivAt_u n hy hu) hderivIoi hlimit
  have hIoi : (∫ u in Ioi (0 : ℝ), kernelUDeriv n y u) = -1 := by
    simpa [kernel, kernelUDeriv] using hFTC
  rw [integral_Ici_eq_integral_Ioi, integral_neg, hIoi]
  norm_num

theorem integralODE_core (n : ℕ) (hn : 2 ≤ n) {y : ℝ} (hy : 0 < y) :
    4 * y ^ 2 * (∫ u in Ici (0 : ℝ), kernelYDeriv n y u) +
      (1 - 4 * q n * y) * (∫ u in Ici (0 : ℝ), kernel n y u) = 1 := by
  let μ := volume.restrict (Ici (0 : ℝ))
  have hkernel : Integrable (kernel n y) μ := kernel_integrableOn n hn y hy.le
  have hkernelDeriv : Integrable (kernelYDeriv n y) μ := kernelYDeriv_integrableOn n hn y hy
  have hleftInt : Integrable (fun u : ℝ => 4 * y ^ 2 * kernelYDeriv n y u) μ :=
    hkernelDeriv.const_mul (4 * y ^ 2)
  have hrightInt : Integrable (fun u : ℝ => (1 - 4 * q n * y) * kernel n y u) μ :=
    hkernel.const_mul (1 - 4 * q n * y)
  have hpoint : ∀ u ∈ Ici (0 : ℝ),
      4 * y ^ 2 * kernelYDeriv n y u + (1 - 4 * q n * y) * kernel n y u =
        -kernelUDeriv n y u := by
    intro u hu
    have hu' : 0 ≤ u := hu
    have hbasepos : 0 < 1 + 4 * y * u := by
      have hmul : 0 ≤ 4 * y * u := mul_nonneg (mul_nonneg (by norm_num) hy.le) hu'
      linarith
    have hpowid : (1 + 4 * y * u) ^ q n =
        (1 + 4 * y * u) ^ (q n - 1) * (1 + 4 * y * u) := by
      calc
        (1 + 4 * y * u) ^ q n = (1 + 4 * y * u) ^ ((q n - 1) + 1) := by
          congr 1
          ring
        _ = (1 + 4 * y * u) ^ (q n - 1) * (1 + 4 * y * u) := by
          rw [Real.rpow_add hbasepos, Real.rpow_one]
    dsimp [kernelYDeriv, kernel, kernelUDeriv]
    rw [hpowid]
    ring
  have hEq : (fun u : ℝ => 4 * y ^ 2 * kernelYDeriv n y u +
      (1 - 4 * q n * y) * kernel n y u) =ᵐ[μ]
      (fun u : ℝ => -kernelUDeriv n y u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    exact hpoint u hu
  calc
    4 * y ^ 2 * (∫ u in Ici (0 : ℝ), kernelYDeriv n y u) +
        (1 - 4 * q n * y) * (∫ u in Ici (0 : ℝ), kernel n y u) =
      ∫ u in Ici (0 : ℝ),
        4 * y ^ 2 * kernelYDeriv n y u + (1 - 4 * q n * y) * kernel n y u := by
          rw [← integral_const_mul, ← integral_const_mul, ← integral_add hleftInt hrightInt]
    _ = ∫ u in Ici (0 : ℝ), -kernelUDeriv n y u := by
      exact integral_congr_ae hEq
    _ = 1 := neg_kernelUDeriv_integral_eq_one n hn hy.le

theorem H_integralODE (n : ℕ) (hn : 2 ≤ n) {y : ℝ} (hy : 0 < y) :
    4 * y ^ 2 * deriv (fun x : ℝ => ((n : ℝ) - 1) *
      (∫ u in Ici (0 : ℝ), kernel n x u)) y +
      (1 + (8 - 2 * (n : ℝ)) * y) * H n ⟨y, hy.le⟩ = (n : ℝ) - 1 := by
  let c : ℝ := (n : ℝ) - 1
  have hderiv := H_literal_deriv n hn hy
  have hvalue : H n ⟨y, hy.le⟩ = c * (∫ u in Ici (0 : ℝ), kernel n y u) := rfl
  have hcoeff : 1 + (8 - 2 * (n : ℝ)) * y = 1 - 4 * q n * y := by
    dsimp [q]
    ring
  rw [hderiv, hvalue, hcoeff]
  calc
    4 * y ^ 2 * (c * (∫ u in Ici (0 : ℝ), kernelYDeriv n y u)) +
        (1 - 4 * q n * y) * (c * (∫ u in Ici (0 : ℝ), kernel n y u)) =
      c * (4 * y ^ 2 * (∫ u in Ici (0 : ℝ), kernelYDeriv n y u) +
        (1 - 4 * q n * y) * (∫ u in Ici (0 : ℝ), kernel n y u)) := by ring
    _ = c := by rw [integralODE_core n hn hy]; ring

theorem H_integrand_positive (n : ℕ) (y : NonnegativeReal) (u : ℝ) (hu : u ∈ Ici 0) :
    0 < kernel n y.1 u := by
  dsimp [kernel, q]
  apply mul_pos (Real.exp_pos _)
  apply Real.rpow_pos_of_pos
  · have : 0 ≤ y.1 * u := mul_nonneg y.2 hu
    nlinarith

theorem integralValue_positive (n : ℕ) (hn : 2 ≤ n) (y : NonnegativeReal) :
    0 < integralValue n y := by
  have hint : Integrable (kernel n y.1) (volume.restrict (Ici (0 : ℝ))) :=
    kernel_integrable n hn y
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] kernel n y.1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    exact (H_integrand_positive n y u hu).le
  change 0 < ∫ u in Ici (0 : ℝ), kernel n y.1 u
  rw [integral_pos_iff_support_of_nonneg_ae hnonneg hint]
  have hsub : Ioc (0 : ℝ) 1 ⊆ Function.support (kernel n y.1) := by
    intro u hu
    simp only [Function.mem_support, ne_eq]
    exact (H_integrand_positive n y u (le_of_lt hu.1)).ne'
  have hinterval : 0 < (volume.restrict (Ici (0 : ℝ))) (Ioc (0 : ℝ) 1) := by
    rw [Measure.restrict_apply (by measurability : MeasurableSet (Ioc (0 : ℝ) 1))]
    have hinter : Ioc (0 : ℝ) 1 ∩ Ici 0 = Ioc 0 1 := by
      ext u
      simp only [mem_inter_iff, mem_Ioc, mem_Ici]
      constructor
      · rintro ⟨⟨hu0, hu1⟩, hu⟩
        exact ⟨hu0, hu1⟩
      · intro hu
        exact ⟨hu, hu.1.le⟩
    rw [hinter]
    norm_num
  exact lt_of_lt_of_le hinterval (measure_mono hsub)

theorem H_positive (n : ℕ) (hn : 2 ≤ n) (y : NonnegativeReal) : 0 < H n y := by
  dsimp [H]
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 1 < 2) hn)
  exact mul_pos (by linarith) (integralValue_positive n hn y)

theorem integralValue_zero (n : ℕ) :
    integralValue n ⟨0, le_rfl⟩ = 1 := by
  rw [integralValue, integral_Ici_eq_integral_Ioi]
  simpa [kernel, q] using (integral_exp_neg_Ioi_zero)

theorem H_zero (n : ℕ) (_hn : 2 ≤ n) : H n ⟨0, le_rfl⟩ = (n : ℝ) - 1 := by
  simp [H, integralValue_zero]

end

end SodaCan.Background.HeatIntegralODE

/-! Private compatibility notation for the pinned donor's scalar profile code. -/
namespace PDE.Evolution
private abbrev SpaceTime (n : ℕ) := PParabolic.Space n × ℝ
private noncomputable abbrev spatialLength {n : ℕ} (x : PParabolic.Space n) :=
  PParabolic.spatialLength x
end PDE.Evolution

namespace SodaCan
private abbrev sodaCan (n : ℕ) (l θ : ℝ) :=
  PParabolic.Examples.cuspDomain (n := n) l θ

private theorem sodaCan_bounds {n : ℕ} {l θ : ℝ} (hl : 0 < l) (hθ : 0 < θ)
    {z : PDE.Evolution.SpaceTime n} (hz : z ∈ sodaCan n l θ) :
    0 < PParabolic.spatialLength z.1 ∧ PParabolic.spatialLength z.1 < 1 ∧
      -θ < z.2 ∧ z.2 < 0 := by
  rcases hz with ⟨htpos, hlow, hhigh⟩
  have hrnonneg : 0 ≤ PParabolic.spatialLength z.1 := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact norm_nonneg _
  have hr : 0 < PParabolic.spatialLength z.1 := by
    by_contra h
    have hz0 : PParabolic.spatialLength z.1 = 0 :=
      le_antisymm (le_of_not_gt h) hrnonneg
    rw [hz0, Real.zero_rpow hl.ne', mul_zero] at hlow
    linarith
  have hrlt : PParabolic.spatialLength z.1 < 1 := by
    by_contra h
    have hone : 1 ≤ PParabolic.spatialLength z.1 := le_of_not_gt h
    have hp : 1 ≤ PParabolic.spatialLength z.1 ^ l := Real.one_le_rpow hone hl.le
    nlinarith [hhigh, hθ]
  have hpow : PParabolic.spatialLength z.1 ^ l < 1 :=
    Real.rpow_lt_one hr.le hrlt hl
  refine ⟨hr, hrlt, ?_, by linarith [htpos]⟩
  have htime : -z.2 < θ := by
    exact hlow.trans (by nlinarith [hhigh, hθ, hpow])
  linarith
end SodaCan

/-! The donor names the classical heat Laplacian in its scalar parabolic API.
This file interprets that use directly through the native heat flux and the
native space-time divergence. -/
namespace PDE.Parabolic

private noncomputable def timeDerivative {n : ℕ}
    (u : PDE.Evolution.SpaceTime n → ℝ)
    (z : PDE.Evolution.SpaceTime n) : ℝ :=
  PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative u z

private noncomputable def pLaplacian {n : ℕ} (_p : ℝ)
    (u : PDE.Evolution.SpaceTime n → ℝ) (z : PDE.Evolution.SpaceTime n) : ℝ :=
  PParabolic.Equation.Internal.spaceTimeSpatialDivergence
    (fun w => PParabolic.Equation.pFlux
      PParabolic.Examples.SodaCan.HeatClassification.heatExponent
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient u w)) z

end PDE.Parabolic


/-! Integral heat profile calculus adapted declaration by declaration from
Soda-can commit `e0a0e55b3934b70929110985784dc407477af8d3`, path
`formal/SodaCan/Heat/IntegralProfile.lean`. The copied profile declarations
include `G_source_integral`, `G_hasDerivAt_source`, `G_nonneg`, `M_H`, `M_G`,
`H_le_M_H`, `M_H_le_of_upper`, `G_le_M_G`, `M_G_le_of_upper`, `M_H_pos`,
`M_G_nonneg`, `alpha`, `alpha_pos`, `alpha_mul_M_G_le_quarter`,
`alpha_mul_control_le_quarter`, `F`, `F_bounds`, `G_contDiffAt_two_source`,
`F_contDiffAt_two_source`, `heatProfile`, `heatProfile_source_literal`,
`radialSource`, `radialActual`, `heatProfileRaw`,
`radialActual_time_deriv_formula`, `radialActual_first_deriv_formula`,
`radialActual_second_deriv_formula`, `radial_residual_bracket`,
`heatProfileRaw_residual_ge_half`, `heatProfileRaw_residual_pos`,
`heatProfile_residual_ge_half`, and `heatProfile_residual`. -/


set_option autoImplicit false

open MeasureTheory Set Filter Real
open scoped Topology

namespace SodaCan.Heat.IntegralProfile

noncomputable section

private abbrev NonnegativeReal := SodaCan.Background.HeatIntegralODE.NonnegativeReal

private def carrierPoint (y : ℝ) : NonnegativeReal :=
  ⟨max 0 y, le_max_left _ _⟩

/-- The accepted source function H, composed with the canonical projection onto its
nonnegative carrier. This auxiliary function is used only as the integrand of an
interval integral whose source endpoints are nonnegative. -/
private def Hinterval (n : ℕ) (y : ℝ) : ℝ :=
  SodaCan.Background.HeatIntegralODE.H n (carrierPoint y)

private theorem continuous_Hinterval (n : ℕ) (hn : 2 ≤ n) :
    Continuous (Hinterval n) := by
  apply (SodaCan.Background.HeatIntegralODE.H_continuous n hn).comp
  apply Continuous.subtype_mk
  fun_prop

/-- The genuine integral primitive of H on the nonnegative carrier. -/
private def Ginterval (n : ℕ) (y : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..y, Hinterval n z

private def G (n : ℕ) (y : NonnegativeReal) : ℝ := Ginterval n y.1

private theorem Hinterval_eq_source (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    Hinterval n y = SodaCan.Background.HeatIntegralODE.H n ⟨y, hy⟩ := by
  simp [Hinterval, carrierPoint, max_eq_right hy]

private theorem Ginterval_hasDerivAt (n : ℕ) (hn : 2 ≤ n) (y : ℝ) :
    HasDerivAt (Ginterval n) (Hinterval n y) y := by
  let hcont := continuous_Hinterval n hn
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable _ _)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 y)) hcont.continuousAt

private theorem G_hasDerivAt (n : ℕ) (hn : 2 ≤ n) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (Ginterval n) (SodaCan.Background.HeatIntegralODE.H n ⟨y, hy.le⟩) y := by
  simpa only [Hinterval_eq_source n hy.le] using Ginterval_hasDerivAt n hn y

private theorem G_source_integral (n : ℕ) (y : NonnegativeReal) :
    G n y = ∫ z in (0 : ℝ)..y.1,
      (if hz : 0 ≤ z then SodaCan.Background.HeatIntegralODE.H n ⟨z, hz⟩ else 0) := by
  change (∫ z in (0 : ℝ)..y.1, Hinterval n z) = _
  apply intervalIntegral.integral_congr
  intro z hz
  have hz' : z ∈ Icc (0 : ℝ) y.1 := by
    simpa only [uIcc_of_le y.2] using hz
  rw [Hinterval_eq_source n hz'.1]
  simp [hz'.1]

private theorem continuous_Ginterval (n : ℕ) (hn : 2 ≤ n) :
    Continuous (Ginterval n) := by
  rw [continuous_iff_continuousAt]
  intro y
  exact (Ginterval_hasDerivAt n hn y).continuousAt

private def HsourceIntegrand (n : ℕ) (y : ℝ) : ℝ :=
  if hy : 0 ≤ y then SodaCan.Background.HeatIntegralODE.H n ⟨y, hy⟩ else 0

private def GsourceReal (n : ℕ) (y : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..y, HsourceIntegrand n z

private theorem Gsource_eq_Ginterval (n : ℕ) {y : ℝ} (hy : 0 < y) :
    GsourceReal n y = Ginterval n y := by
  unfold GsourceReal Ginterval
  apply intervalIntegral.integral_congr
  intro z hz
  have hz' : z ∈ Icc (0 : ℝ) y := by
    simpa only [uIcc_of_le hy.le] using hz
  simp [HsourceIntegrand, Hinterval, carrierPoint, hz'.1]

private theorem G_hasDerivAt_source (n : ℕ) (hn : 2 ≤ n) {y : ℝ} (hy : 0 < y) :
    HasDerivAt
      (fun x : ℝ => ∫ z in (0 : ℝ)..x,
        (if hz : 0 ≤ z then SodaCan.Background.HeatIntegralODE.H n ⟨z, hz⟩ else 0))
      (SodaCan.Background.HeatIntegralODE.H n ⟨y, hy.le⟩) y := by
  have hEq : GsourceReal n =ᶠ[𝓝 y] Ginterval n := by
    filter_upwards [Ioi_mem_nhds hy] with x hx
    exact Gsource_eq_Ginterval n hx
  have h := (G_hasDerivAt n hn hy).congr_of_eventuallyEq hEq
  change HasDerivAt (GsourceReal n)
    (SodaCan.Background.HeatIntegralODE.H n ⟨y, hy.le⟩) y
  exact h

private theorem Hinterval_nonneg (n : ℕ) (hn : 2 ≤ n) (y : ℝ) :
    0 ≤ Hinterval n y :=
  (SodaCan.Background.HeatIntegralODE.H_positive n hn (carrierPoint y)).le

private theorem G_nonneg (n : ℕ) (hn : 2 ≤ n) (y : NonnegativeReal) :
    0 ≤ G n y := by
  change 0 ≤ ∫ z in (0 : ℝ)..y.1, Hinterval n z
  exact intervalIntegral.integral_nonneg y.2 fun z _ => Hinterval_nonneg n hn z

private structure AttainedBounds (n : ℕ) (θ : ℝ) where
  hPoint : ℝ
  gPoint : ℝ
  hPoint_mem : hPoint ∈ Icc (0 : ℝ) θ
  gPoint_mem : gPoint ∈ Icc (0 : ℝ) θ
  hMax : ∀ y ∈ Icc (0 : ℝ) θ, Hinterval n y ≤ Hinterval n hPoint
  gMax : ∀ y ∈ Icc (0 : ℝ) θ, Ginterval n y ≤ Ginterval n gPoint

private theorem exists_attainedBounds (n : ℕ) (hn : 2 ≤ n) {θ : ℝ}
    (hθ : 0 < θ) : Nonempty (AttainedBounds n θ) := by
  let I : Set ℝ := Icc (0 : ℝ) θ
  have hIcompact : IsCompact I := by
    exact isCompact_Icc
  have hInonempty : I.Nonempty := ⟨0, ⟨le_rfl, hθ.le⟩⟩
  obtain ⟨yH, hyH, hmaxH⟩ := hIcompact.exists_isMaxOn hInonempty
    (continuous_Hinterval n hn).continuousOn
  obtain ⟨yG, hyG, hmaxG⟩ := hIcompact.exists_isMaxOn hInonempty
    (continuous_Ginterval n hn).continuousOn
  exact ⟨⟨yH, yG, by simpa [I] using hyH, by simpa [I] using hyG,
    (by
      intro y hy
      exact hmaxH (by simpa [I] using hy)),
    (by
      intro y hy
      exact hmaxG (by simpa [I] using hy))⟩⟩

private noncomputable def attainedBounds (n : ℕ) (hn : 2 ≤ n) {θ : ℝ}
    (hθ : 0 < θ) : AttainedBounds n θ :=
  Classical.choice (exists_attainedBounds n hn hθ)

private def M_H (n : ℕ) (_hn : 2 ≤ n) {θ : ℝ} (_hθ : 0 < θ) : ℝ :=
  sSup (Set.range fun y : {y : NonnegativeReal // y.1 ≤ θ} =>
    SodaCan.Background.HeatIntegralODE.H n y.1)

private def M_G (n : ℕ) (_hn : 2 ≤ n) {θ : ℝ} (_hθ : 0 < θ) : ℝ :=
  sSup (Set.range fun y : {y : NonnegativeReal // y.1 ≤ θ} => G n y.1)

private theorem H_range_bddAbove (n : ℕ) (hn : 2 ≤ n) {θ : ℝ}
    (hθ : 0 < θ) : BddAbove (Set.range fun y : {y : NonnegativeReal // y.1 ≤ θ} =>
      SodaCan.Background.HeatIntegralODE.H n y.1) := by
  refine ⟨Hinterval n (attainedBounds n hn hθ).hPoint, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hy : y.1.1 ∈ Icc (0 : ℝ) θ := ⟨y.1.2, y.2⟩
  have hmax := (attainedBounds n hn hθ).hMax y.1.1 hy
  rw [Hinterval_eq_source n y.1.2] at hmax
  exact hmax

private theorem G_range_bddAbove (n : ℕ) (hn : 2 ≤ n) {θ : ℝ}
    (hθ : 0 < θ) : BddAbove (Set.range fun y : {y : NonnegativeReal // y.1 ≤ θ} =>
      G n y.1) := by
  refine ⟨Ginterval n (attainedBounds n hn hθ).gPoint, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hy : y.1.1 ∈ Icc (0 : ℝ) θ := ⟨y.1.2, y.2⟩
  exact (attainedBounds n hn hθ).gMax y.1.1 hy

private theorem H_le_M_H (n : ℕ) (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ)
    (y : NonnegativeReal) (hy : y.1 ≤ θ) :
    SodaCan.Background.HeatIntegralODE.H n y ≤ M_H n hn hθ := by
  apply le_csSup (H_range_bddAbove n hn hθ)
  exact ⟨⟨y, hy⟩, rfl⟩

private theorem M_H_le_of_upper (n : ℕ) (hn : 2 ≤ n) {θ b : ℝ} (hθ : 0 < θ)
    (hb : ∀ y : NonnegativeReal, y.1 ≤ θ →
      SodaCan.Background.HeatIntegralODE.H n y ≤ b) : M_H n hn hθ ≤ b := by
  have hne : (Set.range (fun y : {y : NonnegativeReal // y.1 ≤ θ} =>
      SodaCan.Background.HeatIntegralODE.H n y.1)).Nonempty :=
    ⟨_, ⟨⟨⟨0, le_rfl⟩, hθ.le⟩, rfl⟩⟩
  apply csSup_le hne
  rintro _ ⟨y, rfl⟩
  exact hb y.1 y.2

private theorem G_le_M_G (n : ℕ) (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ)
    (y : NonnegativeReal) (hy : y.1 ≤ θ) : G n y ≤ M_G n hn hθ := by
  apply le_csSup (G_range_bddAbove n hn hθ)
  exact ⟨⟨y, hy⟩, rfl⟩

private theorem M_G_le_of_upper (n : ℕ) (hn : 2 ≤ n) {θ b : ℝ} (hθ : 0 < θ)
    (hb : ∀ y : NonnegativeReal, y.1 ≤ θ → G n y ≤ b) : M_G n hn hθ ≤ b := by
  have hne : (Set.range (fun y : {y : NonnegativeReal // y.1 ≤ θ} =>
      G n y.1)).Nonempty := ⟨_, ⟨⟨⟨0, le_rfl⟩, hθ.le⟩, rfl⟩⟩
  apply csSup_le hne
  rintro _ ⟨y, rfl⟩
  exact hb y.1 y.2

private theorem M_H_pos (n : ℕ) (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ) :
    0 < M_H n hn hθ := by
  have hzero_le := H_le_M_H n hn hθ ⟨0, le_rfl⟩ hθ.le
  exact lt_of_lt_of_le
    (SodaCan.Background.HeatIntegralODE.H_positive n hn ⟨0, le_rfl⟩) hzero_le

private theorem M_G_nonneg (n : ℕ) (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ) :
    0 ≤ M_G n hn hθ := by
  have hzero_le := G_le_M_G n hn hθ ⟨0, le_rfl⟩ hθ.le
  have hzero : G n ⟨0, le_rfl⟩ = 0 := by simp [G, Ginterval]
  rw [hzero] at hzero_le
  exact hzero_le

private noncomputable def alpha (n : ℕ) (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ) : ℝ :=
  1 / (4 * (1 + M_G n hn hθ + 4 * θ * M_H n hn hθ))

private theorem alpha_pos (n : ℕ) (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ) :
    0 < alpha n hn hθ := by
  apply one_div_pos.mpr
  have hM := M_H_pos n hn hθ
  have hG := M_G_nonneg n hn hθ
  positivity

private theorem alpha_mul_M_G_le_quarter (n : ℕ) (hn : 2 ≤ n) {θ : ℝ}
    (hθ : 0 < θ) : alpha n hn hθ * M_G n hn hθ ≤ 1 / 4 := by
  have hG := M_G_nonneg n hn hθ
  have hH := M_H_pos n hn hθ
  have hθH : 0 < θ * M_H n hn hθ := mul_pos hθ hH
  have hden : 0 < 4 * (1 + M_G n hn hθ + 4 * θ * M_H n hn hθ) := by positivity
  rw [alpha, one_div, inv_mul_eq_div]
  rw [div_le_iff₀ hden]
  nlinarith

private theorem alpha_mul_control_le_quarter (n : ℕ) (hn : 2 ≤ n) {θ : ℝ}
    (hθ : 0 < θ) :
    alpha n hn hθ * (1 + 4 * θ * M_H n hn hθ) ≤ 1 / 4 := by
  have hG := M_G_nonneg n hn hθ
  have hH := M_H_pos n hn hθ
  have hden : 0 < 4 * (1 + M_G n hn hθ + 4 * θ * M_H n hn hθ) := by positivity
  rw [alpha, one_div, inv_mul_eq_div]
  rw [div_le_iff₀ hden]
  nlinarith [mul_pos hθ hH]

private def Finterval (n : ℕ) (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ) (y : ℝ) : ℝ :=
  1 - alpha n hn hθ * Ginterval n y

private def F (n : ℕ) (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ) (y : NonnegativeReal) : ℝ :=
  1 - alpha n hn hθ * G n y

private theorem F_bounds (n : ℕ) (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ)
    (y : NonnegativeReal) (hy : y.1 ≤ θ) :
    1 / 2 ≤ F n hn hθ y ∧ F n hn hθ y ≤ 1 := by
  have hG0 : 0 ≤ G n y := G_nonneg n hn y
  have hGM : G n y ≤ M_G n hn hθ := G_le_M_G n hn hθ y hy
  have ha := alpha_pos n hn hθ
  have hquarter := alpha_mul_M_G_le_quarter n hn hθ
  constructor
  · unfold F
    nlinarith [mul_le_mul_of_nonneg_left hGM ha.le]
  · unfold F
    nlinarith [mul_nonneg ha.le hG0]

private theorem F_hasDerivAt (n : ℕ) (hn : 2 ≤ n) {θ y : ℝ} (hθ : 0 < θ)
    (hy : 0 < y) :
    HasDerivAt (Finterval n hn hθ)
      (-alpha n hn hθ * SodaCan.Background.HeatIntegralODE.H n ⟨y, hy.le⟩) y := by
  have hG := G_hasDerivAt n hn hy
  change HasDerivAt (fun x => 1 - alpha n hn hθ * Ginterval n x)
    (-alpha n hn hθ * SodaCan.Background.HeatIntegralODE.H n ⟨y, hy.le⟩) y
  exact ((hG.const_mul (alpha n hn hθ)).const_sub 1).congr_deriv (by ring)

private def Hprime (n : ℕ) (y : ℝ) : ℝ :=
  ((n : ℝ) - 1 - (1 + (8 - 2 * (n : ℝ)) * y) * Hinterval n y) /
    (4 * y ^ 2)

private theorem Hinterval_hasDerivAt (n : ℕ) (hn : 2 ≤ n) {y : ℝ}
    (hy : 0 < y) :
    HasDerivAt (Hinterval n)
      (((n : ℝ) - 1) *
        (∫ u in Ici (0 : ℝ),
          SodaCan.Background.HeatIntegralODE.kernelYDeriv n y u)) y := by
  have heq : (Hinterval n) =ᶠ[𝓝 y]
      (fun x : ℝ => ((n : ℝ) - 1) *
        (∫ u in Ici (0 : ℝ), SodaCan.Background.HeatIntegralODE.kernel n x u)) := by
    filter_upwards [Ioi_mem_nhds hy] with x hx
    rw [Hinterval_eq_source n hx.le]
    rfl
  exact (SodaCan.Background.HeatIntegralODE.H_literal_hasDerivAt n hn hy)
    |>.congr_of_eventuallyEq heq

private theorem Hinterval_deriv_eq_Hprime (n : ℕ) (hn : 2 ≤ n) {y : ℝ}
    (hy : 0 < y) : deriv (Hinterval n) y = Hprime n y := by
  have hderiv : deriv (Hinterval n) y =
      deriv (fun x : ℝ => ((n : ℝ) - 1) *
        (∫ u in Ici (0 : ℝ), SodaCan.Background.HeatIntegralODE.kernel n x u)) y := by
    rw [(Hinterval_hasDerivAt n hn hy).deriv,
      SodaCan.Background.HeatIntegralODE.H_literal_deriv n hn hy]
  have hode := SodaCan.Background.HeatIntegralODE.H_integralODE n hn hy
  rw [← hderiv, ← Hinterval_eq_source n hy.le] at hode
  unfold Hprime
  have hy2 : 4 * y ^ 2 ≠ 0 := by positivity
  field_simp [hy.ne']
  nlinarith [hode]

private theorem continuousOn_Hprime (n : ℕ) (hn : 2 ≤ n) :
    ContinuousOn (Hprime n) (Ioi 0) := by
  have hH : ContinuousOn (Hinterval n) (Ioi 0) :=
    (continuous_Hinterval n hn).continuousOn
  have hnum : ContinuousOn
      (fun y : ℝ => (n : ℝ) - 1 - (1 + (8 - 2 * (n : ℝ)) * y) * Hinterval n y)
      (Ioi 0) := by fun_prop
  have hden : ContinuousOn (fun y : ℝ => 4 * y ^ 2) (Ioi 0) := by fun_prop
  apply hnum.div hden
  intro y hy
  have hy' : 0 < y := hy
  positivity

private theorem toSpanSingleton_eq_smul (c : ℝ) :
    ContinuousLinearMap.toSpanSingleton ℝ c = c • ContinuousLinearMap.id ℝ ℝ := by
  ext
  simp [ContinuousLinearMap.toSpanSingleton]

private theorem Hinterval_contDiffAt_one (n : ℕ) (hn : 2 ≤ n) {y : ℝ}
    (hy : 0 < y) : ContDiffAt ℝ 1 (Hinterval n) y := by
  rw [contDiffAt_one_iff]
  refine ⟨fun x => Hprime n x • ContinuousLinearMap.id ℝ ℝ,
    Ioi 0, Ioi_mem_nhds hy, ?_, ?_⟩
  · exact (continuousOn_Hprime n hn).smul continuousOn_const
  · intro x hx
    have hx' : 0 < x := hx
    let h := Hinterval_hasDerivAt n hn hx'
    have hv : ((n : ℝ) - 1) *
        (∫ u in Ici (0 : ℝ),
          SodaCan.Background.HeatIntegralODE.kernelYDeriv n x u) = Hprime n x := by
      calc
        _ = deriv (Hinterval n) x := h.deriv.symm
        _ = Hprime n x := Hinterval_deriv_eq_Hprime n hn hx'
    have hfd := (h.congr_deriv hv).hasFDerivAt
    rw [toSpanSingleton_eq_smul] at hfd
    exact hfd

private theorem G_contDiffAt_two (n : ℕ) (hn : 2 ≤ n) {y : ℝ} (hy : 0 < y) :
    ContDiffAt ℝ 2 (Ginterval n) y := by
  apply (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := 1)).2
  refine ⟨fun x => Hinterval n x • ContinuousLinearMap.id ℝ ℝ,
    ?_, ?_⟩
  · refine ⟨Ioi 0, Ioi_mem_nhds hy, ?_⟩
    intro x hx
    have hfd := (Ginterval_hasDerivAt n hn x).hasFDerivAt
    rw [toSpanSingleton_eq_smul] at hfd
    exact hfd
  · have hH := Hinterval_contDiffAt_one n hn hy
    fun_prop

private theorem G_contDiffAt_two_source (n : ℕ) (hn : 2 ≤ n) {y : ℝ}
    (hy : 0 < y) :
    ContDiffAt ℝ 2
      (fun x : ℝ => ∫ z in (0 : ℝ)..x,
        (if hz : 0 ≤ z then SodaCan.Background.HeatIntegralODE.H n ⟨z, hz⟩ else 0)) y := by
  have hEq : GsourceReal n =ᶠ[𝓝 y] Ginterval n := by
    filter_upwards [Ioi_mem_nhds hy] with x hx
    exact Gsource_eq_Ginterval n hx
  have h := (G_contDiffAt_two n hn hy).congr_of_eventuallyEq hEq
  change ContDiffAt ℝ 2 (GsourceReal n) y
  exact h

private theorem F_contDiffAt_two (n : ℕ) (hn : 2 ≤ n) {θ y : ℝ}
    (hθ : 0 < θ) (hy : 0 < y) :
    ContDiffAt ℝ 2 (Finterval n hn hθ) y := by
  apply (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := 1)).2
  refine ⟨fun x => (-alpha n hn hθ * Hinterval n x) •
      ContinuousLinearMap.id ℝ ℝ, ?_, ?_⟩
  · refine ⟨Ioi 0, Ioi_mem_nhds hy, ?_⟩
    intro x hx
    have hx' : 0 < x := hx
    have hF := F_hasDerivAt n hn hθ hx'
    have hval : -alpha n hn hθ *
        SodaCan.Background.HeatIntegralODE.H n ⟨x, hx'.le⟩ =
        -alpha n hn hθ * Hinterval n x := by
      rw [← Hinterval_eq_source n hx'.le]
    have hF' := hF.congr_deriv hval
    have hfd := hF'.hasFDerivAt
    rw [toSpanSingleton_eq_smul] at hfd
    exact hfd
  · have hscale : ContDiffAt ℝ 1
        (fun x : ℝ => -alpha n hn hθ * Hinterval n x) y := by
      exact contDiffAt_const.mul (Hinterval_contDiffAt_one n hn hy)
    have hId : ContDiffAt ℝ 1
        (fun _ : ℝ => ContinuousLinearMap.id ℝ ℝ) y := contDiffAt_const
    exact hscale.smul hId

private theorem F_contDiffAt_two_source (n : ℕ) (hn : 2 ≤ n) {θ y : ℝ}
    (hθ : 0 < θ) (hy : 0 < y) :
    ContDiffAt ℝ 2
      (fun x : ℝ =>
        1 - alpha n hn hθ *
          (∫ z in (0 : ℝ)..x,
            (if hz : 0 ≤ z then
              SodaCan.Background.HeatIntegralODE.H n ⟨z, hz⟩ else 0))) y := by
  have hEq : GsourceReal n =ᶠ[𝓝 y] Ginterval n := by
    filter_upwards [Ioi_mem_nhds hy] with x hx
    exact Gsource_eq_Ginterval n hx
  have hFEq :
      (fun x : ℝ => 1 - alpha n hn hθ * GsourceReal n x) =ᶠ[𝓝 y]
      Finterval n hn hθ := by
    filter_upwards [hEq] with x hx
    simp [Finterval, hx]
  have h := (F_contDiffAt_two n hn hθ hy).congr_of_eventuallyEq hFEq
  simpa [GsourceReal, HsourceIntegrand] using h

private theorem F_carrierPoint_eq_Finterval (n : ℕ) (hn : 2 ≤ n) {θ y : ℝ}
    (hθ : 0 < θ) (hy : 0 ≤ y) :
    F n hn hθ (carrierPoint y) = Finterval n hn hθ y := by
  simp [F, G, Finterval, carrierPoint, max_eq_right hy]

/-- The radial scalar defining the direct heat profile. Its public parameter use is
through the nonnegative carrier-valued `F`; the private real extension is used only
to state local calculus on the open positive half-line. -/
private def radialSource (n : ℕ) (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ)
    (r t : ℝ) : ℝ :=
  r ^ alpha n hn hθ * Finterval n hn hθ ((-t) / r ^ 2)

private def radialActual (n : ℕ) (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ)
    (r t : ℝ) : ℝ :=
  r ^ alpha n hn hθ * F n hn hθ (carrierPoint ((-t) / r ^ 2))

/-- The ambient extension used only to compute derivatives at points of the
source cusp. Its carrier projection has no source-facing API. -/
private def heatProfileRaw {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ)
    (z : PDE.Evolution.SpaceTime n) : ℝ :=
  PDE.Evolution.spatialLength z.1 ^ alpha n hn hθ *
    F n hn hθ ⟨max 0 ((-z.2) / (PDE.Evolution.spatialLength z.1) ^ 2),
      le_max_left _ _⟩

/-- The genuine open source cusp, on which the similarity variable is positive. -/
private abbrev SourceCusp (n : ℕ) (l θ : ℝ) :=
  {z : PDE.Evolution.SpaceTime n // z ∈ SodaCan.sodaCan n l θ}

/-- Positive real similarity values, used by the source profile carrier. -/
private abbrev PositiveSimilarity := {y : ℝ // 0 < y}

/-- The literal similarity coordinate of a point in the open source cusp. -/
private def sourceSimilarity {n : ℕ} {l θ : ℝ} (hl : 0 < l) (hθ : 0 < θ)
    (z : SourceCusp n l θ) : PositiveSimilarity := by
  let r := PDE.Evolution.spatialLength z.1.1
  have hb := SodaCan.sodaCan_bounds hl hθ z.2
  refine ⟨(-z.1.2) / r ^ 2, ?_⟩
  exact div_pos (neg_pos.mpr hb.2.2.2) (sq_pos_of_pos hb.1)

/-- The direct heat profile on its genuine source cusp. The similarity variable is
formed literally from the source point and belongs to the positive source carrier. -/
private def heatProfile {n : ℕ} (hn : 2 ≤ n) {l θ : ℝ} (hl : 0 < l) (hθ : 0 < θ)
    (z : SourceCusp n l θ) : ℝ :=
  let r := PDE.Evolution.spatialLength z.1.1
  let y := sourceSimilarity hl hθ z
  r ^ alpha n hn hθ * F n hn hθ ⟨y.1, y.2.le⟩

/-- On the source cusp the public profile is the literal interval-integral
expression in the accepted source function H. -/
private theorem heatProfile_source_literal {n : ℕ} (hn : 2 ≤ n) {l θ : ℝ}
    (hl : 0 < l) (hθ : 0 < θ) (z : SourceCusp n l θ) :
    heatProfile hn hl hθ z =
      PDE.Evolution.spatialLength z.1.1 ^ alpha n hn hθ *
        (1 - alpha n hn hθ *
          (∫ q in (0 : ℝ)..
              ((-z.1.2) / (PDE.Evolution.spatialLength z.1.1) ^ 2),
            if hq : 0 ≤ q then
              SodaCan.Background.HeatIntegralODE.H n ⟨q, hq⟩ else 0)) := by
  let r := PDE.Evolution.spatialLength z.1.1
  let y := sourceSimilarity hl hθ z
  change r ^ alpha n hn hθ * F n hn hθ ⟨y.1, y.2.le⟩ = _
  rw [F, G_source_integral]
  have hy : y.1 = (-z.1.2) / PDE.Evolution.spatialLength z.1.1 ^ 2 := rfl
  rw [hy]

private theorem heatProfileRaw_eq_source {n : ℕ} (hn : 2 ≤ n) {l θ : ℝ}
    (hl : 0 < l) (hθ : 0 < θ) (z : SourceCusp n l θ) :
    heatProfileRaw hn hθ z.1 = heatProfile hn hl hθ z := by
  have hb := SodaCan.sodaCan_bounds hl hθ z.2
  have hr : 0 < PDE.Evolution.spatialLength z.1.1 := hb.1
  have hy : 0 ≤ (-z.1.2) / PDE.Evolution.spatialLength z.1.1 ^ 2 :=
    div_nonneg (neg_nonneg.mpr hb.2.2.2.le) (sq_nonneg _)
  change PDE.Evolution.spatialLength z.1.1 ^ alpha n hn hθ *
      F n hn hθ ⟨max 0 ((-z.1.2) / PDE.Evolution.spatialLength z.1.1 ^ 2), _⟩ =
    PDE.Evolution.spatialLength z.1.1 ^ alpha n hn hθ *
      F n hn hθ ⟨(-z.1.2) / PDE.Evolution.spatialLength z.1.1 ^ 2, _⟩
  congr 1
  · exact congrArg (F n hn hθ) (Subtype.ext (max_eq_right hy))

private theorem radialActual_eq_radialSource (n : ℕ) (hn : 2 ≤ n) {θ r t : ℝ}
    (hθ : 0 < θ) (_hr : 0 < r) (ht : t < 0) :
    radialActual n hn hθ r t = radialSource n hn hθ r t := by
  rw [radialActual, radialSource]
  congr 1
  exact F_carrierPoint_eq_Finterval n hn hθ (div_nonneg (neg_nonneg.mpr ht.le)
    (sq_nonneg r))

private theorem radialActual_eventually_eq_radialSource_r (n : ℕ) (hn : 2 ≤ n)
    {θ r t : ℝ} (hθ : 0 < θ) (hr : 0 < r) (ht : t < 0) :
    (radialActual n hn hθ · t) =ᶠ[𝓝 r] (radialSource n hn hθ · t) := by
  filter_upwards [Ioi_mem_nhds hr] with ρ hρ
  exact radialActual_eq_radialSource n hn hθ hρ ht

private theorem radialActual_eventually_eq_radialSource_t (n : ℕ) (hn : 2 ≤ n)
    {θ r t : ℝ} (hθ : 0 < θ) (hr : 0 < r) (ht : t < 0) :
    (radialActual n hn hθ r) =ᶠ[𝓝 t] (radialSource n hn hθ r) := by
  filter_upwards [Iio_mem_nhds ht] with τ hτ
  exact radialActual_eq_radialSource n hn hθ hr hτ

private theorem radialSource_contDiffAt_two_r (n : ℕ) (hn : 2 ≤ n)
    {θ r t : ℝ} (hθ : 0 < θ) (hr : 0 < r) (ht : t < 0) :
    ContDiffAt ℝ 2 (radialSource n hn hθ · t) r := by
  let y : ℝ := (-t) / r ^ 2
  have hy : 0 < y := by
    dsimp [y]
    exact div_pos (neg_pos.mpr ht) (sq_pos_of_pos hr)
  have hF : ContDiffAt ℝ 2 (Finterval n hn hθ) y :=
    F_contDiffAt_two n hn hθ hy
  have hy2 : ContDiffAt ℝ 2 (fun ρ : ℝ => (-t) / ρ ^ 2) r := by
    apply contDiffAt_const.div (contDiffAt_id.pow 2)
    exact pow_ne_zero _ hr.ne'
  have hcomp : ContDiffAt ℝ 2
      (fun ρ : ℝ => Finterval n hn hθ ((-t) / ρ ^ 2)) r := by
    change ContDiffAt ℝ 2 (Finterval n hn hθ ∘ fun ρ : ℝ => (-t) / ρ ^ 2) r
    exact ContDiffAt.comp r hF hy2
  have hpowTop : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun ρ : ℝ => ρ ^ alpha n hn hθ) r :=
    contDiffAt_id.rpow_const_of_ne hr.ne'
  have hpow : ContDiffAt ℝ 2 (fun ρ : ℝ => ρ ^ alpha n hn hθ) r :=
    hpowTop.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  simpa [radialSource] using hpow.mul hcomp

private theorem heatProfile_radial_contDiffAt_two {n : ℕ} (hn : 2 ≤ n) {θ : ℝ}
    (hθ : 0 < θ) {z : PDE.Evolution.SpaceTime n}
    (hr : 0 < PDE.Evolution.spatialLength z.1) (ht : z.2 < 0) :
    ContDiffAt ℝ 2 (fun r =>
      radialActual n hn hθ r z.2) (PDE.Evolution.spatialLength z.1) := by
  exact (radialSource_contDiffAt_two_r n hn hθ hr ht).congr_of_eventuallyEq
    (radialActual_eventually_eq_radialSource_r n hn hθ hr ht)

private def heatProfileExtension {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ)
    (z : PDE.Evolution.SpaceTime n) : ℝ :=
  PDE.Evolution.spatialLength z.1 ^ alpha n hn hθ *
    Finterval n hn hθ ((-z.2) / (PDE.Evolution.spatialLength z.1) ^ 2)

private theorem heatProfileRaw_contDiffAt_two {n : ℕ} (hn : 2 ≤ n) {θ : ℝ}
    (hθ : 0 < θ) {z : PDE.Evolution.SpaceTime n}
    (hr : 0 < PDE.Evolution.spatialLength z.1) (ht : z.2 < 0) :
    ContDiffAt ℝ 2 (heatProfileRaw hn hθ) z := by
  let radius : PDE.Evolution.SpaceTime n → ℝ := fun w =>
    PDE.Evolution.spatialLength w.1
  let similarity : PDE.Evolution.SpaceTime n → ℝ := fun w =>
    (-w.2) / radius w ^ 2
  have hxv : PParabolic.HilbertVec.ofVec z.1 ≠ 0 := by
    intro hx
    have hzero : PParabolic.spatialLength z.1 = 0 := by
      rw [PParabolic.Analysis.spatialLength_eq_norm, hx, norm_zero]
    exact hr.ne' hzero
  have hvec : ContDiffAt ℝ ⊤
      (fun w : PDE.Evolution.SpaceTime n => PParabolic.HilbertVec.ofVec w.1) z :=
    ((PParabolic.HilbertVec.ofVecL n).contDiff.comp contDiff_fst).contDiffAt
  have hradius : ContDiffAt ℝ ⊤ radius z := by
    simpa only [radius, PParabolic.Analysis.spatialLength_eq_norm] using
      hvec.norm ℝ hxv
  have hsimilarity : ContDiffAt ℝ ⊤ similarity z := by
    exact contDiffAt_snd.neg.div (hradius.pow 2) (pow_ne_zero 2 hr.ne')
  have hy : 0 < similarity z := by
    dsimp [similarity, radius]
    exact div_pos (neg_pos.mpr ht) (sq_pos_of_pos hr)
  have hsimilarity2 : ContDiffAt ℝ 2 similarity z :=
    hsimilarity.of_le (by norm_num)
  have hF : ContDiffAt ℝ 2 (Finterval n hn hθ) (similarity z) :=
    F_contDiffAt_two n hn hθ hy
  have hFcomp : ContDiffAt ℝ 2 (Finterval n hn hθ ∘ similarity) z :=
    hF.comp z hsimilarity2
  have hpowTop : ContDiffAt ℝ ⊤ (fun w => radius w ^ alpha n hn hθ) z :=
    hradius.rpow_const_of_ne hr.ne'
  have hpow : ContDiffAt ℝ 2 (fun w => radius w ^ alpha n hn hθ) z :=
    hpowTop.of_le (by norm_num)
  have hExt : ContDiffAt ℝ 2 (heatProfileExtension hn hθ) z := by
    change ContDiffAt ℝ 2
      (fun w => radius w ^ alpha n hn hθ * (Finterval n hn hθ ∘ similarity) w) z
    exact hpow.mul hFcomp
  have hradiusNear : ∀ᶠ w : PDE.Evolution.SpaceTime n in 𝓝 z,
      0 < radius w := hradius.continuousAt.eventually (Ioi_mem_nhds hr)
  have hsimilarityNear : ∀ᶠ w : PDE.Evolution.SpaceTime n in 𝓝 z,
      0 < similarity w := hsimilarity.continuousAt.eventually (Ioi_mem_nhds hy)
  have heq : heatProfileRaw hn hθ =ᶠ[𝓝 z] heatProfileExtension hn hθ := by
    filter_upwards [hradiusNear, hsimilarityNear] with w hwr hwy
    have hFval : F n hn hθ (carrierPoint (similarity w)) =
        Finterval n hn hθ (similarity w) :=
      F_carrierPoint_eq_Finterval n hn hθ hwy.le
    change radius w ^ alpha n hn hθ *
        F n hn hθ (carrierPoint (similarity w)) =
      radius w ^ alpha n hn hθ * Finterval n hn hθ (similarity w)
    rw [hFval]
  exact hExt.congr_of_eventuallyEq heq

private theorem heatProfileRaw_testSpatialGradient_eq_radial {n : ℕ}
    (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ) {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x) (ht : t < 0) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (heatProfileRaw hn hθ)
        (x, t) =
      PParabolic.Equation.Internal.radialSliceGradient
        (fun r => radialActual n hn hθ r t) x := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (heatProfileRaw hn hθ) (x, t)
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
    fderiv ℝ (fun y : PParabolic.Space n =>
      radialActual n hn hθ (PParabolic.spatialLength y) t) x
      (PParabolic.FunctionSpaces.Internal.basisVec i)
  let e : PParabolic.Space n → PParabolic.Space n × ℝ := fun y => (y, t)
  have he : HasFDerivAt e
      ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0) x := by
    simpa [e] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hprof := (heatProfileRaw_contDiffAt_two hn hθ (z := (x, t)) hr ht).differentiableAt
    (by norm_num)
  have hfun : (fun y : PParabolic.Space n =>
      radialActual n hn hθ (PParabolic.spatialLength y) t) =
      (heatProfileRaw hn hθ) ∘ e := by
    funext y
    rfl
  rw [hfun, fderiv_comp x hprof he.differentiableAt]
  have hederiv : fderiv ℝ e x =
      (ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0 := by
    simp [e, DifferentiableAt.fderiv_prodMk]
  rw [hederiv]
  rfl

private theorem heatProfileRaw_testTimeDerivative_eq_radial {n : ℕ}
    (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ) {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x) (ht : t < 0) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (heatProfileRaw hn hθ)
        (x, t) = deriv (radialActual n hn hθ (PParabolic.spatialLength x)) t := by
  let e : ℝ → PParabolic.Space n × ℝ := fun s => (x, s)
  have he : HasDerivAt e (0, 1) t := by
    simpa [e] using (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hprof :=
    (heatProfileRaw_contDiffAt_two hn hθ (z := (x, t)) hr ht).differentiableAt
      (by norm_num)
  have hcomp := hprof.hasFDerivAt.comp_hasDerivAt t he
  have hcompDeriv : deriv (fun s => heatProfileRaw hn hθ (x, s)) t =
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (heatProfileRaw hn hθ) (x, t) := by
    change deriv (fun s => heatProfileRaw hn hθ (x, s)) t =
      fderiv ℝ (heatProfileRaw hn hθ) (x, t) (0, 1)
    exact hcomp.deriv
  have hslice : (fun s => heatProfileRaw hn hθ (x, s)) =
      (fun s => radialActual n hn hθ (PParabolic.spatialLength x) s) := by
    funext s
    rfl
  rw [← hcompDeriv, hslice]

private theorem integral_heat_contDiffAt_testSpatialGradient {n : ℕ}
    {f : PDE.Evolution.SpaceTime n → ℝ} {z : PDE.Evolution.SpaceTime n}
    (hfd : ContDiffAt ℝ 2 f z) :
    ContDiffAt ℝ 1
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) z := by
  have hfd' : ContDiffAt ℝ 1 (fderiv ℝ f) z :=
    hfd.fderiv_right (m := 1) (by norm_num)
  have hcoords : ContDiffAt ℝ 1
      (fun y : PDE.Evolution.SpaceTime n => fun i : Fin n =>
        fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) z := by
    apply contDiffAt_pi.mpr
    intro i
    exact hfd'.clm_apply contDiffAt_const
  change ContDiffAt ℝ 1
    (PParabolic.HilbertVec.ofVecL n ∘
      fun y : PDE.Evolution.SpaceTime n => fun i : Fin n =>
        fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) z
  exact ((PParabolic.HilbertVec.ofVecL n).contDiff.contDiffAt.comp z hcoords)

private theorem integral_heat_spaceTimeSpatialDivergence_eq_slice_local {n : ℕ}
    {F : PDE.Evolution.SpaceTime n → PParabolic.HilbertVec n}
    {x : PParabolic.Space n} {t : ℝ} (hF : ContDiffAt ℝ 1 F (x, t)) :
    PParabolic.Equation.Internal.spaceTimeSpatialDivergence F (x, t) =
      PParabolic.Equation.spatialDivergence
        (fun y : PParabolic.Space n => F (y, t)) x := by
  have hcomp (i : Fin n) :
      fderiv ℝ (fun y : PParabolic.Space n => F (y, t) i) x
          (PParabolic.FunctionSpaces.Internal.basisVec i) =
        fderiv ℝ (fun z : PDE.Evolution.SpaceTime n => F z i) (x, t)
          (PParabolic.FunctionSpaces.Internal.basisVec i, 0) := by
    let e : PParabolic.Space n → PDE.Evolution.SpaceTime n := fun y => (y, t)
    have he : HasFDerivAt e
        ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0) x := by
      simpa [e] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have hFiCD : ContDiffAt ℝ 1
        (fun z : PDE.Evolution.SpaceTime n => F z i) (x, t) := by
      change ContDiffAt ℝ 1
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i ∘ F)
        (x, t)
      exact (((PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i).contDiff).contDiffAt.comp (x, t) hF)
    have hFi := hFiCD.differentiableAt (by norm_num)
    rw [show (fun y : PParabolic.Space n => F (y, t) i) =
        (fun z : PDE.Evolution.SpaceTime n => F z i) ∘ e from rfl]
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

private theorem heatProfileRaw_pLaplacian_eq_radial {n : ℕ} (hn : 2 ≤ n)
    {θ : ℝ} (hθ : 0 < θ) {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x) (ht : t < 0) :
    PDE.Parabolic.pLaplacian 2 (heatProfileRaw hn hθ) (x, t) =
      deriv (deriv (radialActual n hn hθ · t)) (PParabolic.spatialLength x) +
        ((n : ℝ) - 1) / PParabolic.spatialLength x *
          deriv (radialActual n hn hθ · t) (PParabolic.spatialLength x) := by
  let U := heatProfileRaw hn hθ
  let F : PDE.Evolution.SpaceTime n → PParabolic.HilbertVec n := fun w =>
    PParabolic.Equation.pFlux
      PParabolic.Examples.SodaCan.HeatClassification.heatExponent
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient U w)
  have hU := heatProfileRaw_contDiffAt_two hn hθ (z := (x, t)) hr ht
  have hgrad := integral_heat_contDiffAt_testSpatialGradient hU
  have hid : (fun w => PParabolic.Equation.pFlux
      PParabolic.Examples.SodaCan.HeatClassification.heatExponent
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient U w)) =
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient U := by
    funext w
    exact PParabolic.Examples.SodaCan.HeatClassification.heatFlux_identity _
  have hF : ContDiffAt ℝ 1 F (x, t) := by
    change ContDiffAt ℝ 1
      (fun w => PParabolic.Equation.pFlux
        PParabolic.Examples.SodaCan.HeatClassification.heatExponent
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient U w)) (x, t)
    rw [hid]
    simpa [U] using hgrad
  have hjoint := integral_heat_spaceTimeSpatialDivergence_eq_slice_local hF
  have hlength : Continuous (fun y : PParabolic.Space n =>
      PParabolic.spatialLength y) := PParabolic.Analysis.continuous_spatialLength
  have hnear : ∀ᶠ y : PParabolic.Space n in 𝓝 x,
      0 < PParabolic.spatialLength y :=
    hlength.continuousAt.eventually (Ioi_mem_nhds hr)
  have hcoordinate (i : Fin n) :
      (fun y : PParabolic.Space n => F (y, t) i) =ᶠ[𝓝 x]
        (fun y => PParabolic.Equation.pFlux
          PParabolic.Examples.SodaCan.HeatClassification.heatExponent
          (PParabolic.Equation.Internal.radialSliceGradient
            (fun r => radialActual n hn hθ r t) y) i) := by
    filter_upwards [hnear] with y hy
    simp only [F]
    rw [heatProfileRaw_testSpatialGradient_eq_radial hn hθ hy ht]
  have hslice : PParabolic.Equation.spatialDivergence
      (fun y => F (y, t)) x =
      PParabolic.Equation.spatialDivergence
        (fun y => PParabolic.Equation.pFlux
          PParabolic.Examples.SodaCan.HeatClassification.heatExponent
          (PParabolic.Equation.Internal.radialSliceGradient
            (fun r => radialActual n hn hθ r t) y)) x := by
    unfold PParabolic.Equation.spatialDivergence
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun L : PParabolic.Space n →L[ℝ] ℝ =>
      L (PParabolic.FunctionSpaces.Internal.basisVec i)) (hcoordinate i).fderiv_eq
  unfold PDE.Parabolic.pLaplacian
  change PParabolic.Equation.Internal.spaceTimeSpatialDivergence F (x, t) = _
  rw [hjoint, hslice]
  let f : ℝ → ℝ := fun r => radialActual n hn hθ r t
  have hradial := heatProfile_radial_contDiffAt_two hn hθ (z := (x, t)) hr ht
  have hradial' : ContDiffAt ℝ 2 f (PParabolic.spatialLength x) := by
    simpa [f] using hradial
  have hf1 : ContDiffAt ℝ 1 f (PParabolic.spatialLength x) := by
    exact hradial'.of_le (by norm_num)
  have hradderiv : ContDiffAt ℝ 1 (deriv f) (PParabolic.spatialLength x) :=
    hradial'.derivWithin (by norm_num)
  have h2 : HasDerivAt (deriv f)
      (deriv (deriv f) (PParabolic.spatialLength x))
      (PParabolic.spatialLength x) :=
    (hradderiv.differentiableAt (by norm_num)).hasDerivAt
  simpa [f] using PParabolic.Examples.SodaCan.HeatClassification.heatRadialDivergence
    hf1 hr h2

private theorem similarity_hasDerivAt_radius {s r : ℝ} (hr : 0 < r) :
    deriv (fun ρ : ℝ => s / ρ ^ 2) r = -2 * (s / r ^ 2) / r := by
  have hden := (hasDerivAt_id r).pow 2
  have h := (hasDerivAt_const r s).div hden (pow_ne_zero _ hr.ne')
  have hfun : (fun ρ : ℝ => s / ρ ^ 2) = (fun x : ℝ => s) / id ^ 2 := by
    funext ρ
    rfl
  rw [hfun, h.deriv]
  norm_num [id_eq]
  field_simp [hr.ne']

private theorem similarity_hasDerivAt_time {t r : ℝ} :
    HasDerivAt (fun τ : ℝ => (-τ) / r ^ 2) (-1 / r ^ 2) t := by
  have h := (hasDerivAt_id t).neg.div_const (r ^ 2)
  simpa using h

private theorem radialSource_hasDerivAt_radius (n : ℕ) (hn : 2 ≤ n)
    {θ r t : ℝ} (hθ : 0 < θ) (hr : 0 < r) (ht : t < 0) :
    deriv (radialSource n hn hθ · t) r =
      alpha n hn hθ * r ^ (alpha n hn hθ - 1) *
        (Finterval n hn hθ ((-t) / r ^ 2) +
          2 * ((-t) / r ^ 2) * SodaCan.Background.HeatIntegralODE.H n
            ⟨(-t) / r ^ 2, div_nonneg (neg_nonneg.mpr ht.le) (sq_nonneg r)⟩) := by
  let a := alpha n hn hθ
  let y := (-t) / r ^ 2
  have hy : 0 < y := div_pos (neg_pos.mpr ht) (sq_pos_of_pos hr)
  have hyder : deriv (fun ρ : ℝ => (-t) / ρ ^ 2) r = -2 * y / r := by
    simpa [y] using similarity_hasDerivAt_radius (s := -t) hr
  have hF := F_hasDerivAt n hn hθ hy
  have hyRaw := (hasDerivAt_const r (-t)).div
    ((hasDerivAt_id r).pow 2) (pow_ne_zero _ hr.ne')
  have hyEq := similarity_hasDerivAt_radius (s := -t) hr
  have hyRawFun : (fun ρ : ℝ => (-t) / ρ ^ 2) = (fun x : ℝ => -t) / id ^ 2 := by
    funext ρ
    rfl
  have hyRawEq : deriv (fun ρ : ℝ => (-t) / ρ ^ 2) r =
      ((0 * (id ^ 2) r - (-t) * (↑2 * id r ^ (2 - 1) * 1)) /
        (id ^ 2) r ^ 2) := by
    rw [hyRawFun, hyRaw.deriv]
    norm_num
  have hyDerivEq :
      ((0 * (id ^ 2) r - (-t) * (↑2 * id r ^ (2 - 1) * 1)) /
        (id ^ 2) r ^ 2) = -2 * y / r := by
    have := hyEq
    rw [hyRawEq] at this
    simpa [y, id_eq] using this
  have hyHas := hyRaw.congr_deriv hyDerivEq
  have hFc := hF.comp r hyHas
  have hpow := (hasDerivAt_id r).rpow_const (p := a) (Or.inl hr.ne')
  have hpow' : HasDerivAt (fun ρ : ℝ => ρ ^ a) (a * r ^ (a - 1)) r := by
    simpa [a, mul_comm] using hpow
  have hmul := hpow'.mul hFc
  have hvalue :
      (a * r ^ (a - 1)) * Finterval n hn hθ y +
          r ^ a * ((-a * SodaCan.Background.HeatIntegralODE.H n ⟨y, hy.le⟩) * (-2 * y / r)) =
        a * r ^ (a - 1) * (Finterval n hn hθ y + 2 * y *
          SodaCan.Background.HeatIntegralODE.H n ⟨y, hy.le⟩) := by
    rw [Real.rpow_sub hr a 1]
    field_simp [hr.ne']
    rw [Real.rpow_one]
    ring
  have hresult := hmul.congr_deriv hvalue
  have hfun : (fun ρ : ℝ => ρ ^ a) *
      (Finterval n hn hθ ∘ ((fun x : ℝ => -t) / id ^ 2)) =
      (fun ρ : ℝ => ρ ^ a * Finterval n hn hθ ((-t) / ρ ^ 2)) := by
    funext ρ
    rfl
  rw [hfun] at hresult
  simpa [radialSource, a, y] using hresult.deriv

private def Binterval (n : ℕ) (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ)
    (y : ℝ) : ℝ := Finterval n hn hθ y + 2 * y * Hinterval n y

private theorem Binterval_hasDerivAt (n : ℕ) (hn : 2 ≤ n)
    {θ y : ℝ} (hθ : 0 < θ) (hy : 0 < y) :
    HasDerivAt (Binterval n hn hθ)
      ((2 - alpha n hn hθ) * Hinterval n y + 2 * y * Hprime n y) y := by
  have hFsource := F_hasDerivAt n hn hθ hy
  have hFval : -alpha n hn hθ *
      SodaCan.Background.HeatIntegralODE.H n ⟨y, hy.le⟩ =
      -alpha n hn hθ * Hinterval n y := by
    rw [← Hinterval_eq_source n hy.le]
  have hF := hFsource.congr_deriv hFval
  have hHsource := Hinterval_hasDerivAt n hn hy
  have hHval := Hinterval_deriv_eq_Hprime n hn hy
  have hHvalue := hHsource.deriv.symm.trans hHval
  have hH := hHsource.congr_deriv hHvalue
  have hprod := (hasDerivAt_id y).mul hH
  have hmul := hprod.const_mul 2
  have hadd := hF.add hmul
  have hvalue :
      -alpha n hn hθ * Hinterval n y +
        2 * (1 * Hinterval n y + y * Hprime n y) =
      (2 - alpha n hn hθ) * Hinterval n y + 2 * y * Hprime n y := by ring
  have hvalue' :
      -alpha n hn hθ * Hinterval n y +
        2 * (1 * Hinterval n y + id y * Hprime n y) =
      (2 - alpha n hn hθ) * Hinterval n y + 2 * y * Hprime n y := by
    simpa only [id_eq] using hvalue
  have hresult := hadd.congr_deriv hvalue'
  have hresult' : HasDerivAt
      (Finterval n hn hθ + fun x : ℝ => 2 * (x * Hinterval n x))
      ((2 - alpha n hn hθ) * Hinterval n y + 2 * y * Hprime n y) y := by
    simpa [Pi.add_apply, Pi.mul_apply, id_eq] using hresult
  have hEq : Binterval n hn hθ =ᶠ[𝓝 y]
      (Finterval n hn hθ + fun x : ℝ => 2 * (x * Hinterval n x)) := by
    filter_upwards [] with x
    simp [Binterval]
    ring
  exact hresult'.congr_of_eventuallyEq hEq

private def radialSlope (n : ℕ) (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ)
    (r t : ℝ) : ℝ :=
  alpha n hn hθ * r ^ (alpha n hn hθ - 1) *
    Binterval n hn hθ ((-t) / r ^ 2)

private theorem radialSource_deriv_eq_slope (n : ℕ) (hn : 2 ≤ n)
    {θ r t : ℝ} (hθ : 0 < θ) (hr : 0 < r) (ht : t < 0) :
    deriv (radialSource n hn hθ · t) r = radialSlope n hn hθ r t := by
  rw [radialSource_hasDerivAt_radius n hn hθ hr ht]
  unfold radialSlope Binterval
  congr 1
  rw [Hinterval_eq_source n (div_nonneg (neg_nonneg.mpr ht.le) (sq_nonneg r))]

private theorem radialSource_second_deriv_formula (n : ℕ) (hn : 2 ≤ n)
    {θ r t : ℝ} (hθ : 0 < θ) (hr : 0 < r) (ht : t < 0) :
    deriv (deriv (radialSource n hn hθ · t)) r =
      alpha n hn hθ * r ^ (alpha n hn hθ - 2) *
        ((alpha n hn hθ - 1) * Binterval n hn hθ ((-t) / r ^ 2) -
          2 * ((-t) / r ^ 2) *
            ((2 - alpha n hn hθ) * Hinterval n ((-t) / r ^ 2) +
              2 * ((-t) / r ^ 2) * Hprime n ((-t) / r ^ 2))) := by
  let a := alpha n hn hθ
  let y := (-t) / r ^ 2
  have hy : 0 < y := div_pos (neg_pos.mpr ht) (sq_pos_of_pos hr)
  have hyEq : deriv (fun ρ : ℝ => (-t) / ρ ^ 2) r = -2 * y / r := by
    simpa [y] using similarity_hasDerivAt_radius (s := -t) hr
  have hyRaw := (hasDerivAt_const r (-t)).div
    ((hasDerivAt_id r).pow 2) (pow_ne_zero _ hr.ne')
  have hyRawFun : (fun ρ : ℝ => (-t) / ρ ^ 2) = (fun x : ℝ => -t) / id ^ 2 := by
    funext ρ
    rfl
  have hyRawEq : deriv (fun ρ : ℝ => (-t) / ρ ^ 2) r =
      ((0 * (id ^ 2) r - (-t) * (↑2 * id r ^ (2 - 1) * 1)) /
        (id ^ 2) r ^ 2) := by
    rw [hyRawFun, hyRaw.deriv]
    norm_num
  have hyDerivEq :
      ((0 * (id ^ 2) r - (-t) * (↑2 * id r ^ (2 - 1) * 1)) /
        (id ^ 2) r ^ 2) = -2 * y / r := by
    have := hyEq
    rw [hyRawEq] at this
    simpa [y, id_eq] using this
  have hyHas := hyRaw.congr_deriv hyDerivEq
  have hB := Binterval_hasDerivAt n hn hθ hy
  have hBc := hB.comp r hyHas
  have hpow := (hasDerivAt_id r).rpow_const (p := a - 1) (Or.inl hr.ne')
  have hpow' : HasDerivAt (fun ρ : ℝ => ρ ^ (a - 1))
      ((a - 1) * r ^ (a - 2)) r := by
    have hexp : a - 1 - 1 = a - 2 := by ring
    rw [← hexp]
    simpa [mul_comm] using hpow
  have hprodRaw := hpow'.mul hBc
  have hprodFun : (fun ρ : ℝ => ρ ^ (a - 1)) *
      (Binterval n hn hθ ∘ ((fun x : ℝ => -t) / id ^ 2)) =
      (fun ρ : ℝ => ρ ^ (a - 1) * Binterval n hn hθ ((-t) / ρ ^ 2)) := by
    funext ρ
    simp [Pi.mul_apply]
  rw [hprodFun] at hprodRaw
  have hprod := hprodRaw
  have hscaled := hprod.const_mul a
  have hvalue :
      a * ((a - 1) * r ^ (a - 2) * Binterval n hn hθ y +
        r ^ (a - 1) * (((2 - a) * Hinterval n y + 2 * y * Hprime n y) * (-2 * y / r))) =
    a * r ^ (a - 2) * ((a - 1) * Binterval n hn hθ y -
        2 * y * ((2 - a) * Hinterval n y + 2 * y * Hprime n y)) := by
    rw [show a - 2 = a - 1 - 1 by ring, Real.rpow_sub hr (a - 1) 1]
    field_simp [hr.ne']
    rw [Real.rpow_one]
    ring
  have hscaled' := hscaled.congr_deriv hvalue
  have hslopeFun :
      (fun x : ℝ => a *
        (x ^ (a - 1) * Binterval n hn hθ ((-t) / x ^ 2))) =
      (radialSlope n hn hθ · t) := by
    funext ρ
    simp only [radialSlope]
    ring
  have hslope := hscaled'.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun ρ => (congrFun hslopeFun ρ).symm))
  have hevent : (radialSlope n hn hθ · t) =ᶠ[𝓝 r]
      (deriv (radialSource n hn hθ · t)) := by
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    have h := radialSource_deriv_eq_slope n hn hθ hρ ht
    exact h.symm
  have hsecond := hevent.deriv_eq.symm
  have hfinal := hslope.deriv
  rw [hsecond]
  simpa [radialSlope, a, y, Pi.mul_apply, Function.comp_def] using hfinal

private theorem radialSource_time_deriv_formula (n : ℕ) (hn : 2 ≤ n)
    {θ r t : ℝ} (hθ : 0 < θ) (hr : 0 < r) (ht : t < 0) :
    deriv (radialSource n hn hθ r) t =
      alpha n hn hθ * r ^ (alpha n hn hθ - 2) *
        SodaCan.Background.HeatIntegralODE.H n
          ⟨(-t) / r ^ 2, div_nonneg (neg_nonneg.mpr ht.le) (sq_nonneg r)⟩ := by
  let a := alpha n hn hθ
  let y := (-t) / r ^ 2
  have hy : 0 < y := div_pos (neg_pos.mpr ht) (sq_pos_of_pos hr)
  have hF := F_hasDerivAt n hn hθ hy
  have hyHas := similarity_hasDerivAt_time (t := t) (r := r)
  have hFc := hF.comp t hyHas
  have hscaled := hFc.const_mul (r ^ a)
  have hvalue :
      r ^ a * ((-a * SodaCan.Background.HeatIntegralODE.H n ⟨y, hy.le⟩) * (-1 / r ^ 2)) =
        a * r ^ (a - 2) * SodaCan.Background.HeatIntegralODE.H n ⟨y, hy.le⟩ := by
    rw [Real.rpow_sub hr a 2]
    field_simp [hr.ne']
    have hpow2 : r ^ (2 : ℝ) = r ^ (2 : ℕ) := by
      rw [show (2 : ℝ) = (↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow2]
  have hresult := hscaled.congr_deriv hvalue
  have hfun : (fun τ : ℝ => r ^ a *
      (Finterval n hn hθ ∘ (fun s : ℝ => (-s) / r ^ 2)) τ) =
      (radialSource n hn hθ r) := by
    funext τ
    rfl
  rw [hfun] at hresult
  simpa [radialSource, a, y] using hresult.deriv

private theorem radialActual_time_deriv_formula (n : ℕ) (hn : 2 ≤ n)
    {θ r t : ℝ} (hθ : 0 < θ) (hr : 0 < r) (ht : t < 0) :
    deriv (radialActual n hn hθ r) t =
      alpha n hn hθ * r ^ (alpha n hn hθ - 2) *
        SodaCan.Background.HeatIntegralODE.H n
          ⟨(-t) / r ^ 2, div_nonneg (neg_nonneg.mpr ht.le) (sq_nonneg r)⟩ := by
  have heq := radialActual_eventually_eq_radialSource_t n hn hθ hr ht
  rw [heq.deriv_eq]
  exact radialSource_time_deriv_formula n hn hθ hr ht

private theorem radialActual_first_deriv_formula (n : ℕ) (hn : 2 ≤ n)
    {θ r t : ℝ} (hθ : 0 < θ) (hr : 0 < r) (ht : t < 0) :
    deriv (radialActual n hn hθ · t) r =
      alpha n hn hθ * r ^ (alpha n hn hθ - 1) *
        (Finterval n hn hθ ((-t) / r ^ 2) +
          2 * ((-t) / r ^ 2) * SodaCan.Background.HeatIntegralODE.H n
            ⟨(-t) / r ^ 2, div_nonneg (neg_nonneg.mpr ht.le) (sq_nonneg r)⟩) := by
  have heq := radialActual_eventually_eq_radialSource_r n hn hθ hr ht
  rw [heq.deriv_eq]
  exact radialSource_hasDerivAt_radius n hn hθ hr ht

private theorem radialActual_second_deriv_formula (n : ℕ) (hn : 2 ≤ n)
    {θ r t : ℝ} (hθ : 0 < θ) (hr : 0 < r) (ht : t < 0) :
    deriv (deriv (radialActual n hn hθ · t)) r =
      alpha n hn hθ * r ^ (alpha n hn hθ - 2) *
        ((alpha n hn hθ - 1) * Binterval n hn hθ ((-t) / r ^ 2) -
          2 * ((-t) / r ^ 2) *
            ((2 - alpha n hn hθ) * Hinterval n ((-t) / r ^ 2) +
              2 * ((-t) / r ^ 2) * Hprime n ((-t) / r ^ 2))) := by
  have heq : deriv (radialActual n hn hθ · t) =ᶠ[𝓝 r]
      deriv (radialSource n hn hθ · t) := by
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    exact (radialActual_eventually_eq_radialSource_r n hn hθ hρ ht).deriv_eq
  rw [heq.deriv_eq]
  exact radialSource_second_deriv_formula n hn hθ hr ht

private theorem radial_residual_bracket (n : ℕ) (hn : 2 ≤ n)
    {θ a y : ℝ} (hθ : 0 < θ) (hy : 0 < y) :
    Hinterval n y - (a + (n : ℝ) - 2) * Binterval n hn hθ y +
        2 * y * ((2 - a) * Hinterval n y + 2 * y * Hprime n y) =
      (n : ℝ) - 1 - 4 * a * y * Hinterval n y -
        (a + (n : ℝ) - 2) * Finterval n hn hθ y := by
  have hHsource := Hinterval_hasDerivAt n hn hy
  have hHderiv := Hinterval_deriv_eq_Hprime n hn hy
  have hLiteral : deriv (fun x : ℝ => ((n : ℝ) - 1) *
      (∫ u in Ici (0 : ℝ),
        SodaCan.Background.HeatIntegralODE.kernel n x u)) y = Hprime n y := by
    have hvalue := hHsource.deriv
    have hkernel : ((n : ℝ) - 1) *
        (∫ u in Ici (0 : ℝ),
          SodaCan.Background.HeatIntegralODE.kernelYDeriv n y u) = Hprime n y :=
      hvalue.symm.trans hHderiv
    exact (SodaCan.Background.HeatIntegralODE.H_literal_deriv n hn hy).trans hkernel
  have hode := SodaCan.Background.HeatIntegralODE.H_integralODE n hn hy
  rw [hLiteral, ← Hinterval_eq_source n hy.le] at hode
  unfold Binterval
  linear_combination hode

private theorem heatProfileRaw_residual_ge_half {n : ℕ} (hn : 2 ≤ n) {l θ : ℝ}
    (hl2 : 2 ≤ l) (hθ : 0 < θ) {z : PDE.Evolution.SpaceTime n}
    (hz : z ∈ SodaCan.sodaCan n l θ) :
    alpha n hn hθ / 2 *
        PDE.Evolution.spatialLength z.1 ^ (alpha n hn hθ - 2) ≤
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (heatProfileRaw hn hθ) z -
        PDE.Parabolic.pLaplacian 2 (heatProfileRaw hn hθ) z := by
  let r := PDE.Evolution.spatialLength z.1
  let t := z.2
  let s := -t
  let y := (-t) / r ^ 2
  have hl : 0 < l := by linarith
  have hb := SodaCan.sodaCan_bounds hl hθ hz
  have hr : 0 < r := by simpa [r] using hb.1
  have hrle1 : r ≤ 1 := by simpa [r] using hb.2.1.le
  have ht : t < 0 := by simpa [t] using hb.2.2.2
  have hs : 0 < s := by dsimp [s]; linarith
  have hrpowReal : r ^ l ≤ r ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hr hrle1 hl2
  have hrpow : r ^ l ≤ r ^ 2 := by
    have hpow2 : r ^ (2 : ℝ) = r ^ (2 : ℕ) := by
      rw [show (2 : ℝ) = (↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← hpow2]
    exact hrpowReal
  have hsy : s < θ * r ^ 2 := by
    have hlow := hz.2.1
    dsimp [s, r, t] at hlow ⊢
    exact lt_of_lt_of_le hlow (mul_le_mul_of_nonneg_left hrpow hθ.le)
  have hypos : 0 < y := by
    dsimp [y]
    exact div_pos (neg_pos.mpr ht) (sq_pos_of_pos hr)
  have hyθ : y < θ := by
    change (-t) / r ^ 2 < θ
    rw [div_lt_iff₀ (sq_pos_of_pos hr)]
    have hsy' : -t < θ * r ^ 2 := by simpa [s] using hsy
    exact hsy'
  have hy0 : 0 ≤ y := hypos.le
  have hycarrier : y ≤ θ := hyθ.le
  let yc : NonnegativeReal := ⟨y, hy0⟩
  have hFbounds := F_bounds n hn hθ yc hycarrier
  have hFsource : Finterval n hn hθ y = F n hn hθ yc := by
    have h := F_carrierPoint_eq_Finterval n hn hθ hy0
    simpa [carrierPoint, yc, max_eq_right hy0] using h.symm
  have hHpos := SodaCan.Background.HeatIntegralODE.H_positive n hn yc
  have hHle := H_le_M_H n hn hθ yc hycarrier
  have ha := alpha_pos n hn hθ
  have hMG := alpha_mul_control_le_quarter n hn hθ
  have hHgrowth : y * SodaCan.Background.HeatIntegralODE.H n yc ≤
      θ * M_H n hn hθ := by
    have h₁ := mul_le_mul_of_nonneg_right hyθ.le hHpos.le
    have h₂ := mul_le_mul_of_nonneg_left hHle hθ.le
    nlinarith
  have hcoeff : 0 ≤ alpha n hn hθ + (n : ℝ) - 2 := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hFcoef :
      (alpha n hn hθ + (n : ℝ) - 2) * Finterval n hn hθ y ≤
        alpha n hn hθ + (n : ℝ) - 2 := by
    rw [hFsource]
    calc
      _ ≤ (alpha n hn hθ + (n : ℝ) - 2) * 1 :=
        mul_le_mul_of_nonneg_left hFbounds.2 hcoeff
      _ = _ := by ring
  have hAgrowth : 4 * alpha n hn hθ * y *
        SodaCan.Background.HeatIntegralODE.H n yc ≤
      4 * alpha n hn hθ * θ * M_H n hn hθ := by
    have h := mul_le_mul_of_nonneg_left hHgrowth (by positivity : 0 ≤ 4 * alpha n hn hθ)
    nlinarith
  have hnminus : 1 ≤ (n : ℝ) - 1 := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hbracket : 1 / 2 ≤
      (n : ℝ) - 1 - 4 * alpha n hn hθ * y *
        SodaCan.Background.HeatIntegralODE.H n yc -
          (alpha n hn hθ + (n : ℝ) - 2) * Finterval n hn hθ y := by
    have hcontrol := alpha_mul_control_le_quarter n hn hθ
    rw [hFsource] at hFcoef
    nlinarith [hAgrowth, hFcoef, hcontrol]
  have hradial :
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (heatProfileRaw hn hθ) z -
        PDE.Parabolic.pLaplacian 2 (heatProfileRaw hn hθ) z =
      alpha n hn hθ * r ^ (alpha n hn hθ - 2) *
        ((n : ℝ) - 1 - 4 * alpha n hn hθ * y *
          SodaCan.Background.HeatIntegralODE.H n yc -
            (alpha n hn hθ + (n : ℝ) - 2) * Finterval n hn hθ y) := by
    have htime := radialActual_time_deriv_formula n hn hθ hr ht
    have hfirst := radialActual_first_deriv_formula n hn hθ hr ht
    have hsecond := radialActual_second_deriv_formula n hn hθ hr ht
    have htime' : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (heatProfileRaw hn hθ) z =
        alpha n hn hθ * r ^ (alpha n hn hθ - 2) *
          SodaCan.Background.HeatIntegralODE.H n yc := by
      rw [heatProfileRaw_testTimeDerivative_eq_radial hn hθ hr ht]
      simpa [r, t, s, y, yc] using htime
    have hfirst' : deriv (radialActual n hn hθ · t) r =
        alpha n hn hθ * r ^ (alpha n hn hθ - 1) *
          (Finterval n hn hθ y + 2 * y *
            SodaCan.Background.HeatIntegralODE.H n yc) := by
      simpa [r, t, s, y, yc] using hfirst
    have hsecond' : deriv (deriv (radialActual n hn hθ · t)) r =
        alpha n hn hθ * r ^ (alpha n hn hθ - 2) *
          ((alpha n hn hθ - 1) * Binterval n hn hθ y -
            2 * y * ((2 - alpha n hn hθ) * Hinterval n y + 2 * y * Hprime n y)) := by
      simpa [r, t, s, y] using hsecond
    have hlap' :
        PDE.Parabolic.pLaplacian 2 (heatProfileRaw hn hθ) z =
          deriv (deriv (radialActual n hn hθ · t)) r +
            ((n : ℝ) - 1) / r * deriv (radialActual n hn hθ · t) r := by
      simpa [r, t] using heatProfileRaw_pLaplacian_eq_radial hn hθ hr ht
    rw [htime', hlap', hsecond', hfirst']
    have hI : Hinterval n y = SodaCan.Background.HeatIntegralODE.H n yc := by
      rw [Hinterval_eq_source n hy0]
    rw [hI]
    unfold Binterval
    have hbracketEq := radial_residual_bracket n hn (θ := θ) (a := alpha n hn hθ)
      hθ hypos
    simp only [hI] at hbracketEq
    have hscale : ((n : ℝ) - 1) / r *
        (alpha n hn hθ * r ^ (alpha n hn hθ - 1) *
          (Finterval n hn hθ y + 2 * y * SodaCan.Background.HeatIntegralODE.H n yc)) =
        alpha n hn hθ * r ^ (alpha n hn hθ - 2) *
          ((n : ℝ) - 1) *
            (Finterval n hn hθ y + 2 * y * SodaCan.Background.HeatIntegralODE.H n yc) := by
      have hp : r ^ (alpha n hn hθ - 2) =
          r ^ (alpha n hn hθ - 1) / r := by
        rw [show alpha n hn hθ - 2 = alpha n hn hθ - 1 - 1 by ring,
          Real.rpow_sub hr (alpha n hn hθ - 1) 1, Real.rpow_one]
      rw [hp]
      field_simp [hr.ne']
    rw [hscale]
    dsimp [Binterval] at hbracketEq
    simp only [hI] at hbracketEq
    rw [hI]
    ring_nf at hbracketEq
    linear_combination alpha n hn hθ * r ^ (alpha n hn hθ - 2) * hbracketEq
  have hfactor_pos : 0 < alpha n hn hθ * r ^ (alpha n hn hθ - 2) :=
    mul_pos ha (Real.rpow_pos_of_pos hr _)
  calc
    alpha n hn hθ / 2 * r ^ (alpha n hn hθ - 2) =
        alpha n hn hθ * r ^ (alpha n hn hθ - 2) * (1 / 2) := by ring
    _ ≤ alpha n hn hθ * r ^ (alpha n hn hθ - 2) *
        ((n : ℝ) - 1 - 4 * alpha n hn hθ * y *
          SodaCan.Background.HeatIntegralODE.H n yc -
            (alpha n hn hθ + (n : ℝ) - 2) * Finterval n hn hθ y) :=
      mul_le_mul_of_nonneg_left hbracket hfactor_pos.le
    _ = _ := hradial.symm

private theorem heatProfileRaw_residual_pos {n : ℕ} (hn : 2 ≤ n) {l θ : ℝ}
    (hl2 : 2 ≤ l) (hθ : 0 < θ) {z : PDE.Evolution.SpaceTime n}
    (hz : z ∈ SodaCan.sodaCan n l θ) :
    0 < PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (heatProfileRaw hn hθ) z -
      PDE.Parabolic.pLaplacian 2 (heatProfileRaw hn hθ) z := by
  have hhalf := heatProfileRaw_residual_ge_half hn hl2 hθ hz
  have hl : 0 < l := by linarith
  have hr := (SodaCan.sodaCan_bounds hl hθ hz).1
  have ha := alpha_pos n hn hθ
  have hfactor : 0 < alpha n hn hθ / 2 *
      PDE.Evolution.spatialLength z.1 ^ (alpha n hn hθ - 2) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos hr _)
  exact lt_of_lt_of_le hfactor hhalf

/-- The source profile has an ambient extension whose classical heat residual has
the stated lower bound throughout the source cusp. -/
private theorem heatProfile_residual_ge_half {n : ℕ} (hn : 2 ≤ n) {l θ : ℝ}
    (hl2 : 2 ≤ l) (hθ : 0 < θ) (z : SourceCusp n l θ) :
    ∃ U : PDE.Evolution.SpaceTime n → ℝ,
      (∀ w (hw : w ∈ SodaCan.sodaCan n l θ),
        U w = heatProfile hn (by linarith : 0 < l) hθ ⟨w, hw⟩) ∧
      alpha n hn hθ / 2 *
          PDE.Evolution.spatialLength z.1.1 ^ (alpha n hn hθ - 2) ≤
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative U z.1 - PDE.Parabolic.pLaplacian 2 U z.1 := by
  have hl : 0 < l := by linarith
  refine ⟨heatProfileRaw hn hθ, ?_, ?_⟩
  · intro w hw
    exact heatProfileRaw_eq_source hn hl hθ ⟨w, hw⟩
  · exact heatProfileRaw_residual_ge_half hn hl2 hθ z.2

/-- The source profile admits an ambient extension with strictly positive classical
heat residual throughout the source cusp. -/
private theorem heatProfile_residual_pos {n : ℕ} (hn : 2 ≤ n) {l θ : ℝ}
    (hl2 : 2 ≤ l) (hθ : 0 < θ) (z : SourceCusp n l θ) :
    ∃ U : PDE.Evolution.SpaceTime n → ℝ,
      (∀ w (hw : w ∈ SodaCan.sodaCan n l θ),
        U w = heatProfile hn (by linarith : 0 < l) hθ ⟨w, hw⟩) ∧
      0 < PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative U z.1 -
        PDE.Parabolic.pLaplacian 2 U z.1 := by
  have hl : 0 < l := by linarith
  rcases heatProfile_residual_ge_half hn hl2 hθ z with ⟨U, hsource, hres⟩
  refine ⟨U, hsource, ?_⟩
  have hr := (SodaCan.sodaCan_bounds hl hθ z.2).1
  have ha := alpha_pos n hn hθ
  have hfactor : 0 < alpha n hn hθ / 2 *
      PDE.Evolution.spatialLength z.1.1 ^ (alpha n hn hθ - 2) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos hr _)
  exact lt_of_lt_of_le hfactor hres

private theorem integral_heat_testSpatialGradient_const_smul {n : ℕ}
    (hn : 2 ≤ n) {θ c : ℝ} (hθ : 0 < θ) {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x) (ht : t < 0) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (c • heatProfileRaw (n := n) hn hθ) (x, t) =
      c • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (heatProfileRaw hn hθ) (x, t) := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (c • heatProfileRaw hn hθ) (x, t)
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
    c * fderiv ℝ (heatProfileRaw hn hθ) (x, t)
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
  rw [fderiv_const_smul
    ((heatProfileRaw_contDiffAt_two hn hθ (z := (x, t)) hr ht).differentiableAt
      (by norm_num)) c]
  rfl

private theorem integral_heat_timeDerivative_const_smul {n : ℕ}
    (hn : 2 ≤ n) {θ c : ℝ} (hθ : 0 < θ) {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x) (ht : t < 0) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (c • heatProfileRaw (n := n) hn hθ) (x, t) =
      c * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (heatProfileRaw hn hθ) (x, t) := by
  change fderiv ℝ (c • heatProfileRaw hn hθ) (x, t) (0, 1) = _
  rw [fderiv_const_smul
    ((heatProfileRaw_contDiffAt_two hn hθ (z := (x, t)) hr ht).differentiableAt
      (by norm_num)) c]
  rfl

private theorem integral_heat_pLaplacian_const_smul {n : ℕ}
    (hn : 2 ≤ n) {θ c : ℝ} (hθ : 0 < θ) {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x) (ht : t < 0) :
    PDE.Parabolic.pLaplacian 2 (c • heatProfileRaw (n := n) hn hθ) (x, t) =
      c * PDE.Parabolic.pLaplacian 2 (heatProfileRaw hn hθ) (x, t) := by
  let V := c • heatProfileRaw hn hθ
  let U := heatProfileRaw hn hθ
  let FV : PDE.Evolution.SpaceTime n → PParabolic.HilbertVec n := fun w =>
    PParabolic.Equation.pFlux
      PParabolic.Examples.SodaCan.HeatClassification.heatExponent
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient V w)
  let FU : PDE.Evolution.SpaceTime n → PParabolic.HilbertVec n := fun w =>
    PParabolic.Equation.pFlux
      PParabolic.Examples.SodaCan.HeatClassification.heatExponent
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient U w)
  have hV := (heatProfileRaw_contDiffAt_two hn hθ (z := (x, t)) hr ht).const_smul c
  have hU := heatProfileRaw_contDiffAt_two hn hθ (z := (x, t)) hr ht
  have hgradV := integral_heat_contDiffAt_testSpatialGradient hV
  have hgradU := integral_heat_contDiffAt_testSpatialGradient hU
  have hFV : ContDiffAt ℝ 1 FV (x, t) := by
    change ContDiffAt ℝ 1
      (fun w => PParabolic.Equation.pFlux
        PParabolic.Examples.SodaCan.HeatClassification.heatExponent
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient V w)) (x, t)
    have hid : (fun w => PParabolic.Equation.pFlux
        PParabolic.Examples.SodaCan.HeatClassification.heatExponent
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient V w)) =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient V := by
      funext w
      exact PParabolic.Examples.SodaCan.HeatClassification.heatFlux_identity _
    rw [hid]
    exact hgradV
  have hFU : ContDiffAt ℝ 1 FU (x, t) := by
    change ContDiffAt ℝ 1
      (fun w => PParabolic.Equation.pFlux
        PParabolic.Examples.SodaCan.HeatClassification.heatExponent
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient U w)) (x, t)
    have hid : (fun w => PParabolic.Equation.pFlux
        PParabolic.Examples.SodaCan.HeatClassification.heatExponent
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient U w)) =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient U := by
      funext w
      exact PParabolic.Examples.SodaCan.HeatClassification.heatFlux_identity _
    rw [hid]
    exact hgradU
  have hradNear : ∀ᶠ w : PDE.Evolution.SpaceTime n in 𝓝 (x, t),
      0 < PParabolic.spatialLength w.1 :=
    (PParabolic.Analysis.continuous_spatialLength.comp continuous_fst).continuousAt.eventually
      (Ioi_mem_nhds hr)
  have htimeNear : ∀ᶠ w : PDE.Evolution.SpaceTime n in 𝓝 (x, t), w.2 < 0 :=
    continuous_snd.continuousAt.eventually (Iio_mem_nhds ht)
  have hfluxEq : FV =ᶠ[𝓝 (x, t)] fun w => c • FU w := by
    filter_upwards [hradNear, htimeNear] with w hwr hwt
    change PParabolic.Equation.pFlux
        PParabolic.Examples.SodaCan.HeatClassification.heatExponent
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient V w) =
      c • PParabolic.Equation.pFlux
        PParabolic.Examples.SodaCan.HeatClassification.heatExponent
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient U w)
    rw [integral_heat_testSpatialGradient_const_smul hn hθ hwr hwt]
    rw [PParabolic.Examples.SodaCan.HeatClassification.heatFlux_identity,
      PParabolic.Examples.SodaCan.HeatClassification.heatFlux_identity]
  have hcoord (i : Fin n) :
      (fun w : PDE.Evolution.SpaceTime n => FV w i) =ᶠ[𝓝 (x, t)]
        (fun w => c * FU w i) := by
    filter_upwards [hfluxEq] with w hw
    exact congrArg (fun g : PParabolic.HilbertVec n => g i) hw
  have hderiv (i : Fin n) :
      fderiv ℝ (fun w : PDE.Evolution.SpaceTime n => FV w i) (x, t)
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
      c * fderiv ℝ (fun w : PDE.Evolution.SpaceTime n => FU w i) (x, t)
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0) := by
    have hcoordCD : ContDiffAt ℝ 1
        (fun w : PDE.Evolution.SpaceTime n => FU w i) (x, t) := by
      change ContDiffAt ℝ 1
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i ∘ FU)
        (x, t)
      exact (((PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i).contDiff).contDiffAt.comp (x, t) hFU)
    rw [(hcoord i).fderiv_eq,
      fderiv_const_mul (hcoordCD.differentiableAt (by norm_num)) c]
    simp only [smul_apply, smul_eq_mul]
  change PParabolic.Equation.Internal.spaceTimeSpatialDivergence FV (x, t) =
      c * PParabolic.Equation.Internal.spaceTimeSpatialDivergence FU (x, t)
  simp only [PParabolic.Equation.Internal.spaceTimeSpatialDivergence]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact hderiv i

private theorem heatProfileRaw_residual_smul_nonneg {n : ℕ}
    (hn : 2 ≤ n) {l θ c : ℝ} (hl2 : 2 ≤ l) (hθ : 0 < θ) (hc : 0 ≤ c)
    {z : PDE.Evolution.SpaceTime n} (hz : z ∈ SodaCan.sodaCan n l θ) :
    0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (c • heatProfileRaw hn hθ) z -
      PDE.Parabolic.pLaplacian 2 (c • heatProfileRaw hn hθ) z := by
  have hl : 0 < l := by linarith
  have hb := SodaCan.sodaCan_bounds hl hθ hz
  have htime := integral_heat_timeDerivative_const_smul hn hθ (c := c) hb.1
    (t := z.2) (x := z.1) hb.2.2.2
  have hlap := integral_heat_pLaplacian_const_smul hn hθ (c := c)
    (t := z.2) (x := z.1) hb.1 hb.2.2.2
  have hres := heatProfileRaw_residual_pos hn hl2 hθ hz
  rw [htime, hlap]
  nlinarith [mul_nonneg hc hres.le]

set_option maxHeartbeats 1000000 in
private theorem heatProfileRaw_smul_superparabolic {n : ℕ} (hn : 2 ≤ n)
    {l θ c : ℝ} (hl : 0 < l) (hl2 : 2 ≤ l) (hθ : 0 < θ) (hc : 0 < c) :
    PParabolic.IsSuperparabolic
      PParabolic.Examples.SodaCan.HeatClassification.heatExponent
      (SodaCan.sodaCan n l θ)
      (fun z => (((c • heatProfileRaw (n := n) (by omega) hθ z : ℝ) : EReal))) := by
  let U := SodaCan.sodaCan n l θ
  let f : PDE.Evolution.SpaceTime n → ℝ := c • heatProfileRaw (n := n) (by omega) hθ
  have hgeom := PParabolic.Examples.sodaCan_geometry_all_parameters hn l θ hl hθ
  have hopen : IsOpen U := by simpa [U, SodaCan.sodaCan] using hgeom.1
  have hregular : ∀ z ∈ U, ContDiffAt ℝ 1 f z := by
    intro z hz
    have hb := SodaCan.sodaCan_bounds hl hθ hz
    have hprof := heatProfileRaw_contDiffAt_two (by omega) hθ (z := z)
      hb.1 (by linarith [hb.2.2.2])
    exact (hprof.const_smul c).of_le (by norm_num)
  have hflux : ∀ z ∈ U, ContDiffAt ℝ 1
      (fun w => PParabolic.Equation.pFlux
        PParabolic.Examples.SodaCan.HeatClassification.heatExponent
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f w)) z := by
    intro z hz
    have hb := SodaCan.sodaCan_bounds hl hθ hz
    have hprof := heatProfileRaw_contDiffAt_two (by omega) hθ (z := z)
      hb.1 (by linarith [hb.2.2.2])
    have hgrad := integral_heat_contDiffAt_testSpatialGradient (hprof.const_smul c)
    have hid : (fun w => PParabolic.Equation.pFlux
        PParabolic.Examples.SodaCan.HeatClassification.heatExponent
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f w)) =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f := by
      funext w
      exact PParabolic.Examples.SodaCan.HeatClassification.heatFlux_identity _
    rw [hid]
    exact hgrad
  have hsign : ∀ᵐ z ∂volume.restrict U,
      0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z -
        ∑ i : Fin n,
          fderiv ℝ (fun x : PParabolic.Space n =>
            PParabolic.Equation.pFlux
              PParabolic.Examples.SodaCan.HeatClassification.heatExponent
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (x, z.2)) i)
            z.1 (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    apply (ae_restrict_iff' hopen.measurableSet).2
    filter_upwards with z
    intro hz
    have hdiv := integral_heat_spaceTimeSpatialDivergence_eq_slice_local (hflux z hz)
    rw [PParabolic.Equation.spatialDivergence] at hdiv
    rw [← hdiv]
    exact heatProfileRaw_residual_smul_nonneg (by omega) hl2 hθ hc.le hz
  have hweakWith := PParabolic.Equation.smooth_to_weak_supersolution
    PParabolic.Examples.SodaCan.HeatClassification.heatExponent
    U hopen f hregular hflux hsign
  have hweak : PParabolic.IsWeakSupersolution
      PParabolic.Examples.SodaCan.HeatClassification.heatExponent U f :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      PParabolic.Examples.SodaCan.HeatClassification.heatExponent U hopen f).mpr
      ⟨PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f, hweakWith⟩
  have hcont : ContinuousOn f U := by
    intro z hz
    exact (hregular z hz).continuousAt.continuousWithinAt
  change PParabolic.IsSuperparabolic
    PParabolic.Examples.SodaCan.HeatClassification.heatExponent U
    (fun z => ((f z : ℝ) : EReal))
  exact PParabolic.Boundary.Internal.Comparison.continuous_weak_supersolution_is_superparabolic
    hn PParabolic.Examples.SodaCan.HeatClassification.heatExponent U hopen f hcont hweak

private theorem heatProfileRaw_bounds_on_cusp {n : ℕ} (hn : 2 ≤ n)
    {l θ : ℝ} (hl2 : 2 ≤ l) (hθ : 0 < θ) {z : PDE.Evolution.SpaceTime n}
    (hz : z ∈ SodaCan.sodaCan n l θ) :
    PDE.Evolution.spatialLength z.1 ^ alpha n hn hθ / 2 ≤ heatProfileRaw hn hθ z ∧
      heatProfileRaw hn hθ z ≤ PDE.Evolution.spatialLength z.1 ^ alpha n hn hθ := by
  have hl : 0 < l := by linarith
  have hb := SodaCan.sodaCan_bounds hl hθ hz
  let r := PDE.Evolution.spatialLength z.1
  let y := (-z.2) / r ^ 2
  have hr : 0 < r := by simpa [r] using hb.1
  have hrle1 : r ≤ 1 := by simpa [r] using hb.2.1.le
  have ht : z.2 < 0 := by linarith [hb.2.2.2]
  have hrpowReal : r ^ l ≤ r ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hr hrle1 hl2
  have hrpow2 : r ^ (2 : ℝ) = r ^ 2 := by
    rw [show (2 : ℝ) = (↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrpow : r ^ l ≤ r ^ 2 := by rw [← hrpow2]; exact hrpowReal
  have hy : 0 < y := div_pos (neg_pos.mpr ht) (sq_pos_of_pos hr)
  have hyθ : y ≤ θ := by
    have htime := hz.2.1
    have htime' : -z.2 < θ * r ^ 2 := by
      dsimp [r] at htime ⊢
      exact lt_of_lt_of_le htime (mul_le_mul_of_nonneg_left hrpow hθ.le)
    change (-z.2) / r ^ 2 ≤ θ
    rw [div_le_iff₀ (sq_pos_of_pos hr)]
    exact htime'.le
  let yc : NonnegativeReal := ⟨y, hy.le⟩
  have hF := F_bounds n hn hθ yc (by simpa [yc] using hyθ)
  have hFeq : F n hn hθ yc =
      F n hn hθ (carrierPoint y) := by
    congr 1
    apply Subtype.ext
    simp [yc, carrierPoint, max_eq_right hy.le]
  have hraw : heatProfileRaw hn hθ z = r ^ alpha n hn hθ * F n hn hθ yc := by
    change r ^ alpha n hn hθ * F n hn hθ
        (⟨max 0 ((-z.2) / r ^ 2), le_max_left _ _⟩ : NonnegativeReal) = _
    rw [show (⟨max 0 ((-z.2) / r ^ 2), le_max_left _ _⟩ : NonnegativeReal) =
        carrierPoint y by rfl, hFeq]
  change r ^ alpha n hn hθ / 2 ≤ heatProfileRaw hn hθ z ∧
    heatProfileRaw hn hθ z ≤ r ^ alpha n hn hθ
  constructor
  · rw [hraw]
    calc
      r ^ alpha n hn hθ / 2 = r ^ alpha n hn hθ * (1 / 2) := by ring
      _ ≤ r ^ alpha n hn hθ * F n hn hθ yc :=
        mul_le_mul_of_nonneg_left hF.1 (Real.rpow_nonneg hr.le _)
  · rw [hraw]
    calc
      r ^ alpha n hn hθ * F n hn hθ yc ≤ r ^ alpha n hn hθ * 1 :=
        mul_le_mul_of_nonneg_left hF.2 (Real.rpow_nonneg hr.le _)
      _ = r ^ alpha n hn hθ := by ring

private theorem heatProfileRaw_tendsto_zero {n : ℕ} (hn : 2 ≤ n)
    {l θ : ℝ} (hl2 : 2 ≤ l) (hθ : 0 < θ) :
    Tendsto (heatProfileRaw hn hθ)
      (𝓝[SodaCan.sodaCan n l θ] (0 : PDE.Evolution.SpaceTime n)) (𝓝 0) := by
  let U := SodaCan.sodaCan n l θ
  let radius : PDE.Evolution.SpaceTime n → ℝ := fun z =>
    PDE.Evolution.spatialLength z.1
  have ha := alpha_pos n hn hθ
  have hrad : ContinuousAt radius (0 : PDE.Evolution.SpaceTime n) := by
    exact (PParabolic.Analysis.continuous_spatialLength.comp continuous_fst).continuousAt
  have hrad0 : radius (0 : PDE.Evolution.SpaceTime n) = 0 := by
    simp [radius, PParabolic.Analysis.spatialLength_eq_norm]
  have hradLimit : Tendsto radius (𝓝[U] 0) (𝓝 0) := by
    have h := hrad.tendsto.mono_left (nhdsWithin_le_nhds (s := U))
    simpa [hrad0] using h
  have hpow : Tendsto (fun z => radius z ^ alpha n hn hθ) (𝓝[U] 0) (𝓝 0) := by
    have hp := (Real.continuousAt_rpow_const 0 (alpha n hn hθ) (Or.inr ha.le)).tendsto
    have hp' : Tendsto (fun r : ℝ => r ^ alpha n hn hθ) (𝓝 0) (𝓝 0) := by
      simpa only [Real.zero_rpow ha.ne'] using hp
    exact hp'.comp hradLimit
  apply squeeze_zero' _ _ hpow
  · filter_upwards [eventually_mem_nhdsWithin] with z hz
    have hb := heatProfileRaw_bounds_on_cusp hn hl2 hθ hz
    exact (div_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (by norm_num)).trans hb.1
  · filter_upwards [eventually_mem_nhdsWithin] with z hz
    exact (heatProfileRaw_bounds_on_cusp hn hl2 hθ hz).2

private theorem heatProfileRaw_lower_near_boundary {n : ℕ} (hn : 2 ≤ n)
    {l θ : ℝ} (hl2 : 2 ≤ l) (hθ : 0 < θ) (k : ℕ) (hk : 1 ≤ k)
    {η : PDE.Evolution.SpaceTime n}
    (hdist : 1 / (k : ℝ) ≤ Real.sqrt
      (PParabolic.spatialLength η.1 ^ 2 + η.2 ^ 2)) :
    ∀ᶠ z in 𝓝[SodaCan.sodaCan n l θ] η,
      ((1 / (2 * (k : ℝ)) / (1 + θ)) ^ alpha n hn hθ / 2) ≤
        heatProfileRaw hn hθ z := by
  have hl : 0 < l := by linarith
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hdistHalf : 1 / (2 * (k : ℝ)) <
      Real.sqrt (PParabolic.spatialLength η.1 ^ 2 + η.2 ^ 2) := by
    have hhalf : 1 / (2 * (k : ℝ)) < 1 / (k : ℝ) := by
      field_simp [hk0]
      nlinarith
    exact hhalf.trans_le hdist
  let dist : PDE.Evolution.SpaceTime n → ℝ := fun z =>
    Real.sqrt (PParabolic.spatialLength z.1 ^ 2 + z.2 ^ 2)
  have hdistCont : Continuous dist := by
    exact Real.continuous_sqrt.comp
      ((PParabolic.Analysis.continuous_spatialLength.comp continuous_fst).pow 2 |>.add
        (continuous_snd.pow 2))
  have hnear : ∀ᶠ z in 𝓝[SodaCan.sodaCan n l θ] η,
      1 / (2 * (k : ℝ)) < dist z :=
    (hdistCont.continuousAt.eventually (Ioi_mem_nhds hdistHalf)).filter_mono
      nhdsWithin_le_nhds
  have hδ : 0 < (1 / (2 * (k : ℝ))) / (1 + θ) := by positivity
  filter_upwards [hnear, eventually_mem_nhdsWithin] with z hdistz hz
  have hb := SodaCan.sodaCan_bounds hl hθ hz
  let r := PParabolic.spatialLength z.1
  have hr : 0 < r := by simpa [r] using hb.1
  have hrle1 : r ≤ 1 := by simpa [r] using hb.2.1.le
  have ht : z.2 < 0 := by linarith [hb.2.2.2]
  have hpowReal : r ^ l ≤ r ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hr hrle1 hl2
  have hpow2 : r ^ (2 : ℝ) = r ^ 2 := by
    rw [show (2 : ℝ) = (↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpow : r ^ l ≤ r ^ 2 := by rw [← hpow2]; exact hpowReal
  have htime : -z.2 < θ * r := by
    have hlow := hz.2.1
    have hpow' : r ^ l ≤ r := by
      calc r ^ l ≤ r ^ 2 := hpow
      _ = r * r := by ring
      _ ≤ r := by nlinarith [hrle1]
    have h := lt_of_lt_of_le hlow (mul_le_mul_of_nonneg_left hpow' hθ.le)
    simpa [r] using h
  have hdistle : dist z ≤ r + |z.2| := by
    dsimp [dist]
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [sq_abs z.2, mul_nonneg hr.le (abs_nonneg z.2)]
  have habs : |z.2| = -z.2 := abs_of_neg ht
  have hratio : (1 / (2 * (k : ℝ))) / (1 + θ) < r := by
    have h := hdistz.trans_le hdistle
    rw [habs] at h
    have hsumr : r + (-z.2) < (1 + θ) * r := by linarith [htime]
    have hdistR : 1 / (2 * (k : ℝ)) < (1 + θ) * r := h.trans hsumr
    have hdistR' : 1 / (2 * (k : ℝ)) < r * (1 + θ) := by
      simpa [mul_comm] using hdistR
    exact (div_lt_iff₀ (by positivity : 0 < 1 + θ)).2 hdistR'
  have hpowLower :
      ((1 / (2 * (k : ℝ)) / (1 + θ)) : ℝ) ^ alpha n hn hθ ≤
        r ^ alpha n hn hθ :=
    Real.rpow_le_rpow (by positivity) hratio.le (alpha_pos n hn hθ).le
  have hprofile := heatProfileRaw_bounds_on_cusp hn hl2 hθ hz
  calc
    (1 / (2 * (k : ℝ)) / (1 + θ)) ^ alpha n hn hθ / 2 ≤
        r ^ alpha n hn hθ / 2 :=
      div_le_div_of_nonneg_right hpowLower (by norm_num)
    _ ≤ heatProfileRaw hn hθ z := hprofile.1

private theorem integral_heat_barrierFamily {n : ℕ} (hn : 2 ≤ n)
    {l θ : ℝ} (hl2 : 2 ≤ l) (hθ : 0 < θ) :
    ∃ w : ℕ → PDE.Evolution.SpaceTime n → EReal,
      PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily
        PParabolic.Examples.SodaCan.HeatClassification.heatExponent
        (SodaCan.sodaCan n l θ) 0 w := by
  let U := SodaCan.sodaCan n l θ
  let w : ℕ → PDE.Evolution.SpaceTime n → EReal := fun j z =>
    (((((j : ℝ) + 1) • heatProfileRaw hn hθ z : ℝ) : EReal))
  have hl : 0 < l := by linarith
  have hfamily : ∀ j,
      (∀ z ∈ U, 0 < w j z) ∧
      PParabolic.IsSuperparabolic
        PParabolic.Examples.SodaCan.HeatClassification.heatExponent U (w j) ∧
      Tendsto (w j) (𝓝[U] (0 : PDE.Evolution.SpaceTime n)) (𝓝 0) := by
    intro j
    let c : ℝ := (j : ℝ) + 1
    have hc : 0 < c := by dsimp [c]; positivity
    have hpos : ∀ z ∈ U, 0 < w j z := by
      intro z hz
      have hbounds := heatProfileRaw_bounds_on_cusp hn hl2 hθ hz
      have hr := (SodaCan.sodaCan_bounds hl hθ hz).1
      have hrad : 0 < PDE.Evolution.spatialLength z.1 ^ alpha n hn hθ :=
        Real.rpow_pos_of_pos hr (alpha n hn hθ)
      have hraw : 0 < heatProfileRaw hn hθ z :=
        lt_of_lt_of_le (div_pos hrad (by norm_num)) hbounds.1
      change 0 < (((c * heatProfileRaw hn hθ z : ℝ) : EReal))
      exact EReal.coe_pos.mpr (mul_pos hc hraw)
    have hsuper : PParabolic.IsSuperparabolic
        PParabolic.Examples.SodaCan.HeatClassification.heatExponent U (w j) := by
      change PParabolic.IsSuperparabolic
        PParabolic.Examples.SodaCan.HeatClassification.heatExponent U
        (fun z => (((c • heatProfileRaw hn hθ z : ℝ) : EReal)))
      exact heatProfileRaw_smul_superparabolic hn hl hl2 hθ hc
    have hrawLimit := heatProfileRaw_tendsto_zero hn hl2 hθ
    have hrealLimit : Tendsto (fun z => c * heatProfileRaw hn hθ z)
        (𝓝[U] (0 : PDE.Evolution.SpaceTime n)) (𝓝 0) := by
      simpa [c, smul_eq_mul] using hrawLimit.const_mul c
    have hlimit : Tendsto (w j) (𝓝[U] (0 : PDE.Evolution.SpaceTime n)) (𝓝 0) := by
      change Tendsto (fun z => (((c * heatProfileRaw hn hθ z : ℝ) : EReal)) )
        (𝓝[U] (0 : PDE.Evolution.SpaceTime n)) (𝓝 0)
      exact continuous_coe_real_ereal.continuousAt.tendsto.comp hrealLimit
    refine ⟨hpos, hsuper, hlimit⟩
  have hlevels : ∀ k : ℕ, 1 ≤ k → ∃ j : ℕ, ∀ η ∈ frontier U,
      1 / (k : ℝ) ≤ Real.sqrt
        (PParabolic.spatialLength (η.1 - (0 : PParabolic.Space n)) ^ 2 +
          (η.2 - (0 : ℝ)) ^ 2) →
      (k : EReal) ≤ Filter.liminf (w j) (𝓝[U] η) := by
    intro k hk
    let B : ℝ := (1 / (2 * (k : ℝ)) / (1 + θ)) ^ alpha n hn hθ / 2
    have hB : 0 < B := by
      dsimp [B]
      exact div_pos (Real.rpow_pos_of_pos (by positivity) _) (by norm_num)
    obtain ⟨j, hj⟩ := exists_nat_gt ((k : ℝ) / B)
    have hlarge : (k : ℝ) < ((j : ℝ) + 1) * B := by
      have hkj : (k : ℝ) < (j : ℝ) * B :=
        (div_lt_iff₀ hB).mp hj
      nlinarith
    refine ⟨j, ?_⟩
    intro η hη hdist
    have hnear := heatProfileRaw_lower_near_boundary hn hl2 hθ k hk
      (by simpa using hdist)
    have hbound : ∀ᶠ z in 𝓝[U] η, (k : EReal) ≤ w j z := by
      filter_upwards [hnear] with z hz
      change (k : EReal) ≤ ((((j : ℝ) + 1) • heatProfileRaw hn hθ z : ℝ) : EReal)
      apply EReal.coe_le_coe_iff.mpr
      have hbase : B ≤ heatProfileRaw hn hθ z := by
        simpa [B] using hz
      have hscaled : ((j : ℝ) + 1) * B ≤
          ((j : ℝ) + 1) * heatProfileRaw hn hθ z :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
      have hreal : (k : ℝ) ≤ ((j : ℝ) + 1) * heatProfileRaw hn hθ z :=
        hlarge.le.trans hscaled
      simpa [smul_eq_mul] using hreal
    exact le_liminf_of_le (h := hbound)
  exact ⟨w, hfamily, hlevels⟩

/-- BB26 Proposition 1.5, higher-dimensional heat regularity: for `n ≥ 3`
and `l ≥ 2`, the positive integral heat profile gives a barrier family at
every positive height. -/
theorem heat_origin_regular_higher {n : ℕ} (hn : 3 ≤ n) {l θ : ℝ}
    (hl2 : 2 ≤ l) (hθ : 0 < θ) :
    PParabolic.IsRegularBoundaryPoint
      PParabolic.Examples.SodaCan.HeatClassification.heatExponent
      (PParabolic.Examples.cuspDomain (n := n) l θ)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        (show 2 ≤ n by omega) l θ (by linarith) hθ).2.2.2.2⟩ := by
  have hn2 : 2 ≤ n := by omega
  have hl : 0 < l := by linarith
  let U := PParabolic.Examples.cuspDomain (n := n) l θ
  have hgeometry := PParabolic.Examples.sodaCan_geometry_all_parameters hn2 l θ hl hθ
  have hfront : (0 : PDE.Evolution.SpaceTime n) ∈ frontier U := by
    simpa [U, SodaCan.sodaCan] using hgeometry.2.2.2.2
  obtain ⟨w, hw⟩ := integral_heat_barrierFamily hn2 hl2 hθ
  have hlegacy := PParabolic.Boundary.Regular.SodaCan.barrierFamily_implies_regular_all
    hn2 PParabolic.Examples.SodaCan.HeatClassification.heatExponent U
    hgeometry.2.2.1 hgeometry.1 hgeometry.2.1 0 hfront w hw
  exact (PParabolic.Perron.SodaCan.sourceRegularity_iff_public
    hn2 PParabolic.Examples.SodaCan.HeatClassification.heatExponent U ⟨0, hfront⟩).mp
      hlegacy

/-- The integral heat profile barrier family is valid already in dimension two. -/
theorem heat_origin_regular_integral_any {n : ℕ} (hn : 2 ≤ n) {l θ : ℝ}
    (hl2 : 2 ≤ l) (hθ : 0 < θ) :
    PParabolic.IsRegularBoundaryPoint
      PParabolic.Examples.SodaCan.HeatClassification.heatExponent
      (PParabolic.Examples.cuspDomain (n := n) l θ)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn l θ (by linarith) hθ).2.2.2.2⟩ := by
  have hl : 0 < l := by linarith
  let U := PParabolic.Examples.cuspDomain (n := n) l θ
  have hgeometry := PParabolic.Examples.sodaCan_geometry_all_parameters hn l θ hl hθ
  have hfront : (0 : PDE.Evolution.SpaceTime n) ∈ frontier U := by
    simpa [U, SodaCan.sodaCan] using hgeometry.2.2.2.2
  obtain ⟨w, hw⟩ := integral_heat_barrierFamily hn hl2 hθ
  have hlegacy := PParabolic.Boundary.Regular.SodaCan.barrierFamily_implies_regular_all
    hn PParabolic.Examples.SodaCan.HeatClassification.heatExponent U
    hgeometry.2.2.1 hgeometry.1 hgeometry.2.1 0 hfront w hw
  exact (PParabolic.Perron.SodaCan.sourceRegularity_iff_public
    hn PParabolic.Examples.SodaCan.HeatClassification.heatExponent U ⟨0, hfront⟩).mp
      hlegacy

end

end SodaCan.Heat.IntegralProfile


/-! The planar logarithmic profile blocks follow donor commit
`e0a0e55b3934b70929110985784dc407477af8d3` declaration by declaration.

`formal/SodaCan/Heat/Logarithmic.lean` supplies `ell`, `exponent`, `profile`,
`threshold`, `localCusp`, `exponent_eq`, `profile_eq_literal`, `ell_pos`,
`ell_lt_one`, `parameter_bounds`, `threshold_spec`, `localCusp_subset`,
`E_negative_two`, `profile_time_positive`, `profile_laplacian_two`,
`rho_ge_cutoff`, `tail_bound`, `profile_heat_residual_local`, and
`profile_heat_residual`.

`formal/SodaCan/Heat/LogarithmicBoundary.lean` supplies `exponent_bounds`,
`profile_bounds_unit`, `profile_interface_strict`, `profile_origin_limit`,
`level`, `level_eq`, `level_tendsto_atTop`, `familyMember`,
`familyMember_eq_level_of_radius`, `familyMember_positive`,
`familyMember_interface`, `familyMember_origin_limit`, `separationRadius`,
`separationRadius_pos`, `separationRadius_le_spatialLength`,
`exists_uniform_index`, `uniform_index_level_ge`,
`familyMember_eventually_eq_level_of_away`, and
`exists_uniform_family_index`. The first two uniform-index declarations are
adapted in the receiving `exists_uniform_index` helper. The last two
boundary-growth declarations are adapted in the uniform frontier estimate
inside the receiving `logarithmic_heat_barrierFamily`.

`formal/SodaCan/Heat/LogarithmicFamily.lean` supplies
`logarithmic_heat_barrierFamily`; `formal/SodaCan/Heat/LogarithmicWeak.lean`
supplies `profile_isWeakSupersolution`, adapted as the native
`profile_weakSupersolutionWith` proof. The actual cap-and-paste and weak-cover
proofs are re-proved with PParabolic's interfaces. -/
namespace SodaCan.Heat.Logarithmic

open PDE.Evolution PDE.Parabolic
open PParabolic.Examples.SodaCan.CriticalDimension
open scoped Topology ContDiff

abbrev SpaceTime (n : ℕ) := PParabolic.Space n × ℝ

noncomputable abbrev spatialLength {n : ℕ} (x : PParabolic.Space n) :=
  PParabolic.spatialLength x

abbrev sodaCan (n : ℕ) (l θ : ℝ) :=
  PParabolic.Examples.cuspDomain (n := n) l θ

theorem sodaCan_bounds {n : ℕ} {l θ : ℝ}
    (hl : 0 < l) (hθ : 0 < θ)
    {z : PParabolic.Space n × ℝ} (hz : z ∈ sodaCan n l θ) :
    0 < PParabolic.spatialLength z.1 ∧
      PParabolic.spatialLength z.1 < 1 ∧ -θ < z.2 ∧ z.2 < 0 := by
  rcases hz with ⟨htpos, hlow, hhigh⟩
  have hrnonneg : 0 ≤ PParabolic.spatialLength z.1 := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact norm_nonneg _
  have hr : 0 < PParabolic.spatialLength z.1 := by
    by_contra h
    have hz0 : PParabolic.spatialLength z.1 = 0 :=
      le_antisymm (le_of_not_gt h) hrnonneg
    rw [hz0, Real.zero_rpow hl.ne', mul_zero] at hlow
    linarith
  have hrlt : PParabolic.spatialLength z.1 < 1 := by
    by_contra h
    have hone : 1 ≤ PParabolic.spatialLength z.1 := le_of_not_gt h
    have hp : 1 ≤ PParabolic.spatialLength z.1 ^ l := Real.one_le_rpow hone hl.le
    nlinarith [hhigh, hθ]
  have hpow : PParabolic.spatialLength z.1 ^ l < 1 :=
    Real.rpow_lt_one hr.le hrlt hl
  refine ⟨hr, hrlt, ?_, by linarith [htpos]⟩
  have htime : -z.2 < θ := by
    exact hlow.trans (by nlinarith [hhigh, hθ, hpow])
  linarith

noncomputable def timeDerivative (u : SpaceTime 2 → ℝ) (z : SpaceTime 2) : ℝ :=
  PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative u z

noncomputable def pLaplacian (_p : ℝ) (u : SpaceTime 2 → ℝ)
    (z : SpaceTime 2) : ℝ :=
  PParabolic.Equation.Internal.spaceTimeSpatialDivergence
    (fun w => PParabolic.Equation.pFlux
      PParabolic.Examples.SodaCan.HeatClassification.heatExponent
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient u w)) z

/-- The logarithmic exponent used after localizing the original cusp. -/
noncomputable def ell (l : ℝ) : ℝ := l / 2

/-- The small positive power in the dimension-two profile. -/
noncomputable def exponent (l : ℝ) : ℝ := mu 2 (ell l)

/-- The profile is the actual critical-dimension calculus profile. -/
noncomputable def profile (A l : ℝ) (z : SpaceTime 2) : ℝ :=
  PParabolic.Examples.SodaCan.CriticalDimension.profile A (exponent l) (ell l) z

/-- A single real cutoff controls both the height localization and the heat
residual estimate. -/
noncomputable def threshold (l θ : ℝ) : ℝ :=
  max 1 (max (2 * max (Real.log θ) 0 / ell l + 1) (896 / ell l))

/-- The local part of the original cusp cut off at logarithmic radius `j`. -/
noncomputable def localCusp (l θ j : ℝ) : Set (SpaceTime 2) :=
  sodaCan 2 l θ ∩ {z | spatialLength z.1 < Real.exp (-j)}

/-- The dimension-two exponent is exactly the value specified by the packet. -/
theorem exponent_eq (l : ℝ) : exponent l = (ell l / 4) ^ 2 / 14 := by
  dsimp [exponent, mu, y₀]
  norm_num

/-- The exported profile has the requested literal logarithmic formula. -/
theorem profile_eq_literal (A l : ℝ) (z : SpaceTime 2) :
    profile A l z = A * rho (spatialLength z.1) ^ (-exponent l) *
      F (ell l * rho (spatialLength z.1) / L z.2) := by
  rfl

theorem ell_pos {l : ℝ} (_hl : 0 < l) : 0 < ell l := by
  dsimp [ell]
  positivity

theorem ell_lt_one {l : ℝ} (_hl : 0 < l) (hl2 : l < 2) : ell l < 1 := by
  dsimp [ell]
  linarith

/-- At p=2 the chosen calculus parameters have all needed strict bounds. -/
theorem parameter_bounds {l : ℝ} (hl : 0 < l) (hl2 : l < 2) :
    0 < y₀ 2 (ell l) ∧ y₀ 2 (ell l) < 1 ∧
      0 < exponent l ∧ exponent l ≤ 1 := by
  have he := ell_pos hl
  have he1 := ell_lt_one hl hl2
  have hy : 0 < y₀ 2 (ell l) := by
    dsimp [y₀]
    positivity
  have hy1 : y₀ 2 (ell l) < 1 := by
    dsimp [y₀]
    norm_num
    linarith
  have hμ : 0 < exponent l := by
    dsimp [exponent, mu]
    positivity
  have hμ1 : exponent l ≤ 1 := by
    dsimp [exponent, mu, y₀]
    norm_num
    nlinarith
  exact ⟨hy, hy1, hμ, hμ1⟩

/-- The explicit real cutoff satisfies both construction inequalities. -/
theorem threshold_spec {l θ : ℝ} (hl : 0 < l) (_hl2 : l < 2) (hθ : 0 < θ) :
    1 ≤ threshold l θ ∧
      θ * Real.exp (-threshold l θ * ell l) < 1 ∧
      (896 / ell l) * threshold l θ ^ (-3 : ℝ) *
        Real.exp (-threshold l θ) ≤ 1 := by
  have he := ell_pos hl
  have hK : 0 < 896 / ell l := by positivity
  have hJ : 1 ≤ threshold l θ := le_max_left _ _
  have hJlog : 2 * max (Real.log θ) 0 / ell l + 1 ≤ threshold l θ :=
    (le_max_iff).2 (Or.inr (le_max_left _ _))
  have hJK : 896 / ell l ≤ threshold l θ :=
    (le_max_iff).2 (Or.inr (le_max_right _ _))
  have hlogarg : Real.log θ - threshold l θ * ell l < 0 := by
    have hmul := mul_le_mul_of_nonneg_right hJlog he.le
    have hmul' : 2 * max (Real.log θ) 0 + ell l ≤ threshold l θ * ell l := by
      have hmul'' := hmul
      field_simp [he.ne'] at hmul'' ⊢
      nlinarith
    have hmax : Real.log θ ≤ max (Real.log θ) 0 := le_max_left _ _
    nlinarith
  have hexpθ : θ * Real.exp (-threshold l θ * ell l) < 1 := by
    calc
      θ * Real.exp (-threshold l θ * ell l) =
          Real.exp (Real.log θ) * Real.exp (-threshold l θ * ell l) := by
            conv_lhs => arg 1; rw [← Real.exp_log hθ]
      _ = Real.exp (Real.log θ + (-threshold l θ * ell l)) := by rw [← Real.exp_add]
      _ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [hlogarg])
  have hKJ : 896 / ell l ≤ threshold l θ ^ (3 : ℕ) := by
    have hJ0 : 0 ≤ threshold l θ := by linarith
    have hJ2 : threshold l θ ≤ threshold l θ ^ 2 := by nlinarith [sq_nonneg (threshold l θ - 1)]
    calc
      _ ≤ threshold l θ := hJK
      _ ≤ threshold l θ ^ 2 := hJ2
      _ ≤ threshold l θ ^ 3 := by nlinarith [sq_nonneg (threshold l θ)]
  have hdiv : (896 / ell l) / threshold l θ ^ (3 : ℕ) ≤ 1 :=
    (div_le_one (by positivity)).2 hKJ
  have hrpow : threshold l θ ^ (-3 : ℝ) = (threshold l θ ^ (3 : ℕ))⁻¹ := by
    rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num,
      Real.rpow_neg (by linarith : 0 ≤ threshold l θ)]
    norm_num
  have hpow : threshold l θ ^ (-3 : ℝ) =
      1 / threshold l θ ^ (3 : ℕ) := by rw [hrpow]; ring
  have hexpJ : Real.exp (-threshold l θ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨hJ, hexpθ, ?_⟩
  calc
    (896 / ell l) * threshold l θ ^ (-3 : ℝ) * Real.exp (-threshold l θ)
        = ((896 / ell l) / threshold l θ ^ (3 : ℕ)) * Real.exp (-threshold l θ) := by
            rw [hpow]
            ring
    _ ≤ 1 * 1 := mul_le_mul hdiv hexpJ (by positivity) (by positivity)
    _ = 1 := by ring

/-- Every point in the original cusp below the moving radius belongs to the
unit-height cusp with exponent `l/2`. -/
theorem localCusp_subset {l θ j : ℝ} (hl : 0 < l) (hl2 : l < 2)
    (hθ : 0 < θ) (hj : threshold l θ ≤ j) :
    localCusp l θ j ⊆ sodaCan 2 (ell l) 1 := by
  intro z hz
  rcases hz with ⟨hz, hcut⟩
  have hb := sodaCan_bounds hl hθ hz
  have he := ell_pos hl
  have hrpow : spatialLength z.1 ^ ell l < Real.exp (-j * ell l) := by
    calc
      spatialLength z.1 ^ ell l < Real.exp (-j) ^ ell l :=
        Real.rpow_lt_rpow (by linarith [hb.1]) hcut he
      _ = Real.exp (-j * ell l) := by
        calc
          _ = Real.exp (Real.log (Real.exp (-j)) * ell l) :=
            Real.rpow_def_of_pos (Real.exp_pos _) _
          _ = Real.exp (-j * ell l) := by rw [Real.log_exp]
  have hj0 : 0 ≤ j := by
    have := (threshold_spec hl hl2 hθ).1
    linarith
  have hexpmono : Real.exp (-j * ell l) ≤ Real.exp (-threshold l θ * ell l) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hj) he.le])
  have hθr : θ * spatialLength z.1 ^ ell l < 1 := by
    calc
      _ < θ * Real.exp (-j * ell l) := mul_lt_mul_of_pos_left hrpow hθ
      _ ≤ θ * Real.exp (-threshold l θ * ell l) :=
        mul_le_mul_of_nonneg_left hexpmono hθ.le
      _ < 1 := (threshold_spec hl hl2 hθ).2.1
  have hr : 0 < spatialLength z.1 := hb.1
  have hrpowpos : 0 < spatialLength z.1 ^ ell l := Real.rpow_pos_of_pos hr _
  have hlEq : l = ell l + ell l := by dsimp [ell]; ring
  have hexpadd : spatialLength z.1 ^ l =
      spatialLength z.1 ^ ell l * spatialLength z.1 ^ ell l := by
    calc
      _ = spatialLength z.1 ^ (ell l + ell l) :=
        congrArg (fun q : ℝ => spatialLength z.1 ^ q) hlEq
      _ = _ := Real.rpow_add hr _ _
  have hheight : θ * spatialLength z.1 ^ l < spatialLength z.1 ^ ell l := by
    rw [hexpadd]
    calc
      θ * (spatialLength z.1 ^ ell l * spatialLength z.1 ^ ell l) =
          (θ * spatialLength z.1 ^ ell l) * spatialLength z.1 ^ ell l := by ring
      _ < 1 * spatialLength z.1 ^ ell l :=
        mul_lt_mul_of_pos_right hθr hrpowpos
      _ = spatialLength z.1 ^ ell l := by ring
  have htime : 0 < -z.2 := hz.1
  have htimeTop : -z.2 < spatialLength z.1 ^ ell l :=
    lt_trans hz.2.1 hheight
  have hrpow1 : spatialLength z.1 ^ ell l < 1 := by
    have hbase : spatialLength z.1 < 1 := hb.2.1
    exact (Real.rpow_lt_one_iff' (by linarith [hb.1]) he).2 hbase
  have hheight1 : 1 * spatialLength z.1 ^ (ell l) < 1 := by simpa using hrpow1
  exact ⟨htime, by simpa using htimeTop, hheight1⟩

/-- The quadratic coefficient is strictly negative in the large-y region at
the dimension-two parameter choice. -/
theorem E_negative_two {l y : ℝ} (hl : 0 < l) (hl2 : l < 2)
    (hy : y₀ 2 (ell l) ≤ y) (hy1 : y ≤ 1) :
    E (exponent l) y ≤ -(y₀ 2 (ell l)) ^ 2 / 4 := by
  have hp := parameter_bounds hl hl2
  have hy0 : 0 < y₀ 2 (ell l) := hp.1
  have hμpos : 0 < exponent l := hp.2.2.1
  have hy0le : y₀ 2 (ell l) ≤ y := hy
  have hypos : 0 < y := hy0.trans_le hy
  obtain ⟨_, hF, _, hG⟩ := polynomial_bounds hypos.le hy1
  have hcoeff : 0 ≤ exponent l * (exponent l + 1) := by positivity
  have hfirst : exponent l * (exponent l + 1) * F y ≤ 2 * exponent l := by
    calc
      exponent l * (exponent l + 1) * F y ≤
          exponent l * (exponent l + 1) * 1 :=
        mul_le_mul_of_nonneg_left hF hcoeff
      _ ≤ 2 * exponent l := by nlinarith [hμpos, hp.2.2.2]
  have hsecond : 2 * exponent l * y * G y ≤ 3 / 2 * exponent l := by
    calc
      2 * exponent l * y * G y ≤ 2 * exponent l * 1 * (3 / 4) := by
        gcongr
      _ = 3 / 2 * exponent l := by ring
  have hsq : (y₀ 2 (ell l)) ^ 2 ≤ y ^ 2 := by
    nlinarith [sq_nonneg (y - y₀ 2 (ell l))]
  have hmu : 14 * exponent l = (y₀ 2 (ell l)) ^ 2 := by
    dsimp [exponent, mu]
    ring
  dsimp [E]
  nlinarith

private theorem coordinates {l : ℝ} (hl : 0 < l) {z : SpaceTime 2}
    (hz : z ∈ sodaCan 2 l 1) :
    0 < rho (spatialLength z.1) ∧ 0 < L z.2 ∧
      0 < Y l (rho (spatialLength z.1)) z.2 ∧
      Y l (rho (spatialLength z.1)) z.2 < 1 := by
  rcases hz with ⟨htpos, htime_lt, hrpow_lt⟩
  have hr := (sodaCan_bounds hl zero_lt_one ⟨htpos, htime_lt, hrpow_lt⟩).1
  have hr1 : spatialLength z.1 < 1 := by
    by_contra h
    have hone : 1 ≤ spatialLength z.1 := le_of_not_gt h
    have hpow : 1 ≤ spatialLength z.1 ^ l := Real.one_le_rpow hone hl.le
    linarith
  have hρ : 0 < rho (spatialLength z.1) :=
    neg_pos.mpr (Real.log_neg hr hr1)
  have ht1 : -z.2 < 1 := by
    have hpow : spatialLength z.1 ^ l < 1 := by simpa using hrpow_lt
    linarith
  have hL : 0 < L z.2 := neg_pos.mpr (Real.log_neg htpos ht1)
  have hlog := Real.log_lt_log htpos htime_lt
  rw [one_mul] at hlog
  rw [Real.log_rpow hr] at hlog
  refine ⟨hρ, hL, div_pos (mul_pos hl hρ) hL, (div_lt_one hL).mpr ?_⟩
  dsimp [rho, L]
  linarith

/-- On the localized cusp, the actual time derivative is positive. -/
theorem profile_time_positive {l θ j A : ℝ} (hl : 0 < l) (hl2 : l < 2)
    (hθ : 0 < θ) (hj : threshold l θ ≤ j) (hA : 0 < A)
    {z : SpaceTime 2} (hz : z ∈ localCusp l θ j) :
    0 < timeDerivative (profile A l) z := by
  have hz' := localCusp_subset hl hl2 hθ hj hz
  obtain ⟨hρ, hL, hy, hy1⟩ := coordinates (ell_pos hl) hz'
  have he := ell_pos hl
  have ht : 0 < -z.2 := by
    have ht' := (sodaCan_bounds (ell_pos hl) zero_lt_one hz').2.2.2
    linarith
  have hdeq : timeDerivative (profile A l) z =
      A * rho (spatialLength z.1) ^ (-exponent l) /
        rho (spatialLength z.1) *
          G (Y (ell l) (rho (spatialLength z.1)) z.2) *
          (Y (ell l) (rho (spatialLength z.1)) z.2) ^ 2 /
        (ell l * (-z.2)) := by
    change PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
      (PParabolic.Examples.SodaCan.CriticalDimension.profile
        A (exponent l) (ell l)) z = _
    rw [PParabolic.Examples.SodaCan.CriticalDimension.profile_time_formula
      (A := A) (μ := exponent l) (l := ell l) hA he hz']
  have hGpos : 0 < G (Y (ell l) (rho (spatialLength z.1)) z.2) := by
    have := (polynomial_bounds hy.le hy1.le).2.2.1
    linarith
  rw [hdeq]
  apply div_pos
  · positivity
  · exact mul_pos he ht

set_option maxHeartbeats 1000000 in
private theorem profile_contDiffAt_two {l A : ℝ} {z : SpaceTime 2}
    (hl : 0 < l) (hz : z ∈ sodaCan 2 (ell l) 1) :
    ContDiffAt ℝ 2 (profile A l) z := by
  have hb := sodaCan_bounds (ell_pos hl) zero_lt_one hz
  have hvecne : PParabolic.HilbertVec.ofVec z.1 ≠ 0 := by
    intro h
    have hn := congrArg (fun x : PParabolic.HilbertVec 2 => ‖x‖) h
    rw [norm_zero, ← PParabolic.Analysis.spatialLength_eq_norm] at hn
    exact hb.1.ne' hn
  have hρ : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : SpaceTime 2 => rho (spatialLength w.1)) z := by
    have hv : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun w : SpaceTime 2 => PParabolic.HilbertVec.ofVec w.1) z :=
      ((PParabolic.HilbertVec.ofVecL 2).contDiff.comp contDiff_fst).contDiffAt
    have hlen : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun w : SpaceTime 2 => spatialLength w.1) z := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm] using hv.norm ℝ hvecne
    exact (hlen.log hb.1.ne').neg
  have hL : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : SpaceTime 2 => L w.2) z := by
    have htne : -z.2 ≠ 0 := (show 0 < -z.2 by linarith [hb.2.2.2]).ne'
    exact (contDiffAt_snd.neg.log htne).neg
  have hfull : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : SpaceTime 2 =>
        PParabolic.Examples.SodaCan.CriticalDimension.W A (exponent l)
          (ell l) (rho (spatialLength w.1)) w.2) z := by
    unfold PParabolic.Examples.SodaCan.CriticalDimension.W
      PParabolic.Examples.SodaCan.CriticalDimension.Y
      PParabolic.Examples.SodaCan.CriticalDimension.F
    exact (contDiffAt_const.mul
      (hρ.rpow_const_of_ne (by
        have : 0 < rho (spatialLength z.1) := by
          exact neg_pos.mpr (Real.log_neg hb.1 hb.2.1)
        exact this.ne'))).mul
      ((contDiffAt_const.sub
        (((contDiffAt_const.mul hρ).div hL (by
          have hLpos : 0 < L z.2 := by
            apply neg_pos.mpr
            exact Real.log_neg (by linarith [hb.2.2.2])
              (by linarith [hb.2.2.1])
          exact hLpos.ne')).div_const 4)).sub
        ((((contDiffAt_const.mul hρ).div hL (by
          have hLpos : 0 < L z.2 := by
            apply neg_pos.mpr
            exact Real.log_neg (by linarith [hb.2.2.2])
              (by linarith [hb.2.2.1])
          exact hLpos.ne')).pow 2).div_const 4))
  change ContDiffAt ℝ 2
    (PParabolic.Examples.SodaCan.CriticalDimension.profile A
      (exponent l) (ell l)) z
  exact hfull.of_le (WithTop.coe_le_coe.2 (OrderTop.le_top (2 : ℕ∞)))

private theorem radial_profile_contDiffAt_two {l A t r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (_ht : 0 < -t) (hL : L t ≠ 0) :
    ContDiffAt ℝ 2
      (fun s => PParabolic.Examples.SodaCan.CriticalDimension.W A (exponent l)
        (ell l) (rho s) t) r := by
  have hρ : 0 < rho r := neg_pos.mpr (Real.log_neg hr hr1)
  have hρfun : ContDiffAt ℝ ⊤ (fun s : ℝ => rho s) r :=
    (contDiffAt_id.log hr.ne').neg
  have hLfun : ContDiffAt ℝ ⊤ (fun _ : ℝ => L t) r := contDiffAt_const
  have hfull : ContDiffAt ℝ ⊤
      (fun s => PParabolic.Examples.SodaCan.CriticalDimension.W A (exponent l)
        (ell l) (rho s) t) r := by
    unfold PParabolic.Examples.SodaCan.CriticalDimension.W
      PParabolic.Examples.SodaCan.CriticalDimension.Y
      PParabolic.Examples.SodaCan.CriticalDimension.F
    exact (contDiffAt_const.mul
      (hρfun.rpow_const_of_ne (p := -exponent l) hρ.ne')).mul
      ((contDiffAt_const.sub
        (((contDiffAt_const.mul hρfun).div hLfun hL).div_const 4)).sub
        ((((contDiffAt_const.mul hρfun).div hLfun hL).pow 2).div_const 4))
  exact hfull.of_le (by norm_num)

private theorem testSpatialGradient_profile_eq_radial {l A : ℝ}
    {x : PParabolic.Space 2} {t : ℝ}
    (hl : 0 < l) (hz : (x,t) ∈ sodaCan 2 (ell l) 1) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (profile A l) (x,t) =
      PParabolic.Equation.Internal.radialSliceGradient
        (fun r => PParabolic.Examples.SodaCan.CriticalDimension.W A
          (exponent l) (ell l) (rho r) t) x := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (profile A l) (x,t)
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
    fderiv ℝ (fun y : PParabolic.Space 2 =>
      PParabolic.Examples.SodaCan.CriticalDimension.W A (exponent l)
        (ell l) (rho (spatialLength y)) t) x
      (PParabolic.FunctionSpaces.Internal.basisVec i)
  let e : PParabolic.Space 2 → SpaceTime 2 := fun y => (y,t)
  have he : HasFDerivAt e
      ((ContinuousLinearMap.id ℝ (PParabolic.Space 2)).prod 0) x := by
    simpa [e] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hprof := profile_contDiffAt_two (l := l) (A := A) (z := (x,t))
    hl hz
  have hfd := hprof.differentiableAt (by simp)
  have hfun : (fun y : PParabolic.Space 2 =>
      PParabolic.Examples.SodaCan.CriticalDimension.W A (exponent l)
        (ell l) (rho (spatialLength y)) t) = (profile A l) ∘ e := by
    funext y
    rfl
  rw [hfun, fderiv_comp x hfd he.differentiableAt]
  have hederiv : fderiv ℝ e x =
      (ContinuousLinearMap.id ℝ (PParabolic.Space 2)).prod 0 := by
    simp [e, DifferentiableAt.fderiv_prodMk]
  rw [hederiv]
  rfl

private theorem power_derivative_div (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun q : ℝ => q ^ a) (a * ρ ^ a / ρ) ρ := by
  convert! Real.hasDerivAt_rpow_const (p := a) (Or.inl hρ.ne') using 1
  rw [Real.rpow_sub hρ, Real.rpow_one]
  ring

private theorem W_derivative (A μ l t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun q => PParabolic.Examples.SodaCan.CriticalDimension.W A μ l q t)
      (A * ρ ^ (-μ) / ρ * B μ (Y l ρ t)) ρ := by
  have hy : HasDerivAt (fun q => Y l q t) (l / L t) ρ := by
    simpa only [Y, mul_one, id_eq] using
      ((hasDerivAt_id ρ).const_mul l).div_const (L t)
  have hf : HasDerivAt (fun q => F (Y l q t))
      (-G (Y l ρ t) * (l / L t)) ρ := by
    convert! ((hy.div_const 4).const_sub 1).sub ((hy.pow 2).div_const 4) using 1
    dsimp [G]
    ring
  convert! ((power_derivative_div (-μ) hρ).const_mul A).mul hf using 1
  dsimp [B, Y]
  field_simp
  ring

private theorem W_second_hasDeriv (A μ l t : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hL : L t ≠ 0) :
    HasDerivAt
      (deriv (fun q => PParabolic.Examples.SodaCan.CriticalDimension.W A μ l q t))
      (A * ρ ^ (-μ) / ρ ^ 2 * E μ (Y l ρ t)) ρ := by
  have hy : HasDerivAt (fun q => Y l q t) (l / L t) ρ := by
    simpa only [Y, mul_one, id_eq] using
      ((hasDerivAt_id ρ).const_mul l).div_const (L t)
  have hf : HasDerivAt (fun q => F (Y l q t))
      (-G (Y l ρ t) * (l / L t)) ρ := by
    convert! ((hy.div_const 4).const_sub 1).sub ((hy.pow 2).div_const 4) using 1
    dsimp [G]
    ring
  have hg : HasDerivAt (fun q => G (Y l q t)) ((l / L t) / 2) ρ :=
    (hy.div_const 2).const_add (1 / 4)
  have hb := (hf.const_mul (-μ)).sub (hy.mul hg)
  have hd := (((power_derivative_div (-μ) hρ).const_mul A).div
    (hasDerivAt_id ρ) hρ.ne').mul hb
  have he : deriv
      (fun q => PParabolic.Examples.SodaCan.CriticalDimension.W A μ l q t) =ᶠ[𝓝 ρ]
      (fun q => A * q ^ (-μ) / q * B μ (Y l q t)) := by
    filter_upwards [eventually_gt_nhds hρ] with q hq
    exact (W_derivative A μ l t hq).deriv
  change HasDerivAt (fun q => A * q ^ (-μ) / q * B μ (Y l q t)) _ ρ at hd
  have hbase := hd.congr_of_eventuallyEq he
  have hvalue : deriv
      (deriv (fun q => PParabolic.Examples.SodaCan.CriticalDimension.W A μ l q t)) ρ =
      A * ρ ^ (-μ) / ρ ^ 2 * E μ (Y l ρ t) := by
    rw [he.deriv_eq, hd.deriv]
    dsimp [E, B, Y, F, G]
    field_simp [hL]
    ring
  exact hbase.congr_deriv (hbase.deriv.symm.trans hvalue)

private theorem radial_profile_derivative (A μ l t : ℝ) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) :
    HasDerivAt
      (fun s => PParabolic.Examples.SodaCan.CriticalDimension.W A μ l (rho s) t)
      (-radialQ A μ l (rho r) t / r) r := by
  have hρ : 0 < rho r := neg_pos.mpr (Real.log_neg hr hr1)
  have hρd : HasDerivAt rho (-1 / r) r := by
    convert! ((hasDerivAt_id r).log hr.ne').neg using 1
    dsimp [rho]
    ring
  have h := (W_derivative A μ l t hρ).comp r hρd
  change HasDerivAt
    ((fun q => PParabolic.Examples.SodaCan.CriticalDimension.W A μ l q t) ∘ rho) _ r
  convert! h using 1
  dsimp [radialQ]
  field_simp [hr.ne']

private theorem radial_profile_second (A μ l t : ℝ) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hL : L t ≠ 0) :
    HasDerivAt
      (deriv (fun s => PParabolic.Examples.SodaCan.CriticalDimension.W A μ l (rho s) t))
      ((A * rho r ^ (-μ) / rho r ^ 2 * E μ (Y l (rho r) t) +
          radialQ A μ l (rho r) t) / r ^ 2) r := by
  let ρ := rho r
  let q := radialQ A μ l ρ t
  let w₂ := A * ρ ^ (-μ) / ρ ^ 2 * E μ (Y l ρ t)
  have hρpos : 0 < ρ := neg_pos.mpr (Real.log_neg hr hr1)
  have hρd := (by
    convert! ((hasDerivAt_id r).log hr.ne').neg using 1
    dsimp [rho]
    ring : HasDerivAt rho (-1 / r) r)
  have hQevent : deriv
      (fun s => PParabolic.Examples.SodaCan.CriticalDimension.W A μ l s t) =ᶠ[𝓝 ρ]
      (fun s => radialQ A μ l s t) := by
    filter_upwards [eventually_gt_nhds hρpos] with s hs
    exact (W_derivative A μ l t hs).deriv
  have hQ : HasDerivAt (fun s => radialQ A μ l s t) w₂ ρ := by
    have hbase := W_second_hasDeriv A μ l t hρpos hL
    simpa [w₂, radialQ] using hbase.congr_of_eventuallyEq hQevent.symm
  have hcomp := hQ.comp r hρd
  have hquot := hcomp.div (hasDerivAt_id r) hr.ne'
  have hneg := hquot.const_mul (-1)
  have hevent : deriv
      (fun s => PParabolic.Examples.SodaCan.CriticalDimension.W A μ l (rho s) t) =ᶠ[𝓝 r]
      (fun s => (-1 : ℝ) *
        (((fun v => radialQ A μ l v t) ∘ rho) s / s)) := by
    filter_upwards [eventually_gt_nhds hr, Iio_mem_nhds hr1] with s hs hs1
    rw [(radial_profile_derivative A μ l t hs hs1).deriv]
    dsimp
    ring
  have hderiv := hneg.congr_of_eventuallyEq hevent
  have htarget : deriv
      (deriv (fun s => PParabolic.Examples.SodaCan.CriticalDimension.W A μ l (rho s) t)) r =
      (A * rho r ^ (-μ) / rho r ^ 2 * E μ (Y l (rho r) t) +
          radialQ A μ l (rho r) t) / r ^ 2 := by
    rw [hderiv.deriv]
    dsimp [q, w₂, ρ, radialQ]
    field_simp [hr.ne']
    ring
  exact hderiv.congr_deriv (hderiv.deriv.symm.trans htarget)

private theorem contDiffAt_testSpatialGradient {n : ℕ}
    {f : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (hf : ContDiffAt ℝ 2 f z) :
    ContDiffAt ℝ 1 (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) z := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) z :=
    hf.fderiv_right (m := 1) (by norm_num)
  have hcoords : ContDiffAt ℝ 1
      (fun y : PParabolic.Space n × ℝ => fun i : Fin n =>
        fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) z := by
    apply contDiffAt_pi.mpr
    intro i
    exact hfd.clm_apply contDiffAt_const
  change ContDiffAt ℝ 1
    (PParabolic.HilbertVec.ofVecL n ∘
      fun y : PParabolic.Space n × ℝ => fun i : Fin n =>
        fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) z
  exact ((PParabolic.HilbertVec.ofVecL n).contDiff.contDiffAt.comp z hcoords)

private theorem spaceTimeSpatialDivergence_eq_slice_local {n : ℕ}
    {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {x : PParabolic.Space n} {t : ℝ}
    (hF : ContDiffAt ℝ 1 F (x,t)) :
    PParabolic.Equation.Internal.spaceTimeSpatialDivergence F (x,t) =
      PParabolic.Equation.spatialDivergence (fun y : PParabolic.Space n => F (y,t)) x := by
  have hcomp (i : Fin n) :
      fderiv ℝ (fun y : PParabolic.Space n => F (y,t) i) x
          (PParabolic.FunctionSpaces.Internal.basisVec i) =
        fderiv ℝ (fun z : PParabolic.Space n × ℝ => F z i) (x,t)
          (PParabolic.FunctionSpaces.Internal.basisVec i, 0) := by
    let e : PParabolic.Space n → PParabolic.Space n × ℝ := fun y => (y,t)
    have he : HasFDerivAt e
        ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0) x := by
      simpa [e] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have hFiCD : ContDiffAt ℝ 1
        (fun z : PParabolic.Space n × ℝ => F z i) (x,t) := by
      change ContDiffAt ℝ 1
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i ∘ F)
        (x,t)
      exact (((PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i).contDiff).contDiffAt.comp
        (x,t) hF)
    have hFi := hFiCD.differentiableAt (by norm_num)
    rw [show (fun y : PParabolic.Space n => F (y,t) i) =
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

/-- At p=n=2 the accepted logarithmic p-Laplacian formula reduces to the
ordinary radial Laplacian coefficient. -/
theorem profile_laplacian_two {l A : ℝ} (hl : 0 < l) (_hl2 : l < 2)
    (_hA : 0 < A) {z : SpaceTime 2}
    (hz : z ∈ sodaCan 2 (ell l) 1) :
    pLaplacian 2 (profile A l) z =
      spatialLength z.1 ^ (-2 : ℝ) *
        (A * rho (spatialLength z.1) ^ (-exponent l) /
          rho (spatialLength z.1) ^ 2 *
          E (exponent l) (Y (ell l) (rho (spatialLength z.1)) z.2)) := by
  have hb := sodaCan_bounds (ell_pos hl) zero_lt_one hz
  let r := spatialLength z.1
  let μ := exponent l
  let q := ell l
  let f : ℝ → ℝ := fun s =>
    PParabolic.Examples.SodaCan.CriticalDimension.W A μ q (rho s) z.2
  have ht : 0 < -z.2 := by linarith [hb.2.2.2]
  have hL : L z.2 ≠ 0 := (coordinates (ell_pos hl) hz).2.1.ne'
  have hprof := profile_contDiffAt_two (l := l) (A := A) hl hz
  have hgrad := contDiffAt_testSpatialGradient hprof
  let F : SpaceTime 2 → PParabolic.HilbertVec 2 := fun w =>
    PParabolic.Equation.pFlux
      PParabolic.Examples.SodaCan.HeatClassification.heatExponent
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (profile A l) w)
  have hid : (fun w => PParabolic.Equation.pFlux
      PParabolic.Examples.SodaCan.HeatClassification.heatExponent
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (profile A l) w)) =
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (profile A l) := by
    funext w
    exact PParabolic.Examples.SodaCan.HeatClassification.heatFlux_identity _
  have hF : ContDiffAt ℝ 1 F (z.1,z.2) := by
    change ContDiffAt ℝ 1
      (fun w => PParabolic.Equation.pFlux
        PParabolic.Examples.SodaCan.HeatClassification.heatExponent
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (profile A l) w))
      (z.1,z.2)
    rw [hid]
    simpa [F] using hgrad
  have hjoint := spaceTimeSpatialDivergence_eq_slice_local hF
  have hDopen : IsOpen (sodaCan 2 (ell l) 1) :=
    PParabolic.Examples.sodaCan_geometry_all_parameters
      (show 2 ≤ 2 by omega) (ell l) 1 (ell_pos hl) zero_lt_one |>.1
  have he : ContinuousAt (fun y : PParabolic.Space 2 => (y,z.2)) z.1 := by
    exact continuousAt_id.prodMk continuousAt_const
  have hnearD : ∀ᶠ y : PParabolic.Space 2 in 𝓝 z.1,
      (y,z.2) ∈ sodaCan 2 (ell l) 1 :=
    he.eventually (hDopen.mem_nhds hz)
  have hcoordinate (i : Fin 2) :
      (fun y : PParabolic.Space 2 => F (y,z.2) i) =ᶠ[𝓝 z.1]
        (fun y => PParabolic.Equation.pFlux
          PParabolic.Examples.SodaCan.HeatClassification.heatExponent
          (PParabolic.Equation.Internal.radialSliceGradient f y) i) := by
    filter_upwards [hnearD] with y hyD
    simp only [F]
    rw [testSpatialGradient_profile_eq_radial (l := l) (A := A)
      hl hyD]
  have hslice : PParabolic.Equation.spatialDivergence (fun y => F (y,z.2)) z.1 =
      PParabolic.Equation.spatialDivergence
        (fun y => PParabolic.Equation.pFlux
          PParabolic.Examples.SodaCan.HeatClassification.heatExponent
          (PParabolic.Equation.Internal.radialSliceGradient f y)) z.1 := by
    unfold PParabolic.Equation.spatialDivergence
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun L : PParabolic.Space 2 →L[ℝ] ℝ =>
      L (PParabolic.FunctionSpaces.Internal.basisVec i)) (hcoordinate i).fderiv_eq
  have hfradial := radial_profile_contDiffAt_two (l := l) (A := A)
    (t := z.2) (r := r) hb.1 hb.2.1 ht hL
  have hf1 : ContDiffAt ℝ 1 f r := by
    simpa [f, μ, q] using hfradial.of_le (by norm_num)
  have hsecond := radial_profile_second A μ q z.2 hb.1 hb.2.1 hL
  have hsecond' : HasDerivAt (deriv f) (deriv (deriv f) r) r := by
    convert hsecond using 1
    exact hsecond.deriv
  have hradial := PParabolic.Examples.SodaCan.HeatClassification.heatRadialDivergence
    hf1 hb.1 hsecond'
  have hlap : pLaplacian 2 (profile A l) (z.1,z.2) =
      deriv (deriv f) r + (1 / r) * deriv f r := by
    calc
      _ = PParabolic.Equation.Internal.spaceTimeSpatialDivergence F (z.1,z.2) := by
        unfold pLaplacian
        rfl
      _ = PParabolic.Equation.spatialDivergence (fun y => F (y,z.2)) z.1 := hjoint
      _ = PParabolic.Equation.spatialDivergence
          (fun y => PParabolic.Equation.pFlux
            PParabolic.Examples.SodaCan.HeatClassification.heatExponent
            (PParabolic.Equation.Internal.radialSliceGradient f y)) z.1 := hslice
      _ = deriv (deriv f) r + (1 / r) * deriv f r := by
        have hradial' := hradial
        norm_num at hradial'
        simpa [r] using hradial'
  have hfirstVal : deriv f r = -radialQ A μ q (rho r) z.2 / r := by
    have h := radial_profile_derivative A μ q z.2 hb.1 hb.2.1
    simpa [f, r] using h.deriv
  have hsecondVal : deriv (deriv f) r =
      (A * rho r ^ (-μ) / rho r ^ 2 * E μ (Y q (rho r) z.2) +
        radialQ A μ q (rho r) z.2) / r ^ 2 := by
    simpa [f, r] using hsecond.deriv
  have hrpow : r ^ (-2 : ℝ) = (r ^ (2 : ℕ))⁻¹ := by
    calc
      r ^ (-2 : ℝ) = (r ^ (2 : ℝ))⁻¹ := by
        rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hb.1.le]
      _ = (r ^ (2 : ℕ))⁻¹ := by
        exact congrArg (fun x : ℝ => x⁻¹) (Real.rpow_natCast _ 2)
  rw [hlap, hfirstVal, hsecondVal, hrpow]
  dsimp [r, μ, q]
  field_simp [hb.1.ne']
  ring

/-- A local logarithmic-radius cutoff implies the profile coordinate `rho`
lies beyond that cutoff. -/
theorem rho_ge_cutoff {r j : ℝ} (hr : 0 < r) (hcut : r < Real.exp (-j)) :
    j ≤ rho r := by
  have hlog := (Real.log_lt_iff_lt_exp hr).mpr hcut
  dsimp [rho]
  linarith

/-- The cutoff controls the polynomial-exponential tail at every larger
logarithmic radius. -/
theorem tail_bound {l θ j ρ : ℝ} (hl : 0 < l) (hl2 : l < 2)
    (hθ : 0 < θ) (hj : threshold l θ ≤ j) (hρ : j ≤ ρ) :
    (896 / ell l) * ρ ^ (-3 : ℝ) * Real.exp (-ρ) ≤ 1 := by
  have hJ := (threshold_spec hl hl2 hθ).1
  have hJtail := (threshold_spec hl hl2 hθ).2.2
  have hKnonneg : 0 ≤ 896 / ell l := div_nonneg (by norm_num) (ell_pos hl).le
  have hjpos : 0 < j := by linarith
  have hρpos : 0 < ρ := hjpos.trans_le hρ
  have hjpow : ρ ^ (-3 : ℝ) ≤ j ^ (-3 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hjpos hρ (by norm_num)
  have hjexp : Real.exp (-ρ) ≤ Real.exp (-j) :=
    Real.exp_le_exp.mpr (by linarith)
  have htail : ρ ^ (-3 : ℝ) * Real.exp (-ρ) ≤
      j ^ (-3 : ℝ) * Real.exp (-j) :=
    mul_le_mul hjpow hjexp (by positivity) (by positivity)
  have hJpos : 0 < threshold l θ := by linarith
  have hJpow : j ^ (-3 : ℝ) ≤ threshold l θ ^ (-3 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hJpos hj (by norm_num)
  have hJexp' : Real.exp (-j) ≤ Real.exp (-threshold l θ) :=
    Real.exp_le_exp.mpr (by linarith)
  have htailJ : j ^ (-3 : ℝ) * Real.exp (-j) ≤
      threshold l θ ^ (-3 : ℝ) * Real.exp (-threshold l θ) :=
    mul_le_mul hJpow hJexp' (by positivity) (by positivity)
  have htailcut : (896 / ell l) * j ^ (-3 : ℝ) * Real.exp (-j) ≤ 1 := by
    calc
      (896 / ell l) * j ^ (-3 : ℝ) * Real.exp (-j) =
          (896 / ell l) * (j ^ (-3 : ℝ) * Real.exp (-j)) := by ring
      _ ≤ (896 / ell l) *
          (threshold l θ ^ (-3 : ℝ) * Real.exp (-threshold l θ)) :=
        mul_le_mul_of_nonneg_left htailJ hKnonneg
      _ = (896 / ell l) * threshold l θ ^ (-3 : ℝ) *
          Real.exp (-threshold l θ) := by ring
      _ ≤ 1 := hJtail
  calc
    _ = (896 / ell l) * (ρ ^ (-3 : ℝ) * Real.exp (-ρ)) := by ring
    _ ≤ (896 / ell l) * (j ^ (-3 : ℝ) * Real.exp (-j)) :=
      mul_le_mul_of_nonneg_left htail hKnonneg
    _ ≤ 1 := by simpa [mul_assoc] using htailcut

/-- The direct heat residual is nonnegative on each sufficiently localized
part of the arbitrary-height dimension-two cusp. -/
theorem profile_heat_residual_local {l θ j A : ℝ} (hl : 0 < l) (hl2 : l < 2)
    (hθ : 0 < θ) (hj : threshold l θ ≤ j) (hA : 0 < A)
    {z : SpaceTime 2} (hz : z ∈ localCusp l θ j)
    (hρj : j ≤ rho (spatialLength z.1)) :
    0 ≤ timeDerivative (profile A l) z - pLaplacian 2 (profile A l) z := by
  let r := spatialLength z.1
  let ρ := rho r
  let y := Y (ell l) ρ z.2
  let μ := exponent l
  let s := -z.2
  have hzCan := localCusp_subset hl hl2 hθ hj hz
  have hb := sodaCan_bounds (ell_pos hl) zero_lt_one hzCan
  have hcoord := coordinates (ell_pos hl) hzCan
  have hρ : 0 < ρ := by simpa [ρ, r] using hcoord.1
  have hL : 0 < L z.2 := hcoord.2.1
  have hy : 0 < y := by simpa [y, ρ] using hcoord.2.2.1
  have hy1 : y < 1 := by simpa [y, ρ] using hcoord.2.2.2
  have htpos : 0 < -z.2 := by linarith [hb.2.2.2]
  have hs : 0 < s := by simpa [s] using htpos
  have hr : 0 < r := by simpa [r] using hb.1
  have hr1 : r < 1 := by simpa [r] using hb.2.1
  have hμ := (parameter_bounds hl hl2).2.2.1
  have hμ1 := (parameter_bounds hl hl2).2.2.2
  have he := ell_pos hl
  have htime := profile_time_positive hl hl2 hθ hj hA hz
  have hlap := profile_laplacian_two hl hl2 hA hzCan
  have hq : 0 < A * ρ ^ (-μ) := by positivity
  have hfac : 0 < A * ρ ^ (-μ) / ρ ^ 2 := by positivity
  have hlap' : pLaplacian 2 (profile A l) z =
      r ^ (-2 : ℝ) * (A * ρ ^ (-μ) / ρ ^ 2 * E μ y) := by
    simpa [r, ρ, y, μ] using hlap
  have hy0 : 0 < y₀ 2 (ell l) := (parameter_bounds hl hl2).1
  by_cases hylarge : y₀ 2 (ell l) ≤ y
  · have hE := E_negative_two hl hl2 (by simpa [y] using hylarge) (by linarith)
    have hE' : E μ y ≤ 0 := by
      have hnonpos : -(y₀ 2 (ell l)) ^ 2 / 4 ≤ 0 := by nlinarith
      simpa [μ, y, ρ] using hE.trans hnonpos
    have hlapNonpos : pLaplacian 2 (profile A l) z ≤ 0 := by
      rw [hlap']
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos hfac.le hE')
    linarith
  · have hysmall : y < y₀ 2 (ell l) := lt_of_not_ge hylarge
    have hEbound := E_bound hμ hμ1 hy.le hy1.le
    have hG : 1 / 4 ≤ G y := (polynomial_bounds hy.le hy1.le).2.2.1
    by_cases hEnonpos : E μ y ≤ 0
    · have hlapNonpos : pLaplacian 2 (profile A l) z ≤ 0 := by
        rw [hlap']
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonneg_of_nonpos hfac.le hEnonpos)
      linarith
    · have hEpos : 0 < E μ y := lt_of_not_ge hEnonpos
      have htimeEq : timeDerivative (profile A l) z =
          A * ρ ^ (-μ) / ρ * G y * y ^ 2 / (ell l * s) := by
        change PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (PParabolic.Examples.SodaCan.CriticalDimension.profile A μ (ell l)) z = _
        rw [PParabolic.Examples.SodaCan.CriticalDimension.profile_time_formula
          (A := A) (μ := μ) (l := ell l) hA he hzCan]
      have hratioEq :
          pLaplacian 2 (profile A l) z / timeDerivative (profile A l) z =
            (ell l * s * r ^ (-2 : ℝ) / ρ / y ^ 2) * (E μ y / G y) := by
        rw [hlap', htimeEq]
        dsimp [s]
        field_simp [ne_of_gt hq, ne_of_gt hρ, ne_of_gt he,
          ne_of_gt hy, ne_of_gt (show 0 < G y by linarith)]
      have hEG : E μ y / G y ≤ 14 * μ := by
        apply (div_le_iff₀ (by linarith : 0 < G y)).2
        nlinarith [hEbound, hG]
      have hpref : 0 ≤ ell l * s * r ^ (-2 : ℝ) / ρ / y ^ 2 := by positivity
      have hratio :
          pLaplacian 2 (profile A l) z / timeDerivative (profile A l) z ≤
            (14 * ell l * μ / ρ) * ((s * r ^ (-2 : ℝ)) / y ^ 2) := by
        rw [hratioEq]
        calc
          (ell l * s * r ^ (-2 : ℝ) / ρ / y ^ 2) * (E μ y / G y) ≤
              (ell l * s * r ^ (-2 : ℝ) / ρ / y ^ 2) * (14 * μ) :=
            mul_le_mul_of_nonneg_left hEG hpref
          _ = (14 * ell l * μ / ρ) * ((s * r ^ (-2 : ℝ)) / y ^ 2) := by ring
      have hLne : L z.2 ≠ 0 := hL.ne'
      have htimeRadius := time_radius_identity (ell_pos hl) hr hr1 hs hLne (p := (2 : ℝ))
      have htr : s * r ^ (-2 : ℝ) = Real.exp (-ρ * (ell l / y - 2)) := by
        simpa [s, r, ρ, y] using htimeRadius
      have hexp := exponential_bound (by norm_num : 0 < (2 : ℝ)) (ell_pos hl)
        hρ hy (by simpa [y, ρ] using hysmall)
      have hsmall :
          ((s * r ^ (-2 : ℝ)) / y ^ 2) ≤
            64 / ((ell l) ^ 2 * ρ ^ 2) * Real.exp (-ρ) := by
        rw [htr]
        have harg : (-(2 : ℝ)) * ρ / 2 = -ρ := by ring
        simpa only [harg] using hexp
      have hfactor : 0 ≤ 14 * ell l * μ / ρ := by positivity
      have hratio' :
          pLaplacian 2 (profile A l) z / timeDerivative (profile A l) z ≤
            (896 / ell l) * ρ ^ (-3 : ℝ) * Real.exp (-ρ) := by
        calc
          pLaplacian 2 (profile A l) z / timeDerivative (profile A l) z ≤
              (14 * ell l * μ / ρ) * ((s * r ^ (-2 : ℝ)) / y ^ 2) := hratio
          _ ≤ (14 * ell l * μ / ρ) *
              (64 / (ell l ^ 2 * ρ ^ 2) * Real.exp (-ρ)) :=
            mul_le_mul_of_nonneg_left hsmall hfactor
          _ ≤ (896 / ell l) * ρ ^ (-3 : ℝ) * Real.exp (-ρ) := by
            have hμle : μ ≤ 1 := hμ1
            have hρpow : ρ ^ (-3 : ℝ) = (ρ ^ 3)⁻¹ := by
              rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num,
                Real.rpow_neg (by positivity : 0 ≤ ρ)]
              norm_num
            rw [hρpow]
            field_simp [ne_of_gt he, ne_of_gt hρ]
            nlinarith
      have htail := tail_bound hl hl2 hθ hj (by simpa [ρ] using hρj)
      have hratio1 :
          pLaplacian 2 (profile A l) z / timeDerivative (profile A l) z ≤ 1 :=
        hratio'.trans htail
      have hlapLe : pLaplacian 2 (profile A l) z ≤ timeDerivative (profile A l) z :=
        (div_le_one htime).mp hratio1
      linarith

/-- Since the moving local cusp already imposes `r < exp(-j)`, the heat
residual conclusion needs no separate logarithmic-radius premise. -/
theorem profile_heat_residual {l θ j A : ℝ} (hl : 0 < l) (hl2 : l < 2)
    (hθ : 0 < θ) (hj : threshold l θ ≤ j) (hA : 0 < A)
    {z : SpaceTime 2} (hz : z ∈ localCusp l θ j) :
    0 ≤ timeDerivative (profile A l) z - pLaplacian 2 (profile A l) z := by
  have hr := (sodaCan_bounds hl hθ hz.1).1
  exact profile_heat_residual_local hl hl2 hθ hj hA hz
    (rho_ge_cutoff hr hz.2)

private theorem profile_weakSupersolutionWith {l θ j A : ℝ}
    (hl : 0 < l) (hl2 : l < 2) (hθ : 0 < θ)
    (hj : threshold l θ ≤ j) (hA : 0 < A) :
    PParabolic.IsWeakSupersolutionWith
      PParabolic.Examples.SodaCan.HeatClassification.heatExponent
      (localCusp l θ j) (profile A l)
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (profile A l)) := by
  let U := localCusp l θ j
  let f := profile A l
  have hUopen : IsOpen U := by
    dsimp [U, localCusp]
    exact (PParabolic.Examples.sodaCan_geometry_all_parameters
      (show 2 ≤ 2 by omega) l θ hl hθ).1 |>.inter
        (isOpen_lt (PParabolic.Analysis.continuous_spatialLength.comp continuous_fst)
          continuous_const)
  have hregular : ∀ y ∈ U, ContDiffAt ℝ 1 f y := by
    intro y hy
    exact (profile_contDiffAt_two hl (localCusp_subset hl hl2 hθ hj hy)).of_le
      (by norm_num)
  have hflux : ∀ y ∈ U, ContDiffAt ℝ 1
      (fun z => PParabolic.Equation.pFlux
        PParabolic.Examples.SodaCan.HeatClassification.heatExponent
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z)) y := by
    intro y hy
    have hprof : ContDiffAt ℝ 2 f y :=
      profile_contDiffAt_two hl (localCusp_subset hl hl2 hθ hj hy)
    have hgrad := contDiffAt_testSpatialGradient hprof
    have hid : PParabolic.Equation.pFlux
        PParabolic.Examples.SodaCan.HeatClassification.heatExponent =
          (fun ξ : PParabolic.HilbertVec 2 => ξ) := by
      funext ξ
      exact PParabolic.Examples.SodaCan.HeatClassification.heatFlux_identity ξ
    change ContDiffAt ℝ 1
      ((PParabolic.Equation.pFlux
        PParabolic.Examples.SodaCan.HeatClassification.heatExponent) ∘
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) y
    rw [hid]
    exact hgrad
  have hsign : ∀ᵐ y ∂volume.restrict U,
      0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f y -
        ∑ i : Fin 2,
          fderiv ℝ (fun x : PParabolic.Space 2 =>
            PParabolic.Equation.pFlux
              PParabolic.Examples.SodaCan.HeatClassification.heatExponent
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (x,y.2)) i)
            y.1 (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    apply (ae_restrict_iff' hUopen.measurableSet).2
    filter_upwards with y hy
    have hprof := profile_heat_residual hl hl2 hθ hj hA hy
    have hF : ContDiffAt ℝ 1
        (fun w : SpaceTime 2 => PParabolic.Equation.pFlux
          PParabolic.Examples.SodaCan.HeatClassification.heatExponent
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f w)) y :=
      hflux y hy
    have hdiv := spaceTimeSpatialDivergence_eq_slice_local hF
    unfold timeDerivative pLaplacian at hprof
    rw [hdiv] at hprof
    simpa [PParabolic.Equation.spatialDivergence, f] using hprof
  exact PParabolic.Equation.smooth_to_weak_supersolution
    PParabolic.Examples.SodaCan.HeatClassification.heatExponent U hUopen f
    hregular hflux hsign

private theorem profile_superparabolic {l θ j A : ℝ}
    (hl : 0 < l) (hl2 : l < 2) (hθ : 0 < θ)
    (hj : threshold l θ ≤ j) (hA : 0 < A) :
    PParabolic.IsSuperparabolic
      PParabolic.Examples.SodaCan.HeatClassification.heatExponent
      (localCusp l θ j) (fun z => (profile A l z : EReal)) := by
  let U := localCusp l θ j
  let f := profile A l
  have hUopen : IsOpen U := by
    dsimp [U, localCusp]
    exact (PParabolic.Examples.sodaCan_geometry_all_parameters
      (show 2 ≤ 2 by omega) l θ hl hθ).1 |>.inter
        (isOpen_lt (PParabolic.Analysis.continuous_spatialLength.comp continuous_fst)
          continuous_const)
  have hcontinuous : ContinuousOn f U := by
    intro z hz
    exact (profile_contDiffAt_two hl (localCusp_subset hl hl2 hθ hj hz)).continuousAt.continuousWithinAt
  have hweak : PParabolic.IsWeakSupersolution
      PParabolic.Examples.SodaCan.HeatClassification.heatExponent U f := by
    exact (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      PParabolic.Examples.SodaCan.HeatClassification.heatExponent U hUopen f).mpr
        ⟨PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f,
          profile_weakSupersolutionWith hl hl2 hθ hj hA⟩
  exact PParabolic.Boundary.Internal.Comparison.continuous_weak_supersolution_is_superparabolic
    (show 2 ≤ 2 by omega)
    PParabolic.Examples.SodaCan.HeatClassification.heatExponent U hUopen f
    hcontinuous hweak

private theorem profile_coordinates {l : ℝ} {z : SpaceTime 2}
    (hl : 0 < l) (hz : z ∈ sodaCan 2 (ell l) 1) :
    0 < rho (spatialLength z.1) ∧ 0 < L z.2 ∧
      0 < Y (ell l) (rho (spatialLength z.1)) z.2 ∧
      Y (ell l) (rho (spatialLength z.1)) z.2 < 1 := by
  rcases hz with ⟨htpos, htime, hradpow⟩
  have hb := sodaCan_bounds (ell_pos hl) zero_lt_one ⟨htpos, htime, hradpow⟩
  have he := ell_pos hl
  have hρ : 0 < rho (spatialLength z.1) :=
    neg_pos.mpr (Real.log_neg hb.1 hb.2.1)
  have ht1 : -z.2 < 1 := by
    have hrpow : spatialLength z.1 ^ ell l < 1 := by simpa using hradpow
    linarith
  have hL : 0 < L z.2 := neg_pos.mpr (Real.log_neg htpos ht1)
  have hlog := Real.log_lt_log htpos htime
  rw [one_mul] at hlog
  rw [Real.log_rpow hb.1] at hlog
  refine ⟨hρ, hL, div_pos (mul_pos he hρ) hL, (div_lt_one hL).mpr ?_⟩
  dsimp [rho, L]
  linarith

private theorem exponent_bounds {l : ℝ} (hl : 0 < l) (hl2 : l < 2) :
    0 < exponent l ∧ exponent l < 1 := by
  have hp := parameter_bounds hl hl2
  refine ⟨hp.2.2.1, ?_⟩
  have hy : 0 < y₀ 2 (ell l) := hp.1
  have hy1 : y₀ 2 (ell l) < 1 / 2 := by
    dsimp [y₀]
    rw [show ell l = l / 2 by rfl]
    norm_num
    linarith
  have hμ : exponent l = (y₀ 2 (ell l)) ^ 2 / 14 := by
    dsimp [exponent, mu]
  rw [hμ]
  nlinarith [sq_nonneg (y₀ 2 (ell l))]

private theorem profile_bounds_unit {l A : ℝ} (hl : 0 < l) (hA : 0 < A)
    {z : SpaceTime 2} (hz : z ∈ sodaCan 2 (ell l) 1) :
    0 < A * rho (spatialLength z.1) ^ (-exponent l) / 2 ∧
      A * rho (spatialLength z.1) ^ (-exponent l) / 2 ≤ profile A l z ∧
      profile A l z ≤ A * rho (spatialLength z.1) ^ (-exponent l) := by
  obtain ⟨hρ, hL, hy, hy1⟩ := profile_coordinates hl hz
  obtain ⟨hF, hF1, _, _⟩ := polynomial_bounds hy.le hy1.le
  have hF' : (2 : ℝ)⁻¹ ≤ F (ell l * rho (spatialLength z.1) / L z.2) := by
    have hF'' : (1 / 2 : ℝ) ≤ F (ell l * rho (spatialLength z.1) / L z.2) := by
      simpa only [Y] using hF
    nlinarith [hF'']
  have hF1' : F (ell l * rho (spatialLength z.1) / L z.2) ≤ 1 := by
    simpa only [Y] using hF1
  have hbase : 0 < A * rho (spatialLength z.1) ^ (-exponent l) := by
    positivity
  refine ⟨by linarith, ?_, ?_⟩
  · rw [profile_eq_literal]
    exact mul_le_mul_of_nonneg_left hF' hbase.le
  · rw [profile_eq_literal]
    calc
      A * rho (spatialLength z.1) ^ (-exponent l) *
          F (ell l * rho (spatialLength z.1) / L z.2) ≤
        A * rho (spatialLength z.1) ^ (-exponent l) * 1 :=
          mul_le_mul_of_nonneg_left hF1' hbase.le
      _ = A * rho (spatialLength z.1) ^ (-exponent l) := by ring

private theorem profile_interface_strict {l j θ : ℝ} (hl : 0 < l)
    (hl2 : l < 2) (hθ : 0 < θ) (hj : threshold l θ < j)
    {z : SpaceTime 2} (hz : z ∈ sodaCan 2 l θ)
    (hr : spatialLength z.1 = Real.exp (-j)) :
    j * j ^ (-exponent l) / 2 < profile j l z := by
  have hjpos : 0 < j := by
    have h := (threshold_spec hl hl2 hθ).1
    have hT : 0 < threshold l θ := by dsimp [threshold]; positivity
    linarith
  have hmid : threshold l θ < (threshold l θ + j) / 2 ∧
      (threshold l θ + j) / 2 < j := by constructor <;> linarith
  let j' := (threshold l θ + j) / 2
  have hcut : spatialLength z.1 < Real.exp (-j') := by
    rw [hr]
    apply Real.exp_lt_exp.mpr
    dsimp [j']
    linarith
  have hzunit : z ∈ sodaCan 2 (ell l) 1 :=
    localCusp_subset hl hl2 hθ hmid.1.le ⟨hz, hcut⟩
  have hρ : rho (spatialLength z.1) = j := by
    rw [hr, rho, Real.log_exp]
    ring
  have hcoord := profile_coordinates hl hzunit
  have hy : 0 < Y (ell l) (rho (spatialLength z.1)) z.2 ∧
      Y (ell l) (rho (spatialLength z.1)) z.2 < 1 := hcoord.2.2
  have hF : 1 / 2 < F (Y (ell l) (rho (spatialLength z.1)) z.2) := by
    dsimp [F]
    nlinarith [sq_nonneg (Y (ell l) (rho (spatialLength z.1)) z.2), hy.1, hy.2]
  rw [profile_eq_literal, hρ]
  have hF' : 1 / 2 < F (ell l * j / L z.2) := by
    simpa [Y, hρ] using hF
  have hbase : 0 < j * j ^ (-exponent l) := by positivity
  have hmul := mul_lt_mul_of_pos_left hF' hbase
  nlinarith [hmul]

private theorem profile_origin_limit {l θ A : ℝ} (hl : 0 < l)
    (hl2 : l < 2) (hθ : 0 < θ) (hA : 0 < A) :
    Tendsto (profile A l) (𝓝[sodaCan 2 l θ] 0) (𝓝 0) := by
  have hr : Tendsto (fun z : SpaceTime 2 => spatialLength z.1)
      (𝓝[sodaCan 2 l θ] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : ContinuousAt
          (fun z : SpaceTime 2 => spatialLength z.1) (0 : SpaceTime 2) :=
        (PParabolic.Analysis.continuous_spatialLength.comp
          (continuous_fst : Continuous (Prod.fst : SpaceTime 2 → PParabolic.Space 2)))
          |>.continuousAt
      have hzero : spatialLength (0 : PParabolic.Space 2) = 0 := by
        change PParabolic.spatialLength (0 : PParabolic.Space 2) = 0
        rw [PParabolic.Analysis.spatialLength_eq_norm]
        have hz : PParabolic.HilbertVec.ofVec (0 : PParabolic.Space 2) = 0 := by
          apply PiLp.ext
          intro i
          rfl
        rw [hz, norm_zero]
      simpa only [Function.comp_def, Prod.fst_zero, hzero] using
        hcont.tendsto.mono_left
          (nhdsWithin_le_nhds (s := sodaCan 2 l θ) (a := (0 : SpaceTime 2)))
    · filter_upwards [eventually_mem_nhdsWithin] with z hz
      exact (sodaCan_bounds hl hθ hz).1
  have hlogRadius : Tendsto rho (𝓝[>] (0 : ℝ)) atTop := by
    change Tendsto (fun r : ℝ => -Real.log r) (𝓝[>] 0) atTop
    exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hρ := hlogRadius.comp hr
  have hup : Tendsto (fun z : SpaceTime 2 =>
      A * rho (spatialLength z.1) ^ (-exponent l))
      (𝓝[sodaCan 2 l θ] 0) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, rho] using
      (tendsto_rpow_neg_atTop (exponent_bounds hl hl2).1 |>.comp hρ).const_mul A
  have hsmall : ∀ᶠ z in 𝓝[sodaCan 2 l θ] 0,
      spatialLength z.1 < Real.exp (-(threshold l θ + 1)) := by
    have hr' : Tendsto (fun z : SpaceTime 2 => spatialLength z.1)
        (𝓝[sodaCan 2 l θ] 0) (𝓝 0) := hr.mono_right nhdsWithin_le_nhds
    exact hr'.eventually (eventually_lt_nhds (Real.exp_pos _))
  have hloc : ∀ᶠ z in 𝓝[sodaCan 2 l θ] 0,
      z ∈ localCusp l θ (threshold l θ + 1) := by
    filter_upwards [eventually_mem_nhdsWithin, hsmall] with z hz hrz
    exact ⟨hz, hrz⟩
  have hunit : ∀ᶠ z in 𝓝[sodaCan 2 l θ] 0,
      z ∈ sodaCan 2 (ell l) 1 := by
    filter_upwards [hloc] with z hz
    exact localCusp_subset hl hl2 hθ
      (le_of_lt (by linarith : threshold l θ < threshold l θ + 1)) hz
  apply squeeze_zero' _ _ hup
  · filter_upwards [hunit] with z hz
    exact (profile_bounds_unit hl hA hz).1.le.trans
      (profile_bounds_unit hl hA hz).2.1
  · filter_upwards [hunit] with z hz
    exact (profile_bounds_unit hl hA hz).2.2

private noncomputable def level (l j : ℝ) : ℝ :=
  j ^ (1 - exponent l) / 2

private theorem level_eq {l j : ℝ} (hj : 0 < j) :
    level l j = j * j ^ (-exponent l) / 2 := by
  rw [level, show (1 - exponent l : ℝ) = 1 + -exponent l by ring,
    Real.rpow_add hj, Real.rpow_one]

private theorem level_tendsto_atTop {l : ℝ} (hl : 0 < l) (hl2 : l < 2) :
    Tendsto (level l) atTop atTop := by
  have hβ : 0 < 1 - exponent l := by linarith [(exponent_bounds hl hl2).2]
  change Tendsto (fun x : ℝ => x ^ (1 - exponent l) / 2) atTop atTop
  exact (tendsto_rpow_atTop hβ).atTop_div_const (by norm_num : (0 : ℝ) < 2)

private noncomputable def familyMember (l _θ j : ℝ) (z : SpaceTime 2) : ℝ :=
  if spatialLength z.1 < Real.exp (-j) then
    min (level l j) (profile j l z) else level l j

private theorem familyMember_eq_level_of_radius {l θ j : ℝ} {z : SpaceTime 2}
    (hr : Real.exp (-j) ≤ spatialLength z.1) :
    familyMember l θ j z = level l j := by
  unfold familyMember
  rw [if_neg (not_lt.mpr hr)]

private theorem familyMember_positive {l θ j : ℝ} (hl : 0 < l)
    (hl2 : l < 2) (hθ : 0 < θ) (hj : threshold l θ ≤ j)
    {z : SpaceTime 2} (hz : z ∈ sodaCan 2 l θ) :
    0 < familyMember l θ j z := by
  have hjpos : 0 < j := by
    have hT := (threshold_spec hl hl2 hθ).1
    have hTpos : 0 < threshold l θ := by dsimp [threshold]; positivity
    linarith
  have hcap : 0 < level l j := by
    dsimp [level]
    positivity
  by_cases hcut : spatialLength z.1 < Real.exp (-j)
  · have hzloc : z ∈ localCusp l θ j := ⟨hz, hcut⟩
    have hzunit := localCusp_subset hl hl2 hθ hj hzloc
    have hprof : 0 < profile j l z :=
      ((profile_bounds_unit hl hjpos hzunit).1).trans_le
        (profile_bounds_unit hl hjpos hzunit).2.1
    have hmin : familyMember l θ j z = min (level l j) (profile j l z) := by
      unfold familyMember
      rw [if_pos hcut]
    rw [hmin]
    exact lt_min hcap hprof
  · rw [familyMember_eq_level_of_radius (le_of_not_gt hcut)]
    exact hcap

private theorem familyMember_origin_limit {l θ j : ℝ} (hl : 0 < l)
    (hl2 : l < 2) (hθ : 0 < θ) (hj : threshold l θ ≤ j) :
    Tendsto (familyMember l θ j) (𝓝[sodaCan 2 l θ] 0) (𝓝 0) := by
  have hjpos : 0 < j := by
    have hT := (threshold_spec hl hl2 hθ).1
    have hTpos : 0 < threshold l θ := by dsimp [threshold]; positivity
    linarith
  have hr : Tendsto (fun z : SpaceTime 2 => spatialLength z.1)
      (𝓝[sodaCan 2 l θ] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : ContinuousAt (fun z : SpaceTime 2 => spatialLength z.1)
          (0 : SpaceTime 2) :=
        (PParabolic.Analysis.continuous_spatialLength.comp
          (continuous_fst : Continuous (Prod.fst : SpaceTime 2 → PParabolic.Space 2)))
          |>.continuousAt
      have hzero : spatialLength (0 : PParabolic.Space 2) = 0 := by
        change PParabolic.spatialLength (0 : PParabolic.Space 2) = 0
        rw [PParabolic.Analysis.spatialLength_eq_norm]
        have hz : PParabolic.HilbertVec.ofVec (0 : PParabolic.Space 2) = 0 := by
          apply PiLp.ext
          intro i
          rfl
        rw [hz, norm_zero]
      simpa only [Function.comp_def, Prod.fst_zero, hzero] using
        hcont.tendsto.mono_left
          (nhdsWithin_le_nhds (s := sodaCan 2 l θ) (a := (0 : SpaceTime 2)))
    · filter_upwards [eventually_mem_nhdsWithin] with z hz
      exact (sodaCan_bounds hl hθ hz).1
  have hr' := hr.mono_right nhdsWithin_le_nhds
  have hsmall : ∀ᶠ z in 𝓝[sodaCan 2 l θ] 0,
      spatialLength z.1 < Real.exp (-j) :=
    hr'.eventually (eventually_lt_nhds (Real.exp_pos _))
  have hprofile := profile_origin_limit hl hl2 hθ hjpos
  apply squeeze_zero' _ _ hprofile
  · filter_upwards [eventually_mem_nhdsWithin] with z hz
    exact (familyMember_positive hl hl2 hθ hj hz).le
  · filter_upwards [hsmall] with z hz
    unfold familyMember
    rw [if_pos hz]
    exact min_le_right _ _

private noncomputable def spaceTimeLength (z : SpaceTime 2) : ℝ :=
  Real.sqrt (spatialLength z.1 ^ 2 + z.2 ^ 2)

private noncomputable def separationRadius (l θ k : ℝ) : ℝ :=
  min (1 / (2 * k)) ((1 / (2 * θ * k)) ^ (1 / l))

private theorem separationRadius_pos {l θ k : ℝ} (hθ : 0 < θ)
    (hk : 0 < k) : 0 < separationRadius l θ k := by
  apply lt_min
  · positivity
  · exact Real.rpow_pos_of_pos (by positivity) _

private theorem separationRadius_le_spatialLength {l θ k : ℝ}
    (hl : 0 < l) (hθ : 0 < θ) (hk : 0 < k) {z : SpaceTime 2}
    (hz : z ∈ closure (sodaCan 2 l θ))
    (hfar : 1 / k ≤ spaceTimeLength z) :
    separationRadius l θ k ≤ spatialLength z.1 := by
  let r := spatialLength z.1
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hbounds :=
    (PParabolic.Examples.sodaCan_geometry_all_parameters
      (show 2 ≤ 2 by omega) l θ hl hθ).2.2.2.1 z hz
  by_contra hq
  have hrq : r < separationRadius l θ k := lt_of_not_ge hq
  have hr1 : r < 1 / (2 * k) := hrq.trans_le (min_le_left _ _)
  have hc : r < (1 / (2 * θ * k)) ^ (1 / l) :=
    hrq.trans_le (min_le_right _ _)
  have hrpow : r ^ l < 1 / (2 * θ * k) := by
    calc
      r ^ l < ((1 / (2 * θ * k)) ^ (1 / l)) ^ l :=
        Real.rpow_lt_rpow hr0 hc hl
      _ = 1 / (2 * θ * k) := by
        rw [← Real.rpow_mul (by positivity : 0 ≤ 1 / (2 * θ * k)),
          one_div_mul_cancel hl.ne', Real.rpow_one]
  have htop : θ * r ^ l < 1 / (2 * k) := by
    calc
      θ * r ^ l < θ * (1 / (2 * θ * k)) := mul_lt_mul_of_pos_left hrpow hθ
      _ = 1 / (2 * k) := by field_simp
  have htime : |z.2| < 1 / (2 * k) := by
    have hztime : 0 ≤ -z.2 ∧ -z.2 ≤ θ * r ^ l := by
      change 0 ≤ -z.2 ∧ -z.2 ≤ θ * spatialLength z.1 ^ l
      exact ⟨hbounds.1, hbounds.2.1⟩
    rw [abs_of_nonpos (by linarith [hztime.1])]
    exact lt_of_le_of_lt hztime.2 htop
  have hrSq : r ^ 2 < (1 / (2 * k)) ^ 2 :=
    (sq_lt_sq₀ hr0 (by positivity)).2 hr1
  have htSq : z.2 ^ 2 < (1 / (2 * k)) ^ 2 := by
    have hsquare := (sq_lt_sq₀ (abs_nonneg z.2) (by positivity)).2 htime
    nlinarith [hsquare, sq_abs z.2]
  have hsum : r ^ 2 + z.2 ^ 2 < (1 / k) ^ 2 := by
    calc
      r ^ 2 + z.2 ^ 2 < (1 / (2 * k)) ^ 2 + (1 / (2 * k)) ^ 2 := add_lt_add hrSq htSq
      _ < (1 / k) ^ 2 := by
        field_simp
        nlinarith [sq_pos_of_pos hk]
  have hsqrt : (spaceTimeLength z) ^ 2 = r ^ 2 + z.2 ^ 2 := by
    dsimp [spaceTimeLength, r]
    rw [Real.sq_sqrt (by positivity)]
  have hfarSq : (1 / k) ^ 2 ≤ (spaceTimeLength z) ^ 2 := by
    exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).2 hfar
  rw [hsqrt] at hfarSq
  linarith

/-! The cutoff choice is adapted from donor commit
`e0a0e55b3934b70929110985784dc407477af8d3`,
`formal/SodaCan/Heat/LogarithmicBoundary.lean`: `exists_uniform_index`,
`uniform_index_level_ge`, and the cutoff bounds used by
`exists_uniform_family_index`. -/
private theorem exists_uniform_index {l θ : ℝ} (hl : 0 < l)
    (hl2 : l < 2) (hθ : 0 < θ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ j : ℕ, threshold l θ + 1 < (j : ℝ) ∧
      Real.log (1 / separationRadius l θ k) < (j : ℝ) ∧
      (2 * (k : ℝ)) ^ (1 / (1 - exponent l)) ≤ (j : ℝ) := by
  let q := separationRadius l θ k
  have hq : 0 < q := separationRadius_pos hθ
    (by exact_mod_cast (Nat.zero_lt_of_lt hk))
  have hβ : 0 < 1 - exponent l := by linarith [(exponent_bounds hl hl2).2]
  let B := max (threshold l θ + 1)
    (max (Real.log (1 / q)) ((2 * (k : ℝ)) ^ (1 / (1 - exponent l))))
  obtain ⟨j, hj⟩ := exists_nat_gt B
  have hT : threshold l θ + 1 ≤ B := le_max_left _ _
  have hlogB : Real.log (1 / q) ≤ B :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hrootB : (2 * (k : ℝ)) ^ (1 / (1 - exponent l)) ≤ B :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨j, hT.trans_lt hj, hlogB.trans_lt hj, ?_⟩
  exact (lt_of_le_of_lt hrootB hj).le

private theorem uniform_index_level_ge {l : ℝ} (hl : 0 < l)
    (hl2 : l < 2) {k : ℕ} (hk : 1 ≤ k) {j : ℕ}
    (hj : (2 * (k : ℝ)) ^ (1 / (1 - exponent l)) ≤ (j : ℝ)) :
    (k : ℝ) ≤ level l (j : ℝ) := by
  let β := 1 - exponent l
  have hβ : 0 < β := by dsimp [β]; linarith [(exponent_bounds hl hl2).2]
  have hroot : 0 < (2 * (k : ℝ)) ^ (1 / β) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < 2 * k by omega)) _
  have hpow := Real.rpow_le_rpow hroot.le hj hβ.le
  have hpow_eq : ((2 * (k : ℝ)) ^ (1 / β)) ^ β = 2 * (k : ℝ) := by
    rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * (k : ℝ)),
      one_div_mul_cancel hβ.ne', Real.rpow_one]
  have hjpos : 0 < (j : ℝ) := hroot.trans_le hj
  dsimp [β] at hpow hpow_eq
  have hlevel : 2 * (k : ℝ) ≤ (j : ℝ) ^ (1 - exponent l) := by
    rw [hpow_eq] at hpow
    exact hpow
  dsimp [level]
  nlinarith

private noncomputable def rawMember (l j : ℝ) (z : SpaceTime 2) : ℝ :=
  if spatialLength z.1 < Real.exp (-j) then
    min (profile j l z) (level l j) else level l j

private noncomputable def pastedRealMember (l θ j : ℝ) (z : SpaceTime 2) : ℝ :=
  by
    classical
    exact if z ∈ localCusp l θ j then
      min (profile j l z) (level l j) else level l j

private noncomputable def pastedMember (l θ j : ℝ) (z : SpaceTime 2) : EReal :=
  (pastedRealMember l θ j z : EReal)

private theorem rawMember_eq_pasted_on_source {l θ j : ℝ}
    {z : SpaceTime 2} (hz : z ∈ sodaCan 2 l θ) :
    rawMember l j z = pastedRealMember l θ j z := by
  classical
  by_cases hc : spatialLength z.1 < Real.exp (-j)
  · have hloc : z ∈ localCusp l θ j := ⟨hz, hc⟩
    simp [rawMember, pastedRealMember, hloc, hc]
  · have hloc : z ∉ localCusp l θ j := by
      intro hzloc
      exact hc hzloc.2
    simp [rawMember, pastedRealMember, hloc, hc]

private theorem rawMember_continuousOn {l θ j : ℝ} (hl : 0 < l)
    (hl2 : l < 2) (hθ : 0 < θ) (hj : threshold l θ + 1 ≤ j) :
    ContinuousOn (rawMember l j) (sodaCan 2 l θ) := by
  intro z hz
  let R := Real.exp (-j)
  have hrad : Continuous (fun y : SpaceTime 2 => spatialLength y.1) :=
    PParabolic.Analysis.continuous_spatialLength.comp continuous_fst
  by_cases hlt : spatialLength z.1 < R
  · have hopen : IsOpen {y : SpaceTime 2 | spatialLength y.1 < R} :=
      isOpen_lt hrad continuous_const
    have hzlocal : z ∈ localCusp l θ j := by
      refine ⟨hz, ?_⟩
      simpa [R] using hlt
    have hzunit := localCusp_subset hl hl2 hθ (by linarith [hj]) hzlocal
    have hprof := (profile_contDiffAt_two (l := l) (A := j) hl hzunit).continuousAt
    have hmin : ContinuousAt (fun y : SpaceTime 2 =>
        min (profile j l y) (level l j)) z := hprof.inf continuousAt_const
    have hnear : ∀ᶠ y in 𝓝 z, spatialLength y.1 < R := hopen.mem_nhds hlt
    have heq : rawMember l j =ᶠ[𝓝 z]
        (fun y => min (profile j l y) (level l j)) := by
      filter_upwards [hnear] with y hy
      simp [rawMember, R, hy]
    exact (hmin.congr_of_eventuallyEq heq).continuousWithinAt
  · have hge : R ≤ spatialLength z.1 := le_of_not_gt hlt
    by_cases heq : spatialLength z.1 = R
    · have hstrict : level l j < profile j l z := by
        have hr : spatialLength z.1 = Real.exp (-j) := by simpa [R] using heq
        have hTpos : 0 < threshold l θ := by dsimp [threshold]; positivity
        have hj' : threshold l θ < j := by linarith [hTpos, hj]
        calc
          level l j = j * j ^ (-exponent l) / 2 := level_eq (by
            linarith [hTpos, hj])
          _ < profile j l z := profile_interface_strict hl hl2 hθ hj' hz hr
      have hr : spatialLength z.1 = Real.exp (-j) := by simpa [R] using heq
      have hjsub : threshold l θ ≤ j - 1 := by linarith [hj]
      have hcutmid : spatialLength z.1 < Real.exp (-(j - 1)) := by
        rw [hr]
        exact Real.exp_lt_exp.mpr (by linarith)
      have hzunit := localCusp_subset hl hl2 hθ hjsub ⟨hz, hcutmid⟩
      have hprof := (profile_contDiffAt_two (l := l) (A := j) hl hzunit).continuousAt
      have hprofNear : ∀ᶠ y in 𝓝 z, level l j < profile j l y :=
        hprof.eventually (Ioi_mem_nhds hstrict)
      have hrawNear : rawMember l j =ᶠ[𝓝 z] (fun _ => level l j) := by
        filter_upwards [hprofNear] with y hy
        by_cases hycut : spatialLength y.1 < R
        · simp [rawMember, R, hycut, min_eq_right (le_of_lt hy)]
        · simp [rawMember, R, hycut]
      exact (continuousAt_const : ContinuousAt (fun _ : SpaceTime 2 => level l j) z)
        |>.congr_of_eventuallyEq hrawNear |>.continuousWithinAt
    · have hgt : R < spatialLength z.1 := lt_of_le_of_ne hge (Ne.symm heq)
      have hopen : IsOpen {y : SpaceTime 2 | R < spatialLength y.1} :=
        isOpen_lt continuous_const hrad
      have hnear : ∀ᶠ y in 𝓝 z, R < spatialLength y.1 := hopen.mem_nhds hgt
      have hrawNear : rawMember l j =ᶠ[𝓝 z] (fun _ => level l j) := by
        filter_upwards [hnear] with y hy
        simp [rawMember, R, not_lt.mpr hy.le]
      exact (continuousAt_const : ContinuousAt (fun _ : SpaceTime 2 => level l j) z)
        |>.congr_of_eventuallyEq hrawNear |>.continuousWithinAt

private theorem pastedRealMember_continuousOn {l θ j : ℝ} (hl : 0 < l)
    (hl2 : l < 2) (hθ : 0 < θ) (hj : threshold l θ + 1 ≤ j) :
    ContinuousOn (pastedRealMember l θ j) (sodaCan 2 l θ) := by
  have hraw := rawMember_continuousOn hl hl2 hθ hj
  have heq : EqOn (rawMember l j) (pastedRealMember l θ j) (sodaCan 2 l θ) :=
    fun z hz => rawMember_eq_pasted_on_source hz
  exact hraw.congr heq.symm

private theorem pastedMember_superparabolic {l θ j : ℝ}
    (hl : 0 < l) (hl2 : l < 2) (hθ : 0 < θ)
    (hj : threshold l θ + 1 ≤ j) :
    PParabolic.IsSuperparabolic
      PParabolic.Examples.SodaCan.HeatClassification.heatExponent
      (sodaCan 2 l θ) (pastedMember l θ j) := by
  let U := sodaCan 2 l θ
  let G := localCusp l θ j
  let J := Real.exp (-j)
  let T0 := localCusp l θ (j - 1) ∩
    {z : SpaceTime 2 | Real.exp (-(j + 1)) < spatialLength z.1}
  let T := T0 ∩ {z : SpaceTime 2 | level l j < profile j l z}
  let O := (U ∩ {z : SpaceTime 2 | J < spatialLength z.1}) ∪ T
  have hUopen : IsOpen U :=
    (PParabolic.Examples.sodaCan_geometry_all_parameters
      (show 2 ≤ 2 by omega) l θ hl hθ).1
  have hGopen : IsOpen G := by
    dsimp [G, localCusp]
    exact hUopen.inter
      (isOpen_lt (PParabolic.Analysis.continuous_spatialLength.comp continuous_fst)
        continuous_const)
  have hT0open : IsOpen T0 := by
    dsimp [T0, localCusp]
    exact (hUopen.inter
      (isOpen_lt (PParabolic.Analysis.continuous_spatialLength.comp continuous_fst)
        continuous_const)).inter
      (isOpen_lt continuous_const
        (PParabolic.Analysis.continuous_spatialLength.comp continuous_fst))
  have hjsub : threshold l θ ≤ j - 1 := by linarith [hj]
  have hprofCont : ContinuousOn (profile j l) T0 := by
    intro z hz
    have hzunit := localCusp_subset hl hl2 hθ hjsub hz.1
    exact (profile_contDiffAt_two hl hzunit).continuousAt.continuousWithinAt
  have hTopen : IsOpen T :=
    hprofCont.isOpen_inter_preimage hT0open isOpen_Ioi
  have hOopen : IsOpen O := by
    dsimp [O]
    exact (hUopen.inter (isOpen_lt continuous_const
      (PParabolic.Analysis.continuous_spatialLength.comp continuous_fst))).union hTopen
  have hGsub : G ⊆ U := by dsimp [G, localCusp]; exact inter_subset_left
  have hOsub : O ⊆ U := by
    dsimp [O, T, T0, localCusp]
    rintro z (hfar | hnear)
    · exact hfar.1
    · exact hnear.1.1.1
  have hcover : U ⊆ G ∪ O := by
    intro z hz
    by_cases hcut : spatialLength z.1 < J
    · exact Or.inl ⟨hz, hcut⟩
    · by_cases heq : spatialLength z.1 = J
      · have hzunit : z ∈ sodaCan 2 (ell l) 1 := by
          have hcutprev : spatialLength z.1 < Real.exp (-(j - 1)) := by
            rw [heq]
            exact Real.exp_lt_exp.mpr (by linarith)
          exact localCusp_subset hl hl2 hθ (j := j - 1) hjsub ⟨hz, hcutprev⟩
        have hstrict : level l j < profile j l z := by
          have hj' : threshold l θ < j := by linarith [hj]
          calc
            level l j = j * j ^ (-exponent l) / 2 := level_eq (by
              have hT := (threshold_spec hl hl2 hθ).1
              linarith [hj])
            _ < profile j l z := profile_interface_strict hl hl2 hθ hj' hz heq
        have hlower : Real.exp (-(j + 1)) < spatialLength z.1 := by
          rw [heq]
          apply Real.exp_lt_exp.mpr
          linarith
        have hupper : spatialLength z.1 < Real.exp (-(j - 1)) := by
          rw [heq]
          apply Real.exp_lt_exp.mpr
          linarith
        have hzT0 : z ∈ T0 := by
          change z ∈ (sodaCan 2 l θ ∩
            {w : SpaceTime 2 | spatialLength w.1 < Real.exp (-(j - 1))}) ∩
            {w : SpaceTime 2 | Real.exp (-(j + 1)) < spatialLength w.1}
          exact ⟨⟨hz, hupper⟩, hlower⟩
        change z ∈ G ∪ ((U ∩ {w : SpaceTime 2 | J < spatialLength w.1}) ∪ T)
        exact Or.inr (Or.inr ⟨hzT0, hstrict⟩)
      · have hfar : J < spatialLength z.1 :=
          lt_of_le_of_ne (le_of_not_gt hcut) (Ne.symm heq)
        change z ∈ G ∪ ((U ∩ {w : SpaceTime 2 | J < spatialLength w.1}) ∪ T)
        exact Or.inr (Or.inl ⟨hz, hfar⟩)
  have hconst_eq (z : SpaceTime 2) (hz : z ∈ O) :
      pastedRealMember l θ j z = level l j := by
    rcases hz with hfar | hT
    · have hnot : z ∉ localCusp l θ j := by
        intro hzG
        have hfarRadius : J < spatialLength z.1 := by simpa using hfar.2
        have hGRadius : spatialLength z.1 < J := by simpa [J] using hzG.2
        exact (not_lt_of_ge (le_of_lt hfarRadius)) hGRadius
      simp [pastedRealMember, hnot]
    · by_cases hcut : spatialLength z.1 < J
      · have hloc : z ∈ localCusp l θ j := by
          change z ∈ sodaCan 2 l θ ∩
            {w : SpaceTime 2 | spatialLength w.1 < J}
          exact ⟨hT.1.1.1, hcut⟩
        have hstrict : level l j < profile j l z := by
          simpa using hT.2
        simp [pastedRealMember, hloc, min_eq_right (le_of_lt hstrict)]
      · have hnot : z ∉ localCusp l θ j := by
          intro hzG
          have hGRadius : spatialLength z.1 < Real.exp (-j) := by simpa using hzG.2
          exact hcut (by simpa [J] using hGRadius)
        simp [pastedRealMember, hnot]
  let p := PParabolic.Examples.SodaCan.HeatClassification.heatExponent
  have hprofileWeak := profile_weakSupersolutionWith hl hl2 hθ
    (by linarith [hj]) (by
      have hT := (threshold_spec hl hl2 hθ).1
      have hTpos : 0 < threshold l θ := by dsimp [threshold]; positivity
      linarith)
  have hclip := PParabolic.IsWeakSupersolutionWith.min_const hGopen
    hprofileWeak (level l j)
  have hconst : PParabolic.IsWeakSupersolutionWith p O
      (fun _ : SpaceTime 2 => level l j)
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (fun _ : SpaceTime 2 => level l j)) := by
    have hregular : ∀ z ∈ O, ContDiffAt ℝ 1
        (fun _ : SpaceTime 2 => level l j) z := by
      intro z hz
      exact contDiffAt_const
    have hflux : ∀ z ∈ O, ContDiffAt ℝ 1
        (fun w => PParabolic.Equation.pFlux p
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (fun _ : SpaceTime 2 => level l j) w)) z := by
      intro z hz
      have hid : PParabolic.Equation.pFlux p =
          (fun ξ : PParabolic.HilbertVec 2 => ξ) := by
        funext ξ
        exact PParabolic.Examples.SodaCan.HeatClassification.heatFlux_identity ξ
      change ContDiffAt ℝ 1
        (PParabolic.Equation.pFlux p ∘
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (fun _ : SpaceTime 2 => level l j)) z
      rw [hid]
      fun_prop
    have hsign : ∀ᵐ z ∂volume.restrict O,
        0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            (fun _ : SpaceTime 2 => level l j) z -
          ∑ i : Fin 2,
            fderiv ℝ (fun x : PParabolic.Space 2 =>
              PParabolic.Equation.pFlux p
                (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                  (fun _ : SpaceTime 2 => level l j) (x,z.2)) i)
              z.1 (PParabolic.FunctionSpaces.Internal.basisVec i) := by
      filter_upwards with z
      simp [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient]
    exact PParabolic.Equation.smooth_to_weak_supersolution p O hOopen
      (fun _ => level l j) hregular hflux hsign
  have hclipAE : (fun z : SpaceTime 2 => min (profile j l z) (level l j)) =ᵐ[
      volume.restrict G] pastedRealMember l θ j := by
    apply (ae_restrict_iff' hGopen.measurableSet).2
    filter_upwards with z hz
    simp [pastedRealMember, G, hz]
  have hclipOrd : PParabolic.IsWeakSupersolution p G
      (fun z => min (profile j l z) (level l j)) := by
    refine ⟨hclip.1.localBochnerSobolev, ?_⟩
    exact ⟨(fun y => if profile j l y < level l j then
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (profile j l) y else 0),
      hclip.1.coherent, hclip.2⟩
  have hclipPasted : ∃ grad : SpaceTime 2 → PParabolic.HilbertVec 2,
      PParabolic.IsWeakSupersolutionWith p G (pastedRealMember l θ j) grad :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p G hGopen (pastedRealMember l θ j)).mp
      (PParabolic.IsWeakSupersolution.congr_ae_open p G hGopen
        (fun z => min (profile j l z) (level l j))
        (pastedRealMember l θ j) hclipOrd hclipAE)
  have hconstAE : (fun _ : SpaceTime 2 => level l j) =ᵐ[
      volume.restrict O] pastedRealMember l θ j := by
    apply (ae_restrict_iff' hOopen.measurableSet).2
    filter_upwards with z hz
    exact (hconst_eq z hz).symm
  have hconstOrd : PParabolic.IsWeakSupersolution p O (fun _ => level l j) := by
    refine ⟨hconst.1.localBochnerSobolev, ?_⟩
    exact ⟨PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (fun _ : SpaceTime 2 => level l j), hconst.1.coherent, hconst.2⟩
  have hconstPasted : ∃ grad : SpaceTime 2 → PParabolic.HilbertVec 2,
      PParabolic.IsWeakSupersolutionWith p O (pastedRealMember l θ j) grad :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p O hOopen (pastedRealMember l θ j)).mp
      (PParabolic.IsWeakSupersolution.congr_ae_open p O hOopen
        (fun _ => level l j) (pastedRealMember l θ j)
        hconstOrd hconstAE)
  let C : Bool → Set (SpaceTime 2) := fun b => if b then G else O
  let H : Bool → SpaceTime 2 → PParabolic.HilbertVec 2 := fun b z =>
    if b then Classical.choose hclipPasted z else Classical.choose hconstPasted z
  have hCopen : ∀ b, IsOpen (C b) := by
    intro b
    cases b <;> simp [C, hGopen, hOopen]
  have hCsub : ∀ b, C b ⊆ U := by
    intro b
    cases b
    · exact hOsub
    · exact hGsub
  have hCcover : U ⊆ ⋃ b, C b := by
    intro z hz
    rcases hcover hz with hG | hO
    · exact Set.mem_iUnion.mpr ⟨true, by simpa [C] using hG⟩
    · exact Set.mem_iUnion.mpr ⟨false, by simpa [C] using hO⟩
  have hlocal : ∀ b, PParabolic.IsWeakSupersolutionWith p (C b)
      (pastedRealMember l θ j) (H b) := by
    intro b
    cases b
    · simpa [C, H] using Classical.choose_spec hconstPasted
    · simpa [C, H] using Classical.choose_spec hclipPasted
  have hbounded : ∀ z ∈ U, ∃ V : Set (SpaceTime 2), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |pastedRealMember l θ j y| ≤ M := by
    intro z hz
    refine ⟨Set.univ, Filter.univ_mem, level l j, ?_⟩
    intro y hy
    have hyU : y ∈ U := hy.2
    have hTpos : 0 < threshold l θ := by dsimp [threshold]; positivity
    have hjpos : 0 < j := by linarith [hTpos, hj]
    have hcap : 0 < level l j := by dsimp [level]; positivity
    have hpos : 0 < pastedRealMember l θ j y := by
      by_cases hcut : spatialLength y.1 < Real.exp (-j)
      · have hyG : y ∈ localCusp l θ j := ⟨hyU, hcut⟩
        have hyunit := localCusp_subset hl hl2 hθ (by linarith [hj]) hyG
        have hprof := (profile_bounds_unit hl hjpos hyunit).1.trans_le
          (profile_bounds_unit hl hjpos hyunit).2.1
        simp [pastedRealMember, hyG]
        exact ⟨hprof, hcap⟩
      · have hyNotG : y ∉ localCusp l θ j := by
          intro hyG
          exact hcut hyG.2
        simp [pastedRealMember, hyNotG]
        exact hcap
    have hupper : pastedRealMember l θ j y ≤ level l j := by
      by_cases hcut : spatialLength y.1 < Real.exp (-j)
      · have hyG : y ∈ localCusp l θ j := ⟨hyU, hcut⟩
        simp [pastedRealMember, hyG]
      · have hyNotG : y ∉ localCusp l θ j := by
          intro hyG
          exact hcut hyG.2
        simp [pastedRealMember, hyNotG]
    exact abs_le.mpr ⟨by linarith, hupper⟩
  have hweak : PParabolic.IsWeakSupersolution p U (pastedRealMember l θ j) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.isWeakSupersolution_of_open_cover
      p hUopen (pastedRealMember l θ j) hbounded C hCopen hCsub hCcover H hlocal
  have hcont : ContinuousOn (pastedRealMember l θ j) U :=
    pastedRealMember_continuousOn hl hl2 hθ hj
  have hsuper := PParabolic.Boundary.Internal.Comparison.continuous_weak_supersolution_is_superparabolic
    (show 2 ≤ 2 by omega) p U hUopen (pastedRealMember l θ j) hcont hweak
  change PParabolic.IsSuperparabolic p U
    (fun z => ((pastedRealMember l θ j z : ℝ) : EReal))
  exact hsuper

private theorem pastedRealMember_eq_familyMember_on_source {l θ j : ℝ}
    {z : SpaceTime 2} (hz : z ∈ sodaCan 2 l θ) :
    pastedRealMember l θ j z = familyMember l θ j z := by
  by_cases hcut : spatialLength z.1 < Real.exp (-j)
  · have hlocal : z ∈ localCusp l θ j := ⟨hz, hcut⟩
    simp [pastedRealMember, familyMember, hlocal, hcut, min_comm]
  · have hnot : z ∉ localCusp l θ j := by
      intro hzlocal
      exact hcut hzlocal.2
    simp [pastedRealMember, familyMember, hnot, hcut]

/-! The uniform boundary-growth step in this native family application adapts
donor `familyMember_eventually_eq_level_of_away` and
`exists_uniform_family_index` from
`formal/SodaCan/Heat/LogarithmicBoundary.lean`. The family construction follows
donor `logarithmic_heat_barrierFamily` from
`formal/SodaCan/Heat/LogarithmicFamily.lean`. -/
theorem logarithmic_heat_barrierFamily {l θ : ℝ} (hl : 0 < l)
    (hl2 : l < 2) (hθ : 0 < θ) :
    ∃ w : ℕ → SpaceTime 2 → EReal,
      PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily
        PParabolic.Examples.SodaCan.HeatClassification.heatExponent
        (sodaCan 2 l θ) 0 w := by
  let U := sodaCan 2 l θ
  obtain ⟨N, hN⟩ := exists_nat_gt (threshold l θ + 1)
  let w : ℕ → SpaceTime 2 → EReal := fun m z =>
    pastedMember l θ ((N + m : ℕ) : ℝ) z
  have hindex (m : ℕ) : threshold l θ + 1 < ((N + m : ℕ) : ℝ) := by
    exact hN.trans_le (by exact_mod_cast Nat.le_add_right N m)
  have hsource (m : ℕ) (z : SpaceTime 2) (hz : z ∈ U) :
      w m z = (familyMember l θ ((N + m : ℕ) : ℝ) z : EReal) := by
    have h := pastedRealMember_eq_familyMember_on_source
      (j := ((N + m : ℕ) : ℝ)) hz
    simpa [w, pastedMember] using congrArg (fun x : ℝ => (x : EReal)) h
  have hfamily : ∀ m : ℕ,
      (∀ z ∈ U, 0 < w m z) ∧
      PParabolic.IsSuperparabolic
        PParabolic.Examples.SodaCan.HeatClassification.heatExponent U (w m) ∧
      Tendsto (w m) (𝓝[U] (0 : SpaceTime 2)) (𝓝 0) := by
    intro m
    let j : ℝ := ((N + m : ℕ) : ℝ)
    have hj : threshold l θ + 1 < j := by simpa [j] using hindex m
    have hjle : threshold l θ ≤ j := by linarith
    have hpos : ∀ z ∈ U, 0 < w m z := by
      intro z hz
      have hreal := familyMember_positive hl hl2 hθ hjle hz
      have heq : w m z = (familyMember l θ j z : EReal) := by
        simpa [j] using hsource m z hz
      rw [heq]
      exact EReal.coe_pos.mpr hreal
    have hsuper : PParabolic.IsSuperparabolic
        PParabolic.Examples.SodaCan.HeatClassification.heatExponent U (w m) := by
      change PParabolic.IsSuperparabolic
        PParabolic.Examples.SodaCan.HeatClassification.heatExponent U
        (pastedMember l θ j)
      exact pastedMember_superparabolic hl hl2 hθ (hindex m).le
    have hfamLimit : Tendsto (familyMember l θ j) (𝓝[U] 0) (𝓝 0) :=
      familyMember_origin_limit hl hl2 hθ hjle
    have hrealLimit : Tendsto (pastedRealMember l θ j) (𝓝[U] 0) (𝓝 0) := by
      apply hfamLimit.congr'
      filter_upwards [eventually_mem_nhdsWithin] with z hz
      exact (pastedRealMember_eq_familyMember_on_source (j := j) hz).symm
    have hlimit : Tendsto (w m) (𝓝[U] (0 : SpaceTime 2)) (𝓝 0) := by
      change Tendsto (fun z => ((pastedRealMember l θ j z : ℝ) : EReal))
        (𝓝[U] (0 : SpaceTime 2)) (𝓝 0)
      exact continuous_coe_real_ereal.continuousAt.tendsto.comp hrealLimit
    exact ⟨hpos, hsuper, hlimit⟩
  have hlevels : ∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, ∀ η ∈ frontier U,
      1 / (k : ℝ) ≤ Real.sqrt
        (PParabolic.spatialLength (η.1 - (0 : PParabolic.Space 2)) ^ 2 +
          (η.2 - (0 : ℝ)) ^ 2) →
      (k : EReal) ≤ Filter.liminf (w m) (𝓝[U] η) := by
    intro k hk
    obtain ⟨j, hj, hlog, hroot⟩ := exists_uniform_index hl hl2 hθ k hk
    let J : ℕ := max j (N + 1)
    have hJj : j ≤ J := Nat.le_max_left _ _
    have hJN : N + 1 ≤ J := Nat.le_max_right _ _
    have hNJ : N ≤ J := le_trans (Nat.le_succ N) hJN
    have hJthreshold : threshold l θ + 1 < (J : ℝ) := by
      exact hN.trans_le (by exact_mod_cast hNJ)
    have hJjReal : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJj
    have hJlog : Real.log (1 / separationRadius l θ k) < (J : ℝ) :=
      hlog.trans_le hJjReal
    have hJroot : (2 * (k : ℝ)) ^ (1 / (1 - exponent l)) ≤ (J : ℝ) :=
      hroot.trans hJjReal
    have hJlevel : (k : ℝ) ≤ level l (J : ℝ) :=
      uniform_index_level_ge hl hl2 hk hJroot
    have hJcut : threshold l θ ≤ (J : ℝ) := by linarith
    have hJm : 1 ≤ J - N := by omega
    have hsum : N + (J - N) = J := by omega
    refine ⟨J - N, ?_⟩
    intro η hη hfar
    have hfar' : 1 / (k : ℝ) ≤ spaceTimeLength η := by
      simpa [spaceTimeLength] using hfar
    have hclosed : η ∈ closure U := frontier_subset_closure hη
    have hsep := separationRadius_le_spatialLength hl hθ
      (by exact_mod_cast (Nat.zero_lt_of_lt hk)) hclosed hfar'
    let q := separationRadius l θ k
    have hq : 0 < q := separationRadius_pos hθ
      (by exact_mod_cast (Nat.zero_lt_of_lt hk))
    have hlogEq : Real.log (1 / q) = -Real.log q := by
      simpa only [one_div] using (Real.log_inv q)
    have hlogRadius : -(J : ℝ) < Real.log q := by
      have hlog' : -Real.log q < (J : ℝ) := by
        simpa [q, hlogEq] using hJlog
      linarith
    have hcutRadius : Real.exp (-(J : ℝ)) < q := by
      calc
        Real.exp (-(J : ℝ)) < Real.exp (Real.log q) := Real.exp_lt_exp.mpr hlogRadius
        _ = q := Real.exp_log hq
    have hpoint : Real.exp (-(J : ℝ)) < spatialLength η.1 :=
      hcutRadius.trans_le (by simpa [q] using hsep)
    have hopen : IsOpen {z : SpaceTime 2 |
        Real.exp (-(J : ℝ)) < spatialLength z.1} :=
      isOpen_lt continuous_const
        (PParabolic.Analysis.continuous_spatialLength.comp continuous_fst)
    have hnear : ∀ᶠ z in 𝓝 η,
        Real.exp (-(J : ℝ)) < spatialLength z.1 := hopen.mem_nhds hpoint
    have hbound : ∀ᶠ z in 𝓝[U] η, (k : EReal) ≤ w (J - N) z := by
      filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin] with z hradius hdom
      have hnot : z ∉ localCusp l θ (J : ℝ) := by
        intro hzloc
        have hlt : spatialLength z.1 < Real.exp (-(J : ℝ)) := by
          simpa using hzloc.2
        exact (not_lt_of_ge hradius.le) hlt
      have hval : pastedMember l θ (J : ℝ) z = (level l (J : ℝ) : EReal) := by
        simp [pastedMember, pastedRealMember, hnot]
      have hsourceJ : w (J - N) z = pastedMember l θ (J : ℝ) z := by
        change pastedMember l θ ((N + (J - N) : ℕ) : ℝ) z = _
        rw [hsum]
      rw [hsourceJ, hval]
      exact EReal.coe_le_coe_iff.mpr (by exact_mod_cast hJlevel)
    exact le_liminf_of_le (h := hbound)
  exact ⟨w, hfamily, hlevels⟩

end SodaCan.Heat.Logarithmic

namespace PParabolic.Examples.SodaCan.HeatClassification

/-- BB26 Proposition 1.5 in the planar heat case, at every positive height. -/
theorem heat_origin_regular_planar {l θ : ℝ} (hl : 0 < l) (hθ : 0 < θ) :
    PParabolic.IsRegularBoundaryPoint heatExponent
      (PParabolic.Examples.cuspDomain (n := 2) l θ)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        (show 2 ≤ 2 by omega) l θ hl hθ).2.2.2.2⟩ := by
  let U := PParabolic.Examples.cuspDomain (n := 2) l θ
  have hgeometry := PParabolic.Examples.sodaCan_geometry_all_parameters
    (show 2 ≤ 2 by omega) l θ hl hθ
  have hfront : (0 : PDE.Evolution.SpaceTime 2) ∈ frontier U := by
    simpa [U, SodaCan.sodaCan] using hgeometry.2.2.2.2
  by_cases hl2 : l < 2
  · obtain ⟨w, hw⟩ := SodaCan.Heat.Logarithmic.logarithmic_heat_barrierFamily
      hl hl2 hθ
    have hlegacy := PParabolic.Boundary.Regular.SodaCan.barrierFamily_implies_regular_all
      (show 2 ≤ 2 by omega) heatExponent U hgeometry.2.2.1 hgeometry.1
      hgeometry.2.1 0 hfront w hw
    exact (PParabolic.Perron.SodaCan.sourceRegularity_iff_public
      (show 2 ≤ 2 by omega) heatExponent U ⟨0, hfront⟩).mp hlegacy
  · have hl2' : 2 ≤ l := le_of_not_gt hl2
    exact SodaCan.Heat.IntegralProfile.heat_origin_regular_integral_any
      (show 2 ≤ 2 by omega) hl2' hθ

/-- BB26 Proposition 1.5 higher-dimensional regularity, at every positive height. -/
theorem heat_origin_regular_higher {n : ℕ} (hn : 3 ≤ n) {l θ : ℝ}
    (hl2 : 2 ≤ l) (hθ : 0 < θ) :
    PParabolic.IsRegularBoundaryPoint heatExponent
      (PParabolic.Examples.cuspDomain (n := n) l θ)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        (show 2 ≤ n by omega) l θ (by linarith) hθ).2.2.2.2⟩ :=
  SodaCan.Heat.IntegralProfile.heat_origin_regular_higher hn hl2 hθ

