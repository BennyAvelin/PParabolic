/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Examples.SodaCan.Irregularity
public import PParabolic.Examples.SodaCan.StrictSingularEndpoint
public import PParabolic.Perron.API.IsRegularBoundaryPoint

/-! The low-exponent applications in arXiv:2610.06497v1.

The BB26 Proposition 1.4 profile, boundary datum, comparison, and irregularity
argument below are ported from Soda-can commit
`e0a0e55b3934b70929110985784dc407477af8d3`,
`formal/SodaCan/Background/Providers/KnownSingularIrregularity/`:
`Parameters.lean` (`OriginalBranch`, `ProfileParameters`, `beta`, `delta`,
`amplitude`, `beta_pos`, `delta_pos_iff`, `critical_lt_bound_iff`,
`source_branch_forces_delta_pos`, `amplitude_pos`, and `amplitude_balance`),
`Profile.lean` (`sourceProfile` and
its residual/supersolution lemmas), `Boundary.lean` (`boundaryDatum` and its
trace/continuity lemmas), `Perron.lean` (`lowerPerron_le_sourceProfile`), and
`Irregularity.lean` (`normalized_irregular` and `origin_irregular`). The
donor's Soda-can-specific weak, comparison, and height assumptions are
discharged with native PParabolic interfaces.

**Complete declaration-level donor map (pinned commit `e0a0e55b3934b70929110985784dc407477af8d3`).** The source sweep enumerated all 59 named declaration commands in `PParabolic/Examples/SodaCan/LowExponentClassification.lean`. It records same-name body matches and near-identical bodies after comments and whitespace are removed, plus same-name native adaptations. Each entry gives donor path and line, donor declaration, and receiving declaration and line.
- `formal/SodaCan/Background/Providers/KnownSingularIrregularity/Boundary.lean`: `13 boundaryRatio → boundaryRatio` (recv. `824`); `17 boundaryFormula → boundaryFormula` (recv. `828`); `25 boundaryDatum → boundaryDatum` (recv. `841`); `29 boundaryRatio_bounds → boundaryRatio_bounds` (recv. `846`); `35 boundaryRatio_pow_bounds → boundaryRatio_pow_bounds` (recv. `852`); `43 boundaryRatio_eq_raw_of_closed → boundaryRatio_eq_raw_of_closed` (recv. `860`) [adapted]; `67 boundaryDatum_past → boundaryDatum_past` (recv. `879`) [adapted]; `100 boundaryDatum_origin → boundaryDatum_origin` (recv. `974`); `107 boundaryFormula_continuousAt_of_pos → boundaryFormula_continuousAt_of_pos` (recv. `966`) [adapted]; `128 boundaryDatum_continuousAt_origin → boundaryDatum_continuousAt_origin` (recv. `983`) [adapted]; `178 boundaryDatum_continuous → boundaryDatum_continuous` (recv. `1036`) [adapted]
- `formal/SodaCan/Background/Providers/KnownSingularIrregularity/Irregularity.lean`: `16 sourceCurve → sourceCurve` (recv. `1130`); `15 sourceCurve_radius → sourceCurve_radius` (recv. `1134`) [adapted]; `21 sourceCurve_mem → sourceCurve_mem` (recv. `1142`); `43 sourceCurve_continuous → sourceCurve_continuous` (recv. `1162`); `49 sourceCurve_tendsto → sourceCurve_tendsto` (recv. `1168`); `66 sourceProfile_curve_limit → sourceProfile_curve_limit` (recv. `1187`) [adapted]
- `formal/SodaCan/Background/Providers/KnownSingularIrregularity/Parameters.lean`: `11 OriginalBranch → OriginalBranch` (recv. `68`); `18 ProfileParameters → ProfileParameters` (recv. `75`); `25 beta → beta` (recv. `82`); `28 delta → delta` (recv. `85`); `32 beta_pos → beta_pos` (recv. `89`); `36 delta_pos_iff → delta_pos_iff` (recv. `93`); `64 critical_lt_bound_iff → critical_lt_bound_iff` (recv. `121`); `73 source_branch_forces_l_le_p → source_branch_forces_l_le_p` (recv. `130`); `85 source_branch_forces_delta_pos → source_branch_forces_delta_pos` (recv. `142`); `95 amplitude → amplitude` (recv. `152`); `100 amplitude_pos → amplitude_pos` (recv. `157`); `110 amplitude_balance → amplitude_balance` (recv. `167`)
- `formal/SodaCan/Background/Providers/KnownSingularIrregularity/Perron.lean`: `15 lowerPerron_le_sourceProfile → lowerPerron_le_sourceProfile` (recv. `1066`) [adapted]
- `formal/SodaCan/Background/Providers/KnownSingularIrregularity/Profile.lean`: `53 sourceProfile → sourceProfile` (recv. `197`); `59 sourceProfile_eq_source_formula_at_pos → sourceProfile_eq_source_formula_at_pos` (recv. `223`); `104 sourceProfile_bounds → sourceProfile_bounds` (recv. `251`); `134 sourceProfile_smooth_at → sourceProfile_smooth_at` (recv. `271`); `142 sourceProfile_gradient_ne → sourceProfile_gradient_ne` (recv. `310`) [adapted]; `202 sourceProfile_residual → sourceProfile_residual` (recv. `649`) [adapted]; `325 sourceProfile_superparabolic → sourceProfile_superparabolic` (recv. `808`) [adapted]
- Inlined/renamed donor step: `formal/SodaCan/Background/Providers/KnownSingularIrregularity/Irregularity.lean:96` `normalized_irregular` → `origin_irregular_unit` (recv. `1231`).
- Inlined/renamed donor step: `formal/SodaCan/Background/Providers/KnownSingularIrregularity/Irregularity.lean:126` `origin_irregular` → `origin_irregular_unit` (recv. `1231`).
-/

@[expose] public section

namespace PParabolic.Examples.SodaCan.LowExponentClassification

noncomputable def pStar (n : ℕ) : ℝ := 2 * (n : ℝ) / ((n : ℝ) + 1)

private theorem pStar_lt_two {n : ℕ} (hn : 2 ≤ n) : pStar n < 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold pStar
  apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
  nlinarith

private theorem pStar_lt_n {n : ℕ} (hn : 2 ≤ n) : pStar n < (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold pStar
  apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
  calc
    2 * (n : ℝ) = (n : ℝ) * 2 := by ring
    _ < (n : ℝ) * ((n : ℝ) + 1) :=
      mul_lt_mul_of_pos_left (by linarith) hn0

namespace KnownSingularIrregularity

open PParabolic
open Set Filter MeasureTheory
open scoped Topology ContDiff

/-- The two original parameter alternatives in BB26 Proposition 1.4. -/
def OriginalBranch (n : ℕ) (p l : ℝ) : Prop :=
  (p < 2 * (n : ℝ) / ((n : ℝ) + 1) ∧ l ≤ p) ∨
    (2 * (n : ℝ) / ((n : ℝ) + 1) ≤ p ∧
      l < ((n : ℝ) - p) * (2 - p) / (p - 1))

/-- Proof-bearing source parameters. Profile and datum carriers below are
indexed by this record so invalid exponents and branch values are excluded. -/
structure ProfileParameters (n : ℕ) (p : Exponent) (l : ℝ) : Prop where
  dimension : 2 ≤ n
  exponent_lt_two : p.val < 2
  length_pos : 0 < l
  branch : OriginalBranch n p.val l

 /-- The source similarity exponent, only for an actual singular exponent below two. -/
noncomputable def beta (p : Exponent) (_hp2 : p.val < 2) : ℝ := 1 / (2 - p.val)

/-- The source residual coefficient, indexed by the exact BB26 parameter range. -/
noncomputable def delta {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) : ℝ :=
  (n : ℝ) - p.val - beta p P.exponent_lt_two * l * (p.val - 1)

theorem beta_pos {p : Exponent} (_hp2 : p.val < 2) : 0 < beta p _hp2 := by
  unfold beta
  exact one_div_pos.mpr (by linarith)

theorem delta_pos_iff {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) :
    0 < delta P ↔ l < ((n : ℝ) - p.val) * (2 - p.val) / (p.val - 1) := by
  have hp1 : 1 < p.val := p.one_lt
  have hp2 := P.exponent_lt_two
  have hden : 0 < 2 - p.val := by linarith
  have hpden : 0 < p.val - 1 := by linarith
  unfold delta beta
  constructor
  · intro h
    have h0 : 1 / (2 - p.val) * l * (p.val - 1) < (n : ℝ) - p.val := by linarith
    have h' := mul_lt_mul_of_pos_right h0 hden
    have h'' : l * (p.val - 1) < ((n : ℝ) - p.val) * (2 - p.val) := by
      field_simp at h'
      nlinarith [h']
    exact (lt_div_iff₀ hpden).2 h''
  · intro h
    have h' := (lt_div_iff₀ hpden).mp h
    have h'' : l / (2 - p.val) * (p.val - 1) < (n : ℝ) - p.val := by
      calc
        l / (2 - p.val) * (p.val - 1) = (l * (p.val - 1)) / (2 - p.val) := by ring
        _ < (n : ℝ) - p.val := (div_lt_iff₀ hden).2 h'
    have h''' : 1 / (2 - p.val) * l * (p.val - 1) < (n : ℝ) - p.val := by
      calc
        1 / (2 - p.val) * l * (p.val - 1) = l / (2 - p.val) * (p.val - 1) := by ring
        _ < (n : ℝ) - p.val := h''
    exact sub_pos.mpr h'''

theorem critical_lt_bound_iff {n : ℕ} {p : Exponent} :
    p.val < ((n : ℝ) - p.val) * (2 - p.val) / (p.val - 1) ↔
      p.val < 2 * (n : ℝ) / ((n : ℝ) + 1) := by
  have hp1 : 1 < p.val := p.one_lt
  have hpden : 0 < p.val - 1 := by linarith
  have hnden : 0 < (n : ℝ) + 1 := by positivity
  rw [lt_div_iff₀ hpden, lt_div_iff₀ hnden]
  constructor <;> intro h <;> nlinarith

theorem source_branch_forces_l_le_p {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) : l ≤ p.val := by
  rcases P.branch with hfirst | hsecond
  · exact hfirst.2
  · have hcutoff : ((n : ℝ) - p.val) * (2 - p.val) / (p.val - 1) ≤ p.val := by
      by_contra hn
      have hrev : p.val < ((n : ℝ) - p.val) * (2 - p.val) / (p.val - 1) := lt_of_not_ge hn
      have hcrit : p.val < 2 * (n : ℝ) / ((n : ℝ) + 1) :=
        (critical_lt_bound_iff (n := n) (p := p)).mp hrev
      linarith
    exact hsecond.2.le.trans hcutoff

theorem source_branch_forces_delta_pos {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) : 0 < delta P := by
  apply (delta_pos_iff P).2
  rcases P.branch with hfirst | hsecond
  · have hcutoff : p.val < ((n : ℝ) - p.val) * (2 - p.val) / (p.val - 1) :=
      (critical_lt_bound_iff (n := n) (p := p)).mpr hfirst.1
    exact hfirst.2.trans_lt hcutoff
  · exact hsecond.2

/-- The positive amplitude solving the exact residual balance equation. -/
noncomputable def amplitude {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) : ℝ :=
  (delta P * (beta p P.exponent_lt_two * l) ^ (p.val - 1) /
    beta p P.exponent_lt_two) ^ (1 / (2 - p.val))

theorem amplitude_pos {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) (hdelta : 0 < delta P) : 0 < amplitude P := by
  have hp2 := P.exponent_lt_two
  have hl := P.length_pos
  unfold amplitude
  apply Real.rpow_pos_of_pos
  apply div_pos
  · exact mul_pos hdelta (Real.rpow_pos_of_pos (mul_pos (beta_pos hp2) hl) _)
  · exact beta_pos hp2

theorem amplitude_balance {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) (hdelta : 0 < delta P) :
    amplitude P ^ (p.val - 2) * delta P * (beta p P.exponent_lt_two * l) ^ (p.val - 1) =
      beta p P.exponent_lt_two := by
  have hden : 0 < 2 - p.val := sub_pos.mpr P.exponent_lt_two
  let A : ℝ := delta P * (beta p P.exponent_lt_two * l) ^ (p.val - 1) /
    beta p P.exponent_lt_two
  have hA : 0 < A := by
    dsimp [A]
    exact div_pos (mul_pos hdelta
      (Real.rpow_pos_of_pos (mul_pos (beta_pos P.exponent_lt_two) P.length_pos) _))
      (beta_pos P.exponent_lt_two)
  have hC : amplitude P = A ^ (1 / (2 - p.val)) := by rfl
  have hpow : amplitude P ^ (p.val - 2) = A⁻¹ := by
    rw [hC, (Real.rpow_mul hA.le _ _).symm]
    have hexp : (1 / (2 - p.val)) * (p.val - 2) = -1 := by
      have he : p.val - 2 = -(2 - p.val) := by ring
      rw [he]
      field_simp [ne_of_gt hden]
    rw [hexp, Real.rpow_neg hA.le, Real.rpow_one]
  rw [hpow]
  dsimp [A]
  have hfactor : delta P * (beta p P.exponent_lt_two * l) ^ (p.val - 1) ≠ 0 := ne_of_gt
    (mul_pos hdelta (Real.rpow_pos_of_pos
      (mul_pos (beta_pos P.exponent_lt_two) P.length_pos) _))
  have hbase : (beta p P.exponent_lt_two * l) ^ (p.val - 1) ≠ 0 := ne_of_gt
    (Real.rpow_pos_of_pos (mul_pos (beta_pos P.exponent_lt_two) P.length_pos) _)
  field_simp [hfactor, hbase]

/-- The source profile, in separated radial-time form. -/
noncomputable def sourceProfile {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) (z : Space n × ℝ) : ℝ :=
  amplitude P * Irregularity.profile
    (beta p P.exponent_lt_two * l) l 1 0 z

private noncomputable def sourcePhi {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) (z : Space n × ℝ) : ℝ :=
  Irregularity.phi (beta p P.exponent_lt_two * l) l
    (spatialLength z.1) z.2

private theorem sourceCan_bounds {n : ℕ} {l : ℝ} (hl : 0 < l)
    {z : Space n × ℝ} (hz : z ∈ Examples.cuspDomain (n := n) l 1) :
    0 < -z.2 ∧ 0 < spatialLength z.1 ∧ -z.2 < spatialLength z.1 ^ l := by
  change 0 < -z.2 ∧ -z.2 < 1 * spatialLength z.1 ^ l ∧
    1 * spatialLength z.1 ^ l < 1 at hz
  have hr : 0 < spatialLength z.1 := by
    by_contra hnot
    have hzero : spatialLength z.1 = 0 :=
      le_antisymm (le_of_not_gt hnot) (Real.sqrt_nonneg _)
    have htime := hz.2.1
    rw [hzero, Real.zero_rpow hl.ne'] at htime
    linarith
  exact ⟨hz.1, hr, by simpa only [one_mul] using hz.2.1⟩

/-- On positive-radius, negative-time points this is the literal BB26
quotient profile. -/
theorem sourceProfile_eq_source_formula_at_pos {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) {z : Space n × ℝ}
    (hr : 0 < spatialLength z.1) (hs : 0 < -z.2) :
    sourceProfile P z = amplitude P *
      ((-z.2 / spatialLength z.1 ^ l) ^ beta p P.exponent_lt_two) := by
  have hratio : (-z.2 / spatialLength z.1 ^ l) ^ beta p P.exponent_lt_two =
      (-z.2) ^ (beta p P.exponent_lt_two) *
        spatialLength z.1 ^ (-(beta p P.exponent_lt_two * l)) := by
    calc
      _ = (-z.2) ^ beta p P.exponent_lt_two /
          (spatialLength z.1 ^ l) ^ beta p P.exponent_lt_two :=
        Real.div_rpow hs.le (Real.rpow_nonneg hr.le l) _
      _ = (-z.2) ^ beta p P.exponent_lt_two /
          spatialLength z.1 ^ (l * beta p P.exponent_lt_two) := by
        rw [← Real.rpow_mul hr.le]
      _ = (-z.2) ^ beta p P.exponent_lt_two *
          spatialLength z.1 ^ (-(l * beta p P.exponent_lt_two)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hr.le]
      _ = _ := by congr 2; ring
  rw [sourceProfile, Irregularity.profile, Irregularity.radial,
    Irregularity.phi, hratio]
  congr 1
  rw [show (beta p P.exponent_lt_two * l) / l = beta p P.exponent_lt_two by
    field_simp [P.length_pos.ne']]
  ring

/-- The source profile is positive and strictly below its coefficient in the
open can. -/
theorem sourceProfile_bounds {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) {z : Space n × ℝ}
    (hz : z ∈ Examples.cuspDomain (n := n) l 1) :
    0 < sourceProfile P z ∧ sourceProfile P z < amplitude P := by
  have hδ := source_branch_forces_delta_pos P
  have hC := amplitude_pos P hδ
  have hb := sourceCan_bounds P.length_pos hz
  have hratio : 0 < -z.2 / spatialLength z.1 ^ l := by
    exact div_pos hb.1 (Real.rpow_pos_of_pos hb.2.1 l)
  have hratio1 : -z.2 / spatialLength z.1 ^ l < 1 :=
    (div_lt_one (Real.rpow_pos_of_pos hb.2.1 l)).mpr hb.2.2
  have hpow0 : 0 < (-z.2 / spatialLength z.1 ^ l) ^ beta p P.exponent_lt_two :=
    Real.rpow_pos_of_pos hratio _
  have hpow1 : (-z.2 / spatialLength z.1 ^ l) ^ beta p P.exponent_lt_two < 1 :=
    Real.rpow_lt_one hratio.le hratio1 (beta_pos P.exponent_lt_two)
  rw [sourceProfile_eq_source_formula_at_pos P hb.2.1 (by linarith)]
  exact ⟨mul_pos hC hpow0,
    (mul_lt_mul_of_pos_left hpow1 hC).trans_eq (by ring)⟩

/-- The source profile is smooth at every positive-radius, negative-time point. -/
theorem sourceProfile_smooth_at {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) {z : Space n × ℝ}
    (hr : 0 < spatialLength z.1) (ht : 0 < -z.2) :
    ContDiffAt ℝ 2 (sourceProfile P) z := by
  exact contDiffAt_const.mul
    (Irregularity.profile_contDiffAt_two (beta p P.exponent_lt_two * l) l 1 0 hr ht)

private theorem sourceProfile_testSpatialGradient_eq_radial {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) {x : Space n} {t : ℝ}
    (hr : 0 < spatialLength x) (ht : 0 < -t) :
    Equation.LocalEnergy.Weak.testSpatialGradient (sourceProfile P) (x, t) =
      Equation.Internal.radialSliceGradient
        (fun r => amplitude P * Irregularity.radial
          (beta p P.exponent_lt_two * l) l 1 0 r t) x := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (sourceProfile P) (x, t)
      (FunctionSpaces.Internal.basisVec i, 0) =
    fderiv ℝ
      (fun y : Space n => amplitude P * Irregularity.radial
        (beta p P.exponent_lt_two * l) l 1 0 (spatialLength y) t) x
      (FunctionSpaces.Internal.basisVec i)
  let e : Space n → Space n × ℝ := fun y => (y, t)
  have he : HasFDerivAt e
      ((ContinuousLinearMap.id ℝ (Space n)).prod 0) x := by
    simpa [e] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hprof := (sourceProfile_smooth_at P (z := (x, t)) hr ht).differentiableAt
    (by norm_num)
  rw [show (fun y : Space n => amplitude P * Irregularity.radial
      (beta p P.exponent_lt_two * l) l 1 0 (spatialLength y) t) =
        (sourceProfile P) ∘ e from rfl]
  rw [fderiv_comp x hprof he.differentiableAt]
  have hederiv : fderiv ℝ e x =
      (ContinuousLinearMap.id ℝ (Space n)).prod 0 := by
    simp [e, DifferentiableAt.fderiv_prodMk]
  rw [hederiv]
  rfl

/-- The source spatial gradient is nonzero throughout the open can. -/
theorem sourceProfile_gradient_ne {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) {z : Space n × ℝ}
    (hr : 0 < spatialLength z.1) (ht : 0 < -z.2) :
    Equation.LocalEnergy.Weak.testSpatialGradient (sourceProfile P) z ≠ 0 := by
  have hγ : 0 < beta p P.exponent_lt_two * l :=
    mul_pos (beta_pos P.exponent_lt_two) P.length_pos
  rw [sourceProfile_testSpatialGradient_eq_radial P hr ht]
  let f : ℝ → ℝ := fun r => amplitude P * Irregularity.radial
    (beta p P.exponent_lt_two * l) l 1 0 r z.2
  have hf : ContDiffAt ℝ 1 f (spatialLength z.1) := by
    change ContDiffAt ℝ 1
      (fun r => amplitude P * Irregularity.radial
        (beta p P.exponent_lt_two * l) l 1 0 r z.2) (spatialLength z.1)
    exact (contDiffAt_const.mul (Irregularity.radial_contDiffAt_two
      (beta p P.exponent_lt_two * l) l 1 0 z.2 hr)).of_le
        (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hslice := Equation.Internal.radialSliceGradient_eq f z.1 hr
    (hf.differentiableAt (by norm_num))
  rw [hslice]
  have hPhi : 0 < Irregularity.phi (beta p P.exponent_lt_two * l) l
      (spatialLength z.1) z.2 := by
    dsimp [Irregularity.phi]
    exact mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hr _)
  have hderiv : deriv f (spatialLength z.1) =
      -amplitude P * (beta p P.exponent_lt_two * l) *
        Irregularity.phi (beta p P.exponent_lt_two * l) l
          (spatialLength z.1) z.2 / spatialLength z.1 := by
    have hbase := (Irregularity.radial_derivative
      (beta p P.exponent_lt_two * l) l 1 0 z.2 hr).deriv
    rw [show f = fun r => amplitude P * Irregularity.radial
      (beta p P.exponent_lt_two * l) l 1 0 r z.2 by rfl,
      deriv_const_mul_field, hbase]
    ring
  have hcoef : deriv f (spatialLength z.1) / spatialLength z.1 ≠ 0 := by
    rw [hderiv]
    apply div_ne_zero
    · apply div_ne_zero
      · exact mul_ne_zero (mul_ne_zero
          (neg_ne_zero.mpr (amplitude_pos P
            (source_branch_forces_delta_pos P)).ne') hγ.ne') hPhi.ne'
      · exact (ne_of_gt hr)
    · exact (ne_of_gt hr)
  have hx : HilbertVec.ofVec z.1 ≠ 0 := by
    intro hx
    have hz0 : spatialLength z.1 = 0 := by
      rw [Analysis.spatialLength_eq_norm, hx, norm_zero]
    exact hr.ne' hz0
  exact smul_ne_zero hcoef hx

private theorem sourceProfile_radial_divergence {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) {x : Space n} {t : ℝ}
    (hr : 0 < spatialLength x) (ht : 0 < -t) :
    Equation.spatialDivergence
      (fun y => Equation.pFlux p (Equation.Internal.radialSliceGradient
        (fun r => amplitude P * Irregularity.radial
          (beta p P.exponent_lt_two * l) l 1 0 r t) y)) x =
      -amplitude P ^ (p.val - 1) *
        Irregularity.A n p.val (beta p P.exponent_lt_two * l) *
        spatialLength x ^ (-p.val) *
        Irregularity.phi (beta p P.exponent_lt_two * l) l
          (spatialLength x) t ^ (p.val - 1) := by
  let γ := beta p P.exponent_lt_two * l
  let r := spatialLength x
  let Φ := Irregularity.phi γ l r t
  let f : ℝ → ℝ := fun s => amplitude P * Irregularity.radial γ l 1 0 s t
  have hγ : 0 < γ := by dsimp [γ]; exact mul_pos (beta_pos P.exponent_lt_two) P.length_pos
  have hC : 0 < amplitude P := amplitude_pos P (source_branch_forces_delta_pos P)
  have hΦ : 0 < Φ := by dsimp [Φ, Irregularity.phi, r]; positivity
  have hfCD : ContDiffAt ℝ 2 f r := by
    simpa [f, γ, r] using contDiffAt_const.mul
      (Irregularity.radial_contDiffAt_two γ l 1 0 t hr)
  have hf1 : ContDiffAt ℝ 1 f r := hfCD.of_le (by norm_num)
  have hradDeriv : ContDiffAt ℝ 1 (deriv f) r :=
    hfCD.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have h2deriv : HasDerivAt (deriv f) (deriv (deriv f) r) r :=
    (hradDeriv.differentiableAt (by norm_num)).hasDerivAt
  have hfirstBase := Irregularity.radial_derivative γ l 1 0 t hr
  have hfirstValue : deriv f r = -amplitude P * γ * Φ / r := by
    calc
      deriv f r = amplitude P * deriv (fun s => Irregularity.radial γ l 1 0 s t) r := by
        change deriv (fun s => amplitude P * Irregularity.radial γ l 1 0 s t) r = _
        rw [deriv_const_mul_field]
      _ = amplitude P * (-γ * Φ / r) := by simpa [Φ, r] using congrArg (fun q => amplitude P * q) hfirstBase.deriv
      _ = _ := by ring
  have hfirstFun : deriv f = fun s => amplitude P *
      deriv (fun q => Irregularity.radial γ l 1 0 q t) s := by
    funext s
    change deriv (fun q => amplitude P * Irregularity.radial γ l 1 0 q t) s = _
    rw [deriv_const_mul_field]
  have hsecondBase := Irregularity.radial_second γ l 1 0 t hr
  have hsecondValue : deriv (deriv f) r =
      amplitude P * γ * (γ + 1) * Φ / r ^ 2 := by
    rw [hfirstFun]
    rw [deriv_const_mul_field, hsecondBase]
    simp only [Φ, r]
    ring
  have hderivNe : deriv f r ≠ 0 := by
    rw [hfirstValue]
    have hpos : 0 < amplitude P * γ * Φ / r := div_pos (mul_pos (mul_pos hC hγ) hΦ) hr
    have hneg : -amplitude P * γ * Φ / r < 0 := by
      calc
        -amplitude P * γ * Φ / r = -(amplitude P * γ * Φ / r) := by ring
        _ < 0 := neg_neg_of_pos hpos
    exact ne_of_lt hneg
  have hdiv := Equation.spatialDivergence_pFlux_radial_local p hf1 hr h2deriv hderivNe
  have hbracket : (p.val - 1) * deriv (deriv f) r +
      ((n : ℝ) - 1) * deriv f r / r =
        -γ * ((n : ℝ) - p.val - (p.val - 1) * γ) * amplitude P * Φ / r ^ 2 := by
    rw [hfirstValue, hsecondValue]
    field_simp [ne_of_gt hr]
    ring
  have habs : |deriv f r| = amplitude P * γ * Φ / r := by
    rw [hfirstValue]
    have hpos : 0 < amplitude P * γ * Φ / r := div_pos (mul_pos (mul_pos hC hγ) hΦ) hr
    rw [show -amplitude P * γ * Φ / r = -(amplitude P * γ * Φ / r) by ring,
      abs_neg, abs_of_pos hpos]
  have hCpow : amplitude P ^ (p.val - 2) * amplitude P =
      amplitude P ^ (p.val - 1) := by
    calc
      _ = amplitude P ^ (p.val - 2) * amplitude P ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = amplitude P ^ ((p.val - 2) + 1) := by rw [← Real.rpow_add hC]
      _ = _ := by congr 1; ring
  have hγpow : γ ^ (p.val - 2) * γ = γ ^ (p.val - 1) := by
    calc
      _ = γ ^ (p.val - 2) * γ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = γ ^ ((p.val - 2) + 1) := by rw [← Real.rpow_add hγ]
      _ = _ := by congr 1; ring
  have hΦpow : Φ ^ (p.val - 2) * Φ = Φ ^ (p.val - 1) := by
    calc
      _ = Φ ^ (p.val - 2) * Φ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = Φ ^ ((p.val - 2) + 1) := by rw [← Real.rpow_add hΦ]
      _ = _ := by congr 1; ring
  have hrpow : r ^ (p.val - 2) * r ^ (2 : ℕ) = r ^ p.val := by
    rw [← Real.rpow_natCast r 2]
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have htarget : (amplitude P * γ * Φ / r) ^ (p.val - 2) *
      (-γ * ((n : ℝ) - p.val - (p.val - 1) * γ) * amplitude P * Φ / r ^ 2) =
      -amplitude P ^ (p.val - 1) * Irregularity.A n p.val γ *
        r ^ (-p.val) * Φ ^ (p.val - 1) := by
    rw [Real.div_rpow (mul_nonneg (mul_nonneg hC.le hγ.le) hΦ.le) hr.le,
      Real.mul_rpow (mul_nonneg hC.le hγ.le) hΦ.le,
      Real.mul_rpow hC.le hγ.le]
    dsimp [Irregularity.A]
    rw [Real.rpow_neg hr.le]
    have hcombine :
        amplitude P ^ (p.val - 2) * γ ^ (p.val - 2) * Φ ^ (p.val - 2) /
            r ^ (p.val - 2) *
          (-γ * ((n : ℝ) - p.val - (p.val - 1) * γ) * amplitude P * Φ / r ^ 2) =
        -((n : ℝ) - p.val - (p.val - 1) * γ) *
          (amplitude P ^ (p.val - 2) * amplitude P) *
          (γ ^ (p.val - 2) * γ) * (Φ ^ (p.val - 2) * Φ) /
          (r ^ (p.val - 2) * r ^ 2) := by
      field_simp [ne_of_gt hr]
    rw [hcombine, hCpow, hγpow, hΦpow]
    change -((n : ℝ) - p.val - (p.val - 1) * γ) * amplitude P ^ (p.val - 1) *
        γ ^ (p.val - 1) * Φ ^ (p.val - 1) /
          (r ^ (p.val - 2) * r ^ 2) =
      -amplitude P ^ (p.val - 1) * (γ ^ (p.val - 1) *
        ((n : ℝ) - p.val - (p.val - 1) * γ)) *
          (r ^ p.val)⁻¹ * Φ ^ (p.val - 1)
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hr (p.val - 2)),
      ne_of_gt (mul_pos (Real.rpow_pos_of_pos hr (p.val - 2)) (sq_pos_of_pos hr)),
      ne_of_gt (Real.rpow_pos_of_pos hr p.val)]
    simpa only [neg_div] using congrArg
      (fun q : ℝ => -((n : ℝ) - p.val - (p.val - 1) * γ) / q) hrpow
  calc
    _ = |deriv f r| ^ (p.val - 2) *
        ((p.val - 1) * deriv (deriv f) r + ((n : ℝ) - 1) * deriv f r / r) := by
      simpa [r] using hdiv
    _ = _ := by rw [habs, hbracket, htarget]

private theorem sourceProfile_contDiffAt_testSpatialGradient {n : ℕ}
    {f : Space n × ℝ → ℝ} {z : Space n × ℝ}
    (hfd : ContDiffAt ℝ 2 f z) :
    ContDiffAt ℝ 1 (Equation.LocalEnergy.Weak.testSpatialGradient f) z := by
  have hfd' : ContDiffAt ℝ 1 (fderiv ℝ f) z :=
    hfd.fderiv_right (m := 1) (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hcoords : ContDiffAt ℝ 1
      (fun y : Space n × ℝ => fun i : Fin n =>
        fderiv ℝ f y (FunctionSpaces.Internal.basisVec i, 0)) z := by
    apply contDiffAt_pi.mpr
    intro i
    exact hfd'.clm_apply contDiffAt_const
  change ContDiffAt ℝ 1
    (HilbertVec.ofVecL n ∘ fun y : Space n × ℝ => fun i : Fin n =>
      fderiv ℝ f y (FunctionSpaces.Internal.basisVec i, 0)) z
  exact ((HilbertVec.ofVecL n).contDiff.contDiffAt.comp z hcoords)

private theorem sourceProfile_pFlux_contDiffAt_nonzero {n : ℕ} (p : Exponent)
    (v : HilbertVec n) (hv : v ≠ 0) :
    ContDiffAt ℝ 1 (Equation.pFlux p) v := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsq : ContDiffAt ℝ 1 (fun y : HilbertVec n => ‖y‖ ^ 2) v :=
    (contDiff_norm_sq ℝ).contDiffAt
  let a : ℝ := (p.val - 2) / 2
  have hpow : ContDiffAt ℝ 1
      (fun y : HilbertVec n => (‖y‖ ^ 2) ^ a) v := by
    have hvpow : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn.ne'
    exact (Real.contDiffAt_rpow_const_of_ne hvpow).comp v hsq
  have hsmul : ContDiffAt ℝ 1
      (fun y : HilbertVec n => (‖y‖ ^ 2) ^ a • y) v :=
    hpow.smul contDiffAt_id
  have heq : (fun y : HilbertVec n => (‖y‖ ^ 2) ^ ((p.val - 2) / 2) • y) =
      Equation.pFlux p := by
    funext y
    have hpow : (‖y‖ ^ 2) ^ ((p.val - 2) / 2) = ‖y‖ ^ (p.val - 2) := by
      rw [← Real.rpow_natCast_mul (norm_nonneg y)]
      congr 1
      ring
    simp only [Equation.pFlux]
    rw [hpow]
  rw [← heq]
  exact hsmul

private theorem sourceSpaceTimeDivergence_eq_slice {n : ℕ}
    {F : Space n × ℝ → HilbertVec n} {x : Space n} {t : ℝ}
    (hF : ContDiffAt ℝ 1 F (x, t)) :
    Equation.Internal.spaceTimeSpatialDivergence F (x, t) =
      Equation.spatialDivergence (fun y : Space n => F (y, t)) x := by
  have hcomp (i : Fin n) :
      fderiv ℝ (fun y : Space n => F (y, t) i) x
          (FunctionSpaces.Internal.basisVec i) =
        fderiv ℝ (fun z : Space n × ℝ => F z i) (x, t)
          (FunctionSpaces.Internal.basisVec i, 0) := by
    let e : Space n → Space n × ℝ := fun y => (y, t)
    have he : HasFDerivAt e
        ((ContinuousLinearMap.id ℝ (Space n)).prod 0) x := by
      simpa [e] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have hFiCD : ContDiffAt ℝ 1
        (fun z : Space n × ℝ => F z i) (x, t) := by
      change ContDiffAt ℝ 1
        (Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i ∘ F) (x, t)
      exact (((Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i).contDiff).contDiffAt.comp
        (x, t) hF)
    have hFi : DifferentiableAt ℝ (fun z : Space n × ℝ => F z i) (x, t) :=
      hFiCD.differentiableAt (by norm_num)
    rw [show (fun y : Space n => F (y, t) i) =
        (fun z : Space n × ℝ => F z i) ∘ e from rfl]
    rw [fderiv_comp x hFi he.differentiableAt]
    have hederiv : fderiv ℝ e x =
        (ContinuousLinearMap.id ℝ (Space n)).prod 0 := by
      simp [e, DifferentiableAt.fderiv_prodMk]
    rw [hederiv]
    rfl
  simp only [Equation.Internal.spaceTimeSpatialDivergence, Equation.spatialDivergence]
  apply Finset.sum_congr rfl
  intro i hi
  exact (hcomp i).symm

private theorem sourceProfile_flux_divergence_eq_radial {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) {x : Space n} {t : ℝ}
    (hr : 0 < spatialLength x) (ht : 0 < -t) :
    Equation.Internal.spaceTimeSpatialDivergence
      (fun y => Equation.pFlux p
        (Equation.LocalEnergy.Weak.testSpatialGradient (sourceProfile P) y)) (x, t) =
      Equation.spatialDivergence
        (fun y => Equation.pFlux p
          (Equation.Internal.radialSliceGradient
            (fun r => amplitude P * Irregularity.radial
              (beta p P.exponent_lt_two * l) l 1 0 r t) y)) x := by
  let F : Space n × ℝ → HilbertVec n := fun y => Equation.pFlux p
    (Equation.LocalEnergy.Weak.testSpatialGradient (sourceProfile P) y)
  have hprof : ContDiffAt ℝ 2 (sourceProfile P) (x, t) :=
    sourceProfile_smooth_at P (z := (x, t)) hr ht
  have hgrad := sourceProfile_contDiffAt_testSpatialGradient hprof
  have hgradne : Equation.LocalEnergy.Weak.testSpatialGradient (sourceProfile P) (x, t) ≠ 0 :=
    sourceProfile_gradient_ne P (z := (x, t)) hr ht
  have hF : ContDiffAt ℝ 1 F (x, t) := by
    change ContDiffAt ℝ 1
      (Equation.pFlux p ∘ Equation.LocalEnergy.Weak.testSpatialGradient (sourceProfile P)) (x, t)
    exact (sourceProfile_pFlux_contDiffAt_nonzero p _ hgradne).comp (x, t) hgrad
  have hjoint := sourceSpaceTimeDivergence_eq_slice hF
  have hlength : Continuous (fun y : Space n => spatialLength y) :=
    Analysis.continuous_spatialLength
  have hnear : ∀ᶠ y : Space n in 𝓝 x, 0 < spatialLength y :=
    hlength.continuousAt.eventually (Ioi_mem_nhds hr)
  have hcoordinate (i : Fin n) :
      (fun y : Space n => F (y, t) i) =ᶠ[𝓝 x]
        (fun y => Equation.pFlux p
          (Equation.Internal.radialSliceGradient
            (fun r => amplitude P * Irregularity.radial
              (beta p P.exponent_lt_two * l) l 1 0 r t) y) i) := by
    filter_upwards [hnear] with y hy
    simp only [F]
    rw [sourceProfile_testSpatialGradient_eq_radial P hy ht]
  have hslice : Equation.spatialDivergence (fun y => F (y, t)) x =
      Equation.spatialDivergence
        (fun y => Equation.pFlux p
          (Equation.Internal.radialSliceGradient
            (fun r => amplitude P * Irregularity.radial
              (beta p P.exponent_lt_two * l) l 1 0 r t) y)) x := by
    unfold Equation.spatialDivergence
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun L : Space n →L[ℝ] ℝ => L (FunctionSpaces.Internal.basisVec i))
      (hcoordinate i).fderiv_eq
  change Equation.Internal.spaceTimeSpatialDivergence F (x, t) = _
  rw [hjoint]
  exact hslice

private theorem sourceProfile_timeDerivative {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) {x : Space n} {t : ℝ}
    (hr : 0 < spatialLength x) (ht : 0 < -t) :
    Equation.LocalEnergy.Weak.testTimeDerivative (sourceProfile P) (x, t) =
      -amplitude P * beta p P.exponent_lt_two *
        Irregularity.phi (beta p P.exponent_lt_two * l) l
          (spatialLength x) t / (-t) := by
  let γ := beta p P.exponent_lt_two * l
  let e : ℝ → Space n × ℝ := fun s => (x, s)
  have he : HasDerivAt e (0, 1) t := by
    simpa [e] using (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hprof := (sourceProfile_smooth_at P (z := (x, t)) hr ht).differentiableAt
    (by norm_num)
  have hcomp := hprof.hasFDerivAt.comp_hasDerivAt t he
  have hcompDeriv : deriv (fun s => sourceProfile P (x, s)) t =
      Equation.LocalEnergy.Weak.testTimeDerivative (sourceProfile P) (x, t) := hcomp.deriv
  have hslice : (fun s => sourceProfile P (x, s)) =
      (fun s => amplitude P * Irregularity.radial γ l 1 0
        (spatialLength x) s) := by
    funext s
    rfl
  have hbase := (Irregularity.radial_time γ l 1 0 (spatialLength x) ht).deriv
  have hγdiv : γ / l = beta p P.exponent_lt_two := by
    dsimp [γ]
    field_simp [P.length_pos.ne']
  calc
    Equation.LocalEnergy.Weak.testTimeDerivative (sourceProfile P) (x, t) =
        deriv (fun s => sourceProfile P (x, s)) t := hcompDeriv.symm
    _ = amplitude P *
        deriv (fun s => Irregularity.radial γ l 1 0 (spatialLength x) s) t := by
      rw [hslice, deriv_const_mul_field]
    _ = _ := by rw [hbase, hγdiv]; ring

/-- The native classical residual of the source profile vanishes at `l=p`. -/
theorem sourceProfile_residual {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) (hlp : l = p.val) {z : Space n × ℝ}
    (hz : z ∈ Examples.cuspDomain (n := n) l 1) :
    Equation.classicalResidual p (sourceProfile P) z = 0 := by
  have hb := sourceCan_bounds P.length_pos hz
  let r := spatialLength z.1
  let s := -z.2
  let Φ := Irregularity.phi (beta p P.exponent_lt_two * l) l r z.2
  have hdiv := sourceProfile_flux_divergence_eq_radial P hb.2.1 hb.1
  have hlap := sourceProfile_radial_divergence P hb.2.1 hb.1
  have htime := sourceProfile_timeDerivative P hb.2.1 hb.1
  rw [Equation.classicalResidual, htime, hdiv, hlap]
  simp only [sub_eq_add_neg, neg_mul, neg_neg]
  have hδ := source_branch_forces_delta_pos P
  have hbalance := amplitude_balance P hδ
  have hC := amplitude_pos P hδ
  have hβ : 0 < beta p P.exponent_lt_two := beta_pos P.exponent_lt_two
  have hγ : 0 < beta p P.exponent_lt_two * l := mul_pos hβ P.length_pos
  have hΦ : 0 < Φ := by
    dsimp [Φ, Irregularity.phi, r]
    exact mul_pos (Real.rpow_pos_of_pos hb.1 _) (Real.rpow_pos_of_pos hb.2.1 _)
  have hγdiv : (beta p P.exponent_lt_two * l) / l = beta p P.exponent_lt_two := by
    field_simp [P.length_pos.ne']
  have hγeq : beta p P.exponent_lt_two * l = beta p P.exponent_lt_two * p.val :=
    congrArg (fun x : ℝ => beta p P.exponent_lt_two * x) hlp
  have hδeq : delta P =
      (n : ℝ) - p.val - (beta p P.exponent_lt_two * p.val) * (p.val - 1) := by
    simp [delta, hγeq]
  have hγneg : -(beta p P.exponent_lt_two * l) =
      -(beta p P.exponent_lt_two * p.val) := congrArg Neg.neg hγeq
  have hs : 0 < s := by dsimp [s]; linarith
  have hratio : s * r ^ (-p.val) * Φ ^ (p.val - 2) = 1 := by
    have hΦeq : Φ = s ^ beta p P.exponent_lt_two *
        r ^ (-(beta p P.exponent_lt_two * p.val)) := by
      dsimp [Φ, s, r, Irregularity.phi]
      rw [hγdiv, hγneg]
    rw [hΦeq, Real.mul_rpow (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hb.2.1.le _),
      ← Real.rpow_mul hs.le, ← Real.rpow_mul hb.2.1.le]
    have htimeExp : 1 + beta p P.exponent_lt_two * (p.val - 2) = 0 := by
      have hden : 0 < 2 - p.val := sub_pos.mpr P.exponent_lt_two
      dsimp [beta]
      field_simp [ne_of_gt hden]
      ring
    have hradExp : -p.val +
        (-(beta p P.exponent_lt_two * p.val) * (p.val - 2)) = 0 := by
      have hden : 0 < 2 - p.val := sub_pos.mpr P.exponent_lt_two
      dsimp [beta]
      field_simp [ne_of_gt hden]
      ring_nf
    calc
      _ = (s ^ (1 : ℝ) * s ^ (beta p P.exponent_lt_two * (p.val - 2))) *
          (r ^ (-p.val) * r ^ (-(beta p P.exponent_lt_two * p.val) * (p.val - 2))) := by
        rw [Real.rpow_one]
        ring
      _ = s ^ (1 + beta p P.exponent_lt_two * (p.val - 2)) *
          r ^ (-p.val + (-(beta p P.exponent_lt_two * p.val) * (p.val - 2))) := by
        rw [← Real.rpow_add hs, ← Real.rpow_add hb.2.1]
      _ = 1 := by rw [htimeExp, hradExp, Real.rpow_zero, Real.rpow_zero]; ring
  have hCpow : amplitude P ^ (p.val - 1) =
      amplitude P * amplitude P ^ (p.val - 2) := by
    calc
      _ = amplitude P ^ ((p.val - 2) + 1) := by congr 1; ring
      _ = amplitude P ^ (p.val - 2) * amplitude P ^ (1 : ℝ) :=
        Real.rpow_add hC _ _
      _ = _ := by rw [Real.rpow_one]; ring
  have hΦpow : Φ ^ (p.val - 1) = Φ * Φ ^ (p.val - 2) := by
    calc
      _ = Φ ^ ((p.val - 2) + 1) := by congr 1; ring
      _ = Φ ^ (p.val - 2) * Φ ^ (1 : ℝ) := Real.rpow_add hΦ _ _
      _ = _ := by rw [Real.rpow_one]; ring
  have hA : Irregularity.A n p.val (beta p P.exponent_lt_two * l) =
      (beta p P.exponent_lt_two * l) ^ (p.val - 1) * delta P := by
    dsimp [Irregularity.A]
    rw [hδeq, hγeq]
    ring
  have hfactor :
      -amplitude P * beta p P.exponent_lt_two * Φ / (-z.2) +
        amplitude P * amplitude P ^ (p.val - 2) *
          (beta p P.exponent_lt_two * l) ^ (p.val - 1) * delta P *
          (spatialLength z.1) ^ (-p.val) * (Φ * Φ ^ (p.val - 2)) =
      amplitude P * Φ / (-z.2) *
        (-beta p P.exponent_lt_two +
          amplitude P ^ (p.val - 2) * delta P *
            (beta p P.exponent_lt_two * l) ^ (p.val - 1) *
            ((-z.2) * (spatialLength z.1) ^ (-p.val) * Φ ^ (p.val - 2))) := by
    have htime_ne : z.2 ≠ 0 := by linarith
    field_simp [ne_of_gt hb.1, htime_ne]
    ring_nf
  dsimp [s, r] at hratio
  have hzero :
      -amplitude P * beta p P.exponent_lt_two * Φ / s +
        amplitude P ^ (p.val - 1) * Irregularity.A n p.val
          (beta p P.exponent_lt_two * l) * r ^ (-p.val) * Φ ^ (p.val - 1) = 0 := by
    rw [hA, hCpow, hΦpow]
    calc
      _ = (-amplitude P * beta p P.exponent_lt_two * Φ / (-z.2) +
        amplitude P * amplitude P ^ (p.val - 2) *
          (beta p P.exponent_lt_two * l) ^ (p.val - 1) * delta P *
          (spatialLength z.1) ^ (-p.val) * (Φ * Φ ^ (p.val - 2))) := by
            dsimp [s, r]
            ring
      _ = amplitude P * Φ / (-z.2) *
        (-beta p P.exponent_lt_two + amplitude P ^ (p.val - 2) * delta P *
          (beta p P.exponent_lt_two * l) ^ (p.val - 1) *
          ((-z.2) * (spatialLength z.1) ^ (-p.val) * Φ ^ (p.val - 2))) := hfactor
      _ = 0 := by
        rw [hratio, hbalance]
        ring_nf
  have htime_ne : z.2 ≠ 0 := by linarith
  convert hzero using 1
  dsimp [s, r, Φ]
  field_simp [ne_of_gt hb.1, htime_ne]
  ring_nf

/-- The endpoint profile gives a native continuous weak supersolution on the
unit can. -/
theorem sourceProfile_weak_supersolution {n : ℕ} (hn : 2 ≤ n)
    {p : Exponent} {l : ℝ} (P : ProfileParameters n p l)
    (hlp : l = p.val) :
    IsWeakSupersolution p (Examples.cuspDomain (n := n) l 1)
      (sourceProfile P) := by
  let U := Examples.cuspDomain (n := n) l 1
  let f := sourceProfile P
  have hopen := (Examples.sodaCan_geometry_all_parameters
    hn l 1 P.length_pos (by norm_num)).1
  have hregular : ∀ y ∈ U, ContDiffAt ℝ 1 f y := by
    intro y hy
    obtain ⟨ht, hr, _⟩ := sourceCan_bounds P.length_pos hy
    exact (sourceProfile_smooth_at P (z := y) hr ht).of_le (by norm_num)
  have hflux : ∀ y ∈ U, ContDiffAt ℝ 1
      (fun z => Equation.pFlux p
        (Equation.LocalEnergy.Weak.testSpatialGradient f z)) y := by
    intro y hy
    obtain ⟨ht, hr, _⟩ := sourceCan_bounds P.length_pos hy
    have hprof := sourceProfile_smooth_at P (z := y) hr ht
    have hgrad := sourceProfile_contDiffAt_testSpatialGradient hprof
    change ContDiffAt ℝ 1
      (Equation.pFlux p ∘ Equation.LocalEnergy.Weak.testSpatialGradient f) y
    exact ((sourceProfile_pFlux_contDiffAt_nonzero p _
      (sourceProfile_gradient_ne P hr ht)).comp y hgrad)
  have hsign : ∀ᵐ y ∂volume.restrict U,
      0 ≤ Equation.LocalEnergy.Weak.testTimeDerivative f y -
        ∑ i : Fin n,
          fderiv ℝ (fun x : Space n => Equation.pFlux p
            (Equation.LocalEnergy.Weak.testSpatialGradient f (x, y.2)) i)
            y.1 (FunctionSpaces.Internal.basisVec i) := by
    apply (ae_restrict_iff' hopen.measurableSet).2
    filter_upwards with y
    intro hy
    have hres := sourceProfile_residual P hlp hy
    rw [Equation.classicalResidual] at hres
    rw [sourceSpaceTimeDivergence_eq_slice (hflux y hy)] at hres
    simpa only [Equation.spatialDivergence] using hres.symm.le
  have hweakWith := Equation.smooth_to_weak_supersolution
    p U hopen f hregular hflux hsign
  exact (Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p U hopen f).mpr
    ⟨Equation.LocalEnergy.Weak.testSpatialGradient f, hweakWith⟩

/-- The endpoint profile is superparabolic by the native continuous-weak
bridge. -/
theorem sourceProfile_superparabolic {n : ℕ} (hn : 2 ≤ n)
    {p : Exponent} {l : ℝ} (P : ProfileParameters n p l)
    (hlp : l = p.val) :
    IsSuperparabolic p (Examples.cuspDomain (n := n) l 1)
      (fun z => (sourceProfile P z : EReal)) := by
  let U := Examples.cuspDomain (n := n) l 1
  let f := sourceProfile P
  have hopen := (Examples.sodaCan_geometry_all_parameters
    hn l 1 P.length_pos (by norm_num)).1
  have hcont : ContinuousOn f U := by
    intro z hz
    obtain ⟨ht, hr, _⟩ := sourceCan_bounds P.length_pos hz
    exact (sourceProfile_smooth_at P (z := z) hr ht).continuousAt.continuousWithinAt
  exact Boundary.Internal.Comparison.continuous_weak_supersolution_is_superparabolic
    hn p U hopen f hcont (sourceProfile_weak_supersolution hn P hlp)

noncomputable def boundaryRatio {n : ℕ} {p : Exponent} {l : ℝ}
    (_P : ProfileParameters n p l) (z : Space n × ℝ) : ℝ :=
  max 0 (min 1 (-z.2 / spatialLength z.1 ^ l))

noncomputable def boundaryFormula {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) (z : Space n × ℝ) : ℝ :=
  amplitude P * (1 - spatialLength z.1) +
    amplitude P * spatialLength z.1 *
      (boundaryRatio P z) ^ beta p P.exponent_lt_two

private theorem source_radius_nonneg {n : ℕ} (x : Space n) :
    0 ≤ spatialLength x := by
  rw [Analysis.spatialLength_eq_norm]
  exact norm_nonneg _

/-- A continuous datum on the complete normalized-can boundary, matching the
source profile on the past boundary. -/
noncomputable def boundaryDatum {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) :
    frontier (Examples.cuspDomain (n := n) l 1) → ℝ :=
  fun ξ => boundaryFormula P ξ.1

private theorem boundaryRatio_bounds {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) (z : Space n × ℝ) :
    0 ≤ boundaryRatio P z ∧ boundaryRatio P z ≤ 1 := by
  dsimp [boundaryRatio]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem boundaryRatio_pow_bounds {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) (z : Space n × ℝ) :
    0 ≤ boundaryRatio P z ^ beta p P.exponent_lt_two ∧
      boundaryRatio P z ^ beta p P.exponent_lt_two ≤ 1 := by
  obtain ⟨hq0, hq1⟩ := boundaryRatio_bounds P z
  exact ⟨Real.rpow_nonneg hq0 _,
    Real.rpow_le_one hq0 hq1 (beta_pos P.exponent_lt_two).le⟩

private theorem boundaryRatio_eq_raw_of_closed {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) {z : Space n × ℝ}
    (hz : z ∈ closure (Examples.cuspDomain (n := n) l 1))
    (hr : 0 < spatialLength z.1) :
    boundaryRatio P z = -z.2 / spatialLength z.1 ^ l := by
  have hclosed := (Examples.sodaCan_geometry_all_parameters
    P.dimension l 1 P.length_pos (by norm_num)).2.2.2.1 z hz
  have hden : 0 < spatialLength z.1 ^ l := Real.rpow_pos_of_pos hr l
  have hraw0 : 0 ≤ -z.2 / spatialLength z.1 ^ l := div_nonneg hclosed.1 hden.le
  have hraw1 : -z.2 / spatialLength z.1 ^ l ≤ 1 := by
    apply (div_le_one hden).2
    have hradius := hclosed.2.2
    have hpow : spatialLength z.1 ^ l ≤ 1 := Real.rpow_le_one
      (source_radius_nonneg z.1) hradius P.length_pos.le
    have htime := hclosed.2.1
    nlinarith [hpow]
  simp [boundaryRatio, max_eq_right hraw0, min_eq_right hraw1]

/-- On each past frontier point, the datum is the source profile. -/
theorem boundaryDatum_past {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) {ξ : frontier (Examples.cuspDomain (n := n) l 1)}
    (ht : ξ.1.2 < 0) :
    boundaryDatum P ξ = sourceProfile P ξ.1 := by
  have hfaces := Examples.cuspDomain_frontier_faces_all_parameters
    P.dimension l 1 P.length_pos (by norm_num) ξ.1 ξ.2
  have hclosed := (Examples.sodaCan_geometry_all_parameters
    P.dimension l 1 P.length_pos (by norm_num)).2.2.2.1 ξ.1
    (frontier_subset_closure ξ.2)
  rcases hfaces.1 with htop | hrest
  · exact (ne_of_lt ht (by linarith [htop])).elim
  · rcases hrest with hbottom | hlateral
    · have hr : 0 < spatialLength ξ.1.1 := by
        by_contra hnot
        have hzero : spatialLength ξ.1.1 = 0 :=
          le_antisymm (le_of_not_gt hnot) (Real.sqrt_nonneg _)
        have hz0 := hfaces.2 hzero
        have : ξ.1.2 = 0 := by simpa using congrArg Prod.snd hz0
        linarith
      have hs : 0 < -ξ.1.2 := by linarith
      have hratio : -ξ.1.2 / spatialLength ξ.1.1 ^ l = 1 := by
        have hb : -ξ.1.2 = spatialLength ξ.1.1 ^ l := by
          simpa only [one_mul] using hbottom
        rw [hb, div_self (ne_of_gt (Real.rpow_pos_of_pos hr l))]
      have hprofile := sourceProfile_eq_source_formula_at_pos P hr hs
      have hclip : boundaryRatio P ξ.1 = 1 := by
        rw [boundaryRatio, hratio]
        norm_num
      change boundaryFormula P ξ.1 = sourceProfile P ξ.1
      rw [boundaryFormula, hclip, hprofile, hratio]
      simp
      ring
    · have hr : 0 < spatialLength ξ.1.1 := by
        have hθ : spatialLength ξ.1.1 ^ l = 1 := by simpa using hlateral
        by_contra hnot
        have hzero : spatialLength ξ.1.1 = 0 :=
          le_antisymm (le_of_not_gt hnot) (source_radius_nonneg ξ.1.1)
        rw [hzero, Real.zero_rpow P.length_pos.ne'] at hθ
        norm_num at hθ
      have hrpow : spatialLength ξ.1.1 ^ l = 1 := by simpa using hlateral
      have hradone : spatialLength ξ.1.1 = 1 := by
        by_contra hne
        have hr0 : 0 ≤ spatialLength ξ.1.1 := source_radius_nonneg ξ.1.1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h := Real.rpow_lt_rpow hr0 hlt P.length_pos
          rw [hrpow, Real.one_rpow] at h
          linarith
        · have h := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) hgt P.length_pos
          rw [hrpow, Real.one_rpow] at h
          linarith
      have hratio : -ξ.1.2 / spatialLength ξ.1.1 ^ l = -ξ.1.2 := by
        rw [hrpow, div_one]
      have hclip : boundaryRatio P ξ.1 = -ξ.1.2 := by
        have hraw0 : 0 ≤ -ξ.1.2 := hclosed.1
        have hraw1 : -ξ.1.2 ≤ 1 := by
          have htime := hclosed.2.1
          rw [hrpow] at htime
          simpa using htime
        simp [boundaryRatio, hratio, max_eq_right hraw0, min_eq_right hraw1]
      have hprofile := sourceProfile_eq_source_formula_at_pos P hr (by linarith)
      change boundaryFormula P ξ.1 = sourceProfile P ξ.1
      rw [boundaryFormula, hclip, hprofile, hradone]
      simp [Real.one_rpow]

private theorem clippedBoundaryFormula_continuousAt {n : ℕ} (C l β : ℝ)
    (hl : 0 ≤ l) (hβ : 0 ≤ β) {z : Space n × ℝ}
    (hr : 0 < spatialLength z.1) :
    ContinuousAt (fun w : Space n × ℝ =>
      C * (1 - spatialLength w.1) + C * spatialLength w.1 *
        (max 0 (min 1 (-w.2 / spatialLength w.1 ^ l))) ^ β) z := by
  have hrad : ContinuousAt (fun w : Space n × ℝ => spatialLength w.1) z :=
    (Analysis.continuous_spatialLength.comp continuous_fst).continuousAt
  have hden : ContinuousAt (fun w : Space n × ℝ => spatialLength w.1 ^ l) z :=
    (Real.continuous_rpow_const hl).continuousAt.comp hrad
  have hquot : ContinuousAt (fun w : Space n × ℝ =>
      -w.2 / spatialLength w.1 ^ l) z :=
    continuous_snd.neg.continuousAt.div hden
      (ne_of_gt (Real.rpow_pos_of_pos hr l))
  have hclip : ContinuousAt (fun w : Space n × ℝ =>
      max 0 (min 1 (-w.2 / spatialLength w.1 ^ l))) z :=
    continuousAt_const.max (continuousAt_const.min hquot)
  have hpow : ContinuousAt (fun w : Space n × ℝ =>
      (max 0 (min 1 (-w.2 / spatialLength w.1 ^ l))) ^ β) z :=
    (Real.continuous_rpow_const hβ).continuousAt.comp hclip
  exact (continuousAt_const.mul (continuousAt_const.sub hrad)).add
    ((continuousAt_const.mul hrad).mul hpow)

private theorem boundaryFormula_continuousAt_of_pos {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) {z : Space n × ℝ}
    (hr : 0 < spatialLength z.1) : ContinuousAt (boundaryFormula P) z := by
  unfold boundaryFormula boundaryRatio
  exact clippedBoundaryFormula_continuousAt (amplitude P) l
    (beta p P.exponent_lt_two) P.length_pos.le
    (beta_pos P.exponent_lt_two).le hr

private theorem boundaryDatum_origin {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l)
    (h0 : (0 : Space n × ℝ) ∈ frontier (Examples.cuspDomain (n := n) l 1)) :
    boundaryDatum P ⟨0, h0⟩ = amplitude P := by
  change boundaryFormula P 0 = amplitude P
  simp [boundaryFormula, boundaryRatio,
    Analysis.spatialLength_eq_norm, HilbertVec.ofVec,
    Real.zero_rpow P.length_pos.ne', Real.zero_rpow (beta_pos P.exponent_lt_two).ne']

private theorem boundaryDatum_continuousAt_origin {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l)
    (h0 : (0 : Space n × ℝ) ∈ frontier (Examples.cuspDomain (n := n) l 1)) :
    ContinuousAt (boundaryDatum P) ⟨0, h0⟩ := by
  let ξ₀ : frontier (Examples.cuspDomain (n := n) l 1) := ⟨0, h0⟩
  let R : frontier (Examples.cuspDomain (n := n) l 1) → ℝ := fun ξ => spatialLength ξ.1.1
  have hradCont : Continuous R :=
    (Analysis.continuous_spatialLength.comp continuous_fst).comp continuous_subtype_val
  have hrad : Tendsto R (𝓝 ξ₀) (𝓝 0) := by
    have hR0 : R ξ₀ = 0 := by
      change spatialLength 0 = 0
      rw [Analysis.spatialLength_eq_norm]
      simp [HilbertVec.ofVec]
    simpa only [hR0] using (hradCont.continuousAt (x := ξ₀)).tendsto
  have hterm : Tendsto (fun ξ : frontier (Examples.cuspDomain (n := n) l 1) =>
      R ξ * boundaryRatio P ξ.1 ^ beta p P.exponent_lt_two)
      (𝓝 ξ₀) (𝓝 0) := by
    apply squeeze_zero
    · intro ξ
      have hRnonneg : 0 ≤ R ξ := source_radius_nonneg ξ.1.1
      exact mul_nonneg hRnonneg (boundaryRatio_pow_bounds P ξ.1).1
    · intro ξ
      calc
        R ξ * boundaryRatio P ξ.1 ^ beta p P.exponent_lt_two ≤ R ξ * 1 :=
          mul_le_mul_of_nonneg_left (boundaryRatio_pow_bounds P ξ.1).2
            (source_radius_nonneg ξ.1.1)
        _ = R ξ := by simp [R]
    · exact hrad
  have hfirst : Tendsto (fun ξ : frontier (Examples.cuspDomain (n := n) l 1) => amplitude P * (1 - R ξ))
      (𝓝 ξ₀) (𝓝 (amplitude P)) := by
    have hC : Tendsto (fun _ : frontier (Examples.cuspDomain (n := n) l 1) => amplitude P)
        (𝓝 ξ₀) (𝓝 (amplitude P)) := tendsto_const_nhds
    have h1 : Tendsto (fun _ : frontier (Examples.cuspDomain (n := n) l 1) => (1 : ℝ))
        (𝓝 ξ₀) (𝓝 1) := tendsto_const_nhds
    simpa using hC.mul (h1.sub hrad)
  have hsecond : Tendsto (fun ξ : frontier (Examples.cuspDomain (n := n) l 1) => amplitude P *
      (R ξ * boundaryRatio P ξ.1 ^ beta p P.exponent_lt_two))
      (𝓝 ξ₀) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hterm
  have hfun : boundaryDatum P = fun ξ : frontier
      (Examples.cuspDomain (n := n) l 1) => amplitude P * (1 - R ξ) +
        amplitude P * (R ξ * boundaryRatio P ξ.1 ^ beta p P.exponent_lt_two) := by
    funext ξ
    simp [boundaryDatum, boundaryFormula, R]
    ring_nf
  rw [ContinuousAt]
  change Tendsto (boundaryDatum P) (𝓝 ξ₀)
    (𝓝 (boundaryDatum P ⟨0, h0⟩))
  rw [boundaryDatum_origin P h0, hfun]
  simpa using hfirst.add hsecond

set_option maxHeartbeats 2000000
/-- The boundary datum is continuous on the whole frontier. -/
theorem boundaryDatum_continuous {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) : Continuous (boundaryDatum P) := by
  rw [continuous_iff_continuousAt]
  intro ξ
  by_cases hzero : spatialLength ξ.1.1 = 0
  · have h0 := Examples.sodaCan_geometry_all_parameters
      P.dimension l 1 P.length_pos (by norm_num)
    have hfront : (0 : Space n × ℝ) ∈ frontier (Examples.cuspDomain (n := n) l 1) :=
      h0.2.2.2.2
    have hz := Examples.cuspDomain_frontier_faces_all_parameters
      P.dimension l 1 P.length_pos (by norm_num) ξ.1 ξ.2
    have hval := hz.2 hzero
    have heq : ξ = ⟨0, hfront⟩ := Subtype.ext hval
    subst ξ
    exact boundaryDatum_continuousAt_origin P hfront
  · have hr : 0 < spatialLength ξ.1.1 :=
      lt_of_le_of_ne (source_radius_nonneg ξ.1.1) (Ne.symm hzero)
    convert (boundaryFormula_continuousAt_of_pos P (z := ξ.1) hr).comp
      continuous_subtype_val.continuousAt using 1
    rfl

set_option maxHeartbeats 200000

noncomputable def boundaryDatumMap {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) :
    ContinuousMap (frontier (Examples.cuspDomain (n := n) l 1)) ℝ :=
  ⟨boundaryDatum P, boundaryDatum_continuous P⟩

/-- Every lower-Perron competitor lies below the endpoint source profile at
past interior points, by the sealed comparison-before theorem. -/
theorem lowerPerron_le_sourceProfile {n : ℕ} (hn : 2 ≤ n)
    {p : Exponent} {l : ℝ} (P : ProfileParameters n p l)
    (hlp : l = p.val) {z : Space n × ℝ}
    (hz : z ∈ Examples.cuspDomain (n := n) l 1) (ht : z.2 < 0) :
    lowerPerronEnvelope p (Examples.cuspDomain (n := n) l 1)
      (boundaryDatumMap P) z ≤ (sourceProfile P z : EReal) := by
  let U := Examples.cuspDomain (n := n) l 1
  let f := boundaryDatumMap P
  obtain ⟨hopen, hbounded, hne, _hclosure, _hfront⟩ :=
    Examples.sodaCan_geometry_all_parameters hn l 1 P.length_pos (by norm_num)
  have hsuper := sourceProfile_superparabolic hn P hlp
  change (⨆ v : lowerPerronClass p U f, v.1 z) ≤ _
  apply iSup_le
  intro v
  have hboundary : ∀ ξ ∈ frontier U, ξ.2 < 0 →
      Filter.limsup (fun w => v.1 w) (𝓝[U] ξ) ≠ ⊤ ∧
        Filter.limsup (fun w => v.1 w) (𝓝[U] ξ) ≤
          Filter.liminf (fun w => (sourceProfile P w : EReal)) (𝓝[U] ξ) ∧
        Filter.liminf (fun w => (sourceProfile P w : EReal)) (𝓝[U] ξ) ≠ ⊥ := by
    intro ξ hξ hξt
    have hdatum : Filter.limsup (fun w => v.1 w) (𝓝[U] ξ) ≤ (f ⟨ξ, hξ⟩ : EReal) := by
      simpa [f] using v.2.2.2 ⟨ξ, hξ⟩
    have hdatum' : Filter.limsup (fun w => v.1 w) (𝓝[U] ξ) ≤
        (boundaryDatum P ⟨ξ, hξ⟩ : EReal) := by
      simpa [f, boundaryDatumMap] using hdatum
    have hNe : NeBot (𝓝[U] ξ) :=
      mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hξ)
    have hzero : ξ ≠ 0 := by
      intro he
      have : ξ.2 = 0 := by simpa using congrArg Prod.snd he
      linarith
    have hfaces := Examples.cuspDomain_frontier_faces_all_parameters
      hn l 1 P.length_pos (by norm_num) ξ hξ
    have hr : 0 < spatialLength ξ.1 := by
      by_contra hnot
      have hrad0 : spatialLength ξ.1 = 0 :=
        le_antisymm (le_of_not_gt hnot) (source_radius_nonneg ξ.1)
      exact hzero (hfaces.2 hrad0)
    have hs : 0 < -ξ.2 := by linarith
    have hboundaryValue : boundaryDatum P ⟨ξ, hξ⟩ = sourceProfile P ξ :=
      boundaryDatum_past P hξt
    have hlim0 : Tendsto (fun w => (sourceProfile P w : EReal))
        (𝓝[U] ξ) (𝓝 (sourceProfile P ξ : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp
        ((sourceProfile_smooth_at P hr hs).continuousAt.continuousWithinAt)
    have hlim : Tendsto (fun w => (sourceProfile P w : EReal))
        (𝓝[U] ξ) (𝓝 (boundaryDatum P ⟨ξ, hξ⟩ : EReal)) := by
      simpa only [hboundaryValue] using hlim0
    have htrace : Filter.liminf (fun w => (sourceProfile P w : EReal))
        (𝓝[U] ξ) = boundaryDatum P ⟨ξ, hξ⟩ :=
      @Filter.Tendsto.liminf_eq EReal (Space n × ℝ) inferInstance inferInstance inferInstance
        (𝓝[U] ξ) (fun w => (sourceProfile P w : EReal))
        (boundaryDatum P ⟨ξ, hξ⟩ : EReal) hNe hlim
    refine ⟨ne_top_of_le_ne_top (EReal.coe_ne_top (boundaryDatum P ⟨ξ, hξ⟩)) hdatum',
      ?_, ?_⟩
    · rw [htrace]
      exact hdatum'
    · rw [htrace]
      exact EReal.coe_ne_bot _
  have hcompare := Manuscript.SodaCan.comparison_before
    (show 1 ≤ n by omega) p U hopen hne hbounded 0
    (fun w => (sourceProfile P w : EReal)) v.1 hsuper v.2.1 hboundary
  exact hcompare z hz ht

private noncomputable def sourceCurve {n : ℕ} (l : ℝ)
    (e : Space n) (s : ℝ) : Space n × ℝ :=
  (s • e, -s ^ (l + 1))

private theorem sourceCurve_radius {n : ℕ} {l : ℝ} {e : Space n}
    (he : spatialLength e = 1) {s : ℝ} (hs : 0 ≤ s) :
    spatialLength (sourceCurve l e s).1 = s := by
  rw [sourceCurve, Analysis.spatialLength_eq_norm,
    show HilbertVec.ofVec (s • e) = s • HilbertVec.ofVec e by simp,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hs,
    ← Analysis.spatialLength_eq_norm, he, mul_one]

private theorem sourceCurve_mem {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) {e : Space n}
    (he : spatialLength e = 1) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    sourceCurve l e s ∈ Examples.cuspDomain (n := n) l 1 := by
  have hpowid : s ^ (l + 1) = s ^ l * s := by
    rw [show l + 1 = l + (1 : ℝ) by ring, Real.rpow_add hs, Real.rpow_one]
  have hpow : 0 < s ^ l := Real.rpow_pos_of_pos hs l
  have htime : s ^ (l + 1) < s ^ l := by
    rw [hpowid]
    calc
      s ^ l * s < s ^ l * 1 := mul_lt_mul_of_pos_left hs1 hpow
      _ = s ^ l := by ring
  change 0 < -(sourceCurve l e s).2 ∧
    -(sourceCurve l e s).2 < 1 * spatialLength (sourceCurve l e s).1 ^ l ∧
      1 * spatialLength (sourceCurve l e s).1 ^ l < 1
  rw [sourceCurve_radius he hs.le, sourceCurve]
  simp only [neg_neg]
  exact ⟨Real.rpow_pos_of_pos hs (l + 1), by simpa only [one_mul] using htime,
    by simpa only [one_mul] using Real.rpow_lt_one hs.le hs1 P.length_pos⟩

private theorem sourceCurve_continuous {n : ℕ} {l : ℝ}
    (hl : 0 < l) (e : Space n) : Continuous (sourceCurve l e) := by
  have htime : Continuous (fun s : ℝ => s ^ (l + 1)) :=
    (Real.continuous_rpow_const (by linarith)).comp continuous_id
  exact (continuous_id.smul continuous_const).prodMk htime.neg

private theorem sourceCurve_tendsto {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) {e : Space n}
    (he : spatialLength e = 1) :
    Tendsto (sourceCurve l e) (𝓝[>] 0)
      (𝓝[Examples.cuspDomain (n := n) l 1] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc := sourceCurve_continuous P.length_pos e
    have hzero : sourceCurve l e 0 = 0 := by
      have hpos : 0 < l + 1 := by linarith [P.length_pos]
      simp [sourceCurve, Real.zero_rpow hpos.ne']
    simpa only [hzero] using
      (hc.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  · filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
        nhdsWithin_le_nhds] with s hs hs1
    exact sourceCurve_mem P he hs hs1

private theorem sourceProfile_curve_limit {n : ℕ} {p : Exponent} {l : ℝ}
    (P : ProfileParameters n p l) {e : Space n}
    (he : spatialLength e = 1) :
    Tendsto (fun s => (sourceProfile P (sourceCurve l e s) : EReal))
      (𝓝[>] 0) (𝓝 0) := by
  have hβ := beta_pos P.exponent_lt_two
  have hpow (a : ℝ) (ha : 0 < a) : Tendsto (fun s : ℝ => s ^ a)
      (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ => x ^ a) 0 :=
      Real.continuousAt_rpow_const 0 _ (Or.inr ha.le)
    have htendsto := hcont.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [Real.zero_rpow ha.ne'] using htendsto
  have hreal : Tendsto (fun s : ℝ => amplitude P * s ^ beta p P.exponent_lt_two)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hpow _ hβ)
  have hprofile : Tendsto (fun s : ℝ => sourceProfile P (sourceCurve l e s))
      (𝓝[>] 0) (𝓝 0) := by
    apply hreal.congr'
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
        nhdsWithin_le_nhds] with s hs hs1
    have hz := sourceCurve_mem P he hs hs1
    have hr : spatialLength (sourceCurve l e s).1 = s :=
      sourceCurve_radius he hs.le
    have hsRadius : 0 < spatialLength (sourceCurve l e s).1 := by
      rw [hr]
      exact hs
    have htime : -(sourceCurve l e s).2 = s ^ (l + 1) := by
      simp [sourceCurve]
    have htimepos : 0 < -(sourceCurve l e s).2 := by
      rw [htime]
      exact Real.rpow_pos_of_pos hs (l + 1)
    have hpowid : s ^ (l + 1) = s ^ l * s := by
      rw [show l + 1 = l + (1 : ℝ) by ring, Real.rpow_add hs, Real.rpow_one]
    have hquot : -(sourceCurve l e s).2 /
        spatialLength (sourceCurve l e s).1 ^ l = s := by
      rw [htime, hr, hpowid]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hs l)]
    rw [sourceProfile_eq_source_formula_at_pos P hsRadius htimepos, hquot]
  exact continuous_coe_real_ereal.continuousAt.tendsto.comp hprofile

/-- The source boundary datum contradicts regularity at the normalized cusp
tip when `l = p`. -/
theorem origin_irregular_unit {n : ℕ} (hn : 2 ≤ n)
    {p : Exponent} {l : ℝ} (P : ProfileParameters n p l)
    (hlp : l = p.val) :
    ¬ Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p
      (Examples.cuspDomain (n := n) l 1)
      ⟨(0 : Space n × ℝ),
        (Examples.sodaCan_geometry_all_parameters
          hn l 1 P.length_pos (by norm_num)).2.2.2.2⟩ := by
  let U := Examples.cuspDomain (n := n) l 1
  let ξ : frontier U := ⟨0,
    (Examples.sodaCan_geometry_all_parameters
      hn l 1 P.length_pos (by norm_num)).2.2.2.2⟩
  let g := boundaryDatumMap P
  intro hregular
  have hupper := hregular (-g)
  change Tendsto (upperPerronEnvelope p U (-g))
    (𝓝[U] (0 : Space n × ℝ)) (𝓝 ((-g ξ : ℝ) : EReal)) at hupper
  have hdual : lowerPerronEnvelope p U g = fun z => -upperPerronEnvelope p U (-g) z := by
    funext z
    exact Perron.SodaCan.lower_eq_neg_upper p U g z
  have hvalue : g ξ = amplitude P := by
    change boundaryDatum P ξ = amplitude P
    exact boundaryDatum_origin P ξ.2
  have hlower : Tendsto (lowerPerronEnvelope p U g)
      (𝓝[U] (0 : Space n × ℝ)) (𝓝 (amplitude P : EReal)) := by
    have hneg := hupper.neg
    rw [← hdual] at hneg
    simpa [hvalue] using hneg
  let i0 : Fin n := ⟨0, by omega⟩
  let e : Space n := Pi.single i0 1
  have he : spatialLength e = 1 := by
    simp [Analysis.spatialLength_eq_norm, e, i0, HilbertVec.ofVec]
  have hpath := sourceCurve_tendsto P he
  have hlowerPath := hlower.comp hpath
  have hprofilePath := sourceProfile_curve_limit P he
  have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      lowerPerronEnvelope p U g (sourceCurve l e s) ≤
        (sourceProfile P (sourceCurve l e s) : EReal) := by
    filter_upwards [hpath.eventually eventually_mem_nhdsWithin,
      (eventually_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s),
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
        nhdsWithin_le_nhds] with s hmem hs hs1
    have htimepos : 0 < s ^ (l + 1) := Real.rpow_pos_of_pos hs (l + 1)
    have htime : (sourceCurve l e s).2 < 0 := by
      change -(s ^ (l + 1)) < 0
      exact neg_neg_of_pos htimepos
    exact lowerPerron_le_sourceProfile hn P hlp hmem htime
  have hfalse : (amplitude P : EReal) ≤ 0 :=
    le_of_tendsto_of_tendsto hlowerPath hprofilePath hle
  exact (not_le_of_gt (EReal.coe_pos.mpr
    (amplitude_pos P (source_branch_forces_delta_pos P)))) hfalse

private theorem perronRegular_congr {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) {U V : Set (Space n × ℝ)} (hUV : U = V)
    (ξ : frontier U) (η : frontier V) (hpoint : ξ.1 = η.1) :
    Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ξ ↔
      Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p V η := by
  cases hUV
  have hξ : ξ = η := by
    apply Subtype.ext
    exact hpoint
  cases hξ
  rfl

/-- Time dilation transports normalized endpoint irregularity to every
positive height. -/
theorem origin_irregular_all_heights {n : ℕ} (hn : 2 ≤ n)
    {p : Exponent} {l θ : ℝ} (P : ProfileParameters n p l)
    (hlp : l = p.val) (hθ : 0 < θ) :
    ¬ Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p
      (Examples.cuspDomain (n := n) l θ)
      ⟨(0 : Space n × ℝ),
        (Examples.sodaCan_geometry_all_parameters
          hn l θ P.length_pos hθ).2.2.2.2⟩ := by
  let U₁ := Examples.cuspDomain (n := n) l 1
  let Uθ := Examples.cuspDomain (n := n) l θ
  have hpre : Equation.Analysis.bb26TimeDilation (1 / θ) ⁻¹' U₁ = Uθ :=
    Examples.SodaCan.cuspDomain_timeDilation_preimage hθ
  have hscale : (1 / θ : ℝ) * θ = 1 := by field_simp [hθ.ne']
  have hpre' : Equation.Analysis.bb26TimeDilation θ ⁻¹' Uθ = U₁ := by
    rw [← hpre]
    ext z
    rcases z with ⟨x, t⟩
    simp only [Set.mem_preimage]
    rw [show Equation.Analysis.bb26TimeDilation (1 / θ)
        (Equation.Analysis.bb26TimeDilation θ (x, t)) = (x, t) by
          simp only [Equation.Analysis.bb26TimeDilation]
          congr 1
          calc
            (1 / θ : ℝ) * (θ * t) = ((1 / θ : ℝ) * θ) * t := by ring
            _ = t := by rw [hscale, one_mul]]
  have hfrontθ : (0 : Space n × ℝ) ∈ frontier Uθ :=
    (Examples.sodaCan_geometry_all_parameters hn l θ P.length_pos hθ).2.2.2.2
  let ξ₁ : frontier (Equation.Analysis.bb26TimeDilation θ ⁻¹' Uθ) :=
    ⟨0, by rw [hpre']; exact
      (Examples.sodaCan_geometry_all_parameters hn l 1 P.length_pos (by norm_num)).2.2.2.2⟩
  have htransport := Examples.SodaCan.isPerronRegular_spaceTimeDilation_iff
    hn p (ne_of_lt P.exponent_lt_two) hθ Uθ ξ₁
  have hfront₁ : (0 : Space n × ℝ) ∈ frontier U₁ :=
    (Examples.sodaCan_geometry_all_parameters hn l 1 P.length_pos (by norm_num)).2.2.2.2
  have himage : Equation.Analysis.bb26TimeDilationFrontierHomeomorph
        θ hθ Uθ ξ₁ = ⟨0, hfrontθ⟩ := by
    apply Subtype.ext
    simp [ξ₁, Equation.Analysis.bb26TimeDilationFrontierHomeomorph,
      Equation.Analysis.frontierHomeomorph, Equation.Analysis.bb26TimeDilationHomeomorph,
      Equation.Analysis.bb26TimeDilation]
  intro hregular
  have hregularUnit :
      Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U₁ ⟨0, hfront₁⟩ := by
    have hregularAtMap :=
      (perronRegular_congr hn p (rfl : Uθ = Uθ) ⟨0, hfrontθ⟩
        (Equation.Analysis.bb26TimeDilationFrontierHomeomorph θ hθ Uθ ξ₁)
        (congrArg Subtype.val himage).symm).mp hregular
    have hregularPre := htransport.mpr hregularAtMap
    exact (perronRegular_congr hn p hpre' ξ₁ ⟨0, hfront₁⟩ rfl).mp hregularPre
  exact origin_irregular_unit hn P hlp hregularUnit

end KnownSingularIrregularity

/-- In the low-exponent supercritical-shape branch, v1's cited singular
regularity result applies at every positive height. -/
theorem low_above_regular {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : p.val < pStar n) {l θ : ℝ} (hl : 0 < l)
    (hlp : p.val < l) (hθ : 0 < θ) :
    PParabolic.IsRegularBoundaryPoint p
      (PParabolic.Examples.cuspDomain (n := n) l θ)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn l θ hl hθ).2.2.2.2⟩ := by
  have hp2 : p.val < 2 := hp.trans (pStar_lt_two hn)
  have hlegacy := PParabolic.Examples.SodaCan.StrictSingularEndpoint.origin_regular_singular_above
    hn p hp2 hlp hθ
  exact (PParabolic.Perron.SodaCan.sourceRegularity_iff_public hn p
    (PParabolic.Examples.cuspDomain (n := n) l θ)
    ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
      hn l θ hl hθ).2.2.2.2⟩).mp hlegacy

/-- The strict case `l < p` in the low-exponent irregularity branch follows
from the source profile already proved in PParabolic. -/
theorem low_strictly_below_irregular {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : p.val < pStar n) {l θ : ℝ} (hl : 0 < l)
    (hlp : l < p.val) (hθ : 0 < θ) :
    ¬ PParabolic.IsRegularBoundaryPoint p
      (PParabolic.Examples.cuspDomain (n := n) l θ)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn l θ hl hθ).2.2.2.2⟩ := by
  have hp2 : p.val ≠ 2 := ne_of_lt (hp.trans (pStar_lt_two hn))
  have hpn : p.val < (n : ℝ) := hp.trans (pStar_lt_n hn)
  have hnot := PParabolic.Examples.SodaCan.Irregularity.origin_irregular_all_heights
    hn p hp2 hpn hl hlp hθ
  intro hregular
  exact hnot ((PParabolic.Perron.SodaCan.sourceRegularity_iff_public hn p
    (PParabolic.Examples.cuspDomain (n := n) l θ)
    ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
      hn l θ hl hθ).2.2.2.2⟩).mp hregular)

/-- The complete low-exponent irregularity branch includes the equality case
`l = p`, proved using the source profile at the exponent threshold. -/
theorem low_at_or_below_irregular {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : p.val < pStar n)
    {l θ : ℝ} (hl : 0 < l) (hlp : l ≤ p.val) (hθ : 0 < θ) :
    ¬ PParabolic.IsRegularBoundaryPoint p
      (PParabolic.Examples.cuspDomain (n := n) l θ)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn l θ hl hθ).2.2.2.2⟩ := by
  by_cases hstrict : l < p.val
  · exact low_strictly_below_irregular hn p hp hl hstrict hθ
  · have heq : l = p.val := le_antisymm hlp (le_of_not_gt hstrict)
    let P : KnownSingularIrregularity.ProfileParameters n p l :=
      ⟨hn, hp.trans (pStar_lt_two hn), hl, Or.inl ⟨hp, hlp⟩⟩
    have hlegacy := KnownSingularIrregularity.origin_irregular_all_heights
      hn P heq hθ
    intro hregular
    exact hlegacy ((PParabolic.Perron.SodaCan.sourceRegularity_iff_public hn p
      (PParabolic.Examples.cuspDomain (n := n) l θ)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn l θ hl hθ).2.2.2.2⟩).mp hregular)

end PParabolic.Examples.SodaCan.LowExponentClassification

end
