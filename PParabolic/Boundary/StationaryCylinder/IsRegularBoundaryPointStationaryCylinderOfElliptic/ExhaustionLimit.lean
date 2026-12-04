/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Elliptic.Dirichlet.AffineLoad
public import PParabolic.Elliptic.Explicit.SquaredRadialDatum
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceLinear
public import PParabolic.Equation.Operator.SharpCoercivity
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.FunctionSpaces.Sobolev.Restriction.ZeroExtension

import PParabolic.Equation.Operator.Euler.FluxPairing
import PParabolic.Existence.Rothe.Variational.EulerDual
import PParabolic.FunctionSpaces.Sobolev.LpCoordinates
import PParabolic.FunctionSpaces.Sobolev.ZeroTracePoincare
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linarith

/-! Exhaustion limit steps for the stationary elliptic boundary proof. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic

private theorem flux_lp_norm_bound {n : ℕ}
    (p : PParabolic.Exponent) (μ : Measure (PParabolic.Space n))
    (F G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hF : MemLp F p.q μ) (hG : MemLp G p.q μ)
    (hbound : eLpNorm (fun x => PParabolic.Equation.pFlux p (F x))
        p.dual.q μ ≤ eLpNorm G p.q μ ^ (p.val - 1)) :
    ‖hF.toLp F‖ ^ (p.val - 1) ≤ ‖hG.toLp G‖ ^ (p.val - 1) := by
  let FF : Lp (PParabolic.HilbertVec n) p.q μ := hF.toLp F
  let GG : Lp (PParabolic.HilbertVec n) p.q μ := hG.toLp G
  have hbound' : eLpNorm (fun x => PParabolic.Equation.pFlux p (F x))
      (ENNReal.ofReal p.conjugate) μ ≤ eLpNorm G p.q μ ^ (p.val - 1) := by
    simpa only [PParabolic.Exponent.dual_q] using hbound
  have htop : eLpNorm G p.q μ ^ (p.val - 1) ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr p.one_lt.le) hG.eLpNorm_ne_top
  have hboundReal := ENNReal.toReal_mono htop hbound'
  have hFnorm : eLpNorm F p.q μ = ENNReal.ofReal ‖FF‖ := by
    calc
      eLpNorm F p.q μ = ENNReal.ofReal ((eLpNorm F p.q μ).toReal) :=
        (ENNReal.ofReal_toReal hF.eLpNorm_ne_top).symm
      _ = ENNReal.ofReal ‖FF‖ := by
        rw [show (eLpNorm F p.q μ).toReal = ‖FF‖ by
          simpa only [FF] using (Lp.norm_toLp F hF).symm]
  have hGnorm : eLpNorm G p.q μ = ENNReal.ofReal ‖GG‖ := by
    calc
      eLpNorm G p.q μ = ENNReal.ofReal ((eLpNorm G p.q μ).toReal) :=
        (ENNReal.ofReal_toReal hG.eLpNorm_ne_top).symm
      _ = ENNReal.ofReal ‖GG‖ := by
        rw [show (eLpNorm G p.q μ).toReal = ‖GG‖ by
          simpa only [GG] using (Lp.norm_toLp G hG).symm]
  have hrpow : 0 ≤ p.val - 1 := sub_nonneg.mpr p.one_lt.le
  have htoRealF : (ENNReal.ofReal ‖FF‖ ^ (p.val - 1)).toReal =
      ‖FF‖ ^ (p.val - 1) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hrpow]
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)
  have htoRealG : (ENNReal.ofReal ‖GG‖ ^ (p.val - 1)).toReal =
      ‖GG‖ ^ (p.val - 1) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hrpow]
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)
  rw [PParabolic.Existence.Internal.eLpNorm_pFlux μ p F, hFnorm,
    hGnorm, htoRealF, htoRealG] at hboundReal
  simpa only [FF, GG] using hboundReal

private theorem uniform_monotone_limit {n : ℕ}
    (p : PParabolic.Exponent) (hp : 2 ≤ p.val)
    (D : Set (PParabolic.Space n))
    (F V : ℕ → PParabolic.Space n → PParabolic.HilbertVec n)
    (H : PParabolic.Space n → PParabolic.HilbertVec n)
    (hF : ∀ l, MemLp (F l) p.q (volume.restrict D))
    (hH : MemLp H p.q (volume.restrict D))
    (hV : ∀ l, MemLp (V l) p.q (volume.restrict D))
    (K : ℝ) (hK : 0 ≤ K)
    (hFbound : ∀ l, ‖(hF l).toLp (F l)‖ ^ (p.val - 1) ≤ K)
    (hHbound : ‖hH.toLp H‖ ^ (p.val - 1) ≤ K)
    (hpair : ∀ l, (∫ x in D,
      inner ℝ (PParabolic.Equation.pFlux p (F l x) -
        PParabolic.Equation.pFlux p (H x)) (F l x - V l x)) = 0)
    (hVlimit : Tendsto (fun l => eLpNorm (V l - H) p.q
      (volume.restrict D)) atTop (𝓝 0)) :
    Tendsto (fun l => eLpNorm (F l - H) p.q
      (volume.restrict D)) atTop (𝓝 0) := by
  let μ := volume.restrict D
  let EF : ℕ → PParabolic.Space n → PParabolic.HilbertVec n := fun l => F l - H
  let E : ℕ → PParabolic.Space n → PParabolic.HilbertVec n := fun l => V l - H
  have hEF (l : ℕ) : MemLp (EF l) p.q μ := (hF l).sub hH
  have hE (l : ℕ) : MemLp (E l) p.q μ := (hV l).sub hH
  let Fp (l : ℕ) : Lp (PParabolic.HilbertVec n) p.q μ := (hF l).toLp (F l)
  let Hp : Lp (PParabolic.HilbertVec n) p.q μ := hH.toLp H
  let Ep (l : ℕ) : Lp (PParabolic.HilbertVec n) p.q μ := (hE l).toLp (E l)
  let DF (l : ℕ) : Lp (PParabolic.HilbertVec n) p.q μ := (hEF l).toLp (EF l)
  have hEFnorm (l : ℕ) : eLpNorm (EF l) p.q μ = ENNReal.ofReal ‖DF l‖ := by
    calc
      eLpNorm (EF l) p.q μ = ENNReal.ofReal ((eLpNorm (EF l) p.q μ).toReal) :=
        (ENNReal.ofReal_toReal (hEF l).eLpNorm_ne_top).symm
      _ = ENNReal.ofReal ‖DF l‖ := by
        rw [show (eLpNorm (EF l) p.q μ).toReal = ‖DF l‖ by
          simpa only [DF] using (Lp.norm_toLp (EF l) (hEF l)).symm]
  have hEtoReal : Tendsto (fun l => (eLpNorm (E l) p.q μ).toReal)
      atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun l => (hE l).eLpNorm_ne_top)).2 hVlimit
  have hEnorm (l : ℕ) : ‖Ep l‖ = (eLpNorm (E l) p.q μ).toReal := by
    simpa only [Ep] using (Lp.norm_toLp (E l) (hE l))
  have hEreal : Tendsto (fun l => ‖Ep l‖) atTop (𝓝 0) := by
    convert hEtoReal using 1
    ext l
    exact hEnorm l
  have hDiffIntegrable (l : ℕ) : Integrable (fun x => ‖EF l x‖ ^ p.val) μ := by
    have h := (hEF l).integrable_norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
    simpa only [p.q_toReal, EF] using h
  have hFluxFmem (l : ℕ) : MemLp (fun x =>
      PParabolic.Equation.pFlux p (F l x)) p.dual.q μ :=
    PParabolic.Equation.Internal.memLp_pFlux p (hF l)
  have hFluxHmem : MemLp (fun x =>
      PParabolic.Equation.pFlux p (H x)) p.dual.q μ :=
    PParabolic.Equation.Internal.memLp_pFlux p hH
  have hPairF (l : ℕ) : Integrable (fun x => inner ℝ
      (PParabolic.Equation.pFlux p (F l x)) (EF l x)) μ :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p (hF l) (hEF l)
  have hPairH (l : ℕ) : Integrable (fun x => inner ℝ
      (PParabolic.Equation.pFlux p (H x)) (EF l x)) μ :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p hH (hEF l)
  have hPairFE (l : ℕ) : Integrable (fun x => inner ℝ
      (PParabolic.Equation.pFlux p (F l x)) (E l x)) μ :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p (hF l) (hE l)
  have hPairHE (l : ℕ) : Integrable (fun x => inner ℝ
      (PParabolic.Equation.pFlux p (H x)) (E l x)) μ :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p hH (hE l)
  have hPairFV (l : ℕ) : Integrable (fun x => inner ℝ
      (PParabolic.Equation.pFlux p (F l x) -
        PParabolic.Equation.pFlux p (H x)) (F l x - V l x)) μ := by
    have hFV : MemLp (fun x => F l x - V l x) p.q μ := (hF l).sub (hV l)
    apply ((PParabolic.Equation.Internal.integrable_pFlux_inner p (hF l) hFV).sub
      (PParabolic.Equation.Internal.integrable_pFlux_inner p hH hFV)).congr
    filter_upwards with x
    simp only [Pi.sub_apply, inner_sub_left]
  have hPairVH (l : ℕ) : Integrable (fun x => inner ℝ
      (PParabolic.Equation.pFlux p (F l x) -
        PParabolic.Equation.pFlux p (H x)) (V l x - H x)) μ := by
    have hVH : MemLp (fun x => V l x - H x) p.q μ := (hV l).sub hH
    apply ((PParabolic.Equation.Internal.integrable_pFlux_inner p (hF l) hVH).sub
      (PParabolic.Equation.Internal.integrable_pFlux_inner p hH hVH)).congr
    filter_upwards with x
    simp only [Pi.sub_apply, inner_sub_left]
  have hMonoBound (l : ℕ) :
      (2 : ℝ) ^ (2 - p.val) * ‖DF l‖ ^ p.val ≤ 2 * K * ‖Ep l‖ := by
    have hDiffInt : Integrable (fun x => inner ℝ
        (PParabolic.Equation.pFlux p (F l x) -
          PParabolic.Equation.pFlux p (H x)) (EF l x)) μ := by
      apply ((hPairF l).sub (hPairH l)).congr
      filter_upwards with x
      change inner ℝ (PParabolic.Equation.pFlux p (F l x)) (EF l x) -
        inner ℝ (PParabolic.Equation.pFlux p (H x)) (EF l x) = _
      simp only [inner_sub_left]
    have hpoint (x : PParabolic.Space n) :
        (2 : ℝ) ^ (2 - p.val) * ‖F l x - H x‖ ^ p.val ≤
          inner ℝ (PParabolic.Equation.pFlux p (F l x) -
            PParabolic.Equation.pFlux p (H x)) (F l x - H x) :=
      PParabolic.pLaplace_strongly_monotone p hp n (F l x) (H x)
    have hmonoInt := integral_mono_ae
      ((hDiffIntegrable l).const_mul ((2 : ℝ) ^ (2 - p.val))) hDiffInt
      (Eventually.of_forall hpoint)
    have hnormPow : ‖DF l‖ ^ p.val = ∫ x in D, ‖EF l x‖ ^ p.val := by
      rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p (DF l)]
      apply integral_congr_ae
      filter_upwards [(hEF l).coeFn_toLp] with x hx
      rw [hx]
    have hmonoInt' : (2 : ℝ) ^ (2 - p.val) * ‖DF l‖ ^ p.val ≤
        ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (F l x) -
          PParabolic.Equation.pFlux p (H x)) (F l x - H x) := by
      calc
        _ = (2 : ℝ) ^ (2 - p.val) *
            (∫ x in D, ‖EF l x‖ ^ p.val) := by rw [hnormPow]
        _ = ∫ x in D, (2 : ℝ) ^ (2 - p.val) * ‖EF l x‖ ^ p.val := by
              rw [integral_const_mul]
        _ ≤ ∫ x in D, inner ℝ
            (PParabolic.Equation.pFlux p (F l x) -
              PParabolic.Equation.pFlux p (H x)) (EF l x) := by
              simpa only [μ, EF] using hmonoInt
    have hresidEq := hpair l
    have hresidBound : |∫ x in D, inner ℝ
        (PParabolic.Equation.pFlux p (F l x) -
          PParabolic.Equation.pFlux p (H x)) (E l x)| ≤ 2 * K * ‖Ep l‖ := by
      have hIntegralF : (∫ x in D, inner ℝ
          (PParabolic.Equation.pFlux p (F l x)) (E l x)) =
          ∫ x, inner ℝ (PParabolic.Equation.pFlux p (Fp l x)) (Ep l x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [(hF l).coeFn_toLp, (hE l).coeFn_toLp] with x hxF hxE
        simp only [Fp, Ep, hxF, hxE]
      have hIntegralH : (∫ x in D, inner ℝ
          (PParabolic.Equation.pFlux p (H x)) (E l x)) =
          ∫ x, inner ℝ (PParabolic.Equation.pFlux p (Hp x)) (Ep l x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hH.coeFn_toLp, (hE l).coeFn_toLp] with x hxH hxE
        simp only [Hp, Ep, hxH, hxE]
      have hboundF := PParabolic.Existence.Internal.abs_integral_pFlux_inner_le p
        (Fp l) (Ep l)
      have hboundH := PParabolic.Existence.Internal.abs_integral_pFlux_inner_le p
        Hp (Ep l)
      have hsub : (∫ x in D, inner ℝ
          (PParabolic.Equation.pFlux p (F l x) -
            PParabolic.Equation.pFlux p (H x)) (E l x)) =
          (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (F l x)) (E l x)) -
          (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (H x)) (E l x)) := by
        calc
          _ = ∫ x in D, (inner ℝ (PParabolic.Equation.pFlux p (F l x)) (E l x) -
              inner ℝ (PParabolic.Equation.pFlux p (H x)) (E l x)) := by
                apply integral_congr_ae
                filter_upwards with x
                simp only [inner_sub_left]
          _ = _ := by
                have hPairF' : Integrable (fun x => inner ℝ
                    (PParabolic.Equation.pFlux p (F l x)) (E l x))
                    (volume.restrict D) := by simpa [μ] using hPairFE l
                have hPairH' : Integrable (fun x => inner ℝ
                    (PParabolic.Equation.pFlux p (H x)) (E l x))
                    (volume.restrict D) := by simpa [μ] using hPairHE l
                exact integral_sub hPairF' hPairH'
      calc
        |∫ x in D, inner ℝ
            (PParabolic.Equation.pFlux p (F l x) -
              PParabolic.Equation.pFlux p (H x)) (E l x)|
            = |(∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (F l x)) (E l x)) -
              (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (H x)) (E l x))| := by rw [hsub]
        _ ≤ |∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (F l x)) (E l x)| +
              |∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (H x)) (E l x)| := abs_sub _ _
        _ ≤ ‖Fp l‖ ^ (p.val - 1) * ‖Ep l‖ +
              ‖Hp‖ ^ (p.val - 1) * ‖Ep l‖ := by
                rw [hIntegralF, hIntegralH]
                exact add_le_add hboundF hboundH
        _ ≤ K * ‖Ep l‖ + K * ‖Ep l‖ := by
              exact add_le_add
                (mul_le_mul_of_nonneg_right (hFbound l) (norm_nonneg _))
                (mul_le_mul_of_nonneg_right hHbound (norm_nonneg _))
        _ = 2 * K * ‖Ep l‖ := by ring
    have hpair' : (∫ x in D, inner ℝ
        (PParabolic.Equation.pFlux p (F l x) -
          PParabolic.Equation.pFlux p (H x)) (F l x - H x)) =
        ∫ x in D, inner ℝ
          (PParabolic.Equation.pFlux p (F l x) -
            PParabolic.Equation.pFlux p (H x)) (E l x) := by
      have hsplit : ∫ x in D, inner ℝ
          (PParabolic.Equation.pFlux p (F l x) -
            PParabolic.Equation.pFlux p (H x)) (F l x - H x) =
          (∫ x in D, inner ℝ
            (PParabolic.Equation.pFlux p (F l x) -
              PParabolic.Equation.pFlux p (H x)) (F l x - V l x)) +
          (∫ x in D, inner ℝ
            (PParabolic.Equation.pFlux p (F l x) -
              PParabolic.Equation.pFlux p (H x)) (V l x - H x)) := by
        have hFV' : Integrable (fun x => inner ℝ
            (PParabolic.Equation.pFlux p (F l x) -
              PParabolic.Equation.pFlux p (H x)) (F l x - V l x))
            (volume.restrict D) := by simpa [μ] using hPairFV l
        have hVH' : Integrable (fun x => inner ℝ
            (PParabolic.Equation.pFlux p (F l x) -
              PParabolic.Equation.pFlux p (H x)) (V l x - H x))
            (volume.restrict D) := by simpa [μ] using hPairVH l
        rw [← integral_add hFV' hVH']
        apply integral_congr_ae
        filter_upwards with x
        have hvec : F l x - H x = (F l x - V l x) + (V l x - H x) := by abel
        rw [hvec, inner_add_right]
      rw [hsplit]
      have hp : (∫ x in D, inner ℝ
          (PParabolic.Equation.pFlux p (F l x) -
            PParabolic.Equation.pFlux p (H x)) (F l x - V l x)) = 0 := hpair l
      rw [hp]
      simp [E]
    have hnonneg : 0 ≤ (2 : ℝ) ^ (2 - p.val) * ‖DF l‖ ^ p.val :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (norm_nonneg _) _)
    have hmonoAbs : (2 : ℝ) ^ (2 - p.val) * ‖DF l‖ ^ p.val ≤
        |∫ x in D, inner ℝ
          (PParabolic.Equation.pFlux p (F l x) -
            PParabolic.Equation.pFlux p (H x)) (E l x)| := by
      rw [hpair'] at hmonoInt'
      exact hmonoInt'.trans (le_abs_self _)
    exact hmonoAbs.trans hresidBound
  have hcpos : 0 < (2 : ℝ) ^ (2 - p.val) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hnormTendsto : Tendsto (fun l => ‖DF l‖) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      filter_upwards with l
      exact lt_of_lt_of_le ha (norm_nonneg _)
    · intro a ha
      let δ : ℝ := ((2 : ℝ) ^ (2 - p.val) * a ^ p.val) / (2 * K + 1)
      have hδ : 0 < δ := by
        dsimp [δ]
        positivity
      have hevent : ∀ᶠ l in atTop, ‖Ep l‖ < δ :=
        hEreal.eventually (Iio_mem_nhds hδ)
      filter_upwards [hevent] with l he
      by_contra hnot
      have hsmall : a ≤ ‖DF l‖ := le_of_not_gt hnot
      have hpnonneg : 0 ≤ p.val := le_of_lt p.pos
      have hpwr := Real.rpow_le_rpow (le_of_lt ha) hsmall hpnonneg
      have hleft : (2 : ℝ) ^ (2 - p.val) * a ^ p.val ≤
          (2 : ℝ) ^ (2 - p.val) * ‖DF l‖ ^ p.val :=
        mul_le_mul_of_nonneg_left hpwr (le_of_lt hcpos)
      have hright : 2 * K * ‖Ep l‖ <
          (2 : ℝ) ^ (2 - p.val) * a ^ p.val := by
        calc
          2 * K * ‖Ep l‖ < (2 * K + 1) * δ := by
            calc
              2 * K * ‖Ep l‖ ≤ 2 * K * δ :=
                mul_le_mul_of_nonneg_left (le_of_lt he) (by positivity)
              _ < (2 * K + 1) * δ := by nlinarith [hK, hδ]
          _ = (2 : ℝ) ^ (2 - p.val) * a ^ p.val := by
            dsimp [δ]
            field_simp
      exact (not_lt_of_ge (hleft.trans (hMonoBound l)) hright)
  have htargetEq (l : ℕ) : eLpNorm (F l - H) p.q μ = ENNReal.ofReal ‖DF l‖ := by
    calc
      eLpNorm (F l - H) p.q μ = ENNReal.ofReal ((eLpNorm (F l - H) p.q μ).toReal) :=
        (ENNReal.ofReal_toReal (hEF l).eLpNorm_ne_top).symm
      _ = ENNReal.ofReal ‖DF l‖ := by
        rw [show (eLpNorm (F l - H) p.q μ).toReal = ‖DF l‖ by
          simpa only [DF, EF] using (Lp.norm_toLp (EF l) (hEF l)).symm]
  have hreal := ENNReal.tendsto_ofReal hnormTendsto
  have htarget : (fun l => eLpNorm (F l - H) p.q μ) =
      (fun l => ENNReal.ofReal ‖DF l‖) := funext htargetEq
  rw [htarget]
  simpa using hreal

/-- Along the fixed cofinal stage
sequence, choose one further cofinal subsequence and one full restricted-volume
measure set on which the zero-extended stage values converge pointwise to the
fixed zero-load affine reference. The set is chosen before any Perron member or
tolerance is considered. -/
theorem exists_common_ae_exhaustion_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (huTrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D
      (PParabolic.Elliptic.squaredRadialDatum (n := n)) u)
    (m : ℕ → ℕ) (hm : StrictMono m)
    (h : ℕ → PParabolic.Space n → ℝ)
    (B : ℕ → PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hBTrace : ∀ k, PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D
      (PParabolic.Elliptic.squaredRadialDatum (n := n)) (B k))
    (hBvalue : ∀ k, (B k).toFun =ᵐ[volume.restrict D] h k)
    (hgradient : Tendsto
      (fun l => eLpNorm (fun x =>
        PParabolic.HilbertVec.ofVec ((B (m l)).grad x) -
          PParabolic.HilbertVec.ofVec (u.grad x)) p.q (volume.restrict D))
      atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ StrictMono (m ∘ σ) ∧
      ∃ E : Set (PParabolic.Space n), E ⊆ D ∧
        (∀ᵐ x ∂volume.restrict D, x ∈ E) ∧
        ∀ x ∈ E, Tendsto (fun l => h (m (σ l)) x) atTop (𝓝 (u.toFun x)) := by
  classical
  have hnpos : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) hn
  obtain ⟨C, hC, hPoincare⟩ :=
    @PParabolic.FunctionSpaces.W10pFunction.Internal.exists_zeroTrace_poincare_constant
      n ⟨Nat.ne_of_gt hnpos⟩ D hD hDb p
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  obtain ⟨zu, hzu⟩ := huTrace
  have hvalueConverges : Tendsto
      (fun l => eLpNorm (fun x => (B (m l)).toFun x - u.toFun x) p.q μ)
      atTop (𝓝 0) := by
    have hgradientReal : Tendsto
        (fun l => (eLpNorm (fun x =>
          PParabolic.HilbertVec.ofVec ((B (m l)).grad x) -
            PParabolic.HilbertVec.ofVec (u.grad x)) p.q μ).toReal)
        atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hgradient
    have hupper : Tendsto
        (fun l => C * (eLpNorm (fun x =>
          PParabolic.HilbertVec.ofVec ((B (m l)).grad x) -
            PParabolic.HilbertVec.ofVec (u.grad x)) p.q μ).toReal)
        atTop (𝓝 0) := by
      simpa [mul_comm] using hgradientReal.const_mul C
    have hvalueReal : Tendsto
        (fun l => (eLpNorm (fun x => (B (m l)).toFun x - u.toFun x)
          p.q μ).toReal) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      · intro l
        exact ENNReal.toReal_nonneg
      · intro l
        obtain ⟨zB, hzB⟩ := hBTrace (m l)
        obtain ⟨w, hwvalue, hwgrad⟩ :=
          PParabolic.FunctionSpaces.Internal.exists_w10p_sub hD p zB zu
        let d : PParabolic.FunctionSpaces.W1pFunction D p.q := {
          toFun := fun x => (B (m l)).toFun x - u.toFun x
          grad := fun x i => (B (m l)).grad x i - u.grad x i
          memLp := (B (m l)).memLp.sub u.memLp
          gradMemLp := fun i => ((B (m l)).gradMemLp i).sub (u.gradMemLp i)
          hasWeakGradient := by
            have huNeg := PParabolic.FunctionSpaces.Internal.weakGradient_smul
              (-1 : ℝ) u.hasWeakGradient
            have huNeg' : PParabolic.FunctionSpaces.HasWeakGradientOn D
                (fun x => -u.toFun x) (fun x i => -u.grad x i) := by
              simpa only [smul_eq_mul, neg_one_mul] using huNeg
            simpa only [smul_eq_mul, neg_one_mul, sub_eq_add_neg, Pi.neg_apply] using
              PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp
                hD p (B (m l)).memLp u.memLp.neg (B (m l)).gradMemLp
                (fun i => (u.gradMemLp i).neg)
                (B (m l)).hasWeakGradient huNeg'
        }
        have hdvalue : d.toFun =ᵐ[μ] w.toW1pFunction.toFun := by
          filter_upwards [hzB, hzu] with x hxB hxu
          calc
            d.toFun x = ((PParabolic.Elliptic.squaredRadialDatum x +
                zB.toW1pFunction.toFun x) -
                (PParabolic.Elliptic.squaredRadialDatum x + zu.toW1pFunction.toFun x)) := by
                  simp only [d]
                  rw [hxB, hxu]
            _ = zB.toW1pFunction.toFun x - zu.toW1pFunction.toFun x := by ring
            _ = w.toW1pFunction.toFun x := (congrFun hwvalue.symm x)
        have hwD : PParabolic.FunctionSpaces.HasWeakGradientOn D d.toFun
            w.toW1pFunction.grad :=
          PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae
            hdvalue.symm (fun _ => Filter.EventuallyEq.rfl)
            w.toW1pFunction.hasWeakGradient
        have hdgrad := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp
          p hD d.gradMemLp w.toW1pFunction.gradMemLp
          d.hasWeakGradient hwD
        have hcoords : ∀ᵐ x ∂μ, ∀ i : Fin n,
            d.grad x i = w.toW1pFunction.grad x i :=
          ae_all_iff.mpr hdgrad
        have hwgradVector :
            (fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)) =ᵐ[μ]
              (fun x => PParabolic.HilbertVec.ofVec ((B (m l)).grad x) -
                PParabolic.HilbertVec.ofVec (u.grad x)) := by
          filter_upwards [hcoords] with x hx
          calc
            PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x) =
                PParabolic.HilbertVec.ofVec (d.grad x) := by
                  apply congrArg PParabolic.HilbertVec.ofVec
                  funext i
                  exact (hx i).symm
            _ = PParabolic.HilbertVec.ofVec ((B (m l)).grad x) -
                PParabolic.HilbertVec.ofVec (u.grad x) := by
                  change PParabolic.HilbertVec.ofVecL n
                    ((B (m l)).grad x - u.grad x) = _
                  exact map_sub (PParabolic.HilbertVec.ofVecL n)
                    ((B (m l)).grad x) (u.grad x)
        have hvalueNorm := eLpNorm_congr_ae (p := p.q) hdvalue
        have hgradNorm := eLpNorm_congr_ae (p := p.q) hwgradVector
        have hP := hPoincare w
        calc
          (eLpNorm (fun x => (B (m l)).toFun x - u.toFun x) p.q μ).toReal =
              (eLpNorm w.toW1pFunction.toFun p.q μ).toReal := by
                rw [hvalueNorm]
          _ ≤ C * (eLpNorm
              (fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x))
              p.q μ).toReal := hP
          _ = C * (eLpNorm (fun x =>
              PParabolic.HilbertVec.ofVec ((B (m l)).grad x) -
                PParabolic.HilbertVec.ofVec (u.grad x)) p.q μ).toReal := by
                rw [hgradNorm]
    have hfinite : ∀ l, eLpNorm
        (fun x => (B (m l)).toFun x - u.toFun x) p.q μ ≠ ∞ := by
      intro l
      exact ((B (m l)).memLp.sub u.memLp).eLpNorm_ne_top
    exact (ENNReal.tendsto_toReal_zero_iff hfinite).mp hvalueReal
  let F : ℕ → PParabolic.Space n → ℝ := fun l x => (B (m l)).toFun x
  have hFmem : ∀ l, MemLp (F l) p.q μ := fun l => (B (m l)).memLp
  have hInMeasure : TendstoInMeasure μ F atTop u.toFun := by
    exact tendstoInMeasure_of_tendsto_eLpNorm
      (ENNReal.ofReal_pos.mpr p.pos).ne' (fun l => (hFmem l).1) u.memLp.1
      (by
        simpa only [F, Pi.sub_apply] using! hvalueConverges)
  obtain ⟨σ, hσ, hae⟩ := hInMeasure.exists_seq_tendsto_ae
  have hstageStrict : StrictMono (m ∘ σ) := hm.comp hσ
  let E : Set (PParabolic.Space n) :=
    {x | x ∈ D ∧ Tendsto (fun l => h (m (σ l)) x) atTop (𝓝 (u.toFun x))}
  have hmatching : ∀ᵐ x ∂μ, ∀ l, (B (m (σ l))).toFun x = h (m (σ l)) x :=
    ae_all_iff.mpr (fun l => hBvalue (m (σ l)))
  have hE : ∀ᵐ x ∂μ, x ∈ E := by
    filter_upwards [ae_restrict_mem hD.measurableSet, hae, hmatching]
      with x hxD hxconv hxmatch
    refine ⟨hxD, ?_⟩
    have hfun : (fun l => h (m (σ l)) x) = fun l => F (σ l) x := by
      funext l
      exact (hxmatch l).symm
    rw [hfun]
    exact hxconv
  refine ⟨σ, hσ, hstageStrict, E, ?_, hE, ?_⟩
  · intro x hx
    exact hx.1
  · intro x hx
    exact hx.2

open scoped ContDiff

/-- For the fixed matched
zero-trace tests, affine stage extensions, and smooth approximation, the
extended stage gradients converge strongly in `L^p` to the fixed zero-load
reference gradient. The flux bounds and matching tests supply the required energy and gradient identities. -/
theorem tendsto_exhaustion_gradient {n : ℕ}
    (p : PParabolic.Exponent) (hp : 2 ≤ p.val)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hu : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D (PParabolic.Elliptic.squaredRadialDatum (n := n)) 0 u)
    (G : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hGvalue : G.toFun = PParabolic.Elliptic.squaredRadialDatum)
    (hGphysical : ∀ x,
      PParabolic.HilbertVec.ofVec (G.grad x) =
        (2 : ℝ) • PParabolic.HilbertVec.ofVec x)
    (U : ℕ → Set (PParabolic.Space n))
    (hUopen : ∀ k, IsOpen (U k)) (hUsub : ∀ k, U k ⊆ D)
    (b : (k : ℕ) → PParabolic.FunctionSpaces.W1pFunction (U k) p.q)
    (hload : ∀ k, PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p (U k)
      (PParabolic.Elliptic.squaredRadialDatum (n := n)) 0 (b k))
    (B : (k : ℕ) → PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hBgradInside : ∀ k, ∀ᵐ x ∂volume.restrict D,
      x ∈ U k → PParabolic.HilbertVec.ofVec ((B k).grad x) =
        PParabolic.HilbertVec.ofVec ((b k).grad x))
    (z : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (φ : ℕ → PParabolic.Space n → ℝ) (m : ℕ → ℕ)
    (v : ℕ → PParabolic.Space n → ℝ)
    (happroxValue : u.toFun =ᵐ[volume.restrict D]
      (fun x => PParabolic.Elliptic.squaredRadialDatum x + z.toW1pFunction.toFun x))
    (hφsmooth : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (φ l))
    (hφcompact : ∀ l, HasCompactSupport (φ l))
    (hφsupport : ∀ l, tsupport (φ l) ⊆ U (m l))
    (hv : ∀ l x, v l x = PParabolic.Elliptic.squaredRadialDatum x + φ l x)
    (hgradApprox : ∀ i : Fin n, Tendsto
      (fun l => eLpNorm (fun x =>
        fderiv ℝ (φ l) x (PParabolic.FunctionSpaces.Internal.basisVec i) -
          z.toW1pFunction.grad x i) p.q (volume.restrict D)) atTop (𝓝 0))
    (q : (l : ℕ) → PParabolic.FunctionSpaces.W10pFunction (U (m l)) p.q)
    (Q : (l : ℕ) → PParabolic.FunctionSpaces.W10pFunction D p.q)
    (V : (l : ℕ) → PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hQextension : ∀ l, Q l =
      PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness
        (hoU := hUopen (m l)) (hUD := hUsub (m l)) (q l))
    (hVvalue : ∀ l x, (V l).toFun x = v l x)
    (hQgrad : ∀ l i, (fun x => (Q l).toW1pFunction.grad x i) =ᵐ[
      volume.restrict D] (fun x => (B (m l)).grad x i - (V l).grad x i))
    (henergy :
      (∀ k, eLpNorm (fun x => PParabolic.Equation.pFlux p
        (PParabolic.HilbertVec.ofVec ((B k).grad x))) p.dual.q
        (volume.restrict D) ≤
          eLpNorm (fun x : PParabolic.Space n =>
            (2 : ℝ) • PParabolic.HilbertVec.ofVec x) p.q
            (volume.restrict D) ^ (p.val - 1)) ∧
      (∀ w : PParabolic.FunctionSpaces.W1pFunction D p.q,
        PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D (PParabolic.Elliptic.squaredRadialDatum (n := n)) 0 w →
        eLpNorm (fun x => PParabolic.Equation.pFlux p
          (PParabolic.HilbertVec.ofVec (w.grad x))) p.dual.q
          (volume.restrict D) ≤
            eLpNorm (fun x : PParabolic.Space n =>
              (2 : ℝ) • PParabolic.HilbertVec.ofVec x) p.q
              (volume.restrict D) ^ (p.val - 1))) :
    Tendsto (fun l => eLpNorm (fun x =>
      PParabolic.HilbertVec.ofVec ((B (m l)).grad x) -
        PParabolic.HilbertVec.ofVec (u.grad x)) p.q (volume.restrict D))
      atTop (𝓝 0) := by
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let F : ℕ → PParabolic.Space n → PParabolic.HilbertVec n := fun l x =>
    PParabolic.HilbertVec.ofVec ((B (m l)).grad x)
  let H : PParabolic.Space n → PParabolic.HilbertVec n := fun x =>
    PParabolic.HilbertVec.ofVec (u.grad x)
  let W : ℕ → PParabolic.Space n → PParabolic.HilbertVec n := fun l x =>
    PParabolic.HilbertVec.ofVec ((V l).grad x)
  have hF : ∀ l, MemLp (F l) p.q μ := by
    intro l
    exact MemLp.of_eval_piLp (B (m l)).gradMemLp
  have hH : MemLp H p.q μ := MemLp.of_eval_piLp u.gradMemLp
  have hW : ∀ l, MemLp (W l) p.q μ := by
    intro l
    exact MemLp.of_eval_piLp (V l).gradMemLp
  let Z : PParabolic.Space n → PParabolic.HilbertVec n := fun x =>
    PParabolic.HilbertVec.ofVec (G.grad x)
  have hZ : MemLp Z p.q μ := MemLp.of_eval_piLp G.gradMemLp
  have hZphysical : eLpNorm Z p.q μ = eLpNorm
      (fun x : PParabolic.Space n => (2 : ℝ) • PParabolic.HilbertVec.ofVec x)
      p.q μ := by
    apply eLpNorm_congr_ae
    exact ae_of_all μ hGphysical
  have hFbound (l : ℕ) : ‖(hF l).toLp (F l)‖ ^ (p.val - 1) ≤
      ‖hZ.toLp Z‖ ^ (p.val - 1) := by
    have hbnd : eLpNorm (fun x => PParabolic.Equation.pFlux p (F l x))
        p.dual.q μ ≤ eLpNorm Z p.q μ ^ (p.val - 1) := by
      rw [hZphysical]
      exact henergy.1 (m l)
    exact flux_lp_norm_bound p μ (F l) Z (hF l) hZ hbnd
  have hHbound : ‖hH.toLp H‖ ^ (p.val - 1) ≤
      ‖hZ.toLp Z‖ ^ (p.val - 1) := by
    have hbnd : eLpNorm (fun x => PParabolic.Equation.pFlux p (H x))
        p.dual.q μ ≤ eLpNorm Z p.q μ ^ (p.val - 1) := by
      rw [hZphysical]
      exact henergy.2 u hu
    exact flux_lp_norm_bound p μ H Z hH hZ hbnd
  have hUgradient : ∀ᵐ x ∂μ,
      PParabolic.HilbertVec.ofVec (u.grad x) =
        PParabolic.HilbertVec.ofVec (G.grad x) +
          PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x) := by
    have hvalue : u.toFun =ᵐ[μ]
        (fun x => G.toFun x + z.toW1pFunction.toFun x) := by
      filter_upwards [happroxValue] with x hx
      simpa [hGvalue] using hx
    exact PParabolic.FunctionSpaces.Internal.weak_gradient_eq_add_of_ae_eq_add p D hD u G z hvalue
  have hTexists (l : ℕ) : ∃ T : PParabolic.FunctionSpaces.W10pFunction D p.q,
      T.toW1pFunction.toFun = φ l ∧
      T.toW1pFunction.grad = (fun x i =>
        fderiv ℝ (φ l) x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    have hderiv : ∀ t : ℝ, |deriv (fun _ : ℝ => (1 : ℝ)) t| ≤ (0 : ℝ) := by
      intro t
      simp
    obtain ⟨T, hTvalue, hTgrad⟩ :=
      PParabolic.Elliptic.Internal.Comparison.exists_w10p_compact_smooth_comp
        p hD hDb G (fun _ : ℝ => 1) contDiff_const 0 hderiv (φ l)
        (hφsmooth l) (hφcompact l) ((hφsupport l).trans (hUsub (m l)))
    refine ⟨T, ?_, ?_⟩
    · simpa using hTvalue
    · simpa using hTgrad
  choose T hTvalue hTgrad using hTexists
  have hVgradient (l : ℕ) : ∀ᵐ x ∂μ,
      PParabolic.HilbertVec.ofVec ((V l).grad x) =
        PParabolic.HilbertVec.ofVec (G.grad x) +
          PParabolic.HilbertVec.ofVec ((T l).toW1pFunction.grad x) := by
    have hvalue : (V l).toFun =ᵐ[μ]
        (fun x => G.toFun x + (T l).toW1pFunction.toFun x) := by
      filter_upwards with x
      rw [hVvalue l x, hv l x, hGvalue, hTvalue l]
    exact PParabolic.FunctionSpaces.Internal.weak_gradient_eq_add_of_ae_eq_add p D hD (V l) G (T l) hvalue
  let E : ℕ → PParabolic.Space n → PParabolic.HilbertVec n := fun l x =>
    W l x - H x
  have hE : ∀ l, MemLp (E l) p.q μ := by
    intro l
    exact (hW l).sub hH
  have hEcoordEq (l : ℕ) (i : Fin n) :
      (fun x => E l x i) =ᵐ[μ] (fun x =>
        fderiv ℝ (φ l) x (PParabolic.FunctionSpaces.Internal.basisVec i) -
          z.toW1pFunction.grad x i) := by
    change (fun x => (V l).grad x i - u.grad x i) =ᵐ[μ] _
    filter_upwards [hVgradient l, hUgradient] with x hVx hUx
    have hVcoord := congrArg (fun w : PParabolic.HilbertVec n => w i) hVx
    have hUcoord := congrArg (fun w : PParabolic.HilbertVec n => w i) hUx
    change (V l).grad x i = G.grad x i + (T l).toW1pFunction.grad x i at hVcoord
    change u.grad x i = G.grad x i + z.toW1pFunction.grad x i at hUcoord
    rw [hVcoord, hUcoord]
    have hTx := congrFun (congrFun (hTgrad l) x) i
    rw [hTx]
    abel
  have hElimit : Tendsto (fun l => eLpNorm (E l) p.q μ) atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates
      p (fun l => (hE l).aestronglyMeasurable) (by
        intro i
        have heq (l : ℕ) : eLpNorm (fun x => E l x i) p.q μ =
            eLpNorm (fun x =>
              fderiv ℝ (φ l) x (PParabolic.FunctionSpaces.Internal.basisVec i) -
                z.toW1pFunction.grad x i) p.q μ :=
          eLpNorm_congr_ae (hEcoordEq l i)
        convert hgradApprox i using 1
        ext l
        exact heq l)
  have hQgradientIndicator (l : ℕ) :
      ∀ᵐ x ∂μ, PParabolic.HilbertVec.ofVec
          ((Q l).toW1pFunction.grad x) =
        PParabolic.HilbertVec.ofVec
          ((U (m l)).indicator (fun y => (q l).toW1pFunction.grad y) x) := by
    have hcoord (i : Fin n) : (fun x => (Q l).toW1pFunction.grad x i) =ᵐ[μ]
        (fun x => (U (m l)).indicator
          (fun y => (q l).toW1pFunction.grad y i) x) := by
      rw [hQextension l]
      filter_upwards with x
      by_cases hx : x ∈ U (m l)
      · simp [PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness, hx]
      · simp [PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness, hx]
    have hcoords : ∀ᵐ x ∂μ, ∀ i : Fin n,
        (Q l).toW1pFunction.grad x i = (U (m l)).indicator
          (fun y => (q l).toW1pFunction.grad y i) x :=
      ae_all_iff.mpr (fun i => hcoord i)
    filter_upwards [hcoords] with x hx
    apply congrArg PParabolic.HilbertVec.ofVec
    funext i
    by_cases hxU : x ∈ U (m l)
    · simpa [Set.indicator_of_mem hxU] using hx i
    · simpa [Set.indicator_of_notMem hxU] using hx i
  have hQtestgradient (l : ℕ) : ∀ᵐ x ∂μ,
      PParabolic.HilbertVec.ofVec ((Q l).toW1pFunction.grad x) =
        F l x - W l x := by
    have hcoords : ∀ᵐ x ∂μ, ∀ i : Fin n,
        (Q l).toW1pFunction.grad x i = (B (m l)).grad x i - (V l).grad x i :=
      ae_all_iff.mpr (fun i => hQgrad l i)
    filter_upwards [hcoords] with x hx
    apply congrArg PParabolic.HilbertVec.ofVec
    funext i
    exact hx i
  have hpair (l : ℕ) : (∫ x in D,
      inner ℝ (PParabolic.Equation.pFlux p (F l x) -
        PParabolic.Equation.pFlux p (H x)) (F l x - W l x)) = 0 := by
    let f : PParabolic.Space n → ℝ := fun x =>
      inner ℝ (PParabolic.Equation.pFlux p
        (PParabolic.HilbertVec.ofVec ((b (m l)).grad x)))
        (PParabolic.HilbertVec.ofVec ((q l).toW1pFunction.grad x))
    have hstage : (∫ x in D,
        inner ℝ (PParabolic.Equation.pFlux p (F l x)) (F l x - W l x)) = 0 := by
      have hEq : (fun x => inner ℝ (PParabolic.Equation.pFlux p (F l x))
          (F l x - W l x)) =ᵐ[μ] (U (m l)).indicator f := by
        filter_upwards [hBgradInside (m l), hQgradientIndicator l,
          hQtestgradient l] with x hBin hQind hQtest
        by_cases hx : x ∈ U (m l)
        · rw [Set.indicator_of_mem hx]
          have hF : F l x = PParabolic.HilbertVec.ofVec ((b (m l)).grad x) :=
            hBin hx
          have hdiff : F l x - W l x =
              PParabolic.HilbertVec.ofVec ((q l).toW1pFunction.grad x) := by
            calc
              _ = PParabolic.HilbertVec.ofVec ((Q l).toW1pFunction.grad x) := hQtest.symm
              _ = PParabolic.HilbertVec.ofVec
                  ((U (m l)).indicator (fun y => (q l).toW1pFunction.grad y) x) := hQind
              _ = PParabolic.HilbertVec.ofVec ((q l).toW1pFunction.grad x) := by
                    simp [Set.indicator_of_mem hx]
          rw [show PParabolic.Equation.pFlux p (F l x) =
              PParabolic.Equation.pFlux p
                (PParabolic.HilbertVec.ofVec ((b (m l)).grad x)) from
              congrArg (PParabolic.Equation.pFlux p) hF, hdiff]
        · rw [Set.indicator_of_notMem hx]
          have hdiff : F l x - W l x = 0 := by
            calc
              _ = PParabolic.HilbertVec.ofVec ((Q l).toW1pFunction.grad x) := hQtest.symm
              _ = PParabolic.HilbertVec.ofVec
                  ((U (m l)).indicator (fun y => (q l).toW1pFunction.grad y) x) := hQind
              _ = 0 := by simp [Set.indicator_of_notMem hx]
          rw [hdiff]
          simp
      calc
        _ = ∫ x in D, (U (m l)).indicator f x := integral_congr_ae hEq
        _ = ∫ x in D ∩ U (m l), f x :=
          setIntegral_indicator (hUopen (m l)).measurableSet
        _ = ∫ x in U (m l), f x := by rw [Set.inter_eq_right.mpr (hUsub (m l))]
        _ = 0 := by simpa [f] using (hload (m l)).2 (q l)
    have href : (∫ x in D,
        inner ℝ (PParabolic.Equation.pFlux p (H x)) (F l x - W l x)) = 0 := by
      calc
        _ = ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (H x))
            (PParabolic.HilbertVec.ofVec ((Q l).toW1pFunction.grad x)) := by
              apply integral_congr_ae
              filter_upwards [hQtestgradient l] with x hx
              rw [← hx]
        _ = 0 := by simpa [H] using (hu.2 (Q l))
    have hPairF : Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p
        (F l x)) (F l x - W l x)) μ :=
      PParabolic.Equation.Internal.integrable_pFlux_inner p (hF l) ((hF l).sub (hW l))
    have hPairH : Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p
        (H x)) (F l x - W l x)) μ :=
      PParabolic.Equation.Internal.integrable_pFlux_inner p hH ((hF l).sub (hW l))
    calc
      _ = (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (F l x))
            (F l x - W l x)) -
          (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (H x))
            (F l x - W l x)) := by
            rw [← integral_sub hPairF hPairH]
            apply integral_congr_ae
            filter_upwards with x
            simp only [inner_sub_left]
      _ = 0 := by rw [hstage, href]; simp
  exact uniform_monotone_limit p hp D F W H hF hH hW
    (‖hZ.toLp Z‖ ^ (p.val - 1)) (by positivity) hFbound hHbound hpair hElimit

end PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic

end
