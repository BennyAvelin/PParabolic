/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.Flux.Singular
public import PParabolic.Regularity.Continuity.Argument.BackgroundFluxErrorBound
import Mathlib.MeasureTheory.Integral.MeanInequalities
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity


/-! The two source flux-error estimates on measurable subsets of the cylinder. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Wiener.Resolutivity

/-- The first Vitali flux error from the source proof. -/
noncomputable def _root_.PParabolic.Regularity.Internal.Resolutivity.firstFluxError {n : ℕ} (p : PParabolic.Exponent)
    (a aj ξ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (z : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  (PParabolic.Equation.pFlux p (aj z + ξ z) - PParabolic.Equation.pFlux p (aj z)) -
    (PParabolic.Equation.pFlux p (a z + ξ z) - PParabolic.Equation.pFlux p (a z))

/-- The fixed-index source pointwise bound and its exact measurable-set Hölder bound. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.first_set_flux_error_bounds {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (Q : Set (PParabolic.Space n × ℝ)) (a aj ξ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ha : MemLp a p.q (volume.restrict Q))
    (haj : MemLp aj p.q (volume.restrict Q))
    (hξ : MemLp ξ p.q (volume.restrict Q)) :
    (p.val ≤ 2 → ∀ z, ‖PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a aj ξ z‖ ^ p.conjugate ≤
      ((2 : ℝ) ^ (3 - p.val)) ^ p.conjugate * ‖aj z - a z‖ ^ p.val) ∧
    (2 < p.val → ∀ S, MeasurableSet S → S ⊆ Q →
      ∫ z, ‖PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a aj ξ z‖ ^ p.conjugate
          ∂((volume.restrict Q).restrict S) ≤
        (2 * (p.val - 1)) ^ p.conjugate *
          (∫ z, ‖aj z - a z‖ ^ p.val ∂((volume.restrict Q).restrict S)) ^
            (1 / (p.val - 1)) *
          (∫ z, (‖a z‖ + ‖aj z‖ + ‖ξ z‖) ^ p.val
            ∂((volume.restrict Q).restrict S)) ^ ((p.val - 2) / (p.val - 1))) := by
  constructor
  · intro hp z
    have h := PParabolic.Equation.Internal.singular_background_difference p hp hn (a z) (aj z) (ξ z)
    have he :
        PParabolic.Equation.pFlux p (aj z + ξ z) - PParabolic.Equation.pFlux p (aj z) - PParabolic.Equation.pFlux p (a z + ξ z) + PParabolic.Equation.pFlux p (a z) =
          PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a aj ξ z := by
      simp [PParabolic.Regularity.Internal.Resolutivity.firstFluxError]
      abel
    rw [he] at h
    have hp' : 0 < p.conjugate := div_pos p.pos (sub_pos.mpr p.one_lt)
    have hpow := Real.rpow_le_rpow (norm_nonneg _) h hp'.le
    have hexp : (p.val - 1) * p.conjugate = p.val := by
      dsimp [PParabolic.Exponent.conjugate]
      field_simp [ne_of_gt (sub_pos.mpr p.one_lt)]
    calc
      ‖PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a aj ξ z‖ ^ p.conjugate ≤
          ((2 : ℝ) ^ (3 - p.val) * ‖aj z - a z‖ ^ (p.val - 1)) ^ p.conjugate := hpow
      _ = ((2 : ℝ) ^ (3 - p.val)) ^ p.conjugate *
            ‖aj z - a z‖ ^ ((p.val - 1) * p.conjugate) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _)]
      _ = _ := by rw [hexp]
  · intro hp S hS hSQ
    let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
    let μS : Measure (PParabolic.Space n × ℝ) := μ.restrict S
    let d : PParabolic.Space n × ℝ → ℝ := fun z => ‖aj z - a z‖
    let m : PParabolic.Space n × ℝ → ℝ := fun z => ‖a z‖ + ‖aj z‖ + ‖ξ z‖
    let f : PParabolic.Space n × ℝ → ℝ := fun z => d z ^ p.conjugate
    let g : PParabolic.Space n × ℝ → ℝ := fun z => m z ^ ((p.val - 2) * p.conjugate)
    have hp' : 0 < p.conjugate := div_pos p.pos (sub_pos.mpr p.one_lt)
    have hden : 0 < p.val - 2 := by linarith
    have hq : 0 < (p.val - 2) * p.conjugate := mul_pos hden hp'
    have hD : MemLp d p.q μ := by
      change MemLp (fun z => ‖aj z - a z‖) p.q (volume.restrict Q)
      exact (haj.sub ha).norm
    have hSum : MemLp m p.q μ := by
      change MemLp (fun z => ‖a z‖ + ‖aj z‖ + ‖ξ z‖) p.q (volume.restrict Q)
      exact (ha.norm.add haj.norm).add hξ.norm
    have heD : p.q / ENNReal.ofReal p.conjugate = ENNReal.ofReal (p.val - 1) := by
      rw [PParabolic.Exponent.q, ← ENNReal.ofReal_div_of_pos hp']
      congr 1
      dsimp [PParabolic.Exponent.conjugate]
      field_simp [ne_of_gt (sub_pos.mpr p.one_lt)]
    have heM : p.q / ENNReal.ofReal ((p.val - 2) * p.conjugate) =
        ENNReal.ofReal ((p.val - 1) / (p.val - 2)) := by
      rw [PParabolic.Exponent.q, ← ENNReal.ofReal_div_of_pos hq]
      congr 1
      dsimp [PParabolic.Exponent.conjugate]
      field_simp
    have hfd : MemLp f (ENNReal.ofReal (p.val - 1)) μ := by
      have hh := hD.norm_rpow_div (q := ENNReal.ofReal p.conjugate) (Or.inl p.q_ne_zero) ENNReal.ofReal_ne_top
      rw [heD] at hh
      simpa [f, d, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        ENNReal.toReal_ofReal hp'.le] using hh
    have hgm : MemLp g (ENNReal.ofReal ((p.val - 1) / (p.val - 2))) μ := by
      have hh := hSum.norm_rpow_div (q := ENNReal.ofReal ((p.val - 2) * p.conjugate))
        (Or.inl p.q_ne_zero) ENNReal.ofReal_ne_top
      rw [heM] at hh
      simpa [g, m, Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)),
        ENNReal.toReal_ofReal hq.le] using hh
    have hfdS : MemLp f (ENNReal.ofReal (p.val - 1)) μS :=
      hfd.mono_measure Measure.restrict_le_self
    have hgmS : MemLp g (ENNReal.ofReal ((p.val - 1) / (p.val - 2))) μS :=
      hgm.mono_measure Measure.restrict_le_self
    have hconj : (p.val - 1).HolderConjugate ((p.val - 1) / (p.val - 2)) := by
      rw [Real.holderConjugate_iff]
      constructor
      · linarith
      · field_simp [ne_of_gt (by linarith : 0 < p.val - 1),
        ne_of_gt (by linarith : 0 < p.val - 2)]
        ring
    have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μS) hconj
      (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)
      (Filter.Eventually.of_forall fun z => Real.rpow_nonneg
        (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) _)
      hfdS hgmS
    have herror : MemLp (PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a aj ξ) (ENNReal.ofReal p.conjugate) μ := by
      have h1 := PParabolic.Equation.Internal.memLp_pFlux p (haj.add hξ)
      have h2 := PParabolic.Equation.Internal.memLp_pFlux p haj
      have h3 := PParabolic.Equation.Internal.memLp_pFlux p (ha.add hξ)
      have h4 := PParabolic.Equation.Internal.memLp_pFlux p ha
      have h12 : MemLp (fun z => PParabolic.Equation.pFlux p (aj z + ξ z) - PParabolic.Equation.pFlux p (aj z))
          (ENNReal.ofReal p.conjugate) μ := h1.sub h2
      have h34 : MemLp (fun z => PParabolic.Equation.pFlux p (a z + ξ z) - PParabolic.Equation.pFlux p (a z))
          (ENNReal.ofReal p.conjugate) μ := h3.sub h4
      change MemLp (fun z => (PParabolic.Equation.pFlux p (aj z + ξ z) - PParabolic.Equation.pFlux p (aj z)) -
        (PParabolic.Equation.pFlux p (a z + ξ z) - PParabolic.Equation.pFlux p (a z)))
        (ENNReal.ofReal p.conjugate) (volume.restrict Q)
      exact h12.sub h34
    have herrorOne : MemLp (fun z => ‖PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a aj ξ z‖ ^ p.conjugate) 1 μ := by
      have hh := herror.norm_rpow_div (q := ENNReal.ofReal p.conjugate)
        (Or.inl (ENNReal.ofReal_pos.mpr hp').ne') ENNReal.ofReal_ne_top
      have he : ENNReal.ofReal p.conjugate / ENNReal.ofReal p.conjugate = 1 := by
        rw [← ENNReal.ofReal_div_of_pos hp']
        simp [hp'.ne']
      rw [he] at hh
      simpa only [ENNReal.toReal_ofReal hp'.le] using hh
    have hpoint : ∀ z, ‖PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a aj ξ z‖ ^ p.conjugate ≤
        (2 * (p.val - 1)) ^ p.conjugate * (f z * g z) := by
      intro z
      have h := PParabolic.Regularity.Internal.Resolutivity.background_flux_error_bound p hp (a z) (aj z) (ξ z)
      have he :
          PParabolic.Equation.pFlux p (aj z + ξ z) - PParabolic.Equation.pFlux p (aj z) - PParabolic.Equation.pFlux p (a z + ξ z) + PParabolic.Equation.pFlux p (a z) =
            PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a aj ξ z := by
        simp [PParabolic.Regularity.Internal.Resolutivity.firstFluxError]
        abel
      rw [he] at h
      have hpow := Real.rpow_le_rpow (norm_nonneg _) h hp'.le
      have hfac : 0 ≤ 2 * (p.val - 1) := by linarith
      have hsum : 0 ≤ ‖a z‖ + ‖aj z‖ + ‖ξ z‖ := by positivity
      calc
        ‖PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a aj ξ z‖ ^ p.conjugate ≤
            ((2 * (p.val - 1)) * ‖aj z - a z‖ *
              (‖a z‖ + ‖aj z‖ + ‖ξ z‖) ^ (p.val - 2)) ^ p.conjugate := hpow
        _ = (2 * (p.val - 1)) ^ p.conjugate * (f z * g z) := by
          have hs : 0 ≤ ‖a z‖ + ‖aj z‖ + ‖ξ z‖ := hsum
          have hbase :
              (2 * (p.val - 1) * ‖aj z - a z‖) *
                  (‖a z‖ + ‖aj z‖ + ‖ξ z‖) ^ (p.val - 2) =
                (2 * (p.val - 1)) *
                  (‖aj z - a z‖ * (‖a z‖ + ‖aj z‖ + ‖ξ z‖) ^ (p.val - 2)) := by ring
          rw [hbase,
            Real.mul_rpow hfac (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hs _)),
            Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg hs _),
            ← Real.rpow_mul hs]
    have herrorS : Integrable (fun z => ‖PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a aj ξ z‖ ^ p.conjugate) μS :=
      (memLp_one_iff_integrable.mp (herrorOne.mono_measure (Measure.restrict_le_self)))
    have hfgS : Integrable (fun z => f z * g z) μS := by
      let : ENNReal.HolderConjugate (ENNReal.ofReal (p.val - 1))
          (ENNReal.ofReal ((p.val - 1) / (p.val - 2))) := hconj.ennrealOfReal
      let : ENNReal.HolderConjugate (ENNReal.ofReal ((p.val - 1) / (p.val - 2)))
          (ENNReal.ofReal (p.val - 1)) := inferInstance
      simpa only [mul_comm] using
        (memLp_one_iff_integrable.mp (hfdS.mul' hgmS))
    have hmono : (fun z => ‖PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a aj ξ z‖ ^ p.conjugate) ≤ᵐ[μS]
        (fun z => (2 * (p.val - 1)) ^ p.conjugate * (f z * g z)) :=
      Filter.Eventually.of_forall hpoint
    have hint := integral_mono_ae herrorS
      ((hfgS.const_mul ((2 * (p.val - 1)) ^ p.conjugate))) hmono
    have hHolderBound := hHolder
    have hfinal := calc
      ∫ z, ‖PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a aj ξ z‖ ^ p.conjugate ∂μS
          ≤ (2 * (p.val - 1)) ^ p.conjugate * ∫ z, f z * g z ∂μS := by
            calc
              _ ≤ ∫ z, (2 * (p.val - 1)) ^ p.conjugate * (f z * g z) ∂μS := hint
              _ = (2 * (p.val - 1)) ^ p.conjugate * ∫ z, f z * g z ∂μS := by
                rw [integral_const_mul]
      _ ≤ (2 * (p.val - 1)) ^ p.conjugate *
          (∫ z, d z ^ p.val ∂μS) ^ (1 / (p.val - 1)) *
          (∫ z, m z ^ p.val ∂μS) ^ ((p.val - 2) / (p.val - 1)) := by
            have hpminus : 0 < p.val - 1 := by linarith
            have hcbase : 0 ≤ 2 * (p.val - 1) := by linarith
            have hc : 0 ≤ (2 * (p.val - 1)) ^ p.conjugate :=
              Real.rpow_nonneg hcbase _
            have h2exp : 1 / ((p.val - 1) / (p.val - 2)) =
                (p.val - 2) / (p.val - 1) := by
              field_simp [ne_of_gt hpminus, ne_of_gt hden]
            have h1 : (∫ z, f z ^ (p.val - 1) ∂μS) ^
                (1 / (p.val - 1)) = (∫ z, d z ^ p.val ∂μS) ^
                (1 / (p.val - 1)) := by
              congr 1
              apply integral_congr_ae
              filter_upwards [] with z
              dsimp [f, d]
              rw [← Real.rpow_mul (norm_nonneg _)]
              have he : p.conjugate * (p.val - 1) = p.val := by
                dsimp [PParabolic.Exponent.conjugate]
                field_simp [ne_of_gt hpminus]
              rw [he]
            have h2 : (∫ z, g z ^ ((p.val - 1) / (p.val - 2)) ∂μS) ^
                ((p.val - 2) / (p.val - 1)) =
                (∫ z, m z ^ p.val ∂μS) ^ ((p.val - 2) / (p.val - 1)) := by
              congr 1
              apply integral_congr_ae
              filter_upwards [] with z
              dsimp [g, m]
              rw [← Real.rpow_mul (by positivity : 0 ≤ ‖a z‖ + ‖aj z‖ + ‖ξ z‖)]
              have he : ((p.val - 2) * p.conjugate) *
                    ((p.val - 1) / (p.val - 2)) = p.val := by
                dsimp [PParabolic.Exponent.conjugate]
                field_simp [ne_of_gt hpminus, ne_of_gt hden]
              rw [he]
            rw [h1, h2exp, h2] at hHolderBound
            have hmul := mul_le_mul_of_nonneg_left hHolderBound hc
            calc
              (2 * (p.val - 1)) ^ p.conjugate * ∫ z, f z * g z ∂μS
                  ≤ (2 * (p.val - 1)) ^ p.conjugate *
                    ((∫ z, d z ^ p.val ∂μS) ^ (1 / (p.val - 1)) *
                     (∫ z, m z ^ p.val ∂μS) ^ ((p.val - 2) / (p.val - 1))) := hmul
              _ = _ := by ring
    simpa [μ, μS] using hfinal

end Wiener.Resolutivity
