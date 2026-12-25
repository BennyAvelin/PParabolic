/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletEhrling
public import PParabolic.Analysis.UniformBoundInterpolation
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace Wiener.Evolution

theorem _root_.PParabolic.Existence.Internal.Evolution.tendsto_step_gap_of_dual_gap
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (b T : ℝ) (_hbt : b < T)
    (vhat vbar : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hhat : ∀ j, MemLp (vhat j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hbar : ∀ j, MemLp (vbar j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hV : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ j,
      eLpNorm (vhat j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ C ∧
      eLpNorm (vbar j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ C)
    (hH : ∃ K : ℝ, ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vhat j t)) hp)‖ ≤ K ∧ ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vbar j t)) hp)‖ ≤ K)
    (hdual : Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vhat j t)) hp) - (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vbar j t)) hp)))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun t =>
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vhat j t)) hp) - (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vbar j t)) hp)) 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fun t =>
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vhat j t)) hp) - (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vbar j t)) hp)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) ∧
    (∀ (σ : ℕ → ℕ), StrictMono σ → ∀ U : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      Tendsto (fun j => eLpNorm (fun t =>
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vhat (σ j) t)) hp) - U t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) →
      Tendsto (fun j => eLpNorm (fun t =>
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vbar (σ j) t)) hp) - U t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0)) := by
  classical
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let J := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp
  let A := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
  let e := fun j t => vhat j t - vbar j t
  let f := fun j t => J (e j t)
  have he (j) : MemLp (e j) p.q μ := (hhat j).sub (hbar j)
  have hf (j) : MemLp (f j) p.q μ := J.comp_memLp' (he j)
  have hfi (j) : Integrable (f j) μ := (hf j).integrable p.q_one_lt.le
  have hdual' : Tendsto (fun j => eLpNorm (fun t => A (f j t)) p.dual.q μ) atTop (𝓝 0) := by
    simpa only [f,e,J,PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply,
      PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub] using hdual
  have hdm (j) : AEStronglyMeasurable (fun t => A (f j t)) μ :=
    A.continuous.comp_aestronglyMeasurable (hf j).aestronglyMeasurable
  let R := μ univ ^ (1 - 1 / p.dual.q.toReal)
  have hR : R ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg
    (by have h := p.dual.one_lt; rw [PParabolic.Exponent.q, ENNReal.toReal_ofReal p.dual.pos.le];
        exact sub_nonneg.mpr ((one_div_le_one_div_of_le zero_lt_one h.le).trans_eq (by norm_num)))
    (measure_ne_top μ univ)
  have hd1 : Tendsto (fun j => eLpNorm (fun t => A (f j t)) 1 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [zero_mul] using ENNReal.Tendsto.mul_const hdual' (Or.inr hR))
      (Eventually.of_forall fun _ => (show (0 : ℝ≥0∞) ≤ _ from zero_le))
    exact Eventually.of_forall fun j => by
      simpa only [ENNReal.toReal_one, div_one] using
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ p.dual.q_one_lt.le (hdm j)
  have hdint : Tendsto (fun j => ∫ t, ‖A (f j t)‖ ∂μ) atTop (𝓝 0) := by
    have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hd1
    change Tendsto (fun j => (eLpNorm (fun t => A (f j t)) 1 μ).toReal) atTop (𝓝 0) at hh
    have hi (j) : (eLpNorm (fun t => A (f j t)) 1 μ).toReal = ∫ t, ‖A (f j t)‖ ∂μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hdm j), integral_norm_eq_lintegral_enorm (hdm j)]
    simpa only [hi] using hh
  obtain ⟨C,hC,hCb⟩ := hV
  let S := μ univ ^ (1 - 1 / p.q.toReal)
  have hS : S ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg
    (by rw [PParabolic.Exponent.q, ENNReal.toReal_ofReal p.pos.le];
        exact sub_nonneg.mpr ((one_div_le_one_div_of_le zero_lt_one p.one_lt.le).trans_eq (by norm_num)))
    (measure_ne_top μ univ)
  let B := ((C+C)*S).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hvint (j) : (∫ t, ‖e j t‖ ∂μ) ≤ B := by
    rw [integral_norm_eq_lintegral_enorm (he j).aestronglyMeasurable, ← eLpNorm_one_eq_lintegral_eNorm (he j).aestronglyMeasurable]
    apply ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hC.ne,hC.ne⟩) hS)
    calc
      eLpNorm (e j) 1 μ ≤ eLpNorm (e j) p.q μ * S := by
        simpa only [ENNReal.toReal_one, div_one] using
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ p.q_one_lt.le (he j).aestronglyMeasurable
      _ ≤ (C+C)*S := mul_le_mul_of_nonneg_right ((eLpNorm_sub_le p.q_one_lt.le).trans
        (add_le_add (hCb j).1 (hCb j).2)) (show (0 : ℝ≥0∞) ≤ S from zero_le)
  have hlim : Tendsto (fun j => ∫ t, ‖f j t‖ ∂μ) atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall fun j => ha.trans_le (integral_nonneg fun t => norm_nonneg _)
    · intro ε hε
      let δ := ε / (2*(B+1))
      have hδ : 0 < δ := div_pos hε (by positivity)
      obtain ⟨K,_hK,hEK⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_ehrling_constant hp δ hδ
      have hk : Tendsto (fun j => K * (∫ t, ‖A (f j t)‖ ∂μ)) atTop (𝓝 0) := by
        simpa only [mul_zero] using hdint.const_mul K
      have hk' : ∀ᶠ j in atTop, K * (∫ t, ‖A (f j t)‖ ∂μ) < ε/2 :=
        hk.eventually (gt_mem_nhds (half_pos hε))
      have hdfin : ∀ᶠ j in atTop, eLpNorm (fun t => A (f j t)) 1 μ < ∞ :=
        hd1.eventually (gt_mem_nhds (by exact ENNReal.zero_lt_top))
      filter_upwards [hk',hdfin] with j hj hfin
      have hdi : Integrable (fun t => A (f j t)) μ := memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 hfin)
      have hbound : (∫ t, ‖f j t‖ ∂μ) ≤ δ*B + K*(∫ t, ‖A (f j t)‖ ∂μ) := by
        calc
          _ ≤ ∫ t, δ*‖e j t‖ + K*‖A (f j t)‖ ∂μ :=
            integral_mono ((hfi j).norm)
              ((((he j).integrable p.q_one_lt.le).norm.const_mul δ).add (hdi.norm.const_mul K))
              (fun t => hEK (e j t))
          _ = δ*(∫ t, ‖e j t‖ ∂μ) + K*(∫ t, ‖A (f j t)‖ ∂μ) := by
            rw [integral_add (((he j).integrable p.q_one_lt.le).norm.const_mul δ)
              (hdi.norm.const_mul K),integral_const_mul,integral_const_mul]
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hvint j) hδ.le) le_rfl
      have hδB : δ * B < ε/2 := by
        dsimp [δ]
        rw [div_mul_eq_mul_div]
        apply (div_lt_iff₀ (by positivity : 0 < 2*(B+1))).2
        nlinarith only [hε,hB]
      linarith only [hbound,hδB,hj]
  obtain ⟨K,hK⟩ := hH
  have hbound (j) : ∀ᵐ t ∂μ, ‖f j t‖ ≤ 2*K := by
    filter_upwards [hK j] with t ht
    dsimp [f,e]
    rw [map_sub]
    change ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vhat j t)) hp)-(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vbar j t)) hp)‖ ≤ _
    exact (norm_sub_le _ _).trans (by linarith only [ht.1,ht.2])
  have h1 := PParabolic.Analysis.Internal.tendsto_eLpNorm_zero_of_uniform_bound (by norm_num : (1:ℝ) ≤ 1) hfi hbound hlim
  have hpconv := PParabolic.Analysis.Internal.tendsto_eLpNorm_zero_of_uniform_bound p.one_lt.le hfi hbound hlim
  have hpeq : Tendsto (fun j => eLpNorm (f j) p.q μ) atTop (𝓝 0) := hpconv
  refine ⟨?_,?_,?_⟩
  · simpa only [ENNReal.ofReal_one,f,e,J,PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply,
      PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub] using h1
  · simpa only [f,e,J,PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply,
      PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub] using hpeq
  · intro σ hσ U hU
    have hg := hpeq.comp hσ.tendsto_atTop
    have hh : Tendsto (fun j => eLpNorm (f (σ j)) p.q μ +
        eLpNorm (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vhat (σ j) t)) hp)-U t) p.q μ) atTop (𝓝 0) := by
      simpa only [zero_add,Function.comp_apply,μ] using hg.add hU
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => (show (0 : ℝ≥0∞) ≤ _ from zero_le))
    apply Eventually.of_forall
    intro j
    have hm : AEStronglyMeasurable (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vhat (σ j) t)) hp)-U t) μ := by
      exact (((J.comp_memLp' (hhat (σ j))).sub (Lp.memLp U)).aestronglyMeasurable).congr
        (ae_of_all _ fun t => rfl)
    have hbnd := eLpNorm_add_le (f := fun t => -(f (σ j) t))
      (g := fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vhat (σ j) t)) hp)-U t) (μ := μ) p.q_one_lt.le
    have heq : (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vbar (σ j) t)) hp)-U t) =
        (fun t => -(f (σ j) t)) + (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vhat (σ j) t)) hp)-U t) := by
      funext t
      simp only [Pi.add_apply]
      dsimp [f,e]
      rw [map_sub]
      change _ = -((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vhat (σ j) t)) hp)-(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (vbar (σ j) t)) hp)) + _
      abel
    rw [heq]
    have hn : eLpNorm (fun t => -f (σ j) t) p.q μ = eLpNorm (f (σ j)) p.q μ := by
      exact (eLpNorm_congr_ae (ae_of_all _ fun t => (Pi.neg_apply (f (σ j)) t).symm)).trans
        (eLpNorm_neg _ _ _)
    rw [hn] at hbnd
    exact hbnd

end Wiener.Evolution
end
