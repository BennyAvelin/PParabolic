/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Continuity.Argument.FirstAbsoluteContinuity
public import PParabolic.Equation.Operator.Euler.FluxPairing
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.MeasureAndDensity
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity


@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Wiener.Resolutivity

private theorem norm_sub_rpow_le_two_rpow_add
    {E : Type*} [NormedAddCommGroup E] {q : ℝ} (hq : 0 < q)
    (x y : E) :
    ‖x - y‖ ^ q ≤ 2 ^ q * (‖x‖ ^ q + ‖y‖ ^ q) := by
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  have hsum : ‖x‖ + ‖y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    nlinarith [le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖]
  have hmax : (max ‖x‖ ‖y‖) ^ q ≤ ‖x‖ ^ q + ‖y‖ ^ q := by
    by_cases hxy : ‖x‖ ≤ ‖y‖
    · rw [max_eq_right hxy]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hx _)
    · rw [max_eq_left (le_of_not_ge hxy)]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hy _)
  calc
    ‖x - y‖ ^ q ≤ (‖x‖ + ‖y‖) ^ q :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le x y) hq.le
    _ ≤ (2 * max ‖x‖ ‖y‖) ^ q := Real.rpow_le_rpow (by positivity) hsum hq.le
    _ = 2 ^ q * (max ‖x‖ ‖y‖) ^ q := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
    _ ≤ 2 ^ q * (‖x‖ ^ q + ‖y‖ ^ q) :=
      mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by norm_num) _)

private theorem enorm_rpow_eq_ofReal_norm_rpow
    {E : Type*} [NormedAddCommGroup E] (x : E) {q : ℝ} (hq : 0 ≤ q) :
    ‖x‖ₑ ^ q = ENNReal.ofReal (‖x‖ ^ q) := by
  rw [enorm_eq_nnnorm, ← ENNReal.coe_rpow_of_nonneg _ hq,
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) hq,
    ENNReal.ofReal_eq_coe_nnreal (norm_nonneg x),
    ← ENNReal.coe_rpow_of_nonneg _ hq]
  congr 1

/-- Vitali's argument for Lq convergence on a finite measure space, with the
uniform integrability assumption written on the q-th power of the norms. -/
private theorem tendsto_eLpNorm_of_tendsto_ae_of_power_ui
    {α E : Type*} [MeasurableSpace α] [MeasurableSpace E] [NormedAddCommGroup E]
    [OpensMeasurableSpace E]
    {μ : Measure α} [IsFiniteMeasure μ] {q : ℝ} (hq : 1 < q)
    (f : ℕ → α → E) (g : α → E)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hg : AEStronglyMeasurable g μ)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hUI : UniformIntegrable (fun n x => ‖f n x‖ ^ q) 1 μ) :
    Tendsto (fun n => eLpNorm (fun x => f n x - g x) (ENNReal.ofReal q) μ)
      atTop (𝓝 0) := by
  let H : E → ℝ≥0∞ := fun y => ENNReal.ofReal (‖y‖ ^ q)
  let F : ℕ → α → ℝ := fun n x => ‖f n x‖ ^ q
  let G : α → ℝ := fun x => ‖g x‖ ^ q
  let I : ℕ → ℝ≥0∞ := fun n => ∫⁻ x, ‖f n x - g x‖ₑ ^ q ∂μ
  have hqpos : 0 < q := by linarith
  have hPcont : Continuous (fun y : E => ‖y‖ ^ q) :=
    (Real.continuous_rpow_const hqpos.le).comp continuous_norm
  have hGm : AEStronglyMeasurable G μ := by
    change AEStronglyMeasurable (fun x => ‖g x‖ ^ q) μ
    exact hPcont.comp_aestronglyMeasurable hg
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    change AEStronglyMeasurable (fun x => ‖f n x‖ ^ q) μ
    exact (Real.continuous_rpow_const hqpos.le).comp_aestronglyMeasurable (hf n).norm
  have hHf (n : ℕ) : AEMeasurable (fun x => H (f n x)) μ := by
    change AEMeasurable (fun x => ENNReal.ofReal (‖f n x‖ ^ q)) μ
    exact (hFm n).aemeasurable.ennreal_ofReal
  have hHg : AEMeasurable (fun x => H (g x)) μ := by
    change AEMeasurable (fun x => ENNReal.ofReal (G x)) μ
    exact hGm.aemeasurable.ennreal_ofReal
  have hUIsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ n S, MeasurableSet S → μ S ≤ ENNReal.ofReal δ →
        ∫⁻ x, H (f n x) ∂(μ.restrict S) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨Δ, hΔ, hsmall⟩ := unifIntegrable_iff'.1 hUI.unifIntegrable _ (ENNReal.ofReal_pos.mpr hε)
    obtain ⟨δ, hδ, hδΔ⟩ := exists_between hΔ
    have hδtop : δ ≠ ∞ := (hδΔ.trans_le le_top).ne
    refine ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' hδtop, ?_⟩
    intro n S hS hSμ
    have heq : eLpNorm (F n) 1 (μ.restrict S) =
        ∫⁻ x, H (f n x) ∂(μ.restrict S) := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hFm n).restrict]
      apply lintegral_congr_ae
      filter_upwards [] with x
      rw [Real.enorm_eq_ofReal_abs]
      dsimp [H, F]
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [← heq]
    exact hsmall n S hS (hSμ.trans ((ENNReal.ofReal_toReal hδtop).trans_le hδΔ.le))
  have hlimMoment (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
      ∀ S, MeasurableSet S → μ S ≤ ENNReal.ofReal δ →
        ∫⁻ x, H (g x) ∂(μ.restrict S) ≤ ENNReal.ofReal ε := by
    obtain ⟨δ, hδ, hsmall⟩ := hUIsmall ε hε
    refine ⟨δ, hδ, ?_⟩
    intro S hS hSμ
    have hfgS : ∀ᵐ x ∂(μ.restrict S),
        Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
      apply (ae_restrict_iff' hS).2
      filter_upwards [hfg] with x hx
      intro _
      exact hx
    have hHlimS : ∀ᵐ x ∂(μ.restrict S),
        Tendsto (fun n => H (f n x)) atTop (𝓝 (H (g x))) := by
      filter_upwards [hfgS] with x hx
      have hP : Tendsto (fun n => ‖f n x‖ ^ q) atTop (𝓝 (‖g x‖ ^ q)) :=
        hPcont.continuousAt.tendsto.comp hx
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hP
    have hmeasS (n : ℕ) : AEMeasurable (fun x => H (f n x)) (μ.restrict S) :=
      (hHf n).mono_measure Measure.restrict_le_self
    have hFatou : ∫⁻ x, H (g x) ∂(μ.restrict S) ≤
        liminf (fun n => ∫⁻ x, H (f n x) ∂(μ.restrict S)) atTop := by
      calc
        _ = ∫⁻ x, liminf (fun n => H (f n x)) atTop ∂(μ.restrict S) := by
          apply lintegral_congr_ae
          filter_upwards [hHlimS] with x hx
          exact hx.liminf_eq.symm
        _ ≤ _ := lintegral_liminf_le' hmeasS
    have hupper (n : ℕ) :
        ∫⁻ x, H (f n x) ∂(μ.restrict S) ≤ ENNReal.ofReal ε := hsmall n S hS hSμ
    have hliminf : liminf (fun n => ∫⁻ x, H (f n x) ∂(μ.restrict S)) atTop ≤
        ENNReal.ofReal ε := by
      calc
        _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal ε) atTop :=
          liminf_le_liminf (Eventually.of_forall hupper)
        _ = ENNReal.ofReal ε := liminf_const _
    exact hFatou.trans hliminf
  have hlimInMeasure : TendstoInMeasure μ f atTop g :=
    tendstoInMeasure_of_tendsto_ae hf hfg
  have hI : Tendsto I atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    by_cases htop : ε = ⊤
    · filter_upwards [] with n
      simp [htop]
    · have hεreal : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) htop
      let μ0 : ℝ := (μ Set.univ).toReal
      let τ : ℝ := ε.toReal / (4 * (μ0 + 1))
      let η : ℝ := τ ^ (1 / q)
      let C : ℝ := 2 ^ q
      let uiε : ℝ := ε.toReal / (8 * C)
      have hμ0 : 0 ≤ μ0 := by dsimp [μ0]; exact ENNReal.toReal_nonneg
      have hτ : 0 < τ := by dsimp [τ]; positivity
      have hη : 0 < η := by dsimp [η]; exact Real.rpow_pos_of_pos hτ _
      have hC : 0 < C := by dsimp [C]; positivity
      have huiε : 0 < uiε := by dsimp [uiε]; positivity
      have hηpow : η ^ q = τ := by
        dsimp [η]
        rw [← Real.rpow_mul hτ.le]
        have hmul : (1 / q) * q = 1 := by field_simp [ne_of_gt hqpos]
        rw [hmul, Real.rpow_one]
      have hgoodReal : η ^ q * μ0 ≤ ε.toReal / 4 := by
        rw [hηpow]
        dsimp [τ]
        have hden : 0 < 4 * (μ0 + 1) := by positivity
        field_simp [ne_of_gt hden]
        nlinarith [mul_nonneg hεreal.le hμ0]
      obtain ⟨δ, hδ, hsmall⟩ := hUIsmall uiε huiε
      obtain ⟨δ', hδ', hsmallLim⟩ := hlimMoment uiε huiε
      let bad (n : ℕ) : Set α := {x | ENNReal.ofReal η ≤ edist (f n x) (g x)}
      have hbadSmall : ∀ᶠ n : ℕ in atTop, μ (bad n) ≤ ENNReal.ofReal δ := by
        have hevent := (hlimInMeasure (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)).eventually
          (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ))
        filter_upwards [hevent] with n hn
        exact hn.le
      have hbadSmallLim : ∀ᶠ n : ℕ in atTop, μ (bad n) ≤ ENNReal.ofReal δ' := by
        have hevent := (hlimInMeasure (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)).eventually
          (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ'))
        filter_upwards [hevent] with n hn
        exact hn.le
      have hμfinite : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
      have hμ0eq : ENNReal.ofReal μ0 = μ Set.univ := ENNReal.ofReal_toReal hμfinite
      have hCen : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
      have hmain : ∀ᶠ n : ℕ in atTop, I n ≤ ENNReal.ofReal (ε.toReal / 2) := by
        filter_upwards [hbadSmall, hbadSmallLim] with n hn hnLim
        let S : Set α := bad n
        let T : Set α := toMeasurable μ S
        have hT : MeasurableSet T := measurableSet_toMeasurable μ S
        have hTsub : S ⊆ T := subset_toMeasurable μ S
        have hTmeasure : μ T = μ S := measure_toMeasurable S
        have hTsmall : μ T ≤ ENNReal.ofReal δ := by rw [hTmeasure]; exact hn
        have hTsmallLim : μ T ≤ ENNReal.ofReal δ' := by rw [hTmeasure]; exact hnLim
        have hbadInt : ∫⁻ x, H (f n x - g x) ∂(μ.restrict T) ≤
            ENNReal.ofReal C *
              (∫⁻ x, H (f n x) ∂(μ.restrict T) +
                ∫⁻ x, H (g x) ∂(μ.restrict T)) := by
          have hpoint (x : α) : H (f n x - g x) ≤
              ENNReal.ofReal C * (H (f n x) + H (g x)) := by
            have hr := norm_sub_rpow_le_two_rpow_add hqpos (f n x) (g x)
            calc
              _ ≤ ENNReal.ofReal
                  (2 ^ q * (‖f n x‖ ^ q + ‖g x‖ ^ q)) :=
                ENNReal.ofReal_le_ofReal hr
              _ = ENNReal.ofReal C * (H (f n x) + H (g x)) := by
                dsimp [C, H]
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add
                  (Real.rpow_nonneg (norm_nonneg _) _)
                  (Real.rpow_nonneg (norm_nonneg _) _)]
          calc
            _ ≤ ∫⁻ x, ENNReal.ofReal C * (H (f n x) + H (g x)) ∂(μ.restrict T) :=
              lintegral_mono' le_rfl hpoint
            _ = ENNReal.ofReal C *
                (∫⁻ x, H (f n x) ∂(μ.restrict T) +
                  ∫⁻ x, H (g x) ∂(μ.restrict T)) := by
              rw [lintegral_const_mul' _ _ hCen,
                lintegral_add_left' ((hHf n).mono_measure Measure.restrict_le_self)]
        have hbadBound : ∫⁻ x, H (f n x - g x) ∂(μ.restrict T) ≤
            ENNReal.ofReal (ε.toReal / 4) := by
          calc
            _ ≤ ENNReal.ofReal C * (ENNReal.ofReal uiε + ENNReal.ofReal uiε) := by
              apply hbadInt.trans
              gcongr
              · exact hsmall n T hT hTsmall
              · exact hsmallLim T hT hTsmallLim
            _ = ENNReal.ofReal (ε.toReal / 4) := by
              have hsum : uiε + uiε = 2 * uiε := by ring
              rw [← ENNReal.ofReal_add (le_of_lt huiε) (le_of_lt huiε), hsum,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              dsimp [uiε, C]
              field_simp [ne_of_gt hC]
              norm_num
        have hgoodPoint : ∀ᵐ x ∂(μ.restrict Tᶜ),
            H (f n x - g x) ≤ ENNReal.ofReal (η ^ q) := by
          apply (ae_restrict_iff' hT.compl).2
          filter_upwards [] with x hx
          have hxnot : ¬ (x ∈ S) := fun hs => hx (hTsub hs)
          have hdist' : dist (f n x) (g x) < η := by
            have hlt : edist (f n x) (g x) < ENNReal.ofReal η := by
              apply lt_of_not_ge
              change ¬ ENNReal.ofReal η ≤ edist (f n x) (g x) at hxnot
              exact hxnot
            rw [edist_dist] at hlt
            exact (ENNReal.ofReal_lt_ofReal_iff hη).mp hlt
          have hnorm : ‖f n x - g x‖ ≤ η := by
            simpa only [dist_eq_norm, norm_sub_rev] using hdist'.le
          have hr := Real.rpow_le_rpow (norm_nonneg _) hnorm hqpos.le
          exact ENNReal.ofReal_le_ofReal hr
        have hgoodInt : ∫⁻ x, H (f n x - g x) ∂(μ.restrict Tᶜ) ≤
            ENNReal.ofReal (η ^ q) * μ Tᶜ := by
          calc
            _ ≤ ∫⁻ _ : α, ENNReal.ofReal (η ^ q) ∂(μ.restrict Tᶜ) :=
              lintegral_mono_ae hgoodPoint
            _ = ENNReal.ofReal (η ^ q) * μ Tᶜ := by simp [lintegral_const]
        have hgoodBound : ENNReal.ofReal (η ^ q) * μ Tᶜ ≤
            ENNReal.ofReal (ε.toReal / 4) := by
          calc
            _ ≤ ENNReal.ofReal (η ^ q) * μ Set.univ := by
              have hμT : μ Tᶜ ≤ μ Set.univ :=
                measure_mono (show Tᶜ ⊆ Set.univ from Set.subset_univ _)
              gcongr
            _ = ENNReal.ofReal (η ^ q * μ0) := by
              rw [← hμ0eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg hη.le _)]
            _ ≤ ENNReal.ofReal (ε.toReal / 4) := ENNReal.ofReal_le_ofReal hgoodReal
        have hsplit : I n =
            (∫⁻ x, H (f n x - g x) ∂(μ.restrict T)) +
              (∫⁻ x, H (f n x - g x) ∂(μ.restrict Tᶜ)) := by
          dsimp [I]
          rw [← lintegral_add_compl (f := fun x => ‖f n x - g x‖ₑ ^ q) hT]
          congr 1
          all_goals
            apply lintegral_congr_ae
            filter_upwards [] with x
            change ‖f n x - g x‖ₑ ^ q = ENNReal.ofReal (‖f n x - g x‖ ^ q)
            exact enorm_rpow_eq_ofReal_norm_rpow (f n x - g x) hqpos.le
        rw [hsplit]
        calc
          _ ≤ ENNReal.ofReal (ε.toReal / 4) + ENNReal.ofReal (η ^ q) * μ Tᶜ :=
            add_le_add hbadBound hgoodInt
          _ ≤ ENNReal.ofReal (ε.toReal / 4) + ENNReal.ofReal (ε.toReal / 4) :=
            add_le_add le_rfl hgoodBound
          _ = ENNReal.ofReal (ε.toReal / 2) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
      have hεrepr : ENNReal.ofReal ε.toReal = ε := ENNReal.ofReal_toReal htop
      filter_upwards [hmain] with n hn
      calc
        I n ≤ ENNReal.ofReal (ε.toReal / 2) := hn
        _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (by linarith)
        _ = ε := hεrepr
  have hroot : ContinuousAt (fun x : ℝ≥0∞ => x ^ (1 / q)) 0 :=
    ENNReal.continuous_rpow_const.continuousAt
  have hnormI : Tendsto (fun n => I n ^ (1 / q)) atTop (𝓝 0) := by
    have hexp : 0 < 1 / q := by positivity
    change Tendsto ((fun x : ℝ≥0∞ => x ^ (1 / q)) ∘ I) atTop (𝓝 0)
    simpa only [ENNReal.zero_rpow_of_pos hexp] using hroot.tendsto.comp hI
  have hformula (n : ℕ) :
      eLpNorm (fun x => f n x - g x) (ENNReal.ofReal q) μ = I n ^ (1 / q) := by
    change eLpNorm (f n - g) (ENNReal.ofReal q) μ = _
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.mpr hqpos).ne' ENNReal.ofReal_ne_top ((hf n).sub hg)]
    simp [I, ENNReal.toReal_ofReal hqpos.le]
  have heq :
      (fun n => eLpNorm (fun x => f n x - g x) (ENNReal.ofReal q) μ) =
        fun n => I n ^ (1 / q) := funext hformula
  rw [heq]
  exact hnormI

/-- The first fixed-background flux error converges in the source conjugate space. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.first_vitali_limit
    {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (Q : Set (PParabolic.Space n × ℝ)) (hQ : MeasurableSet Q)
    [IsFiniteMeasure (volume.restrict Q)]
    (a aj : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ξm : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ξ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ha : MemLp a p.q (volume.restrict Q))
    (haj : MemLp aj p.q (volume.restrict Q))
    (hξm : ∀ m, MemLp (ξm m) p.q (volume.restrict Q))
    (hξmBound : ∃ B : ℝ, 0 ≤ B ∧ ∀ m,
      eLpNorm (ξm m) p.q (volume.restrict Q) ≤ ENNReal.ofReal B)
    (hξconv : ∀ᵐ z ∂(volume.restrict Q),
      Tendsto (fun m => ξm m z) atTop (𝓝 (ξ z))) :
    (∀ᵐ z ∂(volume.restrict Q),
      Tendsto (fun m => PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a aj (ξm m) z) atTop
        (𝓝 (PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a aj ξ z))) ∧
    (∀ m, MemLp (fun z => PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a aj (ξm m) z)
      (ENNReal.ofReal p.conjugate) (volume.restrict Q)) ∧
    MemLp (fun z => PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a aj ξ z)
      (ENNReal.ofReal p.conjugate) (volume.restrict Q) ∧
    Tendsto (fun m => eLpNorm
      (fun z => PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a aj (ξm m) z - PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a aj ξ z)
      (ENNReal.ofReal p.conjugate) (volume.restrict Q)) atTop (𝓝 0) := by
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let f : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    fun m z => PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a aj (ξm m) z
  let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a aj ξ z
  have hp' : 1 < p.conjugate :=
    (Real.HolderConjugate.conjExponent p.one_lt).symm.lt
  have hcont : Continuous (PParabolic.Equation.pFlux (n := n) p) := PParabolic.Equation.Internal.continuous_pFlux p
  have hfluxMeas : ∀ u : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      AEStronglyMeasurable u μ →
        AEStronglyMeasurable (fun z => PParabolic.Equation.pFlux p (u z)) μ := by
    intro u hu
    exact hcont.comp_aestronglyMeasurable hu
  have hf : ∀ m, AEStronglyMeasurable (f m) μ := by
    intro m
    change AEStronglyMeasurable
      (fun z => (PParabolic.Equation.pFlux p (aj z + ξm m z) - PParabolic.Equation.pFlux p (aj z)) -
        (PParabolic.Equation.pFlux p (a z + ξm m z) - PParabolic.Equation.pFlux p (a z))) μ
    exact (hfluxMeas (fun z => aj z + ξm m z) (haj.aestronglyMeasurable.add (hξm m).aestronglyMeasurable)).sub
      (hfluxMeas aj haj.aestronglyMeasurable) |>.sub
      ((hfluxMeas (fun z => a z + ξm m z) (ha.aestronglyMeasurable.add (hξm m).aestronglyMeasurable)).sub
        (hfluxMeas a ha.aestronglyMeasurable))
  have hpoint : ∀ᵐ z ∂μ,
      Tendsto (fun m => f m z) atTop (𝓝 (g z)) := by
    filter_upwards [hξconv] with z hz
    have h1 : Tendsto (fun m => PParabolic.Equation.pFlux p (aj z + ξm m z)) atTop
        (𝓝 (PParabolic.Equation.pFlux p (aj z + ξ z))) :=
      hcont.continuousAt.tendsto.comp (tendsto_const_nhds.add hz)
    have h2 : Tendsto (fun _ : ℕ => PParabolic.Equation.pFlux p (aj z)) atTop
        (𝓝 (PParabolic.Equation.pFlux p (aj z))) := tendsto_const_nhds
    have h3 : Tendsto (fun m => PParabolic.Equation.pFlux p (a z + ξm m z)) atTop
        (𝓝 (PParabolic.Equation.pFlux p (a z + ξ z))) :=
      hcont.continuousAt.tendsto.comp (tendsto_const_nhds.add hz)
    have h4 : Tendsto (fun _ : ℕ => PParabolic.Equation.pFlux p (a z)) atTop
        (𝓝 (PParabolic.Equation.pFlux p (a z))) := tendsto_const_nhds
    have he := (h1.sub h2).sub (h3.sub h4)
    simpa [f, g, PParabolic.Regularity.Internal.Resolutivity.firstFluxError] using he
  obtain ⟨B, hB, hξmB⟩ := hξmBound
  have hξMem : MemLp ξ p.q μ := by
    apply (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
    have hξmMeas m := (hξm m).aestronglyMeasurable
    have hξMeas := aestronglyMeasurable_of_tendsto_ae atTop hξmMeas hξconv
    have hlimnorm := MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm
      (p := p.q)
      hξmMeas ξ hξMeas hξconv
    have hlimbound : liminf (fun m => eLpNorm (ξm m) p.q μ) atTop ≤
        ENNReal.ofReal B := by
      calc
        _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal B) atTop :=
          liminf_le_liminf (Eventually.of_forall hξmB)
        _ = ENNReal.ofReal B := liminf_const _
    exact lt_of_le_of_lt (hlimnorm.trans hlimbound) ENNReal.ofReal_lt_top
  have hEseq : ∀ m, MemLp (f m) (ENNReal.ofReal p.conjugate) μ := by
    intro m
    change MemLp (fun z =>
      (PParabolic.Equation.pFlux p (aj z + ξm m z) - PParabolic.Equation.pFlux p (aj z)) -
        (PParabolic.Equation.pFlux p (a z + ξm m z) - PParabolic.Equation.pFlux p (a z)))
      (ENNReal.ofReal p.conjugate) μ
    have h1 := PParabolic.Equation.Internal.memLp_pFlux p (haj.add (hξm m))
    have h2 := PParabolic.Equation.Internal.memLp_pFlux p haj
    have h3 := PParabolic.Equation.Internal.memLp_pFlux p (ha.add (hξm m))
    have h4 := PParabolic.Equation.Internal.memLp_pFlux p ha
    exact (h1.sub h2).sub (h3.sub h4)
  have hElim : MemLp g (ENNReal.ofReal p.conjugate) μ := by
    change MemLp (fun z =>
      (PParabolic.Equation.pFlux p (aj z + ξ z) - PParabolic.Equation.pFlux p (aj z)) -
        (PParabolic.Equation.pFlux p (a z + ξ z) - PParabolic.Equation.pFlux p (a z)))
      (ENNReal.ofReal p.conjugate) μ
    have h1 := PParabolic.Equation.Internal.memLp_pFlux p (haj.add hξMem)
    have h2 := PParabolic.Equation.Internal.memLp_pFlux p haj
    have h3 := PParabolic.Equation.Internal.memLp_pFlux p (ha.add hξMem)
    have h4 := PParabolic.Equation.Internal.memLp_pFlux p ha
    exact (h1.sub h2).sub (h3.sub h4)
  have hg : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hf hpoint
  have hUI := PParabolic.Regularity.Internal.Resolutivity.first_absolute_continuity_uniform p hn Q hQ a aj ξm ha haj hξm
    ⟨B, hB, hξmB⟩
  have hUI' : UniformIntegrable (fun m z => ‖f m z‖ ^ p.conjugate) 1 μ := hUI
  have hlimit := Wiener.Resolutivity.tendsto_eLpNorm_of_tendsto_ae_of_power_ui
    (q := p.conjugate) hp' f g hf hg hpoint hUI'
  exact ⟨by simpa [f, g] using hpoint, hEseq, hElim,
    by simpa [f, g] using hlimit⟩

end Wiener.Resolutivity
