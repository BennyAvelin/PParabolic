/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Periodic.CellTelescoping
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.MeanInequalities

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
set_option linter.style.haveILetI false

noncomputable section

namespace PParabolic.FunctionSpaces.Internal.Periodic

def torusMean {n : ℕ} (ℓ : ℝ) [Fact (0 < ℓ)] (f : FlatTorus n ℓ → ℝ) : ℝ :=
  (∫ z, f z ∂torusVolume n ℓ) / ℓ ^ n

private theorem cell_volume_smooth {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] :
    volume (cell (n := n) ℓ (0 : Space n)) = ENNReal.ofReal (ℓ ^ n) := by
  have hset : cell (n := n) ℓ (0 : Space n) =
      univ.pi (fun _ : Fin n => Ioc (-(ℓ / 2)) (ℓ / 2)) := by
    ext x
    simp [cell]
  rw [hset, volume_pi_pi]
  have hinterval : volume (Ioc (-(ℓ / 2)) (ℓ / 2)) = ENNReal.ofReal ℓ := by
    rw [Real.volume_Ioc]
    congr 1
    ring
  simp only [hinterval, Finset.prod_const, Finset.card_fin]
  exact (ENNReal.ofReal_pow (le_of_lt Fact.out) n).symm

private theorem integral_average_rpow_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {m p : ℝ} (hm : 0 < m)
    (hμ : μ.real univ = m) (hp : 1 < p) (g : α → ℝ)
    (hg : MemLp g (ENNReal.ofReal p) μ) :
    |(∫ x, g x ∂μ) / m| ^ p ≤ (1 / m) * ∫ x, |g x| ^ p ∂μ := by
  let q : ℝ := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hone : MemLp (fun _ : α => (1 : ℝ)) (ENNReal.ofReal q) μ := by
    apply MemLp.of_bound aestronglyMeasurable_const 1
    exact ae_of_all _ fun _ => by norm_num
  have hholder := integral_mul_norm_le_Lp_mul_Lq hpq hg hone
  have hconst : ∫ x, ‖(1 : ℝ)‖ ^ q ∂μ = m := by simp [hμ]
  have hholder' : |∫ x, g x ∂μ| ≤
      (∫ x, |g x| ^ p ∂μ) ^ (1 / p) * m ^ (1 / q) := by
    calc
      |∫ x, g x ∂μ| ≤ ∫ x, |g x| ∂μ := abs_integral_le_integral_abs
      _ = ∫ x, ‖g x‖ * ‖(1 : ℝ)‖ ∂μ := by
        simp [Real.norm_eq_abs]
      _ ≤ _ := hholder
      _ = _ := by rw [hconst]; simp [Real.norm_eq_abs]
  have hA : 0 ≤ ∫ x, |g x| ^ p ∂μ := by
    apply integral_nonneg_of_ae
    exact ae_of_all _ fun x => by positivity
  have hp0 : 0 ≤ p := le_of_lt (lt_trans zero_lt_one hp)
  have hpow := Real.rpow_le_rpow (abs_nonneg _) hholder' hp0
  have hpExp : (1 / p) * p = 1 := by field_simp [hp.ne']
  have hqExp : (1 / q) * p = p - 1 := by
    calc
      (1 / q) * p = p / q := by ring
      _ = p - 1 := hpq.div_conj_eq_sub_one
  have hpower : |∫ x, g x ∂μ| ^ p ≤ m ^ (p - 1) * ∫ x, |g x| ^ p ∂μ := by
    calc
      |∫ x, g x ∂μ| ^ p ≤
          ((∫ x, |g x| ^ p ∂μ) ^ (1 / p) * m ^ (1 / q)) ^ p := hpow
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        rw [← Real.rpow_mul hA, ← Real.rpow_mul (le_of_lt hm)]
        rw [hpExp, hqExp, Real.rpow_one]
        ring
  calc
    |(∫ x, g x ∂μ) / m| ^ p = |∫ x, g x ∂μ| ^ p / m ^ p := by
      rw [abs_div, abs_of_pos hm, Real.div_rpow (abs_nonneg _) (le_of_lt hm)]
    _ ≤ (m ^ (p - 1) * ∫ x, |g x| ^ p ∂μ) / m ^ p :=
      div_le_div_of_nonneg_right hpower (by positivity)
    _ = _ := by
      rw [Real.rpow_sub hm p 1, Real.rpow_one]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hm p)] <;> ring

private theorem memLp_continuous_torus {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {E : Type*} [NormedAddCommGroup E] {q : ℝ≥0∞}
    (f : FlatTorus n ℓ → E) (hf : Continuous f) :
    MemLp f q (torusVolume n ℓ) := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hf).isBounded.exists_norm_le
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards with z
  exact hC (f z) ⟨z, Set.mem_univ _, rfl⟩

theorem smooth_torus_mean_poincare {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (p : Exponent)
    {f : FlatTorus n ℓ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ quotient ℓ)) :
    (eLpNorm (fun z => f z - torusMean ℓ f) p.q (torusVolume n ℓ)).toReal ≤
      ((n : ℝ) * ℓ) * (eLpNorm (periodicGradient ℓ f) p.q (torusVolume n ℓ)).toReal := by
  let Q : Set (Space n) := cell ℓ 0
  let F : Space n → ℝ := f ∘ quotient ℓ
  let μQ : Measure (Space n) := volume.restrict Q
  have hℓ : 0 < ℓ := Fact.out
  have hQmeas : MeasurableSet Q := by
    simpa [Q, cell] using (MeasurableSet.univ_pi' (fun _ : Fin n => measurableSet_Ioc))
  have hK : IsCompact (Set.univ.pi (fun _ : Fin n => Icc (-(ℓ / 2)) (ℓ / 2))) := by
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hQsub : Q ⊆ Set.univ.pi (fun _ : Fin n => Icc (-(ℓ / 2)) (ℓ / 2)) := by
    intro x hx
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    intro i
    exact Ioc_subset_Icc_self (by simpa [Q, cell] using hx i)
  have hQfinite : volume Q < ∞ := by
    exact (measure_mono hQsub).trans_lt hK.measure_lt_top
  haveI : IsFiniteMeasure μQ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact hQfinite
  have hvol : ∫ x in Q, (1 : ℝ) ∂volume = ℓ ^ n := by
    rw [setIntegral_const]
    simp [Q, cell_volume_smooth, Measure.real,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ ℓ ^ n)]
  have hvolμ : μQ.real univ = ℓ ^ n := by
    simpa [μQ, Measure.real] using hvol
  have hmp := measurePreserving_quotient_cell ℓ (0 : Space n)
  have hquot : Continuous (quotient ℓ : Space n → FlatTorus n ℓ) := by
    apply continuous_pi
    intro i
    exact (AddCircle.continuous_mk' ℓ).comp (continuous_apply i)
  have hFcont : Continuous F := by
    exact (continuous_of_continuous_quotient_lift hf.continuous).comp
      hquot
  have hfcont : Continuous f := continuous_of_continuous_quotient_lift hf.continuous
  have hFint : Integrable F μQ := by
    have hc := hFcont.continuousOn.integrableOn_compact (μ := volume) hK
    exact hc.mono_set hQsub
  have hMeanTrans : (∫ z, f z ∂torusVolume n ℓ) = ∫ x in Q, F x ∂volume := by
    rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable hfcont.aestronglyMeasurable
  have hmean : torusMean ℓ f = (∫ x in Q, F x ∂volume) / ℓ ^ n := by
    simp [torusMean, hMeanTrans]
  have hgradcont : Continuous (periodicGradient ℓ f) := continuous_periodicGradient hf
  have hgradCoord (x : Space n) (i : Fin n) :
      fderiv ℝ F x (basisVec i) = periodicGradient ℓ f (quotient ℓ x) i := by
    have h := periodicGradient_pullback (u := f) hf x
    have hi := congrArg (fun v : HilbertVec n => v i) h
    simpa [F, HilbertVec.ofVec, basisVec] using hi.symm
  have hderNormCont : Continuous (fun x : Space n =>
      ‖periodicGradient ℓ f (quotient ℓ x)‖ ^ p.val) := by
    exact (Real.continuous_rpow_const p.pos.le).comp
      (continuous_norm.comp (hgradcont.comp hquot))
  have hderTorusCont : Continuous (fun z : FlatTorus n ℓ =>
      ‖periodicGradient ℓ f z‖ ^ p.val) :=
    (Real.continuous_rpow_const p.pos.le).comp (continuous_norm.comp hgradcont)
  have hderTrans :
      (∫ x in Q, ‖periodicGradient ℓ f (quotient ℓ x)‖ ^ p.val ∂volume) =
        ∫ z, ‖periodicGradient ℓ f z‖ ^ p.val ∂torusVolume n ℓ := by
    symm
    rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable hderTorusCont.aestronglyMeasurable

  have hm : 0 < ℓ ^ n := pow_pos hℓ n
  have hJensen (x : Space n) :
      |F x - torusMean ℓ f| ^ p.val ≤
        (1 / ℓ ^ n) * ∫ y in Q, |F x - F y| ^ p.val ∂volume := by
    let H : Space n → ℝ := fun y => F x - F y
    have hHcont : Continuous H := continuous_const.sub hFcont
    obtain ⟨C, hC⟩ := (hK.image hHcont).isBounded.exists_norm_le
    have hHbound : ∀ᵐ y ∂μQ, ‖H y‖ ≤ C := by
      filter_upwards [ae_restrict_mem hQmeas] with y hy
      exact hC (H y) ⟨y, hQsub hy, rfl⟩
    have hHmem : MemLp H (ENNReal.ofReal p.val) μQ :=
      MemLp.of_bound hHcont.aestronglyMeasurable C hHbound
    have hHformula : ∫ y, H y ∂μQ = ℓ ^ n * (F x - torusMean ℓ f) := by
      have hsub := integral_sub (integrable_const (F x)) hFint
      have hconst : ∫ y, (F x) ∂μQ = ℓ ^ n * F x := by
        rw [integral_const]
        simpa [smul_eq_mul] using congrArg (fun r : ℝ => r * F x) hvolμ
      calc
        ∫ y, H y ∂μQ = (∫ y, (F x) ∂μQ) - ∫ y, F y ∂μQ := by
          simpa [H] using hsub
        _ = ℓ ^ n * (F x - torusMean ℓ f) := by
          rw [hconst, hmean]
          change ℓ ^ n * F x - (∫ y in Q, F y ∂volume) =
            ℓ ^ n * (F x - (∫ y in Q, F y ∂volume) / ℓ ^ n)
          field_simp [ne_of_gt hm]
    have hJ := integral_average_rpow_le μQ hm hvolμ p.one_lt H hHmem
    rw [hHformula] at hJ
    have hcancel : (ℓ ^ n * (F x - torusMean ℓ f)) / ℓ ^ n =
        F x - torusMean ℓ f := mul_div_cancel_left₀ _ hm.ne'
    rw [hcancel] at hJ
    simpa [H, μQ] using hJ

  let D : Space n × Space n → ℝ := fun xy => |F xy.1 - F xy.2| ^ p.val
  let Δ : ℕ → Space n × Space n → ℝ := fun k xy =>
    F (cellSplice (k + 1) xy.1 xy.2) - F (cellSplice k xy.1 xy.2)
  let Di : Fin n → Space n × Space n → ℝ := fun i xy => |Δ i xy| ^ p.val
  have hDcont : Continuous D := by
    exact (Real.continuous_rpow_const p.pos.le).comp
      (continuous_abs.comp ((hFcont.comp continuous_fst).sub (hFcont.comp continuous_snd)))
  have hKK : IsCompact
      (Set.univ.pi (fun _ : Fin n => Icc (-(ℓ / 2)) (ℓ / 2)) ×ˢ
        Set.univ.pi (fun _ : Fin n => Icc (-(ℓ / 2)) (ℓ / 2))) := hK.prod hK
  have hDDintOn : IntegrableOn D (Q ×ˢ Q) (volume.prod volume) := by
    have hc := hDcont.continuousOn.integrableOn_compact (μ := volume.prod volume) hKK
    exact hc.mono_set (Set.prod_mono hQsub hQsub)
  have hDDint : Integrable D (μQ.prod μQ) := by
    simpa only [← Measure.prod_restrict, IntegrableOn] using hDDintOn
  have hspliceCont (k : ℕ) :
      Continuous (fun xy : Space n × Space n => cellSplice k xy.1 xy.2) := by
    apply continuous_pi
    intro i
    simp only [cellSplice]
    split_ifs with h
    · exact (continuous_apply i).comp continuous_snd
    · exact (continuous_apply i).comp continuous_fst
  have hDiCont (i : Fin n) : Continuous (Di i) := by
    change Continuous (fun xy : Space n × Space n =>
      |F (cellSplice (i.val + 1) xy.1 xy.2) - F (cellSplice i.val xy.1 xy.2)| ^ p.val)
    exact (Real.continuous_rpow_const p.pos.le).comp
      (continuous_abs.comp
        ((hFcont.comp (hspliceCont (i.val + 1))).sub (hFcont.comp (hspliceCont i.val))))
  have htel (xy : Space n × Space n) :
      (∑ i : Fin n, Δ i xy) = F xy.2 - F xy.1 := by
    calc
      (∑ i : Fin n, Δ i xy) = ∑ k ∈ Finset.range n, Δ k xy :=
        Fin.sum_univ_eq_sum_range (fun k => Δ k xy) n
      _ = F xy.2 - F xy.1 := by
        calc
          _ = F (cellSplice n xy.1 xy.2) - F (cellSplice 0 xy.1 xy.2) := by
            simpa [Δ] using
              (Finset.sum_range_sub (fun k => F (cellSplice k xy.1 xy.2)) n)
          _ = F xy.2 - F xy.1 := by
            have hEnd : cellSplice n xy.1 xy.2 = xy.2 := by
              funext j
              simp [cellSplice, j.isLt]
            have hStart : cellSplice 0 xy.1 xy.2 = xy.1 := by
              funext j
              simp [cellSplice]
            rw [hEnd, hStart]
  have hsumRpow (xy : Space n × Space n) :
      (∑ i : Fin n, |Δ i xy|) ^ p.val ≤
        (n : ℝ) ^ (p.val - 1) * ∑ i : Fin n, Di i xy := by
    simpa [Di, Finset.card_univ] using
      (Real.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun i : Fin n => Δ i xy)
        p.one_lt.le)
  have hDpoint (xy : Space n × Space n) :
      D xy ≤ (n : ℝ) ^ (p.val - 1) * ∑ i : Fin n, Di i xy := by
    dsimp [D]
    have hAbs : |F xy.1 - F xy.2| ≤ ∑ i : Fin n, |Δ i xy| := by
      calc
        |F xy.1 - F xy.2| = |F xy.2 - F xy.1| := abs_sub_comm _ _
        _ = |∑ i : Fin n, Δ i xy| := by rw [htel]
        _ ≤ ∑ i : Fin n, |Δ i xy| := by
          simpa using Finset.abs_sum_le_sum_abs (fun i : Fin n => Δ i xy) Finset.univ
    calc
      |F xy.1 - F xy.2| ^ p.val ≤ (∑ i : Fin n, |Δ i xy|) ^ p.val := by
        exact Real.rpow_le_rpow (abs_nonneg _) hAbs p.pos.le
      _ ≤ _ := hsumRpow xy
  let R : Space n × Space n → ℝ := fun xy =>
    (n : ℝ) ^ (p.val - 1) * ∑ i : Fin n, Di i xy
  have hRcont : Continuous R := by
    change Continuous (fun xy => (n : ℝ) ^ (p.val - 1) * ∑ i : Fin n, Di i xy)
    exact continuous_const.mul <| continuous_finset_sum Finset.univ (by
      intro i hi
      exact hDiCont i)
  have hRRintOn : IntegrableOn R (Q ×ˢ Q) (volume.prod volume) := by
    have hc := hRcont.continuousOn.integrableOn_compact (μ := volume.prod volume) hKK
    exact hc.mono_set (Set.prod_mono hQsub hQsub)
  have hDiIntOn (i : Fin n) : IntegrableOn (Di i) (Q ×ˢ Q) (volume.prod volume) := by
    have hc := (hDiCont i).continuousOn.integrableOn_compact
      (μ := volume.prod volume) hKK
    exact hc.mono_set (Set.prod_mono hQsub hQsub)
  have hDiInt (i : Fin n) : Integrable (Di i) (μQ.prod μQ) := by
    simpa only [← Measure.prod_restrict, IntegrableOn] using hDiIntOn i
  have hRint : Integrable R (μQ.prod μQ) := by
    simpa only [← Measure.prod_restrict, IntegrableOn] using hRRintOn
  have hPairMono :
      (∫ z in Q ×ˢ Q, D z ∂(volume.prod volume)) ≤
        ∫ z in Q ×ˢ Q, R z ∂(volume.prod volume) := by
    apply setIntegral_mono_on hDDintOn hRRintOn (hQmeas.prod hQmeas)
    intro z hz
    simpa [R] using hDpoint z
  have hPairBound :
      (∫ x in Q, ∫ y in Q, D (x, y) ∂volume ∂volume) ≤
        (n : ℝ) ^ (p.val - 1) * ∑ i : Fin n,
          ∫ x in Q, ∫ y in Q, Di i (x, y) ∂volume ∂volume := by
    calc
      _ = ∫ z in Q ×ˢ Q, D z ∂(volume.prod volume) :=
        (setIntegral_prod D hDDintOn).symm
      _ ≤ ∫ z in Q ×ˢ Q, R z ∂(volume.prod volume) := hPairMono
      _ = (n : ℝ) ^ (p.val - 1) * ∑ i : Fin n,
            ∫ x in Q, ∫ y in Q, Di i (x, y) ∂volume ∂volume := by
        calc
          _ = ∫ z, R z ∂(μQ.prod μQ) := by
            change ∫ z, R z ∂((volume.prod volume).restrict (Q ×ˢ Q)) = _
            rw [← Measure.prod_restrict Q Q]
          _ = (n : ℝ) ^ (p.val - 1) * ∑ i : Fin n, ∫ z, Di i z ∂(μQ.prod μQ) := by
            dsimp [R]
            rw [integral_const_mul,
              integral_finset_sum Finset.univ (fun i _ => hDiInt i)]
          _ = _ := by
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            simpa [μQ] using (integral_prod (Di i) (hDiInt i))
  have hLeftCont : Continuous (fun x : Space n => |F x - torusMean ℓ f| ^ p.val) := by
    exact (Real.continuous_rpow_const p.pos.le).comp
      (continuous_abs.comp (hFcont.sub continuous_const))
  have hLeftInt : IntegrableOn (fun x : Space n => |F x - torusMean ℓ f| ^ p.val)
      Q volume := by
    have hc := hLeftCont.continuousOn.integrableOn_compact (μ := volume) hK
    exact hc.mono_set hQsub
  have hRightInt : IntegrableOn
      (fun x : Space n => (1 / ℓ ^ n) * ∫ y, D (x, y) ∂μQ) Q volume := by
    change Integrable (fun x : Space n => (1 / ℓ ^ n) * ∫ y, D (x, y) ∂μQ) μQ
    exact hDDint.integral_prod_left.const_mul (1 / ℓ ^ n)
  have hJensenIntegral :
      (∫ x in Q, |F x - torusMean ℓ f| ^ p.val ∂volume) ≤
        (1 / ℓ ^ n) * ∫ x in Q, ∫ y in Q, D (x, y) ∂volume ∂volume := by
    calc
      _ ≤ ∫ x in Q, (1 / ℓ ^ n) * ∫ y, D (x, y) ∂μQ ∂volume :=
        setIntegral_mono_on hLeftInt hRightInt hQmeas (fun x _ => hJensen x)
      _ = (1 / ℓ ^ n) * ∫ x in Q, ∫ y in Q, D (x, y) ∂volume ∂volume := by
        rw [integral_const_mul]

  have hExp : (1 / p.val) * p.val = 1 := by field_simp [p.pos.ne']
  have hStepPower (i : Fin n) :
      (∫ x in Q, ∫ y in Q, Di i (x, y) ∂volume ∂volume) ≤
        ℓ ^ n * ℓ ^ p.val *
          ∫ x in Q, |fderiv ℝ F x (basisVec i)| ^ p.val ∂volume := by
    have hstep := cell_coordinate_step (ℓ := ℓ) p F hf i
    have hstep' :
        (∫ x in Q, ∫ y in Q, Di i (x, y) ∂volume ∂volume) ^ (1 / p.val) ≤
          (ℓ ^ n) ^ (1 / p.val) * ℓ *
            (∫ x in Q, |fderiv ℝ F x (basisVec i)| ^ p.val ∂volume) ^
              (1 / p.val) := by
      simpa [Q, Di, Δ] using hstep
    have hA : 0 ≤ ∫ x in Q, ∫ y in Q, Di i (x, y) ∂volume ∂volume := by
      rw [← setIntegral_prod (Di i) (hDiIntOn i)]
      apply setIntegral_nonneg_of_ae_restrict
      exact ae_of_all _ fun z => by positivity
    have hB : 0 ≤ ∫ x in Q, |fderiv ℝ F x (basisVec i)| ^ p.val ∂volume := by
      apply setIntegral_nonneg_of_ae_restrict
      exact ae_of_all _ fun x => by positivity
    have hpow := Real.rpow_le_rpow
      (by positivity : 0 ≤ (∫ x in Q, ∫ y in Q, Di i (x, y) ∂volume ∂volume) ^
        (1 / p.val)) hstep' p.pos.le
    calc
      ∫ x in Q, ∫ y in Q, Di i (x, y) ∂volume ∂volume =
          ((∫ x in Q, ∫ y in Q, Di i (x, y) ∂volume ∂volume) ^ (1 / p.val)) ^ p.val := by
        rw [← Real.rpow_mul hA, hExp, Real.rpow_one]
      _ ≤ _ := hpow
      _ = ((ℓ ^ n) ^ (1 / p.val) * ℓ *
            (∫ x in Q, |fderiv ℝ F x (basisVec i)| ^ p.val ∂volume) ^
              (1 / p.val)) ^ p.val := by
        rfl
      _ = ℓ ^ n * ℓ ^ p.val *
            ∫ x in Q, |fderiv ℝ F x (basisVec i)| ^ p.val ∂volume := by
        calc
          _ = ((ℓ ^ n) ^ (1 / p.val)) ^ p.val * ℓ ^ p.val *
                ((∫ x in Q, |fderiv ℝ F x (basisVec i)| ^ p.val ∂volume) ^ (1 / p.val)) ^ p.val := by
              rw [Real.mul_rpow (by positivity) (by positivity)]
              rw [Real.mul_rpow (by positivity) (by positivity)]
          _ = _ := by
            rw [← Real.rpow_mul (by positivity : 0 ≤ ℓ ^ n) (1 / p.val) p.val,
              hExp, Real.rpow_one]
            rw [← Real.rpow_mul hB (1 / p.val) p.val, hExp, Real.rpow_one]

  have hPartialCont (i : Fin n) : Continuous (fun x : Space n =>
      |fderiv ℝ F x (basisVec i)| ^ p.val) := by
    have hder : Continuous (fun x : Space n => fderiv ℝ F x (basisVec i)) :=
      (hf.continuous_fderiv_apply (by norm_num)).comp
        (continuous_id.prodMk continuous_const)
    exact (Real.continuous_rpow_const p.pos.le).comp (continuous_abs.comp hder)
  have hPartialInt (i : Fin n) : IntegrableOn
      (fun x : Space n => |fderiv ℝ F x (basisVec i)| ^ p.val) Q volume := by
    have hc := (hPartialCont i).continuousOn.integrableOn_compact (μ := volume) hK
    exact hc.mono_set hQsub
  have hGradCellInt : IntegrableOn
      (fun x : Space n => ‖periodicGradient ℓ f (quotient ℓ x)‖ ^ p.val) Q volume := by
    have hc := hderNormCont.continuousOn.integrableOn_compact (μ := volume) hK
    exact hc.mono_set hQsub
  have hCoordPoint (x : Space n) (i : Fin n) :
      |fderiv ℝ F x (basisVec i)| ^ p.val ≤
        ‖periodicGradient ℓ f (quotient ℓ x)‖ ^ p.val := by
    have hcoord : |periodicGradient ℓ f (quotient ℓ x) i| ≤
        ‖periodicGradient ℓ f (quotient ℓ x)‖ := by
      calc
        |periodicGradient ℓ f (quotient ℓ x) i| =
            ‖periodicGradient ℓ f (quotient ℓ x) i‖ := by rw [Real.norm_eq_abs]
        _ ≤ _ := PiLp.norm_apply_le (periodicGradient ℓ f (quotient ℓ x)) i
    rw [hgradCoord x i]
    exact Real.rpow_le_rpow (abs_nonneg _) hcoord p.pos.le
  have hCoordIntegral (i : Fin n) :
      (∫ x in Q, |fderiv ℝ F x (basisVec i)| ^ p.val ∂volume) ≤
        ∫ x in Q, ‖periodicGradient ℓ f (quotient ℓ x)‖ ^ p.val ∂volume := by
    exact setIntegral_mono_on (hPartialInt i) hGradCellInt hQmeas
      (fun x _ => hCoordPoint x i)
  have hsumCoord :
      (∑ i : Fin n, ∫ x in Q, |fderiv ℝ F x (basisVec i)| ^ p.val ∂volume) ≤
        (n : ℝ) * ∫ x in Q, ‖periodicGradient ℓ f (quotient ℓ x)‖ ^ p.val ∂volume := by
    calc
      _ ≤ ∑ i : Fin n, ∫ x in Q,
          ‖periodicGradient ℓ f (quotient ℓ x)‖ ^ p.val ∂volume :=
        Finset.sum_le_sum fun i _ => hCoordIntegral i
      _ = _ := by simp
  have hsumStep :
      (∑ i : Fin n, ∫ x in Q, ∫ y in Q, Di i (x, y) ∂volume ∂volume) ≤
        ℓ ^ n * ℓ ^ p.val *
          ∑ i : Fin n, ∫ x in Q, |fderiv ℝ F x (basisVec i)| ^ p.val ∂volume := by
    calc
      _ ≤ ∑ i : Fin n,
          ℓ ^ n * ℓ ^ p.val * ∫ x in Q,
            |fderiv ℝ F x (basisVec i)| ^ p.val ∂volume :=
        Finset.sum_le_sum fun i _ => hStepPower i
      _ = _ := by simp [Finset.mul_sum]

  have hnpow : (n : ℝ) ^ (p.val - 1) * (n : ℝ) = (n : ℝ) ^ p.val := by
    by_cases hn : n = 0
    · subst n
      simp [Real.zero_rpow, p.pos.ne', ne_of_gt (sub_pos.mpr p.one_lt)]
    · have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      calc
        (n : ℝ) ^ (p.val - 1) * (n : ℝ) =
            (n : ℝ) ^ (p.val - 1) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((p.val - 1) + 1) := (Real.rpow_add hnpos _ _).symm
        _ = (n : ℝ) ^ p.val := by congr 1 <;> ring
  have hPairUpper :
      (∫ x in Q, ∫ y in Q, D (x, y) ∂volume ∂volume) ≤
        (n : ℝ) ^ (p.val - 1) *
          (ℓ ^ n * ℓ ^ p.val *
            ((n : ℝ) * ∫ x in Q,
              ‖periodicGradient ℓ f (quotient ℓ x)‖ ^ p.val ∂volume)) := by
    calc
      _ ≤ (n : ℝ) ^ (p.val - 1) *
            ∑ i : Fin n, ∫ x in Q, ∫ y in Q, Di i (x, y) ∂volume ∂volume := hPairBound
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left hsumStep (Real.rpow_nonneg (by positivity) _)
      _ ≤ _ := by
        have hcoef : 0 ≤ (n : ℝ) ^ (p.val - 1) * (ℓ ^ n * ℓ ^ p.val) := by positivity
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hsumCoord hcoef
  have hmeanPower :
      (∫ x in Q, |F x - torusMean ℓ f| ^ p.val ∂volume) ≤
        (n : ℝ) ^ p.val * ℓ ^ p.val *
          ∫ x in Q, ‖periodicGradient ℓ f (quotient ℓ x)‖ ^ p.val ∂volume := by
    calc
      _ ≤ (1 / ℓ ^ n) * ∫ x in Q, ∫ y in Q, D (x, y) ∂volume ∂volume := hJensenIntegral
      _ ≤ (1 / ℓ ^ n) * ((n : ℝ) ^ (p.val - 1) *
            (ℓ ^ n * ℓ ^ p.val *
              ((n : ℝ) * ∫ x in Q,
                ‖periodicGradient ℓ f (quotient ℓ x)‖ ^ p.val ∂volume))) :=
        mul_le_mul_of_nonneg_left hPairUpper (by positivity)
      _ = (n : ℝ) ^ p.val * ℓ ^ p.val *
            ∫ x in Q, ‖periodicGradient ℓ f (quotient ℓ x)‖ ^ p.val ∂volume := by
        calc
          _ = ((n : ℝ) ^ (p.val - 1) * (n : ℝ)) * ℓ ^ p.val *
                ∫ x in Q, ‖periodicGradient ℓ f (quotient ℓ x)‖ ^ p.val ∂volume := by
              field_simp [ne_of_gt hm]
          _ = _ := by rw [hnpow]

  have hmeanNonneg : 0 ≤ ∫ x in Q, |F x - torusMean ℓ f| ^ p.val ∂volume := by
    apply setIntegral_nonneg_of_ae_restrict
    exact ae_of_all _ fun x => by positivity
  have hgradNonneg : 0 ≤
      ∫ x in Q, ‖periodicGradient ℓ f (quotient ℓ x)‖ ^ p.val ∂volume := by
    apply setIntegral_nonneg_of_ae_restrict
    exact ae_of_all _ fun x => by positivity
  have hrootProduct :
      ((n : ℝ) ^ p.val * ℓ ^ p.val *
        ∫ x in Q, ‖periodicGradient ℓ f (quotient ℓ x)‖ ^ p.val ∂volume) ^
          (1 / p.val) =
        (n : ℝ) * ℓ *
          (∫ x in Q, ‖periodicGradient ℓ f (quotient ℓ x)‖ ^ p.val ∂volume) ^
            (1 / p.val) := by
    calc
      _ = ((n : ℝ) ^ p.val) ^ (1 / p.val) * (ℓ ^ p.val) ^ (1 / p.val) *
            (∫ x in Q, ‖periodicGradient ℓ f (quotient ℓ x)‖ ^ p.val ∂volume) ^
              (1 / p.val) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        rw [Real.mul_rpow (by positivity) (by positivity)]
      _ = _ := by
        rw [← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ)) p.val (1 / p.val),
          ← Real.rpow_mul (le_of_lt hℓ) p.val (1 / p.val)]
        rw [show p.val * (1 / p.val) = 1 by field_simp [p.pos.ne'],
          Real.rpow_one, Real.rpow_one]
  have hrootBound :
      (∫ x in Q, |F x - torusMean ℓ f| ^ p.val ∂volume) ^ (1 / p.val) ≤
        (n : ℝ) * ℓ *
          (∫ x in Q, ‖periodicGradient ℓ f (quotient ℓ x)‖ ^ p.val ∂volume) ^
            (1 / p.val) := by
    calc
      _ ≤ ((n : ℝ) ^ p.val * ℓ ^ p.val *
            ∫ x in Q, ‖periodicGradient ℓ f (quotient ℓ x)‖ ^ p.val ∂volume) ^
              (1 / p.val) :=
        Real.rpow_le_rpow hmeanNonneg hmeanPower (one_div_nonneg.mpr p.pos.le)
      _ = _ := hrootProduct

  have hleftMem : MemLp (fun z => f z - torusMean ℓ f) p.q (torusVolume n ℓ) :=
    memLp_continuous_torus _ (hfcont.sub continuous_const)
  have hrightMem : MemLp (periodicGradient ℓ f) p.q (torusVolume n ℓ) :=
    memLp_continuous_torus _ hgradcont
  have hq0 : p.q ≠ 0 := by
    intro h
    have hpnonpos : p.val ≤ 0 := by
      apply (ENNReal.ofReal_eq_zero).mp
      simpa [Exponent.q] using h
    exact (not_le_of_gt p.pos) hpnonpos
  have hqtop : p.q ≠ ∞ := ENNReal.coe_ne_top
  have hleftNorm := hleftMem.eLpNorm_eq_integral_rpow_norm hq0 hqtop
  have hrightNorm := hrightMem.eLpNorm_eq_integral_rpow_norm hq0 hqtop
  have hleftNorm' :
      eLpNorm (fun z => f z - torusMean ℓ f) p.q (torusVolume n ℓ) =
        ENNReal.ofReal ((∫ z, |f z - torusMean ℓ f| ^ p.val ∂torusVolume n ℓ) ^
          (1 / p.val)) := by
    simpa [Real.norm_eq_abs, Exponent.q_toReal] using hleftNorm
  have hrightNorm' :
      eLpNorm (periodicGradient ℓ f) p.q (torusVolume n ℓ) =
        ENNReal.ofReal ((∫ z, ‖periodicGradient ℓ f z‖ ^ p.val ∂torusVolume n ℓ) ^
          (1 / p.val)) := by
    simpa [Exponent.q_toReal] using hrightNorm
  have hleftTorusCont : Continuous (fun z : FlatTorus n ℓ =>
      |f z - torusMean ℓ f| ^ p.val) := by
    exact (Real.continuous_rpow_const p.pos.le).comp
      (continuous_abs.comp (hfcont.sub continuous_const))
  have hleftTorusTrans :
      (∫ x in Q, |F x - torusMean ℓ f| ^ p.val ∂volume) =
        ∫ z, |f z - torusMean ℓ f| ^ p.val ∂torusVolume n ℓ := by
    symm
    rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable
      hleftTorusCont.aestronglyMeasurable
  rw [hleftNorm', hrightNorm']
  simp only [ENNReal.toReal_ofReal (by positivity :
    0 ≤ (∫ z, |f z - torusMean ℓ f| ^ p.val ∂torusVolume n ℓ) ^ (1 / p.val)),
    ENNReal.toReal_ofReal (by positivity :
    0 ≤ (∫ z, ‖periodicGradient ℓ f z‖ ^ p.val ∂torusVolume n ℓ) ^ (1 / p.val))]
  rw [hleftTorusTrans, hderTrans] at hrootBound
  exact hrootBound

end PParabolic.FunctionSpaces.Internal.Periodic
