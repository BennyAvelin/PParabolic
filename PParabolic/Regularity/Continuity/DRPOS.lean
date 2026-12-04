/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Regularity.Continuity.IntrinsicTimeChange
import PParabolic.Regularity.Continuity.ExpansionOfPositivity
import PParabolic.Regularity.Continuity.NormalizedLowSetIteration.LowSetIterationWithTrace
import PParabolic.Equation.Weak.CarrierAdapters
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity


/-! The source L¹ Lebesgue-time hypothesis is written in its right-average form,
which is the common trace contract used by the degenerate and linear clauses. -/

public section
noncomputable section

namespace Wiener.Resolutivity.Regularity

open Set MeasureTheory Filter
open scoped ENNReal Topology

private theorem drpos_real_trace_to_ennreal {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp1 : 1 < p.val) (hp2 : p.val < 2)
    (M ρ δ : ℝ) (hM : 0 < M) (hρ : 0 < ρ) (hδ : 0 < δ)
    (s : ℝ) (y : PParabolic.Space n) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSupersolution p U u)
    (hcover : closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y) ×ˢ Icc s
      (s + δ*M^(2-p.val)*ρ^p.val) ⊆ U)
    (hf : Integrable (fun x : PParabolic.Space n => u (x,s))
      (volume.restrict {x | ∀ i, |x i-y i| < ρ}))
    (htrace : ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧
      ∀ h : ℝ, 0 < h → h < d →
        (∫ t in Ioo s (s+h), ∫ x in {x : PParabolic.Space n | ∀ i, |x i-y i| < ρ},
          |u (x,t)-u (x,s)|) < e*h) :
    Tendsto (fun r : ℝ => (ENNReal.ofReal r)⁻¹ *
      ∫⁻ t in Ioo s (s+r), ∫⁻ x in {x : PParabolic.Space n | ∀ i, |x i-y i| < ρ},
        ‖u (x,t)-u (x,s)‖ₑ) (𝓝[>] 0) (𝓝 0) := by
  let T : ℝ := δ*M^(2-p.val)*ρ^p.val
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨G,hGraw⟩ :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU u).mp hu
  have hcover' : closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y) ×ˢ Icc s (s+T) ⊆ U := by
    simpa only [T] using hcover
  have hFacts := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_source_trace_facts hn p hp1 hp2 M ρ δ hM hρ hδ
    s y U hU u hu G hGraw hcover'
  dsimp only at hFacts
  rcases hFacts with ⟨_,_,_,hIntU,_,_⟩
  let K : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < ρ}
  let D4 : Set (PParabolic.Space n) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y
  let μ : Measure (PParabolic.Space n) := volume.restrict K
  let μ4 : Measure (PParabolic.Space n) := volume.restrict D4
  let ν : Measure ℝ := volume.restrict (Ioo s (s+T))
  have hKD4 : K ⊆ D4 := by
    intro x hx i
    exact lt_trans (hx i) (by nlinarith [hρ])
  have hIntD4 : Integrable u (μ4.prod ν) := by
    simpa only [μ4,ν,D4,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hIntU
  have hInt : Integrable u (μ.prod ν) :=
    hIntD4.mono_measure (Measure.prod_mono
      (Measure.restrict_mono hKD4 le_rfl) le_rfl)
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr
    (measure_Ioo_lt_top.ne : volume (Ioo s (s+T)) ≠ ⊤)
  have hfProd : Integrable (fun z : PParabolic.Space n × ℝ => u (z.1,s)) (μ.prod ν) := by
    exact hf.comp_fst ν
  have hDiff : Integrable (fun z : PParabolic.Space n × ℝ => u z-u (z.1,s)) (μ.prod ν) := by
    exact hInt.sub hfProd
  have hAbs : Integrable (fun z : PParabolic.Space n × ℝ => |u z-u (z.1,s)|) (μ.prod ν) := by
    simpa only [Real.norm_eq_abs] using hDiff.norm
  let A : ℝ → ℝ := fun h =>
    ∫ t in Ioo s (s+h), ∫ x in K, |u (x,t)-u (x,s)|
  have hRealEq (h : ℝ) (hh : 0 < h) (hsmall : h < T) :
      A h = ∫ z, |u z-u (z.1,s)| ∂(μ.prod (volume.restrict (Ioo s (s+h)))) := by
    have hsub : Ioo s (s+h) ⊆ Ioo s (s+T) := by
      intro t ht
      exact ⟨ht.1,lt_trans ht.2 (by linarith)⟩
    have hAbsH : Integrable (fun z : PParabolic.Space n × ℝ => |u z-u (z.1,s)|)
        (μ.prod (volume.restrict (Ioo s (s+h)))) :=
      hAbs.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl))
    have hprod := MeasureTheory.integral_prod_symm
      (fun z : PParabolic.Space n × ℝ => |u z-u (z.1,s)|) hAbsH
    simpa only [A,μ,K] using hprod.symm
  have hENNRealEq (h : ℝ) (hh : 0 < h) (hsmall : h < T) :
      (∫⁻ t in Ioo s (s+h), ∫⁻ x in K, ‖u (x,t)-u (x,s)‖ₑ) =
        ENNReal.ofReal (A h) := by
    have hsub : Ioo s (s+h) ⊆ Ioo s (s+T) := by
      intro t ht
      exact ⟨ht.1,lt_trans ht.2 (by linarith)⟩
    have hAbsH : Integrable (fun z : PParabolic.Space n × ℝ => |u z-u (z.1,s)|)
        (μ.prod (volume.restrict (Ioo s (s+h)))) :=
      hAbs.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl))
    have hDiffH : Integrable (fun z : PParabolic.Space n × ℝ => u z-u (z.1,s))
        (μ.prod (volume.restrict (Ioo s (s+h)))) :=
      hDiff.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl))
    have hAEM : AEMeasurable (fun z : PParabolic.Space n × ℝ => ‖u z-u (z.1,s)‖ₑ)
        (μ.prod (volume.restrict (Ioo s (s+h)))) :=
      hDiffH.aestronglyMeasurable.enorm
    have hlin := MeasureTheory.lintegral_prod_symm
      (fun z : PParabolic.Space n × ℝ => ‖u z-u (z.1,s)‖ₑ) hAEM
    have hreal := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hAbsH
      (Filter.Eventually.of_forall fun z => abs_nonneg (u z-u (z.1,s)))
    calc
      _ = ∫⁻ z, ‖u z-u (z.1,s)‖ₑ ∂(μ.prod (volume.restrict (Ioo s (s+h)))) := by
        simpa only [μ,K] using hlin.symm
      _ = ENNReal.ofReal (∫ z, |u z-u (z.1,s)|
          ∂(μ.prod (volume.restrict (Ioo s (s+h))))) := by
        simpa only [Real.enorm_eq_ofReal_abs] using hreal.symm
      _ = ENNReal.ofReal (A h) := by rw [hRealEq h hh hsmall]
  have hRealTendsto : Tendsto (fun h : ℝ => h⁻¹*A h)
      (𝓝[>] 0) (𝓝 0) := by
    apply (Metric.tendsto_nhds).2
    intro e he
    obtain ⟨d,hd,hsmallTrace⟩ := htrace e he
    have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    have hlt : ∀ᶠ h : ℝ in 𝓝[>] 0, h < d :=
      (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds
    have hltT : ∀ᶠ h : ℝ in 𝓝[>] 0, h < T :=
      (eventually_lt_nhds hT).filter_mono nhdsWithin_le_nhds
    filter_upwards [hpos,hlt,hltT] with h hh hhd hhT
    have hAn : 0 ≤ A h := by
      rw [hRealEq h hh hhT]
      exact integral_nonneg fun z => abs_nonneg (u z-u (z.1,s))
    have havg := hsmallTrace h hh hhd
    have hratio : h⁻¹*A h < e := by
      calc
        h⁻¹*A h < h⁻¹*(e*h) := mul_lt_mul_of_pos_left havg (inv_pos.mpr hh)
        _ = e := by field_simp [ne_of_gt hh]
    have hratioNonneg : 0 ≤ h⁻¹*A h := mul_nonneg (inv_nonneg.mpr hh.le) hAn
    have hdist : dist (h⁻¹*A h) 0 = |h⁻¹*A h| := by
      simp only [Real.dist_eq, sub_zero]
    rw [hdist,abs_of_nonneg hratioNonneg]
    exact hratio
  have hToENN : Tendsto (fun h : ℝ => ENNReal.ofReal (h⁻¹*A h))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hRealTendsto
  apply hToENN.congr'
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h < T :=
    (eventually_lt_nhds hT).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos,hsmall] with h hh hhT
  calc
    ENNReal.ofReal (h⁻¹*A h) =
        (ENNReal.ofReal h)⁻¹ *
          (∫⁻ t in Ioo s (s+h), ∫⁻ x in K, ‖u (x,t)-u (x,s)‖ₑ) := by
      calc
        ENNReal.ofReal (h⁻¹*A h) = ENNReal.ofReal (h⁻¹) * ENNReal.ofReal (A h) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le)]
        _ = (ENNReal.ofReal h)⁻¹ *
            (∫⁻ t in Ioo s (s+h), ∫⁻ x in K, ‖u (x,t)-u (x,s)‖ₑ) := by
          rw [ENNReal.ofReal_inv_of_pos hh,hENNRealEq h hh hhT]

private theorem drpos_real_superlevel_to_ennreal {n : ℕ}
    (K : Set (PParabolic.Space n)) (hKfinite : volume K ≠ ⊤)
    (alpha : ℝ) (halpha : 0 ≤ alpha)
    (u : PParabolic.Space n × ℝ → ℝ) (s M : ℝ)
    (hf : Integrable (fun x : PParabolic.Space n => u (x,s)) (volume.restrict K))
    (hshare : alpha*(volume K).toReal ≤
      volume.real (K ∩ {x | M ≤ u (x,s)})) :
    ENNReal.ofReal alpha * volume K ≤
      (volume.restrict K) {x | M ≤ u (x,s)} := by
  let A : Set (PParabolic.Space n) := {x | M ≤ u (x,s)}
  let μ : Measure (PParabolic.Space n) := volume.restrict K
  have hA : NullMeasurableSet A μ := by
    exact nullMeasurableSet_le aemeasurable_const hf.aestronglyMeasurable.aemeasurable
  have hAvol : μ A = volume (K ∩ A) := by
    have h := Measure.restrict_apply₀ (μ := volume) (s := K) hA
    simpa only [μ, Set.inter_comm] using h
  have hAfinite : μ A ≠ ⊤ := by
    have hfinite : volume (K ∩ A) ≠ ⊤ :=
      measure_ne_top_of_subset (by intro x hx; exact hx.1) hKfinite
    rw [hAvol]
    exact hfinite
  have hshare' : alpha*(volume K).toReal ≤ (μ A).toReal := by
    rw [hAvol]
    exact hshare
  calc
    ENNReal.ofReal alpha * volume K =
        ENNReal.ofReal (alpha*(volume K).toReal) := by
      rw [ENNReal.ofReal_mul halpha, ENNReal.ofReal_toReal hKfinite]
    _ ≤ ENNReal.ofReal ((μ A).toReal) := ENNReal.ofReal_le_ofReal hshare'
    _ = μ A := ENNReal.ofReal_toReal hAfinite

/-- Intrinsic expansion of positivity, composed from the degenerate, linear,
and singular source clauses with constants fixed before the data. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr_pos_intrinsic_expansion_of_positivity {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (alpha : ℝ) (halpha : 0 < alpha) (halpha1 : alpha < 1) :
    ∃ eta delta epsilon b : ℝ,
      0 < eta ∧ eta < 1 ∧ 0 < delta ∧ delta < 1 ∧
      0 < epsilon ∧ epsilon < 1 ∧ 1 < b ∧
      ∀ (y : PParabolic.Space n) (s M rho : ℝ), 0 < M → 0 < rho →
        ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ (u : PParabolic.Space n × ℝ → ℝ),
          PParabolic.IsWeakSupersolution p U u →
          let T : ℝ := if 2 < p.val then
              b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val
            else if p.val = 2 then delta*rho^(2:ℝ)
            else delta*M^(2-p.val)*rho^p.val
          let lambda : ℝ := if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon
          (∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ Ioo s (s+T)),
            0 ≤ u z) →
          closure {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ Icc s (s+T) ⊆ U →
          Integrable (fun x : PParabolic.Space n => u (x,s))
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}) →
          (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧
            ∀ h : ℝ, 0 < h → h < d →
              (∫ t in Ioo s (s+h),
                ∫ x in {x : PParabolic.Space n | ∀ i, |x i-y i| < rho},
                  |u (x,t)-u (x,s)|) < e*h) →
          volume.real
              ({x : PParabolic.Space n | ∀ i, |x i-y i| < rho} ∩ {x | M ≤ u (x,s)}) ≥
            alpha * (volume {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}).toReal →
          ∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i-y i| < 2*rho} ×ˢ
              Ioo (s+lambda*T) (s+T)),
            eta*M ≤ u z := by
  by_cases hpEq : p.val = 2
  · obtain ⟨eta,delta,epsilon,b,heta,heta1,hdelta,hdelta1,
      hepsilon,hepsilon1,hb,hparent⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr7_parent hn alpha halpha halpha1
    refine ⟨eta,delta,epsilon,b,heta,heta1,hdelta,hdelta1,
      hepsilon,hepsilon1,hb,?_⟩
    have hpFixed : p = (⟨2, by norm_num⟩ : PParabolic.Exponent) := by
      cases p with
      | mk q hq =>
        dsimp at hpEq
        subst q
        rfl
    intro y s M rho hM hrho U hU u hu
    dsimp only
    intro hnonneg hcover hf htrace hdonor
    let K : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < rho}
    have hKfinite : volume K ≠ ⊤ := by
      rw [show K = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y from rfl, PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn hrho y]
      exact Metric.isBounded_ball.measure_lt_top.ne
    have hdonorENN : ENNReal.ofReal alpha * volume K ≤
        (volume.restrict K) {x | M ≤ u (x,s)} := by
      apply Wiener.Resolutivity.Regularity.drpos_real_superlevel_to_ennreal K hKfinite alpha halpha.le u s M hf
      simpa only [K] using hdonor
    have hTform :
        (if 2 < p.val then b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val
          else if p.val = 2 then delta*rho^(2:ℝ)
          else delta*M^(2-p.val)*rho^p.val) = rho^(2:ℝ)*delta := by
      simp [hpEq]
      ring
    have hrect : closure {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ
        Icc s (s+rho^(2:ℝ)*delta) ⊆ U := by
      have hcover' := hcover
      rw [hTform] at hcover'
      exact hcover'
    have hclosed : closure (PParabolic.spaceTimeCylinder
        {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} s (s+rho^(2:ℝ)*delta)) ⊆ U := by
      apply Subset.trans _ hrect
      apply closure_minimal ?_ (isClosed_closure.prod isClosed_Icc)
      intro z hz
      exact ⟨subset_closure hz.1,⟨hz.2.1.le,hz.2.2.le⟩⟩
    have hreceiver := hparent y s M rho U u hM hrho
      (by simpa only [hpFixed] using hu) hU hclosed
      (by
        have hnonneg' := hnonneg
        rw [hTform] at hnonneg'
        exact hnonneg') hf htrace hdonorENN
    have hpow : rho^(2:ℝ) = rho^2 := Real.rpow_natCast rho 2
    have hwindow : Ioo (s+rho^(2:ℝ)*delta/2) (s+rho^(2:ℝ)*delta) =
        Ioo (s+(1/2:ℝ)*(delta*rho^(2:ℝ))) (s+delta*rho^(2:ℝ)) := by
      simp only [hpow]
      congr 1
      · ring_nf
      · apply congrArg (fun x : ℝ => s+x)
        exact mul_comm _ _
    rw [hwindow] at hreceiver
    simpa [hpEq,hTform] using hreceiver
  · by_cases hpGt : 2 < p.val
    · obtain ⟨eta,delta,epsilon,b,heta,heta1,hdelta,hdelta1,
        hepsilon,hepsilon1,hb,hparent⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr6_parent hn p hpGt alpha halpha halpha1
      refine ⟨eta,delta,epsilon,b,heta,heta1,hdelta,hdelta1,
        hepsilon,hepsilon1,hb,?_⟩
      intro y s M rho hM hrho U hU u hu
      dsimp only
      intro hnonneg hcover hf htrace hdonor
      have hnonnegP : ∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ
            Ioo s (s+b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val)),
          0 ≤ u z := by
        simpa [hpGt,ne_of_gt hpGt] using hnonneg
      have hcoverP : closure {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ
          Icc s (s+b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val) ⊆ U := by
        simpa [hpGt,ne_of_gt hpGt] using hcover
      let K : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < rho}
      have hKfinite : volume K ≠ ⊤ := by
        rw [show K = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y from rfl, PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn hrho y]
        exact Metric.isBounded_ball.measure_lt_top.ne
      have hdonorENN : ENNReal.ofReal alpha * volume K ≤
          (volume.restrict K) {x | M ≤ u (x,s)} := by
        apply Wiener.Resolutivity.Regularity.drpos_real_superlevel_to_ennreal K hKfinite alpha halpha.le u s M hf
        simpa only [K] using hdonor
      have hreceiver := hparent y s M rho hM hrho U u hU hu hcoverP
        hnonnegP hf htrace hdonorENN
      have hwindow : Ioo
          (s+b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val/2)
          (s+b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val) =
          Ioo (s+(1/2:ℝ)*(b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val))
            (s+b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val) := by
        congr 1; ring
      simpa [hpGt,le_of_lt hpGt,ne_of_gt hpGt,hwindow] using hreceiver
    · have hpLt : p.val < 2 := lt_of_le_of_ne
        (le_of_not_gt hpGt) hpEq
      obtain ⟨eta,delta,epsilon,b,heta,heta1,hdelta,hdelta1,
        hepsilon,hepsilon1,hb,hparent⟩ :=
          PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_complete hn p p.one_lt hpLt alpha halpha halpha1
      refine ⟨eta,delta,epsilon,b,heta,heta1,hdelta,hdelta1,
        hepsilon,hepsilon1,hb,?_⟩
      intro y s M rho hM hrho U hU u hu
      dsimp only
      intro hnonneg hcover hf htrace hdonor
      have hfrac : alpha*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y)).toReal ≤
          volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y ∩ {x | M ≤ u (x,s)}) := by
        simpa [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube] using hdonor
      have hTform :
          (if 2 < p.val then b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val
            else if p.val = 2 then delta*rho^2
            else delta*M^(2-p.val)*rho^p.val) =
              delta*M^(2-p.val)*rho^p.val := by
        simp [hpGt, hpEq]
      have hcoverP : closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*rho) y) ×ˢ
          Icc s (s+delta*M^(2-p.val)*rho^p.val) ⊆ U := by
        simpa [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube,hTform] using hcover
      have hnonnegP : ∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*rho) y ×ˢ Ioo s (s+delta*M^(2-p.val)*rho^p.val)),
          0 ≤ u z := by
        simpa [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube,hTform] using hnonneg
      have htraceP := Wiener.Resolutivity.Regularity.drpos_real_trace_to_ennreal hn p p.one_lt hpLt
        M rho delta hM hrho hdelta s y U hU u hu hcoverP hf htrace
      have hreceiver := hparent M rho hM hrho s y U hU u hu
        hcoverP hnonnegP (fun x => u (x,s)) hf htraceP hfrac
      have hple2 : ¬ 2 ≤ p.val := by linarith
      simpa [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube,hTform,hpLt,hple2] using hreceiver

end Wiener.Resolutivity.Regularity
end
