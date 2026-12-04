/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
public import PParabolic.Supersolutions.API.HasComparisonInitialTraceAtLeast
import PParabolic.Supersolutions.Majorants
import PParabolic.Supersolutions.Properties

import PParabolic.Equation.ExplicitSolutions.MovingLayer.ShiftedBarrier
import PParabolic.Supersolutions.LocalEnergy.Plateau.BarrierComplement
import PParabolic.Supersolutions.LocalEnergy.Plateau.CappedComparison
import PParabolic.Supersolutions.LocalEnergy.Plateau.DeficitTrace
import PParabolic.Supersolutions.Comparison.TranslationRestriction
import PParabolic.Obstacle.Capacity.SuperToWeak
import PParabolic.Supersolutions.API.EssentialLowerLimitIdentification
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Proof glue for bounded weak plateau persistence and its comparison steps. -/

public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.Internal.TierB.ExistsPlateauPersistence

private theorem intrinsic_identity (p K b R : ℝ)
    (hK : 0 < K) (hb : 0 < b) (hR : 0 < R) :
    (2 ^ p * K * 2 ^ (p - 2))⁻¹ * b ^ (2 - p) * R ^ p =
      (R / 2) ^ p / (K * (2 * b) ^ (p - 2)) := by
  have htwo : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
  have htwo' : (2 : ℝ) ^ (p - 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num) (p - 2)).ne'
  have hbpow : b ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos hb (p - 2)).ne'
  have hmul : (2 * b) ^ (p - 2) = 2 ^ (p - 2) * b ^ (p - 2) :=
    Real.mul_rpow (by norm_num) hb.le
  have hneg : b ^ (2 - p) = (b ^ (p - 2))⁻¹ := by
    rw [show 2 - p = -(p - 2) by ring, Real.rpow_neg hb.le]
  have hdiv : (R / 2) ^ p = R ^ p / 2 ^ p :=
    Real.div_rpow hR.le (by norm_num) p
  rw [hneg, hmul, hdiv]
  field_simp [htwo, htwo', hbpow, hK.ne']

/-- The coefficient is fixed before the geometric and time data. The returned open core lies
strictly behind the shifted moving front. -/
theorem exists_intrinsic_margin_and_open_neighborhood {n : ℕ} (p K : ℝ) (hp : 2 < p) (hK : 0 < K) :
    let κ : ℝ := (2 ^ p * K * 2 ^ (p - 2))⁻¹
    0 < κ ∧
    ∀ (x0 : PParabolic.Space n) (R b s S : ℝ),
      0 < R → 0 < b → s < S →
      ∀ z : PParabolic.Space n × ℝ,
        PParabolic.spatialLength (z.1 - x0) < R / 2 →
        s < z.2 → z.2 < S →
        z.2 < s + κ * b ^ (2 - p) * R ^ p →
        ∃ ρ ε c S1 : ℝ,
          0 < ρ ∧ ρ < R ∧
          PParabolic.spatialLength (z.1 - x0) < ρ / 2 ∧
          0 < ε ∧ z.2 < c ∧ c < S1 ∧ S1 < S ∧
          K * (2 * b) ^ (p - 2) * (S1 - s + ε) < (ρ / 2) ^ p ∧
          κ * b ^ (2 - p) * R ^ p = (R / 2) ^ p / (K * (2 * b) ^ (p - 2)) ∧
          ∃ U : Set (PParabolic.Space n × ℝ),
            IsOpen U ∧ z ∈ U ∧
            ∀ y ∈ U,
              K * (2 * b) ^ (p - 2) * (y.2 - s + ε) <
                (ρ - PParabolic.spatialLength (y.1 - x0)) ^ p := by
  let κ : ℝ := (2 ^ p * K * 2 ^ (p - 2))⁻¹
  have hκ : 0 < κ := by
    dsimp [κ]
    positivity
  refine ⟨hκ, ?_⟩
  intro x0 R b s S hR hb hsS z hzspace hsz hzS htime
  have hidentity := intrinsic_identity p K b R hK hb hR
  have hcoef : 0 < K * (2 * b) ^ (p - 2) := by
    exact mul_pos hK (Real.rpow_pos_of_pos (by positivity) _)
  have htimeMargin :
      K * (2 * b) ^ (p - 2) * (z.2 - s) < (R / 2) ^ p := by
    calc
      K * (2 * b) ^ (p - 2) * (z.2 - s) <
          K * (2 * b) ^ (p - 2) * (κ * b ^ (2 - p) * R ^ p) :=
        mul_lt_mul_of_pos_left (by linarith) hcoef
      _ = (R / 2) ^ p := by
        rw [hidentity]
        field_simp

  have hdist0 : 0 ≤ PParabolic.spatialLength (z.1 - x0) := by
    exact Real.sqrt_nonneg _
  have hroom : 0 < R - 2 * PParabolic.spatialLength (z.1 - x0) := by
    linarith
  have hcont : ContinuousAt (fun r : ℝ => (r / 2) ^ p) R := by
    change ContinuousAt ((fun r : ℝ => r ^ p) ∘ (fun r : ℝ => r / 2)) R
    have hdiv : ContinuousAt (fun r : ℝ => r / 2) R :=
      continuousAt_id.div_const (2 : ℝ)
    have hpow : ContinuousAt (fun r : ℝ => r ^ p) (R / 2) :=
      Real.continuousAt_rpow_const (R / 2) p (Or.inl (by linarith))
    exact ContinuousAt.comp (f := fun r : ℝ => r / 2) (x := R)
      (g := fun r : ℝ => r ^ p) hpow hdiv
  have hnear :
      {r : ℝ | K * (2 * b) ^ (p - 2) * (z.2 - s) < (r / 2) ^ p} ∈ 𝓝 R := by
    exact hcont.eventually (lt_mem_nhds htimeMargin)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let η : ℝ := min (δ / 2) ((R - 2 * PParabolic.spatialLength (z.1 - x0)) / 2)
  let ρ : ℝ := R - η
  have hη : 0 < η := by
    dsimp [η]
    positivity
  have hηδ : η < δ := by
    dsimp [η]
    have : 0 < δ / 2 := by positivity
    have h := min_le_left (δ / 2) ((R - 2 * PParabolic.spatialLength (z.1 - x0)) / 2)
    linarith
  have hηroom : η < R - 2 * PParabolic.spatialLength (z.1 - x0) := by
    dsimp [η]
    have h := min_le_right (δ / 2) ((R - 2 * PParabolic.spatialLength (z.1 - x0)) / 2)
    linarith
  have hρpos : 0 < ρ := by
    dsimp [ρ]
    linarith
  have hρlt : ρ < R := by
    dsimp [ρ]
    linarith
  have hzρ : PParabolic.spatialLength (z.1 - x0) < ρ / 2 := by
    dsimp [ρ]
    linarith
  have hρmargin :
      K * (2 * b) ^ (p - 2) * (z.2 - s) < (ρ / 2) ^ p := by
    have hmem : ρ ∈ Metric.ball R δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hρR : ρ - R < 0 := by dsimp [ρ]; linarith
      rw [abs_of_neg hρR]
      dsimp [ρ]
      linarith
    exact hball hmem

  have hρtime : z.2 < s + (ρ / 2) ^ p / (K * (2 * b) ^ (p - 2)) := by
    have hdiv : z.2 - s < (ρ / 2) ^ p / (K * (2 * b) ^ (p - 2)) :=
      (lt_div_iff₀ hcoef).2 (by nlinarith [hρmargin])
    linarith
  let T := s + (ρ / 2) ^ p / (K * (2 * b) ^ (p - 2))
  have hzT : z.2 < T := by
    dsimp [T]
    exact hρtime
  let V := min S T
  have hzV : z.2 < V := lt_min hzS hzT
  let S1 := (z.2 + V) / 2
  let c := (z.2 + S1) / 2
  let ε := (T - S1) / 2
  have hzS1 : z.2 < S1 := by
    dsimp [S1]
    linarith
  have hS1V : S1 < V := by
    dsimp [S1]
    linarith
  have hcS1 : z.2 < c ∧ c < S1 := by
    dsimp [c]
    constructor <;> linarith
  have hS1S : S1 < S := lt_of_lt_of_le hS1V (min_le_left S T)
  have hS1T : S1 < T := lt_of_lt_of_le hS1V (min_le_right S T)
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  have htimeAtTop : S1 - s + ε < T - s := by
    dsimp [ε]
    linarith
  have hmarginTop :
      K * (2 * b) ^ (p - 2) * (S1 - s + ε) < (ρ / 2) ^ p := by
    calc
      K * (2 * b) ^ (p - 2) * (S1 - s + ε) <
          K * (2 * b) ^ (p - 2) * (T - s) :=
        mul_lt_mul_of_pos_left htimeAtTop hcoef
      _ = (ρ / 2) ^ p := by
        dsimp [T]
        field_simp
        ring

  let U : Set (PParabolic.Space n × ℝ) :=
    ({x : PParabolic.Space n | PParabolic.spatialLength (x - x0) < ρ / 2} ×ˢ Ioo s c)
  have hlen : Continuous (fun x : PParabolic.Space n =>
      PParabolic.spatialLength (x - x0)) := by
    have hlen0 : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,
        PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hlen0.comp (continuous_id.sub continuous_const)
  have hU : IsOpen U := by
    dsimp [U]
    exact (isOpen_Iio.preimage hlen).prod isOpen_Ioo
  have hzU : z ∈ U := by
    exact ⟨hzρ, ⟨hsz, hcS1.1⟩⟩
  have hfront (y : PParabolic.Space n × ℝ) (hy : y ∈ U) :
      K * (2 * b) ^ (p - 2) * (y.2 - s + ε) <
        (ρ - PParabolic.spatialLength (y.1 - x0)) ^ p := by
    have hy' : PParabolic.spatialLength (y.1 - x0) < ρ / 2 ∧ y.2 ∈ Ioo s c := by
      change y.1 ∈ {x : PParabolic.Space n | PParabolic.spatialLength (x - x0) < ρ / 2} ∧
        y.2 ∈ Ioo s c at hy
      simpa only [Set.mem_ofPred_eq] using hy
    have htime : y.2 < S1 := lt_trans hy'.2.2 hcS1.2
    have hfirst :
        K * (2 * b) ^ (p - 2) * (y.2 - s + ε) < (ρ / 2) ^ p := by
      calc
        K * (2 * b) ^ (p - 2) * (y.2 - s + ε) <
            K * (2 * b) ^ (p - 2) * (S1 - s + ε) :=
          mul_lt_mul_of_pos_left (by linarith) hcoef
        _ < (ρ / 2) ^ p := hmarginTop
    have hspace : ρ / 2 < ρ - PParabolic.spatialLength (y.1 - x0) := by
      linarith
    have hpow : (ρ / 2) ^ p <
        (ρ - PParabolic.spatialLength (y.1 - x0)) ^ p :=
      Real.rpow_lt_rpow (by positivity) hspace (by linarith)
    exact lt_trans hfirst hpow

  refine ⟨ρ, ε, c, S1, hρpos, hρlt, hzρ, hε, hcS1.1, hcS1.2, hS1S,
    hmarginTop, ?_, U, hU, hzU, hfront⟩
  simpa only [κ] using hidentity

/-- (manuscript, `subsec:preservation-lower`). One fixed intrinsic constant gives bounded weak
persistence from the source trace, with the conclusion stated for the canonical essential lower
representative. -/
theorem exists_bounded_weak_plateau_persistence {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (x0 : PParabolic.Space n) (R b s S : ℝ),
        0 < R → 0 < b → s < S →
        ∀ v : PParabolic.Space n × ℝ → ℝ,
          PParabolic.IsWeakSupersolution p
            (PParabolic.spaceTimeCylinder
              (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) s S) v →
          (∃ M : ℝ, ∀ᵐ y ∂volume.restrict
            (PParabolic.spaceTimeCylinder
              (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) s S),
            0 ≤ v y ∧ v y ≤ M) →
          PParabolic.HasInitialTraceAtLeast x0 R b s S v →
          ∀ z : PParabolic.spaceTimeCylinder
              (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) s S,
            PParabolic.spatialLength (z.val.1-x0) < R/2 →
            z.val.2 < s+κ*b^(2-p.val)*R^p.val →
            (b : EReal) ≤ PParabolic.essLiminf
              (PParabolic.spaceTimeCylinder
                (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z := by
  obtain ⟨K, hK, hshifted⟩ := PParabolic.Equation.Internal.Comparison.exists_shifted_movingLayer_weak_supersolution hn p hp
  let κ : ℝ := (2 ^ p.val * K * 2 ^ (p.val - 2))⁻¹
  have hmargin := PParabolic.Internal.TierB.ExistsPlateauPersistence.exists_intrinsic_margin_and_open_neighborhood (n := n) p.val K hp hK
  have hκ : 0 < κ := by
    simpa only [κ] using hmargin.1
  refine ⟨κ, hκ, ?_⟩
  intro x0 R b s S hR hb hsS v hv hbounded htrace z hzspace hzt
  obtain ⟨M, hM⟩ := hbounded
  have hnonneg : ∀ᵐ y ∂volume.restrict
      (PParabolic.spaceTimeCylinder
        (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) s S),
      0 ≤ v y := hM.mono fun _ hy => hy.1
  have hzt' : z.val.2 <
      s + (2 ^ p.val * K * 2 ^ (p.val - 2))⁻¹ * b ^ (2 - p.val) * R ^ p.val := by
    simpa only [κ] using hzt
  obtain ⟨ρ, ε, c, S1, hρ, hρR, hzρ, hε, hzc, hcS1, hS1S, hlife,
      _hintrinsic, hcoreNeighborhood⟩ :=
    hmargin.2 x0 R b s S hR hb hsS z.val hzspace z.property.2.1
      z.property.2.2 hzt'
  rcases hcoreNeighborhood with ⟨U, _hUopen, hUz, hUcore⟩
  have hsS1 : s < S1 := lt_trans z.property.2.1 (lt_trans hzc hcS1)
  have hsc : s < c := lt_trans z.property.2.1 hzc
  have h2b : 0 < 2*b := by positivity
  let ell : ℝ → ℝ := fun t =>
    (K*(2*b)^(p.val-2)*(t-s+ε))^(1/p.val)
  let B : PParabolic.Space n × ℝ → ℝ := fun y =>
    (2*b)*(max (1-((ρ-PParabolic.spatialLength y.1)/ell y.2)^2) 0)^
      ((p.val-1)/(p.val-2))
  have hlife' : K*(2*b)^(p.val-2)*(S1-s+ε) < (ρ/2)^p.val := hlife
  obtain ⟨hBweak, hBcont, hBnonneg, hBzero⟩ :=
    hshifted ρ b s S1 ε hρ hb hsS1 hε hlife'
  have hBcontBall : ContinuousOn B (PParabolic.euclideanBall ρ ×ˢ Icc s S1) :=
    hBcont.mono (prod_mono subset_closure subset_rfl)
  have hcoef : 0 < K*(2*b)^(p.val-2) :=
    mul_pos hK (Real.rpow_pos_of_pos h2b _)
  have hell_pos (t : ℝ) (ht : t ∈ Icc s S1) : 0 < ell t := by
    apply Real.rpow_pos_of_pos
    apply mul_pos hcoef
    linarith [ht.1, hε]
  have hBcore : ∀ t ∈ Icc s S1, ∀ x : PParabolic.Space n,
      PParabolic.spatialLength x ≤ ρ-ell t → B (x,t)=0 := by
    intro t ht x hx
    have hxt : (x,t) ∈ PParabolic.euclideanBall ρ ×ˢ Icc s S1 := by
      refine ⟨?_, ht⟩
      have hlt : PParabolic.spatialLength x < ρ := by
        calc
          PParabolic.spatialLength x ≤ ρ-ell t := hx
          _ < ρ := by linarith [hell_pos t ht]
      exact hlt
    exact hBzero (x,t) hxt hx
  obtain ⟨r0, hrho2, hr0ρ, hcollar⟩ :=
    PParabolic.Equation.Internal.Comparison.exists_movingLayer_collar_le p hp K ρ b s S1 ε
      hK hρ hb hsS1 hε hlife'
  have hr0 : 0 < r0 := lt_trans (by linarith : 0 < ρ/2) hrho2
  let r : ℝ := (r0+ρ)/2
  have hr0r : r0 < r := by dsimp [r]; linarith
  have hrρ : r < ρ := by dsimp [r]; linarith
  have hbarrier := PParabolic.Supersolutions.Internal.LocalEnergy.isWeakSubsolution_translated_compl_and_bounds
    p x0 ρ s S1 b r0 hρ hsS1 B hBweak hBcontBall hBnonneg hcollar ell hBcore
  rcases hbarrier with ⟨hhweak, hhcont, _hphysNonneg, hhupper, hhann, hhcore⟩
  let A := PParabolic.FunctionSpaces.quantitativePhysicalBall x0 ρ
  let D := PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r
  let h : PParabolic.Space n × ℝ → ℝ := fun y => b-B (y.1-x0,y.2)
  let Q := PParabolic.spaceTimeCylinder
    (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) s S
  let Q1 := PParabolic.spaceTimeCylinder A s S1
  have hQ1sub : Q1 ⊆ Q := by
    intro y hy
    rcases hy with ⟨hyx,hyt⟩
    refine ⟨?_,hyt.1,?_⟩
    · change PParabolic.spatialLength (y.1-x0) < ρ at hyx
      change PParabolic.spatialLength (y.1-x0) < R
      exact hyx.trans hρR
    · exact hyt.2.trans hS1S
  have hAopen : IsOpen A :=
    PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 ρ
  have hDopen : IsOpen D :=
    PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 r
  have hQ1open : IsOpen Q1 := by
    dsimp [Q1, PParabolic.spaceTimeCylinder]
    exact hAopen.prod isOpen_Ioo
  have hVweak : PParabolic.IsWeakSupersolution p Q1 v :=
    PParabolic.IsWeakSupersolution.restrict_open p Q Q1
      (by
        dsimp [Q]
        exact (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 R).prod
          isOpen_Ioo)
      hQ1open hQ1sub v hv
  have hVnonneg : ∀ᵐ y ∂volume.restrict Q1, 0 ≤ v y := by
    exact ae_mono (Measure.restrict_mono hQ1sub le_rfl) hnonneg
  have htraceLocal := PParabolic.Regularity.Internal.LocalEnergy.tendsto_plateau_deficit_on_physicalBall_of_initialTraceAtLeast
    p x0 R b s S hR hb hsS v hv hnonneg htrace S1 hsS1 hS1S.le r
      (lt_trans hr0 hr0r) (lt_trans hrρ hρR)
  have hVcut : ∀ᵐ y ∂volume.restrict (A ×ˢ Ioo s c), 0 ≤ v y := by
    have hsub : A ×ˢ Ioo s c ⊆ Q1 := by
      intro y hy
      rcases hy with ⟨hyx,hyt⟩
      change PParabolic.spatialLength (y.1-x0) < ρ at hyx
      exact ⟨hyx,hyt.1,hyt.2.trans hcS1⟩
    exact ae_mono (Measure.restrict_mono hsub le_rfl) hVnonneg
  have hAnn : ∀ x t,
      r0 < PParabolic.spatialLength (x-x0) →
      PParabolic.spatialLength (x-x0) < ρ → s<t → t<c → h (x,t) ≤ 0 := by
    intro x t hx0 hxρ hst htc
    have hBge := hhann x hx0 hxρ t ⟨hst.le, (lt_trans htc hcS1).le⟩
    dsimp [h]
    linarith
  obtain ⟨χ, hχ, hcχ, hsχ, hχ01, _hχnear, hχone, _hχgrad, hcut⟩ :=
    PParabolic.Supersolutions.Internal.LocalEnergy.exists_annular_cutoff_inactive_for_capped_diff x0 hr0 hr0r hrρ hsc
      h v hVcut hAnn
  have hDbounded : Bornology.IsBounded D :=
    PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall x0 r
  have hDA : closure D ⊆ A := by
    have hlen : Continuous (fun x : PParabolic.Space n =>
        PParabolic.spatialLength (x-x0)) := by
      have hmap : Continuous (fun x : PParabolic.Space n =>
          PParabolic.HilbertVec.ofVecL n (x-x0)) :=
        (PParabolic.HilbertVec.ofVecL n).continuous.comp
          (continuous_id.sub continuous_const)
      have heq : (fun x : PParabolic.Space n =>
          PParabolic.spatialLength (x-x0)) = fun x =>
          ‖PParabolic.HilbertVec.ofVecL n (x-x0)‖ := by
        funext x
        rw [PParabolic.Analysis.spatialLength_eq_norm,
          PParabolic.HilbertVec.ofVecL_apply]
      rw [heq]
      exact hmap.norm
    have hclosed : IsClosed {x : PParabolic.Space n |
        PParabolic.spatialLength (x-x0) ≤ r} :=
      isClosed_le hlen continuous_const
    have hclosure : closure D ⊆
        {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) ≤ r} :=
      closure_minimal (by
        intro x hx
        change PParabolic.spatialLength (x-x0) < r at hx
        exact hx.le) hclosed
    intro x hx
    change PParabolic.spatialLength (x-x0) < ρ
    exact (hclosure hx).trans_lt hrρ
  have hhb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c,
      h y ≤ b := by
    rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
    filter_upwards [ae_restrict_mem (hDopen.measurableSet.prod measurableSet_Ioo)]
      with y hy
    rcases hy with ⟨hyx,hyt⟩
    have hyt' : y.2 ∈ Icc s S1 := ⟨hyt.1.le, (hyt.2.trans hcS1).le⟩
    have hxy : y.1 ∈ A := by
      change PParabolic.spatialLength (y.1-x0) < r at hyx
      change PParabolic.spatialLength (y.1-x0) < ρ
      exact hyx.trans hrρ
    have hupper := hhupper (y.1,y.2) ⟨hxy,hyt'⟩
    exact hupper
  have hM4 := PParabolic.Supersolutions.Internal.LocalEnergy.ae_le_on_unit_cutoff_of_deficit_trace p A D hAopen hDopen
    hDbounded hDA b s c S1 hb hsc hcS1 v h hVweak hhweak hVnonneg hhb
    htraceLocal χ hχ hcχ hsχ hχ01 hcut
  have hcoreOrder : ∀ᵐ y ∂volume.restrict
      (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r0 ×ˢ Ioo s c),
      h y ≤ v y := by
    have hcoreSet :
        PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r0 ×ˢ Ioo s c ⊆
          D ×ˢ Ioo s c := by
      intro y hy
      rcases hy with ⟨hyx,hyt⟩
      change PParabolic.spatialLength (y.1-x0) < r0 at hyx
      exact ⟨hyx.trans hr0r,hyt⟩
    have hM4restrict : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo s c),
        χ y.1 = 1 → h y ≤ v y := by
      simpa only [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict,
        PParabolic.spaceTimeCylinder]
        using hM4
    have hM4core := ae_mono (Measure.restrict_mono hcoreSet le_rfl) hM4restrict
    have hχcore : ∀ᵐ y ∂volume.restrict
        (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r0 ×ˢ Ioo s c),
        χ y.1 = 1 := by
      filter_upwards [ae_restrict_mem
        ((PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 r0).measurableSet.prod
          measurableSet_Ioo)] with y hy
      rcases hy with ⟨hyx,_hyt⟩
      exact hχone y.1 (by
        change PParabolic.spatialLength (y.1-x0) < r0 at hyx
        exact hyx.le)
    filter_upwards [hM4core, hχcore] with y hy hχy
    exact hy hχy
  let Ucore :=
    PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r0 ×ˢ Ioo s c
  have hcoreOpen : IsOpen Ucore :=
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 r0).prod isOpen_Ioo
  have hzcore : z.val ∈ Ucore := by
    constructor
    · change PParabolic.spatialLength (z.val.1-x0) < r0
      exact lt_trans hzρ hrho2
    · exact ⟨z.property.2.1, hzc⟩
  have hUcoreQ : Ucore ⊆ Q := by
    intro y hy
    rcases hy with ⟨hyx,hyt⟩
    change PParabolic.spatialLength (y.1-x0) < r0 at hyx
    exact ⟨hyx.trans (lt_trans hr0r (lt_trans hrρ hρR)),
      hyt.1,hyt.2.trans (lt_trans hcS1 hS1S)⟩
  have hcoreOrderDouble : ∀ᵐ y ∂(volume.restrict Q).restrict Ucore,
      h y ≤ v y := by
    rw [Measure.restrict_restrict_of_subset hUcoreQ]
    exact hcoreOrder
  have hhcontAt : ContinuousAt h z.val := by
    have hzA : z.val.1 ∈ A := by
      change PParabolic.spatialLength (z.val.1-x0) < ρ
      exact hzρ.trans (by linarith)
    have hzS1 : z.val.2 ∈ Icc s S1 :=
      ⟨z.property.2.1.le, (lt_trans hzc hcS1).le⟩
    have hmem : A ×ˢ Icc s S1 ∈ 𝓝 z.val := by
      have hopen : A ×ˢ Ioo s S1 ∈ 𝓝 z.val :=
        (hAopen.prod isOpen_Ioo).mem_nhds ⟨hzA, ⟨z.property.2.1, lt_trans hzc hcS1⟩⟩
      filter_upwards [hopen] with y hy
      exact ⟨hy.1, hy.2.1.le, hy.2.2.le⟩
    change ContinuousOn h (A ×ˢ Icc s S1) at hhcont
    exact hhcont.continuousAt hmem
  have hcanonical := PParabolic.Analysis.LocalEnergy.Singular.Lower.continuous_lower_le_essLiminf
    Q v h z Ucore (hcoreOpen.mem_nhds hzcore) hhcontAt hcoreOrderDouble
  have hBz : B (z.val.1-x0,z.val.2)=0 := by
    have hleft : 0 < K*(2*b)^(p.val-2)*(z.val.2-s+ε) := by
      exact mul_pos hcoef (by linarith [z.property.2.1, hε])
    have hbase : 0 < ρ-PParabolic.spatialLength (z.val.1-x0) := by
      linarith [hzρ, hρ]
    have hstrictPower := hUcore z.val hUz
    have hellpow : ell z.val.2 ^ p.val =
        K*(2*b)^(p.val-2)*(z.val.2-s+ε) := by
      dsimp [ell]
      rw [one_div]
      exact Real.rpow_inv_rpow hleft.le (ne_of_gt (by linarith only [hp]))
    rw [← hellpow] at hstrictPower
    have hstrict : ell z.val.2 < ρ-PParabolic.spatialLength (z.val.1-x0) := by
      apply lt_of_not_ge
      intro hnot
      have hmono := Real.rpow_le_rpow
        (x := ρ-PParabolic.spatialLength (z.val.1-x0))
        (y := ell z.val.2) (z := p.val) hbase.le hnot (by linarith [hp])
      linarith [hstrictPower]
    have hfront : PParabolic.spatialLength (z.val.1-x0) <
        ρ-ell z.val.2 := by linarith
    have htimeClosed : z.val.2 ∈ Icc s S1 :=
      ⟨z.property.2.1.le, (lt_trans hzc hcS1).le⟩
    exact hhcore z.val.2 htimeClosed z.val.1 hfront.le
  have hhval : h z.val = b := by
    dsimp [h]
    rw [hBz]
    ring
  rw [hhval] at hcanonical
  exact hcanonical

/-- For a nonnegative superparabolic function, clipping in `EReal` before conversion produces one
bounded real weak supersolution with the comparison trace and canonical lower-limit bounds.
-/
theorem isWeakSupersolution_clip_with_trace_and_canonical_order {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val)
    (x0 : Space n) (R b s S : ℝ) (_hR : 0 < R) (hb : 0 < b) (_hsS : s < S)
    (v : Space n × ℝ → EReal)
    (hv : IsSuperparabolic p
      (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v)
    (hv0 : ∀ y ∈ spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
      0 ≤ v y)
    (htrace : HasComparisonInitialTraceAtLeast x0 R b s S v) :
    let Q := spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S
    let u := fun y => (min (v y) (b : EReal)).toReal
    IsWeakSupersolution p Q u ∧
    (∀ y ∈ Q, 0 ≤ u y ∧ u y ≤ b) ∧
    HasInitialTraceAtLeast x0 R b s S u ∧
    (∀ z : Q, (u z.val : EReal) = essLiminf Q u z ∧ (u z.val : EReal) ≤ v z.val) := by
  let Q : Set (Space n × ℝ) :=
    spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S
  let u : Space n × ℝ → ℝ := fun y => (min (v y) (b : EReal)).toReal
  have hball : IsOpen (FunctionSpaces.quantitativePhysicalBall x0 R) :=
    FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 R
  have hQ : IsOpen Q := by
    dsimp [Q, spaceTimeCylinder]
    exact hball.prod isOpen_Ioo
  have hclip_bounds (y : Space n × ℝ) (hy : y ∈ Q) :
      (0 : EReal) ≤ min (v y) (b : EReal) ∧ min (v y) (b : EReal) ≤ (b : EReal) := by
    constructor
    · exact le_min (hv0 y hy) (EReal.coe_le_coe_iff.mpr (le_of_lt hb))
    · exact min_le_right _ _
  have hu_coe (y : Space n × ℝ) (hy : y ∈ Q) :
      ((u y : ℝ) : EReal) = min (v y) (b : EReal) := by
    dsimp [u]
    apply EReal.coe_toReal
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top b) (hclip_bounds y hy).2
    · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hclip_bounds y hy).1)
  have hu_bounds (y : Space n × ℝ) (hy : y ∈ Q) : 0 ≤ u y ∧ u y ≤ b := by
    have hlow : (0 : EReal) ≤ (u y : EReal) := by
      rw [hu_coe y hy]
      exact (hclip_bounds y hy).1
    have hhigh : (u y : EReal) ≤ (b : EReal) := by
      rw [hu_coe y hy]
      exact (hclip_bounds y hy).2
    exact ⟨EReal.coe_le_coe_iff.mp (by simpa using hlow),
      EReal.coe_le_coe_iff.mp (by simpa using hhigh)⟩
  have hclip_super : IsSuperparabolic p Q (fun y => min (v y) (b : EReal)) :=
    hv.min (IsSuperparabolic.const p Q hQ b)
  have hu_super : IsSuperparabolic p Q (fun y => (u y : EReal)) :=
    PParabolic.IsSuperparabolic.congr_on hclip_super (fun y hy => (hu_coe y hy).symm)
  have hloc : ∀ y ∈ Q, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 y ∧
      ∃ M : ℝ, ∀ z ∈ V ∩ Q, |u z| ≤ M := by
    intro y hy
    refine ⟨univ, univ_mem, b, ?_⟩
    intro z hz
    apply abs_le.mpr
    exact ⟨by linarith [(hu_bounds z hz.2).1], (hu_bounds z hz.2).2⟩
  have hu_weak : IsWeakSupersolution p Q u :=
    IsSuperparabolic.isWeakSupersolution hn p (Or.inr hp) Q hQ u hu_super hloc
  have hu_canonical :=
    IsSuperparabolic.eq_essLiminf hn p (Or.inr hp) Q hQ u hu_super hloc
  refine ⟨hu_weak, hu_bounds, ?_, ?_⟩
  · exact htrace
  · intro z
    refine ⟨hu_canonical z.val z.property |>.2, ?_⟩
    calc
      (u z.val : EReal) = min (v z.val) (b : EReal) := hu_coe z.val z.property
      _ ≤ v z.val := min_le_left _ _

end PParabolic.Internal.TierB.ExistsPlateauPersistence
