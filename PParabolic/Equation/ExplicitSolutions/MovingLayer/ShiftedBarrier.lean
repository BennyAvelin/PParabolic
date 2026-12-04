/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
import Mathlib.Tactic

/-! Shifted moving-layer barriers and their collar estimates.-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
open PParabolic.Equation.Internal.LocalEnergy.Weak

namespace PParabolic.Equation.Internal.Comparison
private theorem exists_collar_fraction_of_movingLayer_power (p : Exponent) (hp : 2 < p.val) :
    ∃ z : ℝ, 0 < z ∧ z < 1 ∧
      (1-z^2)^((p.val-1)/(p.val-2)) > 1/2 := by
  let γ : ℝ := (p.val-1)/(p.val-2)
  have hγ : 0 < γ := by
    dsimp [γ]
    exact div_pos (by linarith) (by linarith)
  have hcont : ContinuousAt (fun z : ℝ => (1-z^2)^γ) 0 := by
    have hpow : ContinuousAt (fun u : ℝ => u^γ) 1 :=
      Real.continuousAt_rpow_const 1 γ (Or.inl (by norm_num))
    have hpoly : ContinuousAt (fun z : ℝ => 1-z^2) 0 := by fun_prop
    have hcomp : ContinuousAt
        ((fun u : ℝ => u^γ) ∘ (fun z : ℝ => 1-z^2)) 0 :=
      ContinuousAt.comp_of_eq hpow hpoly (by norm_num)
    simpa [Function.comp_def] using hcomp
  have hnear : ∀ᶠ z in 𝓝 (0 : ℝ),
      (1:ℝ)/2 < (1-z^2)^γ := by
    have hIoo : Set.Ioo (1/2 : ℝ) (3/2) ∈
        𝓝 ((fun z : ℝ => (1-z^2)^γ) 0) := by
      simpa using (Ioo_mem_nhds (by norm_num : (1/2 : ℝ) < 1)
        (by norm_num : (1:ℝ) < 3/2))
    filter_upwards [hcont.eventually hIoo] with z hz
    exact hz.1
  obtain ⟨δ, hδ, hδnear⟩ := Metric.eventually_nhds_iff.mp hnear
  let z : ℝ := min (δ/2) (1/2)
  have hz : 0 < z := lt_min (by positivity) (by norm_num)
  have hz1 : z < 1 := by
    dsimp [z]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hdist : dist z 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hz]
    dsimp [z]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hvalue := hδnear hdist
  refine ⟨z, hz, hz1, ?_⟩
  simpa only [γ] using hvalue
end PParabolic.Equation.Internal.Comparison

namespace PParabolic.Equation.Internal.Comparison
/-- For every admissible coefficient, the height-`2b` moving layer dominates `b` on one
fixed outer annular collar throughout the closed time interval.
-/
theorem exists_movingLayer_collar_le {n : ℕ} (p : Exponent) (hp : 2 < p.val)
    (K R b s T ε : ℝ) (hK : 0 < K) (hR : 0 < R) (hb : 0 < b)
    (_hsT : s < T) (hε : 0 < ε)
    (_hlife : K*(2*b)^(p.val-2)*(T-s+ε) < (R/2)^p.val) :
    let ell := fun t : ℝ => (K*(2*b)^(p.val-2)*(t-s+ε))^(1/p.val)
    let B := fun y : Space n × ℝ =>
      (2*b)*(max (1-((R-spatialLength y.1)/ell y.2)^2) 0)^((p.val-1)/(p.val-2))
    ∃ r0 : ℝ, R/2 < r0 ∧ r0 < R ∧
      ∀ x : Space n, r0 < spatialLength x → spatialLength x < R →
        ∀ t ∈ Icc s T, b ≤ B (x,t) := by
  dsimp only
  let C : ℝ := K*(2*b)^(p.val-2)
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos hK (Real.rpow_pos_of_pos (by positivity) _)
  let ell : ℝ → ℝ := fun t => (C*(t-s+ε))^(1/p.val)
  let B : Space n × ℝ → ℝ := fun y =>
    (2*b)*(max (1-((R-spatialLength y.1)/ell y.2)^2) 0)^((p.val-1)/(p.val-2))
  have hexp : 0 < 1/p.val := div_pos one_pos (by linarith)
  have hγ : 0 < (p.val-1)/(p.val-2) :=
    div_pos (by linarith) (by linarith)
  have hinner_s : 0 < C*(s-s+ε) := by
    simpa using mul_pos hC hε
  have hell_s : 0 < ell s := by
    apply Real.rpow_pos_of_pos
    exact hinner_s
  have hell_pos (t : ℝ) (ht : t ∈ Icc s T) : 0 < ell t := by
    apply Real.rpow_pos_of_pos
    apply mul_pos hC
    linarith [ht.1, hε]
  have hell_mono (t : ℝ) (ht : t ∈ Icc s T) : ell s ≤ ell t := by
    apply Real.rpow_le_rpow (le_of_lt hinner_s) ?_ hexp.le
    apply mul_le_mul_of_nonneg_left _ hC.le
    linarith [ht.1]
  obtain ⟨z, hz, hz1, hzprofile⟩ := _root_.PParabolic.Equation.Internal.Comparison.exists_collar_fraction_of_movingLayer_power p hp
  let q : ℝ := max (R/2) (R-z*ell s)
  have hqR : q < R := by
    dsimp [q]
    apply max_lt
    · linarith
    · linarith [mul_pos hz hell_s]
  let r0 : ℝ := (q+R)/2
  have hqr0 : q < r0 := by
    dsimp [r0]
    linarith [hqR]
  have hr0R : r0 < R := by
    dsimp [r0]
    linarith [hqR]
  have hR2r0 : R/2 < r0 :=
    lt_of_le_of_lt (le_max_left _ _) hqr0
  refine ⟨r0, hR2r0, hr0R, ?_⟩
  intro x _hxinner hxouter t ht
  change b ≤ B (x,t)
  have hrad : 0 < R-spatialLength x := sub_pos.mpr hxouter
  have hradsmall : R-spatialLength x < z*ell s := by
    have hqshift : R-z*ell s < r0 :=
      lt_of_le_of_lt (le_max_right _ _) hqr0
    linarith
  have hnum : R-spatialLength x < z*ell t := by
    calc
      R-spatialLength x < z*ell s := hradsmall
      _ ≤ z*ell t := mul_le_mul_of_nonneg_left (hell_mono t ht) hz.le
  have hquotpos : 0 < (R-spatialLength x)/ell t :=
    div_pos hrad (hell_pos t ht)
  have hquot : (R-spatialLength x)/ell t < z :=
    (div_lt_iff₀ (hell_pos t ht)).2 hnum
  have hquot1 : (R-spatialLength x)/ell t < 1 := lt_trans hquot hz1
  have hbasepos : 0 < 1-((R-spatialLength x)/ell t)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hquot1)
      (show 0 < 1+(R-spatialLength x)/ell t by positivity)]
  have hbasezpos : 0 < 1-z^2 := by
    nlinarith [mul_pos (sub_pos.mpr hz1) (show 0 < 1+z by positivity)]
  have hbaseorder : 1-z^2 < 1-((R-spatialLength x)/ell t)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hquot)
      (show 0 < z+(R-spatialLength x)/ell t by positivity)]
  have hpoworder := Real.rpow_lt_rpow hbasezpos.le hbaseorder hγ
  have hprofile : (1/2 : ℝ) <
      (max (1-((R-spatialLength x)/ell t)^2) 0)^((p.val-1)/(p.val-2)) := by
    rw [max_eq_left (le_of_lt hbasepos)]
    exact lt_trans hzprofile hpoworder
  have hstrict : b <
      (2*b)*(max (1-((R-spatialLength x)/ell t)^2) 0)^((p.val-1)/(p.val-2)) := by
    have hmul := mul_lt_mul_of_pos_left hprofile (by positivity : 0 < 2*b)
    nlinarith
  exact le_of_lt (by simpa [B] using hstrict)
end PParabolic.Equation.Internal.Comparison

namespace PParabolic.Equation.Internal.Comparison
/-- Shift the existing height-`2b` moving layer to `s-ε`, preserving its single
coefficient uniformly in all cylinder and height data.-/
theorem exists_shifted_movingLayer_weak_supersolution {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R b s T ε : ℝ),
      0 < R → 0 < b → s < T → 0 < ε →
      K*(2*b)^(p.val-2)*(T-s+ε) < (R/2)^p.val →
      let ell := fun t : ℝ => (K*(2*b)^(p.val-2)*(t-s+ε))^(1/p.val)
      let B := fun y : Space n × ℝ =>
        (2*b)*(max (1-((R-spatialLength y.1)/ell y.2)^2) 0)^((p.val-1)/(p.val-2))
      IsWeakSupersolution p (spaceTimeCylinder (euclideanBall R) s T) B ∧
      ContinuousOn B (closure (euclideanBall R) ×ˢ Icc s T) ∧
      (∀ y ∈ euclideanBall R ×ˢ Icc s T, 0 ≤ B y) ∧
      (∀ y ∈ euclideanBall R ×ˢ Icc s T,
        spatialLength y.1 ≤ R-ell y.2 → B y = 0) := by
  obtain ⟨K, C, hK, _hC, _hscalar, hbuild⟩ :=
    _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_plateau_boundary_layer n hn p hp
  refine ⟨K, hK, ?_⟩
  intro R b s T ε hR hb hsT hε hlife
  let s₀ : ℝ := s-ε
  let ell : ℝ → ℝ := fun t => (K*(2*b)^(p.val-2)*(t-s+ε))^(1/p.val)
  let B : Space n × ℝ → ℝ := fun y =>
    (2*b)*(max (1-((R-spatialLength y.1)/ell y.2)^2) 0)^((p.val-1)/(p.val-2))
  let S₀ : ℝ := s₀+(R/2)^p.val/(K*(2*b)^(p.val-2))
  have h2b : 0 < 2*b := by positivity
  have hc : 0 < K*(2*b)^(p.val-2) :=
    mul_pos hK (Real.rpow_pos_of_pos h2b _)
  have hduration : T-s+ε < (R/2)^p.val/(K*(2*b)^(p.val-2)) := by
    rw [lt_div_iff₀ hc]
    nlinarith [hlife]
  have hTS₀ : T < S₀ := by
    dsimp [S₀, s₀]
    linarith
  have hsource := hbuild (2*b) R s₀ h2b hR
  obtain ⟨_hwS, hlifetime, Bbar, hagree, hraw, _hlateral, _hinitial, hzero,
    _hannular, _hfront, _hpaths⟩ := hsource
  have hwidth (t : ℝ) :
      _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth
        p.val K (2*b) s₀ t = ell t := by
    dsimp [_root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth,
      ell, s₀]
    congr 1
    ring
  have hwle (t : ℝ) (ht : t ∈ Icc s T) :
      _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth
        p.val K (2*b) s₀ t ≤ R/2 := by
    apply (hlifetime t (by dsimp [s₀]; linarith [ht.1])).mpr
    exact (ht.2.trans hTS₀.le)
  have hBF (y : Space n × ℝ) (hy : y ∈ euclideanBall R ×ˢ Icc s T) :
      Bbar y = B y := by
    have hys₀ : s₀ < y.2 := by
      dsimp [s₀]
      linarith [hy.2.1]
    let yy : _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerDomain
        (n := n) p.val K (2*b) s₀ R :=
      ⟨y, hp, hK, h2b, hR, hy.1.le, hys₀, hwle y.2 hy.2⟩
    have heq := hagree yy
    change Bbar y =
      _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayer
        p.val K (2*b) s₀ R yy at heq
    have hwpos := _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos
      (p := p.val) (K := K) (b := 2*b) (s := s₀) (t := y.2) hK h2b hys₀
    have hBformula : B y =
        (2*b)*(max (1-((R-spatialLength y.1)/
          _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth
            p.val K (2*b) s₀ y.2)^2) 0)^((p.val-1)/(p.val-2)) := by
      dsimp [B]
      rw [← hwidth y.2]
    unfold _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayer at heq
    split_ifs at heq with hfront
    · rw [hBformula]
      rw [_root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_active
        hwpos (sub_nonneg.mpr hy.1.le) (by linarith only [hfront])]
      simpa only [_root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerProfile] using heq
    · rw [hBformula]
      have hcore : _root_.PParabolic.spatialLength y.1 ≤
          R-_root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth
            p.val K (2*b) s₀ y.2 := le_of_not_gt hfront
      have hgamma : 0 < (p.val-1)/(p.val-2) :=
        div_pos (by linarith only [hp]) (by linarith only [hp])
      have hzeroProfile :=
        _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_zero
          (gamma := (p.val-1)/(p.val-2))
          (l := _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth
            p.val K (2*b) s₀ y.2)
          (d := R-_root_.PParabolic.spatialLength y.1) hgamma hwpos
          (by linarith only [hcore])
      rw [hzeroProfile, mul_zero]
      exact heq
  have hUopen : IsOpen (euclideanBall (n := n) R ×ˢ Ioo s T) :=
    (_root_.PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hUsub : euclideanBall (n := n) R ×ˢ Ioo s T ⊆
      euclideanBall R ×ˢ Ioo s₀ S₀ := by
    intro y hy
    refine ⟨hy.1, ?_, ?_⟩
    · dsimp [s₀]
      linarith [hy.2.1]
    · exact hy.2.2.trans hTS₀
  have hsourceOpen : IsOpen (euclideanBall (n := n) R ×ˢ Ioo s₀ S₀) :=
    (_root_.PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hweakSource := _root_.PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution hraw
  have hweakRestricted := _root_.PParabolic.IsWeakSupersolution.restrict_open p
    (euclideanBall R ×ˢ Ioo s₀ S₀) (euclideanBall R ×ˢ Ioo s T)
    hsourceOpen hUopen hUsub Bbar hweakSource
  have hBae : Bbar =ᵐ[volume.restrict (euclideanBall (n := n) R ×ˢ Ioo s T)] B := by
    filter_upwards [ae_restrict_mem hUopen.measurableSet] with y hy
    exact hBF y ⟨hy.1, ⟨hy.2.1.le, hy.2.2.le⟩⟩
  have hweak := _root_.PParabolic.IsWeakSupersolution.congr_ae_open p
    (euclideanBall R ×ˢ Ioo s T) hUopen Bbar B hweakRestricted hBae
  have hweak' : IsWeakSupersolution p
      (spaceTimeCylinder (euclideanBall R) s T) B := by
    simpa only [spaceTimeCylinder] using hweak
  have hclosure : closure (euclideanBall (n := n) R) ⊆
      {x | spatialLength x ≤ R} := by
    apply closure_minimal (fun x hx => (show spatialLength x < R from hx).le)
    have hlen : Continuous (fun x : Space n => spatialLength x) := by
      simp_rw [_root_.PParabolic.Analysis.spatialLength_eq_norm]
      exact (_root_.PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact isClosed_le hlen continuous_const
  have hcont : ContinuousOn B (closure (euclideanBall R) ×ˢ Icc s T) := by
    intro y hy
    let w := _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth
      p.val K (2*b) s₀ y.2
    have hys₀ : s₀ < y.2 := by
      dsimp [s₀]
      linarith [hy.2.1]
    have hwle : w ≤ R/2 := hwle y.2 hy.2
    have hwR : w < R := by linarith
    have hreg := _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_plateau_layer_formula
      hp hK h2b hys₀ hwR y.1
    have hformula :
        (fun z : Space n × ℝ => (2*b)*(max (1-((R-spatialLength z.1)/
          _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth
            p.val K (2*b) s₀ z.2)^2) 0)^((p.val-1)/(p.val-2))) = B := by
      funext z
      dsimp [B]
      rw [hwidth z.2]
    simpa only [hformula] using hreg.continuousAt.continuousWithinAt
  have hnonneg : ∀ y ∈ euclideanBall R ×ˢ Icc s T, 0 ≤ B y := by
    intro y _hy
    dsimp [B]
    exact mul_nonneg h2b.le (Real.rpow_nonneg (le_max_right _ _) _)
  have hcore : ∀ y ∈ euclideanBall R ×ˢ Icc s T,
      spatialLength y.1 ≤ R-ell y.2 → B y = 0 := by
    intro y hy hycore
    have htime : y.2 ∈ Ioc s₀ S₀ := by
      refine ⟨?_, ?_⟩
      · dsimp [s₀]
        linarith [hy.2.1]
      · exact hy.2.2.trans hTS₀.le
    have hwidthcore : spatialLength y.1 ≤
        R-_root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth
          p.val K (2*b) s₀ y.2 := by
      rw [hwidth y.2]
      exact hycore
    rw [← hBF y hy]
    exact hzero y.2 htime y.1 hwidthcore
  exact ⟨hweak', hcont, hnonneg, hcore⟩
end PParabolic.Equation.Internal.Comparison
