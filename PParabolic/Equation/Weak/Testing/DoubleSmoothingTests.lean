/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Obstacle.Reduction.EnergyLocalData
public import PParabolic.Analysis.SpatialLpMollification
public import PParabolic.Regularity.LocalEnergy.Nonlinear.Spatial.TerminalTruncation
import PParabolic.Equation.Weak.Density.Nonnegative
import PParabolic.Equation.Weak.Density.Coordinates
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Double-smoothing tests

Construct compactly supported smooth tests by two rounds of joint space–time mollification. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff Convolution Pointwise

namespace PParabolic.Equation.LocalEnergy.Weak

/-- The two-stage regularization of the fixed local-core
profile, with the exact smooth positive approximation at level `ε`. -/
def obstacleEnergyRawTest {n : ℕ} (ε δ : ℝ)
    (r : Analysis.Internal.SpatialLpMollification.Radius)
    (χ : ℝ → ℝ) (f : Space n × ℝ → ℝ) : Space n × ℝ → ℝ :=
  Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r
    (fun z => χ z.2 * FunctionSpaces.Internal.SobolevTruncation.positiveApprox
      ε δ (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f z))

private theorem positiveApprox_zero_of_le {ε δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ ε) :
    FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ s = 0 := by
  change (∫ t in ε..s, FunctionSpaces.Internal.SobolevTruncation.gStep ε δ t) = 0
  calc
    _ = ∫ _t in ε..s, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc s ε := by
        simpa only [Set.uIcc_of_ge hs] using ht
      rw [FunctionSpaces.Internal.SobolevTruncation.gStep_eq_zero hδ]
      linarith [ht'.2]
    _ = 0 := intervalIntegral.integral_zero

private theorem positiveApprox_bounds {ε δ s : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hs : 0 ≤ s) :
    0 ≤ FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ s ∧
      FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ s ≤ s := by
  by_cases h : s ≤ ε
  · rw [positiveApprox_zero_of_le hδ h]
    exact ⟨le_rfl, hs⟩
  · have hεs : ε < s := lt_of_not_ge h
    constructor
    · change 0 ≤ ∫ t in ε..s,
        FunctionSpaces.Internal.SobolevTruncation.gStep ε δ t
      exact intervalIntegral.integral_nonneg hεs.le
        (fun t _ => FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg ε δ t)
    · change (∫ t in ε..s,
        FunctionSpaces.Internal.SobolevTruncation.gStep ε δ t) ≤ s
      calc
        _ ≤ ∫ _t in ε..s, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hεs.le
            (FunctionSpaces.Internal.SobolevTruncation.gStep_intervalIntegrable ε δ ε s)
            intervalIntegrable_const
            (fun t _ => FunctionSpaces.Internal.SobolevTruncation.gStep_le_one ε δ t)
        _ = s - ε := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
        _ ≤ s := sub_le_self s hε.le

private theorem smooth_support_subset {d : ℕ} {f : Space d → ℝ} {K : Set (Space d)}
    (hf : Function.support f ⊆ K)
    (r : Analysis.Internal.SpatialLpMollification.Radius) :
    Function.support (Analysis.Internal.SpatialLpMollification.smooth r f) ⊆
      Metric.closedBall (0 : Space d) r.val + K := by
  have hkernel : tsupport (Analysis.Internal.SpatialLpMollification.kernel d r) ⊆
      Metric.closedBall (0 : Space d) r.val := by
    apply closure_minimal
    · intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero r hx
    · exact Metric.isClosed_closedBall
  exact (support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ)).trans
    (add_subset_add ((subset_tsupport _).trans hkernel) hf)

private theorem smooth_bounds {d : ℕ} (p : Exponent)
    (r : Analysis.Internal.SpatialLpMollification.Radius)
    {f : Space d → ℝ} (hf : MemLp f p.q volume) {a : ℝ}
    (hlo : ∀ y, 0 ≤ f y) (hhi : ∀ y, f y ≤ a) :
    ∀ x, 0 ≤ Analysis.Internal.SpatialLpMollification.smooth r f x ∧
      Analysis.Internal.SpatialLpMollification.smooth r f x ≤ a := by
  intro x
  let κ := Analysis.Internal.SpatialLpMollification.kernel d r
  have hκcont : Continuous κ := Analysis.Internal.SpatialLpMollification.contDiff_kernel d r |>.continuous
  have hκsupp : HasCompactSupport κ := Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel d r
  have hκnonneg : ∀ y, 0 ≤ κ y := Analysis.Internal.SpatialLpMollification.kernel_nonneg d r
  have hκint : Integrable κ volume := hκcont.integrable_of_hasCompactSupport hκsupp
  have hconvolution :=
    Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p hf hκcont hκsupp
  have hleft : Integrable (fun y => κ y * f (x - y)) volume := by
    change Integrable (fun y => ContinuousLinearMap.lsmul ℝ ℝ (κ y) (f (x - y))) volume
    exact hconvolution x
  have hright : Integrable (fun y => κ y * a) volume := hκint.mul_const a
  constructor
  · change 0 ≤ ∫ y, κ y * f (x - y)
    exact integral_nonneg (fun y => mul_nonneg (hκnonneg y) (hlo (x - y)))
  · change (∫ y, κ y * f (x - y)) ≤ a
    calc
      (∫ y, κ y * f (x - y)) ≤ ∫ y, κ y * a :=
        integral_mono hleft hright (fun y => mul_le_mul_of_nonneg_left (hhi (x-y)) (hκnonneg y))
      _ = a := by
        rw [integral_mul_const, Analysis.Internal.SpatialLpMollification.integral_kernel]
        simp

private theorem closedBall_add_subset_cthickening {d : ℕ} {K : Set (Space d)}
    {r η : ℝ} (hrη : r ≤ η) :
    Metric.closedBall (0 : Space d) r + K ⊆ Metric.cthickening η K := by
  rintro x ⟨v, hv, z, hz, rfl⟩
  rw [Metric.mem_cthickening_iff]
  calc
    Metric.infEDist (v + z) K ≤ edist (v + z) z :=
      Metric.infEDist_le_edist_of_mem hz
    _ = ENNReal.ofReal ‖v‖ := by simp [edist_dist, dist_eq_norm]
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal <| by
      have hv' : ‖v‖ ≤ r := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hv
      exact hv'.trans hrη

private theorem twoClosedBall_add_subset {d : ℕ} {K : Set (Space d)}
    {r ρ : ℝ} (hrρ : r < ρ) :
    Metric.closedBall (0 : Space d) r +
        (Metric.closedBall (0 : Space d) r + K) ⊆
      Metric.closedBall (0 : Space d) (2 * ρ) + K := by
  rintro x ⟨v, hv, y, ⟨w, hw, z, hz, rfl⟩, rfl⟩
  refine ⟨v + w, ?_, z, hz, by abel⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hv hw ⊢
  calc
    ‖v + w‖ ≤ ‖v‖ + ‖w‖ := norm_add_le _ _
    _ ≤ r + r := add_le_add hv hw
    _ ≤ 2 * ρ := by nlinarith

/-- Construct the common compact support buffer and one
radius bound for all regularization parameters and all admissible time cutoffs.
The exact cap follows from the one-sided truncation before and after both
positive mollifications. -/
theorem obstacle_energy_double_tests
    {n : ℕ} (p : Exponent) (D : GeneralReference.ReferenceDomain n)
    (b R a ε : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (ha : 0 ≤ a) (hε : 0 < ε)
    (c : GeneralReference.ObstacleEnergyCore p D b R a ε u G) :
    ∃ (C : Set (Space n × ℝ)) (ρ : ℝ), IsCompact C ∧
      C ⊆ GeneralReference.continuation D b ∧ 0 < ρ ∧ C ⊆ c.B ∧
      ∀ (χ : ℝ → ℝ), PParabolic.Regularity.LocalEnergy.terminalTruncationCutoff b R χ → ∀ δ : ℝ, 0 < δ →
      ∀ r : Analysis.Internal.SpatialLpMollification.Radius, r.val < ρ →
        ContDiff ℝ (⊤ : ℕ∞) (obstacleEnergyRawTest ε δ r χ c.f) ∧
        tsupport (obstacleEnergyRawTest ε δ r χ c.f) ⊆ C ∧
        ∀ z, 0 ≤ obstacleEnergyRawTest ε δ r χ c.f z ∧
          obstacleEnergyRawTest ε δ r χ c.f z ≤ a := by
  classical
  let e := Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  let K : Set (Space (n + 1)) := e '' c.A
  have hK : IsCompact K := c.compactA.image e.continuous
  let V : Set (Space (n + 1)) := e '' c.B
  have hV : IsOpen V := e.toHomeomorph.isOpenMap c.B c.openB
  have hKV : K ⊆ V := Set.image_mono c.AB
  obtain ⟨η, hη, hηV⟩ := hK.exists_cthickening_subset_open hV hKV
  let ρ : ℝ := min (η / 3) (1 / 2)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρη : 2 * ρ < η := by
    dsimp [ρ]
    have hη0 : 0 < η := hη
    nlinarith [min_le_left (η / 3) (1 / 2)]
  have hρone : ρ < 1 := by
    dsimp [ρ]
    exact (min_le_right (η / 3) (1 / 2)).trans_lt (by norm_num)
  let Ccoord : Set (Space (n + 1)) :=
    Metric.closedBall (0 : Space (n + 1)) (2 * ρ) + K
  have hCcoord : IsCompact Ccoord := by
    dsimp [Ccoord]
    exact (isCompact_closedBall (0 : Space (n + 1)) (2 * ρ)).add hK
  let C : Set (Space n × ℝ) := e.symm '' Ccoord
  have hC : IsCompact C := hCcoord.image e.symm.continuous
  have hCB : C ⊆ c.B := by
    intro z hz
    rcases hz with ⟨y, hy, rfl⟩
    have hyV : y ∈ V := hηV <| closedBall_add_subset_cthickening
      (show 2 * ρ ≤ η from hρη.le) hy
    rcases hyV with ⟨w, hw, heq⟩
    have hsymm : e.symm y = w := by
      calc
        e.symm y = e.symm (e w) := by rw [← heq]
        _ = w := e.symm_apply_apply w
    exact hsymm ▸ hw
  have hCU : C ⊆ GeneralReference.continuation D b := by
    intro z hz
    exact c.BU (subset_closure (hCB hz))
  refine ⟨C, ρ, hC, hCU, hρ, hCB, ?_⟩
  intro χ hχ δ hδ r hr
  let fcoord : Space (n + 1) → ℝ := fun y => c.f (e.symm y)
  have hfc : MemLp fcoord p.q volume := by
    have hf : MemLp c.f p.q volume :=
      c.compactf.memLp_of_bound c.f2.aestronglyMeasurable a <| Eventually.of_forall fun z => by
        rcases c.range z with ⟨hz0, hza⟩
        rw [Real.norm_eq_abs, abs_of_nonneg hz0]
        exact hza
    simpa only [fcoord] using
      Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hf
  have hfcoord : ∀ y, 0 ≤ fcoord y ∧ fcoord y ≤ a := fun y => c.range (e.symm y)
  have hinnerCont : ContDiff ℝ (⊤ : ℕ∞)
      (Analysis.Internal.SpatialLpMollification.smooth r fcoord) :=
    Analysis.Internal.SpatialLpMollification.contDiff_smooth p hfc r
  have hinnerRange := smooth_bounds p r hfc (fun y => (hfcoord y).1) (fun y => (hfcoord y).2)
  have hKclosed : IsClosed K := hK.isClosed
  let q : Space (n + 1) → ℝ := K.indicator fcoord
  have hqmem : MemLp q p.q volume :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2 (hfc.restrict K)
  have hqsupp : Function.support q ⊆ K := by
    intro y hy
    by_contra hyK
    exact hy (by simp [q, hyK])
  have hqrange : ∀ y, 0 ≤ q y ∧ q y ≤ a := by
    intro y
    by_cases hy : y ∈ K
    · simpa [q, hy] using hfcoord y
    · simp [q, hy, ha]
  have hqSmoothRange := smooth_bounds p r hqmem (fun y => (hqrange y).1)
    (fun y => (hqrange y).2)
  have hqSmoothSupport := smooth_support_subset hqsupp r
  have htimecoord : ∀ z : Space n × ℝ, (e z) 0 = z.2 := by
    intro z
    exact Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_apply_zero z
  have hkernelRadius : ∀ y : Space (n + 1),
      Analysis.Internal.SpatialLpMollification.kernel (n + 1) r y ≠ 0 → ‖y‖ ≤ r.val := by
    intro y hy
    exact Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero r hy
  have hqzeroOutside : ∀ x : Space (n + 1),
      x ∉ Metric.closedBall 0 r.val + K →
      Analysis.Internal.SpatialLpMollification.smooth r q x = 0 := by
    intro x hx
    have hnot : x ∉ Function.support (Analysis.Internal.SpatialLpMollification.smooth r q) := by
      intro hmem
      exact hx (hqSmoothSupport hmem)
    exact Function.notMem_support.mp hnot
  have hlevelLocal : ∀ z : Space n × ℝ,
      z.2 ∈ Icc b R →
      e z ∉ Metric.closedBall (0 : Space (n + 1)) r.val + K →
      Analysis.Internal.SpatialLpMollification.smooth r fcoord (e z) ≤ ε / 2 := by
    intro z hztime hzfar
    let x := e z
    let κ := Analysis.Internal.SpatialLpMollification.kernel (n + 1) r
    have hκcont : Continuous κ := Analysis.Internal.SpatialLpMollification.contDiff_kernel (n + 1) r |>.continuous
    have hκsupp : HasCompactSupport κ := Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel (n + 1) r
    have hκnonneg : ∀ y, 0 ≤ κ y := Analysis.Internal.SpatialLpMollification.kernel_nonneg (n + 1) r
    have hκint : Integrable κ volume := hκcont.integrable_of_hasCompactSupport hκsupp
    have hconvf := Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p hfc hκcont hκsupp
    have hconvq := Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p hqmem hκcont hκsupp
    have hleft : Integrable (fun y => κ y * fcoord (x - y)) volume := by
      change Integrable (fun y => ContinuousLinearMap.lsmul ℝ ℝ (κ y) (fcoord (x-y))) volume
      exact hconvf x
    have hqleft : Integrable (fun y => κ y * q (x - y)) volume := by
      change Integrable (fun y => ContinuousLinearMap.lsmul ℝ ℝ (κ y) (q (x-y))) volume
      exact hconvq x
    have hconst : Integrable (fun y => κ y * (ε / 2)) volume := hκint.mul_const _
    have hsplit : (fun y => κ y * (ε / 2 + q (x-y))) =
        (fun y => κ y * (ε / 2)) + (fun y => κ y * q (x-y)) := by
      funext y
      change κ y * (ε / 2 + q (x-y)) =
        κ y * (ε / 2) + κ y * q (x-y)
      rw [mul_add]
    have hright : Integrable (fun y => κ y * (ε / 2 + q (x-y))) volume := by
      rw [hsplit]
      exact hconst.add hqleft
    have hpoint : ∀ y, κ y * fcoord (x-y) ≤ κ y * (ε / 2 + q (x-y)) := by
      intro y
      by_cases hκ : κ y = 0
      · simp [hκ]
      · have hyNorm : ‖y‖ ≤ r.val := hkernelRadius y hκ
        have htime : |x 0 - (x-y) 0| ≤ r.val := by
          calc
            |x 0 - (x-y) 0| = |y 0| := by congr 1; simp
            _ = ‖y 0‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖y‖ := norm_le_pi_norm y 0
            _ ≤ r.val := hyNorm
        have hsampleTime : (e.symm (x-y)).2 = (x-y) 0 := by
          change (Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm (x-y)).2 = (x-y) 0
          rw [Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symm_apply]
        have hsR : (x-y) 0 ≤ R + 1 := by
          have htime' := (abs_le.mp htime).1
          have hxR : x 0 ≤ R := by
            simpa only [x, htimecoord z] using hztime.2
          nlinarith [hr, hρone]
        have hsample : 0 ≤ ε / 2 + q (x-y) := add_nonneg (by positivity) (hqrange (x-y)).1
        by_cases hs : (x-y) 0 ≤ b
        · have hzpast : c.f (e.symm (x-y)) = 0 := by
            apply c.past
            rw [hsampleTime]
            exact hs
          have hsamplef : fcoord (x-y) = 0 := by simpa [fcoord] using hzpast
          rw [hsamplef, mul_zero]
          exact mul_nonneg (hκnonneg y) hsample
        · have hwin : (e.symm (x-y)).2 ∈ Icc b (R + 1) := by
            rw [hsampleTime]
            exact ⟨le_of_not_ge hs, hsR⟩
          by_cases hyK : x-y ∈ K
          · have hqval : q (x-y) = fcoord (x-y) := by simp [q, hyK]
            rw [hqval]
            have : 0 ≤ ε / 2 := by positivity
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left this) (hκnonneg y)
          · have hsmall : fcoord (x-y) ≤ ε / 2 := by
              by_contra hnot
              have hhigh : ε / 2 < c.f (e.symm (x-y)) := by
                simpa [fcoord] using (lt_of_not_ge hnot)
              have hA := c.high (e.symm (x-y)) hwin hhigh
              exact hyK ⟨e.symm (x-y), hA, by simp⟩
            have hqval : q (x-y) = 0 := by simp [q, hyK]
            rw [hqval]
            simpa [hqval] using mul_le_mul_of_nonneg_left hsmall (hκnonneg y)
    have hmono := integral_mono hleft hright hpoint
    have hconstIntegral : (∫ y, κ y * (ε / 2)) = ε / 2 := by
      calc
        _ = (∫ y, κ y) * (ε / 2) := integral_mul_const (ε / 2) κ
        _ = ε / 2 := by rw [Analysis.Internal.SpatialLpMollification.integral_kernel]; simp
    have hsum : (∫ y, κ y * (ε / 2 + q (x-y))) = ε / 2 +
        Analysis.Internal.SpatialLpMollification.smooth r q x := by
      calc
        _ = (∫ y, κ y * (ε / 2)) + (∫ y, κ y * q (x-y)) := by
          rw [← integral_add hconst hqleft]
          apply integral_congr_ae
          filter_upwards with y
          exact congrFun hsplit y
        _ = ε / 2 + Analysis.Internal.SpatialLpMollification.smooth r q x := by
          rw [hconstIntegral]
          rfl
    have hqzero := hqzeroOutside x hzfar
    change (∫ y, κ y * fcoord (x-y)) ≤ ε / 2
    rw [hsum, hqzero] at hmono
    simpa using hmono
  let gcoord : Space (n + 1) → ℝ := fun y =>
    χ (e.symm y).2 * FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ
      (Analysis.Internal.SpatialLpMollification.smooth r fcoord y)
  have hgRange : ∀ y, 0 ≤ gcoord y ∧ gcoord y ≤ a := by
    intro y
    have hcut := hχ.2.2.2 ((e.symm y).2)
    have hsf := hinnerRange y
    have hb := positiveApprox_bounds hε hδ hsf.1
    constructor
    · exact mul_nonneg hcut.1 hb.1
    · exact (mul_le_of_le_one_left hb.1 hcut.2).trans (hb.2.trans hsf.2)
  have hgSupport : Function.support gcoord ⊆ Metric.closedBall (0 : Space (n+1)) r.val + K := by
    intro y hy
    have hg : gcoord y ≠ 0 := hy
    have hχne : χ (e.symm y).2 ≠ 0 := by
      intro hzero
      apply hg
      simp [gcoord, hzero]
    have hβne : FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ
        (Analysis.Internal.SpatialLpMollification.smooth r fcoord y) ≠ 0 := by
      intro hzero
      apply hg
      simp [gcoord, hzero]
    have htime : (e.symm y).2 ∈ Icc b R := by
      have hmem := subset_tsupport χ hχne
      have h := hχ.2.2.1 hmem
      exact ⟨h.1.le, h.2.le⟩
    have hlevel : ε < Analysis.Internal.SpatialLpMollification.smooth r fcoord y := by
      by_contra hnot
      exact hβne (positiveApprox_zero_of_le hδ (le_of_not_gt hnot))
    by_contra hyfar
    have hbound := hlevelLocal (e.symm y) htime (by simpa using hyfar)
    have hεhalf : ε / 2 < ε := by linarith
    exact (not_lt_of_ge hbound) (lt_trans hεhalf hlevel)
  have hgCompact : HasCompactSupport gcoord :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : Space (n + 1)) r.val).add hK) hgSupport
  have hχcoord : Continuous (fun y : Space (n+1) => χ (e.symm y).2) :=
    hχ.1.continuous.comp (continuous_snd.comp e.symm.continuous)
  have hβcont : Continuous (FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ) :=
    (FunctionSpaces.Internal.SobolevTruncation.positiveApprox_contDiff_one ε δ).continuous
  have hgcoordCont : Continuous gcoord := by
    exact hχcoord.mul (hβcont.comp hinnerCont.continuous)
  have hgcoordMemLp : MemLp gcoord p.q volume :=
    hgcoordCont.memLp_of_hasCompactSupport hgCompact
  have hgMemLp : MemLp (fun z : Space n × ℝ => gcoord (e z)) p.q volume := by
    exact hgcoordMemLp.comp_measurePreserving
      (Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving (n := n))
  have hrawSmooth := Equation.Internal.LocalEnergy.Weak.Density.contDiff_jointSmooth p hgMemLp r
  let testcoord : Space (n + 1) → ℝ := Analysis.Internal.SpatialLpMollification.smooth r gcoord
  have htestRange := smooth_bounds p r hgcoordMemLp (fun y => (hgRange y).1)
    (fun y => (hgRange y).2)
  have htestSupport := smooth_support_subset hgSupport r
  have htestTsupport : tsupport testcoord ⊆ Ccoord := by
    apply closure_minimal
    · intro y hy
      exact (twoClosedBall_add_subset hr) (htestSupport hy)
    · exact hCcoord.isClosed
  have hraw : obstacleEnergyRawTest ε δ r χ c.f =
      fun z => testcoord (e z) := by
    funext z
    simp [obstacleEnergyRawTest, testcoord, gcoord, fcoord,
      Equation.Internal.LocalEnergy.Weak.Density.jointSmooth,
      Analysis.Internal.SpatialLpMollification.smooth, e]
  have hrawTsEq : tsupport (obstacleEnergyRawTest ε δ r χ c.f) =
      e ⁻¹' tsupport testcoord := by
    rw [hraw]
    exact tsupport_comp_eq_preimage testcoord e.toHomeomorph
  have hrawTsupport : tsupport (obstacleEnergyRawTest ε δ r χ c.f) ⊆ C := by
    intro z hz
    rw [hrawTsEq] at hz
    exact ⟨e z, htestTsupport hz, e.symm_apply_apply z⟩
  refine ⟨?_, hrawTsupport, ?_⟩
  · have hrawInput :
        (fun z => χ z.2 * FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ
          (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r c.f z)) =
        (fun z => gcoord (e z)) := by
      funext z
      simp [gcoord, fcoord, Equation.Internal.LocalEnergy.Weak.Density.jointSmooth,
        Analysis.Internal.SpatialLpMollification.smooth, e]
    rw [obstacleEnergyRawTest, hrawInput]
    exact hrawSmooth
  · intro z
    rw [hraw]
    exact htestRange (e z)

end PParabolic.Equation.LocalEnergy.Weak
