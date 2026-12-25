/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Power.Caccioppoli
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PParabolic.Analysis.MovingTimeAverages
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
import PParabolic.Equation.Weak.TruncatedEnergy
import PParabolic.Equation.Weak.Renormalized.StateBounds
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal ContDiff
namespace Wiener.LocalEnergy.Power

@[expose] noncomputable def _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue {n : ℕ}
    (v : PParabolic.Space n × ℝ → ℝ) (h : ℝ) (y : PParabolic.Space n × ℝ) : ℝ :=
  PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2

@[expose] noncomputable def _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient {n : ℕ}
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (h : ℝ)
    (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  PParabolic.Analysis.Internal.movingTimeAverage h (fun t => g (y.1,t)) y.2

/-- Literal spatial gradient of the untruncated averaged power test. -/
@[expose] noncomputable def _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient {n : ℕ} (p : PParabolic.Exponent)
    (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (phi : PParabolic.Space n × ℝ → ℝ) (eps h : ℝ) (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  (p.val * phi y^(p.val-1) * (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y)^eps) •
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y +
  (eps * phi y^p.val * (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y)^(eps-1)) •
    PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient g h y

/-- Literal truncated test; the plateau derivative is zero. -/
@[expose] noncomputable def _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTest {n : ℕ} (p : PParabolic.Exponent)
    (v phi : PParabolic.Space n × ℝ → ℝ) (eps h k : ℝ) (y : PParabolic.Space n × ℝ) : ℝ :=
  phi y^p.val * min ((PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y)^eps) (k^eps)

@[expose] noncomputable def _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTestGradient {n : ℕ} (p : PParabolic.Exponent)
    (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (phi : PParabolic.Space n × ℝ → ℝ) (eps h k : ℝ) (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  (p.val * phi y^(p.val-1) * min ((PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y)^eps) (k^eps)) •
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y +
  (if PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y < k then
    eps * phi y^p.val * (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y)^(eps-1) else 0) •
    PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient g h y


open Wiener.LocalEnergy.Weak

private theorem energy_comp_of_bounded_deriv {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a c : ℝ} {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c v g) (N : ℝ → ℝ) (hN : ContDiff ℝ 1 N)
    {A : ℝ} (hA : ∀ s, |deriv N s| ≤ A) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c (fun y => N (v y)) (fun y => deriv N (v y) • g y) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a c))))
  refine ⟨PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hv.value_memLp hN hA,
    PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound hv.value_memLp.aestronglyMeasurable hv.gradient_memLp hN hA, ?_⟩
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hv.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p hv.gradient_memLp, hv.weakGradient] with t hvt hgt hwt
  let w : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := fun x => v (x,t)
      grad := fun x i => g (x,t) i
      memLp := hvt
      gradMemLp := fun i => hgt.eval_piLp i
      hasWeakGradient := hwt }
  exact PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.local_weakGradient_comp p hD hb w hN hA

private theorem energy_capped_upper {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a c : ℝ} {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c v g) (k : ℝ) (hk : 0 < k) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c (fun y => min k (max (v y) 0))
      (fun y => if 0 < v y ∧ v y < k then g y else 0) := by
  have ht := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower (h := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := hv))) hD hb 0 k hk)
  simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart, zero_sub, neg_neg, neg_lt_neg_iff,
    neg_lt_zero, and_comm] using ht

private theorem energy_truncated_positive_power {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a c M eps k : ℝ} {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c v g)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c, 1 ≤ v y ∧ v y ≤ M)
    (heps : 0 < eps) (hk : 0 < k) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c (fun y => min (v y ^ eps) (k ^ eps))
      (fun y => if v y < k then (eps * v y ^ (eps - 1)) • g y else 0) := by
  let R := max 1 M
  obtain ⟨J, N, A, _, hN, _, _, _, hA, hagree⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_extension heps (le_max_left 1 M)
  have hcomp := energy_comp_of_bounded_deriv p hD hb hv N hN hA
  have ht := energy_capped_upper p hD hb hcomp (k ^ eps) (Real.rpow_pos_of_pos hk _)
  apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := ht))
  · filter_upwards [hr] with y hy
    have hyR : v y ∈ Icc 1 R := ⟨hy.1, hy.2.trans (le_max_right _ _)⟩
    rw [(hagree _ hyR).2.1, max_eq_left (Real.rpow_nonneg (zero_le_one.trans hy.1) _), min_comm]
  · filter_upwards [hr] with y hy
    have hyR : v y ∈ Icc 1 R := ⟨hy.1, hy.2.trans (le_max_right _ _)⟩
    rw [(hagree _ hyR).2.1, (hagree _ hyR).2.2]
    simp only [Real.rpow_pos_of_pos (zero_lt_one.trans_le hy.1) eps, true_and,
      Real.rpow_lt_rpow_iff (zero_le_one.trans hy.1) hk.le heps]

private theorem source_compact_truncated_power_test {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b h M eps k : ℝ} {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b v g)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v g)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 1 ≤ v y ∧ v y ≤ M)
    (hh : 0 < h) (heps : 0 < eps) (hk : 0 < k)
    (eta : PParabolic.Space n × ℝ → ℝ) (heta : ContDiff ℝ 1 eta) (hceta : HasCompactSupport eta)
    (hseta : tsupport eta ⊆ PParabolic.spaceTimeCylinder D a (b-h))
    (heta0 : ∀ y, 0 ≤ eta y) :
    let vh := fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b v (y.1,t)) y.2
    let Gh := fun y : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec fun i => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => g z i) (y.1,t)) y.2
    let W := fun y => min (vh y ^ eps) (k ^ eps)
    let GW := fun y => if vh y < k then (eps * vh y ^ (eps-1)) • Gh y else 0
    let f := fun y => eta y * W y
    let gradf := fun y => eta y • GW y + W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta y
    let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b v)
    let F := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
      (fun y => PParabolic.Equation.pFlux p (g y) i)
    MemLp f 2 volume ∧ MemLp gradf p.q volume ∧
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f gradf ∧
    (∀ᵐ y ∂volume, 0 ≤ f y) ∧
    Integrable (fun y => Q y * f y) ((volume.restrict D).prod volume) ∧
    (∀ i, Integrable (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2 * gradf y i)
      ((volume.restrict D).prod volume)) ∧
    (∫ y, Q y * f y + ∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2 * gradf y i
      ∂(volume.restrict D).prod volume) ≤ 0 := by
  let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b v
  let Gh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a b g
  let W := fun y => min (vh y ^ eps) (k ^ eps)
  let GW := fun y => if vh y < k then (eps * vh y ^ (eps-1)) • Gh y else 0
  have hAvg := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hb hE hh a (b-h)
  have hRange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b-h), 1 ≤ vh y ∧ vh y ≤ M :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue_range hb hE hr hh le_rfl (by linarith only [])
  have hTrunc : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (b-h) W GW :=
    energy_truncated_positive_power p hD hb hAvg hRange heps hk
  have hW : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b-h), 0 ≤ W y ∧ W y ≤ k ^ eps := by
    filter_upwards [hRange] with y hy
    exact ⟨le_min (Real.rpow_nonneg (zero_le_one.trans hy.1) _)
      (Real.rpow_nonneg hk.le _), min_le_right _ _⟩
  have hWB : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b-h), ‖W y‖ ≤ k ^ eps := by
    filter_upwards [hW] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    exact hy.2
  have hder : ∀ s : ℝ, |deriv (id : ℝ → ℝ) s| ≤ (1 : ℝ) := by
    intro s; simp only [deriv_id, abs_one, le_refl]
  obtain ⟨hf, hgrad⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_memLp hD hb hTrunc (k ^ eps) hWB
    eta heta hceta hseta id contDiff_id hder
  have hweak := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_spatialDistribution hD hb hTrunc (k ^ eps) hWB
    eta heta hceta hseta id contDiff_id hder
  have hf0 : ∀ᵐ y ∂volume, 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue eta id W y := by
    have hmu : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b-h) =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a (b-h)) :=
      Measure.prod_restrict D (Ioo a (b-h))
    have hW' := (ae_restrict_iff' (μ := (volume : Measure (PParabolic.Space n × ℝ)))
      (hD.measurableSet.prod measurableSet_Ioo)).mp (hmu ▸ hW)
    filter_upwards [hW'] with y hy
    by_cases hs : y ∈ tsupport eta
    · exact mul_nonneg (heta0 y) (hy (hseta hs)).1
    · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue, image_eq_zero_of_notMem_tsupport hs, zero_mul, le_refl]
  have hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, ‖v y‖ ≤ M := by
    filter_upwards [hr] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hy.1)]
    exact hy.2
  have hQ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_two_sourceDifferenceQuotient hb hE M hbound h
  have hF (i : Fin n) := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict D)
    p.dual (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp (fun y => PParabolic.Equation.pFlux p (g y) i)
      ((PParabolic.Equation.Internal.memLp_pFlux p hE.gradient_memLp).eval_piLp i)) hh
  have hres := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.mixed_residual_nonpos p hD (tsupport eta) hceta hseta
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue eta id W) (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient eta id W GW)
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue_support eta id W) hf hgrad hf0 hweak _ _ hQ hF
    (fun phi hphi => (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.source_forwardDifferenceQuotient_inequality
      H hb hE hh phi hphi).2.2)
  have hvalueEq : PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue eta id W = fun y => eta y * W y := rfl
  have hgradEq : PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient eta id W GW =
      fun y => eta y • GW y + W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta y := by
    funext y
    simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient, id_eq, deriv_id, mul_one]
  rw [hvalueEq] at hf hf0
  rw [hgradEq] at hgrad
  rw [hvalueEq, hgradEq] at hweak
  simp_rw [hvalueEq, hgradEq] at hres
  exact ⟨hf, hgrad, hweak, hf0, hres⟩


private theorem energy_compact_zeroTrace_tests {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a c : ℝ} {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c v g)
    (eta : PParabolic.Space n × ℝ → ℝ) (heta : ContDiff ℝ 1 eta) (hceta : HasCompactSupport eta)
    (hseta : tsupport eta ⊆ PParabolic.spaceTimeCylinder D a c) :
    ∀ᵐ t ∂volume.restrict (Ioo a c), ∃ w : PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      (w.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => eta (x,t) * v (x,t)) ∧
      (w.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        eta (x,t) • g (x,t) + v (x,t) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta (x,t)) := by
  obtain ⟨z, _, hzs⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hE) hD hb)
  let K := Prod.fst '' tsupport eta
  have hK : IsCompact K := hceta.image continuous_fst
  have hKD : K ⊆ D := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hseta hy).1
  filter_upwards [hzs] with t ht
  let q : PParabolic.Space n → ℝ := fun x => eta (x,t)
  have hq : ContDiff ℝ 1 q := heta.comp (contDiff_id.prodMk contDiff_const)
  have hcq : HasCompactSupport q := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section hceta t
  have hsq : tsupport q ⊆ D := fun x hx =>
    (hseta (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tsupport_spatial_section_subset eta t hx)).1
  let pair := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair (z t) q hq hcq
  let vq : PParabolic.Sobolev p hD := ⟨pair, PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_mem_sobolev (z t) q hq hcq hsq⟩
  have hv : vq.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => eta (x,t) * v (x,t) := by
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_value_ae (z t) q hq hcq, ht.1] with x hx htx
    change pair.fst x = _ at hx ⊢
    rw [hx, htx]
  have hg : vq.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      eta (x,t) • g (x,t) + v (x,t) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta (x,t) := by
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_gradient_ae (z t) q hq hcq, ht.1, ht.2] with x hx hvx hgx
    change pair.snd x = _ at hx ⊢
    rw [hx, hvx, hgx]
    congr 1
    apply congrArg (fun w => v (x,t) • w)
    apply PiLp.ext
    intro i
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.fderiv_spatial_section (heta.differentiable (by norm_num)) x t (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hs : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → vq.val.fst x = 0 := by
    filter_upwards [hv] with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport (fun hy => hxK ⟨(x,t), hy, rfl⟩), zero_mul]
  obtain ⟨w, hw⟩ := PParabolic.Sobolev.exists_zeroTraceClass_of_compact_ae_support p hD vq hK hKD hs
  refine ⟨w, ?_, ?_⟩
  · rw [hw]; exact hv
  · rw [hw]; exact hg

private theorem compact_truncated_power_zeroTrace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b h M eps k : ℝ} {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v g)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 1 ≤ v y ∧ v y ≤ M)
    (hh : 0 < h) (heps : 0 < eps) (hk : 0 < k)
    (eta : PParabolic.Space n × ℝ → ℝ) (heta : ContDiff ℝ 1 eta) (hceta : HasCompactSupport eta)
    (hseta : tsupport eta ⊆ PParabolic.spaceTimeCylinder D a (b-h)) :
    let vh := fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b v (y.1,t)) y.2
    let Gh := fun y : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec fun i => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => g z i) (y.1,t)) y.2
    let W := fun y => min (vh y ^ eps) (k ^ eps)
    let GW := fun y => if vh y < k then (eps * vh y ^ (eps-1)) • Gh y else 0
    ∀ᵐ t ∂volume.restrict (Ioo a (b-h)), ∃ w : PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      (w.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => eta (x,t) * W (x,t)) ∧
      (w.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        eta (x,t) • GW (x,t) + W (x,t) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta (x,t)) := by
  have hAvg := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hb hE hh a (b-h)
  have hRange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b-h),
      1 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b v y ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b v y ≤ M :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue_range hb hE hr hh le_rfl (by linarith only [])
  have hTrunc := energy_truncated_positive_power p hD hb hAvg hRange heps hk
  exact energy_compact_zeroTrace_tests p hD hb hTrunc eta heta hceta hseta

private theorem testSpatialGradient_temporal_mul {n : ℕ}
    {eta : PParabolic.Space n × ℝ → ℝ} {theta : ℝ → ℝ} {y : PParabolic.Space n × ℝ}
    (heta : DifferentiableAt ℝ eta y) (htheta : DifferentiableAt ℝ theta y.2) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z => theta z.2 * eta z) y =
      theta y.2 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta y := by
  have ht := htheta.hasDerivAt.comp_hasFDerivAt y (hasFDerivAt_snd (𝕜 := ℝ) (p := y))
  have hd := ht.mul heta.hasFDerivAt
  apply PiLp.ext
  intro i
  have he := congrArg (fun L : (PParabolic.Space n × ℝ) →L[ℝ] ℝ => L (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) hd.fderiv
  change fderiv ℝ (fun z => theta z.2 * eta z) y (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
    theta y.2 * fderiv ℝ eta y (PParabolic.FunctionSpaces.Internal.basisVec i, 0) + eta y * (deriv theta y.2 * 0) at he
  change fderiv ℝ (fun z => theta z.2 * eta z) y (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
    theta y.2 * fderiv ℝ eta y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
  simpa only [mul_zero, add_zero] using he

private theorem source_compact_truncated_power_test_until {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b h M eps k : ℝ} {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b v g)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v g)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 1 ≤ v y ∧ v y ≤ M)
    (hh : 0 < h) (heps : 0 < eps) (hk : 0 < k)
    (eta : PParabolic.Space n × ℝ → ℝ) (heta : ContDiff ℝ 1 eta) (hceta : HasCompactSupport eta)
    (hseta : tsupport eta ⊆ PParabolic.spaceTimeCylinder D a (b-h))
    (heta0 : ∀ y, 0 ≤ eta y) (s : ℝ) :
    let vh := fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b v (y.1,t)) y.2
    let Gh := fun y : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec fun i => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => g z i) (y.1,t)) y.2
    let W := fun y => min (vh y ^ eps) (k ^ eps)
    let GW := fun y => if vh y < k then (eps * vh y ^ (eps-1)) • Gh y else 0
    let f := fun y => eta y * W y
    let gradf := fun y => eta y • GW y + W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta y
    let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b v)
    let F := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
      (fun y => PParabolic.Equation.pFlux p (g y) i)
    (∫ y in univ ×ˢ Iic s, Q y * f y +
      ∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2 * gradf y i
      ∂(volume.restrict D).prod volume) ≤ 0 := by
  let mu := (volume.restrict D).prod (volume : Measure ℝ)
  let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b v
  let Gh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a b g
  let W := fun y => min (vh y ^ eps) (k ^ eps)
  let GW := fun y => if vh y < k then (eps * vh y ^ (eps-1)) • Gh y else 0
  let f := fun y => eta y * W y
  let gradf := fun y => eta y • GW y + W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta y
  let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b v)
  let F := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun y => PParabolic.Equation.pFlux p (g y) i)
  let r := fun y => Q y * f y + ∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2 * gradf y i
  change (∫ y in univ ×ˢ Iic s, r y ∂mu) ≤ 0
  obtain ⟨_, _, _, _, hQf, hFg, _⟩ :=
    source_compact_truncated_power_test p hD hb H hE hr hh heps hk eta heta hceta hseta heta0
  have hrInt : Integrable r mu := hQf.add (integrable_finsetSum Finset.univ (fun i _ => hFg i))
  let delta : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hdpos (n : ℕ) : 0 < delta n := by dsimp only [delta]; positivity
  have hdlim : Tendsto delta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let theta : ℕ → ℝ → ℝ := fun n t => 1 - PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep s (delta n) t
  have htheta (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (theta n) :=
    contDiff_const.sub (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_contDiff s (delta n))
  have htheta01 (n : ℕ) (t : ℝ) : 0 ≤ theta n t ∧ theta n t ≤ 1 := by
    dsimp only [theta]
    constructor
    · exact sub_nonneg.mpr (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one _ _ _)
    · exact sub_le_self _ (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg _ _ _)
  have hi (j : ℕ) : (∫ y, theta j y.2 * r y ∂mu) ≤ 0 := by
    let etan := fun y : PParabolic.Space n × ℝ => theta j y.2 * eta y
    have hetan : ContDiff ℝ 1 etan :=
      ((htheta j).comp contDiff_snd |>.of_le (by norm_num)).mul heta
    have hcetan : HasCompactSupport etan := hceta.mul_left
    have hsetan : tsupport etan ⊆ PParabolic.spaceTimeCylinder D a (b-h) := tsupport_mul_subset_right.trans hseta
    have hetan0 (y : PParabolic.Space n × ℝ) : 0 ≤ etan y := mul_nonneg (htheta01 j y.2).1 (heta0 y)
    have hineq := (source_compact_truncated_power_test p hD hb H hE hr hh heps hk
      etan hetan hcetan hsetan hetan0).2.2.2.2.2.2
    have hgEq (y : PParabolic.Space n × ℝ) :
        etan y • GW y + W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient etan y = theta j y.2 • gradf y := by
      have hd := testSpatialGradient_temporal_mul (heta.differentiable (by norm_num) y)
        ((htheta j).differentiable (by norm_num) y.2)
      change PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient etan y = theta j y.2 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta y at hd
      rw [hd]
      dsimp only [etan, gradf]
      simp only [smul_add, smul_smul, mul_comm (W y) (theta j y.2)]
    have heq : (fun y => Q y * (etan y * W y) +
        ∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2 *
          (etan y • GW y + W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient etan y) i) =
        fun y => theta j y.2 * r y := by
      funext y
      rw [hgEq]
      dsimp only [r, f, etan]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro i _
        rw [PiLp.smul_apply, smul_eq_mul]
        ring
    change (∫ y, Q y * (etan y * W y) +
      ∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2 *
        (etan y • GW y + W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient etan y) i ∂mu) ≤ 0 at hineq
    rw [heq] at hineq
    exact hineq
  have hlim : Tendsto (fun n => ∫ y, theta n y.2 * r y ∂mu) atTop
      (𝓝 (∫ y, (univ ×ˢ Iic s).indicator r y ∂mu)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => ‖r y‖)
      (fun n => ((htheta n).continuous.comp continuous_snd).aestronglyMeasurable.mul hrInt.1)
      hrInt.norm
    · intro n
      filter_upwards with y
      change ‖theta n y.2 * r y‖ ≤ ‖r y‖
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (htheta01 n y.2).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (htheta01 n y.2).2
    · filter_upwards with y
      have ht := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
        (PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_gStep (c := s) hdpos hdlim y.2)
      by_cases hy : y.2 ≤ s
      · have hmem : y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Iic s := ⟨mem_univ _, hy⟩
        simpa only [Function.comp_apply, Pi.mul_apply, theta, if_neg (not_lt.mpr hy), sub_zero, indicator_of_mem hmem, one_mul]
          using ht.mul_const (r y)
      · have hmem : y ∉ (univ : Set (PParabolic.Space n)) ×ˢ Iic s := fun h => hy h.2
        simpa only [Function.comp_apply, Pi.mul_apply, theta, if_pos (lt_of_not_ge hy), sub_self, indicator_of_notMem hmem, zero_mul]
          using ht.mul_const (r y)
  rw [integral_indicator (MeasurableSet.univ.prod measurableSet_Iic)] at hlim
  exact le_of_tendsto hlim (Eventually.of_forall hi)

private theorem energy_slice_zeroTrace_tests {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a c : ℝ} {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c v g) (q : ℝ → PParabolic.Space n → ℝ)
    (hq : ∀ t ∈ Ioo a c, ContDiff ℝ 1 (q t))
    (hcq : ∀ t ∈ Ioo a c, HasCompactSupport (q t))
    (hsq : ∀ t ∈ Ioo a c, tsupport (q t) ⊆ D) :
    ∀ᵐ t ∂volume.restrict (Ioo a c), ∃ w : PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      (w.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => q t x * v (x,t)) ∧
      (w.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        q t x • g (x,t) + v (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient (q t) x) := by
  obtain ⟨z, _, hzs⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hE) hD hb)
  filter_upwards [hzs, ae_restrict_mem measurableSet_Ioo] with t ht hti
  let pair := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair (z t) (q t) (hq t hti) (hcq t hti)
  let vq : PParabolic.Sobolev p hD := ⟨pair,
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_mem_sobolev (z t) (q t) (hq t hti) (hcq t hti) (hsq t hti)⟩
  have hv : vq.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => q t x * v (x,t) := by
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_value_ae (z t) (q t) (hq t hti) (hcq t hti), ht.1]
      with x hx htx
    change pair.fst x = _ at hx ⊢
    rw [hx, htx]
  have hg : vq.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      q t x • g (x,t) + v (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient (q t) x := by
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_gradient_ae (z t) (q t) (hq t hti) (hcq t hti), ht.1, ht.2]
      with x hx hvx hgx
    change pair.snd x = _ at hx ⊢
    rw [hx, hvx, hgx]
  have hs : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ tsupport (q t) → vq.val.fst x = 0 := by
    filter_upwards [hv] with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]
  obtain ⟨w, hw⟩ := PParabolic.Sobolev.exists_zeroTraceClass_of_compact_ae_support p hD vq
    (hcq t hti).isCompact (hsq t hti) hs
  refine ⟨w, ?_, ?_⟩
  · rw [hw]; exact hv
  · rw [hw]; exact hg

private theorem source_slice_truncated_power_zeroTrace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b d e h M eps k : ℝ} {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v g)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 1 ≤ v y ∧ v y ≤ M)
    (hh : 0 < h) (had : a ≤ d) (hehb : e+h ≤ b) (heps : 0 < eps) (hk : 0 < k)
    (phi : PParabolic.Space n × ℝ → ℝ) (hphi : ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo d e))
    (hsphi : ∀ t ∈ Ioo d e, tsupport (fun x => phi (x,t)) ⊆ D) :
    let vh := fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b v (y.1,t)) y.2
    let Gh := fun y : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec fun i => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => g z i) (y.1,t)) y.2
    ∀ᵐ t ∂volume.restrict (Ioo d e), ∃ w : PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      (w.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        phi (x,t)^p.val * min (vh (x,t)^eps) (k^eps)) ∧
      (w.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        (p.val * phi (x,t)^(p.val-1) * min (vh (x,t)^eps) (k^eps)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (x,t) +
        (if vh (x,t) < k then eps * phi (x,t)^p.val * vh (x,t)^(eps-1) else 0) • Gh (x,t)) := by
  let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b v
  let Gh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a b g
  let W := fun y => min (vh y ^ eps) (k ^ eps)
  let GW := fun y => if vh y < k then (eps * vh y ^ (eps-1)) • Gh y else 0
  have hAvg := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hb hE hh d e
  have hRange := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue_range hb hE hr hh had hehb
  have hTrunc : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D d e W GW :=
    energy_truncated_positive_power p hD hb hAvg hRange heps hk
  let q : ℝ → PParabolic.Space n → ℝ := fun t x => phi (x,t)^p.val
  have hphis (t : ℝ) (ht : t ∈ Ioo d e) : ContDiff ℝ (⊤ : ℕ∞) (fun x => phi (x,t)) := by
    apply hphi.comp_contDiff (contDiff_id.prodMk contDiff_const)
    intro x; exact ⟨mem_univ _, ht⟩
  have hq (t : ℝ) (ht : t ∈ Ioo d e) : ContDiff ℝ 1 (q t) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.contDiff_powerCutoff p (hphis t ht)
  have hcq (t : ℝ) (ht : t ∈ Ioo d e) : HasCompactSupport (q t) := by
    apply PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_powerCutoff p
    exact Metric.isCompact_of_isClosed_isBounded isClosed_closure (hb.subset (hsphi t ht))
  have hsq (t : ℝ) (ht : t ∈ Ioo d e) : tsupport (q t) ⊆ D :=
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.tsupport_powerCutoff_subset p (fun x => phi (x,t))).trans (hsphi t ht)
  have hw := energy_slice_zeroTrace_tests p hD hb hTrunc q hq hcq hsq
  filter_upwards [hw, ae_restrict_mem measurableSet_Ioo] with t ht hti
  obtain ⟨w, hvw, hgw⟩ := ht
  refine ⟨w, hvw, ?_⟩
  filter_upwards [hgw] with x hx
  rw [hx]
  have hdiff : DifferentiableAt ℝ phi (x,t) :=
    (hphi.differentiableOn (by norm_num)).differentiableAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hti⟩)
  have hgrad : PParabolic.FunctionSpaces.smoothSpatialGradient (q t) x =
      (p.val * phi (x,t)^(p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (x,t) := by
    change PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p (fun z => phi (z,t))) x = _
    rw [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.gradient_powerCutoff p (hphis t hti) x, PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice hdiff]
  rw [hgrad]
  change phi (x,t)^p.val • GW (x,t) +
      W (x,t) • ((p.val * phi (x,t)^(p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (x,t)) =
    (p.val * phi (x,t)^(p.val-1) * W (x,t)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (x,t) +
      (if vh (x,t) < k then eps * phi (x,t)^p.val * vh (x,t)^(eps-1) else 0) • Gh (x,t)
  by_cases hbranch : vh (x,t) < k
  · simp only [GW, if_pos hbranch, smul_smul]
    module
  · simp only [GW, if_neg hbranch, smul_zero, zero_smul, zero_add, add_zero, smul_smul]
    module

private theorem forwardSteklovGradient_apply {n : ℕ}
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (h : ℝ) (y : PParabolic.Space n × ℝ)
    (hi : Integrable (fun r => g (y.1,y.2+r)) (volume.restrict (Ioc 0 h))) (i : Fin n) :
    PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient g h y i = PParabolic.Analysis.Internal.movingTimeAverage h (fun t => g (y.1,t) i) y.2 := by
  change h⁻¹ * ((∫ r in Ioc 0 h, g (y.1,y.2+r)) i) =
    h⁻¹ * ∫ r in Ioc 0 h, g (y.1,y.2+r) i
  congr 1
  exact ((PiLp.proj 2 (fun _ : Fin n => ℝ) i : PParabolic.HilbertVec n →L[ℝ] ℝ).integral_comp_comm hi).symm

private theorem extended_coordinate_average_eq_forward {n : ℕ}
    {a b h : ℝ} (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (y : PParabolic.Space n × ℝ)
    (hy : y.2 ∈ Ioo a (b-h))
    (hi : Integrable (fun r => g (y.1,y.2+r)) (volume.restrict (Ioc 0 h))) :
    (PParabolic.HilbertVec.ofVec fun i => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => g z i) (y.1,t)) y.2) =
      PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient g h y := by
  apply PiLp.ext
  intro i
  change PParabolic.Analysis.Internal.movingTimeAverage h
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => g z i) (y.1,t)) y.2 = _
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.movingTimeAverage_sourceTimeExtension_eq _ y hy]
  exact (forwardSteklovGradient_apply g h y hi i).symm

private theorem ae_integrable_interior_forward_windows
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {mu : Measure α} [SFinite mu] {a b : ℝ} {f : α × ℝ → E}
    (hf : Integrable f (mu.prod (volume.restrict (Ioo a b)))) :
    ∀ᵐ x ∂mu, ∀ h t : ℝ, t ∈ Ioo a (b-h) →
      Integrable (fun r => f (x,t+r)) (volume.restrict (Ioc 0 h)) := by
  filter_upwards [hf.prod_right_ae] with x hx
  have hxi : Integrable ((Ioo a b).indicator (fun r => f (x,r))) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hx
  intro h t ht
  have hs := ((measurePreserving_add_left volume t).integrable_comp_of_integrable hxi).integrableOn
    (s := Ioc 0 h)
  apply hs.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have htr : t+r ∈ Ioo a b := ⟨ht.1.trans (lt_add_of_pos_right t hr.1), by linarith only [ht.2, hr.2]⟩
  exact indicator_of_mem htr _

private theorem ae_extended_coordinate_average_eq_forward {n : ℕ}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hg : Integrable g (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ h t : ℝ, t ∈ Ioo a (b-h) →
      (PParabolic.HilbertVec.ofVec fun i => PParabolic.Analysis.Internal.movingTimeAverage h
        (fun r => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => g z i) (x,r)) t) =
        PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient g h (x,t) := by
  filter_upwards [ae_integrable_interior_forward_windows hg] with x hx
  intro h t ht
  exact extended_coordinate_average_eq_forward g (x,t) ht (hx h t ht)

private theorem contDiff_mul_of_supported_factor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsOpen S) {f q : E → ℝ}
    (hf : ContDiffOn ℝ 1 f S) (hq : ContDiff ℝ 1 q) (hsq : tsupport q ⊆ S) :
    ContDiff ℝ 1 (fun y => q y * f y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ S
  · exact hq.contDiffAt.mul (hf.contDiffAt (hS.mem_nhds hy))
  · have hny : y ∉ tsupport q := fun h => hy (hsq h)
    have heq : (fun z => q z * f z) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hny] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq heq

private theorem tsupport_time_factor_subset {n : ℕ} (theta : ℝ → ℝ) :
    tsupport (fun y : PParabolic.Space n × ℝ => theta y.2) ⊆
      (fun y : PParabolic.Space n × ℝ => y.2) ⁻¹' tsupport theta := by
  apply closure_minimal _ (isClosed_closure.preimage continuous_snd)
  intro y hy
  exact subset_tsupport theta hy

private theorem exists_joint_power_cutoff_until {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n)} (hcU : IsCompact (closure U))
    {a c s : ℝ} (hac : a < c) (hs : s ∈ Ioo a c)
    (phi : PParabolic.Space n × ℝ → ℝ)
    (hphi : ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c))
    (hphi0 : ∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ phi y)
    (hsphi : ∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U)
    (hbottom : ∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), phi (x,t) = 0) :
    ∃ eta : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ 1 eta ∧ HasCompactSupport eta ∧
      tsupport eta ⊆ closure U ×ˢ Ioo a c ∧ (∀ y, 0 ≤ eta y) ∧
      (∀ y : PParabolic.Space n × ℝ, y.2 ∈ Ioo a s → eta y = phi y ^ p.val) ∧
      (∀ y : PParabolic.Space n × ℝ, y.2 ∈ Ioo a s → PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta y =
        (p.val * phi y ^ (p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y) := by
  obtain ⟨d, had, hzero⟩ := hbottom
  obtain ⟨l, hal, hl⟩ := exists_between (lt_min hac had)
  have hKsub : Icc l s ⊆ Ioo a c := fun t ht => ⟨hal.trans_le ht.1, ht.2.trans_lt hs.2⟩
  obtain ⟨theta, htheta, hctheta, hstheta, htheta01, htheta1⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff isCompact_Icc isOpen_Ioo hKsub
  let eta : PParabolic.Space n × ℝ → ℝ := fun y => theta y.2 * phi y ^ p.val
  have htime : tsupport (fun y : PParabolic.Space n × ℝ => theta y.2) ⊆
      (univ : Set (PParabolic.Space n)) ×ˢ Ioo a c := by
    intro y hy
    exact ⟨mem_univ _, hstheta (tsupport_time_factor_subset theta hy)⟩
  have heta : ContDiff ℝ 1 eta :=
    contDiff_mul_of_supported_factor (isOpen_univ.prod isOpen_Ioo)
      ((hphi.of_le (by norm_num)).rpow_const_of_le (by simpa only [Nat.cast_one] using p.one_lt.le))
      ((htheta.comp contDiff_snd).of_le (by norm_num)) htime
  have houtside (y : PParabolic.Space n × ℝ) (ht : y.2 ∈ Ioo a c) (hx : y.1 ∉ U) : phi y = 0 := by
    change (fun x => phi (x,y.2)) y.1 = 0
    exact image_eq_zero_of_notMem_tsupport (f := fun x : PParabolic.Space n => phi (x,y.2))
      (fun h => hx (hsphi y.2 ht h))
  have hsupp : Function.support eta ⊆ closure U ×ˢ tsupport theta := by
    intro y hy
    have ht : y.2 ∈ tsupport theta := subset_tsupport theta (left_ne_zero_of_mul hy)
    have hx : y.1 ∈ U := by
      by_contra hx
      have hz := houtside y (hstheta ht) hx
      apply hy
      change theta y.2 * phi y ^ p.val = 0
      rw [hz, Real.zero_rpow p.pos.ne', mul_zero]
    exact ⟨subset_closure hx, ht⟩
  have htsupp : tsupport eta ⊆ closure U ×ˢ tsupport theta :=
    closure_minimal hsupp (isClosed_closure.prod isClosed_closure)
  have hceta : HasCompactSupport eta :=
    (hcU.prod hctheta).of_isClosed_subset isClosed_closure htsupp
  have hseta : tsupport eta ⊆ closure U ×ˢ Ioo a c :=
    htsupp.trans (prod_mono Subset.rfl hstheta)
  have heta0 (y : PParabolic.Space n × ℝ) : 0 ≤ eta y := by
    by_cases ht : y.2 ∈ tsupport theta
    · have hnonneg : 0 ≤ phi y := by
        by_cases hx : y.1 ∈ U
        · exact hphi0 y ⟨hx, hstheta ht⟩
        · rw [houtside y (hstheta ht) hx]
      exact mul_nonneg (htheta01 y.2).1 (Real.rpow_nonneg hnonneg _)
    · change 0 ≤ theta y.2 * phi y ^ p.val
      rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
  have heq (y : PParabolic.Space n × ℝ) (hy : y.2 ∈ Ioo a s) : eta y = phi y ^ p.val := by
    by_cases hly : l ≤ y.2
    · change theta y.2 * phi y ^ p.val = _
      rw [subset_of_mem_nhdsSet htheta1 ⟨hly, hy.2.le⟩, one_mul]
    · have hz : phi y = 0 := by
        by_cases hx : y.1 ∈ U
        · exact hzero y.1 hx y.2 ⟨hy.1, (lt_of_not_ge hly).trans hl⟩
        · exact houtside y ⟨hy.1, hy.2.trans hs.2⟩ hx
      change theta y.2 * phi y ^ p.val = _
      rw [hz, Real.zero_rpow p.pos.ne', mul_zero]
  refine ⟨eta, heta, hceta, hseta, heta0, heq, ?_⟩
  intro y hy
  have hEq : eta =ᶠ[𝓝 y] (fun z => phi z ^ p.val) := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ y.1, hy⟩] with z hz
    exact heq z hz.2
  have hdiff : DifferentiableAt ℝ phi y :=
    (hphi.differentiableOn (by norm_num)).differentiableAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hy.1, hy.2.trans hs.2⟩)
  have hp := hdiff.hasFDerivAt.rpow_const (p := p.val) (Or.inr p.one_lt.le)
  apply PiLp.ext
  intro i
  change fderiv ℝ eta y (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
    (p.val * phi y ^ (p.val-1)) * fderiv ℝ phi y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
  rw [hEq.fderiv_eq, hp.fderiv]
  rfl

private theorem source_raw_truncated_power_zeroTrace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b d e h M eps k : ℝ} {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v g)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 1 ≤ v y ∧ v y ≤ M)
    (hh : 0 < h) (had : a ≤ d) (hehb : e+h ≤ b) (heps : 0 < eps) (hk : 0 < k)
    (phi : PParabolic.Space n × ℝ → ℝ) (hphi : ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo d e))
    (hsphi : ∀ t ∈ Ioo d e, tsupport (fun x => phi (x,t)) ⊆ D) :
    ∀ᵐ t ∂volume.restrict (Ioo d e), ∃ w : PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      (w.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTest p v phi eps h k (x,t)) ∧
      (w.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTestGradient p v g phi eps h k (x,t)) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a b))))
  have hcoord := ae_extended_coordinate_average_eq_forward (hE.gradient_memLp.integrable p.q_one_lt.le)
  have hw := source_slice_truncated_power_zeroTrace p hD hb hE hr hh had hehb heps hk phi hphi hsphi
  filter_upwards [hw, ae_restrict_mem measurableSet_Ioo] with t ht hti
  have hwindow : t ∈ Ioo a (b-h) := ⟨had.trans_lt hti.1, by linarith only [hti.2, hehb]⟩
  have hscalar (x : PParabolic.Space n) : PParabolic.Analysis.Internal.movingTimeAverage h
      (fun r => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b v (x,r)) t = PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (x,t) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.movingTimeAverage_sourceTimeExtension_eq v (x,t) hwindow
  obtain ⟨w, hv, hg⟩ := ht
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [hv] with x hx
    change w.val.fst x = phi (x,t)^p.val * min (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (x,t)^eps) (k^eps)
    rw [hx, hscalar]
  · filter_upwards [hg, hcoord] with x hx hcx
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTestGradient]
    rw [hx]
    simp only [hscalar, hcx h t hwindow]

private theorem local_source_raw_truncated_power_zeroTrace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {b T : ℝ} {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U)) (hUD : closure U ⊆ D)
    {a c M eps : ℝ} (hba : b < a) (hac : a < c) (hcT : c < T)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 1 ≤ v y ∧ v y ≤ M)
    (heps : 0 < eps) (phi : PParabolic.Space n × ℝ → ℝ)
    (hphi : ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c))
    (hsphi : ∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U)
    (h : ℝ) (hh : 0 < h) (hhT : h < T-c) (k : ℝ) (hk : 0 < k) :
    ∀ᵐ t ∂volume.restrict (Ioo a c), ∃ w : PParabolic.FunctionSpaces.ZeroTraceClass p hU,
      (w.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTest p v phi eps h k (x,t)) ∧
      (w.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTestGradient p v g phi eps h k (x,t)) := by
  obtain ⟨a0, hba0, ha0a⟩ := exists_between hba
  obtain ⟨c0, hc0low, hc0T⟩ := exists_between
    (max_lt (show c+h < T by linarith only [hhT]) hcT)
  have hchc0 : c+h < c0 := (le_max_left (c+h) c).trans_lt hc0low
  have ha0c0 : a0 < c0 := by linarith only [ha0a, hac, hh, hchc0]
  have hE := H.localEnergy U hU hcU hUD a0 c0 hba0 ha0c0 hc0T
  have hrU : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a0 c0, 1 ≤ v y ∧ v y ≤ M :=
    ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
      (fun _ ht => ⟨hba0.trans ht.1, ht.2.trans hc0T⟩)) hr
  exact source_raw_truncated_power_zeroTrace p hU (hcU.isBounded.subset subset_closure)
    hE hrU hh ha0a.le hchc0.le heps hk phi hphi hsphi

private theorem ae_fiber_deriv_forwardSteklovValue {n : ℕ}
    {D : Set (PParabolic.Space n)} {a b h : ℝ} {v : PParabolic.Space n × ℝ → ℝ}
    (hv : Integrable v (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) (hh : 0 < h) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ᵐ t ∂volume.restrict (Ioo a (b-h)),
      deriv (fun r => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (x,r)) t = h⁻¹ * (v (x,t+h) - v (x,t)) := by
  have hvi : Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b v)
      ((PParabolic.FunctionSpaces.spatialMeasure D).prod volume) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp v
      (memLp_one_iff_integrable.mpr hv))
  filter_upwards [hvi.prod_right_ae] with x hx
  have hd := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ae_hasDerivAt_movingTimeAverage hx.locallyIntegrable hh
  filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Ioo] with t ht hwindow
  have heq : (fun r => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (x,r)) =ᶠ[𝓝 t]
      PParabolic.Analysis.Internal.movingTimeAverage h (fun r => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b v (x,r)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hwindow] with r hr
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.movingTimeAverage_sourceTimeExtension_eq v (x,r) hr).symm
  calc
    _ = PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h
        (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b v) (x,t) :=
      (ht.congr_of_eventuallyEq heq).deriv
    _ = _ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient_sourceTimeExtension_eq v hh.le (x,t) hwindow


/-- Restricting the surrounding spatial buffer recovers the original cylinder. -/
private theorem cylinderMeasure_buffer_restrict {n : ℕ} {U V : Set (PParabolic.Space n)}
    (hUV : U ⊆ V) (a s : ℝ) :
    ((volume.restrict V).prod (volume : Measure ℝ)).restrict (U ×ˢ Ioo a s) =
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s := by
  rw [← Measure.prod_restrict, Measure.restrict_restrict_of_subset hUV]
  rfl

/-- The terminal time slice is null, so a residual vanishing outside the original
open cylinder transports from the buffer's closed time interval ending there. -/
private theorem integral_until_eq_cylinder {n : ℕ} {U V : Set (PParabolic.Space n)}
    (hUV : U ⊆ V) {a s : ℝ} (f : PParabolic.Space n × ℝ → ℝ)
    (hz : ∀ y : PParabolic.Space n × ℝ, y.2 < s → y ∉ U ×ˢ Ioo a s → f y = 0) :
    (∫ y in univ ×ˢ Iic s, f y ∂(volume.restrict V).prod volume) =
      ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s := by
  let mu := (volume.restrict V).prod (volume : Measure ℝ)
  have hsub : U ×ˢ Ioo a s ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Iic s :=
    fun y hy => ⟨mem_univ _, hy.2.2.le⟩
  have hne : ∀ᵐ y ∂mu, y.2 ≠ s := Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ t ∂(volume : Measure ℝ), t ≠ s from by
    apply ae_iff.mpr
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using measure_singleton s)
  have heq : (∫ y in U ×ˢ Ioo a s, f y ∂mu.restrict (univ ×ˢ Iic s)) =
      ∫ y, f y ∂mu.restrict (univ ×ˢ Iic s) := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Iic)]
      with y hys hy hnot
    exact hz y (lt_of_le_of_ne hy.2 hys) hnot
  rw [Measure.restrict_restrict_of_subset hsub, cylinderMeasure_buffer_restrict hUV] at heq
  exact heq.symm

/-- Both physical terms of the capped test have the required literal form. -/
private theorem truncated_power_gradient_of_cutoff_eq {n : ℕ} (p : PParabolic.Exponent)
    (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (phi eta : PParabolic.Space n × ℝ → ℝ) (eps h k : ℝ) (y : PParabolic.Space n × ℝ)
    (he : eta y = phi y ^ p.val)
    (hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta y =
      (p.val * phi y ^ (p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y) :
    eta y • (if PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y < k then
      (eps * PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y ^ (eps-1)) • PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient g h y else 0) +
      min (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y ^ eps) (k ^ eps) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta y =
      PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTestGradient p v g phi eps h k y := by
  rw [he, hg]
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTestGradient]
  split_ifs <;> module

/-- The constructed cutoff and its physical spatial gradient vanish before the
bottom time and outside the original spatial support, before the terminal time. -/
private theorem power_cutoff_zero_off_cylinder {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n)} {a c s : ℝ} (hs : s < c)
    (phi eta : PParabolic.Space n × ℝ → ℝ)
    (hseta : tsupport eta ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo a c)
    (hsphi : ∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U)
    (he : ∀ y : PParabolic.Space n × ℝ, y.2 ∈ Ioo a s → eta y = phi y ^ p.val)
    (hg : ∀ y : PParabolic.Space n × ℝ, y.2 ∈ Ioo a s → PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta y =
      (p.val * phi y ^ (p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y)
    (y : PParabolic.Space n × ℝ) (hys : y.2 < s) (hy : y ∉ U ×ˢ Ioo a s) :
    eta y = 0 ∧ PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta y = 0 := by
  by_cases ht : a < y.2
  · have htime : y.2 ∈ Ioo a s := ⟨ht, hys⟩
    have hx : y.1 ∉ U := fun hx => hy ⟨hx, htime⟩
    have hpz : phi y = 0 := image_eq_zero_of_notMem_tsupport
      (f := fun x : PParabolic.Space n => phi (x,y.2))
      (fun h => hx (hsphi y.2 ⟨ht, hys.trans hs⟩ h))
    rw [he y htime, hg y htime, hpz, Real.zero_rpow p.pos.ne',
      Real.zero_rpow (sub_pos.mpr p.one_lt).ne', mul_zero, zero_smul]
    exact ⟨rfl, rfl⟩
  · have hnot : y ∉ tsupport eta := fun h => ht (hseta h).2.1
    exact ⟨image_eq_zero_of_notMem_tsupport hnot,
      image_eq_zero_of_notMem_tsupport (fun h => hnot (PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_testSpatialGradient_subset eta h))⟩


/-- Original buffered weak data produce the literal capped testing inequality
with the actual forward difference quotient and separately integrable pairings. -/
private theorem buffered_source_raw_truncated_power_test {n : ℕ} (p : PParabolic.Exponent)
    {D U : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D) (hUD : U ⊆ D)
    {A B a c s h M eps k : ℝ} {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D A B v g)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D A B v g)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D A B, 1 ≤ v y ∧ v y ≤ M)
    (hAa : A ≤ a) (hchB : c+h ≤ B) (hs : s ∈ Ioo a c)
    (hh : 0 < h) (heps : 0 < eps) (hk : 0 < k)
    (phi eta : PParabolic.Space n × ℝ → ℝ) (heta : ContDiff ℝ 1 eta) (hceta : HasCompactSupport eta)
    (hseta : tsupport eta ⊆ PParabolic.spaceTimeCylinder D a c) (heta0 : ∀ y, 0 ≤ eta y)
    (hsphi : ∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U)
    (he : ∀ y : PParabolic.Space n × ℝ, y.2 ∈ Ioo a s → eta y = phi y ^ p.val)
    (hg : ∀ y : PParabolic.Space n × ℝ, y.2 ∈ Ioo a s → PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta y =
      (p.val * phi y ^ (p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y) :
    let mu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s
    let f := PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTest p v phi eps h k
    let gradf := PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTestGradient p v g phi eps h k
    let Q := fun y : PParabolic.Space n × ℝ => h⁻¹ * (v (y.1,y.2+h) - v y)
    let F := PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun y => PParabolic.Equation.pFlux p (g y)) h
    (∀ᵐ y ∂mu, 0 ≤ f y) ∧ MemLp f p.q mu ∧ MemLp gradf p.q mu ∧
    Integrable (fun y => Q y * f y) mu ∧
    Integrable (fun y => inner ℝ (F y) (gradf y)) mu ∧
    (∫ y, Q y * f y + inner ℝ (F y) (gradf y) ∂mu) ≤ 0 := by
  let mu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s
  let nu := (volume.restrict D).prod (volume : Measure ℝ)
  let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h A B v
  let Gh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h A B g
  let W := fun y => min (vh y ^ eps) (k ^ eps)
  let Z := fun y => if vh y < k then (eps * vh y ^ (eps-1)) • Gh y else 0
  let f := fun y => eta y * W y
  let gradf := fun y => eta y • Z y + W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta y
  let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension A B v)
  let F := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension A B
    (fun y => PParabolic.Equation.pFlux p (g y) i)
  let r := fun y => Q y*f y+∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2*gradf y i
  have hseta' : tsupport eta ⊆ PParabolic.spaceTimeCylinder D A (B-h) := fun y hy =>
    ⟨(hseta hy).1, hAa.trans_lt (hseta hy).2.1, by linarith only [(hseta hy).2.2, hchB]⟩
  obtain ⟨_, hgrad, _, hf0, htime, hflux, _⟩ := source_compact_truncated_power_test
    p hD hb H hE hr hh heps hk eta heta hceta hseta' heta0
  have hsign : (∫ y in univ ×ˢ Iic s, r y ∂nu) ≤ 0 :=
    source_compact_truncated_power_test_until p hD hb H hE hr hh heps hk
      eta heta hceta hseta' heta0 s
  have htransport : (∫ y in univ ×ˢ Iic s, r y ∂nu) = ∫ y, r y ∂mu := by
    apply integral_until_eq_cylinder hUD
    intro y hys hyn
    obtain ⟨hz, hgz⟩ := power_cutoff_zero_off_cylinder p hs.2 phi eta
      (hseta.trans (prod_mono (subset_univ D) Subset.rfl)) hsphi he hg y hys hyn
    simp only [r, f, gradf, hz, hgz, zero_mul, zero_smul, smul_zero, add_zero,
      PiLp.zero_apply, mul_zero, Finset.sum_const_zero]
  have hmu_le : mu ≤ (volume : Measure (PParabolic.Space n × ℝ)) := by
    change PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s ≤ volume
    rw [show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s = volume.restrict (U ×ˢ Ioo a s) from
      Measure.prod_restrict U (Ioo a s)]
    exact Measure.restrict_le_self
  have hmu_nu : mu ≤ nu := by
    rw [show mu = nu.restrict (U ×ˢ Ioo a s) from (cylinderMeasure_buffer_restrict hUD a s).symm]
    exact Measure.restrict_le_self
  have hwindow (y : PParabolic.Space n × ℝ) (hy : y.2 ∈ Ioo a s) : y.2 ∈ Ioo A (B-h) :=
    ⟨hAa.trans_lt hy.1, by linarith only [hy.2, hs.2, hchB]⟩
  have hvEq (y : PParabolic.Space n × ℝ) (hy : y.2 ∈ Ioo a s) : vh y = PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.movingTimeAverage_sourceTimeExtension_eq v y (hwindow y hy)
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo A B)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D A B) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo A B))))
  have hcoord := ae_extended_coordinate_average_eq_forward (hE.gradient_memLp.integrable p.q_one_lt.le)
  have hcoordF := ae_extended_coordinate_average_eq_forward
    ((PParabolic.Equation.Internal.memLp_pFlux p hE.gradient_memLp).integrable p.dual.q_one_lt.le)
  have hcoU := ae_mono (Measure.restrict_mono hUD le_rfl) hcoord
  have hcoFU := ae_mono (Measure.restrict_mono hUD le_rfl) hcoordF
  have hgEq : gradf =ᵐ[mu] PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTestGradient p v g phi eps h k := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hcoU,
      ae_restrict_mem (μ := volume) (show MeasurableSet (Ioo a s) from measurableSet_Ioo) |>
        Measure.quasiMeasurePreserving_snd.ae] with y hy ht
    have hv := hvEq y ht
    have hgv : Gh y = PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient g h y := hy h y.2 (hwindow y ht)
    change eta y • (if vh y < k then (eps*vh y^(eps-1)) • Gh y else 0) +
      min (vh y^eps) (k^eps) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta y = _
    simp only [hv, hgv]
    exact truncated_power_gradient_of_cutoff_eq p v g phi eta eps h k y (he y ht) (hg y ht)
  have hfEq : f =ᵐ[mu] PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTest p v phi eps h k := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with y ht
    change eta y * min (vh y^eps) (k^eps) = phi y^p.val * min (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^eps) (k^eps)
    rw [he y ht, hvEq y ht]
  have hQEq : Q =ᵐ[mu] (fun y => h⁻¹ * (v (y.1,y.2+h) - v y)) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with y ht
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient_sourceTimeExtension_eq v hh.le y (hwindow y ht)
  have hFEq : (fun y => ∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2*gradf y i) =ᵐ[mu]
      (fun y => inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun z => PParabolic.Equation.pFlux p (g z)) h y)
        (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTestGradient p v g phi eps h k y)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hcoFU, hgEq,
      Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with y hy hgy ht
    have hfv := hy h y.2 (hwindow y ht)
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    apply Finset.sum_congr rfl
    intro i _
    have hci := congrArg (fun z : PParabolic.HilbertVec n => z i) hfv
    change PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2 =
      PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun z => PParabolic.Equation.pFlux p (g z)) h y i at hci
    rw [hci, hgy]
    exact mul_comm _ _
  have hQfEq : (fun y => Q y*f y) =ᵐ[mu]
      (fun y => h⁻¹ * (v (y.1,y.2+h)-v y) * PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTest p v phi eps h k y) := by
    filter_upwards [hQEq, hfEq] with y hy hf
    rw [hy, hf]
  have hAvg := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hb hE hh A (B-h)
  have hRange := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue_range hb hE hr hh
    (show A ≤ A from le_rfl) (show B-h+h ≤ B by linarith only [])
  have hTrunc := energy_truncated_positive_power p hD hb hAvg hRange heps hk
  have htimeSub : Ioo a s ⊆ Ioo A (B-h) := fun t ht => hwindow (0,t) ht
  have hWlocal : MemLp W p.q mu :=
    hTrunc.value_memLp.mono_measure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hUD htimeSub)
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure U) := isFiniteMeasure_restrict.mpr (hb.subset hUD).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a s)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure mu := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure U).prod (volume.restrict (Ioo a s))))
  have hflocal : MemLp f p.q mu :=
    (heta.continuous.memLp_of_hasCompactSupport hceta : MemLp eta ∞ mu).fun_mul hWlocal
  change (∀ᵐ y ∂mu, 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTest p v phi eps h k y) ∧ _
  refine ⟨?_, hflocal.ae_eq hfEq, (hgrad.mono_measure hmu_le).ae_eq hgEq,
    (htime.mono_measure hmu_nu).congr hQfEq,
    ((integrable_finsetSum Finset.univ fun i _ => hflux i).mono_measure hmu_nu).congr hFEq, ?_⟩
  · filter_upwards [ae_mono hmu_le hf0, hfEq] with y hy hfy
    rw [← hfy]
    exact hy
  · have hrEq : r =ᵐ[mu] (fun y =>
        h⁻¹*(v (y.1,y.2+h)-v y)*PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTest p v phi eps h k y +
        inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun z => PParabolic.Equation.pFlux p (g z)) h y)
          (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTestGradient p v g phi eps h k y)) := by
      filter_upwards [hQfEq, hFEq] with y hq hf
      exact congrArg₂ (· + ·) hq hf
    rw [htransport, integral_congr_ae hrEq] at hsign
    exact hsign


/-- All buffered compact tests and nonlinear memberships are produced from the
original local weak subsolution and its actual bounded representative. -/
private theorem local_source_raw_truncated_power_test_difference {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {b T : ℝ}
    {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U)) (hUD : closure U ⊆ D)
    {a c M eps : ℝ} (hba : b < a) (hac : a < c) (hcT : c < T)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 1 ≤ v y ∧ v y ≤ M)
    (heps : 0 < eps) (phi : PParabolic.Space n × ℝ → ℝ)
    (hphi : ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c))
    (hphi0 : ∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ phi y)
    (hsphi : ∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U)
    (hbottom : ∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), phi (x,t) = 0)
    (s : ℝ) (hs : s ∈ Ioo a c) (h : ℝ) (hh : 0 < h) (hhT : h < T-c)
    (k : ℝ) (hk : 0 < k) :
    let mu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s
    let f := PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTest p v phi eps h k
    let gradf := PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTestGradient p v g phi eps h k
    let Q := fun y : PParabolic.Space n × ℝ => h⁻¹ * (v (y.1,y.2+h) - v y)
    let F := PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun y => PParabolic.Equation.pFlux p (g y)) h
    (∀ᵐ t ∂volume.restrict (Ioo a s), ∃ w : PParabolic.FunctionSpaces.ZeroTraceClass p hU,
      (w.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => f (x,t)) ∧
      (w.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => gradf (x,t))) ∧
    (∀ᵐ y ∂mu, 0 ≤ f y) ∧ MemLp f p.q mu ∧ MemLp gradf p.q mu ∧
    Integrable (fun y => Q y*f y) mu ∧
    Integrable (fun y => inner ℝ (F y) (gradf y)) mu ∧
    (∫ y, Q y*f y+inner ℝ (F y) (gradf y) ∂mu) ≤ 0 := by
  obtain ⟨V, hV, hUV, hVD, hcV⟩ := exists_open_between_and_isCompact_closure hcU hD hUD
  obtain ⟨a0, hba0, ha0a⟩ := exists_between hba
  obtain ⟨c0, hc0low, hc0T⟩ := exists_between
    (max_lt (show c+h < T by linarith only [hhT]) hcT)
  have hchc0 : c+h < c0 := (le_max_left (c+h) c).trans_lt hc0low
  have ha0c0 : a0 < c0 := by linarith only [ha0a, hac, hh, hchc0]
  have hE := H.localEnergy V hV hcV hVD a0 c0 hba0 ha0c0 hc0T
  have hrV : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V a0 c0, 1 ≤ v y ∧ v y ≤ M :=
    ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hVD)
      (fun _ ht => ⟨hba0.trans ht.1, ht.2.trans hc0T⟩)) hr
  obtain ⟨eta, heta, hceta, hseta, heta0, he, hg⟩ :=
    exists_joint_power_cutoff_until p hcU hac hs phi hphi hphi0 hsphi hbottom
  have hsetaV : tsupport eta ⊆ PParabolic.spaceTimeCylinder V a c :=
    hseta.trans (prod_mono hUV Subset.rfl)
  have htest := buffered_source_raw_truncated_power_test p hV
    (hcV.isBounded.subset subset_closure) (subset_closure.trans hUV)
    ((PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.restrict (h := H) (subset_closure.trans hVD) hba0.le hc0T.le)) hE hrV ha0a.le hchc0.le hs
    hh heps hk phi eta heta hceta hsetaV heta0 hsphi he hg
  have hzero := local_source_raw_truncated_power_zeroTrace p H U hU hcU hUD hba hac hcT
    hr heps phi hphi hsphi h hh hhT k hk
  have hzlocal := ae_mono
    (Measure.restrict_mono (Ioo_subset_Ioo_right hs.2.le) le_rfl) hzero
  exact ⟨hzlocal, htest⟩


/-- A continuous real profile has a derivative precisely when its rational
increments satisfy the countable little-o criterion. -/
private theorem hasDerivAt_iff_rational_remainder {f : ℝ → ℝ} (hf : Continuous f) (q t : ℝ) :
    HasDerivAt f q t ↔ ∀ e : ℚ, 0 < (e : ℝ) → ∃ d : ℚ, 0 < (d : ℝ) ∧
      ∀ r : ℚ, ‖(r : ℝ)‖ < (d : ℝ) →
        ‖f (t+r)-f t-(r : ℝ)*q‖ ≤ (e : ℝ)*‖(r : ℝ)‖ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  constructor
  · intro hd e he
    obtain ⟨delta, hdelta, hbound⟩ := Metric.eventually_nhds_iff.mp (hd.bound he)
    obtain ⟨d, hd0, hdd⟩ := exists_rat_btwn hdelta
    refine ⟨d, hd0, fun r hr => ?_⟩
    exact hbound (by simpa only [dist_zero_right] using hr.trans hdd)
  · intro hd
    apply Asymptotics.IsLittleO.of_bound
    intro epsilon hepsilon
    obtain ⟨e, he0, heeps⟩ := exists_rat_btwn hepsilon
    obtain ⟨d, hd0, hbound⟩ := hd e he0
    have hreal (r : ℝ) (hr : ‖r‖ < (d : ℝ)) :
        ‖f (t+r)-f t-r*q‖ ≤ (e : ℝ)*‖r‖ := by
      by_contra hn
      have hcont : Continuous (fun r : ℝ => ‖f (t+r)-f t-r*q‖) :=
        (((hf.comp (continuous_const.add continuous_id)).sub continuous_const).sub
          (continuous_id.mul continuous_const)).norm
      have hopen : IsOpen {r : ℝ | ‖r‖ < (d : ℝ) ∧
          (e : ℝ)*‖r‖ < ‖f (t+r)-f t-r*q‖} :=
        (isOpen_lt continuous_norm continuous_const).inter
          (isOpen_lt (continuous_const.mul continuous_norm) hcont)
      obtain ⟨r, hrsmall, hrlarge⟩ :=
        Rat.denseRange_cast.exists_mem_open hopen ⟨r, hr, lt_of_not_ge hn⟩
      exact (not_lt_of_ge (hbound r hrsmall)) hrlarge
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd0] with r hr
    have hr' : ‖r‖ < (d : ℝ) := by simpa only [Metric.mem_ball, dist_zero_right] using hr
    exact (hreal r hr').trans (mul_le_mul_of_nonneg_right heeps.le (norm_nonneg r))

/-- A null-measurable product predicate with almost-everywhere true sections is
true on the product. The measurable replacement justifies the Fubini upgrade. -/
private theorem ae_prod_of_ae_ae_nullMeasurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {mu : Measure α} {nu : Measure β}
    [SFinite nu] {P : α × β → Prop} (hm : NullMeasurableSet {y | P y} (mu.prod nu))
    (hP : ∀ᵐ x ∂mu, ∀ᵐ t ∂nu, P (x,t)) : ∀ᵐ y ∂mu.prod nu, P y := by
  obtain ⟨S, _, hS, hSP⟩ := hm.exists_measurable_superset_ae_eq
  have hSP' := Measure.ae_ae_of_ae_prod hSP
  have hSae : ∀ᵐ x ∂mu, ∀ᵐ t ∂nu, (x,t) ∈ S := by
    filter_upwards [hP, hSP'] with x hx heq
    filter_upwards [hx, heq] with t ht hteq
    exact hteq.mpr ht
  have hprod := (Measure.ae_prod_iff_ae_ae hS).mpr hSae
  filter_upwards [hprod, hSP] with y hy hyeq
  exact hyeq.mp hy


/-- Joint measurability and almost-everywhere continuous fibers justify the
product-AE upgrade of a fiberwise derivative identity. -/
private theorem ae_prod_deriv_of_ae_fiber_hasDerivAt {α : Type*} [MeasurableSpace α]
    {mu : Measure α} [SFinite mu] {f Q : α × ℝ → ℝ}
    (hf : AEStronglyMeasurable f (mu.prod volume))
    (hQ : AEStronglyMeasurable Q (mu.prod volume))
    (hc : ∀ᵐ x ∂mu, Continuous (fun t => f (x,t)))
    (hd : ∀ᵐ x ∂mu, ∀ᵐ t ∂volume, HasDerivAt (fun r => f (x,r)) (Q (x,t)) t) :
    ∀ᵐ y ∂mu.prod volume, deriv (fun r => f (y.1,r)) y.2 = Q y := by
  let P := fun y : α × ℝ => ∀ e : ℚ, 0 < (e : ℝ) → ∃ d : ℚ, 0 < (d : ℝ) ∧
    ∀ r : ℚ, ‖(r : ℝ)‖ < (d : ℝ) →
      ‖f (y.1,y.2+r)-f y-(r : ℝ)*Q y‖ ≤ (e : ℝ)*‖(r : ℝ)‖
  have hm : NullMeasurableSet {y | P y} (mu.prod volume) := by
    dsimp only [P]
    simp only [ofPred_forall, ofPred_exists, ofPred_and]
    apply MeasurableSet.iInter
    intro e
    apply MeasurableSet.iInter
    intro _
    apply MeasurableSet.iUnion
    intro d
    apply MeasurableSet.inter
    · exact MeasurableSet.const _
    · apply MeasurableSet.iInter
      intro r
      apply MeasurableSet.iInter
      intro _
      have hshift := hf.comp_measurePreserving
        (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving mu (r : ℝ))
      exact nullMeasurableSet_le ((hshift.sub hf).sub (hQ.const_mul (r : ℝ))).norm.aemeasurable
        aemeasurable_const
  have hpae : ∀ᵐ x ∂mu, ∀ᵐ t ∂volume, P (x,t) := by
    filter_upwards [hc, hd] with x hcx hdx
    filter_upwards [hdx] with t hdt
    exact (hasDerivAt_iff_rational_remainder hcx (Q (x,t)) t).mp hdt
  filter_upwards [ae_prod_of_ae_ae_nullMeasurable hm hpae,
    Measure.quasiMeasurePreserving_fst.ae hc] with y hy hcy
  exact ((hasDerivAt_iff_rational_remainder hcy (Q y) y.2).mpr hy).deriv


/-- The actual raw forward average has the original finite-difference derivative
on the joint interior cylinder, with the product measurability step supplied. -/
private theorem ae_deriv_forwardSteklovValue {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D)
    {a b h : ℝ} {v : PParabolic.Space n × ℝ → ℝ}
    (hv : MemLp v p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) (hh : 0 < h) :
    ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b-h),
      deriv (fun r => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,r)) y.2 =
        h⁻¹ * (v (y.1,y.2+h)-v y) := by
  let mu := PParabolic.FunctionSpaces.spatialMeasure D
  let v0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b v
  let w := fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h (fun r => v0 (y.1,r)) y.2
  let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v0
  have hv0 : MemLp v0 p.q (mu.prod volume) := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp v hv
  have hw : AEStronglyMeasurable w (mu.prod volume) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage mu p hv0 hh).aestronglyMeasurable
  have hQ : AEStronglyMeasurable Q (mu.prod volume) :=
    ((hv0.aestronglyMeasurable.comp_measurePreserving
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving mu h)).sub
        hv0.aestronglyMeasurable).const_mul h⁻¹
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a b))))
  have hvi : Integrable v0 (mu.prod volume) := memLp_one_iff_integrable.mp
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp v (memLp_one_iff_integrable.mpr
      (hv.integrable p.q_one_lt.le)))
  have hc : ∀ᵐ x ∂mu, Continuous (fun t => w (x,t)) := by
    filter_upwards [hvi.prod_right_ae] with x hx
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.continuous_movingTimeAverage hx.locallyIntegrable hh
  have hd : ∀ᵐ x ∂mu, ∀ᵐ t ∂volume, HasDerivAt (fun r => w (x,r)) (Q (x,t)) t := by
    filter_upwards [hvi.prod_right_ae] with x hx
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ae_hasDerivAt_movingTimeAverage hx.locallyIntegrable hh
  have hprod := ae_prod_deriv_of_ae_fiber_hasDerivAt hw hQ hc hd
  have hlocal : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b-h),
      deriv (fun r => w (y.1,r)) y.2 = Q y :=
    ae_mono (Measure.prod_mono le_rfl Measure.restrict_le_self) hprod
  filter_upwards [hlocal, Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with y hy ht
  have heq : (fun r => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,r)) =ᶠ[𝓝 y.2] (fun r => w (y.1,r)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.movingTimeAverage_sourceTimeExtension_eq v (y.1,r) hr).symm
  rw [heq.deriv_eq, hy]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient_sourceTimeExtension_eq v hh.le y ht

/-- The original local weak data produce the joint derivative identity on every
admissible interior forward-averaging slab. -/
private theorem local_source_ae_deriv_forwardSteklovValue {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {b T : ℝ} {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U)) (hUD : closure U ⊆ D)
    {a c h : ℝ} (hba : b < a) (hac : a < c) (hcT : c < T) (hh : 0 < h) (hhT : h < T-c) :
    ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c,
      deriv (fun r => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,r)) y.2 =
        h⁻¹ * (v (y.1,y.2+h)-v y) := by
  obtain ⟨a0, hba0, ha0a⟩ := exists_between hba
  obtain ⟨c0, hc0low, hc0T⟩ := exists_between
    (max_lt (show c+h < T by linarith only [hhT]) hcT)
  have hchc0 : c+h < c0 := (le_max_left (c+h) c).trans_lt hc0low
  have ha0c0 : a0 < c0 := by linarith only [ha0a, hac, hh, hchc0]
  have hE := H.localEnergy U hU hcU hUD a0 c0 hba0 ha0c0 hc0T
  have hd := ae_deriv_forwardSteklovValue p (hcU.isBounded.subset subset_closure) hE.value_memLp hh
  exact ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono Subset.rfl
    (fun _ ht => ⟨ha0a.trans ht.1, by linarith only [ht.2, hchc0]⟩)) hd


/-- The original weak subsolution produces the exact truncated testing assertion,
including its actual time derivative, both pairings and zero-trace witnesses. -/
private theorem local_source_raw_truncated_power_test {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {b T : ℝ}
    {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U)) (hUD : closure U ⊆ D)
    {a c M eps : ℝ} (hba : b < a) (hac : a < c) (hcT : c < T)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 1 ≤ v y ∧ v y ≤ M)
    (heps : 0 < eps) (phi : PParabolic.Space n × ℝ → ℝ)
    (hphi : ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c))
    (hphi0 : ∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ phi y)
    (hsphi : ∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U)
    (hbottom : ∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), phi (x,t) = 0)
    (s : ℝ) (hs : s ∈ Ioo a c) (h : ℝ) (hh : 0 < h) (hhT : h < T-c)
    (k : ℝ) (hk : 0 < k) :
    let mu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s
    let f := PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTest p v phi eps h k
    let gradf := PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTestGradient p v g phi eps h k
    let Q := fun y : PParabolic.Space n × ℝ => deriv (fun t => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,t)) y.2
    let F := PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun y => PParabolic.Equation.pFlux p (g y)) h
    (∀ᵐ t ∂volume.restrict (Ioo a s), ∃ w : PParabolic.FunctionSpaces.ZeroTraceClass p hU,
      (w.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => f (x,t)) ∧
      (w.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => gradf (x,t))) ∧
    (∀ᵐ y ∂mu, 0 ≤ f y) ∧ MemLp f p.q mu ∧ MemLp gradf p.q mu ∧
    Integrable (fun y => Q y*f y) mu ∧
    Integrable (fun y => inner ℝ (F y) (gradf y)) mu ∧
    (∫ y, Q y*f y+inner ℝ (F y) (gradf y) ∂mu) ≤ 0 := by
  obtain ⟨hz, hnonneg, hf, hg, ht, hflux, hsign⟩ :=
    local_source_raw_truncated_power_test_difference p hD H U hU hcU hUD hba hac hcT hr heps
      phi hphi hphi0 hsphi hbottom s hs h hh hhT k hk
  have hd := local_source_ae_deriv_forwardSteklovValue p H U hU hcU hUD hba hac hcT hh hhT
  have hdl := ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono Subset.rfl (Ioo_subset_Ioo_right hs.2.le)) hd
  have htimeEq : (fun y => h⁻¹ * (v (y.1,y.2+h)-v y)*PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTest p v phi eps h k y) =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s] (fun y => deriv (fun t => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,t)) y.2 *
        PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTest p v phi eps h k y) := by
    filter_upwards [hdl] with y hy
    rw [hy]
  refine ⟨hz, hnonneg, hf, hg, ht.congr htimeEq, hflux, ?_⟩
  have hsumEq := htimeEq.add (EventuallyEq.rfl (f := fun y =>
    inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun z => PParabolic.Equation.pFlux p (g z)) h y)
      (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTestGradient p v g phi eps h k y)))
  exact (integral_congr_ae hsumEq).symm.le.trans hsign


/-- The positive bounded source range passes to the literal raw forward value. -/
private theorem local_source_forwardSteklovValue_range {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {b T : ℝ} {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U)) (hUD : closure U ⊆ D)
    {a c M h : ℝ} (hba : b < a) (hac : a < c) (hcT : c < T)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 1 ≤ v y ∧ v y ≤ M)
    (hh : 0 < h) (hhT : h < T-c) :
    ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c, 1 ≤ PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y ∧ PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y ≤ M := by
  obtain ⟨a0, hba0, ha0a⟩ := exists_between hba
  obtain ⟨c0, hc0low, hc0T⟩ := exists_between
    (max_lt (show c+h < T by linarith only [hhT]) hcT)
  have hchc0 : c+h < c0 := (le_max_left (c+h) c).trans_lt hc0low
  have ha0c0 : a0 < c0 := by linarith only [ha0a, hac, hh, hchc0]
  have hE := H.localEnergy U hU hcU hUD a0 c0 hba0 ha0c0 hc0T
  have hrU := ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
    (fun _ ht => ⟨hba0.trans ht.1, ht.2.trans hc0T⟩)) hr
  have havg := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue_range
    (hcU.isBounded.subset subset_closure) hE hrU hh ha0a.le hchc0.le
  filter_upwards [havg, Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with y hy ht
  have hwindow : y.2 ∈ Ioo a0 (c0-h) :=
    ⟨ha0a.trans ht.1, by linarith only [ht.2, hchc0]⟩
  have heq := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.movingTimeAverage_sourceTimeExtension_eq v y hwindow
  change PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a0 c0 v (y.1,t)) y.2
    ∈ Icc 1 M at hy
  rw [heq] at hy
  exact hy

/-- Once the cap exceeds the actual averaged value, both literal tests agree
with their untruncated power expressions, including the physical gradient. -/
private theorem truncated_power_test_eq_of_lt {n : ℕ} (p : PParabolic.Exponent)
    (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (phi : PParabolic.Space n × ℝ → ℝ) {eps h k : ℝ} (heps : 0 < eps)
    (y : PParabolic.Space n × ℝ) (hv : 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y) (hvk : PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y < k) :
    PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTest p v phi eps h k y = phi y^p.val * PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^eps ∧
    PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTestGradient p v g phi eps h k y = PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps h y := by
  have hpow := Real.rpow_le_rpow hv hvk.le heps.le
  simp only [PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTest, PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTestGradient, PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient,
    min_eq_left hpow, if_pos hvk, and_self]

/-- Boundedness makes the natural caps eventually identical to the full test
on a single product-AE set. -/
private theorem eventually_truncated_power_tests_eq {n : ℕ} (p : PParabolic.Exponent)
    (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (phi : PParabolic.Space n × ℝ → ℝ) {eps h M : ℝ} (heps : 0 < eps)
    {mu : Measure (PParabolic.Space n × ℝ)}
    (hr : ∀ᵐ y ∂mu, 1 ≤ PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y ∧ PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y ≤ M) :
    ∀ᶠ k : ℕ in atTop,
      (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTest p v phi eps h ((k+1 : ℕ) : ℝ) =ᵐ[mu]
        fun y => phi y^p.val * PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^eps) ∧
      (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTestGradient p v g phi eps h ((k+1 : ℕ) : ℝ) =ᵐ[mu]
        PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps h) := by
  obtain ⟨N, hMN⟩ := exists_nat_gt M
  filter_upwards [eventually_ge_atTop N] with k hk
  have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hMk : M < ((k+1 : ℕ) : ℝ) := by
    push_cast
    linarith only [hMN, hNk]
  have heq : ∀ᵐ y ∂mu,
      PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTest p v phi eps h ((k+1 : ℕ) : ℝ) y =
        phi y^p.val * PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^eps ∧
      PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTestGradient p v g phi eps h ((k+1 : ℕ) : ℝ) y =
        PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps h y := by
    filter_upwards [hr] with y hy
    exact truncated_power_test_eq_of_lt p v g phi heps y (zero_le_one.trans hy.1) (hy.2.trans_lt hMk)
  exact ⟨heq.mono fun _ hy => hy.1, heq.mono fun _ hy => hy.2⟩

/-- Both cap passages are eventually constant identities of the original
integrands; the source testing theorem separately supplies true integrability. -/
private theorem tendsto_truncated_power_pairings {n : ℕ} (p : PParabolic.Exponent)
    (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (phi : PParabolic.Space n × ℝ → ℝ) {eps h M : ℝ} (heps : 0 < eps)
    {mu : Measure (PParabolic.Space n × ℝ)}
    (hr : ∀ᵐ y ∂mu, 1 ≤ PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y ∧ PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y ≤ M) :
    Tendsto (fun k : ℕ => ∫ y,
      deriv (fun t => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,t)) y.2 * phi y^p.val *
        min (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^eps) (((k+1 : ℕ) : ℝ)^eps) ∂mu) atTop
      (𝓝 (∫ y, deriv (fun t => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,t)) y.2 * phi y^p.val *
        PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^eps ∂mu)) ∧
    Tendsto (fun k : ℕ => ∫ y,
      inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun z => PParabolic.Equation.pFlux p (g z)) h y)
        (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTestGradient p v g phi eps h ((k+1 : ℕ) : ℝ) y) ∂mu) atTop
      (𝓝 (∫ y, inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun z => PParabolic.Equation.pFlux p (g z)) h y)
        (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps h y) ∂mu)) := by
  have hevent := eventually_truncated_power_tests_eq p v g phi heps hr
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [hevent] with k hk
    symm
    apply integral_congr_ae
    filter_upwards [hk.1] with y hy
    change phi y^p.val * min (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^eps) (((k+1 : ℕ) : ℝ)^eps) =
      phi y^p.val * PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^eps at hy
    calc
      _ = deriv (fun t => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,t)) y.2 *
          (phi y^p.val * min (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^eps) (((k+1 : ℕ) : ℝ)^eps)) := mul_assoc _ _ _
      _ = _ := by rw [hy, ← mul_assoc]
  · apply tendsto_const_nhds.congr'
    filter_upwards [hevent] with k hk
    symm
    exact integral_congr_ae (hk.2.mono fun y hy => congrArg
      (fun z => inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun z => PParabolic.Equation.pFlux p (g z)) h y) z) hy)


/-- Removing a cap above the source bound produces the genuine untruncated
power test, both flux integrabilities and the averaged testing sign. -/
private theorem local_source_raw_power_test {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {b T : ℝ}
    {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U)) (hUD : closure U ⊆ D)
    {a c M eps : ℝ} (hba : b < a) (hac : a < c) (hcT : c < T)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 1 ≤ v y ∧ v y ≤ M)
    (heps : 0 < eps) (phi : PParabolic.Space n × ℝ → ℝ)
    (hphi : ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c))
    (hphi0 : ∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ phi y)
    (hsphi : ∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U)
    (hbottom : ∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), phi (x,t) = 0)
    (s : ℝ) (hs : s ∈ Ioo a c) (h : ℝ) (hh : 0 < h) (hhT : h < T-c)
 :
    let mu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s
    let f := fun y : PParabolic.Space n × ℝ => phi y^p.val * PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^eps
    let G := PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps h
    let dt := fun y : PParabolic.Space n × ℝ => deriv (fun t => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,t)) y.2
    let F := PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun y => PParabolic.Equation.pFlux p (g y)) h
    (∀ᵐ t ∂volume.restrict (Ioo a s), ∃ w : PParabolic.FunctionSpaces.ZeroTraceClass p hU,
      (w.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => f (x,t)) ∧
      (w.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => G (x,t))) ∧
    (∀ᵐ y ∂mu, 0 ≤ f y) ∧ MemLp f p.q mu ∧ MemLp G p.q mu ∧
    Integrable (fun y => dt y*f y) mu ∧
    Integrable (fun y => inner ℝ (F y) (G y)) mu ∧
    Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (g y)) (G y)) mu ∧
    (∫ y, dt y*f y+inner ℝ (F y) (G y) ∂mu) ≤ 0 := by
  let K := max M 0+1
  have hKpos : 0 < K := (le_max_right M 0).trans_lt (lt_add_one (max M 0))
  have hMK : M < K := (le_max_left M 0).trans_lt (lt_add_one (max M 0))
  have hrange := local_source_forwardSteklovValue_range p H U hU hcU hUD hba hac hcT hr hh hhT
  have hrl := ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono Subset.rfl (Ioo_subset_Ioo_right hs.2.le)) hrange
  have heq : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s,
      PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTest p v phi eps h K y = phi y^p.val * PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^eps ∧
      PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTestGradient p v g phi eps h K y = PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps h y := by
    filter_upwards [hrl] with y hy
    exact truncated_power_test_eq_of_lt p v g phi heps y (zero_le_one.trans hy.1) (hy.2.trans_lt hMK)
  have hv := heq.mono fun _ hy => hy.1
  have hg := heq.mono fun _ hy => hy.2
  obtain ⟨hz, hnonneg, hf, hgrad, ht, hflux, hsign⟩ :=
    local_source_raw_truncated_power_test p hD H U hU hcU hUD hba hac hcT hr heps
      phi hphi hphi0 hsphi hbottom s hs h hh hhT K hKpos
  have htimeEq := hv.mono fun y hy => congrArg
    (fun z => deriv (fun t => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,t)) y.2*z) hy
  have hfluxEq := hg.mono fun y hy => congrArg
    (fun z => inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun z => PParabolic.Equation.pFlux p (g z)) h y) z) hy
  have hG := hgrad.ae_eq hg
  have hEu := H.localEnergy U hU hcU hUD a s hba hs.1 (hs.2.trans hcT)
  refine ⟨?_, ?_, hf.ae_eq hv, hG, ht.congr htimeEq, hflux.congr hfluxEq,
    PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hEu.gradient_memLp) hG, ?_⟩
  · filter_upwards [hz, PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hv, PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hg] with t ht hvt hgt
    obtain ⟨w, hwv, hwg⟩ := ht
    exact ⟨w, hwv.trans hvt, hwg.trans hgt⟩
  · filter_upwards [hnonneg, hv] with y hy hyeq
    rw [← hyeq]
    exact hy
  · exact (integral_congr_ae (Filter.EventuallyEq.add htimeEq hfluxEq)).symm.le.trans hsign

/-- For a bounded weak subsolution, both natural-cap pairings have the stated
limits. -/
private theorem local_source_truncated_power_pairings {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {b T : ℝ}
    {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U)) (hUD : closure U ⊆ D)
    {a c M eps : ℝ} (hba : b < a) (hac : a < c) (hcT : c < T)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 1 ≤ v y ∧ v y ≤ M)
    (heps : 0 < eps) (phi : PParabolic.Space n × ℝ → ℝ)
    (hphi : ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c))
    (hphi0 : ∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ phi y)
    (hsphi : ∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U)
    (hbottom : ∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), phi (x,t) = 0)
    (s : ℝ) (hs : s ∈ Ioo a c) (h : ℝ) (hh : 0 < h) (hhT : h < T-c)
 :
    let mu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s
    Tendsto (fun k : ℕ => ∫ y,
      deriv (fun t => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,t)) y.2 * phi y^p.val *
        min (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^eps) (((k+1 : ℕ) : ℝ)^eps) ∂mu) atTop
      (𝓝 (∫ y, deriv (fun t => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,t)) y.2 * phi y^p.val *
        PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^eps ∂mu)) ∧
    Tendsto (fun k : ℕ => ∫ y,
      inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun z => PParabolic.Equation.pFlux p (g z)) h y)
        (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTestGradient p v g phi eps h ((k+1 : ℕ) : ℝ) y) ∂mu) atTop
      (𝓝 (∫ y, inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun z => PParabolic.Equation.pFlux p (g z)) h y)
        (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps h y) ∂mu)) := by
  have hrange := local_source_forwardSteklovValue_range p H U hU hcU hUD hba hac hcT hr hh hhT
  have hrl := ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono Subset.rfl (Ioo_subset_Ioo_right hs.2.le)) hrange
  have htested := local_source_raw_power_test p hD H U hU hcU hUD hba hac hcT hr heps
    phi hphi hphi0 hsphi hbottom s hs h hh hhT
  obtain ⟨_, _, _, _, htime, hflux, _, _⟩ := htested
  have hlimits := tendsto_truncated_power_pairings p v g phi heps hrl
  exact ⟨hlimits.1, hlimits.2⟩


/-- Literal scalar forward averages converge in the local joint energy norm.
The original representative is used on every sufficiently interior window. -/
private theorem tendsto_eLpNorm_forwardSteklovValue_sub {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {A B a c : ℝ} {v : PParabolic.Space n × ℝ → ℝ}
    (hv : MemLp v p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D A B)) (hAa : A ≤ a) (hcB : c < B) :
    Tendsto (fun h : ℝ => eLpNorm (fun y => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y-v y)
      p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c)) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro seq hseq
  have hpos : ∀ᶠ j : ℕ in atTop, 0 < seq j := hseq.eventually self_mem_nhdsWithin
  obtain ⟨N, hN⟩ := eventually_atTop.mp hpos
  let ss := fun j : ℕ => seq (j+N)
  have hs : ∀ j, 0 < ss j := fun j => hN (j+N) (Nat.le_add_left N j)
  have hst : Tendsto ss atTop (𝓝 0) :=
    (hseq.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat N)
  have hnorm := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_source_average_sub p hv hs hst
  have hmu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (U := D) Subset.rfl
    (fun _ ht => ⟨hAa.trans_lt ht.1, ht.2.trans hcB⟩)
  have hlocal : Tendsto (fun j => eLpNorm (fun y => PParabolic.Analysis.Internal.movingTimeAverage (ss j)
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension A B v (y.1,t)) y.2-v y)
      p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm
      (fun _ => zero_le) (fun j => eLpNorm_mono_measure _ hmu)
  have hsmall : ∀ᶠ j : ℕ in atTop, ss j < B-c := hst.eventually (Iio_mem_nhds (sub_pos.mpr hcB))
  have heq : ∀ᶠ j : ℕ in atTop,
      eLpNorm (fun y => PParabolic.Analysis.Internal.movingTimeAverage (ss j)
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension A B v (y.1,t)) y.2-v y)
          p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) =
      eLpNorm (fun y => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v (ss j) y-v y) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) := by
    filter_upwards [hsmall] with j hj
    apply eLpNorm_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with y ht
    have hw : y.2 ∈ Ioo A (B-ss j) :=
      ⟨hAa.trans_lt ht.1, by linarith only [ht.2, hj]⟩
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.movingTimeAverage_sourceTimeExtension_eq v y hw]
    rfl
  have hraw := hlocal.congr' heq
  exact (tendsto_add_atTop_iff_nat N).mp hraw


/-- On an interior averaging slab, actual vector averages have their genuine
Lp class and each physical coordinate is the literal scalar average. -/
private theorem interior_forwardSteklovGradient_memLp {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D) {A B a c h : ℝ}
    {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hg : MemLp g p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D A B))
    (hh : 0 < h) (hAa : A ≤ a) (hchB : c+h ≤ B) :
    MemLp (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient g h) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) ∧
    (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c, ∀ i : Fin n,
      PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient g h y i = PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue (fun z => g z i) h y) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo A B)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D A B) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo A B))))
  let Gh := fun y : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec fun i => PParabolic.Analysis.Internal.movingTimeAverage h
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension A B (fun z => g z i) (y.1,t)) y.2
  have hG : MemLp Gh p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) := by
    apply MemLp.of_eval_piLp
    intro i
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (PParabolic.FunctionSpaces.spatialMeasure D) p
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hg.eval_piLp i)) hh).mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hc := ae_extended_coordinate_average_eq_forward (hg.integrable p.q_one_lt.le)
  have hwindow (y : PParabolic.Space n × ℝ) (ht : y.2 ∈ Ioo a c) : y.2 ∈ Ioo A (B-h) :=
    ⟨hAa.trans_lt ht.1, by linarith only [ht.2, hchB]⟩
  have heq : Gh =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c] PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient g h := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := volume) measurableSet_Ioo)]
      with y hy ht
    exact hy h y.2 (hwindow y ht)
  refine ⟨hG.ae_eq heq, ?_⟩
  filter_upwards [heq, Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with y hy ht
  intro i
  rw [← hy]
  change PParabolic.Analysis.Internal.movingTimeAverage h
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension A B (fun z => g z i) (y.1,t)) y.2 = _
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.movingTimeAverage_sourceTimeExtension_eq _ y (hwindow y ht)

/-- Literal vector forward averages converge locally in their original joint
Lp norm, with all coordinate and representative identifications justified. -/
private theorem tendsto_eLpNorm_forwardSteklovGradient_sub {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D) {A B a c : ℝ}
    {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hg : MemLp g p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D A B))
    (hAa : A ≤ a) (hcB : c < B) :
    Tendsto (fun h : ℝ => eLpNorm (fun y => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient g h y-g y)
      p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c)) (𝓝[>] 0) (𝓝 0) := by
  let mu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < B-c := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (sub_pos.mpr hcB))] with h hh hb
    exact ⟨hh, hb⟩
  have hc (i : Fin n) : Tendsto (fun h : ℝ => eLpNorm
      (fun y => (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient g h y-g y) i) p.q mu) (𝓝[>] 0) (𝓝 0) := by
    have hscalar := tendsto_eLpNorm_forwardSteklovValue_sub p (hg.eval_piLp i) hAa hcB
    apply hscalar.congr'
    filter_upwards [hsmall] with h hh
    have hco := (interior_forwardSteklovGradient_memLp p hb hg hh.1 hAa
      (show c+h ≤ B by linarith only [hh.2])).2
    apply eLpNorm_congr_ae
    filter_upwards [hco] with y hy
    change PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue (fun z => g z i) h y-g y i = PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient g h y i-g y i
    rw [hy i]
  have hsum : Tendsto (fun h : ℝ => ∑ i : Fin n, eLpNorm
      (fun y => (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient g h y-g y) i) p.q mu) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hc i)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
  · exact Eventually.of_forall fun _ => zero_le
  · filter_upwards [hsmall] with h hh
    have hG := (interior_forwardSteklovGradient_memLp p hb hg hh.1 hAa
      (show c+h ≤ B by linarith only [hh.2])).1
    have hglocal : MemLp g p.q mu := hg.mono_measure
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono Subset.rfl (fun _ ht => ⟨hAa.trans_lt ht.1, ht.2.trans hcB⟩))
    exact PParabolic.FunctionSpaces.Internal.eLpNorm_hilbertVec_le_sum p (hG.sub hglocal).aestronglyMeasurable


/-- All three local raw Steklov norm limits follow from the original local
energy data, with the nonlinear flux averaged before pairing. -/
private theorem local_source_forwardSteklov_limits {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {b T : ℝ} {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U)) (hUD : closure U ⊆ D)
    {a c : ℝ} (hba : b < a) (hac : a < c) (hcT : c < T) (s : ℝ) (hs : s ∈ Ioo a c) :
    Tendsto (fun h : ℝ => eLpNorm (fun y => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y-v y)
      p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h : ℝ => eLpNorm (fun y => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient g h y-g y)
      p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h : ℝ => eLpNorm (fun y =>
      PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun z => PParabolic.Equation.pFlux p (g z)) h y-PParabolic.Equation.pFlux p (g y))
      p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a0, hba0, ha0a⟩ := exists_between hba
  obtain ⟨c0, hcc0, hc0T⟩ := exists_between hcT
  have ha0c0 : a0 < c0 := ha0a.trans (hac.trans hcc0)
  have hE := H.localEnergy U hU hcU hUD a0 c0 hba0 ha0c0 hc0T
  have hs0 : s < c0 := hs.2.trans hcc0
  exact ⟨tendsto_eLpNorm_forwardSteklovValue_sub p hE.value_memLp ha0a.le hs0,
    tendsto_eLpNorm_forwardSteklovGradient_sub p (hcU.isBounded.subset subset_closure)
      hE.gradient_memLp ha0a.le hs0,
    tendsto_eLpNorm_forwardSteklovGradient_sub p.dual (hcU.isBounded.subset subset_closure)
      (PParabolic.Equation.Internal.memLp_pFlux p hE.gradient_memLp) ha0a.le hs0⟩


/-- The original scalar Lp class supplies the genuine raw interior average class. -/
private theorem interior_forwardSteklovValue_memLp {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {A B a c h : ℝ} {v : PParabolic.Space n × ℝ → ℝ}
    (hv : MemLp v p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D A B))
    (hh : 0 < h) (hAa : A ≤ a) (hchB : c+h ≤ B) :
    MemLp (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) := by
  have havg := (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (PParabolic.FunctionSpaces.spatialMeasure D) p
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp v hv) hh).mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := Ioo a c)))
  apply havg.ae_eq
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with y ht
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.movingTimeAverage_sourceTimeExtension_eq v y
    ⟨hAa.trans_lt ht.1, by linarith only [ht.2, hchB]⟩

/-- Compact C1 localization preserves the actual physical nonlinear gradient
class on any finite measure, including a restricted space-time cylinder. -/
private theorem nonlinearGradient_memLp_finite {n : ℕ} (p : PParabolic.Exponent)
    {mu : Measure (PParabolic.Space n × ℝ)} [IsFiniteMeasure mu]
    {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hv : MemLp v p.q mu) (hg : MemLp g p.q mu)
    {eta : PParabolic.Space n × ℝ → ℝ} (heta : ContDiff ℝ 1 eta) (hceta : HasCompactSupport eta)
    {N : ℝ → ℝ} (hN : ContDiff ℝ 1 N) {A : ℝ} (hA : ∀ r, |deriv N r| ≤ A) :
    MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient eta N v g) p.q mu := by
  have hm := PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound hv.aestronglyMeasurable hg hN hA
  have hNm := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hv hN hA
  have hetaTop : MemLp eta ∞ mu := heta.continuous.memLp_of_hasCompactSupport hceta
  have hdetaTop := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 heta hceta ∞ mu
  have hmain : MemLp (fun y => eta y • (deriv N (v y) • g y)) p.q mu := hetaTop.smul hm
  have hcut : MemLp (fun y => N (v y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta y) p.q mu :=
    hNm.smul hdetaTop
  convert hmain.add hcut using 1
  funext y
  simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient, Pi.add_apply, smul_smul]

/-- Assuming `hvt` and `hgt` give strong convergence of the values and
gradients, a fixed compact nonlinear test preserves strong convergence of the
nonlinear gradients by Sobolev continuity. -/
private theorem tendsto_nonlinearGradient_of_norm_convergence {n : ℕ} (p : PParabolic.Exponent)
    {mu : Measure (PParabolic.Space n × ℝ)}
    {vs : ℕ → PParabolic.Space n × ℝ → ℝ} {v : PParabolic.Space n × ℝ → ℝ}
    {gs : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hvs : ∀ k, AEStronglyMeasurable (vs k) mu) (hv : AEStronglyMeasurable v mu)
    (hgs : ∀ k, MemLp (gs k) p.q mu) (hg : MemLp g p.q mu)
    (hvt : Tendsto (fun k => eLpNorm (fun y => vs k y-v y) p.q mu) atTop (𝓝 0))
    (hgt : Tendsto (fun k => eLpNorm (fun y => gs k y-g y) p.q mu) atTop (𝓝 0))
    {eta : PParabolic.Space n × ℝ → ℝ} (heta : ContDiff ℝ 1 eta) (hceta : HasCompactSupport eta)
    {N : ℝ → ℝ} (hN : ContDiff ℝ 1 N) {A : ℝ} (hA : ∀ r, |deriv N r| ≤ A) :
    Tendsto (fun k => eLpNorm (fun y =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient eta N (vs k) (gs k) y -
        PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient eta N v g y) p.q mu) atTop (𝓝 0) := by
  have hd := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.tendsto_deriv_smul p hvs hv hgs hg hvt hgt hN hA
  have hdc := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 heta
  have hderc := hN.continuous_deriv (by norm_num)
  obtain ⟨C, hC⟩ := heta.continuous.norm.bddAbove_range_of_hasCompactSupport hceta.norm
  obtain ⟨B, hB⟩ := (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 heta).norm.bddAbove_range_of_hasCompactSupport
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hceta).norm
  have hmain := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hd (C := C)
    (f := fun k y => eta y • (deriv N (vs k y) • gs k y-deriv N (v y) • g y))
    (fun k => Eventually.of_forall fun y => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC (mem_range_self y)) (norm_nonneg _))
    (fun k => heta.continuous.aestronglyMeasurable.smul
      (((hderc.comp_aestronglyMeasurable (hvs k)).smul (hgs k).aestronglyMeasurable).sub
        ((hderc.comp_aestronglyMeasurable hv).smul hg.aestronglyMeasurable)))
  have hA0 := PParabolic.FunctionSpaces.Internal.deriv_bound_nonneg hA
  have hcut : Tendsto (fun k => eLpNorm (fun y =>
      (N (vs k y)-N (v y)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta y) p.q mu) atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hvt (C := A*B)
      (hf := fun k => ((hN.continuous.comp_aestronglyMeasurable (hvs k)).sub
        (hN.continuous.comp_aestronglyMeasurable hv)).smul hdc.aestronglyMeasurable)
    intro k
    filter_upwards with y
    have hLip := (PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hN hA).dist_le_mul (vs k y) (v y)
    have hLip' : ‖N (vs k y)-N (v y)‖ ≤ A*‖vs k y-v y‖ := by
      simpa only [Real.dist_eq, Real.norm_eq_abs, Real.coe_toNNReal _ hA0] using hLip
    change ‖(N (vs k y)-N (v y)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta y‖ ≤ _
    rw [norm_smul]
    calc
      _ ≤ (A*‖vs k y-v y‖)*B := mul_le_mul hLip' (hB (mem_range_self y))
        (norm_nonneg _) (mul_nonneg hA0 (norm_nonneg _))
      _ = (A*B)*‖vs k y-v y‖ := by ring
  have hsum := hmain.add hcut
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using hsum) (fun _ => zero_le)
  intro k
  have heq : (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient eta N (vs k) (gs k) y-
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient eta N v g y) = fun y =>
      eta y • (deriv N (vs k y) • gs k y-deriv N (v y) • g y) +
      (N (vs k y)-N (v y)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta y := by
    funext y
    simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient, mul_smul, smul_sub, sub_smul]
    module
  dsimp only
  rw [heq]
  exact eLpNorm_add_le (show 1 ≤ p.q from Fact.out)


/-- Identifying the scalar extension also identifies both physical power-gradient terms. -/
private theorem nonlinearGradient_eq_powerGradient {n : ℕ} (p : PParabolic.Exponent)
    (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (phi eta : PParabolic.Space n × ℝ → ℝ) (N : ℝ → ℝ) (eps : ℝ) (y : PParabolic.Space n × ℝ)
    (he : eta y = phi y^p.val)
    (hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta y = (p.val*phi y^(p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y)
    (hNv : N (v y) = v y^eps) (hNd : deriv N (v y) = eps*v y^(eps-1)) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient eta N v g y =
      (p.val*phi y^(p.val-1)*v y^eps) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y +
        (eps*phi y^p.val*v y^(eps-1)) • g y := by
  simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient, he, hg, hNv, hNd, smul_smul]
  module

/-- The actual full averaged power-test gradient converges in the original
joint energy space. Its limiting physical gradient is also genuinely in Lp. -/
private theorem local_source_steklovPowerTestGradient_limit {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {b T : ℝ} {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U)) (hUD : closure U ⊆ D)
    {a c M eps : ℝ} (hba : b < a) (hac : a < c) (hcT : c < T)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 1 ≤ v y ∧ v y ≤ M)
    (heps : 0 < eps) (phi : PParabolic.Space n × ℝ → ℝ)
    (hphi : ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c))
    (hphi0 : ∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ phi y)
    (hsphi : ∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U)
    (hbottom : ∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), phi (x,t) = 0)
    (s : ℝ) (hs : s ∈ Ioo a c) :
    let mu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s
    let G := fun y : PParabolic.Space n × ℝ =>
      (p.val*phi y^(p.val-1)*v y^eps) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y +
        (eps*phi y^p.val*v y^(eps-1)) • g y
    MemLp G p.q mu ∧
    Tendsto (fun h : ℝ => eLpNorm (fun y => PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps h y-G y)
      p.q mu) (𝓝[>] 0) (𝓝 0) := by
  let mu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s
  let G := fun y : PParabolic.Space n × ℝ =>
    (p.val*phi y^(p.val-1)*v y^eps) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y +
      (eps*phi y^p.val*v y^(eps-1)) • g y
  obtain ⟨eta, heta, hceta, _, _, he, hge⟩ :=
    exists_joint_power_cutoff_until p hcU hac hs phi hphi hphi0 hsphi hbottom
  obtain ⟨J, N, A, _, hN, _, _, _, hA, hagree⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_extension heps (le_max_left 1 M)
  obtain ⟨a0, hba0, ha0a⟩ := exists_between hba
  obtain ⟨c0, hcc0, hc0T⟩ := exists_between hcT
  have ha0c0 : a0 < c0 := ha0a.trans (hac.trans hcc0)
  have hE := H.localEnergy U hU hcU hUD a0 c0 hba0 ha0c0 hc0T
  have hElocal := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hE) Subset.rfl
    (fun _ ht => ⟨ha0a.trans ht.1, ht.2.trans (hs.2.trans hcc0)⟩))
  have hrl : ∀ᵐ y ∂mu, 1 ≤ v y ∧ v y ≤ M :=
    ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
      (fun _ ht => ⟨hba.trans ht.1, ht.2.trans (hs.2.trans hcT)⟩)) hr
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure U) :=
    isFiniteMeasure_restrict.mpr (hcU.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a s)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure mu := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure U).prod (volume.restrict (Ioo a s))))
  have hG0Eq : PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient eta N v g =ᵐ[mu] G := by
    filter_upwards [hrl, Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with y hy ht
    have hag := hagree (v y) ⟨hy.1, hy.2.trans (le_max_right 1 M)⟩
    exact nonlinearGradient_eq_powerGradient p v g phi eta N eps y (he y ht) (hge y ht) hag.2.1 hag.2.2
  have hG0 : MemLp G p.q mu :=
    (nonlinearGradient_memLp_finite p hElocal.value_memLp hElocal.gradient_memLp heta hceta hN hA).ae_eq hG0Eq
  refine ⟨hG0, ?_⟩
  apply tendsto_iff_seq_tendsto.mpr
  intro seq hseq
  have hdelta : 0 < min (T-c) (c0-s) := lt_min (sub_pos.mpr hcT) (sub_pos.mpr (hs.2.trans hcc0))
  have hsmall : ∀ᶠ j : ℕ in atTop, 0 < seq j ∧ seq j < min (T-c) (c0-s) := by
    filter_upwards [hseq.eventually self_mem_nhdsWithin,
      (hseq.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds hdelta)] with j hj hb
    exact ⟨hj, hb⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp hsmall
  let ss := fun j : ℕ => seq (j+K)
  have hss (j : ℕ) : 0 < ss j ∧ ss j < min (T-c) (c0-s) := hK (j+K) (Nat.le_add_left K j)
  have hst : Tendsto ss atTop (𝓝[>] 0) := hseq.comp (tendsto_add_atTop_nat K)
  have hvs (j : ℕ) : MemLp (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v (ss j)) p.q mu :=
    interior_forwardSteklovValue_memLp p hE.value_memLp (hss j).1 ha0a.le
      (by linarith only [lt_of_lt_of_le (hss j).2 (min_le_right (T-c) (c0-s))])
  have hgs (j : ℕ) : MemLp (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient g (ss j)) p.q mu :=
    (interior_forwardSteklovGradient_memLp p (hcU.isBounded.subset subset_closure)
      hE.gradient_memLp (hss j).1 ha0a.le
        (by linarith only [lt_of_lt_of_le (hss j).2 (min_le_right (T-c) (c0-s))])).1
  have hlimits := local_source_forwardSteklov_limits p H U hU hcU hUD hba hac hcT s hs
  have hnorm := tendsto_nonlinearGradient_of_norm_convergence p
    (fun j => (hvs j).aestronglyMeasurable) hElocal.value_memLp.aestronglyMeasurable hgs
    hElocal.gradient_memLp (hlimits.1.comp hst) (hlimits.2.1.comp hst) heta hceta hN hA
  have hGhEq (j : ℕ) : PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient eta N
      (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v (ss j)) (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient g (ss j)) =ᵐ[mu]
        PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps (ss j) := by
    have havgRange := local_source_forwardSteklovValue_range p H U hU hcU hUD hba hac hcT hr
      (hss j).1 ((hss j).2.trans_le (min_le_left _ _))
    have hrlocal := ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono Subset.rfl (Ioo_subset_Ioo_right hs.2.le)) havgRange
    filter_upwards [hrlocal, Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with y hy ht
    have hag := hagree (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v (ss j) y) ⟨hy.1, hy.2.trans (le_max_right 1 M)⟩
    exact nonlinearGradient_eq_powerGradient p _ _ phi eta N eps y (he y ht) (hge y ht) hag.2.1 hag.2.2
  have hraw := hnorm.congr' (Eventually.of_forall fun j => eLpNorm_congr_ae
    ((hGhEq j).sub hG0Eq))
  exact (tendsto_add_atTop_iff_nat K).mp hraw


/-- Assuming `hFs` and `hGs` give the approximating Lᵖ memberships, `hF` and
`hG` the limiting memberships, and `hFt` and `hGt` strong convergence, the
dual pairings converge by continuity of the bilinear flux pairing. -/
private theorem tendsto_integral_dual_pairing_of_norm_convergence
    {α ι : Type*} [MeasurableSpace α] {mu : Measure α} {n : ℕ} {l : Filter ι}
    (p : PParabolic.Exponent) {Fs Gs : ι → α → PParabolic.HilbertVec n} {F G : α → PParabolic.HilbertVec n}
    (hFs : ∀ i, MemLp (Fs i) p.dual.q mu) (hGs : ∀ i, MemLp (Gs i) p.q mu)
    (hF : MemLp F p.dual.q mu) (hG : MemLp G p.q mu)
    (hFt : Tendsto (fun i => eLpNorm (fun y => Fs i y-F y) p.dual.q mu) l (𝓝 0))
    (hGt : Tendsto (fun i => eLpNorm (fun y => Gs i y-G y) p.q mu) l (𝓝 0)) :
    Tendsto (fun i => ∫ y, inner ℝ (Fs i y) (Gs i y) ∂mu) l
      (𝓝 (∫ y, inner ℝ (F y) (G y) ∂mu)) := by
  have hFlp : Tendsto (fun i => (hFs i).toLp (Fs i)) l (𝓝 (hF.toLp F)) := by
    rw [tendsto_iff_edist_tendsto_0]
    have hfdiff (i : ι) : Fs i-F = (fun y => Fs i y-F y) := by
      funext y
      exact Pi.sub_apply (Fs i) F y
    simpa only [Lp.edist_toLp_toLp, hfdiff] using hFt
  have hGlp : Tendsto (fun i => (hGs i).toLp (Gs i)) l (𝓝 (hG.toLp G)) := by
    rw [tendsto_iff_edist_tendsto_0]
    have hgdiff (i : ι) : Gs i-G = (fun y => Gs i y-G y) := by
      funext y
      exact Pi.sub_apply (Gs i) G y
    simpa only [Lp.edist_toLp_toLp, hgdiff] using hGt
  have hpair := ((PParabolic.Analysis.Internal.fluxLpPairing (μ := mu) (n := n) p).continuous₂.tendsto
    (hF.toLp F, hG.toLp G)).comp (hFlp.prodMk_nhds hGlp)
  have hseq (i : ι) : PParabolic.Analysis.Internal.fluxLpPairing p ((hFs i).toLp (Fs i)) ((hGs i).toLp (Gs i)) =
      ∫ y, inner ℝ (Fs i y) (Gs i y) ∂mu := by
    rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
    apply integral_congr_ae
    filter_upwards [(hFs i).coeFn_toLp, (hGs i).coeFn_toLp] with y hfy hgy
    rw [hfy, hgy]
  have hlim : PParabolic.Analysis.Internal.fluxLpPairing p (hF.toLp F) (hG.toLp G) = ∫ y, inner ℝ (F y) (G y) ∂mu := by
    rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with y hfy hgy
    rw [hfy, hgy]
  simpa only [Function.comp_def, Function.uncurry_apply_pair, hseq, hlim] using hpair


/-- Both the averaged-minus-original flux error and the original mixed-flux
limit follow from the actual source averages and actual full test gradients. -/
private theorem local_source_steklov_flux_pairing_limits {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {b T : ℝ} {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U)) (hUD : closure U ⊆ D)
    {a c M eps : ℝ} (hba : b < a) (hac : a < c) (hcT : c < T)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 1 ≤ v y ∧ v y ≤ M)
    (heps : 0 < eps) (phi : PParabolic.Space n × ℝ → ℝ)
    (hphi : ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c))
    (hphi0 : ∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ phi y)
    (hsphi : ∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U)
    (hbottom : ∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), phi (x,t) = 0)
    (s : ℝ) (hs : s ∈ Ioo a c) :
    let mu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s
    let G := fun y : PParabolic.Space n × ℝ =>
      (p.val*phi y^(p.val-1)*v y^eps) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y +
        (eps*phi y^p.val*v y^(eps-1)) • g y
    Tendsto (fun h : ℝ => ∫ y,
      inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun z => PParabolic.Equation.pFlux p (g z)) h y-PParabolic.Equation.pFlux p (g y))
        (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps h y) ∂mu) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h : ℝ => ∫ y, inner ℝ (PParabolic.Equation.pFlux p (g y))
      (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps h y) ∂mu) (𝓝[>] 0)
      (𝓝 (∫ y, inner ℝ (PParabolic.Equation.pFlux p (g y)) (G y) ∂mu)) := by
  let mu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s
  let G := fun y : PParabolic.Space n × ℝ =>
    (p.val*phi y^(p.val-1)*v y^eps) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y +
      (eps*phi y^p.val*v y^(eps-1)) • g y
  obtain ⟨hG, hGt⟩ := local_source_steklovPowerTestGradient_limit p H U hU hcU hUD hba hac hcT
    hr heps phi hphi hphi0 hsphi hbottom s hs
  obtain ⟨a0, hba0, ha0a⟩ := exists_between hba
  obtain ⟨c0, hcc0, hc0T⟩ := exists_between hcT
  have hE := H.localEnergy U hU hcU hUD a0 c0 hba0 (ha0a.trans (hac.trans hcc0)) hc0T
  have hElocal := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hE) Subset.rfl
    (fun _ ht => ⟨ha0a.trans ht.1, ht.2.trans (hs.2.trans hcc0)⟩))
  have hF : MemLp (fun y => PParabolic.Equation.pFlux p (g y)) p.dual.q mu := PParabolic.Equation.Internal.memLp_pFlux p hElocal.gradient_memLp
  have hlimits := local_source_forwardSteklov_limits p H U hU hcU hUD hba hac hcT s hs
  have hseqLimits (seq : ℕ → ℝ) (hseq : Tendsto seq atTop (𝓝[>] 0)) :
      Tendsto (fun j => ∫ y,
        inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun z => PParabolic.Equation.pFlux p (g z)) (seq j) y-PParabolic.Equation.pFlux p (g y))
          (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps (seq j) y) ∂mu) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ y, inner ℝ (PParabolic.Equation.pFlux p (g y))
        (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps (seq j) y) ∂mu) atTop
        (𝓝 (∫ y, inner ℝ (PParabolic.Equation.pFlux p (g y)) (G y) ∂mu)) := by
    have hdelta : 0 < min (T-c) (c0-s) := lt_min (sub_pos.mpr hcT) (sub_pos.mpr (hs.2.trans hcc0))
    have hsmall : ∀ᶠ j : ℕ in atTop, 0 < seq j ∧ seq j < min (T-c) (c0-s) := by
      filter_upwards [hseq.eventually self_mem_nhdsWithin,
        (hseq.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds hdelta)] with j hj hb
      exact ⟨hj, hb⟩
    obtain ⟨K, hK⟩ := eventually_atTop.mp hsmall
    let ss := fun j : ℕ => seq (j+K)
    have hss (j : ℕ) : 0 < ss j ∧ ss j < min (T-c) (c0-s) := hK (j+K) (Nat.le_add_left K j)
    have hst : Tendsto ss atTop (𝓝[>] 0) := hseq.comp (tendsto_add_atTop_nat K)
    have hFs (j : ℕ) : MemLp (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun z => PParabolic.Equation.pFlux p (g z)) (ss j)) p.dual.q mu :=
      (interior_forwardSteklovGradient_memLp p.dual (hcU.isBounded.subset subset_closure)
        (PParabolic.Equation.Internal.memLp_pFlux p hE.gradient_memLp) (hss j).1 ha0a.le
          (by linarith only [(hss j).2.trans_le (min_le_right (T-c) (c0-s))])).1
    have hGs (j : ℕ) : MemLp (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps (ss j)) p.q mu := by
      obtain ⟨_, _, _, hGj, _, _, _, _⟩ := local_source_raw_power_test p hD H U hU hcU hUD
        hba hac hcT hr heps phi hphi hphi0 hsphi hbottom s hs (ss j) (hss j).1
          ((hss j).2.trans_le (min_le_left _ _))
      exact hGj
    have herror := tendsto_integral_dual_pairing_of_norm_convergence p
      (fun j => (hFs j).sub hF) hGs (MemLp.zero : MemLp (fun _ => (0 : PParabolic.HilbertVec n)) p.dual.q mu)
        hG (by simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero, Function.comp_def] using hlimits.2.2.comp hst) (hGt.comp hst)
    have herror0 : Tendsto (fun j => ∫ y,
        inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun z => PParabolic.Equation.pFlux p (g z)) (ss j) y-PParabolic.Equation.pFlux p (g y))
          (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps (ss j) y) ∂mu) atTop (𝓝 0) := by
      simpa only [Pi.sub_apply, Pi.zero_apply, inner_zero_left, integral_zero] using herror
    have hfixedNorm : Tendsto (fun _ : ℕ => eLpNorm
        (fun y => PParabolic.Equation.pFlux p (g y)-PParabolic.Equation.pFlux p (g y)) p.dual.q mu) atTop (𝓝 0) := by
      have hzfun : (fun _ : PParabolic.Space n × ℝ => (0 : PParabolic.HilbertVec n)) = 0 := by
        funext y
        simp only [Pi.zero_apply]
      simp only [sub_self, hzfun, eLpNorm_zero]
      exact tendsto_const_nhds
    have horiginal := tendsto_integral_dual_pairing_of_norm_convergence p (fun _ => hF) hGs hF hG
      hfixedNorm (hGt.comp hst)
    exact ⟨(tendsto_add_atTop_iff_nat K).mp herror0, (tendsto_add_atTop_iff_nat K).mp horiginal⟩
  exact ⟨tendsto_iff_seq_tendsto.mpr (fun seq hseq => (hseqLimits seq hseq).1),
    tendsto_iff_seq_tendsto.mpr (fun seq hseq => (hseqLimits seq hseq).2)⟩


/-- The original slice-supported cutoff admits a global C1 localization equal
to it through the terminal time, with actual bottom vanishing. -/
private theorem exists_joint_cutoff_through_terminal {n : ℕ}
    {U : Set (PParabolic.Space n)} (hcU : IsCompact (closure U))
    {a c s : ℝ} (hac : a < c) (hs : s ∈ Ioo a c)
    (phi : PParabolic.Space n × ℝ → ℝ) (hphi : ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c))
    (hsphi : ∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U)
    (hbottom : ∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), phi (x,t) = 0) :
    ∃ q : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ 1 q ∧ HasCompactSupport q ∧
      tsupport q ⊆ closure U ×ˢ Ioo a c ∧
      (∀ x : PParabolic.Space n, q (x,a) = 0) ∧
      (∀ y : PParabolic.Space n × ℝ, y.2 ∈ Ioc a s → q y = phi y) ∧
      (∀ y : PParabolic.Space n × ℝ, y.2 ∈ Ioo a s →
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q y = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y) ∧
      (∀ x : PParabolic.Space n, ∀ t ∈ Ioo a s,
        ∀ r : ℝ, deriv (fun z => q (x,z)^r) t = deriv (fun z => phi (x,z)^r) t) := by
  obtain ⟨d, had, hzero⟩ := hbottom
  obtain ⟨l, hal, hl⟩ := exists_between (lt_min hac had)
  obtain ⟨theta, htheta, hctheta, hstheta, _, htheta1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
    isCompact_Icc isOpen_Ioo (show Icc l s ⊆ Ioo a c from
      fun t ht => ⟨hal.trans_le ht.1, ht.2.trans_lt hs.2⟩)
  let q := fun y : PParabolic.Space n × ℝ => theta y.2*phi y
  have htime : tsupport (fun y : PParabolic.Space n × ℝ => theta y.2) ⊆
      (univ : Set (PParabolic.Space n)) ×ˢ Ioo a c := fun y hy =>
    ⟨mem_univ _, hstheta (tsupport_time_factor_subset theta hy)⟩
  have hq : ContDiff ℝ 1 q := contDiff_mul_of_supported_factor
    (isOpen_univ.prod isOpen_Ioo) (hphi.of_le (by norm_num))
    ((htheta.comp contDiff_snd).of_le (by norm_num)) htime
  have hout (y : PParabolic.Space n × ℝ) (ht : y.2 ∈ Ioo a c) (hx : y.1 ∉ U) : phi y = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun x : PParabolic.Space n => phi (x,y.2))
      (fun h => hx (hsphi y.2 ht h))
  have hsupp : Function.support q ⊆ closure U ×ˢ tsupport theta := by
    intro y hy
    have ht : y.2 ∈ tsupport theta := subset_tsupport theta (left_ne_zero_of_mul hy)
    have hx : y.1 ∈ U := by
      by_contra hn
      exact hy (by change theta y.2*phi y = 0; rw [hout y (hstheta ht) hn, mul_zero])
    exact ⟨subset_closure hx, ht⟩
  have htsupp : tsupport q ⊆ closure U ×ˢ tsupport theta :=
    closure_minimal hsupp (isClosed_closure.prod isClosed_closure)
  have hcq : HasCompactSupport q := (hcU.prod hctheta).of_isClosed_subset isClosed_closure htsupp
  have hsq : tsupport q ⊆ closure U ×ˢ Ioo a c :=
    htsupp.trans (prod_mono Subset.rfl hstheta)
  have heq (y : PParabolic.Space n × ℝ) (hy : y.2 ∈ Ioc a s) : q y = phi y := by
    by_cases hly : l ≤ y.2
    · change theta y.2*phi y = _
      rw [subset_of_mem_nhdsSet htheta1 ⟨hly, hy.2⟩, one_mul]
    · have hz : phi y = 0 := by
        by_cases hx : y.1 ∈ U
        · exact hzero y.1 hx y.2 ⟨hy.1, (lt_of_not_ge hly).trans hl⟩
        · exact hout y ⟨hy.1, hy.2.trans_lt hs.2⟩ hx
      change theta y.2*phi y = _
      rw [hz, mul_zero]
  refine ⟨q, hq, hcq, hsq, ?_, heq, ?_, ?_⟩
  · intro x
    exact image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl a) (hsq h).2.1)
  · intro y hy
    have hevent : q =ᶠ[𝓝 y] phi := by
      filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ y.1, hy⟩] with z hz
      exact heq z ⟨hz.2.1, hz.2.2.le⟩
    apply PiLp.ext
    intro i
    exact congrArg (fun L : (PParabolic.Space n × ℝ) →L[ℝ] ℝ => L (PParabolic.FunctionSpaces.Internal.basisVec i,0)) hevent.fderiv_eq
  · intro x t ht r
    have hevent : (fun z => q (x,z)^r) =ᶠ[𝓝 t] (fun z => phi (x,z)^r) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
      rw [heq (x,z) ⟨hz.1, hz.2.le⟩]
    exact hevent.deriv_eq


/-- Original bounded positive scalar data give the actual weighted power
primitive identity on every interior averaging interval. -/
private theorem integral_raw_steklov_power_time {f q : ℝ → ℝ} {A B a s h M eps : ℝ}
    (hf : Integrable f volume) (hr : ∀ᵐ t ∂volume.restrict (Ioo A B), 1 ≤ f t ∧ f t ≤ M)
    (hAa : A < a) (has : a < s) (hshB : s+h < B) (hh : 0 < h) (heps : 0 < eps)
    (hq : ContDiff ℝ 1 q) (hqa : q a = 0) :
    Integrable (fun t => (h⁻¹*(f (t+h)-f t))*PParabolic.Analysis.Internal.movingTimeAverage h f t^eps*q t)
      (volume.restrict (Ioo a s)) ∧
    Integrable (fun t => (PParabolic.Analysis.Internal.movingTimeAverage h f t^(1+eps)/(1+eps))*deriv q t)
      (volume.restrict (Ioo a s)) ∧
    (∫ t in Ioo a s, (h⁻¹*(f (t+h)-f t))*PParabolic.Analysis.Internal.movingTimeAverage h f t^eps*q t) =
      (PParabolic.Analysis.Internal.movingTimeAverage h f s^(1+eps)/(1+eps))*q s -
        ∫ t in Ioo a s, (PParabolic.Analysis.Internal.movingTimeAverage h f t^(1+eps)/(1+eps))*deriv q t := by
  have hbounds (t : ℝ) (ht : t ∈ Icc a s) : PParabolic.Analysis.Internal.movingTimeAverage h f t ∈ Icc 1 M :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.scalar_average_mem_Icc hf hh (hAa.trans_le ht.1)
      ((add_le_add ht.2 le_rfl).trans_lt hshB) hr
  obtain ⟨J, N, _, hJ, hN, _, _, _, _, hagree⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_extension heps (le_max_left 1 M)
  have hderJ : deriv J = N := funext fun r => (hJ r).deriv
  have hJc1 : ContDiff ℝ 1 J := contDiff_one_iff_deriv.mpr
    ⟨fun r => (hJ r).differentiableAt, hderJ.symm ▸ hN.continuous⟩
  have hJN (t : ℝ) (ht : t ∈ Icc a s) :
      J (PParabolic.Analysis.Internal.movingTimeAverage h f t) = PParabolic.Analysis.Internal.movingTimeAverage h f t^(1+eps)/(1+eps) ∧
      deriv J (PParabolic.Analysis.Internal.movingTimeAverage h f t) = PParabolic.Analysis.Internal.movingTimeAverage h f t^eps := by
    have hv := hbounds t ht
    have ha := hagree _ ⟨hv.1, hv.2.trans (le_max_right 1 M)⟩
    exact ⟨ha.1, by rw [hderJ]; exact ha.2.1⟩
  have hAC : AbsolutelyContinuousOnInterval q a s := hq.contDiffOn.absolutelyContinuousOnInterval
  have htime := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.intervalIntegrable_steklov_nonlinear_time hf.locallyIntegrable hJc1 hh hAC
  have htime' : IntervalIntegrable (fun t =>
      (h⁻¹*(f (t+h)-f t))*PParabolic.Analysis.Internal.movingTimeAverage h f t^eps*q t) volume a s := by
    apply htime.congr
    intro t ht
    have hti : t ∈ Icc a s := by simpa only [uIcc_of_le has.le] using uIoc_subset_uIcc ht
    dsimp only
    rw [(hJN t hti).2]
  have hrightC : Continuous (fun t => (PParabolic.Analysis.Internal.movingTimeAverage h f t^(1+eps)/(1+eps))*deriv q t) :=
    (((PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.continuous_movingTimeAverage hf.locallyIntegrable hh).rpow_const
      (fun _ => Or.inr (by linarith only [heps]))).div_const _).mul (hq.continuous_deriv (by norm_num))
  have hid := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.integral_steklov_nonlinear_time_of_bottom_zero hf.locallyIntegrable hJc1 hh hAC hqa
  have hleftEq : (∫ t in a..s, (h⁻¹*(f (t+h)-f t))*deriv J (PParabolic.Analysis.Internal.movingTimeAverage h f t)*q t) =
      ∫ t in a..s, (h⁻¹*(f (t+h)-f t))*PParabolic.Analysis.Internal.movingTimeAverage h f t^eps*q t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le has.le] at ht
    dsimp only
    rw [(hJN t ht).2]
  have hrightEq : (∫ t in a..s, J (PParabolic.Analysis.Internal.movingTimeAverage h f t)*deriv q t) =
      ∫ t in a..s, (PParabolic.Analysis.Internal.movingTimeAverage h f t^(1+eps)/(1+eps))*deriv q t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le has.le] at ht
    dsimp only
    rw [(hJN t ht).1]
  rw [hleftEq, hrightEq, (hJN s ⟨has.le, le_rfl⟩).1,
    intervalIntegral.integral_of_le has.le, intervalIntegral.integral_of_le has.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hid
  exact ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le has.le).mp htime').mono_set Ioo_subset_Ioc_self,
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le has.le).mp (hrightC.intervalIntegrable a s)).mono_set Ioo_subset_Ioc_self,
    hid⟩


/-- Actual temporal integration gives a measurable spatial terminal profile
for every interior window; the original bound then gives every finite-measure Lp class. -/
private theorem forwardSteklovValue_terminal_memLp {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D) {A B h t M : ℝ}
    {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D A B v g)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D A B, 1 ≤ v y ∧ v y ≤ M)
    (hh : 0 < h) (hAt : A < t) (hthB : t+h < B) (r : ℝ≥0∞) :
    MemLp (fun x => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (x,t)) r (PParabolic.FunctionSpaces.spatialMeasure D) := by
  let mu := PParabolic.FunctionSpaces.spatialMeasure D
  let v0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension A B v
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hv0 : MemLp v0 p.q (mu.prod volume) := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp v hE.value_memLp
  have hm := (hv0.aestronglyMeasurable.comp_measurePreserving
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving mu t)).mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := Ioc 0 h)))
  have hEval : AEStronglyMeasurable (fun x => PParabolic.Analysis.Internal.movingTimeAverage h (fun s => v0 (x,s)) t) mu := by
    simpa only [PParabolic.Analysis.Internal.movingTimeAverage, smul_eq_mul, Function.comp_def, add_comm] using hm.integral_prod_right'.const_mul h⁻¹
  have hraw : AEStronglyMeasurable (fun x => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (x,t)) mu := by
    apply hEval.congr
    filter_upwards with x
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.movingTimeAverage_sourceTimeExtension_eq (a := A) (c := B) (h := h) v (x,t)
      ⟨hAt, by linarith only [hthB]⟩
  apply MemLp.of_bound hraw (max 1 M)
  filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue_range_on_fibers hb hE hr] with x hx
  have hxr := hx h t hh hAt hthB
  have heq := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.movingTimeAverage_sourceTimeExtension_eq (a := A) (c := B) (h := h) v (x,t)
    ⟨hAt, by linarith only [hthB]⟩
  change PParabolic.Analysis.Internal.movingTimeAverage h (fun r => v0 (x,r)) t ∈ Icc 1 M at hxr
  rw [heq] at hxr
  change PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (x,t) ∈ Icc 1 M at hxr
  rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hxr.1)]
  exact hxr.2.trans (le_max_right 1 M)

/-- C1 regularity suffices to identify the physical time derivative with the
actual derivative of every temporal section. -/
private theorem testTimeDerivative_eq_deriv_section_C1 {n : ℕ}
    {q : PParabolic.Space n × ℝ → ℝ} (hq : ContDiff ℝ 1 q) (x : PParabolic.Space n) (t : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t) = deriv (fun r => q (x,r)) t := by
  have hd := ((hq.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t))
  exact hd.deriv.symm

/-- The actual time derivative of a compact C1 cutoff has every joint Lp class. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.memLp_testTimeDerivative_C1 {n : ℕ} {q : PParabolic.Space n × ℝ → ℝ}
    (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q) (r : ℝ≥0∞)
    (mu : Measure (PParabolic.Space n × ℝ)) [IsFiniteMeasureOnCompacts mu] :
    MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q) r mu := by
  have hd : Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q) :=
    (hq.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hs : tsupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q) ⊆ tsupport q :=
    tsupport_fderiv_apply_subset ℝ (0,1)
  have hc : HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q) :=
    hcq.of_isClosed_subset isClosed_closure hs
  exact hd.memLp_of_hasCompactSupport hc


/-- A genuinely measurable bounded positive profile has every finite-measure
Lp power class; this is a class assertion before any real integral is used. -/
private theorem memLp_power_of_positive_bounds {α : Type*} [MeasurableSpace α]
    {mu : Measure α} [IsFiniteMeasure mu] {f : α → ℝ} {M r : ℝ}
    (hf : AEStronglyMeasurable f mu) (hr : ∀ᵐ y ∂mu, 1 ≤ f y ∧ f y ≤ M)
    (hr0 : 0 ≤ r) (q : ℝ≥0∞) : MemLp (fun y => f y^r) q mu := by
  apply MemLp.of_bound ((hf.aemeasurable.pow_const r).aestronglyMeasurable) ((max 1 M)^r)
  filter_upwards [hr] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hy.1) _)]
  exact Real.rpow_le_rpow (zero_le_one.trans hy.1) (hy.2.trans (le_max_right 1 M)) hr0


/-- The original weak source supplies both genuine time integrabilities and the
exact product-space power primitive identity, with its actual terminal term. -/
private theorem local_source_steklov_power_time_identity {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {b T : ℝ}
    {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U)) (hUD : closure U ⊆ D)
    {a c M eps : ℝ} (hba : b < a) (hac : a < c) (hcT : c < T)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 1 ≤ v y ∧ v y ≤ M)
    (heps : 0 < eps) (phi : PParabolic.Space n × ℝ → ℝ)
    (hphi : ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c))
    (hphi0 : ∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ phi y)
    (hsphi : ∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U)
    (hbottom : ∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), phi (x,t) = 0)
    (s : ℝ) (hs : s ∈ Ioo a c) (h : ℝ) (hh : 0 < h) (hhT : h < T-c) :
    let mu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s
    Integrable (fun x => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (x,s)^(1+eps)*phi (x,s)^p.val) (PParabolic.FunctionSpaces.spatialMeasure U) ∧
    Integrable (fun y => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^(1+eps)*deriv (fun t => phi (y.1,t)^p.val) y.2) mu ∧
    (∫ y, deriv (fun t => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,t)) y.2 *
      PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^eps*phi y^p.val ∂mu) =
      (1+eps)⁻¹*(∫ x in U, PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (x,s)^(1+eps)*phi (x,s)^p.val) -
      (1+eps)⁻¹*(∫ y, PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^(1+eps)*
        deriv (fun t => phi (y.1,t)^p.val) y.2 ∂mu) := by
  let mux := PParabolic.FunctionSpaces.spatialMeasure U
  let mu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s
  obtain ⟨q, hq, hcq, _, hqa, hqeq, _, hqdt⟩ :=
    exists_joint_cutoff_through_terminal hcU hac hs phi hphi hsphi hbottom
  let qP := fun y : PParabolic.Space n × ℝ => q y^p.val
  have hqP : ContDiff ℝ 1 qP := hq.rpow_const_of_le (by simpa only [Nat.cast_one] using p.one_lt.le)
  have hcqP : HasCompactSupport qP := hcq.rpow_const p.pos.ne'
  obtain ⟨a0, hba0, ha0a⟩ := exists_between hba
  obtain ⟨c0, hc0low, hc0T⟩ := exists_between
    (max_lt (show c+h < T by linarith only [hhT]) hcT)
  have hchc0 : c+h < c0 := (le_max_left (c+h) c).trans_lt hc0low
  have hschc0 : s+h < c0 := by linarith only [hs.2, hchc0]
  have hE := H.localEnergy U hU hcU hUD a0 c0 hba0
    (by linarith only [ha0a, hac, hh, hchc0]) hc0T
  have hrU := ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
    (fun _ ht => ⟨hba0.trans ht.1, ht.2.trans hc0T⟩)) hr
  let : IsFiniteMeasure mux := isFiniteMeasure_restrict.mpr (hcU.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a s)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure mu := inferInstanceAs (IsFiniteMeasure (mux.prod (volume.restrict (Ioo a s))))
  let : IsFiniteMeasure (volume.restrict (Ioo a0 c0)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a0 c0) := inferInstanceAs
    (IsFiniteMeasure (mux.prod (volume.restrict (Ioo a0 c0))))
  let v0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a0 c0 v
  let w := fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v0 (y.1,t)) y.2
  let Lraw := fun y : PParabolic.Space n × ℝ => deriv (fun t => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,t)) y.2 *
    PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^eps*phi y^p.val
  let Braw := fun x => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (x,s)^(1+eps)*phi (x,s)^p.val
  let Rraw := fun y : PParabolic.Space n × ℝ => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^(1+eps)*
    deriv (fun t => phi (y.1,t)^p.val) y.2
  have havgRange := local_source_forwardSteklovValue_range p H U hU hcU hUD hba hac hcT hr hh hhT
  have hrl := ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono Subset.rfl (Ioo_subset_Ioo_right hs.2.le)) havgRange
  have hmean := interior_forwardSteklovValue_memLp p hE.value_memLp hh ha0a.le hschc0.le
  have hpower : MemLp (fun y => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^(1+eps)) 1 mu :=
    memLp_power_of_positive_bounds hmean.aestronglyMeasurable hrl (by linarith only [heps]) 1
  have hdtTop := PParabolic.Regularity.Internal.LocalEnergy.Power.memLp_testTimeDerivative_C1 hqP hcqP ∞ mu
  have hRtemp : Integrable (fun y => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative qP y*PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^(1+eps)) mu :=
    memLp_one_iff_integrable.mp (hdtTop.fun_mul hpower)
  have hderEq (y : PParabolic.Space n × ℝ) (ht : y.2 ∈ Ioo a s) :
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative qP y = deriv (fun t => phi (y.1,t)^p.val) y.2 :=
    (testTimeDerivative_eq_deriv_section_C1 hqP y.1 y.2).trans (hqdt y.1 y.2 ht p.val)
  have hRraw : Integrable Rraw mu := by
    apply hRtemp.congr
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with y ht
    rw [hderEq y ht]
    exact mul_comm _ _
  have hterminal := forwardSteklovValue_terminal_memLp p (hcU.isBounded.subset subset_closure)
    hE hrU hh (ha0a.trans hs.1) hschc0 1
  have hterminalRange : ∀ᵐ x ∂mux,
      1 ≤ PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (x,s) ∧ PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (x,s) ≤ M := by
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue_range_on_fibers
      (hcU.isBounded.subset subset_closure) hE hrU] with x hx
    have hx' := hx h s hh (ha0a.trans hs.1) hschc0
    change PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v0 (x,t)) s ∈ Icc 1 M at hx'
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.movingTimeAverage_sourceTimeExtension_eq
      (a := a0) (c := c0) (h := h) v (x,s) ⟨ha0a.trans hs.1, by linarith only [hschc0]⟩] at hx'
    exact hx'
  have hterminalPower : MemLp (fun x => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (x,s)^(1+eps)) 1 mux :=
    memLp_power_of_positive_bounds hterminal.aestronglyMeasurable hterminalRange (by linarith only [heps]) 1
  obtain ⟨Cq, hCq⟩ := hqP.continuous.norm.bddAbove_range_of_hasCompactSupport hcqP.norm
  have hqTerminal : MemLp (fun x : PParabolic.Space n => qP (x,s)) ∞ mux :=
    memLp_top_of_bound (hqP.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable Cq
      (Eventually.of_forall fun x => hCq (mem_range_self (x,s)))
  have hBtemp : Integrable (fun x => qP (x,s)*PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (x,s)^(1+eps)) mux :=
    memLp_one_iff_integrable.mp (hqTerminal.fun_mul hterminalPower)
  have hBraw : Integrable Braw mux := by
    apply hBtemp.congr
    filter_upwards with x
    change q (x,s)^p.val*PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (x,s)^(1+eps) = _
    rw [hqeq (x,s) ⟨hs.1, le_rfl⟩]
    exact mul_comm _ _
  obtain ⟨_, _, _, _, hLtest, _, _, _⟩ := local_source_raw_power_test p hD H U hU hcU hUD
    hba hac hcT hr heps phi hphi hphi0 hsphi hbottom s hs h hh hhT
  have hLraw : Integrable Lraw mu := by
    apply hLtest.congr
    filter_upwards with y
    change _ = deriv (fun t => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,t)) y.2 * PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^eps*phi y^p.val
    ring
  let L0 := fun y : PParabolic.Space n × ℝ => (h⁻¹*(v0 (y.1,y.2+h)-v0 y))*w y^eps*qP y
  let B0 := fun x : PParabolic.Space n => (w (x,s)^(1+eps)/(1+eps))*qP (x,s)
  let R0 := fun y : PParabolic.Space n × ℝ => (w y^(1+eps)/(1+eps))*deriv (fun t => qP (y.1,t)) y.2
  have hscalar (y : PParabolic.Space n × ℝ) (ht : y.2 ∈ Ioc a s) : w y = PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.movingTimeAverage_sourceTimeExtension_eq v y
      ⟨ha0a.trans ht.1, by linarith only [ht.2, hschc0]⟩
  have hd := local_source_ae_deriv_forwardSteklovValue p H U hU hcU hUD hba hac hcT hh hhT
  have hdl := ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono Subset.rfl (Ioo_subset_Ioo_right hs.2.le)) hd
  have hL0Eq : L0 =ᵐ[mu] Lraw := by
    filter_upwards [hdl, Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with y hy ht
    have ht' : y.2 ∈ Ioc a s := ⟨ht.1, ht.2.le⟩
    have hQ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient_sourceTimeExtension_eq
      (a := a0) (c := c0) (h := h) v hh.le y
        ⟨ha0a.trans ht.1, by linarith only [ht.2, hschc0]⟩
    change h⁻¹*(v0 (y.1,y.2+h)-v0 y) = h⁻¹*(v (y.1,y.2+h)-v y) at hQ
    change (h⁻¹*(v0 (y.1,y.2+h)-v0 y))*w y^eps*q y^p.val = _
    rw [hQ, hscalar y ht', hqeq y ht', ← hy]
  have hB0Eq : B0 =ᵐ[mux] (fun x => (1+eps)⁻¹*Braw x) := by
    filter_upwards with x
    change (w (x,s)^(1+eps)/(1+eps))*q (x,s)^p.val = _
    rw [hscalar (x,s) ⟨hs.1, le_rfl⟩, hqeq (x,s) ⟨hs.1, le_rfl⟩]
    dsimp only [Braw]
    ring
  have hR0Eq : R0 =ᵐ[mu] (fun y => (1+eps)⁻¹*Rraw y) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with y ht
    change (w y^(1+eps)/(1+eps))*deriv (fun t => q (y.1,t)^p.val) y.2 = _
    rw [hscalar y ⟨ht.1, ht.2.le⟩, hqdt y.1 y.2 ht p.val]
    dsimp only [Rraw]
    ring
  have hL0 : Integrable L0 mu := hLraw.congr hL0Eq.symm
  have hB0 : Integrable B0 mux := (hBraw.const_mul (1+eps)⁻¹).congr hB0Eq.symm
  have hR0 : Integrable R0 mu := (hRraw.const_mul (1+eps)⁻¹).congr hR0Eq.symm
  have hvi : Integrable v0 (mux.prod volume) := memLp_one_iff_integrable.mp
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp v
      (memLp_one_iff_integrable.mpr (hE.value_memLp.integrable p.q_one_lt.le)))
  have hidFib : ∀ᵐ x ∂mux, (∫ t in Ioo a s, L0 (x,t)) = B0 x-∫ t in Ioo a s, R0 (x,t) := by
    filter_upwards [hvi.prod_right_ae, Measure.ae_ae_of_ae_prod hrU] with x hx hxr
    have hxr0 : ∀ᵐ t ∂volume.restrict (Ioo a0 c0), 1 ≤ v0 (x,t) ∧ v0 (x,t) ≤ M := by
      filter_upwards [hxr, ae_restrict_mem measurableSet_Ioo] with t ht hti
      change 1 ≤ (univ ×ˢ Ioo a0 c0).indicator v (x,t) ∧
        (univ ×ˢ Ioo a0 c0).indicator v (x,t) ≤ M
      rw [indicator_of_mem (show (x,t) ∈ univ ×ˢ Ioo a0 c0 from ⟨mem_univ _, hti⟩)]
      exact ht
    have hqs : ContDiff ℝ 1 (fun t => qP (x,t)) := hqP.comp (contDiff_const.prodMk contDiff_id)
    have hqsa : qP (x,a) = 0 := by change q (x,a)^p.val = 0; rw [hqa x, Real.zero_rpow p.pos.ne']
    exact (integral_raw_steklov_power_time hx hxr0 ha0a hs.1 hschc0 hh heps hqs hqsa).2.2
  have hid : (∫ y, L0 y ∂mu) = (∫ x, B0 x ∂mux)-(∫ y, R0 y ∂mu) := by
    calc
      _ = ∫ x, (∫ t in Ioo a s, L0 (x,t)) ∂mux := integral_prod L0 hL0
      _ = ∫ x, (B0 x-∫ t in Ioo a s, R0 (x,t)) ∂mux := integral_congr_ae hidFib
      _ = (∫ x, B0 x ∂mux)-(∫ x, (∫ t in Ioo a s, R0 (x,t)) ∂mux) :=
        integral_sub hB0 hR0.integral_prod_left
      _ = _ := by
        rw [← integral_prod R0 hR0]
        rfl
  have hBint : (∫ x, B0 x ∂mux) = (1+eps)⁻¹*(∫ x, Braw x ∂mux) := by
    rw [← integral_const_mul]
    exact integral_congr_ae hB0Eq
  have hRint : (∫ y, R0 y ∂mu) = (1+eps)⁻¹*(∫ y, Rraw y ∂mu) := by
    rw [← integral_const_mul]
    exact integral_congr_ae hR0Eq
  refine ⟨hBraw, hRraw, ?_⟩
  change (∫ y, Lraw y ∂mu) = _
  calc
    _ = ∫ y, L0 y ∂mu := (integral_congr_ae hL0Eq).symm
    _ = (∫ x, B0 x ∂mux)-(∫ y, R0 y ∂mu) := hid
    _ = _ := by rw [hBint, hRint]


/-- One coefficient, chosen before every source and cutoff, controls the
unaveraged mixed flux with the actual vanishing Steklov pairing error. -/
private theorem exists_power_steklov_mixed_flux_lower_constant (n : ℕ) (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (_hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (b T : ℝ)
      (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen D → PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g →
      ∀ (U : Set (PParabolic.Space n)) (_hU : IsOpen U), IsCompact (closure U) → closure U ⊆ D →
      ∀ a c : ℝ, b < a → a < c → c < T → ∀ M : ℝ,
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 1 ≤ v y ∧ v y ≤ M) →
      ∀ eps : ℝ, 0 < eps → ∀ phi : PParabolic.Space n × ℝ → ℝ,
      ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c) →
      (∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ phi y ∧ phi y ≤ 1) →
      (∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U) →
      (∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), phi (x,t) = 0) →
      (∀ s ∈ Ioo a c,
        let mu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s
        Integrable (fun y => v y^(eps-1)*‖g y‖^p.val*phi y^p.val) mu ∧
        Integrable (fun y => v y^(p.val-1+eps)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val) mu ∧
        ∃ err : ℝ → ℝ, Tendsto err (𝓝[>] 0) (𝓝 0) ∧
          ∀ᶠ h in 𝓝[>] (0 : ℝ),
          (∫ y, inner ℝ (PParabolic.Equation.pFlux p (g y)) (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps h y) ∂mu) ≥
            eps/2*(∫ y, v y^(eps-1)*‖g y‖^p.val*phi y^p.val ∂mu) -
            C*eps^(1-p.val)*(∫ y, v y^(p.val-1+eps)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val ∂mu) + err h) := by
  obtain ⟨C0, hC0, hLower⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_flux_lower_constant p
  refine ⟨C0+1, add_pos_of_nonneg_of_pos hC0 zero_lt_one, ?_⟩
  intro D b T v g hD H U hU hcU hUD a c hba hac hcT M hr eps heps phi hphi hphi01 hsphi hbottom s hs
  let mu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s
  let E := fun y : PParabolic.Space n × ℝ => v y^(eps-1)*‖g y‖^p.val*phi y^p.val
  let R := fun y : PParabolic.Space n × ℝ => v y^(p.val-1+eps)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val
  let G := fun y : PParabolic.Space n × ℝ => (p.val*phi y^(p.val-1)*v y^eps) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y +
    (eps*phi y^p.val*v y^(eps-1)) • g y
  have hEu := H.localEnergy U hU hcU hUD a s hba hs.1 (hs.2.trans hcT)
  have hrl : ∀ᵐ y ∂mu, 1 ≤ v y ∧ v y ≤ M := ae_mono
    (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
      (fun _ ht => ⟨hba.trans ht.1, ht.2.trans (hs.2.trans hcT)⟩)) hr
  have hmem : ∀ᵐ y ∂mu, y ∈ PParabolic.spaceTimeCylinder U a s := by
    rw [show mu = volume.restrict (PParabolic.spaceTimeCylinder U a s) from Measure.prod_restrict U (Ioo a s)]
    exact ae_restrict_mem (hU.prod isOpen_Ioo).measurableSet
  have h01 : ∀ᵐ y ∂mu, 0 ≤ phi y ∧ phi y ≤ 1 := hmem.mono
    (fun y hy => hphi01 y ⟨hy.1, hy.2.1, hy.2.2.trans hs.2⟩)
  obtain ⟨q, hq, hcq, _, _, hqeq, hqgrad, _⟩ :=
    exists_joint_cutoff_through_terminal hcU hac hs phi hphi hsphi hbottom
  have hqEq : q =ᵐ[mu] phi := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with y ht
    exact hqeq y ⟨ht.1, ht.2.le⟩
  have hphiM : AEStronglyMeasurable phi mu := hq.continuous.aestronglyMeasurable.congr hqEq
  have hgradEq : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q =ᵐ[mu] PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with y ht
    exact hqgrad y ht
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure U) :=
    isFiniteMeasure_restrict.mpr (hcU.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a s)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure mu := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure U).prod (volume.restrict (Ioo a s))))
  have hgrad : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi) p.q mu :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 hq hcq p.q mu).ae_eq hgradEq
  have hDpower : Integrable (fun y => ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val) mu := by
    simpa only [p.q_toReal] using hgrad.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hWeight := PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hEu.value_memLp.aestronglyMeasurable
    (hrl.mono fun _ hy => hy.1) (p.val-1+eps)
  have hWeightB : ∀ᵐ y ∂mu, ‖v y^(p.val-1+eps)‖ ≤ max 1 (M^(p.val-1+eps)) :=
    hrl.mono fun _ hy => PParabolic.Regularity.Internal.LocalEnergy.Power.rpow_bound_of_one_le hy.1 hy.2
  have hR : Integrable R mu := hDpower.bdd_mul hWeight hWeightB
  have hE : Integrable E mu := PParabolic.Regularity.Internal.LocalEnergy.Power.integrable_power_gradient p hEu.value_memLp.aestronglyMeasurable
    hEu.gradient_memLp hphiM (hrl.mono fun _ hy => hy.1) (hrl.mono fun _ hy => hy.2)
    (h01.mono fun _ hy => hy.1) (h01.mono fun _ hy => hy.2)
  have hG := (local_source_steklovPowerTestGradient_limit p H U hU hcU hUD hba hac hcT hr heps phi
    hphi (fun y hy => (hphi01 y hy).1) hsphi hbottom s hs).1
  have hI : Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (g y)) (G y)) mu :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hEu.gradient_memLp) hG
  have hpoint : ∀ᵐ y ∂mu, (eps/2)*E y-(C0*eps^(1-p.val))*R y ≤
      inner ℝ (PParabolic.Equation.pFlux p (g y)) (G y) := by
    filter_upwards [hrl, h01] with y hvy hpy
    have hlow := hLower n (g y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y) eps (v y) (phi y)
      heps (zero_lt_one.trans_le hvy.1) hpy.1
    have hGeq : (eps*v y^(eps-1)*phi y^p.val) • g y +
        (p.val*phi y^(p.val-1)*v y^eps) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y = G y := by
      dsimp only [G]
      module
    rw [hGeq] at hlow
    calc
      _ = (eps/2)*v y^(eps-1)*‖g y‖^p.val*phi y^p.val-
          C0*eps^(1-p.val)*v y^(p.val-1+eps)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val := by
        dsimp only [E, R]
        ring
      _ ≤ _ := hlow
  have hbase0 := integral_mono_ae ((hE.const_mul (eps/2)).sub (hR.const_mul (C0*eps^(1-p.val)))) hI hpoint
  simp only [Pi.sub_apply] at hbase0
  rw [integral_sub (hE.const_mul (eps/2)) (hR.const_mul (C0*eps^(1-p.val))),
    integral_const_mul, integral_const_mul] at hbase0
  have hR0 : 0 ≤ ∫ y, R y ∂mu := integral_nonneg_of_ae (by
    filter_upwards [hrl] with y hy
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hy.1) _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hLoss : C0*eps^(1-p.val)*(∫ y, R y ∂mu) ≤ (C0+1)*eps^(1-p.val)*(∫ y, R y ∂mu) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg heps.le _)) hR0
  have hbase := (sub_le_sub_left hLoss ((eps/2)*(∫ y, E y ∂mu))).trans hbase0
  have hlimit := (local_source_steklov_flux_pairing_limits p hD H U hU hcU hUD hba hac hcT hr heps phi
    hphi (fun y hy => (hphi01 y hy).1) hsphi hbottom s hs).2
  let I0 := ∫ y, inner ℝ (PParabolic.Equation.pFlux p (g y)) (G y) ∂mu
  let err := fun h : ℝ => (∫ y, inner ℝ (PParabolic.Equation.pFlux p (g y)) (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps h y) ∂mu)-I0
  have herr : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    have hsub := hlimit.sub_const I0
    change Tendsto err (𝓝[>] 0) (𝓝 (I0-I0)) at hsub
    simpa only [sub_self] using hsub
  refine ⟨hE, hR, err, herr, Eventually.of_forall fun h => ?_⟩
  change (eps/2)*(∫ y, E y ∂mu)-(C0+1)*eps^(1-p.val)*(∫ y, R y ∂mu)+
    ((∫ y, inner ℝ (PParabolic.Equation.pFlux p (g y)) (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps h y) ∂mu)-I0) ≤ _
  linarith only [hbase]


private theorem exists_power_steklov_passage_constant (n : ℕ) (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (_hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (b T : ℝ)
      (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen D → PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g →
      ∀ (U : Set (PParabolic.Space n)) (hU : IsOpen U), IsCompact (closure U) → closure U ⊆ D →
      ∀ a c : ℝ, b < a → a < c → c < T → ∀ M : ℝ,
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 1 ≤ v y ∧ v y ≤ M) →
      ∀ eps : ℝ, 0 < eps → ∀ phi : PParabolic.Space n × ℝ → ℝ,
      ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c) →
      (∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ phi y ∧ phi y ≤ 1) →
      (∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U) →
      (∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), phi (x,t) = 0) →
      (∀ᵐ s ∂volume.restrict (Ioo a c),
        ∀ h : ℝ, 0 < h → h < T-c →
        let mu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s
        let dt := fun y : PParabolic.Space n × ℝ =>
          deriv (fun t => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,t)) y.2
        let F := PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun w => PParabolic.Equation.pFlux p (g w)) h
        let G := PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps h
        Integrable (fun y => dt y * phi y^p.val * (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y)^eps) mu ∧
        Integrable (fun y => inner ℝ (F y) (G y)) mu ∧
        Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (g y)) (G y)) mu ∧
        (∀ᵐ t ∂volume.restrict (Ioo a s),
          ∃ w : PParabolic.FunctionSpaces.ZeroTraceClass p hU,
            (w.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x =>
              phi (x,t)^p.val * (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (x,t))^eps) ∧
            (w.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => G (x,t))) ∧
        Integrable (fun x => (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (x,s))^(1+eps)*phi (x,s)^p.val)
          (PParabolic.FunctionSpaces.spatialMeasure U) ∧
        Integrable (fun y => (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y)^(1+eps) *
          deriv (fun t => phi (y.1,t)^p.val) y.2) mu ∧
        (∀ k : ℝ, 0 < k →
          let eta := PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTest p v phi eps h k
          let gradEta := PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTestGradient p v g phi eps h k
          (∀ᵐ t ∂volume.restrict (Ioo a s),
            ∃ w : PParabolic.FunctionSpaces.ZeroTraceClass p hU,
              (w.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => eta (x,t)) ∧
              (w.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => gradEta (x,t))) ∧
          (∀ᵐ y ∂mu, 0 ≤ eta y) ∧
          MemLp eta p.q mu ∧ MemLp gradEta p.q mu ∧
          Integrable (fun y => dt y * eta y) mu ∧
          Integrable (fun y => inner ℝ (F y) (gradEta y)) mu ∧
          (∫ y, dt y * eta y + inner ℝ (F y) (gradEta y) ∂mu) ≤ 0) ∧
        Tendsto (fun k : ℕ => ∫ y,
          inner ℝ (F y) (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovTruncatedPowerTestGradient p v g phi eps h
            ((k+1 : ℕ) : ℝ) y) ∂mu) atTop
          (𝓝 (∫ y, inner ℝ (F y) (G y) ∂mu))) ∧
      (∀ᵐ s ∂volume.restrict (Ioo a c),
        Tendsto (fun h : ℝ => ∫ y,
          inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun w => PParabolic.Equation.pFlux p (g w)) h y - PParabolic.Equation.pFlux p (g y))
            (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps h y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ s ∈ Ioo a c,
        Tendsto (fun h : ℝ => eLpNorm (fun y => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y - v y)
          p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s)) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun h : ℝ => eLpNorm (fun y => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient g h y - g y)
          p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s)) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun h : ℝ => eLpNorm (fun y =>
          PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun w => PParabolic.Equation.pFlux p (g w)) h y - PParabolic.Equation.pFlux p (g y))
          p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s)) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ᵐ s ∂volume.restrict (Ioo a c),
        ∀ h : ℝ, 0 < h → h < T-c →
        (∫ y, deriv (fun t => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,t)) y.2 *
          phi y^p.val * (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y)^eps +
          inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun w => PParabolic.Equation.pFlux p (g w)) h y)
            ((p.val * phi y^(p.val-1) * (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y)^eps) •
                PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y +
              (eps * phi y^p.val * (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y)^(eps-1)) •
                PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient g h y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s) ≤ 0) ∧
      (∀ᵐ s ∂volume.restrict (Ioo a c),
        ∀ h : ℝ, 0 < h → h < T-c →
        Tendsto (fun k : ℕ => ∫ y,
          deriv (fun t => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,t)) y.2 * phi y^p.val *
            min ((PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y)^eps) (((k+1 : ℕ) : ℝ)^eps)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s) atTop
          (𝓝 (∫ y, deriv (fun t => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,t)) y.2 *
            phi y^p.val * (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y)^eps
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s))) ∧
      (∀ᵐ s ∂volume.restrict (Ioo a c),
        ∀ h : ℝ, 0 < h → h < T-c →
        (∫ y, deriv (fun t => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,t)) y.2 *
          (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y)^eps * phi y^p.val
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s) =
        (1+eps)⁻¹ * (∫ x in U, (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (x,s))^(1+eps)*phi (x,s)^p.val) -
        (1+eps)⁻¹ * (∫ y, (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y)^(1+eps) *
          deriv (fun t => phi (y.1,t)^p.val) y.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s)) ∧
      (∀ᵐ s ∂volume.restrict (Ioo a c),
        ∃ err : ℝ → ℝ, Tendsto err (𝓝[>] 0) (𝓝 0) ∧
          ∀ᶠ h in 𝓝[>] (0 : ℝ),
          (∫ y, inner ℝ (PParabolic.Equation.pFlux p (g y))
            ((p.val * phi y^(p.val-1) * (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y)^eps) •
                PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y +
              (eps * phi y^p.val * (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y)^(eps-1)) •
                PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient g h y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s) ≥
          eps/2 * (∫ y, v y^(eps-1)*‖g y‖^p.val*phi y^p.val
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s) -
          C*eps^(1-p.val) * (∫ y, v y^(p.val-1+eps)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s) + err h) := by
  obtain ⟨C, hC, hMixed⟩ := exists_power_steklov_mixed_flux_lower_constant n _hn p _hp
  refine ⟨C, hC, ?_⟩
  intro D b T v g hD H U hU hcU hUD a c hba hac hcT M hr eps heps phi hphi hphi01 hsphi hbottom
  have hphi0 : ∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ phi y := fun y hy => (hphi01 y hy).1
  have hMixedSource := hMixed D b T v g hD H U hU hcU hUD a c hba hac hcT M hr eps heps
    phi hphi hphi01 hsphi hbottom
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    intro h hh hhT
    obtain ⟨hW, _, _, _, hL, hF, hF0, _⟩ := local_source_raw_power_test p hD H U hU hcU hUD
      hba hac hcT hr heps phi hphi hphi0 hsphi hbottom s hs h hh hhT
    obtain ⟨hB, hR, _⟩ := local_source_steklov_power_time_identity p hD H U hU hcU hUD
      hba hac hcT hr heps phi hphi hphi0 hsphi hbottom s hs h hh hhT
    have hklimit := local_source_truncated_power_pairings p hD H U hU hcU hUD hba hac hcT hr heps
      phi hphi hphi0 hsphi hbottom s hs h hh hhT
    refine ⟨?_, hF, hF0, hW, hB, hR, ?_, hklimit.2⟩
    · apply hL.congr
      filter_upwards with y
      ring
    · intro k hk
      exact local_source_raw_truncated_power_test p hD H U hU hcU hUD hba hac hcT hr heps
        phi hphi hphi0 hsphi hbottom s hs h hh hhT k hk
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (local_source_steklov_flux_pairing_limits p hD H U hU hcU hUD hba hac hcT hr heps phi
      hphi hphi0 hsphi hbottom s hs).1
  · intro s hs
    exact local_source_forwardSteklov_limits p H U hU hcU hUD hba hac hcT s hs
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    intro h hh hhT
    obtain ⟨_, _, _, _, _, _, _, hsign⟩ := local_source_raw_power_test p hD H U hU hcU hUD
      hba hac hcT hr heps phi hphi hphi0 hsphi hbottom s hs h hh hhT
    convert hsign using 1
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    intro h hh hhT
    exact (local_source_truncated_power_pairings p hD H U hU hcU hUD hba hac hcT hr heps
      phi hphi hphi0 hsphi hbottom s hs h hh hhT).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    intro h hh hhT
    exact (local_source_steklov_power_time_identity p hD H U hU hcU hUD hba hac hcT hr heps
      phi hphi hphi0 hsphi hbottom s hs h hh hhT).2.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient] using (hMixedSource s hs).2.2


/-- Original local energy supplies one admissible positive-window sequence
whose actual raw averages converge jointly almost everywhere to the original value. -/
private theorem exists_steklov_sequence_tendsto_ae {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {b T : ℝ} {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U)) (hUD : closure U ⊆ D)
    {a c : ℝ} (hba : b < a) (hac : a < c) (hcT : c < T) :
    ∃ seq : ℕ → ℝ, (∀ j, 0 < seq j ∧ seq j < T-c) ∧
      Tendsto seq atTop (𝓝[>] 0) ∧
      (∀ j, MemLp (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v (seq j)) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c)) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c,
        Tendsto (fun j => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v (seq j) y) atTop (𝓝 (v y))) := by
  let delta := (T-c)/2
  have hdelta : 0 < delta := div_pos (sub_pos.mpr hcT) (by norm_num)
  let seq := fun j : ℕ => delta*(1/((j : ℝ)+1))
  have hs (j : ℕ) : 0 < seq j ∧ seq j < T-c := by
    have hpos : 0 < (1/((j : ℝ)+1)) := by positivity
    have hle : 1/((j : ℝ)+1) ≤ 1 := (div_le_one (show (0 : ℝ) < (j : ℝ)+1 by positivity)).mpr
      (show (1 : ℝ) ≤ (j : ℝ)+1 by linarith only [(Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))])
    have hbd : seq j ≤ delta := by
      exact (mul_le_mul_of_nonneg_left hle hdelta.le).trans_eq (mul_one delta)
    exact ⟨mul_pos hdelta hpos, by dsimp only [delta] at hbd; linarith only [hbd, hcT]⟩
  have hzero : Tendsto seq atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul delta
  have hst : Tendsto seq atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hzero, Eventually.of_forall fun j => (hs j).1⟩
  obtain ⟨a0, hba0, ha0a⟩ := exists_between hba
  obtain ⟨c0, hcc0, hc0T⟩ := exists_between hcT
  have hE := H.localEnergy U hU hcU hUD a0 c0 hba0 (ha0a.trans (hac.trans hcc0)) hc0T
  have ht := (tendsto_eLpNorm_forwardSteklovValue_sub p hE.value_memLp ha0a.le hcc0).comp hst
  have hseqMem (j : ℕ) : MemLp (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v (seq j)) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) := by
    obtain ⟨B, hB, hBT⟩ := exists_between (show c+seq j < T by linarith only [(hs j).2])
    have hEj := H.localEnergy U hU hcU hUD a0 B hba0
      (by linarith only [ha0a, hac, (hs j).1, hB]) hBT
    exact interior_forwardSteklovValue_memLp p hEj.value_memLp (hs j).1 ha0a.le hB.le
  have hEu := H.localEnergy U hU hcU hUD a c hba hac hcT
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm p.q_ne_zero
    ht).exists_seq_tendsto_ae
  exact ⟨fun j => seq (ns j), fun j => hs (ns j), hst.comp hns.tendsto_atTop,
    fun j => hseqMem (ns j), hae⟩

/-- Dominated convergence for the actual bounded positive power profiles with
an arbitrary bounded measurable scalar weight. -/
private theorem tendsto_integral_bounded_positive_power {α : Type*} [MeasurableSpace α]
    {mu : Measure α} [IsFiniteMeasure mu] {fs : ℕ → α → ℝ} {f q : α → ℝ} {M r B : ℝ}
    (hfs : ∀ j, AEStronglyMeasurable (fs j) mu) (hq : AEStronglyMeasurable q mu)
    (hrs : ∀ j, ∀ᵐ y ∂mu, 1 ≤ fs j y ∧ fs j y ≤ M)
    (hqb : ∀ᵐ y ∂mu, ‖q y‖ ≤ B) (hr : 0 ≤ r)
    (ht : ∀ᵐ y ∂mu, Tendsto (fun j => fs j y) atTop (𝓝 (f y))) :
    Tendsto (fun j => ∫ y, fs j y^r*q y ∂mu) atTop (𝓝 (∫ y, f y^r*q y ∂mu)) := by
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (max 1 M)^r*B)
  · exact Eventually.of_forall fun j => ((hfs j).aemeasurable.pow_const r).aestronglyMeasurable.mul hq
  · exact Eventually.of_forall fun j => by
      filter_upwards [hrs j, hqb] with y hy hqy
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hy.1) _)]
      exact mul_le_mul (Real.rpow_le_rpow (zero_le_one.trans hy.1) (hy.2.trans (le_max_right 1 M)) hr)
        hqy (norm_nonneg _) (Real.rpow_nonneg (zero_le_one.trans (le_max_left 1 M)) _)
  · exact integrable_const _
  · filter_upwards [ht] with y hy
    exact ((Real.continuous_rpow_const hr).tendsto (f y) |>.comp hy).mul_const (q y)


/-- A single actual source sequence gives both the original terminal-energy
limit and the local time-cutoff power integral limit on one full-measure time set. -/
private theorem local_source_steklov_power_integrals_limit {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {b T : ℝ} {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U)) (hUD : closure U ⊆ D)
    {a c M eps : ℝ} (hba : b < a) (hac : a < c) (hcT : c < T)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 1 ≤ v y ∧ v y ≤ M)
    (heps : 0 < eps) (phi : PParabolic.Space n × ℝ → ℝ)
    (hphi : ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c))
    (hphi01 : ∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ phi y ∧ phi y ≤ 1)
    (hsphi : ∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U)
    (hbottom : ∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), phi (x,t) = 0) :
    ∃ seq : ℕ → ℝ, (∀ j, 0 < seq j ∧ seq j < T-c) ∧ Tendsto seq atTop (𝓝[>] 0) ∧
      ∀ᵐ s ∂volume.restrict (Ioo a c),
        Tendsto (fun j => ∫ x in U, PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v (seq j) (x,s)^(1+eps)*phi (x,s)^p.val)
          atTop (𝓝 (∫ x in U, v (x,s)^(1+eps)*phi (x,s)^p.val)) ∧
        Tendsto (fun j => ∫ y, PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v (seq j) y^(1+eps)*
          deriv (fun t => phi (y.1,t)^p.val) y.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s) atTop
          (𝓝 (∫ y, v y^(1+eps)*deriv (fun t => phi (y.1,t)^p.val) y.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s)) := by
  obtain ⟨seq, hs, hst, hseqMem, hae⟩ := exists_steklov_sequence_tendsto_ae p H U hU hcU hUD hba hac hcT
  have hRange (j : ℕ) := local_source_forwardSteklovValue_range p H U hU hcU hUD hba hac hcT hr (hs j).1 (hs j).2
  have hRangeS := eventually_countable_forall.mpr (fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections (hRange j))
  have hMeasS := eventually_countable_forall.mpr (fun j => (hseqMem j).aestronglyMeasurable.prodMk_right)
  obtain ⟨hphiM, _, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.cutoff_aestronglyMeasurable hU.measurableSet (hphi.of_le (by norm_num))
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure U) :=
    isFiniteMeasure_restrict.mpr (hcU.isBounded.subset subset_closure).measure_lt_top.ne
  refine ⟨seq, hs, hst, ?_⟩
  filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hae, hRangeS, hMeasS, hphiM.prodMk_right,
    ae_restrict_mem measurableSet_Ioo] with s hvalS hrS hmS hpS hsi
  have hrpow : 0 ≤ 1+eps := by linarith only [heps]
  have hqS : AEStronglyMeasurable (fun x => phi (x,s)^p.val) (PParabolic.FunctionSpaces.spatialMeasure U) :=
    (hpS.aemeasurable.pow_const p.val).aestronglyMeasurable
  have hqSb : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, ‖phi (x,s)^p.val‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    have h01 := hphi01 (x,s) ⟨hx, hsi⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h01.1 _)]
    exact Real.rpow_le_one h01.1 h01.2 p.pos.le
  have hB := tendsto_integral_bounded_positive_power hmS hqS hrS hqSb hrpow hvalS
  refine ⟨hB, ?_⟩
  let mu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s
  let : IsFiniteMeasure (volume.restrict (Ioo a s)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure mu := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure U).prod (volume.restrict (Ioo a s))))
  obtain ⟨q, hq, hcq, _, _, _, _, hqdt⟩ :=
    exists_joint_cutoff_through_terminal hcU hac hsi phi hphi hsphi hbottom
  let qP := fun y : PParabolic.Space n × ℝ => q y^p.val
  have hqP : ContDiff ℝ 1 qP := hq.rpow_const_of_le (by simpa only [Nat.cast_one] using p.one_lt.le)
  have hcqP : HasCompactSupport qP := hcq.rpow_const p.pos.ne'
  have hdq : Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative qP) :=
    (hqP.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hsdq : tsupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative qP) ⊆ tsupport qP := tsupport_fderiv_apply_subset ℝ (0,1)
  have hcdq : HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative qP) := hcqP.of_isClosed_subset isClosed_closure hsdq
  obtain ⟨Bq, hBq⟩ := hdq.norm.bddAbove_range_of_hasCompactSupport hcdq.norm
  have hderEq : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative qP =ᵐ[mu]
      (fun y => deriv (fun t => phi (y.1,t)^p.val) y.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with y ht
    exact (testTimeDerivative_eq_deriv_section_C1 hqP y.1 y.2).trans (hqdt y.1 y.2 ht p.val)
  have hderM : AEStronglyMeasurable (fun y => deriv (fun t => phi (y.1,t)^p.val) y.2) mu :=
    hdq.aestronglyMeasurable.congr hderEq
  have hderB : ∀ᵐ y ∂mu, ‖deriv (fun t => phi (y.1,t)^p.val) y.2‖ ≤ Bq := by
    filter_upwards [hderEq] with y hy
    rw [← hy]
    exact hBq (mem_range_self y)
  have hmu : mu ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono Subset.rfl (Ioo_subset_Ioo_right hsi.2.le)
  exact tendsto_integral_bounded_positive_power
    (fun j => (hseqMem j).aestronglyMeasurable.mono_measure hmu) hderM
    (fun j => ae_mono hmu (hRange j)) hderB hrpow (ae_mono hmu hae)


/-- The actual local time-power integrand is dominated by the original source
cutoff loss, retaining the complete p coefficient and the full source power. -/
private theorem norm_time_power_integrand_le {n : ℕ} (p : PParabolic.Exponent) (hp : 2 ≤ p.val)
    {a c eps : ℝ} (phi : PParabolic.Space n × ℝ → ℝ)
    (hphi : ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c))
    (y : PParabolic.Space n × ℝ) (ht : y.2 ∈ Ioo a c) (hphi0 : 0 ≤ phi y) (hphi1 : phi y ≤ 1)
    (z : ℝ) (hz : 1 ≤ z) :
    ‖z^(1+eps)*deriv (fun t => phi (y.1,t)^p.val) y.2‖ ≤
      p.val*(z^(p.val-1+eps)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|) := by
  have hdiff : DifferentiableAt ℝ phi y := (hphi.differentiableOn (by norm_num)).differentiableAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, ht⟩)
  have hd := hdiff.hasFDerivAt.comp_hasDerivAt y.2
    (HasDerivAt.prodMk (hasDerivAt_const y.2 y.1) (hasDerivAt_id y.2))
  have hder : deriv (fun t => phi (y.1,t)^p.val) y.2 =
      (p.val*phi y^(p.val-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y := by
    have hderiv := (hd.rpow_const (p := p.val) (Or.inr p.one_lt.le)).deriv
    change deriv (fun t => phi (y.1,t)^p.val) y.2 =
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y*p.val*phi y^(p.val-1) at hderiv
    rw [hderiv]
    ring
  have hcp : 0 ≤ phi y^(p.val-1) := Real.rpow_nonneg hphi0 _
  have hcp1 : phi y^(p.val-1) ≤ 1 := Real.rpow_le_one hphi0 hphi1 (sub_nonneg.mpr p.one_lt.le)
  have hzp : 0 ≤ z^(1+eps) := Real.rpow_nonneg (zero_le_one.trans hz) _
  have hzpow : z^(1+eps) ≤ z^(p.val-1+eps) :=
    Real.rpow_le_rpow_of_exponent_le hz (by linarith only [hp])
  rw [norm_mul, Real.norm_of_nonneg hzp, hder, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg p.pos.le hcp)]
  calc
    _ ≤ z^(1+eps)*(p.val*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcp1 p.pos.le)
          (abs_nonneg _) |>.trans_eq (by rw [mul_one])) hzp
    _ ≤ z^(p.val-1+eps)*(p.val*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|) :=
      mul_le_mul_of_nonneg_right hzpow (mul_nonneg p.pos.le (abs_nonneg _))
    _ = _ := by ring


/-- Local C1 regularity on the original open time slab identifies the actual
physical time derivative with the literal derivative of every temporal section. -/
private theorem testTimeDerivative_eq_deriv_section_on {n : ℕ} {a c : ℝ}
    {q : PParabolic.Space n × ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (univ ×ˢ Ioo a c))
    (y : PParabolic.Space n × ℝ) (ht : y.2 ∈ Ioo a c) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y = deriv (fun t => q (y.1,t)) y.2 := by
  have hdiff := (hq.differentiableOn (by norm_num)).differentiableAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, ht⟩)
  have hd := hdiff.hasFDerivAt.comp_hasDerivAt y.2
    (HasDerivAt.prodMk (hasDerivAt_const y.2 y.1) (hasDerivAt_id y.2))
  exact hd.deriv.symm


theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.power_caccioppoli_after_steklov_passage (n : ℕ) (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (b T : ℝ)
      (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen D → PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g →
      ∀ U : Set (PParabolic.Space n), IsOpen U → IsCompact (closure U) → closure U ⊆ D →
      ∀ a c : ℝ, b < a → a < c → c < T → ∀ M : ℝ,
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 1 ≤ v y ∧ v y ≤ M) →
      ∀ eps : ℝ, 0 < eps → ∀ phi : PParabolic.Space n × ℝ → ℝ,
      ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c) →
      (∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ phi y ∧ phi y ≤ 1) →
      (∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U) →
      (∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), phi (x,t) = 0) →
      essSup (fun t => ∫⁻ x in U, ENNReal.ofReal
        (v (x,t) ^ (1+eps) * phi (x,t) ^ p.val)) (volume.restrict (Ioo a c)) +
        (∫⁻ y, ENNReal.ofReal (v y ^ (eps-1) * ‖g y‖ ^ p.val * phi y ^ p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ≤
        ENNReal.ofReal (C * (1+eps) ^ p.val / (min 1 eps) ^ p.val) *
          ∫⁻ y, ENNReal.ofReal (v y ^ (p.val-1+eps) *
            (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖ ^ p.val + |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|))
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c := by
  obtain ⟨C, hC, hpass⟩ := Wiener.LocalEnergy.Power.exists_power_steklov_passage_constant n _hn p hp
  -- Combine the truncated test, both limits, the time identity, and the mixed-flux error.
  -- Pass to h ↓ 0 and assemble the essential-supremum bound.
  refine ⟨3*C+3*p.val, by positivity, ?_⟩
  intro D b T v g hD H U hU hcU hUD a c hba hac hcT M hr eps heps phi hphi hphi01 hsphi hbottom
  let mux := PParabolic.FunctionSpaces.spatialMeasure U
  let nu := volume.restrict (Ioo a c)
  let omega := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c
  let E := fun y : PParabolic.Space n × ℝ => v y^(eps-1)*‖g y‖^p.val*phi y^p.val
  let P := fun y : PParabolic.Space n × ℝ => v y^(p.val-1+eps)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val
  let Q := fun y : PParabolic.Space n × ℝ => v y^(p.val-1+eps)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|
  let R := fun y : PParabolic.Space n × ℝ => v y^(p.val-1+eps)*
    (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|)
  let B := fun t : ℝ => ∫ x in U, v (x,t)^(1+eps)*phi (x,t)^p.val
  let F := fun t : ℝ => ∫ x, E (x,t) ∂mux
  let K := (3*C+3*p.val)*(1+eps)^p.val/(min 1 eps)^p.val
  have hK : 0 < K := div_pos
    (mul_pos (by positivity) (Real.rpow_pos_of_pos (by linarith only [heps]) _))
    (Real.rpow_pos_of_pos (lt_min zero_lt_one heps) _)
  by_cases hRinf : (∫⁻ y, ENNReal.ofReal (R y) ∂omega) = ⊤
  · change _ ≤ ENNReal.ofReal K*_
    rw [hRinf, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hK)]
    exact le_top
  let : IsFiniteMeasure mux := isFiniteMeasure_restrict.mpr
    (hcU.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure nu := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure omega := inferInstanceAs (IsFiniteMeasure (mux.prod nu))
  let : NeZero nu := ⟨by
    intro hz
    have hz' := Measure.restrict_eq_zero.mp hz
    rw [Real.volume_Ioo] at hz'
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hac)).ne' hz'⟩
  have hmem : ∀ᵐ y ∂omega, y ∈ PParabolic.spaceTimeCylinder U a c := by
    rw [show omega = volume.restrict (PParabolic.spaceTimeCylinder U a c) from Measure.prod_restrict U (Ioo a c)]
    exact ae_restrict_mem (hU.prod isOpen_Ioo).measurableSet
  have h01 : ∀ᵐ y ∂omega, 0 ≤ phi y ∧ phi y ≤ 1 := hmem.mono (fun y hy => hphi01 y hy)
  have hrl : ∀ᵐ y ∂omega, 1 ≤ v y ∧ v y ≤ M := ae_mono
    (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
      (fun _ ht => ⟨hba.trans ht.1, ht.2.trans hcT⟩)) hr
  have hEu := H.localEnergy U hU hcU hUD a c hba hac hcT
  obtain ⟨hphiM, hgradM, hdtM⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.cutoff_aestronglyMeasurable hU.measurableSet (hphi.of_le (by norm_num))
  obtain ⟨B0, _, hBoundary, _, hBbounds, hEi, hRi, _, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.source_power_integrability H hU hcU hUD
    hba hac hcT heps hr (hphi.of_le (by norm_num)) h01 hRinf
  have hE0 : ∀ᵐ y ∂omega, 0 ≤ E y := by
    filter_upwards [hrl, h01] with y hy hpy
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hy.1) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg hpy.1 _)
  have hP0 : ∀ᵐ y ∂omega, 0 ≤ P y := hrl.mono (fun _ hy =>
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hy.1) _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hQ0 : ∀ᵐ y ∂omega, 0 ≤ Q y := hrl.mono (fun _ hy =>
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hy.1) _) (abs_nonneg _))
  have hR0 : ∀ᵐ y ∂omega, 0 ≤ R y := hrl.mono (fun _ hy =>
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hy.1) _)
      (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)))
  have hVM := PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hEu.value_memLp.aestronglyMeasurable
    (hrl.mono fun _ hy => hy.1) (p.val-1+eps)
  have hPM : AEStronglyMeasurable P omega := hVM.mul
    ((Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hgradM.norm)
  have hQM : AEStronglyMeasurable Q omega := hVM.mul hdtM.norm
  have hPQ : Integrable (fun y => P y+Q y) omega := by
    apply hRi.congr
    filter_upwards with y
    dsimp only [P, Q]
    ring
  have hPi : Integrable P omega := hPQ.mono' hPM (by
    filter_upwards [hP0, hQ0] with y hp0 hq0
    rw [Real.norm_of_nonneg hp0]
    exact le_add_of_nonneg_right hq0)
  have hQi : Integrable Q omega := hPQ.mono' hQM (by
    filter_upwards [hP0, hQ0] with y hp0 hq0
    rw [Real.norm_of_nonneg hq0]
    exact le_add_of_nonneg_left hp0)
  let Ptot := ∫ y, P y ∂omega
  let Qtot := ∫ y, Q y ∂omega
  have hPtot0 : 0 ≤ Ptot := integral_nonneg_of_ae hP0
  have hQtot0 : 0 ≤ Qtot := integral_nonneg_of_ae hQ0
  have hPQint : Ptot+Qtot = ∫ y, R y ∂omega := by
    rw [← integral_add hPi hQi]
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [P, Q, R]
    ring
  let Rt := fun y : PParabolic.Space n × ℝ => v y^(1+eps)*deriv (fun t => phi (y.1,t)^p.val) y.2
  have hphiPower : ContDiffOn ℝ 1 (fun y => phi y^p.val) (univ ×ˢ Ioo a c) :=
    (hphi.of_le (by norm_num)).rpow_const_of_le (by simpa only [Nat.cast_one] using p.one_lt.le)
  have hPowerDt := (PParabolic.Regularity.Internal.LocalEnergy.Power.cutoff_aestronglyMeasurable hU.measurableSet hphiPower).2.2
  have hPowerDtEq : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) =ᵐ[omega]
      (fun y => deriv (fun t => phi (y.1,t)^p.val) y.2) := by
    filter_upwards [hmem] with y hy
    exact Wiener.LocalEnergy.Power.testTimeDerivative_eq_deriv_section_on hphiPower y hy.2
  have hRtM : AEStronglyMeasurable Rt omega :=
    ((hEu.value_memLp.aestronglyMeasurable.aemeasurable.pow_const (1+eps)).aestronglyMeasurable).mul
      (hPowerDt.congr hPowerDtEq)
  have hRtBound : ∀ᵐ y ∂omega, ‖Rt y‖ ≤ p.val*Q y := by
    filter_upwards [hmem, hrl] with y hy hvy
    exact Wiener.LocalEnergy.Power.norm_time_power_integrand_le p hp.le phi hphi y hy.2
      (hphi01 y hy).1 (hphi01 y hy).2 (v y) hvy.1
  have hRti : Integrable Rt omega := (hQi.const_mul p.val).mono' hRtM hRtBound
  have hPass := hpass D b T v g hD H U hU hcU hUD a c hba hac hcT M hr eps heps
    phi hphi hphi01 hsphi hbottom
  obtain ⟨hTests, hFluxErr, _, hSign, _, hTime, hMixed⟩ := hPass
  obtain ⟨seq, hseq, hseqt, hConvs⟩ := Wiener.LocalEnergy.Power.local_source_steklov_power_integrals_limit p H U hU hcU hUD
    hba hac hcT hr heps phi hphi hphi01 hsphi hbottom
  have hTerminalRaw : ∀ᵐ s ∂nu,
      (1+eps)⁻¹*B s+(eps/2)*(∫ y, E y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s) ≤
        C*eps^(1-p.val)*(∫ y, P y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s)+
          (1+eps)⁻¹*(∫ y, Rt y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s) := by
    filter_upwards [hTests, hFluxErr, hSign, hTime, hMixed, hConvs,
      ae_restrict_mem measurableSet_Ioo] with s htest hflux hsign htime hmix hconv hs
    let mus := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s
    let Es := ∫ y, E y ∂mus
    let Ps := ∫ y, P y ∂mus
    let Bh := fun h : ℝ => ∫ x in U, PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (x,s)^(1+eps)*phi (x,s)^p.val
    let Rh := fun h : ℝ => ∫ y, PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^(1+eps)*
      deriv (fun t => phi (y.1,t)^p.val) y.2 ∂mus
    let Dh := fun h : ℝ => ∫ y,
      inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun w => PParabolic.Equation.pFlux p (g w)) h y-PParabolic.Equation.pFlux p (g y))
        (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps h y) ∂mus
    obtain ⟨err, herr, hmixEvent⟩ := hmix
    have hleft : Tendsto (fun j => (1+eps)⁻¹*Bh (seq j)+(eps/2)*Es) atTop
        (𝓝 ((1+eps)⁻¹*B s+(eps/2)*Es)) := (hconv.1.const_mul (1+eps)⁻¹).add_const _
    have hright : Tendsto (fun j => C*eps^(1-p.val)*Ps+(1+eps)⁻¹*Rh (seq j)-err (seq j)-Dh (seq j))
        atTop (𝓝 (C*eps^(1-p.val)*Ps+(1+eps)⁻¹*(∫ y, Rt y ∂mus))) := by
      have hlim := (((hconv.2.const_mul (1+eps)⁻¹).const_add (C*eps^(1-p.val)*Ps)).sub
        (herr.comp hseqt)).sub (hflux.comp hseqt)
      simpa only [sub_zero, Function.comp_def, Rh, Dh, Rt, mus] using hlim
    apply le_of_tendsto_of_tendsto hleft hright
    filter_upwards [hseqt.eventually hmixEvent] with j hj
    let h := seq j
    obtain ⟨hLi, hAi, hOi, _, _, _, _, _⟩ := htest h (hseq j).1 (hseq j).2
    have hsgn := hsign h (hseq j).1 (hseq j).2
    change (∫ y, deriv (fun t => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,t)) y.2*phi y^p.val*
      PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^eps + inner ℝ
        (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun w => PParabolic.Equation.pFlux p (g w)) h y)
        (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps h y) ∂mus) ≤ 0 at hsgn
    rw [integral_add hLi hAi] at hsgn
    have htimeEq : (∫ y, deriv (fun t => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,t)) y.2*phi y^p.val*
        PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^eps ∂mus) = (1+eps)⁻¹*Bh h-(1+eps)⁻¹*Rh h := by
      calc
        _ = ∫ y, deriv (fun t => PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h (y.1,t)) y.2*
            PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovValue v h y^eps*phi y^p.val ∂mus := by
          apply integral_congr_ae
          filter_upwards with y
          ring
        _ = _ := htime h (hseq j).1 (hseq j).2
    have hdiff : Dh h = (∫ y, inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun w => PParabolic.Equation.pFlux p (g w)) h y)
        (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps h y) ∂mus)-
        (∫ y, inner ℝ (PParabolic.Equation.pFlux p (g y)) (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps h y) ∂mus) := by
      calc
        _ = ∫ y, inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Power.forwardSteklovGradient (fun w => PParabolic.Equation.pFlux p (g w)) h y)
              (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps h y)-
            inner ℝ (PParabolic.Equation.pFlux p (g y)) (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps h y) ∂mus := by
          apply integral_congr_ae
          filter_upwards with y
          exact inner_sub_left _ _ _
        _ = _ := integral_sub hAi hOi
    change (eps/2)*Es-C*eps^(1-p.val)*Ps+err h ≤
      (∫ y, inner ℝ (PParabolic.Equation.pFlux p (g y)) (PParabolic.Regularity.Internal.LocalEnergy.Power.steklovPowerTestGradient p v g phi eps h y) ∂mus) at hj
    change (1+eps)⁻¹*Bh h+(eps/2)*Es ≤ C*eps^(1-p.val)*Ps+(1+eps)⁻¹*Rh h-err h-Dh h
    linarith only [hsgn, htimeEq, hdiff, hj]
  have hFi : Integrable F nu := hEi.integral_prod_right
  have hFinterval : IntervalIntegrable F volume a c :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (f := F) hac.le).mpr hFi
  have hF0 : ∀ᵐ t ∂nu, 0 ≤ F t := by
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hE0] with t ht
    exact integral_nonneg_of_ae ht
  have hF0cc : ∀ᵐ t ∂volume.restrict (Icc a c), 0 ≤ F t :=
    ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc hF0
  have hTerminal : ∀ᵐ s ∂nu, B s/(1+eps)+(eps/2)*(∫ t in a..s, F t) ≤
      C*eps^(1-p.val)*Ptot+(p.val/(1+eps))*Qtot := by
    filter_upwards [hTerminalRaw, ae_restrict_mem measurableSet_Ioo] with s ht hs
    let mus := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a s
    have hmu : mus ≤ omega := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono Subset.rfl (Ioo_subset_Ioo_right hs.2.le)
    have hPpref : (∫ y, P y ∂mus) ≤ Ptot := integral_mono_measure hmu hP0 hPi
    have hRpref : (∫ y, Rt y ∂mus) ≤ p.val*Qtot := by
      have hnormLE : ∀ᵐ y ∂mus, Rt y ≤ p.val*Q y := by
        filter_upwards [ae_mono hmu hRtBound] with y hy
        have hnorm : Rt y ≤ ‖Rt y‖ := by simpa only [Real.norm_eq_abs] using le_abs_self (Rt y)
        exact hnorm.trans hy
      have hle := integral_mono_ae (hRti.mono_measure hmu) ((hQi.mono_measure hmu).const_mul p.val) hnormLE
      rw [integral_const_mul] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (integral_mono_measure hmu hQ0 hQi) p.pos.le)
    have hprefix : (∫ t in a..s, F t) = ∫ y, E y ∂mus := by
      rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
      exact (integral_prod_symm E (hEi.mono_measure hmu)).symm
    have hbound := ht.trans (add_le_add
      (mul_le_mul_of_nonneg_left hPpref (mul_nonneg hC.le (Real.rpow_nonneg heps.le _)))
      (mul_le_mul_of_nonneg_left hRpref (inv_nonneg.mpr (by linarith only [heps]))))
    calc
      _ = (1+eps)⁻¹*B s+(eps/2)*(∫ y, E y ∂mus) := by rw [hprefix]; ring
      _ ≤ C*eps^(1-p.val)*Ptot+(1+eps)⁻¹*(p.val*Qtot) := hbound
      _ = _ := by ring
  have hReal0 := PParabolic.Regularity.Internal.LocalEnergy.Power.terminal_power_energy_add_le hac hp.le heps hC.le hPtot0 hQtot0 hFinterval hF0cc
    (hBbounds.mono fun _ ht => ht.1) hTerminal
  have hFfull : (∫ t in a..c, F t) = ∫ y, E y ∂omega := by
    rw [intervalIntegral.integral_of_le hac.le, integral_Ioc_eq_integral_Ioo]
    exact (integral_prod_symm E hEi).symm
  have hReal : essSup B nu+(∫ y, E y ∂omega) ≤ K*(∫ y, R y ∂omega) := by
    calc
      _ = essSup B nu+(∫ t in a..c, F t) := by rw [hFfull]
      _ ≤ (3*C+3*p.val)*((1+eps)^p.val/(min 1 eps)^p.val)*(Ptot+Qtot) := hReal0
      _ = _ := by rw [hPQint]; dsimp only [K]; ring
  have hBoundary0 : ∀ᵐ y ∂omega, 0 ≤ v y^(1+eps)*phi y^p.val := by
    filter_upwards [hrl, h01] with y hy hpy
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hy.1) _) (Real.rpow_nonneg hpy.1 _)
  have hBoundarySlices : ∀ᵐ t ∂nu,
      Integrable (fun x => v (x,t)^(1+eps)*phi (x,t)^p.val) mux ∧
        (∀ᵐ x ∂mux, 0 ≤ v (x,t)^(1+eps)*phi (x,t)^p.val) := by
    filter_upwards [hBoundary.prod_left_ae, PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hBoundary0] with t hi hn
    exact ⟨hi, hn⟩
  have hBupper : ∀ᵐ t ∂nu, B t ≤ B0 := hBbounds.mono (fun t ht => by
    have hnorm : B t ≤ ‖B t‖ := by simpa only [Real.norm_eq_abs] using le_abs_self (B t)
    exact hnorm.trans ht.2)
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.EnergyPassage.extended_energy_bound_of_real hBoundarySlices hBupper hEi hE0 hRi hR0 hK.le hReal

end Wiener.LocalEnergy.Power
