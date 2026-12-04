/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Degenerate.ColdTailMoment
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
import PParabolic.Regularity.Singular.Necessity.ExcessShiftSmoothing
import PParabolic.Regularity.Singular.GoodBottomComparisonSource
import PParabolic.Equation.Weak.Affine.AddConstant
import PParabolic.Regularity.Moser.Cutoff.Product
import PParabolic.Regularity.Entropy.Calculus.Holder
import PParabolic.Regularity.Degenerate.Cold.NegativeEnergy
import PParabolic.Regularity.Degenerate.PositiveLevelPersistence
import PParabolic.Regularity.Power.Distribution
import PParabolic.Regularity.Degenerate.Cold.SeedMoment
import PParabolic.Regularity.Degenerate.Cold.ReverseHolder
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Degenerate

local notation3 "coldTail" => (fun {n : ℕ} (p sigma : ℝ) (u : PParabolic.Space n × ℝ → ℝ) =>
  ∀ k : ℝ, (8 : ℝ)^(1/sigma) ≤ k →
    ∀ᵐ t ∂volume.restrict (Ioo 0 ((2 : ℝ)^p)),
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ 8*k^(1+sigma) < u (x,t)} ≤
        ENNReal.ofReal (8*k^(-sigma))*volume (PParabolic.euclideanBall (n := n) 2))

local notation3 "coldMoment" => (fun {n : ℕ} (v : PParabolic.Space n × ℝ → ℝ) (R S q : ℝ) =>
  ∫ z in PParabolic.euclideanBall R ×ˢ Ioo 0 S, (v z)^q)


local notation3 "coldLocalL2Path" => (fun {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) =>
  ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) → closure E ⊆ D →
    ∀ t ∈ Ico a b,
      MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
      Tendsto (fun tau => eLpNorm (fun x => v (x,tau)-v (x,t)) 2
        (volume.restrict E)) (𝓝[Ico a b] t) (𝓝 0))

-- exponent selection, finite-measure power comparison,
-- literal affine pullback, reverse Holder, affine Jacobian, time restriction.
private theorem cold_selected_moment_exponent (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (sigma : ℝ) (hsigma : 0 < sigma)
    (q : ℝ) (hq : p.val-2 < q) :
    ∃ M : ℕ, p.val-2 < p.val-2+(1+p.val/n)^(-(M : ℝ)-1)*(q-p.val+2) ∧
      p.val-2+(1+p.val/n)^(-(M : ℝ)-1)*(q-p.val+2) <
        p.val-2+sigma/(2+2*sigma)*(1+p.val/n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hg : 1 < 1+p.val/n := by
    have h := div_pos (by linarith only [hp] : 0 < p.val) hn0
    linarith only [h]
  have hg0 : 0 < 1+p.val/n := by linarith only [hg]
  have hq0 : 0 < q-p.val+2 := by linarith only [hq]
  have hd : 0 < sigma/(2+2*sigma)*(1+p.val/n) := by positivity
  have hbase0 : 0 < (1+p.val/n)⁻¹ := inv_pos.mpr hg0
  have hbase1 : (1+p.val/n)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hg
  have hlim : Tendsto (fun j : ℕ => ((1+p.val/n)⁻¹)^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
      rw [Real.norm_eq_abs, abs_of_pos hbase0]
      exact hbase1)
  have hlim' := (hlim.mul_const ((1+p.val/n)⁻¹*(q-p.val+2)))
  have hsmall : ∀ᶠ j : ℕ in atTop,
      ((1+p.val/n)⁻¹)^j*((1+p.val/n)⁻¹*(q-p.val+2)) <
        sigma/(2+2*sigma)*(1+p.val/n) := by
    exact (tendsto_order.1 (by simpa only [zero_mul] using hlim')).2 _ hd
  obtain ⟨M,hM⟩ := hsmall.exists
  have hpow : (1+p.val/n)^(-(M : ℝ)-1) =
      ((1+p.val/n)⁻¹)^M*(1+p.val/n)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hg0, Real.rpow_neg hg0.le,
      Real.rpow_natCast, Real.rpow_neg_one, inv_pow]
  refine ⟨M, ?_, ?_⟩
  · have hpos := mul_pos (Real.rpow_pos_of_pos hg0 (-(M : ℝ)-1)) hq0
    linarith only [hpos]
  · rw [hpow]
    linarith only [hM]

private theorem cold_inner_time_gt_two (p : PParabolic.Exponent) (hp : 2 < p.val) :
    2 < (3/2 : ℝ)^p.val := by
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3/2) hp
  norm_num [Real.rpow_two] at h
  linarith only [h]


-- The source's boundedness gives genuine integrability before real integrals are compared.

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_shifted_power_integrable {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G)
    (R S q : ℝ) (hR : R ≤ 8) (hS : S ≤ (2 : ℝ)^p.val) (hq : 0 ≤ q) :
    IntegrableOn (fun z => (u z+1)^q) (PParabolic.euclideanBall R ×ˢ Ioo 0 S) := by
  have hQ : PParabolic.euclideanBall (n := n) R ×ˢ Ioo 0 S ⊆
      PParabolic.euclideanBall 8 ×ˢ Ioo 0 ((2 : ℝ)^p.val) := by
    intro z hz
    exact ⟨lt_of_lt_of_le hz.1 hR, hz.2.1, hz.2.2.trans_le hS⟩
  let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo 0 S)) :=
    isFiniteMeasure_restrict.mpr
      (((PParabolic.Analysis.isBounded_euclideanBall R).prod ((isCompact_Icc : IsCompact (Icc (0 : ℝ) S)).isBounded.subset Ioo_subset_Icc_self)).measure_lt_top.ne)
  obtain ⟨L,hL⟩ := hu.2.1
  have hL' := hL.filter_mono (ae_mono (Measure.restrict_mono hQ le_rfl))
  have hm := hu.1.1.1.mono_measure (Measure.restrict_mono hQ le_rfl)
  have hpow : AEStronglyMeasurable (fun z => (u z+1)^q)
      (volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo 0 S)) :=
    ((hm.aemeasurable.add_const 1).pow_const q).aestronglyMeasurable
  apply (integrable_const ((max L 0+1)^q)).mono' hpow
  filter_upwards [hL'] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith only [hz.1]) q)]
  exact Real.rpow_le_rpow (by linarith only [hz.1])
    (by linarith only [hz.2, le_max_left L 0]) hq

-- the literal space/time map and its Jacobian.

private theorem cold_moment_affine {n : ℕ} (v : PParabolic.Space n × ℝ → ℝ)
    (p lambda R S q : ℝ) (hlambda : 0 < lambda) :
    coldMoment (fun z => v (lambda • z.1, lambda^p*z.2)) R S q =
      (lambda^((n : ℝ)+p))⁻¹*coldMoment v (lambda*R) (lambda^p*S) q := by
  have htime : 0 < lambda^p := Real.rpow_pos_of_pos hlambda p
  have h := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpaceTime_cylinder (n := n) 0 0 hlambda htime
    R 0 S (fun z => (v z)^q)
  have hj : lambda^n*lambda^p = lambda^((n : ℝ)+p) := by
    rw [Real.rpow_add hlambda, Real.rpow_natCast]
  simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod,
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime,
    zero_add, mul_zero, sub_zero, PParabolic.FunctionSpaces.quantitativePhysicalBall, PParabolic.euclideanBall, hj] using h

private theorem cold_fixed_inner_change_of_variables {n : ℕ}
    (v : PParabolic.Space n × ℝ → ℝ) (p q : ℝ) :
    coldMoment v (3/2) ((3/2 : ℝ)^p) q =
      (7/8 : ℝ)^((n : ℝ)+p)*
        coldMoment (fun z : PParabolic.Space n × ℝ => v ((7/8 : ℝ) • z.1, (7/8 : ℝ)^p*z.2))
          (12/7) ((12/7 : ℝ)^p) q := by
  have ht : (7/8 : ℝ)^p*(12/7 : ℝ)^p = (3/2 : ℝ)^p := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 7/8) (by norm_num : (0 : ℝ) ≤ 12/7)]
    norm_num
  have h := cold_moment_affine v p (7/8) (12/7) ((12/7 : ℝ)^p) q (by norm_num)
  norm_num only [show (7/8 : ℝ)*(12/7) = 3/2 by norm_num, ht] at h
  dsimp only
  rw [h, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 7/8) _).ne', one_mul]


-- Constant shift in the actual raw PDE class, on the same open cylinder.

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_raw_add_const {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a b) u G) (k : ℝ) :
    PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a b) (fun z => u z+k) G := by
  refine ⟨⟨h.1.1.add aestronglyMeasurable_const, h.1.2.1, ?_⟩, ?_⟩
  · intro E hE hc c d hcd hsub
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded (h := (h.1.2.2 E hE hc c d hcd hsub))
      (hc.isBounded.subset subset_closure) k)
  · intro phi hphi
    have he := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_add_const (p := p) u G phi k
    simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod] at he
    rw [he]
    exact h.2 phi hphi

-- Full Sobolev profiles and their unchanged dual derivative survive the shift.
-- Uses the constant and derivative identities for excess-shift smoothing.

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_paths_add_const {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {hp : 2*(n : ℝ)/((n : ℝ)+2) < p.val} {A : Set (PParabolic.Space n)} {b T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hp A b T u G) (k : ℝ) :
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hp A b T (fun z => u z+k) G := by
  intro D ho hb hc hDA a c hba hac hcT
  obtain ⟨P,z,d,hfull,hshare⟩ := hu D ho hb hc hDA a c hba hac hcT
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨aS,haS,hgrad⟩ := PParabolic.Regularity.Internal.Necessity.exists_constant_sobolev_class_source p ho k
  let av : PParabolic.FunctionSpaces.ValueLp D := PParabolic.Analysis.Internal.Analysis.constantThreshold k
  have hav : (av : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => k) :=
    PParabolic.Analysis.Internal.Analysis.coeFn_constantThreshold k
  let P' := P + ContinuousMap.const _ av
  let z' := fun t => z t+aS
  have hP (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) :
      (P' t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => P t x+k) := by
    filter_upwards [Lp.coeFn_add (P t) av, hav] with x hx hy
    change (P t+av : PParabolic.FunctionSpaces.ValueLp D) x = _
    rw [hx,Pi.add_apply,hy]
  have hzgrad (t : PParabolic.FunctionSpaces.Evolution.Time a c) : (z' t).val.snd = (z t).val.snd := by
    change (z t).val.snd+aS.val.snd = _
    rw [hgrad,add_zero]
  refine ⟨P',z',d,⟨hfull.1.add (memLp_const aS),hfull.2.1,?_,?_⟩,?_⟩
  · filter_upwards [hfull.2.2.1] with t ht
    filter_upwards [Lp.coeFn_add (z t).val.fst aS.val.fst,
      ht,haS,hP (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hy hz hPx
    change ((z t).val.fst+aS.val.fst : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x = _
    rw [hx,Pi.add_apply,hy,hz]
    exact hPx.symm
  · exact PParabolic.Regularity.Internal.Necessity.distributional_derivative_add_const_source
      hn p ho hb hp hac P av d hfull.2.2.2
  · filter_upwards [hshare] with t ht
    constructor
    · filter_upwards [ht.1,hP (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hy
      change u (x,t.val)+k = (P' (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.Space n → ℝ) x
      rw [hy]
      exact congrArg (fun a : ℝ => a+k) hx
    · rw [hzgrad]
      exact ht.2


-- The fixed affine composition preserves every local continuous L2 path,
-- including the initial trace; no product-AE representative is substituted.

private theorem cold_fixed_scaled_l2_path {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} (hp : 2 < p.val) {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G) :
    coldLocalL2Path (PParabolic.euclideanBall (n := n) 2) 0 ((2 : ℝ)^p.val)
      (fun z : PParabolic.Space n × ℝ => u ((7/8 : ℝ) • z.1, (7/8 : ℝ)^p.val*z.2)+1) := by
  have hl : (0 : ℝ) < 7/8 := by norm_num
  have htau : 0 < (7/8 : ℝ)^p.val := Real.rpow_pos_of_pos hl _
  have htau1 : (7/8 : ℝ)^p.val ≤ 1 := by
    calc
      _ ≤ (1 : ℝ)^p.val := Real.rpow_le_rpow hl.le (by norm_num) (by linarith only [hp])
      _ = 1 := Real.one_rpow _
  have hpre : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) (7/8) ⁻¹' PParabolic.euclideanBall (21/8) =
      PParabolic.euclideanBall 3 := by
    simpa only [PParabolic.FunctionSpaces.quantitativePhysicalBall,sub_zero,show (7/8 : ℝ)*3 = 21/8 by norm_num,
      PParabolic.euclideanBall] using PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball (0 : PParabolic.Space n) hl 3
  have htime (t : ℝ) (ht : t ∈ Ico 0 ((2 : ℝ)^p.val)) :
      (7/8 : ℝ)^p.val*t ∈ Ico 0 ((2 : ℝ)^p.val) := by
    refine ⟨mul_nonneg htau.le ht.1,?_⟩
    have hle : (7/8 : ℝ)^p.val*t ≤ t := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right htau1 ht.1
    exact hle.trans_lt ht.2
  intro E _ho _hc hE t ht
  have hm := (hu.2.2.2 (21/8) (by norm_num) (by norm_num)
    ((7/8 : ℝ)^p.val*t) (htime t ht)).1
  have hm' := (PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff (0 : PParabolic.Space n) hl
    (PParabolic.euclideanBall (21/8)) (fun x => u (x,(7/8 : ℝ)^p.val*t)) 2).2 hm
  rw [hpre] at hm'
  have hmpull : MemLp (fun x => u ((7/8 : ℝ) • x,(7/8 : ℝ)^p.val*t)) 2
      (volume.restrict (PParabolic.euclideanBall (n := n) 3)) := by
    simpa only [Function.comp_def, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, zero_add] using hm'
  let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) 3)) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) 3).measure_lt_top.ne
  have hsub : E ⊆ PParabolic.euclideanBall (n := n) 3 := by
    intro x hx
    change PParabolic.spatialLength x < 3
    have hx2 : PParabolic.spatialLength x < 2 := hE (subset_closure hx)
    exact hx2.trans_le (by norm_num)
  have hmem := (hmpull.add (memLp_const (1 : ℝ))).mono_measure
    (Measure.restrict_mono hsub le_rfl)
  refine ⟨hmem,?_⟩
  have htend : Tendsto (fun tau : ℝ => (7/8 : ℝ)^p.val*tau)
      (𝓝[Ico 0 ((2 : ℝ)^p.val)] t) (𝓝[Ico 0 ((2 : ℝ)^p.val)] ((7/8 : ℝ)^p.val*t)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨((continuous_const.mul continuous_id).tendsto t).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with tau htau'
    exact htime tau htau'
  have hlim := ((hu.2.2.2 (21/8) (by norm_num) (by norm_num)
    ((7/8 : ℝ)^p.val*t) (htime t ht)).2).comp htend
  let J : ℝ≥0∞ := ENNReal.ofReal (((7/8 : ℝ)^n)⁻¹)^(1/(2 : ℝ≥0∞).toReal)
  have hJ : J ≠ (∞ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 1/(2 : ℝ≥0∞).toReal) ENNReal.ofReal_ne_top
  have heq (tau : ℝ) :
      eLpNorm (fun x => (u ((7/8 : ℝ) • x,(7/8 : ℝ)^p.val*tau)+1)-
        (u ((7/8 : ℝ) • x,(7/8 : ℝ)^p.val*t)+1)) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) 3)) =
        J*eLpNorm (fun x => u (x,(7/8 : ℝ)^p.val*tau)-u (x,(7/8 : ℝ)^p.val*t)) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) (21/8))) := by
    have hf : (fun x => (u ((7/8 : ℝ) • x,(7/8 : ℝ)^p.val*tau)+1)-
        (u ((7/8 : ℝ) • x,(7/8 : ℝ)^p.val*t)+1)) =
        (fun x => u (x,(7/8 : ℝ)^p.val*tau)-u (x,(7/8 : ℝ)^p.val*t)) ∘
          PParabolic.Equation.LocalEnergy.Scaling.affineSpace 0 (7/8) := by
      funext x
      simp only [Function.comp_apply, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, zero_add, add_sub_add_right_eq_sub]
    rw [hf,← hpre,PParabolic.Equation.Internal.LocalEnergy.Scaling.eLpNorm_affineSpace (0 : PParabolic.Space n) hl]
  have hlim3 := ENNReal.Tendsto.const_mul hlim
    (Or.inr hJ : (0 : ℝ≥0∞) ≠ 0 ∨ J ≠ (∞ : ℝ≥0∞))
  simp only [mul_zero] at hlim3
  have hlimphys : Tendsto (fun tau : ℝ => J*eLpNorm
      (fun x => u (x,(7/8 : ℝ)^p.val*tau)-u (x,(7/8 : ℝ)^p.val*t)) 2
      (volume.restrict (PParabolic.euclideanBall (n := n) (21/8))))
      (𝓝[Ico 0 ((2 : ℝ)^p.val)] t) (𝓝 0) := by
    simpa only [Function.comp_apply,PParabolic.euclideanBall] using hlim3
  have hlim3' : Tendsto (fun tau : ℝ =>
      eLpNorm (fun x => (u ((7/8 : ℝ) • x,(7/8 : ℝ)^p.val*tau)+1)-
        (u ((7/8 : ℝ) • x,(7/8 : ℝ)^p.val*t)+1)) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) 3)))
      (𝓝[Ico 0 ((2 : ℝ)^p.val)] t) (𝓝 0) := by
    simpa only [heq] using hlimphys
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim3'
    (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))


-- All PDE, full energy, initial/local trace and order inputs for reverse Holder
-- are transported through the source's actual fixed affine map.

private theorem cold_fixed_scaled_data {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} (hp : 2 < p.val) {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G) :
    let w := fun z : PParabolic.Space n × ℝ => u ((7/8 : ℝ) • z.1, (7/8 : ℝ)^p.val*z.2)+1
    let H := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 0 (7/8) ((7/8 : ℝ)^p.val) 1 G
    PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 ((2 : ℝ)^p.val)) w H ∧
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
      (PParabolic.euclideanBall (n := n) 2) 0 ((2 : ℝ)^p.val) w H ∧
    coldLocalL2Path (PParabolic.euclideanBall (n := n) 2) 0 ((2 : ℝ)^p.val) w ∧
    (∃ L : ℝ, ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 ((2 : ℝ)^p.val)), 1 ≤ w z ∧ w z ≤ L) := by
  have hl : (0 : ℝ) < 7/8 := by norm_num
  have htau : 0 < (7/8 : ℝ)^p.val := Real.rpow_pos_of_pos hl _
  have hT : 0 < (2 : ℝ)^p.val := Real.rpow_pos_of_pos (by norm_num) _
  have htau1 : (7/8 : ℝ)^p.val ≤ 1 := by
    calc
      _ ≤ (1 : ℝ)^p.val := Real.rpow_le_rpow hl.le (by norm_num) (by linarith only [hp])
      _ = 1 := Real.one_rpow _
  have hwindow : (7/8 : ℝ)^p.val*(2 : ℝ)^p.val ≤ (2 : ℝ)^p.val := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right htau1 hT.le
  have hball : PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (4*(7/8)) ⊆ PParabolic.euclideanBall 8 := by
    intro x hx
    change PParabolic.spatialLength (x-0) < 4*(7/8 : ℝ) at hx
    change PParabolic.spatialLength x < 8
    rw [sub_zero] at hx
    linarith only [hx]
  have ht0 : (0 : ℝ) ∈ Ico 0 ((2 : ℝ)^p.val) := ⟨le_rfl,hT⟩
  obtain ⟨hraw4,_hphysical,_htraces⟩ := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.affine_window_adapter (hu := hu) hp 0 (7/8) 1 0
    ((2 : ℝ)^p.val) hl zero_lt_one hT ht0 hball (by
      simpa only [zero_add,Real.one_rpow,one_mul,mul_comm] using hwindow))
  simp only [Real.one_rpow,one_mul] at hraw4
  have hrawshift := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_raw_add_const hraw4 1
  have h24 : PParabolic.euclideanBall (n := n) 2 ⊆ PParabolic.euclideanBall 4 := by
    intro x hx
    change PParabolic.spatialLength x < 4
    have h : PParabolic.spatialLength x < 2 := hx
    linarith only [h]
  have hraw2 := hrawshift.restrict_open (Set.prod_mono h24 subset_rfl)
    ((PParabolic.Analysis.isOpen_euclideanBall 2).prod isOpen_Ioo)
  have hpaths4 := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.affine_local_source_energy_paths (hu := hu) hp 0 0 ht0 hl htau zero_lt_one hball
    (B := (2 : ℝ)^p.val) (by simpa only [zero_add] using hwindow))
  have hshiftpaths := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_paths_add_const hpaths4 1
  have hpaths2 : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
      (PParabolic.euclideanBall (n := n) 2) 0 ((2 : ℝ)^p.val)
      (fun z => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 0 (7/8) ((7/8 : ℝ)^p.val) 1 u z+1)
      (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 0 (7/8) ((7/8 : ℝ)^p.val) 1 G) := by
    intro D ho hb hc hD2 a b ha hab hbT
    exact hshiftpaths D ho hb hc (hD2.trans h24) a b ha hab hbT
  refine ⟨?_,?_,cold_fixed_scaled_l2_path hp hu,?_⟩
  · simpa only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,inv_one,one_mul,zero_add] using hraw2
  · simpa only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,inv_one,one_mul,zero_add] using hpaths2
  · obtain ⟨L,hL⟩ := hu.2.1
    let D := PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) ((7/8)*2)
    let I := Ioo (0+(7/8 : ℝ)^p.val*0) (0+(7/8 : ℝ)^p.val*(2 : ℝ)^p.val)
    have hcover : D ×ˢ I ⊆ PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo 0 ((2 : ℝ)^p.val) := by
      intro z hz
      have hx : PParabolic.spatialLength z.1 < (7/8 : ℝ)*2 := by
        simpa only [D,PParabolic.FunctionSpaces.quantitativePhysicalBall,sub_zero,Set.mem_ofPred_eq] using hz.1
      refine ⟨by change PParabolic.spatialLength z.1 < 8; linarith only [hx],?_,?_⟩
      · simpa only [I,mul_zero,zero_add] using hz.2.1
      · exact hz.2.2.trans_le (by simpa only [zero_add] using hwindow)
    have hsource := hL.filter_mono (ae_mono (Measure.restrict_mono hcover le_rfl))
    have hprod : ∀ᵐ z ∂(volume.restrict D).prod (volume.restrict I), 0 ≤ u z ∧ u z ≤ L := by
      simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using hsource
    have hpull := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff (0 : PParabolic.Space n) 0 hl htau D I
      (fun z => 0 ≤ u z ∧ u z ≤ L)).2 hprod
    have hD : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) (7/8) ⁻¹' D = PParabolic.euclideanBall 2 :=
      PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball 0 hl 2
    have hI : PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 ((7/8 : ℝ)^p.val) ⁻¹' I = Ioo 0 ((2 : ℝ)^p.val) :=
      PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo 0 htau 0 ((2 : ℝ)^p.val)
    rw [hD,hI] at hpull
    refine ⟨L+1,?_⟩
    have hpull' : ∀ᵐ z ∂volume.restrict
        (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 ((2 : ℝ)^p.val)),
        0 ≤ u ((7/8 : ℝ) • z.1,(7/8 : ℝ)^p.val*z.2) ∧
        u ((7/8 : ℝ) • z.1,(7/8 : ℝ)^p.val*z.2) ≤ L := by
      simpa only [Measure.prod_restrict,← Measure.volume_eq_prod,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime,zero_add] using hpull
    filter_upwards [hpull'] with z hz
    exact ⟨by linarith only [hz.1],by linarith only [hz.2]⟩

private theorem cold_shifted_moment_nonneg {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G)
    (R S q : ℝ) (hR : R ≤ 8) (hS : S ≤ (2 : ℝ)^p.val) :
    0 ≤ coldMoment (fun z => u z+1) R S q := by
  obtain ⟨_L,hL⟩ := hu.2.1
  have hQ : PParabolic.euclideanBall (n := n) R ×ˢ Ioo 0 S ⊆
      PParabolic.euclideanBall 8 ×ˢ Ioo 0 ((2 : ℝ)^p.val) := by
    intro z hz
    exact ⟨lt_of_lt_of_le hz.1 hR,hz.2.1,hz.2.2.trans_le hS⟩
  have hnon := hL.filter_mono (ae_mono (Measure.restrict_mono hQ le_rfl))
  apply integral_nonneg_of_ae
  filter_upwards [hnon] with z hz
  exact Real.rpow_nonneg (by linarith only [hz.1]) q

-- v >= 1 compares the smaller exponent directly;
-- the affine outer time interval is contained in the seed cylinder.

private theorem cold_scaled_seed_comparison {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} (hp : 2 < p.val) {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G)
    (s r : ℝ) (hs : 0 ≤ s) (hsr : s ≤ r) :
    coldMoment (fun z : PParabolic.Space n × ℝ => u ((7/8 : ℝ) • z.1,(7/8 : ℝ)^p.val*z.2)+1)
        2 ((2 : ℝ)^p.val) s ≤
      ((7/8 : ℝ)^((n : ℝ)+p.val))⁻¹*
        coldMoment (fun z => u z+1) (7/4) ((2 : ℝ)^p.val) r := by
  have hl : (0 : ℝ) < 7/8 := by norm_num
  have htau1 : (7/8 : ℝ)^p.val ≤ 1 := by
    calc
      _ ≤ (1 : ℝ)^p.val := Real.rpow_le_rpow hl.le (by norm_num) (by linarith only [hp])
      _ = 1 := Real.one_rpow _
  have hwindow : (7/8 : ℝ)^p.val*(2 : ℝ)^p.val ≤ (2 : ℝ)^p.val := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right htau1
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) p.val).le
  have hiS := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_shifted_power_integrable hu (7/4) ((2 : ℝ)^p.val) s (by norm_num) le_rfl hs
  have hiR := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_shifted_power_integrable hu (7/4) ((2 : ℝ)^p.val) r (by norm_num) le_rfl
    (hs.trans hsr)
  obtain ⟨_L,hL⟩ := hu.2.1
  have hcover : PParabolic.euclideanBall (n := n) (7/4) ×ˢ Ioo 0 ((2 : ℝ)^p.val) ⊆
      PParabolic.euclideanBall 8 ×ˢ Ioo 0 ((2 : ℝ)^p.val) := by
    intro z hz
    refine ⟨?_,hz.2⟩
    have hx : PParabolic.spatialLength z.1 < 7/4 := hz.1
    change PParabolic.spatialLength z.1 < 8
    linarith only [hx]
  have hnon := hL.filter_mono (ae_mono (Measure.restrict_mono hcover le_rfl))
  have hshort : coldMoment (fun z => u z+1) (7/4) ((7/8 : ℝ)^p.val*(2 : ℝ)^p.val) s ≤
      coldMoment (fun z => u z+1) (7/4) ((2 : ℝ)^p.val) s := by
    apply setIntegral_mono_set hiS
    · filter_upwards [hnon] with z hz
      exact Real.rpow_nonneg (by linarith only [hz.1]) s
    · exact Eventually.of_forall (fun z hz => ⟨hz.1,hz.2.1,hz.2.2.trans_le hwindow⟩)
  have hpower : coldMoment (fun z => u z+1) (7/4) ((2 : ℝ)^p.val) s ≤
      coldMoment (fun z => u z+1) (7/4) ((2 : ℝ)^p.val) r := by
    apply integral_mono_ae hiS hiR
    filter_upwards [hnon] with z hz
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hz.1]) hsr
  have heq := cold_moment_affine (fun z => u z+1) p.val (7/8) 2 ((2 : ℝ)^p.val) s hl
  norm_num only [show (7/8 : ℝ)*2 = 7/4 by norm_num] at heq
  dsimp only at heq ⊢
  rw [heq]
  exact mul_le_mul_of_nonneg_left (hshort.trans hpower)
    (inv_nonneg.mpr (Real.rpow_nonneg hl.le _))

private theorem cold_unpower_bound {X Y a : ℝ} (ha : 0 < a) (hX : 0 ≤ X)
    (h : X^(1/a) ≤ Y) : X ≤ Y^a := by
  have h' := Real.rpow_le_rpow (Real.rpow_nonneg hX (1/a)) h ha.le
  have heq : (X^(1/a))^a = X := by
    rw [← Real.rpow_mul hX,one_div_mul_cancel ha.ne',Real.rpow_one]
  simpa only [heq] using h'

-- restrict the genuinely integrable physical q moment.

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_inner_time_restriction {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} (hp : 2 < p.val) {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G)
    (q : ℝ) (hq : 0 ≤ q) :
    IntegrableOn (fun z => (u z+1)^q) (PParabolic.euclideanBall (n := n) (3/2) ×ˢ Ioo 0 2) ∧
    coldMoment (fun z => u z+1) (3/2) 2 q ≤
      coldMoment (fun z => u z+1) (3/2) ((3/2 : ℝ)^p.val) q := by
  have htime : (3/2 : ℝ)^p.val ≤ (2 : ℝ)^p.val :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith only [hp])
  have hi := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_shifted_power_integrable hu (3/2) ((3/2 : ℝ)^p.val) q (by norm_num) htime hq
  have hsub : PParabolic.euclideanBall (n := n) (3/2) ×ˢ Ioo 0 2 ⊆
      PParabolic.euclideanBall (3/2) ×ˢ Ioo 0 ((3/2 : ℝ)^p.val) := by
    intro z hz
    exact ⟨hz.1,hz.2.1,hz.2.2.trans (Wiener.LocalEnergy.Degenerate.cold_inner_time_gt_two p hp)⟩
  refine ⟨hi.mono_set hsub,?_⟩
  apply setIntegral_mono_set hi
  · obtain ⟨_L,hL⟩ := hu.2.1
    have hcover : PParabolic.euclideanBall (n := n) (3/2) ×ˢ Ioo 0 ((3/2 : ℝ)^p.val) ⊆
        PParabolic.euclideanBall 8 ×ˢ Ioo 0 ((2 : ℝ)^p.val) := by
      intro z hz
      refine ⟨?_,hz.2.1,hz.2.2.trans_le htime⟩
      have hx : PParabolic.spatialLength z.1 < 3/2 := hz.1
      change PParabolic.spatialLength z.1 < 8
      linarith only [hx]
    have hnon := hL.filter_mono (ae_mono (Measure.restrict_mono hcover le_rfl))
    filter_upwards [hnon] with z hz
    exact Real.rpow_nonneg (by linarith only [hz.1]) q
  · exact Eventually.of_forall hsub

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_scaled_moment_iteration (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (sigma : ℝ) (hsigma : 0 < sigma)
    (q : ℝ) (hq0 : p.val-2 < q) (hq1 : q < p.val-1+p.val/n) :
    let delta := sigma/(2+2*sigma)
    let r := p.val-2+delta*(1+p.val/n)
    let gamma := 1+p.val/n
    ∃ (M : ℕ) (C : ℝ), 0 < C ∧
      let s := p.val-2+gamma^(-(M : ℝ)-1)*(q-p.val+2)
      p.val-2 < s ∧ s < r ∧
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G →
      coldTail p.val sigma u →
      let v := fun z => u z+1
      let w := fun z : PParabolic.Space n × ℝ => v ((7/8 : ℝ) • z.1, (7/8 : ℝ)^p.val*z.2)
      coldMoment v (7/4) ((2 : ℝ)^p.val) r ≤ C ∧
      coldMoment w 2 ((2 : ℝ)^p.val) s ≤ C ∧
      coldMoment w (12/7) ((12/7 : ℝ)^p.val) q ≤ C ∧
      coldMoment v (3/2) ((3/2 : ℝ)^p.val) q =
        (7/8 : ℝ)^((n : ℝ)+p.val)*coldMoment w (12/7) ((12/7 : ℝ)^p.val) q ∧
      2 < (3/2 : ℝ)^p.val ∧ coldMoment v (3/2) 2 q ≤ C := by
  obtain ⟨M,hslo,hsup⟩ := Wiener.LocalEnergy.Degenerate.cold_selected_moment_exponent n hn p hp sigma hsigma q hq0
  let r := p.val-2+sigma/(2+2*sigma)*(1+p.val/n)
  let s := p.val-2+(1+p.val/n)^(-(M : ℝ)-1)*(q-p.val+2)
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith only [hslo,hp]
  have ha : 0 < q-p.val+2 := by linarith only [hq0]
  have hb : 0 < s-p.val+2 := by dsimp only [s]; linarith only [hslo]
  obtain ⟨C0,hC0,hseed⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_seed_moment_constants n hn p hp sigma hsigma
  obtain ⟨Crh,hCrh,hrh⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_reverse_holder_constant n hn p hp q hq0 hq1 M
  let J : ℝ := (7/8 : ℝ)^((n : ℝ)+p.val)
  let Cs : ℝ := J⁻¹*C0
  let A : ℝ := Crh/(2-12/7 : ℝ)^((n : ℝ)+p.val)
  let Cq : ℝ := ((A*Cs)^(1/(s-p.val+2)))^(q-p.val+2)
  let C : ℝ := C0+Cs+Cq+J*Cq+1
  have hJ : 0 < J := Real.rpow_pos_of_pos (by norm_num) _
  have hCs : 0 < Cs := mul_pos (inv_pos.mpr hJ) hC0
  have hA : 0 < A := div_pos hCrh (Real.rpow_pos_of_pos (by norm_num) _)
  have hCq : 0 < Cq := Real.rpow_pos_of_pos
    (Real.rpow_pos_of_pos (mul_pos hA hCs) _) _
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨M,C,hC,hslo,hsup,?_⟩
  intro u G hu htail
  dsimp only
  let v := fun z => u z+1
  let w := fun z : PParabolic.Space n × ℝ => u ((7/8 : ℝ) • z.1,(7/8 : ℝ)^p.val*z.2)+1
  have hseed0 : coldMoment v (7/4) ((2 : ℝ)^p.val) r ≤ C0 :=
    (hseed u G hu htail).2.1
  have hws : coldMoment w 2 ((2 : ℝ)^p.val) s ≤ Cs := by
    have hcomp := Wiener.LocalEnergy.Degenerate.cold_scaled_seed_comparison hp hu s r hs0 hsup.le
    exact hcomp.trans (mul_le_mul_of_nonneg_left hseed0 (inv_nonneg.mpr hJ.le))
  obtain ⟨hraw,hpaths,hl2,hbound⟩ := Wiener.LocalEnergy.Degenerate.cold_fixed_scaled_data hp hu
  obtain ⟨_hiq,_his,hRH⟩ := hrh (12/7) (by norm_num) (by norm_num) w
    (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 0 (7/8) ((7/8 : ℝ)^p.val) 1 G) hraw hpaths hl2 hbound
  have hws0 : 0 ≤ coldMoment w 2 ((2 : ℝ)^p.val) s := by
    obtain ⟨_L,hL⟩ := hbound
    apply integral_nonneg_of_ae
    filter_upwards [hL] with z hz
    exact Real.rpow_nonneg (by linarith only [hz.1]) s
  have hchange := Wiener.LocalEnergy.Degenerate.cold_fixed_inner_change_of_variables v p.val q
  have htime : (3/2 : ℝ)^p.val ≤ (2 : ℝ)^p.val :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith only [hp])
  have hphysical0 := Wiener.LocalEnergy.Degenerate.cold_shifted_moment_nonneg hu (3/2) ((3/2 : ℝ)^p.val) q
    (by norm_num) htime
  have hwq0 : 0 ≤ coldMoment w (12/7) ((12/7 : ℝ)^p.val) q := by
    have hprod : 0 ≤ J*coldMoment w (12/7) ((12/7 : ℝ)^p.val) q := by
      rw [← hchange]
      exact hphysical0
    exact (mul_nonneg_iff_of_pos_left hJ).1 hprod
  have hmono : (A*coldMoment w 2 ((2 : ℝ)^p.val) s)^(1/(s-p.val+2)) ≤
      (A*Cs)^(1/(s-p.val+2)) := by
    exact Real.rpow_le_rpow (mul_nonneg hA.le hws0)
      (mul_le_mul_of_nonneg_left hws hA.le) (one_div_pos.mpr hb).le
  have hwq : coldMoment w (12/7) ((12/7 : ℝ)^p.val) q ≤ Cq :=
    Wiener.LocalEnergy.Degenerate.cold_unpower_bound ha hwq0 (hRH.trans hmono)
  refine ⟨hseed0.trans ?_,hws.trans ?_,hwq.trans ?_,hchange,
    Wiener.LocalEnergy.Degenerate.cold_inner_time_gt_two p hp,?_⟩
  · dsimp only [C]
    linarith only [hCs,hCq,mul_pos hJ hCq]
  · dsimp only [C]
    linarith only [hC0,hCq,mul_pos hJ hCq]
  · dsimp only [C]
    linarith only [hC0,hCs,mul_pos hJ hCq]
  · calc
      coldMoment v (3/2) 2 q ≤ coldMoment v (3/2) ((3/2 : ℝ)^p.val) q :=
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_inner_time_restriction hp hu q (by linarith only [hp,hq0])).2
      _ = J*coldMoment w (12/7) ((12/7 : ℝ)^p.val) q := hchange
      _ ≤ J*Cq := mul_le_mul_of_nonneg_left hwq hJ.le
      _ ≤ C := by dsimp only [C]; linarith only [hC0,hCs,hCq]

end Wiener.LocalEnergy.Degenerate
