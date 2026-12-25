/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.RawOpen
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import PParabolic.Equation.Operator.FluxLpContinuity
import Mathlib.Topology.Order.Compact
import PParabolic.Equation.Weak.WeakMinLimit
import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Equation.Weak.ResidualSource
import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
import PParabolic.Analysis.TestFunctions.CommonCompactMassLimit
public import PParabolic.Analysis.Exponent
public import Mathlib.MeasureTheory.Function.UniformIntegrable
import PParabolic.Analysis.ConjugateExponent
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PParabolic.Equation.Operator.Euler.FluxCalculus
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.SigmaCompact
public import PParabolic.Equation.Weak.RawEnergyAdapters
public import PParabolic.Analysis.FiniteLpConvergence
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.HasEnergyOn
end Wiener.LocalEnergy.Weak.HasEnergyOn
namespace Wiener.LocalEnergy.Weak.Raw
end Wiener.LocalEnergy.Weak.Raw
namespace Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn
end Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak
/-- Bounded almost everywhere convergent source values converge locally in every finite Lp. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_values_tendsto_eLpNorm {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (M : ℝ)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hv : ∀ j, AEStronglyMeasurable (v j) (volume.restrict U))
    (hb : ∀ j, ∀ᵐ z ∂volume.restrict U, 0 ≤ v j z ∧ v j z ≤ M)
    (hlim : ∀ᵐ z ∂volume.restrict U, Tendsto (fun j => v j z) atTop (𝓝 (u z)))
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
    MemLp u p.q (volume.restrict K) ∧
    Tendsto (fun j => eLpNorm (fun z => v j z-u z) p.q (volume.restrict K))
      atTop (𝓝 0) := by
  let μ := volume.restrict K
  have hμ : μ ≤ volume.restrict U := Measure.restrict_mono hKU le_rfl
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hvm (j : ℕ) : AEStronglyMeasurable (v j) μ := (hv j).mono_measure hμ
  have hlimK : ∀ᵐ z ∂μ, Tendsto (fun j => v j z) atTop (𝓝 (u z)) :=
    ae_mono hμ hlim
  have hu : AEStronglyMeasurable u μ := aestronglyMeasurable_of_tendsto_ae atTop hvm hlimK
  have huB : ∀ᵐ z ∂μ, 0 ≤ u z ∧ u z ≤ M := by
    have hbK : ∀ᵐ z ∂μ, ∀ j, 0 ≤ v j z ∧ v j z ≤ M :=
      ae_all_iff.mpr (fun j => ae_mono hμ (hb j))
    filter_upwards [hlimK, hbK] with z hz hzb
    exact ⟨ge_of_tendsto hz (Eventually.of_forall fun j => (hzb j).1),
      le_of_tendsto hz (Eventually.of_forall fun j => (hzb j).2)⟩
  have hconst : MemLp (fun _ : PParabolic.Space n × ℝ => M) p.q μ := memLp_const M
  have hum : MemLp u p.q μ := hconst.mono' hu (huB.mono fun z hz => by
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2)
  refine ⟨hum, ?_⟩
  apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
    (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top hvm hum hconst
  · intro j
    filter_upwards [ae_mono hμ (hb j)] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1, Real.norm_eq_abs]
    exact hz.2.trans (le_abs_self M)
  · exact hlimK
/-- Almost everywhere convergence of the raw source values gives convergence in
measure on every compact subset, without temporal regularity assumptions. -/
private theorem bounded_supersolution_values_tendstoInMeasure {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (u : PParabolic.Space n × ℝ → ℝ)
    (hv : ∀ j, PParabolic.IsWeakSupersolutionWith p U (v j) (G j))
    (hlim : ∀ᵐ z ∂volume.restrict U, Tendsto (fun j => v j z) atTop (𝓝 (u z)))
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
    TendstoInMeasure (volume.restrict K) v atTop u := by
  let : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  exact tendstoInMeasure_of_tendsto_ae
    (fun j => (hv j).1.1.mono_measure (Measure.restrict_mono hKU le_rfl))
    (ae_mono (Measure.restrict_mono hKU le_rfl) hlim)

/-- Strict monotonicity of the physical flux throughout the full source range p>1. -/
private theorem pFlux_strict_monotonicity {n : ℕ} (p : PParabolic.Exponent)
    (x y : PParabolic.HilbertVec n) (hxy : x ≠ y) :
    0 < inner ℝ (PParabolic.Equation.pFlux p x-PParabolic.Equation.pFlux p y) (x-y) := by
  have hr : 0 < p.val-1 := sub_pos.mpr p.one_lt
  by_cases hn : ‖x‖ = ‖y‖
  · have hx : x ≠ 0 := by
      intro hx
      have hy : y = 0 := norm_eq_zero.mp (by simpa only [hx,norm_zero] using hn.symm)
      exact hxy (hx.trans hy.symm)
    have ha : 0 < ‖x‖^(p.val-2) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _
    have heq : PParabolic.Equation.pFlux p x-PParabolic.Equation.pFlux p y = ‖x‖^(p.val-2) • (x-y) := by
      simp only [PParabolic.Equation.pFlux,← hn,smul_sub]
    rw [heq,inner_smul_left,real_inner_self_eq_norm_sq]
    exact mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
  · have hstrict : 0 < (‖x‖^(p.val-1)-‖y‖^(p.val-1))*(‖x‖-‖y‖) := by
      rcases lt_or_gt_of_ne hn with h | h
      · exact mul_pos_of_neg_of_neg
          (sub_neg.mpr (Real.rpow_lt_rpow (norm_nonneg _) h hr)) (sub_neg.mpr h)
      · exact mul_pos
          (sub_pos.mpr (Real.rpow_lt_rpow (norm_nonneg _) h hr)) (sub_pos.mpr h)
    have hxx : inner ℝ (PParabolic.Equation.pFlux p x) x = ‖x‖^p.val := by
      rw [real_inner_comm]
      exact PParabolic.Equation.Internal.inner_self_pFlux p x
    have hyy : inner ℝ (PParabolic.Equation.pFlux p y) y = ‖y‖^p.val := by
      rw [real_inner_comm]
      exact PParabolic.Equation.Internal.inner_self_pFlux p y
    have hcross1 := real_inner_le_norm (PParabolic.Equation.pFlux p x) y
    have hcross2 := real_inner_le_norm (PParabolic.Equation.pFlux p y) x
    rw [PParabolic.Equation.Internal.norm_pFlux] at hcross1 hcross2
    have hxpow : ‖x‖^p.val = ‖x‖^(p.val-1)*‖x‖ := by
      rw [← Real.rpow_add_one' (norm_nonneg x) (by linarith only [hr] : (p.val-1)+1 ≠ 0)]
      congr 1
      ring
    have hypow : ‖y‖^p.val = ‖y‖^(p.val-1)*‖y‖ := by
      rw [← Real.rpow_add_one' (norm_nonneg y) (by linarith only [hr] : (p.val-1)+1 ≠ 0)]
      congr 1
      ring
    rw [inner_sub_left,inner_sub_right,inner_sub_right,hxx,hyy,hxpow,hypow]
    nlinarith only [hstrict,hcross1,hcross2]
/-- The positive monotonicity threshold used in the source Cauchy-in-measure split.
The compact-set argument also covers an empty separation set. -/
private theorem exists_pFlux_separation_constant {n : ℕ} (p : PParabolic.Exponent)
    (L δ : ℝ) (_hL : 0 < L) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ η : PParabolic.HilbertVec n,
      ‖ξ‖ ≤ L → ‖η‖ ≤ L → δ ≤ ‖ξ-η‖ →
      c ≤ inner ℝ (PParabolic.Equation.pFlux p ξ-PParabolic.Equation.pFlux p η) (ξ-η) := by
  let S : Set (PParabolic.HilbertVec n × PParabolic.HilbertVec n) :=
    (Metric.closedBall 0 L ×ˢ Metric.closedBall 0 L) ∩
      {z | δ ≤ ‖z.1-z.2‖}
  have hc : IsCompact S := ((isCompact_closedBall (0 : PParabolic.HilbertVec n) L).prod
    (isCompact_closedBall (0 : PParabolic.HilbertVec n) L)).inter_right
      (isClosed_le continuous_const ((continuous_fst.sub continuous_snd).norm))
  have hf : Continuous (fun z : PParabolic.HilbertVec n × PParabolic.HilbertVec n =>
      inner ℝ (PParabolic.Equation.pFlux p z.1-PParabolic.Equation.pFlux p z.2) (z.1-z.2)) :=
    (((PParabolic.Equation.Internal.continuous_pFlux p).comp continuous_fst).sub
      ((PParabolic.Equation.Internal.continuous_pFlux p).comp continuous_snd)).inner (continuous_fst.sub continuous_snd)
  obtain ⟨c,hc0,hc⟩ := hc.exists_forall_le' hf.continuousOn (a := (0:ℝ)) (by
    intro z hz
    apply pFlux_strict_monotonicity p z.1 z.2
    intro he
    have hzδ : δ ≤ ‖z.1-z.2‖ := hz.2
    rw [he,sub_self,norm_zero] at hzδ
    exact (not_le_of_gt hδ) hzδ)
  refine ⟨c,hc0,?_⟩
  intro ξ η hξ hη hsep
  exact hc (ξ,η) ⟨⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using hξ,
    by simpa only [Metric.mem_closedBall,dist_zero_right] using hη⟩,hsep⟩

/-- Nat-power differentiation for the literal spatial test gradient. -/
private theorem testSpatialGradient_nat_pow {n : ℕ} {ζ : PParabolic.Space n × ℝ → ℝ}
    (hζ : ContDiff ℝ 1 ζ) (N : ℕ) (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => ζ y^N) z =
      ((N:ℝ)*ζ z^(N-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun y => ζ y^N) z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = _
  rw [fderiv_fun_pow N (hζ.differentiable one_ne_zero z)]
  simp only [smul_apply,smul_eq_mul,nsmul_eq_mul,PiLp.smul_apply]
  rfl
/-- A bounded raw supersolution has a uniform cutoff-weighted gradient energy
bound on an interior cylinder. The constant is selected before u and G. -/
private theorem exists_bounded_cutoff_gradient_energy {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (M : ℝ)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b c : ℝ) (hab : a < b) (hcb : c < b)
    (hQ : closure D ×ˢ Icc a b ⊆ U)
    (ζ : PParabolic.Space n × ℝ → ℝ) (hζ : ContDiff ℝ 1 ζ) (hcζ : HasCompactSupport ζ)
    (hsζ : tsupport ζ ⊆ PParabolic.spaceTimeCylinder D a c) (hζ01 : ∀ y, 0 ≤ ζ y ∧ ζ y ≤ 1)
    (N : ℕ) (hN : p.val ≤ (N:ℝ)) (hNpos : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ y ∂volume.restrict U, 0 ≤ u y ∧ u y ≤ M) →
      (∫ y, ζ y^N*‖G y‖^p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ C := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let B : ℝ := max M 0+1
  have hB : 0 < B := by dsimp only [B]; linarith only [le_max_right M 0]
  let φ : PParabolic.Space n × ℝ → ℝ := fun y => ζ y^N
  have hφ : ContDiff ℝ 1 φ := hζ.pow N
  have hcφ : HasCompactSupport φ := hcζ.comp_left (zero_pow hNpos.ne')
  have hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder D a c := by
    apply Subset.trans _ hsζ
    apply closure_mono
    intro y hy
    exact fun hz => hy (by dsimp only [φ]; rw [hz,zero_pow hNpos.ne'])
  have hφ01 (y) : 0 ≤ φ y ∧ φ y ≤ 1 :=
    ⟨pow_nonneg (hζ01 y).1 _,pow_le_one₀ (hζ01 y).1 (hζ01 y).2⟩
  have hμ : μ ≤ volume := by
    rw [show μ = volume.restrict (PParabolic.spaceTimeCylinder D a b) from Measure.prod_restrict D (Ioo a b)]
    exact Measure.restrict_le_self
  have hμU : μ ≤ volume.restrict U := by
    rw [show μ = volume.restrict (PParabolic.spaceTimeCylinder D a b) from Measure.prod_restrict D (Ioo a b)]
    apply Measure.restrict_mono _ le_rfl
    intro y hy
    exact hQ ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
  let A : PParabolic.Space n × ℝ → ℝ := fun y => |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y|
  let S : PParabolic.Space n × ℝ → ℝ := fun y =>
    ζ y^((N:ℝ)-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y‖^p.val
  have hAi : Integrable A μ := by
    exact (((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hcφ.fderiv_apply ℝ (0,1))).abs.mono_measure hμ
  have hSc : Continuous S :=
    ((Real.continuous_rpow_const (sub_nonneg.mpr hN)).comp hζ.continuous).mul
      ((Real.continuous_rpow_const p.pos.le).comp
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 hζ).norm)
  have hSi : Integrable S μ := by
    apply (hSc.integrable_of_hasCompactSupport ?_).mono_measure hμ
    exact ((PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcζ).norm.rpow_const p.pos.ne').mul_left
  obtain ⟨Y,hY,hYoung⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_lower_cutoff_young_constant p (N:ℝ) hN
  let C : ℝ := 2*((B^2/2)*(∫ y, A y ∂μ)+Y*B^p.val*(∫ y, S y ∂μ))
  have hC : 0 ≤ C := by
    apply mul_nonneg (by norm_num)
    apply add_nonneg
    · exact mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
        (integral_nonneg fun y => abs_nonneg _)
    · exact mul_nonneg (mul_nonneg hY.le (Real.rpow_nonneg hB.le _))
        (integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg (hζ01 y).1 _) (Real.rpow_nonneg (norm_nonneg _) _))
  refine ⟨C,hC,?_⟩
  intro u G hu hb
  have hbμ := ae_mono hμU hb
  have hE := hu.1.2.2 D hD hc a b hab hQ
  have hgradpow : Integrable (fun y => ‖G y‖^p.val) μ := by
    have h := hE.gradient_memLp.norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
    exact memLp_one_iff_integrable.mp (by simpa only [p.q_toReal] using h)
  have hφLp : MemLp φ ∞ μ := memLp_top_of_bound hφ.continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (hφ01 y).1]; exact (hφ01 y).2)
  let E : PParabolic.Space n × ℝ → ℝ := fun y => φ y*‖G y‖^p.val
  have hEi : Integrable E μ := by
    exact (hgradpow.mul_of_top_right hφLp).congr (Eventually.of_forall fun _ => rfl)
  obtain ⟨L,hL⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.compact_C1_lipschitz hφ hcφ
  have hd : 0 < 2*B := mul_pos (by norm_num) hB
  obtain ⟨hTi,hEi',hXi,hpde⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.capped_lipschitz_distribution (hu := hu) D hD hc a b hab hQ
    B (2*B) hd c hcb φ L hL hcφ hsφ hφ01)
  have hactive : ∀ᵐ y ∂μ, B-2*B < u y ∧ u y < B := by
    filter_upwards [hbμ] with y hy
    constructor
    · linarith only [hy.1,hB]
    · have hMb : M < B := by dsimp only [B]; linarith only [le_max_left M 0]
      exact hy.2.trans_lt hMb
  have henergy : (∫ y, (if B-2*B < u y ∧ u y < B then ‖G y‖^p.val else 0)*φ y ∂μ) =
      ∫ y, E y ∂μ := by
    apply integral_congr_ae
    filter_upwards [hactive] with y hy
    rw [if_pos hy]
    exact mul_comm _ _
  rw [henergy] at hpde
  have htime : (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy (2*B) (B-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y ∂μ) ≤
      (B^2/2)*(∫ y, A y ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hTi (hAi.const_mul _)
    filter_upwards [hbμ,hactive] with y hy ha
    have hs : 0 ≤ B-u y := sub_nonneg.mpr ha.2.le
    have hsB : B-u y ≤ B := sub_le_self _ hy.1
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_quadratic hd.le (hsB.trans (by linarith only [hB] : B ≤ 2*B)),max_eq_left hs]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg (sq_nonneg _) (by norm_num))).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hs hsB 2) (by norm_num)) (abs_nonneg _))
  have hcross : (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (2*B) (B-u y)*
      inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) ∂μ) ≤
      (1/2:ℝ)*(∫ y, E y ∂μ)+Y*B^p.val*(∫ y, S y ∂μ) := by
    have hi := (hEi.const_mul (1/2:ℝ)).add (hSi.const_mul (Y*B^p.val))
    have hupper : ∀ᵐ y ∂μ,
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (2*B) (B-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) ≤
          (1/2:ℝ)*E y+(Y*B^p.val)*S y := by
      filter_upwards [hbμ,hactive] with y hy ha
      have hs : 0 ≤ B-u y := sub_nonneg.mpr ha.2.le
      have hsB : B-u y ≤ B := sub_le_self _ hy.1
      have hcap : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (2*B) (B-u y) = B-u y :=
        min_eq_right (max_le (hsB.trans (by linarith only [hB] : B ≤ 2*B)) hd.le) |>.trans (max_eq_left hs)
      have hgrad := testSpatialGradient_nat_pow hζ N y
      have hNreal : (N:ℝ)-1 = (N-1:ℕ) := by rw [Nat.cast_sub hNpos]; norm_num
      have hpow : ζ y^((N:ℝ)-1) = ζ y^(N-1) := by rw [hNreal,Real.rpow_natCast]
      have hbound : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (2*B) (B-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) ≤
          (N:ℝ)*B*‖G y‖^(p.val-1)*ζ y^((N:ℝ)-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y‖ := by
        rw [hcap]
        calc
          _ ≤ (B-u y)*(‖PParabolic.Equation.pFlux p (G y)‖*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hs
          _ ≤ B*(‖PParabolic.Equation.pFlux p (G y)‖*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y‖) :=
            mul_le_mul_of_nonneg_right hsB (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = _ := by
            change B*(‖PParabolic.Equation.pFlux p (G y)‖*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => ζ y^N) y‖) = _
            rw [hgrad,norm_smul,Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hζ01 y).1 _)),PParabolic.Equation.Internal.norm_pFlux,hpow]
            ring
      have hYoung := hYoung B ‖G y‖ (ζ y) ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y‖ hB.le
        (norm_nonneg _) (hζ01 y).1 (norm_nonneg _)
      rw [Real.rpow_natCast] at hYoung
      exact hbound.trans (by simpa only [E,φ,S,mul_assoc] using hYoung)
    have hh := integral_mono_ae hXi hi hupper
    simp only [Pi.add_apply] at hh
    rw [integral_add (hEi.const_mul _) (hSi.const_mul _),integral_const_mul,integral_const_mul] at hh
    exact hh
  dsimp only [C]
  dsimp only [E,φ] at hpde htime hcross ⊢
  linarith only [hpde,htime,hcross]
/-- Uniform local gradient power bounds on the original arbitrary open set.
A finite cover is constructed internally from the compact set. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bounded_gradient_power_compact {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (M : ℝ)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ y ∂volume.restrict U, 0 ≤ u y ∧ u y ≤ M) →
      Integrable (fun y => ‖G y‖^p.val) (volume.restrict K) ∧
      (∫ y in K, ‖G y‖^p.val) ≤ C := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_ge p.val
  have hNpos : 0 < N := by exact_mod_cast (p.pos.trans_le hN)
  have hlocal (y : U) : ∃ (ζ : PParabolic.Space n × ℝ → ℝ) (C : ℝ),
      ContDiff ℝ 1 ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ U ∧
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧ (∀ᶠ z in 𝓝 y.val, ζ z=1) ∧ 0 ≤ C ∧
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.IsWeakSupersolutionWith p U u G →
        (∀ᵐ z ∂volume.restrict U, 0 ≤ u z ∧ u z ≤ M) →
        Integrable (fun z => ζ z^N*‖G z‖^p.val) volume ∧
        (∫ z, ζ z^N*‖G z‖^p.val) ≤ C := by
    obtain ⟨D,a,b,hD,hDc,hab,hQ,hy⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder hU y
    let c : ℝ := (y.val.2+b)/2
    have hyc : y.val.2 < c := by dsimp only [c]; linarith only [hy.2.2]
    have hcb : c < b := by dsimp only [c]; linarith only [hy.2.2]
    obtain ⟨ζ,hζ,hcζ,hsζ,hζ01,hζ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
      (isCompact_singleton (x := y.val)) (hD.prod isOpen_Ioo)
      (singleton_subset_iff.mpr ⟨hy.1,hy.2.1,hyc⟩)
    have hζC1 : ContDiff ℝ 1 ζ := hζ.of_le (by simp)
    obtain ⟨C,hC,hbound⟩ := Wiener.LocalEnergy.Weak.exists_bounded_cutoff_gradient_energy p U M D hD hDc a b c hab hcb hQ
      ζ hζC1 hcζ hsζ hζ01 N hN hNpos
    have hsζb : tsupport ζ ⊆ PParabolic.spaceTimeCylinder D a b := by
      intro z hz
      exact ⟨(hsζ hz).1,(hsζ hz).2.1,(hsζ hz).2.2.trans hcb⟩
    have hsζU : tsupport ζ ⊆ U := by
      intro z hz
      exact hQ ⟨subset_closure (hsζb hz).1,(hsζb hz).2.1.le,(hsζb hz).2.2.le⟩
    refine ⟨ζ,C,hζC1,hcζ,hsζU,hζ01,?_,hC,?_⟩
    · simpa only [nhdsSet_singleton] using hζ1
    · intro u G hu hb
      let f : PParabolic.Space n × ℝ → ℝ := fun z => ζ z^N*‖G z‖^p.val
      have hs : Function.support f ⊆ PParabolic.spaceTimeCylinder D a b := by
        intro z hz
        by_contra hn
        apply hz
        dsimp only [f]
        rw [image_eq_zero_of_notMem_tsupport (fun h => hn (hsζb h)),zero_pow hNpos.ne',zero_mul]
      have hE := hu.1.2.2 D hD hDc a b hab hQ
      have hpow : Integrable (fun z => ‖G z‖^p.val) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
        have hh := hE.gradient_memLp.norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
        exact memLp_one_iff_integrable.mp (by simpa only [p.q_toReal] using hh)
      have hζLp : MemLp (fun z => ζ z^N) ∞ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
        memLp_top_of_bound (hζ.continuous.pow N).aestronglyMeasurable 1
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hζ01 z).1 N)]
            exact pow_le_one₀ (hζ01 z).1 (hζ01 z).2)
      have hfi : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := hpow.mul_of_top_right hζLp
      have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = volume.restrict (PParabolic.spaceTimeCylinder D a b) :=
        Measure.prod_restrict D (Ioo a b)
      have hfig : Integrable f volume := by
        apply (integrableOn_iff_integrable_of_support_subset hs).mp
        rw [IntegrableOn,← hμ]
        exact hfi
      have heq : (∫ z, f z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = ∫ z, f z := by
        rw [hμ]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => Function.notMem_support.mp (fun h => hz (hs h)))
      exact ⟨hfig,heq ▸ hbound u G hu hb⟩
  choose ζ C hζ hcζ hsζ hζ01 hζ1 hC hbound using hlocal
  let V : U → Set (PParabolic.Space n × ℝ) := fun y => interior {z | ζ y z=1}
  have ho (y : U) : IsOpen (V y) := isOpen_interior
  have hyV (y : U) : y.val ∈ V y := mem_interior_iff_mem_nhds.mpr (hζ1 y)
  have hcover : K ⊆ ⋃ y : U, V y := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hKU hz⟩,hyV ⟨z,hKU hz⟩⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover V ho hcover
  refine ⟨∑ y ∈ s, C y,Finset.sum_nonneg (fun y _ => hC y),?_⟩
  intro u G hu hb
  have hmem := (hu.1.memLp_compact hU hK hKU).2
  have hpow : Integrable (fun z => ‖G z‖^p.val) (volume.restrict K) := by
    have hh := hmem.norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
    exact memLp_one_iff_integrable.mp (by simpa only [p.q_toReal] using hh)
  let f : PParabolic.Space n × ℝ → ℝ := fun z => ∑ y ∈ s, ζ y z^N*‖G z‖^p.val
  have hfi : Integrable f volume := integrable_finsetSum s (fun y _ => (hbound y u G hu hb).1)
  have hf0 (z) : 0 ≤ f z := Finset.sum_nonneg (fun y _ => mul_nonneg
    (pow_nonneg (hζ01 y z).1 _) (Real.rpow_nonneg (norm_nonneg _) _))
  refine ⟨hpow,?_⟩
  calc
    (∫ z in K, ‖G z‖^p.val) ≤ ∫ z in K, f z := by
      apply integral_mono_ae hpow (hfi.mono_measure Measure.restrict_le_self)
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      obtain ⟨y,hy,hzy⟩ := mem_iUnion₂.mp (hs hz)
      have hζeq : ζ y z=1 := interior_subset (s := {w | ζ y w=1}) hzy
      calc
        ‖G z‖^p.val = ζ y z^N*‖G z‖^p.val := by rw [hζeq,one_pow,one_mul]
        _ ≤ f z := Finset.single_le_sum (fun i _ => mul_nonneg
          (pow_nonneg (hζ01 i z).1 _) (Real.rpow_nonneg (norm_nonneg _) _)) hy
    _ ≤ ∫ z, f z := integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall hf0) hfi
    _ = ∑ y ∈ s, ∫ z, ζ y z^N*‖G z‖^p.val :=
      integral_finsetSum s (fun y _ => (hbound y u G hu hb).1)
    _ ≤ ∑ y ∈ s, C y := Finset.sum_le_sum (fun y _ => (hbound y u G hu hb).2)
/-- Both uniform local norms in the bounded convergence theorem follow from
raw source assumptions. Constants precede the entire sequence. -/
private theorem exists_bounded_gradient_flux_norms_compact {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (M : ℝ)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.IsWeakSupersolutionWith p U u G →
        (∀ᵐ y ∂volume.restrict U, 0 ≤ u y ∧ u y ≤ M) →
        MemLp G p.q (volume.restrict K) ∧
        eLpNorm G p.q (volume.restrict K) ≤ ENNReal.ofReal C ∧
        MemLp (fun y => PParabolic.Equation.pFlux p (G y)) (ENNReal.ofReal (p.val/(p.val-1))) (volume.restrict K) ∧
        eLpNorm (fun y => PParabolic.Equation.pFlux p (G y)) (ENNReal.ofReal (p.val/(p.val-1)))
          (volume.restrict K) ≤ ENNReal.ofReal D := by
  obtain ⟨A,hA,hbound⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bounded_gradient_power_compact p U hU M K hK hKU
  refine ⟨A^p.val⁻¹,A^p.dual.val⁻¹,Real.rpow_nonneg hA _,Real.rpow_nonneg hA _,?_⟩
  intro u G hu hb
  have hmem := (hu.1.memLp_compact hU hK hKU).2
  obtain ⟨hi,hpow⟩ := hbound u G hu hb
  have hF := PParabolic.Equation.Internal.memLp_pFlux p hmem
  refine ⟨hmem,?_,hF,?_⟩
  · rw [MemLp.eLpNorm_eq_integral_rpow_norm p.q_ne_zero ENNReal.ofReal_ne_top hmem]
    simp only [p.q_toReal]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _) hpow (inv_nonneg.mpr p.pos.le))
  · change eLpNorm (fun y => PParabolic.Equation.pFlux p (G y)) p.dual.q (volume.restrict K) ≤ _
    rw [MemLp.eLpNorm_eq_integral_rpow_norm p.dual.q_ne_zero ENNReal.ofReal_ne_top hF]
    simp only [p.dual.q_toReal]
    have heq : (fun y => ‖PParabolic.Equation.pFlux p (G y)‖^p.dual.val) = (fun y => ‖G y‖^p.val) := by
      funext y
      rw [PParabolic.Equation.Internal.norm_pFlux,← Real.rpow_mul (norm_nonneg _)]
      congr 1
      exact p.real_holder_conjugate.sub_one_mul_conj
    rw [heq]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _) hpow (inv_nonneg.mpr p.dual.pos.le))

/-- The original raw supersolution, with its original gradient, has a positive
regular Riesz measure and genuine integrability for every signed smooth test. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.exists_riesz_measure {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G) :
    ∃ μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict U) ∧
        Integrable (fun z : U => φ.val z.val) μ ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z ∂volume.restrict U) =
          ∫ z : U, φ.val z.val ∂μ := by
  have hb := hu.1.localBochnerSobolev
  have hc := hu.1.coherent
  have hw : PParabolic.IsWeakSupersolution p U u := ⟨hb,G,hc,hu.2⟩
  obtain ⟨H,hH,_,⟨μ,hμ,_⟩,_,_⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_source_residual_measure p U hU u hw
  obtain ⟨J,_,_,_,huniq⟩ := PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU u hb
  have heqG := huniq G hc.1 hc.2
  have heqH := huniq H hH.1 hH.2
  refine ⟨μ,hμ.1,hμ.2.1,?_⟩
  intro φ
  let : IsLocallyFiniteMeasure μ := hμ.1
  refine ⟨(heqG.2 φ φ.property.1 φ.property.2.1 φ.property.2.2).1,?_,?_⟩
  · exact PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest μ φ
  · have hG := (heqG.2 φ φ.property.1 φ.property.2.1 φ.property.2.2).2.2
    have hH := (heqH.2 φ φ.property.1 φ.property.2.1 φ.property.2.2).2.2
    exact hG.symm.trans (hH.trans (hμ.2.2 φ))

/-- Uniform Lp bounds with p>1 give uniform integrability in L1. -/
private theorem unifIntegrable_one_of_bounded_eLpNorm {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) (p : PParabolic.Exponent)
    (f : ℕ → α → E) (hf : ∀ j, MemLp (f j) p.q μ)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ j, eLpNorm (f j) p.q μ ≤ ENNReal.ofReal C) :
    UnifIntegrable f 1 μ := by
  let r : ℝ := 1-1/p.val
  have hr : 0 < r := by
    dsimp only [r]
    exact sub_pos.mpr ((div_lt_iff₀ p.pos).mpr (by simpa only [one_mul] using p.one_lt))
  apply unifIntegrable_iff'.2
  intro εₑ hεₑ
  obtain ⟨ε, _, hεpos, hεlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hεₑ
  have hε := ENNReal.ofReal_pos.mp hεpos
  let δ : ℝ := (ε/(C+1))^r⁻¹
  have hCp : 0 < C+1 := by linarith only [hC]
  have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hε hCp) _
  refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ, ?_⟩
  intro j s _hs hμs
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict s) p.q_one_lt.le
    (hf j).aestronglyMeasurable.restrict
  have hrest : eLpNorm (f j) p.q (μ.restrict s) ≤ ENNReal.ofReal C :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hbound j)
  have hμs' : (μ.restrict s) univ ≤ ENNReal.ofReal δ := by simpa only [Measure.restrict_apply_univ] using hμs
  have hrpow : δ^r = ε/(C+1) := by
    dsimp only [δ]
    rw [← Real.rpow_mul (div_pos hε hCp).le,inv_mul_cancel₀ hr.ne',Real.rpow_one]
  have heq : (ENNReal.ofReal C)*(ENNReal.ofReal δ)^r = ENNReal.ofReal (C*δ^r) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hδ.le hr.le,ENNReal.ofReal_mul hC]
  calc
    eLpNorm (f j) 1 (μ.restrict s) ≤ eLpNorm (f j) p.q (μ.restrict s) * (μ.restrict s) univ^r := by
      simpa only [ENNReal.toReal_one,one_div_one,p.q_toReal,r] using hcomp
    _ ≤ ENNReal.ofReal C*(ENNReal.ofReal δ)^r := mul_le_mul hrest (ENNReal.rpow_le_rpow hμs' hr.le) (by positivity) (by positivity)
    _ = ENNReal.ofReal (C*(ε/(C+1))) := by rw [heq,hrpow]
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hCp).mpr (by nlinarith only [hε]))
    _ ≤ εₑ := hεlt.le
/-- The lower exponent Vitali upgrade used for gradients and for fluxes. -/
private theorem tendsto_eLpNorm_one_of_bounded_eLpNorm {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    (f : ℕ → α → E) (g : α → E) (hf : ∀ j, MemLp (f j) p.q μ)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ j, eLpNorm (f j) p.q μ ≤ ENNReal.ofReal C)
    (hlim : TendstoInMeasure μ f atTop g) :
    MemLp g p.q μ ∧
      Tendsto (fun j => eLpNorm (fun z => f j z-g z) 1 μ) atTop (𝓝 0) := by
  have hg : MemLp g p.q μ :=
    (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
      ((eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hbound) hlim
        (fun j => (hf j).aestronglyMeasurable)).trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hg,?_⟩
  exact tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
    (fun j => (hf j).aestronglyMeasurable) (hg.mono_exponent p.q_one_lt.le)
    (unifIntegrable_one_of_bounded_eLpNorm μ p f hf C hC hbound) hlim
/-- Continuous transformations preserve convergence in measure on finite spaces. -/
private theorem tendstoInMeasure_continuous_comp {α E F : Type*} [MeasurableSpace α]
    [MetricSpace E] [MetricSpace F] (μ : Measure α) [IsFiniteMeasure μ]
    (f : ℕ → α → E) (g : α → E) (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (hlim : TendstoInMeasure μ f atTop g) (T : E → F) (hT : Continuous T) :
    TendstoInMeasure μ (fun j z => T (f j z)) atTop (fun z => T (g z)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun j => hT.comp_aestronglyMeasurable (hf j))).mpr
  intro ns hns
  obtain ⟨ms,hms,hl⟩ := (hlim.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms,hms,?_⟩
  filter_upwards [hl] with z hz
  exact (hT.tendsto (g z)).comp hz
/-- Strong L1 convergence passes the pairing against any bounded vector test. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_eLpNorm_one_sub {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure α) (f : ℕ → α → E) (g V : α → E)
    (hf : ∀ j, Integrable (f j) μ) (hg : Integrable g μ) (hV : MemLp V ∞ μ)
    (hlim : Tendsto (fun j => eLpNorm (fun z => f j z-g z) 1 μ) atTop (𝓝 0)) :
    (∀ j, Integrable (fun z => inner ℝ (f j z) (V z)) μ) ∧
    Integrable (fun z => inner ℝ (g z) (V z)) μ ∧
    Tendsto (fun j => ∫ z, inner ℝ (f j z) (V z) ∂μ) atTop
      (𝓝 (∫ z, inner ℝ (g z) (V z) ∂μ)) := by
  have hint {w : α → E} (hw : Integrable w μ) :
      Integrable (fun z => inner ℝ (w z) (V z)) μ := by
    apply (hw.norm.mul_of_top_right hV.norm).mono' (hw.1.inner hV.aestronglyMeasurable)
    filter_upwards with z
    change ‖inner ℝ (w z) (V z)‖ ≤ ‖V z‖*‖w z‖
    simpa only [mul_comm] using norm_inner_le_norm (w z) (V z)
  refine ⟨fun j => hint (hf j),hint hg,?_⟩
  apply tendsto_integral_of_L1' (fun z => inner ℝ (g z) (V z))
    (Eventually.of_forall fun j => hint (hf j))
  have hmul : Tendsto (fun j => eLpNorm (fun z => f j z-g z) 1 μ*eLpNorm V ∞ μ) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hlim (Or.inr hV.eLpNorm_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ => zero_le)
  intro j
  have hh := eLpNorm_le_eLpNorm_mul_eLpNorm_top (f := f j - g) (g := V) 1 (inner ℝ) 1
    continuous_inner hV.aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa only [one_mul,Pi.sub_apply] using nnnorm_inner_le_nnnorm (f j z-g z) (V z))
  change eLpNorm (fun z => inner ℝ (f j z) (V z)-inner ℝ (g z) (V z)) 1 μ ≤ _
  change eLpNorm (fun z => inner ℝ (f j z-g z) (V z)) 1 μ ≤
    (1:ℝ≥0∞)*eLpNorm (fun z => f j z-g z) 1 μ*eLpNorm V ∞ μ at hh
  simpa only [one_mul,inner_sub_left] using hh
/-- A bounded dual-Lp sequence converging in measure converges against every
Lp test. Uniform integrability of each scalar pairing handles unbounded tests. -/
private theorem tendsto_integral_dual_inner_of_bounded_inMeasure {α : Type*} [MeasurableSpace α]
    {n : ℕ} (μ : Measure α) [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    (f : ℕ → α → PParabolic.HilbertVec n) (g : α → PParabolic.HilbertVec n)
    (hf : ∀ j, MemLp (f j) p.dual.q μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ j, eLpNorm (f j) p.dual.q μ ≤ ENNReal.ofReal C)
    (hlim : TendstoInMeasure μ f atTop g) (V : α → PParabolic.HilbertVec n) (hV : MemLp V p.q μ) :
    (∀ j, Integrable (fun z => inner ℝ (f j z) (V z)) μ) ∧
    Integrable (fun z => inner ℝ (g z) (V z)) μ ∧
    Tendsto (fun j => ∫ z, inner ℝ (f j z) (V z) ∂μ) atTop
      (𝓝 (∫ z, inner ℝ (g z) (V z) ∂μ)) := by
  have hg : MemLp g p.dual.q μ :=
    (memLp_iff_eLpNorm_of_ne_zero p.dual.q_ne_zero).2
      ((eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hbound) hlim
        (fun j => (hf j).aestronglyMeasurable)).trans_lt ENNReal.ofReal_lt_top)
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hpair (j) := PParabolic.Analysis.Internal.integrable_dual_inner p (hf j) hV
  have hpairg := PParabolic.Analysis.Internal.integrable_dual_inner p hg hV
  have hui : UnifIntegrable (fun j z => inner ℝ (f j z) (V z)) 1 μ := by
    apply unifIntegrable_iff'.2
    intro εₑ hεₑ
    obtain ⟨ε, _, hεpos, hεlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hεₑ
    have hε := ENNReal.ofReal_pos.mp hεpos
    have hCp : 0 < C+1 := by linarith only [hC]
    have hεC : 0 < ε/(C+1) := div_pos hε hCp
    obtain ⟨δ,hδ,hsmall⟩ := hV.eLpNorm_indicator_le p.q_one_lt.le p.q_lt_top.ne (ENNReal.ofReal_pos.mpr hεC)
    refine ⟨δ,hδ,?_⟩
    intro j s hs hμs
    have hVi : MemLp (s.indicator V) p.q μ := hV.indicator hs.nullMeasurableSet
    have heq : s.indicator (fun z => inner ℝ (f j z) (V z)) =
        (fun z => inner ℝ (f j z) (s.indicator V z)) := by
      funext z
      by_cases hz : z ∈ s
      · rw [indicator_of_mem hz,indicator_of_mem hz]
      · rw [indicator_of_notMem hz,indicator_of_notMem hz,inner_zero_right]
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet, heq]
    have hh := eLpNorm_le_eLpNorm_mul_eLpNorm (p := p.dual.q) (q := p.q) (r := 1)
      (inner ℝ) 1 continuous_inner (hf j).aestronglyMeasurable hVi.aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa only [one_mul] using nnnorm_inner_le_nnnorm (f j z) (s.indicator V z))
    calc
      eLpNorm (fun z => inner ℝ (f j z) (s.indicator V z)) 1 μ ≤
          eLpNorm (f j) p.dual.q μ*eLpNorm (s.indicator V) p.q μ := by
            simpa only [ENNReal.coe_one,one_mul] using hh
      _ ≤ ENNReal.ofReal C*ENNReal.ofReal (ε/(C+1)) := mul_le_mul (hbound j) (hsmall s hs.nullMeasurableSet hμs) (by positivity) (by positivity)
      _ = ENNReal.ofReal (C*(ε/(C+1))) := (ENNReal.ofReal_mul hC).symm
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by
        rw [← mul_div_assoc]
        exact (div_le_iff₀ hCp).mpr (by nlinarith only [hε]))
      _ ≤ εₑ := hεlt.le
  have hpairlim : TendstoInMeasure μ (fun j z => inner ℝ (f j z) (V z)) atTop
      (fun z => inner ℝ (g z) (V z)) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun j => (hpair j).1)).mpr
    intro ns hns
    obtain ⟨ms,hms,hl⟩ := (hlim.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ms,hms,?_⟩
    filter_upwards [hl] with z hz
    exact hz.inner tendsto_const_nhds
  have hL1 := tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
    (fun j => (hpair j).1) (memLp_one_iff_integrable.mpr hpairg) hui hpairlim
  refine ⟨hpair,hpairg,?_⟩
  exact tendsto_integral_of_L1' _ (Eventually.of_forall hpair) hL1
/-- On a finite measure space, a Cauchy-in-measure family with a uniform
higher-Lp bound has a genuine L1 limit and the same limit in measure. -/
private theorem exists_local_limit_of_cauchy_inMeasure {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [CompleteSpace E] (μ : Measure α) [IsFiniteMeasure μ]
    (p : PParabolic.Exponent) (f : ℕ → α → E) (hf : ∀ j, MemLp (f j) p.q μ)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ j, eLpNorm (f j) p.q μ ≤ ENNReal.ofReal C)
    (hc : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k : ℕ × ℕ => μ {z | ε ≤ ‖f k.1 z-f k.2 z‖}) atTop (𝓝 0)) :
    ∃ g : α → E, MemLp g p.q μ ∧
      Tendsto (fun j => eLpNorm (fun z => f j z-g z) 1 μ) atTop (𝓝 0) ∧
      TendstoInMeasure μ f atTop g := by
  classical
  have hf1 (j) : MemLp (f j) 1 μ := (hf j).mono_exponent p.q_one_lt.le
  let F : ℕ → Lp E 1 μ := fun j => (hf1 j).toLp (f j)
  have hF : CauchySeq F := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    by_contra hbad
    push Not at hbad
    choose i hi j hj hdist using hbad
    have hiT : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
    have hjT : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
    have hij : Tendsto (fun k => (i k,j k)) atTop atTop := by
      rw [← Filter.prod_atTop_atTop_eq]
      exact hiT.prodMk hjT
    have hdiff (k) : MemLp (fun z => f (i k) z-f (j k) z) p.q μ := (hf _).sub (hf _)
    have hb (k) : eLpNorm (fun z => f (i k) z-f (j k) z) p.q μ ≤ ENNReal.ofReal (C+C) := by
      apply (eLpNorm_sub_le (f := f (i k)) (g := f (j k)) (μ := μ) p.q_one_lt.le).trans
      simpa only [ENNReal.ofReal_add hC hC] using add_le_add (hbound (i k)) (hbound (j k))
    have hdm : TendstoInMeasure μ (fun k z => f (i k) z-f (j k) z) atTop (fun _ => (0:E)) := by
      apply tendstoInMeasure_iff_norm.mpr
      intro δ hδ
      simpa only [sub_zero,Function.comp_def] using (hc δ hδ).comp hij
    have ht := (tendsto_eLpNorm_one_of_bounded_eLpNorm μ p _ _ hdiff
      (C+C) (add_nonneg hC hC) hb hdm).2
    have hreal : Tendsto (fun k => dist (F (i k)) (F (j k))) atTop (𝓝 0) := by
      have ht' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
      simp only [sub_zero,ENNReal.toReal_zero] at ht'
      have heq (k) : dist (F (i k)) (F (j k)) =
          (eLpNorm (fun z => f (i k) z-f (j k) z) 1 μ).toReal := by
        rw [dist_edist]
        exact congrArg ENNReal.toReal (Lp.edist_toLp_toLp _ _ _ _)
      simpa only [heq,Function.comp_def] using ht'
    exact (not_le_of_gt hε) (ge_of_tendsto hreal (Eventually.of_forall hdist))
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete hF
  have hL1 : Tendsto (fun j => eLpNorm (fun z => f j z-g z) 1 μ) atTop (𝓝 0) := by
    have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' F g).mp hg
    apply ht.congr'
    filter_upwards with j
    apply eLpNorm_congr_ae
    exact (hf1 j).coeFn_toLp.sub EventuallyEq.rfl
  have hmeasure := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (1:ℝ≥0∞) ≠ 0)
    hL1
  have hgp : MemLp (g : α → E) p.q μ :=
    (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
      ((eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hbound) hmeasure
        (fun j => (hf j).aestronglyMeasurable)).trans_lt ENNReal.ofReal_lt_top)
  exact ⟨g,hgp,hL1,hmeasure⟩
/-- Product L1 convergence has a subsequence converging in spatial L1
at almost every time. No slice representative is selected. -/
private theorem exists_subseq_spatial_L1 {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : ℕ → α × β → E) (g : α × β → E)
    (hf : ∀ j, Integrable (f j) (μ.prod ν)) (hg : Integrable g (μ.prod ν))
    (hlim : Tendsto (fun j => eLpNorm (fun z => f j z-g z) 1 (μ.prod ν)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ t ∂ν,
      Tendsto (fun j => eLpNorm (fun x => f (σ j) (x,t)-g (x,t)) 1 μ) atTop (𝓝 0) := by
  let q : ℕ → β → ℝ := fun j t => ∫ x, ‖f j (x,t)-g (x,t)‖ ∂μ
  have hdiff (j) : Integrable (fun z => f j z-g z) (μ.prod ν) := (hf j).sub hg
  have hq (j) : Integrable (q j) ν := (hdiff j).integral_norm_prod_right
  have hq0 (j t) : 0 ≤ q j t := integral_nonneg fun _ => norm_nonneg _
  have hqEq (j) : eLpNorm (q j) 1 ν = eLpNorm (fun z => f j z-g z) 1 (μ.prod ν) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hq j).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hq j)]
    simp_rw [Real.norm_of_nonneg (hq0 j _)]
    change ENNReal.ofReal (∫ t, ∫ x, ‖f j (x,t)-g (x,t)‖ ∂μ ∂ν) = _
    rw [← integral_prod_symm _ (hdiff j).norm,ofReal_integral_norm_eq_lintegral_eNorm (hdiff j),
      eLpNorm_one_eq_lintegral_eNorm (hdiff j).aestronglyMeasurable]
  have hqLim : Tendsto (fun j => eLpNorm (fun t => q j t-(0:ℝ)) 1 ν) atTop (𝓝 0) := by
    simpa only [sub_zero,hqEq] using hlim
  have hqm := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (1:ℝ≥0∞) ≠ 0)
    hqLim
  obtain ⟨σ,hσ,hσlim⟩ := hqm.exists_seq_tendsto_ae
  have hsections : ∀ᵐ t ∂ν, ∀ j, Integrable (fun x => f j (x,t)-g (x,t)) μ :=
    ae_all_iff.mpr (fun j => (hdiff j).prod_left_ae)
  refine ⟨σ,hσ,?_⟩
  filter_upwards [hσlim,hsections] with t ht hti
  have heq (j) : eLpNorm (fun x => f (σ j) (x,t)-g (x,t)) 1 μ = ENNReal.ofReal (q (σ j) t) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hti (σ j)).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hti (σ j))]
  simpa only [heq,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
/-- Distributional spatial derivatives are closed under genuine L1 convergence;
compact smooth tests and their derivatives are bounded. -/
private theorem weakPartialDerivOn_of_L1_limit {n : ℕ} (D : Set (PParabolic.Space n)) (i : Fin n)
    (v g : ℕ → PParabolic.Space n → ℝ) (u h : PParabolic.Space n → ℝ)
    (hv : ∀ j, Integrable (v j) (volume.restrict D))
    (hg : ∀ j, Integrable (g j) (volume.restrict D))
    (hu : Integrable u (volume.restrict D)) (hh : Integrable h (volume.restrict D))
    (hw : ∀ j, PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn D i (v j) (g j))
    (hvl : Tendsto (fun j => eLpNorm (fun x => v j x-u x) 1 (volume.restrict D)) atTop (𝓝 0))
    (hgl : Tendsto (fun j => eLpNorm (fun x => g j x-h x) 1 (volume.restrict D)) atTop (𝓝 0)) :
    PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn D i u h := by
  intro φ hφ hcφ hsφ
  have hDφ : MemLp (fun x => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) ∞ (volume.restrict D) :=
    (((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i))).restrict D
  have hφLp : MemLp φ ∞ (volume.restrict D) :=
    (hφ.continuous.memLp_of_hasCompactSupport hcφ).restrict D
  have hvlim := (PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_eLpNorm_one_sub (volume.restrict D) v u _ hv hu hDφ hvl).2.2
  have hglim := (PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_eLpNorm_one_sub (volume.restrict D) g h φ hg hh hφLp hgl).2.2
  simp only [Real.inner_apply] at hvlim hglim
  have heq (j) := hw j φ hφ hcφ hsφ
  have hvlim' := hvlim.congr (fun j => heq j)
  exact tendsto_nhds_unique hvlim' hglim.neg
/-- Convergence in measure restricts to every smaller measure. -/
private theorem tendstoInMeasure_mono_measure {α E ι : Type*} [MeasurableSpace α] [EDist E]
    {μ ν : Measure α} (hμν : μ ≤ ν) {l : Filter ι} {f : ι → α → E} {g : α → E}
    (h : TendstoInMeasure ν f l g) : TendstoInMeasure μ f l g := by
  intro ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
    (fun _ => zero_le) (fun _ => hμν _)
/-- Compact local Cauchy limits glue to one measurable field on an arbitrary
open source domain. The gluing agrees with every compact local limit almost everywhere. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_global_limit_of_compact_cauchy {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (f : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hb : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j, MemLp (f j) p.q (volume.restrict K) ∧
        eLpNorm (f j) p.q (volume.restrict K) ≤ ENNReal.ofReal C)
    (hc : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k : ℕ × ℕ => (volume.restrict K) {z | ε ≤ ‖f k.1 z-f k.2 z‖}) atTop (𝓝 0)) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      AEStronglyMeasurable H (volume.restrict U) ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        MemLp H p.q (volume.restrict K) ∧
        Tendsto (fun j => eLpNorm (fun z => f j z-H z) 1 (volume.restrict K)) atTop (𝓝 0) ∧
        TendstoInMeasure (volume.restrict K) f atTop H := by
  classical
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let E := CompactExhaustion.choice U
  let K : ℕ → Set (PParabolic.Space n × ℝ) := fun j => Subtype.val '' E j
  have hK (j) : IsCompact (K j) := (E.isCompact j).image continuous_subtype_val
  have hKU (j) : K j ⊆ U := by rintro z ⟨y,_,rfl⟩; exact y.property
  have hcover : (⋃ j, K j) = U := by
    apply subset_antisymm (iUnion_subset hKU)
    intro z hz
    obtain ⟨j,hj⟩ := E.exists_mem (⟨z,hz⟩ : U)
    exact mem_iUnion.mpr ⟨j,⟨⟨z,hz⟩,hj,rfl⟩⟩
  have hex (j) : ∃ g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      MemLp g p.q (volume.restrict (K j)) ∧
      Tendsto (fun i => eLpNorm (fun z => f i z-g z) 1 (volume.restrict (K j))) atTop (𝓝 0) ∧
      TendstoInMeasure (volume.restrict (K j)) f atTop g := by
    let : IsFiniteMeasure (volume.restrict (K j)) := isFiniteMeasure_restrict.mpr (hK j).measure_lt_top.ne
    obtain ⟨C,hC,hb⟩ := hb (K j) (hK j) (hKU j)
    exact Wiener.LocalEnergy.Weak.exists_local_limit_of_cauchy_inMeasure (volume.restrict (K j)) p f
      (fun i => (hb i).1) C hC (fun i => (hb i).2) (hc (K j) (hK j) (hKU j))
  choose g hg hL1 hm using hex
  have hover (i j) : g i =ᵐ[volume.restrict (K i ∩ K j)] g j := by
    have hi := Wiener.LocalEnergy.Weak.tendstoInMeasure_mono_measure (μ := volume.restrict (K i ∩ K j)) (Measure.restrict_mono inter_subset_left le_rfl) (hm i)
    have hj := Wiener.LocalEnergy.Weak.tendstoInMeasure_mono_measure (μ := volume.restrict (K i ∩ K j)) (Measure.restrict_mono inter_subset_right le_rfl) (hm j)
    exact tendstoInMeasure_ae_unique hi hj
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    if h : ∃ j, z ∈ K j then g h.choose z else 0
  have hHj (j) : H =ᵐ[volume.restrict (K j)] g j := by
    have hall : ∀ᵐ z ∂volume, ∀ i, z ∈ K j ∩ K i → g j z=g i z :=
      ae_all_iff.mpr (fun i => (ae_restrict_iff' ((hK j).measurableSet.inter (hK i).measurableSet)).mp (hover j i))
    apply (ae_restrict_iff' (hK j).measurableSet).mpr
    filter_upwards [hall] with z hz hzj
    have hx : ∃ i, z ∈ K i := ⟨j,hzj⟩
    simp only [H,dif_pos hx]
    exact (hz hx.choose ⟨hzj,hx.choose_spec⟩).symm
  have hHm : AEStronglyMeasurable H (volume.restrict U) := by
    rw [← hcover]
    exact aestronglyMeasurable_iUnion_iff.mpr (fun j => (hg j).aestronglyMeasurable.congr (hHj j).symm)
  refine ⟨H,hHm,?_⟩
  intro C hC hCU
  have hCsub : C ⊆ Set.range (Subtype.val : U → PParabolic.Space n × ℝ) := by
    simpa only [Subtype.range_coe_subtype,Set.ofPred_mem_eq] using hCU
  have hCcompact : IsCompact (Subtype.val ⁻¹' C : Set U) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hC hCsub
  obtain ⟨j,hj⟩ := E.exists_superset_of_isCompact hCcompact
  have hCK : C ⊆ K j := by
    intro z hz
    exact ⟨⟨z,hCU hz⟩,hj hz,rfl⟩
  have hμ : volume.restrict C ≤ volume.restrict (K j) := Measure.restrict_mono hCK le_rfl
  have heq := (hHj j).filter_mono (ae_mono hμ)
  refine ⟨((hg j).mono_measure hμ).ae_eq heq.symm,?_,?_⟩
  · have hsmall : Tendsto (fun i => eLpNorm (fun z => f i z-g j z) 1 (volume.restrict C)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hL1 j)
        (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hμ)
    apply hsmall.congr'
    filter_upwards with i
    exact eLpNorm_congr_ae (EventuallyEq.sub EventuallyEq.rfl heq.symm)
  · exact (Wiener.LocalEnergy.Weak.tendstoInMeasure_mono_measure hμ (hm j)).congr_right heq.symm
/-- Raw spatial energy is closed under value Lp convergence and gradient L1
convergence, with limit Lp membership. No temporal continuity is needed. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.of_valueLp_gradientL1_limit {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hDb : Bornology.IsBounded D) (a b : ℝ)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (u : PParabolic.Space n × ℝ → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hv : ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b (v j) (G j))
    (hu : MemLp u p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) (hH : MemLp H p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))
    (hvl : Tendsto (fun j => eLpNorm (fun z => v j z-u z) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0))
    (hgl : Tendsto (fun j => eLpNorm (fun z => G j z-H z) 1 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0)) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u H := by
  let μ := volume.restrict D
  let ν := volume.restrict (Ioo a b)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs (IsFiniteMeasure (μ.prod ν))
  have hvalueL1 := PParabolic.Analysis.Internal.LocalEnergy.Weak.tendsto_eLpNorm_one_of_finite_exponent (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) p v u
    (fun j => (hv j).value_memLp) hu hvl
  obtain ⟨σ,hσ,hσl⟩ := Wiener.LocalEnergy.Weak.exists_subseq_spatial_L1 μ ν v u
    (fun j => (hv j).value_memLp.integrable p.q_one_lt.le) (hu.integrable p.q_one_lt.le) hvalueL1
  obtain ⟨τ,hτ,hτl⟩ := Wiener.LocalEnergy.Weak.exists_subseq_spatial_L1 μ ν (fun j => G (σ j)) H
    (fun j => (hv (σ j)).gradient_memLp.integrable p.q_one_lt.le) (hH.integrable p.q_one_lt.le)
    (hgl.comp hσ.tendsto_atTop)
  refine ⟨hu,hH,?_⟩
  have hweak : ∀ᵐ t ∂ν, ∀ j, PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => v j (x,t)) (fun x i => G j (x,t) i) :=
    ae_all_iff.mpr (fun j => (hv j).weakGradient)
  have hvm : ∀ᵐ t ∂ν, ∀ j, MemLp (fun x => v j (x,t)) p.q μ :=
    ae_all_iff.mpr (fun j => PParabolic.Analysis.Internal.ae_memLp_sections p (hv j).value_memLp)
  have hgm : ∀ᵐ t ∂ν, ∀ j, MemLp (fun x => G j (x,t)) p.q μ :=
    ae_all_iff.mpr (fun j => PParabolic.Analysis.Internal.ae_memLp_sections p (hv j).gradient_memLp)
  filter_upwards [hweak,hvm,hgm,PParabolic.Analysis.Internal.ae_memLp_sections p hu,PParabolic.Analysis.Internal.ae_memLp_sections p hH,hσl,hτl]
    with t hwt hvt hgt hut hHt hvLt hgLt
  intro i
  have hcoord : Tendsto (fun j => eLpNorm
      (fun x => G (σ (τ j)) (x,t) i-H (x,t) i) 1 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgLt (fun _ => zero_le)
    intro j
    exact eLpNorm_mono_ae (((hgt (σ (τ j))).eval_piLp i).aestronglyMeasurable.sub
      (hHt.eval_piLp i).aestronglyMeasurable)
      (Eventually.of_forall fun x => PiLp.norm_apply_le (G (σ (τ j)) (x,t)-H (x,t)) i)
  exact Wiener.LocalEnergy.Weak.weakPartialDerivOn_of_L1_limit D i
    (fun j x => v (σ (τ j)) (x,t)) (fun j x => G (σ (τ j)) (x,t) i)
    (fun x => u (x,t)) (fun x => H (x,t) i)
    (fun j => (hvt _).integrable p.q_one_lt.le)
    (fun j => ((hgt _).eval_piLp i).integrable p.q_one_lt.le)
    (hut.integrable p.q_one_lt.le) ((hHt.eval_piLp i).integrable p.q_one_lt.le)
    (fun j => hwt (σ (τ j)) i) (hvLt.comp hτ.tendsto_atTop) hcoord
/-- The measure split in the bounded-gradient compactness proof. Its inputs
are integral bounds; no signed difference testing is performed here. -/
private theorem measure_gradient_difference_split {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : Measure α) (p : PParabolic.Exponent) (v w : α → ℝ) (G H : α → PParabolic.HilbertVec n)
    (E D ε L δ c : ℝ) (hE : 0 ≤ E) (hL : 0 < L) (hc : 0 < c)
    (hG : Integrable (fun z => ‖G z‖^p.val) μ) (hH : Integrable (fun z => ‖H z‖^p.val) μ)
    (hGb : (∫ z, ‖G z‖^p.val ∂μ) ≤ E) (hHb : (∫ z, ‖H z‖^p.val ∂μ) ≤ E)
    (hI : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) (G z-H z))
      (μ.restrict {z | |v z-w z| < ε}))
    (hIb : (∫ z, inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) (G z-H z)
      ∂μ.restrict {z | |v z-w z| < ε}) ≤ D*ε)
    (hsep : ∀ ξ η : PParabolic.HilbertVec n, ‖ξ‖ ≤ L → ‖η‖ ≤ L → δ ≤ ‖ξ-η‖ →
      c ≤ inner ℝ (PParabolic.Equation.pFlux p ξ-PParabolic.Equation.pFlux p η) (ξ-η)) :
    μ {z | δ ≤ ‖G z-H z‖} ≤ ENNReal.ofReal (2*E/L^p.val)+
      μ {z | ε ≤ |v z-w z|}+ENNReal.ofReal (D*ε/c) := by
  have hLp : 0 < L^p.val := Real.rpow_pos_of_pos hL _
  have hlarge {J : α → PParabolic.HilbertVec n} (hJ : Integrable (fun z => ‖J z‖^p.val) μ)
      (hJb : (∫ z, ‖J z‖^p.val ∂μ) ≤ E) :
      μ {z | L < ‖J z‖} ≤ ENNReal.ofReal (E/L^p.val) := by
    have hh := (hJ.div_const (L^p.val)).measure_le_integral
      (Eventually.of_forall fun z => div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hLp.le)
      (s := {z | L < ‖J z‖}) (fun z hz => (le_div_iff₀ hLp).mpr (by
        simpa only [one_mul] using Real.rpow_le_rpow hL.le hz.le p.pos.le))
    rw [integral_div] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hJb hLp.le))
  let A := {z | δ ≤ ‖G z-H z‖}
  let B := {z | L < ‖G z‖}
  let C := {z | L < ‖H z‖}
  let V := {z | ε ≤ |v z-w z|}
  let R := A \ (B ∪ C ∪ V)
  have hRS : R ⊆ {z | |v z-w z| < ε} := by
    intro z hz
    change |v z-w z| < ε
    exact lt_of_not_ge (fun h => hz.2 (Or.inr (show z ∈ V from h)))
  have hR : μ R ≤ ENNReal.ofReal (D*ε/c) := by
    have hh := (hI.div_const c).measure_le_integral
      (Eventually.of_forall fun z => div_nonneg (PParabolic.Equation.Internal.pFlux_monotone p (G z) (H z)) hc.le)
      (s := R) (fun z hz => (le_div_iff₀ hc).mpr (by
        rw [one_mul]
        apply hsep (G z) (H z) (le_of_not_gt (fun h => hz.2 (Or.inl (Or.inl h))))
          (le_of_not_gt (fun h => hz.2 (Or.inl (Or.inr h)))) hz.1))
    rw [Measure.restrict_eq_self _ hRS,integral_div] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hIb hc.le))
  have hsub : A ⊆ B ∪ C ∪ V ∪ R := by
    intro z hz
    by_cases h : z ∈ B ∪ C ∪ V
    · exact Or.inl h
    · exact Or.inr ⟨hz,h⟩
  have htot : μ A ≤ μ (B ∪ C ∪ V)+μ R := (measure_mono hsub).trans (measure_union_le (B ∪ C ∪ V) R)
  have huBC : μ (B ∪ C) ≤ μ B+μ C := measure_union_le B C
  have huBCV : μ (B ∪ C ∪ V) ≤ (μ B+μ C)+μ V :=
    (measure_union_le (B ∪ C) V).trans (add_le_add huBC le_rfl)
  have htot' : μ A ≤ μ B+μ C+μ V+μ R := htot.trans (add_le_add huBCV le_rfl)
  have hlargeG := hlarge hG hGb
  have hlargeH := hlarge hH hHb
  have hsimp : ENNReal.ofReal (E/L^p.val)+ENNReal.ofReal (E/L^p.val) = ENNReal.ofReal (2*E/L^p.val) := by
    rw [← ENNReal.ofReal_add (div_nonneg hE hLp.le) (div_nonneg hE hLp.le)]
    congr 1
    ring
  have hh := add_le_add (add_le_add (add_le_add hlargeG hlargeH) (le_rfl : μ V ≤ μ V)) hR
  rw [hsimp] at hh
  exact htot'.trans hh
/-- A strongly convergent Lp sequence is Cauchy in measure on the pair net. -/
private theorem cauchy_inMeasure_of_eLpNorm_limit {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) (p : PParabolic.Exponent)
    (f : ℕ → α → E) (g : α → E) (hf : ∀ j, MemLp (f j) p.q μ) (hg : MemLp g p.q μ)
    (hl : Tendsto (fun j => eLpNorm (fun z => f j z-g z) p.q μ) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k : ℕ × ℕ => μ {z | ε ≤ ‖f k.1 z-f k.2 z‖}) atTop (𝓝 0) := by
  have hfst : Tendsto (fun k : ℕ × ℕ => k.1) atTop atTop := by
    rw [← Filter.prod_atTop_atTop_eq]
    exact Filter.tendsto_fst
  have hsnd : Tendsto (fun k : ℕ × ℕ => k.2) atTop atTop := by
    rw [← Filter.prod_atTop_atTop_eq]
    exact Filter.tendsto_snd
  have hsum := (hl.comp hfst).add (hl.comp hsnd)
  simp only [zero_add,Function.comp_def] at hsum
  have hd : Tendsto (fun k : ℕ × ℕ => eLpNorm (fun z => f k.1 z-f k.2 z) p.q μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    intro k
    have heq : (fun z => f k.1 z-f k.2 z) = (fun z => f k.1 z-g z)-(fun z => f k.2 z-g z) := by
      funext z
      exact (sub_sub_sub_cancel_right _ _ _).symm
    change eLpNorm (fun z => f k.1 z-f k.2 z) p.q μ ≤ _
    rw [heq]
    exact eLpNorm_sub_le p.q_one_lt.le
  have hmeasure : TendstoInMeasure μ (fun k : ℕ × ℕ => fun z => f k.1 z-f k.2 z) atTop (fun _ => (0:E)) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := p.q) p.q_ne_zero
    change Tendsto (fun k : ℕ × ℕ => eLpNorm (fun z => (f k.1 z-f k.2 z)-0) p.q μ) atTop (𝓝 0)
    simpa only [sub_zero] using hd
  intro ε hε
  simpa only [sub_zero] using (tendstoInMeasure_iff_norm.mp hmeasure ε hε)
/-- The three-term truncation estimate gives a Cauchy sequence in measure:
first choose the gradient cutoff L, then epsilon, then the indices. -/
private theorem cauchy_inMeasure_of_quantitative_split {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : Measure α) (p : PParabolic.Exponent) (v : ℕ → α → ℝ) (G : ℕ → α → PParabolic.HilbertVec n)
    (C : ℝ) (hC : 0 ≤ C)
    (hvalues : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k : ℕ × ℕ => μ {z | ε ≤ |v k.1 z-v k.2 z|}) atTop (𝓝 0))
    (hsplit : ∀ L δ : ℝ, 0 < L → 0 < δ → ∃ c : ℝ, 0 < c ∧
      ∀ i j : ℕ, ∀ ε : ℝ, ε ∈ Ioo 0 1 →
        μ {z | δ ≤ ‖G i z-G j z‖} ≤ ENNReal.ofReal (C/L^p.val)+
          μ {z | ε ≤ |v i z-v j z|}+ENNReal.ofReal (C*ε/c)) :
    ∀ δ : ℝ, 0 < δ →
      Tendsto (fun k : ℕ × ℕ => μ {z | δ ≤ ‖G k.1 z-G k.2 z‖}) atTop (𝓝 0) := by
  intro δ hδ
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  by_cases hηtop : η = ∞
  · exact Eventually.of_forall (fun _ => hηtop ▸ le_top)
  let r : ℝ := η.toReal
  have hr : 0 < r := ENNReal.toReal_pos hη.ne' hηtop
  have hr3 : 0 < r/3 := div_pos hr (by norm_num)
  have hLlim : Tendsto (fun L : ℝ => C/L^p.val) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop p.pos)
  obtain ⟨L,hL,hEL⟩ := ((eventually_gt_atTop (0:ℝ)).and (hLlim.eventually (gt_mem_nhds hr3))).exists
  obtain ⟨c,hc,hs⟩ := hsplit L δ hL hδ
  let ε : ℝ := min (1/2) (r*c/(3*(C+1)))
  have hCp : 0 < C+1 := by linarith only [hC]
  have hden : 0 < 3*(C+1) := mul_pos (by norm_num) hCp
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (mul_pos hr hc) hden)
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsmall : C*ε/c ≤ r/3 := by
    have hb : ε*(3*(C+1)) ≤ r*c := (le_div_iff₀ hden).mp (min_le_right _ _)
    apply (div_le_iff₀ hc).mpr
    nlinarith only [hb,hε]
  have hv := ENNReal.tendsto_nhds_zero.mp (hvalues ε hε) (ENNReal.ofReal (r/3))
    (ENNReal.ofReal_pos.mpr hr3)
  filter_upwards [hv] with k hk
  calc
    μ {z | δ ≤ ‖G k.1 z-G k.2 z‖} ≤ ENNReal.ofReal (C/L^p.val)+
        μ {z | ε ≤ |v k.1 z-v k.2 z|}+ENNReal.ofReal (C*ε/c) := hs k.1 k.2 ε ⟨hε,hε1⟩
    _ ≤ ENNReal.ofReal (r/3)+ENNReal.ofReal (r/3)+ENNReal.ofReal (r/3) :=
      add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hEL.le) hk) (ENNReal.ofReal_le_ofReal hsmall)
    _ = η := by
      rw [← ENNReal.ofReal_add hr3.le hr3.le,← ENNReal.ofReal_add (add_nonneg hr3.le hr3.le) hr3.le]
      have heq : r/3+r/3+r/3=r := by ring
      rw [heq]
      exact ENNReal.ofReal_toReal hηtop
/-- Full bounded supersolution limit with an output gradient and output Riesz measures. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_supersolution_limit_source_general {n : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U) (M : ℝ)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (u : PParabolic.Space n × ℝ → ℝ)
    (_hv : ∀ j, PParabolic.IsWeakSupersolutionWith p U (v j) (G j))
    (_hb : ∀ j, ∀ᵐ z ∂volume.restrict U, 0 ≤ v j z ∧ v j z ≤ M)
    (_hlim : ∀ᵐ z ∂volume.restrict U, Tendsto (fun j => v j z) atTop (𝓝 (u z))) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    PParabolic.IsWeakSupersolutionWith p U u H ∧
    (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      MemLp H p.q (volume.restrict K) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ j, eLpNorm (G j) p.q (volume.restrict K) ≤ ENNReal.ofReal C) ∧
      Tendsto (fun j => eLpNorm (fun z => v j z-u z) p.q (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun z => G j z-H z) 1 (volume.restrict K)) atTop (𝓝 0) ∧
      (∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ᵐ z ∂volume.restrict K, Tendsto (fun j => G (σ j) z) atTop (𝓝 (H z))) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ L δ : ℝ, 0 < L → 0 < δ →
        ∃ c : ℝ, 0 < c ∧
        (∀ ξ η : PParabolic.HilbertVec n, ‖ξ‖ ≤ L → ‖η‖ ≤ L → δ ≤ ‖ξ-η‖ →
          c ≤ inner ℝ (PParabolic.Equation.pFlux p ξ-PParabolic.Equation.pFlux p η) (ξ-η)) ∧
        ∀ i j : ℕ, ∀ ε : ℝ, ε ∈ Ioo 0 1 →
          volume (K ∩ {z | δ ≤ ‖G i z-G j z‖}) ≤ ENNReal.ofReal (C/L^p.val) +
            volume (K ∩ {z | ε ≤ |v i z-v j z|}) + ENNReal.ofReal (C*ε/c)) ∧
      TendstoInMeasure (volume.restrict K) G atTop H ∧
      TendstoInMeasure (volume.restrict K) (fun j z => PParabolic.Equation.pFlux p (G j z)) atTop
        (fun z => PParabolic.Equation.pFlux p (H z)) ∧
      Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) 1
        (volume.restrict K)) atTop (𝓝 0) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ j, eLpNorm (fun z => PParabolic.Equation.pFlux p (G j z))
        (ENNReal.ofReal (p.val/(p.val-1))) (volume.restrict K) ≤ ENNReal.ofReal C) ∧
      MemLp (fun z => PParabolic.Equation.pFlux p (H z)) (ENNReal.ofReal (p.val/(p.val-1)))
        (volume.restrict K) ∧
      (∀ j, MemLp (fun z => PParabolic.Equation.pFlux p (G j z))
        (ENNReal.ofReal (p.val/(p.val-1))) (volume.restrict K)) ∧
      ∀ V : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, MemLp V p.q (volume.restrict K) →
        (∀ j, Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G j z)) (V z)) (volume.restrict K)) ∧
        Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (V z)) (volume.restrict K) ∧
        Tendsto (fun j => ∫ z in K, inner ℝ (PParabolic.Equation.pFlux p (G j z)) (V z)) atTop
          (𝓝 (∫ z in K, inner ℝ (PParabolic.Equation.pFlux p (H z)) (V z)))) ∧
    ∃ (μ : Measure U) (ν : ℕ → Measure U),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ) (volume.restrict U) ∧
        Integrable (fun z : U => φ.val z.val) μ ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ z ∂volume.restrict U) = ∫ z : U, φ.val z.val ∂μ) ∧
      (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ) (volume.restrict U) ∧
        Integrable (fun z : U => φ.val z.val) (ν j) ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ z ∂volume.restrict U) =
          ∫ z : U, φ.val z.val ∂ν j) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Tendsto (fun j => ∫ z : U, φ.val z.val ∂ν j) atTop (𝓝 (∫ z : U, φ.val z.val ∂μ))) ∧
      (∀ K : Set U, IsCompact K →
        (∀ j, ν j (Kᶜ) = 0) → μ (Kᶜ) = 0 ∧
        Tendsto (fun j => ν j Set.univ) atTop (𝓝 (μ Set.univ))) := by
  suffices hDifference : ∀ {n : ℕ} (_hn : 1 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U) (M : ℝ)
    (K : Set (PParabolic.Space n × ℝ)) (_hK : IsCompact K) (_hKU : K ⊆ U),
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (u v : PParabolic.Space n × ℝ → ℝ) (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.IsWeakSupersolutionWith p U u G → PParabolic.IsWeakSupersolutionWith p U v H →
    (∀ᵐ z ∂volume.restrict U, 0 ≤ u z ∧ u z ≤ M) →
    (∀ᵐ z ∂volume.restrict U, 0 ≤ v z ∧ v z ≤ M) →
    ∀ ε : ℝ, ε ∈ Ioo 0 1 →
    Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) (G z-H z))
      (volume.restrict (K ∩ {z | |u z-v z| < ε})) ∧
    (∫ z in K ∩ {z | |u z-v z| < ε},
      inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) (G z-H z)) ≤ C*ε by
    have hquant : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ L δ : ℝ, 0 < L → 0 < δ →
        ∃ c : ℝ, 0 < c ∧
        (∀ ξ η : PParabolic.HilbertVec n, ‖ξ‖ ≤ L → ‖η‖ ≤ L → δ ≤ ‖ξ-η‖ →
          c ≤ inner ℝ (PParabolic.Equation.pFlux p ξ-PParabolic.Equation.pFlux p η) (ξ-η)) ∧
        ∀ i j : ℕ, ∀ ε : ℝ, ε ∈ Ioo 0 1 →
          volume (K ∩ {z | δ ≤ ‖G i z-G j z‖}) ≤ ENNReal.ofReal (C/L^p.val) +
            volume (K ∩ {z | ε ≤ |v i z-v j z|}) + ENNReal.ofReal (C*ε/c)) := by
      intro K hK hKU
      obtain ⟨E,hE,henergyBound⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bounded_gradient_power_compact p U _hU M K hK hKU
      obtain ⟨D,hD,hDiffBound⟩ := hDifference _hn p U _hU M K hK hKU
      let C : ℝ := max (2*E) D
      have hC : 0 ≤ C := (mul_nonneg (by norm_num) hE).trans (le_max_left _ _)
      refine ⟨C,hC,?_⟩
      intro L δ hL hδ
      obtain ⟨c,hc,hsep⟩ := Wiener.LocalEnergy.Weak.exists_pFlux_separation_constant p L δ hL hδ
      refine ⟨c,hc,hsep,?_⟩
      intro i j ε hε
      obtain ⟨hGi,hGib⟩ := henergyBound (v i) (G i) (_hv i) (_hb i)
      obtain ⟨hGj,hGjb⟩ := henergyBound (v j) (G j) (_hv j) (_hb j)
      obtain ⟨hI,hIb⟩ := hDiffBound (v i) (v j) (G i) (G j) (_hv i) (_hv j) (_hb i) (_hb j) ε hε
      have hμ : (volume.restrict K).restrict {z | |v i z-v j z| < ε} =
          volume.restrict (K ∩ {z | |v i z-v j z| < ε}) := by
        rw [Measure.restrict_restrict' hK.measurableSet,inter_comm]
      have hI' : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G i z)-PParabolic.Equation.pFlux p (G j z)) (G i z-G j z))
          ((volume.restrict K).restrict {z | |v i z-v j z| < ε}) := hμ ▸ hI
      have hIb' : (∫ z, inner ℝ (PParabolic.Equation.pFlux p (G i z)-PParabolic.Equation.pFlux p (G j z)) (G i z-G j z)
          ∂(volume.restrict K).restrict {z | |v i z-v j z| < ε}) ≤ D*ε := by
        rw [hμ]
        exact hIb
      have hs := Wiener.LocalEnergy.Weak.measure_gradient_difference_split (volume.restrict K) p (v i) (v j) (G i) (G j)
        E D ε L δ c hE hL hc hGi hGj hGib hGjb hI' hIb' hsep
      simp only [Measure.restrict_apply' hK.measurableSet,inter_comm] at hs
      apply hs.trans
      apply add_le_add
      · apply add_le_add _ le_rfl
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hL.le _))
      · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.1.le) hc.le)
    have hcore : ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u H ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        TendstoInMeasure (volume.restrict K) G atTop H := by
      have hGbound (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
          ∃ C : ℝ, 0 ≤ C ∧ ∀ j, MemLp (G j) p.q (volume.restrict K) ∧
            eLpNorm (G j) p.q (volume.restrict K) ≤ ENNReal.ofReal C := by
        obtain ⟨C,D,hC,_,hb⟩ := Wiener.LocalEnergy.Weak.exists_bounded_gradient_flux_norms_compact p U _hU M K hK hKU
        exact ⟨C,hC,fun j => ⟨(hb (v j) (G j) (_hv j) (_hb j)).1,(hb (v j) (G j) (_hv j) (_hb j)).2.1⟩⟩
      have hGcauchy (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
          ∀ δ : ℝ, 0 < δ → Tendsto (fun k : ℕ × ℕ =>
            (volume.restrict K) {z | δ ≤ ‖G k.1 z-G k.2 z‖}) atTop (𝓝 0) := by
        let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
        obtain ⟨C,hC,hs⟩ := hquant K hK hKU
        have hvalues := PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_values_tendsto_eLpNorm p U M v u (fun j => (_hv j).1.1) _hb _hlim K hK hKU
        have hvcauchy := Wiener.LocalEnergy.Weak.cauchy_inMeasure_of_eLpNorm_limit (volume.restrict K) p v u
          (fun j => ((_hv j).1.memLp_compact _hU hK hKU).1) hvalues.1 hvalues.2
        apply Wiener.LocalEnergy.Weak.cauchy_inMeasure_of_quantitative_split (volume.restrict K) p v G C hC
          (by simpa only [Real.norm_eq_abs] using hvcauchy)
        intro L δ hL hδ
        obtain ⟨c,hc,_,hb⟩ := hs L δ hL hδ
        refine ⟨c,hc,?_⟩
        intro i j ε hε
        simpa only [Measure.restrict_apply' hK.measurableSet,inter_comm] using hb i j ε hε
      obtain ⟨H,hHm,hlocal⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_global_limit_of_compact_cauchy p U _hU G hGbound hGcauchy
      refine ⟨H,⟨?_,hHm,?_⟩,fun K hK hKU => (hlocal K hK hKU).2.2⟩
      · exact aestronglyMeasurable_of_tendsto_ae atTop (fun j => (_hv j).1.1) _hlim
      · intro D hD hDc a b hab hQ
        let K := closure D ×ˢ Icc a b
        have hK : IsCompact K := hDc.prod isCompact_Icc
        have hKU : K ⊆ U := hQ
        have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict K := by
          rw [show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = volume.restrict (PParabolic.spaceTimeCylinder D a b) from Measure.prod_restrict D (Ioo a b)]
          apply Measure.restrict_mono _ le_rfl
          intro z hz
          exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
        have hvalues := PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_values_tendsto_eLpNorm p U M v u (fun j => (_hv j).1.1) _hb _hlim K hK hKU
        obtain ⟨hH,hL1,_⟩ := hlocal K hK hKU
        have hvlim : Tendsto (fun j => eLpNorm (fun z => v j z-u z) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvalues.2
            (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hμ)
        have hGlim : Tendsto (fun j => eLpNorm (fun z => G j z-H z) 1 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1
            (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hμ)
        exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.of_valueLp_gradientL1_limit p D (hDc.isBounded.subset subset_closure) a b v G u H
          (fun j => (_hv j).1.2.2 D hD hDc a b hab hQ)
          (hvalues.1.mono_measure hμ) (hH.mono_measure hμ) hvlim hGlim
    obtain ⟨H,henergy,hmeasure⟩ := hcore
    have hcompact (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
        MemLp H p.q (volume.restrict K) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ j, eLpNorm (G j) p.q (volume.restrict K) ≤ ENNReal.ofReal C) ∧
        Tendsto (fun j => eLpNorm (fun z => v j z-u z) p.q (volume.restrict K)) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun z => G j z-H z) 1 (volume.restrict K)) atTop (𝓝 0) ∧
        (∃ σ : ℕ → ℕ, StrictMono σ ∧
          ∀ᵐ z ∂volume.restrict K, Tendsto (fun j => G (σ j) z) atTop (𝓝 (H z))) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ L δ : ℝ, 0 < L → 0 < δ →
          ∃ c : ℝ, 0 < c ∧
          (∀ ξ η : PParabolic.HilbertVec n, ‖ξ‖ ≤ L → ‖η‖ ≤ L → δ ≤ ‖ξ-η‖ →
            c ≤ inner ℝ (PParabolic.Equation.pFlux p ξ-PParabolic.Equation.pFlux p η) (ξ-η)) ∧
          ∀ i j : ℕ, ∀ ε : ℝ, ε ∈ Ioo 0 1 →
            volume (K ∩ {z | δ ≤ ‖G i z-G j z‖}) ≤ ENNReal.ofReal (C/L^p.val) +
              volume (K ∩ {z | ε ≤ |v i z-v j z|}) + ENNReal.ofReal (C*ε/c)) ∧
        TendstoInMeasure (volume.restrict K) G atTop H ∧
        TendstoInMeasure (volume.restrict K) (fun j z => PParabolic.Equation.pFlux p (G j z)) atTop
          (fun z => PParabolic.Equation.pFlux p (H z)) ∧
        Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) 1
          (volume.restrict K)) atTop (𝓝 0) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ j, eLpNorm (fun z => PParabolic.Equation.pFlux p (G j z))
          (ENNReal.ofReal (p.val/(p.val-1))) (volume.restrict K) ≤ ENNReal.ofReal C) ∧
        MemLp (fun z => PParabolic.Equation.pFlux p (H z)) (ENNReal.ofReal (p.val/(p.val-1)))
          (volume.restrict K) ∧
        (∀ j, MemLp (fun z => PParabolic.Equation.pFlux p (G j z))
          (ENNReal.ofReal (p.val/(p.val-1))) (volume.restrict K)) ∧
        ∀ V : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, MemLp V p.q (volume.restrict K) →
          (∀ j, Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G j z)) (V z)) (volume.restrict K)) ∧
          Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (V z)) (volume.restrict K) ∧
          Tendsto (fun j => ∫ z in K, inner ℝ (PParabolic.Equation.pFlux p (G j z)) (V z)) atTop
            (𝓝 (∫ z in K, inner ℝ (PParabolic.Equation.pFlux p (H z)) (V z))) := by
      let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
      obtain ⟨C,D,hC,hD,hbounds⟩ := Wiener.LocalEnergy.Weak.exists_bounded_gradient_flux_norms_compact p U _hU M K hK hKU
      have hGj (j) := (hbounds (v j) (G j) (_hv j) (_hb j)).1
      have hGbound (j) := (hbounds (v j) (G j) (_hv j) (_hb j)).2.1
      have hFj (j) := (hbounds (v j) (G j) (_hv j) (_hb j)).2.2.1
      have hFbound (j) := (hbounds (v j) (G j) (_hv j) (_hb j)).2.2.2
      have hgm := hmeasure K hK hKU
      obtain ⟨hH,hG1⟩ := Wiener.LocalEnergy.Weak.tendsto_eLpNorm_one_of_bounded_eLpNorm (volume.restrict K)
        p G H hGj C hC hGbound hgm
      have hfm := Wiener.LocalEnergy.Weak.tendstoInMeasure_continuous_comp (volume.restrict K) G H
        (fun j => (hGj j).aestronglyMeasurable) hgm (PParabolic.Equation.pFlux p) (PParabolic.Equation.Internal.continuous_pFlux p)
      obtain ⟨hF,hF1⟩ := Wiener.LocalEnergy.Weak.tendsto_eLpNorm_one_of_bounded_eLpNorm (volume.restrict K)
        p.dual (fun j z => PParabolic.Equation.pFlux p (G j z)) (fun z => PParabolic.Equation.pFlux p (H z))
        hFj D hD hFbound hfm
      have hvalues := PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_values_tendsto_eLpNorm p U M v u (fun j => (_hv j).1.1)
        _hb _hlim K hK hKU
      refine ⟨hH,⟨C,hC,hGbound⟩,hvalues.2,hG1,hgm.exists_seq_tendsto_ae,
        ?_,hgm,hfm,hF1,⟨D,hD,hFbound⟩,hF,hFj,?_⟩
      · exact hquant K hK hKU
      · intro V hV
        exact Wiener.LocalEnergy.Weak.tendsto_integral_dual_inner_of_bounded_inMeasure (volume.restrict K) p
          (fun j z => PParabolic.Equation.pFlux p (G j z)) (fun z => PParabolic.Equation.pFlux p (H z)) hFj D hD hFbound hfm V hV
    have htest (φ : PParabolic.Analysis.smoothTestSubmodule U) :
        Tendsto (fun j => ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ z ∂volume.restrict U) atTop
          (𝓝 (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ z ∂volume.restrict U)) := by
      let K := tsupport φ.val
      have hK : IsCompact K := φ.property.2.1
      have hKU : K ⊆ U := φ.property.2.2
      let μ := volume.restrict K
      let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
      obtain ⟨hH,_,hval,_,_,_,_,_,hflux,_,hF,_,_⟩ := hcompact K hK hKU
      have hvi (j) := ((_hv j).1.memLp_compact _hU hK hKU).1
      have hui := (henergy.memLp_compact _hU hK hKU).1
      have hdt : MemLp (fun z => -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) p.dual.q μ := by
        exact ((((φ.property.1.of_le (by simp) : ContDiff ℝ 1 φ.val).continuous_fderiv (by norm_num)).clm_apply
          continuous_const).memLp_of_hasCompactSupport
            (φ.property.2.1.fderiv_apply ℝ (0,1))).neg.restrict K
      let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
      have ht := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed hdt hui hvi hval
      have hgrad : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val) ∞ μ :=
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 (φ.property.1.of_le (by simp)) φ.property.2.1 ∞ volume).restrict K
      have hFj (j) := PParabolic.Equation.Internal.memLp_pFlux p (((_hv j).1.memLp_compact _hU hK hKU).2)
      obtain ⟨hFi,hFint,hFt⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_eLpNorm_one_sub μ
        (fun j z => PParabolic.Equation.pFlux p (G j z)) (fun z => PParabolic.Equation.pFlux p (H z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val)
        (fun j => (hFj j).integrable p.dual.q_one_lt.le) (hF.integrable p.dual.q_one_lt.le) hgrad hflux
      have hsum := ht.add hFt
      have heq (w : PParabolic.Space n × ℝ → ℝ) (J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) :
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w J φ z ∂volume.restrict U) =
            ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w J φ z ∂μ := by
        have hz (z : PParabolic.Space n × ℝ) (hz : z ∉ K) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w J φ z=0 :=
          PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p w J φ.val hz
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun z hzU => hz z (fun hzK => hzU (hKU hzK))),
          setIntegral_eq_integral_of_forall_compl_eq_zero hz]
      have hiT (j) := hdt.integrable_mul (hvi j)
      have hiTu := hdt.integrable_mul hui
      have hsumeq (w : PParabolic.Space n × ℝ → ℝ) (J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
          (hT : Integrable (fun z => -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z*w z) μ)
          (hX : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (J z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) μ) :
          (∫ z, -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z*w z ∂μ)+
            (∫ z, inner ℝ (PParabolic.Equation.pFlux p (J z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂μ) =
              ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w J φ z ∂μ := by
        rw [← integral_add hT hX]
        apply integral_congr_ae
        filter_upwards with z
        dsimp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
        ring
      simpa only [hsumeq (v _) (G _) (hiT _) (hFi _),hsumeq u H hiTu hFint,heq] using hsum
    have hweak : PParabolic.IsWeakSupersolutionWith p U u H := by
      refine ⟨henergy,?_⟩
      intro φ hφ
      exact ge_of_tendsto (htest φ) (Eventually.of_forall fun j => (_hv j).2 φ hφ)
    obtain ⟨μ,hμfinite,hμregular,hμ⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.exists_riesz_measure (hu := hweak) _hU)
    choose ν hνfinite hνregular hν using (fun j => (PParabolic.IsWeakSupersolutionWith.Internal.exists_riesz_measure (hu := (_hv j)) _hU))
    have hmtest (φ : PParabolic.Analysis.smoothTestSubmodule U) :
        Tendsto (fun j => ∫ z : U, φ.val z.val ∂ν j) atTop (𝓝 (∫ z : U, φ.val z.val ∂μ)) := by
      simpa only [(hν _ φ).2.2,(hμ φ).2.2] using htest φ
    refine ⟨H,hweak,hcompact,μ,ν,hμfinite,hμregular,
      fun j => ⟨hνfinite j,hνregular j⟩,hμ,hν,hmtest,?_⟩
    intro K hK hsupp
    let : IsLocallyFiniteMeasure μ := hμfinite
    let : Measure.Regular μ := hμregular
    let : ∀ j, IsLocallyFiniteMeasure (ν j) := hνfinite
    let : ∀ j, Measure.Regular (ν j) := hνregular
    have hs (j) : (ν j).support ⊆ K :=
      Measure.support_subset_of_isClosed hK.isClosed (by simpa only [mem_ae_iff] using hsupp j)
    obtain ⟨_,hzero,_,_,hmass,_⟩ := PParabolic.Analysis.Internal.PotentialTheory.common_compact_support_mass_limit U _hU ν μ K hK hs hmtest
    exact ⟨hzero,hmass⟩
  exact @PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bounded_difference_truncation_constant_general

/-- The `2 ≤ n` form of `bounded_supersolution_limit_source_general`. -/
theorem _root_.PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U) (M : ℝ)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (u : PParabolic.Space n × ℝ → ℝ)
    (_hv : ∀ j, PParabolic.IsWeakSupersolutionWith p U (v j) (G j))
    (_hb : ∀ j, ∀ᵐ z ∂volume.restrict U, 0 ≤ v j z ∧ v j z ≤ M)
    (_hlim : ∀ᵐ z ∂volume.restrict U, Tendsto (fun j => v j z) atTop (𝓝 (u z))) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    PParabolic.IsWeakSupersolutionWith p U u H ∧
    (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      MemLp H p.q (volume.restrict K) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ j, eLpNorm (G j) p.q (volume.restrict K) ≤ ENNReal.ofReal C) ∧
      Tendsto (fun j => eLpNorm (fun z => v j z-u z) p.q (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun z => G j z-H z) 1 (volume.restrict K)) atTop (𝓝 0) ∧
      (∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ᵐ z ∂volume.restrict K, Tendsto (fun j => G (σ j) z) atTop (𝓝 (H z))) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ L δ : ℝ, 0 < L → 0 < δ →
        ∃ c : ℝ, 0 < c ∧
        (∀ ξ η : PParabolic.HilbertVec n, ‖ξ‖ ≤ L → ‖η‖ ≤ L → δ ≤ ‖ξ-η‖ →
          c ≤ inner ℝ (PParabolic.Equation.pFlux p ξ-PParabolic.Equation.pFlux p η) (ξ-η)) ∧
        ∀ i j : ℕ, ∀ ε : ℝ, ε ∈ Ioo 0 1 →
          volume (K ∩ {z | δ ≤ ‖G i z-G j z‖}) ≤ ENNReal.ofReal (C/L^p.val) +
            volume (K ∩ {z | ε ≤ |v i z-v j z|}) + ENNReal.ofReal (C*ε/c)) ∧
      TendstoInMeasure (volume.restrict K) G atTop H ∧
      TendstoInMeasure (volume.restrict K) (fun j z => PParabolic.Equation.pFlux p (G j z)) atTop
        (fun z => PParabolic.Equation.pFlux p (H z)) ∧
      Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) 1
        (volume.restrict K)) atTop (𝓝 0) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ j, eLpNorm (fun z => PParabolic.Equation.pFlux p (G j z))
        (ENNReal.ofReal (p.val/(p.val-1))) (volume.restrict K) ≤ ENNReal.ofReal C) ∧
      MemLp (fun z => PParabolic.Equation.pFlux p (H z)) (ENNReal.ofReal (p.val/(p.val-1)))
        (volume.restrict K) ∧
      (∀ j, MemLp (fun z => PParabolic.Equation.pFlux p (G j z))
        (ENNReal.ofReal (p.val/(p.val-1))) (volume.restrict K)) ∧
      ∀ V : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, MemLp V p.q (volume.restrict K) →
        (∀ j, Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G j z)) (V z)) (volume.restrict K)) ∧
        Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (V z)) (volume.restrict K) ∧
        Tendsto (fun j => ∫ z in K, inner ℝ (PParabolic.Equation.pFlux p (G j z)) (V z)) atTop
          (𝓝 (∫ z in K, inner ℝ (PParabolic.Equation.pFlux p (H z)) (V z)))) ∧
    ∃ (μ : Measure U) (ν : ℕ → Measure U),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ) (volume.restrict U) ∧
        Integrable (fun z : U => φ.val z.val) μ ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ z ∂volume.restrict U) = ∫ z : U, φ.val z.val ∂μ) ∧
      (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ) (volume.restrict U) ∧
        Integrable (fun z : U => φ.val z.val) (ν j) ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ z ∂volume.restrict U) =
          ∫ z : U, φ.val z.val ∂ν j) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Tendsto (fun j => ∫ z : U, φ.val z.val ∂ν j) atTop (𝓝 (∫ z : U, φ.val z.val ∂μ))) ∧
      (∀ K : Set U, IsCompact K →
        (∀ j, ν j (Kᶜ) = 0) → μ (Kᶜ) = 0 ∧
        Tendsto (fun j => ν j Set.univ) atTop (𝓝 (μ Set.univ))) :=
  PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_supersolution_limit_source_general (by omega) p U _hU M v G u _hv _hb _hlim
end Wiener.LocalEnergy.Weak
