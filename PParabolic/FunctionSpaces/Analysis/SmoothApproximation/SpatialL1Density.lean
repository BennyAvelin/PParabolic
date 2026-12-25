/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.SmoothApproximation.CompactL1Control
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Family
public import PParabolic.FunctionSpaces.Analysis.SmoothApproximation.BoundedSpatial
public import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
public import PParabolic.FunctionSpaces.Sobolev.Poincare.BallMeanL1
public import PParabolic.FunctionSpaces.Analysis.SmoothApproximation.RadialCutoffs
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletTruncation
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
public import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal Topology
namespace Wiener

theorem _root_.PParabolic.FunctionSpaces.Internal.exists_bounded_zeroTrace_smooth_simultaneous_L1_approximation
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) (hu1 : Integrable u.toFun (volume.restrict D))
    (M : ℝ) (hM : 0 ≤ M) (huM : ∀ᵐ x ∂volume.restrict D, |u x| ≤ M) :
    ∃ a : ℕ → PParabolic.Space n → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (a k) ∧ HasCompactSupport (a k) ∧
        tsupport (a k) ⊆ D ∧ ∀ x, |a k x| ≤ M) ∧
      Tendsto (fun k => eLpNorm (fun x => a k x-u x) p.q (volume.restrict D)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => a k x-u x) 1 (volume.restrict D)) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun k => eLpNorm
        (fun x => fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i) p.q (volume.restrict D)) atTop (𝓝 0)) ∧
      ((∀ᵐ x ∂volume.restrict D, 0 ≤ u x) → ∀ k x, 0 ≤ a k x) := by
  classical
  let μ := (volume : Measure (PParabolic.Space n)).restrict D
  obtain ⟨b,hb,hbv,hbg,hbp⟩ := PParabolic.FunctionSpaces.Internal.exists_bounded_zeroTrace_smooth_approximation p hD u M hM huM
  have hbm (j : ℕ) : MemLp (b j) p.q μ :=
    ((hb j).1.continuous.memLp_of_hasCompactSupport (hb j).2.1).restrict D
  obtain ⟨χ,C,hC,hχ,hχlim,hDχlim⟩ := PParabolic.FunctionSpaces.Internal.exists_smooth_radial_cutoff_sequence n
  have hχm (k : ℕ) : AEStronglyMeasurable (χ k) μ := (hχ k).1.continuous.aestronglyMeasurable
  have hχb (k : ℕ) (x : PParabolic.Space n) : |χ k x| ≤ 1 := by
    rw [abs_of_nonneg ((hχ k).2.2.1 x).1]
    exact ((hχ k).2.2.1 x).2
  let ε : ℕ → ℝ≥0∞ := fun k => (↑(k+1) : ℝ≥0∞)⁻¹
  have hε : Tendsto ε atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hεpos (k : ℕ) : 0 < ε k := by
    dsimp only [ε]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (k+1))
  have hchoice (k : ℕ) : ∃ j : ℕ, k ≤ j ∧
      eLpNorm (fun x => χ k x*(b j x-u x)) 1 μ < ε k := by
    have ht := PParabolic.Analysis.Internal.tendsto_eLpNorm_compact_multiplier_sub_one p hbm u.memLp hbv
      (hχ k).1.continuous (hχ k).2.1 (hχ k).2.2.1
    exact ((eventually_ge_atTop k).and (ht.eventually_lt_const (hεpos k))).exists
  choose j hjge hj using hchoice
  have hjlim : Tendsto j atTop atTop := tendsto_atTop_mono hjge tendsto_id
  have hbvl : Tendsto (fun k => eLpNorm (fun x => b (j k) x-u x) p.q μ) atTop (𝓝 0) := hbv.comp hjlim
  let a : ℕ → PParabolic.Space n → ℝ := fun k x => χ k x*b (j k) x
  have has (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a k) := (hχ k).1.mul (hb (j k)).1
  have hac (k : ℕ) : HasCompactSupport (a k) := (hb (j k)).2.1.mul_left
  have hameas (k : ℕ) : AEStronglyMeasurable (a k) μ := (has k).continuous.aestronglyMeasurable
  have hvErr : Tendsto (fun k => eLpNorm (fun x => χ k x*(b (j k) x-u x)) p.q μ) atTop (𝓝 0) :=
    PParabolic.Analysis.Internal.tendsto_eLpNorm_bounded_smul_zero (fun k => Eventually.of_forall (hχb k))
      (fun k => (hχm k).smul ((hbm (j k)).aestronglyMeasurable.sub u.memLp.aestronglyMeasurable)) hbvl
  have hvTail := PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_cutoff_mul_sub (ENNReal.ofReal_pos.mpr p.pos).ne'
    p.q_lt_top.ne hχm (fun k => (hχ k).2.2.1) (Eventually.of_forall hχlim) u.memLp
  have hvalue : Tendsto (fun k => eLpNorm (fun x => a k x-u x) p.q μ) atTop (𝓝 0) := by
    have ht := PParabolic.Analysis.Internal.tendsto_eLpNorm_add_zero (show 1 ≤ p.q from Fact.out)
      (fun k => (hχm k).mul ((hbm (j k)).aestronglyMeasurable.sub u.memLp.aestronglyMeasurable))
      (fun k => ((hχm k).smul u.memLp.aestronglyMeasurable).sub u.memLp.aestronglyMeasurable) hvErr hvTail
    apply ht.congr
    intro k
    apply eLpNorm_congr_ae
    exact Eventually.of_forall fun x => by change χ k x*(b (j k) x-u x)+(χ k x*u x-u x) = a k x-u x; dsimp [a]; ring
  have hvalue1 : Tendsto (fun k => eLpNorm (fun x => a k x-u x) 1 μ) atTop (𝓝 0) := by
    have ht := PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_cutoff_mul_sub (by simp : (1 : ℝ≥0∞) ≠ 0)
      ENNReal.one_ne_top hχm (fun k => (hχ k).2.2.1) (Eventually.of_forall hχlim)
      (memLp_one_iff_integrable.mpr hu1)
    apply PParabolic.Analysis.Internal.tendsto_eLpNorm_sub_of_diagonal_error le_rfl hε
      (fun k => (hameas k).sub ((hχm k).mul u.memLp.aestronglyMeasurable))
      (fun k => ((hχm k).mul u.memLp.aestronglyMeasurable).sub u.memLp.aestronglyMeasurable) ?_ ht
    intro k
    have he : (fun x => a k x-χ k x*u x) = fun x => χ k x*(b (j k) x-u x) := by
      funext x; dsimp [a]; ring
    change eLpNorm (fun x => a k x-χ k x*u x) 1 μ ≤ ε k
    rw [he]
    exact (hj k).le
  have hcoord (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i) p.q μ) atTop (𝓝 0) := by
    let d : ℕ → PParabolic.Space n → ℝ := fun k x => fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i)
    have hdm (k : ℕ) : AEStronglyMeasurable (d k) μ :=
      (((hχ k).1.continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable
    have hdb (k : ℕ) (x : PParabolic.Space n) : |d k x| ≤ C := by
      have hden : (1:ℝ) ≤ (k:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
      calc
        |d k x| = ‖fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (χ k) x‖*‖PParabolic.FunctionSpaces.Internal.basisVec i‖ := (fderiv ℝ (χ k) x).le_opNorm _
        _ = ‖fderiv ℝ (χ k) x‖ := by simp only [PParabolic.FunctionSpaces.Internal.basisVec,Pi.norm_single,norm_one,mul_one]
        _ ≤ C/((k:ℝ)+1) := (hχ k).2.2.2 x
        _ ≤ C := div_le_self hC hden
    have hdl (x : PParabolic.Space n) : Tendsto (fun k => d k x) atTop (𝓝 0) := by
      have hc : Continuous (fun L : PParabolic.Space n →L[ℝ] ℝ => L (PParabolic.FunctionSpaces.Internal.basisVec i)) := continuous_id.clm_apply continuous_const
      have ht := hc.continuousAt.tendsto.comp (hDχlim x)
      simpa only [d,Function.comp_def,zero_apply] using ht
    have hbdm (k : ℕ) : AEStronglyMeasurable (fun x => fderiv ℝ (b (j k)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) μ :=
      ((((hb (j k)).1).continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable
    have hbase : Tendsto (fun k => eLpNorm
        (fun x => fderiv ℝ (b (j k)) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i) p.q μ) atTop (𝓝 0) := by
      have ht := hbg.comp hjlim
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      intro k
      apply eLpNorm_mono ((hbdm k).sub (u.gradMemLp i).aestronglyMeasurable)
      intro x
      exact PiLp.norm_apply_le (PParabolic.FunctionSpaces.smoothSpatialGradient (b (j k)) x-PParabolic.HilbertVec.ofVec (u.grad x)) i
    let E1 := fun k x => χ k x*(fderiv ℝ (b (j k)) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i)
    let E2 := fun k x => d k x*(b (j k) x-u x)
    let E3 := fun k x => χ k x*u.grad x i-u.grad x i
    let E4 := fun k x => d k x*u x
    have hm1 (k : ℕ) : AEStronglyMeasurable (E1 k) μ := (hχm k).mul ((hbdm k).sub (u.gradMemLp i).aestronglyMeasurable)
    have hm2 (k : ℕ) : AEStronglyMeasurable (E2 k) μ := (hdm k).mul ((hbm (j k)).aestronglyMeasurable.sub u.memLp.aestronglyMeasurable)
    have hm3 (k : ℕ) : AEStronglyMeasurable (E3 k) μ := ((hχm k).mul (u.gradMemLp i).aestronglyMeasurable).sub (u.gradMemLp i).aestronglyMeasurable
    have hm4 (k : ℕ) : AEStronglyMeasurable (E4 k) μ := (hdm k).mul u.memLp.aestronglyMeasurable
    have hl1 : Tendsto (fun k => eLpNorm (E1 k) p.q μ) atTop (𝓝 0) :=
      PParabolic.Analysis.Internal.tendsto_eLpNorm_bounded_smul_zero (fun k => Eventually.of_forall (hχb k)) hm1 hbase
    have hl2 : Tendsto (fun k => eLpNorm (E2 k) p.q μ) atTop (𝓝 0) :=
      PParabolic.Analysis.Internal.tendsto_eLpNorm_bounded_smul_zero (fun k => Eventually.of_forall (hdb k)) hm2 hbvl
    have hl3 : Tendsto (fun k => eLpNorm (E3 k) p.q μ) atTop (𝓝 0) :=
      PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_cutoff_mul_sub (ENNReal.ofReal_pos.mpr p.pos).ne' p.q_lt_top.ne
        hχm (fun k => (hχ k).2.2.1) (Eventually.of_forall hχlim) (u.gradMemLp i)
    have hl4 : Tendsto (fun k => eLpNorm (E4 k) p.q μ) atTop (𝓝 0) := by
      have ht := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
        (ENNReal.ofReal_pos.mpr p.pos).ne' p.q_lt_top.ne hm4 MemLp.zero (u.memLp.const_mul C)
        (fun k => Eventually.of_forall (fun x => by
          change ‖d k x*u x‖ ≤ ‖C*u x‖
          simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg hC]
          exact mul_le_mul_of_nonneg_right (hdb k x) (abs_nonneg (u x))))
        (Eventually.of_forall (fun x => by
          change Tendsto (fun k => d k x*u x) atTop (𝓝 (0 : ℝ))
          simpa only [zero_mul] using (hdl x).mul_const (u x)))
      change Tendsto (fun k => eLpNorm (fun x => E4 k x-0) p.q μ) atTop (𝓝 0) at ht
      simpa only [sub_zero] using ht
    have ht12 := PParabolic.Analysis.Internal.tendsto_eLpNorm_add_zero (show 1 ≤ p.q from Fact.out) hm1 hm2 hl1 hl2
    have ht34 := PParabolic.Analysis.Internal.tendsto_eLpNorm_add_zero (show 1 ≤ p.q from Fact.out) hm3 hm4 hl3 hl4
    have ht := PParabolic.Analysis.Internal.tendsto_eLpNorm_add_zero (show 1 ≤ p.q from Fact.out)
      (fun k => (hm1 k).add (hm2 k)) (fun k => (hm3 k).add (hm4 k)) ht12 ht34
    apply ht.congr
    intro k
    apply eLpNorm_congr_ae
    exact Eventually.of_forall fun x => by
      change (E1 k x+E2 k x)+(E3 k x+E4 k x) = fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i
      have he : fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
          χ k x*fderiv ℝ (b (j k)) x (PParabolic.FunctionSpaces.Internal.basisVec i)+b (j k) x*d k x := by
        rw [show a k = χ k*b (j k) from rfl,fderiv_mul
          (((hχ k).1.differentiable (by norm_num)) x) (((hb (j k)).1.differentiable (by norm_num)) x)]
        rfl
      rw [he]
      dsimp [E1,E2,E3,E4]
      ring
  refine ⟨a,?_,hvalue,hvalue1,hcoord,?_⟩
  · intro k
    refine ⟨has k,hac k,?_,?_⟩
    · exact tsupport_mul_subset_right.trans (hb (j k)).2.2.1
    · intro x
      rw [show a k x = χ k x*b (j k) x from rfl,abs_mul,abs_of_nonneg ((hχ k).2.2.1 x).1]
      exact (mul_le_mul_of_nonneg_left ((hb (j k)).2.2.2 x) ((hχ k).2.2.1 x).1).trans
        (mul_le_of_le_one_left hM ((hχ k).2.2.1 x).2)
  · intro hpos k x
    exact mul_nonneg ((hχ k).2.2.1 x).1 (hbp hpos (j k) x)

end Wiener
end
