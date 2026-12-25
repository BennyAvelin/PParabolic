/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.PositiveLevelPersistence
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Degenerate

/-- Nonnegativity and the exact capped deficit at both source endpoint slices. -/
private theorem positive_level_endpoint_deficits {n : ℕ} (r k s τ top : ℝ) (y : PParabolic.Space n)
    (hr : 0 < r) (hk : 0 < k) (hst : s < τ) (htt : τ < top)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hcover : PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ Ioo s top ⊆ U)
    (hnon : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z)
    (hs : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u s 1)
    (ht : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u τ (-1)) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u s 1 ∧
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u τ (-1) ∧
    MemLp (fun x => u (x,s)) 2 (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2))) ∧
    MemLp (fun x => u (x,τ)) 2 (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2))) ∧
    (∀ᵐ x ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)),
      0 ≤ u (x,s) ∧ min k (max (k-u (x,s)) 0) = max (k-u (x,s)) 0 ∧
        0 ≤ max (k-u (x,s)) 0 ∧ max (k-u (x,s)) 0 ≤ k) ∧
    (∀ᵐ x ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)),
      0 ≤ u (x,τ) ∧ min k (max (k-u (x,τ)) 0) = max (k-u (x,τ)) 0 ∧
        0 ≤ max (k-u (x,τ)) 0 ∧ max (k-u (x,τ)) 0 ≤ k) := by
  let D := PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)
  have hDU : D ×ˢ Ioo s τ ⊆ U := by
    intro z hz
    apply hcover
    refine ⟨?_, hz.2.1, lt_trans hz.2.2 htt⟩
    exact (show PParabolic.spatialLength (z.1-y) < 3*r/2 from hz.1).trans (by linarith)
  have hn := hnon.filter_mono (ae_mono (Measure.restrict_mono hDU le_rfl))
  have hrs : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,s+a)-u (x,s)) 2
        (volume.restrict D)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [one_mul] using hs.2
  have hlt : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,τ-a)-u (x,τ)) 2
        (volume.restrict D)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_one_mul, sub_eq_add_neg] using ht.2
  have hns := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_right_l2_slice D s τ hst u hn hs.1 hrs
  have hnt := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_left_l2_slice D s τ hst u hn ht.1 hlt
  refine ⟨hs, ht, hs.1, ht.1, ?_, ?_⟩
  · filter_upwards [hns] with x hx
    have hb : max (k-u (x,s)) 0 ≤ k := max_le (by linarith) hk.le
    exact ⟨hx, min_eq_right hb, le_max_right _ _, hb⟩
  · filter_upwards [hnt] with x hx
    have hb : max (k-u (x,τ)) 0 ≤ k := max_le (by linarith) hk.le
    exact ⟨hx, min_eq_right hb, le_max_right _ _, hb⟩
private theorem positive_level_initial_shell_energy_all_dimensions {n : ℕ} (hn : 0 < n)
    (r k gamma s top : ℝ) (y : PParabolic.Space n) (hr : 0 < r) (hk : 0 < k)
    (hg : 0 < gamma) (hg1 : gamma ≤ 1) (hst : s < top)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hcover : PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ Ioo s top ⊆ U)
    (hnon : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z)
    (hs : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u s 1)
    (hdonor : ENNReal.ofReal gamma*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
      volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ k < u (x,s)}) :
    Integrable (fun x => (max (k-u (x,s)) 0)^2)
      (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y ((1+gamma/(5*(n : ℝ)))*r))) ∧
    (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y ((1+gamma/(5*(n : ℝ)))*r), (max (k-u (x,s)) 0)^2) ≤
      (1-3*gamma/4)*k^2*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by
  have hnpos : 0 < n := hn
  have hn2 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have he0 : 0 < gamma/(5*(n : ℝ)) := div_pos hg (by positivity)
  have he1 : gamma/(5*(n : ℝ)) ≤ 1/5 := by
    apply (div_le_iff₀ (by positivity : 0 < 5*(n : ℝ))).mpr
    linarith only [hg1,hn2]
  let D := PParabolic.FunctionSpaces.quantitativePhysicalBall y ((1+gamma/(5*(n : ℝ)))*r)
  let A := PParabolic.FunctionSpaces.quantitativePhysicalBall y r
  let L := PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)
  have hDL : D ⊆ L := by
    intro x hx
    change PParabolic.spatialLength (x-y) < _ at hx ⊢
    exact hx.trans (by nlinarith only [he1,hr])
  have hAD : A ⊆ D := by
    intro x hx
    change PParabolic.spatialLength (x-y) < _ at hx ⊢
    exact hx.trans (by nlinarith only [he0,hr])
  have hLU : L ×ˢ Ioo s top ⊆ U := by
    intro z hz
    apply hcover
    refine ⟨?_,hz.2⟩
    have hzx : PParabolic.spatialLength (z.1-y) < 3*r/2 := hz.1
    exact hzx.trans (by linarith only [hr])
  have havg : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,s+a)-u (x,s)) 2
        (volume.restrict L)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [one_mul] using hs.2
  have hnL := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_right_l2_slice L s top hst u
    (hnon.filter_mono (ae_mono (Measure.restrict_mono hLU le_rfl))) hs.1 havg
  let mu : Measure (PParabolic.Space n) := volume.restrict D
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y _).measure_lt_top.ne
  have hdon : ENNReal.ofReal gamma*volume A ≤ mu {x | k < u (x,s)} := by
    apply hdonor.trans
    rw [Measure.restrict_apply' (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y _).measurableSet]
    apply measure_mono
    intro x hx
    exact ⟨hx.2,hAD hx.1⟩
  have hvA : volume A ≠ ∞ := (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y r).measure_lt_top.ne
  obtain ⟨hwi,hi⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_donor_quadratic_bound mu (fun x => u (x,s)) (volume A) hvA hk hg.le
    (hs.1.aestronglyMeasurable.mono_measure (Measure.restrict_mono hDL le_rfl))
    (hnL.filter_mono (ae_mono (Measure.restrict_mono hDL le_rfl))) hdon
  have hvol := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.volume_physical_ball_homothety y r (1+gamma/(5*(n : ℝ))) (by linarith only [he0])
  have hvr : (volume D).toReal = (1+gamma/(5*(n : ℝ)))^n*(volume A).toReal := by
    dsimp only [D,A]
    rw [hvol,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_pos (by linarith only [he0]) n).le]
  have hbnd := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_shell_coefficient n hnpos gamma hg.le hg1
  have hreal : (mu univ).toReal-gamma*(volume A).toReal ≤
      (1-3*gamma/4)*(volume A).toReal := by
    rw [show mu univ = volume D by exact Measure.restrict_apply_univ D, hvr]
    nlinarith only [mul_le_mul_of_nonneg_right hbnd (ENNReal.toReal_nonneg (a := volume A))]
  refine ⟨hwi,hi.trans ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left hreal (sq_nonneg k)]

/-- The source endpoint and shell estimate, valid in every positive dimension. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_positive_level_endpoint_shell {n : ℕ} (hn : 0 < n) (p : PParabolic.Exponent) :
    ∃ A : ℝ, 0 < A ∧ ∀ (r k gamma s top : ℝ) (y : PParabolic.Space n),
      0 < r → 0 < k → 0 < gamma → gamma ≤ 1 →
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n), IsOpen U →
      (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ Ioo s top) ⊆ U →
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u s 1 →
      ENNReal.ofReal gamma * volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
        volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ k < u (x,s)} →
      ∀ tau : ℝ, tau ∈ Ioo s top →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u tau (-1) →
      (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r, (max (k-u (x,tau)) 0)^2) ≤
        (1-3*gamma/4)*k^2*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal +
          A*k^p.val*(tau-s)/((gamma/(5*(n : ℝ)))*r)^p.val *
            (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by
  obtain ⟨Ctest,hCtest,henergy⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_negative_truncation_endpoint_constant p
  obtain ⟨K,hK,hcutoff⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_positive_level_spatial_cutoff n
  let A := (Ctest+1)*(K+1)^p.val*((2 : ℝ)^n+1)
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨A,hA,?_⟩
  intro r k gamma s top y hr hk hg hg1 U u G _hU hcover hu hnon hs hdonor tau ht hgood
  let D := PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)
  let eps := gamma/(5*(n : ℝ))
  let R := (1+eps)*r
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < 5*(n : ℝ) := by linarith only [hnR]
  have heps : 0 < eps := div_pos hg hn0
  have heps_small : eps < 1/2 := by
    apply (div_lt_iff₀ hn0).mpr
    linarith only [hg1,hnR]
  have hR : r < R := by dsimp only [R]; nlinarith only [heps,hr]
  have hRD : R < 3*r/2 := by dsimp only [R]; nlinarith only [heps_small,hr]
  have hBsub : PParabolic.FunctionSpaces.quantitativePhysicalBall y r ⊆ D := by
    intro x hx
    exact (show PParabolic.spatialLength (x-y) < r from hx).trans (by linarith only [hr])
  have hRsub : PParabolic.FunctionSpaces.quantitativePhysicalBall y R ⊆ D := by
    intro x hx
    exact (show PParabolic.spatialLength (x-y) < R from hx).trans hRD
  have hcl : closure D ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) := by
    have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-y)) := by
      simp only [PParabolic.Analysis.spatialLength_eq_norm]
      exact ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
    have hclosed : closure D ⊆ {x | PParabolic.spatialLength (x-y) ≤ 3*r/2} :=
      closure_minimal (fun _ hx => (show PParabolic.spatialLength (_-y) < 3*r/2 from hx).le)
        (isClosed_le hlen continuous_const)
    exact fun x hx => (hclosed hx).trans_lt (by linarith only [hr] : 3*r/2 < 2*r)
  have hQ : closure D ×ˢ Ioo s tau ⊆ U :=
    (Set.prod_mono hcl (Ioo_subset_Ioo le_rfl ht.2.le)).trans hcover
  have hDU : D ×ˢ Ioo s tau ⊆ U := (Set.prod_mono subset_closure subset_rfl).trans hQ
  have hnsource : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s tau), 0 ≤ u z :=
    hnon.filter_mono (ae_mono (Measure.restrict_mono hDU le_rfl))
  have hnon' : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s tau, 0 ≤ u z := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using hnsource
  obtain ⟨f,L,hf,_hcf,hL,hf01,hfone,hsf,hgrad⟩ := hcutoff y r R hr hR
  have hB : 0 ≤ K/(R-r) := div_nonneg hK.le (sub_pos.mpr hR).le
  have hcompact : IsCompact (closure D) :=
    (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y (3*r/2)).isCompact_closure
  have henergy' := henergy n U u G hu D (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y (3*r/2))
    hcompact s tau ht.1 hQ hnon' f L hf hL hf01 (hsf.trans hRsub)
      (K/(R-r)) hB hgrad k hk hs hgood
  have hDf : volume D ≠ ∞ := (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y (3*r/2)).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  have hcS := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic (volume.restrict D) hk.le (fun x => u (x,s)) hs.1.aestronglyMeasurable
  have hcT := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic (volume.restrict D) hk.le (fun x => u (x,tau)) hgood.1.aestronglyMeasurable
  have hfzero : ∀ x ∉ PParabolic.FunctionSpaces.quantitativePhysicalBall y R, f x = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun ht => hx (hsf ht))
  have hsandT := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cutoff_energy_sandwich (volume.restrict D)
    (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) (PParabolic.FunctionSpaces.quantitativePhysicalBall y R)
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measurableSet
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y R).measurableSet
    (fun x => (min k (max (k-u (x,tau)) 0))^2) f p.pos hcT
    (Eventually.of_forall fun _ => sq_nonneg _) hf.continuous.aestronglyMeasurable hf01 hfone hfzero).1
  have hsandS := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cutoff_energy_sandwich (volume.restrict D)
    (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) (PParabolic.FunctionSpaces.quantitativePhysicalBall y R)
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measurableSet
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y R).measurableSet
    (fun x => (min k (max (k-u (x,s)) 0))^2) f p.pos hcS
    (Eventually.of_forall fun _ => sq_nonneg _) hf.continuous.aestronglyMeasurable hf01 hfone hfzero).2
  rw [Measure.restrict_restrict (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measurableSet,
    inter_eq_left.mpr hBsub] at hsandT
  rw [Measure.restrict_restrict (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y R).measurableSet,
    inter_eq_left.mpr hRsub] at hsandS
  have hrightOrder : ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,s) := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_right_l2_slice D s tau ht.1 u hnsource hs.1
    simpa only [one_mul] using hs.2
  have hleftOrder : ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,tau) := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_left_l2_slice D s tau ht.1 u hnsource hgood.1
    simpa only [neg_one_mul,← sub_eq_add_neg] using hgood.2
  have htermEq : (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r, (min k (max (k-u (x,tau)) 0))^2) =
      ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r, (max (k-u (x,tau)) 0)^2 := by
    apply integral_congr_ae
    filter_upwards [hleftOrder.filter_mono (ae_mono (Measure.restrict_mono hBsub le_rfl))] with x hx
    rw [min_eq_right (max_le (by linarith only [hx]) hk.le)]
  have hbotEq : (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y R, (min k (max (k-u (x,s)) 0))^2) =
      ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y R, (max (k-u (x,s)) 0)^2 := by
    apply integral_congr_ae
    filter_upwards [hrightOrder.filter_mono (ae_mono (Measure.restrict_mono hRsub le_rfl))] with x hx
    rw [min_eq_right (max_le (by linarith only [hx]) hk.le)]
  rw [htermEq] at hsandT
  rw [hbotEq] at hsandS
  have hcompare : (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r, (max (k-u (x,tau)) 0)^2) ≤
      (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y R, (max (k-u (x,s)) 0)^2)+
        Ctest*k^p.val*(K/(R-r))^p.val*(volume D).toReal*(tau-s) := by
    linarith only [hsandT,hsandS,henergy']
  have herror : Ctest*k^p.val*(K/(R-r))^p.val*(volume D).toReal*(tau-s) ≤
      A*k^p.val*(tau-s)/(eps*r)^p.val*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by
    have hd : R-r = eps*r := by dsimp only [R]; ring
    have hVol : (volume D).toReal ≤ (2:ℝ)^n*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by
      calc
        _ ≤ (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r))).toReal := ENNReal.toReal_mono
          (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y (2*r)).measure_lt_top.ne
            (measure_mono (subset_closure.trans hcl))
        _ = _ := by
          rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.volume_physical_ball_homothety y r (2:ℝ) (by norm_num),ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (pow_nonneg (by norm_num) n)]
    have hcoeff : Ctest*K^p.val*(2:ℝ)^n ≤ A := by
      apply mul_le_mul
      · exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
          (Real.rpow_le_rpow hK.le (le_add_of_nonneg_right zero_le_one) p.pos.le)
            (Real.rpow_nonneg hK.le _) (by linarith only [hCtest])
      · exact le_add_of_nonneg_right zero_le_one
      · exact pow_nonneg (by norm_num) n
      · exact mul_nonneg (by linarith only [hCtest]) (Real.rpow_nonneg (by linarith only [hK]) _)
    have hfactor : 0 ≤ k^p.val*(tau-s)/(eps*r)^p.val*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by
      exact mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg hk.le _)
        (sub_pos.mpr ht.1).le) (Real.rpow_nonneg (mul_pos heps hr).le _)) ENNReal.toReal_nonneg
    rw [hd,Real.div_rpow hK.le (mul_pos heps hr).le]
    calc
      _ ≤ Ctest*k^p.val*(K^p.val/(eps*r)^p.val)*
          ((2:ℝ)^n*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal)*(tau-s) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hVol (mul_nonneg
            (mul_nonneg hCtest.le (Real.rpow_nonneg hk.le _))
              (div_nonneg (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg (mul_pos heps hr).le _))))
          (sub_pos.mpr ht.1).le
      _ = (Ctest*K^p.val*(2:ℝ)^n)*(k^p.val*(tau-s)/(eps*r)^p.val*
          (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal) := by ring
      _ ≤ A*(k^p.val*(tau-s)/(eps*r)^p.val*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal) :=
        mul_le_mul_of_nonneg_right hcoeff hfactor
      _ = _ := by ring
  obtain ⟨_,hinit⟩ := Wiener.LocalEnergy.Degenerate.positive_level_initial_shell_energy_all_dimensions hn r k gamma s top y hr hk hg hg1 (lt_trans ht.1 ht.2) U u hcover hnon hs hdonor
  exact hcompare.trans (add_le_add hinit herror)

/-- The actual spatial cutoff and endpoint test for the source cylinder. -/
private theorem exists_positive_level_cutoff_endpoint :
    ∃ K : ℕ → ℝ, (∀ n, 0 < n → 0 < K n) ∧
      ∀ p : PParabolic.Exponent, ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 0 < n →
      ∀ (r k gamma s top : ℝ) (y : PParabolic.Space n),
      0 < r → 0 < k → 0 < gamma → gamma ≤ 1 →
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ Ioo s top) ⊆ U →
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u s 1 →
      ∀ tau : ℝ, tau ∈ Ioo s top →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u tau (-1) →
      ∃ (f : PParabolic.Space n → ℝ) (L : NNReal),
        ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ LipschitzWith L f ∧
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
        (∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r, f x = 1) ∧
        tsupport f ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall y ((1+gamma/(5*(n:ℝ)))*r) ∧
        tsupport f ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2) ∧
        (closure (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) ×ˢ Ioo s tau ⊆ U) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ ≤ K n/((gamma/(5*(n:ℝ)))*r)) ∧
        (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2), (min k (max (k-u (x,tau)) 0))^2*(f x)^p.val) ≤
        (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2), (min k (max (k-u (x,s)) 0))^2*(f x)^p.val) +
          C*k^p.val*(K n/((gamma/(5*(n:ℝ)))*r))^p.val*
            (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2))).toReal*(tau-s) := by
  classical
  choose K hK using fun n : ℕ => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_positive_level_spatial_cutoff n
  refine ⟨K,?_,?_⟩
  · intro n _hn
    exact (hK n).1
  · intro p
    obtain ⟨C,hC,henergy⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_negative_truncation_endpoint_constant p
    refine ⟨C,hC,?_⟩
    intro n hn r k gamma s top y hr hk hg hg1 U u G hcover hu hnon hs tau ht hgood
    let D := PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)
    let eps := gamma/(5*(n : ℝ))
    let R := (1+eps)*r
    have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : 0 < 5*(n : ℝ) := by linarith only [hnR]
    have heps : 0 < eps := div_pos hg hn0
    have heps_small : eps < 1/2 := by
      apply (div_lt_iff₀ hn0).mpr
      linarith only [hg1,hnR]
    have hR : r < R := by dsimp only [R]; nlinarith only [heps,hr]
    have hRD : R < 3*r/2 := by dsimp only [R]; nlinarith only [heps_small,hr]
    have hBsub : PParabolic.FunctionSpaces.quantitativePhysicalBall y r ⊆ D := by
      intro x hx
      exact (show PParabolic.spatialLength (x-y) < r from hx).trans (by linarith only [hr])
    have hRsub : PParabolic.FunctionSpaces.quantitativePhysicalBall y R ⊆ D := by
      intro x hx
      exact (show PParabolic.spatialLength (x-y) < R from hx).trans hRD
    have hcl : closure D ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) := by
      have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-y)) := by
        simp only [PParabolic.Analysis.spatialLength_eq_norm]
        exact ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
      have hclosed : closure D ⊆ {x | PParabolic.spatialLength (x-y) ≤ 3*r/2} :=
        closure_minimal (fun _ hx => (show PParabolic.spatialLength (_-y) < 3*r/2 from hx).le)
          (isClosed_le hlen continuous_const)
      exact fun x hx => (hclosed hx).trans_lt (by linarith only [hr] : 3*r/2 < 2*r)
    have hQ : closure D ×ˢ Ioo s tau ⊆ U :=
      (Set.prod_mono hcl (Ioo_subset_Ioo le_rfl ht.2.le)).trans hcover
    have hDU : D ×ˢ Ioo s tau ⊆ U := (Set.prod_mono subset_closure subset_rfl).trans hQ
    have hnsource : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s tau), 0 ≤ u z :=
      hnon.filter_mono (ae_mono (Measure.restrict_mono hDU le_rfl))
    have hnon' : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s tau, 0 ≤ u z := by
      simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using hnsource
    obtain ⟨f,L,hf,hcf,hL,hf01,hfone,hsf,hgrad⟩ := (hK n).2 y r R hr hR
    have hB : 0 ≤ (K n)/(R-r) := div_nonneg ((hK n).1.le) (sub_pos.mpr hR).le
    have hcompact : IsCompact (closure D) :=
      (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y (3*r/2)).isCompact_closure
    have henergy' := henergy n U u G hu D (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y (3*r/2))
      hcompact s tau ht.1 hQ hnon' f L hf hL hf01 (hsf.trans hRsub)
        ((K n)/(R-r)) hB hgrad k hk hs hgood
    have hd : R-r = eps*r := by dsimp only [R]; ring
    refine ⟨f,L,hf,hcf,hL,hf01,hfone,hsf,hsf.trans hRsub,hQ,?_,?_⟩
    · intro x
      simpa only [hd] using hgrad x
    · simpa only [hd] using henergy'

/-- The source cutoff has the asserted initial weighted deficit budget. -/
private theorem exists_positive_level_weighted_initial :
    ∃ K : ℕ → ℝ, (∀ n, 0 < n → 0 < K n) ∧
      ∀ p : PParabolic.Exponent, ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 0 < n →
      ∃ A : ℝ, 0 < A ∧ A = C*(K n)^p.val*(3/2:ℝ)^n ∧
      ∀ (r k gamma s top : ℝ) (y : PParabolic.Space n),
      0 < r → 0 < k → 0 < gamma → gamma ≤ 1 →
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ Ioo s top) ⊆ U →
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u s 1 →
      ENNReal.ofReal gamma * volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
        volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ k < u (x,s)} →
      ∀ tau : ℝ, tau ∈ Ioo s top →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u tau (-1) →
      ∃ (f : PParabolic.Space n → ℝ) (L : NNReal),
        ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ LipschitzWith L f ∧
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
        (∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r, f x = 1) ∧
        tsupport f ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall y ((1+gamma/(5*(n:ℝ)))*r) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ ≤ K n/((gamma/(5*(n:ℝ)))*r)) ∧
        Integrable (fun x => (min k (max (k-u (x,s)) 0))^2*(f x)^p.val)
          (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2))) ∧
        (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2), (min k (max (k-u (x,s)) 0))^2*(f x)^p.val) ≤
          (1-3*gamma/4)*k^2*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal ∧
        Integrable (fun x => (max (k-u (x,s)) 0)^2*(f x)^p.val)
          (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2))) ∧
        (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2), (max (k-u (x,s)) 0)^2*(f x)^p.val) ≤
          (1-3*gamma/4)*k^2*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal ∧
        (∀ E : Set (PParabolic.Space n), E ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2) →
          Integrable (fun x => (max (k-u (x,s)) 0)^2*(f x)^p.val) (volume.restrict E)) ∧
        (∀ᵐ x ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)),
          (k < u (x,s) → (max (k-u (x,s)) 0)^2*(f x)^p.val = 0) ∧
          (x ∉ PParabolic.FunctionSpaces.quantitativePhysicalBall y ((1+gamma/(5*(n:ℝ)))*r) → (max (k-u (x,s)) 0)^2*(f x)^p.val = 0) ∧
          0 ≤ (max (k-u (x,s)) 0)^2*(f x)^p.val ∧
          (max (k-u (x,s)) 0)^2*(f x)^p.val ≤ k^2) ∧
        volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y ((1+gamma/(5*(n:ℝ)))*r) \ PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
          ENNReal.ofReal (gamma/4)*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ∧
        (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2))).toReal = (3/2:ℝ)^n * (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal ∧
        (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r, (max (k-u (x,tau)) 0)^2) ≤
          (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2), (min k (max (k-u (x,tau)) 0))^2*(f x)^p.val) ∧
        (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r, (max (k-u (x,tau)) 0)^2) ≤
          (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2), (max (k-u (x,tau)) 0)^2*(f x)^p.val) ∧
        (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2), (max (k-u (x,tau)) 0)^2*(f x)^p.val) ≤
          (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2), (max (k-u (x,s)) 0)^2*(f x)^p.val) +
            C*k^p.val*(K n/((gamma/(5*(n:ℝ)))*r))^p.val*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2))).toReal*(tau-s) ∧
        (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2), (min k (max (k-u (x,tau)) 0))^2*(f x)^p.val) ≤
          (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2), (min k (max (k-u (x,s)) 0))^2*(f x)^p.val) +
            C*k^p.val*(K n/((gamma/(5*(n:ℝ)))*r))^p.val*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2))).toReal*(tau-s) ∧
        (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r, (max (k-u (x,tau)) 0)^2) ≤
          (1-3*gamma/4)*k^2*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal +
          A*k^p.val*(tau-s)/((gamma/(5*(n:ℝ)))*r)^p.val*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by
  obtain ⟨K,hK,hcutK⟩ := exists_positive_level_cutoff_endpoint
  refine ⟨K,hK,?_⟩
  intro p
  obtain ⟨C,hC,hcut⟩ := hcutK p
  refine ⟨C,hC,?_⟩
  intro n hn
  have hKn : 0 < K n := hK n hn
  refine ⟨C*(K n)^p.val*(3/2:ℝ)^n,?_⟩
  refine ⟨by positivity,?_⟩
  refine ⟨rfl,?_⟩
  intro r k gamma s top y hr hk hg hg1 U u G hcover hu hnon hs hdonor tau ht hgood
  obtain ⟨f,L,hf,hcf,hL,hf01,hfone,hsf,_hsD,_hQ,hgrad,henergy⟩ :=
    hcut n hn r k gamma s top y hr hk hg hg1 U u G hcover hu hnon hs tau ht hgood
  let D := PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)
  let R := (1+gamma/(5*(n:ℝ)))*r
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he1 : gamma/(5*(n:ℝ)) ≤ 1/5 := by
    apply (div_le_iff₀ (by positivity : 0 < 5*(n:ℝ))).mpr
    linarith only [hg1,hnR]
  have hRD : PParabolic.FunctionSpaces.quantitativePhysicalBall y R ⊆ D := by
    intro x hx
    change PParabolic.spatialLength (x-y) < _ at hx ⊢
    exact hx.trans (by dsimp only [R]; nlinarith only [he1,hr])
  have hDf : volume D ≠ ∞ := (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y (3*r/2)).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  have hcS := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic (volume.restrict D) hk.le (fun x => u (x,s)) hs.1.aestronglyMeasurable
  have hfzero : ∀ x ∉ PParabolic.FunctionSpaces.quantitativePhysicalBall y R, f x = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun hh => hx (hsf hh))
  have hsand := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cutoff_energy_sandwich (volume.restrict D)
    (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) (PParabolic.FunctionSpaces.quantitativePhysicalBall y R)
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measurableSet
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y R).measurableSet
    (fun x => (min k (max (k-u (x,s)) 0))^2) f p.pos hcS
    (Eventually.of_forall fun _ => sq_nonneg _) hf.continuous.aestronglyMeasurable hf01 hfone hfzero).2
  rw [Measure.restrict_restrict (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y R).measurableSet,
    inter_eq_left.mpr hRD] at hsand
  obtain ⟨_,_,_,_,hns,hnt⟩ := positive_level_endpoint_deficits r k s tau top y hr hk ht.1 ht.2 U u hcover hnon hs hgood
  have hbotEq : (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y R, (min k (max (k-u (x,s)) 0))^2) =
      ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y R, (max (k-u (x,s)) 0)^2 := by
    apply integral_congr_ae
    filter_upwards [hns.filter_mono (ae_mono (Measure.restrict_mono hRD le_rfl))] with x hx
    rw [hx.2.1]
  rw [hbotEq] at hsand
  obtain ⟨_,hinit⟩ := positive_level_initial_shell_energy_all_dimensions hn r k gamma s top y hr hk hg hg1 (lt_trans ht.1 ht.2) U u hcover hnon hs hdonor
  have hw : AEStronglyMeasurable (fun x => (f x)^p.val) (volume.restrict D) :=
    (hf.continuous.rpow_const (fun _ => Or.inr p.pos.le)).aestronglyMeasurable
  have hwi : Integrable (fun x => (min k (max (k-u (x,s)) 0))^2*(f x)^p.val) (volume.restrict D) := by
    apply hcS.mul_bdd hw
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf01 x).1 _)]
    exact Real.rpow_le_one (hf01 x).1 (hf01 x).2 p.pos.le
  have hpoint : (fun x => (min k (max (k-u (x,s)) 0))^2*(f x)^p.val) =ᵐ[volume.restrict D]
      (fun x => (max (k-u (x,s)) 0)^2*(f x)^p.val) := by
    filter_upwards [hns] with x hx
    rw [hx.2.1]
  have hwi' : Integrable (fun x => (max (k-u (x,s)) 0)^2*(f x)^p.val) (volume.restrict D) := hwi.congr hpoint
  have hweightedEq : (∫ x in D, (min k (max (k-u (x,s)) 0))^2*(f x)^p.val) =
      ∫ x in D, (max (k-u (x,s)) 0)^2*(f x)^p.val := integral_congr_ae hpoint
  have hpieces : ∀ E : Set (PParabolic.Space n), E ⊆ D →
      Integrable (fun x => (max (k-u (x,s)) 0)^2*(f x)^p.val) (volume.restrict E) := by
    intro E hE
    exact hwi'.mono_measure (Measure.restrict_mono hE le_rfl)
  have hpointwise : ∀ᵐ x ∂volume.restrict D,
      (k < u (x,s) → (max (k-u (x,s)) 0)^2*(f x)^p.val = 0) ∧
      (x ∉ PParabolic.FunctionSpaces.quantitativePhysicalBall y R → (max (k-u (x,s)) 0)^2*(f x)^p.val = 0) ∧
      0 ≤ (max (k-u (x,s)) 0)^2*(f x)^p.val ∧
      (max (k-u (x,s)) 0)^2*(f x)^p.val ≤ k^2 := by
    filter_upwards [hns] with x hx
    have hpw0 : 0 ≤ (f x)^p.val := Real.rpow_nonneg (hf01 x).1 _
    have hpw1 : (f x)^p.val ≤ 1 := Real.rpow_le_one (hf01 x).1 (hf01 x).2 p.pos.le
    have hdef : max (k-u (x,s)) 0 ≤ k := hx.2.2.2
    refine ⟨?_,?_,mul_nonneg (sq_nonneg _) hpw0,?_⟩
    · intro h
      rw [max_eq_right (by linarith : k-u (x,s) ≤ 0), zero_pow (by decide : 2 ≠ 0), zero_mul]
    · intro h
      rw [hfzero x h, Real.zero_rpow p.pos.ne', mul_zero]
    · exact (mul_le_of_le_one_right (sq_nonneg _) hpw1).trans
        (pow_le_pow_left₀ (le_max_right _ _) hdef 2)
  have hBsub : PParabolic.FunctionSpaces.quantitativePhysicalBall y r ⊆ D := by
    intro x hx
    exact (show PParabolic.spatialLength (x-y) < r from hx).trans (by linarith only [hr])
  have hcT := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic (volume.restrict D) hk.le (fun x => u (x,tau)) hgood.1.aestronglyMeasurable
  have hsandT := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cutoff_energy_sandwich (volume.restrict D)
    (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) (PParabolic.FunctionSpaces.quantitativePhysicalBall y R)
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measurableSet
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y R).measurableSet
    (fun x => (min k (max (k-u (x,tau)) 0))^2) f p.pos hcT
    (Eventually.of_forall fun _ => sq_nonneg _) hf.continuous.aestronglyMeasurable hf01 hfone hfzero).1
  rw [Measure.restrict_restrict (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measurableSet,
    inter_eq_left.mpr hBsub] at hsandT
  have htermEq : (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r, (min k (max (k-u (x,tau)) 0))^2) =
      ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r, (max (k-u (x,tau)) 0)^2 := by
    apply integral_congr_ae
    filter_upwards [hnt.filter_mono (ae_mono (Measure.restrict_mono hBsub le_rfl))] with x hx
    rw [hx.2.1]
  rw [htermEq] at hsandT
  have hpointT : (fun x => (min k (max (k-u (x,tau)) 0))^2*(f x)^p.val) =ᵐ[volume.restrict D]
      (fun x => (max (k-u (x,tau)) 0)^2*(f x)^p.val) := by
    filter_upwards [hnt] with x hx
    rw [hx.2.1]
  have hweightedEqT : (∫ x in D, (min k (max (k-u (x,tau)) 0))^2*(f x)^p.val) =
      ∫ x in D, (max (k-u (x,tau)) 0)^2*(f x)^p.val := integral_congr_ae hpointT
  have hsandT' := hweightedEqT ▸ hsandT
  have henergy'' := hweightedEqT ▸ hweightedEq ▸ henergy
  have hVol : (volume D).toReal = (3/2:ℝ)^n * (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by
    have heq : 3*r/2 = (3/2:ℝ)*r := by ring
    dsimp only [D]
    rw [heq, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.volume_physical_ball_homothety y r (3/2:ℝ) (by norm_num),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by norm_num) n)]
  have heps : 0 < (gamma/(5*(n:ℝ)))*r := by positivity
  have herror : C*k^p.val*(K n/((gamma/(5*(n:ℝ)))*r))^p.val*(volume D).toReal*(tau-s) =
      (C*(K n)^p.val*(3/2:ℝ)^n)*k^p.val*(tau-s)/((gamma/(5*(n:ℝ)))*r)^p.val*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by
    rw [hVol, Real.div_rpow hKn.le heps.le]
    ring
  have hmain := hsandT.trans (henergy.trans (add_le_add (hsand.trans hinit) (le_refl (C*k^p.val*(K n/((gamma/(5*(n:ℝ)))*r))^p.val*(volume D).toReal*(tau-s)))))
  rw [herror] at hmain
  exact ⟨f,L,hf,hcf,hL,hf01,hfone,hsf,hgrad,hwi,hsand.trans hinit,hwi',
    hweightedEq ▸ (hsand.trans hinit), hpieces, hpointwise, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_euclidean_shell hn y r gamma hr hg.le hg1,hVol,hsandT,hsandT',henergy'',henergy,hmain⟩

/-- The initial weighted deficit has the stated four-piece split.
The cutoff constant is the dimension-only constant from the preceding lemma. -/
private theorem positive_level_initial_four_piece_split {n : ℕ} (hn : 0 < n) :
    ∃ K : ℝ, 0 < K ∧ ∀ p : PParabolic.Exponent,
      ∀ (r k gamma s top : ℝ) (y : PParabolic.Space n),
      0 < r → 0 < k → 0 < gamma → gamma ≤ 1 →
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ Ioo s top) ⊆ U →
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u s 1 →
      ENNReal.ofReal gamma * volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
        volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ k < u (x,s)} →
      ∀ tau : ℝ, tau ∈ Ioo s top →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u tau (-1) →
      ∃ f : PParabolic.Space n → ℝ, ∃ L : NNReal,
        ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ LipschitzWith L f ∧
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
        (∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r, f x = 1) ∧
        tsupport f ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall y ((1+gamma/(5*(n:ℝ)))*r) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ ≤ K/((gamma/(5*(n:ℝ)))*r)) ∧
        (let B := PParabolic.FunctionSpaces.quantitativePhysicalBall y r
         let R := PParabolic.FunctionSpaces.quantitativePhysicalBall y ((1+gamma/(5*(n:ℝ)))*r)
         let D := PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)
         let E₁ := B ∩ {x | k < u (x,s)}
         let E₂ := B \ E₁
         let E₃ := R \ B
         let E₄ := D \ R
         let g := fun x => (max (k-u (x,s)) 0)^2*(f x)^p.val
         D = (((E₁ ∪ E₂) ∪ E₃) ∪ E₄) ∧
         Disjoint E₁ E₂ ∧ Disjoint (E₁ ∪ E₂) E₃ ∧
         Disjoint ((E₁ ∪ E₂) ∪ E₃) E₄ ∧
         (∀ x ∈ E₁, g x = 0) ∧ (∀ x ∈ E₄, g x = 0) ∧
         (∀ᵐ x ∂(Measure.restrict (volume.restrict D) E₂), 0 ≤ g x ∧ g x ≤ k^2) ∧
         (∀ᵐ x ∂(Measure.restrict (volume.restrict D) E₃), 0 ≤ g x ∧ g x ≤ k^2) ∧
         Integrable g (Measure.restrict (volume.restrict D) E₁) ∧
         Integrable g (Measure.restrict (volume.restrict D) E₂) ∧
         Integrable g (Measure.restrict (volume.restrict D) E₃) ∧
         Integrable g (Measure.restrict (volume.restrict D) E₄) ∧
         volume E₂ ≤ ENNReal.ofReal (1-gamma)*volume B ∧
         volume E₃ ≤ ENNReal.ofReal (gamma/4)*volume B ∧
         (∫ x, g x ∂(volume.restrict D)) =
           (((∫ x, g x ∂(Measure.restrict (volume.restrict D) E₁) +
               ∫ x, g x ∂(Measure.restrict (volume.restrict D) E₂)) +
               ∫ x, g x ∂(Measure.restrict (volume.restrict D) E₃)) +
               ∫ x, g x ∂(Measure.restrict (volume.restrict D) E₄)) ∧
         (∫ x, g x ∂(volume.restrict D)) ≤
           (1-3*gamma/4)*k^2*(volume B).toReal) := by
  obtain ⟨K,hK,hcutK⟩ := exists_positive_level_cutoff_endpoint
  refine ⟨K n,hK n hn,?_⟩
  intro p
  obtain ⟨_,_,hcutAll⟩ := hcutK p
  intro r k gamma s top y hr hk hg hg1 U u G hcover hu hnon hs hdonor tau ht hgood
  let B := PParabolic.FunctionSpaces.quantitativePhysicalBall y r
  let R := PParabolic.FunctionSpaces.quantitativePhysicalBall y ((1+gamma/(5*(n:ℝ)))*r)
  let D := PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < 5*(n:ℝ) := by linarith only [hnR]
  have heps : 0 < gamma/(5*(n:ℝ)) := div_pos hg hn0
  have heps_small : gamma/(5*(n:ℝ)) < 1/2 := by
    apply (div_lt_iff₀ hn0).mpr
    linarith only [hg1,hnR]
  have hrad : r < (1+gamma/(5*(n:ℝ)))*r := by nlinarith only [heps,hr]
  have hradD : (1+gamma/(5*(n:ℝ)))*r < 3*r/2 := by
    nlinarith only [heps_small,hr]
  have hBD : B ⊆ D := by
    intro x hx
    exact (show PParabolic.spatialLength (x-y) < r from hx).trans (by linarith only [hr])
  have hBR : B ⊆ R := by
    intro x hx
    change PParabolic.spatialLength (x-y) < r at hx
    change PParabolic.spatialLength (x-y) < (1+gamma/(5*(n:ℝ)))*r
    exact hx.trans hrad
  have hRD : R ⊆ D := by
    intro x hx
    change PParabolic.spatialLength (x-y) < (1+gamma/(5*(n:ℝ)))*r at hx
    change PParabolic.spatialLength (x-y) < 3*r/2
    exact hx.trans hradD
  obtain ⟨f,L,hf,hcf,hL,hf01,hfone,hsf,hsD,_hQ,hgrad,_henergy⟩ :=
    hcutAll n hn r k gamma s top y hr hk hg hg1 U u G hcover hu hnon hs tau ht hgood
  have hDf : volume D ≠ ∞ := (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y (3*r/2)).measure_lt_top.ne
  let μD := volume.restrict D
  let : IsFiniteMeasure μD := isFiniteMeasure_restrict.mpr hDf
  have hcS := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic μD hk.le (fun x => u (x,s)) hs.1.aestronglyMeasurable
  have hfzero : ∀ x ∉ R, f x = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun hh => hx (hsf hh))
  have hsand := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cutoff_energy_sandwich μD B R
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measurableSet
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y ((1+gamma/(5*(n:ℝ)))*r)).measurableSet
    (fun x => (min k (max (k-u (x,s)) 0))^2) f p.pos hcS
    (Eventually.of_forall fun _ => sq_nonneg _) hf.continuous.aestronglyMeasurable hf01 hfone hfzero).2
  rw [Measure.restrict_restrict (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y ((1+gamma/(5*(n:ℝ)))*r)).measurableSet,
    inter_eq_left.mpr hRD] at hsand
  obtain ⟨_,_,_,_,hns,_hnt⟩ :=
    positive_level_endpoint_deficits r k s tau top y hr hk ht.1 ht.2 U u hcover hnon hs hgood
  have hbotEq : (∫ x in R, (min k (max (k-u (x,s)) 0))^2) =
      ∫ x in R, (max (k-u (x,s)) 0)^2 := by
    apply integral_congr_ae
    filter_upwards [hns.filter_mono (ae_mono (Measure.restrict_mono hRD le_rfl))] with x hx
    rw [hx.2.1]
  rw [hbotEq] at hsand
  obtain ⟨_,hinit⟩ := positive_level_initial_shell_energy_all_dimensions hn r k gamma s top y hr hk hg hg1
    (lt_trans ht.1 ht.2) U u hcover hnon hs hdonor
  have hw : AEStronglyMeasurable (fun x => (f x)^p.val) μD :=
    (hf.continuous.rpow_const (fun _ => Or.inr p.pos.le)).aestronglyMeasurable
  have hwi : Integrable (fun x => (min k (max (k-u (x,s)) 0))^2*(f x)^p.val) μD := by
    apply hcS.mul_bdd hw
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf01 x).1 _)]
    exact Real.rpow_le_one (hf01 x).1 (hf01 x).2 p.pos.le
  have hpoint : (fun x => (min k (max (k-u (x,s)) 0))^2*(f x)^p.val) =ᵐ[μD]
      (fun x => (max (k-u (x,s)) 0)^2*(f x)^p.val) := by
    filter_upwards [hns] with x hx
    rw [hx.2.1]
  have hwi' : Integrable (fun x => (max (k-u (x,s)) 0)^2*(f x)^p.val) μD := hwi.congr hpoint
  have hweightedEq : (∫ x in D, (min k (max (k-u (x,s)) 0))^2*(f x)^p.val) =
      ∫ x in D, (max (k-u (x,s)) 0)^2*(f x)^p.val := integral_congr_ae hpoint
  have hBsub : B ⊆ D := hBD
  have hwiBudget :
      (∫ x in D, (max (k-u (x,s)) 0)^2*(f x)^p.val) ≤
        (1-3*gamma/4)*k^2*(volume B).toReal := hweightedEq ▸ hsand.trans hinit
  have hpointwise : ∀ᵐ x ∂μD,
      (k < u (x,s) → (max (k-u (x,s)) 0)^2*(f x)^p.val = 0) ∧
      (x ∉ R → (max (k-u (x,s)) 0)^2*(f x)^p.val = 0) ∧
      0 ≤ (max (k-u (x,s)) 0)^2*(f x)^p.val ∧
      (max (k-u (x,s)) 0)^2*(f x)^p.val ≤ k^2 := by
    filter_upwards [hns] with x hx
    have hpw0 : 0 ≤ (f x)^p.val := Real.rpow_nonneg (hf01 x).1 _
    have hpw1 : (f x)^p.val ≤ 1 := Real.rpow_le_one (hf01 x).1 (hf01 x).2 p.pos.le
    have hdef : max (k-u (x,s)) 0 ≤ k := hx.2.2.2
    refine ⟨?_,?_,mul_nonneg (sq_nonneg _) hpw0,?_⟩
    · intro h
      rw [max_eq_right (by linarith : k-u (x,s) ≤ 0), zero_pow (by decide : 2 ≠ 0), zero_mul]
    · intro h
      rw [hfzero x h, Real.zero_rpow p.pos.ne', mul_zero]
    · exact (mul_le_of_le_one_right (sq_nonneg _) hpw1).trans
        (pow_le_pow_left₀ (le_max_right _ _) hdef 2)
  let E₁ := B ∩ {x | k < u (x,s)}
  let E₂ := B \ E₁
  let E₃ := R \ B
  let E₄ := D \ R
  let g := fun x => (max (k-u (x,s)) 0)^2*(f x)^p.val
  have h12 : E₁ ∪ E₂ = B := by
    ext x
    constructor
    · intro hx
      rcases hx with hx1 | hx2
      · exact hx1.1
      · exact hx2.1
    · intro hxB
      by_cases hxhigh : k < u (x,s)
      · exact Or.inl ⟨hxB,hxhigh⟩
      · exact Or.inr ⟨hxB, fun hx1 => hxhigh hx1.2⟩
  have h123 : (E₁ ∪ E₂) ∪ E₃ = R := by
    rw [h12]
    ext x
    constructor
    · intro hx
      rcases hx with hxB | hxR
      · exact hBR hxB
      · exact hxR.1
    · intro hx
      by_cases hxB : x ∈ B
      · exact Or.inl hxB
      · exact Or.inr ⟨hx,hxB⟩
  have hDunion : D = (((E₁ ∪ E₂) ∪ E₃) ∪ E₄) := by
    rw [h123]
    ext x
    constructor
    · intro hx
      by_cases hxR : x ∈ R
      · exact Or.inl hxR
      · exact Or.inr ⟨hx,hxR⟩
    · intro hx
      rcases hx with hxR | hxrest
      · exact hRD hxR
      · exact hxrest.1
  have hempty12 : E₁ ∩ E₂ = ∅ := by
    ext x
    constructor
    · rintro ⟨hx1,hx2⟩
      exact hx2.2 hx1
    · simp
  have hdis12 : Disjoint E₁ E₂ := Set.disjoint_iff_inter_eq_empty.mpr hempty12
  have hempty123 : (E₁ ∪ E₂) ∩ E₃ = ∅ := by
    rw [h12]
    ext x
    constructor
    · rintro ⟨hxB,hx3⟩
      exact hx3.2 hxB
    · simp
  have hdis123 : Disjoint (E₁ ∪ E₂) E₃ := Set.disjoint_iff_inter_eq_empty.mpr hempty123
  have hempty1234 : ((E₁ ∪ E₂) ∪ E₃) ∩ E₄ = ∅ := by
    rw [h123]
    ext x
    constructor
    · rintro ⟨hxR,hx4⟩
      exact hx4.2 hxR
    · simp
  have hdis1234 : Disjoint ((E₁ ∪ E₂) ∪ E₃) E₄ :=
    Set.disjoint_iff_inter_eq_empty.mpr hempty1234
  have hAED12 : AEDisjoint μD E₁ E₂ := by
    rw [AEDisjoint,hempty12]
    simp
  have hAED123 : AEDisjoint μD (E₁ ∪ E₂) E₃ := by
    rw [AEDisjoint,hempty123]
    simp
  have hAED1234 : AEDisjoint μD ((E₁ ∪ E₂) ∪ E₃) E₄ := by
    rw [AEDisjoint,hempty1234]
    simp
  have hBnm : NullMeasurableSet B μD :=
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).nullMeasurableSet
  have hRnm : NullMeasurableSet R μD :=
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y ((1+gamma/(5*(n:ℝ)))*r)).nullMeasurableSet
  have hDnm : NullMeasurableSet D μD :=
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y (3*r/2)).nullMeasurableSet
  have hsliceD : AEStronglyMeasurable (fun x => u (x,s)) μD := hs.1.aestronglyMeasurable
  have hE₁nm : NullMeasurableSet E₁ μD := by
    change NullMeasurableSet (B ∩ {x | k < u (x,s)}) μD
    exact hBnm.inter (nullMeasurableSet_lt
      (show AEMeasurable (fun _ : PParabolic.Space n => k) μD from aemeasurable_const)
      hsliceD.aemeasurable)
  have hE₂nm : NullMeasurableSet E₂ μD := by
    change NullMeasurableSet (B ∩ E₁ᶜ) μD
    exact hBnm.inter hE₁nm.compl
  have hE₃nm : NullMeasurableSet E₃ μD := by
    change NullMeasurableSet (R ∩ Bᶜ) μD
    exact hRnm.inter hBnm.compl
  have hE₄nm : NullMeasurableSet E₄ μD := by
    change NullMeasurableSet (D ∩ Rᶜ) μD
    exact hDnm.inter hRnm.compl
  have hμDs : μD.restrict D = μD := by
    change (volume.restrict D).restrict D = volume.restrict D
    calc
      (volume.restrict D).restrict D = volume.restrict (D ∩ D) := by
        rw [Measure.restrict_restrict (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y (3*r/2)).measurableSet]
      _ = volume.restrict D := by rw [Set.inter_self]
  have hμsplit : μD =
      ((μD.restrict E₁ + μD.restrict E₂) + μD.restrict E₃) + μD.restrict E₄ := by
    calc
      μD = μD.restrict D := hμDs.symm
      _ = μD.restrict (((E₁ ∪ E₂) ∪ E₃) ∪ E₄) := by rw [hDunion]
      _ = _ := by
        rw [Measure.restrict_union₀ hAED1234 hE₄nm,
          Measure.restrict_union₀ hAED123 hE₃nm,
          Measure.restrict_union₀ hAED12 hE₂nm]
  have hμE₁le : μD.restrict E₁ ≤ μD := by
    simpa using (Measure.restrict_mono (subset_univ E₁) (le_rfl : μD ≤ μD))
  have hμE₂le : μD.restrict E₂ ≤ μD := by
    simpa using (Measure.restrict_mono (subset_univ E₂) (le_rfl : μD ≤ μD))
  have hμE₃le : μD.restrict E₃ ≤ μD := by
    simpa using (Measure.restrict_mono (subset_univ E₃) (le_rfl : μD ≤ μD))
  have hμE₄le : μD.restrict E₄ ≤ μD := by
    simpa using (Measure.restrict_mono (subset_univ E₄) (le_rfl : μD ≤ μD))
  have hi₁ : Integrable g (μD.restrict E₁) := hwi'.mono_measure hμE₁le
  have hi₂ : Integrable g (μD.restrict E₂) := hwi'.mono_measure hμE₂le
  have hi₃ : Integrable g (μD.restrict E₃) := hwi'.mono_measure hμE₃le
  have hi₄ : Integrable g (μD.restrict E₄) := hwi'.mono_measure hμE₄le
  have hi₁₂ : Integrable g (μD.restrict E₁ + μD.restrict E₂) :=
    integrable_add_measure.mpr ⟨hi₁,hi₂⟩
  have hi₁₂₃ : Integrable g ((μD.restrict E₁ + μD.restrict E₂) + μD.restrict E₃) :=
    integrable_add_measure.mpr ⟨hi₁₂,hi₃⟩
  have hsplit : (∫ x, g x ∂μD) =
      (((∫ x, g x ∂μD.restrict E₁ + ∫ x, g x ∂μD.restrict E₂) +
          ∫ x, g x ∂μD.restrict E₃) + ∫ x, g x ∂μD.restrict E₄) := by
    calc
      (∫ x, g x ∂μD) =
          ∫ x, g x ∂((μD.restrict E₁ + μD.restrict E₂ + μD.restrict E₃) + μD.restrict E₄) :=
        congrArg (fun μ => ∫ x, g x ∂μ) hμsplit
      _ = (∫ x, g x ∂(μD.restrict E₁ + μD.restrict E₂ + μD.restrict E₃)) +
          ∫ x, g x ∂μD.restrict E₄ := integral_add_measure hi₁₂₃ hi₄
      _ = ((∫ x, g x ∂(μD.restrict E₁ + μD.restrict E₂)) +
          ∫ x, g x ∂μD.restrict E₃) + ∫ x, g x ∂μD.restrict E₄ := by
        rw [integral_add_measure hi₁₂ hi₃]
      _ = _ := by rw [integral_add_measure hi₁ hi₂]
  have hBmeasure := (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measurableSet
  have hBfinite : volume B ≠ ∞ := (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y r).measure_lt_top.ne
  let μB := volume.restrict B
  let : IsFiniteMeasure μB := isFiniteMeasure_restrict.mpr hBfinite
  have hsliceB : AEStronglyMeasurable (fun x => u (x,s)) μB :=
    hsliceD.mono_measure (Measure.restrict_mono hBD le_rfl)
  have hE₁nmB : NullMeasurableSet E₁ μB := by
    change NullMeasurableSet (B ∩ {x | k < u (x,s)}) μB
    exact hBmeasure.nullMeasurableSet.inter
      (nullMeasurableSet_lt
        (show AEMeasurable (fun _ : PParabolic.Space n => k) μB from aemeasurable_const)
        hsliceB.aemeasurable)
  have hμB1 : μB E₁ = volume E₁ := by
    rw [Measure.restrict_apply' hBmeasure, inter_eq_left.mpr (show E₁ ⊆ B from fun _ hx => hx.1)]
  have hμBcomp : μB E₁ᶜ = volume E₂ := by
    rw [Measure.restrict_apply' hBmeasure]
    change volume (E₁ᶜ ∩ B) = volume (B ∩ E₁ᶜ)
    rw [Set.inter_comm]
  have hsumB₀ := congrArg ENNReal.toReal (measure_add_measure_compl₀ hE₁nmB)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hsumB₀
  have hsumB : (volume E₁).toReal + (volume E₂).toReal = (volume B).toReal := by
    rw [hμB1,hμBcomp,Measure.restrict_apply_univ] at hsumB₀
    exact hsumB₀
  have hE₁finite : volume E₁ ≠ ∞ :=
    (measure_mono (show E₁ ⊆ B from fun _ hx => hx.1)).trans_lt
      (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y r).measure_lt_top |>.ne
  have hE₂finite : volume E₂ ≠ ∞ :=
    (measure_mono (show E₂ ⊆ B from fun _ hx => hx.1)).trans_lt
      (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y r).measure_lt_top |>.ne
  have hdonorE₁ : ENNReal.ofReal gamma*volume B ≤ volume E₁ := by
    have hdonorB : ENNReal.ofReal gamma*volume B ≤
        volume {x | x ∈ B ∧ k < u (x,s)} := by
      simpa [B] using hdonor
    calc
      ENNReal.ofReal gamma*volume B ≤ volume {x | x ∈ B ∧ k < u (x,s)} := hdonorB
      _ = volume E₁ := congrArg volume (by
        ext x
        rfl)
  have hdonorReal : gamma*(volume B).toReal ≤ (volume E₁).toReal := by
    have hh := (ENNReal.toReal_le_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfinite) hE₁finite).mpr hdonorE₁
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hg.le] at hh
    exact hh
  have hcomplementReal : (volume E₂).toReal ≤ (1-gamma)*(volume B).toReal := by
    nlinarith [hsumB,hdonorReal]
  have hcomplementRealENN : (volume E₂).toReal ≤
      (ENNReal.ofReal (1-gamma)*volume B).toReal := by
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith : 0 ≤ 1-gamma)]
    exact hcomplementReal
  have hcomplement : volume E₂ ≤ ENNReal.ofReal (1-gamma)*volume B :=
    (ENNReal.toReal_le_toReal hE₂finite
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfinite)).mp hcomplementRealENN
  have hshell := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_euclidean_shell hn y r gamma hr hg.le hg1
  have hpointwiseD : ∀ᵐ x ∂μD, 0 ≤ g x ∧ g x ≤ k^2 :=
    hpointwise.mono (fun _ hx => ⟨hx.2.2.1,hx.2.2.2⟩)
  have hpointwiseE₂ : ∀ᵐ x ∂(μD.restrict E₂), 0 ≤ g x ∧ g x ≤ k^2 :=
    hpointwiseD.filter_mono (ae_mono hμE₂le)
  have hpointwiseE₃ : ∀ᵐ x ∂(μD.restrict E₃), 0 ≤ g x ∧ g x ≤ k^2 :=
    hpointwiseD.filter_mono (ae_mono hμE₃le)
  refine ⟨f,L,hf,hcf,hL,hf01,hfone,hsf,hgrad,?_⟩
  dsimp only [B,R,D,E₁,E₂,E₃,E₄,g]
  refine ⟨hDunion,hdis12,hdis123,hdis1234,?_,?_,hpointwiseE₂,hpointwiseE₃,hi₁,hi₂,hi₃,hi₄,
    hcomplement,hshell,?_,?_
    ⟩
  · intro x hx
    have hx' : k < u (x,s) := hx.2
    rw [max_eq_right (by linarith only [hx'] : k-u (x,s) ≤ 0),
      zero_pow (by decide : 2 ≠ 0),zero_mul]
  · intro x hx
    have hxR : x ∉ PParabolic.FunctionSpaces.quantitativePhysicalBall y ((1+gamma/(5*(n:ℝ)))*r) := hx.2
    rw [hfzero x hxR,Real.zero_rpow p.pos.ne',mul_zero]
  · simpa only [μD,g,B] using hsplit
  · simpa only [μD,g,B] using hwiBudget

end Wiener.LocalEnergy.Degenerate
