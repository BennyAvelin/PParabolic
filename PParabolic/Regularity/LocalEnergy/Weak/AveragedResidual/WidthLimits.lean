/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.OriginalFixedWidthResidual
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.AuxiliarySmoothing
public import PParabolic.Equation.Weak.AveragedResidual.LimitAssembly
import PParabolic.Existence.LocalEnergy.Weak.AveragedResidual.MajorantSpatialTests
import Mathlib.Tactic


/-! Removal of the auxiliary and source Steklov widths in the capped residual. -/
public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped ENNReal Topology

namespace Wiener.LocalEnergy.Weak.AveragedResidual
open Testing Renormalized

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.backward_average_hasEnergy
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hb : Bornology.IsBounded D) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G)
    {h : ℝ} (hh : 0 < h) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T
      (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (y.1,t)) y.2)
      (fun y => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => G z i) (y.1,t)) y.2) := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T ≤ (volume.restrict D).prod volume :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  refine ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage (volume.restrict D) p
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hE.value_memLp) hh).mono_measure hμ, ?_, ?_⟩
  · apply MemLp.of_eval_piLp
    intro i
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage (volume.restrict D) p
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hE.gradient_memLp.eval_piLp i)) hh).mono_measure hμ
  · apply Eventually.of_forall
    intro t
    have he (f : ℝ → ℝ) : PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t = PParabolic.Analysis.Internal.movingTimeAverage h f (t-h) := by
      simpa only [sub_add_cancel] using PParabolic.Equation.Internal.LocalEnergy.Weak.backward_average_eq_forward_shift f hh (t-h)
    simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient, ← he] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_weakGradient hb hE h (t-h)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.integral_cylinder_eq_full_of_time_support
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (f : PParabolic.Space n × ℝ → ℝ) (hf : ∀ y, y.2 ∉ Ioo b T → f y = 0) :
    (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, f y ∂(volume.restrict D).prod volume := by
  have he : PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T f = f := by
    funext y
    by_cases ht : y.2 ∈ Ioo b T
    · simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension] using
        indicator_of_mem (s := univ ×ˢ Ioo b T) ⟨mem_univ _,ht⟩ f
    · rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, indicator_of_notMem (by simpa only [mem_prod, mem_univ,
        true_and] using ht), hf y ht]
  have hp := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_pairing_eq (μ := volume.restrict D)
    (a := b) (b := T) f (fun _ => 1)
  simpa only [mul_one,he,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hp

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.backward_average_cap_bounds
    {n : ℕ} {b T k δ : ℝ} {H : PParabolic.Space n × ℝ → ℝ}
    (hk : 0 ≤ k) (hH : ∀ y, 0 ≤ H y ∧ H y ≤ k) (hδ : 0 < δ)
    (y : PParabolic.Space n × ℝ) :
    let B := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t)) y.2
    0 ≤ B ∧ B ≤ k := by
  dsimp only
  have hext (t : ℝ) : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t) ∧
      ‖PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t)‖ ≤ k := by
    by_cases ht : t ∈ Ioo b T
    · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, indicator_of_mem (show (y.1,t) ∈ univ ×ˢ Ioo b T
        from ⟨mem_univ _,ht⟩), Real.norm_eq_abs, abs_of_nonneg (hH _).1]
      exact hH _
    · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, indicator_of_notMem (show (y.1,t) ∉ univ ×ˢ Ioo b T
        from fun h => ht h.2), norm_zero]
      exact ⟨le_rfl,hk⟩
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_window _ hδ.le]
  have hi := norm_setIntegral_le_of_norm_le_const
    (μ := volume) (s := Ioc (y.2-δ) y.2) (C := k) measure_Ioc_lt_top
    (fun t _ => (hext t).2)
  simp only [Measure.real, Real.volume_Ioc, sub_sub_cancel,
    ENNReal.toReal_ofReal hδ.le] at hi
  have hn : 0 ≤ ∫ t in Ioc (y.2-δ) y.2, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t) :=
    integral_nonneg (fun t => (hext t).1)
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hδ.le) hn
  · calc
      δ⁻¹*(∫ t in Ioc (y.2-δ) y.2, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t)) ≤
          δ⁻¹*(k*δ) := mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hi))
            (inv_nonneg.mpr hδ.le)
      _ = k := by field_simp

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.auxiliary_cap_gradient_eq
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T k δ : ℝ}
    {H : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T H G) (hk : 0 ≤ k)
    (hH : ∀ y, 0 ≤ H y ∧ H y ≤ k) (hδ : 0 < δ) :
    let B := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t)) y.2
    let GB := fun y => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => G z i) (y.1,t)) y.2
    (fun y => if 0 < max (B y) 0 ∧ max (B y) 0 ≤ k then GB y else 0) =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] GB := by
  dsimp only
  have hzero := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_zero_on_level (hE := (PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.backward_average_hasEnergy hb hE hδ)) ho hb 0)
  filter_upwards [hzero] with y hy
  have hbound := PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.backward_average_cap_bounds (b := b) (T := T) hk hH hδ y
  rw [max_eq_left hbound.1]
  by_cases hpos : 0 < PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t)) y.2
  · rw [if_pos ⟨hpos,hbound.2⟩]
  · rw [if_neg (fun h => hpos h.1)]
    exact (hy (le_antisymm (le_of_not_gt hpos) hbound.1)).symm

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.coordinate_sum_eq_inner {n : ℕ} (F G : PParabolic.HilbertVec n) :
    (∑ i, F i*G i) = inner ℝ F G := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply,conj_trivial]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.auxiliary_residual_limit
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T k : ℝ}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {H : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T H G) (hk : 0 < k)
    (hH : ∀ y, 0 ≤ H y ∧ H y ≤ k)
    (θ : ℝ → ℝ) (hθ : Continuous θ) (hθ01 : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1)
    (hsθ : tsupport θ ⊆ Ioo b T)
    (A : PParabolic.Space n × ℝ → ℝ) (F : Fin n → PParabolic.Space n × ℝ → ℝ)
    (R : PParabolic.Space n × ℝ → ℝ)
    (hA : MemLp A p.q ((volume.restrict D).prod volume))
    (hF : ∀ i, MemLp (F i) p.dual.q ((volume.restrict D).prod volume))
    (hR : MemLp R p.dual.q ((volume.restrict D).prod volume))
    (ε : ℝ) (hε : 0 < ε)
    (hfinite : ∀ δ : ℝ, 0 < δ → δ < ε →
      let μ := (volume.restrict D).prod (volume : Measure ℝ)
      let B := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t)) y.2
      let GB := fun y => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => G z i) (y.1,t)) y.2
      let f := fun y => θ y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B y)
      let g := fun y => θ y.2 •
        (if 0 < max (B y) 0 ∧ max (B y) 0 ≤ k then GB y else 0)
      Integrable (fun y => A y*f y) μ ∧
      (∀ i, Integrable (fun y => F i y*g y i) μ) ∧
      Integrable (fun y => R y*f y) μ ∧
      (∫ y, A y*f y+(∑ i, F i y*g y i)-R y*f y ∂μ) ≤ 0) :
    (∫ y, A y*(θ y.2*H y)+
      inner ℝ (PParabolic.HilbertVec.ofVec (fun i => F i y)) (θ y.2 • G y)-
      R y*(θ y.2*H y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0 := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let μfull := (volume.restrict D).prod (volume : Measure ℝ)
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T))))
  have hμ : μ ≤ μfull := Measure.prod_mono le_rfl Measure.restrict_le_self
  let s : ℕ → ℝ := fun j => ε*(1/((j:ℝ)+1))
  have hs (j : ℕ) : 0 < s j := by dsimp only [s]; positivity
  have hst : Tendsto s atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ε
  let B := fun j (y : PParabolic.Space n × ℝ) => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t)) y.2
  let Hs := fun j y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B j y)
  let Gs := fun j (y : PParabolic.Space n × ℝ) => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => G z i) (y.1,t)) y.2
  let FV := fun y => PParabolic.HilbertVec.ofVec (fun i => F i y)
  have hFVfull : MemLp FV p.dual.q μfull := MemLp.of_eval_piLp hF
  have hAc := hA.mono_measure hμ
  have hRc := hR.mono_measure hμ
  have hFVc := hFVfull.mono_measure hμ
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hθtop : MemLp (fun y : PParabolic.Space n × ℝ => θ y.2) ∞ μ := by
    apply MemLp.of_bound (hθ.comp continuous_snd).aestronglyMeasurable 1
    filter_upwards [] with y
    change ‖θ y.2‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (hθ01 y.2).1]
    exact (hθ01 y.2).2
  have hHdual : MemLp H p.dual.q μ := by
    apply MemLp.of_bound hE.value_memLp.aestronglyMeasurable k
    filter_upwards [] with y
    rw [Real.norm_eq_abs,abs_of_nonneg (hH y).1]
    exact (hH y).2
  have hHsdual (j : ℕ) : MemLp (Hs j) p.dual.q μ := by
    have hB := (PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.backward_average_hasEnergy hb hE (hs j)).value_memLp
    apply MemLp.of_bound ((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz k).continuous.comp_aestronglyMeasurable hB.aestronglyMeasurable) k
    filter_upwards [] with y
    change ‖min k (max (B j y) 0)‖ ≤ k
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min hk.le (le_max_right _ _))]
    exact min_le_left _ _
  obtain ⟨_,_,_hval,hdual,_hgrad,hRlim,hFlim⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.Testing.capped_profile_auxiliary_smoothing_pairings hb hE k hk
      (Eventually.of_forall hH) θ hθ hθ01 hs hst R hRc FV hFVc
  have hθdual : Tendsto (fun j => eLpNorm
      (fun y => θ y.2*Hs j y-θ y.2*H y) p.dual.q μ) atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hdual (C := 1)
    intro j
    filter_upwards [] with y
    rw [show θ y.2*Hs j y-θ y.2*H y = θ y.2*(Hs j y-H y) by ring,norm_mul]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.norm_eq_abs,abs_of_nonneg (hθ01 y.2).1] using (hθ01 y.2).2)
      (norm_nonneg _)
    exact fun j => (hθtop.aestronglyMeasurable.mul (hHsdual j).aestronglyMeasurable).sub
      (hθtop.aestronglyMeasurable.mul hHdual.aestronglyMeasurable)
  have hTlim := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed (r := p.q) (s := p.dual.q) hAc
    (hθtop.fun_mul (p := ∞) (q := p.dual.q) (r := p.dual.q) hHdual)
    (fun j => hθtop.fun_mul (p := ∞) (q := p.dual.q) (r := p.dual.q) (hHsdual j)) hθdual
  have hTint : Integrable (fun y => A y*(θ y.2*H y)) μ := by
    let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
    exact hAc.integrable_mul
      (hθtop.fun_mul (p := ∞) (q := p.dual.q) (r := p.dual.q) hHdual)
  have hRint : Integrable (fun y => R y*(θ y.2*H y)) μ := by
    let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    exact hRc.integrable_mul
      (hθtop.fun_mul (p := ∞) (q := p.q) (r := p.q) hE.value_memLp)
  have hFint : Integrable (fun y => inner ℝ (FV y) (θ y.2 • G y)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hFVc (hθtop.smul hE.gradient_memLp)
  have hnonpos : (∫ y, A y*(θ y.2*H y) ∂μ)+
      (∫ y, inner ℝ (FV y) (θ y.2 • G y) ∂μ)-
      (∫ y, R y*(θ y.2*H y) ∂μ) ≤ 0 := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.tendsto_residual_sum_nonpos (l := atTop)
      (T := fun j => ∫ y, A y*(θ y.2*Hs j y) ∂μ)
      (F := fun j => ∫ y, inner ℝ (FV y) (θ y.2 • Gs j y) ∂μ)
      (R := fun j => ∫ y, R y*(θ y.2*Hs j y) ∂μ) ?_ hTlim hFlim hRlim
    filter_upwards [hst.eventually (eventually_lt_nhds hε)] with j hjsmall
    have hj := hfinite (s j) (hs j) hjsmall
    dsimp only at hj
    have hmask := PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.auxiliary_cap_gradient_eq ho hb hE hk.le hH (hs j)
    have heqMask : (∫ y, A y*(θ y.2*Hs j y)+
        inner ℝ (FV y) (θ y.2 • Gs j y)-R y*(θ y.2*Hs j y) ∂μ) =
      ∫ y, A y*(θ y.2*Hs j y)+
        (∑ i, F i y*(θ y.2 • (if 0 < max (B j y) 0 ∧ max (B j y) 0 ≤ k
          then Gs j y else 0)) i)-R y*(θ y.2*Hs j y) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hmask] with y hy
      rw [hy,← PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.coordinate_sum_eq_inner]
    have hsumint (j : ℕ) : Integrable
        (fun y => inner ℝ (FV y) (θ y.2 • Gs j y)) μ := by
      have hGs := (PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.backward_average_hasEnergy hb hE (hs j)).gradient_memLp
      exact PParabolic.Analysis.Internal.integrable_dual_inner p hFVc (hθtop.smul hGs)
    have hTi : Integrable (fun y => A y*(θ y.2*Hs j y)) μ := by
      let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
      exact hAc.integrable_mul
        (hθtop.fun_mul (p := ∞) (q := p.dual.q) (r := p.dual.q) (hHsdual j))
    have hRi : Integrable (fun y => R y*(θ y.2*Hs j y)) μ := by
      exact (hj.2.2.1).mono_measure hμ
    rw [← integral_add (f := fun y => A y*(θ y.2*Hs j y))
      (g := fun y => inner ℝ (FV y) (θ y.2 • Gs j y)) hTi (hsumint j),
      ← integral_sub (f := fun y => A y*(θ y.2*Hs j y)+
        inner ℝ (FV y) (θ y.2 • Gs j y))
        (g := fun y => R y*(θ y.2*Hs j y)) (hTi.add (hsumint j)) hRi]
    rw [heqMask]
    rw [PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.integral_cylinder_eq_full_of_time_support _ (by
      intro y hy
      have h0 : θ y.2 = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hy (hsθ ht))
      simp only [h0,zero_mul,zero_smul,PiLp.zero_apply,mul_zero,Finset.sum_const_zero,
        add_zero,sub_zero])]
    exact hj.2.2.2
  change (∫ y, A y*(θ y.2*H y)+inner ℝ (FV y) (θ y.2 • G y)-
    R y*(θ y.2*H y) ∂μ) ≤ 0
  rw [integral_sub (f := fun y => A y*(θ y.2*H y)+inner ℝ (FV y) (θ y.2 • G y))
    (g := fun y => R y*(θ y.2*H y)) (hTint.add hFint) hRint,
    integral_add (f := fun y => A y*(θ y.2*H y))
      (g := fun y => inner ℝ (FV y) (θ y.2 • G y)) hTint hFint]
  exact hnonpos

private theorem ae_memLp_time_sections
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {Q : PParabolic.Space n × ℝ → ℝ}
    (hQ : MemLp Q p.q ((volume.restrict D).prod volume)) :
    ∀ᵐ x ∂volume.restrict D, MemLp (fun t => Q (x,t)) p.q volume := by
  have hpow := hQ.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  filter_upwards [hQ.aestronglyMeasurable.prodMk_left,hpow.prod_right_ae] with x hsm hi
  have hm : MemLp (fun t => ‖Q (x,t)‖^p.q.toReal) 1 volume :=
    memLp_one_iff_integrable.mpr hi
  have hm' : MemLp (fun t => ‖Q (x,t)‖^p.q.toReal) (p.q/p.q) volume := by
    simpa only [ENNReal.div_self p.q_ne_zero p.q_lt_top.ne] using hm
  exact (memLp_norm_rpow_iff hsm p.q_ne_zero p.q_lt_top.ne).mp hm'

private theorem backward_quotient_primitive_pairing
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T k h : ℝ}
    (hb : Bornology.IsBounded D) (hbt : b < T) (hk : 0 ≤ k) (hh : 0 < h)
    (Q : PParabolic.Space n × ℝ → ℝ) (hQ : MemLp Q p.q ((volume.restrict D).prod volume))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo b T) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
    let B := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => Q (y.1,t)) y.2
    let A := fun y => h⁻¹*(Q y-Q (y.1,y.2-h))
    Integrable (fun y => A y*(θ y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B y))) μ ∧
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (B y)*deriv θ y.2) μ ∧
    (∫ y, A y*(θ y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B y)) ∂μ) =
      -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (B y)*deriv θ y.2 ∂μ) := by
  dsimp only
  let μx : Measure (PParabolic.Space n) := volume.restrict D
  let ν : Measure ℝ := volume.restrict (Ioo b T)
  let μ := μx.prod ν
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstance
  have hμ : μ ≤ μx.prod volume := Measure.prod_mono le_rfl Measure.restrict_le_self
  let B := fun y : PParabolic.Space n × ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => Q (y.1,t)) y.2
  let A := fun y : PParabolic.Space n × ℝ => h⁻¹*(Q y-Q (y.1,y.2-h))
  let P := fun y : PParabolic.Space n × ℝ => A y*(θ y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B y))
  let E := fun y : PParabolic.Space n × ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (B y)*deriv θ y.2
  have hB : MemLp B p.q μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage μx p hQ hh).mono_measure hμ
  have hθtop : MemLp (fun y : PParabolic.Space n × ℝ => θ y.2) ∞ μ :=
    (hθ.continuous.memLp_of_hasCompactSupport hcθ : MemLp θ ∞ ν).comp_snd μx
  have hdθtop : MemLp (fun y : PParabolic.Space n × ℝ => deriv θ y.2) ∞ μ :=
    ((hθ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcθ.deriv :
      MemLp (deriv θ) ∞ ν).comp_snd μx
  have hcap : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B y)) p.dual.q μ := by
    apply MemLp.of_bound ((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz k).continuous.comp_aestronglyMeasurable hB.aestronglyMeasurable) k
    filter_upwards [] with y
    rw [Real.norm_eq_abs,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,abs_of_nonneg (le_min hk (le_max_right _ _))]
    exact min_le_left _ _
  have hA : MemLp A p.q μ := by
    have hshift := hQ.comp_measurePreserving (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving μx (-h))
    exact ((hQ.sub hshift).const_smul h⁻¹).mono_measure hμ
  have hPi : Integrable P μ := by
    let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
    exact hA.integrable_mul
      (hθtop.fun_mul (p := ∞) (q := p.dual.q) (r := p.dual.q) hcap)
  have hEi : Integrable E μ := by
    have hE0 := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_cappedPositiveEnergy p hB.neg 0 k hk
    have hE0' : Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (B y)) μ := by
      simpa only [Pi.neg_apply,sub_neg_eq_add,zero_add] using hE0
    apply (hE0'.smul_of_top_right hdθtop).congr
    exact Eventually.of_forall fun _ => mul_comm _ _
  have hθb : θ b = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (hsθ ht).1.false)
  have hθT : θ T = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (hsθ ht).2.false)
  have heq : ∀ᵐ x ∂μx, (∫ t in Ioo b T, P (x,t)) = -(∫ t in Ioo b T, E (x,t)) := by
    filter_upwards [ae_memLp_time_sections p hQ] with x hx
    have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.integral_backward_capped_time p hx θ hθ k b T h hh
    rw [hθb,hθT,mul_zero,mul_zero,sub_self,zero_sub] at he
    have halg (t : ℝ) : P (x,t) = h⁻¹*(Q (x,t)-Q (x,t-h))*
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun s => Q (x,s)) t)*θ t := by
      dsimp only [P,A,B]
      ring
    simp_rw [halg]
    simpa only [intervalIntegral.integral_of_le hbt.le,← restrict_Ioo_eq_restrict_Ioc,E,B] using he
  refine ⟨hPi,hEi,?_⟩
  change (∫ y, P y ∂μ) = -(∫ y, E y ∂μ)
  rw [integral_prod _ hPi,integral_prod _ hEi,← integral_neg]
  exact integral_congr_ae heq

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.backward_averages_tendsto
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {b T : ℝ}
    {f : PParabolic.Space n × ℝ → ℝ} (hf : MemLp f p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T f (y.1,t)) y.2-f y)
      p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) atTop (𝓝 0) := by
  let μx : Measure (PParabolic.Space n) := volume.restrict D
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let μfull := μx.prod (volume : Measure ℝ)
  let ext := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T f
  have hfext : MemLp ext p.q μfull := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp f hf
  let ρ : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun y => (y.1,-y.2)
  have hρ : MeasurePreserving ρ μfull μfull :=
    (MeasurePreserving.id μx).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
  let fr := fun y : PParabolic.Space n × ℝ => ext (ρ y)
  have hfr : MemLp fr p.q μfull := hfext.comp_measurePreserving hρ
  have ht := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_average_sub μx p hfr hs hst
  have heq (j : ℕ) : eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
      (fun t => ext (y.1,t)) y.2-ext y) p.q μfull =
      eLpNorm (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => fr (y.1,t)) y.2-fr y) p.q μfull := by
    have hpoint : (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j) (fun t => ext (y.1,t)) y.2-ext y) =
        (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => fr (y.1,t)) y.2-fr y) ∘ ρ := by
      funext y
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_reflected]
      simp only [fr,ρ,Function.comp_apply,neg_neg,Prod.mk.eta]
    rw [hpoint]
    exact eLpNorm_comp_measurePreserving
      (((PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage μx p hfr (hs j)).sub hfr).aestronglyMeasurable) hρ
  have hfull : Tendsto (fun j => eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
      (fun t => ext (y.1,t)) y.2-ext y) p.q μfull) atTop (𝓝 0) := by
    simpa only [heq] using ht
  have hμ : μ ≤ μfull := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hext : ext =ᵐ[μ] f := by
    have htmem : ∀ᵐ y ∂μ, y.2 ∈ Ioo b T :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_snd)).2
        (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioo)
    filter_upwards [htmem] with y hy
    simpa only [ext,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension] using
      indicator_of_mem (s := univ ×ˢ Ioo b T) ⟨mem_univ _,hy⟩ f
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfull (fun _ => zero_le)
  intro j
  calc
    _ = eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j) (fun t => ext (y.1,t)) y.2-ext y) p.q μ := by
      apply eLpNorm_congr_ae
      filter_upwards [hext] with y hy
      rw [hy]
    _ ≤ _ := eLpNorm_mono_measure _ hμ

private theorem capped_backward_averages_tendsto
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T k : ℝ}
    {Q : PParabolic.Space n × ℝ → ℝ} {GQ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Q GQ)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
    let B := fun j y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Q (y.1,t)) y.2
    let GB := fun j y => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GQ z i) (y.1,t)) y.2
    Tendsto (fun j => eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B j y)-
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Q y)) p.q μ) atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fun y =>
      (if 0 < B j y ∧ B j y < k then GB j y else 0)-
      (if 0 < Q y ∧ Q y < k then GQ y else 0)) p.q μ) atTop (𝓝 0) := by
  dsimp only
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let B := fun (j : ℕ) (y : PParabolic.Space n × ℝ) => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Q (y.1,t)) y.2
  let GB := fun j (y : PParabolic.Space n × ℝ) => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GQ z i) (y.1,t)) y.2
  have hval := PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.backward_averages_tendsto p hE.value_memLp hs hst
  have hAv (j : ℕ) := PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.backward_average_hasEnergy hb hE (hs j)
  have hgrad : Tendsto (fun j => eLpNorm (fun y => GB j y-GQ y) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
      (fun j => ((hAv j).gradient_memLp.sub hE.gradient_memLp).aestronglyMeasurable)
    intro i
    exact PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.backward_averages_tendsto p (hE.gradient_memLp.eval_piLp i) hs hst
  constructor
  · apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hval (C := 1)
    intro j
    filter_upwards [] with y
    have hLip := (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz k).dist_le_mul (B j y) (Q y)
    simpa only [NNReal.coe_one,one_mul,Real.dist_eq,Real.norm_eq_abs] using hLip
    let hcap := (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz k).continuous
    exact fun j => (hcap.comp_aestronglyMeasurable (hAv j).value_memLp.aestronglyMeasurable).sub
      (hcap.comp_aestronglyMeasurable hE.value_memLp.aestronglyMeasurable)
  · apply PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_band_gradient p hE.value_memLp.aestronglyMeasurable hE.gradient_memLp 0 k ?_
      (fun j => (hAv j).value_memLp.aestronglyMeasurable) (fun j => (hAv j).gradient_memLp.aestronglyMeasurable) hval hgrad
    filter_upwards [(PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_zero_on_level (hE := hE) ho hb 0),(PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_zero_on_level (hE := hE) ho hb k)]
      with y hy0 hyk hy
    exact hy.elim hy0 hyk

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.capped_positive_hasEnergy
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T k : ℝ}
    {Q : PParabolic.Space n × ℝ → ℝ} {GQ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Q GQ)
    (hk : 0 < k) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Q y))
      (fun y => if 0 < Q y ∧ Q y < k then GQ y else 0) := by
  have hc := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower (h := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := hE))) ho hb 0 k hk)
  have hcond (y : PParabolic.Space n × ℝ) :
      (0-k < -Q y ∧ -Q y < 0) ↔ 0 < Q y ∧ Q y < k := by
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  simpa only [Pi.neg_apply,sub_neg_eq_add,zero_add,neg_neg,hcond] using hc

private theorem capped_raw_distribution_of_fixed_residual
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T k : ℝ}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hbt : b < T) (hk : 0 < k)
    (Q : PParabolic.Space n × ℝ → ℝ) (GQ F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (R : PParabolic.Space n × ℝ → ℝ) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Q GQ)
    (hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hR : MemLp R p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hfinite : ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo b T → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ h : ℝ, 0 < h → h < ε →
      ∃ εδ : ℝ, 0 < εδ ∧ ∀ δ : ℝ, 0 < δ → δ < εδ →
      let μ := (volume.restrict D).prod (volume : Measure ℝ)
      let Q0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Q
      let F0 := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => F y i)
      let R0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R
      let B := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => Q0 (y.1,t)) y.2
      let GB := fun y => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GQ z i) (y.1,t)) y.2
      let H := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B y)
      let GH := fun y => if 0 < B y ∧ B y < k then GB y else 0
      let C := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t)) y.2
      let GC := fun y => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GH z i) (y.1,t)) y.2
      let f := fun y => θ y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (C y)
      let G := fun y => θ y.2 •
        (if 0 < max (C y) 0 ∧ max (C y) 0 ≤ k then GC y else 0)
      Integrable (fun y => h⁻¹*(Q0 y-Q0 (y.1,y.2-h))*f y) μ ∧
      (∀ i, Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F0 i (y.1,t)) y.2*G y i) μ) ∧
      Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R0 (y.1,t)) y.2*f y) μ ∧
      (∫ y, h⁻¹*(Q0 y-Q0 (y.1,y.2-h))*f y+
        (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F0 i (y.1,t)) y.2*G y i)-
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R0 (y.1,t)) y.2*f y ∂μ) ≤ 0) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
    let H := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Q y)
    let GH := fun y => if 0 < Q y ∧ Q y < k then GQ y else 0
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (Q y)) μ ∧
    Integrable (fun y => inner ℝ (F y) (GH y)) μ ∧
    Integrable (fun y => R y*H y) μ ∧
    ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo b T → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      (∫ y, inner ℝ (F y) (θ y.2 • GH y) ∂μ) ≤
        (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (Q y)*deriv θ y.2 ∂μ)+
          ∫ y, R y*(θ y.2*H y) ∂μ := by
  dsimp only
  let μx : Measure (PParabolic.Space n) := volume.restrict D
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let μfull := μx.prod (volume : Measure ℝ)
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T))))
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hμ : μ ≤ μfull := Measure.prod_mono le_rfl Measure.restrict_le_self
  let Q0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Q
  let F0 := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => F y i)
  let R0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R
  let H := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Q y)
  let GH := fun y => if 0 < Q y ∧ Q y < k then GQ y else 0
  have hHE := PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.capped_positive_hasEnergy ho hb hE hk
  have hEm : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (Q y)) p.q μ := by
    simpa only [Pi.neg_apply,sub_neg_eq_add,zero_add] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_cappedPositiveEnergy hE.value_memLp.neg 0 k hk.le
  refine ⟨hEm.integrable p.q_one_lt.le,PParabolic.Analysis.Internal.integrable_dual_inner p hF hHE.gradient_memLp,
    hR.integrable_mul hHE.value_memLp,?_⟩
  intro θ hθ hcθ hsθ hθ01
  obtain ⟨ε,hε,hfixed⟩ := hfinite θ hθ hcθ hsθ hθ01
  let s : ℕ → ℝ := fun j => 1/((j:ℝ)+1)
  have hs (j : ℕ) : 0 < s j := by dsimp only [s]; positivity
  have hst : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let B := fun (j : ℕ) (y : PParabolic.Space n × ℝ) => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
    (fun t => Q0 (y.1,t)) y.2
  let GB := fun (j : ℕ) (y : PParabolic.Space n × ℝ) => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GQ z i) (y.1,t)) y.2
  let Hs := fun j y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B j y)
  let GHs := fun j y => if 0 < B j y ∧ B j y < k then GB j y else 0
  let Fs := fun (j : ℕ) (y : PParabolic.Space n × ℝ) => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
    (fun t => F0 i (y.1,t)) y.2
  let Rs := fun (j : ℕ) (y : PParabolic.Space n × ℝ) => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
    (fun t => R0 (y.1,t)) y.2
  let As := fun (j : ℕ) (y : PParabolic.Space n × ℝ) => (s j)⁻¹*(Q0 y-Q0 (y.1,y.2-s j))
  have hQ0 : MemLp Q0 p.q μfull := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp Q hE.value_memLp
  have hF0 (i : Fin n) : MemLp (F0 i) p.dual.q μfull :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hF.eval_piLp i)
  have hR0 : MemLp R0 p.dual.q μfull := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp R hR
  have hAs (j : ℕ) : MemLp (As j) p.q μfull :=
    (hQ0.sub (hQ0.comp_measurePreserving
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving μx (-s j)))).const_smul (s j)⁻¹
  have hFsfull (j : ℕ) : MemLp (Fs j) p.dual.q μfull := by
    apply MemLp.of_eval_piLp
    intro i
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage μx p.dual (hF0 i) (hs j)
  have hRsfull (j : ℕ) : MemLp (Rs j) p.dual.q μfull :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage μx p.dual hR0 (hs j)
  have hAv (j : ℕ) := PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.backward_average_hasEnergy hb hE (hs j)
  have hHEs (j : ℕ) := PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.capped_positive_hasEnergy ho hb (hAv j) hk
  have hcapconv := capped_backward_averages_tendsto ho hb hE hs hst (k := k)
  have hval := PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.backward_averages_tendsto p hE.value_memLp hs hst
  have hFconv : Tendsto (fun j => eLpNorm (fun y => Fs j y-F y) p.dual.q μ) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p.dual
      (fun j => (((hFsfull j).mono_measure hμ).sub hF).aestronglyMeasurable)
    intro i
    exact PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.backward_averages_tendsto p.dual (hF.eval_piLp i) hs hst
  have hRconv := PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.backward_averages_tendsto p.dual hR hs hst
  have hθtop : MemLp (fun y : PParabolic.Space n × ℝ => θ y.2) ∞ μ :=
    (hθ.continuous.memLp_of_hasCompactSupport hcθ :
      MemLp θ ∞ (volume.restrict (Ioo b T))).comp_snd μx
  have hdθ : MemLp (fun y : PParabolic.Space n × ℝ => deriv θ y.2) p.dual.q μ :=
    ((hθ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcθ.deriv :
      MemLp (deriv θ) p.dual.q (volume.restrict (Ioo b T))).comp_snd μx
  have hθval : Tendsto (fun j => eLpNorm (fun y => θ y.2*Hs j y-θ y.2*H y) p.q μ)
      atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hcapconv.1 (C := 1)
    intro j
    filter_upwards [] with y
    rw [show θ y.2*Hs j y-θ y.2*H y = θ y.2*(Hs j y-H y) by ring,norm_mul]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.norm_eq_abs,abs_of_nonneg (hθ01 y.2).1] using (hθ01 y.2).2)
      (norm_nonneg _)
    exact fun j => (hθtop.aestronglyMeasurable.mul (hHEs j).value_memLp.aestronglyMeasurable).sub
      (hθtop.aestronglyMeasurable.mul hHE.value_memLp.aestronglyMeasurable)
  have hθgrad : Tendsto (fun j => eLpNorm (fun y => θ y.2 • GHs j y-θ y.2 • GH y) p.q μ)
      atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hcapconv.2 (C := 1)
    intro j
    filter_upwards [] with y
    rw [← smul_sub,norm_smul]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.norm_eq_abs,abs_of_nonneg (hθ01 y.2).1] using (hθ01 y.2).2)
      (norm_nonneg _)
    exact fun j => (hθtop.aestronglyMeasurable.smul (hHEs j).gradient_memLp.aestronglyMeasurable).sub
      (hθtop.aestronglyMeasurable.smul hHE.gradient_memLp.aestronglyMeasurable)
  have hFlim := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_strong_pair p hF
    (hθtop.smul hHE.gradient_memLp)
    (fun j => (hFsfull j).mono_measure hμ)
    (fun j => hθtop.smul (hHEs j).gradient_memLp) hFconv hθgrad
  have hRlim := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_integral_reaction_pairing p hR
    (hθtop.fun_mul hHE.value_memLp)
    (fun j => (hRsfull j).mono_measure hμ)
    (fun j => hθtop.fun_mul (hHEs j).value_memLp) hRconv hθval
  have hEsm (j : ℕ) : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (B j y)) p.q μ := by
    simpa only [Pi.neg_apply,sub_neg_eq_add,zero_add] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_cappedPositiveEnergy (hAv j).value_memLp.neg 0 k hk.le
  have hEconv : Tendsto (fun j => eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (B j y)-
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (Q y)) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hval (C := k)
    intro j
    filter_upwards [] with y
    have hl := (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_lipschitz hk.le).dist_le_mul (B j y) (Q y)
    change dist (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (B j y)) (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (Q y)) ≤
      k*dist (B j y) (Q y) at hl
    simpa only [Real.dist_eq,Real.norm_eq_abs] using hl
    exact fun j => ((hEsm j).sub hEm).aestronglyMeasurable
  have hTlim := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed hdθ hEm hEsm hEconv
  have hTlim' : Tendsto (fun j => -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (B j y)*deriv θ y.2 ∂μ))
      atTop (𝓝 (-(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (Q y)*deriv θ y.2 ∂μ))) := by
    simpa only [mul_comm] using hTlim.neg
  have hnonpos : -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (Q y)*deriv θ y.2 ∂μ)+
      (∫ y, inner ℝ (F y) (θ y.2 • GH y) ∂μ)-
      (∫ y, R y*(θ y.2*H y) ∂μ) ≤ 0 := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.tendsto_residual_sum_nonpos (l := atTop)
      (T := fun j => -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (B j y)*deriv θ y.2 ∂μ))
      (F := fun j => ∫ y, inner ℝ (Fs j y) (θ y.2 • GHs j y) ∂μ)
      (R := fun j => ∫ y, Rs j y*(θ y.2*Hs j y) ∂μ) ?_ hTlim' hFlim hRlim
    filter_upwards [hst.eventually (eventually_lt_nhds hε)] with j hj
    have hpoint (y : PParabolic.Space n × ℝ) : 0 ≤ Hs j y ∧ Hs j y ≤ k :=
      ⟨le_min hk.le (le_max_right _ _),min_le_left _ _⟩
    obtain ⟨εδ,hεδ,hfixedh⟩ := hfixed (s j) (hs j) hj
    have haux := PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.auxiliary_residual_limit ho hb (hHEs j) hk hpoint θ hθ.continuous
      hθ01 hsθ (As j) (fun i y => Fs j y i) (Rs j) (hAs j)
      (fun i => (hFsfull j).eval_piLp i) (hRsfull j) εδ hεδ hfixedh
    have ht := backward_quotient_primitive_pairing hb hbt hk.le (hs j) Q0 hQ0 θ hθ hcθ hsθ
    have hFi : Integrable (fun y => inner ℝ (Fs j y) (θ y.2 • GHs j y)) μ :=
      PParabolic.Analysis.Internal.integrable_dual_inner p ((hFsfull j).mono_measure hμ) (hθtop.smul (hHEs j).gradient_memLp)
    have hRi : Integrable (fun y => Rs j y*(θ y.2*Hs j y)) μ :=
      ((hRsfull j).mono_measure hμ).integrable_mul
        (hθtop.fun_mul (p := ∞) (q := p.q) (r := p.q) (hHEs j).value_memLp)
    have hAsi : Integrable (fun y => As j y*(θ y.2*Hs j y)) μ := ht.1
    have haux' : (∫ y, As j y*(θ y.2*Hs j y)+
        inner ℝ (Fs j y) (θ y.2 • GHs j y)-Rs j y*(θ y.2*Hs j y) ∂μ) ≤ 0 := by
      have hv (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec.ofVec (fun i => Fs j y i) = Fs j y := by
        apply PiLp.ext
        intro i
        rfl
      simpa only [hv] using haux
    rw [integral_sub (f := fun y => As j y*(θ y.2*Hs j y)+
        inner ℝ (Fs j y) (θ y.2 • GHs j y))
      (g := fun y => Rs j y*(θ y.2*Hs j y)) (hAsi.add hFi) hRi,
      integral_add (f := fun y => As j y*(θ y.2*Hs j y))
        (g := fun y => inner ℝ (Fs j y) (θ y.2 • GHs j y)) hAsi hFi] at haux'
    rw [ht.2.2] at haux'
    exact haux'
  linarith only [hnonpos]

private theorem capped_energy_positive_part (k q : ℝ) (hk : 0 ≤ k) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (max q 0) = PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k q := by
  rcases le_total 0 q with hq | hq
  · rw [max_eq_left hq]
  · rw [max_eq_right hq,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_zero_of_nonpos hk (le_refl 0),
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_zero_of_nonpos hk hq]

private theorem capped_positive_gradient_identity {n : ℕ} (q k : ℝ) (G : PParabolic.HilbertVec n)
    (hlevel : q = k → G = 0) :
    (if 0 < max q 0 ∧ max q 0 ≤ k then (if 0 < q then G else 0) else 0) =
      (if 0 < q ∧ q < k then G else 0) := by
  by_cases hq : 0 < q
  · rw [max_eq_left hq.le,if_pos hq]
    by_cases hqk : q = k
    · simp only [hlevel hqk,ite_self]
    · have hc : (0 < q ∧ q ≤ k) ↔ (0 < q ∧ q < k) := by
        constructor
        · intro h
          exact ⟨h.1,lt_of_le_of_ne h.2 hqk⟩
        · intro h
          exact ⟨h.1,h.2.le⟩
      simp only [hc]
  · rw [max_eq_right (le_of_not_gt hq),if_neg (by simp),
      if_neg (fun h => hq h.1)]

private theorem integrable_source_slices
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {f : PParabolic.Space n × ℝ → ℝ} (hf : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    {S : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hS : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, S t = ∫ x, f (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D) :
    Integrable S (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hr := hf.integral_prod_right
  have ht : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, f (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr (memLp_one_iff_integrable.mpr hr))
  apply ht.congr
  filter_upwards [hS] with t hts
  exact hts.symm

private theorem weighted_source_slice_integral
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (hb : Bornology.IsBounded D)
    {f : PParabolic.Space n × ℝ → ℝ} (hf : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    {S : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hS : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, S t = ∫ x, f (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (η : ℝ → ℝ) (hη : Continuous η) (hcη : HasCompactSupport η) :
    (∫ t, S t*η t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ y, f y*η y.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hηtop : MemLp (fun y : PParabolic.Space n × ℝ => η y.2) ∞ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    (hη.memLp_of_hasCompactSupport hcη :
      MemLp η ∞ (volume.restrict (Ioo b T))).comp_snd (volume.restrict D)
  have hfi : Integrable (fun y => f y*η y.2) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    apply (hf.smul_of_top_right hηtop).congr
    exact Eventually.of_forall fun _ => mul_comm _ _
  calc
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, f (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D)*η t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
          apply integral_congr_ae
          filter_upwards [hS] with t ht
          rw [ht]
    _ = ∫ t in Ioo b T, (∫ x, f (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D)*η t :=
      PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := b) (T := T) (fun t => (∫ x, f (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D)*η t)
    _ = _ := by
      change _ = ∫ y, f y*η y.2 ∂(volume.restrict D).prod (volume.restrict (Ioo b T))
      rw [integral_prod_symm _ hfi]
      simp_rw [integral_mul_const]

/-- The fixed-width capped residual inequality, with integrable time, flux and reaction
terms, gives the capped time-distribution inequality. The outer width window depends
on the compact time cutoff, and the auxiliary window may depend on the fixed outer width. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.weakMajorant_capped_time_distribution_of_fixed_width_residual
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T : ℝ) (hbt : b < T)
    (M : ℝ) (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (_hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (_hu0 : u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0)
    (zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u zu du)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (_hv : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) v)
    (hve : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G)
    (hv0 : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), 0 ≤ v z)
    (zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho) (_hzv : MemLp zv p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hzvs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((zv t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => v (x,t.val)) ∧
      ((zv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => G (x,t.val)))
    (k : ℝ) (hk : 0 < k)
    (U : PParabolic.Space n × ℝ → ℝ) (GU : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (R : PParabolic.Space n × ℝ → ℝ) (hU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => GU (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zu t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n))
    (hRval : ∀ x (t : PParabolic.FunctionSpaces.Evolution.Time b T), R (x,t.val) = g x t (U (x,t.val)))
    (hRmem : ∀ q : ℝ≥0∞, MemLp R q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hfinite :
      let Q := fun y => U y-v y
      let F := fun y => PParabolic.Equation.pFlux p (GU y)-PParabolic.Equation.pFlux p (G y)
      let GQ := fun y => GU y-G y
      ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo b T → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ h : ℝ, 0 < h → h < ε →
      ∃ εδ : ℝ, 0 < εδ ∧ ∀ δ : ℝ, 0 < δ → δ < εδ →
      let μ := (volume.restrict D).prod (volume : Measure ℝ)
      let Q0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Q
      let F0 := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => F y i)
      let R0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R
      let B := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => Q0 (y.1,t)) y.2
      let GB := fun y => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GQ z i) (y.1,t)) y.2
      let H := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B y)
      let GH := fun y => if 0 < B y ∧ B y < k then GB y else 0
      let C := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t)) y.2
      let GC := fun y => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GH z i) (y.1,t)) y.2
      let f := fun y => θ y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (C y)
      let G := fun y => θ y.2 •
        (if 0 < max (C y) 0 ∧ max (C y) 0 ≤ k then GC y else 0)
      Integrable (fun y => h⁻¹*(Q0 y-Q0 (y.1,y.2-h))*f y) μ ∧
      (∀ i, Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F0 i (y.1,t)) y.2*G y i) μ) ∧
      Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R0 (y.1,t)) y.2*f y) μ ∧
      (∫ y, h⁻¹*(Q0 y-Q0 (y.1,y.2-h))*f y+
        (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F0 i (y.1,t)) y.2*G y i)-
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R0 (y.1,t)) y.2*f y ∂μ) ≤ 0) :
    let w := fun t => PParabolic.Existence.Internal.Replacement.Order.lowerTest (zv t) (-zu t)
    let E := fun t => ∫ x, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k ((w t).scalarLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D
    let A := fun t => ∫ x, inner ℝ
      (PParabolic.Equation.pFlux p ((zu t).gradientLp x)-PParabolic.Equation.pFlux p ((zv t).val.snd x))
      (if 0 < (w t).scalarLp x ∧ (w t).scalarLp x ≤ k then (w t).gradientLp x else 0)
      ∂PParabolic.FunctionSpaces.spatialMeasure D
    let L := fun t => ∫ x, g x t (u.interior t x)*
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k ((w t).scalarLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D
    Integrable E (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable A (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable L (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ → tsupport θ ⊆ Ioo b T →
      (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      (∫ t, A t*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
        (∫ t, E t*deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)+
          ∫ t, L t*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  dsimp only
  let Q := fun y => U y-v y
  let GQ := fun y => GU y-G y
  let F := fun y => PParabolic.Equation.pFlux p (GU y)-PParabolic.Equation.pFlux p (G y)
  let GH := fun y => if 0 < Q y ∧ Q y < k then GQ y else 0
  let H := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Q y)
  let w := fun t => PParabolic.Existence.Internal.Replacement.Order.lowerTest (zv t) (-zu t)
  let E := fun t => ∫ x, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k ((w t).scalarLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D
  let A := fun t => ∫ x, inner ℝ
    (PParabolic.Equation.pFlux p ((zu t).gradientLp x)-PParabolic.Equation.pFlux p ((zv t).val.snd x))
    (if 0 < (w t).scalarLp x ∧ (w t).scalarLp x ≤ k then (w t).gradientLp x else 0)
    ∂PParabolic.FunctionSpaces.spatialMeasure D
  let L := fun t => ∫ x, g x t (u.interior t x)*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k ((w t).scalarLp x)
    ∂PParabolic.FunctionSpaces.spatialMeasure D
  have hQE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Q GQ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient (hU := hU) ho hb hve)
  have hFm : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    (PParabolic.Equation.Internal.memLp_pFlux p hU.gradient_memLp).sub (PParabolic.Equation.Internal.memLp_pFlux p hve.gradient_memLp)
  obtain ⟨hEi,hAi,hLi,hraw⟩ := Wiener.LocalEnergy.Weak.AveragedResidual.capped_raw_distribution_of_fixed_residual
    ho hb hbt hk Q GQ F R hQE hFm (hRmem p.dual.q) hfinite
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (PParabolic.spaceTimeCylinder D b T) :=
    Measure.prod_restrict D (Ioo b T)
  have hv0c : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ v y := hmeasure.symm ▸ hv0
  have hvtime := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hv0c)
  have hzero := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_zero_on_level (hE := hQE) ho hb k)))
  have hslice : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      E t = ∫ x, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (Q (x,t.val)) ∂PParabolic.FunctionSpaces.spatialMeasure D ∧
      A t = ∫ x, inner ℝ (F (x,t.val)) (GH (x,t.val)) ∂PParabolic.FunctionSpaces.spatialMeasure D ∧
      L t = ∫ x, R (x,t.val)*H (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    filter_upwards [hshare,hzvs,hu.2.2.1,hvtime,hzero] with t hUrep hVrep hzu hvn hzk
    have hvprof : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (zv t).val.fst x := by
      filter_upwards [hVrep.1,hvn] with x hx hn0
      rw [hx]
      exact hn0
    have htest := PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_positivePart_test hp (zu t) (zv t) hvprof
    have hwrep : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (w t).scalarLp x = max (Q (x,t.val)) 0 ∧
        (w t).gradientLp x = (if 0 < Q (x,t.val) then GQ (x,t.val) else 0) ∧
        (zu t).gradientLp x = GU (x,t.val) ∧ (zv t).val.snd x = G (x,t.val) ∧
        R (x,t.val) = g x t (u.interior t x) := by
      filter_upwards [htest.2.1,htest.2.2.1,(w t).toValueLp_ae hp,
        Lp.ext_iff.mp hzu,hUrep.1,hUrep.2,hVrep.1,hVrep.2]
        with x hwv hwg hwLp hzuval hUv hUg hVv hVg
      have huU : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (zu t)) hp x) = U (x,t.val) := hzuval.trans hUv.symm
      refine ⟨?_,?_,hUg.symm,hVg,?_⟩
      · rw [← hwLp,hwv,huU,hVv]
      · rw [hwg,huU,hVv,← hUg,hVg]
      · rw [hRval,hUv]
    refine ⟨?_,?_,?_⟩
    · apply integral_congr_ae
      filter_upwards [hwrep] with x hx
      rw [hx.1]
      exact Wiener.LocalEnergy.Weak.AveragedResidual.capped_energy_positive_part k (Q (x,t.val)) hk.le
    · apply integral_congr_ae
      filter_upwards [hwrep,hzk] with x hx hz
      rw [hx.2.2.1,hx.2.2.2.1,hx.1,hx.2.1,
        Wiener.LocalEnergy.Weak.AveragedResidual.capped_positive_gradient_identity (Q (x,t.val)) k (GQ (x,t.val)) hz]
    · apply integral_congr_ae
      filter_upwards [hwrep] with x hx
      rw [hx.1,hx.2.2.2.2]
      simp only [H,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_assoc,max_self]
  have hEs := hslice.mono (fun _ ht => ht.1)
  have hAs := hslice.mono (fun _ ht => ht.2.1)
  have hLs := hslice.mono (fun _ ht => ht.2.2)
  refine ⟨Wiener.LocalEnergy.Weak.AveragedResidual.integrable_source_slices hEi hEs,Wiener.LocalEnergy.Weak.AveragedResidual.integrable_source_slices hAi hAs,
    Wiener.LocalEnergy.Weak.AveragedResidual.integrable_source_slices hLi hLs,?_⟩
  intro θ hθ hcθ hsθ hθ01
  rw [Wiener.LocalEnergy.Weak.AveragedResidual.weighted_source_slice_integral hb hAi hAs θ hθ.continuous hcθ,
    Wiener.LocalEnergy.Weak.AveragedResidual.weighted_source_slice_integral hb hEi hEs (deriv θ) (hθ.continuous_deriv (by simp)) hcθ.deriv,
    Wiener.LocalEnergy.Weak.AveragedResidual.weighted_source_slice_integral hb hLi hLs θ hθ.continuous hcθ]
  have hAeq : (∫ y, inner ℝ (F y) (GH y)*θ y.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, inner ℝ (F y) (θ y.2 • GH y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      dsimp only
      rw [real_inner_smul_right,mul_comm]
  have hLeq : (∫ y, (R y*H y)*θ y.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, R y*(θ y.2*H y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by ring
  rw [hAeq,hLeq]
  exact hraw θ hθ hcθ hsθ hθ01

end Wiener.LocalEnergy.Weak.AveragedResidual
