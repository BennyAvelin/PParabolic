/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Necessity.DifferenceEnergy.RawProfiles
public import PParabolic.Comparison.DifferenceEnergy.ZeroTraceL2
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
public import PParabolic.Equation.Weak.Testing.Steklov
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- The actual uniform L2 source bound upgrades the genuine zero-trace profile to the mixed graph. -/
theorem _root_.PParabolic.Comparison.Internal.exists_raw_mixed_graph_profile {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ)
    (w : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hw : MemLp w p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hg : MemLp g p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => w (x,t)) =ᵐ[volume.restrict D] v.toW1pFunction.toFun ∧
      (fun x i => g (x,t) i) =ᵐ[volume.restrict D] v.toW1pFunction.grad)
    (h2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => w (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, (w (x,t))^2) ≤ C) :
    ∃ Z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Comparison.Internal.zeroTraceL2Graph p hD,
      MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((Z t).val.2 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => w (x,t.val)) ∧
        ((Z t).val.1.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
          (fun x => g (x,t.val)) := by
  classical
  obtain ⟨C,hC⟩ := h2
  have hw2 := PParabolic.Comparison.Internal.Necessity.memLp_two_of_uniform_slice_square_bound D b T w hw.aestronglyMeasurable C hC
  obtain ⟨e,he,_⟩ := PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry D b T
    (E := ℝ) 2 (by norm_num)
  have hwt2 := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hw2
  let W := hwt2.toLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val))
  let L := fun t : PParabolic.FunctionSpaces.Evolution.Time b T => e W t
  have hL : MemLp L 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := Lp.memLp _
  have hLs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (L t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => w (x,t.val)) := by
    filter_upwards [he W,PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hwt2.coeFn_toLp] with t ht hs
    exact ht.trans hs
  have hnormall (f : Lp ℝ 2 (volume.restrict D)) : ‖f‖^2 = ∫ x in D, (f x)^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards with x
    simp only [RCLike.inner_apply,conj_trivial]
    ring
  have hB : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖L t‖ ≤ |C|+1 := by
    filter_upwards [hLs,PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hC] with t ht hct
    have hnorm := hnormall (L t)
    have heq : (∫ x in D, (L t x)^2) = ∫ x in D, (w (x,t.val))^2 :=
      integral_congr_ae (ht.fun_comp (fun s : ℝ => s^2))
    have hn : ‖L t‖^2 ≤ C := by rw [hnorm,heq];exact hct.2
    have hca := le_abs_self C
    have ha := abs_nonneg C
    nlinarith [sq_nonneg (‖L t‖-1)]
  have hLp : MemLp L p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (memLp_top_of_bound hL.aestronglyMeasurable (|C|+1) hB).mono_exponent le_top
  obtain ⟨z,hz,hzs⟩ := PParabolic.Existence.Internal.exists_raw_zeroTrace_profile p D hD b T w g hw hg htrace
  let P := fun t => (z t,L t)
  have hP : MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    apply (hz.norm.add hLp.norm).mono' (hz.aestronglyMeasurable.prodMk hLp.aestronglyMeasurable)
    filter_upwards with t
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  have hgraph : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∃ a : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD, a.val = P t := by
    filter_upwards [hzs,hLs] with t hzt hLt
    have he : ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] L t :=
      hzt.1.trans hLt.symm
    exact ⟨⟨P t,he⟩,rfl⟩
  obtain ⟨Z,hZ⟩ := Filter.skolem.mp hgraph
  have hZv : (fun t => (Z t).val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] P := hZ
  have hZm : AEStronglyMeasurable Z (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    Topology.IsEmbedding.aestronglyMeasurable_comp_iff
      Topology.IsEmbedding.subtypeVal |>.mp (hP.aestronglyMeasurable.congr hZv.symm)
  refine ⟨Z,hP.congr_norm hZm (hZv.symm.fun_comp norm),?_⟩
  filter_upwards [hzs,hLs,hZv] with t hzt hLt ht
  rw [ht]
  exact ⟨hLt,hzt.2⟩

/-- Actual time regularizations are continuous in the complete mixed graph. -/
theorem _root_.PParabolic.Comparison.Internal.continuous_mixed_graph_average {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {Z : ℝ → PParabolic.Comparison.Internal.zeroTraceL2Graph p hD} (hZ : MemLp Z p.q volume)
    {h : ℝ} (hh : 0 < h) : Continuous (PParabolic.Analysis.Internal.movingTimeAverage h Z) := by
  have hloc : LocallyIntegrable Z volume := hZ.locallyIntegrable p.q_one_lt.le
  exact @PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.continuous_movingTimeAverage
    (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) inferInstance inferInstance Z hloc h hh

/-- The original two uniform L2 bounds give the genuine uniform L2 bound of their difference. -/
theorem _root_.PParabolic.Comparison.Internal.difference_uniform_slice_square_bound {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ)
    (u v : PParabolic.Space n × ℝ → ℝ)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, |u (x,t)|^2) + (∫ x in D, |v (x,t)|^2) ≤ C) :
    ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => v (x,t)-u (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, (v (x,t)-u (x,t))^2) ≤ C := by
  obtain ⟨C,hC⟩ := hL2
  refine ⟨2*C,?_⟩
  filter_upwards [hC] with t ht
  refine ⟨ht.2.1.sub ht.1,?_⟩
  have hineq : ∀ x, (v (x,t)-u (x,t))^2 ≤ 2*((u (x,t))^2+(v (x,t))^2) := by
    intro x
    nlinarith [sq_nonneg (u (x,t)+v (x,t))]
  have hi := integral_mono (ht.2.1.sub ht.1).integrable_sq
    ((ht.1.integrable_sq.add ht.2.1.integrable_sq).const_mul 2) hineq
  simp only [Pi.sub_apply,Pi.add_apply] at hi
  rw [integral_const_mul,integral_add ht.1.integrable_sq ht.2.1.integrable_sq] at hi
  simp only [sq_abs] at ht
  linarith [ht.2.2]

/-- The exact original difference data produce their actual Lp-in-time mixed graph profile. -/
private theorem difference_mixed_graph_profile {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => v (x,t)-u (x,t)) =ᵐ[volume.restrict D] w.toW1pFunction.toFun ∧
      (fun x i => (Gv (x,t)-Gu (x,t)) i) =ᵐ[volume.restrict D] w.toW1pFunction.grad)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, |u (x,t)|^2) + (∫ x in D, |v (x,t)|^2) ≤ C) :
    ∃ Z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Comparison.Internal.zeroTraceL2Graph p hD,
      MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((Z t).val.2 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => v (x,t.val)-u (x,t.val)) ∧
        ((Z t).val.1.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
          (fun x => Gv (x,t.val)-Gu (x,t.val)) :=
  PParabolic.Comparison.Internal.exists_raw_mixed_graph_profile p D hD b T _ _
    (hv.value_memLp.sub hu.value_memLp) (hv.gradient_memLp.sub hu.gradient_memLp)
    htrace (PParabolic.Comparison.Internal.difference_uniform_slice_square_bound D b T u v hL2)
end Wiener
