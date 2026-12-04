/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Basic.Integrability
public import PParabolic.Equation.Weak.Basic.Restriction
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
public import PParabolic.Equation.Operator.FluxLpContinuity
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener
open LocalEnergy.Weak

/-- Compact test support, not a spatial size assumption, identifies the two raw mixed integrals. -/
theorem _root_.PParabolic.Comparison.Internal.integral_raw_mixed_pairing {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (b T : ℝ) (q : PParabolic.Space n × ℝ → ℝ)
    (f : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (Phi : PParabolic.Space n × ℝ → ℝ)
    (hq : MemLp q 2 ((volume.restrict D).prod (volume : Measure ℝ)))
    (hf : MemLp f p.dual.q ((volume.restrict D).prod (volume : Measure ℝ)))
    (hp : ContDiff ℝ (⊤ : ℕ∞) Phi) (hc : HasCompactSupport Phi)
    (hs : tsupport Phi ⊆ PParabolic.spaceTimeCylinder D b T) :
    (∫ t, (∫ x in D, q (x,t.val)*Phi (x,t.val))+
      (∫ x in D, inner ℝ (f (x,t.val)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Phi (x,t.val)))
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ y, q y*Phi y+inner ℝ (f y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Phi y)
        ∂(volume.restrict D).prod (volume : Measure ℝ) := by
  let mu := (volume.restrict D).prod (volume : Measure ℝ)
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hPhi : MemLp Phi 2 mu := hp.continuous.memLp_of_hasCompactSupport hc
  have hv : Integrable (fun y => q y*Phi y) mu :=
    memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hq
      hPhi)
  have hg : Integrable (fun y => inner ℝ (f y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Phi y)) mu :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hf
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hp hc p.q mu))
  have hle : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T ≤ mu := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hvs : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      q (y.1,y.2.val)*Phi (y.1,y.2.val)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr (hv.mono_measure hle)))
  have hgs : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      inner ℝ (f (y.1,y.2.val)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Phi (y.1,y.2.val)))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr (hg.mono_measure hle)))
  calc
    _ = ∫ t, (∫ x in D, q (x,t.val)*Phi (x,t.val)+
        inner ℝ (f (x,t.val)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Phi (x,t.val))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      apply integral_congr_ae
      filter_upwards [hvs.prod_left_ae,hgs.prod_left_ae] with t hvt hgt
      exact (integral_add hvt hgt).symm
    _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        q (y.1,y.2.val)*Phi (y.1,y.2.val)+
          inner ℝ (f (y.1,y.2.val)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Phi (y.1,y.2.val))
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := (integral_prod_symm _ (hvs.add hgs)).symm
    _ = ∫ y, q y*Phi y+inner ℝ (f y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Phi y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T (fun y => q y*Phi y+inner ℝ (f y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Phi y))
    _ = _ := by
      have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = mu.restrict (univ ×ˢ Ioo b T) := by
        simpa only [mu,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.restrict_univ] using
          (Measure.prod_restrict (μ := volume.restrict D) (ν := (volume : Measure ℝ)) univ (Ioo b T))
      rw [hm]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hnot : y ∉ tsupport Phi := fun hm => hy ⟨mem_univ _,(hs hm).2⟩
      have hd := fderiv_of_notMem_tsupport ℝ hnot
      have hgrad : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Phi y = 0 := by
        apply PiLp.ext
        intro i
        simp only [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,hd,zero_apply,PParabolic.HilbertVec.ofVec,PiLp.toLp_apply,PiLp.zero_apply]
      rw [image_eq_zero_of_notMem_tsupport hnot,hgrad,mul_zero,inner_zero_right,add_zero]
end Wiener
