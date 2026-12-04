/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Renormalized.NonlinearTest
import PParabolic.Equation.Weak.Testing.Range
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Renormalized
end Wiener.LocalEnergy.Weak.Renormalized


/-! Raw representatives of forward averaged source states and their physical
spatial gradients. Time extension changes no spatial derivative. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.Renormalized
open AveragedResidual

def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue {n : ℕ} (h a c : ℝ) (V : PParabolic.Space n × ℝ → ℝ)
    (y : PParabolic.Space n × ℝ) : ℝ :=
  PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V (y.1,t)) y.2

def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient {n : ℕ} (h a c : ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n := PParabolic.HilbertVec.ofVec fun i =>
  PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun z => G z i) (y.1,t)) y.2

/-- The actual scalar spatial pairing commutes with the forward time mean,
with all Fubini hypotheses obtained from original product integrability. -/
private theorem integral_spatial_average_mul {n : ℕ} {D : Set (PParabolic.Space n)}
    {v : PParabolic.Space n × ℝ → ℝ}
    (hv : Integrable v ((volume.restrict D).prod volume))
    (q : PParabolic.Space n → ℝ) (hq : Continuous q) (hcq : HasCompactSupport q)
    (h t : ℝ) :
    (∫ x in D, PParabolic.Analysis.Internal.movingTimeAverage h (fun s => v (x,s)) t * q x) =
      h⁻¹ * ∫ r in Ioc 0 h, ∫ x in D, v (x,t+r) * q x := by
  let μ := volume.restrict D
  let ν := volume.restrict (Ioc 0 h)
  have hi : Integrable (fun y : PParabolic.Space n × ℝ => v (y.1,t+y.2)) (μ.prod ν) := by
    have hs := (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving μ t).integrable_comp_of_integrable hv
    have hs' : Integrable (fun y : PParabolic.Space n × ℝ => v (y.1,t+y.2)) (μ.prod volume) := by
      simpa only [Function.comp_def, add_comm t] using hs
    exact hs'.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hqt : MemLp (fun y : PParabolic.Space n × ℝ => q y.1) ∞ (μ.prod ν) :=
    (hq.memLp_of_hasCompactSupport hcq : MemLp q ∞ μ).comp_fst ν
  have hpair : Integrable (fun y : PParabolic.Space n × ℝ => v (y.1,t+y.2) * q y.1)
      (μ.prod ν) := by
    have hp := hi.smul_of_top_right hqt
    change Integrable (fun y : PParabolic.Space n × ℝ => q y.1 * v (y.1,t+y.2)) (μ.prod ν) at hp
    simpa only [mul_comm] using hp
  have heq (x : PParabolic.Space n) :
      PParabolic.Analysis.Internal.movingTimeAverage h (fun s => v (x,s)) t * q x =
        h⁻¹ * ∫ r in Ioc 0 h, v (x,t+r) * q x := by
    rw [PParabolic.Analysis.Internal.movingTimeAverage, smul_eq_mul, integral_mul_const]
    ring
  simp_rw [heq]
  rw [integral_const_mul]
  congr 1
  exact integral_integral_swap hpair

/-- Temporal zero extension preserves the actual spatial distribution
gradient on the same single full-measure time set. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.sourceExtension_weakGradient {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c V G) :
    ∀ᵐ t ∂volume, PParabolic.FunctionSpaces.HasWeakGradientOn D
      (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V (x,t))
      (fun x i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun z => G z i) (x,t)) := by
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hE.weakGradient] with t ht
  by_cases htime : t ∈ Ioo a c
  · have hmem (x : PParabolic.Space n) : (x,t) ∈ univ ×ˢ Ioo a c := ⟨mem_univ x, htime⟩
    simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, indicator_of_mem (hmem _)] using ht htime
  · intro i φ _ _ _
    have hmem (x : PParabolic.Space n) : (x,t) ∉ univ ×ˢ Ioo a c := fun hx => htime hx.2
    simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, indicator_of_notMem (hmem _), zero_mul,
      integral_zero, neg_zero]

/-- The raw actual averages possess the true averaged physical spatial
gradient. This assertion is proved at every time before any nonlinear test. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_weakGradient {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hb : Bornology.IsBounded D) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c V G) (h t : ℝ) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a c V (x,t))
      (fun x i => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a c G (x,t) i) := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a c))))
  have hvi : Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V) ((volume.restrict D).prod volume) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V
      (memLp_one_iff_integrable.mpr (hE.value_memLp.integrable p.q_one_lt.le)))
  have hgi (i : Fin n) : Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => G y i))
      ((volume.restrict D).prod volume) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _
      (memLp_one_iff_integrable.mpr
        ((hE.gradient_memLp.eval_piLp i).integrable p.q_one_lt.le)))
  have hwt := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.sourceExtension_weakGradient hE
  have hshift := (measurePreserving_add_left volume t).quasiMeasurePreserving.ae hwt
  intro i φ hφ hcφ hsφ
  have hdφ : Continuous (fun x => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdcφ : HasCompactSupport (fun x => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    hcφ.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)
  change (∫ x in D, PParabolic.Analysis.Internal.movingTimeAverage h
    (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V (x,s)) t * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
    -(∫ x in D, PParabolic.Analysis.Internal.movingTimeAverage h
      (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => G y i) (x,s)) t * φ x)
  rw [Wiener.LocalEnergy.Weak.Renormalized.integral_spatial_average_mul hvi _ hdφ hdcφ,
    Wiener.LocalEnergy.Weak.Renormalized.integral_spatial_average_mul (hgi i) φ hφ.continuous hcφ,
    ← mul_neg, ← integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hshift] with r hr
  exact hr i φ hφ hcφ hsφ

/-- The original full raw source energy internally produces actual averaged
raw energy on any finite time slab. It uses no original temporal derivative. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c h : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hb : Bornology.IsBounded D) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c V G)
    (hh : 0 < h) (d e : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D d e (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a c V) (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a c G) := by
  have hv := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict D) p
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hE.value_memLp) hh
  have hg : MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a c G) p.q ((volume.restrict D).prod volume) := by
    apply MemLp.of_eval_piLp
    intro i
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict D) p
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hE.gradient_memLp.eval_piLp i)) hh
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D d e ≤ (volume.restrict D).prod volume :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  exact ⟨hv.mono_measure hμ, hg.mono_measure hμ,
    Eventually.of_forall (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_weakGradient hb hE h t)⟩

end Wiener.LocalEnergy.Weak.Renormalized
