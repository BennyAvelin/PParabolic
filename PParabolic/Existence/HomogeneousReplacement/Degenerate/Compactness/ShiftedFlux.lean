/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.StrongWeak
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedLp
public import PParabolic.Equation.Operator.FluxLpContinuity
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Compactness
end Wiener.Replacement.Compactness


/-! Unaveraged shifted flux compactness on the original cylinder. The shift
is one arbitrary rough Lp class and is never replaced by a time average. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Replacement.Compactness
open Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- The original joint step gradient class. -/
def _root_.PParabolic.Existence.Internal.Replacement.Compactness.jointGradient (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
  (PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt hK w).toLp
    (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt hK w)

/-- The literal unaveraged shifted flux class A(a+G)-A(a). -/
def _root_.PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass (a g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
  PParabolic.Equation.Internal.pFluxLp p (a + g) - PParabolic.Equation.Internal.pFluxLp p a

theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass_ae (a g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass a g =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T]
      fun xt => PParabolic.Equation.Internal.Replacement.shiftedFlux p (a xt) (g xt) := by
  filter_upwards [Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p (a + g)) (PParabolic.Equation.Internal.pFluxLp p a),
    PParabolic.Equation.Internal.coeFn_pFluxLp p (a + g), PParabolic.Equation.Internal.coeFn_pFluxLp p a, Lp.coeFn_add a g] with xt h1 h2 h3 h4
  rw [PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass, h1, Pi.sub_apply, h2, h3, h4, Pi.add_apply]
  rfl

/-- A rough original shift and the actual step gradient give exactly the
source flux B(x,t,grad w_k), before averaging. -/
private theorem shiftedFluxClass_step_ae
    (a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n) (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hbt : b < T) {K : ℕ} (hK : 0 < K) (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass (ha.toLp a) (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt hK w) =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T]
      fun xt => PParabolic.Equation.Internal.Replacement.shiftedFlux p (a xt) (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt hK w xt) := by
  filter_upwards [PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass_ae (ha.toLp a) (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt hK w),
    ha.coeFn_toLp, (PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt hK w).coeFn_toLp]
    with xt hf ha hg
  exact hf.trans (congrArg₂ (PParabolic.Equation.Internal.Replacement.shiftedFlux p) ha hg)

/-- Exact class identity with the raw original rough shift and raw step
gradient representatives. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass_step_eq
    (a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n) (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hbt : b < T) {K : ℕ} (hK : 0 < K) (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass (ha.toLp a) (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt hK w) =
      (PParabolic.Equation.Internal.Replacement.memLp_shiftedFlux p ha (PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt hK w)).toLp
        (fun xt => PParabolic.Equation.Internal.Replacement.shiftedFlux p (a xt) (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt hK w xt)) := by
  apply Lp.ext
  exact (Wiener.Replacement.Compactness.shiftedFluxClass_step_ae a ha hbt hK w).trans (MemLp.coeFn_toLp _).symm

theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.norm_jointGradient_le (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) {A : ℝ}
    (hV : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ∑ k, ‖w k‖ ^ p.val ≤ A) :
    ‖PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt hK w‖ ≤ A ^ p.val⁻¹ := by
  rw [PParabolic.Existence.Internal.Replacement.Compactness.jointGradient, Lp.norm_toLp]
  have h := PParabolic.Equation.Internal.eLpNorm_le_of_integral_norm_rpow_le p
    (PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt hK w)
    ((PParabolic.Existence.Internal.Evolution.integral_gradientStepProductProfile_eq_sum hbt hK w).trans_le hV)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (Real.rpow_nonneg
      ((mul_nonneg (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).le
        (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (norm_nonneg _) _)).trans hV) _))

/-- The uniform flux bound is produced from rough-shift Lp and the original
V budget. No flux bound is a further input to the extractor. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.norm_shiftedFluxClass_le (a g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    {R : ℝ} (hg : ‖g‖ ≤ R) :
    ‖PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass a g‖ ≤ (‖a‖ + R) ^ (p.val - 1) + ‖a‖ ^ (p.val - 1) := by
  calc
    _ ≤ ‖PParabolic.Equation.Internal.pFluxLp p (a + g)‖ + ‖PParabolic.Equation.Internal.pFluxLp p a‖ := norm_sub_le _ _
    _ = ‖a + g‖ ^ (p.val - 1) + ‖a‖ ^ (p.val - 1) := by
      rw [show ‖PParabolic.Equation.Internal.pFluxLp p (a + g)‖ = _ from PParabolic.Existence.Internal.norm_pFlux_toLp p (a + g),
        show ‖PParabolic.Equation.Internal.pFluxLp p a‖ = _ from PParabolic.Existence.Internal.norm_pFlux_toLp p a]
    _ ≤ _ := by
      have hs : ‖a + g‖ ≤ ‖a‖ + R := (norm_add_le a g).trans (add_le_add le_rfl hg)
      have hr : ‖a + g‖ ^ (p.val - 1) ≤ (‖a‖ + R) ^ (p.val - 1) :=
        Real.rpow_le_rpow (norm_nonneg (a + g)) hs (sub_pos.mpr p.one_lt).le
      exact add_le_add hr le_rfl

/-- One fixed physical gradient map sends every original step V class to its
actual original cylinder gradient, and gives the physical gradient of a limit. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.exists_gradient_map :
    ∃ G : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →ₗᵢ[ℝ]
        Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
      (∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        G v (x, t) = (v t).gradientLp x) ∧
      ∀ (hbt : b < T) (K : ℕ) (hK : 0 < K) (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
        G (PParabolic.Existence.Internal.Replacement.Compactness.stepV hbt hK w) = PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt hK w := by
  obtain ⟨G, hG, _, _⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeGradientLinearIsometry
    (hn := hn) (p := p) (ho := ho) (hb := hb) b T
  refine ⟨G, hG, ?_⟩
  intro hbt K hK w
  apply Lp.ext
  have hprod := (Measure.measurePreserving_swap
    (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae
    (PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt hK w).coeFn_toLp
  have ht : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      G (PParabolic.Existence.Internal.Replacement.Compactness.stepV hbt hK w) (x, t) = PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt hK w (x, t) := by
    filter_upwards [hG (PParabolic.Existence.Internal.Replacement.Compactness.stepV hbt hK w),
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hK w p.q).coeFn_toLp,
      Measure.ae_ae_of_ae_prod hprod] with t ht hv hg
    change (PParabolic.Existence.Internal.Replacement.Compactness.stepV hbt hK w) t = PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w t at hv
    rw [hv] at ht
    filter_upwards [ht, hg] with x hx hgx
    exact hx.trans hgx.symm
  have hm : MeasurableSet {xt | G (PParabolic.Existence.Internal.Replacement.Compactness.stepV hbt hK w) xt = PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt hK w xt} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr ht)

end Wiener.Replacement.Compactness
