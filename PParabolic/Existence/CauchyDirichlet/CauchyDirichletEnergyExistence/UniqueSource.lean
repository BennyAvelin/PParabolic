/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EnergyPaths
import PParabolic.Equation.Operator.Euler.FluxCalculus
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
open MeasureTheory Filter Wiener Wiener.Evolution
open scoped Topology ENNReal
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
private def dd12EulerGraphGradient {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} (v : PParabolic.MixedGraph p hD) (x : PParabolic.Space n) : PParabolic.HilbertVec n :=
  v.val.fst.val.snd x

private theorem dd12_monotone_of_shifted_integral {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (g : PParabolic.Space n → PParabolic.HilbertVec n) (hg : MemLp g p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (B : PParabolic.MixedGraph p hD → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hformula : ∀ v z, B v z = ∫ x, inner ℝ
      (PParabolic.Equation.pFlux p (g x + dd12EulerGraphGradient v x) - PParabolic.Equation.pFlux p (g x))
      (dd12EulerGraphGradient z x) ∂PParabolic.FunctionSpaces.spatialMeasure D) :
    ∀ v w, 0 ≤ (B v - B w) (v - w) := by
  intro v w
  let h : PParabolic.Space n → PParabolic.HilbertVec n := dd12EulerGraphGradient (v - w)
  have htest : MemLp h p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    Lp.memLp ((v - w).val.fst.val.snd)
  have hv : MemLp (fun x => g x + dd12EulerGraphGradient v x) p.q
      (PParabolic.FunctionSpaces.spatialMeasure D) := hg.add (Lp.memLp v.val.fst.val.snd)
  have hw : MemLp (fun x => g x + dd12EulerGraphGradient w x) p.q
      (PParabolic.FunctionSpaces.spatialMeasure D) := hg.add (Lp.memLp w.val.fst.val.snd)
  have h0 : Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (g x)) (h x))
      (PParabolic.FunctionSpaces.spatialMeasure D) := PParabolic.Equation.Internal.integrable_pFlux_inner p hg htest
  have hvint : Integrable (fun x => inner ℝ
      (PParabolic.Equation.pFlux p (g x + dd12EulerGraphGradient v x) - PParabolic.Equation.pFlux p (g x)) (h x))
      (PParabolic.FunctionSpaces.spatialMeasure D) := by
    convert (PParabolic.Equation.Internal.integrable_pFlux_inner p hv htest).sub h0 using 1
    ext x
    simp only [inner_sub_left, Pi.sub_apply]
  have hwint : Integrable (fun x => inner ℝ
      (PParabolic.Equation.pFlux p (g x + dd12EulerGraphGradient w x) - PParabolic.Equation.pFlux p (g x)) (h x))
      (PParabolic.FunctionSpaces.spatialMeasure D) := by
    convert (PParabolic.Equation.Internal.integrable_pFlux_inner p hw htest).sub h0 using 1
    ext x
    simp only [inner_sub_left, Pi.sub_apply]
  have hgrad : h =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => dd12EulerGraphGradient v x - dd12EulerGraphGradient w x) := by
    change ((v.val.fst.val.snd : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) -
      w.val.fst.val.snd : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) =ᵐ[_] _
    exact Lp.coeFn_sub _ _
  rw [sub_apply, hformula v (v - w), hformula w (v - w)]
  change 0 ≤ (∫ x, inner ℝ
      (PParabolic.Equation.pFlux p (g x + dd12EulerGraphGradient v x) - PParabolic.Equation.pFlux p (g x)) (h x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) - ∫ x, inner ℝ
      (PParabolic.Equation.pFlux p (g x + dd12EulerGraphGradient w x) - PParabolic.Equation.pFlux p (g x)) (h x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D
  rw [← integral_sub hvint hwint]
  apply integral_nonneg_of_ae
  filter_upwards [hgrad] with x hx
  rw [← inner_sub_left, hx]
  have hf : PParabolic.Equation.pFlux p (g x + dd12EulerGraphGradient v x) - PParabolic.Equation.pFlux p (g x) -
      (PParabolic.Equation.pFlux p (g x + dd12EulerGraphGradient w x) - PParabolic.Equation.pFlux p (g x)) =
      PParabolic.Equation.pFlux p (g x + dd12EulerGraphGradient v x) -
        PParabolic.Equation.pFlux p (g x + dd12EulerGraphGradient w x) := by abel
  have hz : dd12EulerGraphGradient v x - dd12EulerGraphGradient w x =
      (g x + dd12EulerGraphGradient v x) - (g x + dd12EulerGraphGradient w x) := by abel
  rw [hf, hz]
  exact PParabolic.Equation.Internal.pFlux_monotone p _ _


theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_shifted_monotone_source {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
    ∀ v w : PParabolic.MixedGraph p hD,
      0 ≤ (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t w) (v - w) := by
  apply Wiener.Resolutivity.Dirichlet.dd12_monotone_of_shifted_integral p hD (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t)
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftGradient hn p hD hDb F t)
  intro v z
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator_apply hn p hD hDb F t v z

local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniqGraphAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniqGraphSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniqDualAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniqDualSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ)
    inferInstance ℝ inferInstance inferInstance inferInstance
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniqExponentFact (p : PParabolic.Exponent) : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_forcing_integrable {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  obtain ⟨c,C,hc,hC,hs⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_operator_data.{0} hn p
  have ht := hs D hD hDb a b F
  exact ht.2.2.2.1.integrable p.dual.q_one_lt.le

end Wiener.Resolutivity.Dirichlet
end
