/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
public import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces
public import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation

/-! # Cell pairings for the discrete Euler scheme

The file collects the time-cell pairing identities used to assemble the
discrete Euler equations into an integrated weak identity.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
open PParabolic PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
open PParabolic.FunctionSpaces.Internal.Evolution

namespace PParabolic.Existence.Internal.Rothe

/-- Integrate a cellwise dual pairing by summing its cell averages. -/
private theorem cell_integral_dual_pairing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K) (p : PParabolic.Exponent)
    (a : Fin K → StrongDual ℝ E) (v : PParabolic.FunctionSpaces.Evolution.Time b T → E)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    (∫ t, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a t) (v t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K *
        ∑ k : Fin K, a k (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hK v k) := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let cell : Fin K → Set (PParabolic.FunctionSpaces.Evolution.Time b T) := fun k =>
    PParabolic.FunctionSpaces.Internal.Evolution.timeSlice
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)
  let idx := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK
  have hpoint : (fun t => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a t) (v t)) =
      fun t => ∑ k : Fin K, (cell k).indicator (fun τ => a k (v τ)) t := by
    funext t
    have ht : t ∈ cell (idx t) := by
      exact PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt hK t
    rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell hbt hK a (idx t) t ht]
    rw [Finset.sum_eq_single (idx t)]
    · simp [cell, ht]
    · intro k hk hki
      have hnot : t ∉ cell k := by
        intro htk
        have hidx : idx t = k :=
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hbt hK t k).2 htk
        exact hki hidx.symm
      simp [cell, hnot]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hvInt : Integrable v μ := hv.integrable p.q_one_lt.le
  have hterms : ∀ k : Fin K, Integrable ((cell k).indicator (fun τ => a k (v τ))) μ := by
    intro k
    have hp := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p
      (memLp_const (a k)) hv
    exact hp.indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)
  rw [integral_congr_ae (Eventually.of_forall fun t => congrFun hpoint t),
    integral_finsetSum Finset.univ (fun k hk => hterms k)]
  calc
    _ = ∑ k : Fin K,
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K *
          a k (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hK v k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [integral_indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)]
      change (∫ t, a k (v t) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)) = _
      have hcellInt : IntegrableOn v
          (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc)
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)) μ :=
        hvInt.integrableOn
      have hcomm := (a k).integral_comp_comm hcellInt
      rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
      rw [hcomm, PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage,
        map_smul, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).ne', one_mul]
      simp [μ, PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
    _ = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K *
        ∑ k : Fin K, a k (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hK v k) := by
      rw [Finset.mul_sum]

/-- The cellwise dual pairing is integrable for every admissible path. -/
private theorem cell_pairing_integrable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K) (p : PParabolic.Exponent)
    (a : Fin K → StrongDual ℝ E) (v : PParabolic.FunctionSpaces.Evolution.Time b T → E)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Integrable (fun t => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a t) (v t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  exact PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hK a p.dual.q) hv

/-- (manuscript, `supp:sec:discrete`): the three cell-constant spatial coefficients pair integrably
with every Bochner `L^p(V)` test, and each time pairing is unchanged when the test is replaced
cell by cell by its Bochner average. -/
theorem integral_cell_pairings_eq_sum
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (d : Fin K → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (J : Fin K → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (r : Fin K → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Integrable (fun t =>
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK d t) (v t))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable (fun t =>
      PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK J t) (v t))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable (fun t =>
      PParabolic.FunctionSpaces.DirichletSpace.reactionDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK r t) (v t))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    (∫ t, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK d t) (v t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K *
        ∑ k : Fin K, d k (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hK v k) ∧
    (∫ t, PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK J t) (v t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K *
        ∑ k : Fin K,
          PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb) (J k)
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hK v k) ∧
    (∫ t, PParabolic.FunctionSpaces.DirichletSpace.reactionDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK r t) (v t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K *
        ∑ k : Fin K,
          PParabolic.FunctionSpaces.DirichletSpace.reactionDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb) (r k)
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hK v k) := by
  have hdual : Integrable (fun t =>
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK d t) (v t))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    cell_pairing_integrable hbt hK p d v hv
  let flux : Fin K → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
    fun k => PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
      (hn := hn) (p := p) (ho := ho) (hb := hb) (J k)
  let react : Fin K → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
    fun k => PParabolic.FunctionSpaces.DirichletSpace.reactionDensityToDual
      (hn := hn) (p := p) (ho := ho) (hb := hb) (r k)
  have hflux : Integrable (fun t =>
      PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK J t) (v t))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    change Integrable (fun t => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK flux t) (v t)) _
    exact cell_pairing_integrable hbt hK p flux v hv
  have hreact : Integrable (fun t =>
      PParabolic.FunctionSpaces.DirichletSpace.reactionDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK r t) (v t))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    change Integrable (fun t => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK react t) (v t)) _
    exact cell_pairing_integrable hbt hK p react v hv
  have hdualEq := cell_integral_dual_pairing hbt hK p d v hv
  have hfluxEq := cell_integral_dual_pairing hbt hK p flux v hv
  have hreactEq := cell_integral_dual_pairing hbt hK p react v hv
  refine ⟨hdual, hflux, hreact, hdualEq, ?_, ?_⟩
  · simpa only [flux, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply] using hfluxEq
  · simpa only [react, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply] using hreactEq

variable {n : ℕ} {D : Set (Space n)} (hn : 2 ≤ n)
  (p : Exponent) (ho : IsOpen D) (hb : Bornology.IsBounded D)
local notation "V" => DirichletSpace hn p ho hb
local notation "Vstar" => StrongDual ℝ V

/-- (manuscript, `supp:sec:discrete`): sum the supplied finite Euler equations at the Bochner cell
means to obtain the exact tested identity for every `Lp V` test, with no quadrature remainder. -/
theorem integral_euler_equation_of_cell_equations
    {b T : ℝ} (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (d : Fin N → Vstar)
    (J : Fin N → Lp (HilbertVec n) p.dual.q (spatialMeasure D))
    (R : Fin N → Lp ℝ p.dual.q (spatialMeasure D))
    (heq : ∀ k v, d k v + (∫ x, inner ℝ (J k x) (v.gradientLp x) ∂spatialMeasure D) =
      ∫ x, R k x * v.scalarLp x ∂spatialMeasure D) :
    ∀ v : Lp V p.q (timeMeasure b T),
      let ds := uniformStepProfile hbt hN d
      let Js := uniformStepProfile hbt hN J
      let Rs := uniformStepProfile hbt hN R
      Integrable (fun t => ds t (v t)) (timeMeasure b T) ∧
      Integrable (fun t => ∫ x, inner ℝ (Js t x) ((v t).gradientLp x)
        ∂spatialMeasure D) (timeMeasure b T) ∧
      Integrable (fun t => ∫ x, Rs t x * (v t).scalarLp x
        ∂spatialMeasure D) (timeMeasure b T) ∧
      (∫ t, ds t (v t) ∂timeMeasure b T) +
        (∫ t, ∫ x, inner ℝ (Js t x) ((v t).gradientLp x)
          ∂spatialMeasure D ∂timeMeasure b T) =
        ∫ t, ∫ x, Rs t x * (v t).scalarLp x ∂spatialMeasure D ∂timeMeasure b T := by
  intro v
  let vf : Time b T → V := fun t => v t
  have hvf : MemLp vf p.q (timeMeasure b T) := Lp.memLp v
  obtain ⟨hdInt, hJInt, hRInt, hdEq, hJEq, hREq⟩ :=
    integral_cell_pairings_eq_sum hn p ho hb hbt hN d J R vf hvf
  have hdisc : ∀ k : Fin N,
      d k (uniformTimeAverage hbt hN vf k) +
        (∫ x, inner ℝ (J k x)
          ((uniformTimeAverage hbt hN vf k).gradientLp x) ∂spatialMeasure D) =
        ∫ x, R k x * (uniformTimeAverage hbt hN vf k).scalarLp x
          ∂spatialMeasure D := by
    intro k
    exact heq k (uniformTimeAverage hbt hN vf k)
  have hsum :
      (∑ k : Fin N, d k (uniformTimeAverage hbt hN vf k)) +
        (∑ k : Fin N, ∫ x, inner ℝ (J k x)
          ((uniformTimeAverage hbt hN vf k).gradientLp x) ∂spatialMeasure D) =
      ∑ k : Fin N, ∫ x, R k x * (uniformTimeAverage hbt hN vf k).scalarLp x
        ∂spatialMeasure D := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    exact hdisc k
  have hsumScaled :
      uniformStep b T N * (∑ k : Fin N, d k (uniformTimeAverage hbt hN vf k)) +
        uniformStep b T N * (∑ k : Fin N, ∫ x, inner ℝ (J k x)
          ((uniformTimeAverage hbt hN vf k).gradientLp x) ∂spatialMeasure D) =
      uniformStep b T N * (∑ k : Fin N, ∫ x, R k x *
        (uniformTimeAverage hbt hN vf k).scalarLp x ∂spatialMeasure D) := by
    calc
      _ = uniformStep b T N *
          ((∑ k : Fin N, d k (uniformTimeAverage hbt hN vf k)) +
            ∑ k : Fin N, ∫ x, inner ℝ (J k x)
              ((uniformTimeAverage hbt hN vf k).gradientLp x) ∂spatialMeasure D) := by
        rw [← mul_add]
      _ = _ := by rw [hsum]
  have hJEq' :
      (∫ t, ∫ x, inner ℝ ((uniformStepProfile hbt hN J t) x)
        ((vf t).gradientLp x) ∂spatialMeasure D ∂timeMeasure b T) =
      uniformStep b T N * (∑ k : Fin N, ∫ x, inner ℝ (J k x)
        ((uniformTimeAverage hbt hN vf k).gradientLp x) ∂spatialMeasure D) := by
    simpa only [DirichletSpace.fluxDensityToDual_apply] using hJEq
  have hREq' :
      (∫ t, ∫ x, (uniformStepProfile hbt hN R t) x *
        (vf t).scalarLp x ∂spatialMeasure D ∂timeMeasure b T) =
      uniformStep b T N * (∑ k : Fin N, ∫ x, R k x *
        (uniformTimeAverage hbt hN vf k).scalarLp x ∂spatialMeasure D) := by
    simpa only [DirichletSpace.reactionDensityToDual_apply] using hREq
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hdInt
  · simpa only [DirichletSpace.fluxDensityToDual_apply] using hJInt
  · simpa only [DirichletSpace.reactionDensityToDual_apply] using hRInt
  · calc
      _ = uniformStep b T N *
            (∑ k : Fin N, d k (uniformTimeAverage hbt hN vf k)) +
          uniformStep b T N * (∑ k : Fin N, ∫ x, inner ℝ (J k x)
            ((uniformTimeAverage hbt hN vf k).gradientLp x) ∂spatialMeasure D) := by
        rw [hdEq, hJEq']
      _ = uniformStep b T N *
          (∑ k : Fin N, ∫ x, R k x * (uniformTimeAverage hbt hN vf k).scalarLp x
            ∂spatialMeasure D) := hsumScaled
      _ = _ := hREq'.symm

end PParabolic.Existence.Internal.Rothe
