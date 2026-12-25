/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Existence.CauchyDirichlet.GraphSpacePoincareAndShiftedFlux
import PParabolic.FunctionSpaces.ParabolicSobolev.FluxDual
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.StrongApproximation
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Analysis.Monotone.Nemytskii.AEAdapter
import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedDualProfileSource
public import PParabolic.Equation.Operator.FluxLpContinuity
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.CellAverages
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


/-! Shifted Nemytskii continuity and Bochner cell averages for the lifted
Dirichlet evolution. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

local instance _root_.PParabolic.Existence.Internal.rn147FiniteIntervalMeasure (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := by
  rw [MeasureTheory.isFiniteMeasure_restrict, Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

noncomputable section

namespace Wiener.Resolutivity.Dirichlet

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.rn147SourceGraphNormedAddCommGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.rn147SourceGraphNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.rn147GraphDualNormedAddCommGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.rn147GraphDualNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance


/-- The equally spaced source time nodes on the `j+1` cell partition. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes (a b : ℝ) (j : ℕ) (k : Fin (j + 2)) : ℝ :=
  a + ((b - a) / (j + 1 : ℝ)) * (k.val : ℝ)

/-- Strong Bochner convergence and the contraction bound for source uniform
cell averages, for every finite exponent at least one. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_uniform_cell_average_contraction_and_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q : ℝ≥0∞} (a b : ℝ) (hab : a < b) (hq : 1 ≤ q) (hqfin : q ≠ ∞)
    (f : ℝ → E) (hf : MemLp f q (volume.restrict (Set.Ioc a b))) :
    (∀ j : ℕ,
      MemLp (PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (j + 1)
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j) f) q (volume.restrict (Set.Ioc a b)) ∧
      eLpNorm (PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (j + 1)
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j) f) q (volume.restrict (Set.Ioc a b)) ≤
        eLpNorm f q (volume.restrict (Set.Ioc a b))) ∧
    Tendsto (fun j : ℕ => eLpNorm
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (j + 1)
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j) f t - f t)
      q (volume.restrict (Set.Ioc a b))) atTop (𝓝 0) := by
  have hN : ∀ j : ℕ, 0 < j + 1 := fun j => Nat.succ_pos j
  have hnodes : ∀ j : ℕ, StrictMono (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j) := by
    intro j i k hik
    have hik' : (i.val : ℝ) < (k.val : ℝ) := by exact_mod_cast hik
    have hstep : 0 < (b - a) / (j + 1 : ℝ) :=
      div_pos (sub_pos.mpr hab) (by positivity)
    change a + ((b - a) / (j + 1 : ℝ)) * (i.val : ℝ) <
      a + ((b - a) / (j + 1 : ℝ)) * (k.val : ℝ)
    have hmul := mul_lt_mul_of_pos_left hik' hstep
    linarith
  have hfirst : ∀ j : ℕ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j 0 = a := by
    intro j
    simp [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes]
  have hlast : ∀ j : ℕ,
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j (Fin.last (j + 1)) = b := by
    intro j
    have hjcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by norm_cast
    change a + ((b - a) / (j + 1 : ℝ)) *
      ((Fin.last (j + 1)).val : ℝ) = b
    rw [show (Fin.last (j + 1)).val = j + 1 by rfl, hjcast]
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hj]
    ring
  have hstep : Tendsto (fun j : ℕ => (b - a) * ((j : ℝ) + 1)⁻¹)
      atTop (𝓝 0) := by
    have hnat' : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hnat : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop := by
      simpa only [Nat.cast_add, Nat.cast_one] using hnat'
    have hinv := tendsto_inv_atTop_zero.comp hnat
    simpa only [Function.comp_apply, mul_zero] using hinv.const_mul (b - a)
  have hmesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
      ∀ k : Fin (j + 1),
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.succ -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.castSucc < ε := by
    intro ε hε
    filter_upwards [hstep.eventually (Iio_mem_nhds hε)] with j hj
    intro k
    have hgap : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.succ -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.castSucc = (b - a) / (j + 1 : ℝ) := by
      simp [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes]
      ring
    rw [hgap]
    simpa only [div_eq_mul_inv] using hj
  exact PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile_contraction_and_tendsto
    atTop a b hab q hq hqfin f hf (fun j : ℕ => j + 1) hN
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b) hnodes hfirst hlast hmesh

/-- The source equal-cell time average of an integrable profile. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (a b : ℝ) (j : ℕ) (f : ℝ → E) : ℝ → E :=
  PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (j + 1) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j) f

/-- The source uniform cell average on the source graph dual. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ} (j : ℕ)
    (f : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) :
    ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
  @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.rn147GraphDualNormedAddCommGroup p hD)
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.rn147GraphDualNormedSpace p hD)
    (inferInstance : CompleteSpace (StrongDual ℝ (PParabolic.MixedGraph p hD)))
    a b j f

private theorem dd12CellAverageProfile_contract_and_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (hab : a < b) (r : ℝ≥0∞) [Fact (1 ≤ r)] (hrfin : r ≠ ∞)
    (f : ℝ → E) (hf : MemLp f r (volume.restrict (Set.Ioc a b))) :
    (∀ j : ℕ,
      MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile a b j f) r
        (volume.restrict (Set.Ioc a b)) ∧
      eLpNorm (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile a b j f) r
        (volume.restrict (Set.Ioc a b)) ≤ eLpNorm f r (volume.restrict (Set.Ioc a b))) ∧
    Tendsto (fun j : ℕ => eLpNorm
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile a b j f t - f t)
      r (volume.restrict (Set.Ioc a b))) atTop (𝓝 0) := by
  simpa only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile] using
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_uniform_cell_average_contraction_and_tendsto a b hab Fact.out hrfin f hf

/-- The source uniform cell average as an element of the Bochner `Lp` space. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a b : ℝ) (hab : a < b) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (hrfin : r ≠ ∞) (j : ℕ) (f : Lp E r (volume.restrict (Set.Ioc a b))) :
    Lp E r (volume.restrict (Set.Ioc a b)) :=
  let hf := Lp.memLp f
  let h := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_uniform_cell_average_contraction_and_tendsto (q := r) a b hab Fact.out hrfin
    (fun t => f t) hf).1 j |>.1
  have hmem : MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile a b j (fun t => f t))
      r (volume.restrict (Set.Ioc a b)) := by
    simpa only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile] using h
  hmem.toLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile a b j (fun t => f t))

private theorem rn147_intervalAverageProfile_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (hab : a < b) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (j : ℕ) {f g : ℝ → E}
    (hf : MemLp f r (volume.restrict (Set.Ioc a b)))
    (hg : MemLp g r (volume.restrict (Set.Ioc a b))) :
    PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (j + 1) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j)
        (fun t => f t - g t) =
      fun t => PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (j + 1) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j) f t -
        PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (j + 1) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j) g t := by
  have hfint : Integrable f (volume.restrict (Set.Ioc a b)) := hf.integrable Fact.out
  have hgint : Integrable g (volume.restrict (Set.Ioc a b)) := hg.integrable Fact.out
  have hmono : StrictMono (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j) := by
    intro i k hik
    have hcast : (i.val : ℝ) < (k.val : ℝ) := by exact_mod_cast hik
    have hstep : 0 < (b - a) / (j + 1 : ℝ) := div_pos (sub_pos.mpr hab) (by positivity)
    dsimp [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes]
    simpa only [add_comm] using add_lt_add_left (mul_lt_mul_of_pos_left hcast hstep) a
  have hfirst : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j 0 = a := by simp [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes]
  have hlast : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j (Fin.last (j + 1)) = b := by
    have hjcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by norm_cast
    change a + ((b - a) / (j + 1 : ℝ)) *
      ((Fin.last (j + 1)).val : ℝ) = b
    rw [show (Fin.last (j + 1)).val = j + 1 by rfl, hjcast]
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hj]
    ring
  have hnode (k : Fin (j + 2)) : a ≤ PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k ∧
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k ≤ b := by
    constructor
    · calc
        a = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j 0 := hfirst.symm
        _ ≤ PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k := hmono.monotone (Fin.zero_le k)
    · calc
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k ≤ PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j (Fin.last (j + 1)) :=
          hmono.monotone (Fin.le_last k)
        _ = b := hlast
  have hcell_subset (k : Fin (j + 1)) :
      Set.Ioc (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.castSucc)
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.succ) ⊆ Set.Ioc a b := by
    intro t ht
    exact ⟨lt_of_le_of_lt (hnode k.castSucc).1 ht.1,
      ht.2.trans (hnode k.succ).2⟩
  funext t
  unfold PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  let S := Set.Ioc (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.castSucc)
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.succ)
  have hfi : Integrable f (volume.restrict S) :=
    hfint.mono_measure (Measure.restrict_mono (hcell_subset k) le_rfl)
  have hgi : Integrable g (volume.restrict S) :=
    hgint.mono_measure (Measure.restrict_mono (hcell_subset k) le_rfl)
  have hsub : (∫ t in Set.Ioc (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.castSucc)
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.succ), (f t - g t)) =
      (∫ t in Set.Ioc (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.castSucc)
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.succ), f t) -
      ∫ t in Set.Ioc (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.castSucc)
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.succ), g t :=
    integral_sub hfi hgi
  by_cases ht : t ∈ S
  · have ht' : t ∈ Set.Ioc (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.castSucc)
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.succ) := ht
    simp only [if_pos ht']
    rw [hsub, smul_sub]
  · have ht' : t ∉ Set.Ioc (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.castSucc)
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.succ) := ht
    simp only [if_neg ht']
    simp

private theorem rn147_uniform_intervalAverageProfile_congr_ae
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (hab : a < b) (j : ℕ) {f h : ℝ → E}
    (hfh : f =ᵐ[volume.restrict (Set.Ioc a b)] h) :
    PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (j + 1) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j) f =
      PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (j + 1) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j) h := by
  have hmono : StrictMono (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j) := by
    intro i k hik
    have hcast : (i.val : ℝ) < (k.val : ℝ) := by exact_mod_cast hik
    have hstep : 0 < (b - a) / (j + 1 : ℝ) := div_pos (sub_pos.mpr hab) (by positivity)
    dsimp [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes]
    simpa only [add_comm] using add_lt_add_left (mul_lt_mul_of_pos_left hcast hstep) a
  have hfirst : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j 0 = a := by simp [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes]
  have hlast : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j (Fin.last (j + 1)) = b := by
    have hjcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by norm_cast
    change a + ((b - a) / (j + 1 : ℝ)) *
      ((Fin.last (j + 1)).val : ℝ) = b
    rw [show (Fin.last (j + 1)).val = j + 1 by rfl, hjcast]
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hj]
    ring
  have hnode (k : Fin (j + 2)) : a ≤ PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k ∧
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k ≤ b := by
    constructor
    · calc
        a = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j 0 := hfirst.symm
        _ ≤ PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k := hmono.monotone (Fin.zero_le k)
    · calc
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k ≤ PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j (Fin.last (j + 1)) :=
          hmono.monotone (Fin.le_last k)
        _ = b := hlast
  have hcell_subset (k : Fin (j + 1)) :
      Set.Ioc (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.castSucc)
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.succ) ⊆ Set.Ioc a b := by
    intro t ht
    exact ⟨lt_of_le_of_lt (hnode k.castSucc).1 ht.1,
      ht.2.trans (hnode k.succ).2⟩
  funext t
  classical
  unfold PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile
  apply Finset.sum_congr rfl
  intro k hk
  let S := Set.Ioc (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.castSucc)
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j k.succ)
  by_cases ht : t ∈ S
  · dsimp [S] at ht
    simp only [if_pos ht]
    congr 1
    apply integral_congr_ae
    exact hfh.filter_mono (ae_mono (Measure.restrict_mono (hcell_subset k) le_rfl))
  · dsimp [S] at ht
    simp only [if_neg ht]

private theorem dd12CellAverage_contract_and_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (hab : a < b) (r : ℝ≥0∞) [Fact (1 ≤ r)] (hrfin : r ≠ ∞)
    (f : Lp E r (volume.restrict (Set.Ioc a b))) :
    (∀ j, ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j f‖ ≤ ‖f‖) ∧
      Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j f) atTop (𝓝 f) := by
  have havg := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_uniform_cell_average_contraction_and_tendsto (q := r) a b hab Fact.out hrfin
    (fun t => f t) (Lp.memLp f)
  have hcontract (j : ℕ) :
      ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j f‖ ≤ ‖f‖ := by
    have hnormavg : ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j f‖ =
        (eLpNorm (PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (j + 1)
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j) (fun t => f t)) r
          (volume.restrict (Set.Ioc a b))).toReal := by
      rw [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage, Lp.norm_toLp, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile]
    rw [hnormavg, Lp.norm_def]
    have hmem := havg.1 j |>.1
    have hraw := havg.1 j |>.2
    have htopf : eLpNorm (fun t => f t) r (volume.restrict (Set.Ioc a b)) ≠ ⊤ :=
      (Lp.memLp f).eLpNorm_ne_top
    exact ENNReal.toReal_mono htopf hraw
  have hconv : Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j f)
      atTop (𝓝 f) := by
    simpa only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile, Lp.toLp_coeFn] using
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun j t => PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (j + 1)
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j) (fun t => f t) t)
      (fun j => (havg.1 j).1) (fun t => f t) (Lp.memLp f)).2
      havg.2
  exact ⟨hcontract, hconv⟩

private theorem rn147_pFluxLp_sub_singular_local {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (u v : Lp (PParabolic.HilbertVec n) p.q μ) :
    ‖PParabolic.Equation.Internal.pFluxLp p u - PParabolic.Equation.Internal.pFluxLp p v‖ ≤
      (2 : ℝ) ^ (2 - p.val) * ‖u - v‖ ^ (p.val - 1) := by
  let E : Lp (PParabolic.HilbertVec n) p.dual.q μ := PParabolic.Equation.Internal.pFluxLp p u - PParabolic.Equation.Internal.pFluxLp p v
  let d : Lp (PParabolic.HilbertVec n) p.q μ := u - v
  let g : α → ℝ := fun x => ‖d x‖ ^ (p.val - 1)
  have hpoint : ∀ᵐ x ∂μ,
      ‖E x‖ ≤ (2 : ℝ) ^ (2 - p.val) * ‖g x‖ := by
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p u, PParabolic.Equation.Internal.coeFn_pFluxLp p v,
      Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p u) (PParabolic.Equation.Internal.pFluxLp p v),
      Lp.coeFn_sub u v] with x hu hv hEsub hd
    have h' := PParabolic.Equation.Internal.singular_flux_holder p hp (n := n) hn
      (0 : NNReal) (u x) (v x)
    have h : ‖PParabolic.Equation.pFlux p (u x) - PParabolic.Equation.pFlux p (v x)‖ ≤
        (2 : ℝ) ^ (2 - p.val) * ‖u x - v x‖ ^ (p.val - 1) := by
      simpa only [PParabolic.Equation.Internal.regularizedFlux_zero_parameter] using h'
    have hE : E x = PParabolic.Equation.pFlux p (u x) - PParabolic.Equation.pFlux p (v x) := by
      dsimp [E]
      calc
        _ = (PParabolic.Equation.Internal.pFluxLp p u) x - (PParabolic.Equation.Internal.pFluxLp p v) x := hEsub
        _ = _ := by rw [hu, hv]
    have hd' : d x = u x - v x := by
      simpa only [Pi.sub_apply] using hd
    have hg : ‖g x‖ = ‖d x‖ ^ (p.val - 1) := by
      dsimp [g]
      exact Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    calc
      ‖E x‖ = ‖PParabolic.Equation.pFlux p (u x) - PParabolic.Equation.pFlux p (v x)‖ := congrArg norm hE
      _ ≤ (2 : ℝ) ^ (2 - p.val) * ‖u x - v x‖ ^ (p.val - 1) := h
      _ = (2 : ℝ) ^ (2 - p.val) * ‖d x‖ ^ (p.val - 1) := by rw [← hd']
      _ = (2 : ℝ) ^ (2 - p.val) * ‖g x‖ := by rw [hg]
  have hsmall := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (f := fun x => E x) (g := g) (c := (2 : ℝ) ^ (2 - p.val)) (Lp.memLp E).aestronglyMeasurable hpoint p.dual.q
  have hqpos : 0 < p.val - 1 := sub_pos.mpr p.one_lt
  have hexp : p.dual.q * ENNReal.ofReal (p.val - 1) = p.q := by
    rw [PParabolic.Exponent.dual_q, PParabolic.Exponent.q,
      ← ENNReal.ofReal_mul (le_of_lt (lt_trans zero_lt_one p.one_lt_conjugate))]
    congr 1
    dsimp [PParabolic.Exponent.conjugate]
    field_simp [ne_of_gt hqpos]
  have hpow := eLpNorm_norm_rpow (p := p.dual.q) (μ := μ) d (Lp.memLp d).aestronglyMeasurable hqpos
  rw [hexp] at hpow
  have hsmall' : (eLpNorm g p.dual.q μ).toReal ≤ ‖d‖ ^ (p.val - 1) := by
    rw [hpow, ← ENNReal.toReal_rpow, Lp.norm_def]
  have hEtop : eLpNorm E p.dual.q μ ≠ ⊤ := (Lp.memLp E).eLpNorm_ne_top
  have hgtop : eLpNorm g p.dual.q μ ≠ ⊤ := by
    rw [hpow]
    exact ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr p.one_lt.le)
      ((Lp.memLp d).eLpNorm_ne_top)
  have hsmalltop : ENNReal.ofReal ((eLpNorm E p.dual.q μ).toReal) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 - p.val)) * eLpNorm g p.dual.q μ := by
    rw [ENNReal.ofReal_toReal hEtop]
    exact hsmall
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgtop) hsmalltop
  have hc : 0 ≤ (2 : ℝ) ^ (2 - p.val) := Real.rpow_nonneg (by norm_num) _
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hreal
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at hreal
  rw [← Lp.norm_def E] at hreal
  calc
    ‖E‖ ≤ (2 : ℝ) ^ (2 - p.val) * (eLpNorm g p.dual.q μ).toReal := hreal
    _ ≤ (2 : ℝ) ^ (2 - p.val) * ‖d‖ ^ (p.val - 1) :=
      mul_le_mul_of_nonneg_left hsmall' hc

private theorem rn147_continuous_pFluxLp_singular {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) (hp : p.val ≤ 2) :
    Continuous (PParabolic.Equation.Internal.pFluxLp (μ := μ) (n := n) p) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hdist : Tendsto (fun v : Lp (PParabolic.HilbertVec n) p.q μ => ‖v-u‖)
      (𝓝 u) (𝓝 0) := by
    have hsub : Tendsto (fun v : Lp (PParabolic.HilbertVec n) p.q μ => v-u)
        (𝓝 u) (𝓝 0) := by
      simpa using (tendsto_id : Tendsto id (𝓝 u) (𝓝 u)).sub_const u
    simpa only [norm_zero] using hsub.norm
  have hpw : Tendsto
      (fun v : Lp (PParabolic.HilbertVec n) p.q μ => (2 : ℝ) ^ (2-p.val) * ‖v-u‖ ^ (p.val-1))
      (𝓝 u) (𝓝 0) := by
    have hpow := hdist.rpow_const (Or.inr (sub_pos.mpr p.one_lt).le)
    simpa only [Real.zero_rpow (sub_pos.mpr p.one_lt).ne', mul_zero] using
      hpow.const_mul ((2 : ℝ) ^ (2-p.val))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpw
    (fun _ => norm_nonneg _)
  intro v
  exact rn147_pFluxLp_sub_singular_local hn p hp v u

private theorem rn147_continuous_pFluxLp_all {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    Continuous (PParabolic.Equation.Internal.pFluxLp (μ := μ) (n := n) p) := by
  by_cases hp : p.val ≤ 2
  · exact rn147_continuous_pFluxLp_singular hn p hp
  · have hp' : 2 < p.val := lt_of_not_ge hp
    exact PParabolic.Existence.Internal.Replacement.continuous_pFluxLp_source p hp'

private lemma rn147_rpow_add_le (x y r : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 ≤ r) :
    (x + y) ^ r ≤ 2 ^ r * (x ^ r + y ^ r) := by
  have hsum : x + y ≤ 2 * max x y := by
    have hxmax := le_max_left x y
    have hymax := le_max_right x y
    linarith
  have hmax : (max x y) ^ r ≤ x ^ r + y ^ r := by
    by_cases hxy : x ≤ y
    · rw [max_eq_right hxy]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hx r)
    · have hyx : y ≤ x := le_of_not_ge hxy
      rw [max_eq_left hyx]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hy r)
  calc
    (x + y) ^ r ≤ (2 * max x y) ^ r := Real.rpow_le_rpow (add_nonneg hx hy) hsum hr
    _ = 2 ^ r * (max x y) ^ r := Real.mul_rpow (by norm_num) (le_max_of_le_left hx)
    _ ≤ 2 ^ r * (x ^ r + y ^ r) :=
      mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by norm_num) r)

private theorem rn147_pFluxLp_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (u : Lp (PParabolic.HilbertVec n) p.q μ) :
    ‖PParabolic.Equation.Internal.pFluxLp p u‖ = ‖u‖ ^ (p.val - 1) := by
  rw [Lp.norm_def]
  exact PParabolic.Existence.Internal.norm_pFlux_toLp p u

private theorem rn147_shifted_flux_growth {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μt : Measure α} {μx : Measure β} {n : ℕ} (p : PParabolic.Exponent)
    (g : α → Lp (PParabolic.HilbertVec n) p.q μx) (hg : MemLp g p.q μt) :
    ∃ a : α → ℝ, MemLp a p.dual.q μt ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ t ∂μt, ∀ u : Lp (PParabolic.HilbertVec n) p.q μx,
        ‖PParabolic.Equation.Internal.pFluxLp p (g t + u) - PParabolic.Equation.Internal.pFluxLp p (g t)‖ ≤
          |a t| + C * ‖u‖ ^ (p.q / p.dual.q).toReal := by
  let r : ℝ := p.val - 1
  let a : α → ℝ := fun t => (2 ^ r + 1) * ‖g t‖ ^ r
  have hr : 0 < r := by dsimp [r]; exact sub_pos.mpr p.one_lt
  have hconjpos : 0 < p.conjugate := div_pos p.pos (sub_pos.mpr p.one_lt)
  have hratio : p.q / p.dual.q = ENNReal.ofReal r := by
    rw [PParabolic.Exponent.q, PParabolic.Exponent.dual_q, ← ENNReal.ofReal_div_of_pos hconjpos]
    congr 1
    dsimp [PParabolic.Exponent.conjugate, r]
    field_simp [ne_of_gt p.pos]
  have hrpow : (p.q / p.dual.q).toReal = r := by
    rw [hratio, ENNReal.toReal_ofReal hr.le]
  have hratio' : p.q / ENNReal.ofReal r = p.dual.q := by
    rw [PParabolic.Exponent.q, PParabolic.Exponent.dual_q, ← ENNReal.ofReal_div_of_pos hr]
    congr 1
  have hmemPow : MemLp (fun t => ‖g t‖ ^ r) p.dual.q μt := by
    have h := hg.norm.norm_rpow_div (q := ENNReal.ofReal r) (Or.inl p.q_ne_zero) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr.le, hratio'] at h
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using h
  have hmemA : MemLp a p.dual.q μt := by
    simpa [a] using hmemPow.const_mul ((2 : ℝ) ^ r + 1)
  have hC : 0 ≤ (2 : ℝ) ^ r := Real.rpow_nonneg (by norm_num) _
  refine ⟨a, hmemA, (2 : ℝ) ^ r, hC, ?_⟩
  filter_upwards [] with t
  intro u
  have hnorm : ‖PParabolic.Equation.Internal.pFluxLp p (g t + u) - PParabolic.Equation.Internal.pFluxLp p (g t)‖ ≤
      ‖g t + u‖ ^ r + ‖g t‖ ^ r := by
    calc
      _ ≤ ‖PParabolic.Equation.Internal.pFluxLp p (g t + u)‖ + ‖PParabolic.Equation.Internal.pFluxLp p (g t)‖ := norm_sub_le _ _
      _ = _ := by rw [rn147_pFluxLp_norm, rn147_pFluxLp_norm]
  have hsum := rn147_rpow_add_le (‖g t‖) (‖u‖) r (norm_nonneg _) (norm_nonneg _) hr.le
  have htri : ‖g t + u‖ ≤ ‖g t‖ + ‖u‖ := norm_add_le _ _
  have hrmono := Real.rpow_le_rpow (norm_nonneg _) htri hr.le
  rw [hrpow]
  calc
    ‖PParabolic.Equation.Internal.pFluxLp p (g t + u) - PParabolic.Equation.Internal.pFluxLp p (g t)‖ ≤
        ((2 : ℝ) ^ r + 1) * ‖g t‖ ^ r + (2 : ℝ) ^ r * ‖u‖ ^ r := by
          calc
            _ ≤ ‖g t + u‖ ^ r + ‖g t‖ ^ r := hnorm
            _ ≤ (‖g t‖ + ‖u‖) ^ r + ‖g t‖ ^ r := add_le_add hrmono le_rfl
            _ ≤ (2 : ℝ) ^ r * (‖g t‖ ^ r + ‖u‖ ^ r) + ‖g t‖ ^ r := add_le_add hsum le_rfl
            _ = ((2 : ℝ) ^ r + 1) * ‖g t‖ ^ r + (2 : ℝ) ^ r * ‖u‖ ^ r := by ring
    _ ≤ |a t| + (2 : ℝ) ^ r * ‖u‖ ^ r := by
          have ha_nonneg : 0 ≤ a t := by
            dsimp [a]
            positivity
          rw [abs_of_nonneg ha_nonneg]

def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μx : Measure β} {n : ℕ} (p : PParabolic.Exponent)
    (g : α → Lp (PParabolic.HilbertVec n) p.q μx) (t : α) (u : Lp (PParabolic.HilbertVec n) p.q μx) :
    Lp (PParabolic.HilbertVec n) p.dual.q μx :=
  PParabolic.Equation.Internal.pFluxLp p (g t + u) - PParabolic.Equation.Internal.pFluxLp p (g t)

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFlux_memLp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μt : Measure α} [IsFiniteMeasure μt] {μx : Measure β} {n : ℕ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent) (g : Lp (Lp (PParabolic.HilbertVec n) p.q μx) p.q μt)
    (u : Lp (Lp (PParabolic.HilbertVec n) p.q μx) p.q μt) :
    MemLp (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn p (fun s => g s) t (u t)) p.dual.q μt := by
  let gfun : α → Lp (PParabolic.HilbertVec n) p.q μx := fun t => g t
  let f : α → Lp (PParabolic.HilbertVec n) p.q μx → Lp (PParabolic.HilbertVec n) p.dual.q μx :=
    fun t x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn p gfun t x
  have hcontFlux := Wiener.Resolutivity.Dirichlet.rn147_continuous_pFluxLp_all (α := β) (μ := μx) hn p
  have hmeasG : AEStronglyMeasurable gfun μt := Lp.aestronglyMeasurable g
  have hf : ∀ x, AEStronglyMeasurable (f · x) μt := by
    intro x
    dsimp [f, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn, gfun]
    exact (hcontFlux.comp_aestronglyMeasurable (hmeasG.add aestronglyMeasurable_const)).sub
      (hcontFlux.comp_aestronglyMeasurable hmeasG)
  have hc : ∀ᵐ t ∂μt, Continuous (f t) := by
    filter_upwards [] with t
    dsimp [f, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn, gfun]
    exact (hcontFlux.comp (continuous_const.add continuous_id)).sub continuous_const
  obtain ⟨a, ha, C, hC, hgrowth⟩ :=
    Wiener.Resolutivity.Dirichlet.rn147_shifted_flux_growth p gfun (Lp.memLp g)
  have hfu : AEStronglyMeasurable (fun t => f t (u t)) μt :=
    PParabolic.Analysis.Internal.aestronglyMeas_nemytskii_of_aestronglyMeas_of_continuous_of_aestronglyMeas hf hc
      (Lp.aestronglyMeasurable u)
  exact PParabolic.Analysis.Internal.memLp_nemytskii_of_growth_of_aestronglyMeasurable
    (zero_lt_one.trans_le (inferInstance : Fact (1 ≤ p.q)).out) (by simp [PParabolic.Exponent.q])
    (inferInstance : Fact (1 ≤ p.dual.q)).out (by simp [PParabolic.Exponent.dual_q, PParabolic.Exponent.conjugate])
    ha hC hgrowth (Lp.memLp u) hfu

noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxProfile {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μt : Measure α} [IsFiniteMeasure μt] {μx : Measure β} {n : ℕ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent) (g : Lp (Lp (PParabolic.HilbertVec n) p.q μx) p.q μt)
    (u : Lp (Lp (PParabolic.HilbertVec n) p.q μx) p.q μt) :
    Lp (Lp (PParabolic.HilbertVec n) p.dual.q μx) p.dual.q μt :=
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFlux_memLp hn p g u).toLp
    (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn p (fun s => g s) t (u t))

private theorem rn147_shifted_flux_seqContinuous {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μt : Measure α} [IsFiniteMeasure μt] {μx : Measure β} {n : ℕ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (g : Lp (Lp (PParabolic.HilbertVec n) p.q μx) p.q μt) :
    SeqContinuous (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxProfile hn p g) := by
  intro uSeq u hu
  have hflux : PParabolic.Analysis.Internal.Function.ConvergesTo
      (fun j t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn p (fun s => g s) t (uSeq j t))
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn p (fun s => g s) t (u t)) p.dual.q μt := by
    let gfun : α → Lp (PParabolic.HilbertVec n) p.q μx := fun t => g t
    let f : α → Lp (PParabolic.HilbertVec n) p.q μx → Lp (PParabolic.HilbertVec n) p.dual.q μx :=
      fun t x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn p gfun t x
    have hcontFlux := rn147_continuous_pFluxLp_all (α := β) (μ := μx) hn p
    have hmeasG : AEStronglyMeasurable gfun μt := Lp.aestronglyMeasurable g
    have hf : ∀ x, AEStronglyMeasurable (f · x) μt := by
      intro x
      dsimp [f, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn, gfun]
      exact (hcontFlux.comp_aestronglyMeasurable (hmeasG.add aestronglyMeasurable_const)).sub
        (hcontFlux.comp_aestronglyMeasurable hmeasG)
    have hc : ∀ᵐ t ∂μt, Continuous (f t) := by
      filter_upwards [] with t
      dsimp [f, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn, gfun]
      exact (hcontFlux.comp (continuous_const.add continuous_id)).sub continuous_const
    obtain ⟨a, ha, C, hC, hgrowth⟩ :=
      rn147_shifted_flux_growth p gfun (Lp.memLp g)
    have huConv : PParabolic.Analysis.Internal.Function.ConvergesTo
        (fun j t => uSeq j t) (fun t => u t) p.q μt := by
      change Tendsto
        (fun j => eLpNorm ((uSeq j : α → Lp (PParabolic.HilbertVec n) p.q μx) -
          (u : α → Lp (PParabolic.HilbertVec n) p.q μx)) p.q μt) atTop (𝓝 0)
      exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' uSeq u).1 hu
    have huMeas : ∀ j, AEStronglyMeasurable (fun t => uSeq j t) μt :=
      fun j => (Lp.aestronglyMeasurable (uSeq j))
    simpa only [f] using
      PParabolic.Analysis.Internal.seqContinuous_nemytskii_of_aeStronglyMeasurable
        hf hc (inferInstance : Fact (1 ≤ p.q)).out (by simp [PParabolic.Exponent.q])
        (inferInstance : Fact (1 ≤ p.dual.q)).out (by simp [PParabolic.Exponent.dual_q])
        ha hC hgrowth huMeas (Lp.memLp u) huConv
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun j t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn p (fun s => g s) t (uSeq j t))
    (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFlux_memLp hn p g (uSeq j))
    (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn p (fun s => g s) t (u t))
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFlux_memLp hn p g u)).2 hflux

def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) :
    PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
  (WithLp.sndL p.q ℝ (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))).comp
    ((PParabolic.FunctionSpaces.zeroTraceGraph p hD).subtypeL.comp
      ((WithLp.fstL 1 ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hD) (PParabolic.FunctionSpaces.ValueLp D)).comp
        (PParabolic.MixedGraph p hD).subtypeL))

def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : V →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
    Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ] StrongDual ℝ V :=
  ((ContinuousLinearMap.compL ℝ V
    (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) ℝ).flip M).comp
      (PParabolic.Analysis.Internal.fluxLpPairing (μ := PParabolic.FunctionSpaces.spatialMeasure D) p)

private theorem dd12SourceGraphFluxDual_memLp {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : V →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (H : α → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hH : MemLp H p.dual.q μ) :
    MemLp (fun t => -PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p M (H t)) p.dual.q μ :=
  ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p M).comp_memLp' hH).neg

private theorem rn147_source_dual_profile_tendsto {n : ℕ} {D : Set (PParabolic.Space n)}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (p : PParabolic.Exponent)
    (M : V →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (HSeq : ℕ → Lp (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
      p.dual.q μ)
    (H : Lp (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.dual.q μ)
    (hH : Tendsto HSeq atTop (𝓝 H)) :
    PParabolic.Analysis.Internal.Function.ConvergesTo
      (fun j t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p M (HSeq j t))
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p M (H t)) p.dual.q μ := by
  let L := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p M
  change Tendsto (fun j => eLpNorm
      (fun t => L (HSeq j t) - L (H t)) p.dual.q μ) atTop (𝓝 0)
  have hinput : Tendsto (fun j => eLpNorm
      ((HSeq j : α → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) -
        (H : α → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)))
      p.dual.q μ) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' HSeq H).1 hH
  have hupper : Tendsto (fun j => ENNReal.ofReal ‖L‖ * eLpNorm
      ((HSeq j : α → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) -
        (H : α → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)))
      p.dual.q μ) atTop (𝓝 0) := by
    have hmul : Continuous (fun x : ℝ≥0∞ => ENNReal.ofReal ‖L‖ * x) :=
      ENNReal.continuous_const_mul ENNReal.ofReal_ne_top
    change Tendsto ((fun x : ℝ≥0∞ => ENNReal.ofReal ‖L‖ * x) ∘
      (fun j => eLpNorm
        ((HSeq j : α → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) -
          (H : α → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)))
        p.dual.q μ)) atTop (𝓝 0)
    simpa only [mul_zero] using (Continuous.tendsto hmul 0).comp hinput
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => bot_le)
  intro j
  have hpoint : ∀ᵐ t ∂μ,
      ‖L (HSeq j t) - L (H t)‖ ≤ ‖L‖ * ‖HSeq j t - H t‖ := by
    filter_upwards [] with t
    rw [← map_sub]
    exact L.le_opNorm (HSeq j t - H t)
  calc
    eLpNorm (fun t => L (HSeq j t) - L (H t)) p.dual.q μ ≤
        ENNReal.ofReal ‖L‖ * eLpNorm (fun t => HSeq j t - H t) p.dual.q μ :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((L.continuous.comp_aestronglyMeasurable (Lp.memLp (HSeq j)).aestronglyMeasurable).sub
          (L.continuous.comp_aestronglyMeasurable (Lp.memLp H).aestronglyMeasurable)) hpoint p.dual.q
    _ = ENNReal.ofReal ‖L‖ * eLpNorm
        ((HSeq j : α → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) -
          (H : α → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)))
        p.dual.q μ := by
      congr 2


def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphGradientTimeCLM {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {a b : ℝ} :
    Lp (PParabolic.MixedGraph p hD) p.q (volume.restrict (Set.Ioc a b)) →L[ℝ]
      Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q
        (volume.restrict (Set.Ioc a b)) :=
  ContinuousLinearMap.compLpL p.q (volume.restrict (Set.Ioc a b))
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD)

/-- The timewise shifted flux superposition in the source Bochner space. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedNemytskii {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {a b : ℝ}
    (g : Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q
      (volume.restrict (Set.Ioc a b))) :
    Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q (volume.restrict (Set.Ioc a b)) →
      Lp (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.dual.q
        (volume.restrict (Set.Ioc a b)) :=
  PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxProfile hn p g

private theorem rn147_pFluxLp_zero {n : ℕ} {D : Set (PParabolic.Space n)}
    (p : PParabolic.Exponent) :
    PParabolic.Equation.Internal.pFluxLp p (0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) = 0 := by
  apply Lp.ext
  have hzero : (↑↑(0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
      PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] 0 :=
    Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)
  filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p
    (0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)), hzero] with x hx hzx
  have hzx' : ((0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x) = 0 := by
    simpa using hzx
  rw [hzx', PParabolic.Equation.Internal.pFlux_zero] at hx
  calc
    _ = (0 : PParabolic.HilbertVec n) := hx
    _ = (0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x := hzx'.symm

/-- The full source flux profile, obtained by the zero-shift Nemytskii map. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxProfile {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {a b : ℝ}
    (u : Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q
      (volume.restrict (Set.Ioc a b))) :
    Lp (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.dual.q
      (volume.restrict (Set.Ioc a b)) :=
  PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedNemytskii hn p 0 u

private theorem rn147_dd12FluxProfile_eq_pFluxLp_ae {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {a b : ℝ}
    (u : Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q
      (volume.restrict (Set.Ioc a b))) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)),
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxProfile hn p u t = PParabolic.Equation.Internal.pFluxLp p (u t) := by
  let g₀ : Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q
      (volume.restrict (Set.Ioc a b)) := 0
  have hmem := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFlux_memLp hn p g₀ u
  have hcoe : (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxProfile hn p u : ℝ → Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.spatialMeasure D)) =ᵐ[volume.restrict (Set.Ioc a b)]
      fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn p (fun s => g₀ s) t (u t) := by
    dsimp [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxProfile, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedNemytskii, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxProfile, g₀]
    exact hmem.coeFn_toLp
  have hg₀ : (fun t : ℝ => g₀ t) =ᵐ[volume.restrict (Set.Ioc a b)]
      fun _ => (0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) := by
    change (↑↑g₀ : ℝ → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) =ᵐ[
      volume.restrict (Set.Ioc a b)] 0
    exact Lp.coeFn_zero
      (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q
      (volume.restrict (Set.Ioc a b))
  filter_upwards [hcoe, hg₀] with t ht hzt
  rw [ht]
  change PParabolic.Equation.Internal.pFluxLp p (g₀ t + u t) -
      PParabolic.Equation.Internal.pFluxLp p (g₀ t) = PParabolic.Equation.Internal.pFluxLp p (u t)
  rw [hzt, zero_add, rn147_pFluxLp_zero, sub_zero]

/-- The shifted flux as a timewise source dual functional. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn {n : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (g : Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q
      (volume.restrict (Set.Ioc a b)))
    (v : Lp (PParabolic.MixedGraph p hD) p.q (volume.restrict (Set.Ioc a b))) :
    ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
  fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD)
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn p (fun s => g s) t
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD (v t)))

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFlux_memLp {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (g : Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q
      (volume.restrict (Set.Ioc a b)))
    (v : Lp (PParabolic.MixedGraph p hD) p.q (volume.restrict (Set.Ioc a b))) :
    MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn hn p hD g v) p.dual.q
      (volume.restrict (Set.Ioc a b)) := by
  let G := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphGradientTimeCLM p hD (a := a) (b := b)
  let H := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedNemytskii hn p g (G v)
  let M := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD
  have hG : (G v : ℝ → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) =ᵐ[
      volume.restrict (Set.Ioc a b)] fun t => M (v t) := M.coeFn_compLpL v
  have hH : (H : ℝ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) =ᵐ[
      volume.restrict (Set.Ioc a b)] fun t =>
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn p (fun s => g s) t (G v t) :=
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFlux_memLp hn p g (G v)).coeFn_toLp
  have hraw : (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn hn p hD g v :
      ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) =ᵐ[
        volume.restrict (Set.Ioc a b)]
      fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p M (H t) := by
    filter_upwards [hG, hH] with t hgt hht
    have hflux : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn p (fun s => g s) t (M (v t)) = H t := by
      calc
        _ = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn p (fun s => g s) t (G v t) :=
          congrArg (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn p (fun s => g s) t) hgt.symm
        _ = H t := hht.symm
    exact congrArg (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p M) hflux
  have hmem := Wiener.Resolutivity.Dirichlet.dd12SourceGraphFluxDual_memLp p M (fun t => -H t)
    ((Lp.memLp H).neg)
  have hmem' : MemLp (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p M (H t))
      p.dual.q (volume.restrict (Set.Ioc a b)) := by
    simpa only [Function.comp_apply, map_neg, neg_neg] using hmem
  exact hmem'.ae_eq hraw.symm

/-- The shifted flux as an element of the source dual Bochner space. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphFluxOperator {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (g : Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q
      (volume.restrict (Set.Ioc a b))) :
    Lp (PParabolic.MixedGraph p hD) p.q (volume.restrict (Set.Ioc a b)) →
      Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
        (volume.restrict (Set.Ioc a b)) := fun v =>
  (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFlux_memLp hn p hD g v).toLp
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn hn p hD g v)

private theorem rn147_dd12GraphShiftedFlux_tendsto {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (g : Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q
      (volume.restrict (Set.Ioc a b)))
    (vSeq : ℕ → Lp (PParabolic.MixedGraph p hD) p.q (volume.restrict (Set.Ioc a b)))
    (v : Lp (PParabolic.MixedGraph p hD) p.q (volume.restrict (Set.Ioc a b)))
    (hv : Tendsto vSeq atTop (𝓝 v)) :
    Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphFluxOperator hn p hD g (vSeq j)) atTop
      (𝓝 (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphFluxOperator hn p hD g v)) := by
  let G := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphGradientTimeCLM p hD (a := a) (b := b)
  have hgrad : Tendsto (fun j => G (vSeq j)) atTop (𝓝 (G v)) :=
    (G.continuous.tendsto v).comp hv
  have hshift : Continuous (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxProfile hn p g) :=
    continuous_iff_seqContinuous.mpr (rn147_shifted_flux_seqContinuous hn p g)
  have hflux : Tendsto
      (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedNemytskii hn p g (G (vSeq j))) atTop
      (𝓝 (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedNemytskii hn p g (G v))) := by
    change Tendsto (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxProfile hn p g ∘
      (fun j => G (vSeq j))) atTop
      (𝓝 (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxProfile hn p g (G v)))
    exact (Continuous.tendsto hshift (G v)).comp hgrad
  have hsource := rn147_source_dual_profile_tendsto p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD)
    (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedNemytskii hn p g (G (vSeq j)))
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedNemytskii hn p g (G v)) hflux
  have hraw (u : Lp (PParabolic.MixedGraph p hD) p.q
      (volume.restrict (Set.Ioc a b))) :
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn hn p hD g u :
        ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) =ᵐ[
          volume.restrict (Set.Ioc a b)]
        fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD)
          ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedNemytskii hn p g (G u)) t) := by
    let M := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD
    have hG : (G u : ℝ → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) =ᵐ[
        volume.restrict (Set.Ioc a b)] fun t => M (u t) := M.coeFn_compLpL u
    have hH : (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedNemytskii hn p g (G u) :
        ℝ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) =ᵐ[
          volume.restrict (Set.Ioc a b)] fun t =>
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn p (fun s => g s) t (G u t) :=
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFlux_memLp hn p g (G u)).coeFn_toLp
    filter_upwards [hG, hH] with t hgt hht
    have hflux : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn p (fun s => g s) t (M (u t)) =
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedNemytskii hn p g (G u) t := by
      calc
        _ = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn p (fun s => g s) t (G u t) :=
          congrArg (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn p (fun s => g s) t) hgt.symm
        _ = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedNemytskii hn p g (G u) t := hht.symm
    exact congrArg (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p M) hflux
  have hseq (j : ℕ) := hraw (vSeq j)
  have hlim := hraw v
  change Tendsto (fun j => eLpNorm
    (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD)
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedNemytskii hn p g (G (vSeq j)) t) -
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD)
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedNemytskii hn p g (G v) t)) p.dual.q
      (volume.restrict (Set.Ioc a b))) atTop (𝓝 0) at hsource
  have hcongr (j : ℕ) : eLpNorm
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn hn p hD g (vSeq j) t -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn hn p hD g v t) p.dual.q
        (volume.restrict (Set.Ioc a b)) = eLpNorm
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD)
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedNemytskii hn p g (G (vSeq j)) t) -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD)
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedNemytskii hn p g (G v) t)) p.dual.q
        (volume.restrict (Set.Ioc a b)) := by
    apply eLpNorm_congr_ae
    filter_upwards [hseq j, hlim] with t hj hlim
    exact congrArg₂ (fun x y => x - y) hj hlim
  have hrawConv : PParabolic.Analysis.Internal.Function.ConvergesTo
      (fun j t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn hn p hD g (vSeq j) t)
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn hn p hD g v t) p.dual.q
      (volume.restrict (Set.Ioc a b)) := by
    change Tendsto (fun j => eLpNorm
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn hn p hD g (vSeq j) t -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn hn p hD g v t) p.dual.q
        (volume.restrict (Set.Ioc a b))) atTop (𝓝 0)
    rw [funext hcongr]
    exact hsource
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun j t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn hn p hD g (vSeq j) t)
    (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFlux_memLp hn p hD g (vSeq j))
    (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn hn p hD g v t)
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFlux_memLp hn p hD g v)).2 hrawConv

private theorem rn147_dd12FluxProfile_tendsto {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (g : Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q
      (volume.restrict (Set.Ioc a b)))
    (vSeq : ℕ → Lp (PParabolic.MixedGraph p hD) p.q (volume.restrict (Set.Ioc a b)))
    (v : Lp (PParabolic.MixedGraph p hD) p.q (volume.restrict (Set.Ioc a b)))
    (hv : Tendsto vSeq atTop (𝓝 v)) :
    Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxProfile hn p
      (g + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphGradientTimeCLM p hD (a := a) (b := b) (vSeq j))) atTop
      (𝓝 (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxProfile hn p
        (g + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphGradientTimeCLM p hD (a := a) (b := b) v))) := by
  let G := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphGradientTimeCLM p hD (a := a) (b := b)
  have hgrad : Tendsto (fun j => G (vSeq j)) atTop (𝓝 (G v)) :=
    (G.continuous.tendsto v).comp hv
  have hinput : Tendsto (fun j => g + G (vSeq j)) atTop (𝓝 (g + G v)) :=
    tendsto_const_nhds.add hgrad
  have hcont0 : Continuous (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxProfile hn p (0 :
      Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q
        (volume.restrict (Set.Ioc a b)))) :=
    continuous_iff_seqContinuous.mpr (rn147_shifted_flux_seqContinuous hn p 0)
  have hfull : Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedNemytskii hn p 0
      (g + G (vSeq j))) atTop (𝓝 (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedNemytskii hn p 0 (g + G v))) := by
    change Tendsto (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxProfile hn p 0 ∘
      (fun j => g + G (vSeq j))) atTop
      (𝓝 (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxProfile hn p 0 (g + G v)))
    exact (Continuous.tendsto hcont0 (g + G v)).comp hinput
  simpa only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxProfile, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedNemytskii] using hfull

private theorem rn147_dd12CellAverage_coeFn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (hab : a < b) (r : ℝ≥0∞) [Fact (1 ≤ r)] (hrfin : r ≠ ∞)
    (j : ℕ) (f : Lp E r (volume.restrict (Set.Ioc a b))) :
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j f : ℝ → E) =ᵐ[volume.restrict (Set.Ioc a b)]
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile a b j (fun t => f t) := by
  have hmem : MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile a b j (fun t => f t)) r
      (volume.restrict (Set.Ioc a b)) := by
    exact (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_uniform_cell_average_contraction_and_tendsto a b hab Fact.out hrfin
      (fun t => f t) (Lp.memLp f)).1 j |>.1
  change (hmem.toLp _ : ℝ → E) =ᵐ[volume.restrict (Set.Ioc a b)] _
  exact hmem.coeFn_toLp

private theorem rn147_dd12CellAverage_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (hab : a < b) (r : ℝ≥0∞) [Fact (1 ≤ r)] (hrfin : r ≠ ∞)
    (j : ℕ) (f h : Lp E r (volume.restrict (Set.Ioc a b))) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j (f - h) =
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j f - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j h := by
  apply Lp.ext
  have hf := (Lp.memLp f)
  have hh := (Lp.memLp h)
  have hsub := rn147_intervalAverageProfile_sub a b hab r j hf hh
  have hcoe_f := rn147_dd12CellAverage_coeFn a b hab r hrfin j f
  have hcoe_h := rn147_dd12CellAverage_coeFn a b hab r hrfin j h
  have hcoe_sub := rn147_dd12CellAverage_coeFn a b hab r hrfin j (f - h)
  filter_upwards [hcoe_f, hcoe_h, hcoe_sub,
    Lp.coeFn_sub (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j f)
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j h)] with t h1 h2 h3 h4
  rw [h3, h4]
  simp only [Pi.sub_apply]
  rw [h1, h2]
  have hcongr := rn147_uniform_intervalAverageProfile_congr_ae a b hab j
    (Lp.coeFn_sub f h)
  change PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (j + 1) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j)
      (fun s => (f - h) s) t =
    PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (j + 1) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j)
      (fun s => f s) t -
    PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (j + 1) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j)
      (fun s => h s) t
  rw [hcongr]
  exact congrArg (fun F : ℝ → E => F t) hsub

private theorem rn147_dd12GraphFluxOperator_continuous {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (g : Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q
      (volume.restrict (Set.Ioc a b))) :
    Continuous (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphFluxOperator hn p hD g) := by
  apply continuous_iff_seqContinuous.mpr
  intro vSeq v hv
  exact rn147_dd12GraphShiftedFlux_tendsto hn p hD g vSeq v hv

private theorem rn147_pFluxLp_monotone {n : ℕ} {D : Set (PParabolic.Space n)}
    (p : PParabolic.Exponent) (u v : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
    0 ≤ PParabolic.Analysis.Internal.fluxLpPairing p (PParabolic.Equation.Internal.pFluxLp p u - PParabolic.Equation.Internal.pFluxLp p v) (u - v) := by
  rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
  apply integral_nonneg_of_ae
  filter_upwards [Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p u) (PParabolic.Equation.Internal.pFluxLp p v),
    Lp.coeFn_sub u v, PParabolic.Equation.Internal.coeFn_pFluxLp p u, PParabolic.Equation.Internal.coeFn_pFluxLp p v]
      with x h1 h2 h3 h4
  simp only [Pi.sub_apply, h1, h2, h3, h4]
  exact PParabolic.Equation.Internal.pFlux_monotone p _ _

private theorem rn147_dd12SourceGraphFluxDual_apply {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : V →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (H : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) (v : V) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p M H v = PParabolic.Analysis.Internal.fluxLpPairing p H (M v) := rfl

private theorem rn147_dd12GraphGradient_profile_ae {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (v : Lp (PParabolic.MixedGraph p hD) p.q (volume.restrict (Set.Ioc a b))) :
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphGradientTimeCLM p hD (a := a) (b := b) v :
      ℝ → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) =ᵐ[
        volume.restrict (Set.Ioc a b)]
      fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD (v t) := by
  exact (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD).coeFn_compLpL v

private theorem rn147_shiftedFluxPairing_monotone {n : ℕ} {D : Set (PParabolic.Space n)}
    (p : PParabolic.Exponent) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : V →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) (z y : V) :
    0 ≤ (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p M
      (PParabolic.Equation.Internal.pFluxLp p (g + M z) - PParabolic.Equation.Internal.pFluxLp p g) -
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p M
        (PParabolic.Equation.Internal.pFluxLp p (g + M y) - PParabolic.Equation.Internal.pFluxLp p g)) (z - y) := by
  let H₁ := PParabolic.Equation.Internal.pFluxLp p (g + M z) - PParabolic.Equation.Internal.pFluxLp p g
  let H₂ := PParabolic.Equation.Internal.pFluxLp p (g + M y) - PParabolic.Equation.Internal.pFluxLp p g
  have hM : M (z - y) = M z - M y := map_sub M z y
  have hpair : (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p M H₁ -
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p M H₂) (z - y) =
      PParabolic.Analysis.Internal.fluxLpPairing p (H₁ - H₂) (M z - M y) := by
    calc
      _ = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p M H₁ (z - y) -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SourceGraphFluxDual p M H₂ (z - y) := by simp only [sub_apply]
      _ = PParabolic.Analysis.Internal.fluxLpPairing p H₁ (M (z - y)) -
          PParabolic.Analysis.Internal.fluxLpPairing p H₂ (M (z - y)) := by
        rw [rn147_dd12SourceGraphFluxDual_apply, rn147_dd12SourceGraphFluxDual_apply]
      _ = PParabolic.Analysis.Internal.fluxLpPairing p H₁ (M z - M y) -
          PParabolic.Analysis.Internal.fluxLpPairing p H₂ (M z - M y) := by rw [hM]
      _ = PParabolic.Analysis.Internal.fluxLpPairing p (H₁ - H₂) (M z - M y) := by
        exact (congrArg (fun F : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ] ℝ =>
          F (M z - M y)) (map_sub (PParabolic.Analysis.Internal.fluxLpPairing p) H₁ H₂)).symm
  rw [hpair]
  have hflux : H₁ - H₂ =
      PParabolic.Equation.Internal.pFluxLp p (g + M z) - PParabolic.Equation.Internal.pFluxLp p (g + M y) := by
    dsimp [H₁, H₂]
    abel
  have hgrad : M z - M y = (g + M z) - (g + M y) := by abel
  rw [hflux, hgrad]
  exact rn147_pFluxLp_monotone p (g + M z) (g + M y)

private theorem rn147_dd12GraphFluxOperator_monotone {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (g : Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q
      (volume.restrict (Set.Ioc a b)))
    (v w : Lp (PParabolic.MixedGraph p hD) p.q (volume.restrict (Set.Ioc a b))) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)),
      0 ≤ (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn hn p hD g v t -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn hn p hD g w t) (v t - w t) := by
  filter_upwards [] with t
  simpa only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn.eq_def, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedFluxFn.eq_def] using
    rn147_shiftedFluxPairing_monotone p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD)
      (g t) (v t) (w t)

/-- The source equal-cell average of the shifted flux at the averaged graph
argument. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphCompositionCellAverageProfile {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (hab : a < b)
    (g : Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q
      (volume.restrict (Set.Ioc a b)))
    (j : ℕ) (v : Lp (PParabolic.MixedGraph p hD) p.q (volume.restrict (Set.Ioc a b))) :
    ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD (a := a) (b := b) j
    (fun s => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphFluxOperator hn p hD g
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab p.q (by simp [PParabolic.Exponent.q]) j v) s)

private theorem rn147_dd12CompositionAverage_tendsto {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (hab : a < b)
    (g : Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q
      (volume.restrict (Set.Ioc a b)))
    (v : Lp (PParabolic.MixedGraph p hD) p.q (volume.restrict (Set.Ioc a b))) :
    Tendsto (fun j => eLpNorm
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphCompositionCellAverageProfile hn p hD hab g j v t -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphFluxOperator hn p hD g v t)
      p.dual.q (volume.restrict (Set.Ioc a b))) atTop (𝓝 0) := by
  have hdualfin : p.dual.q ≠ ∞ := by simp [PParabolic.Exponent.dual_q, PParabolic.Exponent.conjugate]
  have hdualFact : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  have hpfin : p.q ≠ ∞ := by simp [PParabolic.Exponent.q]
  let A (j : ℕ) := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab p.q (by simp [PParabolic.Exponent.q]) j v
  let B (j : ℕ) := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphFluxOperator hn p hD g (A j)
  let B₀ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphFluxOperator hn p hD g v
  have hAv : Tendsto A atTop (𝓝 v) := by
    simpa only [A] using
      (dd12CellAverage_contract_and_tendsto a b hab p.q hpfin v).2
  have hBmap : Tendsto B atTop (𝓝 B₀) := by
    exact (Continuous.tendsto (rn147_dd12GraphFluxOperator_continuous hn p hD g) v).comp hAv
  have hBnorm : Tendsto (fun j => eLpNorm
      (fun t => B j t - B₀ t) p.dual.q (volume.restrict (Set.Ioc a b)))
      atTop (𝓝 0) := by
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' B B₀).1 hBmap
  have hfixed := @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_uniform_cell_average_contraction_and_tendsto
    (StrongDual ℝ (PParabolic.MixedGraph p hD))
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.rn147GraphDualNormedAddCommGroup p hD)
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.rn147GraphDualNormedSpace p hD)
    (inferInstance : CompleteSpace (StrongDual ℝ (PParabolic.MixedGraph p hD)))
    p.dual.q a b hab hdualFact.out hdualfin (fun t => B₀ t) (Lp.memLp B₀)
  have havgfixed : Tendsto (fun j => eLpNorm
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD (a := a) (b := b) j
        (fun s => B₀ s) t - B₀ t)
      p.dual.q (volume.restrict (Set.Ioc a b))) atTop (𝓝 0) := by
    simpa only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile] using hfixed.2
  have hbound (j : ℕ) : eLpNorm
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD (a := a) (b := b) j
        (fun s => B j s) t - B₀ t)
      p.dual.q (volume.restrict (Set.Ioc a b)) ≤
      eLpNorm (fun t => B j t - B₀ t) p.dual.q
        (volume.restrict (Set.Ioc a b)) +
      eLpNorm (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD
        (a := a) (b := b) j (fun s => B₀ s) t - B₀ t)
        p.dual.q (volume.restrict (Set.Ioc a b)) := by
    have hdiff : MemLp (fun t => B j t - B₀ t) p.dual.q
        (volume.restrict (Set.Ioc a b)) := (Lp.memLp (B j)).sub (Lp.memLp B₀)
    have havgDiff := @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_uniform_cell_average_contraction_and_tendsto
      (StrongDual ℝ (PParabolic.MixedGraph p hD))
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.rn147GraphDualNormedAddCommGroup p hD)
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.rn147GraphDualNormedSpace p hD)
      (inferInstance : CompleteSpace (StrongDual ℝ (PParabolic.MixedGraph p hD)))
      p.dual.q a b hab hdualFact.out hdualfin (fun t => B j t - B₀ t) hdiff
    have hprofileSub := @rn147_intervalAverageProfile_sub
      (StrongDual ℝ (PParabolic.MixedGraph p hD))
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.rn147GraphDualNormedAddCommGroup p hD)
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.rn147GraphDualNormedSpace p hD)
      (inferInstance : CompleteSpace (StrongDual ℝ (PParabolic.MixedGraph p hD)))
      a b hab p.dual.q hdualFact j
      (f := fun t => B j t) (g := fun t => B₀ t)
      (Lp.memLp (B j)) (Lp.memLp B₀)
    have hprofileSub' :
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD (a := a) (b := b) j
            (fun t => B j t - B₀ t) =
          fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD (a := a) (b := b) j
              (fun t => B j t) t -
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD (a := a) (b := b) j
              (fun t => B₀ t) t := by
      simpa only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile] using hprofileSub
    have hdecomp :
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD (a := a) (b := b) j
          (fun s => B j s) t - B₀ t) =
        fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD (a := a) (b := b) j
            (fun s => B j s - B₀ s) t +
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD (a := a) (b := b) j
            (fun s => B₀ s) t - B₀ t) := by
      funext t
      calc
        _ = (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD (a := a) (b := b) j
              (fun s => B j s) t -
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD (a := a) (b := b) j
              (fun s => B₀ s) t) +
            (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD (a := a) (b := b) j
              (fun s => B₀ s) t - B₀ t) := by abel
        _ = _ := by
          exact congrArg (fun x : StrongDual ℝ (PParabolic.MixedGraph p hD) =>
            x + (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD (a := a) (b := b) j
              (fun s => B₀ s) t - B₀ t)) (congrFun hprofileSub' t).symm
    calc
      eLpNorm (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD
          (a := a) (b := b) j (fun s => B j s) t - B₀ t)
          p.dual.q (volume.restrict (Set.Ioc a b)) =
        eLpNorm (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD
          (a := a) (b := b) j (fun s => B j s - B₀ s) t +
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD (a := a) (b := b) j
            (fun s => B₀ s) t - B₀ t)) p.dual.q
          (volume.restrict (Set.Ioc a b)) :=
        congrArg (fun f : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD) =>
          eLpNorm f p.dual.q (volume.restrict (Set.Ioc a b))) hdecomp
      _ ≤ eLpNorm (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD
          (a := a) (b := b) j (fun s => B j s - B₀ s) t)
            p.dual.q (volume.restrict (Set.Ioc a b)) +
        eLpNorm (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD
          (a := a) (b := b) j (fun s => B₀ s) t - B₀ t)
            p.dual.q (volume.restrict (Set.Ioc a b)) :=
        eLpNorm_add_le hdualFact.out
      _ ≤ eLpNorm (fun t => B j t - B₀ t) p.dual.q
            (volume.restrict (Set.Ioc a b)) +
          eLpNorm (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD
            (a := a) (b := b) j (fun s => B₀ s) t - B₀ t)
            p.dual.q (volume.restrict (Set.Ioc a b)) :=
        add_le_add ((havgDiff.1 j).2) le_rfl
  have hsum : Tendsto (fun j => eLpNorm (fun t => B j t - B₀ t)
      p.dual.q (volume.restrict (Set.Ioc a b)) + eLpNorm
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD (a := a) (b := b) j
        (fun s => B₀ s) t - B₀ t)
      p.dual.q (volume.restrict (Set.Ioc a b))) atTop (𝓝 0) := by
    simpa using hBnorm.add havgfixed
  have hnorm : Tendsto (fun j => eLpNorm
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD (a := a) (b := b) j
        (fun s => B j s) t - B₀ t)
      p.dual.q (volume.restrict (Set.Ioc a b))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le)
      hbound
  simpa only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphCompositionCellAverageProfile.eq_def, A, B, B₀] using hnorm


/-- The shifted Nemytskii map is norm-continuous and monotone, and its
Bochner cell averages converge strongly, including the averaged composition. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_nemytskii_cell_average_result {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (hab : a < b)
    (g : Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q
      (volume.restrict (Set.Ioc a b))) :
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrfin : r ≠ ∞) (f : ℝ → E)
      (hf : MemLp f r (volume.restrict (Set.Ioc a b))),
      (∀ j : ℕ,
        MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile a b j f) r (volume.restrict (Set.Ioc a b)) ∧
        eLpNorm (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile a b j f) r (volume.restrict (Set.Ioc a b)) ≤
          eLpNorm f r (volume.restrict (Set.Ioc a b))) ∧
      Tendsto (fun j : ℕ => eLpNorm
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile a b j f t - f t)
        r (volume.restrict (Set.Ioc a b))) atTop (𝓝 0)) ∧
    Continuous (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphFluxOperator hn p hD g) ∧
    (∀ (vSeq : ℕ → Lp (PParabolic.MixedGraph p hD) p.q (volume.restrict (Set.Ioc a b)))
      (v : Lp (PParabolic.MixedGraph p hD) p.q (volume.restrict (Set.Ioc a b))),
      Tendsto vSeq atTop (𝓝 v) →
      Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphGradientTimeCLM p hD (a := a) (b := b) (vSeq j))
        atTop (𝓝 (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphGradientTimeCLM p hD (a := a) (b := b) v)) ∧
      (∀ j : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)),
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxProfile hn p
          (g + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphGradientTimeCLM p hD (a := a) (b := b) (vSeq j)) t =
          PParabolic.Equation.Internal.pFluxLp p
            (g t + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphGradientTimeCLM p hD (a := a) (b := b) (vSeq j) t)) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioc a b)),
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxProfile hn p
          (g + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphGradientTimeCLM p hD (a := a) (b := b) v) t =
          PParabolic.Equation.Internal.pFluxLp p
            (g t + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphGradientTimeCLM p hD (a := a) (b := b) v t)) ∧
      Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxProfile hn p
        (g + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphGradientTimeCLM p hD (a := a) (b := b) (vSeq j))) atTop
        (𝓝 (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxProfile hn p
          (g + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphGradientTimeCLM p hD (a := a) (b := b) v))) ∧
      Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphFluxOperator hn p hD g (vSeq j)) atTop
        (𝓝 (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphFluxOperator hn p hD g v))) ∧
    (∀ (v w : Lp (PParabolic.MixedGraph p hD) p.q (volume.restrict (Set.Ioc a b))),
      (∀ᵐ t ∂(volume.restrict (Set.Ioc a b)),
        0 ≤ (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn hn p hD g v t -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn hn p hD g w t) (v t - w t)) ∧
      0 ≤ ∫ t, (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn hn p hD g v t -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn hn p hD g w t) (v t - w t)
        ∂(volume.restrict (Set.Ioc a b))) ∧
    (∀ v : Lp (PParabolic.MixedGraph p hD) p.q (volume.restrict (Set.Ioc a b)),
      (∀ j : ℕ,
        ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab p.q (by simp [PParabolic.Exponent.q]) j v‖ ≤ ‖v‖) ∧
      Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab p.q (by simp [PParabolic.Exponent.q]) j v)
        atTop (𝓝 v)) ∧
    (∀ q : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
        (volume.restrict (Set.Ioc a b)),
      Tendsto (fun j => eLpNorm
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphDualCellAverageProfile p hD (a := a) (b := b) j
          (fun s => q s) t - q t)
        p.dual.q (volume.restrict (Set.Ioc a b))) atTop (𝓝 0)) ∧
    (∀ v : Lp (PParabolic.MixedGraph p hD) p.q (volume.restrict (Set.Ioc a b)),
      Tendsto (fun j => eLpNorm
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphCompositionCellAverageProfile hn p hD hab g j v t -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphFluxOperator hn p hD g v t)
        p.dual.q (volume.restrict (Set.Ioc a b))) atTop (𝓝 0)) := by
  have hpfin : p.q ≠ ∞ := by simp [PParabolic.Exponent.q]
  have hdualfin : p.dual.q ≠ ∞ := by simp [PParabolic.Exponent.dual_q, PParabolic.Exponent.conjugate]
  have hdualFact : Fact (1 ≤ p.dual.q) :=
    ⟨p.dual.q_one_lt.le⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E _ _ _ r _ hrfin f hf
    exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_uniform_cell_average_contraction_and_tendsto a b hab
      Fact.out hrfin f hf
  · exact Wiener.Resolutivity.Dirichlet.rn147_dd12GraphFluxOperator_continuous hn p hD g
  · intro vSeq v hv
    let G := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphGradientTimeCLM p hD (a := a) (b := b)
    have hgrad : Tendsto (fun j => G (vSeq j)) atTop (𝓝 (G v)) :=
      (G.continuous.tendsto v).comp hv
    have hflux := Wiener.Resolutivity.Dirichlet.rn147_dd12FluxProfile_tendsto hn p hD g vSeq v hv
    have hcont := Wiener.Resolutivity.Dirichlet.rn147_dd12GraphFluxOperator_continuous hn p hD g
    have hB : Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphFluxOperator hn p hD g (vSeq j))
        atTop (𝓝 (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphFluxOperator hn p hD g v)) :=
      (Continuous.tendsto hcont v).comp hv
    refine ⟨hgrad, ?_, ?_, hflux, hB⟩
    · intro j
      have hid := Wiener.Resolutivity.Dirichlet.rn147_dd12FluxProfile_eq_pFluxLp_ae hn p
        (g + G (vSeq j))
      have hadd := Lp.coeFn_add g (G (vSeq j))
      filter_upwards [hid, hadd] with t hflux hadd
      exact hflux.trans (congrArg (PParabolic.Equation.Internal.pFluxLp p) hadd)
    · have hid := Wiener.Resolutivity.Dirichlet.rn147_dd12FluxProfile_eq_pFluxLp_ae hn p (g + G v)
      have hadd := Lp.coeFn_add g (G v)
      filter_upwards [hid, hadd] with t hflux hadd
      exact hflux.trans (congrArg (PParabolic.Equation.Internal.pFluxLp p) hadd)
  · intro v w
    have hm := Wiener.Resolutivity.Dirichlet.rn147_dd12GraphFluxOperator_monotone hn p hD g v w
    exact ⟨hm, integral_nonneg_of_ae hm⟩
  · intro v
    exact Wiener.Resolutivity.Dirichlet.dd12CellAverage_contract_and_tendsto a b hab p.q hpfin v
  · intro q
    exact (@PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_uniform_cell_average_contraction_and_tendsto
      (StrongDual ℝ (PParabolic.MixedGraph p hD))
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.rn147GraphDualNormedAddCommGroup p hD)
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.rn147GraphDualNormedSpace p hD)
      (inferInstance : CompleteSpace (StrongDual ℝ (PParabolic.MixedGraph p hD)))
      (q := p.dual.q) a b hab hdualFact.out hdualfin
      (fun t => q t) (Lp.memLp q)).2
  · intro v
    exact Wiener.Resolutivity.Dirichlet.rn147_dd12CompositionAverage_tendsto hn p hD hab g v

end Wiener.Resolutivity.Dirichlet
end
