/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Nemytskii
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Uniform cell averages of strongly convergent time-space profiles. -/
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

private theorem dd12_moving_intervalAverageProfile_sub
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

private theorem dd12_moving_intervalAverageProfile_congr_ae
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

private theorem dd12_movingCellAverage_contract_and_tendsto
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

private theorem dd12_movingCellAverage_coeFn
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

private theorem dd12_movingCellAverage_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (hab : a < b) (r : ℝ≥0∞) [Fact (1 ≤ r)] (hrfin : r ≠ ∞)
    (j : ℕ) (f h : Lp E r (volume.restrict (Set.Ioc a b))) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j (f - h) =
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j f - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j h := by
  apply Lp.ext
  have hf := (Lp.memLp f)
  have hh := (Lp.memLp h)
  have hsub := dd12_moving_intervalAverageProfile_sub a b hab r j hf hh
  have hcoe_f := dd12_movingCellAverage_coeFn a b hab r hrfin j f
  have hcoe_h := dd12_movingCellAverage_coeFn a b hab r hrfin j h
  have hcoe_sub := dd12_movingCellAverage_coeFn a b hab r hrfin j (f - h)
  filter_upwards [hcoe_f, hcoe_h, hcoe_sub,
    Lp.coeFn_sub (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j f)
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j h)] with t h1 h2 h3 h4
  rw [h3, h4]
  simp only [Pi.sub_apply]
  rw [h1, h2]
  have hcongr := dd12_moving_intervalAverageProfile_congr_ae a b hab j
    (Lp.coeFn_sub f h)
  change PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (j + 1) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j)
      (fun s => (f - h) s) t =
    PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (j + 1) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j)
      (fun s => f s) t -
    PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (j + 1) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j)
      (fun s => h s) t
  rw [hcongr]
  exact congrArg (fun F : ℝ → E => F t) hsub


/-- Averaging along the same refinements preserves a strong Bochner limit. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_movingCellAverage_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (hrfin : r ≠ ∞)
    (f : ℕ → Lp E r (volume.restrict (Ioc a b)))
    (u : Lp E r (volume.restrict (Ioc a b)))
    (hf : Tendsto f atTop (𝓝 u)) :
    Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j (f j)) atTop (𝓝 u) := by
  have hu := (Wiener.Resolutivity.Dirichlet.dd12_movingCellAverage_contract_and_tendsto a b hab r hrfin u).2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hf) (ε / 2) (half_pos hε),
    (Metric.tendsto_nhds.mp hu) (ε / 2) (half_pos hε)] with j hj hj'
  rw [dist_eq_norm] at hj hj' ⊢
  have hc := (Wiener.Resolutivity.Dirichlet.dd12_movingCellAverage_contract_and_tendsto a b hab r hrfin (f j - u)).1 j
  rw [Wiener.Resolutivity.Dirichlet.dd12_movingCellAverage_sub a b hab r hrfin j (f j) u] at hc
  have ht := norm_add_le
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j (f j) - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j u)
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j u - u)
  have heq : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j (f j) -
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j u +
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j u - u) =
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab r hrfin j (f j) - u := by abel
  rw [heq] at ht
  linarith only [hc, ht, hj, hj']
end Wiener.Resolutivity.Dirichlet
end
