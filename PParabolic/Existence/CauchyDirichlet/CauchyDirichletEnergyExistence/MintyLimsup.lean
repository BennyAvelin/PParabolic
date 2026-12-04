/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.FunctionSpaces.TimeDependent.AffineProfiles
import PParabolic.Existence.Rothe.Variational.EulerApproximationBounds
import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
import PParabolic.FunctionSpaces.ParabolicSobolev.BoundedOpenEnergyPath
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Unique
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
import PParabolic.Existence.Reaction.SupplementTesting.Rate
import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach
import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerSteps
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import Mathlib.Tactic
import PParabolic.Existence.CauchyDirichlet.GraphSpacePoincareAndShiftedFlux
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


open Filter
open scoped Topology

private theorem scalar_terminal_limsup (e q v : ℕ → ℝ) (Q V : ℝ)
    (hbound : ∀ j, e j ≤ q j - v j / 2)
    (hq : Tendsto q atTop (𝓝 Q))
    (hv : (V : EReal) ≤ liminf (fun j => (v j : EReal)) atTop) :
    limsup (fun j => (e j : EReal)) atTop ≤ ((Q - V / 2 : ℝ) : EReal) := by
  apply (Filter.limsup_le_iff).2
  intro y hy
  obtain ⟨r, hr, hry⟩ := EReal.exists_between_coe_real hy
  have hgap : Q - V / 2 < r := EReal.coe_lt_coe_iff.mp hr
  let eps : ℝ := (r - (Q - V / 2)) / 2
  have heps : 0 < eps := by dsimp [eps]; linarith
  have hq' : ∀ᶠ j in atTop, q j < Q + eps / 2 :=
    hq.eventually_lt_const (by linarith)
  have hv' : ∀ᶠ j in atTop, V - eps < v j := by
    have hv'' : ((V - eps : ℝ) : EReal) < liminf (fun j => (v j : EReal)) atTop :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hv
    filter_upwards [Filter.eventually_lt_of_lt_liminf hv''] with j hj
    exact EReal.coe_lt_coe_iff.mp hj
  filter_upwards [hq', hv'] with j hqj hvj
  have he : e j < r := by dsimp [eps] at *; linarith [hbound j]
  exact lt_trans (EReal.coe_lt_coe_iff.mpr he) hry


open MeasureTheory Set Wiener Wiener.Evolution Wiener.Resolutivity.Dirichlet
open scoped ENNReal

private theorem source_terminal_energy
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, PParabolic.FunctionSpaces.ValueLp D))
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hweak : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hzero : U (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0) :
    (1 / 2 : ℝ) * ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime hab)‖ ^ 2 =
      ∫ t, d t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  obtain ⟨W, hW, _⟩ := PParabolic.FunctionSpaces.Internal.Resolutivity.Dirichlet.sourceA3_bounded_open_parent hn p D hD hDb hab hu hd hweak
  have heq : W = U := PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hab W U (hW.1.symm.trans hrep)
  have he := hW.2.2 (PParabolic.FunctionSpaces.Evolution.initialTime hab) (PParabolic.FunctionSpaces.Evolution.terminalTime hab) hab.le
  rw [heq, hzero] at he
  have hs : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hab) (PParabolic.FunctionSpaces.Evolution.terminalTime hab) = univ := by
    ext t
    simp only [mem_univ, iff_true, PParabolic.FunctionSpaces.Internal.Evolution.timeSlice, mem_ofPred_eq, PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val, PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val]
    exact ⟨t.property.1, t.property.2.le⟩
  have hm : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) (PParabolic.FunctionSpaces.Evolution.terminalTime hab) = PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure, hs, Measure.restrict_univ]
  rw [hm] at he
  simpa using he


private theorem source_cell_average_strong
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : PParabolic.Exponent) {a b : ℝ} (hab : a < b) (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (K j)) atTop (𝓝 0))
    (f : PParabolic.FunctionSpaces.Evolution.Time a b → X) (hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    ∃ hQ : ∀ j, MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (hK j) f) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b),
      Tendsto (fun j => (hQ j).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (hK j) f))
        atTop (𝓝 (hf.toLp f)) := by
  classical
  let P : ℕ → PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition a b hab := fun j => {
    Cell := Fin (K j)
    left := fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (hK j) k.castSucc
    right := fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (hK j) k.succ
    positive := fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hab (hK j) k
    disjoint := by
      intro k l hkl
      apply Set.disjoint_left.mpr
      intro t hk hl
      exact hkl (((PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hab (hK j) t k).mpr hk).symm.trans
        ((PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hab (hK j) t l).mpr hl))
    cover := ae_of_all _ fun t => ⟨PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (hK j) t,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hab (hK j) t⟩ }
  have hlen (j : ℕ) (k : Fin (K j)) :
      PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length (P j) k = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (K j) :=
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hab (hK j) k
  have hmeshP (j : ℕ) : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh (P j) = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (K j) := by
    let : Nonempty (Fin (K j)) := ⟨⟨0, hK j⟩⟩
    change sSup (Set.range (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length (P j))) = _
    have he : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length (P j) = fun _ => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (K j) := funext (hlen j)
    rw [he, Set.range_const, csSup_singleton]
  have hmesh' : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh (P j)) atTop (𝓝 0) := by
    simpa only [hmeshP] using hmesh
  let hQ : ∀ j, MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (hK j) f) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    fun j => PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (hK j) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab (hK j) f) p.q
  refine ⟨hQ, ?_⟩
  obtain ⟨E, hE, _⟩ := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.existsUnique_interval_average_family
    (X := X) hab p.q (by simp [PParabolic.Exponent.q])
  have heq (j : ℕ) : E (P j) (hf.toLp f) =
      (hQ j).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (hK j) f) := by
    apply Lp.ext
    have hall := ae_all_iff.mpr fun k : Fin (K j) => (hE.2.1 (P j) (hf.toLp f) k).2.1
    filter_upwards [hall, (hQ j).coeFn_toLp] with t ht hQt
    rw [hQt]
    have hv := ht (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (hK j) t) (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hab (hK j) t)
    rw [hlen] at hv
    refine hv.trans ?_
    unfold PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage
    congr 1
    apply integral_congr_ae
    exact hf.coeFn_toLp.filter_mono (ae_mono Measure.restrict_le_self)
  have hlim := hE.2.2.2.2 ℕ atTop P hmesh' (hf.toLp f)
  simpa only [heq] using hlim

@[expose] public section

noncomputable section

instance _root_.PParabolic.Existence.Internal.dd12MintyGraphNormedAddCommGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

instance _root_.PParabolic.Existence.Internal.dd12MintyGraphNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

instance _root_.PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance

instance _root_.PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

private theorem source_forcing_memLp {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  obtain ⟨c, C, hc, hC, hdata⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_operator_data.{0} hn p
  exact (hdata D hD hDb a b F).2.2.2.1

private theorem source_average_weak_pairing
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : PParabolic.Exponent) {a b : ℝ} (hab : a < b) (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (K j)) atTop (𝓝 0))
    (f : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ X) (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (w : ℕ → PParabolic.FunctionSpaces.Evolution.Time a b → X) (hw : ∀ j, MemLp (w j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → X) (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : ∀ L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((hw j).toLp (w j))) atTop (𝓝 (L (hu.toLp u)))) :
    Tendsto (fun j => ∫ t, PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (hK j) f t (w j t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop (𝓝 (∫ t, f t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) := by
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  obtain ⟨hQ, hlim⟩ := source_cell_average_strong p.dual hab K hK hmesh f hf
  have ht := PParabolic.FunctionSpaces.Internal.BochnerFoundations.tendsto_dual_pairings (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) p.q p.dual.q
    (fun j => (hw j).toLp (w j)) (hu.toLp u)
    (fun j => (hQ j).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (hK j) f)) (hf.toLp f)
    (Or.inr ⟨hweak, hlim⟩)
  have he (j : ℕ) : (∫ t, (hQ j).toLp _ t ((hw j).toLp (w j) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t, PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (hK j) f t (w j t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    filter_upwards [(hQ j).coeFn_toLp, (hw j).coeFn_toLp] with t hq hw'
    rw [hq, hw']
  have he0 : (∫ t, (hf.toLp f) t ((hu.toLp u) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t, f t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hu.coeFn_toLp] with t hq hu'
    rw [hq, hu']
  simpa only [he, he0] using ht
private theorem source_forcing_pairing_limit
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (knots : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : ∀ L : StrongDual ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.zero_lt_succ (σ j))
        (fun k => knots (σ j) k.succ) p.q).toLp
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j))
            (fun k => knots (σ j) k.succ)))) atTop (𝓝 (L (hu.toLp u)))) :
    Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD) a b
        hab (σ j + 1) (Nat.zero_lt_succ (σ j))
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) t
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j))
          (fun k => knots (σ j) k.succ) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) := by
  have hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j + 1)) atTop (𝓝 0) :=
    (PParabolic.Existence.Internal.Evolution.tendsto_uniformStep_succ a b).comp hσ.tendsto_atTop
  exact @source_average_weak_pairing (PParabolic.MixedGraph p hD)
    (PParabolic.Existence.Internal.dd12MintyGraphNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphNormedSpace p hD)
    (inferInstance : CompleteSpace (PParabolic.MixedGraph p hD))
    p a b hab (fun j => σ j + 1) (fun j => Nat.zero_lt_succ (σ j)) hmesh
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) (source_forcing_memLp hn p hD hDb F)
    (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j))
      (fun k => knots (σ j) k.succ))
    (fun j => PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.zero_lt_succ (σ j)) _ p.q)
    u hu hweak
private theorem dual_balance_pairing
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (p : PParabolic.Exponent)
    {a b : ℝ} (u : PParabolic.FunctionSpaces.Evolution.Time a b → X) (d z q : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ X)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hz : MemLp z p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (heq : (fun t => d t + z t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] q) :
    (∫ t, q t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      (∫ t, d t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) + ∫ t, z t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  have hid := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd hu
  have hiz := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hz hu
  rw [← integral_add hid hiz]
  apply integral_congr_ae
  filter_upwards [heq] with t ht
  rw [← ht]
  rfl
private theorem energy_limsup_from_balance
    (e q v : ℕ → ℝ) (Q V B : ℝ)
    (hbound : ∀ j, e j ≤ q j - v j / 2)
    (hq : Tendsto q atTop (𝓝 Q))
    (hv : (V : EReal) ≤ liminf (fun j => (v j : EReal)) atTop)
    (hbalance : Q = V / 2 + B) :
    limsup (fun j => (e j : EReal)) atTop ≤ (B : EReal) := by
  have h := scalar_terminal_limsup e q v Q V hbound hq hv
  have he : Q - V / 2 = B := by linarith
  rw [he] at h
  exact h
private theorem actual_limsup_composition
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (knots : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (d flux : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, PParabolic.FunctionSpaces.ValueLp D))
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hflux : MemLp flux p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hderiv : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hzero : U (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0)
    (heq : (fun t => d t + flux t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F))
    (hweak : ∀ L : StrongDual ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.zero_lt_succ (σ j))
        (fun k => knots (σ j) k.succ) p.q).toLp
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j))
            (fun k => knots (σ j) k.succ)))) atTop (𝓝 (L (hu.toLp u))))
    (hterminal : ((‖U (PParabolic.FunctionSpaces.Evolution.terminalTime hab)‖ ^ 2 : ℝ) : EReal) ≤
      liminf (fun j => ((‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) (Fin.last (σ j + 1)))‖ ^ 2 : ℝ) : EReal)) atTop)
    (hm1 : ∀ j,
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
          (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD) a b
          hab (σ j + 1) (Nat.zero_lt_succ (σ j))
          (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j))
              (fun k => knots (σ j) k.succ) t)) t)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j))
          (fun k => knots (σ j) k.succ) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
          (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD) a b
          hab (σ j + 1) (Nat.zero_lt_succ (σ j)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) t)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j))
          (fun k => knots (σ j) k.succ) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) (Fin.last (σ j + 1)))‖ ^ 2 / 2) :
    limsup (fun j => ((∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD) a b
        hab (σ j + 1) (Nat.zero_lt_succ (σ j))
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j))
            (fun k => knots (σ j) k.succ) t)) t)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j))
        (fun k => knots (σ j) k.succ) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b : ℝ) : EReal)) atTop ≤
      ((∫ t, flux t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b : ℝ) : EReal) := by
  have hp := source_forcing_pairing_limit hn p hD hDb hab F knots σ hσ u hu hweak
  have henergy := source_terminal_energy hn p hD hDb hab u d U hu hd hrep hderiv hzero
  have hbalance := @dual_balance_pairing (PParabolic.MixedGraph p hD)
    (PParabolic.Existence.Internal.dd12MintyGraphNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphNormedSpace p hD) p a b u d flux
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) hu hd hflux heq
  apply energy_limsup_from_balance _ _ _ _ _ _ hm1 hp hterminal
  linarith

@[expose] public section

namespace Wiener.Resolutivity.Dirichlet

/-- The source terminal limsup bound, conditional on the complete weak-limit
and endpoint statements for the same Euler family and the knot-summed bound. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_source_limsup
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (knots : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD)
    (_hknots : ∀ N : ℕ, knots N 0 = 0 ∧ ∀ k : Fin (N + 1),
      let tau := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1)
      let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.succ)
      ∀ v : PParabolic.MixedGraph p hD,
      tau⁻¹ * PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots N k.succ - knots N k.castSucc)) v +
      tau⁻¹ * (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (knots N k.succ) v ∂μ) =
      tau⁻¹ * (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v ∂μ))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (d flux : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, PParabolic.FunctionSpaces.ValueLp D))
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hflux : MemLp flux p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak :
      (∀ L : StrongDual ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.zero_lt_succ (σ j))
          (fun k => knots (σ j) k.succ) p.q).toLp
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ)))) atTop (𝓝 (L (hu.toLp u)))) ∧
      (∃ (uhat : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
        (huhat : MemLp uhat p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        (∀ L : StrongDual ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
          Tendsto (fun j => L ((PParabolic.Existence.Internal.Evolution.memLp_affineProfile hab (Nat.zero_lt_succ (σ j))
            (knots (σ j)) p.q).toLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.zero_lt_succ (σ j)) (knots (σ j)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))) atTop (𝓝 (L (huhat.toLp uhat)))) ∧
        huhat.toLp uhat = hu.toLp u) ∧
      (∃ hdn : ∀ j, MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) k.succ - knots (σ j) k.castSucc)))) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b),
        ∀ L : StrongDual ℝ (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
          Tendsto (fun j => L ((hdn j).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) k.succ - knots (σ j) k.castSucc)))))) atTop (𝓝 (L (hd.toLp d)))) ∧
      (∃ hbn : ∀ j, MemLp (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD) a b hab (σ j + 1) (Nat.zero_lt_succ (σ j)) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t))) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b),
        ∀ L : StrongDual ℝ (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
          Tendsto (fun j => L ((hbn j).toLp (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD) a b hab (σ j + 1) (Nat.zero_lt_succ (σ j)) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t))))) atTop (𝓝 (L (hflux.toLp flux)))) ∧
      (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
      ((fun t => d t + flux t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F)))
    (hendpoint :
      ((fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
      U (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0 ∧
      (∀ (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (v : PParabolic.MixedGraph p hD),
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
          (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.zero_lt_succ (σ j)) (knots (σ j)) t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
        ∫ τ, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) k.succ - knots (σ j) k.castSucc)))) τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) ∧
      (∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (v : PParabolic.MixedGraph p hD),
        Tendsto (fun j => ∫ τ, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j))
          (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) k.succ - knots (σ j) k.castSucc)))) τ v
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) atTop
          (𝓝 (∫ τ, d τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t))) ∧
      (∀ L : StrongDual ℝ (PParabolic.FunctionSpaces.ValueLp D),
        Tendsto (fun j => L (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) (Fin.last (σ j + 1))))) atTop (𝓝 (L (U (PParabolic.FunctionSpaces.Evolution.terminalTime hab))))) ∧
      ((‖U (PParabolic.FunctionSpaces.Evolution.terminalTime hab)‖ ^ 2 : ℝ) : EReal) ≤
        liminf (fun j => ((‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) (Fin.last (σ j + 1)))‖ ^ 2 : ℝ) : EReal)) atTop)
    (hm1 : ∀ N : ℕ, (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD) a b hab (N + 1) (Nat.zero_lt_succ (N)) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (N)) (fun k => knots (N) k.succ) t))) t (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (N)) (fun k => knots (N) k.succ) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD) a b hab (N + 1) (Nat.zero_lt_succ (N)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F)) t (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (N)) (fun k => knots (N) k.succ) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) - ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (N) (Fin.last (N + 1)))‖ ^ 2 / 2) :
    (Tendsto (fun j => (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD) a b hab (σ j + 1) (Nat.zero_lt_succ (σ j)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F)) t (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop
       (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) ∧
    (limsup (fun j => (((∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD) a b hab (σ j + 1) (Nat.zero_lt_succ (σ j)) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t))) t (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) : ℝ) : EReal)) atTop ≤
      ((∫ t, flux t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b : ℝ) : EReal)) := by
  constructor
  · exact source_forcing_pairing_limit hn p hD hDb hab F knots σ hσ u hu hweak.1
  · exact actual_limsup_composition hn p hD hDb hab F knots σ hσ u d flux U hu hd hflux
      hendpoint.1 hweak.2.2.2.2.1 hendpoint.2.1 hweak.2.2.2.2.2 hweak.1
      hendpoint.2.2.2.2.2 (fun j => hm1 (σ j))

end Wiener.Resolutivity.Dirichlet
end
