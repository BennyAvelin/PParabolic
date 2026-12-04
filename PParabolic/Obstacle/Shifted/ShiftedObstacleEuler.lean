/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.Extract
public import PParabolic.Obstacle.Shifted.EulerQIntegral
import PParabolic.Obstacle.Shifted.EulerQSourceBound
import PParabolic.Obstacle.Shifted.EulerSourceNorms
import PParabolic.Obstacle.Shifted.EulerEnergyCore
import PParabolic.Obstacle.Shifted.EulerErrorLp
import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.ScalarBudget
public import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.Types
import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.UniformBoundsFromSelections
import PParabolic.Obstacle.Shifted.EulerUniqueSteps
import PParabolic.Obstacle.Shifted.EulerInterpolants
import PParabolic.Obstacle.Shifted.EulerFieldRepresentatives
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn142yGraphAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn142yGraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn142yDualAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d

/-- The source forcing integral is controlled by the original bounded datum. -/
private theorem cDataEulerQ_integral_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
    (d.T ^ (1 / p.dual.q.toReal) *
      ((volume d.D).toReal ^ (1 / (2 : ℝ)) * ‖d.q‖)) ^ p.conjugate := by
  rw [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerQ_integral_identity d]
  exact Real.rpow_le_rpow (norm_nonneg _) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerQSource_norm_bound d)
    (by simpa only [PParabolic.Exponent.dual_val] using p.dual.pos.le)
/-- The forcing budget is fixed by the source domain, time and bounded datum. -/
private theorem cDataEulerQ_integral_bound_of_source {n : ℕ} {p : PParabolic.Exponent}
    (center : PParabolic.Space n) (radius T Q : ℝ) (d : PParabolic.ShiftedObstacleData n p)
    (hc : d.center = center) (hr : d.radius = radius) (ht : d.T = T)
    (hq : ‖d.q‖ = Q) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
    (T ^ (1 / p.dual.q.toReal) *
      ((volume (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius)).toReal ^ (1 / (2 : ℝ)) * Q)) ^ p.conjugate := by
  have h := cDataEulerQ_integral_bound d
  simpa only [PParabolic.ShiftedObstacleData.D, hc, hr, ht, hq] using h
private theorem hatPathId {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V)
    (f : ℝ → d.V) (hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hfeq : ∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      f t.val = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6HatPathID d N hN u (hf.toLp f) := by
  constructor
  have hm : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ Set.Ioo (0 : ℝ) d.T :=
    self_mem_ae_restrict measurableSet_Ioo
  filter_upwards [hf.coeFn_toLp, hm] with t ht hmem
  rw [ht, hfeq ⟨t, hmem⟩]
  exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerHatPath_eq_graphAffine d N hN u ⟨t, hmem⟩).symm
private theorem barPathId {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V)
    (hb : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T)) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6BarPathID d N hN u (hb.toLp _) := ⟨hb.coeFn_toLp⟩
private theorem graphPathRepresentatives {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V)
    (hb : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (f : ℝ → d.V) (hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hfeq : ∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      f t.val = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) :
    ∃ (barX hatX : d.X), PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6BarPathID d N hN u barX ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6HatPathID d N hN u hatX ∧
      barX = hb.toLp _ ∧ hatX = hf.toLp f := by
  exact ⟨hb.toLp _, hf.toLp f, barPathId d N hN u hb,
    hatPathId d N hN u f hf hfeq, rfl, rfl⟩
private theorem errorOutput {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerErrorOutput d N hN u) := by
  let f := fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t -
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t)
  let hf := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerError_memLp d N hN u
  have hp : (hf.toLp f : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] f := hf.coeFn_toLp
  have he : ‖hf.toLp f‖ ^ 2 = (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3) *
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6KnotIncrements d N u := by
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerError_norm_sq d N hN u
  exact ⟨⟨hf.toLp f, hp, he⟩⟩
private theorem fluxOutput {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (CI : ℝ)
    (dual : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerDualOutput d epsilon he N hN u)
    (hf : MemLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux d N hN u) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hbound : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualNorm d dual.b.value +
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualNorm d dual.dOutput.value +
        ‖hf.toLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux d N hN u)‖ ≤ CI) :
    Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerFluxOutput d epsilon he N hN u CI dual) :=
  ⟨⟨hf.toLp _, hf.coeFn_toLp, hbound⟩⟩
private theorem derivativeDecomposition {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (hu : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN u) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement d) t -
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) t) := by
  have hm : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ Set.Ioo (0 : ℝ) d.T :=
    self_mem_ae_restrict measurableSet_Ioo
  filter_upwards [hm] with t ht
  let tt : Set.Ioc (0 : ℝ) d.T := ⟨t, ht.1, ht.2.le⟩
  have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDerivativeIdentity d epsilon he N hN u hu.cell_eq tt
  exact h
private theorem dualOutput {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (hu : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN u)
    (hb : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hd : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) :
    ∃ dual : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerDualOutput d epsilon he N hN u,
      dual.b.value = hb.toLp _ ∧ dual.dOutput.value = hd.toLp _ := by
  let b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerBPathOutput d epsilon he N hN u := ⟨hb.toLp _, hb.coeFn_toLp⟩
  let dd : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerDPathOutput d epsilon he N hN u := ⟨hd.toLp _, hd.coeFn_toLp⟩
  have hdecomp := derivativeDecomposition d epsilon he N hN u hu
  have hp : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualToFun d dd.value =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement d) t -
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) t) :=
    dd.stepPath.trans hdecomp
  exact ⟨⟨b, dd, ⟨hp⟩⟩, rfl, rfl⟩
private theorem fluxStageOne {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (hu : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN u)
    (CI : ℝ)
    (hb : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hd : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hf : MemLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux d N hN u) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hbound : ‖hb.toLp _‖ + ‖hd.toLp _‖ + ‖hf.toLp _‖ ≤ CI) :
    Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerInterpolantFluxOutput d epsilon he N hN u CI) := by
  let hex := dualOutput d epsilon he N hN u hu hb hd
  let dual := Classical.choose hex
  have hdual := Classical.choose_spec hex
  have hnorm : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualNorm d dual.b.value +
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualNorm d dual.dOutput.value + ‖hf.toLp _‖ ≤ CI := by
    rw [hdual.1, hdual.2]
    exact hbound
  let fl := Classical.choice (fluxOutput d epsilon he N hN u CI dual hf hnorm)
  let err := Classical.choice (errorOutput d N hN u)
  exact ⟨⟨dual, fl, err⟩⟩
private theorem twoGraphNorms {E : Type*} [NormedAddCommGroup E]
    (r W : ℝ) (hr : 0 < r) (hW : 0 ≤ W) (x y : E)
    (hx : ‖x‖ ≤ W ^ (1 / r)) (hy : ‖y‖ ≤ W ^ (1 / r)) :
    ‖x‖ ^ r + ‖y‖ ^ r ≤ 2 * W := by
  have h1 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6_rpow_of_root_bound r W ‖x‖ hr hW (norm_nonneg _) hx
  have h2 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6_rpow_of_root_bound r W ‖y‖ hr hW (norm_nonneg _) hy
  rw [two_mul]
  exact add_le_add h1 h2
private theorem graphNormBudget {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (x y : d.X) (W : ℝ) (hW : 0 ≤ W)
    (hx : ‖x‖ ≤ W ^ (1 / p.val)) (hy : ‖y‖ ≤ W ^ (1 / p.val)) :
    ‖x‖ ^ p.val + ‖y‖ ^ p.val ≤ 2 * W := by
  exact twoGraphNorms p.val W p.pos hW x y hx hy
private theorem graphPathFromSource {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (W : ℝ) (hW : 0 ≤ W)
    (hb : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hbn : ‖hb.toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u)‖ ≤ W ^ (1 / p.val))
    (f : ℝ → d.V) (hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hfeq : ∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      f t.val = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hfn : ‖hf.toLp f‖ ≤ W ^ (1 / p.val)) :
    ∃ (barX hatX : d.X), PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6BarPathID d N hN u barX ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6HatPathID d N hN u hatX ∧
      ‖barX‖ ^ p.val + ‖hatX‖ ^ p.val ≤ 2 * W := by
  let barX : d.X := hb.toLp _
  let hatX : d.X := hf.toLp f
  have hbar : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6BarPathID d N hN u barX := barPathId d N hN u hb
  have hhat : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6HatPathID d N hN u hatX := hatPathId d N hN u f hf hfeq
  have hnorm : ‖barX‖ ^ p.val + ‖hatX‖ ^ p.val ≤ 2 * W :=
    graphNormBudget d barX hatX W hW hbn hfn
  exact ⟨barX, hatX, hbar, hhat, hnorm⟩
private def SelectionData {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (CI : ℝ) : Prop :=
  ∃ u : Fin (N+1) → d.V, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN u ∧
    (∃ (barX hatX : d.X), PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6BarPathID d N hN u barX ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6HatPathID d N hN u hatX ∧ ‖barX‖ ^ p.val + ‖hatX‖ ^ p.val ≤ CI) ∧
    Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerInterpolantFluxOutput d epsilon he N hN u CI)

private theorem selectionTransfer {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (CI : ℝ)
    (u : Fin (N+1) → d.V) (hu : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN u)
    (hs : SelectionData d epsilon he N hN CI) :
    (∃ (barX hatX : d.X), PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6BarPathID d N hN u barX ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6HatPathID d N hN u hatX ∧ ‖barX‖ ^ p.val + ‖hatX‖ ^ p.val ≤ CI) ∧
    Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerInterpolantFluxOutput d epsilon he N hN u CI) := by
  obtain ⟨v, hv, hp, hf⟩ := hs
  have hz : u 0 = v 0 := hu.initial_eq.trans hv.initial_eq.symm
  have huv : u = v := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEuler_family_unique d epsilon he N hN u v hz hu.cell_eq hv.cell_eq
  subst v
  exact ⟨hp, hf⟩

private noncomputable def witnessOfSelections {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p) (CI : ℝ)
    (h : ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
      SelectionData d epsilon he N hN CI) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerInterpolantWitness p d CI where
  pathStage := ⟨fun epsilon he N hN u hu =>
    (selectionTransfer d epsilon he N hN CI u hu (h epsilon he N hN)).1⟩
  fluxStage := ⟨fun epsilon he N hN u hu _barX _hatX _hbar _hhat =>
    Classical.choice (selectionTransfer d epsilon he N hN CI u hu (h epsilon he N hN)).2⟩
private theorem selectionFromComponents {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (hu : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN u)
    (W CI : ℝ) (hW : 0 ≤ W) (hWC : 2 * W ≤ CI)
    (hbar : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hbarNorm : ‖hbar.toLp _‖ ≤ W ^ (1 / p.val))
    (f : ℝ → d.V) (hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hfEq : ∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      f t.val = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hfNorm : ‖hf.toLp f‖ ≤ W ^ (1 / p.val))
    (hb : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hd : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hflux : MemLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux d N hN u) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hNorm : ‖hb.toLp _‖ + ‖hd.toLp _‖ + ‖hflux.toLp _‖ ≤ CI) :
    SelectionData d epsilon he N hN CI := by
  obtain ⟨barX, hatX, hbarId, hhatId, hgraph⟩ :=
    graphPathFromSource d N hN u W hW hbar hbarNorm f hf hfEq hfNorm
  have hstage := fluxStageOne d epsilon he N hN u hu CI hb hd hflux hNorm
  exact ⟨u, hu, ⟨barX, hatX, hbarId, hhatId, hgraph.trans hWC⟩, hstage⟩
private theorem selectionFromBudgets {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (hu : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN u)
    (W CI BB DD FF : ℝ) (hW : 0 ≤ W) (hWC : 2 * W ≤ CI)
    (hSum : BB ^ (1 / p.conjugate) + DD ^ (1 / p.conjugate) +
      FF ^ (1 / p.conjugate) ≤ CI)
    (hbar : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hbarNorm : ‖hbar.toLp _‖ ≤ W ^ (1 / p.val))
    (f : ℝ → d.V) (hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hfEq : ∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      f t.val = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hfNorm : ‖hf.toLp f‖ ≤ W ^ (1 / p.val))
    (hb : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) (hbNorm : ‖hb.toLp _‖ ≤ BB ^ (1 / p.conjugate))
    (hd : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hdNorm : ‖hd.toLp _‖ ≤ DD ^ (1 / p.conjugate))
    (hflux : MemLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux d N hN u) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hfluxNorm : ‖hflux.toLp _‖ ≤ FF ^ (1 / p.conjugate)) :
    SelectionData d epsilon he N hN CI := by
  have hNorm : ‖hb.toLp _‖ + ‖hd.toLp _‖ + ‖hflux.toLp _‖ ≤ CI :=
    (add_le_add (add_le_add hbNorm hdNorm) hfluxNorm).trans hSum
  exact selectionFromComponents d epsilon he N hN u hu W CI hW hWC
    hbar hbarNorm f hf hfEq hfNorm hb hd hflux hNorm

private theorem derivativeScalarBound (q a Q F S x : ℝ)
    (hq : 0 < q) (ha : 0 ≤ a) (hF : 0 ≤ F) (hS : 0 ≤ S) (haQ : a ≤ Q)
    (hx : x ≤ ((2 : ℝ) ^ q * (a + F * S)) ^ (1 / q)) :
    x ≤ ((2 : ℝ) ^ q * (Q + F * S)) ^ (1 / q) := by
  have hbase : 0 ≤ (2 : ℝ) ^ q * (a + F * S) := by positivity
  have hcmp : (2 : ℝ) ^ q * (a + F * S) ≤ (2 : ℝ) ^ q * (Q + F * S) :=
    mul_le_mul_of_nonneg_left (add_le_add haQ (le_refl (F * S))) (Real.rpow_nonneg (by norm_num) _)
  exact hx.trans (Real.rpow_le_rpow hbase hcmp (by positivity))
private theorem selectionFromRaw {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (hu : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN u)
    (W CI BB F FF QI : ℝ) (hW : 0 ≤ W) (hF : 0 ≤ F)
    (hWC : 2 * W ≤ CI) (hSum : BB ^ (1 / p.conjugate) +
      ((2 : ℝ) ^ p.conjugate * (QI + F * (d.T + W))) ^ (1 / p.conjugate) +
      FF ^ (1 / p.conjugate) ≤ CI)
    (hQ : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ QI)
    (hbar : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hbarNorm : ‖hbar.toLp _‖ ≤ W ^ (1 / p.val))
    (f : ℝ → d.V) (hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hfEq : ∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      f t.val = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hfNorm : ‖hf.toLp f‖ ≤ W ^ (1 / p.val))
    (hb : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) (hbNorm : ‖hb.toLp _‖ ≤ BB ^ (1 / p.conjugate))
    (hd : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hdNorm : ‖hd.toLp _‖ ≤ ((2 : ℝ) ^ p.conjugate *
      ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) + F * (d.T + W))) ^ (1 / p.conjugate))
    (hflux : MemLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux d N hN u) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hfluxInt : (∫ y, ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux d N hN u y‖ ^ p.conjugate ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ FF) :
    SelectionData d epsilon he N hN CI := by
  have hqi : 0 ≤ (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hp : 0 < p.conjugate := by simpa only [PParabolic.Exponent.dual_val] using p.dual.pos
  have hd' := derivativeScalarBound p.conjugate _ QI F (d.T + W) ‖hd.toLp _‖
    hp hqi hF (add_nonneg d.T_pos.le hW) hQ hdNorm
  have hfluxNorm := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerFluxRepresentative d N hN u FF hflux hfluxInt
  exact selectionFromBudgets d epsilon he N hN u hu W CI BB
    ((2 : ℝ) ^ p.conjugate * (QI + F * (d.T + W))) FF hW hWC hSum
    hbar hbarNorm f hf hfEq hfNorm hb hbNorm hd hd' hflux hfluxNorm
private abbrev SourceSelectionsType (p : PParabolic.Exponent) {n : ℕ} (_hn : 1 ≤ n)
    (center : PParabolic.Space n) (radius T : ℝ) (_hT : 0 < T)
    (aQ : {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T} → PParabolic.HilbertVec n)
    (delta : NNReal) (qNorm hNorm : ℝ) : Prop :=
    ∃ CI : ℝ, 0 ≤ CI ∧ ∀ (d : PParabolic.ShiftedObstacleData n p),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6DataMatch p center radius T aQ delta qNorm hNorm d →
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
        SelectionData d epsilon he N hN CI

private theorem sourceSelections (p : PParabolic.Exponent) {n : ℕ} (hn : 1 ≤ n)
    (center : PParabolic.Space n) (radius T : ℝ) (hT : 0 < T)
    (aQ : {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T} → PParabolic.HilbertVec n)
    (delta : NNReal) (qNorm hNorm : ℝ) :
    SourceSelectionsType p hn center radius T hT aQ delta qNorm hNorm := by
  let hnode := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6ExtractEuler p
  let cp := Classical.choose hnode
  let hnode1 := Classical.choose_spec hnode
  have hcp : 0 < cp := hnode1.1
  let A := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceCoefficientBound center radius T aQ
  have hA : 0 ≤ A := le_max_left _ _
  have hdelta : 0 ≤ (delta : ℝ) := NNReal.coe_nonneg delta
  have hH : 0 ≤ max 0 hNorm := le_max_left _ _
  obtain ⟨K, B, C, D, F, J, hK, hB, hC, hD, hF, hJ, hfamily⟩ :=
    hnode1.2 hn center radius A delta (max 0 hNorm) qNorm hA hdelta hH
  let W : ℝ := C * ((T * (B + K)) / (cp / 2) +
    T * (2 * (T * (B + K))) ^ (p.val / 2))
  let QI : ℝ := (T ^ (1 / p.dual.q.toReal) *
    ((volume (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius)).toReal ^ (1 / (2 : ℝ)) * max 0 qNorm)) ^ p.conjugate
  let BB : ℝ := D * (T + W)
  let DD : ℝ := (2 : ℝ) ^ p.conjugate * (QI + F * (T + W))
  let FF : ℝ := J * (T + W)
  let CI : ℝ := 2 * W + BB ^ (1 / p.conjugate) + DD ^ (1 / p.conjugate) + FF ^ (1 / p.conjugate)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hQI : 0 ≤ QI := by dsimp only [QI]; positivity
  have hBB : 0 ≤ BB := by dsimp only [BB]; positivity
  have hDD : 0 ≤ DD := by dsimp only [DD]; positivity
  have hFF : 0 ≤ FF := by dsimp only [FF]; positivity
  have hCI : 0 ≤ CI := by dsimp only [CI]; positivity
  refine ⟨CI, hCI, ?_⟩
  intro d hd epsilon he N hN
  have ha : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ A :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceCoefficientBound_valid center radius T aQ d hd.center_eq hd.radius_eq hd.time_eq hd.coefficient_eq
  have hdel : (d.delta : ℝ) ≤ (delta : ℝ) := le_of_eq (congrArg (fun x : NNReal => (x : ℝ)) hd.delta_eq)
  have hhn : ‖(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)‖ ≤ max 0 hNorm :=
    (le_of_eq hd.h_norm_eq).trans (le_max_right _ _)
  have hqn : ‖d.q‖ ≤ qNorm := le_of_eq hd.q_norm_eq
  have hs := hfamily d hd.center_eq hd.radius_eq hdel ha hhn hqn epsilon he N hN
  obtain ⟨u, h0, hstep, hbGraph, hhatGraph, hflux, hfluxInt, hbDual, hderDual⟩ := hs
  have hu : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN u := ⟨h0, hstep⟩
  have hq := cDataEulerQ_integral_bound_of_source center radius T qNorm d
    hd.center_eq hd.radius_eq hd.time_eq hd.q_norm_eq
  have hq0 : 0 ≤ qNorm := hd.q_norm_eq ▸ norm_nonneg d.q
  have hqI : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ QI := by
    simpa only [QI, max_eq_right hq0] using hq
  obtain ⟨hbar, hbarNorm⟩ := hbGraph
  obtain ⟨f, hf, hfEq, hfNorm⟩ := hhatGraph
  obtain ⟨hb, hbNorm⟩ := hbDual
  obtain ⟨hder, hderNorm⟩ := hderDual
  clear h0 hstep hfamily
  have hWtime : C * ((d.T * (B + K)) / (cp / 2) +
      d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) = W :=
    congrArg (fun t : ℝ => C * ((t * (B + K)) / (cp / 2) +
      t * (2 * (t * (B + K))) ^ (p.val / 2))) hd.time_eq
  have hTplus : d.T + W = T + W := congrArg (fun t : ℝ => t + W) hd.time_eq
  have hbarNorm' : ‖hbar.toLp _‖ ≤ W ^ (1 / p.val) :=
    hbarNorm.trans_eq (congrArg (fun w : ℝ => w ^ (1 / p.val)) hWtime)
  have hfNorm' : ‖hf.toLp f‖ ≤ W ^ (1 / p.val) :=
    hfNorm.trans_eq (congrArg (fun w : ℝ => w ^ (1 / p.val)) hWtime)
  have hfluxRhs : J * (d.T + C * ((d.T * (B + K)) / (cp / 2) +
      d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))) = FF := by
    rw [hWtime, hTplus]
  have hfluxInt' : (∫ y, ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux d N hN u y‖ ^ p.conjugate
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ FF := hfluxInt.trans_eq hfluxRhs
  have hbRhs : (D * (d.T + C * ((d.T * (B + K)) / (cp / 2) +
      d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)))) ^ (1 / p.conjugate) =
      BB ^ (1 / p.conjugate) := by
    rw [hWtime, hTplus]
  have hbNorm' : ‖hb.toLp _‖ ≤ BB ^ (1 / p.conjugate) := hbNorm.trans_eq hbRhs
  have hderRhs : ((2 : ℝ) ^ p.conjugate *
      ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) + F * (d.T +
          C * ((d.T * (B + K)) / (cp / 2) + d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))))) ^
        (1 / p.conjugate) = ((2 : ℝ) ^ p.conjugate *
      ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) + F * (d.T + W))) ^ (1 / p.conjugate) :=
    congrArg (fun w : ℝ => ((2 : ℝ) ^ p.conjugate *
      ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) + F * (d.T + w))) ^ (1 / p.conjugate)) hWtime
  have hderNorm' := hderNorm.trans_eq hderRhs
  have hWC : 2 * W ≤ CI := by
    dsimp only [CI]
    have h1 : 0 ≤ BB ^ (1 / p.conjugate) := Real.rpow_nonneg hBB _
    have h2 : 0 ≤ DD ^ (1 / p.conjugate) := Real.rpow_nonneg hDD _
    have h3 : 0 ≤ FF ^ (1 / p.conjugate) := Real.rpow_nonneg hFF _
    linarith only [h1, h2, h3]
  have hSum : BB ^ (1 / p.conjugate) +
      ((2 : ℝ) ^ p.conjugate * (QI + F * (d.T + W))) ^ (1 / p.conjugate) +
      FF ^ (1 / p.conjugate) ≤ CI := by
    rw [hTplus]
    dsimp only [CI, DD]
    have hz : 0 ≤ 2 * W := by positivity
    linarith only [hz]
  exact selectionFromRaw d epsilon he N hN u hu W CI BB F FF QI hW hF hWC hSum hqI
    hbar hbarNorm' f hf hfEq hfNorm' hb hbNorm' hder hderNorm' hflux hfluxInt'
private theorem cDataEulerC6_scale_bound {S CE CI tau : ℝ}
    (hS : S ≤ CE) (hCE : 0 ≤ CE) (hCI : 0 ≤ CI) (htau : 0 < tau) :
    (tau / 3) * S ≤ (CE + CI) * tau := by
  have hfac : 0 ≤ tau / 3 := div_nonneg htau.le (by norm_num)
  have hScaled := mul_le_mul_of_nonneg_left hS hfac
  calc
    (tau / 3) * S ≤ (tau / 3) * CE := hScaled
    _ = (CE * tau) / 3 := by ring
    _ ≤ CE * tau := div_le_self (mul_nonneg hCE htau.le) (by norm_num)
    _ ≤ (CE + CI) * tau := by
      have hCIprod : 0 ≤ CI * tau := mul_nonneg hCI htau.le
      nlinarith

private theorem cDataEuler_c6_pack {n : ℕ} {p : PParabolic.Exponent}
    (HInclusion : ∀ (d : PParabolic.ShiftedObstacleData n p), d.V → PParabolic.FunctionSpaces.ValueLp d.D)
    (EulerRelation : ∀ (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (_he : 0 < epsilon)
      (N : ℕ) (_hN : 1 ≤ N) (_u : Fin (N + 1) → d.V), Prop)
    (BarPathID : ∀ (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (_hN : 1 ≤ N)
      (_u : Fin (N + 1) → d.V), d.X → Prop)
    (HatPathID : ∀ (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (_hN : 1 ≤ N)
      (_u : Fin (N + 1) → d.V), d.X → Prop)
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (CE CI : ℝ)
    (u : Fin (N + 1) → d.V) (barX hatX : d.X) (bN dN : d.XStar)
    (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (err : Lp (PParabolic.FunctionSpaces.ValueLp d.D) 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hu : EulerRelation d epsilon he N hN u)
    (hbar : BarPathID d N hN u barX) (hhat : HatPathID d N hN u hatX)
    (hb : (bN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u))
    (hd : (dN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u)
    (hflux : (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux d N hN u)
    (herr : (err : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t -
        HInclusion d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t)))
    (hCE : 0 ≤ CE) (hCI : 0 ≤ CI)
    (hEnergy : Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
        (fun k : Fin N => ‖HInclusion d (u k.succ)‖ ^ 2) +
      ∑ k : Fin N, ‖HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 +
      Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ CE + CI)
    (hSum : ∑ k : Fin N,
      ‖HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ≤ CE)
    (hInterpolantBound : ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ CI)
    (hErrorEq : ‖err‖ ^ 2 = (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3) *
      ∑ k : Fin N, ‖HInclusion d (u k.succ - u k.castSucc)‖ ^ 2) :
    ∃ (u : Fin (N + 1) → d.V) (barX hatX : d.X) (bN dN : d.XStar)
      (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (err : Lp (PParabolic.FunctionSpaces.ValueLp d.D) 2 (PParabolic.FunctionSpaces.timeMeasure d.T)),
      EulerRelation d epsilon he N hN u ∧
      BarPathID d N hN u barX ∧
      HatPathID d N hN u hatX ∧
      (bN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) ∧
      (dN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u ∧
      (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux d N hN u ∧
      (err : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t -
          HInclusion d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t)) ∧
      (Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
          (fun k : Fin N => ‖HInclusion d (u k.succ)‖ ^ 2) +
        ∑ k : Fin N, ‖HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 +
        Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ CE + CI) ∧
      ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ CE + CI ∧
      ‖err‖ ^ 2 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3) *
        ∑ k : Fin N, ‖HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ∧
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3) *
        ∑ k : Fin N, ‖HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ≤
          (CE + CI) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := by
  have htau : 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN :=
    div_pos d.T_pos (by exact_mod_cast hN)
  have hLast := cDataEulerC6_scale_bound hSum hCE hCI htau
  refine ⟨u, barX, hatX, bN, dN, flux, err,
    hu, hbar, hhat, hb, hd, hflux, herr, ?_, ?_, ?_, ?_⟩
  · exact hEnergy
  · calc
      ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ CI := hInterpolantBound
      _ ≤ CE + CI := le_add_of_nonneg_left hCE
  · exact hErrorEq.le
  · exact hLast

private structure CDataEulerC6At {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p)
    (HInclusion : d.V → PParabolic.FunctionSpaces.ValueLp d.D)
    (EulerRelation : ∀ (epsilon : ℝ) (_he : 0 < epsilon)
      (N : ℕ) (_hN : 1 ≤ N) (_u : Fin (N + 1) → d.V), Prop)
    (BarPathID : ∀ (N : ℕ) (_hN : 1 ≤ N)
      (_u : Fin (N + 1) → d.V), d.X → Prop)
    (HatPathID : ∀ (N : ℕ) (_hN : 1 ≤ N)
      (_u : Fin (N + 1) → d.V), d.X → Prop)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (C : ℝ) : Prop where
  source_at :
          ∃ (u : Fin (N + 1) → d.V) (barX hatX : d.X)
            (bN dN : d.XStar)
            (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
            (err : Lp (PParabolic.FunctionSpaces.ValueLp d.D) 2 (PParabolic.FunctionSpaces.timeMeasure d.T)),
            EulerRelation epsilon he N hN u ∧
            BarPathID N hN u barX ∧
            HatPathID N hN u hatX ∧
            (bN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) ∧
            (dN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u ∧
            (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
              PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux d N hN u ∧
            (err : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
              (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t -
                HInclusion (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t)) ∧
            Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
                (fun k : Fin N => ‖HInclusion (u k.succ)‖ ^ 2) +
              ∑ k : Fin N,
                ‖HInclusion (u k.succ - u k.castSucc)‖ ^ 2 +
              Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ C ∧
            ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ C ∧
            ‖err‖ ^ 2 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3) *
                ∑ k : Fin N,
                  ‖HInclusion (u k.succ - u k.castSucc)‖ ^ 2 ∧
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3) *
                ∑ k : Fin N,
                  ‖HInclusion (u k.succ - u k.castSucc)‖ ^ 2 ≤ C * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN


/-- Assemble the estimates for the source data and selected Euler family. -/
private theorem c6BoundFromOneSelection (p : PParabolic.Exponent) {n : ℕ} (d : PParabolic.ShiftedObstacleData n p)
    (CE CI : ℝ) (hCE : 0 ≤ CE) (hCI : 0 ≤ CI)
    (interpolants : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerInterpolantWitness p d CI)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (selected : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C6EnergySelection d epsilon he N hN (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceFluxWitness p) CE) :
    CDataEulerC6At p d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d)
      (fun epsilon he N hN u =>
        u 0 = 0 ∧ ∀ k : Fin N,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k)
      (fun N hN u barX =>
        (↑barX : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u)
      (fun N hN u hatX =>
        (fun t => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d ((↑hatX : ℝ → d.V) t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u) epsilon he N hN (CE + CI) := by
  refine ⟨?_⟩
  let HInclusion : ∀ (d : PParabolic.ShiftedObstacleData n p), d.V → PParabolic.FunctionSpaces.ValueLp d.D :=
    fun d => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d
  let EulerRelation : ∀ (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (_he : 0 < epsilon)
      (N : ℕ) (_hN : 1 ≤ N) (_u : Fin (N + 1) → d.V), Prop :=
    fun d epsilon he N hN u =>
      u 0 = 0 ∧ ∀ k : Fin N,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k
  let BarPathID : ∀ (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (_hN : 1 ≤ N)
      (_u : Fin (N + 1) → d.V), d.X → Prop :=
    fun d N hN u barX =>
      (↑barX : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u
  let HatPathID : ∀ (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (_hN : 1 ≤ N)
      (_u : Fin (N + 1) → d.V), d.X → Prop :=
    fun d N hN u hatX =>
      (fun t => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d ((↑hatX : ℝ → d.V) t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u
  let u : Fin (N + 1) → d.V := selected.u
  have hu : EulerRelation d epsilon he N hN u :=
    ⟨selected.relation.initial_eq, selected.relation.cell_eq⟩
  let huForStages : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN u := selected.relation
  have hPathFields := interpolants.pathStage.estimate epsilon he N hN u huForStages
  rcases hPathFields with ⟨barX, hatX, hbarWitness, hhatWitness, hbarhat⟩
  have hbar := hbarWitness.holds
  have hhat := hhatWitness.holds
  let output := interpolants.fluxStage.estimate epsilon he N hN u huForStages
    barX hatX hbarWitness hhatWitness
  let bN : d.XStar := show d.XStar from output.dual.b.value
  let dN : d.XStar := show d.XStar from output.dual.dOutput.value
  let flux := output.flux.flux
  let err := output.error.err
  have hb : (bN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) := by
    simpa [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualToFun, bN] using output.dual.b.path
  have hd : (dN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u := by
    simpa [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualToFun, dN] using output.dual.dOutput.stepPath
  have hflux := output.flux.path
  have herr := output.error.path
  have hinterpBound : ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ CI := by
    simpa [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualNorm, bN, dN] using output.flux.norm_bound
  have hinterpEq := output.error.exact_error
  have hKnot : Finset.univ.sup'
      ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
      (fun k : Fin N => ‖HInclusion d (u k.succ)‖ ^ 2) +
      ∑ k : Fin N, ‖HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ≤ CE := by
    change PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6KnotMaximum d N hN u + PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6KnotIncrements d N u ≤ CE
    exact selected.bounds.1
  have hsum : ∑ k : Fin N,
      ‖HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ≤ CE := by
    change PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6KnotIncrements d N u ≤ CE
    exact selected.bounds.2
  have hEnergy : Finset.univ.sup'
      ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
      (fun k : Fin N => ‖HInclusion d (u k.succ)‖ ^ 2) +
      ∑ k : Fin N, ‖HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 +
      Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ CE + CI := by
    calc
      _ = (Finset.univ.sup'
            ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
            (fun k : Fin N => ‖HInclusion d (u k.succ)‖ ^ 2) +
          ∑ k : Fin N, ‖HInclusion d (u k.succ - u k.castSucc)‖ ^ 2) +
          (Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val) := by ring
      _ ≤ CE + CI := add_le_add hKnot hbarhat
  exact cDataEuler_c6_pack HInclusion EulerRelation BarPathID HatPathID d epsilon he N hN
    CE CI u barX hatX bN dN flux err hu hbar hhat hb hd hflux herr
    hCE hCI hEnergy hsum hinterpBound hinterpEq


/-- Uniform existence and bounds for the Euler approximations of the source data. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6EulerExistenceAndBounds (p : PParabolic.Exponent) {n : ℕ} (hn : 1 ≤ n)
    (center : PParabolic.Space n) (radius T : ℝ) (hT : 0 < T)
    (aQ : {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T} → PParabolic.HilbertVec n)
    (delta : NNReal) (qNorm hNorm : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : PParabolic.ShiftedObstacleData n p),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6DataMatch p center radius T aQ delta qNorm hNorm d →
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
          ∃ (u : Fin (N + 1) → d.V) (barX hatX : d.X)
            (bN dN : d.XStar)
            (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
            (err : Lp (PParabolic.FunctionSpaces.ValueLp d.D) 2 (PParabolic.FunctionSpaces.timeMeasure d.T)),
            (u 0 = 0 ∧ ∀ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) ∧
            ((↑barX : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u) ∧
            ((fun t => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d ((↑hatX : ℝ → d.V) t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u) ∧
            (bN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) ∧
            (dN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u ∧
            (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
              PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux d N hN u ∧
            (err : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
              (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t -
                PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t)) ∧
            Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
                (fun k : Fin N => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ)‖ ^ 2) +
              ∑ k : Fin N,
                ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 +
              Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ C ∧
            ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ C ∧
            ‖err‖ ^ 2 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3) *
                ∑ k : Fin N,
                  ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ∧
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3) *
                ∑ k : Fin N,
                  ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ≤ C * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := by
  let hs := Wiener.Resolutivity.Obstacle.sourceSelections p hn center radius T hT aQ delta qNorm hNorm
  let CI : ℝ := Classical.choose hs
  let hspec := Classical.choose_spec hs
  have hCI : 0 ≤ CI := hspec.1
  let CE : ℝ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceEnergyBound p hn center radius T hT aQ delta qNorm hNorm
  have hCE : 0 ≤ CE := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceEnergyBound_nonneg p hn center radius T hT aQ delta qNorm hNorm
  refine ⟨CE + CI, add_nonneg hCE hCI, ?_⟩
  intro d hd epsilon he N hN
  let selected : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C6EnergySelection d epsilon he N hN (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceFluxWitness p) CE :=
    Classical.choice (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceEnergySelection p hn center radius T hT aQ delta qNorm hNorm
      d hd.center_eq hd.radius_eq hd.time_eq hd.coefficient_eq hd.delta_eq hd.h_norm_eq hd.q_norm_eq epsilon he N hN)
  let witness : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerInterpolantWitness p d CI := Wiener.Resolutivity.Obstacle.witnessOfSelections p d CI (hspec.2 d hd)
  have hAt := Wiener.Resolutivity.Obstacle.c6BoundFromOneSelection p d CE CI hCE hCI witness epsilon he N hN selected
  exact (Wiener.Resolutivity.Obstacle.CDataEulerC6At.source_at (self := hAt))
end Wiener.Resolutivity.Obstacle
end
