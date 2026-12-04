/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerCellSteps
public import PParabolic.Existence.Rothe.RotheTraceMintyBridgeTools
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Injectivity of the time-subtype dual pairing for generic evolution data. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter TopologicalSpace
open scoped ENNReal
open Wiener.Evolution Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rothePairingInjectiveFactQ_t66 {p : PParabolic.Exponent} :
    Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rothePairingInjectiveFactDualQ_t66 {p : PParabolic.Exponent} :
    Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rothePairingInjectiveHolder_t66 {p : PParabolic.Exponent} :
    ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rothePairingInjectiveGraphAdd_t66 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rothePairingInjectiveGraphSpace_t66 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rothePairingInjectiveDualAdd_t66 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rothePairingInjectiveDualSpace_t66 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

private theorem lpTimeDual_pairing_injective_t66 {α X : Type*}
    [MeasurableSpace α] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    {μ : Measure α} [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    (f g : Lp (StrongDual ℝ X) p.dual.q μ)
    (hpair : ∀ v : Lp X p.q μ,
      (∫ t, f.val t (v.val t) ∂μ) =
        ∫ t, g.val t (v.val t) ∂μ) : f = g := by
  let _ : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let _ : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  obtain ⟨S, hScount, hSdense⟩ := exists_countable_dense X
  let _ : Countable S := hScount.to_subtype
  have hscalar (x : X) :
      (fun t => f.val t x - g.val t x) =ᵐ[μ] 0 := by
    let xmem : MemLp (fun _ : α => x) p.q μ := memLp_const x
    let xlp : Lp X p.q μ := xmem.toLp (fun _ => x)
    have hxlp : xlp.val =ᵐ[μ] fun _ => x := xmem.coeFn_toLp
    have hIf : Integrable (fun t => f.val t x) μ := by
      have hI := (PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_holder_dual_pairing
        μ p.q p.dual.q xlp f).1
      exact hI.congr (hxlp.mono fun t ht => congrArg (f.val t) ht)
    have hIg : Integrable (fun t => g.val t x) μ := by
      have hI := (PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_holder_dual_pairing
        μ p.q p.dual.q xlp g).1
      exact hI.congr (hxlp.mono fun t ht => congrArg (g.val t) ht)
    have hI : Integrable (fun t => f.val t x - g.val t x) μ := hIf.sub hIg
    have hset : ∀ A, MeasurableSet A → μ A < ∞ →
        ∫ t in A, (f.val t x - g.val t x) ∂μ = 0 := by
      intro A hA _hAfinite
      let v : Lp X p.q μ :=
        indicatorConstLp p.q hA (measure_ne_top μ A) x
      have hv : v.val =ᵐ[μ] Set.indicator A (fun _ => x) :=
        indicatorConstLp_coeFn (p := p.q) (hs := hA)
          (hμs := measure_ne_top μ A) (c := x)
      have hIfA : (∫ t in A, f.val t x ∂μ) =
          ∫ t, f.val t (v.val t) ∂μ := by
        rw [← integral_indicator hA]
        apply integral_congr_ae
        filter_upwards [hv] with t ht
        change Set.indicator A (fun s => f.val s x) t = _
        rw [ht]
        by_cases htA : t ∈ A
        · simp [htA]
        · simp [htA]
      have hIgA : (∫ t in A, g.val t x ∂μ) =
          ∫ t, g.val t (v.val t) ∂μ := by
        rw [← integral_indicator hA]
        apply integral_congr_ae
        filter_upwards [hv] with t ht
        change Set.indicator A (fun s => g.val s x) t = _
        rw [ht]
        by_cases htA : t ∈ A
        · simp [htA]
        · simp [htA]
      calc
        _ = (∫ t in A, f.val t x ∂μ) -
            ∫ t in A, g.val t x ∂μ :=
          integral_sub hIf.integrableOn hIg.integrableOn
        _ = (∫ t, f.val t (v.val t) ∂μ) -
            ∫ t, g.val t (v.val t) ∂μ := by rw [hIfA, hIgA]
        _ = 0 := by linarith [hpair v]
    exact hI.ae_eq_zero_of_forall_setIntegral_eq_zero hset
  have hAll : ∀ᵐ t ∂μ, ∀ x : S, f.val t x - g.val t x = 0 :=
    ae_all_iff.mpr fun x => hscalar x
  apply Lp.ext
  filter_upwards [hAll] with t ht
  apply ContinuousLinearMap.ext
  intro x
  let E : Set X := {y | f.val t y = g.val t y}
  have hEclosed : IsClosed E := isClosed_eq (f.val t).continuous (g.val t).continuous
  have hES : (S : Set X) ⊆ E := by
    intro y hy
    exact sub_eq_zero.mp (ht ⟨y, hy⟩)
  have hEclosure : closure (S : Set X) ⊆ E := closure_minimal hES hEclosed
  have hxclosure : x ∈ closure (S : Set X) := by
    rw [hSdense.closure_eq]
    simp
  exact hEclosure hxclosure

/-- Equality of the time-subtype dual pairing against all primal tests
determines the dual Bochner class. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_subtype_pairing_injective {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    letI : NormedAddCommGroup d.V :=
      PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V :=
      PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        ⟨p.q_one_lt.le⟩
    letI : NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        ℝ inferInstance
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        ⟨p.q_one_lt.le⟩
    letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
      PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) :=
      PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
    letI : NormedAddCommGroup
        (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        ⟨p.dual.q_one_lt.le⟩
    letI : NormedSpace ℝ
        (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
        ⟨p.dual.q_one_lt.le⟩
    letI : Module ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      (@Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        ℝ inferInstance
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        ⟨p.q_one_lt.le⟩).toModule
    letI : Module ℝ
        (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      (@Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) ℝ inferInstance
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) ⟨p.dual.q_one_lt.le⟩).toModule
    ∀ (a c : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)),
      (∀ v : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T),
        PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingMap d v a = PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingMap d v c) → a = c := by
  let _ : NormedAddCommGroup d.V :=
    PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let _ : NormedSpace ℝ d.V :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let _ : NormedAddCommGroup (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  let _ : NormedSpace ℝ (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
  let _ : NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
    @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      ⟨p.q_one_lt.le⟩
  let _ : NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
    @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      ℝ inferInstance
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      ⟨p.q_one_lt.le⟩
  let _ : NormedAddCommGroup
      (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
    @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
      ⟨p.dual.q_one_lt.le⟩
  let _ : NormedSpace ℝ
      (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
    @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
      ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
      ⟨p.dual.q_one_lt.le⟩
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
    inferInstance
  intro a c hh
  apply @Wiener.Existence.Rothe.lpTimeDual_pairing_injective_t66 (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Existence.Internal.Existence.Rothe.euler_graph_reflexive_separable d).2.some
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) inferInstance p a c
  intro v
  exact (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingIntegral d v a).symm.trans
    ((hh v).trans (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingIntegral d v c))

end Wiener.Existence.Rothe
end
