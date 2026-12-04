/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
public import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.EulerCellOperator
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter TopologicalSpace
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10PairHolder {p : PParabolic.Exponent} : ENNReal.HolderConjugate p.q p.dual.q :=
  p.holder_conjugate

/-- A Bochner time-dual section is determined by all Bochner tests. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.lpTimeDual_pairing_injective {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    {μ : Measure α} [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    (f g : Lp (StrongDual ℝ X) p.dual.q μ)
    (hpair : ∀ v : Lp X p.q μ,
      (∫ t, f.val t (v.val t) ∂μ) = ∫ t, g.val t (v.val t) ∂μ) :
    f = g := by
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
      let v : Lp X p.q μ := indicatorConstLp p.q hA (measure_ne_top μ A) x
      have hv : v.val =ᵐ[μ] Set.indicator A (fun _ => x) :=
        indicatorConstLp_coeFn (p := p.q) (hs := hA)
          (hμs := measure_ne_top μ A) (c := x)
      have hIfA : (∫ t in A, f.val t x ∂μ) = ∫ t, f.val t (v.val t) ∂μ := by
        rw [← integral_indicator hA]
        apply integral_congr_ae
        filter_upwards [hv] with t ht
        change Set.indicator A (fun s => f.val s x) t = _
        rw [ht]
        by_cases htA : t ∈ A
        · simp [htA]
        · simp [htA]
      have hIgA : (∫ t in A, g.val t x ∂μ) = ∫ t, g.val t (v.val t) ∂μ := by
        rw [← integral_indicator hA]
        apply integral_congr_ae
        filter_upwards [hv] with t ht
        change Set.indicator A (fun s => g.val s x) t = _
        rw [ht]
        by_cases htA : t ∈ A
        · simp [htA]
        · simp [htA]
      calc
        _ = (∫ t in A, f.val t x ∂μ) - ∫ t in A, g.val t x ∂μ :=
          integral_sub hIf.integrableOn hIg.integrableOn
        _ = (∫ t, f.val t (v.val t) ∂μ) - ∫ t, g.val t (v.val t) ∂μ := by
          rw [hIfA, hIgA]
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

/-- The C-data time-dual section is determined by all source tests. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeDual_pairing_injective {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (f g : d.XStar)
    (hpair : ∀ v : d.X,
      (∫ t, f.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        ∫ t, g.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) :
    f = g := by
  let μ := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let _ : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let _ : CompleteSpace (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD
  let _ : TopologicalSpace.SeparableSpace (PParabolic.MixedGraph p hD) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_graph_reflexive_separable d).2.some
  have hpair' : ∀ v : Lp (PParabolic.MixedGraph p hD) p.q μ,
      (∫ t, f.val t (v.val t) ∂μ) = ∫ t, g.val t (v.val t) ∂μ := by
    intro v
    exact hpair v
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.lpTimeDual_pairing_injective (μ := μ) p f g hpair'

end Wiener.Resolutivity.Obstacle
end
