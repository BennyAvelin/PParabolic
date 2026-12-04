/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.WeakClosedRange
public import PParabolic.Analysis.LpIsometry
public import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
public import PParabolic.FunctionSpaces.Lp.FiniteTargetLpReflexivity
public import PParabolic.Analysis.BidualTransfer
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletGradientRange
public import PParabolic.FunctionSpaces.TimeDependent.SpaceTimeWeakSubsequence
import Mathlib.MeasureTheory.Function.LpSpace.Complete
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! The original time-V class embeds isometrically by its physical gradient in
finite-target space-time Lp. Its canonical bidual evaluation is onto, and bounded
sequences have one strict weak subsequence against all original time-V tests. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace Wiener.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Pointwise application of the actual Dirichlet gradient to time Lp classes. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.timeGradientLinearIsometry (b T : ℝ) :
    Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →ₗᵢ[ℝ]
      Lp (PParabolic.FunctionSpaces.GradientLp p D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  PParabolic.Analysis.Internal.lpLinearIsometry PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)

/-- The time gradient is the gradient of the original V value almost everywhere. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.timeGradientLinearIsometry_ae (b T : ℝ)
    (U : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    PParabolic.FunctionSpaces.Internal.Evolution.timeGradientLinearIsometry b T U =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      fun t => (U t).gradientLp :=
  PParabolic.Analysis.Internal.lpLinearIsometry_ae PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) U

/-- One global map works for all original time-V profiles, preserving the physical
gradient sections and their exact norm. Its range is actually closed. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeGradientLinearIsometry (b T : ℝ) :
    ∃ G : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →ₗᵢ[ℝ]
        Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
      (∀ U, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        G U (x, t) = (U t).gradientLp x) ∧
      (∀ U, ‖G U‖ = ‖U‖) ∧ IsClosed (Set.range G) := by
  obtain ⟨e, _, he⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hb b T (E := PParabolic.HilbertVec n) p
  let G := e.symm.toLinearIsometry.comp
    (PParabolic.FunctionSpaces.Internal.Evolution.timeGradientLinearIsometry (hn := hn) (p := p) (ho := ho) (hb := hb) b T)
  refine ⟨G, ?_, G.norm_map, G.isometry.isClosedEmbedding.isClosed_range⟩
  intro U
  filter_upwards [he (PParabolic.FunctionSpaces.Internal.Evolution.timeGradientLinearIsometry b T U),
    PParabolic.FunctionSpaces.Internal.Evolution.timeGradientLinearIsometry_ae b T U] with t ht hgrad
  rw [hgrad] at ht
  exact ht.symm

/-- Canonical bidual evaluation on the actual original time-V space is onto.
The only ambient reflexivity used is finite-target space-time Lp reflexivity. -/
private theorem surjective_inclusionInDoubleDual_timeDirichlet (b T : ℝ) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
      (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) := by
  obtain ⟨G, _, _, hclosed⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeGradientLinearIsometry (hn := hn) (p := p) (ho := ho) (hb := hb) b T
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure hb b T
  have hrange := PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_closedSubmodule G.toLinearMap.range
    hclosed (PParabolic.FunctionSpaces.Internal.FiniteTargetLp.surjective_inclusionInDoubleDual
      (E := PParabolic.HilbertVec n) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) p)
  exact PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_of_continuousLinearEquiv
    G.equivRange.symm.toContinuousLinearEquiv hrange

/-- One strict subsequence of bounded original time-V classes converges against
all original time-V continuous linear functionals. The finite-target weak limit
is proved to belong to the same closed gradient range before it is pulled back. -/
private theorem exists_timeDirichlet_weak_subsequence (b T : ℝ)
    (u : ℕ → Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hbounded : ∃ C : ℝ, ∀ j, ‖u j‖ ≤ C) :
    ∃ v : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
          Tendsto (fun j => L (u (σ j))) atTop (𝓝 (L v)) := by
  obtain ⟨G, _, _, _⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeGradientLinearIsometry (hn := hn) (p := p) (ho := ho) (hb := hb) b T
  obtain ⟨C, hC⟩ := hbounded
  obtain ⟨z, σ, hσ, hz⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTime_weak_subsequence hb b T p
    (fun j => G (u j)) ⟨C, fun j => by rw [G.norm_map]; exact hC j⟩
  obtain ⟨v, _, hv⟩ := PParabolic.Analysis.Internal.exists_lift_of_isometry_dual_tendsto G (fun j => u (σ j)) z hz
  exact ⟨v, σ, hσ, hv⟩

/-- A single uniform integral budget bounds the actual Lp classes in the original
source norm. No bound on any individual spatial or initial value is introduced. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.norm_toLp_timeDirichlet_le_of_integral_bound (b T : ℝ)
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (C : ℝ)
    (hbudget : (∫ t, ‖f t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ C) :
    ‖hf.toLp f‖ ≤ C ^ p.val⁻¹ := by
  have hpower : ‖hf.toLp f‖ ^ p.val = ∫ t, ‖f t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p]
    exact integral_congr_ae (hf.coeFn_toLp.fun_comp (fun x => ‖x‖ ^ p.val))
  have hC : 0 ≤ C := (Real.rpow_nonneg (norm_nonneg _) _).trans
    (hpower.trans_le hbudget)
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (Real.rpow_nonneg hC _) p.pos).mp
  rw [Real.rpow_inv_rpow hC p.pos.ne', hpower]
  exact hbudget

/-- Uniformly integrable original V profiles give a weak subsequence of their
actual Bochner classes, with one limit and index map before every original test. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.exists_timeDirichlet_weak_subsequence_of_integral_bound (b T : ℝ)
    (f : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hf : ∀ j, MemLp (f j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hbudget : ∃ C : ℝ, ∀ j, (∫ t, ‖f j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ C) :
    ∃ v : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
          Tendsto (fun j => L ((hf (σ j)).toLp (f (σ j)))) atTop (𝓝 (L v)) := by
  obtain ⟨C, hC⟩ := hbudget
  exact Wiener.Evolution.exists_timeDirichlet_weak_subsequence b T (fun j => (hf j).toLp (f j))
    ⟨C ^ p.val⁻¹, fun j => PParabolic.FunctionSpaces.Internal.Evolution.norm_toLp_timeDirichlet_le_of_integral_bound b T
      (f j) (hf j) C (hC j)⟩

end Wiener.Evolution
