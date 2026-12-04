/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.SobolevClasses
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.TimeDependent.InitialTraceLimit
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.FunctionSpaces.Sobolev.SobolevFoundations.Banach
public import PParabolic.Analysis.BochnerFoundations.WeakCompactness
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import PParabolic.Analysis.BidualTransfer
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.DualExtraction
import PParabolic.Analysis.LpSections
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Topology.Sequences
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Equation.Evolution.CellReaction
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.BochnerFoundations

private theorem exists_affineDerivative_weak_subsequence {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (hp : 2*(n : ℝ)/((n : ℝ)+2) < p.val)
    {b T : ℝ} (hbt : b < T) (u : (j : ℕ) → Fin (j+2) → PParabolic.FunctionSpaces.ValueLp D)
    (σ₀ : ℕ → ℕ) (hσ₀ : StrictMono σ₀)
    (hbound : ∃ C : ℝ, ∀ j,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp (hn := hn) (p := p) (ho := hD) (hb := hb)
        hp hbt (Nat.succ_pos j) (u j)‖ ≤ C) :
    ∃ d : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (σ₀ ∘ τ) ∧
        StronglyMeasurable (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb) ∧
        (∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb) p.dual.q
            (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
          Tendsto (fun k => L (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp
            (hn := hn) (p := p) (ho := hD) (hb := hb) hp hbt
            (Nat.succ_pos (σ₀ (τ k))) (u (σ₀ (τ k))))) atTop (𝓝 (L d))) ∧
        ‖d‖ ≤ liminf (fun j => ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp
          (hn := hn) (p := p) (ho := hD) (hb := hb) hp hbt
          (Nat.succ_pos (σ₀ j)) (u (σ₀ j))‖) atTop := by
  have _hl := hl
  let w := fun j => PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp
    (hn := hn) (p := p) (ho := hD) (hb := hb) hp hbt (Nat.succ_pos (σ₀ j)) (u (σ₀ j))
  obtain ⟨C,hC⟩ := hbound
  have hupper : IsBoundedUnder (· ≤ ·) atTop (fun j => ‖w j‖) :=
    ⟨C,by simpa only [Filter.eventually_map] using Eventually.of_forall (fun j => hC (σ₀ j))⟩
  have hlower : IsBoundedUnder (· ≥ ·) atTop (fun j => ‖w j‖) :=
    ⟨0,by simpa only [Filter.eventually_map] using Eventually.of_forall (fun j => norm_nonneg (w j))⟩
  obtain ⟨κ,hκnorm,hκtop⟩ := exists_seq_tendsto_liminf hupper.isCoboundedUnder_ge hlower
  obtain ⟨η,hη,hκη⟩ := strictMono_subseq_of_tendsto_atTop hκtop
  let ρ := κ ∘ η
  have hρnorm : Tendsto (fun k => ‖w (ρ k)‖) atTop
      (𝓝 (liminf (fun k => ‖w k‖) atTop)) := hκnorm.comp hη.tendsto_atTop
  let N := fun j => σ₀ (ρ j) + 1
  have hN (j : ℕ) : 0 < N j := Nat.succ_pos _
  let a := fun j => PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p hD hb hp b T (u (σ₀ (ρ j)))
  have hclass (j : ℕ) : PParabolic.Existence.Internal.Replacement.Compactness.stepDual hbt (hN j) (a j) = w (ρ j) := rfl
  have hbudget (j : ℕ) :
      (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (hN j) (a j) t‖ ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ C ^ p.conjugate := by
    have he := PParabolic.Analysis.Internal.lp_norm_rpow_integral p.dual (w (ρ j))
    change ‖w (ρ j)‖ ^ p.conjugate = _ at he
    have hae := PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp_coeFn
      (hn := hn) (p := p) (ho := hD) (hb := hb) hp hbt
      (Nat.succ_pos (σ₀ (ρ j))) (u (σ₀ (ρ j)))
    have hint : (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (hN j) (a j) t‖ ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = ‖w (ρ j)‖ ^ p.conjugate := by
      rw [he]
      apply integral_congr_ae
      filter_upwards [hae] with t ht
      rw [ht]
      rfl
    rw [hint]
    exact Real.rpow_le_rpow (norm_nonneg _) (hC (σ₀ (ρ j))) p.dual.pos.le
  obtain ⟨d,τ,hτ,hw⟩ := PParabolic.Existence.Internal.Replacement.Compactness.exists_stepDual_weak_subsequence
    hbt N hN a (C ^ p.conjugate) hbudget
  have hdweak : ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      Tendsto (fun k => L (w (ρ (τ k)))) atTop (𝓝 (L d)) := by
    intro L
    simpa only [hclass] using hw L
  refine ⟨d,ρ ∘ τ,hκη.comp hτ,hσ₀.comp (hκη.comp hτ),Lp.stronglyMeasurable d,hdweak,?_⟩
  have hn : Tendsto (fun k => ‖w (ρ (τ k))‖) atTop
      (𝓝 (liminf (fun j => ‖w j‖) atTop)) := hρnorm.comp hτ.tendsto_atTop
  have ha : 0 ≤ liminf (fun j => ‖w j‖) atTop :=
    ge_of_tendsto hn (Eventually.of_forall fun _ => norm_nonneg _)
  apply NormedSpace.norm_le_dual_bound (𝕜 := ℝ) d ha
  intro L
  have hh := le_of_tendsto_of_tendsto (hdweak L).norm (hn.const_mul ‖L‖)
    (Eventually.of_forall fun k => L.le_opNorm (w (ρ (τ k))))
  simpa only [mul_comm] using hh

end Wiener.BochnerFoundations
end
