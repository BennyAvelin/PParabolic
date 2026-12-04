/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ReactionDualConstruction
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Existence.Rothe.Legacy.EulerCellOperator
import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual.Sections
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.TimeEmbedding
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution.RotheProductIntegrable
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EnergyPathsHelpers
import PParabolic.Existence.Rothe.Legacy.EulerCellSteps
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7ProductGraphNAG {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7ProductGraphNS {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7ProductGraphCS {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    CompleteSpace (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

private noncomputable def c7ProductGradient {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : PParabolic.FunctionSpaces.Internal.sourceTimeV p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let hEquiv := PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
      (μ := μ) (ν := ν) (E := PParabolic.HilbertVec n) p
  let e := Classical.choose hEquiv
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let j : PParabolic.MixedGraph p hD →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
  exact e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (j.compLpL p.q ν)

private noncomputable def c7ProductValue {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : PParabolic.FunctionSpaces.Internal.sourceTimeV p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp ℝ p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
  Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimePValue_embedding p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) d.T)

private theorem c7ProductValue_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      c7ProductValue d u (x,t) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u.1 t) x := by
  exact (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimePValue_embedding p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) d.T)).1 u

private theorem c7ProductGradient_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      c7ProductGradient d u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let hEquiv := PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
      (μ := μ) (ν := ν) (E := PParabolic.HilbertVec n) p
  let e := Classical.choose hEquiv
  have hie := (Classical.choose_spec hEquiv).2
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let j : PParabolic.MixedGraph p hD →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
  have hj := j.coeFn_compLpL u
  have hsec := hie (j.compLpL p.q ν u)
  change ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
    c7ProductGradient d u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x
  filter_upwards [hsec, hj] with t hsec hj
  filter_upwards [hsec, Lp.ext_iff.mp hj] with x hx hjx
  exact hx.symm.trans hjx


/-- Source product value and gradient representatives with section identities. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7Rothe_productRepresentatives {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ (V : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
        Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (G : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
        Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      (∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        V u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u.1 t) x) ∧
      (∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) := by
  exact ⟨Wiener.Resolutivity.Obstacle.c7ProductValue d, Wiener.Resolutivity.Obstacle.c7ProductGradient d,
    Wiener.Resolutivity.Obstacle.c7ProductValue_sections d, Wiener.Resolutivity.Obstacle.c7ProductGradient_sections d⟩
private theorem c7Pair_congr {A : Type} (F : A → A → ℝ) (B : ℝ → ℝ)
    (g h g' h' : A) (v w v' w' : ℝ)
    (hg : g = g') (hh : h = h') (hv : v = v') (hw : w = w') :
    F g h + B v * w = F g' h' + B v' * w' := by
  cases hg; cases hh; cases hv; cases hw; rfl

/-- The product representative of the source pairing is integrable and agrees
with the source space sections for the same paths. -/
private theorem c7Rothe_sourceProductPair {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon)
    (u w : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) :
    ∃ R : PParabolic.Space n × ℝ → ℝ, Integrable R (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        R (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon (u.1 t) (w.1 t) t x := by
  let V := c7ProductValue d
  let G := c7ProductGradient d
  have hV := c7ProductValue_sections d
  have hG := c7ProductGradient_sections d
  let R : PParabolic.Space n × ℝ → ℝ := fun y =>
    inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) (G w y) +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V u y - d.psiExtension y) * V w y
  refine ⟨R, ?_, ?_⟩
  · exact @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7Rothe_productIntegrable n p d epsilon he (V u) (V w) (G u) (G w)
  · filter_upwards [hV u, hV w, hG u, hG w] with t hvu hvw hgu hgw
    filter_upwards [hvu, hvw, hgu, hgw] with x hvu hvw hgu hgw
    change inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t) (G u (x,t)))
      (G w (x,t)) + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t) (V u (x,t) -
        d.psiExtension (x,t)) * V w (x,t) = _
    exact c7Pair_congr (fun g h => inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t) g) h)
      (fun v => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t) (v - d.psiExtension (x,t)))
      _ _ _ _ _ _ _ _ hgu hgw hvu hvw
end Wiener.Resolutivity.Obstacle
end
