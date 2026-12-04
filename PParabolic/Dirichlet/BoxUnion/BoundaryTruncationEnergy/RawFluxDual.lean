/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.Equation.Weak.RawOpen
import PParabolic.FunctionSpaces.ParabolicSobolev.FluxDual
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.Equation.Operator.Euler.FluxPairing
import PParabolic.Equation.Weak.ForcedEnergyEquation
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open MeasureTheory Set Filter Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped ENNReal Topology ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The original raw gradient produces the graph-dual physical flux, with a
single almost-everywhere time set valid for all graph vectors. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.exists_raw_source_flux_dual {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : MemLp G p.q (volume.restrict (PParabolic.spaceTimeCylinder D a b))) :
    ∃ d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD),
      MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ w : PParabolic.MixedGraph p hD,
        d t w = -(∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val)))
          (w.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = volume.restrict (PParabolic.spaceTimeCylinder D a b) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hGjoint : MemLp (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b => G (z.1,z.2.val)) p.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).2
    rw [hμ]
    exact hG
  have hflux := PParabolic.Equation.Internal.memLp_pFlux p hGjoint
  let F := hflux.toLp (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Equation.pFlux p (G (z.1,z.2.val)))
  let he0 := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hDb a b (E := PParabolic.HilbertVec n) p.dual
  let e := Classical.choose he0
  have he := (Classical.choose_spec he0).1
  let H : PParabolic.FunctionSpaces.Evolution.Time a b → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) := e F
  have hH : MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := Lp.memLp (e F)
  let hd0 := PParabolic.FunctionSpaces.Internal.Resolutivity.Dirichlet.exists_source_graph_flux_dual p hD H hH
  let d := Classical.choose hd0
  have hd := (Classical.choose_spec hd0).1
  have hform := (Classical.choose_spec hd0).2
  have hFraw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      F (x,t) = PParabolic.Equation.pFlux p (G (x,t.val)) := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hflux.coeFn_toLp
  refine ⟨d,hd,?_⟩
  filter_upwards [he F, hFraw] with t ht hraw
  intro w
  rw [hform t w]
  congr 1
  apply integral_congr_ae
  filter_upwards [ht,hraw] with x hx hr
  rw [hx,hr]
end Wiener.Resolutivity.Dirichlet
