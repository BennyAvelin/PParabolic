/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerScheme
public import PParabolic.Existence.Rothe.RotheSourceTimeTransport
import PParabolic.Existence.Rothe.RotheTracesBase
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Restrict the fixed source-time operator to Euler step profiles. -/

@[expose] public section
noncomputable section
open MeasureTheory Wiener.Evolution Filter Set
open scoped ENNReal Topology

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceStepGraphAdd_t66 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceStepGraphSpace_t66 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceStepDualAdd_t66 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceStepDualSpace_t66 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

/-- A fixed source-time operator restricts to the pointwise common-time
operator on every Euler step profile. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_source_operator_on_step {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (F : d.X → d.XStar)
    (hF : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
        (F u).1 t = PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht (u.1 t))
    (N : ℕ) (hN : 0 < N) (x : Fin N → d.V) (u : d.X)
    (hu : @PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.q ⟨p.q_one_lt.le⟩ d.T u =
      PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp d.T_pos hN x) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T,
      (@PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp (StrongDual ℝ d.V)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) p.dual.q
        ⟨p.dual.q_one_lt.le⟩ d.T (F u)).1 t =
      PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN x t) t.1 := by
  have hsource :=
    (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae (hF u)
  have hgood := (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae
    (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime_ae d)
  have hfixed : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T,
      ∀ k : Fin N, ∀ ht : t.1 ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
        PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t.1 ht (x k) =
          PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (x k) t.1 := by
    apply ae_all_iff.mpr
    intro k
    exact (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae
      (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_eq_operator_ae d epsilon he (x k))
  have hU := Lp.coeFn_compMeasurePreserving u
    (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving d.T)
  have hDU := Lp.coeFn_compMeasurePreserving (F u)
    (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving d.T)
  have hstep := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile d.T_pos hN x p.q).coeFn_toLp
  have hrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => u.1 t.1) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN x := by
    filter_upwards [hU, hstep] with t ht hs
    have hval := congrArg
      (fun z : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) => z.1 t) hu
    exact ht.symm.trans (hval.trans hs)
  filter_upwards [hsource, hgood, hfixed, hDU, hrep] with t hs hg hf hd hv
  exact hd.trans ((hs hg).trans ((congrArg
    (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t.1 hg) hv).trans
      (hf (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex d.T_pos hN t) hg)))

end Wiener.Existence.Rothe
end
