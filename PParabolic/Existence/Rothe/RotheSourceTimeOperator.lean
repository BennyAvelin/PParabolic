/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.TimeFluxProviders
public import PParabolic.Existence.Rothe.RotheTraceMintyBridgePointwise
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Assemble the abstract flux and capped obstacle penalty on source time. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology Wiener.Existence.Rothe

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceOpVNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceOpVSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceOpDualAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceOpDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceOpXAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.sourceOpVNormed d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceOpXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.sourceOpVNormed d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.sourceOpVSpace d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceOpXStarAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.sourceOpDualAdd d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceOpXStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.sourceOpDualAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.sourceOpDualSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceOpTimeFinite {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceOpSpaceFinite {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceOpProductFinite {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) :=
  inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod
    (PParabolic.FunctionSpaces.timeMeasure d.T)))

/-- The fixed capped penalty applied to a joint source-value representation. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheProductPenalty {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d)) (u : d.X) : d.XStar :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map d.dimension_pos p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d) (PParabolic.Existence.Internal.Existence.Rothe.domain_measure_pos d) d.T d.T_pos epsilon he
      d.coefficient d.psiExtension (PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d)
      (PParabolic.Existence.Internal.Existence.Rothe.psi_aestronglyMeasurable_product d) (P u))

/-- The source-time operator is the sum of the joint flux and capped penalty. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheProductSourceOperator {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d)) (u : d.X) : d.XStar :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxToDual d (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxProduct d u) +
    PParabolic.Existence.Internal.Existence.Rothe.rotheProductPenalty d epsilon he P u

private theorem sourceOp_ae_sections_t65 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) {R : PParabolic.Space n × ℝ → Prop}
    (hR : ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, R y) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, R (x,t) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.timeMeasure d.T)
      (ν := PParabolic.FunctionSpaces.spatialMeasure d.D)).quasiMeasurePreserving.ae hR)

private theorem rotheProductGradient_sections_t65 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (u : d.X) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct d u (x,t) = PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u.val t) x := by
  have hraw := Classical.choose_spec
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientSectionEquiv_existsUnique d).exists
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct d u)
  have hsec := (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct_spec d u).1
  filter_upwards [hraw, hsec] with t hrawt hsect
  filter_upwards [hrawt, hsect] with x hx hy
  have hgrad := congrArg (fun f : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => f x)
    (PParabolic.Existence.Internal.Existence.Rothe.gradientMap_apply d (u.val t))
  exact hx.symm.trans (hy.trans hgrad.symm)

private theorem rotheProductFlux_commonTime_t65 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (u : d.X) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
      PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxToDual d (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxProduct d u) t =
        PParabolic.Existence.Internal.Existence.Rothe.eulerSpatialFluxAction d (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht (u.val t)) := by
  let flux := PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxProduct d u
  let E := PParabolic.Existence.Internal.Existence.Rothe.eulerFluxSectionEquiv d
  let S := PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMap d
  have hE := Classical.choose_spec (PParabolic.Existence.Internal.Existence.Rothe.eulerProductSectionEquiv_existsUnique d).exists flux
  have hraw := sourceOp_ae_sections_t65 d (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxProduct_ae d u)
  have hgrad := rotheProductGradient_sections_t65 d u
  have hdual : (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxToDual d flux :
      ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] fun t => S (E flux t) := by
    exact PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDualCore_ae (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d) d.T (E flux)
  filter_upwards [hE, hraw, hgrad, hdual] with t hEt hrawt hgradt hdualt
  intro ht
  have hflux : E flux t = PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht (u.val t) := by
    apply Lp.ext
    filter_upwards [hEt, hrawt, hgradt,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime_ae d t ht (u.val t)] with x hEx hrx hgx hcx
    exact hEx.trans (hrx.trans ((congrArg
      (fun z : PParabolic.HilbertVec n => PParabolic.RotheData.fullF d (x,t) z) hgx).trans hcx.symm))
  exact hdualt.trans (congrArg S hflux)

private theorem rotheProductPenalty_commonTime_t65 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hP : (∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u t) x) ∧
      (∀ u, ‖P u‖ ≤ ‖u‖)) (u : d.X) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
      PParabolic.Existence.Internal.Existence.Rothe.rotheProductPenalty d epsilon he P u t =
        PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyActionAtTime d epsilon he t ht (u.val t) := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let h := d.coefficient
  let psi := d.psiExtension
  let hh := PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d
  let hpsi := PParabolic.Existence.Internal.Existence.Rothe.psi_aestronglyMeasurable_product d
  let top := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop p epsilon he h psi hh hpsi (P u)
  have hpair := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map_spec d.dimension_pos p hD
    (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d) (PParabolic.Existence.Internal.Existence.Rothe.domain_measure_pos d) d.T d.T_pos
    epsilon he h psi hh hpsi (P u)).1
  have hraw := sourceOp_ae_sections_t65 d
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop_ae p epsilon he h psi hh hpsi (P u))
  filter_upwards [hpair, hraw, hP.1 u] with t hpairt hrawt hPt
  intro ht
  apply ContinuousLinearMap.ext
  intro w
  have hpen : (fun x : PParabolic.Space n => top (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
      (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime d epsilon he t ht (u.val t) :
        PParabolic.Space n → ℝ) := by
    filter_upwards [hrawt, hPt,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime_ae d epsilon he t ht (u.val t)] with x hrx hPx hcx
    change top (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h (x,t)
      (P u (x,t) - psi (x,t)) at hrx
    change PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime d epsilon he t ht (u.val t) x =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon (fun z : PParabolic.Space n => h (z,t))
        (fun z : PParabolic.Space n => psi (z,t))
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u.val t)) x at hcx
    rw [hPx] at hrx
    exact hrx.trans hcx.symm
  calc
    PParabolic.Existence.Internal.Existence.Rothe.rotheProductPenalty d epsilon he P u t w =
        ∫ x, top (x,t) * (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w : PParabolic.Space n → ℝ) x
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D := hpairt w
    _ = ∫ x, PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime d epsilon he t ht (u.val t) x *
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD w x ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
      apply integral_congr_ae
      filter_upwards [hpen, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p hD w] with x hpx hwx
      exact congrArg₂ (fun a b : ℝ => a*b) hpx hwx
    _ = PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyActionAtTime d epsilon he t ht (u.val t) w :=
      (PParabolic.Analysis.Internal.LpDuality.integralPairing_apply p _ _).symm

/-- The joint source operator agrees with the pointwise common-time operator. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheProductSourceOperator_commonTime {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hP : (∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u t) x) ∧
      (∀ u, ‖P u‖ ≤ ‖u‖)) (u : d.X) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
      (PParabolic.Existence.Internal.Existence.Rothe.rotheProductSourceOperator d epsilon he P u).1 t =
        PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht (u.val t) := by
  filter_upwards [Wiener.Existence.Rothe.rotheProductFlux_commonTime_t65 d u,
    Wiener.Existence.Rothe.rotheProductPenalty_commonTime_t65 d epsilon he P hP u,
    Lp.coeFn_add (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxToDual d (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxProduct d u))
      (PParabolic.Existence.Internal.Existence.Rothe.rotheProductPenalty d epsilon he P u)] with t hf hp ha
  intro ht
  exact ha.trans (congrArg₂ (fun a b : StrongDual ℝ d.V => a+b)
    (hf ht) (hp ht))

end Wiener.Existence.Rothe
end
