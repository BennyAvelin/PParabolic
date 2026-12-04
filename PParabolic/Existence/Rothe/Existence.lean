/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheTraces
public import PParabolic.Existence.Rothe.RotheSourceTimeConstruction
public import PParabolic.Existence.Rothe.RotheSourceFluxEquation
public import PParabolic.Existence.Rothe.RotheSourceTimeTransport
public import PParabolic.Existence.Rothe.JointMaps
public import PParabolic.Existence.Rothe.TimePairing
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.TimeEmbedding
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Unconditional existence for the capped abstract evolution. -/


@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Wiener.Existence.Rothe
open Wiener.Evolution Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.existenceFactQ_t70 {p : PParabolic.Exponent} : Fact (1 ≤ p.q) :=
  ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.existenceFactDualQ_t70 {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.existenceHolder_t70 {p : PParabolic.Exponent} :
    ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate

scoped instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimePrimalNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.q_one_lt.le⟩

scoped instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimePrimalNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.q_one_lt.le⟩

open scoped Wiener.Existence.Rothe

-- Expose the additive head of the same canonical normed group.
scoped instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimePrimalAddCommMonoid {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : AddCommMonoid d.X :=
  (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimePrimalNormedAddCommGroup d).toAddCommMonoid

attribute [local instance] PParabolic.Existence.Internal.Existence.Rothe.evolutionTimePrimalNormedAddCommGroup
  PParabolic.Existence.Internal.Existence.Rothe.evolutionTimePrimalNormedSpace PParabolic.Existence.Internal.Existence.Rothe.evolutionTimePrimalAddCommMonoid

scoped instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimePrimalModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X :=
  (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimePrimalNormedSpace d).toModule

scoped instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
    ⟨p.dual.q_one_lt.le⟩

scoped instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeDualNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) ⟨p.dual.q_one_lt.le⟩

open scoped Wiener.Existence.Rothe

scoped instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeDualAddCommMonoid {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : AddCommMonoid d.XStar :=
  (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeDualNormedAddCommGroup d).toAddCommMonoid

attribute [local instance] PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeDualNormedAddCommGroup
  PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeDualNormedSpace PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeDualAddCommMonoid

scoped instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeDualModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.XStar :=
  (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeDualNormedSpace d).toModule

open scoped Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.existenceTimeFinite_t70 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.existenceSpaceFinite_t70 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.existenceProductFinite_t70 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) :=
  inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod
    (PParabolic.FunctionSpaces.timeMeasure d.T)))

private theorem rotheEvolutionGradientProduct_jointMap_ae_t70 {n : ℕ}
    {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) (u : d.X) :
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct d u : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.Existence.Rothe.productMeasure d] (PParabolic.Existence.Internal.Existence.Rothe.c9FixedGradientProduct d u : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) := by
  have hmap := PParabolic.Existence.Internal.Existence.Rothe.c10Parent_gradient_map_identity d (PParabolic.Existence.Internal.Existence.Rothe.c9FixedGradientProduct d)
    (PParabolic.Existence.Internal.Existence.Rothe.c9FixedGradientProduct_sections d) u
  exact (Lp.ext_iff.mp hmap).symm

private theorem evolutionTimeFluxToDual_pairing_t70 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p)
    (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d)) (u : d.X) :
    (∫ t, PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxToDual d flux t (u.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ y, inner ℝ (flux y) (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct d u y)
        ∂PParabolic.Existence.Rothe.productMeasure d := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let E := PParabolic.Existence.Internal.Existence.Rothe.eulerFluxSectionEquiv d
  let grad := PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct d u
  have hfluxSection : ∀ᵐ t ∂ν,
      (E flux t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ] fun x => flux (x,t) :=
    Classical.choose_spec (PParabolic.Existence.Internal.Existence.Rothe.eulerProductSectionEquiv_existsUnique d).exists flux
  have hgradSection : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      grad (x,t) = PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u.val t) x := by
    have heq := PParabolic.Existence.Internal.Existence.Rothe.euler_ae_product_sections d
      (rotheEvolutionGradientProduct_jointMap_ae_t70 d u)
    filter_upwards [heq, PParabolic.Existence.Internal.Existence.Rothe.c9FixedGradientProduct_sections d u] with t ht hs
    filter_upwards [ht, hs] with x hx hy
    exact hx.trans hy
  have hspatial : ∀ᵐ t ∂ν,
      (∫ x, inner ℝ (E flux t x) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u.val t) x) ∂μ) =
        ∫ x, inner ℝ (flux (x,t)) (grad (x,t)) ∂μ := by
    filter_upwards [hfluxSection, hgradSection] with t hF hG
    apply integral_congr_ae
    filter_upwards [hF, hG] with x hf hg
    exact congrArg₂ (fun a b : PParabolic.HilbertVec n => inner ℝ a b) hf hg.symm
  have hprod : Integrable (fun y : PParabolic.Space n × ℝ => inner ℝ (flux y) (grad y))
      (PParabolic.Existence.Rothe.productMeasure d) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp flux) (Lp.memLp grad)
  have htime := PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDualCore_ae hD (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d) d.T (E flux)
  calc
    _ = ∫ t, PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMapCore hD (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d) (E flux t) (u.val t) ∂ν := by
      apply integral_congr_ae
      filter_upwards [htime] with t ht
      exact congrArg (fun f : StrongDual ℝ d.V => f (u.val t)) ht
    _ = ∫ t, ∫ x, inner ℝ (E flux t x) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u.val t) x) ∂μ ∂ν := by
      apply integral_congr_ae
      exact ae_of_all ν fun t =>
        PParabolic.Existence.Internal.Existence.Rothe.eulerFluxMapCore_apply hD (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d) (E flux t) (u.val t)
    _ = ∫ t, ∫ x, inner ℝ (flux (x,t)) (grad (x,t)) ∂μ ∂ν :=
      integral_congr_ae hspatial
    _ = ∫ y, inner ℝ (flux y) (grad y) ∂PParabolic.Existence.Rothe.productMeasure d :=
      (integral_prod_symm _ hprod).symm

private theorem residual_product_pairing_t70 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p)
    (g : Lp ℝ ⊤ (PParabolic.Existence.Rothe.productMeasure d)) (gLp : Lp ℝ p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (G : d.XStar)
    (hpair : PParabolic.Existence.Internal.sourceA6ResidualPairing p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      d.T g G)
    (hrep : (gLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Rothe.productMeasure d] g)
    (w : d.X) (v : Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hv : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      v (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.val t) x) :
    (∫ t, G.val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ y, gLp y * v y ∂PParabolic.Existence.Rothe.productMeasure d := by
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      G.val t (w.val t) = ∫ x, gLp (x,t) * v (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
    filter_upwards [hpair, PParabolic.Existence.Internal.Existence.Rothe.euler_ae_product_sections d hrep, hv] with t ht hr hv
    refine (ht (w.val t)).trans (integral_congr_ae ?_)
    filter_upwards [hr, hv, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.val t)] with x hr hv hw
    exact congrArg₂ (fun a b : ℝ => a * b) hr.symm (hw.trans hv.symm)
  have hi : Integrable (fun y => gLp y * v y) (PParabolic.Existence.Rothe.productMeasure d) :=
    (Lp.memLp gLp).integrable_mul (Lp.memLp v)
  exact (integral_congr_ae hsections).trans (integral_prod_symm _ hi).symm

private theorem rotheProductPenalty_pairing_t70 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hP : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (u w : d.X) :
    Integrable (fun y => PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y (P u y - d.psiExtension y) * P w y)
      (PParabolic.Existence.Rothe.productMeasure d) ∧
    (∫ t, PParabolic.Existence.Internal.Existence.Rothe.rotheProductPenalty d epsilon he P u t (w.val t)
        ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ y, PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y (P u y - d.psiExtension y) * P w y
        ∂PParabolic.Existence.Rothe.productMeasure d := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let hh := PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d
  let hpsi := PParabolic.Existence.Internal.Existence.Rothe.psi_aestronglyMeasurable_product d
  let top := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop p epsilon he d.coefficient d.psiExtension hh hpsi (P u)
  have topMem : MemLp (top : PParabolic.Space n × ℝ → ℝ) p.dual.q (PParabolic.Existence.Rothe.productMeasure d) :=
    (Lp.memLp top).mono_exponent (show p.dual.q ≤ ⊤ from le_top)
  let topLp : Lp ℝ p.dual.q (PParabolic.Existence.Rothe.productMeasure d) := topMem.toLp top
  have htopLp : (topLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Rothe.productMeasure d] top :=
    topMem.coeFn_toLp
  have hpair : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD d.T top
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map d.dimension_pos p hD (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d)
          (PParabolic.Existence.Internal.Existence.Rothe.domain_measure_pos d) d.T d.T_pos epsilon he d.coefficient d.psiExtension
          hh hpsi (P u))) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map_spec d.dimension_pos p hD (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d)
      (PParabolic.Existence.Internal.Existence.Rothe.domain_measure_pos d) d.T d.T_pos epsilon he d.coefficient d.psiExtension
      hh hpsi (P u)).1
  have htop : (topLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
      fun y => PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y (P u y - d.psiExtension y) := by
    filter_upwards [topMem.coeFn_toLp,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop_ae p epsilon he d.coefficient d.psiExtension hh hpsi (P u)]
      with y hLp hraw
    exact hLp.trans hraw
  have htopPairInt : Integrable
      (fun y => topLp y * P w y) (PParabolic.Existence.Rothe.productMeasure d) :=
    (Lp.memLp topLp).integrable_mul (Lp.memLp (P w))
  have htime := residual_product_pairing_t70 d top topLp
    (PParabolic.Existence.Internal.Existence.Rothe.rotheProductPenalty d epsilon he P u) hpair htopLp w (P w) (hP w)
  have hresult : (∫ t, PParabolic.Existence.Internal.Existence.Rothe.rotheProductPenalty d epsilon he P u t (w.val t)
      ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ y, topLp y * P w y ∂PParabolic.Existence.Rothe.productMeasure d := by
    exact htime
  have hIntegrable : Integrable
      (fun y => PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y (P u y - d.psiExtension y) * P w y)
      (PParabolic.Existence.Rothe.productMeasure d) := by
    apply htopPairInt.congr
    filter_upwards [htop] with y hy
    exact congrArg (fun z : ℝ => z * P w y) hy
  refine ⟨hIntegrable, ?_⟩
  calc
    _ = ∫ y, topLp y * P w y ∂PParabolic.Existence.Rothe.productMeasure d := hresult
    _ = ∫ y, PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y (P u y - d.psiExtension y) * P w y
        ∂PParabolic.Existence.Rothe.productMeasure d := by
      apply integral_congr_ae
      filter_upwards [htop] with y hy
      exact congrArg (fun z : ℝ => z * P w y) hy

private theorem eulerQDual_pairing_t70 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hP : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (w : d.X) :
    (∫ t, PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ y, d.q y * P w y ∂PParabolic.Existence.Rothe.productMeasure d := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  have qMem : MemLp (fun y : PParabolic.Space n × ℝ => d.q y)
      p.dual.q (PParabolic.Existence.Rothe.productMeasure d) :=
    (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_memLp d).mono_exponent (show p.dual.q ≤ ⊤ from le_top)
  let qLp : Lp ℝ p.dual.q (PParabolic.Existence.Rothe.productMeasure d) := qMem.toLp (fun y => d.q y)
  have hqrep : (qLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
      (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct d : PParabolic.Space n × ℝ → ℝ) := by
    filter_upwards [qMem.coeFn_toLp, PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_ae d] with y h₁ h₂
    exact h₁.trans h₂.symm
  have htime := residual_product_pairing_t70 d (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct d) qLp
    (PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d) (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection_source d) hqrep w (P w) (hP w)
  calc
    _ = ∫ y, qLp y * P w y ∂PParabolic.Existence.Rothe.productMeasure d := by
      exact htime
    _ = ∫ y, d.q y * P w y ∂PParabolic.Existence.Rothe.productMeasure d := by
      apply integral_congr_ae
      filter_upwards [hqrep, PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_ae d] with y hq₁ hq₂
      exact congrArg (fun z : ℝ => z * P w y) (hq₁.trans hq₂)

private theorem capped_derivative_lift_t70 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p)
    (us : @Lp (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (fs : @Lp (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (hder : ∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, fs.val t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (us.val t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :
    PParabolic.Existence.Internal.Existence.Rothe.evolutionDerivativeIdentity d ((@PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeLiftLp d.V
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p.q ⟨p.q_one_lt.le⟩ d.T us))
      ((@PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeLiftLp (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
      p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T fs)) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.rothe_subtype_derivative_to_source d _ _ us fs
    ((@PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeLiftLp_ae d.V
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p.q ⟨p.q_one_lt.le⟩ d.T us))
    ((@PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeLiftLp_ae (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
      p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T fs)) hder

private theorem capped_trace_lift_t70 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (us : @Lp (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H))
    (hrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (us.val t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hzero : U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (((@PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeLiftLp d.V
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p.q ⟨p.q_one_lt.le⟩ d.T us)).val t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧ U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 := by
  refine ⟨?_, hzero⟩
  filter_upwards [(@PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeLiftLp_ae d.V
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p.q ⟨p.q_one_lt.le⟩ d.T us), hrep] with t ht htrace
  exact (congrArg (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ht).trans htrace

private theorem capped_joint_maps_t70 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hP : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x) :
    (∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x) ∧
    (∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      PParabolic.Existence.Internal.Existence.Rothe.c9FixedGradientProduct d u (x,t) = PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u.val t) x) := by
  exact ⟨hP, PParabolic.Existence.Internal.Existence.Rothe.c9FixedGradientProduct_sections d⟩

private theorem capped_dual_pairing_integrable_t70 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (f : d.XStar) (w : d.X) :
    Integrable (fun t => f.val t (w.val t)) (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  exact (@PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_holder_dual_pairing ℝ d.V inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.timeMeasure d.T) p.q p.dual.q ⟨p.q_one_lt.le⟩ ⟨p.dual.q_one_lt.le⟩
    p.holder_conjugate w f).1

private theorem capped_balance_pairing_t70 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (f b q : d.XStar) (hbalance : f + b = q) (w : d.X) :
    (∫ t, f.val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ t, b.val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ t, q.val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  calc
    _ = ∫ t, f.val t (w.val t) + b.val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T :=
      (integral_add (capped_dual_pairing_integrable_t70 d f w)
        (capped_dual_pairing_integrable_t70 d b w)).symm
    _ = ∫ t, (f + b).val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add f b] with t ht
      exact (congrArg (fun z : StrongDual ℝ d.V => z (w.val t)) ht).symm
    _ = _ := congrArg (fun z : d.XStar =>
      ∫ t, z.val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) hbalance

private theorem capped_source_operator_pairing_t70 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hP : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (u w : d.X) :
    (∫ t, (PParabolic.Existence.Internal.Existence.Rothe.rotheProductSourceOperator d epsilon he P u).val t (w.val t)
      ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
    ∫ y, inner ℝ (PParabolic.RotheData.fullF d y (PParabolic.Existence.Internal.Existence.Rothe.c9FixedGradientProduct d u y))
      (PParabolic.Existence.Internal.Existence.Rothe.c9FixedGradientProduct d w y) +
      PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y (P u y - d.psiExtension y) * P w y
        ∂PParabolic.Existence.Rothe.productMeasure d := by
  let B : d.X → d.XStar := PParabolic.Existence.Internal.Existence.Rothe.rotheProductSourceOperator d epsilon he P
  let G := PParabolic.Existence.Internal.Existence.Rothe.c9FixedGradientProduct d
  have hGGradient (w : d.X) :
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct d w : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.Existence.Rothe.productMeasure d] G w :=
    rotheEvolutionGradientProduct_jointMap_ae_t70 d w
  have hFluxRep : (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxProduct d u : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.Existence.Rothe.productMeasure d] fun y => PParabolic.RotheData.fullF d y (G u y) := by
    filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxProduct_ae d u, hGGradient u] with y hflux hgrad
    exact hflux.trans (congrArg (PParabolic.RotheData.fullF d y) hgrad)
  have hFluxIntegral (w : d.X) :
      (∫ t, PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxToDual d (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxProduct d u) t (w.1 t)
          ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        ∫ y, inner ℝ (PParabolic.RotheData.fullF d y (G u y)) (G w y)
          ∂PParabolic.Existence.Rothe.productMeasure d := by
    calc
      _ = ∫ y, inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxProduct d u y)
          (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct d w y) ∂PParabolic.Existence.Rothe.productMeasure d :=
        evolutionTimeFluxToDual_pairing_t70 d (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxProduct d u) w
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hFluxRep, hGGradient w] with y hflux hgrad
        exact congrArg₂ (fun a b : PParabolic.HilbertVec n => inner ℝ a b) hflux hgrad
  have hPenaltyIntegral (w : d.X) :
      Integrable (fun y => PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y (P u y - d.psiExtension y) * P w y)
        (PParabolic.Existence.Rothe.productMeasure d) ∧
      (∫ t, PParabolic.Existence.Internal.Existence.Rothe.rotheProductPenalty d epsilon he P u t (w.1 t)
          ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        ∫ y, PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y (P u y - d.psiExtension y) * P w y
          ∂PParabolic.Existence.Rothe.productMeasure d :=
    rotheProductPenalty_pairing_t70 d epsilon he P hP u w
  have hFluxInt := capped_dual_pairing_integrable_t70 d
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxToDual d (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxProduct d u)) w
  have hPenaltyInt := capped_dual_pairing_integrable_t70 d
    (PParabolic.Existence.Internal.Existence.Rothe.rotheProductPenalty d epsilon he P u) w
  have hBAsFluxPenalty :
      (fun t => (B u).1 t (w.1 t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        fun t => PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxToDual d (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxProduct d u) t
          (w.1 t) + PParabolic.Existence.Internal.Existence.Rothe.rotheProductPenalty d epsilon he P u t (w.1 t) := by
    filter_upwards [Lp.coeFn_add
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxToDual d (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxProduct d u))
      (PParabolic.Existence.Internal.Existence.Rothe.rotheProductPenalty d epsilon he P u)] with t ht
    exact congrArg (fun z : StrongDual ℝ d.V => z (w.val t)) ht
  have hFluxProductInt : Integrable
      (fun y => inner ℝ (PParabolic.RotheData.fullF d y (G u y)) (G w y))
      (PParabolic.Existence.Rothe.productMeasure d) := by
    apply (PParabolic.Analysis.Internal.integrable_dual_inner p
      (Lp.memLp (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxProduct d u))
      (Lp.memLp (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct d w))).congr
    filter_upwards [hFluxRep, hGGradient w] with y hf hg
    exact congrArg₂ (fun a b : PParabolic.HilbertVec n => inner ℝ a b) hf hg
  calc
    _ = ∫ t, PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxToDual d (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxProduct d u) t
          (w.val t) + PParabolic.Existence.Internal.Existence.Rothe.rotheProductPenalty d epsilon he P u t (w.val t)
          ∂PParabolic.FunctionSpaces.timeMeasure d.T := integral_congr_ae hBAsFluxPenalty
    _ = (∫ t, PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxToDual d (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxProduct d u) t
          (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ t, PParabolic.Existence.Internal.Existence.Rothe.rotheProductPenalty d epsilon he P u t (w.val t)
          ∂PParabolic.FunctionSpaces.timeMeasure d.T := integral_add hFluxInt hPenaltyInt
    _ = (∫ y, inner ℝ (PParabolic.RotheData.fullF d y (G u y)) (G w y)
          ∂PParabolic.Existence.Rothe.productMeasure d) +
        ∫ y, PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y (P u y - d.psiExtension y) * P w y
          ∂PParabolic.Existence.Rothe.productMeasure d :=
      congrArg₂ (fun a b : ℝ => a + b) (hFluxIntegral w) (hPenaltyIntegral w).2
    _ = _ := (integral_add hFluxProductInt (hPenaltyIntegral w).1).symm

private theorem capped_weak_equation_t70 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hP : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (u : d.X) (f : d.XStar)
    (hSourceBalance : f + PParabolic.Existence.Internal.Existence.Rothe.rotheProductSourceOperator d epsilon he P u =
      PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d) :
    ∀ w : d.X,
      (∫ t, f.val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.RotheData.fullF d y (PParabolic.Existence.Internal.Existence.Rothe.c9FixedGradientProduct d u y))
          (PParabolic.Existence.Internal.Existence.Rothe.c9FixedGradientProduct d w y) +
          PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y (P u y - d.psiExtension y) * P w y
            ∂PParabolic.Existence.Rothe.productMeasure d) =
        ∫ y, d.q y * P w y ∂PParabolic.Existence.Rothe.productMeasure d := by
  intro w
  calc
    _ = (∫ t, f.val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ t, (PParabolic.Existence.Internal.Existence.Rothe.rotheProductSourceOperator d epsilon he P u).val t (w.val t)
          ∂PParabolic.FunctionSpaces.timeMeasure d.T :=
      congrArg (fun z : ℝ => (∫ t, f.val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) + z)
        (capped_source_operator_pairing_t70 d epsilon he P hP u w).symm
    _ = ∫ t, (PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d).val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T :=
      capped_balance_pairing_t70 d f (PParabolic.Existence.Internal.Existence.Rothe.rotheProductSourceOperator d epsilon he P u)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d) hSourceBalance w
    _ = ∫ y, d.q y * P w y ∂PParabolic.Existence.Rothe.productMeasure d := eulerQDual_pairing_t70 d P hP w

-- Keep witness selection independent of elaboration of the expanded existential goal.
@[irreducible] private def cappedEvolutionConclusion_t70 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) : Prop :=
    ∃ (u : d.X) (f : d.XStar) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H))
      (V : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
      (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d)),
      PParabolic.Existence.Internal.Existence.Rothe.evolutionDerivativeIdentity d u f ∧
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
      (∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        V w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x) ∧
      (∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        G w (x,t) = PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (w.1 t) x) ∧
      (∀ w : d.X,
        (∫ t, f.1 t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (PParabolic.RotheData.fullF d y (G u y)) (G w y) +
            PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y (V u y - d.psiExtension y) * V w y
              ∂PParabolic.Existence.Rothe.productMeasure d) =
          ∫ y, d.q y * V w y ∂PParabolic.Existence.Rothe.productMeasure d)

private theorem cappedEvolutionCore_t70 {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    cappedEvolutionConclusion_t70 d epsilon := by
  let hTimeOperator := PParabolic.Existence.Internal.Existence.Rothe.exists_rothe_source_time_operator d epsilon he
  let F := Classical.choose hTimeOperator
  have hTimeSpec := Classical.choose_spec hTimeOperator
  have hF := hTimeSpec.1
  have hFunique := hTimeSpec.2.2.2
  obtain ⟨N, hN, us, fs, bs, htrace⟩ := PParabolic.Existence.Internal.Existence.Rothe.rothe_traces_source hn d epsilon he
  rcases htrace with ⟨hstrict, hbounded, hhat, hcell, hq, hbar, haffine,
    hDstep, hBstep, hbalance, hweakDerivative, havg, hpathBounds,
    hobservations, U, hU⟩
  let hEmbedding := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimePValue_embedding p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d) d.T
  let P := Classical.choose hEmbedding
  have hP := Classical.choose_spec hEmbedding
  have hmaps := capped_joint_maps_t70 d P hP.1
  let B : d.X → d.XStar := PParabolic.Existence.Internal.Existence.Rothe.rotheProductSourceOperator d epsilon he P
  have hBF : B = F := hFunique B
    (PParabolic.Existence.Internal.Existence.Rothe.rotheProductSourceOperator_commonTime d epsilon he P hP)
  let u : d.X := (@PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeLiftLp d.V
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p.q ⟨p.q_one_lt.le⟩ d.T us)
  let f : d.XStar := (@PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeLiftLp (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
      p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T fs)
  let b : d.XStar := (@PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeLiftLp (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
      p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T bs)
  have hder := capped_derivative_lift_t70 d us fs hweakDerivative
  have hrep := capped_trace_lift_t70 d us U hU.1 hU.2.1
  have hid := PParabolic.Existence.Internal.Existence.Rothe.rothe_source_flux_identification_and_equation hn d epsilon he F hF
    N hN us fs bs U
    ⟨hstrict, hbounded, hhat, hcell, hq, hbar, haffine, hDstep, hBstep,
      hbalance, hweakDerivative, havg, hpathBounds, hobservations, hU⟩
    u f b ((@PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeLiftLp_restrict d.V
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p.q ⟨p.q_one_lt.le⟩ d.T us))
      ((@PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeLiftLp_restrict (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
      p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T fs))
      ((@PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeLiftLp_restrict (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
      p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T bs))
  have hSourceBalance : f + B u = PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d := by
    exact (congrArg (fun K : d.X → d.XStar => f + K u) hBF).trans hid.2
  unfold cappedEvolutionConclusion_t70
  exact ⟨u, f, U, P, PParabolic.Existence.Internal.Existence.Rothe.c9FixedGradientProduct d, hder, hrep.1, hrep.2,
    hmaps.1, hmaps.2, capped_weak_equation_t70 d epsilon he P hP.1 u f hSourceBalance⟩


/-- The capped abstract evolution has a weak solution with its continuous pivot trace. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.capped_evolution_exists {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n)
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ (u : d.X) (f : d.XStar) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H))
      (V : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
      (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d)),
      PParabolic.Existence.Internal.Existence.Rothe.evolutionDerivativeIdentity d u f ∧
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
      (∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        V w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x) ∧
      (∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        G w (x,t) = PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (w.1 t) x) ∧
      (∀ w : d.X,
        (∫ t, f.1 t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (PParabolic.RotheData.fullF d y (G u y)) (G w y) +
            PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y (V u y - d.psiExtension y) * V w y
              ∂PParabolic.Existence.Rothe.productMeasure d) =
          ∫ y, d.q y * V w y ∂PParabolic.Existence.Rothe.productMeasure d) := by
  have h := Wiener.Existence.Rothe.cappedEvolutionCore_t70 hn d epsilon he
  unfold Wiener.Existence.Rothe.cappedEvolutionConclusion_t70 at h
  exact h

end Wiener.Existence.Rothe
end
