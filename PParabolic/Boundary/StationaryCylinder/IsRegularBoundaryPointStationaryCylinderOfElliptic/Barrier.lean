/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.Dirichlet.AffineLoad
public import PParabolic.Elliptic.IsRegularBoundaryPoint
public import PParabolic.Elliptic.Explicit.SquaredRadialDatum
public import PParabolic.Boundary.Geometry.StationaryCylinder
public import PParabolic.Supersolutions.Classes

import PParabolic.Elliptic.Dirichlet.AffineSolutions
import PParabolic.Elliptic.Dirichlet.StationaryLift
import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.ContinuousRepresentative
import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.PoissonLimit
import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.SquaredDatumBounds
import PParabolic.Analysis.Euclidean
import PParabolic.Analysis.MeasureTheory.ContinuousAEOrder
import PParabolic.Boundary.Regular.BarrierLocalityForward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PParabolic.Boundary.Regular.BarrierCharacterization

/-! Provider-specific constructions of the linked stationary barrier family. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic

open PParabolic.Internal.TierE

/-- Choose one unit-load
squared-datum witness and its continuous spatial representative, then use
positive scaling and the affine-time lift to give the linked barrier family
on the owned past cylinder. -/
theorem exists_stationary_poisson_barrier_functions {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (h0 : (0 : PParabolic.Space n) ∈ frontier D) :
    ∃ b : PParabolic.FunctionSpaces.W1pFunction D p.q,
      PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D PParabolic.Elliptic.squaredRadialDatum 1 b ∧
      ∃ u : PParabolic.Space n → ℝ,
        u =ᵐ[volume.restrict D] b.toFun ∧
        ContinuousOn u D ∧
        ((0 : PParabolic.Space n), (0 : ℝ)) ∈
          frontier (PParabolic.Boundary.stationaryPastUnitCylinder D) ∧
        ∃ w : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ (m : ℕ) (z : PParabolic.Space n × ℝ),
            w m z =
              (((m + 1 : ℕ) : ℝ) * u z.1 -
                (((m + 1 : ℕ) : ℝ) ^ (p.val - 1)) * z.2)) ∧
          ∀ m : ℕ,
            ContinuousOn (w m) (PParabolic.Boundary.stationaryPastUnitCylinder D) ∧
            PParabolic.IsWeakSolution p (PParabolic.Boundary.stationaryPastUnitCylinder D) (w m) := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Elliptic.squaredRadialDatum (n := n)) :=
    (PParabolic.Elliptic.squared_radial_datum_spec (n := n)).2.2.2.1
  obtain ⟨b, hb⟩ :=
    PParabolic.Elliptic.Internal.Comparison.exists_has_affine_constant_load hn p hp hpn hD hDb PParabolic.Elliptic.squaredRadialDatum hg 1
  obtain ⟨u, hu, hucont, _huBound⟩ :=
    PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic.exists_continuous_squared_datum_representative hn p hp hpn hD hDb 1 b hb
  rcases PParabolic.Boundary.stationary_unit_cylinder_geometry D hD hDb h0 with
    ⟨_, _, _, _, _, _, _, hPastFrontier, _⟩
  let w : ℕ → PParabolic.Space n × ℝ → ℝ := fun m z =>
    (((m + 1 : ℕ) : ℝ) * u z.1 -
      (((m + 1 : ℕ) : ℝ) ^ (p.val - 1)) * z.2)
  have hwcont (m : ℕ) :
      ContinuousOn (w m) (PParabolic.Boundary.stationaryPastUnitCylinder D) := by
    let c : ℝ := ((m + 1 : ℕ) : ℝ)
    have huFst :
        ContinuousOn (fun z : PParabolic.Space n × ℝ => u z.1)
          (PParabolic.Boundary.stationaryPastUnitCylinder D) :=
      hucont.comp continuousOn_fst (fun z hz => hz.1)
    change ContinuousOn
      (fun z : PParabolic.Space n × ℝ => c * u z.1 - c ^ (p.val - 1) * z.2)
      (PParabolic.Boundary.stationaryPastUnitCylinder D)
    exact (continuousOn_const.mul huFst).sub
      (continuousOn_const.mul continuousOn_snd)
  have hwsol (m : ℕ) :
      PParabolic.IsWeakSolution p (PParabolic.Boundary.stationaryPastUnitCylinder D) (w m) := by
    let c : ℝ := ((m + 1 : ℕ) : ℝ)
    have hc : 0 < c := by
      dsimp [c]
      positivity
    obtain ⟨b', hb', hbvalue, _hbgrad⟩ :=
      PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad.exists_smul p D PParabolic.Elliptic.squaredRadialDatum 1 b hb c hc
    have hbScaled :
        PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D (fun x => c • PParabolic.Elliptic.squaredRadialDatum x)
          (c ^ (p.val - 1)) b' := by
      simpa using hb'
    obtain ⟨G, _henergy, _hweak, htransport⟩ :=
      PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad.is_weak_solution_sub_time p D hD hDb (fun x => c • PParabolic.Elliptic.squaredRadialDatum x)
        (c ^ (p.val - 1)) b' hbScaled (-1) 0 (by norm_num)
    let v : PParabolic.Space n → ℝ := fun x => c • u x
    have hv : b'.toFun =ᵐ[volume.restrict D] v := by
      filter_upwards [hu] with x hx
      calc
        b'.toFun x = c • b.toFun x := congrFun hbvalue x
        _ = c • u x := by rw [← hx]
    have hsol := (htransport v hv).2
    simpa [w, v, c, PParabolic.Boundary.stationaryPastUnitCylinder, Nat.cast_add, Nat.cast_one,
      smul_eq_mul] using hsol
  refine ⟨b, hb, u, hu, hucont, hPastFrontier, w, ?_, ?_⟩
  · intro m z
    rfl
  · intro m
    exact ⟨hwcont m, hwsol m⟩

/-- On the single package, the unit-load Poisson limit gives a positive barrier
family at the origin. On the compact closure of the past cylinder, the gauge
`g(x)-t` is nonnegative and vanishes only at the origin. It is dominated at
every fixed scale by one member of that same family, and gives the separated
boundary liminf estimate. -/
theorem exists_squared_datum_barrier_gauge {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (h0 : (0 : PParabolic.Space n) ∈ frontier D)
    (hreg : PParabolic.Elliptic.IsRegularBoundaryPoint p D hD hDb ⟨0, h0⟩) :
    ∃ (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
      (u : PParabolic.Space n → ℝ)
      (w : ℕ → PParabolic.Space n × ℝ → ℝ)
      (d : PParabolic.Space n × ℝ → ℝ),
      PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D PParabolic.Elliptic.squaredRadialDatum 1 b ∧
      u =ᵐ[volume.restrict D] b.toFun ∧
      ContinuousOn u D ∧
      ((0 : PParabolic.Space n), (0 : ℝ)) ∈
        frontier (PParabolic.Boundary.stationaryPastUnitCylinder D) ∧
      (∀ (m : ℕ) (z : PParabolic.Space n × ℝ),
        w m z = (((m + 1 : ℕ) : ℝ) * u z.1 -
          (((m + 1 : ℕ) : ℝ) ^ (p.val - 1)) * z.2)) ∧
      (∀ m : ℕ,
        ContinuousOn (w m) (PParabolic.Boundary.stationaryPastUnitCylinder D) ∧
        PParabolic.IsWeakSolution p (PParabolic.Boundary.stationaryPastUnitCylinder D) (w m)) ∧
      (∀ (m : ℕ) (z : PParabolic.Space n × ℝ),
        z ∈ PParabolic.Boundary.stationaryPastUnitCylinder D → 0 < w m z) ∧
      (∀ m : ℕ,
        Tendsto (w m) (𝓝[PParabolic.Boundary.stationaryPastUnitCylinder D]
          ((0 : PParabolic.Space n), (0 : ℝ))) (𝓝 0)) ∧
      (∀ z : PParabolic.Space n × ℝ,
        d z = PParabolic.Elliptic.squaredRadialDatum z.1 - z.2) ∧
      ContinuousOn d (closure (PParabolic.Boundary.stationaryPastUnitCylinder D)) ∧
      IsCompact (closure (PParabolic.Boundary.stationaryPastUnitCylinder D)) ∧
      (∀ z ∈ closure (PParabolic.Boundary.stationaryPastUnitCylinder D),
        0 ≤ d z ∧ (d z = 0 ↔ z = ((0 : PParabolic.Space n), (0 : ℝ)))) ∧
      (∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, ∀ z ∈ PParabolic.Boundary.stationaryPastUnitCylinder D,
        (k : ℝ) * d z ≤ w m z) ∧
      (∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, ∀ ζ ∈ frontier (PParabolic.Boundary.stationaryPastUnitCylinder D),
        1 / (k : ℝ) ≤
          Real.sqrt (PParabolic.spatialLength (ζ.1 - (0 : PParabolic.Space n)) ^ 2 +
            (ζ.2 - (0 : ℝ)) ^ 2) →
        (k : EReal) ≤ Filter.liminf (fun z => (w m z : EReal))
          (𝓝[PParabolic.Boundary.stationaryPastUnitCylinder D] ζ)) := by
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Boundary.stationaryPastUnitCylinder D
  let ξ : PParabolic.Space n × ℝ := (0, 0)
  obtain ⟨b, hb, u, hu, hucont, hξfront, w, hwformula, hw⟩ :=
    exists_stationary_poisson_barrier_functions hn p hp hpn D hD hDb h0

  have hpastGeometry := PParabolic.Boundary.stationary_unit_cylinder_geometry D hD hDb h0
  rcases hpastGeometry with
    ⟨_, _, _, _, _, hUbounded, _, _, _⟩
  have hUcompact : IsCompact (closure U) := hUbounded.isCompact_closure

  have hgContinuous : ContinuousOn (PParabolic.Elliptic.squaredRadialDatum (n := n)) D :=
    (PParabolic.Analysis.continuous_spatialLength.pow 2).continuousOn
  have hgNonnegative : ∀ x : PParabolic.Space n,
      0 ≤ PParabolic.Elliptic.squaredRadialDatum x := (PParabolic.Elliptic.squared_radial_datum_spec (n := n)).2.1
  have hdatumLower :=
    (PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic.squared_datum_solution_ae_bounds hn p hp hD hDb 1 b hb).1 (by norm_num)
  have hdatumLowerU :
      PParabolic.Elliptic.squaredRadialDatum ≤ᵐ[volume.restrict D] u := by
    filter_upwards [hdatumLower, hu] with x hxg hxu
    exact hxg.trans_eq hxu.symm
  have hpointwiseLower : ∀ x ∈ D,
      PParabolic.Elliptic.squaredRadialDatum x ≤ u x :=
    PParabolic.Analysis.continuousOn_le_of_ae_le_space hD
      PParabolic.Elliptic.squaredRadialDatum u hgContinuous hucont hdatumLowerU

  have hpoissonLimit :=
    PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic.tendsto_unit_load_squared_datum_at_regular_origin hn p hp hpn D hD hDb h0 hreg b hb u hu hucont

  have hpositive : ∀ (m : ℕ) (z : PParabolic.Space n × ℝ),
      z ∈ U → 0 < w m z := by
    intro m z hz
    change z.1 ∈ D ∧ -1 < z.2 ∧ z.2 < 0 at hz
    have hc : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
    have hcpow : 0 < ((m + 1 : ℕ) : ℝ) ^ (p.val - 1) :=
      Real.rpow_pos_of_pos hc _
    have huNonnegative : 0 ≤ u z.1 :=
      (hgNonnegative z.1).trans (hpointwiseLower z.1 hz.1)
    have hfirst : 0 ≤ ((m + 1 : ℕ) : ℝ) * u z.1 :=
      mul_nonneg hc.le huNonnegative
    have hsecond : 0 < -(((m + 1 : ℕ) : ℝ) ^ (p.val - 1)) * z.2 :=
      calc
        0 < (((m + 1 : ℕ) : ℝ) ^ (p.val - 1)) * (-z.2) :=
          mul_pos hcpow (neg_pos.mpr hz.2.2)
        _ = -(((m + 1 : ℕ) : ℝ) ^ (p.val - 1)) * z.2 := by ring
    rw [hwformula m z]
    linarith

  have hfirstProjection :
      Tendsto (fun z : PParabolic.Space n × ℝ => z.1)
        (𝓝[U] ξ) (𝓝[D] (0 : PParabolic.Space n)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_fst.tendsto ξ).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    change z.1 ∈ D ∧ -1 < z.2 ∧ z.2 < 0 at hz
    exact hz.1
  have htimeProjection :
      Tendsto (fun z : PParabolic.Space n × ℝ => z.2)
        (𝓝[U] ξ) (𝓝 (0 : ℝ)) :=
    (continuous_snd.tendsto ξ).mono_left nhdsWithin_le_nhds
  have hspatialLimit :
      Tendsto (fun z : PParabolic.Space n × ℝ => u z.1)
        (𝓝[U] ξ) (𝓝 (0 : ℝ)) :=
    hpoissonLimit.comp hfirstProjection
  have hwLimit : ∀ m : ℕ,
      Tendsto (w m) (𝓝[U] ξ) (𝓝 (0 : ℝ)) := by
    intro m
    let c : ℝ := ((m + 1 : ℕ) : ℝ)
    let cp : ℝ := c ^ (p.val - 1)
    have hfirst : Tendsto (fun z : PParabolic.Space n × ℝ => c * u z.1)
        (𝓝[U] ξ) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hspatialLimit
    have hsecond : Tendsto (fun z : PParabolic.Space n × ℝ => cp * z.2)
        (𝓝[U] ξ) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul htimeProjection
    have hlim : Tendsto
        (fun z : PParabolic.Space n × ℝ => c * u z.1 - cp * z.2)
        (𝓝[U] ξ) (𝓝 0) := by
      simpa only [sub_self] using hfirst.sub hsecond
    have heq : w m = fun z => c * u z.1 - cp * z.2 := by
      funext z
      simpa only [c, cp] using hwformula m z
    rw [heq]
    exact hlim

  let d : PParabolic.Space n × ℝ → ℝ := fun z =>
    PParabolic.Elliptic.squaredRadialDatum z.1 - z.2
  have hdContinuous : Continuous d :=
    ((PParabolic.Analysis.continuous_spatialLength.pow 2).comp continuous_fst).sub continuous_snd
  have hdOnClosure : ContinuousOn d (closure U) := hdContinuous.continuousOn
  have hclosureParts (z : PParabolic.Space n × ℝ) (hz : z ∈ closure U) :
      z.1 ∈ closure D ∧ z.2 ∈ Set.Icc (-1 : ℝ) 0 := by
    have hz' : z ∈ closure D ×ˢ Set.Icc (-1 : ℝ) 0 := by
      change z ∈ closure (D ×ˢ Set.Ioo (-1 : ℝ) 0) at hz
      rw [closure_prod_eq, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0)] at hz
      exact hz
    exact hz'
  have hdProperties : ∀ z ∈ closure U,
      0 ≤ d z ∧ (d z = 0 ↔ z = ξ) := by
    intro z hz
    rcases hclosureParts z hz with ⟨_, ⟨_, ht⟩⟩
    have hg : 0 ≤ PParabolic.Elliptic.squaredRadialDatum z.1 := hgNonnegative z.1
    have hnonneg : 0 ≤ d z := by
      change 0 ≤ PParabolic.Elliptic.squaredRadialDatum z.1 - z.2
      linarith
    refine ⟨hnonneg, ?_⟩
    constructor
    · intro hzero
      have hgzero : PParabolic.Elliptic.squaredRadialDatum z.1 = 0 := by
        dsimp [d] at hzero
        nlinarith
      have htzero : z.2 = 0 := by
        dsimp [d] at hzero
        nlinarith
      have hxzero : z.1 = 0 :=
        ((PParabolic.Elliptic.squared_radial_datum_spec (n := n)).2.2.1 z.1).mp hgzero
      exact Prod.ext hxzero htzero
    · intro hzξ
      have hxzero : z.1 = 0 := congrArg Prod.fst hzξ
      have htzero : z.2 = 0 := congrArg Prod.snd hzξ
      have hgzero : PParabolic.Elliptic.squaredRadialDatum (0 : PParabolic.Space n) = 0 :=
        ((PParabolic.Elliptic.squared_radial_datum_spec (n := n)).2.2.1 0).mpr rfl
      simp [d, hxzero, htzero, hgzero]

  have hgrowth : ∀ k : ℕ, 1 ≤ k → ∃ m : ℕ,
      ∀ z ∈ U, (k : ℝ) * d z ≤ w m z := by
    intro k hk
    let m : ℕ := k - 1
    have hm : m + 1 = k := by
      dsimp [m]
      omega
    have hcast : ((m + 1 : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast hm
    have hbase : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hexponent : (1 : ℝ) ≤ p.val - 1 := by linarith
    have hpower : (k : ℝ) ≤ (k : ℝ) ^ (p.val - 1) := by
      calc
        (k : ℝ) = (k : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ ≤ (k : ℝ) ^ (p.val - 1) :=
          Real.rpow_le_rpow_of_exponent_le hbase hexponent
    refine ⟨m, ?_⟩
    intro z hz
    change z.1 ∈ D ∧ -1 < z.2 ∧ z.2 < 0 at hz
    have htimeNonneg : 0 ≤ -z.2 := le_of_lt (neg_pos.mpr hz.2.2)
    have hfirst : (k : ℝ) * PParabolic.Elliptic.squaredRadialDatum z.1 ≤
        ((m + 1 : ℕ) : ℝ) * u z.1 := by
      rw [hcast]
      exact mul_le_mul_of_nonneg_left
        (hpointwiseLower z.1 hz.1) (Nat.cast_nonneg k)
    have hsecond : (k : ℝ) * (-z.2) ≤
        (((m + 1 : ℕ) : ℝ) ^ (p.val - 1)) * (-z.2) := by
      rw [hcast]
      exact mul_le_mul_of_nonneg_right hpower htimeNonneg
    calc
      (k : ℝ) * d z =
          (k : ℝ) * PParabolic.Elliptic.squaredRadialDatum z.1 + (k : ℝ) * (-z.2) := by
            dsimp [d]
            ring
      _ ≤ ((m + 1 : ℕ) : ℝ) * u z.1 +
          (((m + 1 : ℕ) : ℝ) ^ (p.val - 1)) * (-z.2) :=
            add_le_add hfirst hsecond
      _ = w m z := by
            rw [hwformula]
            ring

  let wE : ℕ → PParabolic.Space n × ℝ → EReal := fun m z => (w m z : EReal)
  have hgrowthE : ∀ k : ℕ, 1 ≤ k → ∃ m : ℕ,
      ∀ z ∈ U, ((k : ℝ) * d z : EReal) ≤ wE m z := by
    intro k hk
    obtain ⟨m, hm⟩ := hgrowth k hk
    refine ⟨m, ?_⟩
    intro z hz
    change (((k : ℝ) * d z : ℝ) : EReal) ≤ (w m z : EReal)
    exact EReal.coe_le_coe_iff.mpr (hm z hz)
  have hseparation :=
    PParabolic.Boundary.Internal.Comparison.strong_growth_boundary_separation_on_closure
      U hUbounded ξ d hdOnClosure hdProperties wE hgrowthE

  refine ⟨b, u, w, d, hb, hu, hucont, hξfront, hwformula, hw, hpositive,
    hwLimit, ?_, hdOnClosure, hUcompact, hdProperties, hgrowth, ?_⟩
  · intro z
    rfl
  · simpa only [U, ξ, wE] using hseparation

/-- The family from the owned gauge,
coerced to `EReal`, is a strong barrier family on the past cylinder. -/
theorem exists_strong_stationary_barrier_family {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (h0 : (0 : PParabolic.Space n) ∈ frontier D)
    (hreg : PParabolic.Elliptic.IsRegularBoundaryPoint p D hD hDb ⟨0, h0⟩) :
    ∃ w : ℕ → PParabolic.Space n × ℝ → EReal,
      PParabolic.Supersolutions.Internal.Comparison.IsStrongBarrierFamily p
        (PParabolic.Boundary.stationaryPastUnitCylinder D) ((0 : PParabolic.Space n), (0 : ℝ)) w := by
  obtain ⟨b, u, w, d, hb, hu, hucont, hξfront, hwformula, hw,
      hpositive, hwlimit, hdformula, hdcont, hcompact, hdprop, hgrowth,
      hseparation⟩ :=
    exists_squared_datum_barrier_gauge hn p hp hpn D hD hDb h0 hreg
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Boundary.stationaryPastUnitCylinder D
  let ξ : PParabolic.Space n × ℝ := ((0 : PParabolic.Space n), (0 : ℝ))
  let wE : ℕ → PParabolic.Space n × ℝ → EReal := fun j z => (w j z : EReal)

  have hU : IsOpen U := by
    rcases PParabolic.Boundary.stationary_unit_cylinder_geometry D hD hDb h0 with
      ⟨_, _, _, _, hU, _, _, _, _⟩
    exact hU

  have hweakSuper (j : ℕ) : PParabolic.IsWeakSupersolution p U (w j) := by
    rcases hw j with ⟨_, hsolution⟩
    rcases hsolution with ⟨hSobolev, ⟨G, hG, heq⟩⟩
    exact ⟨hSobolev, G, hG, fun φ _hφ => le_of_eq (heq φ).symm⟩

  have hsuperparabolic (j : ℕ) : PParabolic.IsSuperparabolic p U (wE j) := by
    have h :=
      PParabolic.Boundary.Internal.Comparison.continuous_weak_supersolution_is_superparabolic
        hn p U hU (w j) (hw j).1 (hweakSuper j)
    simpa only [wE] using h

  have hfamily :
      PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily p U ξ wE := by
    refine ⟨?_, ?_⟩
    · intro j
      refine ⟨?_, hsuperparabolic j, ?_⟩
      · intro z hz
        exact EReal.coe_pos.mpr (hpositive j z hz)
      · have hlim := (continuous_coe_real_ereal.tendsto 0).comp (hwlimit j)
        change Tendsto (Real.toEReal ∘ w j)
          (𝓝[PParabolic.Boundary.stationaryPastUnitCylinder D] ((0 : PParabolic.Space n), (0 : ℝ)))
          (𝓝 (0 : EReal))
        exact hlim
    · simpa only [wE] using hseparation

  have hstrong :
      PParabolic.Supersolutions.Internal.Comparison.IsStrongBarrierFamily p U ξ wE := by
    refine ⟨hfamily, ?_, d, hdcont, hdprop, ?_⟩
    · intro j
      change ContinuousOn (Real.toEReal ∘ w j) (PParabolic.Boundary.stationaryPastUnitCylinder D)
      exact continuous_coe_real_ereal.comp_continuousOn (hw j).1
    · intro k hk
      obtain ⟨j, hj⟩ := hgrowth k hk
      refine ⟨j, ?_⟩
      intro z hz
      exact EReal.coe_le_coe_iff.mpr (hj z hz)

  exact ⟨wE, by simpa only [U, ξ] using hstrong⟩

end PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic

end
