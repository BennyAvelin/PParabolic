/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.IsRegularBoundaryPoint
public import PParabolic.Elliptic.UpperPerronClass
public import PParabolic.Elliptic.Dirichlet.AffineLoad
public import PParabolic.Elliptic.Explicit.SquaredRadialDatum
public import PParabolic.Analysis.Geometry.CompactExhaustion
public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.ExhaustionSetup

import PParabolic.Analysis.Euclidean
import PParabolic.Analysis.MeasureTheory.ContinuousAEOrder
import PParabolic.Dirichlet.BoxUnion.Geometry.CompactExhaustion
import PParabolic.Elliptic.Dirichlet.AffineSolutions
import PParabolic.Elliptic.Dirichlet.CofinalSmoothApproximation
import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.ExhaustionFlux
import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.ExhaustionLimit
import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.SquaredDatumBounds
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Closure
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith

/-! The squared radial datum collar and Perron estimates used in the elliptic boundary regularity proof. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic


private theorem local_collar {n : ℕ}
    (D : Set (PParabolic.Space n)) (v : PParabolic.Space n → EReal)
    (g : PParabolic.Space n → ℝ) (hg : Continuous g)
    (hbound : ∃ c : ℝ, ∀ x ∈ D, (c : EReal) ≤ v x)
    (hlim : ∀ z : frontier D,
      (g z.1 : EReal) ≤ Filter.liminf v (𝓝[D] (z : PParabolic.Space n)))
    (δ : ℝ) (hδ : 0 < δ) (z : PParabolic.Space n) (hz : z ∈ frontier D) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, dist x z < r → x ∈ D →
      ((g x - δ : ℝ) : EReal) ≤ v x := by
  rcases hbound with ⟨c, hc⟩
  have hδhalf : 0 < δ / 2 := by linarith
  have hlimstrict : ((g z - δ / 2 : ℝ) : EReal) <
      Filter.liminf v (𝓝[D] (z : PParabolic.Space n)) := by
    apply (EReal.coe_lt_coe_iff.mpr (by linarith : g z - δ / 2 < g z)).trans_le
    exact hlim ⟨z, hz⟩
  have hboundEvent : ∀ᶠ x in 𝓝[D] z, (c : EReal) ≤ v x := by
    rw [eventually_nhdsWithin_iff]
    exact Eventually.of_forall fun x hx => hc x hx
  have hbounded : (𝓝[D] z).IsBoundedUnder (· ≥ ·) v :=
    isBoundedUnder_of_eventually_ge hboundEvent
  have hlimEvent : ∀ᶠ x in 𝓝[D] z, ((g z - δ / 2 : ℝ) : EReal) < v x :=
    Filter.eventually_lt_of_lt_liminf hlimstrict hbounded
  have hlimEvent' : ∀ᶠ x in 𝓝 z,
      x ∈ D → ((g z - δ / 2 : ℝ) : EReal) < v x :=
    eventually_nhdsWithin_iff.mp hlimEvent
  have hcontEvent : ∀ᶠ x in 𝓝 z, dist (g x) (g z) < δ / 2 :=
    hg.continuousAt.eventually (Metric.ball_mem_nhds (g z) hδhalf)
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp (hlimEvent'.and hcontEvent)
  refine ⟨r, hr, ?_⟩
  intro x hdist hxD
  obtain ⟨hlimx, hcontx⟩ := hnear hdist
  have hcontx' : |g x - g z| < δ / 2 := by simpa [Real.dist_eq] using hcontx
  have hupper : g x - g z < δ / 2 := (abs_lt.mp hcontx').2
  have hreal : g x - δ ≤ g z - δ / 2 := by linarith
  have hEReal : ((g x - δ : ℝ) : EReal) ≤ ((g z - δ / 2 : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr hreal
  exact hEReal.trans (le_of_lt (hlimx hxD))

/-- Every upper elliptic Perron
member for the squared datum dominates `g - δ` on one positive metric collar
of the whole original frontier. The radius depends on the member and tolerance,
but no exhaustion stage or auxiliary domain enters its choice. -/
theorem exists_squared_datum_upper_perron_collar {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (v : PParabolic.Space n → EReal)
    (hv : v ∈ PParabolic.Elliptic.upperPerronClass p D hD hDb
      (fun z => (PParabolic.Elliptic.squaredRadialDatum z.1 : EReal)))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ D,
      Metric.infDist x (frontier D) < ρ →
        ((PParabolic.Elliptic.squaredRadialDatum x - δ : ℝ) : EReal) ≤ v x := by
  classical
  by_cases hDempty : D = ∅
  · refine ⟨1, by norm_num, ?_⟩
    intro x hxD
    rw [hDempty] at hxD
    exact False.elim hxD
  · have hDne : D.Nonempty := Set.nonempty_iff_ne_empty.mpr hDempty
    have hDne_univ := PParabolic.Analysis.ne_univ_of_is_bounded_space hn D hDb
    have hfrontier_ne : (frontier D).Nonempty :=
      nonempty_frontier_iff.mpr ⟨hDne, hDne_univ⟩
    have hfrontier_compact : IsCompact (frontier D) := by
      apply Metric.isCompact_iff_isClosed_bounded.mpr
      exact ⟨isClosed_frontier, hDb.closure.subset frontier_subset_closure⟩
    change PParabolic.Elliptic.IsPSuperharmonic p D hD v ∧
      (∃ c : ℝ, ∀ x ∈ D, (c : EReal) ≤ v x) ∧
      (∀ z : frontier D,
        (PParabolic.Elliptic.squaredRadialDatum z.1 : EReal) ≤
          Filter.liminf v (𝓝[D] (z : PParabolic.Space n))) at hv
    rcases hv with ⟨_, hbound, hlim⟩
    have hg : Continuous (PParabolic.Elliptic.squaredRadialDatum : PParabolic.Space n → ℝ) :=
      PParabolic.Analysis.continuous_spatialLength.pow 2
    let r : frontier D → ℝ := fun z =>
      Classical.choose (local_collar D v PParabolic.Elliptic.squaredRadialDatum hg
        hbound hlim δ hδ z.1 z.2)
    have hr : ∀ z : frontier D, 0 < r z ∧
        ∀ x, dist x z.1 < r z → x ∈ D →
          ((PParabolic.Elliptic.squaredRadialDatum x - δ : ℝ) : EReal) ≤ v x := by
      intro z
      exact Classical.choose_spec (local_collar D v PParabolic.Elliptic.squaredRadialDatum hg
        hbound hlim δ hδ z.1 z.2)
    let U : Set (PParabolic.Space n) :=
      ⋃ z : frontier D, Metric.ball z.1 (r z)
    have hUopen : IsOpen U := isOpen_iUnion fun z => Metric.isOpen_ball
    have hfrontier_subset_U : frontier D ⊆ U := by
      intro x hx
      let z : frontier D := ⟨x, hx⟩
      have hxin : (x : PParabolic.Space n) ∈ Metric.ball z.1 (r z) := by
        apply Metric.mem_ball_self
        exact (hr z).1
      exact Set.mem_iUnion.mpr ⟨z, hxin⟩
    obtain ⟨ρ, hρ, hthick⟩ :=
      hfrontier_compact.exists_thickening_subset_open hUopen hfrontier_subset_U
    refine ⟨ρ, hρ, ?_⟩
    intro x hxD hxinf
    have hxthick : x ∈ Metric.thickening ρ (frontier D) :=
      (Metric.mem_thickening_iff_infDist_lt hfrontier_ne).2 hxinf
    rcases Set.mem_iUnion.mp (hthick hxthick) with ⟨z, hxz⟩
    exact (hr z).2 x hxz hxD

/-- For one fixed exhaustion and its
fixed affine harmonic stages, every member of the squared-datum upper
elliptic Perron class dominates each sufficiently late shifted stage on that
stage, pointwise. -/
theorem shifted_harmonic_stage_le_upper_class {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (N : ℕ → ℕ)
    (lo hi : (m : ℕ) → Fin (N m) → PParabolic.Space n)
    (hclosureCompact : ∀ m,
      IsCompact (closure (stageDomain N lo hi m)))
    (hclosureWithin : ∀ m, closure (stageDomain N lo hi m) ⊆ D)
    (hcoreCovered : ∀ m,
      PParabolic.Analysis.compactInnerCore D m ⊆ stageDomain N lo hi m)
    (hopen : ∀ m, IsOpen (stageDomain N lo hi m))
    (b : (m : ℕ) → PParabolic.FunctionSpaces.W1pFunction
      (stageDomain N lo hi m) p.q)
    (h : (m : ℕ) → PParabolic.Space n → ℝ)
    (hb : ∀ m, PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p (stageDomain N lo hi m)
      PParabolic.Elliptic.squaredRadialDatum 0 (b m))
    (hstage : ∀ m,
      h m =ᵐ[volume.restrict (stageDomain N lo hi m)] (b m).toFun ∧
      ContinuousOn (h m) (closure (stageDomain N lo hi m)) ∧
      (∀ x ∈ frontier (stageDomain N lo hi m),
        h m x = PParabolic.Elliptic.squaredRadialDatum x))
    (v : PParabolic.Space n → EReal)
    (hv : v ∈ PParabolic.Elliptic.upperPerronClass p D hD hDb
      (fun z => (PParabolic.Elliptic.squaredRadialDatum z.1 : EReal)))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀, ∀ m ≥ m₀, ∀ x ∈ stageDomain N lo hi m,
      ((h m x - δ : ℝ) : EReal) ≤ v x := by
  obtain ⟨ρ, hρ, hcollar⟩ := exists_squared_datum_upper_perron_collar hn p D hD hDb v hv δ hδ
  change PParabolic.Elliptic.IsPSuperharmonic p D hD v ∧
    (∃ c : ℝ, ∀ x ∈ D, (c : EReal) ≤ v x) ∧
    (∀ z : frontier D,
      (PParabolic.Elliptic.squaredRadialDatum z.1 : EReal) ≤
        Filter.liminf v (𝓝[D] (z : PParabolic.Space n))) at hv
  rcases hv with ⟨hvSuper, _, _⟩
  change LowerSemicontinuousOn v D ∧
    (∀ x ∈ D, v x ≠ ⊥) ∧
    (∀ x ∈ D, ∃ y ∈ connectedComponentIn D x, v y < ⊤) ∧
    (∀ (V : Set (PParabolic.Space n)) (hV : IsOpen V),
      IsCompact (closure V) → closure V ⊆ D →
        ∀ u : PParabolic.Space n → ℝ, ContinuousOn u (closure V) →
          PParabolic.Elliptic.IsPHarmonic p V hV u →
            (∀ x ∈ frontier V, (u x : EReal) ≤ v x) →
              ∀ x ∈ V, (u x : EReal) ≤ v x) at hvSuper
  rcases hvSuper with ⟨_, _, _, hcomparison⟩
  have hcore := PParabolic.Analysis.compact_inner_core_exhausts hn D hD hDb
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (ρ⁻¹)
  have hρInv : ρ⁻¹ < ((m₀ + 1 : ℕ) : ℝ) := by
    calc
      ρ⁻¹ < (m₀ : ℝ) := hm₀
      _ < (m₀ : ℝ) + 1 := lt_add_one _
      _ = ((m₀ + 1 : ℕ) : ℝ) := by simp
  have hthreshold : (1 : ℝ) / ((m₀ + 1 : ℕ) : ℝ) < ρ := by
    have h := one_div_lt_one_div_of_lt (inv_pos.mpr hρ) hρInv
    simpa only [one_div, inv_inv] using h
  have hsmall : ∀ m ≥ m₀,
      (1 : ℝ) / ((m + 1 : ℕ) : ℝ) < ρ := by
    intro m hm
    have hden : ((m₀ + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_le_add_right hm 1)
    have hrecip :
        (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
          (1 : ℝ) / ((m₀ + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) hden
    exact hrecip.trans_lt hthreshold
  refine ⟨m₀, ?_⟩
  intro m hm x hx
  have hshift : PParabolic.Elliptic.IsPHarmonic p
      (stageDomain N lo hi m) (hopen m)
      (fun x => h m x - δ) := by
    exact (PParabolic.Elliptic.Internal.Comparison.is_p_harmonic_add_const_of_affine_zero_load p (hopen m)
      (hDb.subset (subset_trans subset_closure (hclosureWithin m)))
      PParabolic.Elliptic.squaredRadialDatum (b m) (hb m) (h m)
      ((hstage m).2.1.mono subset_closure) (hstage m).1).2.1 δ
  have hboundary : ∀ y ∈ frontier (stageDomain N lo hi m),
      ((h m y - δ : ℝ) : EReal) ≤ v y := by
    intro y hy
    have hyD : y ∈ D := hclosureWithin m (frontier_subset_closure hy)
    have hynotStage : y ∉ stageDomain N lo hi m := by
      intro hyin
      have hyIntersect :
          y ∈ stageDomain N lo hi m ∩
            frontier (stageDomain N lo hi m) := ⟨hyin, hy⟩
      rw [(hopen m).inter_frontier_eq] at hyIntersect
      exact hyIntersect.elim
    have hynear : Metric.infDist y (frontier D) < ρ :=
      lt_trans (hcore.2.2.2 m y hyD
        (fun hycore => hynotStage (hcoreCovered m hycore))) (hsmall m hm)
    rw [(hstage m).2.2 y hy]
    exact hcollar y hyD hynear
  have hcontshift : ContinuousOn (fun x => h m x - δ)
      (closure (stageDomain N lo hi m)) := by
    exact (hstage m).2.1.sub continuousOn_const
  have hcompare := hcomparison
    (stageDomain N lo hi m) (hopen m) (hclosureCompact m)
    (hclosureWithin m) (fun x => h m x - δ)
    hcontshift hshift hboundary
  exact hcompare x hx

/-- The fixed
zero-load affine solution for the squared radial datum lies below the upper
elliptic Perron envelope almost everywhere on every bounded open domain. -/
theorem ae_le_upper_perron_of_squared_datum {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hb : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D PParabolic.Elliptic.squaredRadialDatum 0 b) :
    ∀ᵐ x ∂volume.restrict D,
      (b.toFun x : EReal) ≤
        ⨅ v : PParabolic.Elliptic.upperPerronClass p D hD hDb
          (fun z => (PParabolic.Elliptic.squaredRadialDatum z.1 : EReal)), v.val x := by
  classical
  obtain ⟨N, lo, hi, M, C, hbox, hfaces, hclosure, hcore, hnested,
    hcomponents, hcoverage⟩ := PParabolic.Dirichlet.Internal.Comparison.exists_distinct_box_union_exhaustion hn D hD hDb
  have hclosureWithin : ∀ k,
      closure (stageDomain N lo hi k) ⊆ D := by
    intro k
    simpa [stageDomain] using (hclosure k).2
  have hclosureCompact : ∀ k,
      IsCompact (closure (stageDomain N lo hi k)) := by
    intro k
    simpa [stageDomain] using (hclosure k).1
  have hcomponents' : ∀ m,
      stageDomain N lo hi m = ⋃ k, C m k ∧
        (∀ k, (C m k).Nonempty ∧ IsOpen (C m k) ∧
          Bornology.IsBounded (C m k) ∧ IsConnected (C m k) ∧
          PParabolic.Analysis.HasLipschitzBoundary (C m k)) ∧
        Pairwise (fun k l => Disjoint (closure (C m k)) (closure (C m l))) := by
    intro m
    exact ⟨(hcomponents m).1, (hcomponents m).2.1, (hcomponents m).2.2.2⟩
  obtain ⟨hopen, stageB, stageH, stageExt, hstageLoad, hstage, hExtIn,
      hExtOut⟩ :=
    exists_squared_datum_harmonic_stages hn p hp hpn D hDb N lo hi M C
      (fun m => (hclosure m).2) hcomponents'
  obtain ⟨z0, φ, m, w, happroxValue, hφfacts, hm, hmTendsto,
      hvalueApprox, hgradApprox, hw⟩ :=
    PParabolic.Elliptic.Internal.Comparison.exists_smooth_affine_approximation_on_cofinal_box_stages N lo hi hcoverage p PParabolic.Elliptic.squaredRadialDatum b hb.1
  obtain ⟨G, z, B, hGvalue, hGphysical, hBTrace, hzValue, hzGradStage,
      hzOutside, hBvalue, hBgradInside, hBgradOutside⟩ :=
    exists_extended_affine_stages p D hD hDb N lo hi
      hclosureWithin hopen stageB stageH stageExt
      (fun k => (hstageLoad k).1) (fun k => (hstage k).1)
      hExtIn hExtOut
  obtain ⟨q, Q, V, hqValue, hQextension, hVvalue, hQvalue, hQgrad⟩ :=
    exists_matched_stage_euler_tests p D hD hDb N lo hi hclosureWithin hopen
      PParabolic.Elliptic.squaredRadialDatum stageB (fun k => (hstageLoad k).1) stageH stageExt
      (fun k => (hstage k).1) hExtIn hExtOut G hGvalue B hBvalue φ m w
      (fun k => (hφfacts k).1) (fun k => (hφfacts k).2.1)
      (fun k => (hφfacts k).2.2) hw
  have henergy :=
    exhaustion_flux_norm_le p D hD hDb N lo hi
      hclosureWithin hopen stageB hstageLoad
      G hGvalue hGphysical z B hzGradStage
      (fun k => (hzOutside k).mono fun x hx hout i => (hx hout).2 i)
      hBgradInside hBgradOutside
  have hgradient :=
    tendsto_exhaustion_gradient p (le_of_lt hp) D hD hDb b hb G hGvalue hGphysical
      (stageDomain N lo hi)
      hopen (fun k => subset_trans subset_closure (hclosureWithin k)) stageB
      hstageLoad B hBgradInside z0 φ m w happroxValue
      (fun k => (hφfacts k).1) (fun k => (hφfacts k).2.1)
      (fun k => (hφfacts k).2.2) hw hgradApprox q Q V hQextension hVvalue
      hQgrad henergy
  obtain ⟨σ, hσ, hmσ, E, hEsubset, hEae, hEconv⟩ :=
    exists_common_ae_exhaustion_limit hn p D hD hDb b hb.1 m hm stageExt B hBTrace hBvalue
      hgradient
  filter_upwards [hEae] with x hxE
  have hxD : x ∈ D := hEsubset hxE
  have hforClass : ∀ v : PParabolic.Elliptic.upperPerronClass p D hD hDb
      (fun z => (PParabolic.Elliptic.squaredRadialDatum z.1 : EReal)),
      (b.toFun x : EReal) ≤ v.val x := by
    intro v
    have hforall : ∀ y : ℝ, v.val x < (y : EReal) →
        (b.toFun x : EReal) ≤ y := by
      intro y hvy
      by_contra hnot
      have hyb : y < b.toFun x := by
        apply lt_of_not_ge
        intro hby
        exact hnot (EReal.coe_le_coe_iff.mpr hby)
      let ε : ℝ := (b.toFun x - y) / 2
      have hε : 0 < ε := by
        dsimp [ε]
        linarith
      obtain ⟨m₀, hm₀⟩ :=
        shifted_harmonic_stage_le_upper_class hn p D hD hDb N lo hi
          hclosureCompact hclosureWithin hcore hopen stageB stageH hstageLoad
          (fun k => ⟨(hstage k).1, (hstage k).2.1, (hstage k).2.2.1⟩)
          v.val v.property (ε / 2) (by positivity)
      obtain ⟨m₁, hm₁⟩ :=
        hcoverage {x} isCompact_singleton (singleton_subset_iff.mpr hxD)
      have hindex : ∀ᶠ l : ℕ in atTop, max m₀ m₁ ≤ (m ∘ σ) l := by
        exact hmσ.tendsto_atTop.eventually
          (eventually_atTop.2 ⟨max m₀ m₁, fun _ h => h⟩)
      have hclose : ∀ᶠ l : ℕ in atTop,
          stageExt (m (σ l)) x ∈ Metric.ball (b.toFun x) (ε / 2) :=
        (hEconv x hxE).eventually
          (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 2))
      have hbound : ∀ᶠ l : ℕ in atTop,
          ((b.toFun x - ε : ℝ) : EReal) ≤ v.val x := by
        filter_upwards [hindex, hclose]
          with l hlIndex hlClose
        have hm₀l : m₀ ≤ m (σ l) := le_trans (le_max_left m₀ m₁) hlIndex
        have hm₁l : m₁ ≤ m (σ l) := le_trans (le_max_right m₀ m₁) hlIndex
        have hxStage : x ∈ stageDomain N lo hi (m (σ l)) :=
          hm₁ (m (σ l)) hm₁l (Set.mem_singleton x)
        have hstageBound := hm₀ (m (σ l)) hm₀l x hxStage
        rw [← hExtIn (m (σ l)) x hxStage] at hstageBound
        have hdist : |stageExt (m (σ l)) x - b.toFun x| < ε / 2 := by
          have hball := Metric.mem_ball.mp hlClose
          simpa only [Real.dist_eq, abs_sub_comm] using hball
        have hreal : b.toFun x - ε < stageExt (m (σ l)) x - ε / 2 := by
          have hlower := (abs_lt.mp hdist).1
          linarith
        exact (EReal.coe_lt_coe_iff.mpr hreal).le.trans hstageBound
      have hrealUpper : b.toFun x - ε ≤ y := by
        have hle := le_of_tendsto tendsto_const_nhds hbound
        exact EReal.coe_le_coe_iff.mp (hle.trans hvy.le)
      dsimp [ε] at hrealUpper
      linarith
    exact EReal.le_of_forall_lt_iff_le.mp hforall
  exact le_iInf hforClass

/-- Every continuous
representative of the zero-load affine squared-datum solution tends to the
boundary value at an elliptically regular origin. -/
theorem tendsto_squared_datum_of_elliptic_regularity {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (h0 : (0 : PParabolic.Space n) ∈ frontier D)
    (hreg : PParabolic.Elliptic.IsRegularBoundaryPoint p D hD hDb ⟨0, h0⟩)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hb : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D PParabolic.Elliptic.squaredRadialDatum 0 b)
    (h : PParabolic.Space n → ℝ)
    (hmatch : h =ᵐ[volume.restrict D] b.toFun)
    (hh : ContinuousOn h D) :
    Tendsto h (𝓝[D] (0 : PParabolic.Space n)) (𝓝 0) := by
  have hg0 : PParabolic.Elliptic.squaredRadialDatum (0 : PParabolic.Space n) = 0 :=
    ((PParabolic.Elliptic.squared_radial_datum_spec (n := n)).2.2.1 0).mpr rfl
  have hg_nonneg : ∀ x, 0 ≤ PParabolic.Elliptic.squaredRadialDatum x :=
    (PParabolic.Elliptic.squared_radial_datum_spec (n := n)).2.1
  have hgcont : ContinuousOn PParabolic.Elliptic.squaredRadialDatum D :=
    (PParabolic.Analysis.continuous_spatialLength.pow 2).continuousOn
  have hdatumLower :=
    (squared_datum_solution_ae_bounds hn p hp hD hDb 0 b hb).1 le_rfl
  have hdatumLowerH :
      PParabolic.Elliptic.squaredRadialDatum ≤ᵐ[volume.restrict D] h := by
    filter_upwards [hdatumLower, hmatch] with x hxb hxh
    exact hxb.trans_eq hxh.symm
  have hLower : ∀ x ∈ D, PParabolic.Elliptic.squaredRadialDatum x ≤ h x :=
    PParabolic.Analysis.continuousOn_le_of_ae_le_space hD PParabolic.Elliptic.squaredRadialDatum h hgcont hh hdatumLowerH

  let f := PParabolic.Elliptic.squaredRadialFrontierDatum D
  let envelope : PParabolic.Space n → EReal := fun y =>
    ⨅ v : PParabolic.Elliptic.upperPerronClass p D hD hDb
      (fun z => (f z : EReal)), v.val y
  have henvelopeLimit :
      Tendsto envelope (𝓝[D] (0 : PParabolic.Space n)) (𝓝 (0 : EReal)) := by
    have h := hreg f
    simpa only [envelope, f, PParabolic.Elliptic.squared_radial_frontier_datum_apply, hg0, EReal.coe_zero] using h

  have hupperNear : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x in 𝓝[D] (0 : PParabolic.Space n), h x < ε := by
    intro ε hε
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hεE : (0 : EReal) < (δ : EReal) :=
      EReal.coe_lt_coe_iff.mpr hδ
    have henvEventually : ∀ᶠ x in 𝓝[D] (0 : PParabolic.Space n),
        envelope x < (δ : EReal) :=
      henvelopeLimit.eventually (Iio_mem_nhds hεE)
    rcases (Metric.nhdsWithin_basis_ball.eventually_iff.mp henvEventually) with
      ⟨r, hr, hball⟩
    let V : Set (PParabolic.Space n) := Metric.ball 0 r ∩ D
    have hV : IsOpen V := Metric.isOpen_ball.inter hD
    have hVsubD : V ⊆ D := inter_subset_right
    have hVbound : ∀ x ∈ V, envelope x < (δ : EReal) := by
      intro x hx
      exact hball ⟨hx.1, hx.2⟩
    have hperron := ae_le_upper_perron_of_squared_datum hn p hp hpn D hD hDb b hb
    have hperronV : ∀ᵐ x ∂volume.restrict V,
        (b.toFun x : EReal) ≤ envelope x :=
      ae_mono (Measure.restrict_mono hVsubD le_rfl) hperron
    have hmatchV : h =ᵐ[volume.restrict V] b.toFun :=
      ae_mono (Measure.restrict_mono hVsubD le_rfl) hmatch
    have hupperAE : h ≤ᵐ[volume.restrict V] (fun _ => δ) := by
      filter_upwards [hperronV, hmatchV, ae_restrict_mem hV.measurableSet]
        with x hxb hxmatch hxV
      have hxe : (h x : EReal) ≤ (δ : EReal) := by
        rw [hxmatch]
        exact hxb.trans (hVbound x hxV).le
      exact EReal.coe_le_coe_iff.mp hxe
    have hupperPoint : ∀ x ∈ V, h x ≤ δ :=
      PParabolic.Analysis.continuousOn_le_of_ae_le_space hV h (fun _ => δ) (hh.mono hVsubD) continuousOn_const hupperAE
    have hVmem : V ∈ 𝓝[D] (0 : PParabolic.Space n) := by
      change Metric.ball 0 r ∩ D ∈ 𝓝[D] (0 : PParabolic.Space n)
      exact inter_mem
        (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr))
        self_mem_nhdsWithin
    filter_upwards [hVmem] with x hx
    exact lt_of_le_of_lt (hupperPoint x hx) (by dsimp [δ]; linarith)

  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [eventually_mem_nhdsWithin] with x hxD
    exact lt_of_lt_of_le ha (le_trans (hg_nonneg x) (hLower x hxD))
  · intro a ha
    filter_upwards [hupperNear (a / 2) (by linarith)] with x hx
    linarith

end PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic

end
