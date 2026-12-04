/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
public import PParabolic.Obstacle.Shifted.StrongShiftedFluxConvergence
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.CommonWeakLimitData
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.Regularization
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.SmoothApprox
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Wiener
open scoped ENNReal Topology

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Step1PhysicalLimits (p : PParabolic.Exponent) (n : ℕ)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) : Prop :=
  ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
    let w := F.limit g data a
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g w.G ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g w.u w.U ∧
    w.U (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos) = 0 ∧
    ∀ seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
          ‖(F.limit g data (seq.fields k).coefficient).U t - w.U t‖ < ε) ∧
      Tendsto (fun k =>
        (F.limit g data (seq.fields k).coefficient).G
          (F.limit g data (seq.fields k).coefficient).u) atTop
        (𝓝 (w.G w.u))

/-- Regularized identification, source representatives, initial trace, and background approximation limits for one family. -/
private def C30Step1Output (p : PParabolic.Exponent) (n : ℕ) : Prop :=
  ∃ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Step1PhysicalLimits p n F

private def C30C26Input (p : PParabolic.Exponent) (n : ℕ) : Prop :=
  ∀ (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d)
    (smooth : (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b)),
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26ParentStatement d r smooth pin

private def c30_reference_delta (p : PParabolic.Exponent) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p :=
  if hp : p.val ≤ 2 then ⟨1, by simp [hp]⟩ else ⟨0, by simp [hp]⟩

private def c30_zero_background {n : ℕ} (p : PParabolic.Exponent) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g :=
  { neighborhood := Set.univ
    isOpen_neighborhood := isOpen_univ
    field := 0
    smooth := contDiffOn_const
    covers := Set.subset_univ _
    memLp := MemLp.zero }

private def c30_zero_datum {n : ℕ} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g :=
  { q := 0
    q_nonpos := by
      filter_upwards [Lp.coeFn_zero (E := ℝ) (p := ∞) (μ := volume.restrict g.Q)] with y hy
      exact le_of_eq hy
    psi := 0
    psi_smooth := contDiff_const
    psi_compact := HasCompactSupport.zero
    psi_support := by simp
    psi_nonpos := by intro y _; exact le_refl _ }

private def c30_reference_data {n : ℕ} (p : PParabolic.Exponent) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) : PParabolic.ShiftedObstacleData n p :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data (c30_zero_background p g) (c30_reference_delta p)

private def c30_background_to_source {n : ℕ} {p : PParabolic.Exponent}
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background (c30_reference_data p g data)) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g :=
  { neighborhood := b.neighborhood
    isOpen_neighborhood := b.isOpen_neighborhood
    field := b.field
    smooth := b.smooth
    covers := b.covers
    memLp := b.memLp }

private def c30_source_to_background {n : ℕ} {p : PParabolic.Exponent}
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background (c30_reference_data p g data) :=
  { neighborhood := b.neighborhood
    isOpen_neighborhood := b.isOpen_neighborhood
    field := b.field
    smooth := b.smooth
    covers := b.covers
    memLp := b.memLp }

private def c30_local_regularized {n : ℕ} {p : PParabolic.Exponent}
    (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily (c30_reference_data p g data) :=
  fun b δ => R.solution g data (c30_background_to_source g data b) δ

local notation "C30Delta" => {δ : NNReal // 0 < δ ∧ δ ≤ 1}

private def C30LocalSmoothSpec {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d)
    (smooth : (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d) : Prop :=
  (∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b)) ∧
  (∀ (hp : p.val ≤ 2) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d),
    Tendsto (fun δ : C30Delta =>
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.regPath d r b ⟨δ.val, by simpa only [if_pos hp] using δ.property⟩)
      (comap (Subtype.val : C30Delta → NNReal) (nhdsWithin 0 (Set.Ioi 0)))
      (𝓝 (smooth b).U) ∧
    Tendsto (fun δ : C30Delta =>
      let δ' : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨δ.val, by simpa only [if_pos hp] using δ.property⟩
      (r b δ').maps.G (r b δ').lim.u)
      (comap (Subtype.val : C30Delta → NNReal) (nhdsWithin 0 (Set.Ioi 0)))
      (𝓝 ((smooth b).G (smooth b).u)))

private def c30_local_smooth {n : ℕ} {p : PParabolic.Exponent}
    (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) :
    (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background (c30_reference_data p g data)) →
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit (c30_reference_data p g data) :=
  Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_smooth_limit_family (c30_reference_data p g data)
    (c30_local_regularized R g data))

private theorem c30_local_smooth_spec {n : ℕ} {p : PParabolic.Exponent}
    (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) :
    C30LocalSmoothSpec (c30_reference_data p g data)
      (c30_local_regularized R g data) (c30_local_smooth R g data) :=
  Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_smooth_limit_family (c30_reference_data p g data)
    (c30_local_regularized R g data))

private def c30_local_limit {n : ℕ} {p : PParabolic.Exponent}
    (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) (hC26 : C30C26Input p n)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) :
    Lp (PParabolic.HilbertVec n) p.q g.μ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit (c30_reference_data p g data) :=
  Classical.choose (hC26 (c30_reference_data p g data) (c30_local_regularized R g data)
    (c30_local_smooth R g data) (c30_local_smooth_spec R g data).1)

private theorem c30_local_limit_spec {n : ℕ} {p : PParabolic.Exponent}
    (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) (hC26 : C30C26Input p n)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26PhysicalFamily (c30_reference_data p g data)
      (c30_local_smooth R g data) (c30_local_limit R hC26 g data) :=
  Classical.choose_spec (hC26 (c30_reference_data p g data) (c30_local_regularized R g data)
    (c30_local_smooth R g data) (c30_local_smooth_spec R g data).1)

private def c30_source_family {n : ℕ} {p : PParabolic.Exponent}
    (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) (hC26 : C30C26Input p n) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n :=
  { valueMap := fun g =>
      (R.solution g (c30_zero_datum g) (c30_zero_background p g)
        (c30_reference_delta p)).maps.P
    valueSections := fun g =>
      (R.solution g (c30_zero_datum g) (c30_zero_background p g)
        (c30_reference_delta p)).sections.value_sections.holds
    limit := fun g data a =>
      ⟨(c30_local_limit R hC26 g data a).u,
        (c30_local_limit R hC26 g data a).U,
        (c30_local_limit R hC26 g data a).G⟩ }

private theorem c30_c26_smooth_pair {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (smooth : (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (W : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (hW : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26PhysicalFamily d smooth W) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) :
    (W b.coefficient).U = (smooth b).U ∧
      (W b.coefficient).G (W b.coefficient).u = (smooth b).G (smooth b).u := by
  let seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d b.coefficient := ⟨fun _ => b, tendsto_const_nhds⟩
  have h := (hW b.coefficient).2.2.1 seq
  have hU : (W b.coefficient).U = (smooth b).U := by
    apply ContinuousMap.ext
    intro t
    have ht : Tendsto (fun _ : ℕ => (smooth b).U t) atTop
        (𝓝 ((W b.coefficient).U t)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [h.1 ε hε] with k hk
      simpa only [seq, dist_eq_norm] using hk t
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hG : Tendsto (fun _ : ℕ => (smooth b).G (smooth b).u) atTop
      (𝓝 ((W b.coefficient).G (W b.coefficient).u)) := h.2
  exact ⟨hU, tendsto_nhds_unique hG tendsto_const_nhds⟩

private theorem c30_source_pin {n : ℕ} {p : PParabolic.Exponent}
    (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) (hC26 : C30C26Input p n) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n (c30_source_family R hC26) R := by
  intro g data b
  let d := c30_reference_data p g data
  let r := c30_local_regularized R g data
  let smooth := c30_local_smooth R g data
  let W := c30_local_limit R hC26 g data
  let b' := c30_source_to_background g data b
  have hW : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26PhysicalFamily d smooth W := c30_local_limit_spec R hC26 g data
  have hs : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b' (smooth b') :=
    (c30_local_smooth_spec R g data).1 b'
  have hcoord : (W b.coefficient).U = (smooth b').U ∧
      (W b.coefficient).G (W b.coefficient).u = (smooth b').G (smooth b').u :=
    c30_c26_smooth_pair d smooth W hW b'
  change (p.val ≤ 2 →
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.PhysicalC24PairProperty g data b R
        ((W b.coefficient).U, (W b.coefficient).G (W b.coefficient).u) ∧
      ∀ out, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.PhysicalC24PairProperty g data b R out →
        out = ((W b.coefficient).U, (W b.coefficient).G (W b.coefficient).u)) ∧
    (2 < p.val → ∀ δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ (R.solution g data b δ) = (W b.coefficient).U ∧
      (R.solution g data b δ).maps.G (R.solution g data b δ).lim.u =
        (W b.coefficient).G (W b.coefficient).u)
  constructor
  · intro hp
    have hlow := hs.2.2.1 hp
    have he : ((W b.coefficient).U, (W b.coefficient).G (W b.coefficient).u) =
        ((smooth b').U, (smooth b').G (smooth b').u) := Prod.ext hcoord.1 hcoord.2
    constructor
    · change PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C24PairProperty d r b'
        ((W b.coefficient).U, (W b.coefficient).G (W b.coefficient).u)
      exact he.symm ▸ hlow.1
    · intro out hout
      change PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C24PairProperty d r b' out at hout
      exact (hlow.2 out hout).trans he.symm
  · intro hp δ
    have hreg := hs.2.2.2 δ hp
    change PParabolic.Obstacle.Internal.Resolutivity.Obstacle.regPath d r b' δ = (W b.coefficient).U ∧
      (r b' δ).maps.G (r b' δ).lim.u = (W b.coefficient).G (W b.coefficient).u
    exact ⟨hreg.1.symm.trans hcoord.1.symm, hreg.2.symm.trans hcoord.2.symm⟩

private theorem c30_source_transfer_tendsto {ι α : Type*} [TopologicalSpace α]
    {f g : ι → α} {l : Filter ι} {a : α}
    (hfg : f = g) (h : Tendsto f l (𝓝 a)) : Tendsto g l (𝓝 a) := by
  subst g
  exact h

private theorem c30_source_physical_limits {n : ℕ} {p : PParabolic.Exponent}
    (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) (hC26 : C30C26Input p n) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Step1PhysicalLimits p n (c30_source_family R hC26) := by
  intro g data a
  let d := c30_reference_data p g data
  let smooth := c30_local_smooth R g data
  let W := c30_local_limit R hC26 g data
  have hW : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26PhysicalFamily d smooth W := c30_local_limit_spec R hC26 g data
  have hw := hW a
  change PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g (W a).G ∧
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g (W a).u (W a).U ∧
    (W a).U (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos) = 0 ∧
    ∀ seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
          ‖(W (seq.fields k).coefficient).U t - (W a).U t‖ < ε) ∧
      Tendsto (fun k => (W (seq.fields k).coefficient).G (W (seq.fields k).coefficient).u)
        atTop (𝓝 ((W a).G (W a).u))
  refine ⟨hw.1.holds, hw.2.1.holds, hw.2.2.2.2.2, ?_⟩
  intro seq
  let seq' : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d a :=
    ⟨fun k => c30_source_to_background g data (seq.fields k), seq.tends⟩
  have h := hw.2.2.1 seq'
  have hcoord (k : ℕ) :
      (W (seq.fields k).coefficient).U = (smooth (seq'.fields k)).U ∧
      (W (seq.fields k).coefficient).G (W (seq.fields k).coefficient).u =
        (smooth (seq'.fields k)).G (smooth (seq'.fields k)).u :=
    c30_c26_smooth_pair d smooth W hW (seq'.fields k)
  constructor
  · intro ε hε
    filter_upwards [h.1 ε hε] with k hk
    intro t
    rw [(hcoord k).1]
    exact hk t
  · have hfun : (fun k => (smooth (seq'.fields k)).G (smooth (seq'.fields k)).u) =
        (fun k => (W (seq.fields k).coefficient).G (W (seq.fields k).coefficient).u) :=
      funext (fun k => (hcoord k).2.symm)
    exact c30_source_transfer_tendsto (a := (W a).G (W a).u) hfun h.2

private theorem c30_source_transfer_limit {ι α : Type*} [TopologicalSpace α]
    {f : ι → α} {l : Filter ι} {a b : α}
    (hab : a = b) (h : Tendsto f l (𝓝 a)) : Tendsto f l (𝓝 b) := by
  subst b
  exact h

private theorem c30_source_regularization_filters {n : ℕ} {p : PParabolic.Exponent}
    (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) (hC26 : C30C26Input p n) :
    let F := c30_source_family R hC26;
      (∀ (hp : p.val ≤ 2) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
        (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g),
        Tendsto (fun δ : C30Delta =>
          let δ' : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨δ.val, by simpa only [if_pos hp] using δ.property⟩
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ' (R.solution g data b δ'))
          (comap (Subtype.val : C30Delta → NNReal) (nhdsWithin 0 (Set.Ioi 0)))
          (𝓝 (F.limit g data b.coefficient).U) ∧
        Tendsto (fun δ : C30Delta =>
          let δ' : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨δ.val, by simpa only [if_pos hp] using δ.property⟩
          (R.solution g data b δ').maps.G (R.solution g data b δ').lim.u)
          (comap (Subtype.val : C30Delta → NNReal) (nhdsWithin 0 (Set.Ioi 0)))
          (𝓝 ((F.limit g data b.coefficient).G (F.limit g data b.coefficient).u))) := by
  intro F hp g data b
  let d := c30_reference_data p g data
  let r := c30_local_regularized R g data
  let smooth := c30_local_smooth R g data
  let W := c30_local_limit R hC26 g data
  let b' := c30_source_to_background g data b
  have hW : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26PhysicalFamily d smooth W := c30_local_limit_spec R hC26 g data
  have hcoord : (W b.coefficient).U = (smooth b').U ∧
      (W b.coefficient).G (W b.coefficient).u = (smooth b').G (smooth b').u :=
    c30_c26_smooth_pair d smooth W hW b'
  have hreg := (c30_local_smooth_spec R g data).2 hp b'
  change Tendsto (fun δ : C30Delta =>
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.regPath d r b' ⟨δ.val, by simpa only [if_pos hp] using δ.property⟩)
      (comap (Subtype.val : C30Delta → NNReal) (nhdsWithin 0 (Set.Ioi 0)))
      (𝓝 (W b.coefficient).U) ∧
    Tendsto (fun δ : C30Delta =>
      let δ' : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨δ.val, by simpa only [if_pos hp] using δ.property⟩
      (r b' δ').maps.G (r b' δ').lim.u)
      (comap (Subtype.val : C30Delta → NNReal) (nhdsWithin 0 (Set.Ioi 0)))
      (𝓝 ((W b.coefficient).G (W b.coefficient).u))
  exact ⟨c30_source_transfer_limit hcoord.1.symm hreg.1,
    c30_source_transfer_limit hcoord.2.symm hreg.2⟩

/-- The source data determine one physical family, and the background approximations and admissible small regularizations converge to it. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_family_of_regularized_source_data (p : PParabolic.Exponent) (n : ℕ)
    (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) :
    ∃ F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Step1PhysicalLimits p n F ∧
      (∀ (hp : p.val ≤ 2) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
        (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g),
        Tendsto (fun δ : C30Delta =>
          let δ' : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨δ.val, by simpa only [if_pos hp] using δ.property⟩
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ' (R.solution g data b δ'))
          (comap (Subtype.val : C30Delta → NNReal) (nhdsWithin 0 (Set.Ioi 0)))
          (𝓝 (F.limit g data b.coefficient).U) ∧
        Tendsto (fun δ : C30Delta =>
          let δ' : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨δ.val, by simpa only [if_pos hp] using δ.property⟩
          (R.solution g data b δ').maps.G (R.solution g data b δ').lim.u)
          (comap (Subtype.val : C30Delta → NNReal) (nhdsWithin 0 (Set.Ioi 0)))
          (𝓝 ((F.limit g data b.coefficient).G (F.limit g data b.coefficient).u))) := by
  have hC26 : ∀ (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d)
      (smooth : (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
      (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b)),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26ParentStatement d r smooth pin := fun d r smooth pin => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_parent d r smooth pin
  refine ⟨Wiener.Resolutivity.Obstacle.c30_source_family R hC26, Wiener.Resolutivity.Obstacle.c30_source_pin R hC26,
    Wiener.Resolutivity.Obstacle.c30_source_physical_limits R hC26, ?_⟩
  exact Wiener.Resolutivity.Obstacle.c30_source_regularization_filters R hC26

end Wiener.Resolutivity.Obstacle
end
