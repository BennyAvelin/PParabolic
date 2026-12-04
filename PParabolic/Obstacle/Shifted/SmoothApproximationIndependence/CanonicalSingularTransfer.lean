/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.SmoothBackgroundFluxLimit
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.SmoothApprox
import PParabolic.Obstacle.Shifted.RemovingRegularization
public import PParabolic.Obstacle.Shifted.RemovingRegularization.CarrierError
import PParabolic.Obstacle.Shifted.SingularObstacleStability.RegSolEnergy
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter Wiener
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN219bBaseModule

local notation "C24Parameter" => {δ : NNReal // 0 < δ ∧ δ ≤ 1}
local notation "C24Limit" => Filter.comap (Subtype.val : C24Parameter → NNReal)
  (nhdsWithin 0 (Set.Ioi (0 : NNReal)))

private theorem c26_c22_path_eq_lim {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d s = s.lim.U := by
  have hlim : s.base.c11Limits = s.lim := by
    rw [s.base_is_selected]
    exact s.selected.base_c11Limits
  have hbase : s.base.objects.U = s.lim.U := by
    rw [s.base.objects_are_c11_limits, hlim]
  apply ContinuousMap.ext
  intro t
  have hpath : s.base.objects.U t = s.ULimit t.val := by
    rw [s.base_is_selected]
    exact s.selected.base_path t
  change s.ULimit t.val = s.lim.U t
  exact hpath.symm.trans (congrArg (fun U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T => U t) hbase)

private theorem c26_uniform_path_tendsto {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (U : ℕ → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (W : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ t, ‖U k t - W t‖ < ε) : Tendsto U atTop (𝓝 W) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε / 2) (by linarith)] with k hk
  have hn : ‖U k - W‖ ≤ ε / 2 :=
    (ContinuousMap.norm_le (U k - W) (by linarith)).2 (fun t => (hk t).le)
  rw [dist_eq_norm]
  exact hn.trans_lt (by linarith)

private theorem c26_metric_limit_unique {ι α : Type*} [MetricSpace α]
    (l : Filter ι) [NeBot l] (f : ι → α) {a b : α}
    (ha : Tendsto f l (𝓝 a)) (hb : Tendsto f l (𝓝 b)) : a = b := by
  by_contra hab
  have hdist : 0 < dist a b := dist_pos.mpr hab
  let ε : ℝ := dist a b / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have ha' := (Metric.tendsto_nhds.1 ha) ε hε
  have hb' := (Metric.tendsto_nhds.1 hb) ε hε
  obtain ⟨i, hi⟩ := (ha'.and hb').exists
  have hleft : dist a (f i) < ε := by simpa only [dist_comm] using hi.1
  have hright : dist (f i) b < ε := hi.2
  have hlt : dist a b < dist a b := by
    calc
      dist a b ≤ dist a (f i) + dist (f i) b := dist_triangle a (f i) b
      _ < ε + ε := add_lt_add hleft hright
      _ < dist a b := by dsimp [ε]; linarith
  exact (lt_irrefl (dist a b)) hlt


private theorem c26_filter_pair_is_smooth {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d)
    (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b))
    (hp : p.val ≤ 2) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d)
    (out : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T × Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hU : Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath (b.data ⟨1, by simp [hp]⟩) hp
      (fun δ => r b ⟨δ.val, by simp [hp, δ.property]⟩)) C24Limit (𝓝 out.1))
    (hG : Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient (b.data ⟨1, by simp [hp]⟩) hp
      (fun δ => r b ⟨δ.val, by simp [hp, δ.property]⟩)) C24Limit (𝓝 out.2)) :
    out = ((smooth b).U, (smooth b).G (smooth b).u) := by
  have hPathEq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath (b.data ⟨1, by simp [hp]⟩) hp
      (fun δ => r b ⟨δ.val, by simp [hp, δ.property]⟩) =
      (fun δ : C24Parameter => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.regPath d r b ⟨δ.val, by simp [hp, δ.property]⟩) := by
    funext δ
    exact c26_c22_path_eq_lim (b.data ⟨δ.val, by simp [hp, δ.property]⟩)
      (r b ⟨δ.val, by simp [hp, δ.property]⟩)
  rw [hPathEq] at hU
  let δseq (k : ℕ) : C24Parameter :=
    ⟨(1 : NNReal) / ((k : NNReal) + 1), by
      constructor
      · positivity
      · exact (div_le_one₀ (by positivity)).2 (by
          exact_mod_cast (show 1 ≤ k + 1 by omega))⟩
  have hδval : Tendsto (fun k => (δseq k).val) atTop (𝓝 (0 : NNReal)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hδ : Tendsto δseq atTop C24Limit := by
    apply Filter.tendsto_comap_iff.mpr
    exact tendsto_nhdsWithin_iff.mpr
      ⟨hδval, Eventually.of_forall (fun k => (δseq k).property.1)⟩
  let δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := fun k =>
    ⟨(δseq k).val, by simp [hp, (δseq k).property]⟩
  have hδs : Tendsto (fun k => (δs k).val) atTop (𝓝 (0 : NNReal)) := hδval
  have hpin := ((pin b).2.2.1 hp).1 δs hδs
  have hsU : Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.regPath d r b (δs k)) atTop (𝓝 (smooth b).U) :=
    c26_uniform_path_tendsto d _ _ hpin.1
  have hsG := hpin.2
  have hu : out.1 = (smooth b).U := c26_metric_limit_unique atTop _ (hU.comp hδ) hsU
  have hg : out.2 = (smooth b).G (smooth b).u :=
    c26_metric_limit_unique atTop _ (hG.comp hδ) hsG
  exact Prod.ext hu hg

private def C26NativeSingularTransfer {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (m T Q B C : ℝ) : Prop :=
  ∀ (d : PParabolic.ShiftedObstacleData n p),
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ = m → d.T = T → ‖d.q‖ = Q →
      ∀ (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
        (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (hb : ContDiffOn ℝ (⊤ : ℕ∞) b N)
        (hNc : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
        (zA : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ))
        (zB : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc 1 (by simp [hp])) hp δ)),
      (eLpNorm d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal +
        (eLpNorm b p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ B →
      let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
      let U₁ : C24Parameter → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp zA
      let U₂ : C24Parameter → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc 1 (by simp [hp])) hp zB
      let G₁ : C24Parameter → Lp (PParabolic.HilbertVec n) p.q μ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp zA
      let G₂ : C24Parameter → Lp (PParabolic.HilbertVec n) p.q μ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc 1 (by simp [hp])) hp zB
      let aLp : Lp (PParabolic.HilbertVec n) p.q μ := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_aExtension_memLp d).toLp d.aExtension
      let bLp : Lp (PParabolic.HilbertVec n) p.q μ := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_continuousOn_closure_memLp d b (hb.continuousOn.mono hNc)).toLp b
      ∃ limA limB : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T × Lp (PParabolic.HilbertVec n) p.q μ,
      ∃ E : C24Parameter → Lp (PParabolic.HilbertVec n) p.dual.q μ,
        Tendsto U₁ C24Limit (𝓝 limA.1) ∧
        Tendsto G₁ C24Limit (𝓝 limA.2) ∧
        Tendsto U₂ C24Limit (𝓝 limB.1) ∧
        Tendsto G₂ C24Limit (𝓝 limB.2) ∧
        (∀ δ, E δ =ᵐ[μ] fun y =>
          PParabolic.Existence.Internal.shiftedFlux p δ.val d.aExtension y (G₂ δ y) -
            PParabolic.Existence.Internal.shiftedFlux p δ.val b y (G₂ δ y)) ∧
        Tendsto E C24Limit
          (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p aLp limB.2 - PParabolic.Obstacle.Internal.shiftedFluxLp p bLp limB.2)) ∧
        (∀ δ, sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
            ‖U₁ δ t - U₂ δ t‖ ^ 2)) + ‖G₁ δ - G₂ δ‖ ^ 2 ≤ C * ‖E δ‖ ^ 2) ∧
        sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
          ‖limA.1 t - limB.1 t‖ ^ 2)) + ‖limA.2 - limB.2‖ ^ 2 ≤
          C * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p aLp limB.2 -
            PParabolic.Obstacle.Internal.shiftedFluxLp p bLp limB.2‖ ^ 2

private def C26CanonicalPairTransfer {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (hp : p.val ≤ 2) (C : ℝ) (a b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) : Prop :=
        let δone : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨1, by simp [hp]⟩
        let zA : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt (a.data δone) hp δ) :=
          fun δ => r a ⟨δ.val, by simp [hp, δ.property]⟩
        let zB : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt (b.data δone) hp δ) :=
          fun δ => r b ⟨δ.val, by simp [hp, δ.property]⟩
        let U₁ : C24Parameter → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T :=
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath (a.data δone) hp zA
        let U₂ : C24Parameter → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T :=
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath (b.data δone) hp zB
        let G₁ : C24Parameter → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient (a.data δone) hp zA
        let G₂ : C24Parameter → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient (b.data δone) hp zB
        ∃ E : C24Parameter → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
          Tendsto U₁ C24Limit (𝓝 (smooth a).U) ∧
          Tendsto G₁ C24Limit (𝓝 ((smooth a).G (smooth a).u)) ∧
          Tendsto U₂ C24Limit (𝓝 (smooth b).U) ∧
          Tendsto G₂ C24Limit (𝓝 ((smooth b).G (smooth b).u)) ∧
          (∀ δ, E δ =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y =>
            PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (G₂ δ y) -
              PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (G₂ δ y)) ∧
          Tendsto E C24Limit (𝓝
            (PParabolic.Obstacle.Internal.shiftedFluxLp p a.coefficient ((smooth b).G (smooth b).u) -
              PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient ((smooth b).G (smooth b).u))) ∧
          (∀ δ, sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
              ‖U₁ δ t - U₂ δ t‖ ^ 2)) + ‖G₁ δ - G₂ δ‖ ^ 2 ≤ C * ‖E δ‖ ^ 2) ∧
          sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
            ‖(smooth a).U t - (smooth b).U t‖ ^ 2)) +
            ‖(smooth a).G (smooth a).u - (smooth b).G (smooth b).u‖ ^ 2 ≤
              C * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a.coefficient ((smooth b).G (smooth b).u) -
                PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient ((smooth b).G (smooth b).u)‖ ^ 2

attribute [local irreducible] C26NativeSingularTransfer C26CanonicalPairTransfer

private theorem c26_canonical_pair_transfer {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b))
    (hp : p.val ≤ 2) (B C : ℝ)
    (hFor : C26NativeSingularTransfer (n := n) p hp
      ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ) d.T ‖d.q‖ B C)
    (a b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d)
    (hBounds : (eLpNorm a.field p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal +
      (eLpNorm b.field p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ B) :
    C26CanonicalPairTransfer d r smooth hp C a b := by
  unfold C26NativeSingularTransfer at hFor
  unfold C26CanonicalPairTransfer
  let δone : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨1, by simp [hp]⟩
  let dA : PParabolic.ShiftedObstacleData n p := a.data δone
  let zA : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt dA hp δ) :=
    fun δ => r a ⟨δ.val, by simp [hp, δ.property]⟩
  let zB : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData dA b.neighborhood b.isOpen_neighborhood
        b.field b.smooth b.covers 1 (by simp [hp])) hp δ) :=
    fun δ => r b ⟨δ.val, by simp [hp, δ.property]⟩
  have hOut := hFor dA rfl rfl rfl b.neighborhood b.isOpen_neighborhood
    b.field b.smooth b.covers zA zB hBounds
  let limA := Classical.choose hOut
  have hAfterA := Classical.choose_spec hOut
  let limB := Classical.choose hAfterA
  have hAfterB := Classical.choose_spec hAfterA
  let E := Classical.choose hAfterB
  have hBody := Classical.choose_spec hAfterB
  let U₁ : C24Parameter → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath dA hp zA
  let U₂ : C24Parameter → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData dA b.neighborhood b.isOpen_neighborhood b.field b.smooth b.covers
      1 (by simp [hp])) hp zB
  let G₁ : C24Parameter → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient dA hp zA
  let G₂ : C24Parameter → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData dA b.neighborhood b.isOpen_neighborhood b.field b.smooth b.covers
        1 (by simp [hp])) hp zB
  let aLp : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_aExtension_memLp dA).toLp dA.aExtension
  let bLp : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_continuousOn_closure_memLp dA b.field
      (b.smooth.continuousOn.mono b.covers)).toLp b.field
  have hUA : Tendsto U₁ C24Limit (𝓝 limA.1) := hBody.1
  have hGA : Tendsto G₁ C24Limit (𝓝 limA.2) := hBody.2.1
  have hUB : Tendsto U₂ C24Limit (𝓝 limB.1) := hBody.2.2.1
  have hGB : Tendsto G₂ C24Limit (𝓝 limB.2) := hBody.2.2.2.1
  have hEPin : ∀ δ, E δ =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y =>
      PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (G₂ δ y) -
        PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (G₂ δ y) := hBody.2.2.2.2.1
  have hE : Tendsto E C24Limit (𝓝
      (PParabolic.Obstacle.Internal.shiftedFluxLp p aLp limB.2 - PParabolic.Obstacle.Internal.shiftedFluxLp p bLp limB.2)) := hBody.2.2.2.2.2.1
  have hAll : ∀ δ, sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
      ‖U₁ δ t - U₂ δ t‖ ^ 2)) + ‖G₁ δ - G₂ δ‖ ^ 2 ≤ C * ‖E δ‖ ^ 2 :=
    hBody.2.2.2.2.2.2.1
  have hStable : sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
      ‖limA.1 t - limB.1 t‖ ^ 2)) + ‖limA.2 - limB.2‖ ^ 2 ≤
      C * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p aLp limB.2 - PParabolic.Obstacle.Internal.shiftedFluxLp p bLp limB.2‖ ^ 2 :=
    hBody.2.2.2.2.2.2.2
  have hLimA : limA = ((smooth a).U, (smooth a).G (smooth a).u) :=
    c26_filter_pair_is_smooth d r smooth pin hp a limA hUA hGA
  have hLimB : limB = ((smooth b).U, (smooth b).G (smooth b).u) :=
    c26_filter_pair_is_smooth d r smooth pin hp b limB hUB hGB
  clear_value E limB limA
  rw [hLimA, hLimB] at hStable
  rw [hLimA] at hUA hGA
  rw [hLimB] at hUB hGB hE
  exact ⟨E, hUA, hGA, hUB, hGB, hEPin, hE, hAll, hStable⟩

/-- Density and the complete stability estimate for the SAME given
canonical families. The stability constant is chosen before ALL source data,
obstacles and families with the fixed structural scalars. -/
private theorem c26_step1_canonical_singular_transfer
    {n : ℕ} (p : PParabolic.Exponent) :
    (∀ (d : PParabolic.ShiftedObstacleData n p) (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d a)) ∧
    (∀ (hp : p.val ≤ 2) (m T Q B : ℝ), 0 ≤ m → 0 ≤ T → 0 ≤ B →
      ∃ C : ℝ, 0 < C ∧ ∀ (d : PParabolic.ShiftedObstacleData n p),
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ = m → d.T = T → ‖d.q‖ = Q →
        ∀ (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
          (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b)) (a b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d),
        (eLpNorm a.field p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal +
          (eLpNorm b.field p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ B →
        let δone : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨1, by simp [hp]⟩
        let zA : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt (a.data δone) hp δ) :=
          fun δ => r a ⟨δ.val, by simp [hp, δ.property]⟩
        let zB : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt (b.data δone) hp δ) :=
          fun δ => r b ⟨δ.val, by simp [hp, δ.property]⟩
        let U₁ : C24Parameter → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T :=
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath (a.data δone) hp zA
        let U₂ : C24Parameter → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T :=
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath (b.data δone) hp zB
        let G₁ : C24Parameter → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient (a.data δone) hp zA
        let G₂ : C24Parameter → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient (b.data δone) hp zB
        ∃ E : C24Parameter → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
          Tendsto U₁ C24Limit (𝓝 (smooth a).U) ∧
          Tendsto G₁ C24Limit (𝓝 ((smooth a).G (smooth a).u)) ∧
          Tendsto U₂ C24Limit (𝓝 (smooth b).U) ∧
          Tendsto G₂ C24Limit (𝓝 ((smooth b).G (smooth b).u)) ∧
          (∀ δ, E δ =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y =>
            PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (G₂ δ y) -
              PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (G₂ δ y)) ∧
          Tendsto E C24Limit (𝓝
            (PParabolic.Obstacle.Internal.shiftedFluxLp p a.coefficient ((smooth b).G (smooth b).u) -
              PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient ((smooth b).G (smooth b).u))) ∧
          (∀ δ, sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
              ‖U₁ δ t - U₂ δ t‖ ^ 2)) + ‖G₁ δ - G₂ δ‖ ^ 2 ≤ C * ‖E δ‖ ^ 2) ∧
          sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
            ‖(smooth a).U t - (smooth b).U t‖ ^ 2)) +
            ‖(smooth a).G (smooth a).u - (smooth b).G (smooth b).u‖ ^ 2 ≤
              C * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a.coefficient ((smooth b).G (smooth b).u) -
                PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient ((smooth b).G (smooth b).u)‖ ^ 2) := by
  refine ⟨fun d a => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_exists_smooth_approximation d a, ?_⟩
  intro hp m T Q B hm hT hB
  let result := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_c22_smooth_background_limit_transfer n p hp m T Q B hm hT hB
  let C : ℝ := Classical.choose result
  have hC : 0 < C := (Classical.choose_spec result).1
  have hFor : C26NativeSingularTransfer (n := n) p hp m T Q B C := by
    unfold C26NativeSingularTransfer
    exact (Classical.choose_spec result).2
  refine ⟨C, hC, ?_⟩
  intro d hdm hdT hdQ r smooth pin a b hBounds
  have hForD : C26NativeSingularTransfer (n := n) p hp
      ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ) d.T ‖d.q‖ B C := by
    have hparams :
        (((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ, d.T, ‖d.q‖) : ℝ × ℝ × ℝ) =
          (m, T, Q) := Prod.ext hdm (Prod.ext hdT hdQ)
    exact Eq.mpr (congrArg
      (fun params : ℝ × ℝ × ℝ =>
        C26NativeSingularTransfer (n := n) p hp params.1 params.2.1 params.2.2 B C)
      hparams) hFor
  have h : C26CanonicalPairTransfer d r smooth hp C a b :=
    c26_canonical_pair_transfer d r smooth pin hp B C hForD a b hBounds
  unfold C26CanonicalPairTransfer at h
  exact h

private theorem c26_pair_transfer_stability {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (hp : p.val ≤ 2) (C : ℝ) (a b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d)
    (h : C26CanonicalPairTransfer d r smooth hp C a b) :
    sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
      ‖(smooth a).U t - (smooth b).U t‖ ^ 2)) +
      ‖(smooth a).G (smooth a).u - (smooth b).G (smooth b).u‖ ^ 2 ≤
        C * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a.coefficient ((smooth b).G (smooth b).u) -
          PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient ((smooth b).G (smooth b).u)‖ ^ 2 := by
  unfold C26CanonicalPairTransfer at h
  exact (Classical.choose_spec h).2.2.2.2.2.2.2

/-- The stability estimate for the given smooth limits, with a common coefficient
norm bound and one stability constant before both backgrounds. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_singular_smooth_limit_stability {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b))
    (hp : p.val ≤ 2) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d,
      ‖a.coefficient‖ + ‖b.coefficient‖ ≤ B →
      sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
      ‖(smooth a).U t - (smooth b).U t‖ ^ 2)) +
      ‖(smooth a).G (smooth a).u - (smooth b).G (smooth b).u‖ ^ 2 ≤
        C * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a.coefficient ((smooth b).G (smooth b).u) -
          PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient ((smooth b).G (smooth b).u)‖ ^ 2 := by
  let result := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_c22_smooth_background_limit_transfer n p hp
    ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ) d.T ‖d.q‖ B (by positivity) d.T_pos.le hB
  let C : ℝ := Classical.choose result
  have hC : 0 < C := (Classical.choose_spec result).1
  have hFor : Wiener.Resolutivity.Obstacle.C26NativeSingularTransfer (n := n) p hp
      ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ) d.T ‖d.q‖ B C := by
    unfold Wiener.Resolutivity.Obstacle.C26NativeSingularTransfer
    exact (Classical.choose_spec result).2
  refine ⟨C, hC, ?_⟩
  intro a b hBounds
  have ha : ‖a.coefficient‖ = (eLpNorm a.field p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal := by
    rw [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background.coefficient, Lp.norm_toLp]
  have hb : ‖b.coefficient‖ = (eLpNorm b.field p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal := by
    rw [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background.coefficient, Lp.norm_toLp]
  have hRaw : (eLpNorm a.field p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal +
      (eLpNorm b.field p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ B := by
    rw [← ha, ← hb]
    exact hBounds
  exact Wiener.Resolutivity.Obstacle.c26_pair_transfer_stability d r smooth hp C a b
    (Wiener.Resolutivity.Obstacle.c26_canonical_pair_transfer d r smooth pin hp B C hFor a b hRaw)

end Wiener.Resolutivity.Obstacle
end
