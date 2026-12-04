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
import PParabolic.Obstacle.Shifted.RemovingRegularization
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
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN219bBaseModule

private theorem c30_regularized_objects {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    s.base.objects = (⟨s.lim.u, s.lim.du, s.lim.U⟩ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d) := by
  have h : s.base.c11Limits = s.lim := by
    rw [s.base_is_selected]
    exact s.selected.base_c11Limits
  rw [s.base.objects_are_c11_limits, h]

/-- The regularized solution object and its path represent the same source function. -/
private theorem c30_regularized_path_agreement {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d s.lim.u s.lim.U := by
  have hw := congrArg (fun o : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d => o.w)
    (c30_regularized_objects d s)
  have hU := congrArg (fun o : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d => o.U)
    (c30_regularized_objects d s)
  have h := s.base.path_agrees
  rw [hw, hU] at h
  exact h

private theorem c30_regularized_c22_path {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d s = s.lim.U := by
  have hU := congrArg (fun o : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d => o.U)
    (c30_regularized_objects d s)
  apply ContinuousMap.ext
  intro t
  have hbase : s.base.objects.U t = s.ULimit t.val := by
    rw [s.base_is_selected]
    exact s.selected.base_path t
  change s.ULimit t.val = s.lim.U t
  exact hbase.symm.trans (congrArg (fun U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T => U t) hU)

private theorem c30_path_tendsto_uniform {n : ℕ} {D : Set (PParabolic.Space n)} {T : ℝ}
    (f : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D 0 T) (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (h : Tendsto f atTop (𝓝 U)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ‖f k t - U t‖ < ε := by
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with k hk
  intro t
  have hnorm : ‖f k - U‖ < ε := by simpa only [dist_eq_norm] using hk
  exact lt_of_le_of_lt ((f k - U).norm_coe_le_norm t) hnorm

private theorem c30_uniform_tendsto_path {n : ℕ} {D : Set (PParabolic.Space n)} {T : ℝ}
    (hT : 0 < T) (f : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D 0 T) (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ‖f k t - U t‖ < ε) :
    Tendsto f atTop (𝓝 U) := by
  let _ : Nonempty (PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) := ⟨PParabolic.FunctionSpaces.Evolution.initialTime hT⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε / 2) (by linarith)] with k hk
  have hnorm : ‖f k - U‖ ≤ ε / 2 := by
    rw [ContinuousMap.norm_eq_iSup_norm]
    exact ciSup_le (fun t => le_of_lt (hk t))
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hnorm (by linarith)

private theorem c30_product_gradient_ext {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G H : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (h : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G (x,t) = H (x,t)) : G = H := by
  let _ : SFinite (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
    change SFinite (volume.restrict d.D)
    infer_instance
  let _ : SFinite (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    change SFinite (volume.restrict (Set.Ioo (0 : ℝ) d.T))
    infer_instance
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | G y = H y} :=
    (Lp.stronglyMeasurable G).measurableSet_eq_fun (Lp.stronglyMeasurable H)
  apply Lp.ext
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr h)

private theorem c30_regularization_pair_unique {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d)
    (out₁ out₂ : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T ×
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (h₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C24PairProperty d r b out₁) (h₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C24PairProperty d r b out₂) :
    out₁ = out₂ := by
  let δseq (k : ℕ) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p :=
    ⟨(1 : NNReal) / ((k : NNReal) + 1), by
      simp only [if_pos hp]
      constructor
      · positivity
      · exact (div_le_one₀ (by positivity)).2 (by
          exact_mod_cast (show 1 ≤ k + 1 by omega))⟩
  have hδ : Tendsto (fun k => (δseq k).val) atTop (𝓝 (0 : NNReal)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h₁seq := h₁ δseq hδ
  have h₂seq := h₂ δseq hδ
  exact Prod.ext
    (tendsto_nhds_unique
      (c30_uniform_tendsto_path d.T_pos _ _ h₁seq.1)
      (c30_uniform_tendsto_path d.T_pos _ _ h₂seq.1))
    (tendsto_nhds_unique h₁seq.2 h₂seq.2)

local notation "C30Delta" => {δ : NNReal // 0 < δ ∧ δ ≤ 1}

private theorem c30_transfer_tendsto {ι α : Type*} [TopologicalSpace α]
    {f g : ι → α} {l : Filter ι} {a : α}
    (hfg : f = g) (h : Tendsto f l (𝓝 a)) : Tendsto g l (𝓝 a) := by
  subst g
  exact h

private def C30C24SmoothSpec {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2)
    (z : ∀ δ : C30Delta, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ))
    (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d) : Prop :=
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d s.G ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d s.u s.U ∧
      (∀ seq : ℕ → C30Delta,
        Tendsto (fun k => (seq k).val) atTop (𝓝 (0 : NNReal)) →
        Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z (seq k)) atTop (𝓝 s.U) ∧
        Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z (seq k)) atTop (𝓝 (s.G s.u))) ∧
      Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z)
        (comap (Subtype.val : C30Delta → NNReal) (nhdsWithin 0 (Set.Ioi 0))) (𝓝 s.U) ∧
      Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z)
        (comap (Subtype.val : C30Delta → NNReal) (nhdsWithin 0 (Set.Ioi 0)))
        (𝓝 (s.G s.u))

private theorem c30_c24_smooth_limit {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2)
    (z : ∀ δ : C30Delta, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ)) :
    ∃ s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d, C30C24SmoothSpec d hp z s := by
  classical
  have hC24 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_removing_regularization d hp z
  let lim : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T ×
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := Classical.choose hC24.1
  have hseq := (Classical.choose_spec hC24.1).1
  have hfull := hC24.2 lim hseq
  let u : d.X := Classical.choose hfull.2.2
  have hu := Classical.choose_spec hfull.2.2
  have hpath := hu.2.1
  have hgrad := hu.2.2.1
  let δref : C30Delta := ⟨1, by simp⟩
  let G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d := (z δref).maps.G
  have hG : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d G := ⟨(z δref).sections.gradient_sections.holds⟩
  have hGu : G u = lim.2 := by
    apply c30_product_gradient_ext d
    filter_upwards [hG.holds u, hgrad] with t ht hlim
    filter_upwards [ht, hlim] with x hx hl
    exact hx.trans hl.symm
  refine ⟨⟨u, lim.1, G⟩, hG, ⟨hpath⟩, ?_, hfull.1, ?_⟩
  · intro seq hs
    have h := hseq seq hs
    exact ⟨h.1, by rw [hGu]; exact h.2⟩
  · change Tendsto _ _ (𝓝 (G u))
    rw [hGu]
    exact hfull.2.1

/-- For the given regularized family, the smooth-background solutions and their limits are identified in the singular range. -/
private theorem c30_singular_smooth_limit {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) :
    ∃ s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b s ∧
      Tendsto (fun δ : C30Delta =>
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.regPath d r b ⟨δ.val, by simpa only [if_pos hp] using δ.property⟩)
        (comap (Subtype.val : C30Delta → NNReal) (nhdsWithin 0 (Set.Ioi 0)))
        (𝓝 s.U) ∧
      Tendsto (fun δ : C30Delta =>
        let δ' : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p :=
          ⟨δ.val, by simpa only [if_pos hp] using δ.property⟩
        (r b δ').maps.G (r b δ').lim.u)
        (comap (Subtype.val : C30Delta → NNReal) (nhdsWithin 0 (Set.Ioi 0)))
        (𝓝 (s.G s.u)) := by
  classical
  let δbase : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨d.delta, d.delta_range⟩
  let db := b.data δbase
  let toAdm (δ : C30Delta) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p :=
    ⟨δ.val, by simpa only [if_pos hp] using δ.property⟩
  let z (δ : C30Delta) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt db hp δ) := r b (toAdm δ)
  have hSmooth := c30_c24_smooth_limit db hp z
  let sb : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit db := Classical.choose hSmooth
  have hsb : C30C24SmoothSpec db hp z sb := Classical.choose_spec hSmooth
  clear_value sb
  clear hSmooth
  have hGsb := hsb.1
  have hpathsb := hsb.2.1
  have hseq := hsb.2.2.1
  have hallPath := hsb.2.2.2.1
  have hallGrad := hsb.2.2.2.2
  let s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d := ⟨sb.u, sb.U, sb.G⟩
  have hG : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d s.G := ⟨hGsb.holds⟩
  have hpath : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d s.u s.U := ⟨hpathsb.holds⟩
  have hPair : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C24PairProperty d r b (s.U, s.G s.u) := by
    intro δs hδs
    let seq (k : ℕ) : C30Delta :=
      ⟨(δs k).val, by simpa only [if_pos hp] using (δs k).property⟩
    have hconv := hseq seq hδs
    have hPathEq : (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath db hp z (seq k)) =
        (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.regPath d r b (δs k)) := by
      funext k
      change PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (b.data (toAdm (seq k))) (r b (toAdm (seq k))) = _
      rw [c30_regularized_c22_path]
      rfl
    have hGradEq : (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient db hp z (seq k)) =
        (fun k => (r b (δs k)).maps.G (r b (δs k)).lim.u) := by
      rfl
    have hconvP : Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.regPath d r b (δs k)) atTop (𝓝 sb.U) :=
      c30_transfer_tendsto (a := sb.U) hPathEq hconv.1
    have hconvG : Tendsto (fun k => (r b (δs k)).maps.G (r b (δs k)).lim.u)
        atTop (𝓝 (sb.G sb.u)) :=
      c30_transfer_tendsto (a := sb.G sb.u) hGradEq hconv.2
    exact ⟨c30_path_tendsto_uniform _ _ hconvP, hconvG⟩
  have hPin : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b s := by
    refine ⟨hG, hpath, ?_, ?_⟩
    · intro _
      exact ⟨hPair, fun out hout =>
        c30_regularization_pair_unique d hp r b out (s.U, s.G s.u) hout hPair⟩
    · intro _ hgt
      exact (not_lt_of_ge hp hgt).elim
  refine ⟨s, hPin, ?_, ?_⟩
  · have hPathEq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath db hp z =
        (fun δ : C30Delta => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.regPath d r b (toAdm δ)) := by
      funext δ
      change PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (b.data (toAdm δ)) (r b (toAdm δ)) = _
      rw [c30_regularized_c22_path]
      rfl
    exact c30_transfer_tendsto (a := sb.U) hPathEq hallPath
  · have hGradEq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient db hp z =
        (fun δ : C30Delta => (r b (toAdm δ)).maps.G (r b (toAdm δ)).lim.u) := rfl
    exact c30_transfer_tendsto (a := sb.G sb.u) hGradEq hallGrad

/-- In the degenerate range all admissible parameters are zero, so the smooth-background object is the same regularized solution at every index. -/
private theorem c30_degenerate_smooth_limit {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : 2 < p.val) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) :
    ∃ s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b s := by
  have hnot : ¬ p.val ≤ 2 := not_le_of_gt hp
  let δbase : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨d.delta, d.delta_range⟩
  let z := r b δbase
  let s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d := ⟨z.lim.u, z.lim.U, z.maps.G⟩
  have hG : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d s.G := ⟨z.sections.gradient_sections.holds⟩
  have hpath : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d s.u s.U :=
    ⟨(c30_regularized_path_agreement (b.data δbase) z).holds⟩
  refine ⟨s, hG, hpath, ?_, ?_⟩
  · intro hle
    exact (hnot hle).elim
  · intro δ _
    have hδ : δ = δbase := by
      apply Subtype.ext
      have hd0 : d.delta = 0 := by simpa only [if_neg hnot] using d.delta_range
      have hδ0 : δ.val = 0 := by simpa only [if_neg hnot] using δ.property
      exact hδ0.trans hd0.symm
    subst δ
    exact ⟨rfl, rfl⟩

/-- The given regularized source family determines a smooth-background family in both exponent ranges. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_smooth_limit_family {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) :
    ∃ smooth : (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d,
      (∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b)) ∧
      (∀ (hp : p.val ≤ 2) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d),
        Tendsto (fun δ : C30Delta =>
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.regPath d r b ⟨δ.val, by simpa only [if_pos hp] using δ.property⟩)
          (comap (Subtype.val : C30Delta → NNReal) (nhdsWithin 0 (Set.Ioi 0)))
          (𝓝 (smooth b).U) ∧
        Tendsto (fun δ : C30Delta =>
          let δ' : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p :=
            ⟨δ.val, by simpa only [if_pos hp] using δ.property⟩
          (r b δ').maps.G (r b δ').lim.u)
          (comap (Subtype.val : C30Delta → NNReal) (nhdsWithin 0 (Set.Ioi 0)))
          (𝓝 ((smooth b).G (smooth b).u))) := by
  classical
  by_cases hp : p.val ≤ 2
  · let smooth (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) := Classical.choose (Wiener.Resolutivity.Obstacle.c30_singular_smooth_limit d hp r b)
    refine ⟨smooth, ?_, ?_⟩
    · intro b
      exact (Classical.choose_spec (Wiener.Resolutivity.Obstacle.c30_singular_smooth_limit d hp r b)).1
    · intro _ b
      exact (Classical.choose_spec (Wiener.Resolutivity.Obstacle.c30_singular_smooth_limit d hp r b)).2
  · let smooth (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) :=
      Classical.choose (Wiener.Resolutivity.Obstacle.c30_degenerate_smooth_limit d (lt_of_not_ge hp) r b)
    refine ⟨smooth, ?_, ?_⟩
    · intro b
      exact Classical.choose_spec (Wiener.Resolutivity.Obstacle.c30_degenerate_smooth_limit d (lt_of_not_ge hp) r b)
    · intro hle _
      exact (hp hle).elim

end Wiener.Resolutivity.Obstacle
end
