/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.RegularizedEnergy
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
import PParabolic.Analysis.Exponent
import PParabolic.Existence.Rothe.Legacy.CData
import Mathlib.Analysis.Normed.Lp.SmoothApprox
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28C19ParentXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

private def c28PathFun {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (t : ℝ) : d.H :=
  if ht : t ∈ Set.Icc 0 d.T then z.base.objects.U ⟨t, ht.1, ht.2⟩ else 0

private theorem c28_carrier_path_continuity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    ContinuousOn (fun t => if ht : t ∈ Set.Icc 0 d.T then
      z.base.objects.U ⟨t, ht.1, ht.2⟩ else 0) (Set.Icc 0 d.T) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hfun : (Set.Icc 0 d.T).domRestrict (fun t => if ht : t ∈ Set.Icc 0 d.T then
      z.base.objects.U ⟨t, ht.1, ht.2⟩ else 0) = z.base.objects.U := by
    funext t
    have ht : (t : ℝ) ∈ Set.Icc 0 d.T := t.property
    change (if h : (t : ℝ) ∈ Set.Icc 0 d.T then
      z.base.objects.U ⟨t, h.1, h.2⟩ else 0) = z.base.objects.U t
    rw [dif_pos ht]
  rw [hfun]
  exact z.base.objects.U.continuous

private theorem c28PathFun_initial {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) : c28PathFun d z 0 = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc 0 d.T := ⟨le_rfl, d.T_pos.le⟩
  dsimp [c28PathFun]
  rw [dif_pos hmem]
  have heq : (⟨(0 : ℝ), hmem.1, hmem.2⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) =
      PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos := by
    apply Subtype.ext
    rfl
  rw [heq]
  exact z.c14.initial.holds

private theorem c28PathFun_agrees {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d z.base.objects.w : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      c28PathFun d z := by
  have hsource := z.base.path_agrees.holds
  have hreplace : (fun t => if ht : t ∈ Set.Ioo 0 d.T then
      z.base.objects.U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht.1, ht.2⟩) else 0) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure d.T] c28PathFun d z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hIcc : t ∈ Set.Icc 0 d.T := ⟨ht.1.le, ht.2.le⟩
    have htime : (⟨t, hIcc.1, hIcc.2⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) =
        PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht.1, ht.2⟩ := by
      apply Subtype.ext
      rfl
    simp [c28PathFun, ht, hIcc, htime]
  exact hsource.trans hreplace

private theorem c28CarrierDerivative {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    ∀ (w : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, z.base.objects.derivative t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            d.T z.base.objects.w t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
  intro w φ hφ hc hs
  exact z.base.derivative_spec.holds w φ hφ hc hs

private theorem c28CarrierEquation {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    ∀ v : d.X,
      (∫ t, z.base.objects.derivative t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
          (z.base.maps.G z.base.objects.w y)) (z.base.maps.G v y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, (d.q y + z.c14.reaction y) * z.base.maps.P v y
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  intro v
  exact congrFun z.c14.equation.holds v

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_c14_witness_of_carrier {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d z.base.maps z.base.objects.w z.base.objects.derivative
      z.c14.reaction (fun t => if ht : t ∈ Set.Icc 0 d.T then
        z.base.objects.U ⟨t, ht.1, ht.2⟩ else 0) := by
  exact ⟨Wiener.Resolutivity.Obstacle.c28_carrier_path_continuity d z, Wiener.Resolutivity.Obstacle.c28PathFun_initial d z,
    (Wiener.Resolutivity.Obstacle.c28PathFun_agrees d z).symm, Wiener.Resolutivity.Obstacle.c28CarrierDerivative d z,
    z.c14.obstacle.holds, z.c14.reaction_bounds.holds, Wiener.Resolutivity.Obstacle.c28CarrierEquation d z,
    z.c14.contact.holds⟩


private theorem c28_C20_carrier_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    ∃ Cp : ℝ, 0 < Cp ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step2_sup_gradient_assertion d z.base.maps z.base.objects.w
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_pathOfC14 d (fun t => if ht : t ∈ Set.Icc 0 d.T then
          z.base.objects.U ⟨t, ht.1, ht.2⟩ else 0) (c28_carrier_path_continuity d z)) Cp := by
  rcases PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_regularized_energy p with ⟨Cp, hCp, henergy⟩
  refine ⟨Cp, hCp, ?_⟩
  exact henergy d z.base.maps z.base.map_sections z.base.objects.w
    z.base.objects.derivative (c28PathFun d z) z.c14.reaction
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_c14_witness_of_carrier d z)


/-- The bounds and order claims for the given physical limits. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C28PhysicalClaims (p : PParabolic.Exponent) (n : ℕ) (Cen : ℝ)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) : Prop :=
  (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
    let w := F.limit g data a
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g w.G ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g w.u w.U ∧
    w.U (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos) = 0 ∧
    (∀ᵐ y ∂g.μ, data.psi y ≤ F.valueMap g w.u y ∧ F.valueMap g w.u y ≤ 0 ∧
      -(y.2 * ‖data.q‖) ≤ F.valueMap g w.u y) ∧
    ((⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖w.U t‖ ^ (2 : ℕ)) + ‖w.G w.u‖ ^ p.val ≤
      Cen * (‖a‖ ^ p.val + g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal)) ∧
    (2 < p.val → (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖w.U t‖ ^ (2 : ℕ)) + ‖w.G w.u‖ ^ p.val ≤
      Cen * (g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal))) ∧
  (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data₁ data₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g), data₁.q = data₂.q →
    (∀ y ∈ g.Q, data₁.psi y ≤ data₂.psi y) →
    ∀ a : Lp (PParabolic.HilbertVec n) p.q g.μ, ∀ᵐ y ∂g.μ,
      F.valueMap g (F.limit g data₁ a).u y ≤ F.valueMap g (F.limit g data₂ a).u y)

private theorem c28_pinned_initial_from_regularized_family {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hId : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) :
    (F.limit g data b.coefficient).U (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos) = 0 := by
  let w := F.limit g data b.coefficient
  have hpin := hId.1 g data b
  have hRegInitial (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) :
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ (R.solution g data b δ)
        (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos) = 0 := by
    let z := R.solution g data b δ
    have hObj : z.base.objects.U = z.lim.U := by
      have hBaseLimits : z.base.c11Limits = z.lim := by
        rw [z.base_is_selected]
        exact z.selected.base_c11Limits
      calc
        z.base.objects.U = z.base.c11Limits.U :=
          congrArg (fun o : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) => o.U)
            z.base.objects_are_c11_limits
        _ = z.lim.U := congrArg PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits.U hBaseLimits
    have hzero : z.lim.U (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos) = 0 := by
      rw [← hObj]
      exact z.c14.initial.holds
    change z.lim.U (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos) = 0
    exact hzero
  by_cases hp : p.val ≤ 2
  · let δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := fun k =>
      ⟨(1 : NNReal) / (k + 1), by
        simp only [if_pos hp]
        constructor
        · positivity
        · have hden : (1 : NNReal) ≤ (k + 1 : NNReal) := by
            exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
          exact (div_le_one (by positivity)).2 hden⟩
    have hδs : Tendsto (fun k => (δs k).val) atTop (𝓝 0) := by
      simpa [δs] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun k : ℕ => (1 : NNReal) / (k + 1)) atTop (𝓝 0))
    have hpair : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.PhysicalC24PairProperty g data b R (w.U, w.G w.u) :=
      (hpin.1 hp).1
    have hconv := hpair δs hδs
    have hPath : Tendsto
        (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b (δs k) (R.solution g data b (δs k))
          (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos)) atTop (𝓝 (w.U (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos))) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hconv.1 ε hε] with k hk
      simpa only [dist_eq_norm] using hk (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos)
    have hzero : Tendsto
        (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b (δs k) (R.solution g data b (δs k))
          (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos)) atTop (𝓝 0) := by
      have hfun : (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b (δs k)
          (R.solution g data b (δs k)) (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos)) =
          fun _ => 0 := by
        funext k
        exact hRegInitial (δs k)
      rw [hfun]
      exact tendsto_const_nhds
    have heq : (0 : PParabolic.FunctionSpaces.ValueLp g.D) = w.U (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos) :=
      tendsto_nhds_unique hzero hPath
    exact heq.symm
  · have hp' : 2 < p.val := lt_of_not_ge hp
    let δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨0, by simp [hp]⟩
    have hpath := (hpin.2 hp') δ
    calc
      w.U (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos) =
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ (R.solution g data b δ)
            (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos) :=
        congrArg (fun u : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T =>
          u (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos)) hpath.1.symm
      _ = 0 := hRegInitial δ

private theorem c28_source_measure_finite_on_compacts {n : ℕ}
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) : IsFiniteMeasureOnCompacts g.μ := by
  have hD : Bornology.IsBounded g.D := by
    change Bornology.IsBounded (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain g.center g.radius)
    rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataDomain_eq_translate_ball]
    exact (LipschitzWith.mk_one (fun x y : PParabolic.Space n => by simp)).isBounded_image
      (PParabolic.Analysis.isBounded_euclideanBall g.radius)
  have hVol : volume g.D < ⊤ := hD.measure_lt_top (μ := volume)
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure g.D) := by
    rw [isFiniteMeasure_iff]
    rw [PParabolic.FunctionSpaces.spatialMeasure, Measure.restrict_apply MeasurableSet.univ]
    simpa using hVol
  have hTime : volume (Set.Ioo (0 : ℝ) g.T) < ⊤ :=
    measure_Ioo_lt_top (μ := volume)
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure g.T) := by
    rw [isFiniteMeasure_iff]
    rw [PParabolic.FunctionSpaces.timeMeasure, Measure.restrict_apply MeasurableSet.univ]
    rw [Set.univ_inter]
    exact hTime
  let _ : IsFiniteMeasure g.μ := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure g.D).prod (PParabolic.FunctionSpaces.timeMeasure g.T))
    infer_instance
  change IsFiniteMeasureOnCompacts ((PParabolic.FunctionSpaces.spatialMeasure g.D).prod (PParabolic.FunctionSpaces.timeMeasure g.T))
  infer_instance

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_source_approximation {n : ℕ} {p : PParabolic.Exponent}
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (a : Lp (PParabolic.HilbertVec n) p.q g.μ) :
    Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) := by
  let _ : IsFiniteMeasureOnCompacts g.μ := Wiener.Resolutivity.Obstacle.c28_source_measure_finite_on_compacts g
  let _ : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let S : Set (Lp (PParabolic.HilbertVec n) p.q g.μ) :=
    {f | ∃ φ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      (f : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[g.μ] φ ∧
        HasCompactSupport φ ∧ ContDiff ℝ (⊤ : ℕ∞) φ}
  have hS : Dense S := by
    exact MeasureTheory.Lp.dense_hasCompactSupport_contDiff
      (E := PParabolic.Space n × ℝ) (F := PParabolic.HilbertVec n) (μ := g.μ) (p := p.q) p.q_lt_top.ne
  have hchoose : ∀ k : ℕ,
      ∃ f : Lp (PParabolic.HilbertVec n) p.q g.μ, f ∈ S ∧ dist a f < (1 : ℝ) / (k + 1) := by
    intro k
    have hk : 0 < (1 : ℝ) / (k + 1) := by positivity
    rcases hS.exists_dist_lt a hk with ⟨f, hf, hd⟩
    exact ⟨f, hf, hd⟩
  let f : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ := fun k => Classical.choose (hchoose k)
  have hfS (k : ℕ) : f k ∈ S := (Classical.choose_spec (hchoose k)).1
  have hfdist (k : ℕ) : dist a (f k) < (1 : ℝ) / (k + 1) :=
    (Classical.choose_spec (hchoose k)).2
  let φ : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun k => Classical.choose (hfS k)
  have hφ (k : ℕ) :
      (f k : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[g.μ] φ k ∧
        HasCompactSupport (φ k) ∧ ContDiff ℝ (⊤ : ℕ∞) (φ k) :=
    Classical.choose_spec (hfS k)
  let hφMem : ∀ k : ℕ, MemLp (φ k) p.q g.μ := fun k =>
    (MeasureTheory.Lp.memLp (f k)).ae_eq (hφ k).1
  let b : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g := fun k =>
    { neighborhood := Set.univ
      isOpen_neighborhood := isOpen_univ
      field := φ k
      smooth := (hφ k).2.2.contDiffOn
      covers := Set.subset_univ _
      memLp := hφMem k }
  have hbcoeff (k : ℕ) : (b k).coefficient = f k := by
    apply Lp.ext
    filter_upwards [hφ k |>.1, (hφMem k).coeFn_toLp] with y hy hmem
    exact hmem.trans hy.symm
  refine ⟨⟨b, ?_⟩⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝 0))
  filter_upwards [hsmall.eventually_lt_const hε] with k hk
  calc
    dist ((b k).coefficient) a = dist (f k) a := by rw [hbcoeff]
    _ = dist a (f k) := dist_comm _ _
    _ < (1 : ℝ) / (k + 1) := hfdist k
    _ < ε := hk

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_pinned_path_and_initial {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hId : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g (F.limit g data a).G ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g (F.limit g data a).u (F.limit g data a).U ∧
      (F.limit g data a).U (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos) = 0 := by
  have h := hId.2 g data a
  refine ⟨h.1, h.2.1, ?_⟩
  obtain ⟨seq⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_source_approximation g a
  let U₀ := (F.limit g data a).U (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos)
  have hconv := h.2.2 seq
  have hPath : Tendsto
      (fun k => (F.limit g data (seq.fields k).coefficient).U
        (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos)) atTop (𝓝 U₀) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hconv.1 ε hε] with k hk
    change dist ((F.limit g data (seq.fields k).coefficient).U
      (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos)) U₀ < ε
    rw [dist_eq_norm]
    exact hk (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos)
  have hzero : Tendsto
      (fun k => (F.limit g data (seq.fields k).coefficient).U
        (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos)) atTop (𝓝 0) := by
    have hfun : (fun k => (F.limit g data (seq.fields k).coefficient).U
        (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos)) = fun _ => 0 := by
      funext k
      exact Wiener.Resolutivity.Obstacle.c28_pinned_initial_from_regularized_family F R hId g data (seq.fields k)
    rw [hfun]
    exact tendsto_const_nhds
  exact (tendsto_nhds_unique hzero hPath).symm



/-- The value maps of the two canonical regularized solutions agree
when only the smooth obstacle is changed. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_regsol_value_maps_agree {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (psi2 : PParabolic.Space n × ℝ → ℝ)
    (hpsi2_smooth : ContDiff ℝ (⊤ : ℕ∞) psi2)
    (hpsi2_compact : HasCompactSupport psi2)
    (hpsi2_support : tsupport psi2 ⊆ d.Q)
    (hpsi2_nonpos : ∀ y ∈ d.Q, psi2 y ≤ 0)
    (z1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (z2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol
      ({ d with
        psiExtension := psi2
        psiExtension_smooth := hpsi2_smooth
        psiExtension_compact := hpsi2_compact
        psiExtension_support := hpsi2_support
        psi_nonpos := hpsi2_nonpos } : PParabolic.ShiftedObstacleData n p))
    (u : d.X) : z1.base.maps.P u = z2.base.maps.P u := by
  let d2 : PParabolic.ShiftedObstacleData n p := { d with
    psiExtension := psi2
    psiExtension_smooth := hpsi2_smooth
    psiExtension_compact := hpsi2_compact
    psiExtension_support := hpsi2_support
    psi_nonpos := hpsi2_nonpos }
  let _ : SFinite (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
    change SFinite (volume.restrict d.D)
    infer_instance
  let _ : SFinite (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    change SFinite (volume.restrict (Set.Ioo (0 : ℝ) d.T))
    infer_instance
  have hsec₁ := z1.base.map_sections.value_sections.holds u
  have hsec₂ := z2.base.map_sections.value_sections.holds u
  have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      z1.base.maps.P u (x,t) = z2.base.maps.P u (x,t) := by
    filter_upwards [hsec₁, hsec₂] with t ht₁ ht₂
    filter_upwards [ht₁, ht₂] with x hx₁ hx₂
    calc
      z1.base.maps.P u (x,t) =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u.1 t) x := hx₁
      _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d2.center d2.radius)
            (u.1 t) x := rfl
      _ = z2.base.maps.P u (x,t) := hx₂.symm
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ |
      z1.base.maps.P u y = z2.base.maps.P u y} := by
    exact (Lp.stronglyMeasurable (z1.base.maps.P u)).measurableSet_eq_fun
      (Lp.stronglyMeasurable (z2.base.maps.P u))
  apply Lp.ext
  exact (Measure.ae_prod_iff_ae_ae hm).mpr
    ((Measure.ae_ae_comm hm).mpr hsec)



theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_regsol_gradient_maps_agree {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (psi2 : PParabolic.Space n × ℝ → ℝ)
    (hpsi2_smooth : ContDiff ℝ (⊤ : ℕ∞) psi2)
    (hpsi2_compact : HasCompactSupport psi2)
    (hpsi2_support : tsupport psi2 ⊆ d.Q)
    (hpsi2_nonpos : ∀ y ∈ d.Q, psi2 y ≤ 0)
    (z1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (z2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol
      ({ d with
        psiExtension := psi2
        psiExtension_smooth := hpsi2_smooth
        psiExtension_compact := hpsi2_compact
        psiExtension_support := hpsi2_support
        psi_nonpos := hpsi2_nonpos } : PParabolic.ShiftedObstacleData n p))
    (u : d.X) : z1.base.maps.G u = z2.base.maps.G u := by
  let d2 : PParabolic.ShiftedObstacleData n p := { d with
    psiExtension := psi2
    psiExtension_smooth := hpsi2_smooth
    psiExtension_compact := hpsi2_compact
    psiExtension_support := hpsi2_support
    psi_nonpos := hpsi2_nonpos }
  let _ : SFinite (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
    change SFinite (volume.restrict d.D)
    infer_instance
  let _ : SFinite (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    change SFinite (volume.restrict (Set.Ioo (0 : ℝ) d.T))
    infer_instance
  have hsec₁ := z1.base.map_sections.gradient_sections.holds u
  have hsec₂ := z2.base.map_sections.gradient_sections.holds u
  have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      z1.base.maps.G u (x,t) = z2.base.maps.G u (x,t) := by
    filter_upwards [hsec₁, hsec₂] with t ht₁ ht₂
    filter_upwards [ht₁, ht₂] with x hx₁ hx₂
    calc
      z1.base.maps.G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x := hx₁
      _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d2 (u.1 t) x := rfl
      _ = z2.base.maps.G u (x,t) := hx₂.symm
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ |
      z1.base.maps.G u y = z2.base.maps.G u y} := by
    exact (Lp.stronglyMeasurable (z1.base.maps.G u)).measurableSet_eq_fun
      (Lp.stronglyMeasurable (z2.base.maps.G u))
  apply Lp.ext
  exact (Measure.ae_prod_iff_ae_ae hm).mpr
    ((Measure.ae_ae_comm hm).mpr hsec)


end Wiener.Resolutivity.Obstacle
end
