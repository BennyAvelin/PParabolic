/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheTracesBase
public import PParabolic.Existence.Rothe.RotheUniqueEuler
public import PParabolic.Existence.Rothe.TimeSpaces
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Scalar observations of time-dependent primal and dual elements. -/

@[expose] public section
noncomputable section
open MeasureTheory
open Filter
open scoped ENNReal Topology
open Set Wiener.Evolution Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

/-- Pair a time-dependent continuous linear observation with a scalar dual function. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1ScalarTimeObservation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : PParabolic.Exponent) (μ : Measure ℝ) (L : E →L[ℝ] ℝ)
    (g : Lp ℝ r.dual.q μ) : Lp E r.q μ →L[ℝ] ℝ := by
  let : Fact (1 ≤ r.q) := ⟨r.q_one_lt.le⟩
  let : Fact (1 ≤ r.dual.q) := ⟨r.dual.q_one_lt.le⟩
  let : ENNReal.HolderConjugate r.q r.dual.q := r.holder_conjugate
  exact (((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ r.q r.dual.q).flip g).comp
    (L.compLpL r.q μ)

/-- The scalar time observation is its integral pairing. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1ScalarTimeObservation_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : PParabolic.Exponent) (μ : Measure ℝ) (L : E →L[ℝ] ℝ)
    (g : Lp ℝ r.dual.q μ) (f : Lp E r.q μ) :
    PParabolic.Existence.Internal.Existence.Rothe.rx1ScalarTimeObservation r μ L g f =
      ∫ t, L (f t) * g t ∂μ := by
  let : Fact (1 ≤ r.q) := ⟨r.q_one_lt.le⟩
  let : Fact (1 ≤ r.dual.q) := ⟨r.dual.q_one_lt.le⟩
  let : ENNReal.HolderConjugate r.q r.dual.q := r.holder_conjugate
  rw [PParabolic.Existence.Internal.Existence.Rothe.rx1ScalarTimeObservation, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLpL f] with t hL
  simp [hL]

/-- The scalar time observation depends only on the a.e. scalar representative. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1ScalarTimeObservation_congr_ae
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : PParabolic.Exponent) (μ : Measure ℝ) (L : E →L[ℝ] ℝ)
    (g : Lp ℝ r.dual.q μ) (f : Lp E r.q μ) (b : ℝ → ℝ)
    (hb : (fun t => L (f t)) =ᵐ[μ] b) :
    PParabolic.Existence.Internal.Existence.Rothe.rx1ScalarTimeObservation r μ L g f = ∫ t, b t * g t ∂μ := by
  rw [PParabolic.Existence.Internal.Existence.Rothe.rx1ScalarTimeObservation_apply]
  apply integral_congr_ae
  filter_upwards [hb] with t ht
  rw [ht]

/-- The Riesz representation of the composed inner-product map. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1_innerMap_apply {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : V →L[ℝ] H) (x v : V) :
    (((innerSL ℝ).flip (J v)).comp J) x = inner ℝ (J x) (J v) := by
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    innerSL_apply_apply]

/-- Evaluation at a vector is a continuous linear functional on the continuous dual. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1DualEval {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) : StrongDual ℝ V →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => f v
      map_add' := by intro f g; rfl
      map_smul' := by intro c f; rfl }
    ‖v‖ (fun f => by
      calc
        ‖f v‖ ≤ ‖f‖ * ‖v‖ := f.le_opNorm v
        _ = ‖v‖ * ‖f‖ := mul_comm _ _)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1DualEval_apply {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) (f : StrongDual ℝ V) : PParabolic.Existence.Internal.Existence.Rothe.rx1DualEval v f = f v := rfl

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1_memLp_continuous {T : ℝ} (r : PParabolic.Exponent) (f : ℝ → ℝ)
    (hf : Continuous f) : MemLp f r.q (PParabolic.FunctionSpaces.timeMeasure T) := by
  let μ := PParabolic.FunctionSpaces.timeMeasure T
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  obtain ⟨M, hM⟩ := (isCompact_Icc.image hf).isBounded.exists_norm_le
  apply MemLp.of_bound hf.aestronglyMeasurable M
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
  exact hM (f t) ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩

/-- Extend a function on the open time subtype by zero to the real line. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1RealLift {T : ℝ} (g : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ) (x : ℝ) : ℝ :=
  if hx : x ∈ Ioo 0 T then g ⟨x, hx⟩ else 0

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1RealLift_coe {T : ℝ} (g : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ) (t : PParabolic.FunctionSpaces.Evolution.Time 0 T) :
    PParabolic.Existence.Internal.Existence.Rothe.rx1RealLift g t.val = g t := by
  simp only [PParabolic.Existence.Internal.Existence.Rothe.rx1RealLift, dif_pos t.property]

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1_integral_slice {T : ℝ} (_hT : 0 < T)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) (hst : s.val ≤ t.val) (f : ℝ → ℝ) :
    (∫ τ, f τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) = ∫ x in s.val..t.val, f x := by
  change (∫ τ in PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t, f τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = _
  rw [← integral_indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t)]
  have hi : (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 T => (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator (fun τ => f τ.val) τ) =
      fun τ => (Ioc s.val t.val).indicator f τ.val := by
    funext τ
    exact Set.indicator_comp_right (s := Ioc s.val t.val)
      (g := f) (x := τ) (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
  rw [hi, PParabolic.FunctionSpaces.Evolution.timeMeasure, integral_subtype_comap measurableSet_Ioo,
    setIntegral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hst]
  apply setIntegral_congr_set
  filter_upwards [Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))
    (a := s.val) (b := t.val)] with x hx
  apply propext
  change (x ∈ Ioo 0 T ∩ Ioc s.val t.val) ↔ x ∈ Ioc s.val t.val
  constructor
  · exact And.right
  · intro h
    have h' := (Iff.of_eq hx).mpr h
    exact ⟨⟨lt_of_le_of_lt s.property.1 h'.1,
      lt_of_lt_of_le h'.2 t.property.2⟩, h⟩

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1Primitive_intervalIntegral {T : ℝ} (hT : 0 < T)
    (g : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) :
    PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hT g t = ∫ x in (0 : ℝ)..t.val, PParabolic.Existence.Internal.Existence.Rothe.rx1RealLift g x := by
  calc
    PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hT g t =
        ∫ τ, g τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t := rfl
    _ = ∫ x in (PParabolic.FunctionSpaces.Evolution.initialTime hT).val..t.val, PParabolic.Existence.Internal.Existence.Rothe.rx1RealLift g x :=
      (calc
        (∫ τ, g τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t) =
            ∫ τ, PParabolic.Existence.Internal.Existence.Rothe.rx1RealLift g τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun τ => (PParabolic.Existence.Internal.Existence.Rothe.rx1RealLift_coe g τ).symm
        _ = ∫ x in (PParabolic.FunctionSpaces.Evolution.initialTime hT).val..t.val, PParabolic.Existence.Internal.Existence.Rothe.rx1RealLift g x :=
          PParabolic.Existence.Internal.Existence.Rothe.rx1_integral_slice hT (PParabolic.FunctionSpaces.Evolution.initialTime hT) t t.property.1 (PParabolic.Existence.Internal.Existence.Rothe.rx1RealLift g))
    _ = ∫ x in (0 : ℝ)..t.val, PParabolic.Existence.Internal.Existence.Rothe.rx1RealLift g x := rfl

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1_source_intervalIntegral {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) :
    (∫ t, f t ∂PParabolic.FunctionSpaces.timeMeasure T) = ∫ x in (0 : ℝ)..T, f x := by
  change (∫ x in Ioo (0 : ℝ) T, f x) = _
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1GraphNormedAdd_t56 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1GraphSpace_t56 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1DualNormedAdd_t56 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1DualNormedSpace_t56 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1XNormedAdd_t56 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rx1GraphNormedAdd_t56 d) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1XNormedSpace_t56 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rx1GraphNormedAdd_t56 d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rx1GraphSpace_t56 d)
    ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1XModule_t56 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X :=
  (PParabolic.Existence.Internal.Existence.Rothe.rx1XNormedSpace_t56 d).toModule

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1XStarNormedAdd_t56 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rx1DualNormedAdd_t56 d) ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1XStarNormedSpace_t56 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rx1DualNormedAdd_t56 d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rx1DualNormedSpace_t56 d) ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1XStarModule_t56 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.XStar :=
  (PParabolic.Existence.Internal.Existence.Rothe.rx1XStarNormedSpace_t56 d).toModule

/-- The time derivative of a piecewise affine Euler path is integrable. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1_stepPath_integrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (v : d.V) :
    Integrable (fun t : ℝ => PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t v)
      (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  classical
  let μ := PParabolic.FunctionSpaces.timeMeasure d.T
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hsum : (fun t : ℝ => PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t v) =
      (fun t => ∑ k : Fin N,
        (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k).indicator
          (fun _ : ℝ => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k v) t) := by
    funext t
    change (ContinuousLinearMap.apply ℝ ℝ v)
        (∑ k : Fin N, (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k).indicator
          (fun _ : ℝ => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k) t) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k <;> simp [ht]
  rw [hsum]
  apply integrable_finsetSum
  intro k hk
  have hconst : Integrable (fun _ : ℝ => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k v) μ :=
    integrable_const _
  exact hconst.indicator (by
    unfold PParabolic.Existence.Internal.Existence.Rothe.eulerCell
    exact measurableSet_Ioc)

/-- Testing the derivative of a zero-initial affine Euler path against a
compactly supported smooth scalar function gives integration by parts. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1_affinePath_test_identity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (hzero : u 0 = 0)
    (v : d.V) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo 0 d.T) :
    (∫ t, PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      -(∫ t, inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let μ := PParabolic.FunctionSpaces.timeMeasure d.T
  let J : d.H →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d)
  let F : ℝ → ℝ := fun t => J (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t)
  let g : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ := fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u t.val v
  let _ := hφc
  have hstepInt := PParabolic.Existence.Internal.Existence.Rothe.rx1_stepPath_integrable d N hN u v
  have hstepPath : (fun t : ℝ => PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t v) =ᵐ[μ]
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u t v) := by
    filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath_eq_deriv_ae d N hN u] with t ht
    have ht' := congrArg (fun z : StrongDual ℝ d.V => z v) ht
    change PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t v = PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u t v at ht'
    exact ht'
  have hgSource : Integrable (fun t : ℝ => PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u t v) μ :=
    hstepInt.congr hstepPath
  have hgTime : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    exact (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving d.T).integrable_comp_of_integrable hgSource
  have hLiftInt : IntervalIntegrable (PParabolic.Existence.Internal.Existence.Rothe.rx1RealLift g) volume 0 d.T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le d.T_pos.le,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    change Integrable (PParabolic.Existence.Internal.Existence.Rothe.rx1RealLift g) (volume.restrict (Ioo 0 d.T))
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mpr
    simpa only [Function.comp_def, PParabolic.Existence.Internal.Existence.Rothe.rx1RealLift_coe, PParabolic.FunctionSpaces.Evolution.timeMeasure] using hgTime
  have hprimitive (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
      F t.val = PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive d.T_pos g t := by
    have hsource := PParabolic.Existence.Internal.Existence.Rothe.rothe_euler_primitive_zero d N hN u hzero v t
    have hJ : J (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val) =
        inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) :=
      PParabolic.Existence.Internal.Existence.Rothe.eulerPivot_pairing d _ _
    calc
      F t.val = J (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val) := rfl
      _ = inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) := hJ
      _ = ∫ τ, g τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t := by
        simpa only [g] using hsource
      _ = ∫ x in (0 : ℝ)..t.val, PParabolic.Existence.Internal.Existence.Rothe.rx1RealLift g x := by
        calc
          _ = ∫ τ, PParabolic.Existence.Internal.Existence.Rothe.rx1RealLift g τ.val
              ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun τ => (PParabolic.Existence.Internal.Existence.Rothe.rx1RealLift_coe g τ).symm
          _ = ∫ x in (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos).val..t.val, PParabolic.Existence.Internal.Existence.Rothe.rx1RealLift g x :=
            PParabolic.Existence.Internal.Existence.Rothe.rx1_integral_slice d.T_pos (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t t.property.1
              (PParabolic.Existence.Internal.Existence.Rothe.rx1RealLift g)
          _ = ∫ x in (0 : ℝ)..t.val, PParabolic.Existence.Internal.Existence.Rothe.rx1RealLift g x := rfl
      _ = PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive d.T_pos g t :=
        (PParabolic.Existence.Internal.Existence.Rothe.rx1Primitive_intervalIntegral d.T_pos g t).symm
  have hprimAC : AbsolutelyContinuousOnInterval
      (fun x => ∫ y in (0 : ℝ)..x, PParabolic.Existence.Internal.Existence.Rothe.rx1RealLift g y) 0 d.T := by
    apply hLiftInt.absolutelyContinuousOnInterval_intervalIntegral (c := 0)
    simp [d.T_pos.le]
  have hFAC : AbsolutelyContinuousOnInterval F 0 d.T := by
    unfold AbsolutelyContinuousOnInterval at hprimAC ⊢
    apply hprimAC.congr'
    change ∀ᶠ E in AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
      𝓟 (AbsolutelyContinuousOnInterval.disjWithin 0 d.T), _ = _
    rw [eventually_inf_principal]
    filter_upwards with E
    intro hE
    simp only [AbsolutelyContinuousOnInterval.disjWithin, Set.mem_ofPred_eq] at hE
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := hE.1 i (by simpa using hi)
    have hleft : (E.2 i).1 ∈ uIcc 0 d.T := hi'.1
    have hright : (E.2 i).2 ∈ uIcc 0 d.T := hi'.2
    have hleft' : (E.2 i).1 ∈ Icc (0 : ℝ) d.T := by
      rw [← uIcc_of_le d.T_pos.le]
      exact hleft
    have hright' : (E.2 i).2 ∈ Icc (0 : ℝ) d.T := by
      rw [← uIcc_of_le d.T_pos.le]
      exact hright
    let tl : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T := ⟨(E.2 i).1, hleft'.1, hleft'.2⟩
    let tr : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T := ⟨(E.2 i).2, hright'.1, hright'.2⟩
    rw [← PParabolic.Existence.Internal.Existence.Rothe.rx1Primitive_intervalIntegral d.T_pos g tl,
      ← PParabolic.Existence.Internal.Existence.Rothe.rx1Primitive_intervalIntegral d.T_pos g tr,
      ← hprimitive tl, ← hprimitive tr]
  have hφAC : AbsolutelyContinuousOnInterval φ 0 d.T :=
    (hφ.of_le (by simp) : ContDiff ℝ 1 φ).contDiffOn.absolutelyContinuousOnInterval
  have hφ0 : φ 0 = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hh := hφs h
    exact (not_lt_of_ge le_rfl) hh.1
  have hφT : φ d.T = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hh := hφs h
    exact (not_lt_of_ge le_rfl) hh.2
  have hparts := hFAC.integral_mul_deriv_eq_deriv_mul hφAC
  have hboundary : F d.T * φ d.T - F 0 * φ 0 = 0 := by simp [hφ0, hφT]
  have hparts0 : (∫ x in (0 : ℝ)..d.T, F x * deriv φ x) =
      -(∫ x in (0 : ℝ)..d.T, deriv F x * φ x) := by
    simpa only [hboundary, zero_sub] using hparts
  have hderivAE : (fun t : ℝ => deriv F t) =ᵐ[μ]
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t v) := by
    filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt_differentiable_ae d N hN u,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath_eq_deriv_ae d N hN u] with t hd hs
    obtain ⟨k, _, hk⟩ := hd
    have hcomp := J.hasFDerivAt.comp_hasDerivAt t hk
    have hFderiv : deriv F t = J (PParabolic.Existence.Internal.Existence.Rothe.eulerHatSlope d N hN u k) := hcomp.deriv
    have hpath : deriv (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u) t =
        PParabolic.Existence.Internal.Existence.Rothe.eulerHatSlope d N hN u k := hk.deriv
    have hFderiv' : deriv F t = J (deriv (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u) t) := by
      rw [hFderiv, hpath]
    have hstep := congrArg (fun z : StrongDual ℝ d.V => z v) hs
    simpa only [F, J, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, PParabolic.Existence.Internal.Existence.Rothe.eulerPivot, PParabolic.Existence.Internal.Existence.Rothe.eulerDPath] using hFderiv'.trans hstep.symm
  have hderivInt : (∫ x in (0 : ℝ)..d.T, deriv F x * φ x) =
      ∫ t, PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t v * φ t ∂μ := by
    rw [← PParabolic.Existence.Internal.Existence.Rothe.rx1_source_intervalIntegral d.T_pos (fun t => deriv F t * φ t)]
    apply integral_congr_ae
    filter_upwards [hderivAE] with t ht
    rw [ht]
  have hparts1 : (∫ t, F t * deriv φ t ∂μ) =
      -(∫ t, PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t v * φ t ∂μ) := by
    calc
      _ = ∫ x in (0 : ℝ)..d.T, F x * deriv φ x :=
        PParabolic.Existence.Internal.Existence.Rothe.rx1_source_intervalIntegral d.T_pos _
      _ = -(∫ x in (0 : ℝ)..d.T, deriv F x * φ x) := hparts0
      _ = -(∫ t, PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t v * φ t ∂μ) := by rw [hderivInt]
  have hpathIntegral :
      (∫ t, inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t ∂μ) =
      ∫ t, F t * deriv φ t ∂μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by
      simp [F, J, PParabolic.Existence.Internal.Existence.Rothe.eulerPivot_pairing]
  rw [hpathIntegral]
  linarith

/-- The continuous dual observation on the weak time derivative space. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1DualObservation {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (L : StrongDual ℝ d.V →L[ℝ] ℝ)
    (g : Lp ℝ p.dual.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) : d.XStar →L[ℝ] ℝ :=
  @PParabolic.Existence.Internal.Existence.Rothe.rx1ScalarTimeObservation (StrongDual ℝ d.V) (PParabolic.Existence.Internal.Existence.Rothe.rx1DualNormedAdd_t56 d)
    (PParabolic.Existence.Internal.Existence.Rothe.rx1DualNormedSpace_t56 d) p.dual (PParabolic.FunctionSpaces.timeMeasure d.T) L g

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1DualObservation_congr_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (L : StrongDual ℝ d.V →L[ℝ] ℝ)
    (g : Lp ℝ p.dual.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) (f : d.XStar)
    (b : ℝ → ℝ)
    (hb : (fun t => L ((f : ℝ → StrongDual ℝ d.V) t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] b) :
    PParabolic.Existence.Internal.Existence.Rothe.rx1DualObservation d L g f = ∫ t, b t * g t ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  change @PParabolic.Existence.Internal.Existence.Rothe.rx1ScalarTimeObservation (StrongDual ℝ d.V) (PParabolic.Existence.Internal.Existence.Rothe.rx1DualNormedAdd_t56 d)
    (PParabolic.Existence.Internal.Existence.Rothe.rx1DualNormedSpace_t56 d) p.dual (PParabolic.FunctionSpaces.timeMeasure d.T) L g f = _
  exact @PParabolic.Existence.Internal.Existence.Rothe.rx1ScalarTimeObservation_congr_ae (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.rx1DualNormedAdd_t56 d) (PParabolic.Existence.Internal.Existence.Rothe.rx1DualNormedSpace_t56 d) p.dual
    (PParabolic.FunctionSpaces.timeMeasure d.T) L g f b hb

/-- The continuous primal observation on the source time space. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1PrimalObservation {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (L : d.V →L[ℝ] ℝ)
    (g : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) : d.X →L[ℝ] ℝ :=
  @PParabolic.Existence.Internal.Existence.Rothe.rx1ScalarTimeObservation d.V (PParabolic.Existence.Internal.Existence.Rothe.rx1GraphNormedAdd_t56 d) (PParabolic.Existence.Internal.Existence.Rothe.rx1GraphSpace_t56 d)
    p (PParabolic.FunctionSpaces.timeMeasure d.T) L g

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1PrimalObservation_congr_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (L : d.V →L[ℝ] ℝ)
    (g : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) (f : d.X)
    (b : ℝ → ℝ)
    (hb : (fun t => L ((f : ℝ → d.V) t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] b) :
    PParabolic.Existence.Internal.Existence.Rothe.rx1PrimalObservation d L g f = ∫ t, b t * g t ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  change @PParabolic.Existence.Internal.Existence.Rothe.rx1ScalarTimeObservation d.V (PParabolic.Existence.Internal.Existence.Rothe.rx1GraphNormedAdd_t56 d) (PParabolic.Existence.Internal.Existence.Rothe.rx1GraphSpace_t56 d)
    p (PParabolic.FunctionSpaces.timeMeasure d.T) L g f = _
  exact @PParabolic.Existence.Internal.Existence.Rothe.rx1ScalarTimeObservation_congr_ae d.V
    (PParabolic.Existence.Internal.Existence.Rothe.rx1GraphNormedAdd_t56 d) (PParabolic.Existence.Internal.Existence.Rothe.rx1GraphSpace_t56 d) p
    (PParabolic.FunctionSpaces.timeMeasure d.T) L g f b hb

/-- The continuous inclusion of the evolution graph into its pivot Hilbert space. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1TestInclusion {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : d.V →L[ℝ] d.H :=
  PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

private noncomputable def rx1TestPairingMap {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) : d.V →L[ℝ] ℝ :=
  ((innerSL ℝ).flip (PParabolic.Existence.Internal.Existence.Rothe.rx1TestInclusion d v)).comp (PParabolic.Existence.Internal.Existence.Rothe.rx1TestInclusion d)

private theorem rx1_neg_weak_limit (a b : ℕ → ℝ) (a0 b0 : ℝ)
    (hab : ∀ j, a j = -b j)
    (ha : Tendsto a atTop (𝓝 a0)) (hb : Tendsto b atTop (𝓝 b0)) :
    a0 = -b0 := by
  have ha' : Tendsto (fun j => -b j) atTop (𝓝 a0) :=
    Filter.Tendsto.congr' (Filter.Eventually.of_forall hab) ha
  have hb' : Tendsto (fun j => -b j) atTop (𝓝 (-b0)) := hb.neg
  exact tendsto_nhds_unique ha' hb'

private theorem rx1_scalar_weak_limit_value (a b : ℕ → ℝ) (a0 b0 A B : ℝ)
    (hab : ∀ j, a j = -b j)
    (ha : Tendsto a atTop (𝓝 a0)) (hb : Tendsto b atTop (𝓝 b0))
    (hA : a0 = A) (hB : b0 = B) : A = -B := by
  have hlim := rx1_neg_weak_limit a b a0 b0 hab ha hb
  calc
    A = a0 := hA.symm
    _ = -b0 := hlim
    _ = -B := congrArg (fun z : ℝ => -z) hB

private theorem rx1_c6_observation_sequence_identity {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V)
    (canonical : ∀ j, u j = PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (j + 1) (by omega))
    (hat : ℕ → d.X) (der : ℕ → d.XStar)
    (hatID : ∀ j, (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((hat j : ℝ → d.V) t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (j + 1) (by omega) (u j))
    (derID : ∀ j, (der j : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d (j + 1) (by omega) (u j))
    (σ : ℕ → ℕ) (v : d.V) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo 0 d.T)
    (φD : Lp ℝ p.dual.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (derG : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hφD : (φD : ℝ → ℝ) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] φ)
    (hderG : (derG : ℝ → ℝ) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] deriv φ) :
    ∀ j, PParabolic.Existence.Internal.Existence.Rothe.rx1DualObservation d (PParabolic.Existence.Internal.Existence.Rothe.rx1DualEval v) φD (der (σ j)) =
      -PParabolic.Existence.Internal.Existence.Rothe.rx1PrimalObservation d (rx1TestPairingMap d v) derG (hat (σ j)) := by
  let μ := PParabolic.FunctionSpaces.timeMeasure d.T
  let J : d.V →L[ℝ] d.H :=
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let LD := PParabolic.Existence.Internal.Existence.Rothe.rx1DualEval v
  let LU : d.V →L[ℝ] ℝ := ((innerSL ℝ).flip (J v)).comp J
  let obsD := PParabolic.Existence.Internal.Existence.Rothe.rx1DualObservation d LD φD
  let obsU := PParabolic.Existence.Internal.Existence.Rothe.rx1PrimalObservation d LU derG
  intro j
  let N := σ j + 1
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hzero : u (σ j) 0 = 0 := by
    rw [canonical (σ j)]
    exact (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots_relation hn d epsilon he N hN).initial_eq
  have hfinite := PParabolic.Existence.Internal.Existence.Rothe.rx1_affinePath_test_identity d N hN (u (σ j)) hzero v φ hφ hφc hφs
  have hderIDjN : (der (σ j) : ℝ → StrongDual ℝ d.V) =ᵐ[μ]
      PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN (u (σ j)) := by
    simpa only [N] using derID (σ j)
  have hhatIDjN : (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((hat (σ j) : ℝ → d.V) t)) =ᵐ[μ]
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN (u (σ j)) := by
    simpa only [N] using hatID (σ j)
  have hDfun : (fun t => LD ((der (σ j) : ℝ → StrongDual ℝ d.V) t)) =ᵐ[μ]
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN (u (σ j)) t v) := by
    filter_upwards [hderIDjN] with t hd
    have hd' := congrArg (fun z : StrongDual ℝ d.V => z v) hd
    simpa only [LD, PParabolic.Existence.Internal.Existence.Rothe.rx1DualEval_apply] using hd'
  have hDobs : obsD (der (σ j)) =
      ∫ t, PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN (u (σ j)) t v * φ t ∂μ := by
    have hraw := PParabolic.Existence.Internal.Existence.Rothe.rx1DualObservation_congr_ae d LD φD (der (σ j))
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN (u (σ j)) t v) hDfun
    calc
      obsD (der (σ j)) = PParabolic.Existence.Internal.Existence.Rothe.rx1DualObservation d LD φD (der (σ j)) := rfl
      _ = ∫ t, PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN (u (σ j)) t v * φD t ∂μ := hraw
      _ = ∫ t, PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN (u (σ j)) t v * φ t ∂μ := by
        apply integral_congr_ae
        filter_upwards [hφD] with t ht
        congr 1
  have hUfun : (fun t => LU ((hat (σ j) : ℝ → d.V) t)) =ᵐ[μ]
      (fun t => inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN (u (σ j)) t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)) := by
    filter_upwards [hhatIDjN] with t hu
    have hpair := congrArg (fun z : d.H => inner ℝ z (J v)) hu
    have hpair' : inner ℝ (J ((hat (σ j) : ℝ → d.V) t)) (J v) =
        inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN (u (σ j)) t) (J v) := by
      calc
        inner ℝ (J ((hat (σ j) : ℝ → d.V) t)) (J v) =
            inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((hat (σ j) : ℝ → d.V) t)) (J v) := rfl
        _ = inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN (u (σ j)) t) (J v) := hpair
    calc
      LU ((hat (σ j) : ℝ → d.V) t) = inner ℝ (J ((hat (σ j) : ℝ → d.V) t)) (J v) :=
        PParabolic.Existence.Internal.Existence.Rothe.rx1_innerMap_apply J ((hat (σ j) : ℝ → d.V) t) v
      _ = inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN (u (σ j)) t) (J v) := hpair'
      _ = inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN (u (σ j)) t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) := rfl
  have hUobs : obsU (hat (σ j)) =
      ∫ t, inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN (u (σ j)) t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv φ t ∂μ := by
    have hraw := PParabolic.Existence.Internal.Existence.Rothe.rx1PrimalObservation_congr_ae d LU derG (hat (σ j))
      (fun t => inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN (u (σ j)) t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)) hUfun
    calc
      obsU (hat (σ j)) = PParabolic.Existence.Internal.Existence.Rothe.rx1PrimalObservation d LU derG (hat (σ j)) := rfl
      _ = ∫ t, inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN (u (σ j)) t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * derG t ∂μ := hraw
      _ = ∫ t, inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN (u (σ j)) t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv φ t ∂μ := by
        apply integral_congr_ae
        filter_upwards [hderG] with t ht
        congr 1
  calc
    obsD (der (σ j)) = ∫ t, PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN (u (σ j)) t v * φ t ∂μ := hDobs
    _ = -(∫ t, inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN (u (σ j)) t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv φ t ∂μ) := by
      simpa only [μ] using hfinite
    _ = -obsU (hat (σ j)) := by rw [hUobs]

private theorem rx1_test_dual_observation_value {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) (φ : ℝ → ℝ)
    (φD : Lp ℝ p.dual.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hφD : (φD : ℝ → ℝ) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] φ)
    (D : d.XStar) :
    PParabolic.Existence.Internal.Existence.Rothe.rx1DualObservation d (PParabolic.Existence.Internal.Existence.Rothe.rx1DualEval v) φD D =
      ∫ t, D.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  let μ := PParabolic.FunctionSpaces.timeMeasure d.T
  let LD := PParabolic.Existence.Internal.Existence.Rothe.rx1DualEval v
  have hDobsRaw := PParabolic.Existence.Internal.Existence.Rothe.rx1DualObservation_congr_ae d LD φD D (fun t => D.1 t v)
    (Filter.Eventually.of_forall fun _ => rfl)
  calc
    PParabolic.Existence.Internal.Existence.Rothe.rx1DualObservation d LD φD D = ∫ t, D.1 t v * φD t ∂μ := hDobsRaw
    _ = ∫ t, D.1 t v * φ t ∂μ := by
      apply integral_congr_ae
      filter_upwards [hφD] with t ht
      change LD (D.1 t) * φD t = D.1 t v * φ t
      calc
        LD (D.1 t) * φD t = D.1 t v * φD t := by rfl
        _ = D.1 t v * φ t := congrArg (fun z : ℝ => D.1 t v * z) ht

private theorem rx1_test_primal_observation_value {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) (φ : ℝ → ℝ)
    (derG : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hderG : (derG : ℝ → ℝ) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] deriv φ)
    (U : d.X) :
    PParabolic.Existence.Internal.Existence.Rothe.rx1PrimalObservation d (rx1TestPairingMap d v) derG U =
      ∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (U.1 t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
        deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  let μ := PParabolic.FunctionSpaces.timeMeasure d.T
  let J := PParabolic.Existence.Internal.Existence.Rothe.rx1TestInclusion d
  let LU := rx1TestPairingMap d v
  have hUobsRaw := PParabolic.Existence.Internal.Existence.Rothe.rx1PrimalObservation_congr_ae d LU derG U
    (fun t => inner ℝ (J (U.1 t)) (J v))
    (Filter.Eventually.of_forall fun t => PParabolic.Existence.Internal.Existence.Rothe.rx1_innerMap_apply J (U.1 t) v)
  calc
    PParabolic.Existence.Internal.Existence.Rothe.rx1PrimalObservation d LU derG U =
        ∫ t, inner ℝ (J (U.1 t)) (J v) * derG t ∂μ := hUobsRaw
    _ = ∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (U.1 t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
        deriv φ t ∂μ := by
      apply integral_congr_ae
      filter_upwards [hderG] with t ht
      have hLU : LU (U.1 t) = inner ℝ (J (U.1 t)) (J v) := by
        change rx1TestPairingMap d v (U.1 t) = _
        exact PParabolic.Existence.Internal.Existence.Rothe.rx1_innerMap_apply (PParabolic.Existence.Internal.Existence.Rothe.rx1TestInclusion d) (U.1 t) v
      have hinner : inner ℝ (J (U.1 t)) (J v) = inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (U.1 t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) := by
        rfl
      calc
        LU (U.1 t) * derG t = inner ℝ (J (U.1 t)) (J v) * derG t :=
          congrArg (fun z : ℝ => z * derG t) hLU
        _ = inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (U.1 t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * derG t :=
          congrArg (fun z : ℝ => z * derG t) hinner
        _ = inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (U.1 t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv φ t :=
          congrArg (fun z : ℝ => inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (U.1 t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * z) ht

private theorem rx1_c3_test_limit_identity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) (φ : ℝ → ℝ)
    (φD : Lp ℝ p.dual.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (derG : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hφD : (φD : ℝ → ℝ) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] φ)
    (hderG : (derG : ℝ → ℝ) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] deriv φ)
    (U : d.X) (D : d.XStar) (σ : ℕ → ℕ)
    (hat : ℕ → d.X) (der : ℕ → d.XStar)
    (hseq : ∀ j,
      PParabolic.Existence.Internal.Existence.Rothe.rx1DualObservation d (PParabolic.Existence.Internal.Existence.Rothe.rx1DualEval v) φD (der (σ j)) =
        -PParabolic.Existence.Internal.Existence.Rothe.rx1PrimalObservation d (rx1TestPairingMap d v) derG (hat (σ j)))
    (hderWeak : ∀ L : StrongDual ℝ d.XStar,
      Tendsto (fun j => L (der (σ j))) atTop (𝓝 (L D)))
    (hhatWeak : ∀ L : StrongDual ℝ d.X,
      Tendsto (fun j => L (hat (σ j))) atTop (𝓝 (L U))) :
    (∫ t, D.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      -(∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (U.1 t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
        deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let obsD := PParabolic.Existence.Internal.Existence.Rothe.rx1DualObservation d (PParabolic.Existence.Internal.Existence.Rothe.rx1DualEval v) φD
  let obsU := PParabolic.Existence.Internal.Existence.Rothe.rx1PrimalObservation d (rx1TestPairingMap d v) derG
  let A : ℝ := ∫ t, D.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T
  let B : ℝ := ∫ t, inner ℝ
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (U.1 t))
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
    deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T
  have hDvalue : obsD D = A := rx1_test_dual_observation_value d v φ φD hφD D
  have hUvalue : obsU U = B := rx1_test_primal_observation_value d v φ derG hderG U
  have hweakD := hderWeak obsD
  have hweakU := hhatWeak obsU
  have hlimit := rx1_scalar_weak_limit_value (fun j => obsD (der (σ j)))
    (fun j => obsU (hat (σ j))) (obsD D) (obsU U) A B hseq hweakD hweakU
    hDvalue hUvalue
  change A = -B
  exact hlimit

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_common_derivative {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V)
    (hat : ℕ → d.X) (der : ℕ → d.XStar)
    (hcanonical : ∀ j, u j = PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (j + 1) (by omega))
    (hhatID : ∀ j, (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((hat j : ℝ → d.V) t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (j + 1) (by omega) (u j))
    (hderID : ∀ j, (der j : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d (j + 1) (by omega) (u j))
    (σ : ℕ → ℕ) (U : d.X) (D : d.XStar)
    (hderWeak : ∀ L : StrongDual ℝ d.XStar,
      Tendsto (fun j => L (der (σ j))) atTop (𝓝 (L D)))
    (hhatWeak : ∀ L : StrongDual ℝ d.X,
      Tendsto (fun j => L (hat (σ j))) atTop (𝓝 (L U))) :
    PParabolic.Existence.Internal.Existence.Rothe.evolutionDerivativeIdentity d U D := by
  let μ := PParabolic.FunctionSpaces.timeMeasure d.T
  intro v φ hφ hφc hφs
  have hφmemD : MemLp φ p.dual.dual.q μ := by
    simpa only [PParabolic.Exponent.dual_dual] using PParabolic.Existence.Internal.Existence.Rothe.rx1_memLp_continuous (T := d.T) p φ hφ.continuous
  have hdermem : MemLp (deriv φ) p.dual.q μ :=
    PParabolic.Existence.Internal.Existence.Rothe.rx1_memLp_continuous (T := d.T) p.dual (deriv φ) (hφ.continuous_deriv (by simp))
  let φD := hφmemD.toLp φ
  let derG := hdermem.toLp (deriv φ)
  have hφD : (φD : ℝ → ℝ) =ᵐ[μ] φ := hφmemD.coeFn_toLp
  have hderG : (derG : ℝ → ℝ) =ᵐ[μ] deriv φ := hdermem.coeFn_toLp
  have hseqIdentity := Wiener.Existence.Rothe.rx1_c6_observation_sequence_identity hn d epsilon he u hcanonical
    hat der hhatID hderID σ v φ hφ hφc hφs φD derG hφD hderG
  exact Wiener.Existence.Rothe.rx1_c3_test_limit_identity d v φ φD derG hφD hderG U D σ hat der
    hseqIdentity hderWeak hhatWeak

end Wiener.Existence.Rothe
end
