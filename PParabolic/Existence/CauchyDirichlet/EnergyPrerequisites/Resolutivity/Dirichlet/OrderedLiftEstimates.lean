/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Trace
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Convex
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Lift
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Graph
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.CanonicalDual
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import PParabolic.Existence.CauchyDirichlet.GraphSpacePoincareAndShiftedFlux
public import PParabolic.Equation.Scaling.Reception.TimeTranslation
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


/-! Composition of the ordered-lift estimates. -/

@[expose] public section
open MeasureTheory Set Wiener.Evolution
open scoped ENNReal Topology ContDiff
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Filter

@[instance_reducible] private noncomputable def sourceMixedGraph_dual_normedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    (inferInstance : SeminormedAddCommGroup ℝ)
    (inferInstance : NontriviallyNormedField ℝ)
    (inferInstance : NontriviallyNormedField ℝ)
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    (inferInstance : NormedSpace ℝ ℝ)
    (RingHom.id ℝ)
    (inferInstance : RingHomIsometric (RingHom.id ℝ))
    ℝ
    (inferInstance : NormedField ℝ)
    (inferInstance : NormedSpace ℝ ℝ)
    (inferInstance : SMulCommClass ℝ ℝ ℝ)

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceMixedGraphStrongDualNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    (inferInstance : SeminormedAddCommGroup ℝ)
    (inferInstance : NontriviallyNormedField ℝ)
    (inferInstance : NontriviallyNormedField ℝ)
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    (inferInstance : NormedSpace ℝ ℝ)
    (RingHom.id ℝ)
    (inferInstance : RingHomIsometric (RingHom.id ℝ))
    ℝ
    (inferInstance : NormedField ℝ)
    (inferInstance : NormedSpace ℝ ℝ)
    (inferInstance : SMulCommClass ℝ ℝ ℝ)

private theorem source_orderedLift_parent_integral_apply
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (hD : IsOpen D)
    (f : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (μ : Measure (PParabolic.FunctionSpaces.Evolution.Time a b)) (hf : Integrable f μ)
    (v : PParabolic.MixedGraph p hD) :
    ((@MeasureTheory.integral (PParabolic.FunctionSpaces.Evolution.Time a b)
       (StrongDual ℝ (PParabolic.MixedGraph p hD))
       (inferInstance : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)))
       (sourceMixedGraph_dual_normedSpace p hD)
       (inferInstance : MeasurableSpace (PParabolic.FunctionSpaces.Evolution.Time a b)) μ f) v) =
      ∫ t, f t v ∂μ := by
  exact @ContinuousLinearMap.integral_apply (PParabolic.FunctionSpaces.Evolution.Time a b) ℝ
    (inferInstance : MeasurableSpace (PParabolic.FunctionSpaces.Evolution.Time a b)) μ ℝ
    (inferInstance : RCLike ℝ)
    (inferInstance : NormedAddCommGroup ℝ)
    (inferInstance : NormedSpace ℝ ℝ)
    (inferInstance : NormedSpace ℝ ℝ)
    (PParabolic.MixedGraph p hD)
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    f hf v

/-- Continuous source representatives that agree at almost every interior time
agree at every time, including both endpoints. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_orderedLift_hpath_ext_of_ae
    {n : ℕ} {D : Set (PParabolic.Space n)} {a H : ℝ} (hH : 0 < H)
    (U W : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H))
    (hae : U.interior =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)] W.interior) : U = W := by
  let cl : ℝ → PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H) := fun x =>
    ⟨max a (min (a+H) x), le_max_left _ _, max_le_iff.mpr ⟨by linarith, min_le_left _ _⟩⟩
  have hcl : Continuous cl :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  let q : ℝ → ℝ := fun x => ‖U (cl x) - W (cl x)‖
  have hq : Continuous q := ((U.continuous.comp hcl).sub (W.continuous.comp hcl)).norm
  have hqT : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H), q t.val = 0 := by
    filter_upwards [hae] with t ht
    have htcl : cl t.val = PParabolic.FunctionSpaces.Evolution.Time.toClosed t := by
      apply Subtype.ext
      simp only [cl, max_eq_right t.property.1.le, min_eq_right t.property.2.le]
      rfl
    simp only [q, htcl, PParabolic.FunctionSpaces.Evolution.HPath.interior] at ht ⊢
    rw [ht, sub_self, norm_zero]
  have hqR : q =ᵐ[volume.restrict (Ioo a (a+H))] fun _ => 0 := by
    have hx : ∀ᵐ x ∂volume.restrict (Ioo a (a+H)), q x = 0 := by
      rw [← map_comap_subtype_coe measurableSet_Ioo]
      exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mpr hqT
    exact hx
  have hqOpen := Measure.eqOn_open_of_ae_eq hqR isOpen_Ioo hq.continuousOn continuousOn_const
  have hne : a ≠ a+H := ne_of_lt (lt_add_of_pos_right a hH)
  have hclosureEq : closure (Ioo a (a+H)) = Icc a (a+H) :=
    closure_Ioo (a := a) (b := a+H) hne
  have hclosure : Icc a (a+H) ⊆ closure (Ioo a (a+H)) := hclosureEq.symm ▸ Subset.rfl
  have hqClosed : EqOn q (fun _ => 0) (Icc a (a+H)) :=
    hqOpen.of_subset_closure hq.continuousOn continuousOn_const Ioo_subset_Icc_self hclosure
  apply ContinuousMap.ext
  intro t
  have hz : ‖U t - W t‖ = 0 := by
    simpa only [q, cl, max_eq_right t.property.1, min_eq_right t.property.2] using
      hqClosed t.property
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

private theorem source_shiftTime_memLp {X : Type*} [NormedAddCommGroup X]
    {a H : ℝ} {q : ℝ≥0∞}
    {f : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → X}
    (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H))) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 H =>
      f (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)) q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) := by
  apply MemLp.comp_of_map _
    (PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable.aemeasurable
  rw [PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime]
  exact hf

/-- The source convex endpoint identity on an arbitrary physical interval,
obtained by translating the same path and derivative to elapsed time. -/
private theorem sourceOrderedLift_endpoint_identity_interval
    {n : ℕ} {D : Set (PParabolic.Space n)} {a H : ℝ} (hH : 0 < H)
    (hD : IsOpen D) (p : PParabolic.Exponent)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H))
    {f : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)))
    (hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s)) v =
          ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    {w : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD}
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) =
        Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), s.val ≤ t.val →
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U s) 0 =
          ∫ τ, f τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  classical
  let shiftC : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H → PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H) :=
    PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a
  let shiftT : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.FunctionSpaces.Evolution.Time a (a+H) :=
    PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
  let U0 : PParabolic.FunctionSpaces.Evolution.HPath D 0 H :=
    ⟨fun t => U (shiftC t),
      U.continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
  let f0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => f (shiftT t)
  let w0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.MixedGraph p hD := fun t => w (shiftT t)
  let mp : MeasurePreserving shiftT (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) :=
    ⟨(PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable,
      PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime a⟩
  have hf0 : MemLp f0 p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) := by
    change MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 H =>
      f (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H)
    exact source_shiftTime_memLp (X := StrongDual ℝ (PParabolic.MixedGraph p hD))
      (a := a) (H := H) (q := p.dual.q) (f := f) hf
  have hw0 : MemLp w0 p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) := by
    apply MemLp.comp_of_map _
      (PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable.aemeasurable
    rw [PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime]
    exact hw
  have hshared0 : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w0 t) =
        Lp.posPart (U0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    filter_upwards [mp.quasiMeasurePreserving.ae hshared] with t ht
    have htime : shiftC (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) =
        PParabolic.FunctionSpaces.Evolution.Time.toClosed (shiftT t) := by
      apply Subtype.ext
      change a + t.val = a + t.val
      rfl
    change PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w (shiftT t)) =
      Lp.posPart (U (shiftC (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    exact ht.trans (congrArg (Lp.posPart) (congrArg U htime).symm)
  have hinc0_scalar : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U0 t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U0 s)) v =
          ∫ τ, f0 τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    intro s t hst
    have hst' : (shiftC s).val ≤ (shiftC t).val := by
      change a + s.val ≤ a + t.val
      exact add_le_add_right hst a
    intro v
    have hphys := hinc (shiftC s) (shiftC t) hst' v
    have hslice := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_orderedLift_shiftSliceIntegral
      (g := fun τ => f τ v) s t hst
    calc
      (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U0 t) -
        PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U0 s)) v =
          (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U (shiftC t)) -
            PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U (shiftC s))) v := by simp [U0]
      _ = ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (shiftC s) (shiftC t) := hphys
      _ = ∫ τ, f0 τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
        simpa only [shiftC, f0, shiftT] using hslice
  have hzero := PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceOrderedLift_endpoint_identity_zero
    hD hH U0 hf0 hinc0_scalar hw0 hshared0
  intro s t hst
  let s0 := PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftClosedTime a s
  let t0 := PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftClosedTime a t
  have hst0 : s0.val ≤ t0.val := by
    dsimp [s0, t0, PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftClosedTime]
    exact sub_le_sub_right hst a
  have hs0 : shiftC s0 = s := by
    apply Subtype.ext
    simp [shiftC, s0, PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime,
      PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftClosedTime]
  have ht0 : shiftC t0 = t := by
    apply Subtype.ext
    simp [shiftC, t0, PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime,
      PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftClosedTime]
  have henergy := hzero s0 t0 hst0
  have hU0s : U0 s0 = U s := by
    change U (shiftC s0) = U s
    rw [hs0]
  have hU0t : U0 t0 = U t := by
    change U (shiftC t0) = U t
    rw [ht0]
  rw [hU0s, hU0t] at henergy
  have hslice := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_orderedLift_shiftSliceIntegral
    (g := fun τ => f τ (w τ)) s0 t0 hst0
  have hslice' :
      (∫ τ, f τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
        ∫ τ, f0 τ (w0 τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s0 t0 := by
    simpa only [shiftC, hs0, ht0, f0, w0, shiftT] using hslice
  calc
    PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0 - PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U s) 0 =
        ∫ τ, f0 τ (w0 τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s0 t0 := henergy
    _ = ∫ τ, f τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := hslice'.symm

/-- The conclusion for the graph path and its smooth ordered
lift. The time derivative is parametrized by elapsed time and transported by
the fixed inverse translation, giving the derivative on `[a,a+H]`. -/
private theorem source_orderedLift_parent_lift_paths
    {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ L Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b, ∃ G : PParabolic.Space n × ℝ → ℝ,
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
        (L t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
          (fun x => F.toFun (x,t.val))) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
        (Ld t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
          (fun x => (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ)))) ∧
      ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧
        ∀ z ∈ closure D ×ˢ Icc a b, G =ᶠ[𝓝 z] F.toFun := by
  obtain ⟨L, Ld, G, hL, hLd, hG, hGc, hGnear⟩ :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.orderedLift_hpath_and_timeDerivative hD hDb F
  exact ⟨L, Ld, G, hL, hLd, hG, hGc, hGnear⟩

private theorem source_orderedLift_parent_positive_graph
    {n : ℕ} {D : Set (PParabolic.Space n)} (hn : 1 ≤ n)
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a+H))
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H))
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+H) => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)] U.interior)
    (hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
      ∀ x ∈ frontier D, F.toFun (x,t.val) ≤ 0)
    (L : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H))
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
      (L t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        (fun x => F.toFun (x,t.val))) :
    ∃ zplus : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD,
      MemLp zplus p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) ∧
      AEStronglyMeasurable zplus (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (zplus t) =
          Lp.posPart (U.interior t + L.interior t)) ∧
      ∃ ℓ : ℝ → PParabolic.Sobolev p hD, Continuous ℓ ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
          ((ℓ t.val).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => F.toFun (x,t.val))) ∧
        ∃ C : ℝ, C = 1 ∧
          ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
            ‖PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (zplus t)‖ +
              ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (zplus t)‖ ≤
                C * (‖u t‖ + ‖ℓ t.val‖ + ‖L.interior t‖) := by
  let graphData := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_orderedLift_positivePart_graph_export hn hD hDb
      (lt_add_of_pos_right a hH) p F u hu hboundary L hL
  let zplus : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD := graphData.choose
  have graphProps := graphData.choose_spec
  let liftData := graphProps
  let ℓ : ℝ → PParabolic.Sobolev p hD := liftData.choose
  have liftProps := liftData.choose_spec
  have hzplusMem := liftProps.1
  have hzplusSm := liftProps.2.1
  have hzplusValue := liftProps.2.2.1
  have hℓ := liftProps.2.2.2.1
  have hℓv := liftProps.2.2.2.2.1
  let boundData := liftProps.2.2.2.2.2
  let C : ℝ := boundData.choose
  have boundProps := boundData.choose_spec
  have hC := boundProps.1
  have hgraphBound := boundProps.2
  have hzshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (zplus t) = Lp.posPart (U.interior t + L.interior t) := by
    filter_upwards [hUrep] with t hrep
    have hvalue := hzplusValue t
    change (zplus t).val.snd = _ at hvalue
    change PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (zplus t) = _
    calc
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (zplus t) =
          Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t) := hvalue
      _ = Lp.posPart (U.interior t + L.interior t) := by rw [hrep]
  exact ⟨zplus, hzplusMem, hzplusSm, hzshared, ℓ, hℓ, hℓv, C, hC, hgraphBound⟩

private theorem source_orderedLift_parent_Ld_memLp
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => Ld.interior t) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  have hLdsm : AEStronglyMeasurable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => Ld.interior t)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := Ld.continuous_interior.aestronglyMeasurable
  let Cld : ℝ := ‖Ld‖
  have hLdBound : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a b
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ‖Ld.interior t‖ ≤ Cld := by
    filter_upwards with t
    change ‖Ld (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ≤ ‖Ld‖
    exact ContinuousMap.norm_coe_le_norm Ld (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  exact MemLp.of_bound hLdsm Cld hLdBound

private theorem source_orderedLift_parent_adjoint_contraction
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (h : PParabolic.FunctionSpaces.ValueLp D) : ‖PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD h‖ ≤ ‖h‖ := by
  have hpoint : ∀ v : PParabolic.MixedGraph p hD,
      ‖inner ℝ h (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)‖ ≤ ‖h‖ * ‖v‖ := by
    intro v
    calc
      ‖inner ℝ h (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)‖ ≤
          ‖h‖ * ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v‖ := norm_inner_le_norm _ _
      _ ≤ ‖h‖ * ‖v‖ := by
        rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm]
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)
  exact @ContinuousLinearMap.opNorm_le_bound ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    (inferInstance : SeminormedAddCommGroup ℝ)
    (inferInstance : NontriviallyNormedField ℝ)
    (inferInstance : NontriviallyNormedField ℝ)
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    (inferInstance : NormedSpace ℝ ℝ)
    (RingHom.id ℝ) (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD h) ‖h‖ (norm_nonneg h) hpoint

private theorem source_orderedLift_parent_lift_dual_memLp
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (hD : IsOpen D) (Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let A : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
  have hLdsm : AEStronglyMeasurable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => Ld.interior t)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := Ld.continuous_interior.aestronglyMeasurable
  have hsm : AEStronglyMeasurable
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => A (Ld.interior t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    A.continuous.comp_aestronglyMeasurable hLdsm
  have hbound : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a b ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ‖A (Ld.interior t)‖ ≤ ‖Ld‖ := by
    filter_upwards with t
    calc
      ‖A (Ld.interior t)‖ ≤ ‖Ld.interior t‖ := by
        simpa only [A] using source_orderedLift_parent_adjoint_contraction p hD
          (Ld.interior t)
      _ ≤ ‖Ld‖ := ContinuousMap.norm_coe_le_norm Ld (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  exact MemLp.of_bound hsm ‖Ld‖ hbound

private theorem source_orderedLift_parent_lift_inner_increment
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (p : PParabolic.Exponent) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (L Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (G : PParabolic.Space n × ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G)
    (hGnear : ∀ z ∈ closure D ×ˢ Icc a b, G =ᶠ[𝓝 z] F.toFun)
    (hL : ∀ r : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L r : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        (fun x => F.toFun (x,r.val)))
    (hLd : ∀ r : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (Ld r : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        (fun x => (fderiv ℝ F.toFun (x,r.val)) ((0 : PParabolic.Space n),(1 : ℝ)))) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        inner ℝ (L t - L s) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
          ∫ τ, inner ℝ (Ld.interior τ) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  intro s t hst
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.orderedLift_timeDerivative_dual_increment
    hD hDb p F L Ld G hG hGc hGnear hL hLd s t hst

private theorem source_orderedLift_parent_inner_dual_increment
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (hD : IsOpen D)
    (hAdj : ∀ (q : PParabolic.FunctionSpaces.ValueLp D) (v : PParabolic.MixedGraph p hD),
      PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD q v = inner ℝ q (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v))
    (L Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        inner ℝ (L t - L s) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
          ∫ τ, inner ℝ (Ld.interior τ) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L s)) v =
          ∫ τ, PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior τ) v
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  intro s t hst v
  calc
    (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L s)) v =
        PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L t - L s) v := by
          exact congrArg (fun d : StrongDual ℝ (PParabolic.MixedGraph p hD) => d v)
            ((PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD).map_sub (L t) (L s)).symm
    _ =
        inner ℝ (L t - L s) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) := by
          exact (hAdj (L t - L s) v)
    _ = ∫ τ, inner ℝ (Ld.interior τ) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := hinc s t hst v
    _ = ∫ τ, PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior τ) v
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
        apply integral_congr_ae
        filter_upwards with τ
        exact (hAdj (Ld.interior τ) v).symm

private theorem source_orderedLift_parent_lift_scalar_increment
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (p : PParabolic.Exponent) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (L Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (G : PParabolic.Space n × ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G)
    (hGnear : ∀ z ∈ closure D ×ˢ Icc a b, G =ᶠ[𝓝 z] F.toFun)
    (hL : ∀ r : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L r : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        (fun x => F.toFun (x,r.val)))
    (hLd : ∀ r : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (Ld r : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        (fun x => (fderiv ℝ F.toFun (x,r.val)) ((0 : PParabolic.Space n),(1 : ℝ)))) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L s)) v =
          ∫ τ, PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior τ) v
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hAdj : ∀ (q : PParabolic.FunctionSpaces.ValueLp D) (v : PParabolic.MixedGraph p hD),
      PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD q v = inner ℝ q (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) := by
    intro q v
    rfl
  have hinc := source_orderedLift_parent_lift_inner_increment
    hD hDb p F L Ld G hG hGc hGnear hL hLd
  exact source_orderedLift_parent_inner_dual_increment p hD hAdj L Ld hinc

private theorem source_orderedLift_parent_dual_eval_continuous
    {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent) (hD : IsOpen D)
    (v : PParabolic.MixedGraph p hD) :
    Continuous (fun d : StrongDual ℝ (PParabolic.MixedGraph p hD) => d v) := by
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let ev : StrongDual ℝ (PParabolic.MixedGraph p hD) →L[ℝ] ℝ :=
    @ContinuousLinearMap.apply ℝ (PParabolic.MixedGraph p hD) ℝ
      (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
      (inferInstance : SeminormedAddCommGroup ℝ)
      (inferInstance : NontriviallyNormedField ℝ)
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
      (inferInstance : NormedSpace ℝ ℝ) v
  change Continuous (fun d => ev d)
  exact ev.continuous

private theorem source_orderedLift_parent_dual_eval_integrable
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (hD : IsOpen D)
    (f : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (v : PParabolic.MixedGraph p hD) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => f t v)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  have hsm : AEStronglyMeasurable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => f t v)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    (source_orderedLift_parent_dual_eval_continuous p hD v).comp_aestronglyMeasurable hf.1
  have hmem : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => f t v) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    apply (hf.norm.const_mul (‖v‖₊ : ℝ)).of_le hsm
    filter_upwards with t
    calc
      ‖f t v‖ ≤ ‖f t‖ * ‖v‖ := by
        exact @ContinuousLinearMap.le_opNorm ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
          (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
          (inferInstance : SeminormedAddCommGroup ℝ)
          (inferInstance : NontriviallyNormedField ℝ)
          (inferInstance : NontriviallyNormedField ℝ)
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
          (inferInstance : NormedSpace ℝ ℝ) (RingHom.id ℝ)
          (inferInstance : RingHomIsometric (RingHom.id ℝ)) (f t) v
      _ = (‖v‖₊ : ℝ) * ‖f t‖ := by rw [coe_nnnorm]; ring
      _ = ‖(‖v‖₊ : ℝ) * ‖f t‖‖ := by
        symm
        exact Real.norm_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))
  exact hmem.integrable p.dual.q_one_lt.le

private theorem source_orderedLift_parent_dual_eval_slice_integrable
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (hD : IsOpen D)
    (f : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (v : PParabolic.MixedGraph p hD) :
    Integrable (fun τ : PParabolic.FunctionSpaces.Evolution.Time a b => f τ v)
      (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
  exact (source_orderedLift_parent_dual_eval_integrable p hD f hf v).mono_measure
    Measure.restrict_le_self

private theorem source_orderedLift_parent_sum_adjoint_at
    {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent) (hD : IsOpen D)
    (x₀ x₁ y₀ y₁ : PParabolic.FunctionSpaces.ValueLp D) (v : PParabolic.MixedGraph p hD) :
    let A : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] StrongDual ℝ (PParabolic.MixedGraph p hD) :=
      PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
    (A (x₁+y₁) - A (x₀+y₀)) v =
        (A x₁ - A x₀) v + (A y₁ - A y₀) v := by
  let A : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
  have h₁ := A.map_add x₁ y₁
  have h₀ := A.map_add x₀ y₀
  have h₁v := congrArg (fun d : StrongDual ℝ (PParabolic.MixedGraph p hD) => d v) h₁
  have h₀v := congrArg (fun d : StrongDual ℝ (PParabolic.MixedGraph p hD) => d v) h₀
  change A (x₁+y₁) v - A (x₀+y₀) v = _
  calc
    A (x₁+y₁) v - A (x₀+y₀) v =
        (A x₁ v + A y₁ v) - (A x₀ v + A y₀ v) :=
          congrArg₂ (fun q r : ℝ => q - r) h₁v h₀v
    _ = (A x₁ v - A x₀ v) + (A y₁ v - A y₀ v) := by ring

private theorem source_orderedLift_parent_sum_increment_at
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (hD : IsOpen D)
    (f fLift : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hfLift : MemLp fLift p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (U L : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hUinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s)) v =
          ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (hLinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L s)) v =
          ∫ τ, fLift τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (hst : s.val ≤ t.val)
    (v : PParabolic.MixedGraph p hD) :
    (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) s)) v =
      ∫ τ, (f τ + fLift τ) v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hfdual := hUinc s t hst v
  have hLdual := hLinc s t hst v
  have hGint := source_orderedLift_parent_dual_eval_slice_integrable p hD fLift hfLift s t v
  have hfint := source_orderedLift_parent_dual_eval_slice_integrable p hD f hf s t v
  calc
    (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) t) -
        PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) s)) v =
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s)) v +
          (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L s)) v := by
            change (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t + L t) -
              PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s + L s)) v = _
            exact source_orderedLift_parent_sum_adjoint_at p hD
              (U s) (U t) (L s) (L t) v
    _ = (∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) +
          ∫ τ, fLift τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t :=
        congrArg₂ (fun x y : ℝ => x + y) hfdual hLdual
    _ = ∫ τ, (f τ + fLift τ) v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
          rw [← integral_add hfint hGint]
          rfl

private theorem source_orderedLift_parent_sum_aestronglyMeasurable
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent) {hD : IsOpen D}
    (f fLift : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf : AEStronglyMeasurable f (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hfLift : AEStronglyMeasurable fLift (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    AEStronglyMeasurable (f + fLift) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
  AEStronglyMeasurable.add hf hfLift

private theorem source_orderedLift_parent_sum_memLp
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (q : ℝ≥0∞) (hD : IsOpen D)
    (f fLift : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hfLift : MemLp fLift q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    MemLp (f + fLift) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
  @MeasureTheory.MemLp.add (PParabolic.FunctionSpaces.Evolution.Time a b)
    (StrongDual ℝ (PParabolic.MixedGraph p hD))
    (inferInstance : MeasurableSpace (PParabolic.FunctionSpaces.Evolution.Time a b))
    (inferInstance : TopologicalSpace (StrongDual ℝ (PParabolic.MixedGraph p hD)))
    (inferInstance : ESeminormedAddMonoid (StrongDual ℝ (PParabolic.MixedGraph p hD)))
    q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) f fLift
    (inferInstance : ContinuousAdd (StrongDual ℝ (PParabolic.MixedGraph p hD))) hf hfLift

private theorem source_orderedLift_parent_sum_increment
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (hD : IsOpen D)
    (f : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (fLift : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hfLift : MemLp fLift p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (U L : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hUinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s)) v =
          ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (hLinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L s)) v =
          ∫ τ, fLift τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :
    MemLp (f + fLift) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
        ∀ v : PParabolic.MixedGraph p hD,
          (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) t) -
            PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) s)) v =
            ∫ τ, (f τ + fLift τ) v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  refine ⟨source_orderedLift_parent_sum_memLp p p.dual.q hD f fLift hf hfLift, ?_⟩
  intro s t hst v
  exact source_orderedLift_parent_sum_increment_at
    p hD f fLift hf hfLift U L hUinc hLinc s t hst v

private theorem source_orderedLift_parent_graph_increment
    {n : ℕ} {D : Set (PParabolic.Space n)} (hn : 1 ≤ n)
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H))
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+H) => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)] U.interior)
    (f : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)))
    (hweak : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a (a+H) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), f t v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H))) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s)) v =
          ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hA3 := PParabolic.FunctionSpaces.Internal.Resolutivity.Dirichlet.sourceA3_bounded_open_parent hn p D hD hDb
    (lt_add_of_pos_right a hH) (u := u) (f := f) hu hf hweak
  obtain ⟨W, hW, _hWunique⟩ := hA3
  have hWU : W = U := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_orderedLift_hpath_ext_of_ae hH W U
    (hW.1.symm.trans hUrep)
  have hfSlice (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H)) (hst : s.val ≤ t.val) :
      Integrable f (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
    rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
    exact (hf.integrable p.dual.q_one_lt.le).mono_measure Measure.restrict_le_self
  intro s t hst v
  have hvector := hW.2.1 s t hst
  rw [hWU] at hvector
  have hEval := congrArg (fun d : StrongDual ℝ (PParabolic.MixedGraph p hD) => d v) hvector
  exact hEval.trans
    (source_orderedLift_parent_integral_apply (p := p) (hD := hD)
       f
      (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) (hfSlice s t hst) v)

private theorem source_orderedLift_parent_graph_increment_shifted
    {n : ℕ} {D : Set (PParabolic.Space n)} (hn : 1 ≤ n)
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H))
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+H) => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)] U.interior)
    (f0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf0 : MemLp f0 p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H))
    (hweak : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a (a+H) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
        f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H))) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s)) v =
          ∫ τ, f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a τ) v
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let f : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)
  have hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := by
    exact PParabolic.Equation.Internal.Reception.TimeTranslation.memLp_unshiftTime a hf0
  have hweak' : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a (a+H) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), f t v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := by
    intro v φ hφ hc hs
    simpa only [f] using hweak v φ hφ hc hs
  simpa only [f] using
    (source_orderedLift_parent_graph_increment hn hD hDb hH p
      u hu U hUrep f hf hweak')

private theorem source_orderedLift_parent_energy_from_increment
    {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent)
    (hD : IsOpen D) {a H : ℝ} (hH : 0 < H)
    (U L : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H))
    (zplus : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD)
    (hzplusMem : MemLp zplus p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)))
    (hzshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (zplus t) =
        Lp.posPart (U.interior t + L.interior t))
    (g : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hg : MemLp g p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)))
    (hZinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) t) -
          PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) s)) v =
          ∫ τ, g τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), s.val ≤ t.val →
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U+L) t) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U+L) s) 0 =
          ∫ τ, g τ (zplus τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t :=
  sourceOrderedLift_endpoint_identity_interval hH hD p (U+L) hg hZinc hzplusMem hzshared

private theorem source_orderedLift_parent_full_endpoint
    {n : ℕ} {D : Set (PParabolic.Space n)} (hn : 1 ≤ n)
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a+H))
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)))
    (U L Ld : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H))
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+H) => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)] U.interior)
    (f0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf0 : MemLp f0 p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H))
    (hweak : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a (a+H) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
        f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)))
    (G : PParabolic.Space n × ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G)
    (hGnear : ∀ z ∈ closure D ×ˢ Icc a (a+H), G =ᶠ[𝓝 z] F.toFun)
    (hL : ∀ r : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
      (L r : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        (fun x => F.toFun (x,r.val)))
    (hLd : ∀ r : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
      (Ld r : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        (fun x => (fderiv ℝ F.toFun (x,r.val)) ((0 : PParabolic.Space n),(1 : ℝ))))
    (zplus : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD)
    (hzplusMem : MemLp zplus p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)))
    (hzshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (zplus t) =
        Lp.posPart (U.interior t + L.interior t)) :
    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s)) v =
          ∫ τ, f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a τ) v
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L s)) v =
          ∫ τ, PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior τ) v
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+H) =>
      f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) +
        PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) ∧
    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) t) -
          PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) s)) v =
          ∫ τ, (f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a τ) +
            PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior τ)) v
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), s.val ≤ t.val →
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U+L) t) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U+L) s) 0 =
          ∫ τ, (f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a τ) +
            PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior τ)) (zplus τ)
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  have hUinc := source_orderedLift_parent_graph_increment_shifted
    hn hD hDb hH p u hu U hUrep f0 hf0 hweak
  let f : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)
  have hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := by
    exact PParabolic.Equation.Internal.Reception.TimeTranslation.memLp_unshiftTime a hf0
  have hfLift := source_orderedLift_parent_lift_dual_memLp p hD Ld
  have hLinc := source_orderedLift_parent_lift_scalar_increment
    hD hDb p F L Ld G hG hGc hGnear hL hLd
  let fLift : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t)
  have htotal := source_orderedLift_parent_sum_increment
    p hD f hf fLift hfLift U L hUinc hLinc
  let g : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => f t + fLift t
  have hfun : (f + fLift) = g := by
    funext t
    rfl
  have hg : MemLp g p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := hfun ▸ htotal.1
  have hZinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) t) -
          PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) s)) v =
          ∫ τ, g τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    simpa only [g, fLift] using htotal.2
  have hend := source_orderedLift_parent_energy_from_increment p hD hH
    U L zplus hzplusMem hzshared g hg hZinc
  exact ⟨hUinc, hLinc, htotal.1, by simpa only [f, fLift, g] using hZinc,
    by simpa only [f, fLift, g] using hend⟩

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_orderedLift_DD22_parent_export
    {n : ℕ} {D : Set (PParabolic.Space n)} (hn : 1 ≤ n)
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a+H))
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H))
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+H) => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)] U.interior)
    (f0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf0 : MemLp f0 p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H))
    (hweak : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a (a+H) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
        f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)))
    (hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
      ∀ x ∈ frontier D, F.toFun (x,t.val) ≤ 0) :
    ∃ L Ld : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H),
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
        (L t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
          (fun x => F.toFun (x,t.val))) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
        (Ld t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
          (fun x => (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ)))) ∧
      ∃ zplus : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD,
        MemLp zplus p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) ∧
        AEStronglyMeasurable zplus (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (zplus t)) =
            Lp.posPart (U.interior t + L.interior t)) ∧
        (∃ ℓ : ℝ → PParabolic.Sobolev p hD, Continuous ℓ ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
            ((ℓ t.val).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (fun x => F.toFun (x,t.val))) ∧
          ∃ C : ℝ, C = 1 ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
              ‖PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (zplus t)‖ +
                ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (zplus t)‖ ≤
                  C * (‖u t‖ + ‖ℓ t.val‖ + ‖L.interior t‖)) ∧
        (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), s.val ≤ t.val →
          ∀ v : PParabolic.MixedGraph p hD,
            (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s)) v =
              ∫ τ, f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a τ) v
                ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
        (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), s.val ≤ t.val →
          ∀ v : PParabolic.MixedGraph p hD,
            (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (L s)) v =
              ∫ τ, PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior τ) v
                ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
        MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+H) =>
          f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) +
            PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t)) p.dual.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) ∧
        (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), s.val ≤ t.val →
          ∀ v : PParabolic.MixedGraph p hD,
            (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) t) -
              PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) s)) v =
              ∫ τ, (f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a τ) +
                PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior τ)) v
                ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
        let shiftC : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H → PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H) :=
          PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a
        let shiftT : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.FunctionSpaces.Evolution.Time a (a+H) :=
          PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
        let Z0 : PParabolic.FunctionSpaces.Evolution.HPath D 0 H :=
          ⟨fun t => (U+L) (shiftC t),
            (U+L).continuous.comp
              ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
        let g0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
          fun t => f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a (shiftT t)) +
            PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior (shiftT t))
        let w0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.MixedGraph p hD := fun t => zplus (shiftT t)
        let gOriginal : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
          fun t => f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) +
            PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t)
        let wOriginal : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD := zplus
        let hNormalizedParts : Prop :=
          let J : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
          let hInc : Prop :=
            ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H, s.val ≤ t.val →
              PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J (Z0 t) -
                PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J (Z0 s) =
                  ∫ τ, g0 τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t
          let hQmem : Prop :=
            ∀ {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ),
              MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (H-δ) =>
                PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient J Z0 hδ hh hsmall t) p.dual.q
                (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (H-δ))
          let hQuot : Prop :=
            ∀ {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ),
              ∀ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (H-δ), ∀ v : PParabolic.MixedGraph p hD,
                PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4PathDifferenceQuotient hD Z0 hδ hh hsmall t v =
                  h⁻¹ * ∫ τ, g0 τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
                    (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))
                    (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)
          let hBounds : Prop :=
            ∀ {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ),
              ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (H-δ)
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (H-δ),
                PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4PathDifferenceQuotient hD Z0 hδ hh hsmall t
                    (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w0 t) ≤
                  (PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                      (Z0 (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
                    PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                      (Z0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h ∧
                (PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                    (Z0 (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
                  PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                    (Z0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h ≤
                  PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4PathDifferenceQuotient hD Z0 hδ hh hsmall t
                    (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w0 t)
          let hIntegrated : Prop :=
            ∀ (φ : ℝ → ℝ) (_hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
              (_hc : HasCompactSupport φ) (_hs : tsupport φ ⊆ Ioo 0 H)
              (_hφpos : ∀ x, 0 ≤ φ x),
              ∃ (δ : ℝ) (hδ : 0 < δ), δ ≤ H-δ ∧
                tsupport φ ⊆ Ioo (0+δ) (H-δ) ∧
                ∀ (h : ℝ) (hh : 0 < h) (hsmall : h < δ),
                  (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (H-δ), φ t.val *
                    (h⁻¹ * ∫ τ, g0 τ (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w0 t)
                      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
                        (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))
                        (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t))
                    ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (H-δ)) ≤
                  (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (H-δ), φ t.val *
                    ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                        (Z0 (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
                      PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                        (Z0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h)
                    ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (H-δ)) ∧
                  (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (H-δ), φ t.val *
                    ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                        (Z0 (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
                      PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                        (Z0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h)
                    ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (H-δ)) ≤
                  (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (H-δ), φ t.val *
                    (h⁻¹ * ∫ τ, g0 τ (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w0 t)
                      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
                        (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))
                        (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t))
                    ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (H-δ))
          let hTranslations : Prop :=
            ∀ {δ : ℝ} (hδ : 0 < δ) {ι : Type*} {l : Filter ι} {h : ι → ℝ}
              (hh : ∀ i, 0 < h i) (hsmall : ∀ i, h i < δ)
              (_ht : Tendsto h l (𝓝 0)) {φ : ℝ → ℝ} (_hφ : Continuous φ),
              Tendsto (fun i => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (H-δ),
                φ t.val * PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient J Z0 hδ (hh i) (hsmall i) t
                  (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w0 t)
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (H-δ)) l
                (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (H-δ), φ t.val *
                  PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ g0 t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w0 t)
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (H-δ))) ∧
              Tendsto (fun i => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (H-δ),
                φ t.val * PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient J Z0 hδ (hh i) (hsmall i) t
                  (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hh i) (hsmall i) w0 t)
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (H-δ)) l
                (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (H-δ), φ t.val *
                  PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ g0 t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w0 t)
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (H-δ))) ∧
              Tendsto (fun i => eLpNorm
                (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (H-δ) =>
                  PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient J Z0 hδ (hh i) (hsmall i) t -
                    PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ g0 t)
                p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (H-δ))) l (𝓝 0)
          let hMiddle : Prop :=
            ∀ {φ : ℝ → ℝ} (_hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
              (_hc : HasCompactSupport φ) (_hs : tsupport φ ⊆ Ioo 0 H)
              {δ : ℝ} (hδ : 0 < δ)
              (_hsδ : tsupport φ ⊆ Ioo (0+δ) (H-δ))
              {ι : Type*} {l : Filter ι} {h : ι → ℝ}
              (hh : ∀ i, 0 < h i) (hsmall : ∀ i, h i < δ)
              (_ht : Tendsto h l (𝓝 0)),
              Tendsto (fun i => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (H-δ), φ t.val *
                ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                    (Z0 (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hh i) (hsmall i) t)) 0 -
                  PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                    (Z0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h i)
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (H-δ)) l
                (𝓝 (-(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 H, deriv φ t.val *
                  PParabolic.Analysis.Internal.Analysis.positivePartEnergy (Z0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H)))
          hInc ∧ hQmem ∧ hQuot ∧ hBounds ∧ hIntegrated ∧ hTranslations ∧ hMiddle
        let hEnergyParts : Prop :=
          Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 H => g0 t (w0 t))
            (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) ∧
          Continuous (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H =>
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy (Z0 t) 0) ∧
          (∀ {φ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo 0 H →
            (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 H,
              PParabolic.Analysis.Internal.Analysis.positivePartEnergy (Z0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 *
                deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) =
              -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 H, g0 t (w0 t) * φ t.val
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H))
        let hNormTranslations : Prop :=
          ∀ {δ : ℝ} (hδ : 0 < δ) {ι : Type*} {l : Filter ι}
            {h : ι → ℝ} (hh : ∀ i, 0 < h i) (hsmall : ∀ i, h i < δ)
            (_ht : Tendsto h l (𝓝 0)),
            Tendsto (fun i => eLpNorm
              (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (H-δ) =>
                PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hh i) (hsmall i) g0 t -
                  PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ g0 t)
              p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (H-δ))) l (𝓝 0) ∧
            Tendsto (fun i => eLpNorm
              (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (H-δ) =>
                PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hh i) (hsmall i) w0 t -
                  PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w0 t)
              p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (H-δ))) l (𝓝 0)
        let hGlobalTranslations : Prop :=
          (MemLp (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend gOriginal) p.dual.q volume ∧
            (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
              PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend gOriginal t.val = gOriginal t) ∧
            (∀ t : ℝ, t ∉ Ioo a (a+H) →
              PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend gOriginal t = 0) ∧
            Tendsto (fun s : ℝ => eLpNorm
              (fun t : ℝ => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend gOriginal (t+s) -
                PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend gOriginal t) p.dual.q volume)
              (𝓝 0) (𝓝 0)) ∧
          (MemLp (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend wOriginal) p.q volume ∧
            (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
              PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend wOriginal t.val = wOriginal t) ∧
            (∀ t : ℝ, t ∉ Ioo a (a+H) →
              PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend wOriginal t = 0) ∧
            Tendsto (fun s : ℝ => eLpNorm
              (fun t : ℝ => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend wOriginal (t+s) -
                PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend wOriginal t) p.q volume)
              (𝓝 0) (𝓝 0))
        let hContraction : Prop :=
          (∀ a b : ℝ, |max a 0 - max b 0| ≤ |a-b|) ∧
          (∀ a b : PParabolic.FunctionSpaces.ValueLp D, ‖Lp.posPart a - Lp.posPart b‖ ≤ ‖a-b‖)
        let hVBound : Prop :=
          ∃ ℓ : ℝ → PParabolic.Sobolev p hD, Continuous ℓ ∧
            (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
              ((ℓ t.val).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
                (fun x => F.toFun (x,t.val))) ∧
            ∃ C : ℝ, C = 1 ∧
              ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
                ‖PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (zplus t)‖ +
                  ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (zplus t)‖ ≤
                    C * (‖u t‖ + ‖ℓ t.val‖ + ‖L.interior t‖)
        let hMeasurability : Prop :=
          (Continuous (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (p := p) (ho := hD)) ∧
            Continuous (MeasureTheory.Lp.posPart : PParabolic.FunctionSpaces.ValueLp D → PParabolic.FunctionSpaces.ValueLp D)) ∧
          MemLp zplus p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) ∧
          AEStronglyMeasurable zplus (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
            PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (zplus t) = Lp.posPart (U.interior t + L.interior t)) ∧
          hVBound ∧ hContraction
        hNormalizedParts ∧ hEnergyParts ∧ hNormTranslations ∧ hGlobalTranslations ∧
        hContraction ∧ hMeasurability ∧
        (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), s.val ≤ t.val →
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U+L) t) 0 -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U+L) s) 0 =
              ∫ τ, (f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a τ) +
                PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior τ)) (zplus τ)
                ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  classical
  let liftData := Wiener.Resolutivity.Dirichlet.source_orderedLift_parent_lift_paths (D := D) (a := a) (b := a+H) hD hDb F
  let L : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H) := liftData.choose
  have liftData₁ := liftData.choose_spec
  let Ld : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H) := liftData₁.choose
  have liftData₂ := liftData₁.choose_spec
  let G : PParabolic.Space n × ℝ → ℝ := liftData₂.choose
  have liftProps := liftData₂.choose_spec
  have hL := liftProps.1
  have hLd := liftProps.2.1
  have hG := liftProps.2.2.1
  have hGc := liftProps.2.2.2.1
  have hGnear := liftProps.2.2.2.2
  let positiveData := Wiener.Resolutivity.Dirichlet.source_orderedLift_parent_positive_graph
    (D := D) (a := a) (H := H) hn hD hDb hH p F u hu U hUrep hboundary L hL
  let zplus : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD := positiveData.choose
  have positiveProps := positiveData.choose_spec
  have hzplusMem := positiveProps.1
  have hzplusSm := positiveProps.2.1
  have hzshared := positiveProps.2.2.1
  have hpositiveBound := positiveProps.2.2.2
  have hend := Wiener.Resolutivity.Dirichlet.source_orderedLift_parent_full_endpoint hn hD hDb hH p F
    u hu U L Ld hUrep f0 hf0 hweak G hG hGc hGnear hL hLd
    zplus hzplusMem hzshared
  have hUinc := hend.1
  have hLinc := hend.2.1
  have hg := hend.2.2.1
  have hZinc := hend.2.2.2.1
  have hEndpoint := hend.2.2.2.2
  let shiftC : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H → PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H) :=
    PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a
  let shiftT : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.FunctionSpaces.Evolution.Time a (a+H) :=
    PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
  let Z0 : PParabolic.FunctionSpaces.Evolution.HPath D 0 H :=
    ⟨fun t => (U+L) (shiftC t),
      (U+L).continuous.comp
        ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
  let gPhys : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) +
      PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t)
  let g0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => gPhys (shiftT t)
  let w0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.MixedGraph p hD := fun t => zplus (shiftT t)
  have hg0 : MemLp g0 p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) := by
    change MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 H => gPhys (shiftT t))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H)
    exact Wiener.Resolutivity.Dirichlet.source_shiftTime_memLp (X := StrongDual ℝ (PParabolic.MixedGraph p hD))
      (a := a) (H := H) (q := p.dual.q) (f := gPhys) (by
        change MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+H) =>
          f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) +
            PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t)) p.dual.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H))
        exact hg)
  have hw0 : MemLp w0 p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) := by
    change MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 H => zplus (shiftT t))
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H)
    exact Wiener.Resolutivity.Dirichlet.source_shiftTime_memLp (X := PParabolic.MixedGraph p hD)
      (a := a) (H := H) (q := p.q) (f := zplus) hzplusMem
  let mp : MeasurePreserving shiftT (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) :=
    ⟨(PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable,
      PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime a⟩
  have hshared0 : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w0 t) =
        Lp.posPart (Z0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    filter_upwards [mp.quasiMeasurePreserving.ae hzshared] with t ht
    have htime : shiftC (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) =
        PParabolic.FunctionSpaces.Evolution.Time.toClosed (shiftT t) := by
      apply Subtype.ext
      change a + t.val = a + t.val
      rfl
    change PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (zplus (shiftT t)) =
      Lp.posPart ((U+L) (shiftC (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    exact ht.trans (congrArg Lp.posPart
      (congrArg (fun r => (U+L) r) htime).symm)
  have hinc0Source : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Z0 t) -
          PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Z0 s)) v =
          ∫ τ, g0 τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    intro s t hst v
    have hst' : (shiftC s).val ≤ (shiftC t).val := by
      change a + s.val ≤ a + t.val
      exact add_le_add_right hst a
    have hphys := hZinc (shiftC s) (shiftC t) hst' v
    have hslice := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_orderedLift_shiftSliceIntegral
      (g := fun τ => gPhys τ v) s t hst
    calc
      (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Z0 t) -
        PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Z0 s)) v =
          (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) (shiftC t)) -
            PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) (shiftC s))) v := by simp [Z0]
      _ = ∫ τ, gPhys τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (shiftC s) (shiftC t) := hphys
      _ = ∫ τ, g0 τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
        simpa only [shiftC, g0, gPhys, shiftT] using hslice
  have hNormalizedParts := PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceOrderedLift_timechain_test_parts_zero
    hD hH Z0 hg0 hinc0Source (w := w0) hw0 hshared0
  have hEnergyParts := PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceOrderedLift_timechain_energy_distribution_parts_zero
    hD hH Z0 hg0 hinc0Source (w := w0) hw0 hshared0
  have hContraction := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_orderedLift_positivePart_contraction (D := D)
  have hMeasurabilityExport := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_orderedLift_positivePart_measurability_export
    hD hDb (by linarith) p F u hu hboundary
  have hMapContinuity :
      Continuous (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (p := p) (ho := hD)) ∧
      Continuous (MeasureTheory.Lp.posPart : PParabolic.FunctionSpaces.ValueLp D → PParabolic.FunctionSpaces.ValueLp D) :=
    ⟨hMeasurabilityExport.1, hMeasurabilityExport.2.1⟩
  have hMeasurability :
      (Continuous (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (p := p) (ho := hD)) ∧
        Continuous (MeasureTheory.Lp.posPart : PParabolic.FunctionSpaces.ValueLp D → PParabolic.FunctionSpaces.ValueLp D)) ∧
      MemLp zplus p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) ∧
      AEStronglyMeasurable zplus (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (zplus t) = Lp.posPart (U.interior t + L.interior t)) ∧
      (∃ ℓ : ℝ → PParabolic.Sobolev p hD, Continuous ℓ ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
          ((ℓ t.val).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => F.toFun (x,t.val))) ∧
        ∃ C : ℝ, C = 1 ∧
          ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
            ‖PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (zplus t)‖ +
              ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (zplus t)‖ ≤
                C * (‖u t‖ + ‖ℓ t.val‖ + ‖L.interior t‖)) ∧
      ((∀ a b : ℝ, |max a 0 - max b 0| ≤ |a-b|) ∧
        (∀ a b : PParabolic.FunctionSpaces.ValueLp D, ‖Lp.posPart a - Lp.posPart b‖ ≤ ‖a-b‖)) :=
    ⟨hMapContinuity, hzplusMem, hzplusSm, hzshared, hpositiveBound, hContraction⟩
  exact ⟨L, Ld, hL, hLd, zplus, hzplusMem, hzplusSm, hzshared, hpositiveBound,
    hUinc, hLinc, hg, hZinc, hNormalizedParts, hEnergyParts,
    (by
      intro δ hδ ι l h hh hsmall ht
      exact ⟨PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_shiftedInnerTimeProfile_sub
          p.dual hδ hg0 hh hsmall ht,
        PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_shiftedInnerTimeProfile_sub
          p hδ hw0 hh hsmall ht⟩),
    (by
      exact ⟨PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceOrderedLift_zeroExtend_translation_parts_zero
          p.dual (by linarith) gPhys hg,
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceOrderedLift_zeroExtend_translation_parts_zero
          p (by linarith) zplus hzplusMem⟩),
    hContraction, hMeasurability, hEndpoint⟩

end Wiener.Resolutivity.Dirichlet
end
