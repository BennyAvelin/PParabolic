/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyObjects
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedLp
import PParabolic.Equation.Operator.FluxLpContinuity
import PParabolic.Equation.Operator.Flux.Singular
import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedDualProfileSource
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import PParabolic.Existence.CauchyDirichlet.GraphSpacePoincareAndShiftedFlux
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Lift
import PParabolic.Equation.ExplicitSolutions.TimeKink
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Dirichlet

/-- The original smooth lift has a continuous, uniformly bounded Lp spatial
gradient profile on the closed source interval. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_smooth_lift_gradient_profile {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D),
      Continuous g ∧ (∀ t, (g t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x t)) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖g t‖ ≤ C := by
  obtain ⟨G, hG, hcG, hEq⟩ := PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  obtain ⟨L, hLc, _hLv, hLg⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_continuous_sobolev_profile_of_compact_smooth p hD hDb G hG hcG
  let g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    fun t => (L t.val).val.snd
  have hgc : Continuous g :=
    (WithLp.continuous_snd p.q _ _).comp (continuous_subtype_val.comp (hLc.comp continuous_subtype_val))
  let gc : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) := ⟨g,hgc⟩
  refine ⟨g, hgc, ?_, ‖gc‖, norm_nonneg _, fun t => ContinuousMap.norm_coe_le_norm gc t⟩
  intro t
  filter_upwards [hLg t.val, ae_restrict_mem hD.measurableSet] with x hx hxD
  have hder := PParabolic.Existence.Internal.Replacement.lifting_derivatives_of_local_extension F G hG hEq ⟨x,hxD⟩ t
  change (L t.val).val.snd x = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x t
  rw [hx]
  exact hder.1.symm

private theorem source_lift_time_path {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (Ld t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ)) := by
  obtain ⟨_L,Ld,_G,_hL,hLd,_hG,_hc,_hn⟩ :=
    @PParabolic.Existence.Internal.Resolutivity.Dirichlet.orderedLift_hpath_and_timeDerivative n D a b hD hDb F
  exact ⟨Ld,hLd⟩

section LiftForce
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftDataLocalInstance1 : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftDataLocalInstance2 : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftDataLocalInstance3 : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftDataLocalInstance4 : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ)
    inferInstance ℝ inferInstance inferInstance inferInstance

/-- The original time derivative of the smooth lift defines a continuous,
conjugate-integrable graph-dual profile with its literal forcing action. -/
private theorem source_lift_dual_of_path (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hLd : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (Ld t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ))) :
    ∃ e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD),
      MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∀ v : PParabolic.MixedGraph p hD,
        e t v = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t v := by
  let Eclosed : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld t)
  have hclosed : Continuous Eclosed := (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD).continuous.comp Ld.continuous
  let C := (isCompact_univ.bddAbove_image hclosed.norm.continuousOn).choose
  have hC := (isCompact_univ.bddAbove_image hclosed.norm.continuousOn).choose_spec
  let e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => Eclosed (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have he : MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    let _ : SecondCountableTopologyEither (PParabolic.FunctionSpaces.Evolution.Time a b)
        (StrongDual ℝ (PParabolic.MixedGraph p hD)) := ⟨Or.inl inferInstance⟩
    have hcont : Continuous e := hclosed.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed a b)
    apply MemLp.of_bound hcont.aestronglyMeasurable (max C 0)
    filter_upwards [] with t
    exact (hC (Set.mem_image_of_mem _ (Set.mem_univ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))).trans (le_max_left _ _)
  refine ⟨e,he,?_⟩
  intro t v
  have hAdj := (PParabolic.FunctionSpaces.Internal.source_function_space_A2 p hD hDb).2.2.2.2
  change PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) v = _
  rw [hAdj, L2.inner_def]
  unfold PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing
  apply integral_congr_ae
  filter_upwards [hLd (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx
  simp only [RCLike.inner_apply, conj_trivial]
  change (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x) * Ld.interior t x = _
  change Ld.interior t x = _ at hx
  rw [hx]
  simp only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative]
  ring
end LiftForce

/-- The source time derivative supplies the same conjugate-integrable graph dual. -/
private theorem source_smooth_lift_time_dual {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD),
      MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∀ v : PParabolic.MixedGraph p hD,
        e t v = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t v := by
  let Ld := Classical.choose (@source_lift_time_path n D a b hD hDb F)
  have hLd := Classical.choose_spec (@source_lift_time_path n D a b hD hDb F)
  exact source_lift_dual_of_path p hD hDb F Ld hLd

/-- The source forcing functional before time averaging: minus the actual
lift time derivative and minus the p-flux of its spatial gradient. -/
@[expose] noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (e : StrongDual ℝ (PParabolic.MixedGraph p hD)) :
    StrongDual ℝ (PParabolic.MixedGraph p hD) :=
  -e - (PParabolic.Existence.Internal.Replacement.fluxPairing p g).comp
    ((WithLp.sndL p.q ℝ _ _).comp ((PParabolic.FunctionSpaces.zeroTraceGraph p hD).subtypeL.comp
      ((WithLp.fstL 1 ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hD) (PParabolic.FunctionSpaces.ValueLp D)).comp
        (PParabolic.MixedGraph p hD).subtypeL)))

/-- Its action is exactly the source forcing integral for the same gradient
and time derivative representatives. -/
private theorem sourceLiftForcing_apply {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (e : StrongDual ℝ (PParabolic.MixedGraph p hD))
    (v : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD g e v = -e v -
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (g x)) (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  change -e v - PParabolic.Existence.Internal.Replacement.fluxPairing p g v.val.fst.val.snd = _
  rw [PParabolic.Existence.Internal.Replacement.fluxPairing_apply]

/-- The two lift profiles produce the literal forcing for the original F,
with the gradient and time derivative identified on the original domain. -/
private theorem source_smooth_lift_forcing_data {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
      (e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)),
      Continuous g ∧ (∀ t, (g t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x t)) ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖g t‖ ≤ C) ∧
      MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∀ v : PParabolic.MixedGraph p hD,
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t) v =
          -PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t v - ∫ x,
            inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
              (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  let g := Classical.choose (PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_smooth_lift_gradient_profile p hD hDb F)
  have hg := Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_smooth_lift_gradient_profile p hD hDb F)
  let e := Classical.choose (source_smooth_lift_time_dual p hD hDb F)
  have he := Classical.choose_spec (source_smooth_lift_time_dual p hD hDb F)
  refine ⟨g,e,hg.1,hg.2.1,hg.2.2,he.1,fun t v => ?_⟩
  rw [sourceLiftForcing_apply, he.2 t v]
  congr 1
  apply integral_congr_ae
  filter_upwards [hg.2.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx
  rw [hx]

/-- The original smooth lift has a continuous, uniformly bounded Lp value
profile, identified on the original domain at every closed time. -/
private theorem source_smooth_lift_value_profile {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D),
      Continuous g ∧ (∀ t, (g t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => F.toFun (x,t.val))) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖g t‖ ≤ C := by
  obtain ⟨G, hG, hcG, hEq⟩ := PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  obtain ⟨L, hLc, hLv, _hLg⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_continuous_sobolev_profile_of_compact_smooth p hD hDb G hG hcG
  let g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    fun t => (L t.val).val.fst
  have hgc : Continuous g :=
    (WithLp.continuous_fst p.q _ _).comp (continuous_subtype_val.comp (hLc.comp continuous_subtype_val))
  let gc : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) := ⟨g,hgc⟩
  refine ⟨g, hgc, ?_, ‖gc‖, norm_nonneg _, fun t => ContinuousMap.norm_coe_le_norm gc t⟩
  intro t
  filter_upwards [hLv t.val, ae_restrict_mem hD.measurableSet] with x hx hxD
  have hnear := hEq (x,t.val) ⟨subset_closure hxD,t.property⟩
  change (L t.val).val.fst x = F.toFun (x,t.val)
  exact hx.trans hnear.eq_of_nhds

private def time_derivative_lifting {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (G : PParabolic.Space n × ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    PParabolic.Existence.Replacement.SmoothLifting D a b := by
  let e : PParabolic.Space n × ℝ := (0, 1)
  refine ⟨fun z => (fderiv ℝ G z) e, Set.univ, isOpen_univ, Set.subset_univ _, ?_⟩
  have hd : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : (PParabolic.Space n × ℝ) × (PParabolic.Space n × ℝ) => (fderiv ℝ G y.1) y.2) :=
    hG.contDiff_fderiv_apply (by norm_num)
  have he : ContDiff ℝ (⊤ : ℕ∞) (fun z : PParabolic.Space n × ℝ => (z,e)) := by fun_prop
  exact (hd.comp he).contDiffOn

/-- The time derivative of the original lift has a continuous, uniformly
bounded conjugate-Lp profile with its source representative at every time. -/
private theorem source_smooth_lift_time_lpd_profile {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ f : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D),
      Continuous f ∧ (∀ t, (f t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x t)) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖f t‖ ≤ C := by
  obtain ⟨G, hG, _hcG, hEq⟩ := PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  let Fd : PParabolic.Existence.Replacement.SmoothLifting D a b := time_derivative_lifting G hG
  let f := Classical.choose (source_smooth_lift_value_profile p.dual hD hDb Fd)
  have hf := Classical.choose_spec (source_smooth_lift_value_profile p.dual hD hDb Fd)
  refine ⟨f,hf.1,?_,hf.2.2⟩
  intro t
  filter_upwards [hf.2.1 t, ae_restrict_mem hD.measurableSet] with x hx hxD
  have hn := hEq (x,t.val) ⟨subset_closure hxD,t.property⟩
  have hfd : fderiv ℝ G (x,t.val) = fderiv ℝ F.toFun (x,t.val) := hn.fderiv_eq
  change f t x = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x t
  rw [hx]
  change (fderiv ℝ G (x,t.val)) (0,1) = (fderiv ℝ F.toFun (x,t.val)) (0,1)
  rw [hfd]


/-- The time-derivative dual acts through the same conjugate-Lp representative
and the common Lp value class of every source graph test. -/
private theorem source_lift_time_dual_scalar_action {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (f : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf : ∀ t, (f t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x t))
    (he : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∀ v : PParabolic.MixedGraph p hD,
      e t v = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t v) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∀ v : PParabolic.MixedGraph p hD,
      e t v = ∫ x, f (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x * v.val.fst.val.fst x
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  intro t v
  rw [he t v]
  unfold PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing
  apply integral_congr_ae
  have hv : (v.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v.val.snd := v.property
  filter_upwards [hf (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),hv] with x hfx hvx
  change PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * v.val.snd x = _
  rw [hfx, hvx]

section ScalarHolder
variable (p : PParabolic.Exponent)
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftDataLocalInstance5 : p.dual.q.HolderConjugate p.q := p.holder_conjugate.symm

private theorem scalar_lpPairing_norm_le_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) :
    ‖(ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.dual.q p.q‖ ≤ 1 := by
  let B := ContinuousLinearMap.mul ℝ ℝ
  let H := B.holderL μ p.dual.q p.q 1
  have hH : ‖H‖ ≤ 1 := (ContinuousLinearMap.norm_holderL_le B).trans (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
  let I : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM
  have hI : ‖I‖ ≤ 1 := L1.norm_Integral_le_one
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro g
  change ‖I (H f g)‖ ≤ (1 * ‖f‖) * ‖g‖
  calc
    _ ≤ 1 * ‖H f g‖ := I.le_of_opNorm_le hI _
    _ ≤ 1 * ((1 * ‖f‖) * ‖g‖) := mul_le_mul_of_nonneg_left
      ((H f).le_opNorm g |>.trans (mul_le_mul_of_nonneg_right
        (H.le_of_opNorm_le hH f) (norm_nonneg g))) zero_le_one
    _ = _ := one_mul _

/-- Holder for the two actual scalar Lp classes. -/
private theorem scalar_dual_value_holder {α : Type*} [MeasurableSpace α]
    (μ : Measure α)
    (f : Lp ℝ p.dual.q μ) (u : Lp ℝ p.q μ) :
    |∫ x, f x * u x ∂μ| ≤ ‖f‖ * ‖u‖ := by
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.dual.q p.q
  have hP : ‖P‖ ≤ 1 := scalar_lpPairing_norm_le_one p μ
  have h := (P f).le_opNorm u |>.trans (mul_le_mul_of_nonneg_right (P.le_of_opNorm_le hP f) (norm_nonneg u))
  have he : P f u = ∫ x, f x * u x ∂μ := by
    change ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.dual.q p.q) f u = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    rfl
  rw [he, Real.norm_eq_abs] at h
  simpa only [one_mul] using h
end ScalarHolder

/-- Hölder's inequalities bound the two terms of the literal forcing action. -/
private theorem sourceLiftForcing_holder {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (f : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (e : StrongDual ℝ (PParabolic.MixedGraph p hD)) (v : PParabolic.MixedGraph p hD)
    (he : e v = ∫ x, f x * v.val.fst.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure D) :
    |PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD g e v| ≤
      ‖g‖ ^ (p.val - 1) * ‖v.val.fst.val.snd‖ + ‖f‖ * ‖v.val.fst.val.fst‖ := by
  have hf := scalar_dual_value_holder p (PParabolic.FunctionSpaces.spatialMeasure D) f v.val.fst.val.fst
  have hg := PParabolic.Existence.Internal.abs_integral_pFlux_inner_le p g v.val.fst.val.snd
  rw [sourceLiftForcing_apply, he]
  calc
    _ ≤ |∫ x, f x * v.val.fst.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure D| +
        |∫ x, inner ℝ (PParabolic.Equation.pFlux p (g x)) (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D| := by
      simpa only [abs_neg] using abs_sub (- (∫ x, f x * v.val.fst.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure D))
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p (g x)) (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
    _ ≤ _ := by linarith only [hf,hg]

/-- Poincare turns the source forcing bound into a gradient-only estimate. -/
private theorem sourceLiftForcing_gradient_bound {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
        (f : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
        (e : StrongDual ℝ (PParabolic.MixedGraph p hD)) (v : PParabolic.MixedGraph p hD),
      (e v = ∫ x, f x * v.val.fst.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure D) →
      |PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD g e v| ≤
        (‖g‖ ^ (p.val - 1) + R * ‖f‖) * ‖v.val.fst.val.snd‖ := by
  let R := Classical.choose (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_graph_poincare hn p hD hDb)
  have hR := Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_graph_poincare hn p hD hDb)
  refine ⟨R,hR.1,fun g f e v he => ?_⟩
  have hP : ‖v.val.fst.val.fst‖ ≤ R * ‖v.val.fst.val.snd‖ := by
    simpa only [Lp.norm_def] using hR.2.2.2.2 v
  have h := sourceLiftForcing_holder p hD g f e v he
  have hbound := mul_le_mul_of_nonneg_left hP (norm_nonneg f)
  nlinarith only [h, hbound]

/-- Source lift data provide one fixed forcing with its literal action and a
uniform gradient-only bound before any Euler knots or time meshes. -/
private theorem source_smooth_lift_forcing_gradient_bound {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
      (f : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
      (e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
      (Q : ℝ),
      0 ≤ Q ∧ Continuous g ∧ Continuous f ∧
      (∀ t, (g t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x t)) ∧
      (∀ t, (f t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x t)) ∧
      MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∀ v : PParabolic.MixedGraph p hD,
        e t v = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t v) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∀ v : PParabolic.MixedGraph p hD,
        |PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t) v| ≤
          Q * ‖v.val.fst.val.snd‖) := by
  let g := Classical.choose (PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_smooth_lift_gradient_profile p hD hDb F)
  have hg := Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_smooth_lift_gradient_profile p hD hDb F)
  let f := Classical.choose (source_smooth_lift_time_lpd_profile p hD hDb F)
  have hf := Classical.choose_spec (source_smooth_lift_time_lpd_profile p hD hDb F)
  let e := Classical.choose (source_smooth_lift_time_dual p hD hDb F)
  have he := Classical.choose_spec (source_smooth_lift_time_dual p hD hDb F)
  let G := Classical.choose hg.2.2
  have hG := Classical.choose_spec hg.2.2
  let H := Classical.choose hf.2.2
  have hH := Classical.choose_spec hf.2.2
  let R := Classical.choose (sourceLiftForcing_gradient_bound hn p hD hDb)
  have hR := Classical.choose_spec (sourceLiftForcing_gradient_bound hn p hD hDb)
  let Q := G ^ (p.val - 1) + R * H
  have hQ : 0 ≤ Q := add_nonneg (Real.rpow_nonneg hG.1 _) (mul_nonneg hR.1.le hH.1)
  refine ⟨g,f,e,Q,hQ,hg.1,hf.1,hg.2.1,hf.2.1,he.1,he.2,?_⟩
  intro t v
  have hs := source_lift_time_dual_scalar_action p hD F f e hf.2.1 he.2 t v
  have hb := hR.2 (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (f (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t) v hs
  have hgpow : ‖g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ (p.val - 1) ≤ G ^ (p.val - 1) :=
    Real.rpow_le_rpow (norm_nonneg _) (hG.2 _) (sub_nonneg.mpr p.one_lt.le)
  have hRmul := mul_le_mul_of_nonneg_left (hH.2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) hR.1.le
  have hcoeff : ‖g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ (p.val - 1) +
      R * ‖f (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ≤ Q := add_le_add hgpow hRmul
  exact hb.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))

private theorem pFluxLp_sub_singular_local {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (u v : Lp (PParabolic.HilbertVec n) p.q μ) :
    ‖PParabolic.Equation.Internal.pFluxLp p u - PParabolic.Equation.Internal.pFluxLp p v‖ ≤
      (2 : ℝ) ^ (2 - p.val) * ‖u - v‖ ^ (p.val - 1) := by
  let E : Lp (PParabolic.HilbertVec n) p.dual.q μ := PParabolic.Equation.Internal.pFluxLp p u - PParabolic.Equation.Internal.pFluxLp p v
  let d : Lp (PParabolic.HilbertVec n) p.q μ := u - v
  let g : α → ℝ := fun x => ‖d x‖ ^ (p.val - 1)
  have hpoint : ∀ᵐ x ∂μ,
      ‖E x‖ ≤ (2 : ℝ) ^ (2 - p.val) * ‖g x‖ := by
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p u, PParabolic.Equation.Internal.coeFn_pFluxLp p v,
      Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p u) (PParabolic.Equation.Internal.pFluxLp p v),
      Lp.coeFn_sub u v] with x hu hv hEsub hd
    have h' := PParabolic.Equation.Internal.singular_flux_holder p hp (n := n) hn
      (0 : NNReal) (u x) (v x)
    have h : ‖PParabolic.Equation.pFlux p (u x) - PParabolic.Equation.pFlux p (v x)‖ ≤
        (2 : ℝ) ^ (2 - p.val) * ‖u x - v x‖ ^ (p.val - 1) := by
      simpa only [PParabolic.Equation.Internal.regularizedFlux_zero_parameter] using h'
    have hE : E x = PParabolic.Equation.pFlux p (u x) - PParabolic.Equation.pFlux p (v x) := by
      dsimp [E]
      calc
        _ = (PParabolic.Equation.Internal.pFluxLp p u) x - (PParabolic.Equation.Internal.pFluxLp p v) x := hEsub
        _ = _ := by rw [hu, hv]
    have hd' : d x = u x - v x := by
      simpa only [Pi.sub_apply] using hd
    have hg : ‖g x‖ = ‖d x‖ ^ (p.val - 1) := by
      dsimp [g]
      exact Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    calc
      ‖E x‖ = ‖PParabolic.Equation.pFlux p (u x) - PParabolic.Equation.pFlux p (v x)‖ := congrArg norm hE
      _ ≤ (2 : ℝ) ^ (2 - p.val) * ‖u x - v x‖ ^ (p.val - 1) := h
      _ = (2 : ℝ) ^ (2 - p.val) * ‖d x‖ ^ (p.val - 1) := by rw [← hd']
      _ = (2 : ℝ) ^ (2 - p.val) * ‖g x‖ := by rw [hg]
  have hsmall := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (f := fun x => E x) (g := g) (c := (2 : ℝ) ^ (2 - p.val)) (Lp.aestronglyMeasurable E) hpoint p.dual.q
  have hqpos : 0 < p.val - 1 := sub_pos.mpr p.one_lt
  have hexp : p.dual.q * ENNReal.ofReal (p.val - 1) = p.q := by
    rw [PParabolic.Exponent.dual_q, PParabolic.Exponent.q,
      ← ENNReal.ofReal_mul (le_of_lt (lt_trans zero_lt_one p.one_lt_conjugate))]
    congr 1
    dsimp [PParabolic.Exponent.conjugate]
    field_simp [ne_of_gt hqpos]
  have hpow := eLpNorm_norm_rpow (p := p.dual.q) (μ := μ) d (Lp.aestronglyMeasurable d) hqpos
  rw [hexp] at hpow
  have hsmall' : (eLpNorm g p.dual.q μ).toReal ≤ ‖d‖ ^ (p.val - 1) := by
    rw [hpow, ← ENNReal.toReal_rpow, Lp.norm_def]
  have hEtop : eLpNorm E p.dual.q μ ≠ ⊤ := (Lp.memLp E).eLpNorm_ne_top
  have hgtop : eLpNorm g p.dual.q μ ≠ ⊤ := by
    rw [hpow]
    exact ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr p.one_lt.le)
      ((Lp.memLp d).eLpNorm_ne_top)
  have hsmalltop : ENNReal.ofReal ((eLpNorm E p.dual.q μ).toReal) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 - p.val)) * eLpNorm g p.dual.q μ := by
    rw [ENNReal.ofReal_toReal hEtop]
    exact hsmall
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgtop) hsmalltop
  have hc : 0 ≤ (2 : ℝ) ^ (2 - p.val) := Real.rpow_nonneg (by norm_num) _
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hreal
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at hreal
  rw [← Lp.norm_def E] at hreal
  calc
    ‖E‖ ≤ (2 : ℝ) ^ (2 - p.val) * (eLpNorm g p.dual.q μ).toReal := hreal
    _ ≤ (2 : ℝ) ^ (2 - p.val) * ‖d‖ ^ (p.val - 1) :=
      mul_le_mul_of_nonneg_left hsmall' hc

private theorem continuous_pFluxLp_singular {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) (hp : p.val ≤ 2) :
    Continuous (PParabolic.Equation.Internal.pFluxLp (μ := μ) (n := n) p) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hdist : Tendsto (fun v : Lp (PParabolic.HilbertVec n) p.q μ => ‖v-u‖)
      (𝓝 u) (𝓝 0) := by
    have hsub : Tendsto (fun v : Lp (PParabolic.HilbertVec n) p.q μ => v-u)
        (𝓝 u) (𝓝 0) := by
      simpa using (tendsto_id : Tendsto id (𝓝 u) (𝓝 u)).sub_const u
    simpa only [norm_zero] using hsub.norm
  have hpw : Tendsto
      (fun v : Lp (PParabolic.HilbertVec n) p.q μ => (2 : ℝ) ^ (2-p.val) * ‖v-u‖ ^ (p.val-1))
      (𝓝 u) (𝓝 0) := by
    have hpow := hdist.rpow_const (Or.inr (sub_pos.mpr p.one_lt).le)
    simpa only [Real.zero_rpow (sub_pos.mpr p.one_lt).ne', mul_zero] using
      hpow.const_mul ((2 : ℝ) ^ (2-p.val))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpw
    (fun _ => norm_nonneg _)
  intro v
  exact pFluxLp_sub_singular_local hn p hp v u

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_pFluxLp_continuous {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    Continuous (PParabolic.Equation.Internal.pFluxLp (μ := μ) (n := n) p) := by
  by_cases hp : p.val ≤ 2
  · exact Wiener.Resolutivity.Dirichlet.continuous_pFluxLp_singular hn p hp
  · have hp' : 2 < p.val := lt_of_not_ge hp
    exact PParabolic.Existence.Internal.Replacement.continuous_pFluxLp_source p hp'


private theorem fluxPairing_eq_pFluxLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} (p : PParabolic.Exponent) (g : Lp (PParabolic.HilbertVec n) p.q μ) :
    PParabolic.Existence.Internal.Replacement.fluxPairing p g = PParabolic.Analysis.Internal.fluxLpPairing p (PParabolic.Equation.Internal.pFluxLp p g) := by
  ext z
  rw [PParabolic.Existence.Internal.Replacement.fluxPairing_apply, PParabolic.Analysis.Internal.fluxLpPairing_apply]
  apply integral_congr_ae
  filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p g] with x hx
  rw [hx]



private theorem generic_lift_forcing_memLp {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} (G : V →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hg : Continuous g) (e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (he : MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    MemLp (fun t => -e t - (PParabolic.Existence.Internal.Replacement.fluxPairing p
      (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))).comp G)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let P : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ] StrongDual ℝ V :=
    ((ContinuousLinearMap.compL ℝ V (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) ℝ).flip G).comp
      (PParabolic.Analysis.Internal.fluxLpPairing p)
  let H : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → StrongDual ℝ V := fun t => P (PParabolic.Equation.Internal.pFluxLp p (g t))
  have hH : Continuous H := P.continuous.comp ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_pFluxLp_continuous hn p).comp hg)
  let C := (isCompact_univ.bddAbove_image hH.norm.continuousOn).choose
  have hC := (isCompact_univ.bddAbove_image hH.norm.continuousOn).choose_spec
  have hmem : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => H (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    let _ : SecondCountableTopologyEither (PParabolic.FunctionSpaces.Evolution.Time a b) (StrongDual ℝ V) := ⟨Or.inl inferInstance⟩
    have hc := hH.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed a b)
    apply MemLp.of_bound hc.aestronglyMeasurable (max C 0)
    filter_upwards [] with t
    exact (hC (Set.mem_image_of_mem _ (Set.mem_univ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))).trans (le_max_left _ _)
  have hid : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => -e t -
      (PParabolic.Existence.Internal.Replacement.fluxPairing p (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))).comp G) =
      (fun t => -e t - H (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    funext t
    change -e t - (PParabolic.Existence.Internal.Replacement.fluxPairing p (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))).comp G =
      -e t - (PParabolic.Analysis.Internal.fluxLpPairing p (PParabolic.Equation.Internal.pFluxLp p (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))).comp G
    exact congrArg (fun f : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) =>
      -e t - f.comp G) (fluxPairing_eq_pFluxLp p (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
  rw [hid]
  exact he.neg.sub hmem


private theorem generic_shiftedFlux_memLp {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} (G : V →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hg : Continuous g) (v : V) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      (PParabolic.Existence.Internal.Replacement.lpShiftedFlux p (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (G v)).comp G)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let z : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V := fun _ => 0
  have hz : MemLp z p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := memLp_const 0
  have h0 := generic_lift_forcing_memLp hn p G g hg z hz
  have h1 := generic_lift_forcing_memLp hn p G (fun t => g t + G v) (hg.add continuous_const) z hz
  have hid : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      (PParabolic.Existence.Internal.Replacement.lpShiftedFlux p (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (G v)).comp G) =
      (fun t => (-z t - (PParabolic.Existence.Internal.Replacement.fluxPairing p (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))).comp G) -
        (-z t - (PParabolic.Existence.Internal.Replacement.fluxPairing p (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) + G v)).comp G)) := by
    funext t
    dsimp only [PParabolic.Existence.Internal.Replacement.lpShiftedFlux]
    simp only [ContinuousLinearMap.sub_comp]
    abel
  rw [hid]
  exact h0.sub h1


section ForcingMemLp
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftDataLocalInstance6 : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftDataLocalInstance7 : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftDataLocalInstance8 : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftDataLocalInstance9 : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ)
    inferInstance ℝ inferInstance inferInstance inferInstance


/-- The source forcing has the asserted conjugate time integrability. -/
private theorem sourceLiftForcing_memLp (hn : 1 ≤ n) {a b : ℝ}
    (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hg : Continuous g) (e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (he : MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    MemLp (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let G : PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (WithLp.sndL p.q ℝ _ _).comp ((PParabolic.FunctionSpaces.zeroTraceGraph p hD).subtypeL.comp
      ((WithLp.fstL 1 ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hD) (PParabolic.FunctionSpaces.ValueLp D)).comp
        (PParabolic.MixedGraph p hD).subtypeL))
  change MemLp (fun t => -e t - (PParabolic.Existence.Internal.Replacement.fluxPairing p
    (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))).comp G) _ _
  exact @generic_lift_forcing_memLp n hn p D (PParabolic.MixedGraph p hD)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    a b G g hg e he

/-- Each fixed-knot shifted-flux dual profile is conjugate-integrable. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceShiftedFlux_memLp (hn : 1 ≤ n) {a b : ℝ}
    (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hg : Continuous g) (v : PParabolic.MixedGraph p hD) :
    let G : PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
      (WithLp.sndL p.q ℝ _ _).comp ((PParabolic.FunctionSpaces.zeroTraceGraph p hD).subtypeL.comp
        ((WithLp.fstL 1 ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hD) (PParabolic.FunctionSpaces.ValueLp D)).comp
          (PParabolic.MixedGraph p hD).subtypeL))
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      (PParabolic.Existence.Internal.Replacement.lpShiftedFlux p (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (G v)).comp G)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  exact @Wiener.Resolutivity.Dirichlet.generic_shiftedFlux_memLp n hn p D (PParabolic.MixedGraph p hD)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    a b _ g hg v

end ForcingMemLp

/-- One fixed smooth-lift forcing has the source action, gradient bound and
conjugate time integrability, for every p > 1. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_smooth_lift_forcing_profile {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
      (e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)) (Q : ℝ),
      0 ≤ Q ∧ Continuous g ∧
      (∀ t, (g t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x t)) ∧
      (∃ G : ℝ, 0 ≤ G ∧ ∀ t, ‖g t‖ ≤ G) ∧
      MemLp (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t))
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∀ v : PParabolic.MixedGraph p hD,
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t) v =
          -PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t v - ∫ x,
            inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
              (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∀ v : PParabolic.MixedGraph p hD,
        |PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t) v| ≤
          Q * ‖v.val.fst.val.snd‖) := by
  let hsrc := Wiener.Resolutivity.Dirichlet.source_smooth_lift_forcing_gradient_bound hn p hD hDb F
  obtain ⟨g,_f,e,Q,hQ,hgc,_hfc,hgrad,_hft,he,heq,hbound⟩ := hsrc
  have hq := @Wiener.Resolutivity.Dirichlet.sourceLiftForcing_memLp n p D hD hn a b g hgc e he
  have hgBound : ∃ G : ℝ, 0 ≤ G ∧ ∀ t, ‖g t‖ ≤ G := by
    let gc : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) := ⟨g,hgc⟩
    exact ⟨‖gc‖, norm_nonneg _, fun t => ContinuousMap.norm_coe_le_norm gc t⟩
  refine ⟨g,e,Q,hQ,hgc,hgrad,hgBound,hq,?_,hbound⟩
  intro t v
  rw [Wiener.Resolutivity.Dirichlet.sourceLiftForcing_apply, heq t v]
  congr 1
  apply integral_congr_ae
  filter_upwards [hgrad (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx
  rw [hx]

/-- A uniform dual-action bound is preserved by every literal time-cell average. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.uniformTimeAverage_dual_action_abs_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b : ℝ) (hab : a < b) {K : ℕ} (hK : 0 < K)
    (F : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (hF : Integrable F (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (v : V) (M : ℝ) (hM : ∀ t, |F t v| ≤ M) (k : Fin K) :
    |PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK F k v| ≤ M := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.castSucc)
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.succ)
  let _ : IsFiniteMeasure μ := by
    dsimp [μ, PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
    infer_instance
  have hi : Integrable F μ := hF.mono_measure Measure.restrict_le_self
  have hm : μ.real Set.univ = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ _ _
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hab hK k).le,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub]
  have hpos := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab hK
  have hv : ‖∫ t, F t v ∂μ‖ ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K * M := by
    simpa only [hm, mul_comm M] using
      norm_integral_le_of_norm_le_const (μ := μ) (f := fun t => F t v) (C := M)
        (Filter.Eventually.of_forall (fun t => by simpa only [Real.norm_eq_abs] using hM t))
  change |(PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ * (∫ t, F t ∂μ) v| ≤ M
  rw [ContinuousLinearMap.integral_apply hi, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hpos.le), ← Real.norm_eq_abs]
  calc
    _ ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ * (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K * M) :=
      mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hpos.le)
    _ = M := inv_mul_cancel_left₀ hpos.ne' M

end Wiener.Resolutivity.Dirichlet
end
