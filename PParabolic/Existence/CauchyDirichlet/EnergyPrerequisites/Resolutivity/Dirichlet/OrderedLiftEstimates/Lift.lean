/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import Mathlib.Analysis.Calculus.Deriv.Prod
public import PParabolic.FunctionSpaces.ParabolicSobolev.BoundedOpenEnergyPath
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Restriction
public import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
public import PParabolic.FunctionSpaces.ParabolicSobolev.PositivePart
public import PParabolic.Equation.Scaling.Reception.TimeTranslation
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.ZeroExtensionRestriction
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceTruncation
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClosure
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.ZeroTraceIdeal
import PParabolic.FunctionSpaces.Sobolev.Truncation.LocalCompactSupport
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.FundamentalTheorem
import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeChain
public import PParabolic.FunctionSpaces.TimeDependent.TimeDifferenceQuotients
import PParabolic.FunctionSpaces.TimeDependent.SourcePositivePartDistributionalIdentity
import PParabolic.FunctionSpaces.GelfandTriple.Source.PositivePartEnergyChainRule
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.FunctionSpaces.ParabolicSobolev.PositivePart
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import PParabolic.Equation.Scaling.Reception.TimeTranslation
public import PParabolic.Existence.CauchyDirichlet.GraphSpacePoincareAndShiftedFlux
public import PParabolic.Existence.Reaction.HorizonRestriction
import PParabolic.Equation.Weak.RawOpen
import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Equation.Weak.JointTest
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


/-! Ordered smooth lifts over a bounded open domain. -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology ContDiff
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceMixedGraph_NAG_Lift {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceMixedGraph_NS_Lift {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceMixedGraph_CS_Lift {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : CompleteSpace (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_orderedLift_shiftSliceIntegral
    {a H : ℝ} (g : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → ℝ)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H) (hst : s.val ≤ t.val) :
    (∫ τ, g τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime (H := H) a s)
      (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime (H := H) a t)) =
    ∫ τ, g (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime (H := H) a τ)
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let G : ℝ → ℝ := fun x => if hx : x ∈ Ioo a (a+H) then g ⟨x,hx⟩ else 0
  let G0 : ℝ → ℝ := fun x => if hx : x ∈ Ioo 0 H then
      g (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime (H := H) a ⟨x,hx⟩) else 0
  let sp := PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime (H := H) a s
  let tp := PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime (H := H) a t
  have hstp : sp.val ≤ tp.val := by
    dsimp [sp, tp, PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime]
    simpa [add_comm] using add_le_add_right hst a
  have hphys : (∫ τ, g τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure sp tp) =
      ∫ x in sp.val..tp.val, G x := by
    calc
      _ = ∫ τ, G τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure sp tp := by
        apply integral_congr_ae
        exact Eventually.of_forall fun τ => by
          symm
          change (if hx : τ.val ∈ Ioo a (a+H) then g ⟨τ.val, hx⟩ else 0) = g τ
          rw [dif_pos τ.property]
      _ = _ := PParabolic.FunctionSpaces.Internal.Evolution.timeSlice_integral_eq_intervalIntegral sp tp hstp G
  have hzero : (∫ τ, g (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime (H := H) a τ)
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) = ∫ x in s.val..t.val, G0 x := by
    calc
      _ = ∫ τ, G0 τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
        apply integral_congr_ae
        exact Eventually.of_forall fun τ => by
          symm
          change (if hx : τ.val ∈ Ioo 0 H then
            g (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime (H := H) a ⟨τ.val, hx⟩)
            else 0) = g (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime (H := H) a τ)
          rw [dif_pos τ.property]
      _ = _ := PParabolic.FunctionSpaces.Internal.Evolution.timeSlice_integral_eq_intervalIntegral s t hst G0
  have hfun : ∀ x ∈ Icc s.val t.val, G0 x = G (x+a) := by
    intro x hx
    have hxl : 0 ≤ x := le_trans s.property.1 hx.1
    have hxu : x ≤ H := le_trans hx.2 t.property.2
    by_cases hxin : x ∈ Ioo 0 H
    · have hxa : x+a ∈ Ioo a (a+H) := by constructor <;> linarith [hxin.1,hxin.2]
      have hshift : PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime (H := H) a ⟨x,hxin⟩ =
          (⟨x+a,hxa⟩ : PParabolic.FunctionSpaces.Evolution.Time a (a+H)) := by
        apply Subtype.ext
        simp [PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime, add_comm]
      change (if hx : x ∈ Ioo 0 H then
        g (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime (H := H) a ⟨x, hx⟩) else 0) =
        (if hx : x+a ∈ Ioo a (a+H) then g ⟨x+a,hx⟩ else 0)
      rw [dif_pos hxin, dif_pos hxa, hshift]
    · have hxend : x = 0 ∨ x = H := by
        by_cases hxe : x = 0
        · exact Or.inl hxe
        · right
          have hxp : 0 < x := lt_of_le_of_ne hxl (Ne.symm hxe)
          have hnot : ¬ x < H := fun hlt => hxin ⟨hxp,hlt⟩
          linarith
      rcases hxend with hxe | hxe
      · have hxa : x+a ∉ Ioo a (a+H) := by simp [hxe, add_comm]
        change (if hx : x ∈ Ioo 0 H then
          g (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime (H := H) a ⟨x, hx⟩) else 0) =
          (if hx : x+a ∈ Ioo a (a+H) then g ⟨x+a,hx⟩ else 0)
        rw [dif_neg hxin, dif_neg hxa]
      · have hxa : x+a ∉ Ioo a (a+H) := by simp [hxe, add_comm]
        change (if hx : x ∈ Ioo 0 H then
          g (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime (H := H) a ⟨x, hx⟩) else 0) =
          (if hx : x+a ∈ Ioo a (a+H) then g ⟨x+a,hx⟩ else 0)
        rw [dif_neg hxin, dif_neg hxa]
  have hIntEq : (∫ x in s.val..t.val, G0 x) =
      ∫ x in s.val..t.val, G (x+a) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Icc s.val t.val := by
      simpa only [Set.uIcc_of_le hst] using hx
    exact hfun x hx'
  have hcomp : (∫ x in s.val..t.val, G (x+a)) =
      ∫ x in sp.val..tp.val, G x := by
    dsimp [sp, tp, PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime]
    rw [intervalIntegral.integral_comp_add_right]
    simp only [add_comm]
  rw [hphys, hzero]
  exact hcomp.symm.trans hIntEq.symm

private def orderedLift_timeDerivativeLifting
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (G : PParabolic.Space n × ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    PParabolic.Existence.Replacement.SmoothLifting D a b := by
  let e : PParabolic.Space n × ℝ := ((0 : PParabolic.Space n), 1)
  refine ⟨fun z => (fderiv ℝ G z) e, Set.univ, isOpen_univ, subset_univ _, ?_⟩
  have hd : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : (PParabolic.Space n × ℝ) × (PParabolic.Space n × ℝ) => (fderiv ℝ G y.1) y.2) :=
    hG.contDiff_fderiv_apply (by norm_num)
  have he : ContDiff ℝ (⊤ : ℕ∞) (fun z : PParabolic.Space n × ℝ => (z,e)) := by fun_prop
  have hcomposed : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : PParabolic.Space n × ℝ => (fderiv ℝ G z) e) := by
    convert hd.comp he using 1
    funext z
    rfl
  simpa only [e] using hcomposed.contDiffOn

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.orderedLift_hpath_and_timeDerivative
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ L Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b, ∃ G : PParabolic.Space n × ℝ → ℝ,
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
        (L t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
          (fun x => F.toFun (x,t.val))) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
        (Ld t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
          (fun x => (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ)))) ∧
      ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧
        ∀ z ∈ closure D ×ˢ Icc a b, G =ᶠ[𝓝 z] F.toFun := by
  obtain ⟨L,hL⟩ := PParabolic.Existence.Internal.Replacement.exists_lifting_HPath hD hDb F
  obtain ⟨G,hG,hGc,hGnear⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  let Fd := Wiener.Resolutivity.Dirichlet.orderedLift_timeDerivativeLifting (D := D) (a := a) (b := b) G hG
  obtain ⟨Ld,hLd⟩ := PParabolic.Existence.Internal.Replacement.exists_lifting_HPath hD hDb Fd
  refine ⟨L,Ld,G,hL,?_,hG,hGc,hGnear⟩
  intro t
  filter_upwards [hLd t, ae_restrict_mem hD.measurableSet] with x hx hxD
  have hderivG :=
    (PParabolic.Existence.Internal.Replacement.lifting_derivatives_of_local_extension F G hG hGnear
      ⟨x,hxD⟩ t).2
  have hpt : (x,t.val) ∈ F.neighborhood :=
    F.contains ⟨subset_closure hxD, t.property⟩
  have hwhole : DifferentiableAt ℝ F.toFun (x,t.val) :=
    (F.smooth.differentiableOn (by norm_num)).differentiableAt
      (F.isOpen.mem_nhds hpt)
  have hcurve : HasDerivAt (fun s : ℝ => (x,s))
      ((0 : PParabolic.Space n),(1 : ℝ)) t.val := by
    simpa using HasDerivAt.prodMk (hasDerivAt_const t.val x) (hasDerivAt_id t.val)
  have hcomp := hwhole.hasFDerivAt.comp_hasDerivAt_of_eq t.val hcurve rfl
  have hderivF : PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F ⟨x,hxD⟩ t =
      (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ)) := by
    change HasDerivAt (fun s : ℝ => F.toFun (x,s))
      ((fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ))) t.val at hcomp
    simpa only [PParabolic.Existence.Internal.Replacement.liftingTimeDerivative] using hcomp.deriv
  have hFG : (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ)) =
      (fderiv ℝ G (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ)) :=
    hderivF.symm.trans hderivG
  have hx' : (Ld t) x = (fderiv ℝ G (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ)) := by
    simpa only [Fd, Wiener.Resolutivity.Dirichlet.orderedLift_timeDerivativeLifting] using hx
  exact hx'.trans hFG.symm

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.orderedLift_timeDerivative_dual_increment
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
        (fun x => (fderiv ℝ F.toFun (x,r.val)) ((0 : PParabolic.Space n),(1 : ℝ))))
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (hst : s.val ≤ t.val) :
    ∀ v : PParabolic.MixedGraph p hD,
      inner ℝ (L t - L s) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
        ∫ τ, inner ℝ (Ld.interior τ) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  classical
  intro v
  let vH := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v
  let J : ℝ → ℝ := fun q => ∫ x, G (x,q) * vH x ∂volume.restrict D
  let K : ℝ → ℝ := fun q => ∫ x,
    (fderiv ℝ G (x,q)) ((0 : PParabolic.Space n),(1 : ℝ)) * vH x ∂volume.restrict D
  obtain ⟨hKc,hJd⟩ :=
    PParabolic.Existence.Internal.Replacement.hasDerivAt_compact_smooth_pairing hDb G hG hGc vH
  change Continuous K at hKc
  change ∀ q, HasDerivAt J (K q) q at hJd
  have hJval (r : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
      inner ℝ (L r) vH = J r.val := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hL r, ae_restrict_mem hD.measurableSet] with x hxL hxD
    have heq := (hGnear (x,r.val)
      ⟨subset_closure hxD,⟨r.property.1,r.property.2⟩⟩).eq_of_nhds
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hxL, ← heq]
    ring
  have hKval (r : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
      inner ℝ (Ld r) vH = K r.val := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hLd r, ae_restrict_mem hD.measurableSet] with x hxLd hxD
    have hderivG :=
      (PParabolic.Existence.Internal.Replacement.lifting_derivatives_of_local_extension F G hG hGnear
        ⟨x,hxD⟩ r).2
    have hpt : (x,r.val) ∈ F.neighborhood :=
      F.contains ⟨subset_closure hxD,r.property⟩
    have hwhole : DifferentiableAt ℝ F.toFun (x,r.val) :=
      (F.smooth.differentiableOn (by norm_num)).differentiableAt
        (F.isOpen.mem_nhds hpt)
    have hcurve : HasDerivAt (fun q : ℝ => (x,q))
        ((0 : PParabolic.Space n),(1 : ℝ)) r.val := by
      simpa using HasDerivAt.prodMk (hasDerivAt_const r.val x) (hasDerivAt_id r.val)
    have hcomp := hwhole.hasFDerivAt.comp_hasDerivAt_of_eq r.val hcurve rfl
    have hderivF : PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F ⟨x,hxD⟩ r =
        (fderiv ℝ F.toFun (x,r.val)) ((0 : PParabolic.Space n),(1 : ℝ)) := by
      change HasDerivAt (fun q : ℝ => F.toFun (x,q))
        ((fderiv ℝ F.toFun (x,r.val)) ((0 : PParabolic.Space n),(1 : ℝ))) r.val at hcomp
      simpa only [PParabolic.Existence.Internal.Replacement.liftingTimeDerivative] using hcomp.deriv
    have hFG := hderivF.symm.trans hderivG
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hxLd, hFG]
    ring
  have hFTC : (∫ q in s.val..t.val, K q) = J t.val - J s.val :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun q _ => hJd q) (hKc.intervalIntegrable _ _)
  have hslice : (∫ τ, inner ℝ (Ld.interior τ) vH
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
      ∫ q in s.val..t.val, K q := by
    calc
      _ = ∫ τ, K τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
        apply integral_congr_ae
        exact Eventually.of_forall fun τ => by
          simpa only [vH, PParabolic.FunctionSpaces.Evolution.HPath.interior] using
            (hKval (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)).trans
              (by simp only [PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val])
      _ = _ := PParabolic.FunctionSpaces.Internal.Evolution.timeSlice_integral_eq_intervalIntegral s t hst K
  calc
    inner ℝ (L t - L s) vH = J t.val - J s.val := by
      rw [inner_sub_left, hJval t, hJval s]
    _ = ∫ q in s.val..t.val, K q := hFTC.symm
    _ = ∫ τ, inner ℝ (Ld.interior τ) vH
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := hslice.symm


end Wiener.Resolutivity.Dirichlet
end
