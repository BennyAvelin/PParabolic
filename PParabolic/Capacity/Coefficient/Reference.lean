/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Coefficient.AffineTransport
public import PParabolic.GeneralReference.CompactObstacle
public import PParabolic.GeneralReference.HasZeroReferenceValues
public import PParabolic.GeneralReference.OfBall
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Fixed reference data for measurable coefficient fields

The smooth base, finite cylinder and continuation for `def:reduction` and
`def:parabolic-capacity` share the same spatial domain. The adapters give
Lipschitz solver geometry and the zero-data convention of `s:source-restriction`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff NNReal

namespace PParabolic.Coefficient

variable {n : ℕ}

/-- Each boundary point has a local smooth defining function with a nonzero differential in `def:reduction`. -/
def HasSmoothBoundary (D : Set (Space n)) : Prop :=
  ∀ x ∈ frontier D, ∃ (V : Set (Space n)) (g : Space n → ℝ),
    IsOpen V ∧ x ∈ V ∧ ContDiffOn ℝ (⊤ : ℕ∞) g V ∧ g x = 0 ∧
    fderivWithin ℝ g V x ≠ 0 ∧ D ∩ V = {y ∈ V | g y < 0}

/-- The centered Euclidean ball of positive radius has smooth boundary in `def:parabolic-capacity`. -/
theorem hasSmoothBoundary_euclideanBall (R : ℝ) (hR : 0 < R) :
    HasSmoothBoundary (euclideanBall (n := n) R) := by
  intro x hx
  have hxcl : x ∈ closure (euclideanBall R) := frontier_subset_closure hx
  rw [(Analysis.isOpen_euclideanBall (n := n) R).frontier_eq] at hx
  have hxge : R ≤ spatialLength x := le_of_not_gt hx.2
  have hxle : spatialLength x ≤ R :=
    (closure_minimal (s := euclideanBall R) (t := {y : Space n | spatialLength y ≤ R})
      (fun _ hy => (show spatialLength _ < R from hy).le)
      (isClosed_le Analysis.continuous_spatialLength continuous_const)) hxcl
  let L := HilbertVec.ofVecL n
  let g : Space n → ℝ := fun y => ‖L y‖ ^ 2 - R ^ 2
  have hnorm (y : Space n) : ‖L y‖ = spatialLength y :=
    (Analysis.spatialLength_eq_norm y).symm
  have hxnorm : ‖L x‖ = R := (hnorm x).trans (le_antisymm hxle hxge)
  have hL : ContDiff ℝ (⊤ : ℕ∞) (fun y : Space n => L y) := L.contDiff
  refine ⟨univ, g, isOpen_univ, mem_univ x, ((hL.norm_sq (𝕜 := ℝ)).sub contDiff_const).contDiffOn,
    ?_, ?_, ?_⟩
  · simp [g, hxnorm]
  · rw [fderivWithin_univ]
    have hg := (L.hasFDerivAt (x := x)).norm_sq.sub_const (R ^ 2)
    change fderiv ℝ (fun y => ‖L y‖ ^ 2 - R ^ 2) x ≠ 0
    rw [hg.fderiv]
    intro hzero
    have h := DFunLike.congr_fun hzero x
    simp only [two_smul, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      zero_apply, real_inner_self_eq_norm_sq, hxnorm] at h
    nlinarith
  · ext y
    simp only [inter_univ, mem_ofPred_eq, mem_univ, true_and, g, hnorm]
    change spatialLength y < R ↔ spatialLength y ^ 2 - R ^ 2 < 0
    have hn : 0 ≤ spatialLength y := by rw [← hnorm]; exact norm_nonneg _
    constructor <;> intro hy <;> nlinarith

/-- A smooth bounded reference domain with its spatial carrier in `def:reduction`. -/
structure ReferenceDomain (n : ℕ) where
  carrier : Set (Space n)
  isOpen : IsOpen carrier
  isConnected : IsConnected carrier
  isBounded : Bornology.IsBounded carrier
  smooth : HasSmoothBoundary carrier

/-- Use a positive-radius centered Euclidean ball as a smooth base in `def:parabolic-capacity`. -/
def ReferenceDomain.ofBall (R : ℝ) (hR : 0 < R) : ReferenceDomain n :=
  ⟨euclideanBall R, Analysis.isOpen_euclideanBall R, Analysis.isConnected_euclideanBall R hR,
    Analysis.isBounded_euclideanBall R, hasSmoothBoundary_euclideanBall R hR⟩

/-- View a legacy domain with a smooth boundary certificate as a smooth reference domain in `def:reduction`. -/
def ReferenceDomain.ofLegacy (D : GeneralReference.ReferenceDomain n)
    (hD : HasSmoothBoundary D.carrier) : ReferenceDomain n :=
  ⟨D.carrier, D.geometry.1, D.geometry.2.1, D.geometry.2.2.1, hD⟩

/-- The continuation is the spatial base times the open ray from the bottom time in `def:reduction`. -/
def continuation (D : ReferenceDomain n) (b : ℝ) : Set (Space n × ℝ) :=
  D.carrier ×ˢ Ioi b

/-- A smooth reference base and strictly ordered finite time endpoints in `def:parabolic-capacity`. -/
structure ReferenceCylinder (n : ℕ) where
  domain : ReferenceDomain n
  bottom : ℝ
  top : ℝ
  bottom_lt_top : bottom < top

/-- The open space–time cylinder associated with a finite reference horizon in `def:parabolic-capacity`. -/
def cylinder (Q : ReferenceCylinder n) : Set (Space n × ℝ) :=
  spaceTimeCylinder Q.domain.carrier Q.bottom Q.top

/-- A finite reference cylinder, a positive height and a compact subset of that cylinder in `def:parabolic-capacity`. -/
structure CapacityDatum (n : ℕ) extends ReferenceCylinder n where
  height : ℝ
  compactSet : Set (Space n × ℝ)
  height_pos : 0 < height
  isCompact : IsCompact compactSet
  subset : compactSet ⊆ cylinder toReferenceCylinder

/-- Transfer a legacy capacity datum whose base has a smooth boundary in `def:parabolic-capacity`. -/
def CapacityDatum.ofLegacy (d : GeneralReference.CapacityDatum n)
    (hD : HasSmoothBoundary d.domain.carrier) : CapacityDatum n :=
  ⟨⟨ReferenceDomain.ofLegacy d.domain hD, d.bottom, d.top, d.bottom_lt_top⟩,
    d.height, d.compactSet, d.height_pos, d.isCompact, d.subset⟩

/-- Transfer the prototype ball datum, retaining its height and compact source in `def:parabolic-capacity`. -/
def CapacityDatum.ofBall (d : PParabolic.CapacityDatum n) : CapacityDatum n :=
  ⟨⟨ReferenceDomain.ofBall d.radius d.radius_pos, d.bottom, d.top, d.bottom_lt_top⟩,
    d.height, d.compactSet, d.height_pos, d.isCompact, d.subset⟩

/-- A bounded nonnegative obstacle with compact topological support in the continuation in `def:reduction`. -/
structure ObstacleDatum (D : ReferenceDomain n) (b : ℝ) where
  function : Space n × ℝ → ℝ
  nonneg : ∀ z, 0 ≤ function z
  bounded : BddAbove (range function)
  compactSupport : HasCompactSupport function
  support_subset : tsupport function ⊆ continuation D b

/-- Transfer a legacy obstacle on its unchanged continuation to a smooth reference domain in `def:reduction`. -/
def ObstacleDatum.ofLegacy {D : GeneralReference.ReferenceDomain n} {b : ℝ}
    (hD : HasSmoothBoundary D.carrier) (ψ : GeneralReference.ObstacleDatum D b) :
    ObstacleDatum (ReferenceDomain.ofLegacy D hD) b :=
  ⟨ψ.function, ψ.nonneg, ψ.bounded, ψ.compactSupport, ψ.support_subset⟩

/-- The compact obstacle is the positive height times the indicator of the compact set in `def:reduction`. -/
def compactObstacle (d : CapacityDatum n) : ObstacleDatum d.domain d.bottom where
  function := d.compactSet.indicator (fun _ => d.height)
  nonneg z := Set.indicator_nonneg (fun _ _ => d.height_pos.le) z
  bounded := ⟨d.height, by
    rintro _ ⟨z, rfl⟩
    exact Set.indicator_le_self' (s := d.compactSet) (fun _ _ => d.height_pos.le) z⟩
  compactSupport := d.isCompact.of_isClosed_subset (isClosed_closure)
    (closure_minimal (Set.support_indicator_subset) d.isCompact.isClosed)
  support_subset := (closure_minimal (Set.support_indicator_subset) d.isCompact.isClosed).trans
    (fun z hz => ⟨(d.subset hz).1, (d.subset hz).2.1⟩)

/-- Zero reference data consist of a full-ray zero-lateral profile and the right averaged initial trace in `def:parabolic-capacity`. -/
def HasZeroReferenceValues (p : Exponent) (D : ReferenceDomain n) (b : ℝ)
    (u : Space n × ℝ → ℝ) : Prop :=
  AEStronglyMeasurable u (volume.restrict (continuation D b)) ∧
  (∃ w : ℝ → SobolevZero p D.isOpen,
    MemLp w p.q (volume.restrict (Ioi b)) ∧
    ∀ᵐ t ∂volume.restrict (Ioi b),
      ((w t).val.fst : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
        fun x => u (x,t)) ∧
  Tendsto (fun δ : {δ : ℝ // 0 < δ} => positiveInitialSquareAverage D.carrier b u δ δ.2)
    (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (0 : ℝ≥0∞))

/-- The value and gradient are represented by one zero-lateral Bochner profile on the time set in `s:source-restriction`. -/
def HasZeroLateralProfileOn (p : Exponent) {D : Set (Space n)} (hD : IsOpen D) (I : Set ℝ)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : Prop :=
  ∃ w : ℝ → SobolevZero p hD, MemLp w p.q (volume.restrict I) ∧
    ∀ᵐ t ∂volume.restrict I,
      ((w t).val.fst : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D]
        (fun x => u (x, t)) ∧
      ((w t).val.snd : Space n → HilbertVec n) =ᵐ[FunctionSpaces.spatialMeasure D]
        (fun x => G (x, t))

/-- The same-gradient zero-lateral profile on a smooth reference base in `s:source-restriction`. -/
abbrev HasZeroLateralProfile (p : Exponent) (D : ReferenceDomain n) (I : Set ℝ)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : Prop :=
  HasZeroLateralProfileOn p D.isOpen I u G

section Affine

open Equation.LocalEnergy.Scaling (affineSpace affineSpaceHomeomorph affineTime scaledGradient)
open Equation.Internal.LocalEnergy.Scaling (scaledValue ae_affineTime_iff)

/-- Affine pullback transports the zero-lateral profile with its value and physical gradient in `eq:coefficient-scaling`. -/
theorem HasZeroLateralProfileOn.affine {p : Exponent} {D : Set (Space n)}
    (hn : 2 ≤ n) (z₀ : Space n × ℝ) {r q s : ℝ} (hr : 0 < r) (hq : 0 < q) (hs : 0 < s)
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {I : Set ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (h : HasZeroLateralProfileOn p hD I u G) :
    HasZeroLateralProfileOn p (hD.preimage (affineSpaceHomeomorph z₀.1 hr).continuous)
      (affineTime z₀.2 s ⁻¹' I)
      (scaledValue z₀.1 z₀.2 r s q u) (scaledGradient z₀.1 z₀.2 r s q G) := by
  let e := affineSpaceHomeomorph z₀.1 hr
  have hD' := hD.preimage e.continuous
  obtain ⟨w, hw, hrep⟩ := h
  obtain ⟨w', hw', hrep'⟩ :=
    exists_zeroTraceProfile_affine (q := q) z₀ hn hr hq hs hD hDb hD' I hw
  refine ⟨w', hw', ?_⟩
  have ht := (ae_affineTime_iff z₀.2 hs I
    (fun t => ((w t).val.fst : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D]
        (fun x => u (x, t)) ∧
      ((w t).val.snd : Space n → HilbertVec n) =ᵐ[FunctionSpaces.spatialMeasure D]
        (fun x => G (x, t)))).mpr hrep
  filter_upwards [ht] with t ht
  have hv := (ae_affine_slice_iff z₀ hr D
    (fun x => (w (affineTime z₀.2 s t)).val.fst x = u (x, affineTime z₀.2 s t))).mpr ht.1
  have hG := (ae_affine_slice_iff z₀ hr D
    (fun x => (w (affineTime z₀.2 s t)).val.snd x = G (x, affineTime z₀.2 s t))).mpr ht.2
  exact ⟨(hrep' t).1.trans (hv.mono fun _ hx => congrArg (q⁻¹ * ·) hx),
    (hrep' t).2.trans (hG.mono fun _ hx => congrArg ((r / q) • ·) hx)⟩

end Affine

/-- Restrict the same zero-lateral profile and both of its representatives in time in `s:source-restriction`. -/
theorem HasZeroLateralProfile.restrict {p : Exponent} {D : ReferenceDomain n}
    {I J : Set ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (h : HasZeroLateralProfile p D I u G) (hJI : J ⊆ I) :
    HasZeroLateralProfile p D J u G := by
  obtain ⟨w, hw, hrep⟩ := h
  have hm := Measure.restrict_mono (μ := (volume : Measure ℝ)) hJI le_rfl
  exact ⟨w, hw.mono_measure hm, ae_mono hm hrep⟩

/-- A full-ray profile and zero averaged initial trace supply zero reference values in `s:source-restriction`. -/
theorem HasZeroLateralProfile.zeroReferenceValues {p : Exponent} {D : ReferenceDomain n}
    {b : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (h : HasZeroLateralProfile p D (Ioi b) u G)
    (hm : AEStronglyMeasurable u (volume.restrict (continuation D b)))
    (hinit : Tendsto (fun δ : {δ : ℝ // 0 < δ} => positiveInitialSquareAverage D.carrier b u δ δ.2)
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0)) :
    HasZeroReferenceValues p D b u := by
  obtain ⟨w, hw, hrep⟩ := h
  exact ⟨hm, ⟨w, hw, hrep.mono (fun _ ht => ht.1)⟩, hinit⟩

/-- The continuation is open in `def:reduction`. -/
theorem isOpen_continuation (D : ReferenceDomain n) (b : ℝ) :
    IsOpen (continuation D b) := D.isOpen.prod isOpen_Ioi

/-- A finite reference cylinder is open in `def:parabolic-capacity`. -/
theorem isOpen_cylinder (Q : ReferenceCylinder n) : IsOpen (cylinder Q) :=
  Q.domain.isOpen.prod isOpen_Ioo

/-- The finite cylinder is contained in the continuation on its base in `def:reduction`. -/
theorem cylinder_subset_continuation (Q : ReferenceCylinder n) :
    cylinder Q ⊆ continuation Q.domain Q.bottom :=
  fun _ hz => ⟨hz.1, hz.2.1⟩

/-- Include a finite-cylinder point into the continuation in `def:reduction`. -/
def ReferenceCylinder.rayInclusion (Q : ReferenceCylinder n)
    (z : cylinder Q) : continuation Q.domain Q.bottom :=
  ⟨z.val, cylinder_subset_continuation Q z.property⟩

/-- The finite-cylinder inclusion into the continuation is an open embedding in `def:reduction`. -/
theorem ReferenceCylinder.isOpenEmbedding_rayInclusion (Q : ReferenceCylinder n) :
    Topology.IsOpenEmbedding Q.rayInclusion := by
  exact Topology.IsOpenEmbedding.inclusion (cylinder_subset_continuation Q)
    ((isOpen_cylinder Q).preimage continuous_subtype_val)

/-- Change the horizon while retaining the spatial base and absolute bottom time in `s:source-restriction`. -/
def ReferenceCylinder.withTop (Q : ReferenceCylinder n) (T : ℝ) (hT : Q.bottom < T) :
    ReferenceCylinder n :=
  ⟨Q.domain, Q.bottom, T, hT⟩

/-- Enlarging the horizon contains the earlier finite cylinder in `s:source-restriction`. -/
theorem ReferenceCylinder.cylinder_subset_withTop (Q : ReferenceCylinder n)
    {T : ℝ} (hT : Q.bottom < T) (hQT : Q.top ≤ T) :
    cylinder Q ⊆ cylinder (Q.withTop T hT) :=
  fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans_le hQT⟩

/-- Equip the unchanged smooth domain with the legacy geometry given a Lipschitz certificate in `s:source-restriction`. -/
def ReferenceDomain.toLegacy (D : ReferenceDomain n)
    (hD : Analysis.HasLipschitzBoundary D.carrier) : GeneralReference.ReferenceDomain n :=
  ⟨D.carrier, D.isOpen, D.isConnected, D.isBounded, hD⟩

/-- Retain the finite cylinder, compact set and height in the legacy capacity datum in `def:parabolic-capacity`. -/
def CapacityDatum.toLegacy (d : CapacityDatum n)
    (hD : Analysis.HasLipschitzBoundary d.domain.carrier) : GeneralReference.CapacityDatum n :=
  ⟨⟨d.domain.toLegacy hD, d.bottom, d.top, d.bottom_lt_top⟩,
    d.height, d.compactSet, d.height_pos, d.isCompact, d.subset⟩

/-- The transfer of a ball datum to the legacy carrier agrees with its prototype adapter in `def:parabolic-capacity`. -/
theorem CapacityDatum.toLegacy_ofBall (d : PParabolic.CapacityDatum n)
    (hD : Analysis.HasLipschitzBoundary (euclideanBall (n := n) d.radius)) :
    (CapacityDatum.ofBall d).toLegacy hD = GeneralReference.ofBall d := rfl

/-- Smooth and legacy zero reference values are the same condition on the common base in `def:parabolic-capacity`. -/
theorem hasZeroReferenceValues_iff_legacy (p : Exponent) (D : ReferenceDomain n)
    (hD : Analysis.HasLipschitzBoundary D.carrier) (b : ℝ) (u : Space n × ℝ → ℝ) :
    HasZeroReferenceValues p D b u ↔ GeneralReference.HasZeroReferenceValues p (D.toLegacy hD) b u := by
  unfold HasZeroReferenceValues GeneralReference.HasZeroReferenceValues
  refine and_congr_right (fun _ => and_congr_right fun _ => ?_)
  let avg (δ : ℝ) := (ENNReal.ofReal δ)⁻¹ * ∫⁻ t in Ioo b (b + δ),
    ∫⁻ x in D.carrier, ENNReal.ofReal ((u (x,t)) ^ 2)
  have hrange : range (Subtype.val : {δ : ℝ // 0 < δ} → ℝ) ∈ 𝓝[>] (0 : ℝ) := by
    change range ((↑) : Ioi (0 : ℝ) → ℝ) ∈ _
    rw [Subtype.range_coe]
    exact self_mem_nhdsWithin
  exact tendsto_comap'_iff (m := avg) hrange

/-- A negative transverse derivative gives a local epigraph with a globally Lipschitz defining graph in `s:source-restriction`. -/
private theorem exists_lipschitz_epigraph_of_transverse {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E × ℝ → ℝ} (hF : ContDiffAt ℝ 1 F (0, 0)) (hzero : F (0, 0) = 0)
    (hneg : fderiv ℝ F (0, 0) (0, 1) < 0) :
    ∃ (K : ℝ≥0) (g : E → ℝ), LipschitzWith K g ∧ g 0 = 0 ∧
      ∀ᶠ z : E × ℝ in 𝓝 (0, 0), F z < 0 ↔ g z.1 < z.2 := by
  let L := fderiv ℝ F (0, 0)
  let c := L (0, 1)
  have hc : c < 0 := hneg
  have hL (t : ℝ) : L (0, t) = t * c := by
    have h : (0, t) = t • ((0, 1) : E × ℝ) := by simp
    rw [h, map_smul]
    rfl
  have hinv : (L ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    let J := (LinearEquiv.smulOfNeZero ℝ ℝ c hc.ne).toContinuousLinearEquiv
    refine ⟨J, ?_⟩
    apply ContinuousLinearMap.ext
    intro t
    change c * t = L (0, t)
    rw [hL, mul_comm]
  let g₀ := hF.implicitFunction one_ne_zero hinv
  have hg₀ : g₀ 0 = 0 := hF.implicitFunction_apply_self one_ne_zero hinv
  have hg := hF.hasStrictFDerivAt_implicitFunction one_ne_zero hinv
  obtain ⟨K, T, hT, hLip⟩ := hg.exists_lipschitzOnWith
  obtain ⟨g, hgLip, hgg⟩ := hLip.extend_real
  have hT0 := mem_of_mem_nhds hT
  have hg0 : g 0 = 0 := (hgg hT0).symm.trans hg₀
  let ε : ℝ≥0 := ⟨-c / 2, by linarith⟩
  have hε : 0 < ε := by exact_mod_cast (show 0 < -c / 2 by linarith)
  have hR : HasStrictFDerivAt (fun z => F z - L z) (0 : E × ℝ →L[ℝ] ℝ) (0, 0) := by
    have h : HasStrictFDerivAt (fun z => F z - L z) (L - L) (0, 0) :=
      (hF.hasStrictFDerivAt_fderiv one_ne_zero).sub L.hasStrictFDerivAt
    rwa [sub_self] at h
  obtain ⟨S, hS, hRlip⟩ := hR.exists_lipschitzOnWith_of_nnNorm_lt ε (by simpa using hε)
  have hanti (x : E) {a b : ℝ} (ha : (x, a) ∈ S) (hb : (x, b) ∈ S) (hab : a < b) :
      F (x, b) < F (x, a) := by
    have hdist : ‖((x, b) : E × ℝ) - (x, a)‖ = b - a := by
      simp [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab.le),
        max_eq_right (sub_nonneg.mpr hab.le)]
    have hbound := (lipschitzOnWith_iff_norm_sub_le.mp hRlip) hb ha
    rw [hdist, Real.norm_eq_abs] at hbound
    have hdiff : L (x, b) - L (x, a) = (b - a) * c := by
      rw [← map_sub, Prod.mk_sub_mk, sub_self, hL]
    have hupper := (abs_le.mp hbound).2
    change _ ≤ (-c / 2) * (b - a) at hupper
    have hmul := mul_neg_of_pos_of_neg (sub_pos.mpr hab) hc
    linarith only [hupper, hdiff, hmul]
  have hRoot : ∀ᶠ x in 𝓝 (0 : E), F (x, g₀ x) = 0 := by
    simpa only [hzero] using hF.eventually_apply_implicitFunction one_ne_zero hinv
  have hGraph : Tendsto (fun x : E => (x, g₀ x)) (𝓝 0) (𝓝 (0, 0)) := by
    have hcont : ContinuousAt (fun x : E => (x, g₀ x)) 0 :=
      continuousAt_id.prodMk hg.continuousAt
    simpa only [hg₀] using hcont.tendsto
  have hGraphS : ∀ᶠ x in 𝓝 (0 : E), (x, g₀ x) ∈ S := hGraph hS
  have hfst : Tendsto (Prod.fst : E × ℝ → E) (𝓝 (0, 0)) (𝓝 0) :=
    continuous_fst.continuousAt
  refine ⟨K, g, hgLip, hg0, ?_⟩
  filter_upwards [hS, hfst hT, hfst hRoot, hfst hGraphS] with z hz hzT hzR hzS
  rw [← hgg hzT]
  constructor
  · intro hn
    by_contra! hle
    rcases hle.lt_or_eq with hlt | he
    · exact (not_lt_of_ge (hzR ▸ (hanti z.1 hz hzS hlt).le)) hn
    · exact (ne_of_lt hn) ((congrArg (fun t => F (z.1, t)) he).trans hzR)
  · intro hlt
    exact (hanti z.1 hzS hz hlt).trans_eq hzR

/-- A smooth reference base has Lipschitz boundary on the same spatial set in `s:source-restriction`. -/
theorem smoothBoundary_hasLipschitzBoundary (D : ReferenceDomain n) :
    Analysis.HasLipschitzBoundary D.carrier := by
  intro x hx
  obtain ⟨V, f, hV, hxV, hf, hfzero, hfd, hside⟩ := D.smooth x hx
  let J := HilbertVec.continuousLinearEquivVec n
  let L : HilbertVec n →L[ℝ] ℝ := fderiv ℝ f x ∘L J.toContinuousLinearMap
  have hfAt := (hf x hxV).contDiffAt (hV.mem_nhds hxV)
  have hL : L ≠ 0 := by
    intro hL0
    apply hfd
    rw [fderivWithin_of_mem_nhds (hV.mem_nhds hxV)]
    apply ContinuousLinearMap.ext
    intro y
    have he := DFunLike.congr_fun hL0 (J.symm y)
    change fderiv ℝ f x (J (J.symm y)) = 0 at he
    simpa only [ContinuousLinearEquiv.apply_symm_apply, zero_apply] using he
  have hw : ∃ w : HilbertVec n, L w ≠ 0 := by
    by_contra! h
    apply hL
    ext y
    exact h y
  obtain ⟨w, hw⟩ := hw
  obtain ⟨v, hv⟩ : ∃ v : HilbertVec n, L v < 0 := by
    rcases lt_or_gt_of_ne hw with h | h
    · exact ⟨w, h⟩
    · exact ⟨-w, by rw [map_neg]; exact neg_neg_of_pos h⟩
  have hvzero : v ≠ 0 := by
    intro hvzero
    simp [hvzero] at hv
  let e := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvzero)
  have heL : L e < 0 := by
    change L (‖v‖⁻¹ • v) < 0
    rw [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hvzero)) hv
  let M : HilbertVec n × ℝ →L[ℝ] HilbertVec n :=
    ContinuousLinearMap.fst ℝ _ _ +
      (ContinuousLinearMap.toSpanSingleton ℝ e).comp (ContinuousLinearMap.snd ℝ _ _)
  let Φ : HilbertVec n × ℝ → Space n := fun z => x + J (M z)
  have hΦ0 : Φ (0, 0) = x := by
    change x + J (M 0) = x
    simp
  have hΦ : ContDiff ℝ 1 Φ :=
    contDiff_const.add (J.toContinuousLinearMap.contDiff.comp M.contDiff)
  let F := f ∘ Φ
  have hF : ContDiffAt ℝ 1 F (0, 0) := by
    have hf' : ContDiffAt ℝ 1 f (Φ (0, 0)) := by
      rw [hΦ0]
      exact hfAt.of_le (by norm_num)
    exact hf'.comp (0, 0) hΦ.contDiffAt
  have hFzero : F (0, 0) = 0 := by
    change f (Φ (0, 0)) = 0
    rwa [hΦ0]
  have hFneg : fderiv ℝ F (0, 0) (0, 1) < 0 := by
    have hΦder : HasFDerivAt Φ (J.toContinuousLinearMap.comp M) (0, 0) :=
      (J.toContinuousLinearMap.comp M).hasFDerivAt.const_add x
    have hfdAt := (hfAt.differentiableAt (by simp)).hasFDerivAt
    have hcomp := (hΦ0.symm ▸ hfdAt).comp (0, 0) hΦder
    rw [hcomp.fderiv, hΦ0]
    change L (M (0, 1)) < 0
    have hm : M (0, 1) = e := by simp [M]
    rwa [hm]
  obtain ⟨K, g, hg, hg0, hgside⟩ := exists_lipschitz_epigraph_of_transverse hF hFzero hFneg
  let T : HilbertVec n → HilbertVec n × ℝ := fun w =>
    (Analysis.Internal.tangentialPart e w, inner ℝ e w)
  have hinner : Continuous (fun w : HilbertVec n => inner ℝ e w) :=
    continuous_const.inner continuous_id
  have hT : Continuous T :=
    (continuous_id.sub (hinner.smul (continuous_const (y := e)))).prodMk hinner
  have hT0 : T 0 = (0, 0) := by simp [T, Analysis.Internal.tangentialPart]
  have hφT (w : HilbertVec n) : Φ (T w) = x + J w := by
    have hsum : M (T w) = w := by
      change Analysis.Internal.tangentialPart e w + inner ℝ e w • e = w
      exact sub_add_cancel _ _
    change x + J (M (T w)) = x + J w
    rw [hsum]
  have hs : ∀ᶠ w : HilbertVec n in 𝓝 0,
      f (x + J w) < 0 ↔ g (T w).1 < (T w).2 := by
    have ht : Tendsto T (𝓝 0) (𝓝 (0, 0)) := hT.continuousAt.tendsto.trans (by rw [hT0])
    filter_upwards [ht hgside] with w hw
    change F (T w) < 0 ↔ g (T w).1 < (T w).2 at hw
    simpa only [F, Function.comp_apply, hφT w] using hw
  have hlocal : ∀ᶠ w : HilbertVec n in 𝓝 0, x + J w ∈ V := by
    have ht : Tendsto (fun w : HilbertVec n => x + J w) (𝓝 0) (𝓝 x) := by
      have hcont : ContinuousAt (fun w : HilbertVec n => x + J w) 0 :=
        ((continuous_const (y := x)).add J.continuous).continuousAt
      have hh := hcont.tendsto
      change Tendsto (fun w : HilbertVec n => x + J w) (𝓝 0) (𝓝 (x + J 0)) at hh
      simpa only [map_zero, add_zero] using hh
    exact ht (hV.mem_nhds hxV)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hs.and hlocal)
  refine ⟨r, hr, e, he, K, g, hg, hg0, fun y hy => ?_⟩
  have hmem : HilbertVec.ofVec (y - x) ∈ Metric.ball (0 : HilbertVec n) r := by
    rwa [Metric.mem_ball, dist_zero_right]
  obtain ⟨hgraph, hyV⟩ := hball hmem
  have hxy : x + J (HilbertVec.ofVec (y - x)) = y := by
    change x + (HilbertVec.ofVec (y - x)).toVec = y
    rw [HilbertVec.toVec_ofVec, add_comm x, sub_add_cancel]
  rw [hxy] at hgraph hyV
  have hiff : y ∈ D.carrier ↔ f y < 0 := by
    have h := Set.ext_iff.mp hside y
    simpa only [mem_inter_iff, mem_ofPred_eq, hyV, and_true, true_and] using h
  exact hiff.trans hgraph

/-- The nonball solver view retains the source domain’s exact spatial set in `s:source-restriction`. -/
def ReferenceDomain.toSolverDomain (D : ReferenceDomain n) :
    GeneralReference.ReferenceDomain n :=
  D.toLegacy (smoothBoundary_hasLipschitzBoundary D)

/-- The obstacle on the Lipschitz solver domain has the same values and support in `def:reduction`. -/
def ObstacleDatum.toSolverDatum {D : ReferenceDomain n} {b : ℝ} (ψ : ObstacleDatum D b) :
    GeneralReference.ObstacleDatum D.toSolverDomain b :=
  ⟨ψ.function, ψ.nonneg, ψ.bounded, ψ.compactSupport, ψ.support_subset⟩

/-- The solver datum for `s:source-restriction` retains the compact set, height and both times. -/
def CapacityDatum.toSolverDatum (d : CapacityDatum n) : GeneralReference.CapacityDatum n :=
  d.toLegacy (smoothBoundary_hasLipschitzBoundary d.domain)

/-- The ball and nonball adapters give definitionally the same legacy datum
for ball inputs in `def:parabolic-capacity`. -/
theorem CapacityDatum.toSolverDatum_ofBall (d : PParabolic.CapacityDatum n) :
    (CapacityDatum.ofBall d).toSolverDatum = GeneralReference.ofBall d :=
  CapacityDatum.toLegacy_ofBall d _

end PParabolic.Coefficient
