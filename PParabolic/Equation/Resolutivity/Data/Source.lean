/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The derivative fields are fixed coordinate difference-quotient
representatives of the same resolvent representative. -/
module

public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.FunctionSpaces.Sobolev.SobolevClasses
public import PParabolic.FunctionSpaces.Sobolev.WeakGradient
public import PParabolic.Equation.Resolutivity.Data.Lipschitz
public import PParabolic.Equation.Resolutivity.Data.Euler
public import PParabolic.Equation.Resolutivity.Data.SourceBridges
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Data
end Wiener.Resolutivity.Data


@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff

namespace Wiener.Resolutivity.Data

private theorem source_spatial_constant_nonneg {n : ℕ} (hn : 1 ≤ n)
    {T Lx : ℝ} (hT : 0 < T)
    (G : PParabolic.Space n × Icc (0 : ℝ) T → ℝ)
    (hsp : ∀ t x y, |G (x, t) - G (y, t)| ≤
      Lx * PParabolic.spatialLength (x - y)) : 0 ≤ Lx := by
  let t₀ : Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT.le⟩⟩
  let i : Fin n := ⟨0, Nat.zero_lt_one.trans_le hn⟩
  let y : PParabolic.Space n := Pi.single i (1 : ℝ)
  have hy : 0 < PParabolic.spatialLength y := by
    rw [PParabolic.spatialLength]
    have hterm : 0 < y i ^ 2 := by simp [y]
    have hsum : y i ^ 2 ≤ ∑ j : Fin n, y j ^ 2 :=
      Finset.single_le_sum (fun j hj => sq_nonneg (y j)) (Finset.mem_univ i)
    exact Real.sqrt_pos.2 (lt_of_lt_of_le hterm hsum)
  by_contra hnot
  have hneg : Lx < 0 := lt_of_not_ge hnot
  have hprod : Lx * PParabolic.spatialLength y < 0 :=
    mul_neg_of_neg_of_pos hneg hy
  have hvec : (0 : PParabolic.Space n) - (-y) = y := by
    ext j
    simp
  have hbound := hsp t₀ 0 (-y)
  rw [hvec] at hbound
  linarith [abs_nonneg (G (0, t₀) - G (-y, t₀))]

private theorem source_time_constant_nonneg {n : ℕ} {T Lt : ℝ}
    (hT : 0 < T) (G : PParabolic.Space n × Icc (0 : ℝ) T → ℝ)
    (htime : ∀ x s t, |G (x, t) - G (x, s)| ≤
      Lt * |(t : ℝ) - (s : ℝ)|) : 0 ≤ Lt := by
  let s₀ : Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT.le⟩⟩
  let t₀ : Icc (0 : ℝ) T := ⟨T, ⟨hT.le, le_rfl⟩⟩
  by_contra hnot
  have hneg : Lt < 0 := lt_of_not_ge hnot
  have hdist : |(t₀ : ℝ) - (s₀ : ℝ)| = T := by
    rw [show (t₀ : ℝ) = T by rfl, show (s₀ : ℝ) = 0 by rfl]
    simp [abs_of_pos hT]
  have hprod : Lt * |(t₀ : ℝ) - (s₀ : ℝ)| < 0 := by
    rw [hdist]
    exact mul_neg_of_neg_of_pos hneg hT
  rw [hdist] at hprod
  have hbound := htime (0 : PParabolic.Space n) s₀ t₀
  rw [hdist] at hbound
  linarith [abs_nonneg (G (0, t₀) - G (0, s₀))]

private theorem source_sup_bounds {n : ℕ} {T : ℝ}
    (hT : 0 < T) (G : PParabolic.Space n × Icc (0 : ℝ) T → ℝ)
    (hG : Continuous G)
    (hSupport : ∃ K : Set (PParabolic.Space n), IsCompact K ∧
      ∀ t x, x ∉ K → G (x, t) = 0) :
    let sourceSup : ℝ :=
      sSup (Set.range fun z : PParabolic.Space n × Icc (0 : ℝ) T => |G z|)
    0 ≤ sourceSup ∧ ∀ z, |G z| ≤ sourceSup := by
  classical
  intro sourceSup
  rcases hSupport with ⟨K, hK, hzero⟩
  let absG : PParabolic.Space n × Icc (0 : ℝ) T → ℝ := fun z => |G z|
  have hAbsG : Continuous absG := continuous_abs.comp hG
  have hKprod : IsCompact (K ×ˢ (Set.univ : Set (Icc (0 : ℝ) T))) :=
    hK.prod isCompact_univ
  have hImage : IsCompact
      (absG '' (K ×ˢ (Set.univ : Set (Icc (0 : ℝ) T)))) :=
    hKprod.image hAbsG
  have hImageBdd : BddAbove
      (absG '' (K ×ˢ (Set.univ : Set (Icc (0 : ℝ) T)))) := hImage.bddAbove
  have hRangeSub : Set.range absG ⊆
      (absG '' (K ×ˢ (Set.univ : Set (Icc (0 : ℝ) T)))) ∪ {0} := by
    rintro r ⟨⟨x, t⟩, rfl⟩
    by_cases hx : x ∈ K
    · left
      exact ⟨(x, t), ⟨hx, Set.mem_univ t⟩, rfl⟩
    · right
      simp [absG, hzero t x hx]
  have hRangeBdd : BddAbove (Set.range absG) := by
    rcases hImageBdd with ⟨C, hC⟩
    refine ⟨max C 0, ?_⟩
    intro r hr
    rcases hRangeSub hr with hImage | hr0
    · exact (hC hImage).trans (le_max_left _ _)
    · rw [Set.mem_singleton_iff.mp hr0]
      exact le_max_right _ _
  let tzero : Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT.le⟩⟩
  have hbound (z : PParabolic.Space n × Icc (0 : ℝ) T) :
      absG z ≤ sourceSup := le_csSup hRangeBdd ⟨z, rfl⟩
  constructor
  · exact le_trans (abs_nonneg (G (0, tzero))) (hbound (0, tzero))
  · intro z
    exact hbound z

private theorem source_setIntegral_eq_integral_of_tsupport
    {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [T2Space α]
    {μ : Measure α} {Q : Set α} {f : α → ℝ}
    (hzero : ∀ x, x ∉ Q → f x = 0) :
    (∫ x in Q, f x ∂μ) = ∫ x, f x ∂μ := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  exact hzero

private theorem source_integrable_of_ae_bound_zero_outside_compact
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X]
    [BorelSpace X] [LocallyCompactSpace X] {μ : Measure X}
    [IsLocallyFiniteMeasure μ] {f : X → ℝ} {K : Set X}
    (hK : IsCompact K) (hf : AEStronglyMeasurable f μ) (C : ℝ)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C)
    (hzero : ∀ x, x ∉ K → f x = 0) : Integrable f μ := by
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hKfinite : μ K < (⊤ : ℝ≥0∞) := hK.measure_lt_top
  have hKfin : IsFiniteMeasure (μ.restrict K) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hKfinite⟩
  have hboundK : ∀ᵐ x ∂μ.restrict K, ‖f x‖ ≤ C := by
    rw [ae_restrict_iff' hKmeas]
    filter_upwards [hbound] with x hx hxK
    exact hx
  have hKInt : Integrable f (μ.restrict K) :=
    @Integrable.of_bound X ℝ _ _ (μ.restrict K) hKfin f hf.restrict C hboundK
  have hInd : Integrable (K.indicator f) μ :=
    (integrable_indicator_iff hKmeas).2 hKInt
  have hEq : f =ᵐ[μ] K.indicator f := by
    filter_upwards with x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, hzero x hx]
  exact hInd.congr hEq.symm

/-- Assuming `hW1p`, `hsp`, and `htime` give the Sobolev slice and spatial and time
Lipschitz bounds for `G`, there is a continuous resolvent representative whose
quotient-limit derivatives satisfy the stated weak identities, `MemLp` bounds,
and essential derivative bounds on the cylinder. -/
theorem _root_.PParabolic.Equation.Internal.Resolutivity.Data.exists_resolvent_source_on_bounded_open
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {T Lx Lt : ℝ}
    (hT : 0 < T)
    (G : PParabolic.Space n × Icc (0 : ℝ) T → ℝ) (hG : Continuous G)
    (hSupport : ∃ K : Set (PParabolic.Space n), IsCompact K ∧
      ∀ t x, x ∉ K → G (x, t) = 0)
    (hW1p : ∀ t : Icc (0 : ℝ) T,
      ∃ z : PParabolic.Sobolev p
        (isOpen_univ : IsOpen (Set.univ : Set (PParabolic.Space n))),
        (z.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => G (x, t))
    (hsp : ∀ t x y, |G (x, t) - G (y, t)| ≤
      Lx * PParabolic.spatialLength (x - y))
    (htime : ∀ x s t, |G (x, t) - G (x, s)| ≤
      Lt * |(t : ℝ) - (s : ℝ)|)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDbdd : Bornology.IsBounded D) :
    let data : Icc (0 : ℝ) T → Lp ℝ 2 (volume : Measure (PParabolic.Space n)) :=
      fun t => PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t
    let sourceSup : ℝ :=
      sSup (Set.range fun z : PParabolic.Space n × Icc (0 : ℝ) T => |G z|)
    ∀ lam : ℝ, (hlam : 0 < lam) →
      ∃ F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ,
        Continuous F ∧
        (∀ t, (fun x => F (x, t)) =ᵐ[volume]
          fun x => (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.fst x) ∧
        let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo (0 : ℝ) T
        let Fbar : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F
        let a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
          PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit Fbar
        let b : PParabolic.Space n × ℝ → ℝ :=
          PParabolic.Equation.Internal.Resolutivity.Data.temporalDifferenceQuotientLimit Fbar
        ContinuousOn F (closure D ×ˢ (Set.univ : Set (Icc (0 : ℝ) T))) ∧
        Measurable a ∧ Measurable b ∧
        MemLp Fbar (⊤ : ℝ≥0∞) (volume.restrict Q) ∧
        MemLp a (⊤ : ℝ≥0∞) (volume.restrict Q) ∧
        MemLp b (⊤ : ℝ≥0∞) (volume.restrict Q) ∧
        (∀ t : Icc (0 : ℝ) T, ∀ i : Fin n,
          PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn D i (fun x => F (x, t))
            (fun x => a (x, (t : ℝ)) i)) ∧
        (∀ i : Fin n, ∀ φ : PParabolic.Space n × ℝ → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
          (∫ z in Q, Fbar z * (fderiv ℝ φ z) (PParabolic.FunctionSpaces.Internal.basisVec i, 0) ∂volume) =
            -(∫ z in Q, a z i * φ z ∂volume)) ∧
        (∀ᵐ z ∂(volume.restrict Q), ‖a z‖ ≤ Lx) ∧
        (∀ᵐ z ∂(volume.restrict Q), |b z| ≤ Lt) ∧
        (∀ t : Icc (0 : ℝ) T,
          (fun x : PParabolic.Space n => a (x, (t : ℝ))) =ᵐ[volume]
            (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.snd) ∧
        Measurable (fun z => PParabolic.Equation.pFlux p (a z)) ∧
        (∀ᵐ z ∂(volume.restrict Q),
          ‖PParabolic.Equation.pFlux p (a z)‖ ≤ Lx ^ (p.val - 1)) ∧
        (∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
          HasCompactSupport φ → tsupport φ ⊆ Q →
          -(∫ z in Q, Fbar z * (fderiv ℝ φ z (0, 1)) ∂volume) =
            ∫ z in Q, b z * φ z ∂volume) ∧
        (∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
          HasCompactSupport φ → tsupport φ ⊆ Q →
          ∫ z in Q,
              (-Fbar z * (fderiv ℝ φ z (0, 1)) +
                inner ℝ (PParabolic.Equation.pFlux p (a z)) (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z)) ∂volume =
            ∫ z in Q,
              (b z - (Fbar z - G (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)) / lam) * φ z ∂volume) ∧
        (∀ᵐ z ∂(volume.restrict Q),
          |b z - (Fbar z - G (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)) / lam| ≤
            Lt + 2 * sourceSup / lam) := by
  classical
  intro data sourceSup lam hlam
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo (0 : ℝ) T
  have hSup := Wiener.Resolutivity.Data.source_sup_bounds hT G hG hSupport
  dsimp only at hSup
  rcases hSup with ⟨hSupNonneg, hGbound⟩
  have hLx : 0 ≤ Lx := Wiener.Resolutivity.Data.source_spatial_constant_nonneg hn hT G hsp
  have hLt : 0 ≤ Lt := Wiener.Resolutivity.Data.source_time_constant_nonneg hT G htime
  have hFexists := PParabolic.Equation.Internal.Resolutivity.Data.exists_unique_jointly_continuous_resolvent_source
    hn p hT G hG hSupport hW1p hsp htime lam hlam
  rcases hFexists with ⟨F, hFcont, hFslice, _hFunique, hFjoint, hFbound, _hFnorm⟩
  let Fbar : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F
  let a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit Fbar
  let b : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.Resolutivity.Data.temporalDifferenceQuotientLimit Fbar
  have hFbarCont : Continuous (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) := by
    have hct : Continuous (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT) := by
      have hraw : Continuous (fun t : ℝ => min (max t 0) T) :=
        (((continuous_id.max continuous_const).min continuous_const))
      exact hraw.subtype_mk (fun t => (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT t).property)
    change Continuous (fun z : PParabolic.Space n × ℝ => F (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2))
    exact hFcont.comp (continuous_fst.prodMk (hct.comp continuous_snd))
  have hFbarBound : ∀ z, |(PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) z| ≤ sourceSup := by
    intro z
    exact hFbound z.1 (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)
  have hFbarMem : MemLp (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (⊤ : ℝ≥0∞) volume := by
    exact memLp_top_of_bound hFbarCont.aestronglyMeasurable sourceSup
      (Filter.Eventually.of_forall fun z => by
        simpa only [Real.norm_eq_abs] using hFbarBound z)
  have hFbarMemQ : MemLp (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (⊤ : ℝ≥0∞)
      (volume.restrict Q) := hFbarMem.restrict Q
  have hFsp : ∀ t x y, dist (F (x, t)) (F (y, t)) ≤
      Lx * PParabolic.spatialLength (x - y) := by
    intro t x y
    have h := hFjoint x y t t
    simpa [Real.dist_eq] using h
  have hFtime : ∀ x s t, dist (F (x, s)) (F (x, t)) ≤ Lt * dist s t := by
    intro x s t
    have h := hFjoint x x s t
    have hvec : x - x = (0 : PParabolic.Space n) := by ext i; simp
    rw [hvec] at h
    have hzero : PParabolic.spatialLength ((0 : PParabolic.Space n)) = 0 := by
      simp [PParabolic.spatialLength]
    rw [hzero, mul_zero, zero_add] at h
    simpa only [Real.dist_eq, Subtype.dist_eq, abs_sub_comm] using h
  have hFspHilbert : ∀ t x y, dist (F (x, t)) (F (y, t)) ≤
      Lx * ‖PParabolic.HilbertVec.ofVec (x - y)‖ := by
    intro t x y
    simpa only [PParabolic.Analysis.spatialLength_eq_norm] using hFsp t x y
  have hDer := PParabolic.Equation.Internal.Resolutivity.Data.jointly_borel_spatial_time_derivatives
    hT hLx hLt F hFcont hFspHilbert hFtime
  rcases hDer with ⟨haMeas, hbMeas, haBound, hbBound, hSliceWeak,
    _hTimeWeak, hLocalLp⟩
  have hDmeas : MeasurableSet Q := (hD.prod isOpen_Ioo).measurableSet
  have haBoundQ : ∀ᵐ z ∂(volume.restrict Q), ‖a z‖ ≤ Lx := by
    dsimp [a]
    exact (ae_restrict_iff' hDmeas).2 <| haBound.mono fun _ hz _ => hz
  have hbBoundQ : ∀ᵐ z ∂(volume.restrict Q), |b z| ≤ Lt := by
    dsimp [b]
    exact (ae_restrict_iff' hDmeas).2 <| hbBound.mono fun _ hz _ => hz
  have hLocalLpQ := hLocalLp D hD hDbdd
  have hSpatialWeak (t : Icc (0 : ℝ) T) (i : Fin n) :
      PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn D i (fun x => F (x, t))
        (fun x => a (x, (t : ℝ)) i) := by
    intro φ hφ hcompact hsupport
    have hdf : tsupport (fun x : PParabolic.Space n =>
        fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) ⊆ D :=
      (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)).trans hsupport
    have hleft : (∫ x in D, F (x, t) * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)
        ∂volume) = ∫ x, F (x, t) * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hx' : x ∉ tsupport (fun y : PParabolic.Space n =>
          fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i)) := fun hm => hx (hdf hm)
      rw [image_eq_zero_of_notMem_tsupport hx', mul_zero]
    have hright : (∫ x in D, (a (x, (t : ℝ)) i) * φ x ∂volume) =
        ∫ x, (a (x, (t : ℝ)) i) * φ x ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (hsupport hm)), mul_zero]
    rw [hleft, hright]
    simpa [a] using hSliceWeak t i φ hφ hcompact
      (Set.Subset.trans hsupport (Set.subset_univ D))
  have hFbarEq : ∀ x (t : Icc (0 : ℝ) T),
      Fbar (x, (t : ℝ)) = F (x, t) := by
    intro x t
    simp [Fbar, PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime,
      max_eq_left t.property.1, min_eq_left t.property.2]
  have hSpaceTimeSpatialWeak (i : Fin n) :
      ∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ → tsupport φ ⊆ Q →
        (∫ z in Q, Fbar z * (fderiv ℝ φ z) (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
          ∂volume) = -(∫ z in Q, a z i * φ z ∂volume) := by
    intro φ hφ hcompact hsupport
    let K : Set (PParabolic.Space n × ℝ) := tsupport φ
    let dφ : PParabolic.Space n × ℝ → ℝ := fun z =>
      (fderiv ℝ φ z) (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
    let fLeft : PParabolic.Space n × ℝ → ℝ := fun z => Fbar z * dφ z
    let fRight : PParabolic.Space n × ℝ → ℝ := fun z => a z i * φ z
    have hK : IsCompact K := hcompact.isCompact
    have hdφCont : Continuous dφ := by
      exact ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    obtain ⟨Cφ₀, hCφ₀⟩ := (hK.image (continuous_norm.comp hdφCont)).bddAbove
    let Cφ : ℝ := max Cφ₀ 0
    have hCφNonneg : 0 ≤ Cφ := le_max_right _ _
    have hCφ (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : ‖dφ z‖ ≤ Cφ := by
      exact (hCφ₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
    have hφCont : Continuous φ := hφ.continuous
    obtain ⟨Cψ₀, hCψ₀⟩ := (hK.image (continuous_norm.comp hφCont)).bddAbove
    let Cψ : ℝ := max Cψ₀ 0
    have hCψNonneg : 0 ≤ Cψ := le_max_right _ _
    have hCψ (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : ‖φ z‖ ≤ Cψ := by
      exact (hCψ₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
    have hdφSupport : tsupport dφ ⊆ K := by
      exact (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i, 0) (f := φ))
    have hφZero : ∀ z, z ∉ K → φ z = 0 := by
      intro z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hdφZero : ∀ z, z ∉ K → dφ z = 0 := by
      intro z hz
      exact image_eq_zero_of_notMem_tsupport (fun hm => hz (hdφSupport hm))
    have hLeftBound : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
        ‖fLeft z‖ ≤ sourceSup * Cφ := by
      filter_upwards [] with z
      by_cases hz : z ∈ K
      · calc
          ‖fLeft z‖ = |Fbar z| * |dφ z| := by simp [fLeft, Real.norm_eq_abs]
          _ ≤ sourceSup * |dφ z| :=
            mul_le_mul_of_nonneg_right (hFbarBound z) (abs_nonneg _)
          _ ≤ sourceSup * Cφ :=
            mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hCφ z hz)
              hSupNonneg
      · simp [fLeft, hdφZero z hz]
        exact mul_nonneg hSupNonneg hCφNonneg
    have hAiMeas : Measurable (fun z : PParabolic.Space n × ℝ => a z i) := by
      exact (PiLp.continuous_apply 2 _ i).measurable.comp haMeas
    have hAiBound : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
        |a z i| ≤ Lx := by
      filter_upwards [haBound] with z hz
      exact (le_trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (a z) i) hz)
    have hRightBound : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
        ‖fRight z‖ ≤ Lx * Cψ := by
      filter_upwards [hAiBound] with z hazi
      by_cases hz : z ∈ K
      · calc
          ‖fRight z‖ = |a z i| * |φ z| := by simp [fRight, Real.norm_eq_abs]
          _ ≤ Lx * |φ z| := mul_le_mul_of_nonneg_right hazi (abs_nonneg _)
          _ ≤ Lx * Cψ :=
            mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hCψ z hz)
              hLx
      · simp [fRight, hφZero z hz]
        exact mul_nonneg hLx hCψNonneg
    have hLeftZero : ∀ z, z ∉ K → fLeft z = 0 := by
      intro z hz
      simp [fLeft, hdφZero z hz]
    have hRightZero : ∀ z, z ∉ K → fRight z = 0 := by
      intro z hz
      simp [fRight, hφZero z hz]
    have hLeftCont : Continuous fLeft := hFbarCont.mul hdφCont
    have hLeftInt : Integrable fLeft (volume : Measure (PParabolic.Space n × ℝ)) :=
      Wiener.Resolutivity.Data.source_integrable_of_ae_bound_zero_outside_compact hK
        hLeftCont.aestronglyMeasurable (sourceSup * Cφ) hLeftBound hLeftZero
    have hRightInt : Integrable fRight (volume : Measure (PParabolic.Space n × ℝ)) :=
      Wiener.Resolutivity.Data.source_integrable_of_ae_bound_zero_outside_compact hK
        (hAiMeas.mul hφCont.measurable).aestronglyMeasurable
        (Lx * Cψ) hRightBound hRightZero
    have hLeftProdInt : Integrable fLeft
        ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ)) := by
      simpa only [Measure.volume_eq_prod] using hLeftInt
    have hRightProdInt : Integrable fRight
        ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ)) := by
      simpa only [Measure.volume_eq_prod] using hRightInt
    have hLeftFubini := integral_prod_symm fLeft hLeftProdInt
    have hRightFubini := integral_prod_symm fRight hRightProdInt
    have hRightFubini' :
        (∫ z : PParabolic.Space n × ℝ, fRight z ∂volume) =
          ∫ t : ℝ, ∫ x : PParabolic.Space n, fRight (x, t) ∂volume ∂volume := by
      simpa only [Measure.volume_eq_prod] using hRightFubini
    have hSliceEq (t : ℝ) :
        (∫ x : PParabolic.Space n, fLeft (x, t) ∂volume) =
          -(∫ x : PParabolic.Space n, fRight (x, t) ∂volume) := by
      by_cases ht : t ∈ Ioo (0 : ℝ) T
      · let tc : Icc (0 : ℝ) T := ⟨t, ⟨ht.1.le, ht.2.le⟩⟩
        let ψ : PParabolic.Space n → ℝ := fun x => φ (x, (tc : ℝ))
        have hψ := PParabolic.Equation.Internal.Resolutivity.Data.slice_contDiff_compact hφ hcompact (tc : ℝ)
        have hweak := hSliceWeak tc i ψ hψ.1 hψ.2 (Set.subset_univ _)
        calc
          _ = ∫ x : PParabolic.Space n,
              F (x, tc) * (fderiv ℝ ψ x) (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume := by
                apply integral_congr_ae
                filter_upwards [] with x
                dsimp [fLeft, dφ, ψ]
                rw [hFbarEq x tc, PParabolic.Equation.Internal.Resolutivity.Data.fderiv_slice_apply hφ (tc : ℝ) x i]
          _ = -(∫ x : PParabolic.Space n,
              a (x, (tc : ℝ)) i * ψ x ∂volume) := by
                simpa [a] using hweak
          _ = -(∫ x : PParabolic.Space n, fRight (x, t) ∂volume) := by
                apply congrArg Neg.neg
                apply integral_congr_ae
                filter_upwards [] with x
                rfl
      · have hφ0 (x : PParabolic.Space n) : φ (x, t) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hzφ
          exact ht ((hsupport hzφ).2)
        have hdφ0 (x : PParabolic.Space n) : dφ (x, t) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hdz
          exact ht ((hsupport (hdφSupport hdz)).2)
        simp [fLeft, fRight, hφ0, hdφ0]
    have hIterated :
        (∫ t : ℝ, ∫ x : PParabolic.Space n, fLeft (x, t) ∂volume ∂volume) =
          -(∫ t : ℝ, ∫ x : PParabolic.Space n, fRight (x, t) ∂volume ∂volume) := by
      calc
        _ = ∫ t : ℝ, -(∫ x : PParabolic.Space n, fRight (x, t) ∂volume) ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall hSliceEq
        _ = _ := by rw [← integral_neg]
    have hFull :
        (∫ z : PParabolic.Space n × ℝ, fLeft z ∂volume) =
          -(∫ z : PParabolic.Space n × ℝ, fRight z ∂volume) := by
      calc
        _ = ∫ t : ℝ, ∫ x : PParabolic.Space n, fLeft (x, t) ∂volume ∂volume := by
          simpa only [Measure.volume_eq_prod] using hLeftFubini
        _ = -(∫ t : ℝ, ∫ x : PParabolic.Space n, fRight (x, t) ∂volume ∂volume) := hIterated
        _ = _ := by rw [← hRightFubini']
    have hLeftSet : (∫ z in Q, fLeft z ∂volume) = ∫ z, fLeft z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have hdz : z ∉ tsupport dφ := fun hm => hz (hsupport (hdφSupport hm))
      change Fbar z * dφ z = 0
      rw [image_eq_zero_of_notMem_tsupport hdz, mul_zero]
    have hRightSet : (∫ z in Q, fRight z ∂volume) = ∫ z, fRight z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      change a z i * φ z = 0
      rw [image_eq_zero_of_notMem_tsupport (fun hm => hz (hsupport hm)), mul_zero]
    change (∫ z in Q, fLeft z ∂volume) = -(∫ z in Q, fRight z ∂volume)
    rw [hLeftSet, hRightSet]
    exact hFull
  let g : PParabolic.Space n × Icc (0 : ℝ) T → ℝ := G
  let u : Icc (0 : ℝ) T →
      PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p :=
    fun t =>
      ⟨(PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val,
        (PParabolic.FunctionSpaces.Resolutivity.mem_wholeSpaceHomogeneousGraphSubmodule_iff (n := n) p _).mp
          (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).property⟩
  have hGmeas : Measurable g := hG.measurable
  have hGlocal : ∀ K : Set (PParabolic.Space n × Icc (0 : ℝ) T), IsCompact K →
      ∃ C : ℝ, ∀ z ∈ K, ‖g z‖ ≤ C := by
    intro K hK
    let f : PParabolic.Space n × Icc (0 : ℝ) T → ℝ := fun z => ‖g z‖
    have hf : Continuous f := continuous_norm.comp hG
    have hImage : IsCompact (f '' K) := hK.image hf
    rcases hImage.bddAbove with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    intro z hz
    exact hC ⟨z, hz, rfl⟩
  have hGtwo : ∀ t : Icc (0 : ℝ) T,
      MemLp (fun x : PParabolic.Space n => g (x, t)) (2 : ℝ≥0∞) := by
    intro t
    exact PParabolic.Equation.Internal.Resolutivity.Data.sourceSlice_memLp G hG hSupport t
  have hRep : ∀ t : Icc (0 : ℝ) T,
      (fun x : PParabolic.Space n => F (x, t)) =ᵐ[volume]
        ((u t).val.fst : PParabolic.Space n → ℝ) := by
    intro t
    simpa [u, data, PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp, PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent] using hFslice t
  have hEuler : ∀ t : Icc (0 : ℝ) T,
      ∀ v : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p,
        (∫ x : PParabolic.Space n,
          (((u t).val.fst : PParabolic.Space n → ℝ) x - g (x, t)) *
            (v.val.fst : PParabolic.Space n → ℝ) x ∂volume) +
          lam * (∫ x : PParabolic.Space n,
            inner ℝ (PParabolic.Equation.pFlux p ((u t).val.snd x)) (v.val.snd x) ∂volume) = 0 := by
    intro t v
    let vSub : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule
        (n := n) p :=
      ⟨v.val, (PParabolic.FunctionSpaces.Resolutivity.mem_wholeSpaceHomogeneousGraphSubmodule_iff (n := n) p v.val).mpr
        v.property⟩
    have hClass :=
      (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent_euler_characterization p hn lam hlam (data t)).1 vSub
    have hClassEq := hClass.2.2
    have hDataAE := PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp_ae G hG hSupport t
    have hValueEq :
        (∫ x : PParabolic.Space n,
          (((u t).val.fst : PParabolic.Space n → ℝ) x - g (x, t)) *
            v.val.fst x ∂volume) =
        (∫ x : PParabolic.Space n,
          ((u t).val.fst - data t) x * v.val.fst x ∂volume) := by
      dsimp [g]
      apply integral_congr_ae
      filter_upwards [hDataAE, Lp.coeFn_sub ((u t).val.fst) (data t)] with x hx hd
      dsimp [data] at hd ⊢
      rw [hd, hx]
    rw [hValueEq]
    simpa [u, vSub] using hClassEq
  have hBridges := PParabolic.Equation.Internal.Resolutivity.Data.source_bridges hn hT hLx hLt F hFcont hFsp hFtime
  rcases hBridges with ⟨_, _, _, _, hTimeWeakBridge, hResolver⟩
  have hResolverOut := hResolver p lam g u hlam hGmeas hGlocal hGtwo hRep hEuler
  rcases hResolverOut with ⟨hGrad, hFluxMeas, hFluxBound, hTest⟩
  refine ⟨F, hFcont, ?_, ?_⟩
  · intro t
    simpa [data] using hFslice t
  · dsimp only [Q, Fbar, a, b]
    refine ⟨?_, haMeas, hbMeas, hFbarMemQ,
      hLocalLpQ.1, hLocalLpQ.2, hSpatialWeak, hSpaceTimeSpatialWeak,
      haBoundQ, hbBoundQ, hGrad, hFluxMeas, ?_, ?_, ?_, ?_⟩
    · exact hFcont.continuousOn.mono (Set.subset_univ _)
    · exact (ae_restrict_iff' hDmeas).2 <|
        hFluxBound.mono fun _ h _ => h
    · intro φ hφ hcompact hsupport
      have htest := hTimeWeakBridge φ hφ hcompact
        (Set.Subset.trans hsupport (by
          intro z hz
          exact ⟨Set.mem_univ z.1, hz.2⟩))
      let dφ : PParabolic.Space n × ℝ → ℝ := fun z => fderiv ℝ φ z (0, 1)
      let timeL : PParabolic.Space n × ℝ → ℝ := fun z =>
        (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) z * dφ z
      let timeR : PParabolic.Space n × ℝ → ℝ := fun z => b z * φ z
      have hderSupport : tsupport dφ ⊆ Q :=
        (tsupport_fderiv_apply_subset ℝ (0, 1) (f := φ)).trans hsupport
      have htimeLzero : ∀ z, z ∉ Q → timeL z = 0 := by
        intro z hz
        have hz' : z ∉ tsupport dφ := fun hm => hz (hderSupport hm)
        have hder0 : dφ z = 0 := image_eq_zero_of_notMem_tsupport hz'
        simp [timeL, hder0]
      have htimeRzero : ∀ z, z ∉ Q → timeR z = 0 := by
        intro z hz
        have hz' : z ∉ tsupport φ := fun hm => hz (hsupport hm)
        simp [timeR, image_eq_zero_of_notMem_tsupport hz']
      have hleftSet := Wiener.Resolutivity.Data.source_setIntegral_eq_integral_of_tsupport (μ := volume) htimeLzero
      have hrightSet := Wiener.Resolutivity.Data.source_setIntegral_eq_integral_of_tsupport (μ := volume) htimeRzero
      change -(∫ z in Q, timeL z ∂volume) = ∫ z in Q, timeR z ∂volume
      rw [hleftSet, hrightSet]
      simpa [timeL, timeR, dφ, a, b] using htest
    · intro φ hφ hcompact hsupport
      have hQtime : tsupport φ ⊆ (Set.univ : Set (PParabolic.Space n)) ×ˢ
          Ioo (0 : ℝ) T := by
        exact Set.Subset.trans hsupport (by
          intro z hz
          exact ⟨Set.mem_univ z.1, hz.2⟩)
      rcases hTest φ hφ hcompact hQtime with
        ⟨hFluxInt, hSourceInt, hTimeLeftInt, hTimeRightInt, hFluxEq, hTimeEq⟩
      let dφ : PParabolic.Space n × ℝ → ℝ := fun z => fderiv ℝ φ z (0, 1)
      let flux : PParabolic.Space n × ℝ → ℝ := fun z =>
        inner ℝ (PParabolic.Equation.pFlux p (a z)) (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z)
      let source : PParabolic.Space n × ℝ → ℝ := fun z =>
        ((G (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2) - (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) z) / lam) * φ z
      let lhs : PParabolic.Space n × ℝ → ℝ := fun z =>
        -(PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) z * dφ z + flux z
      let rhs : PParabolic.Space n × ℝ → ℝ := fun z =>
        (b z - ((PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) z - G (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)) / lam) * φ z
      have hTimeEq' : (∫ z, -(PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) z * dφ z ∂volume) =
          ∫ z, b z * φ z ∂volume := by
        calc
          _ = -(∫ z, (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) z * dφ z ∂volume) := by
            rw [← integral_neg]
            congr 1
            funext z
            ring
          _ = _ := hTimeEq
      have hTimeLInt : Integrable
          (fun z => -(PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) z * dφ z) volume := by
        have heq : (fun z => -(PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) z * dφ z) =
            fun z => -((PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) z * (fderiv ℝ φ z (0, 1))) := by
          funext z
          dsimp [dφ]
          ring
        exact hTimeLeftInt.neg.congr
          (Filter.Eventually.of_forall fun z => (congrFun heq z).symm)
      have hFull : (∫ z, lhs z ∂volume) = ∫ z, rhs z ∂volume := by
        calc
          _ = (∫ z, -(PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) z * dφ z ∂volume) +
                (∫ z, flux z ∂volume) := by
              rw [← integral_add hTimeLInt hFluxInt]
          _ = (∫ z, b z * φ z ∂volume) + (∫ z, source z ∂volume) := by
                rw [hTimeEq', hFluxEq]
          _ = ∫ z, (b z * φ z + source z) ∂volume := by
                symm
                exact integral_add hTimeRightInt hSourceInt
          _ = ∫ z, rhs z ∂volume := by
                apply integral_congr_ae
                filter_upwards [] with z
                dsimp [rhs, source]
                ring
      have hderSupport : tsupport dφ ⊆ Q :=
        (tsupport_fderiv_apply_subset ℝ (0, 1) (f := φ)).trans hsupport
      have hlhsZero : ∀ z, z ∉ Q → lhs z = 0 := by
        intro z hz
        have hdz : z ∉ tsupport dφ := fun hm => hz (hderSupport hm)
        have hsz : z ∉ tsupport φ := fun hm => hz (hsupport hm)
        have hgradzero : PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z = 0 := by
          apply PiLp.ext
          intro i
          simp [PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient, fderiv_of_notMem_tsupport ℝ hsz]
        have hdz0 : dφ z = 0 := image_eq_zero_of_notMem_tsupport hdz
        simp [lhs, flux, dφ, hdz0, hgradzero]
      have hrhsZero : ∀ z, z ∉ Q → rhs z = 0 := by
        intro z hz
        have hsz : z ∉ tsupport φ := fun hm => hz (hsupport hm)
        simp [rhs, image_eq_zero_of_notMem_tsupport hsz]
      have hleftSet := Wiener.Resolutivity.Data.source_setIntegral_eq_integral_of_tsupport (μ := volume) hlhsZero
      have hrightSet := Wiener.Resolutivity.Data.source_setIntegral_eq_integral_of_tsupport (μ := volume) hrhsZero
      change (∫ z in Q, lhs z ∂volume) = ∫ z in Q, rhs z ∂volume
      rw [hleftSet, hrightSet]
      exact hFull
    · filter_upwards [hbBoundQ] with z hbz
      have hFz : |(PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) z| ≤ sourceSup := hFbarBound z
      have hGz : |G (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)| ≤ sourceSup :=
        hGbound (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)
      have hdiff : |(PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) z - G (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)| ≤
          2 * sourceSup := by
        calc
          _ ≤ |(PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) z| +
              |G (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)| :=
            by
              simpa using (abs_sub_le ((PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) z) 0
                (G (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)))
          _ ≤ sourceSup + sourceSup := add_le_add hFz hGz
          _ = 2 * sourceSup := by ring
      have hquot : |((PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) z -
          G (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)) / lam| ≤ 2 * sourceSup / lam := by
        rw [abs_div, abs_of_pos hlam]
        exact div_le_div_of_nonneg_right hdiff hlam.le
      calc
        _ ≤ |b z| + |((PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) z -
            G (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)) / lam| :=
          by
            simpa using (abs_sub_le (b z) 0 (((PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) z -
              G (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)) / lam))
        _ ≤ Lt + 2 * sourceSup / lam := add_le_add hbz hquot

end Wiener.Resolutivity.Data

end
