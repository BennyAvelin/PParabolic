/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing
public import PParabolic.FunctionSpaces.GelfandTriple.DirichletTimeReflection
public import PParabolic.FunctionSpaces.ParabolicSobolev.FiniteSmoothSourceAction
public import PParabolic.GeneralReference.ReferenceDomain
import PParabolic.Equation.Weak.Basic.Adapters
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral

/-! Finite-input results for smooth majorant selection on arbitrary reference domains. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace PParabolic.GeneralReference

/-- A nonnegative time kernel preserves an indicator lower bound after integration when the profile dominates the product of the two indicators almost everywhere. -/
private theorem finite_majorant_time_convolution_lower_bound
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (B : Set α) (J : Set β) (k : β → ℝ)
    (hkInt : Integrable (fun s => k s * J.indicator (fun _ : β => (1 : ℝ)) s) ν)
    (hkNonneg : ∀ s, 0 ≤ k s)
    (r : β → α → ℝ) (F : α → ℝ)
    (hFint : ∀ᵐ x ∂μ, Integrable (fun s => k s * r s x) ν)
    (hFrep : ∀ᵐ x ∂μ, F x = ∫ s, k s * r s x ∂ν)
    (hrNonneg : ∀ᵐ x ∂μ, ∀ᵐ s ∂ν, 0 ≤ r s x)
    (hrMajor : ∀ᵐ x ∂μ, ∀ᵐ s ∂ν,
      B.indicator (fun _ : α => (1 : ℝ)) x *
        J.indicator (fun _ : β => (1 : ℝ)) s ≤ r s x) :
    ∀ᵐ x ∂μ,
      B.indicator (fun _ : α => ∫ s, k s * J.indicator (fun _ : β => (1 : ℝ)) s ∂ν) x ≤ F x := by
  filter_upwards [hFint, hFrep, hrNonneg, hrMajor] with x hInt hRep hnonneg hmajor
  have hmass_nonneg : 0 ≤ ∫ s, k s * J.indicator (fun _ : β => (1 : ℝ)) s ∂ν :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun s => by
      by_cases hs : s ∈ J <;> simp [hs, hkNonneg s])
  by_cases hx : x ∈ B
  · have hslice : ∀ᵐ s ∂ν,
        J.indicator (fun _ : β => (1 : ℝ)) s ≤ r s x := by
      filter_upwards [hnonneg, hmajor] with s hpos horder
      by_cases hs : s ∈ J
      · have hone : (1 : ℝ) ≤ r s x := by
          simpa [hx, hs] using horder
        simpa [hs] using hone
      · simpa [hs] using hpos
    have hmul : (fun s => k s * J.indicator (fun _ : β => (1 : ℝ)) s) ≤ᵐ[ν]
        (fun s => k s * r s x) := by
      filter_upwards [hslice] with s hs
      exact mul_le_mul_of_nonneg_left hs (hkNonneg s)
    have hmass : (∫ s, k s * J.indicator (fun _ : β => (1 : ℝ)) s ∂ν) ≤
        ∫ s, k s * r s x ∂ν := integral_mono_ae hkInt hInt hmul
    simpa [Set.indicator_of_mem hx, hRep] using hmass
  · have hnonnegInt : 0 ≤ ∫ s, k s * r s x ∂ν :=
      integral_nonneg_of_ae (by
        filter_upwards [hnonneg] with s hs
        exact mul_nonneg (hkNonneg s) hs)
    rw [Set.indicator_of_notMem hx]
    exact hnonnegInt.trans_eq hRep.symm
/-- Restrict an almost-everywhere scalar representation of a reflected path
back to the original time interval. -/
private theorem finite_majorant_reflected_scalar_representation_middle
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T)
    (u : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (r : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) →
      PParabolic.Space n → ℝ)
    (hrep : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b),
      (fun x => r s x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          (PParabolic.old_energy_exponent_bridge hn hp2)
          (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s))) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => r ⟨t.val, by constructor <;> linarith [hbt, t.property.1, t.property.2]⟩ x) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D]
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (PParabolic.old_energy_exponent_bridge hn hp2) (u t)) := by
  let rReal : ℝ → PParabolic.Space n → ℝ := fun x =>
    if hx : x ∈ Set.Ioo (2*b-T) (2*T-b) then
      r ⟨x, hx⟩ else 0
  let vReal : ℝ → PParabolic.Space n → ℝ := fun x =>
    if hx : x ∈ Set.Ioo (2*b-T) (2*T-b) then
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (PParabolic.old_energy_exponent_bridge hn hp2)
        (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u ⟨x, hx⟩))
    else 0
  let P : ℝ → Prop := fun x =>
    (fun y => rReal x y) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun y => vReal x y
  have hrepVal : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure
      (2*b-T) (2*T-b), P s.val := by
    filter_upwards [hrep] with s hs
    have hs' : P s.val := by
      change (fun y => rReal s.val y) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun y => vReal s.val y
      dsimp [rReal, vReal]
      simp only [dif_pos s.property]
      have heq : (⟨s.val, s.property⟩ :
          PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b)) = s :=
        Subtype.ext rfl
      rw [heq]
      exact hs
    exact hs'
  have hrepVol : ∀ᵐ x ∂volume.restrict (Set.Ioo (2*b-T) (2*T-b)), P x :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
      (b := 2*b-T) (T := 2*T-b)).mp hrepVal
  have hmid : Set.Ioo b T ⊆ Set.Ioo (2*b-T) (2*T-b) := by
    intro x hx
    constructor <;> linarith [hbt, hx.1, hx.2]
  have hrestrict : (volume.restrict (Set.Ioo (2*b-T) (2*T-b))).restrict
      (Set.Ioo b T) = volume.restrict (Set.Ioo b T) := by
    rw [Measure.restrict_restrict measurableSet_Ioo]
    congr 1
    exact Set.inter_eq_left.mpr hmid
  have hrepMiddle : ∀ᵐ x ∂volume.restrict (Set.Ioo b T),
      P x := by
    let μbig := volume.restrict (Set.Ioo (2*b-T) (2*T-b))
    have hle : μbig.restrict (Set.Ioo b T) ≤ μbig := Measure.restrict_le_self
    have hsmall := Filter.Eventually.filter_mono (ae_mono hle) hrepVol
    rw [hrestrict] at hsmall
    exact hsmall
  have hrepTime := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
    (b := b) (T := T)).mpr hrepMiddle
  filter_upwards [hrepTime] with t ht
  have hprofile := PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile_middle
    hbt u t
  have htmid : t.val ∈ Set.Ioo (2*b-T) (2*T-b) := hmid t.property
  have hr : rReal t.val = fun x =>
      r ⟨t.val, by constructor <;> linarith [hbt, t.property.1, t.property.2]⟩ x := by
    dsimp [rReal]
    rw [dif_pos htmid]
  have hv : vReal t.val =
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (PParabolic.old_energy_exponent_bridge hn hp2) (u t) :
        PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) := by
    dsimp [vReal]
    rw [dif_pos htmid, hprofile]
  simpa only [P, hr, hv] using ht
/-- Restrict the scalar-Lp representation of a reflected Dirichlet path to
the original time interval. -/
private theorem finite_majorant_reflected_scalarLp_middle
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T)
    (u : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (r : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) →
      PParabolic.Space n → ℝ)
    (hrep : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b),
      (fun x => r s x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          (PParabolic.old_energy_exponent_bridge hn hp2)
          (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s)) :
          PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => r ⟨t.val, by constructor <;> linarith [hbt, t.property.1, t.property.2]⟩ x) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => ((u t).scalarLp : PParabolic.Space n → ℝ) x := by
  let henergy : PParabolic.IsEnergyExponent n p :=
    (PParabolic.isEnergyExponent_iff n p).2 (by
      have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hratio : 2 * (n : ℝ) / ((n : ℝ) + 2) < 2 := by
        apply (div_lt_iff₀ (by linarith)).2
        nlinarith
      exact hratio.trans hp2)
  have hrepMiddle := finite_majorant_reflected_scalar_representation_middle
    hn p hp2 ho hb hbt u r hrep
  let rMiddle : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.Space n → ℝ := fun t =>
    r ⟨t.val, by constructor <;> linarith [hbt, t.property.1, t.property.2]⟩
  have hrepScalar : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => rMiddle t x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => ((u t).scalarLp : PParabolic.Space n → ℝ) x := by
    filter_upwards [hrepMiddle] with t ht
    exact ht.trans (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae
      henergy (u t))
  simpa [rMiddle] using hrepScalar
/-- Almost-everywhere nonnegativity transfers from a path in an ordered normed additive group to its three-piece reflection. -/
private theorem finite_majorant_profile_nonneg
    {b T : ℝ} {X : Type*} [NormedAddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X]
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → X)
    (hf : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, 0 ≤ f t) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b),
      0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile f t := by
  have hrestrict : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, 0 ≤ f t := hf
  have hrestrict' : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      0 ≤ (fun x : ℝ => if hx : x ∈ Ioo b T then f ⟨x, hx⟩ else 0) t.val := by
    filter_upwards [hrestrict] with t ht
    simpa using ht
  have hinside : ∀ᵐ x ∂volume.restrict (Ioo b T),
      0 ≤ (fun x : ℝ => if hx : x ∈ Ioo b T then f ⟨x, hx⟩ else 0) x := by
    rw [ae_restrict_iff_subtype measurableSet_Ioo]
    exact hrestrict'
  have hlift' := (ae_restrict_iff' measurableSet_Ioo).mp hinside
  have hlift : ∀ᵐ x ∂volume,
      0 ≤ (fun x : ℝ => if hx : x ∈ Ioo b T then f ⟨x, hx⟩ else 0) x := by
    filter_upwards [hlift'] with x hx
    by_cases hxI : x ∈ Ioo b T
    · exact hx hxI
    · simp [hxI]
  have hl := (volume.measurePreserving_sub_left (2*b)).quasiMeasurePreserving.ae hlift
  have hm := hlift
  have hr := (volume.measurePreserving_sub_left (2*T)).quasiMeasurePreserving.ae hlift
  have hl' := PParabolic.FunctionSpaces.Evolution.ae_timeMeasure_of_ae_volume
    (a := 2*b-T) (c := 2*T-b) hl
  have hm' := PParabolic.FunctionSpaces.Evolution.ae_timeMeasure_of_ae_volume
    (a := 2*b-T) (c := 2*T-b) hm
  have hr' := PParabolic.FunctionSpaces.Evolution.ae_timeMeasure_of_ae_volume
    (a := 2*b-T) (c := 2*T-b) hr
  filter_upwards [hl', hm', hr'] with t hleft hmid hright
  change 0 ≤
    ((if h : 2*b-t.val ∈ Ioo b T then f ⟨2*b-t.val, h⟩ else 0) +
      (if h : t.val ∈ Ioo b T then f ⟨t.val, h⟩ else 0) +
      (if h : 2*T-t.val ∈ Ioo b T then f ⟨2*T-t.val, h⟩ else 0))
  exact add_nonneg (add_nonneg hleft hmid) hright
/-! ### Actual time-slice obstacle floor. The following argument transports nonnegativity through both reflected
pieces. The main result then uses the same reflected representative and the
fixed-time Fubini output of positive time smoothing.
-/
/-- For every scalar representative, transport the obstacle order across the
middle reflection, the reflected nonnegativity across both side pieces, and
the time convolution mass back to the real line. The slice bounds hold for every family
index, every box, every time and almost every spatial point, in that order.
-/
theorem time_smoothed_box_slice_floor
    {n m : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b T : ℝ} (hbt : b < T)
    (lo hi : Fin m → PParabolic.Space n) (s t : Fin m → ℝ)
    (hbox : ∀ i k, lo i k < hi i k) (htime : ∀ i, s i < t i)
    (K : Set (PParabolic.Space n × ℝ)) (_hKcompact : IsCompact K)
    (hK : K = ⋃ i : Fin m,
      Set.Icc (lo i) (hi i) ×ˢ Set.Icc (s i) (t i))
    (hKsub : K ⊆ D.carrier ×ˢ Ioo b T)
    (u : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (_hW : ∀ (x : PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1)
        (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ), HasCompactSupport φ →
        tsupport φ ⊆ Ioo b T →
        L (PParabolic.FunctionSpaces.DirichletSpace.continuousTimeTensorToLp φ hφ.continuous x).val =
          -(∫ q, PParabolic.FunctionSpaces.DirichletSpace.valueToDual
            (PParabolic.old_energy_exponent_bridge hn hp2) (u q) x * deriv φ q.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hmajor : ∀ᵐ q ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        (Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ))
          (x, q.val)) ≤ ((u q).scalarLp : PParabolic.Space n → ℝ) x)
    (f : ℕ → ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)
    (r : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) →
      PParabolic.Space n → ℝ)
    (hrJoint : StronglyMeasurable
      (fun z : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) => r z.2 z.1))
    (_hvalueClass : ∀ j τ,
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (PParabolic.old_energy_exponent_bridge hn hp2) (f j τ) =
        ∫ q : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
          PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
            (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt j)
              (τ-q.val) •
            PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
              (PParabolic.old_energy_exponent_bridge hn hp2)
              (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u q)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b))
    (hrRepresent : ∀ᵐ q ∂PParabolic.FunctionSpaces.Evolution.timeMeasure
        (2*b-T) (2*T-b),
      (fun x => r q x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          (PParabolic.old_energy_exponent_bridge hn hp2)
          (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u q) :
          PParabolic.FunctionSpaces.ValueLp D.carrier) : PParabolic.Space n → ℝ))
    (hrIntegrable : ∀ j τ, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      Integrable
        (fun q : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) =>
          PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
            (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt j)
              (τ-q.val) * r q x)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)))
    (hFubini : ∀ j τ,
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (PParabolic.old_energy_exponent_bridge hn hp2) (f j τ) :
        PParabolic.FunctionSpaces.ValueLp D.carrier) : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (fun x => ∫ q : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
          PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
            (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt j)
              (τ-q.val) * r q x
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b))) :
    ∀ j : ℕ, ∀ i : Fin m, ∀ τ : ℝ,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        (Set.Icc (lo i) (hi i)).indicator
            (fun _ : PParabolic.Space n => (1 : ℝ)) x *
          (∫ σ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
            (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt j) σ *
            (Set.Icc (s i) (t i)).indicator (fun _ : ℝ => (1 : ℝ)) (τ-σ)) ≤
          ((f j τ).scalarLp : PParabolic.Space n → ℝ) x := by
  classical
  let μD := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let μR := PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)
  let _ : IsFiniteMeasure μD := by
    dsimp [μD]
    exact isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  let _ : IsFiniteMeasure μR := by
    dsimp [μR]
    infer_instance
  let hp := PParabolic.old_energy_exponent_bridge hn hp2
  let X := PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1
  let Jmap : X →L[ℝ] PParabolic.FunctionSpaces.ValueLp D.carrier :=
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp
  have henergy : PParabolic.IsEnergyExponent n p :=
    (PParabolic.isEnergyExponent_iff n p).2 (by
      have hnreal : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast (by omega : 0 < n)
      have hratio : 2 * (n : ℝ) / ((n : ℝ) + 2) < 2 := by
        apply (div_lt_iff₀ (by linarith)).2
        nlinarith
      exact hratio.trans hp2)
  have hnonneg : ∀ᵐ q ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (u q) := by
    filter_upwards [hmajor] with q hq
    apply (Lp.coeFn_nonneg _).1
    filter_upwards
      [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae henergy (u q), hq]
      with x hvalue horder
    have horder' :
        (Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (x, q.val)) ≤
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (u q) :
            PParabolic.Space n → ℝ) x := horder.trans_eq hvalue.symm
    have hindicator :
        0 ≤ Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (x, q.val) := by
      by_cases hx : (x, q.val) ∈ K <;> simp [hx]
    exact hindicator.trans horder'
  have hnonnegJ : ∀ᵐ q ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      0 ≤ Jmap (u q) := by
    filter_upwards [hnonneg] with q hq
    change 0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (u q)
    exact hq
  have hprofilePos := finite_majorant_profile_nonneg
    (f := fun q : PParabolic.FunctionSpaces.Evolution.Time b T => Jmap (u q)) hnonnegJ
  have hprofileNonneg : ∀ᵐ q ∂μR,
      0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp
        (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u q) := by
    filter_upwards [hprofilePos] with q hq
    change 0 ≤ Jmap
      (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u q)
    rw [PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.map_profile]
    exact hq
  have hrNonnegTime : ∀ᵐ q ∂μR, ∀ᵐ x ∂μD, 0 ≤ r q x := by
    filter_upwards [hrRepresent, hprofileNonneg] with q hrep hq
    have hq' : 0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp
        (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u q) := hq
    have hcoe : ∀ᵐ x ∂μD,
        0 ≤ (((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp
          (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u q) :
          PParabolic.FunctionSpaces.ValueLp D.carrier) : PParabolic.Space n → ℝ) x) :=
      (Lp.coeFn_nonneg _).2 hq'
    filter_upwards [hrep, hcoe] with x hxrep hxnonneg
    rw [hxrep]
    exact hxnonneg
  have hrepMiddle := finite_majorant_reflected_scalarLp_middle
    hn p hp2 (D := D.carrier) D.geometry.1 D.geometry.2.2.1 hbt u r hrRepresent
  let μ0 := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let μRset := PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)
  let middle : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) := fun q =>
    ⟨q.val, by constructor <;> linarith [hbt, q.property.1, q.property.2]⟩
  have hRMeas : Measurable
      (fun z : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) => r z.2 z.1) :=
    hrJoint.measurable
  have hnonnegMeas : MeasurableSet
      {z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) |
        0 ≤ r z.2 z.1} :=
    measurableSet_le measurable_const hRMeas
  have hfloorMeas (B : Set (PParabolic.Space n)) (J : Set ℝ) (hB : MeasurableSet B)
      (hJ : MeasurableSet J) : MeasurableSet
      {z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) |
        B.indicator (fun _ : PParabolic.Space n => (1 : ℝ)) z.1 *
          J.indicator (fun _ : ℝ => (1 : ℝ)) z.2.val ≤ r z.2 z.1} := by
    have hBMeas : Measurable (B.indicator (fun _ : PParabolic.Space n => (1 : ℝ))) :=
      Measurable.indicator measurable_const hB
    have hJMeas : Measurable (J.indicator (fun _ : ℝ => (1 : ℝ))) :=
      Measurable.indicator measurable_const hJ
    have hleft : Measurable (fun z : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) =>
          B.indicator (fun _ : PParabolic.Space n => (1 : ℝ)) z.1 *
            J.indicator (fun _ : ℝ => (1 : ℝ)) z.2.val) := by
      exact (hBMeas.comp measurable_fst).mul
        (hJMeas.comp (measurable_subtype_coe.comp measurable_snd))
    exact measurableSet_le hleft hRMeas
  have hnonneg : ∀ᵐ x ∂μD, ∀ᵐ q ∂μR, 0 ≤ r q x := by
    exact (Measure.ae_ae_comm (μ := μD) (ν := μR)
      (p := fun x q => 0 ≤ r q x) hnonnegMeas).mpr hrNonnegTime
  intro j i τ
  let B : Set (PParabolic.Space n) := Set.Icc (lo i) (hi i)
  let J : Set ℝ := Set.Icc (s i) (t i)
  have hBsub : B ⊆ D.carrier := by
    intro x hx
    have hpair : (x, s i) ∈ K := by
      rw [hK]
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      exact ⟨hx, ⟨le_rfl, (htime i).le⟩⟩
    exact (hKsub hpair).1
  have hJsub : J ⊆ Ioo b T := by
    intro τ' hτ'
    have hpair : (lo i, τ') ∈ K := by
      rw [hK]
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      exact ⟨⟨le_rfl, fun k => (hbox i k).le⟩, hτ'⟩
    exact (hKsub hpair).2
  have hJtoRef : J ⊆ Ioo (2*b-T) (2*T-b) := by
    intro τ' hτ'
    have hτ'' := hJsub hτ'
    constructor <;> linarith [hbt, hτ''.1, hτ''.2]
  have hKmem (x : PParabolic.Space n) (hx : x ∈ B) (τ' : ℝ) (hτ' : τ' ∈ J) :
      (x, τ') ∈ K := by
    rw [hK]
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    exact ⟨hx, hτ'⟩
  have hKindNonneg (x : PParabolic.Space n) (τ' : ℝ) :
      0 ≤ K.indicator (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (x, τ') := by
    by_cases hx : (x, τ') ∈ K <;> simp [hx]
  have hfloorLE (q : PParabolic.FunctionSpaces.Evolution.Time b T)
      (x : PParabolic.Space n) :
      B.indicator (fun _ : PParabolic.Space n => (1 : ℝ)) x *
          J.indicator (fun _ : ℝ => (1 : ℝ)) q.val ≤
        K.indicator (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (x, q.val) := by
    by_cases hx : x ∈ B
    · by_cases hq : q.val ∈ J
      · have hmem := hKmem x hx q.val hq
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hq, one_mul,
          Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hq, mul_zero]
        exact hKindNonneg x q.val
    · rw [Set.indicator_of_notMem hx, zero_mul]
      exact hKindNonneg x q.val
  have hOrderMiddle : ∀ᵐ q ∂μ0, ∀ᵐ x ∂μD,
      B.indicator (fun _ : PParabolic.Space n => (1 : ℝ)) x *
        J.indicator (fun _ : ℝ => (1 : ℝ)) q.val ≤ r (middle q) x := by
    filter_upwards [hmajor, hrepMiddle] with q hqmajor hqrep
    filter_upwards [hqmajor, hqrep] with x hxmajor hxrep
    calc
      B.indicator (fun _ : PParabolic.Space n => (1 : ℝ)) x *
          J.indicator (fun _ : ℝ => (1 : ℝ)) q.val ≤
            K.indicator (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (x, q.val) :=
        hfloorLE q x
      _ ≤ ((u q).scalarLp : PParabolic.Space n → ℝ) x := hxmajor
      _ = r (middle q) x := hxrep.symm
  let extOfJ (τ' : ℝ) (hτ' : τ' ∈ J) :
      PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) :=
    ⟨τ', by
      have hτ'' := hJsub hτ'
      constructor <;> linarith [hbt, hτ''.1, hτ''.2]⟩
  let P : ℝ → Prop := fun τ' => ∀ hτ' : τ' ∈ J, ∀ᵐ x ∂μD,
      B.indicator (fun _ : PParabolic.Space n => (1 : ℝ)) x *
        J.indicator (fun _ : ℝ => (1 : ℝ)) τ' ≤ r (extOfJ τ' hτ') x
  have hPTime : ∀ᵐ q ∂μ0, P q.val := by
    filter_upwards [hOrderMiddle] with q hq hqJ
    have heq : middle q = extOfJ q.val hqJ := Subtype.ext rfl
    simpa only [P, heq] using hq
  have hPVol : ∀ᵐ τ' ∂volume.restrict (Ioo b T), P τ' :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
      (b := b) (T := T)).mp hPTime
  have hPAllImp : ∀ᵐ τ' ∂volume, τ' ∈ Ioo b T → P τ' :=
    (ae_restrict_iff' measurableSet_Ioo).mp hPVol
  have hPAll : ∀ᵐ τ' ∂volume, P τ' := by
    filter_upwards [hPAllImp] with τ' hτ'
    by_cases hτ'' : τ' ∈ Ioo b T
    · exact hτ' hτ''
    · intro hτJ
      exact (hτ'' (hJsub hτJ)).elim
  have hPVolR : ∀ᵐ τ' ∂volume.restrict (Ioo (2*b-T) (2*T-b)), P τ' :=
    Filter.Eventually.filter_mono (ae_mono Measure.restrict_le_self) hPAll
  have hPTimeR : ∀ᵐ q ∂μRset, P q.val :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
      (b := 2*b-T) (T := 2*T-b)).mpr hPVolR
  have horderOnJ : ∀ᵐ q ∂μRset, ∀ hqJ : q.val ∈ J, ∀ᵐ x ∂μD,
      B.indicator (fun _ : PParabolic.Space n => (1 : ℝ)) x *
        J.indicator (fun _ : ℝ => (1 : ℝ)) q.val ≤ r q x := by
    filter_upwards [hPTimeR] with q hq hqJ
    have heq : extOfJ q.val hqJ = q := Subtype.ext rfl
    simpa only [P, heq] using hq hqJ
  have hfloorTime : ∀ᵐ q ∂μR, ∀ᵐ x ∂μD,
      B.indicator (fun _ : PParabolic.Space n => (1 : ℝ)) x *
        J.indicator (fun _ : ℝ => (1 : ℝ)) q.val ≤ r q x := by
    filter_upwards [horderOnJ, hrNonnegTime] with q hq hnonnegQ
    by_cases hqJ : q.val ∈ J
    · exact hq hqJ
    · filter_upwards [hnonnegQ] with x hx
      simpa [Set.indicator_of_notMem hqJ] using hx
  have hfloorAE : ∀ᵐ x ∂μD, ∀ᵐ q ∂μR,
      B.indicator (fun _ : PParabolic.Space n => (1 : ℝ)) x *
        J.indicator (fun _ : ℝ => (1 : ℝ)) q.val ≤ r q x := by
    have hmeas := hfloorMeas B J measurableSet_Icc measurableSet_Icc
    exact (Measure.ae_ae_comm (μ := μD) (ν := μR)
      (p := fun x q =>
        B.indicator (fun _ : PParabolic.Space n => (1 : ℝ)) x *
          J.indicator (fun _ : ℝ => (1 : ℝ)) q.val ≤ r q x) hmeas).mpr hfloorTime
  let ε := PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt
  let mt : ℝ := ∫ σ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
      (ε j) σ * J.indicator (fun _ : ℝ => (1 : ℝ)) (τ-σ)
  let k : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) → ℝ :=
    fun q => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (τ-q.val)
  let Jtime : Set (PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b)) :=
    {q | q.val ∈ J}
  have hJindicatorSubtype (q : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b)) :
      Jtime.indicator (fun _ => (1 : ℝ)) q =
        J.indicator (fun _ : ℝ => (1 : ℝ)) q.val := by
    by_cases hq : q.val ∈ J <;> simp [Jtime, hq]
  have hJtimeMeas : MeasurableSet Jtime :=
    measurableSet_preimage measurable_subtype_coe measurableSet_Icc
  have hkernelCont :=
    (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (ε j)).continuous
  obtain ⟨C, hC⟩ := hkernelCont.bounded_above_of_compact_support
    (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (ε j))
  have hCnonneg : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  have hmassMeas : Measurable (fun q : PParabolic.FunctionSpaces.Evolution.Time
      (2*b-T) (2*T-b) => J.indicator (fun _ : ℝ => (1 : ℝ)) q.val) :=
    (Measurable.indicator measurable_const measurableSet_Icc).comp measurable_subtype_coe
  have hkernelMeas : Measurable k := by
    dsimp [k]
    exact hkernelCont.comp (continuous_const.sub continuous_subtype_val) |>.measurable
  have hmassIntegrandAESM : AEStronglyMeasurable
      (fun q : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) =>
        k q * J.indicator (fun _ : ℝ => (1 : ℝ)) q.val) μR :=
    (hkernelMeas.mul hmassMeas).aestronglyMeasurable
  have hmassIntegrandBound : ∀ᵐ q ∂μR,
      ‖k q * J.indicator (fun _ : ℝ => (1 : ℝ)) q.val‖ ≤ C := by
    filter_upwards with q
    by_cases hq : q.val ∈ J
    · simpa [k, hq] using hC (τ-q.val)
    · simp [k, hq, hCnonneg]
  have hmassIntegrable : Integrable
      (fun q : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) =>
        k q * J.indicator (fun _ : ℝ => (1 : ℝ)) q.val) μR :=
    Integrable.of_bound hmassIntegrandAESM C hmassIntegrandBound
  have hmassIntegrableTime : Integrable
      (fun q : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) =>
        k q * Jtime.indicator (fun _ => (1 : ℝ)) q) μR := by
    simpa only [hJindicatorSubtype] using hmassIntegrable
  have htimeMass :
      (∫ q : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
        k q * Jtime.indicator (fun _ => (1 : ℝ)) q ∂μR) = mt := by
    let qFun : ℝ → ℝ := fun q =>
      PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (τ-q) *
        J.indicator (fun _ : ℝ => (1 : ℝ)) q
    have hqFunSupport : (Ioo (2*b-T) (2*T-b)).indicator qFun = qFun := by
      funext q
      by_cases hq : q ∈ Ioo (2*b-T) (2*T-b)
      · simp [hq]
      · have hqJ : q ∉ J := fun hqJ => hq (hJtoRef hqJ)
        simp [hq, hqJ, qFun]
    calc
      _ = ∫ q in Ioo (2*b-T) (2*T-b), qFun q ∂volume := by
        calc
          _ = ∫ q : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
              qFun q.val ∂μR := by
            apply integral_congr_ae
            exact Eventually.of_forall fun q => by
              have h := congrArg (fun a : ℝ => k q * a) (hJindicatorSubtype q)
              simpa [qFun, k] using h
          _ = ∫ q in Ioo (2*b-T) (2*T-b), qFun q ∂volume :=
            PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp qFun
      _ = ∫ q, (Ioo (2*b-T) (2*T-b)).indicator qFun q ∂volume := by
        rw [← integral_indicator measurableSet_Ioo]
      _ = ∫ q, qFun q ∂volume := by rw [hqFunSupport]
      _ = ∫ q, qFun (τ-q) ∂volume :=
        (integral_sub_left_eq_self qFun volume τ).symm
      _ = mt := by
        dsimp [mt, qFun]
        congr 1
        funext q
        simp only [sub_sub_cancel]
  have hkNonneg : ∀ q : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
      0 ≤ k q := fun q =>
    PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg (ε j) (τ-q.val)
  let F : PParabolic.Space n → ℝ :=
    ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (f j τ) :
      PParabolic.FunctionSpaces.ValueLp D.carrier) : PParabolic.Space n → ℝ)
  have hFrep : ∀ᵐ x ∂μD, F x = ∫ q,
      PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (τ-q.val) * r q x ∂μR := by
    filter_upwards [hFubini j τ] with x hx
    exact hx
  have htimeFloor := finite_majorant_time_convolution_lower_bound
    (B := B) (J := Jtime) (k := k) (r := r) (F := F)
    hmassIntegrableTime hkNonneg (hrIntegrable j τ) hFrep hnonneg
      (by simpa only [hJindicatorSubtype] using hfloorAE)
  have htimeFloor' : ∀ᵐ x ∂μD, B.indicator (fun _ : PParabolic.Space n => mt) x ≤ F x := by
    filter_upwards [htimeFloor] with x hx
    have hmassEq :
        (∫ q : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
          k q * Jtime.indicator (fun _ => (1 : ℝ)) q ∂μR) = mt := htimeMass
    simpa only [hmassEq] using hx
  have hvalueAe : ∀ᵐ x ∂μD,
      F x = ((f j τ).scalarLp : PParabolic.Space n → ℝ) x := by
    dsimp [F]
    exact PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae
      ((PParabolic.isEnergyExponent_iff n p).2
        (PParabolic.old_energy_exponent_bridge hn hp2)) (f j τ)
  filter_upwards [htimeFloor', hvalueAe] with x hx hvalue
  have hindicator : B.indicator (fun _ : PParabolic.Space n => mt) x =
      B.indicator (fun _ : PParabolic.Space n => (1 : ℝ)) x * mt := by
    by_cases hxB : x ∈ B <;> simp [hxB]
  calc
    B.indicator (fun _ : PParabolic.Space n => (1 : ℝ)) x * mt =
        B.indicator (fun _ : PParabolic.Space n => mt) x := hindicator.symm
    _ ≤ F x := hx
    _ = ((f j τ).scalarLp : PParabolic.Space n → ℝ) x := hvalue
/-- The empty finite obstacle has the zero smooth majorant, with the exact energy
and same-witness literal smooth-test identity required by the finite target. -/
theorem finite_majorant_empty
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T : ℝ} (_hbt : b < T) :
    ∃ w : PParabolic.Space n × ℝ → ℝ,
      ∃ hw : ContDiff ℝ (∞ : ℕ∞ω) w,
      ∃ hc : HasCompactSupport w,
        tsupport w ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) ∧
        (∀ z, 0 ≤ w z) ∧ (∀ z ∈ (∅ : Set (PParabolic.Space n × ℝ)), 1 ≤ w z) ∧
        let A := PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
          (n := n) (hn := hn) (p := p) (D := D.carrier)
          (ho := D.geometry.1) (hb := D.geometry.2.2.1)
          b T w hw hc
        (∫ z,
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w
          (z.1, z.2.val)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) +
          ‖A‖ ^ p.dual.val ≤
        2 * (2 * 8 ^ n) ^ p.val * (0 : ℝ) ∧
      ENNReal.ofReal ‖A‖ =
        ⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ D.carrier ×ˢ Set.Ioo b T ∧
          (∫⁻ z,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f
                (z.1, z.2.val)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T)
              ≤ 1},
        ENNReal.ofReal |∫ z,
          w (z.1, z.2.val) *
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
              ψ.val (z.1, z.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T| := by
  let w : PParabolic.Space n × ℝ → ℝ := 0
  have hw : ContDiff ℝ (∞ : ℕ∞ω) w := contDiff_const
  have hc : HasCompactSupport w := HasCompactSupport.zero
  have hA : PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
      (n := n) (hn := hn) (p := p) (D := D.carrier)
      (ho := D.geometry.1) (hb := D.geometry.2.2.1) b T w hw hc = 0 := by
    apply ContinuousLinearMap.ext
    intro U
    rw [PParabolic.FunctionSpaces.Internal.Evolution.finite_smooth_source_action_apply
      (n := n) (hn := hn) (p := p) (D := D.carrier)
      (ho := D.geometry.1) (hb := D.geometry.2.2.1) b T w hw hc U]
    simp [w, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative]
  refine ⟨w, hw, hc, ?_, ?_, ?_, ?_⟩
  · simp [w]
  · intro z
    simp [w]
  · intro z hz
    exact hz.elim
  · dsimp
    constructor
    · rw [hA]
      simp [w, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,
        PParabolic.HilbertVec.ofVec_zero, p.pos.ne']
      have hpd : 0 < p.conjugate := by simpa using p.dual.pos
      rw [Real.zero_rpow (ne_of_gt hpd)]
    · exact PParabolic.FunctionSpaces.Internal.Evolution.finite_smooth_source_action_norm_eq_iSup_tests
        (n := n) (hn := hn) (p := p) (D := D.carrier)
        (ho := D.geometry.1) (hb := D.geometry.2.2.1)
        b T _hbt w hw hc
/-- If the indexed family is empty, the zero witness satisfies the exact target
conclusion with its actual energy right-hand side. -/
theorem exists_majorant_of_zero_boxes
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T : ℝ} (hbt : b < T)
    (m : ℕ) (lo hi : Fin m → PParabolic.Space n) (s t : Fin m → ℝ)
    (K : Set (PParabolic.Space n × ℝ))
    (hK : K = ⋃ j : Fin m,
      Set.Icc (lo j) (hi j) ×ˢ Set.Icc (s j) (t j))
    (u : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hm : m = 0) :
    ∃ w : PParabolic.Space n × ℝ → ℝ,
      ∃ hw : ContDiff ℝ (∞ : ℕ∞ω) w,
      ∃ hc : HasCompactSupport w,
        tsupport w ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) ∧
        (∀ z, 0 ≤ w z) ∧ (∀ z ∈ K, 1 ≤ w z) ∧
        let A := PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
          (n := n) (hn := hn) (p := p) (D := D.carrier)
          (ho := D.geometry.1) (hb := D.geometry.2.2.1)
          b T w hw hc
        (∫ z,
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w
          (z.1, z.2.val)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) +
          ‖A‖ ^ p.dual.val ≤
        2 * (2 * 8 ^ n) ^ p.val * (‖u‖ ^ p.val + ‖L‖ ^ p.dual.val) ∧
      ENNReal.ofReal ‖A‖ =
        ⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ D.carrier ×ˢ Set.Ioo b T ∧
          (∫⁻ z,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f
                (z.1, z.2.val)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T)
              ≤ 1},
        ENNReal.ofReal |∫ z,
          w (z.1, z.2.val) *
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
              ψ.val (z.1, z.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T| := by
  subst m
  have hKempty : K = (∅ : Set (PParabolic.Space n × ℝ)) := by
    simpa using hK
  obtain ⟨w, hw, hc, hsupport, hwpos, hmajor, hzeroCost, hliteral⟩ :=
    finite_majorant_empty hn p D hbt
  refine ⟨w, hw, hc, hsupport, hwpos, ?_, ?_⟩
  · intro z hz
    rw [hKempty] at hz
    exact (Set.notMem_empty z hz).elim
  · dsimp
    constructor
    · have hR : 2 * (2 * 8 ^ n) ^ p.val * (0 : ℝ) ≤
          2 * (2 * 8 ^ n) ^ p.val *
            (‖u‖ ^ p.val + ‖L‖ ^ p.dual.val) := by
        calc
          _ = 0 := by simp
          _ ≤ 2 * (2 * 8 ^ n) ^ p.val *
              (‖u‖ ^ p.val + ‖L‖ ^ p.dual.val) := by positivity
      exact hzeroCost.trans hR
    · exact hliteral

end PParabolic.GeneralReference

end
