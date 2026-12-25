/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.GelfandTriple.DirichletTimeReflection
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.GeneralReference.ReferenceDomain

import PParabolic.Capacity.Variational.SpatialMajorantSelection
import PParabolic.FunctionSpaces.ParabolicSobolev.NonnegativeSmoothPath
import PParabolic.FunctionSpaces.ParabolicSobolev.SpatialMollificationPath

/-! Continuation smoothing selection and box-slice floor results for the
reference-domain variational-capacity comparison. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open PParabolic.FunctionSpaces
open PParabolic.FunctionSpaces.Internal.Evolution
open scoped ENNReal Topology ContDiff

noncomputable section

namespace PParabolic.Internal.TierC.ExistsVariationalCapacityComparison

private theorem cont_selection_supported_smooth_scalarLp
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ D) :
    (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := hD) (hb := hDb) φ hφ hcφ hsφ).scalarLp =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] φ := by
  exact ((hφ.continuous.memLp_of_hasCompactSupport hcφ).restrict D).coeFn_toLp

private theorem cont_selection_ofSupportedSmooth_eq_zero
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (φ : PParabolic.Space n → ℝ) (hφ0 : φ = 0)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ D) :
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := hD) (hb := hDb) φ hφ hcφ hsφ = 0 := by
  apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
  apply Lp.ext
  filter_upwards [cont_selection_supported_smooth_scalarLp
    hn p hD hDb φ hφ hcφ hsφ,
    Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hzero
  calc
    ((PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := hD) (hb := hDb) φ hφ hcφ hsφ).scalarLp :
        PParabolic.Space n → ℝ) x = φ x := hx
    _ = 0 := congrFun hφ0 x
    _ = ((PParabolic.FunctionSpaces.DirichletSpace.scalarLp (0 :
      PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb) :
        Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
      PParabolic.Space n → ℝ) x := by
        rw [PParabolic.FunctionSpaces.DirichletSpace.scalarLp_zero]
        exact hzero.symm

private theorem cont_selection_deriv_tsupport_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : tsupport (deriv f) ⊆ tsupport f := by
  change tsupport (fun t => fderiv ℝ f t (1 : ℝ)) ⊆ tsupport f
  exact tsupport_fderiv_apply_subset (𝕜 := ℝ) (f := f) (v := (1 : ℝ))

private theorem cont_selection_norm_window
    {E : Type*} [NormedAddCommGroup E]
    (b T : ℝ) (r : ℝ≥0∞) (f : ℝ → E)
    (hf : AEStronglyMeasurable f (PParabolic.FunctionSpaces.Evolution.rayVolume b))
    (hs : Function.support f ⊆ Iio T) :
    eLpNorm f r (PParabolic.FunctionSpaces.Evolution.rayVolume b) =
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val)
        r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  calc
    eLpNorm f r (PParabolic.FunctionSpaces.Evolution.rayVolume b) =
        eLpNorm f r ((PParabolic.FunctionSpaces.Evolution.rayVolume b).restrict (Iio T)) :=
      (eLpNorm_restrict_eq_of_support_subset hf hs).symm
    _ = eLpNorm f r (volume.restrict (Ioo b T)) := by
      rw [PParabolic.FunctionSpaces.Evolution.rayVolume, Measure.restrict_restrict measurableSet_Iio,
        inter_comm, Ioi_inter_Iio]
    _ = _ := by
      rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_timeMeasure b T]
      exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).eLpNorm_map_measure

/-- Select the literal sum from interior localization and positive path approximation, then transfer its value and dual errors from one finite support window to the ray. -/
theorem exists_continuation_smooth_majorant_with_floor_and_ray_cost_bound
    {n m : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (lo hi : Fin m → PParabolic.Space n) (s t : Fin m → ℝ)
    (K : Set (PParabolic.Space n × ℝ))
    (hbox : ∀ i k, lo i k < hi i k) (htime : ∀ i, s i < t i)
    (hK : K = ⋃ i : Fin m,
      Set.Icc (lo i) (hi i) ×ˢ Set.Icc (s i) (t i))
    (hKcompact : IsCompact K) (hKsub : K ⊆ D.carrier ×ˢ Ioi b)
    (ε : {e : ℝ // 0 < e})
    (f : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hfnonneg : ∀ τ, 0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
      (PParabolic.old_energy_exponent_bridge hn hp2) (f τ))
    (hfloor : ∀ i τ,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        (Set.Icc (lo i) (hi i)).indicator
            (fun _ : PParabolic.Space n => (1 : ℝ)) x *
          (∫ σ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε σ *
            (Set.Icc (s i) (t i)).indicator (fun _ : ℝ => (1 : ℝ)) (τ-σ)) ≤
          ((f τ).scalarLp : PParabolic.Space n → ℝ) x)
    (hmass : ∃ δ₀ > 0, ∀ (δ : {e : ℝ // 0 < e}), δ.val < δ₀ →
      ∀ i x τ, x ∈ Set.Icc (lo i) (hi i) → τ ∈ Set.Icc (s i) (t i) →
        (8 : ℝ) ^ (-(n : ℤ)) / 2 ≤
          (∫ σ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε σ *
            (Set.Icc (s i) (t i)).indicator (fun _ : ℝ => (1 : ℝ)) (τ-σ)) *
          (∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n δ y *
            (Set.Icc (lo i) (hi i)).indicator
              (fun _ : PParabolic.Space n => (1 : ℝ)) (x-y))) :
    ∀ η > (0 : ℝ), ∃ (Q : PParabolic.Space n × ℝ → ℝ)
      (Z : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1)
      (H : ℝ → StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1)),
      ContDiff ℝ (∞ : ℕ∞ω) Q ∧ HasCompactSupport Q ∧
      tsupport Q ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) ∧
      (∀ z, 0 ≤ Q z) ∧
      (∀ z ∈ K, (8 : ℝ) ^ (-(n : ℤ)) / 2 ≤ Q z) ∧
      Continuous Z ∧ Continuous H ∧
      (∀ τ, ((Z τ).scalarLp : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => Q (x,τ)) ∧
      (∀ τ (v : PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1), H τ v = ∫ x,
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Q (x,τ) *
            ((v.scalarLp : PParabolic.Space n → ℝ) x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
      MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) ∧
      MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) ∧
      (eLpNorm (fun τ => Z τ - f τ) p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)).toReal +
        (eLpNorm (fun τ => H τ -
          PParabolic.FunctionSpaces.DirichletSpace.valueToDual
            ((PParabolic.isEnergyExponent_iff n p).2
              (PParabolic.old_energy_exponent_bridge hn hp2)) (deriv f τ))
          p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)).toReal < η := by
  classical
  intro η hη
  let X := PParabolic.FunctionSpaces.DirichletSpace hn p
    D.geometry.1 D.geometry.2.2.1
  let μD := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let hp := PParabolic.old_energy_exponent_bridge hn hp2
  let hpEnergy : PParabolic.IsEnergyExponent n p :=
    (PParabolic.isEnergyExponent_iff n p).2 hp
  let j : X →L[ℝ] StrongDual ℝ X :=
    PParabolic.FunctionSpaces.DirichletSpace.valueToDual hpEnergy
  have hgeom : IsOpen D.carrier ∧ IsConnected D.carrier ∧
      Bornology.IsBounded D.carrier ∧
        PParabolic.Analysis.HasLipschitzBoundary D.carrier := D.geometry
  have hD : IsOpen D.carrier := hgeom.1
  have hDb : Bornology.IsBounded D.carrier := hgeom.2.2.1
  let Hsp : Set (PParabolic.Space n) := Prod.fst '' K
  have hHspCompact : IsCompact Hsp := hKcompact.image continuous_fst
  have hHspD : Hsp ⊆ D.carrier := by
    rintro x ⟨z, hz, rfl⟩
    exact (hKsub hz).1
  obtain ⟨ρ, hρ, θ, hθcd, hθc, hθsupp, hθrange, hθone, hθnear,
      g, hgscalar, hgcd, hgc, hgnonneg, δ, hδ, hbuffer, radii, hradii,
      hradiiδ, Apath, hAcd, hAc, hQcd, ⟨J₀, hJ₀c, hAsupp⟩,
      ⟨C, hCc, hCQ⟩, hQsupportD, hQnonneg, hAvalue, hAgradient,
      hAerror⟩ :=
    PParabolic.FunctionSpaces.DirichletSpace.exists_localized_path_with_spatial_mollification hn p hp2 hD hDb
      hHspCompact hHspD f hf hfc hfnonneg
  have hgscalarNonneg : ∀ τ, ∀ᵐ x ∂μD,
      0 ≤ ((g τ).scalarLp : PParabolic.Space n → ℝ) x := by
    intro τ
    have hlegacy := (Lp.coeFn_nonneg _).2 (hgnonneg τ)
    filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (g τ),
      hlegacy] with x hrep hx
    rw [← hrep]
    exact hx
  let g' : ℝ → X := fun τ => deriv g τ
  have hgderiv : ∀ τ, HasDerivAt g (g' τ) τ := by
    intro τ
    exact (hgcd.differentiable (by simp) τ).hasDerivAt
  have hg'continuous : Continuous g' := hgcd.continuous_deriv (by simp)
  obtain ⟨J₁, hJ₁c, R, hR, Upath, Vpath, hU, hV, hUVerror⟩ :=
    PParabolic.FunctionSpaces.DirichletSpace.exists_nonneg_smooth_path_approximation
      hn p hp2 D g g' hgderiv hgc hg'continuous hgscalarNonneg
  let S : Set ℝ := tsupport f ∪ J₀ ∪ (Prod.snd '' C) ∪ J₁ ∪ (Prod.snd '' K)
  have hCtime : IsCompact (Prod.snd '' C) := hCc.image continuous_snd
  have hKtime : IsCompact (Prod.snd '' K) := hKcompact.image continuous_snd
  have hScompact : IsCompact S := by
    dsimp [S]
    exact hfc.isCompact.union hJ₀c |>.union hCtime |>.union hJ₁c |>.union hKtime
  obtain ⟨T₀, hT₀⟩ := hScompact.bddAbove
  let T : ℝ := max b (T₀ + 1) + 1
  have hbt : b < T := by dsimp [T]; linarith [le_max_left b (T₀ + 1)]
  have hSbelow : ∀ t ∈ S, t < T := by
    intro t ht
    have ht₀ : t ≤ T₀ := hT₀ ht
    dsimp [T]
    linarith [le_max_right b (T₀ + 1)]
  have htsuppf : tsupport f ⊆ Iio T := by
    intro τ hτ
    exact hSbelow τ (by simp [S, hτ])
  have hJ₀below : J₀ ⊆ Iio T := by
    intro τ hτ
    exact hSbelow τ (by simp [S, hτ])
  have hCbelow : Prod.snd '' C ⊆ Iio T := by
    intro τ hτ
    exact hSbelow τ (by simp [S, hτ])
  have hJ₁below : J₁ ⊆ Iio T := by
    intro τ hτ
    exact hSbelow τ (by simp [S, hτ])
  have hKbelow : Prod.snd '' K ⊆ Iio T := by
    intro τ hτ
    exact hSbelow τ (by simp [S, hτ])
  have hKsubT : K ⊆ D.carrier ×ˢ Ioo b T := by
    rintro ⟨x, τ⟩ hz
    refine ⟨(hKsub hz).1, ?_⟩
    refine ⟨(hKsub hz).2, ?_⟩
    have hτK : τ ∈ Prod.snd '' K := ⟨(x,τ), hz, rfl⟩
    exact hKbelow hτK
  let Qseq : ℕ → PParabolic.Space n → ℝ → ℝ := fun k x τ =>
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth (radii k)
      (D.carrier.indicator (((f τ - g τ).scalarLp : PParabolic.Space n → ℝ))) x
  have hfnonnegScalar : ∀ τ, ∀ᵐ x ∂μD,
      0 ≤ ((f τ).scalarLp : PParabolic.Space n → ℝ) x := by
    intro τ
    have hlegacy := (Lp.coeFn_nonneg _).2 (hfnonneg τ)
    filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (f τ),
      hlegacy] with x hrep hx
    rw [← hrep]
    exact hx
  let hfloor' : ∀ i τ, ∀ᵐ x ∂μD,
      (Set.Icc (lo i) (hi i)).indicator (fun _ : PParabolic.Space n => (1 : ℝ)) x *
        (∫ σ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε σ *
          (Set.Icc (s i) (t i)).indicator (fun _ : ℝ => (1 : ℝ)) (τ-σ)) ≤
        ((f τ).scalarLp : PParabolic.Space n → ℝ) x := hfloor
  obtain ⟨δ₀, hδ₀, hmass⟩ := hmass
  have hmassM7 : ∀ (δ' : ℝ), (hδ' : 0 < δ') → δ' < δ₀ →
      ∀ i x τ, x ∈ Set.Icc (lo i) (hi i) → τ ∈ Set.Icc (s i) (t i) →
        (8 : ℝ) ^ (-(n : ℤ)) / 2 ≤
          (∫ σ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
              ⟨ε.val, ε.property⟩ σ *
            (Set.Icc (s i) (t i)).indicator (fun _ : ℝ => (1 : ℝ)) (τ-σ)) *
          (∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n
              ⟨δ', hδ'⟩ y *
            (Set.Icc (lo i) (hi i)).indicator
              (fun _ : PParabolic.Space n => (1 : ℝ)) (x-y)) := by
    intro δ' hδ' hδsmall i x τ hx hτ
    have h := hmass (⟨δ', hδ'⟩ : {e : ℝ // 0 < e}) hδsmall i x τ hx hτ
    simpa using h
  have hM7 := PParabolic.GeneralReference.exists_spatial_width_with_floor_and_cost_bounds
    hn p hp2 D hbt lo hi s t hbox htime K hK hKcompact hKsubT ε.val ε.property
    f hf hfc hfnonnegScalar hfloor'
  have hM7' := hM7 ρ hρ θ hθcd hθc hθsupp hθrange hθone hθnear
    g hgscalar hgcd hgc hgnonneg δ hδ hbuffer radii hradii hradiiδ
    Apath hAcd hAc hQcd J₀ hJ₀c hAsupp C hCc hCQ hQsupportD hQnonneg
    hAvalue hAgradient hAerror J₁ hJ₁c R hR Upath Vpath hU hV hUVerror
    δ₀ hδ₀ hmassM7 η hη
  obtain ⟨k, l, hkr, hdata⟩ := hM7'
  obtain ⟨hqcd, hqc, hqsupp, hqnonneg, hqfloor, hZcont, hHcont,
      hZrep, hden, hZmem, hHmem, hclose⟩ := hdata
  change MemLp
    (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
      j (deriv (Apath k) τ.val + Vpath l τ.val))
    p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) at hHmem
  let Q : PParabolic.Space n × ℝ → ℝ := fun z => Qseq k z.1 z.2 + R l z
  let Z : ℝ → X := fun τ => Apath k τ + Upath l τ
  let H : ℝ → StrongDual ℝ X := fun τ => j (deriv (Apath k) τ + Vpath l τ)
  have hZrep' : ∀ τ, (Z τ).scalarLp =ᵐ[μD] fun x => Q (x,τ) := by
    simpa [Z, Q, Qseq] using hZrep
  have hden' : ∀ τ v, H τ v = ∫ x,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Q (x,τ) *
        ((v.scalarLp : PParabolic.Space n → ℝ) x) ∂μD := by
    intro τ v
    simpa [H, Q, Qseq, j] using hden τ v
  have hQcd' : ContDiff ℝ (∞ : ℕ∞ω) Q := by
    simpa [Q, Qseq] using hqcd
  have hQc' : HasCompactSupport Q := by simpa [Q, Qseq] using hqc
  have hQsupport' : tsupport Q ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) := by
    simpa [Q, Qseq] using hqsupp
  have hQnonneg' : ∀ z, 0 ≤ Q z := by simpa [Q, Qseq] using hqnonneg
  have hQfloor' : ∀ z ∈ K, (8 : ℝ) ^ (-(n : ℤ)) / 2 ≤ Q z := by
    simpa [Q, Qseq] using hqfloor
  have hZcont' : Continuous Z := by simpa [Z] using hZcont
  have hHcont' : Continuous H := by
    simpa [H, j] using hHcont
  have hAderivSupport (t : ℝ) (ht : t ∉ J₀) : deriv (Apath k) t = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro ht'
    exact ht (hAsupp k (cont_selection_deriv_tsupport_subset (Apath k) ht'))
  have hAvalueZero (t : ℝ) (ht : t ∉ J₀) : Apath k t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun ht' => ht (hAsupp k ht'))
  have hRderivSupport (l : ℕ) :
      tsupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (R l)) ⊆
        tsupport (R l) := by
    change tsupport (fderiv ℝ (R l) · (0, 1)) ⊆ tsupport (R l)
    exact tsupport_fderiv_apply_subset (𝕜 := ℝ) (f := R l) (v := (0, 1))
  have hUzero (t : ℝ) (ht : t ∉ J₁) : Upath l t = 0 := by
    have hslice : (fun x : PParabolic.Space n => R l (x,t)) = 0 := by
      funext x
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      exact ht ((hR l).2.2.1 hmem).2
    obtain ⟨hd, hc, hs, heq⟩ := hU l t
    rw [heq]
    exact cont_selection_ofSupportedSmooth_eq_zero hn p hD hDb
      (fun x => R l (x,t)) hslice hd hc hs
  have hVzero (t : ℝ) (ht : t ∉ J₁) : Vpath l t = 0 := by
    have hRdtzero : ∀ x : PParabolic.Space n,
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (R l) (x,t) = 0 := by
      intro x
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      exact ht ((hR l).2.2.1 (hRderivSupport l hmem)).2
    have hsection (x : PParabolic.Space n) :
        deriv (fun σ : ℝ => R l (x,σ)) t =
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (R l) (x,t) := by
      exact (PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_eq_deriv_section
        (by simpa using (hR l).1) x t).symm
    have hslice : (fun x : PParabolic.Space n =>
        deriv (fun σ : ℝ => R l (x,σ)) t) = 0 := by
      funext x
      rw [hsection x]
      exact hRdtzero x
    obtain ⟨hd, hc, hs, heq⟩ := hV l t
    rw [heq]
    exact cont_selection_ofSupportedSmooth_eq_zero hn p hD hDb
      (fun x => deriv (fun σ : ℝ => R l (x,σ)) t) hslice hd hc hs
  have hZzero (t : ℝ) (ht0 : t ∉ J₀) (ht1 : t ∉ J₁) : Z t = 0 := by
    dsimp [Z]
    rw [hAvalueZero t ht0, hUzero t ht1]
    simp
  have hHzero (t : ℝ) (ht0 : t ∉ J₀) (ht1 : t ∉ J₁) : H t = 0 := by
    dsimp [H]
    rw [hAderivSupport t ht0, hVzero t ht1]
    simp [j]
  have hZsupport : Function.support Z ⊆ J₀ ∪ J₁ := by
    intro t ht
    simp only [Function.mem_support] at ht
    by_contra hnot
    have ht0 : t ∉ J₀ := fun h => hnot (Or.inl h)
    have ht1 : t ∉ J₁ := fun h => hnot (Or.inr h)
    exact ht (hZzero t ht0 ht1)
  have hHsupport : Function.support H ⊆ J₀ ∪ J₁ := by
    intro t ht
    simp only [Function.mem_support] at ht
    by_contra hnot
    have ht0 : t ∉ J₀ := fun h => hnot (Or.inl h)
    have ht1 : t ∉ J₁ := fun h => hnot (Or.inr h)
    exact ht (hHzero t ht0 ht1)
  have hJunion : IsCompact (J₀ ∪ J₁) := hJ₀c.union hJ₁c
  have hZcompact : HasCompactSupport Z :=
    HasCompactSupport.of_support_subset_isCompact hJunion hZsupport
  have hHcompact : HasCompactSupport H :=
    HasCompactSupport.of_support_subset_isCompact hJunion hHsupport
  have hZmemRay : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) :=
    hZcont'.memLp_of_hasCompactSupport hZcompact
  have hHmemRay : MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) :=
    hHcont'.memLp_of_hasCompactSupport hHcompact
  have hZerrSupport : Function.support (fun τ => Z τ - f τ) ⊆ Iio T := by
    intro τ hτ
    simp only [Function.mem_support] at hτ
    by_contra hnot
    have hTτ : T ≤ τ := le_of_not_gt hnot
    have hτf : τ ∉ tsupport f := fun h => (not_lt_of_ge hTτ) (htsuppf h)
    have hτJ₀ : τ ∉ J₀ := fun h => (not_lt_of_ge hTτ) (hJ₀below h)
    have hτJ₁ : τ ∉ J₁ := fun h => (not_lt_of_ge hTτ) (hJ₁below h)
    have hfzero : f τ = 0 := image_eq_zero_of_notMem_tsupport hτf
    exact hτ (by rw [hZzero τ hτJ₀ hτJ₁, hfzero]; simp)
  have hHerrSupport : Function.support (fun τ => H τ - j (deriv f τ)) ⊆ Iio T := by
    intro τ hτ
    simp only [Function.mem_support] at hτ
    by_contra hnot
    have hTτ : T ≤ τ := le_of_not_gt hnot
    have hτf : τ ∉ tsupport f := fun h => (not_lt_of_ge hTτ) (htsuppf h)
    have hτJ₀ : τ ∉ J₀ := fun h => (not_lt_of_ge hTτ) (hJ₀below h)
    have hτJ₁ : τ ∉ J₁ := fun h => (not_lt_of_ge hTτ) (hJ₁below h)
    have hdf : deriv f τ = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact hτf (cont_selection_deriv_tsupport_subset f h)
    exact hτ (by rw [hHzero τ hτJ₀ hτJ₁, hdf]; simp)
  let hFmem := PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
    (b := b) (T := T) hf.continuous p.q
  let hJfmem := PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
    (b := b) (T := T)
    ((PParabolic.FunctionSpaces.DirichletSpace.valueToDual hpEnergy).continuous.comp
      (hf.continuous_deriv (by simp))) p.dual.q
  have hcloseValue :
      (eLpNorm (fun τ => Z τ - f τ) p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)).toReal =
        ‖hZmem.toLp (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => Z τ.val) -
          hFmem.toLp (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => f τ.val)‖ := by
    rw [cont_selection_norm_window b T p.q
      (fun τ => Z τ - f τ)
      (hZcont'.sub hf.continuous).aestronglyMeasurable hZerrSupport]
    rw [← Lp.norm_toLp (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
      Z τ.val - f τ.val) (hZmem.sub hFmem)]
    rw [← MemLp.toLp_sub hZmem hFmem]
    rfl
  have htoLpSub :
      hHmem.toLp (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => H τ.val) -
        hJfmem.toLp (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
          j (deriv f τ.val)) =
      (hHmem.sub hJfmem).toLp (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
        H τ.val - j (deriv f τ.val)) := by
    convert (MemLp.toLp_sub hHmem hJfmem).symm using 1 <;> rfl
  have hcloseDual :
      (eLpNorm (fun τ => H τ - j (deriv f τ)) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.rayVolume b)).toReal =
        ‖hHmem.toLp (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => H τ.val) -
          hJfmem.toLp (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
            j (deriv f τ.val))‖ := by
    rw [cont_selection_norm_window b T p.dual.q
      (fun τ => H τ - j (deriv f τ))
      (hHcont'.sub (j.continuous.comp (hf.continuous_deriv (by simp)))).aestronglyMeasurable
      hHerrSupport]
    rw [← Lp.norm_toLp (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
      H τ.val - j (deriv f τ.val)) (hHmem.sub hJfmem)]
    rw [htoLpSub]
  have hclose' :
      (eLpNorm (fun τ => Z τ - f τ) p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)).toReal +
        (eLpNorm (fun τ => H τ - j (deriv f τ)) p.dual.q
          (PParabolic.FunctionSpaces.Evolution.rayVolume b)).toReal < η := by
    rw [hcloseValue, hcloseDual]
    simpa [hFmem, hJfmem, H, j, map_add] using hclose
  refine ⟨Q, Z, H, ?_⟩
  refine ⟨hQcd', hQc', hQsupport', hQnonneg', hQfloor', hZcont', hHcont',
    hZrep', hden', hZmemRay, hHmemRay, ?_⟩
  simpa [j] using hclose'



private theorem continuation_time_slice_floor_core
    {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [SFinite μ]
    {a c : ℝ} (I : Set ℝ) (hI : MeasurableSet I) (hIW : I ⊆ Ioo a c)
    (B : Set S) (hB : MeasurableSet B)
    (ε : {e : ℝ // 0 < e}) (t : ℝ)
    (r : Evolution.Time a c → S → ℝ) (F : S → ℝ)
    (hr : StronglyMeasurable (fun z : S × Evolution.Time a c => r z.2 z.1))
    (horder : ∀ᵐ s ∂Evolution.timeMeasure a c, ∀ᵐ x ∂μ,
      B.indicator (fun _ => (1 : ℝ)) x * I.indicator (fun _ => (1 : ℝ)) s.val ≤ r s x)
    (hint : ∀ᵐ x ∂μ, Integrable (fun s : Evolution.Time a c =>
      timeKernel ε (t - s.val) * r s x) (Evolution.timeMeasure a c))
    (hrep : ∀ᵐ x ∂μ, F x = ∫ s : Evolution.Time a c,
      timeKernel ε (t - s.val) * r s x ∂Evolution.timeMeasure a c) :
    ∀ᵐ x ∂μ, B.indicator (fun _ => (1 : ℝ)) x *
      (∫ s, timeKernel ε s * I.indicator (fun _ => (1 : ℝ)) (t-s)) ≤ F x := by
  let ν := Evolution.timeMeasure a c
  let k : ℝ → ℝ := fun s => timeKernel ε (t - s)
  let χ : ℝ → ℝ := I.indicator (fun _ => 1)
  let χB : S → ℝ := B.indicator (fun _ => 1)
  have hχ : Measurable χ := measurable_const.indicator hI
  have hχB : Measurable χB := measurable_const.indicator hB
  have hmeas : MeasurableSet {z : S × Evolution.Time a c |
      χB z.1 * χ z.2.val ≤ r z.2 z.1} :=
    measurableSet_le ((hχB.comp measurable_fst).mul
      (hχ.comp (measurable_subtype_coe.comp measurable_snd))) hr.measurable
  have hswap : ∀ᵐ x ∂μ, ∀ᵐ s ∂ν, χB x * χ s.val ≤ r s x :=
    (Measure.ae_ae_comm hmeas).mpr horder
  have hkc : Continuous k :=
    (contDiff_timeKernel ε).continuous.comp (continuous_const.sub continuous_id)
  obtain ⟨C,hC⟩ := (contDiff_timeKernel ε).continuous.bounded_above_of_compact_support
    (hasCompactSupport_timeKernel ε)
  have hintK : Integrable (fun s : Evolution.Time a c => k s.val * χ s.val) ν := by
    apply Integrable.of_bound (((hkc.measurable.mul hχ).comp
      measurable_subtype_coe).aestronglyMeasurable) C
    filter_upwards with s
    by_cases hs : s.val ∈ I
    · simpa [χ, hs, k] using hC (t - s.val)
    · simpa [χ, hs] using (norm_nonneg (timeKernel ε 0)).trans (hC 0)
  have hmass : (∫ s : Evolution.Time a c, k s.val * χ s.val ∂ν) =
      ∫ s, timeKernel ε s * χ (t-s) := by
    let F : ℝ → ℝ := fun s => k s * χ s
    have hs : (Ioo a c).indicator F = F := by
      funext s
      by_cases hs : s ∈ Ioo a c
      · simp [hs]
      · simp [hs, F, χ, show s ∉ I from fun hi => hs (hIW hi)]
    calc
      _ = ∫ s in Ioo a c, F s := integral_timeMeasure_comp F
      _ = ∫ s, F s := by rw [← integral_indicator measurableSet_Ioo, hs]
      _ = ∫ s, F (t-s) := (integral_sub_left_eq_self F volume t).symm
      _ = _ := by simp [F, k]
  filter_upwards [hswap, hint, hrep] with x hx hix hrx
  change χB x * (∫ s, timeKernel ε s * χ (t - s)) ≤ F x
  rw [← hmass, ← integral_const_mul, hrx]
  refine integral_mono_ae (hintK.const_mul (χB x)) hix ?_
  filter_upwards [hx] with s hs
  calc
    χB x * (k s.val * χ s.val) = k s.val * (χB x * χ s.val) := by ring
    _ ≤ k s.val * r s x := mul_le_mul_of_nonneg_left hs (timeKernel_nonneg ε _)

/-- For the reflected value, its given ray obstacle order and its full-line nonnegative value
class imply the required order on every fixed box slice. The supplied jointly measurable
representative, its slice identification, and the scalar convolution formula then give the
stated floor for every supplied smoothing index, every box, every time, and almost every spatial
point, in that order. -/
theorem continuation_box_slice_floor_le_time_smoothed_value
    {n m : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a c : ℝ)
    (lo hi : Fin m → PParabolic.Space n) (s t : Fin m → ℝ)
    (K : Set (PParabolic.Space n × ℝ))
    (vB : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)
    (ε : ℕ → {e : ℝ // 0 < e})
    (f : ℕ → ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)
    (r : PParabolic.FunctionSpaces.Evolution.Time a c →
      PParabolic.Space n → ℝ)
    (hbox : ∀ i k, lo i k < hi i k)
    (_htime : ∀ i, s i < t i)
    (hK : K = ⋃ i : Fin m,
      Set.Icc (lo i) (hi i) ×ˢ Set.Icc (s i) (t i))
    (hKsub : K ⊆ D.carrier ×ˢ Set.Ioi b)
    (hIinside : ∀ i, Set.Icc (s i) (t i) ⊆ Set.Ioo a c)
    (hmajor : ∀ᵐ u ∂PParabolic.FunctionSpaces.Evolution.rayVolume b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      (Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (x,u)) ≤
        ((vB u).scalarLp : PParabolic.Space n → ℝ) x)
    (hnonneg : ∀ᵐ u ∂(volume : Measure ℝ), 0 ≤
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (PParabolic.old_energy_exponent_bridge hn hp2) (vB u))
    (hrJoint : StronglyMeasurable
      (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a c =>
        r z.2 z.1))
    (hrRepresent : ∀ᵐ u ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      r u =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        ((vB u.val).scalarLp : PParabolic.Space n → ℝ))
    (hrIntegrable : ∀ k τ, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      Integrable
        (fun u : PParabolic.FunctionSpaces.Evolution.Time a c =>
          PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k) (τ-u.val) * r u x)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hFubini : ∀ k τ,
      ((f k τ).scalarLp : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (fun x => ∫ u : PParabolic.FunctionSpaces.Evolution.Time a c,
          PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k) (τ-u.val) * r u x
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c)) :
    ∀ k : ℕ, ∀ i : Fin m, ∀ τ : ℝ,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        (Set.Icc (lo i) (hi i)).indicator
            (fun _ : PParabolic.Space n => (1 : ℝ)) x *
          (∫ σ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k) σ *
            (Set.Icc (s i) (t i)).indicator (fun _ : ℝ => (1 : ℝ)) (τ-σ)) ≤
          ((f k τ).scalarLp : PParabolic.Space n → ℝ) x := by
  classical
  let μD := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let μT := PParabolic.FunctionSpaces.Evolution.timeMeasure a c
  let _ : IsFiniteMeasure μD := by
    dsimp [μD]
    exact isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  let _ : IsFiniteMeasure μT := by
    dsimp [μT]
    infer_instance
  let hp := PParabolic.old_energy_exponent_bridge hn hp2
  have henergy : PParabolic.IsEnergyExponent n p :=
    (PParabolic.isEnergyExponent_iff n p).2 (by
      have hnreal : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast (by omega : 0 < n)
      have hratio : 2 * (n : ℝ) / ((n : ℝ) + 2) < 2 := by
        apply (div_lt_iff₀ (by linarith)).2
        nlinarith
      exact hratio.trans hp2)
  have hvalueNonnegReal : ∀ᵐ u ∂volume.restrict (Set.Ioo a c),
      0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (vB u) :=
    Filter.Eventually.filter_mono (ae_mono Measure.restrict_le_self) hnonneg
  have hvalueNonnegTime : ∀ᵐ u ∂μT,
      0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (vB u.val) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
      (b := a) (T := c)).mpr hvalueNonnegReal
  have hrNonnegTime : ∀ᵐ u ∂μT, ∀ᵐ x ∂μD, 0 ≤ r u x := by
    filter_upwards [hrRepresent, hvalueNonnegTime] with u hrep hu
    have hcoe : ∀ᵐ x ∂μD,
        0 ≤ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp
          (vB u.val) : PParabolic.FunctionSpaces.ValueLp D.carrier) :
            PParabolic.Space n → ℝ) x :=
      (Lp.coeFn_nonneg _).2 hu
    have hscalar : ∀ᵐ x ∂μD,
        0 ≤ ((vB u.val).scalarLp : PParabolic.Space n → ℝ) x := by
      filter_upwards [hcoe, (vB u.val).toValueLp_ae henergy] with x hx heq
      rw [← heq]
      exact hx
    filter_upwards [hrep, hscalar] with x hxr hx
    rw [hxr]
    exact hx
  have hmajorReal : ∀ᵐ u ∂volume, u ∈ Set.Ioi b →
      ∀ᵐ x ∂μD,
        (Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (x,u)) ≤
          ((vB u).scalarLp : PParabolic.Space n → ℝ) x :=
    (ae_restrict_iff' measurableSet_Ioi).mp hmajor
  intro k i τ
  let B : Set (PParabolic.Space n) := Set.Icc (lo i) (hi i)
  let J : Set ℝ := Set.Icc (s i) (t i)
  have hJray : J ⊆ Set.Ioi b := by
    intro u hu
    have hlo : lo i ∈ B := by
      constructor
      · exact le_rfl
      · intro j
        exact (hbox i j).le
    have huK : (lo i, u) ∈ K := by
      rw [hK]
      exact Set.mem_iUnion.mpr ⟨i, ⟨hlo, hu⟩⟩
    exact (hKsub huK).2
  have hmajorWindow : ∀ᵐ u ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      u.val ∈ J →
      ∀ᵐ x ∂μD,
        (Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (x,u.val)) ≤
          ((vB u.val).scalarLp : PParabolic.Space n → ℝ) x := by
    have hrestricted : ∀ᵐ u ∂volume.restrict (Set.Ioo a c),
        u ∈ J →
          ∀ᵐ x ∂μD,
            (Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (x,u)) ≤
              ((vB u).scalarLp : PParabolic.Space n → ℝ) x := by
      have hmajorRestricted : ∀ᵐ u ∂volume.restrict (Set.Ioo a c),
          u ∈ Set.Ioi b →
            ∀ᵐ x ∂μD,
              (Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (x,u)) ≤
                ((vB u).scalarLp : PParabolic.Space n → ℝ) x :=
        Filter.Eventually.filter_mono (ae_mono Measure.restrict_le_self) hmajorReal
      filter_upwards [hmajorRestricted] with u hu hJ
      exact hu (hJray hJ)
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
      (b := a) (T := c)).mpr hrestricted
  have hKmem (x : PParabolic.Space n) (hx : x ∈ B) (u : ℝ) (hu : u ∈ J) :
      (x,u) ∈ K := by
    rw [hK]
    exact Set.mem_iUnion.mpr ⟨i, ⟨hx, hu⟩⟩
  have hKindNonneg (x : PParabolic.Space n) (u : ℝ) :
      0 ≤ Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (x,u) := by
    by_cases hx : (x,u) ∈ K <;> simp [hx]
  have hfloorLE (x : PParabolic.Space n) (u : ℝ) :
      B.indicator (fun _ : PParabolic.Space n => (1 : ℝ)) x *
          J.indicator (fun _ : ℝ => (1 : ℝ)) u ≤
        Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (x,u) := by
    by_cases hx : x ∈ B
    · by_cases hu : u ∈ J
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hu, one_mul,
          Set.indicator_of_mem (hKmem x hx u hu)]
      · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hu, mul_zero]
        exact hKindNonneg x u
    · rw [Set.indicator_of_notMem hx, zero_mul]
      exact hKindNonneg x u
  have horderOnJ : ∀ᵐ u ∂μT, ∀ hu : u.val ∈ J, ∀ᵐ x ∂μD,
      B.indicator (fun _ : PParabolic.Space n => (1 : ℝ)) x *
        J.indicator (fun _ : ℝ => (1 : ℝ)) u.val ≤ r u x := by
    filter_upwards [hmajorWindow, hrRepresent] with u hu hrep huJ
    filter_upwards [hu huJ, hrep] with x hx hxrep
    calc
      B.indicator (fun _ : PParabolic.Space n => (1 : ℝ)) x *
          J.indicator (fun _ : ℝ => (1 : ℝ)) u.val ≤
            Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (x,u.val) :=
        hfloorLE x u.val
      _ ≤ ((vB u.val).scalarLp : PParabolic.Space n → ℝ) x := hx
      _ = r u x := hxrep.symm
  have horder : ∀ᵐ u ∂μT, ∀ᵐ x ∂μD,
      B.indicator (fun _ : PParabolic.Space n => (1 : ℝ)) x *
        J.indicator (fun _ : ℝ => (1 : ℝ)) u.val ≤ r u x := by
    filter_upwards [horderOnJ, hrNonnegTime] with u hu hn
    by_cases huJ : u.val ∈ J
    · exact hu huJ
    · filter_upwards [hn] with x hx
      simpa [Set.indicator_of_notMem huJ] using hx
  have hcore := continuation_time_slice_floor_core
    (μ := μD) (I := J) measurableSet_Icc (hIinside i)
    (B := B) measurableSet_Icc (ε k) τ r
    ((f k τ).scalarLp : PParabolic.Space n → ℝ) hrJoint horder
    (hrIntegrable k τ) (hFubini k τ)
  exact hcore


end PParabolic.Internal.TierC.ExistsVariationalCapacityComparison

end
