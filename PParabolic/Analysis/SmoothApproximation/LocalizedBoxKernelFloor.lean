/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletSpace
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.Analysis.SpatialLpMollification
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing

import PParabolic.Analysis.SmoothApproximation.BoxKernelMass

/-! Localized spatial convolution and product kernel floors on finite box cylinders. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology ContDiff Convolution

namespace PParabolic.Analysis.Internal.SpatialLpMollification

private theorem localized_spatial_convolution_lower_bound
    {n : ℕ} (p : PParabolic.Exponent) {D B : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hB : MeasurableSet B) (hBD : B ⊆ D)
    (v : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (c : ℝ) (hc : 0 ≤ c)
    (hnonneg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ v x)
    (hmajor : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      B.indicator (fun _ : PParabolic.Space n => c) x ≤ v x)
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius)
    (x : PParabolic.Space n) :
    (∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r y *
      B.indicator (fun _ : PParabolic.Space n => c) (x-y)) ≤
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
        (D.indicator (v : PParabolic.Space n → ℝ)) x := by
  let κ := PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r
  let f : PParabolic.Space n → ℝ := D.indicator (v : PParabolic.Space n → ℝ)
  let g : PParabolic.Space n → ℝ := B.indicator (fun _ : PParabolic.Space n => c)
  have hf : MemLp f p.q volume := by
    rw [show f = D.indicator (v : PParabolic.Space n → ℝ) by rfl,
      memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet]
    simpa [PParabolic.FunctionSpaces.spatialMeasure] using (Lp.memLp v)
  have hconv :=
    PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp
      p hf (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r).continuous
      (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r)
  have hleftInt : Integrable (fun y => κ y * f (x-y)) volume := by
    simpa only [κ, f, ConvolutionExistsAt,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hconv x
  have hκint : Integrable κ volume := by
    exact (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r).continuous
      |>.integrable_of_hasCompactSupport
        (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r)
  have hgmeas : Measurable (fun y : PParabolic.Space n => g (x-y)) := by
    apply (Measurable.indicator measurable_const hB).comp
    exact measurable_const.sub measurable_id
  have hgbound : ∀ᵐ y ∂volume, ‖g (x-y)‖ ≤ |c| := by
    filter_upwards with y
    by_cases hy : x-y ∈ B
    · simp [g, hy, abs_of_nonneg hc]
    · simp [g, hy]
  have hrightInt : Integrable (fun y => κ y * g (x-y)) volume :=
    hκint.mul_bdd hgmeas.aestronglyMeasurable hgbound
  have hnonnegVol : ∀ᵐ z ∂volume, z ∈ D → 0 ≤ (v : PParabolic.Space n → ℝ) z :=
    (ae_restrict_iff' hD.measurableSet).1 hnonneg
  have hmajorVol : ∀ᵐ z ∂volume, z ∈ D →
      B.indicator (fun _ : PParabolic.Space n => c) z ≤ v z :=
    (ae_restrict_iff' hD.measurableSet).1 hmajor
  have hpointZ : ∀ᵐ z ∂volume, g z ≤ f z := by
    filter_upwards [hnonnegVol, hmajorVol] with z hnonnegZ hmajorZ
    by_cases hzB : z ∈ B
    · have hzD : z ∈ D := hBD hzB
      have hv : c ≤ v z := by
        simpa [Set.indicator_of_mem hzB] using hmajorZ hzD
      simpa [g, f, hzB, hzD] using hv
    · change B.indicator (fun _ : PParabolic.Space n => c) z ≤
        D.indicator (v : PParabolic.Space n → ℝ) z
      by_cases hzD : z ∈ D
      · have hv : 0 ≤ v z := hnonnegZ hzD
        simpa [g, f, hzB, hzD] using hv
      · simp [hzB, hzD]
  have hpoint : (fun y => g (x-y)) ≤ᵐ[volume] (fun y => f (x-y)) :=
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hpointZ
  have hmul : (fun y => κ y * g (x-y)) ≤ᵐ[volume]
      (fun y => κ y * f (x-y)) := by
    filter_upwards [hpoint] with y hy
    exact mul_le_mul_of_nonneg_left hy
      (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r y)
  calc
    (∫ y, κ y * g (x-y)) ≤ ∫ y, κ y * f (x-y) :=
      integral_mono_ae hrightInt hleftInt hmul
    _ = PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
        (D.indicator (v : PParabolic.Space n → ℝ)) x := by
      simp [κ, f, PParabolic.Analysis.Internal.SpatialLpMollification.smooth,
        convolution_def]

/--
For the same time-smoothed path, cutoff, and exterior path, combine the
time-slice floor with spatial convolution. The result keeps every positive
spatial radius and gives the product-mass floor on the full closed cylinders.
-/
theorem box_floor_of_localized_spatial_convolution
    {n m : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (_hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T : ℝ} (_hbt : b < T)
    (lo hi : Fin m → PParabolic.Space n) (s t : Fin m → ℝ)
    (hbox : ∀ i k, lo i k < hi i k) (htime : ∀ i, s i < t i)
    (K : Set (PParabolic.Space n × ℝ))
    (hK : K = ⋃ i : Fin m,
      Set.Icc (lo i) (hi i) ×ˢ Set.Icc (s i) (t i))
    (hKsub : K ⊆ D.carrier ×ˢ Set.Ioo b T)
    (f g : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)
    (θ : PParabolic.Space n → ℝ)
    (ε : ℝ) (hε : 0 < ε)
    (hθrange : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1)
    (hθbox : ∀ i x, x ∈ Set.Icc (lo i) (hi i) → θ x = 1)
    (hfnonneg : ∀ τ, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ ((f τ).scalarLp : PParabolic.Space n → ℝ) x)
    (hgrelation : ∀ τ,
      ((g τ).scalarLp : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        fun x => (1 - θ x) * ((f τ).scalarLp : PParabolic.Space n → ℝ) x)
    (hfloor : ∀ i τ,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        (Set.Icc (lo i) (hi i)).indicator
            (fun _ : PParabolic.Space n => (1 : ℝ)) x *
          (∫ σ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
            ⟨ε, hε⟩ σ *
            (Set.Icc (s i) (t i)).indicator (fun _ : ℝ => (1 : ℝ)) (τ-σ)) ≤
          ((f τ).scalarLp : PParabolic.Space n → ℝ) x) :
    let Mt : Fin m → ℝ → ℝ := fun i τ =>
      ∫ σ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨ε, hε⟩ σ *
        (Set.Icc (s i) (t i)).indicator (fun _ : ℝ => (1 : ℝ)) (τ-σ)
    let Mx : PParabolic.Analysis.Internal.SpatialLpMollification.Radius →
        Fin m → PParabolic.Space n → ℝ := fun r i x =>
      ∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r y *
        (Set.Icc (lo i) (hi i)).indicator
          (fun _ : PParabolic.Space n => (1 : ℝ)) (x-y)
    let Q : PParabolic.Analysis.Internal.SpatialLpMollification.Radius →
        ℝ → PParabolic.Space n → ℝ := fun r τ x =>
      ∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r y *
        D.carrier.indicator
          (fun z => (((f τ - g τ).scalarLp : PParabolic.Space n → ℝ) z)) (x-y)
    ∃ ε₀ δ₀ : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧
      (∀ r i x τ, Mt i τ * Mx r i x ≤ Q r τ x) ∧
      (∀ r, ε < ε₀ → r.val < δ₀ → ∀ z ∈ K,
        (8 : ℝ) ^ (-(n : ℤ)) / 2 ≤ Q r z.2 z.1) := by
  classical
  have hgeom : IsOpen D.carrier ∧ IsConnected D.carrier ∧
      Bornology.IsBounded D.carrier ∧ PParabolic.Analysis.HasLipschitzBoundary D.carrier :=
    D.geometry
  have hD : IsOpen D.carrier := hgeom.1
  have hBsub : ∀ i : Fin m, Set.Icc (lo i) (hi i) ⊆ D.carrier := by
    intro i x hx
    have hmid : (s i + t i) / 2 ∈ Set.Icc (s i) (t i) := by
      constructor <;> linarith [htime i]
    have hzK : (x, (s i + t i) / 2) ∈ K := by
      rw [hK]
      exact mem_iUnion.mpr ⟨i, ⟨hx, hmid⟩⟩
    exact (hKsub hzK).1
  let cs : List ((PParabolic.Space n × PParabolic.Space n) × (ℝ × ℝ)) :=
    List.ofFn fun i : Fin m => ((lo i, hi i), (s i, t i))
  have hbox' : ∀ c ∈ cs, ∀ j, c.1.1 j < c.1.2 j := by
    intro c hc j
    simp only [cs, List.mem_ofFn] at hc
    rcases hc with ⟨i, rfl⟩
    exact hbox i j
  have htime' : ∀ c ∈ cs, c.2.1 < c.2.2 := by
    intro c hc
    simp only [cs, List.mem_ofFn] at hc
    rcases hc with ⟨i, rfl⟩
    exact htime i
  have hmass :=
    PParabolic.Analysis.Internal.SpatialLpMollification.exists_uniform_box_cylinder_kernel_mass_lower_bound
      hn cs hbox' htime'
  obtain ⟨ε₀, δ₀, hε₀, hδ₀, hmassCanonical⟩ := hmass
  have hmassLower : ∀ ε' δ' : ℝ, (hε' : 0 < ε') → ε' < ε₀ →
      (hδ' : 0 < δ') → δ' < δ₀ → ∀ i : Fin m, ∀ x τ,
        x ∈ Set.Icc (lo i) (hi i) → τ ∈ Set.Icc (s i) (t i) →
          (8 : ℝ) ^ (-(n : ℤ)) / 2 ≤
            (∫ σ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
                ⟨ε', hε'⟩ σ *
              (Set.Icc (s i) (t i)).indicator (fun _ : ℝ => (1 : ℝ)) (τ - σ)) *
            (∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n
                ⟨δ', hδ'⟩ y *
              (Set.Icc (lo i) (hi i)).indicator
                (fun _ : PParabolic.Space n => (1 : ℝ)) (x - y)) := by
    intro ε' δ' hε' hεsmall' hδ' hδsmall' i x τ hx hτ
    let c : (PParabolic.Space n × PParabolic.Space n) × (ℝ × ℝ) :=
      ((lo i, hi i), (s i, t i))
    have hc : c ∈ cs := by
      simp only [cs, List.mem_ofFn]
      exact ⟨i, by simp [c]⟩
    have h := hmassCanonical ε' δ' hε' hεsmall' hδ' hδsmall' c hc x τ hx hτ
    simpa [c] using h
  dsimp only
  let Mt : Fin m → ℝ → ℝ := fun i τ =>
    ∫ σ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨ε, hε⟩ σ *
      (Set.Icc (s i) (t i)).indicator (fun _ : ℝ => (1 : ℝ)) (τ-σ)
  let Mx : PParabolic.Analysis.Internal.SpatialLpMollification.Radius →
      Fin m → PParabolic.Space n → ℝ := fun r i x =>
    ∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r y *
      (Set.Icc (lo i) (hi i)).indicator
        (fun _ : PParabolic.Space n => (1 : ℝ)) (x-y)
  let Q : PParabolic.Analysis.Internal.SpatialLpMollification.Radius →
      ℝ → PParabolic.Space n → ℝ := fun r τ x =>
    ∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r y *
      D.carrier.indicator
        (fun z => (((f τ - g τ).scalarLp : PParabolic.Space n → ℝ) z)) (x-y)
  have hfloorAll : ∀ r i x τ, Mt i τ * Mx r i x ≤ Q r τ x := by
    intro r i x τ
    let B := Set.Icc (lo i) (hi i)
    let mt : ℝ := Mt i τ
    let κ := PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r
    let v := f τ - g τ
    have hMtNonneg : 0 ≤ mt := integral_nonneg fun σ =>
      mul_nonneg
        (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg ⟨ε, hε⟩ σ)
        (by by_cases hσ : τ - σ ∈ Set.Icc (s i) (t i) <;> simp [hσ])
    have hscalarSub : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        ((v.scalarLp : PParabolic.Space n → ℝ) x) =
          ((f τ).scalarLp : PParabolic.Space n → ℝ) x -
            ((g τ).scalarLp : PParabolic.Space n → ℝ) x := by
      filter_upwards [Lp.coeFn_sub (f τ).scalarLp (g τ).scalarLp] with x hx
      rw [show v = f τ - g τ by rfl,
        PParabolic.FunctionSpaces.DirichletSpace.scalarLp_sub]
      exact hx
    have hnonneg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        0 ≤ (v.scalarLp : PParabolic.Space n → ℝ) x := by
      filter_upwards [hfnonneg τ, hgrelation τ, hscalarSub] with x hfx hgx hsub
      have hdiff : ((v.scalarLp : PParabolic.Space n → ℝ) x) =
          θ x * ((f τ).scalarLp : PParabolic.Space n → ℝ) x := by
        rw [hsub, hgx]
        ring
      rw [hdiff]
      exact mul_nonneg (hθrange x).1 hfx
    have hmajor : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        B.indicator (fun _ : PParabolic.Space n => mt) x ≤
          (v.scalarLp : PParabolic.Space n → ℝ) x := by
      filter_upwards [hfloor i τ, hgrelation τ, hnonneg, hscalarSub]
        with x hfx hgx hvx hsub
      by_cases hx : x ∈ B
      · have hfx' : mt ≤ ((f τ).scalarLp : PParabolic.Space n → ℝ) x := by
          simpa [B, hx] using hfx
        have hvEq : ((v.scalarLp : PParabolic.Space n → ℝ) x) =
            ((f τ).scalarLp : PParabolic.Space n → ℝ) x := by
          rw [hsub, hgx, hθbox i x (by simpa [B] using hx)]
          ring
        simpa [B, hx, hvEq] using hfx'
      · simpa [B, hx] using hvx
    have hconv := localized_spatial_convolution_lower_bound p
      hD measurableSet_Icc (hBsub i)
      v.scalarLp mt hMtNonneg hnonneg hmajor r x
    have hfactor : (∫ y, κ y * B.indicator
        (fun _ : PParabolic.Space n => mt) (x-y)) =
        mt * (∫ y, κ y * B.indicator
          (fun _ : PParabolic.Space n => (1 : ℝ)) (x-y)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : x-y ∈ B
      · simp [hy, mul_comm]
      · simp [hy]
    change mt * (∫ y, κ y * B.indicator
        (fun _ : PParabolic.Space n => (1 : ℝ)) (x-y)) ≤
      ∫ y, κ y * D.carrier.indicator
        (fun z => ((v.scalarLp : PParabolic.Space n → ℝ) z)) (x-y)
    calc
      _ = ∫ y, κ y * B.indicator
          (fun _ : PParabolic.Space n => mt) (x-y) := hfactor.symm
      _ ≤ PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
          (D.carrier.indicator (v.scalarLp : PParabolic.Space n → ℝ)) x := hconv
      _ = ∫ y, κ y * D.carrier.indicator
          (fun z => ((v.scalarLp : PParabolic.Space n → ℝ) z)) (x-y) := by
        simp [κ, PParabolic.Analysis.Internal.SpatialLpMollification.smooth,
          convolution_def]
  refine ⟨ε₀, δ₀, hε₀, hδ₀, hfloorAll, ?_⟩
  · intro r hεsmall hδsmall z hzK
    have hzUnion : z ∈ ⋃ i : Fin m,
        Set.Icc (lo i) (hi i) ×ˢ Set.Icc (s i) (t i) := by
      rw [← hK]
      exact hzK
    rcases mem_iUnion.mp hzUnion with ⟨i, hi⟩
    rcases mem_prod.mp hi with ⟨hx, hτ⟩
    have hmassAt := hmassLower ε r.val hε hεsmall r.property hδsmall i
      z.1 z.2 hx hτ
    have hfloorAt := hfloorAll r i z.1 z.2
    exact hmassAt.trans hfloorAt

end PParabolic.Analysis.Internal.SpatialLpMollification

end
