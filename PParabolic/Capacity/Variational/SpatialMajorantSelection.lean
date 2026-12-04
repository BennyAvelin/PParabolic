/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.SpatialLpMollification
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletSpace
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergy
public import PParabolic.FunctionSpaces.GelfandTriple.DirichletTimeReflection
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.GeneralReference.ReferenceDomain

import PParabolic.Analysis.SmoothApproximation.LocalizedBoxKernelFloor
import PParabolic.Equation.Weak.Basic.DownwardJump
import PParabolic.FunctionSpaces.ParabolicSobolev.SmoothDirichletSlices
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives

/-! Spatial selection of a smooth majorant with the prescribed floor and cost bounds. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace PParabolic.GeneralReference

private theorem combined_supported_smooth_scalarLp
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ D) :
    (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := hD) (hb := hDb) φ hφ hcφ hsφ).scalarLp =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] φ := by
  exact ((hφ.continuous.memLp_of_hasCompactSupport hcφ).restrict D).coeFn_toLp

private theorem combined_supported_smooth_j_apply
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hp : PParabolic.IsEnergyExponent n p)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ D)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb) :
    PParabolic.FunctionSpaces.DirichletSpace.valueToDual hp
      (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := hD) (hb := hDb) φ hφ hcφ hsφ) v =
      ∫ x, φ x * ((v.scalarLp : PParabolic.Space n → ℝ) x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  change inner ℝ
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        ((PParabolic.isEnergyExponent_iff n p).1 hp)
        (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := hD) (hb := hDb) φ hφ hcφ hsφ))
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        ((PParabolic.isEnergyExponent_iff n p).1 hp) v) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [
    PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae
      ((PParabolic.isEnergyExponent_iff n p).1 hp)
      (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := hD) (hb := hDb) φ hφ hcφ hsφ),
    PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae
      ((PParabolic.isEnergyExponent_iff n p).1 hp) v,
    combined_supported_smooth_scalarLp hn p hD hDb φ hφ hcφ hsφ]
    with x hφv hv hφs
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hφv, hv, hφs]
  ring

private theorem combined_timeDerivative_slice_memLp
    {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (q : PParabolic.Space n × ℝ → ℝ)
    (hq : ContDiff ℝ (∞ : ℕ∞ω) q) (hcq : HasCompactSupport q) :
    ∀ τ, MemLp
      (fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,τ))
      p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
  intro τ
  let q' : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q
  have hq'cont : ContDiff ℝ (∞ : ℕ∞ω) q' := by
    change ContDiff ℝ (∞ : ℕ∞ω)
      ((fun z => fderiv ℝ q z (0, 1)) : PParabolic.Space n × ℝ → ℝ)
    exact (hq.contDiff_fderiv_apply (by simp)).comp
      (contDiff_id.prodMk contDiff_const)
  have hq'compact : HasCompactSupport q' := by
    change HasCompactSupport (fderiv ℝ q · (0, 1))
    exact HasCompactSupport.fderiv_apply (𝕜 := ℝ) hcq (0, 1)
  let φ : PParabolic.Space n → ℝ := fun x => q' (x,τ)
  have hφcont : Continuous φ := by
    exact hq'cont.continuous.comp (continuous_id.prodMk continuous_const)
  let S : Set (PParabolic.Space n) := Prod.fst '' tsupport q'
  have hScompact : IsCompact S := hq'compact.isCompact.image continuous_fst
  have hφS : tsupport φ ⊆ S := by
    intro x hx
    have hx' := tsupport_comp_subset_preimage
      (f := fun x : PParabolic.Space n => (x,τ)) q' (by fun_prop) hx
    exact ⟨(x,τ), hx', rfl⟩
  have hφcompact : HasCompactSupport φ := by
    apply HasCompactSupport.of_support_subset_isCompact hScompact
    intro x hx
    exact hφS (subset_tsupport _ hx)
  exact (hφcont.memLp_of_hasCompactSupport hφcompact).restrict D

private theorem combined_norm_sub_le
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (μ : Measure α) [IsFiniteMeasure μ]
    (f g : α → E) (hf : MemLp f r μ) (hg : MemLp g r μ)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖f x - g x‖ ≤ C) :
    ‖hf.toLp f - hg.toLp g‖ ≤ (measureUnivNNReal μ : ℝ) ^ r.toReal⁻¹ * C := by
  rw [← MemLp.toLp_sub hf hg]
  apply Lp.norm_le_of_ae_bound hC
  filter_upwards [(hf.sub hg).coeFn_toLp] with x hx
  rw [hx]
  exact hbound x

/-- Choose a localized approximant whose spatial radius is below the threshold and a remainder approximant so that their sum satisfies the pointwise floor on the compact set and the graph-norm error bound.
-/
theorem exists_spatial_width_with_floor_and_cost_bounds
    {n m : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T : ℝ} (hbt : b < T)
    (lo hi : Fin m → PParabolic.Space n) (s t : Fin m → ℝ)
    (hbox : ∀ i k, lo i k < hi i k) (htime : ∀ i, s i < t i)
    (K : Set (PParabolic.Space n × ℝ))
    (hK : K = ⋃ i : Fin m, Set.Icc (lo i) (hi i) ×ˢ Set.Icc (s i) (t i))
    (_hKcompact : IsCompact K)
    (hKsub : K ⊆ D.carrier ×ˢ Set.Ioo b T)
    (ε : ℝ) (hε : 0 < ε)
    (f : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (_hfc : HasCompactSupport f)
    (hfnonneg : ∀ τ, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ ((f τ).scalarLp : PParabolic.Space n → ℝ) x)
    (hfloor : ∀ i τ,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        (Set.Icc (lo i) (hi i)).indicator
            (fun _ : PParabolic.Space n => (1 : ℝ)) x *
          (∫ σ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨ε, hε⟩ σ *
            (Set.Icc (s i) (t i)).indicator (fun _ : ℝ => (1 : ℝ)) (τ - σ)) ≤
          ((f τ).scalarLp : PParabolic.Space n → ℝ) x) :
    ∀ (ρ : ℝ), 0 < ρ →
      ∀ (θ : PParabolic.Space n → ℝ),
        (_hθsmooth : ContDiff ℝ (⊤ : ℕ∞) θ) →
        (_hθcompact : HasCompactSupport θ) →
        (_hθsupport : tsupport θ ⊆ D.carrier) →
        (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) →
        (∀ x ∈ Prod.fst '' K, θ x = 1) →
        (_hθnear : ∀ x ∈ Prod.fst '' K, ∀ y, dist x y ≤ ρ → θ y = 1) →
      ∀ (g : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
          D.geometry.1 D.geometry.2.2.1),
        (∀ τ, (g τ).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => (1 - θ x) * (f τ).scalarLp x) →
        (hgsmooth : ContDiff ℝ (⊤ : ℕ∞) g) →
        (_hgcompact : HasCompactSupport g) →
        (_hgnonneg : ∀ τ, 0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          (PParabolic.old_energy_exponent_bridge hn hp2) (g τ)) →
      ∀ (_δ : ℝ), (_hδ : 0 < _δ) →
        (_hbuffer : Metric.cthickening _δ (tsupport θ) ⊆ D.carrier) →
      ∀ (r : ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius),
        Tendsto (fun k => (r k).val) atTop (𝓝 0) →
        (∀ k, (r k).val ≤ _δ) →
      let Q : ℕ → PParabolic.Space n → ℝ → ℝ := fun k x τ =>
        PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k)
          (D.carrier.indicator (((f τ - g τ).scalarLp : PParabolic.Space n → ℝ))) x
      ∀ (A : ℕ → ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
          D.geometry.1 D.geometry.2.2.1),
        (∀ k, ContDiff ℝ (⊤ : ℕ∞) (A k)) →
        (_hAcompact : ∀ k, HasCompactSupport (A k)) →
        (∀ k, ContDiff ℝ (⊤ : ℕ∞)
          (fun z : PParabolic.Space n × ℝ => Q k z.1 z.2)) →
        ∀ (_J₀ : Set ℝ), (_hJ₀compact : IsCompact _J₀) →
          (_hAsupport : ∀ k, tsupport (A k) ⊆ _J₀) →
        ∀ (C : Set (PParabolic.Space n × ℝ)), IsCompact C →
          (∀ k, tsupport (fun z : PParabolic.Space n × ℝ => Q k z.1 z.2) ⊆ C) →
        (∀ k, tsupport (fun z : PParabolic.Space n × ℝ => Q k z.1 z.2) ⊆
          D.carrier ×ˢ (Set.univ : Set ℝ)) →
        (∀ k x τ, 0 ≤ Q k x τ) →
        (∀ k τ, (A k τ).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => Q k x τ) →
        (_hAgradient : ∀ k τ,
          (A k τ).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => Q k x τ)) →
        (∀ e > 0, ∃ k₀, ∀ k ≥ k₀, ∀ τ,
          ‖A k τ - (f τ - g τ)‖ +
            ‖deriv (A k) τ - deriv (fun σ : ℝ => f σ - g σ) τ‖ < e) →
      ∀ (J₁ : Set ℝ), (_hJ₁compact : IsCompact J₁) →
        ∀ (R : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ l, ContDiff ℝ (⊤ : ℕ∞) (R l) ∧ HasCompactSupport (R l) ∧
            tsupport (R l) ⊆ D.carrier ×ˢ J₁ ∧ ∀ z, 0 ≤ R l z) →
        ∀ (U V : ℕ → ℝ → PParabolic.FunctionSpaces.DirichletSpace
            hn p D.geometry.1 D.geometry.2.2.1),
          (∀ l τ, ∃ (hd : ContDiff ℝ (⊤ : ℕ∞) (fun x => R l (x, τ)))
            (hc : HasCompactSupport (fun x => R l (x, τ)))
            (hs : tsupport (fun x => R l (x, τ)) ⊆ D.carrier),
            U l τ = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
              (hn := hn) (p := p) (ho := D.geometry.1)
              (hb := D.geometry.2.2.1) (fun x => R l (x, τ)) hd hc hs) →
          (∀ l τ, ∃ (hd : ContDiff ℝ (⊤ : ℕ∞)
                (fun x => deriv (fun σ => R l (x, σ)) τ))
            (hc : HasCompactSupport (fun x => deriv (fun σ => R l (x, σ)) τ))
            (hs : tsupport (fun x => deriv (fun σ => R l (x, σ)) τ) ⊆ D.carrier),
            V l τ = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
              (hn := hn) (p := p) (ho := D.geometry.1)
              (hb := D.geometry.2.2.1)
              (fun x => deriv (fun σ => R l (x, σ)) τ) hd hc hs) →
          (∀ d > 0, ∀ᶠ l in atTop, ∀ τ,
            ‖U l τ - g τ‖ + ‖V l τ - deriv g τ‖ ≤ d) →
      ∀ (δ₀ : ℝ), 0 < δ₀ →
        (∀ δ : ℝ, (hδ : 0 < δ) → δ < δ₀ → ∀ i x τ,
          x ∈ Set.Icc (lo i) (hi i) → τ ∈ Set.Icc (s i) (t i) →
          (8 : ℝ) ^ (-(n : ℤ)) / 2 ≤
            (∫ σ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨ε, hε⟩ σ *
              (Set.Icc (s i) (t i)).indicator (fun _ : ℝ => (1 : ℝ)) (τ - σ)) *
            (∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n ⟨δ, hδ⟩ y *
              (Set.Icc (lo i) (hi i)).indicator
                (fun _ : PParabolic.Space n => (1 : ℝ)) (x - y))) →
      ∀ η > 0, ∃ k l : ℕ, (r k).val < δ₀ ∧
        let q : PParabolic.Space n × ℝ → ℝ := fun z => Q k z.1 z.2 + R l z
        let Z : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
          D.geometry.1 D.geometry.2.2.1 := fun τ => A k τ + U l τ
        let j : PParabolic.FunctionSpaces.DirichletSpace hn p
            D.geometry.1 D.geometry.2.2.1 →L[ℝ]
            StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p
              D.geometry.1 D.geometry.2.2.1) :=
          PParabolic.FunctionSpaces.DirichletSpace.valueToDual
            ((PParabolic.isEnergyExponent_iff n p).2
              (PParabolic.old_energy_exponent_bridge hn hp2))
        let h : ℝ → StrongDual ℝ
            (PParabolic.FunctionSpaces.DirichletSpace hn p
              D.geometry.1 D.geometry.2.2.1) :=
          fun τ => j (deriv (A k) τ + V l τ)
        ContDiff ℝ (∞ : ℕ∞ω) q ∧ HasCompactSupport q ∧
        tsupport q ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) ∧
        (∀ z, 0 ≤ q z) ∧ (∀ z ∈ K,
          (8 : ℝ) ^ (-(n : ℤ)) / 2 ≤ q z) ∧
        ∃ _hZcont : Continuous Z, ∃ _hHcont : Continuous h,
        (∀ τ, (Z τ).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => q (x, τ)) ∧
        (∀ τ v, h τ v =
          ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x, τ) *
            ((v.scalarLp : PParabolic.Space n → ℝ) x)
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
        ∃ hZmem : MemLp
          (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => Z τ.val)
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        ∃ hHmem : MemLp
          (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => h τ.val)
          p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        ‖hZmem.toLp
            (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => Z τ.val) -
          (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
            hf.continuous p.q).toLp
            (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => f τ.val)‖ +
        ‖hHmem.toLp
            (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => h τ.val) -
          (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
            (j.continuous.comp (hf.continuous_deriv (by simp))) p.dual.q).toLp
            (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
              j (deriv f τ.val))‖ < η := by
  classical
  intro ρ hρ θ _hθsmooth _hθcompact _hθsupport hθrange hθone _hθnear
    g hgrelation hgsmooth _hgcompact _hgnonneg _δ _hδ _hbuffer r hr hrδ
  let Q : ℕ → PParabolic.Space n → ℝ → ℝ := fun k x τ =>
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k)
      (D.carrier.indicator (((f τ - g τ).scalarLp : PParabolic.Space n → ℝ))) x
  dsimp only
  intro A hAcd _hAcompact hQcd _J₀ _hJ₀compact _hAsupport C hCcompact hCQ
    hQsupportD hQnonneg hAvalue _hAgradient hAerror
    J₁ _hJ₁compact R hR U V hU hV hUVerror δ₀ hδ₀ hmass η hη
  classical
  let henergy : PParabolic.IsEnergyExponent n p :=
    (PParabolic.isEnergyExponent_iff n p).2
      (PParabolic.old_energy_exponent_bridge hn hp2)
  have hgeom : IsOpen D.carrier ∧ IsConnected D.carrier ∧
      Bornology.IsBounded D.carrier ∧
      PParabolic.Analysis.HasLipschitzBoundary D.carrier := D.geometry
  have hD : IsOpen D.carrier := hgeom.1
  have hDb : Bornology.IsBounded D.carrier := hgeom.2.2.1
  have hθbox : ∀ i x, x ∈ Set.Icc (lo i) (hi i) → θ x = 1 := by
    intro i x hx
    have hmid : (s i + t i) / 2 ∈ Set.Icc (s i) (t i) := by
      constructor <;> linarith [htime i]
    have hxK : (x, (s i + t i) / 2) ∈ K := by
      rw [hK]
      exact mem_iUnion.mpr ⟨i, ⟨hx, hmid⟩⟩
    exact hθone x ⟨(x, (s i + t i) / 2), hxK, rfl⟩
  let j : PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1 →L[ℝ]
      StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1) :=
    PParabolic.FunctionSpaces.DirichletSpace.valueToDual henergy
  let μD := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  have : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  have : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  have hθbox' : ∀ i x, x ∈ Set.Icc (lo i) (hi i) → θ x = 1 := hθbox
  obtain ⟨_, _, _, _, hQproduct, _⟩ :=
    PParabolic.Analysis.Internal.SpatialLpMollification.box_floor_of_localized_spatial_convolution
      hn p hp2 D hbt lo hi s t hbox htime K hK hKsub f g θ ε hε
      hθrange hθbox' hfnonneg hgrelation hfloor
  have hQcompact' (k : ℕ) :
      HasCompactSupport (fun z : PParabolic.Space n × ℝ => Q k z.1 z.2) := by
    apply HasCompactSupport.of_support_subset_isCompact hCcompact
    intro z hz
    exact hCQ k (subset_tsupport _ hz)
  have hUrep (l : ℕ) (τ : ℝ) :
      (U l τ).scalarLp =ᵐ[μD] fun x => R l (x,τ) := by
    obtain ⟨hd, hc, hs, hEq⟩ := hU l τ
    rw [hEq]
    exact combined_supported_smooth_scalarLp hn p hD hDb
      (fun x => R l (x,τ)) hd hc hs
  have hRdtcd (l : ℕ) :
      ContDiff ℝ (∞ : ℕ∞ω)
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (R l)) := by
    change ContDiff ℝ (∞ : ℕ∞ω)
      ((fun z => fderiv ℝ (R l) z (0, 1)) : PParabolic.Space n × ℝ → ℝ)
    exact ((hR l).1.contDiff_fderiv_apply (by simp)).comp
      (contDiff_id.prodMk contDiff_const)
  have hRdtcompact (l : ℕ) :
      HasCompactSupport
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (R l)) := by
    change HasCompactSupport (fderiv ℝ (R l) · (0, 1))
    exact HasCompactSupport.fderiv_apply (𝕜 := ℝ) (f := R l)
      (hR l).2.1 (v := (0, 1))
  have hRdtSupport (l : ℕ) :
      tsupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (R l)) ⊆
        D.carrier ×ˢ (Set.univ : Set ℝ) := by
    change tsupport (fderiv ℝ (R l) · (0, 1)) ⊆
      D.carrier ×ˢ (Set.univ : Set ℝ)
    exact (tsupport_fderiv_apply_subset (𝕜 := ℝ) (f := R l) (0, 1)).trans
      (by
        intro z hz
        exact ⟨((hR l).2.2.1 hz).1, Set.mem_univ _⟩)
  have hVrep (l : ℕ) (τ : ℝ) :
      (V l τ).scalarLp =ᵐ[μD]
        fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (R l) (x,τ) := by
    obtain ⟨hd, hc, hs, hEq⟩ := hV l τ
    rw [hEq]
    have hsection : ∀ x,
        deriv (fun σ => R l (x,σ)) τ =
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (R l) (x,τ) := by
      intro x
      exact (PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_eq_deriv_section
        (by simpa using (hR l).1) x τ).symm
    have hrep := combined_supported_smooth_scalarLp hn p hD hDb
      (fun x => deriv (fun σ => R l (x,σ)) τ) hd hc hs
    filter_upwards [hrep] with x hx
    rw [hsection x] at hx
    exact hx
  have hUcontinuous (l : ℕ) : Continuous (U l) := by
    exact (PParabolic.FunctionSpaces.DirichletSpace.continuous_of_ae_eq_smooth_scalar_slice
      hn p hp2 D (R l) (by simpa using (hR l).1) (hR l).2.1
      (by
        intro z hz
        exact ⟨((hR l).2.2.1 hz).1, Set.mem_univ _⟩) (U l) (hUrep l)).1
  have hVcontinuous (l : ℕ) : Continuous (V l) := by
    exact (PParabolic.FunctionSpaces.DirichletSpace.continuous_of_ae_eq_smooth_scalar_slice
      hn p hp2 D (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (R l))
      (by simpa using hRdtcd l) (hRdtcompact l) (hRdtSupport l)
      (V l) (hVrep l)).1
  have hQcd_k (k : ℕ) :
      ContDiff ℝ (∞ : ℕ∞ω) (fun z : PParabolic.Space n × ℝ => Q k z.1 z.2) := by
    simpa [Q] using hQcd k
  have hAvalueQ (k : ℕ) (τ : ℝ) :
      (A k τ).scalarLp =ᵐ[μD] fun x => Q k x τ := by
    simpa [Q] using hAvalue k τ
  have hAerrorEventually : ∀ᶠ k : ℕ in atTop,
      ∀ τ, ‖A k τ - (f τ - g τ)‖ +
        ‖deriv (A k) τ - deriv (fun σ : ℝ => f σ - g σ) τ‖ <
          η / (4 * ((measureUnivNNReal ν : ℝ) ^ p.q.toReal⁻¹ +
            ‖j‖ * (measureUnivNNReal ν : ℝ) ^ p.dual.q.toReal⁻¹ + 1)) := by
    obtain ⟨k₀, hk₀⟩ := hAerror
      (η / (4 * ((measureUnivNNReal ν : ℝ) ^ p.q.toReal⁻¹ +
        ‖j‖ * (measureUnivNNReal ν : ℝ) ^ p.dual.q.toReal⁻¹ + 1))) (by positivity)
    filter_upwards [eventually_atTop.2 ⟨k₀, hk₀⟩] with k hk
    exact hk
  have hRsmallEventually : ∀ᶠ k : ℕ in atTop, (r k).val < δ₀ :=
    hr.eventually (isOpen_Iio.mem_nhds hδ₀)
  obtain ⟨k, ⟨hkA, hkr⟩⟩ := hAerrorEventually.and hRsmallEventually |>.exists
  let e : ℝ := η / (4 * ((measureUnivNNReal ν : ℝ) ^ p.q.toReal⁻¹ +
    ‖j‖ * (measureUnivNNReal ν : ℝ) ^ p.dual.q.toReal⁻¹ + 1))
  have he : 0 < e := by
    dsimp [e]
    positivity
  have hUVevent : ∀ᶠ l : ℕ in atTop, ∀ τ,
      ‖U l τ - g τ‖ + ‖V l τ - deriv g τ‖ ≤ e :=
    hUVerror e he
  obtain ⟨l, hlUV⟩ := hUVevent.exists
  let Z : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1 := fun τ => A k τ + U l τ
  let h : ℝ → StrongDual ℝ
      (PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1) :=
    fun τ => j (deriv (A k) τ + V l τ)
  let q : PParabolic.Space n × ℝ → ℝ := fun z => Q k z.1 z.2 + R l z
  have hAcontinuous : Continuous (A k) := (hAcd k).continuous
  have hZcontinuous : Continuous Z := by
    exact hAcontinuous.add (hUcontinuous l)
  have hZrep : ∀ τ, (Z τ).scalarLp =ᵐ[μD] fun x => q (x,τ) := by
    intro τ
    have hsum : (A k τ + U l τ).scalarLp =
        (A k τ).scalarLp + (U l τ).scalarLp := by
      exact PParabolic.FunctionSpaces.DirichletSpace.scalarLp_add _ _
    rw [show Z τ = A k τ + U l τ by rfl, hsum]
    filter_upwards [hAvalueQ k τ, hUrep l τ,
      Lp.coeFn_add (A k τ).scalarLp (U l τ).scalarLp] with x hAx hUx hadd
    rw [hadd]
    change ((A k τ).scalarLp : PParabolic.Space n → ℝ) x +
      ((U l τ).scalarLp : PParabolic.Space n → ℝ) x = q (x,τ)
    rw [hAx, hUx]
  have hAden := PParabolic.FunctionSpaces.DirichletSpace.exists_smooth_slice_dual_derivative
    hn p hp2 D (fun z => Q k z.1 z.2) (hQcd_k k) (hQcompact' k)
    (A k) ((hAcd k).differentiable (by simp)) (by
      intro τ
      exact hAvalueQ k τ)
  have hAden' (τ : ℝ) (v :
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1) :
      j (deriv (A k) τ) v =
        ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (fun z => Q k z.1 z.2) (x,τ) * ((v.scalarLp : PParabolic.Space n → ℝ) x) ∂μD := by
    exact hAden τ v
  have hRintegrable (τ : ℝ) (v :
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1) :
      Integrable (fun x =>
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (R l) (x,τ) *
          ((v.scalarLp : PParabolic.Space n → ℝ) x)) μD := by
    have : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    exact (combined_timeDerivative_slice_memLp p D.carrier (R l)
      (by simpa using (hR l).1) (hR l).2.1 τ).integrable_mul (Lp.memLp v.scalarLp)
  have hQintegrable (τ : ℝ) (v :
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1) :
      Integrable (fun x =>
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (fun z => Q k z.1 z.2) (x,τ) * ((v.scalarLp : PParabolic.Space n → ℝ) x)) μD := by
    have : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    exact (combined_timeDerivative_slice_memLp p D.carrier
      (fun z => Q k z.1 z.2) (hQcd_k k) (hQcompact' k) τ).integrable_mul
        (Lp.memLp v.scalarLp)
  have htimeAdd (x : PParabolic.Space n) (τ : ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,τ) =
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            (fun z => Q k z.1 z.2) (x,τ) +
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (R l) (x,τ) := by
    change fderiv ℝ (fun z => Q k z.1 z.2 + R l z) (x,τ) (0,1) = _
    rw [show (fun z => Q k z.1 z.2 + R l z) =
        (fun z => Q k z.1 z.2) + R l from by funext z; rfl]
    rw [fderiv_add ((hQcd_k k).differentiable (by simp) (x,τ))
      ((hR l).1.differentiable (by simp) (x,τ))]
    rfl
  have hDen : ∀ τ v, h τ v =
      ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,τ) *
        ((v.scalarLp : PParabolic.Space n → ℝ) x) ∂μD := by
    intro τ v
    have hVden : j (V l τ) v =
        ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (R l) (x,τ) *
          ((v.scalarLp : PParabolic.Space n → ℝ) x) ∂μD := by
      obtain ⟨hd, hc, hs, hEq⟩ := hV l τ
      rw [hEq]
      have hφsmooth : ContDiff ℝ (⊤ : ℕ∞)
          (fun x : PParabolic.Space n => deriv (fun σ => R l (x,σ)) τ) := by
        simpa using hd
      have hVapply := combined_supported_smooth_j_apply hn p hD
        hDb henergy
        (fun x => deriv (fun σ => R l (x,σ)) τ) hφsmooth hc hs v
      rw [hVapply]
      apply integral_congr_ae
      filter_upwards with x
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_eq_deriv_section
        (by simpa using (hR l).1) x τ]
    change j (deriv (A k) τ + V l τ) v = _
    rw [map_add]
    change j (deriv (A k) τ) v + j (V l τ) v = _
    rw [hAden' τ v, hVden]
    rw [← integral_add (hQintegrable τ v) (hRintegrable τ v)]
    apply integral_congr_ae
    filter_upwards with x
    rw [htimeAdd]
    ring
  have hHcontinuous : Continuous h := by
    exact j.continuous.comp ((hAcd k).continuous_deriv (by simp) |>.add (hVcontinuous l))
  have hRnonneg' : ∀ z, 0 ≤ R l z := (hR l).2.2.2
  have hqcont : ContDiff ℝ (∞ : ℕ∞ω) q := by
    change ContDiff ℝ (∞ : ℕ∞ω) (fun z => Q k z.1 z.2 + R l z)
    exact (hQcd_k k).add (hR l).1
  have hqcompact : HasCompactSupport q :=
    (hQcompact' k).add (hR l).2.1
  have hqsupport : tsupport q ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) := by
    have hRsupportUniv : tsupport (R l) ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) := by
      intro z hz
      exact ⟨((hR l).2.2.1 hz).1, Set.mem_univ _⟩
    calc
      tsupport q ⊆ tsupport (fun z => Q k z.1 z.2) ∪ tsupport (R l) :=
        tsupport_add _ _
      _ ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) :=
        union_subset (hQsupportD k) hRsupportUniv
  have hqnonneg : ∀ z, 0 ≤ q z := by
    intro z
    exact add_nonneg (hQnonneg k z.1 z.2) (hRnonneg' z)
  have hqfloor : ∀ z ∈ K,
      (8 : ℝ) ^ (-(n : ℤ)) / 2 ≤ q z := by
    intro z hzK
    have hzK' : z ∈ ⋃ i : Fin m, Set.Icc (lo i) (hi i) ×ˢ Set.Icc (s i) (t i) := by
      rwa [← hK]
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzK'
    rcases mem_prod.mp hi with ⟨hx, ht⟩
    have hmassAt := hmass (r k).val (r k).property hkr i z.1 z.2 hx ht
    have hQAt := hQproduct (r k) i z.1 z.2
    have hQlo : (8 : ℝ) ^ (-(n : ℤ)) / 2 ≤ Q k z.1 z.2 := by
      dsimp [Q] at hQAt ⊢
      exact hmassAt.trans hQAt
    dsimp [q]
    exact hQlo.trans (le_add_of_nonneg_right (hRnonneg' z))
  have hZerr (τ : ℝ) : ‖Z τ - f τ‖ ≤ 2 * e := by
    have hAerr := hkA τ
    have hUerr := hlUV τ
    have hAerr' : ‖A k τ - (f τ - g τ)‖ < e :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans_lt hAerr
    have hUerr' : ‖U l τ - g τ‖ ≤ e :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans hUerr
    have hdecomp : Z τ - f τ =
        (A k τ - (f τ - g τ)) + (U l τ - g τ) := by
      dsimp [Z]
      abel
    rw [hdecomp]
    calc
      ‖(A k τ - (f τ - g τ)) + (U l τ - g τ)‖ ≤
          ‖A k τ - (f τ - g τ)‖ + ‖U l τ - g τ‖ := norm_add_le _ _
      _ ≤ e + e := add_le_add hAerr'.le hUerr'
      _ = 2 * e := by ring
  have hderivSub (τ : ℝ) :
      deriv (fun σ : ℝ => f σ - g σ) τ = deriv f τ - deriv g τ := by
    exact deriv_sub ((hf.differentiable (by simp)) τ)
      ((hgsmooth.differentiable (by simp)) τ)
  have hderivErr (τ : ℝ) :
      ‖deriv (A k) τ + V l τ - deriv f τ‖ ≤ 2 * e := by
    have hAerr := hkA τ
    have hUV := hlUV τ
    have hAerr' : ‖deriv (A k) τ - deriv (fun σ : ℝ => f σ - g σ) τ‖ < e :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans_lt hAerr
    have hVerr' : ‖V l τ - deriv g τ‖ ≤ e :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans hUV
    have hdecomp : deriv (A k) τ + V l τ - deriv f τ =
        (deriv (A k) τ - deriv (fun σ : ℝ => f σ - g σ) τ) +
          (V l τ - deriv g τ) := by
      rw [hderivSub]
      abel
    rw [hdecomp]
    calc
      ‖(deriv (A k) τ - deriv (fun σ : ℝ => f σ - g σ) τ) +
          (V l τ - deriv g τ)‖ ≤
        ‖deriv (A k) τ - deriv (fun σ : ℝ => f σ - g σ) τ‖ +
          ‖V l τ - deriv g τ‖ := norm_add_le _ _
      _ ≤ e + e := add_le_add hAerr'.le hVerr'
      _ = 2 * e := by ring
  have hHerr (τ : ℝ) : ‖h τ - j (deriv f τ)‖ ≤ 2 * e * ‖j‖ := by
    have hdecomp : h τ - j (deriv f τ) =
        j (deriv (A k) τ + V l τ - deriv f τ) := by
      dsimp [h]
      rw [map_sub]
    rw [hdecomp]
    calc
      _ ≤ ‖j‖ * (2 * e) := (j.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hderivErr τ) (norm_nonneg j))
      _ = 2 * e * ‖j‖ := by ring
  have hFmem : MemLp
      (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => f τ.val)
      p.q ν :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
      hf.continuous p.q
  have hJfmem : MemLp
      (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => j (deriv f τ.val))
      p.dual.q ν :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
      (j.continuous.comp (hf.continuous_deriv (by simp))) p.dual.q
  have hZnorm := combined_norm_sub_le ν
    (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => Z τ.val)
    (fun τ => f τ.val)
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
      hZcontinuous p.q) hFmem (2 * e) (by positivity)
    (fun τ => hZerr τ.val)
  have hHnorm := combined_norm_sub_le ν
    (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => h τ.val)
    (fun τ => j (deriv f τ.val))
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
      hHcontinuous p.dual.q) hJfmem (2 * e * ‖j‖) (by positivity)
    (fun τ => hHerr τ.val)
  have hfactor1 : 0 ≤ (measureUnivNNReal ν : ℝ) ^ p.q.toReal⁻¹ := by positivity
  have hfactor2 : 0 ≤ (measureUnivNNReal ν : ℝ) ^ p.dual.q.toReal⁻¹ := by positivity
  have hdenom : 0 < 4 * ((measureUnivNNReal ν : ℝ) ^ p.q.toReal⁻¹ +
      ‖j‖ * (measureUnivNNReal ν : ℝ) ^ p.dual.q.toReal⁻¹ + 1) := by positivity
  have heq : e * (4 * ((measureUnivNNReal ν : ℝ) ^ p.q.toReal⁻¹ +
      ‖j‖ * (measureUnivNNReal ν : ℝ) ^ p.dual.q.toReal⁻¹ + 1)) = η := by
    dsimp [e]
    field_simp
  have hbudget :
      2 * e * (measureUnivNNReal ν : ℝ) ^ p.q.toReal⁻¹ +
        2 * e * ‖j‖ * (measureUnivNNReal ν : ℝ) ^ p.dual.q.toReal⁻¹ < η := by
    nlinarith [heq, hfactor1, hfactor2, norm_nonneg j, hη]
  have hfinal :
      ‖(PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
          hZcontinuous p.q).toLp
          (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => Z τ.val) -
        (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
          hf.continuous p.q).toLp
          (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => f τ.val)‖ +
      ‖(PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
          hHcontinuous p.dual.q).toLp
          (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => h τ.val) -
        (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
          (j.continuous.comp (hf.continuous_deriv (by simp))) p.dual.q).toLp
          (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
            j (deriv f τ.val))‖ < η := by
    have hZnorm' : ‖(PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
        hZcontinuous p.q).toLp
        (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => Z τ.val) -
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
        hf.continuous p.q).toLp
        (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => f τ.val)‖ ≤
        2 * e * (measureUnivNNReal ν : ℝ) ^ p.q.toReal⁻¹ := by
      calc
        _ ≤ (measureUnivNNReal ν : ℝ) ^ p.q.toReal⁻¹ * (2 * e) := hZnorm
        _ = 2 * e * (measureUnivNNReal ν : ℝ) ^ p.q.toReal⁻¹ := by ring
    have hHnorm' : ‖(PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
        hHcontinuous p.dual.q).toLp
        (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => h τ.val) -
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
        (j.continuous.comp (hf.continuous_deriv (by simp))) p.dual.q).toLp
        (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => j (deriv f τ.val))‖ ≤
        2 * e * ‖j‖ * (measureUnivNNReal ν : ℝ) ^ p.dual.q.toReal⁻¹ := by
      calc
        _ ≤ (measureUnivNNReal ν : ℝ) ^ p.dual.q.toReal⁻¹ * (2 * e * ‖j‖) := hHnorm
        _ = 2 * e * ‖j‖ * (measureUnivNNReal ν : ℝ) ^ p.dual.q.toReal⁻¹ := by ring
    exact (add_le_add hZnorm' hHnorm').trans_lt hbudget
  refine ⟨k, l, hkr, ?_⟩
  refine ⟨hqcont, hqcompact, hqsupport,
    hqnonneg, hqfloor, hZcontinuous, hHcontinuous, hZrep, hDen,
    ?_, ?_, hfinal⟩
  · exact PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
      hZcontinuous p.q
  · exact PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
      hHcontinuous p.dual.q

end PParabolic.GeneralReference

end
