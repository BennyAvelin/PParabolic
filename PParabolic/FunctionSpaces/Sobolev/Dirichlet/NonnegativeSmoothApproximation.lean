/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity

import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.NonnegativeDensity

/-! Nonnegative supported-smooth approximation in the Dirichlet gradient norm. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PParabolic.FunctionSpaces.DirichletSpace

private theorem zero_ofSupportedSmooth
    {n : ℕ} {hn : 2 ≤ n} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (0 : PParabolic.Space n → ℝ))
    (hc : HasCompactSupport (0 : PParabolic.Space n → ℝ))
    (hs : tsupport (0 : PParabolic.Space n → ℝ) ⊆ D) :
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := ho) (hb := hb) (0 : PParabolic.Space n → ℝ)
      hφ hc hs = 0 := by
  apply PParabolic.FunctionSpaces.DirichletSpace.gradientLp_injective
  rw [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_ofSupportedSmooth]
  apply Lp.ext
  filter_upwards [
    (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient
      (D := D) p hφ hc).coeFn_toLp,
    Lp.coeFn_zero (PParabolic.HilbertVec n) p.q
      (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
  rw [hx, PParabolic.FunctionSpaces.DirichletSpace.gradientLp_zero, hz]
  have hzeroGrad : PParabolic.FunctionSpaces.smoothSpatialGradient
      (0 : PParabolic.Space n → ℝ) x = 0 := by
    apply PiLp.ext
    intro i
    simp [PParabolic.FunctionSpaces.smoothSpatialGradient,
      PParabolic.HilbertVec.ofVec, fderiv_zero]
  rw [hzeroGrad]
  simp

/-- Approximate one nonnegative element of the fixed gradient-norm Dirichlet
space by an actual nonnegative compactly supported smooth function, with any
prescribed positive error. If the state is zero, the selected function is
exactly zero. -/
theorem exists_nonneg_supportedSmooth_norm_sub_lt
    {n : ℕ} {hn : 2 ≤ n} (p : PParabolic.Exponent) (_hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (u : PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
    (hu : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ (u.scalarLp : PParabolic.Space n → ℝ) x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D.carrier),
      (∀ x, 0 ≤ φ x) ∧
      ‖PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
          φ hφ hc hs - u‖ < ε ∧
      (u = 0 → φ = 0) := by
  classical
  by_cases hu0 : u = 0
  · subst u
    let hφ : ContDiff ℝ (⊤ : ℕ∞) (0 : PParabolic.Space n → ℝ) := contDiff_const
    let hc : HasCompactSupport (0 : PParabolic.Space n → ℝ) := by
      change IsCompact (tsupport (0 : PParabolic.Space n → ℝ))
      simp
    let hs : tsupport (0 : PParabolic.Space n → ℝ) ⊆ D.carrier := by
      simp
    refine ⟨0, hφ, hc, hs, ?_, ?_, ?_⟩
    · intro x
      exact le_rfl
    · rw [zero_ofSupportedSmooth p hφ hc hs]
      simp [hε]
    · intro _
      rfl
  · obtain ⟨w, hwval, hwgrad⟩ := u.toClass.property
    have hwpos : ∀ᵐ x ∂volume.restrict D.carrier, 0 ≤ w.toFun x := by
      filter_upwards [hu, hwval] with x hx hval
      change 0 ≤ (u.scalarLp : PParabolic.Space n → ℝ) x at hx
      change (u.scalarLp : PParabolic.Space n → ℝ) x = w.toFun x at hval
      rw [hval] at hx
      exact hx
    obtain ⟨ψ, hψ, hgrad⟩ :=
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_nonneg_supportedSmooth_physical_approximation
        p D.geometry.1 w hwpos
    let g : ℕ → PParabolic.FunctionSpaces.GradientLp p D.carrier := fun k =>
      (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient
        (D := D.carrier) p (hψ k).1 (hψ k).2.1).toLp
        (PParabolic.FunctionSpaces.smoothSpatialGradient (ψ k))
    let q : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1 :=
      fun k => PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
        (ψ k) (hψ k).1 (hψ k).2.1 (hψ k).2.2.1
    have htarget : (u.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        volume.restrict D.carrier]
        fun x => PParabolic.HilbertVec.ofVec (w.grad x) := by
      change (u.toClass.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        volume.restrict D.carrier] _
      exact hwgrad
    have hgrad' : Tendsto
        (fun k => eLpNorm (fun x => g k x - u.gradientLp x) p.q
          (volume.restrict D.carrier)) atTop (𝓝 0) := by
      apply hgrad.2.congr
      intro k
      apply eLpNorm_congr_ae
      filter_upwards [
        (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient
          (D := D.carrier) p (hψ k).1 (hψ k).2.1).coeFn_toLp,
        htarget] with x hgx hux
      rw [hgx, hux]
    have hg : Tendsto g atTop (𝓝 u.gradientLp) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm' g u.gradientLp).2 hgrad'
    let G := PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry
      (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
    have hq : Tendsto q atTop (𝓝 u) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have hnorm := (tendsto_iff_norm_sub_tendsto_zero.mp hg)
      convert hnorm using 1
      funext k
      change ‖q k - u‖ = ‖G (q k) - G u‖
      rw [← G.map_sub, G.norm_map]
    have hclose : ∀ᶠ k in atTop, ‖q k - u‖ < ε := by
      filter_upwards [(Metric.tendsto_nhds.mp hq) ε hε] with k hk
      simpa only [dist_eq_norm] using hk
    obtain ⟨k, hk⟩ := hclose.exists
    refine ⟨ψ k, (hψ k).1, (hψ k).2.1, (hψ k).2.2.1,
      (hψ k).2.2.2, hk, ?_⟩
    intro huEq
    exact (hu0 huEq).elim

/-- For one finite family of nonnegative Dirichlet states, construct actual
nonnegative, compactly supported smooth nodal approximants in the exact
gradient norm. Zero endpoint nodes are selected as the zero function, and every
nodal error is bounded by `h^2`. -/
theorem exists_nonneg_supportedSmooth_nodal_approximation
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (_hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (m : ℕ)
    (u : Fin (m + 1) →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
    (hu : ∀ i, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ ((u i).scalarLp : PParabolic.Space n → ℝ) x)
    (hleft : u 0 = 0) (hright : u (Fin.last m) = 0)
    (h : ℝ) (hh : 0 < h) :
    ∃ (φ : Fin (m + 1) → PParabolic.Space n → ℝ)
      (hφ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i))
      (hc : ∀ i, HasCompactSupport (φ i))
      (hs : ∀ i, tsupport (φ i) ⊆ D.carrier),
      (∀ i x, 0 ≤ φ i x) ∧
      (∀ i, ‖PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
          (φ i) (hφ i) (hc i) (hs i) - u i‖ ≤ h ^ 2) ∧
      φ 0 = 0 ∧ φ (Fin.last m) = 0 := by
  classical
  have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
  have hchoices : ∀ i : Fin (m + 1),
      ∃ (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
        (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D.carrier),
        (∀ x, 0 ≤ φ x) ∧
        ‖PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
            (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
            φ hφ hc hs - u i‖ < h ^ 2 ∧
        (u i = 0 → φ = 0) := by
    intro i
    exact exists_nonneg_supportedSmooth_norm_sub_lt p _hp D (u i) (hu i)
      (h ^ 2) hh2
  choose φ hφ hc hs hnonneg herr hzero using hchoices
  refine ⟨φ, hφ, hc, hs, ?_, ?_, ?_, ?_⟩
  · intro i x
    exact hnonneg i x
  · intro i
    exact (herr i).le
  · rw [hzero 0 hleft]
  · rw [hzero (Fin.last m) hright]


end PParabolic.FunctionSpaces.DirichletSpace
end
