/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Source
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.NonnegativeDensity
public import PParabolic.Analysis.SmoothCompactApproximation
public import PParabolic.Regularity.Analysis.SmoothApproximation.MixedZeroTraceFlag
public import PParabolic.Analysis.SmoothApproximation.BoundedSpaceTimeL1
namespace Wiener
end Wiener

public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener

theorem _root_.PParabolic.Regularity.Internal.exists_bounded_smooth_mixed_zeroTrace_approximation
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b T : ℝ) (hbt : b < T)
    (f : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (h : PParabolic.Space n × ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : MemLp f p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hg : MemLp g p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hh : Integrable h (volume.restrict (D ×ˢ Ioo b T)))
    (hfM : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), |f z| ≤ M)
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => f (x,t)) =ᵐ[volume.restrict D] u.toFun ∧
      (fun x => g (x,t)) =ᵐ[volume.restrict D] fun x => PParabolic.HilbertVec.ofVec (u.grad x))
    (htsupport : ∃ a c : ℝ, b < a ∧ a < c ∧ c < T ∧
      ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), z.2 ∉ Icc a c → f z = 0)
    (htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ z, f z * fderiv ℝ φ z (0, 1) ∂volume.restrict (D ×ˢ Ioo b T)) =
        -(∫ z, h z * φ z ∂volume.restrict (D ×ˢ Ioo b T))) :
    ∃ (a c : ℝ) (v : ℕ → PParabolic.Space n × ℝ → ℝ), b < a ∧ a < c ∧ c < T ∧
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (v k) ∧ HasCompactSupport (v k) ∧
        tsupport (v k) ⊆ D ×ˢ Icc a c ∧ ∀ z, |v k z| ≤ M) ∧
      Tendsto (fun k => eLpNorm (fun z => v k z - f z) p.q
        (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun k => eLpNorm
        (fun z => fderiv ℝ (v k) z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) - g z i) p.q
        (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0)) ∧
      Tendsto (fun k => eLpNorm (fun z => fderiv ℝ (v k) z (0, 1) - h z) 1
        (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) ∧
      ((∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), 0 ≤ f z) → ∀ k z, 0 ≤ v k z) := by
  classical
  have hf1source : Integrable f (volume.restrict (D ×ˢ Ioo b T)) :=
    memLp_one_iff_integrable.mp (PParabolic.Analysis.Internal.memLp_one_bounded_spacetime_of_memLp p hDb b T hf)
  by_cases hf0 : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), 0 ≤ f z
  · obtain ⟨a,c,v,hba,hac,hcT,hv,hvf,hvg,hvh,hpos⟩ :=
      PParabolic.Regularity.Internal.exists_bounded_smooth_mixed_zeroTrace_approximation_flag p hD b T hbt
        f g h M hM hf hf1source hg hh hfM hslices htsupport htime true (fun _ => hf0)
    exact ⟨a,c,v,hba,hac,hcT,hv,hvf,hvg,hvh,fun _ => hpos rfl⟩
  · obtain ⟨a,c,v,hba,hac,hcT,hv,hvf,hvg,hvh,_hpos⟩ :=
      PParabolic.Regularity.Internal.exists_bounded_smooth_mixed_zeroTrace_approximation_flag p hD b T hbt
        f g h M hM hf hf1source hg hh hfM hslices htsupport htime false (by intro he; cases he)
    exact ⟨a,c,v,hba,hac,hcT,hv,hvf,hvg,hvh,fun hfalse => (hf0 hfalse).elim⟩

end Wiener
