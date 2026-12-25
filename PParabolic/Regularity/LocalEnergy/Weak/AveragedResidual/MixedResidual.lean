/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Analysis.SmoothApproximation.MixedZeroTrace
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.FunctionSpaces.Sobolev.LpCoordinates
import PParabolic.Analysis.UniformBoundInterpolation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! Extension of the averaged residual inequality to nonnegative bounded zero-trace tests.
The residual is in derivative form, so its temporal coefficient only needs
the original Lp exponent. The exact cap upgrades value convergence to the
conjugate exponent before the residual is passed to the limit. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak.Testing

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Testing.tendsto_eLpNorm_capped_sub_dual
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (p : PParabolic.Exponent) {f : α → ℝ} {fs : ℕ → α → ℝ} {M : ℝ}
    (hf : MemLp f p.q μ) (hfs : ∀ j, MemLp (fs j) p.q μ)
    (hfM : ∀ᵐ x ∂μ, |f x| ≤ M)
    (hfsM : ∀ j, ∀ᵐ x ∂μ, |fs j x| ≤ M)
    (hconv : Tendsto (fun j => eLpNorm (fun x => fs j x-f x) p.q μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun x => fs j x-f x) p.dual.q μ) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun j => ∫ x, ‖fs j x-f x‖ ∂μ) atTop (𝓝 0) := by
    have ht := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_mul_fixed_eventually p
      (a := fun _ : α => (1 : ℝ)) (f := fun _ : α => (0 : ℝ))
      (fs := fun j x => ‖fs j x-f x‖) (memLp_const 1) MemLp.zero
      (Eventually.of_forall fun j => ((hfs j).sub hf).norm)
      (by
        apply hconv.congr
        intro j
        simp only [sub_zero]
        exact (eLpNorm_norm (fun x => fs j x - f x)
          ((hfs j).sub hf).aestronglyMeasurable).symm)
    simpa only [one_mul, mul_zero, integral_zero] using ht
  apply PParabolic.Analysis.Internal.tendsto_eLpNorm_zero_of_uniform_bound p.dual.one_lt.le
    (fun j => ((hfs j).sub hf).integrable p.q_one_lt.le) (K := 2*M) _ hnorm
  intro j
  filter_upwards [hfsM j, hfM] with x hx hy
  exact (norm_sub_le _ _).trans (by
    simpa only [Real.norm_eq_abs, two_mul] using add_le_add hx hy)

/-- The smooth-test residual extends to a bounded nonnegative zero-trace mixed test by
using one nonnegative smooth approximating sequence with the same cap. -/
private theorem mixedZeroTrace_test_residual_nonpos
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (b T : ℝ) (hbt : b < T)
    (Q : PParabolic.Space n × ℝ → ℝ) (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hQ : MemLp Q p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hF : MemLp F p.dual.q (volume.restrict (D ×ˢ Ioo b T)))
    (hres : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo b T),
      (∀ z, 0 ≤ φ.val z) →
      (∫ z, Q z*φ.val z + inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
        ∂volume.restrict (D ×ˢ Ioo b T)) ≤ 0)
    (f : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (h : PParabolic.Space n × ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : MemLp f p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hg : MemLp g p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hh : Integrable h (volume.restrict (D ×ˢ Ioo b T)))
    (hfM : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), |f z| ≤ M)
    (hf0 : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), 0 ≤ f z)
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => f (x,t)) =ᵐ[volume.restrict D] u.toFun ∧
      (fun x => g (x,t)) =ᵐ[volume.restrict D] fun x => PParabolic.HilbertVec.ofVec (u.grad x))
    (htsupport : ∃ a c : ℝ, b < a ∧ a < c ∧ c < T ∧
      ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), z.2 ∉ Icc a c → f z = 0)
    (htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ z, f z * fderiv ℝ φ z (0, 1) ∂volume.restrict (D ×ˢ Ioo b T)) =
        -(∫ z, h z * φ z ∂volume.restrict (D ×ˢ Ioo b T))) :
    Integrable (fun z => Q z*f z) (volume.restrict (D ×ˢ Ioo b T)) ∧
    Integrable (fun z => inner ℝ (F z) (g z)) (volume.restrict (D ×ˢ Ioo b T)) ∧
    (∫ z, Q z*f z+inner ℝ (F z) (g z) ∂volume.restrict (D ×ˢ Ioo b T)) ≤ 0 := by
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict (D ×ˢ Ioo b T)
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure μ := by
    change IsFiniteMeasure (volume.restrict (D ×ˢ Ioo b T))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    infer_instance
  obtain ⟨a,c,v,hba,hac,hcT,hv,hvf,hvg,_hvh,hvpos⟩ :=
    PParabolic.Regularity.Internal.exists_bounded_smooth_mixed_zeroTrace_approximation p hD hDb b T hbt
      f g h M hM hf hg hh hfM hslices htsupport htime
  have hvs (j : ℕ) : tsupport (v j) ⊆ D ×ˢ Ioo b T := by
    intro z hz
    have ht := (hv j).2.2.1 hz
    exact ⟨ht.1, hba.trans_le ht.2.1, ht.2.2.trans_lt hcT⟩
  have hvp (j : ℕ) : MemLp (v j) p.q μ :=
    ((hv j).1.continuous.memLp_of_hasCompactSupport (hv j).2.1).restrict _
  have hvd (j : ℕ) : MemLp (v j) p.dual.q μ :=
    ((hv j).1.continuous.memLp_of_hasCompactSupport (hv j).2.1).restrict _
  have hfd : MemLp f p.dual.q μ := MemLp.of_bound hf.aestronglyMeasurable M
    (hfM.mono fun _ hz => by simpa only [Real.norm_eq_abs] using hz)
  have hvgrad (j : ℕ) : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j)) p.q μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient (hv j).1 (hv j).2.1 p.q μ
  have hgrad : Tendsto (fun j => eLpNorm
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) z-g z) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p (fun j => ((hvgrad j).sub hg).aestronglyMeasurable)
    intro i
    change Tendsto (fun j => eLpNorm
      (fun z => fderiv ℝ (v j) z (PParabolic.FunctionSpaces.Internal.basisVec i,0)-g z i) p.q μ) atTop (𝓝 0)
    exact hvg i
  have hval := PParabolic.Regularity.Internal.LocalEnergy.Weak.Testing.tendsto_eLpNorm_capped_sub_dual p hf hvp hfM
    (fun j => Eventually.of_forall (hv j).2.2.2) hvf
  have hqt := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_mul_fixed_eventually p.dual
    (by simpa only [PParabolic.Exponent.dual_dual] using hQ) hfd
    (Eventually.of_forall hvd) hval
  have hft := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_dual_inner_of_eLpNorm p hF hg
    (Eventually.of_forall fun j => ⟨hF,hvgrad j⟩)
    (by
      have he : (fun z => F z-F z) = (0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) :=
        funext fun _ => sub_self _
      simp only [he, eLpNorm_zero]
      exact tendsto_const_nhds) hgrad
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hqi := hQ.integrable_mul hfd
  have hfi := PParabolic.Analysis.Internal.integrable_dual_inner p hF hg
  have hlimit : Tendsto (fun j => ∫ z, Q z*v j z+
      inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) z) ∂μ) atTop
      (𝓝 (∫ z, Q z*f z+inner ℝ (F z) (g z) ∂μ)) := by
    have hs (j : ℕ) : (∫ z, Q z*v j z+
        inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) z) ∂μ) =
        (∫ z, Q z*v j z ∂μ) +
        (∫ z, inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) z) ∂μ) :=
      integral_add (hQ.integrable_mul (hvd j)) (PParabolic.Analysis.Internal.integrable_dual_inner p hF (hvgrad j))
    have hs0 : (∫ z, Q z*f z+inner ℝ (F z) (g z) ∂μ) =
        (∫ z, Q z*f z ∂μ)+(∫ z, inner ℝ (F z) (g z) ∂μ) := integral_add hqi hfi
    change Tendsto (fun j => ∫ z, Q z*v j z+
      inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) z) ∂μ) atTop _
    simp_rw [hs, hs0]
    exact hqt.add hft
  refine ⟨hqi,hfi,le_of_tendsto hlimit ?_⟩
  exact Eventually.of_forall fun j => hres ⟨v j,(hv j).1,(hv j).2.1,hvs j⟩ (hvpos hf0 j)

end Wiener.LocalEnergy.Weak.Testing
