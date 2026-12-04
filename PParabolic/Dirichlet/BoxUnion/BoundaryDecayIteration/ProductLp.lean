/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.LocalCylinder
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal
open Classical

/-- The locally Bochner-Sobolev value has a product-space Lp representative. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_local_bochner_productLp {n : ℕ} (p : PParabolic.Exponent)
    {Q : Set (PParabolic.Space n × ℝ)} (v : PParabolic.Space n × ℝ → ℝ)
    (hv : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q v)
    (x : PParabolic.Space n) {R a b : ℝ} (_hR : 0 < R) (hab : a < b)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder (Metric.ball x R) a b)))
    (hinside : closure (PParabolic.spaceTimeCylinder (Metric.ball x R) a b) ⊆ Q) :
    MemLp v p.q (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball x R) a b)) := by
  let B := Metric.ball x R
  let I := Ioo a b
  let μ : Measure (PParabolic.Space n) := volume.restrict B
  let ν : Measure ℝ := volume.restrict I
  have hB : IsOpen B := Metric.isOpen_ball
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  obtain ⟨f, hf, hsection⟩ := hv.2 B hB a b hab hcompact hinside
  let proj : PParabolic.Sobolev p hB →L[ℝ] Lp ℝ p.q μ :=
    (WithLp.fstL p.q ℝ _ _).comp (PParabolic.FunctionSpaces.Internal.sobolevGraph p hB).subtypeL
  let profile : ℝ → Lp ℝ p.q μ := fun t => proj (f t)
  have hp : MemLp profile p.q ν := proj.comp_memLp' hf
  obtain ⟨E, hE, _⟩ := PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
    (μ := μ) (ν := ν) (E := ℝ) p
  let g : Lp ℝ p.q (μ.prod ν) := E.symm (hp.toLp profile)
  have hEeq : E g = hp.toLp profile := E.apply_symm_apply _
  have hsec : ∀ᵐ t ∂ν, (fun y => g (y,t)) =ᵐ[μ] fun y => v (y,t) := by
    filter_upwards [hE g, hp.coeFn_toLp, hsection] with t hg hp' hv'
    rw [hEeq, hp'] at hg
    filter_upwards [hg, hv'] with y h1 h2
    exact h1.symm.trans h2
  have hprod : μ.prod ν = volume.restrict (PParabolic.spaceTimeCylinder B a b) := by
    simp only [μ, ν, B, I, PParabolic.spaceTimeCylinder, Measure.prod_restrict, Measure.volume_eq_prod]
  have hvmeas : AEStronglyMeasurable v (μ.prod ν) := by
    rw [hprod]
    exact hv.1.mono_measure (Measure.restrict_mono (subset_closure.trans hinside) le_rfl)
  have hvg : ∀ᵐ z ∂(μ.prod ν), g z = v z := by
    let rep := hvmeas.mk v
    have hrep : ∀ᵐ t ∂ν, ∀ᵐ y ∂μ, rep (y,t) = v (y,t) :=
      Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hvmeas.ae_eq_mk.symm)
    have heq : ∀ᵐ t ∂ν, ∀ᵐ y ∂μ, g (y,t) = rep (y,t) := by
      filter_upwards [hsec,hrep] with t hg hr
      filter_upwards [hg,hr] with y hy hy'
      exact hy.trans hy'.symm
    have hm : MeasurableSet {z : PParabolic.Space n × ℝ | g z = rep z} :=
      (Lp.stronglyMeasurable g).measurableSet_eq_fun hvmeas.stronglyMeasurable_mk
    have ha : (fun z => (g : PParabolic.Space n × ℝ → ℝ) z) =ᵐ[μ.prod ν] rep :=
      (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr heq)
    exact Filter.EventuallyEq.trans ha hvmeas.ae_eq_mk.symm
  have : MemLp v p.q (μ.prod ν) := (memLp_congr_ae hvg).mp (Lp.memLp g)
  simpa only [hprod, B] using this
end Wiener.Resolutivity.Dirichlet
