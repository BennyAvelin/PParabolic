/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Analysis.SmoothApproximation.SpatialTripleDensity
public import PParabolic.Equation.Analysis.SmoothApproximation.TimeZeroExtension
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener

theorem _root_.PParabolic.Equation.Internal.exists_raw_capped_spatial_simultaneous_simple_approximation {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (b T : ℝ)
    (f : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (M : ℝ) (hM : 0 ≤ M) (nonneg : Bool)
    (hf : MemLp f p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hg : MemLp g p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hf1 : Integrable f (volume.restrict (D ×ˢ Ioo b T)))
    (hfM : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), |f z| ≤ M)
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => f (x,t)) =ᵐ[volume.restrict D] u.toFun ∧
      (fun x => g (x,t)) =ᵐ[volume.restrict D] fun x => PParabolic.HilbertVec.ofVec (u.grad x))
    (hf0 : nonneg = true → ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), 0 ≤ f z) :
    ∃ Z : PParabolic.FunctionSpaces.Evolution.Time b T →
      (Lp ℝ p.q (volume.restrict D) × Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)) ×
        Lp ℝ 1 (volume.restrict D),
      MemLp (fun t => (Z t).1) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (fun t => (Z t).2) 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((Z t).1.1 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => f (x,t.val)) ∧
        ((Z t).1.2 : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D] (fun x => g (x,t.val)) ∧
        ((Z t).2 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => f (x,t.val))) ∧
      ∃ s : ℕ → SimpleFunc (PParabolic.FunctionSpaces.Evolution.Time b T)
        ((Lp ℝ p.q (volume.restrict D) × Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)) ×
          Lp ℝ 1 (volume.restrict D)),
        (∀ k t, s k t ∈ PParabolic.Equation.Internal.cappedSpatialSmoothTriples p D M nonneg) ∧
        Tendsto (fun k => eLpNorm (fun t => (s k t).1-(Z t).1) p.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) ∧
        Tendsto (fun k => eLpNorm (fun t => (s k t).2-(Z t).2) 1
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
  let μ := (volume : Measure (PParabolic.Space n)).restrict D
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  obtain ⟨Zp,hZp,hZpsec,_hpairApprox⟩ := PParabolic.Equation.Internal.exists_raw_capped_spatial_simple_approximation
    p hD b T f g M hM nonneg hf hg hfM hslices hf0
  have hraw : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict (D ×ˢ Ioo b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  have hf1' : MemLp (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (z.1,z.2.val)) 1
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr (hraw ▸ memLp_one_iff_integrable.mpr hf1)
  obtain ⟨eF,heF,_heFback⟩ := PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry D b T
    (E := ℝ) 1 ENNReal.one_ne_top
  let F := eF (hf1'.toLp (fun z => f (z.1,z.2.val)))
  have hFsec : ∀ᵐ t ∂ν, (F t : PParabolic.Space n → ℝ) =ᵐ[μ] (fun x => f (x,t.val)) := by
    have h0 := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hf1'.coeFn_toLp)
    filter_upwards [heF (hf1'.toLp _),h0] with t ht hx
    exact ht.trans hx
  let Z := fun t : PParabolic.FunctionSpaces.Evolution.Time b T => (Zp t,F t)
  have hZW : ∀ᵐ t ∂ν, ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      ((Z t).1.1 : PParabolic.Space n → ℝ) =ᵐ[μ] u.toFun ∧
      ((Z t).1.2 : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ] fun x => PParabolic.HilbertVec.ofVec (u.grad x) := by
    filter_upwards [hZpsec,PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hslices] with t ht htu
    obtain ⟨u,hu,hgu⟩ := htu
    exact ⟨u,ht.1.trans hu,ht.2.trans hgu⟩
  have hZeq : ∀ᵐ t ∂ν, ((Z t).2 : PParabolic.Space n → ℝ) =ᵐ[μ] ((Z t).1.1 : PParabolic.Space n → ℝ) := by
    filter_upwards [hFsec,hZpsec] with t ht htp
    exact ht.trans htp.1.symm
  have hZM : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, |(Z t).1.1 x| ≤ M := by
    have h0 := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr (hraw ▸ hfM)
    have h1 := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h0)
    filter_upwards [hZpsec,h1] with t ht hm
    filter_upwards [ht.1,hm] with x hx hmx
    rwa [hx]
  have hZ0 : nonneg = true → ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, 0 ≤ (Z t).1.1 x := by
    intro hp
    have h0 := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr (hraw ▸ hf0 hp)
    have h1 := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h0)
    filter_upwards [hZpsec,h1] with t ht hm
    filter_upwards [ht.1,hm] with x hx hmx
    rwa [hx]
  obtain ⟨s,hs,hsp,hs1⟩ := PParabolic.Equation.Internal.exists_capped_spatial_smooth_triple_simple_approximation
    ν p hD M hM nonneg Z hZp (Lp.memLp F) hZW hZeq hZM hZ0
  refine ⟨Z,hZp,Lp.memLp F,?_,s,hs,hsp,hs1⟩
  filter_upwards [hZpsec,hFsec] with t ht h1
  exact ⟨ht.1,ht.2,h1⟩

end Wiener
end
