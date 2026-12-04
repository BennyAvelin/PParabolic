/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
public import PParabolic.Elliptic.PoissonTimeData
public import PParabolic.Dirichlet.LipschitzCylinder.DirichletBarriers.LateralCapData
public import PParabolic.Dirichlet.LipschitzCylinder.DirichletBarriers.BottomBarriers
public import PParabolic.Analysis.SmoothCompactApproximation
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.LocallyUniformLimit
public import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.Poisson
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.Replacement Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Comparison

private theorem cylinderMeasure_eq_volume_restrict {n : ℕ} (D : Set (PParabolic.Space n))
    (a d : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict (D ×ˢ Ioo a d) := by
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
  rfl

private theorem ae_eq_on_cylinder {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {D : Set (PParabolic.Space n)} {a d : ℝ} {u v : PParabolic.Space n × ℝ → ℝ}
    (hsub : PParabolic.spaceTimeCylinder D a d ⊆ U)
    (huv : u =ᵐ[(volume : Measure (PParabolic.Space n × ℝ)).restrict U] v) :
    u =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d] v := by
  rw [cylinderMeasure_eq_volume_restrict]
  exact ae_mono (Measure.restrict_mono hsub le_rfl) huv

private theorem weakSupersolution_congr_ae {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u v : PParabolic.Space n × ℝ → ℝ)
    (huv : u =ᵐ[(volume : Measure (PParabolic.Space n × ℝ)).restrict U] v)
    (hu : PParabolic.IsWeakSupersolution p U u) :
    PParabolic.IsWeakSupersolution p U v := by
  rcases hu with ⟨hSob, ⟨G, hGrad, hIneq⟩⟩
  refine ⟨?_, ⟨G, ?_, ?_⟩⟩
  · constructor
    · exact hSob.1.congr huv
    · intro D hD a d had hc hsub
      obtain ⟨z, hz, hrep⟩ := hSob.2 D hD a d had hc hsub
      have hUV := ae_eq_on_cylinder (subset_closure.trans hsub) huv
      have hsections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hUV
      refine ⟨z, hz, ?_⟩
      filter_upwards [hrep, hsections] with t ht hs
      exact ht.trans hs
  · refine ⟨hGrad.1, ?_⟩
    intro D hD a d had hc hsub
    have hUV := ae_eq_on_cylinder (subset_closure.trans hsub) huv
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hGrad.2 D hD a d had hc hsub)) hUV (ae_eq_refl _))
  · intro φ hφ
    calc
      0 ≤ ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y := hIneq φ hφ
      _ = ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ y := by
        apply integral_congr_ae
        filter_upwards [huv] with y hy
        simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]

private theorem weakSubsolution_congr_ae {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u v : PParabolic.Space n × ℝ → ℝ)
    (huv : u =ᵐ[(volume : Measure (PParabolic.Space n × ℝ)).restrict U] v)
    (hu : PParabolic.IsWeakSubsolution p U u) :
    PParabolic.IsWeakSubsolution p U v := by
  rcases hu with ⟨hSob, ⟨G, hGrad, hIneq⟩⟩
  refine ⟨?_, ⟨G, ?_, ?_⟩⟩
  · constructor
    · exact hSob.1.congr huv
    · intro D hD a d had hc hsub
      obtain ⟨z, hz, hrep⟩ := hSob.2 D hD a d had hc hsub
      have hUV := ae_eq_on_cylinder (subset_closure.trans hsub) huv
      have hsections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hUV
      refine ⟨z, hz, ?_⟩
      filter_upwards [hrep, hsections] with t ht hs
      exact ht.trans hs
  · refine ⟨hGrad.1, ?_⟩
    intro D hD a d had hc hsub
    have hUV := ae_eq_on_cylinder (subset_closure.trans hsub) huv
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hGrad.2 D hD a d had hc hsub)) hUV (ae_eq_refl _))
  · intro φ hφ
    calc
      (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ y) =
          ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y := by
        apply integral_congr_ae
        filter_upwards [huv] with y hy
        simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]
      _ ≤ 0 := hIneq φ hφ

theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_strict_lateral_poisson_cap {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (x0 : PParabolic.Space n) (hx0 : x0 ∈ frontier D) (r : ℝ) (hr : 0 < r) :
    ∃ (g : PParabolic.Space n → ℝ) (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (v : PParabolic.Space n → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∃ s : ℝ, 0 < s ∧ ∀ x, PParabolic.spatialLength (x-x0) < s → g x = 0) ∧
      (∀ x, r ≤ PParabolic.spatialLength (x-x0) → g x = 1) ∧
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧ PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b ∧
      v =ᵐ[volume.restrict D] b.toFun ∧ ContinuousOn v (closure D) ∧
      (∀ x ∈ frontier D, v x = g x) ∧ v x0 = 0 ∧
      (∀ x ∈ closure D, 0 ≤ v x) ∧ (∀ x ∈ D, 0 < v x) ∧
      (∀ x ∈ frontier D, r ≤ PParabolic.spatialLength (x-x0) → 1 ≤ v x) ∧
      ∀ (a d c ε A L t0 : ℝ), a < d → 0 ≤ A → 0 ≤ L → L ≤ A^(p.val-1) →
        let upper := fun z : PParabolic.Space n × ℝ => c+ε+A*v z.1+L*|z.2-t0|
        let lower := fun z : PParabolic.Space n × ℝ => c-ε-A*v z.1-L*|z.2-t0|
        let G := fun z : PParabolic.Space n × ℝ => A • PParabolic.HilbertVec.ofVec (b.grad z.1)
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d upper G ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d lower (fun z => -G z) ∧
        PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a d) upper ∧
        PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a d) lower ∧
        Tendsto upper (𝓝[closure D ×ˢ Icc a d] (x0,t0)) (𝓝 (c+ε)) ∧
        Tendsto lower (𝓝[closure D ×ˢ Icc a d] (x0,t0)) (𝓝 (c-ε)) := by
  obtain ⟨g, hg, hg01, hgnear, hgone⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_smooth_lateral_cap_datum x0 r hr
  obtain ⟨b, v, hbtrace, hbeq, hvb, hcont, hboundary, _hunique, hpositive⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_continuous_poisson_solution hn p hp hp2 D hD hDc hDb hDl g hg
  have hvpos := hpositive (fun x hx => (hg01 x).1)
  rcases hvpos with ⟨hvnonneg, hvstrict⟩
  have hzero : v x0 = 0 := by
    obtain ⟨s, hs, hgs⟩ := hgnear
    have hxx : PParabolic.spatialLength (x0-x0) < s := by
      simpa [PParabolic.Analysis.spatialLength_eq_norm] using hs
    rw [hboundary x0 hx0, hgs x0 hxx]
  have hcap : ∀ x ∈ frontier D, r ≤ PParabolic.spatialLength (x-x0) → 1 ≤ v x := by
    intro x hx hrx
    rw [hboundary x hx, hgone x hrx]
  refine ⟨g, b, v, hg, hg01, hgnear, hgone, hbtrace, hbeq, hvb, hcont,
    hboundary, hzero, hvnonneg, hvstrict, hcap, ?_⟩
  intro a d c ε A L t0 had hA hL hAL
  let upper : PParabolic.Space n × ℝ → ℝ := fun z => c+ε+A*v z.1+L*|z.2-t0|
  let lower : PParabolic.Space n × ℝ → ℝ := fun z => c-ε-A*v z.1-L*|z.2-t0|
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => A • PParabolic.HilbertVec.ofVec (b.grad z.1)
  let upperBase : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.Comparison.lateralTimeBarrier b.toFun c ε A L t0
  let lowerBase : PParabolic.Space n × ℝ → ℝ := fun z =>
    -(PParabolic.Equation.Internal.Comparison.lateralTimeBarrier b.toFun (-c) ε A L t0 z)
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a d
  let μD : Measure (PParabolic.Space n) := volume.restrict D
  let μI : Measure ℝ := volume.restrict (Ioo a d)
  have hbad : μD {x | v x ≠ b.toFun x} = 0 := ae_iff.mp hvb
  obtain ⟨N, hNsub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null hbad
  have hNgood : ∀ᵐ x ∂μD, x ∉ N := by
    rw [ae_iff]
    simpa using hNzero
  have hNprod : (μD.prod μI) {z : PParabolic.Space n × ℝ | z.1 ∈ N} = 0 := by
    change (μD.prod μI) (Prod.fst ⁻¹' N) = 0
    rw [Measure.measure_prod_null (hNmeas.preimage measurable_fst)]
    filter_upwards [hNgood] with x hx
    have hsection : (fun t : ℝ => (x,t)) ⁻¹' (Prod.fst ⁻¹' N) = (∅ : Set ℝ) := by
      ext t
      simp [hx]
    rw [hsection]
    simp
  have hgood : ∀ᵐ z ∂(μD.prod μI), z.1 ∉ N := by
    rw [ae_iff]
    simpa only [not_not] using hNprod
  have hvprod : (fun z : PParabolic.Space n × ℝ => v z.1) =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d]
      (fun z : PParabolic.Space n × ℝ => b.toFun z.1) := by
    change (fun z : PParabolic.Space n × ℝ => v z.1) =ᵐ[
      μD.prod μI]
      (fun z : PParabolic.Space n × ℝ => b.toFun z.1)
    filter_upwards [hgood] with z hz
    apply not_not.mp
    intro h
    exact hz (hNsub h)
  have hupperC : upper =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d] upperBase := by
    filter_upwards [hvprod] with z hz
    simp only [upper, upperBase, PParabolic.Equation.Internal.Comparison.lateralTimeBarrier]
    rw [hz]
  have hlowerC : lower =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d] lowerBase := by
    filter_upwards [hvprod] with z hz
    simp only [lower, lowerBase, PParabolic.Equation.Internal.Comparison.lateralTimeBarrier]
    rw [hz]
    ring
  have hUmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict U := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    rfl
  have hupperU := hupperC
  rw [hUmeasure] at hupperU
  have hlowerU := hlowerC
  rw [hUmeasure] at hlowerU
  have hsignUpper := PParabolic.Elliptic.Internal.Comparison.poisson_absolute_time_kink_weak_signs p D hD hDb hDl b hbeq
    a d c ε A L t0 had hA hL hAL
  have hsignLower := PParabolic.Elliptic.Internal.Comparison.poisson_absolute_time_kink_weak_signs p D hD hDb hDl b hbeq
    a d (-c) ε A L t0 had hA hL hAL
  rcases hsignUpper with ⟨hEUpperBase, _hNegUpper, hWUpperBase, _hSubUpper⟩
  rcases hsignLower with ⟨_hUpperLowerParams, hELowerBase, _hWLowerParams, hWLowerBase⟩
  have hEupper : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d upper G := by
    have h := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hEUpperBase) hupperC.symm (ae_eq_refl _))
    simpa [upper, upperBase, G, PParabolic.Equation.Internal.Comparison.lateralTimeBarrier] using h
  have hElower : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d lower (fun z => -G z) := by
    have h := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hELowerBase) hlowerC.symm (ae_eq_refl _))
    simpa [lower, lowerBase, G, PParabolic.Equation.Internal.Comparison.lateralTimeBarrier] using h
  have hWupper : PParabolic.IsWeakSupersolution p U upper := by
    have hbase : PParabolic.IsWeakSupersolution p U upperBase := by
      exact hWUpperBase
    exact Wiener.Comparison.weakSupersolution_congr_ae p U upperBase upper hupperU.symm hbase
  have hWlower : PParabolic.IsWeakSubsolution p U lower := by
    have hbase : PParabolic.IsWeakSubsolution p U lowerBase := by
      exact hWLowerBase
    exact Wiener.Comparison.weakSubsolution_congr_ae p U lowerBase lower hlowerU.symm hbase
  have hxcl : x0 ∈ closure D := frontier_subset_closure hx0
  have hvfst : ContinuousOn (fun z : PParabolic.Space n × ℝ => v z.1)
      (closure D ×ˢ Set.univ) := by
    exact hcont.comp continuous_fst.continuousOn (by
      intro z hz
      exact hz.1)
  have htime : ContinuousOn (fun z : PParabolic.Space n × ℝ => |z.2-t0|)
      (closure D ×ˢ Set.univ) := by
    fun_prop
  have hupperCont : ContinuousOn upper (closure D ×ˢ Set.univ) := by
    change ContinuousOn (fun z : PParabolic.Space n × ℝ => (c+ε)+(A*v z.1)+(L*|z.2-t0|)) _
    have hC : ContinuousOn (fun _ : PParabolic.Space n × ℝ => c+ε)
        (closure D ×ˢ Set.univ) := continuousOn_const
    have hA : ContinuousOn (fun z : PParabolic.Space n × ℝ => A*v z.1)
        (closure D ×ˢ Set.univ) :=
          (show ContinuousOn (fun _ : PParabolic.Space n × ℝ => A) (closure D ×ˢ Set.univ)
            from continuousOn_const).mul hvfst
    have hL : ContinuousOn (fun z : PParabolic.Space n × ℝ => L*|z.2-t0|)
        (closure D ×ˢ Set.univ) :=
          (show ContinuousOn (fun _ : PParabolic.Space n × ℝ => L) (closure D ×ˢ Set.univ)
            from continuousOn_const).mul htime
    exact (hC.add hA).add hL
  have hlowerCont : ContinuousOn lower (closure D ×ˢ Set.univ) := by
    change ContinuousOn (fun z : PParabolic.Space n × ℝ => (c-ε)-(A*v z.1)-(L*|z.2-t0|)) _
    have hC : ContinuousOn (fun _ : PParabolic.Space n × ℝ => c-ε)
        (closure D ×ˢ Set.univ) := continuousOn_const
    have hA : ContinuousOn (fun z : PParabolic.Space n × ℝ => A*v z.1)
        (closure D ×ˢ Set.univ) :=
          (show ContinuousOn (fun _ : PParabolic.Space n × ℝ => A) (closure D ×ˢ Set.univ)
            from continuousOn_const).mul hvfst
    have hL : ContinuousOn (fun z : PParabolic.Space n × ℝ => L*|z.2-t0|)
        (closure D ×ˢ Set.univ) :=
          (show ContinuousOn (fun _ : PParabolic.Space n × ℝ => L) (closure D ×ˢ Set.univ)
            from continuousOn_const).mul htime
    exact (hC.sub hA).sub hL
  have hupperT : Tendsto upper (𝓝[closure D ×ˢ Icc a d] (x0,t0))
      (𝓝 (c+ε)) := by
    have hcont' : ContinuousWithinAt upper (closure D ×ˢ Set.univ) (x0,t0) :=
      hupperCont (x0,t0) ⟨hxcl, Set.mem_univ _⟩
    have hcont' := hcont'.tendsto
    have hsub : closure D ×ˢ Icc a d ⊆ closure D ×ˢ Set.univ := by
      intro z hz
      exact ⟨hz.1, Set.mem_univ _⟩
    have hval : upper (x0,t0) = c+ε := by
      simp [upper, hzero]
    rw [hval] at hcont'
    exact hcont'.mono_left (nhdsWithin_mono (x0,t0) hsub)
  have hlowerT : Tendsto lower (𝓝[closure D ×ˢ Icc a d] (x0,t0))
      (𝓝 (c-ε)) := by
    have hcont' : ContinuousWithinAt lower (closure D ×ˢ Set.univ) (x0,t0) :=
      hlowerCont (x0,t0) ⟨hxcl, Set.mem_univ _⟩
    have hcont' := hcont'.tendsto
    have hsub : closure D ×ˢ Icc a d ⊆ closure D ×ˢ Set.univ := by
      intro z hz
      exact ⟨hz.1, Set.mem_univ _⟩
    have hval : lower (x0,t0) = c-ε := by
      simp [lower, hzero]
    rw [hval] at hcont'
    exact hcont'.mono_left (nhdsWithin_mono (x0,t0) hsub)
  exact ⟨hEupper, hElower, hWupper, hWlower, hupperT, hlowerT⟩


end Wiener.Comparison
