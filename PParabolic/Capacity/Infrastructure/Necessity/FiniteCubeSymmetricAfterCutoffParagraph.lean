/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialSymmetricSourceEnergyError
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialSymmetricCutoffCancellation
public import PParabolic.Capacity.Infrastructure.Necessity.SymmetricTimeConvolutionGradientCongruence
public import PParabolic.Equation.Weak.CylinderConvolutionSelfPairing
public import PParabolic.Capacity.Infrastructure.Necessity.FiniteCubeUnionHeightTestParent
public import PParabolic.Capacity.Infrastructure.Necessity.HeightMassConversionAlgebra
public import PParabolic.Capacity.Infrastructure.Necessity.HeightOneEnergyMassWithTail
public import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonCrossEnergyComposition
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- The compact source mass is bounded by its own gradient energy. -/
private theorem finite_cube_symmetric_mass_energy
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (κ : ℝ → ℝ → ℝ)
    (hk : ∀ h, 0 < h → ContDiff ℝ (⊤ : ℕ∞) (κ h))
    (hkc : ∀ h, 0 < h → HasCompactSupport (κ h))
    (hkn : ∀ h, 0 < h → ∀ t, 0 ≤ κ h t)
    (hkm : ∀ h, 0 < h → ∫ t, κ h t = 1)
    (hke : ∀ h, 0 < h → ∀ t, κ h (-t) = κ h t)
    (hks : ∀ h, 0 < h → tsupport (κ h) ⊆ Ioo (-h) h) :
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let C : Fin N → Set (PParabolic.Space n) := fun j =>
      Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j))
    let K : Set U := Subtype.val ⁻¹' d.compactSet
    let V : ℝ → PParabolic.Space n × ℝ → ℝ := fun h z => ∫ u : ℝ,
      κ h u * ∫ v : ℝ, κ h v * P (z.1,z.2-u-v)
    (∀ j z, z ∈ C j ×ˢ Ioc (s j) (T j) → P z = d.height) ∧
    (∀ h, 0 < h → ∀ j x, x ∈ C j → ∀ t ∈ Icc (s j) (T j-2*h), d.height/4 ≤ V h (x,t)) ∧
    ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure U),
      PParabolic.IsWeakSupersolutionWith p U P H ∧ IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      μ.support ⊆ {z : U | z.val ∈ d.compactSet} ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z) = ∫ z : U, φ.val z.val ∂μ) ∧
      μ K < ∞ ∧ (∀ j, μ (Subtype.val ⁻¹' (C j ×ˢ ({T j} : Set ℝ))) = 0) ∧
      Tendsto (fun h : ℝ => μ (⋃ j : Fin N, Subtype.val ⁻¹'
        (C j ×ˢ Icc (T j-2*h) (T j)))) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      (d.height/4) * μ.real K ≤ ∫ z in U, ‖H z‖ ^ p.val ∧
      μ.real K ≤ 4 * (∫ z in U, ‖H z‖ ^ p.val) / d.height := by
  classical
  dsimp only
  have hmeas : ∀ h, 0 < h → Measurable (κ h) := fun h hh => (hk h hh).continuous.measurable
  have hint : ∀ h, 0 < h → Integrable (κ h) := fun h hh =>
    (hk h hh).continuous.integrable_of_hasCompactSupport (hkc h hh)
  have hsupport : ∀ h, 0 < h → ∀ u, h ≤ |u| → κ h u = 0 := by
    intro h hh u hu
    by_contra hne
    have hu' := hks h hh (subset_tsupport (κ h) (Function.mem_support.mpr hne))
    exact (not_lt_of_ge hu) (abs_lt.mpr ⟨hu'.1,hu'.2⟩)
  obtain ⟨hc,hlower,μ,hμloc,hμreg,hμrep,huniq,hfinite,htop,_hind,hcollar,hconvert⟩ :=
    PParabolic.Capacity.Internal.Necessity.finite_cube_union_height_test_parent hn p (Or.inr hp) d N x0 r s T hr hst hK κ
      hmeas hint hkn hkm hke hsupport
  obtain ⟨H,ν,hraw,hνloc,hνreg,hνsupp,hνrep,err,herr,hupper⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_symmetric_source_energy_error hn p hp d N x0 r s T hr hst hK κ
      hk hkc hkn hkm hke hks
  have hU : IsOpen (PParabolic.Capacity.continuation d) := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  obtain ⟨hi,_ρ,_hloc,_hreg,_hρrep⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := hraw) hU)
  have hνμ : ν = μ := huniq ν hνloc hνreg ⟨H,hraw.1.hasCoherentSpatialGradient,
    fun φ => ⟨hi φ,hνrep φ⟩⟩
  rw [hνμ] at hνsupp hνrep hupper
  have hupper' : ∀ᶠ h in 𝓝[>] (0:ℝ),
      (∫ z : PParabolic.Capacity.continuation d, (∫ u : ℝ, κ h u * ∫ v : ℝ, κ h v *
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (z.val.1,z.val.2-u-v)).toReal)
        ∂μ.restrict (Subtype.val ⁻¹' d.compactSet)) ≤
      (∫ z in PParabolic.Capacity.continuation d, ‖H z‖ ^ p.val) + err h := by
    filter_upwards [hupper] with h hh
    convert hh using 1
    apply integral_congr_ae
    filter_upwards [] with z
    exact (PParabolic.Capacity.Internal.Necessity.compactPotential_double_convolution_formulas_eq p d (κ h) z.val).symm
  obtain ⟨hlo,hlim,hmass⟩ := hconvert (∫ z in PParabolic.Capacity.continuation d, ‖H z‖ ^ p.val) err herr hupper'
  refine ⟨hc,hlower,H,μ,hraw,hμloc,hμreg,hνsupp,hνrep,hfinite,htop,hcollar,hlo.trans hlim,?_⟩
  convert hmass using 1
  ring
/-- Actual source masses satisfy the finite-box height comparison. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.finite_cube_symmetric_height_mass_comparison
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (d : PParabolic.CapacityDatum n) (lambda : ℝ)
      (hlambda : 0 < lambda ∧ lambda ≤ 1)
      (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
      (_hr : ∀ j, 0 < r j) (_hst : ∀ j, s j < T j)
      (_hK : d.compactSet = ⋃ j : Fin N,
        (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
      (κ : ℝ → ℝ → ℝ)
      (_hk : ∀ h, 0 < h → ContDiff ℝ (⊤ : ℕ∞) (κ h))
      (_hkc : ∀ h, 0 < h → HasCompactSupport (κ h))
      (_hkn : ∀ h, 0 < h → ∀ t, 0 ≤ κ h t)
      (_hkm : ∀ h, 0 < h → ∫ t, κ h t = 1)
      (_hke : ∀ h, 0 < h → ∀ t, κ h (-t) = κ h t)
      (_hks : ∀ h, 0 < h → tsupport (κ h) ⊆ Ioo (-h) h),
      let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
      let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
      let U := PParabolic.Capacity.continuation d
      let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
      let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
      let K : Set U := Subtype.val ⁻¹' d.compactSet
      ∃ (HOne HLambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μOne μLambda : Measure U),
        PParabolic.IsWeakSupersolutionWith p U POne HOne ∧ IsLocallyFiniteMeasure μOne ∧ μOne.Regular ∧
        μOne univ < ⊤ ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne HOne φ.val z) = ∫ z : U, φ.val z.val ∂μOne) ∧
        PParabolic.IsWeakSupersolutionWith p U PLambda HLambda ∧ IsLocallyFiniteMeasure μLambda ∧ μLambda.Regular ∧
        μLambda.support ⊆ {z : U | z.val ∈ d.compactSet} ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda HLambda φ.val z) = ∫ z : U, φ.val z.val ∂μLambda) ∧
        (lambda/4) * μLambda.real K ≤ ∫ z in U, ‖HLambda z‖ ^ p.val ∧
        μLambda.real K ≤ 4 * (∫ z in U, ‖HLambda z‖ ^ p.val) / lambda ∧
        μLambda.real K ≤ Cp * (lambda ^ (p.val-1) + lambda ^ (1/(p.val-1))) * μOne.real univ := by
  classical
  obtain ⟨C,hC,hYoung⟩ := PParabolic.Capacity.Internal.Necessity.height_cross_energy_source_young_absorption p
  refine ⟨4*C+1,by positivity,?_⟩
  intro d lambda hlambda N x0 r s T hr hst hK κ hk hkc hkn hkm hke hks
  dsimp only
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  let U := PParabolic.Capacity.continuation d
  let POne : PParabolic.Space n × ℝ → ℝ := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
  let PLambda : PParabolic.Space n × ℝ → ℝ := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  obtain ⟨HOne,μOne,hrawOne,hOneLoc,hOneReg,hOneRep,_hcanonical,_hOneSupp,hOneFinite,_hstrip,_hhom,hOneEnergy⟩ :=
    PParabolic.Capacity.Internal.Necessity.height_one_energy_le_mass hn p hp d
  obtain ⟨_hc,_hlower,HLambda,μLambda,hrawLambda,hLambdaLoc,hLambdaReg,hLambdaSupp,hLambdaRep,
    _hfinite,_htop,_hcollar,hMass1,hMass2⟩ :=
    Wiener.Necessity.finite_cube_symmetric_mass_energy hn p hp dLambda N x0 r s T hr hst hK κ hk hkc hkn hkm hke hks
  obtain ⟨_hcontact,ν1,νL,J1,JL,_hν1loc,_hν1reg,hJ1,_hν1rep,_hνLloc,_hνLreg,hJL,_hνLrep,
    _htop2,_hS,hJ1lp,_hJLlp,hE1,hEL,hcross⟩ :=
    PParabolic.Capacity.Internal.Necessity.source_height_cross_energy hn p hp d lambda hlambda N x0 r s T hr hst hK
  have hU : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hOneEq : HOne =ᵐ[volume.restrict U] J1 :=
    PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq p U hU POne HOne J1 hrawOne hJ1
  have hLambdaEq : HLambda =ᵐ[volume.restrict U] JL :=
    PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq p U hU PLambda HLambda JL hrawLambda hJL
  have hOneInt : Integrable (fun z => ‖J1 z‖ ^ p.val) (volume.restrict U) := by
    have h := (integrable_norm_rpow_iff hJ1lp.aestronglyMeasurable p.q_ne_zero p.q_lt_top.ne).mpr hJ1lp
    simpa only [p.q_toReal] using h
  have hOneLin : (∫⁻ z, ENNReal.ofReal (‖J1 z‖ ^ p.val) ∂volume.restrict U) ≤ μOne univ := by
    have heq : (∫⁻ z, ENNReal.ofReal (‖J1 z‖ ^ p.val) ∂volume.restrict U) =
        ∫⁻ z, ENNReal.ofReal (‖HOne z‖ ^ p.val) ∂volume.restrict U := by
      apply lintegral_congr_ae
      filter_upwards [hOneEq] with z hz
      rw [hz]
    rw [heq]
    exact hOneEnergy
  have hOneReal : (∫ z in U, ‖J1 z‖ ^ p.val) ≤ μOne.real univ := by
    apply (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp
    rw [ofReal_integral_eq_lintegral_ofReal hOneInt
      (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)]
    change (∫⁻ z, ENNReal.ofReal (‖J1 z‖ ^ p.val) ∂volume.restrict U) ≤ ENNReal.ofReal ((μOne univ).toReal)
    rw [ENNReal.ofReal_toReal hOneFinite.ne]
    exact hOneLin
  have hLambdaEnergy : (∫ z in U, ‖HLambda z‖ ^ p.val) = ∫ z in U, ‖JL z‖ ^ p.val := by
    apply integral_congr_ae
    filter_upwards [hLambdaEq] with z hz
    rw [hz]
  have hEnergy := hYoung lambda (∫ z in U, ‖J1 z‖ ^ p.val) (∫ z in U, ‖JL z‖ ^ p.val)
    hlambda.1.le hE1 hEL hcross
  change (lambda/4) * μLambda.real (Subtype.val ⁻¹' d.compactSet) ≤ ∫ z in U, ‖HLambda z‖ ^ p.val at hMass1
  change μLambda.real (Subtype.val ⁻¹' d.compactSet) ≤ 4 * (∫ z in U, ‖HLambda z‖ ^ p.val) / lambda at hMass2
  have hcompare := PParabolic.Capacity.Internal.Necessity.height_mass_conversion_algebra p.val lambda C
    (∫ z in U, ‖J1 z‖ ^ p.val) (∫ z in U, ‖JL z‖ ^ p.val)
    (μOne.real univ) (μLambda.real (Subtype.val ⁻¹' d.compactSet)) hp hlambda.1 hC hEnergy hOneReal
    (by simpa only [hLambdaEnergy] using hMass1)
  have hfactor : 0 ≤ lambda ^ (p.val-1) + lambda ^ (1/(p.val-1)) :=
    add_nonneg (Real.rpow_nonneg hlambda.1.le _) (Real.rpow_nonneg hlambda.1.le _)
  have hfactorMass : 0 ≤ (lambda ^ (p.val-1) + lambda ^ (1/(p.val-1))) * μOne.real univ :=
    mul_nonneg hfactor measureReal_nonneg
  have hcompare' : μLambda.real (Subtype.val ⁻¹' d.compactSet) ≤
      (4*C+1) * (lambda ^ (p.val-1) + lambda ^ (1/(p.val-1))) * μOne.real univ := by
    nlinarith
  exact ⟨HOne,HLambda,μOne,μLambda,hrawOne,hOneLoc,hOneReg,hOneFinite,fun φ => (hOneRep φ).2,
    hrawLambda,hLambdaLoc,hLambdaReg,hLambdaSupp,hLambdaRep,hMass1,hMass2,hcompare'⟩
/-- The symmetric cutoff passage and finite-box source mass comparison. -/
private theorem finite_cube_symmetric_after_cutoff_paragraph
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (d : PParabolic.CapacityDatum n) (lambda : ℝ)
      (hlambda : 0 < lambda ∧ lambda ≤ 1)
      (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
      (_hr : ∀ j, 0 < r j) (_hst : ∀ j, s j < T j)
      (_hK : d.compactSet = ⋃ j : Fin N,
        (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
      (κ : ℝ → ℝ → ℝ)
      (_hk : ∀ h, 0 < h → ContDiff ℝ (⊤ : ℕ∞) (κ h))
      (_hkc : ∀ h, 0 < h → HasCompactSupport (κ h))
      (_hkn : ∀ h, 0 < h → ∀ t, 0 ≤ κ h t)
      (_hkm : ∀ h, 0 < h → ∫ t, κ h t = 1)
      (_hke : ∀ h, 0 < h → ∀ t, κ h (-t) = κ h t)
      (_hks : ∀ h, 0 < h → tsupport (κ h) ⊆ Ioo (-h) h),
      let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
      let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
      let U := PParabolic.Capacity.continuation d
      let B := PParabolic.euclideanBall (n := n) d.radius
      let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
      let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
      let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then PLambda z else 0
      let VLit : ℝ → PParabolic.Space n × ℝ → ℝ := fun h z => ∫ t : ℝ,
        (∫ u : ℝ, E (z.1,u) * κ h (t-u)) * κ h (z.2-t)
      let C : Fin N → Set (PParabolic.Space n) := fun j =>
        Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j))
      let K : Set U := Subtype.val ⁻¹' d.compactSet
      let V : ℝ → PParabolic.Space n × ℝ → ℝ := fun h z => ∫ u : ℝ,
        κ h u * ∫ v : ℝ, κ h v * PLambda (z.1,z.2-u-v)
      (∀ j z, z ∈ C j ×ˢ Ioc (s j) (T j) → PLambda z = lambda) ∧
      (∀ h, 0 < h → ∀ j x, x ∈ C j → ∀ t ∈ Icc (s j) (T j-2*h), lambda/4 ≤ V h (x,t)) ∧
      (∀ h z, VLit h z = V h z) ∧
      (∀ h, 0 < h → ∀ j x, x ∈ C j → ∀ t ∈ Icc (s j) (T j-2*h), lambda/4 ≤ VLit h (x,t)) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ B, ∀ t ∈ Ioo d.bottom (d.bottom+δ), PLambda (x,t) = 0) ∧
      Tendsto (fun t : ℝ => sSup ((fun x : PParabolic.Space n => PLambda (x,t)) '' B)) atTop (𝓝 0) ∧
      (∀ x : PParabolic.Space n, ∀ a b : ℝ, ∀ k : ℝ → ℝ,
        Continuous k → HasCompactSupport k → (∀ t, k (-t) = -k t) →
        let f : ℝ → ℝ := (Icc a b).indicator (fun t => PLambda (x,t))
        (∫ s : ℝ, ∫ t : ℝ, f s * f t * k (s-t)) = 0) ∧
      (∀ h, 0 < h →
        let D : PParabolic.Space n × ℝ → ℝ := fun z => ∫ v : ℝ,
          (∫ u : ℝ, E (z.1,u) * κ h (v-u)) * deriv (κ h) (z.2-v)
        (∀ x ∈ B, ∀ t, HasDerivAt (fun u => VLit h (x,u)) (D (x,t)) t) ∧
        Tendsto (fun R => ∫ z in B ×ˢ Ioo d.bottom R, PLambda z * D z) atTop (𝓝 0) ∧
        ∃ chi : ℝ → ℝ → ℝ,
          (∀ R, ContDiff ℝ (⊤ : ℕ∞) (chi R)) ∧
          (∀ R t, t ≤ R → chi R t = 1) ∧
          (∀ R t, R+1 ≤ t → chi R t = 0) ∧
          (∀ R t, |deriv (chi R) t| ≤ 2) ∧
          Tendsto (fun R => ∫ z in B ×ˢ Ioo R (R+1),
            (chi R z.2-1) * (PLambda z * D z)) atTop (𝓝 0) ∧
          Tendsto (fun R => ∫ z in B ×ˢ Ioo d.bottom (R+1),
            chi R z.2 * (PLambda z * D z)) atTop (𝓝 0) ∧
          Tendsto (fun R => ∫ z in B ×ˢ Ioo R (R+1),
            deriv (chi R) z.2 * (PLambda z * VLit h z)) atTop (𝓝 0)) ∧
      ∃ (HOne HLambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μOne μLambda : Measure U),
        PParabolic.IsWeakSupersolutionWith p U POne HOne ∧ IsLocallyFiniteMeasure μOne ∧ μOne.Regular ∧
        μOne univ < ⊤ ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne HOne φ.val z) = ∫ z : U, φ.val z.val ∂μOne) ∧
        PParabolic.IsWeakSupersolutionWith p U PLambda HLambda ∧ IsLocallyFiniteMeasure μLambda ∧ μLambda.Regular ∧
        μLambda.support ⊆ {z : U | z.val ∈ d.compactSet} ∧
        μLambda univ < ⊤ ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda HLambda φ.val z) = ∫ z : U, φ.val z.val ∂μLambda) ∧
        (∀ j, μLambda (Subtype.val ⁻¹' (C j ×ˢ ({T j} : Set ℝ))) = 0) ∧
        Tendsto (fun h : ℝ => μLambda (⋃ j : Fin N, Subtype.val ⁻¹'
          (C j ×ˢ Icc (T j-2*h) (T j)))) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
        let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then HLambda z else 0
        (∀ h, (fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, κ h (z.2-t) •
          (∫ u : ℝ, κ h (t-u) • EH (z.1,u))) =
          (fun z => ∫ u : ℝ, κ h u • (∫ v : ℝ, κ h v • EH (z.1,z.2-u-v)))) ∧
        Tendsto (fun h : ℝ => eLpNorm (fun z : PParabolic.Space n × ℝ =>
          (∫ u : ℝ, κ h u • (∫ v : ℝ, κ h v • EH (z.1,z.2-u-v))) - EH z)
          p.q ((volume.restrict B).prod volume)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
        Tendsto (fun h : ℝ => ∫ z : PParabolic.Space n × ℝ,
          inner ℝ (PParabolic.Equation.pFlux p (EH z))
            (∫ u : ℝ, κ h u • (∫ v : ℝ, κ h v • EH (z.1,z.2-u-v)))
            ∂((volume.restrict B).prod volume))
          (𝓝[>] (0:ℝ)) (𝓝 (∫ z in U, ‖HLambda z‖ ^ p.val)) ∧
        μLambda.real K = μLambda.real univ ∧
        (lambda/4) * μLambda.real univ ≤ ∫ z in U, ‖HLambda z‖ ^ p.val ∧
        μLambda.real univ ≤ 4 * (∫ z in U, ‖HLambda z‖ ^ p.val) / lambda ∧
        μLambda.real univ ≤ Cp * (lambda ^ (p.val-1) + lambda ^ (1/(p.val-1))) * μOne.real univ := by
  classical
  obtain ⟨Cp,hCp,hcompare⟩ := PParabolic.Capacity.Internal.Necessity.finite_cube_symmetric_height_mass_comparison hn p hp
  refine ⟨Cp,hCp,?_⟩
  intro d lambda hlambda N x0 r s T hr hst hK κ hk hkc hkn hkm hke hks
  dsimp only
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  let U := PParabolic.Capacity.continuation d
  let B := PParabolic.euclideanBall (n := n) d.radius
  let PLambda : PParabolic.Space n × ℝ → ℝ := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  obtain ⟨HOne,HLambda,μOne,μLambda,hrawOne,hOneLoc,hOneReg,hOneFinite,hOneRep,
    hrawLambda,hLambdaLoc,hLambdaReg,hLambdaSupp,hLambdaRep,hMass1,hMass2,hFinal⟩ :=
      hcompare d lambda hlambda N x0 r s T hr hst hK κ hk hkc hkn hkm hke hks
  obtain ⟨hc,hlower,J,ν,hrawJ,hνloc,hνreg,_hνsupp,hνrep,hνfinite,htop,hcollar,_hm1,_hm2⟩ :=
    finite_cube_symmetric_mass_energy hn p hp dLambda N x0 r s T hr hst hK κ hk hkc hkn hkm hke hks
  have hU : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  obtain ⟨hiH,_mH,_locH,_regH,_repH⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := hrawLambda) hU)
  obtain ⟨hiJ,_mJ,_locJ,_regJ,_repJ⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := hrawJ) hU)
  have hνμ : ν = μLambda := PParabolic.Capacity.Internal.Necessity.compact_potential_riesz_source_unique hn p hp dLambda ν μLambda
    hνloc hνreg hLambdaLoc hLambdaReg
    ⟨J,hrawJ.1.hasCoherentSpatialGradient,fun φ => ⟨hiJ φ,hνrep φ⟩⟩
    ⟨HLambda,hrawLambda.1.hasCoherentSpatialGradient,fun φ => ⟨hiH φ,hLambdaRep φ⟩⟩
  rw [hνμ] at hνfinite htop hcollar
  have hcancel (h : ℝ) (hh : 0 < h) :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_symmetric_constructed_cutoff_cancellation hn p hp dLambda h hh
      (κ h) (hk h hh) (hkc h hh) (hkn h hh) (hkm h hh) (hke h hh)
      ((hks h hh).trans Ioo_subset_Icc_self)
  have hsupp : ∀ h, 0 < h → ∀ t, κ h t ≠ 0 → |t| ≤ h := by
    intro h hh t ht
    have hts := hks h hh (subset_tsupport (κ h) (Function.mem_support.mpr ht))
    exact (abs_lt.mpr ⟨hts.1,hts.2⟩).le
  obtain ⟨H,hrawH,hgrad⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_double_time_energy_pairing_right hn p hp dLambda κ
    (fun h hh => (hk h hh).continuous) hkc hkn hkm hsupp
  have hHJ : H =ᵐ[volume.restrict U] HLambda :=
    PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq p U hU PLambda H HLambda hrawH hrawLambda.1.hasCoherentSpatialGradient
  have henergy : (∫ z in U, ‖H z‖ ^ p.val) = ∫ z in U, ‖HLambda z‖ ^ p.val := by
    apply integral_congr_ae
    filter_upwards [hHJ] with z hz
    rw [hz]
  obtain ⟨H0,hrawH0,_w0,_hw0,_hval0,_hgrad0,_hP0,hEH0⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_zeroExtended_globalLp hn p hp dLambda
  have hH0 : H0 =ᵐ[volume.restrict U] HLambda :=
    PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq p U hU PLambda H0 HLambda hrawH0 hrawLambda.1.hasCoherentSpatialGradient
  let EH0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H0 z else 0
  let EHL : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then HLambda z else 0
  have hstrong0 := PParabolic.Capacity.Internal.Necessity.double_time_convolution_strong_right p EH0 hEH0 κ
    (fun h hh => (hk h hh).continuous) hkc hkn hkm hsupp
  have hmeasure : ((volume.restrict B).prod volume).restrict (univ ×ˢ Ioi d.bottom) = volume.restrict U := by
    rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hext : EH0 =ᵐ[(volume.restrict B).prod volume] EHL := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.joint_time_zero_extension_congr_ae (volume.restrict B) H0 HLambda d.bottom
    rw [hmeasure]
    exact hH0
  have hstrong : Tendsto (fun h : ℝ => eLpNorm (fun z : PParabolic.Space n × ℝ =>
      (∫ u : ℝ, κ h u • (∫ v : ℝ, κ h v • EHL (z.1,z.2-u-v))) - EHL z)
      p.q ((volume.restrict B).prod volume)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply hstrong0.congr'
    apply Eventually.of_forall
    intro h
    have hconv := PParabolic.Equation.LocalEnergy.Weak.cylinder_double_time_convolution_zero_extension_congr_ae B d.bottom H0 HLambda (κ h) hH0
    exact eLpNorm_congr_ae (hconv.sub hext)
  have hgrad' : Tendsto (fun h : ℝ => ∫ z : PParabolic.Space n × ℝ,
      inner ℝ (PParabolic.Equation.pFlux p (if d.bottom < z.2 then HLambda z else 0))
        (∫ u : ℝ, κ h u • (∫ v : ℝ, κ h v •
          (if d.bottom < z.2-u-v then HLambda (z.1,z.2-u-v) else 0)))
        ∂((volume.restrict B).prod volume)) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z in U, ‖HLambda z‖ ^ p.val)) := by
    rw [← henergy]
    apply hgrad.congr'
    apply Eventually.of_forall
    intro h
    have heq := PParabolic.Equation.LocalEnergy.Weak.cylinder_double_time_convolution_self_pairing_congr B d.bottom H HLambda
      (PParabolic.Equation.pFlux p) (κ h) (fun _ => 1) hHJ
    simpa only [one_mul] using heq
  let : μLambda.Regular := hLambdaReg
  have hzero : μLambda (Subtype.val ⁻¹' d.compactSet : Set U)ᶜ = 0 := by
    apply le_antisymm
    · exact (measure_mono (compl_subset_compl.mpr hLambdaSupp)).trans_eq μLambda.measure_compl_support
    · exact zero_le
  have hae : ∀ᵐ z ∂μLambda, z ∈ (Subtype.val ⁻¹' d.compactSet : Set U) := by
    have hh := (measure_eq_zero_iff_ae_notMem).mp hzero
    filter_upwards [hh] with z hz
    exact not_not.mp hz
  have hrestrict : μLambda.restrict (Subtype.val ⁻¹' d.compactSet) = μLambda :=
    Measure.restrict_eq_self_of_ae_mem hae
  have hMu : μLambda (Subtype.val ⁻¹' d.compactSet) = μLambda univ := by
    have he := congrArg (fun v : Measure U => v univ) hrestrict
    simpa only [Measure.restrict_apply_univ] using he
  have hMuFinite : μLambda univ < ⊤ := by rw [← hMu]; exact hνfinite
  have hmassEq : μLambda.real (Subtype.val ⁻¹' d.compactSet) = μLambda.real univ := by
    change (μLambda (Subtype.val ⁻¹' d.compactSet)).toReal = (μLambda univ).toReal
    exact congrArg ENNReal.toReal hMu
  rw [hmassEq] at hMass1 hMass2 hFinal
  have hform (h : ℝ) (z : PParabolic.Space n × ℝ) :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_double_convolution_formulas_eq p dLambda (κ h) z
  have hlit (h : ℝ) (hh : 0 < h) (j : Fin N) (x : PParabolic.Space n)
      (hx : x ∈ Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)))
      (t : ℝ) (ht : t ∈ Icc (s j) (T j-2*h)) :
      lambda/4 ≤ ∫ v : ℝ, (∫ u : ℝ,
        (if d.bottom < u then PLambda (x,u) else 0) * κ h (v-u)) * κ h (t-v) := by
    rw [hform h (x,t)]
    exact hlower h hh j x hx t ht
  refine ⟨hc,hlower,hform,hlit,(PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) dLambda).2.2.2.2.1,
    (PParabolic.Capacity.Internal.Necessity.compact_potential_actual_tail_sup_tendsto_zero hn p hp dLambda).2,
    (PParabolic.Capacity.Internal.Necessity.compactPotential_truncated_odd_time_pairing hn p hp dLambda),?_,
    HOne,HLambda,μOne,μLambda,hrawOne,hOneLoc,hOneReg,hOneFinite,hOneRep,
    hrawLambda,hLambdaLoc,hLambdaReg,hLambdaSupp,hMuFinite,hLambdaRep,htop,hcollar,(fun h => PParabolic.Capacity.Internal.Necessity.double_time_convolution_literal_shift (κ h) EHL),hstrong,hgrad',hmassEq,hMass1,hMass2,hFinal⟩
  intro h hh
  obtain ⟨_hi,hlim,chi,hsm,hleft,hright,hder,herr,hcut⟩ := hcancel h hh
  refine ⟨?_,hlim,chi,hsm,hleft,hright,hder,herr,hcut,?_⟩
  · intro x hx t
    exact PParabolic.Capacity.Internal.Necessity.compactPotential_double_time_convolution_hasDerivAt hn p hp dLambda (κ h)
      (hk h hh) (hkc h hh) x hx t
  · exact PParabolic.Capacity.Internal.Necessity.compact_potential_symmetric_cutoff_derivative_error hn p hp dLambda (κ h)
      (hk h hh) (hkc h hh) (hkn h hh) (hkm h hh)
      (fun R t => deriv (chi R) t) 2 (by norm_num) hder
end Wiener.Necessity
