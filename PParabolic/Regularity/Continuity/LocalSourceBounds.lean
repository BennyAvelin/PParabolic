/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Analysis.TestFunctions.PositiveSmoothOrder
public import PParabolic.Equation.Scaling.Equation
public import PParabolic.Equation.Scaling.Measure
public import PParabolic.Equation.Weak.TruncatedEnergyOpen
public import PParabolic.Equation.Weak.WeakTruncation
public import PParabolic.Equation.Weak.ResidualSource
public import PParabolic.Equation.Weak.WeakMinLimit
public import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
public import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.FunctionSpaces.Sobolev.Poincare.BallMeanL1
import PParabolic.Existence.Rothe.Variational.EulerDual
import PParabolic.Equation.Weak.Renormalized.StateBounds
import PParabolic.Equation.Weak.Basic.Integrability
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Raw
end Wiener.LocalEnergy.Weak.Raw
namespace Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen
end Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen
namespace Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn
end Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal CompactlySupported ContDiff NNReal
namespace Wiener.LocalEnergy.Weak

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.hasCoherentSpatialGradient {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) :
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G := by
  refine ⟨hu.2.1, ?_⟩
  intro D hD a b hab hc hs
  have he : closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
  rw [he] at hc hs
  have hDc : IsCompact (closure D) := by
    have hi := hc.image continuous_fst
    simpa only [fst_image_prod _ (nonempty_Icc.mpr hab.le)] using hi
  exact hu.2.2 D hD hDc a b hab hs

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.hasLocalBochnerSobolev {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u := by
  refine ⟨hu.1, ?_⟩
  intro D hD a b hab hc hs
  have hb : Bornology.IsBounded D :=
    (hc.isBounded.subset subset_closure).fst_of_prod (nonempty_Ioo.mpr hab)
  obtain ⟨z, hz, hzu⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := (hu.hasCoherentSpatialGradient.2 D hD a b hab hc hs)) hD hb)
  exact ⟨z, hz, by filter_upwards [hzu] with t ht; exact ht.1⟩

theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hu : PParabolic.IsWeakSupersolutionWith p U u G) :
    PParabolic.IsWeakSupersolution p U u := by
  exact ⟨hu.1.hasLocalBochnerSobolev, G, hu.1.hasCoherentSpatialGradient, hu.2⟩


/-- Residual representation retains the supplied physical gradient. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hu : PParabolic.IsWeakSupersolutionWith p U u G) :
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict U)) ∧
    ∃ μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) = ∫ z : U, φ.val z.val ∂μ := by
  obtain ⟨A, _hAm, _hAE, _hiA, huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU u hu.1.hasLocalBochnerSobolev
  obtain ⟨H, hH, _hiH, ⟨μ, hμ, _hμuniq⟩, _hext, _hlim⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_source_residual_measure p U hU u (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hu))
  have hG := hu.1.hasCoherentSpatialGradient
  have hAG := (huniq G hG.1 hG.2).2
  have hAH := (huniq H hH.1 hH.2).2
  refine ⟨fun φ => (hAG φ φ.property.1 φ.property.2.1 φ.property.2.2).1,
    μ, hμ.1, hμ.2.1, ?_⟩
  intro φ
  exact (hAG φ φ.property.1 φ.property.2.1 φ.property.2.2).2.2.symm.trans
    ((hAH φ φ.property.1 φ.property.2.1 φ.property.2.2).2.2.trans (hμ.2.2 φ))


private theorem map_translate_restrict {n : ℕ} (z0 : PParabolic.Space n × ℝ)
    (U : Set (PParabolic.Space n × ℝ)) :
    Measure.map (fun z => z0+z) (volume.restrict ((fun z => z0+z) ⁻¹' U)) =
      volume.restrict U := by
  have hglobal0 := PParabolic.Equation.LocalEnergy.Scaling.map_affineSpaceTime_restrict z0.1 z0.2
    zero_lt_one zero_lt_one univ univ
  simp only [preimage_univ, Measure.restrict_univ] at hglobal0
  have hfun : (fun z => z0+z) = PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime z0.1 z0.2 1 1 := by
    funext z
    cases z with
    | mk x t =>
      apply Prod.ext <;> simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
        PParabolic.Equation.LocalEnergy.Scaling.affineTime]
  have hglobal : Measure.map (fun z => z0+z) volume = volume := by
    rw [hfun]
    simpa only [one_pow, one_mul, inv_one, ENNReal.ofReal_one, one_smul,
      ← Measure.volume_eq_prod] using hglobal0
  have h := (Homeomorph.addLeft z0).toMeasurableEquiv.restrict_map volume U
  change (Measure.map (fun z => z0+z) volume).restrict U =
    Measure.map (fun z => z0+z) (volume.restrict ((fun z => z0+z) ⁻¹' U)) at h
  rw [← h, hglobal]

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.translate {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    (z0 : PParabolic.Space n × ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p ((fun z => z0+z) ⁻¹' U)
      (fun z => u (z0+z)) (fun z => G (z0+z)) := by
  let e := Homeomorph.addLeft z0
  have hm := Wiener.LocalEnergy.Weak.map_translate_restrict z0 U
  have hum : AEStronglyMeasurable (u ∘ e) (volume.restrict (e ⁻¹' U)) := by
    apply e.measurableEmbedding.aestronglyMeasurable_map_iff.mp
    change AEStronglyMeasurable u (Measure.map (fun z => z0+z)
      (volume.restrict ((fun z => z0+z) ⁻¹' U)))
    rw [hm]
    exact hu.1
  have hGm : AEStronglyMeasurable (G ∘ e) (volume.restrict (e ⁻¹' U)) := by
    apply e.measurableEmbedding.aestronglyMeasurable_map_iff.mp
    change AEStronglyMeasurable G (Measure.map (fun z => z0+z)
      (volume.restrict ((fun z => z0+z) ⁻¹' U)))
    rw [hm]
    exact hu.2.1
  refine ⟨hum, hGm, ?_⟩
  intro D hD hc a b hab hDU
  let ex := Homeomorph.addLeft z0.1
  have hc' : IsCompact (closure (ex '' D)) := by
    rw [← ex.image_closure]
    exact hc.image ex.continuous
  have hDU' : closure (ex '' D) ×ˢ Icc (z0.2+a) (z0.2+b) ⊆ U := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    rw [← ex.image_closure] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    have hs : t-z0.2 ∈ Icc a b := by
      constructor <;> linarith only [ht.1, ht.2]
    have hz := hDU (mk_mem_prod hy hs)
    change (z0.1+y,t) ∈ U
    change (z0.1+y,z0.2+(t-z0.2)) ∈ U at hz
    simpa only [add_sub_cancel] using hz
  have hE := hu.2.2 (ex '' D) (ex.isOpenMap _ hD) hc' (z0.2+a) (z0.2+b)
    (by linarith only [hab]) hDU'
  have hscaled := PParabolic.Equation.Internal.LocalEnergy.Scaling.hasEnergyOn_scaled hE z0.1 z0.2
    (R := 1) (T := 1) (K := 1) zero_lt_one zero_lt_one zero_lt_one
  have hpre : PParabolic.Equation.LocalEnergy.Scaling.affineSpace z0.1 1 ⁻¹' (ex '' D) = D := by
    have he : PParabolic.Equation.LocalEnergy.Scaling.affineSpace z0.1 1 = ex := by
      funext x
      simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpace, one_smul]
      rfl
    rw [he]
    exact ex.injective.preimage_image D
  have hval : PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue z0.1 z0.2 1 1 1 u = (fun z => u (z0+z)) := by
    funext z
    simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue, inv_one, one_smul, one_mul]
    rfl
  have hgrad : PParabolic.Equation.LocalEnergy.Scaling.scaledGradient z0.1 z0.2 1 1 1 G = (fun z => G (z0+z)) := by
    funext z
    simp only [PParabolic.Equation.LocalEnergy.Scaling.scaledGradient, div_one, one_smul, one_mul]
    rfl
  rw [hval,hgrad] at hscaled
  simpa only [hpre, add_sub_cancel_left, div_one] using hscaled

theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.translate {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (z0 : PParabolic.Space n × ℝ) :
    PParabolic.IsWeakSupersolutionWith p ((fun z => z0+z) ⁻¹' U)
      (fun z => u (z0+z)) (fun z => G (z0+z)) := by
  refine ⟨hu.1.translate z0, ?_⟩
  intro φ hφ
  let e := Homeomorph.addLeft z0
  let ψf := PParabolic.Equation.LocalEnergy.Scaling.pushedTest z0.1 z0.2 1 1 φ
  have he : ψf = φ.val ∘ e.symm := by
    funext z
    simp only [ψf, PParabolic.Equation.LocalEnergy.Scaling.pushedTest, inv_one, one_smul, div_one, Function.comp_apply]
    change φ.val (z.1-z0.1,z.2-z0.2) = φ.val (-z0+z)
    have hp : (z.1-z0.1,z.2-z0.2) = -z0+z := by
      apply Prod.ext
      · change z.1-z0.1 = -z0.1+z.1
        rw [sub_eq_add_neg, add_comm]
      · change z.2-z0.2 = -z0.2+z.2
        rw [sub_eq_add_neg, add_comm]
    exact congrArg φ.val hp
  have hψ : ψf ∈ PParabolic.Analysis.smoothTestSubmodule U := by
    refine ⟨φ.property.1.comp (by fun_prop), ?_, ?_⟩
    · rw [he]
      exact φ.property.2.1.comp_homeomorph e.symm
    · rw [he, tsupport_comp_eq_preimage]
      intro z hz
      have ht := φ.property.2.2 hz
      change e (e.symm z) ∈ U at ht
      simpa only [e.apply_symm_apply] using ht
  let ψ : PParabolic.Analysis.smoothTestSubmodule U := ⟨ψf,hψ⟩
  have hψnonneg : ∀ z, 0 ≤ ψ.val z := by
    intro z
    change 0 ≤ ψf z
    rw [he]
    exact hφ _
  have hp := hu.2 ψ hψnonneg
  have hint : (∫ z in ((fun z => z0+z) ⁻¹' U),
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u (z0+z)) (fun z => G (z0+z)) φ z) =
      ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z := by
    have hi := e.measurableEmbedding.integral_map
      (μ := volume.restrict (e ⁻¹' U)) (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ)
    change (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ y ∂Measure.map (fun z => z0+z)
      (volume.restrict ((fun z => z0+z) ⁻¹' U))) = _ at hi
    rw [Wiener.LocalEnergy.Weak.map_translate_restrict z0 U] at hi
    rw [hi]
    apply integral_congr_ae
    filter_upwards with z
    have hs := PParabolic.Equation.Internal.LocalEnergy.Scaling.weakIntegrand_scaled p z0.1 z0.2
      (R := 1) (T := 1) (K := 1) zero_lt_one zero_lt_one zero_lt_one
      (by simp) u G φ.property.1 z
    have hval : PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue z0.1 z0.2 1 1 1 u = (fun z => u (z0+z)) := by
      funext z
      simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue, inv_one, one_smul, one_mul]
      rfl
    have hgrad : PParabolic.Equation.LocalEnergy.Scaling.scaledGradient z0.1 z0.2 1 1 1 G = (fun z => G (z0+z)) := by
      funext z
      simp only [PParabolic.Equation.LocalEnergy.Scaling.scaledGradient, div_one, one_smul, one_mul]
      rfl
    rw [hval,hgrad] at hs
    have hfun : (fun y => z0+y) = PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime z0.1 z0.2 1 1 := by
      funext y
      cases y with
      | mk x t =>
        apply Prod.ext <;> simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
          PParabolic.Equation.LocalEnergy.Scaling.affineTime]
    have hpoint : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime z0.1 z0.2 1 1 z = e z := by
      change PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime z0.1 z0.2 1 1 z = z0+z
      exact (congrFun hfun z).symm
    have htest : ψf = PParabolic.Equation.LocalEnergy.Scaling.pushedTest z0.1 z0.2 1 1 φ := rfl
    have hs' : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u (z0+z)) (fun z => G (z0+z)) φ z =
        1 / 1 * PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (PParabolic.Equation.LocalEnergy.Scaling.pushedTest z0.1 z0.2 1 1 φ)
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime z0.1 z0.2 1 1 z) := by
      simpa only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime,
        div_one, one_mul, one_smul] using hs
    change PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u (z0+z)) (fun z => G (z0+z)) φ z =
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψf (e z)
    rw [htest]
    rw [hpoint] at hs'
    simpa only [div_one, inv_one, one_mul] using hs' 
  rw [hint]
  exact hp

/-- The level `max M 0 + 1` lower truncated energy controls the original raw
spatial gradient on any compact subset of a centered source cube. The cutoff,
all derivative bounds, and the resulting constant are fixed before the raw
supersolution is used. -/
private theorem Raw.IsWeakSupersolutionOn.uniform_gradient_bound_source_cube
    {n : ℕ} {p : PParabolic.Exponent} {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (M : ℝ) {R a b : ℝ} (hR : 0 < R) (hab : a < b)
    (hQ : closure {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Icc a b ⊆ U)
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K)
    (hKD : K ⊆ {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Ioo a b) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n},
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      (∀ᵐ z ∂volume.restrict U, u z ≤ M) →
      (∫⁻ z in K, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume) ≤ ENNReal.ofReal A := by
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
  let q : ℝ := max p.val 2
  let k : ℝ := max M 0 + 1
  have hq : max p.val 2 ≤ q := le_rfl
  have hq0 : 0 < q := p.pos.trans_le (le_max_left _ _)
  have hk : 0 < k := by dsimp [k]; positivity
  have hMk : M < k := by dsimp [k]; linarith [le_max_left M 0]
  have hopenD : IsOpen D := (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n) hR).1
  have hsourceOpen : IsOpen (D ×ˢ Ioo a b) := hopenD.prod isOpen_Ioo
  have hKD' : K ⊆ D ×ˢ Ioo a b := by simpa only [D] using hKD
  obtain ⟨ζ,hζ,hcζ,hsupp,h01,hnear⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hsourceOpen hKD'
  have hLipDiff : ContDiff ℝ 1 ζ := hζ.of_le (by simp)
  obtain ⟨L,hLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcζ hLipDiff (by simp)
  obtain ⟨C,hC,hEnergy⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_lower_truncated_energy_constant_extended_open_source p q hq
  have hQ' : D ×ˢ Ioo a b ⊆ U := by
    intro z hz
    exact hQ ⟨subset_closure hz.1, ⟨le_of_lt hz.2.1, le_of_lt hz.2.2⟩⟩
  have hμeq : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = volume.restrict (D ×ˢ Ioo a b) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hDbounded : Bornology.IsBounded D :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n) hR).2.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hμfinite : μ Set.univ < ⊤ := IsFiniteMeasure.measure_univ_lt_top
  have hgradBound : ∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ (n : ℝ) * (L : ℝ) := by
    intro z
    have hDf : ‖fderiv ℝ ζ z‖ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ hLip
    have hcoord (i : Fin n) : |fderiv ℝ ζ z (PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ))| ≤ (L : ℝ) := by
      have hdir : ‖(PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ))‖ ≤ 1 := by
        simp [PParabolic.FunctionSpaces.Internal.basisVec, Pi.norm_single]
      calc
        |fderiv ℝ ζ z (PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ))| =
            ‖fderiv ℝ ζ z (PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ))‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖fderiv ℝ ζ z‖ * ‖(PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ))‖ :=
            (fderiv ℝ ζ z).le_opNorm _
        _ ≤ (L : ℝ) * 1 := mul_le_mul hDf hdir (norm_nonneg _) (by positivity)
        _ = (L : ℝ) := by ring
    calc
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ =
          ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ ζ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))‖ := rfl
      _ ≤ ∑ i : Fin n, |fderiv ℝ ζ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)| :=
          PParabolic.FunctionSpaces.Internal.norm_ofVec_le_sum_abs _
      _ ≤ ∑ _i : Fin n, (L : ℝ) := Finset.sum_le_sum fun i _ => hcoord i
      _ = (n : ℝ) * (L : ℝ) := by simp
  have htimeBound : ∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ (L : ℝ) := by
    intro z
    have hDf : ‖fderiv ℝ ζ z‖ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ hLip
    have hdir : ‖((0 : PParabolic.Space n), (1 : ℝ))‖ ≤ 1 := by simp
    have ht' : ‖fderiv ℝ ζ z ((0 : PParabolic.Space n), (1 : ℝ))‖ ≤ (L : ℝ) := by
      calc
        ‖fderiv ℝ ζ z ((0 : PParabolic.Space n), (1 : ℝ))‖ ≤
            ‖fderiv ℝ ζ z‖ * ‖((0 : PParabolic.Space n), (1 : ℝ))‖ :=
          (fderiv ℝ ζ z).le_opNorm _
        _ ≤ (L : ℝ) * 1 := mul_le_mul hDf hdir (norm_nonneg _) (by positivity)
        _ = (L : ℝ) := by ring
    simpa only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, Real.norm_eq_abs] using ht'
  have hζ01 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1 := fun z => h01 z
  have hbottom : ∀ x, ζ (x,a) = 0 := by
    intro x
    by_contra hn
    have hs : (x,a) ∈ tsupport ζ := by
      change (x,a) ∈ closure (Function.support ζ)
      apply subset_closure
      change ζ (x,a) ≠ 0
      exact hn
    have hz := hsupp hs
    exact (not_lt_of_ge le_rfl) hz.2.1
  let B : ℝ := (k ^ p.val * ((n : ℝ) * (L : ℝ)) ^ p.val) + k^2*(L:ℝ)
  let A : ℝ := C * (B * (μ Set.univ).toReal)
  have hA0 : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg hC.le (mul_nonneg (by dsimp [B]; positivity) ENNReal.toReal_nonneg)
  have hscale : ENNReal.ofReal C * (ENNReal.ofReal B * μ Set.univ) =
      ENNReal.ofReal (C * (B * (μ Set.univ).toReal)) := by
    calc
      _ = ENNReal.ofReal C * (ENNReal.ofReal B * ENNReal.ofReal ((μ Set.univ).toReal)) := by
        rw [ENNReal.ofReal_toReal hμfinite.ne]
      _ = ENNReal.ofReal C * ENNReal.ofReal (B * (μ Set.univ).toReal) := by
        rw [← ENNReal.ofReal_mul (by dsimp [B]; positivity)]
      _ = ENNReal.ofReal (C * (B * (μ Set.univ).toReal)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
  have hspaceSupport : ∀ t ∈ Icc a b,
      tsupport (fun x => ζ (x,t)) ⊆ closure D := by
    intro t ht x hx
    have hx' : x ∈ closure (Function.support (fun y : PParabolic.Space n => ζ (y,t))) := by
      simpa only [tsupport] using hx
    apply closure_mono ?_ hx'
    intro y hy
    have hys : (y,t) ∈ tsupport ζ := by
      change (y,t) ∈ closure (Function.support ζ)
      apply subset_closure
      change ζ (y,t) ≠ 0
      exact hy
    exact (hsupp hys).1
  refine ⟨A,hA0,?_⟩
  intro u G hu h0 hM
  have hboundEnergy := hEnergy n U hU u G hu R a b k hR hab hQ' ζ L hLip hζ01
    hspaceSupport hbottom
  have hK1 : ∀ z ∈ K, ζ z = 1 := by
    intro z hz
    exact hnear.self_of_nhdsSet z hz
  have hKU : K ⊆ U := hKD'.trans hQ'
  have hactive : ∀ᵐ z ∂volume.restrict K, u z < k := by
    filter_upwards [hM.filter_mono (ae_mono (Measure.restrict_mono hKU le_rfl))] with z hz
    exact lt_of_le_of_lt hz hMk
  have hgradEq : (∫⁻ z in K, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume) =
      ∫⁻ z in K, ENNReal.ofReal
        (ζ z ^ q * ‖if u z < k then -G z else 0‖ ^ p.val) ∂volume := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hK.measurableSet, hactive] with z hz huK
    rw [if_pos huK, norm_neg, hK1 z hz]
    simp only [Real.one_rpow, one_mul]
  have hKtoDomain : ∫⁻ z in K, ENNReal.ofReal
        (ζ z ^ q * ‖if u z < k then -G z else 0‖ ^ p.val) ∂volume ≤
      ∫⁻ z in D ×ˢ Ioo a b, ENNReal.ofReal
        (ζ z ^ q * ‖if u z < k then -G z else 0‖ ^ p.val) ∂volume :=
    lintegral_mono_set hKD'
  have hterm : ∫⁻ z in D ×ˢ Ioo a b, ENNReal.ofReal
        (ζ z ^ q * ‖if u z < k then -G z else 0‖ ^ p.val) ∂volume ≤
      ENNReal.ofReal C * (∫⁻ z, ENNReal.ofReal
        ((max (k-u z) 0)^p.val*ζ z^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
          (max (k-u z) 0)^2*ζ z^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|) ∂μ) := by
    rw [← hμeq]
    have hsourceEstimate := hboundEnergy
    dsimp only [D, μ] at hsourceEstimate
    exact (le_add_of_nonneg_left bot_le).trans hsourceEstimate
  have hbounded : ∀ᵐ z ∂μ, 0 ≤ u z ∧ u z ≤ M := by
    rw [show μ = volume.restrict (D ×ˢ Ioo a b) from hμeq]
    have hsμ : volume.restrict (D ×ˢ Ioo a b) ≤ volume.restrict U :=
      Measure.restrict_mono hQ' le_rfl
    filter_upwards [h0.filter_mono (ae_mono hsμ), hM.filter_mono (ae_mono hsμ)] with z hz0 hzM
    exact ⟨hz0,hzM⟩
  have hgradpow : ∀ᵐ z ∂μ, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ^ p.val ≤ ((n : ℝ) * (L : ℝ)) ^ p.val := by
    filter_upwards with z
    have hb := hgradBound z
    exact Real.rpow_le_rpow (norm_nonneg _) hb (le_of_lt p.pos)
  have hzetap : ∀ z, ζ z ^ (q-p.val) ≤ 1 := by
    intro z
    exact Real.rpow_le_one (h01 z).1 (h01 z).2 (sub_nonneg.mpr ((le_max_left p.val 2)))
  have hzetaq : ∀ z, ζ z ^ (q-1) ≤ 1 := by
    intro z
    exact Real.rpow_le_one (h01 z).1 (h01 z).2
      (sub_nonneg.mpr (by dsimp [q]; exact le_trans (by norm_num) (le_max_right p.val 2)))
  have hcap : ∀ᵐ z ∂μ, 0 ≤ max (k-u z) 0 ∧ max (k-u z) 0 ≤ k := by
    filter_upwards [hbounded] with z hz
    constructor
    · exact le_max_right _ _
    · rw [max_eq_left (sub_nonneg.mpr (le_of_lt (lt_of_le_of_lt hz.2 hMk)))]
      linarith only [hz.1]
  have hWbound : ∀ᵐ z ∂μ,
      (max (k-u z) 0)^p.val*ζ z^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
       (max (k-u z) 0)^2*ζ z^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ B := by
    filter_upwards [hcap, hgradpow] with z hc hg
    have ht := htimeBound z
    have hpCap : (max (k-u z) 0)^p.val ≤ k^p.val :=
      Real.rpow_le_rpow hc.1 hc.2 (le_of_lt p.pos)
    have hpGrad : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val ≤ ((n : ℝ)*(L:ℝ))^p.val :=
      Real.rpow_le_rpow (norm_nonneg _) (hgradBound z) (le_of_lt p.pos)
    have hp0 : 0 ≤ (max (k-u z) 0)^p.val := Real.rpow_nonneg (le_max_right _ _) _
    have hpG0 : 0 ≤ ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val := Real.rpow_nonneg (norm_nonneg _) _
    have htime0 : 0 ≤ |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| := abs_nonneg _
    have htimecap : (max (k-u z) 0)^2 ≤ k^2 := by
      have hp := mul_nonneg (sub_nonneg.mpr hc.2) (add_nonneg hk.le hc.1)
      nlinarith only [hp]
    have hZp0 : 0 ≤ ζ z ^ (q-p.val) := Real.rpow_nonneg (h01 z).1 _
    have hZq0 : 0 ≤ ζ z ^ (q-1) := Real.rpow_nonneg (h01 z).1 _
    have hGp0 : 0 ≤ ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ^ p.val :=
      Real.rpow_nonneg (norm_nonneg _) _
    have hfirst : (max (k-u z) 0)^p.val * ζ z^(q-p.val) *
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val ≤ k^p.val * 1 * ((n:ℝ)*(L:ℝ))^p.val := by
      calc
        _ ≤ k^p.val * ζ z^(q-p.val) * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpCap hZp0) hGp0
        _ ≤ k^p.val * 1 * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hzetap z) (Real.rpow_nonneg (by positivity) _)) hGp0
        _ ≤ k^p.val * 1 * ((n:ℝ)*(L:ℝ))^p.val := by
          exact mul_le_mul_of_nonneg_left hpGrad (mul_nonneg (Real.rpow_nonneg (by positivity) _) (by norm_num))
    have hsecond : (max (k-u z) 0)^2 * ζ z^(q-1) * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤
        k^2 * 1 * (L:ℝ) := by
      calc
        _ ≤ k^2 * ζ z^(q-1) * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right htimecap hZq0) (abs_nonneg _)
        _ ≤ k^2 * 1 * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hzetaq z) (sq_nonneg k)) (abs_nonneg _)
        _ ≤ k^2 * 1 * (L:ℝ) :=
          mul_le_mul_of_nonneg_left (htimeBound z) (mul_nonneg (sq_nonneg k) (by norm_num))
    calc
      _ ≤ k^p.val * 1 * ((n:ℝ)*(L:ℝ))^p.val + k^2 * 1 * (L:ℝ) :=
        add_le_add hfirst hsecond
      _ = B := by dsimp [B]; ring
  have hlin : (∫⁻ z, ENNReal.ofReal
      ((max (k-u z) 0)^p.val*ζ z^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
        (max (k-u z) 0)^2*ζ z^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|) ∂μ) ≤
      ENNReal.ofReal B * μ Set.univ := by
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal B ∂μ :=
        lintegral_mono_ae (hWbound.mono fun z hz => ENNReal.ofReal_le_ofReal hz)
      _ = ENNReal.ofReal B * μ Set.univ := by rw [lintegral_const]
  calc
    _ = ∫⁻ z in K, ENNReal.ofReal
        (ζ z ^ q * ‖if u z < k then -G z else 0‖ ^ p.val) ∂volume := hgradEq
    _ ≤ ∫⁻ z in D ×ˢ Ioo a b, ENNReal.ofReal
        (ζ z ^ q * ‖if u z < k then -G z else 0‖ ^ p.val) ∂volume := hKtoDomain
    _ ≤ ENNReal.ofReal C * (∫⁻ z, ENNReal.ofReal
        ((max (k-u z) 0)^p.val*ζ z^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
          (max (k-u z) 0)^2*ζ z^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|) ∂μ) := hterm
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal B * μ Set.univ) :=
      mul_le_mul_of_nonneg_left hlin (by positivity)
    _ = ENNReal.ofReal (C * (B * (μ Set.univ).toReal)) := hscale

private theorem centered_cube_closure_coord_bound {n : ℕ} {R : ℝ} :
    ∀ x ∈ closure {x : PParabolic.Space n | ∀ i, |x i| < R}, ∀ i, |x i| ≤ R := by
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
  let C : Set (PParabolic.Space n) := {x | ∀ i, |x i| ≤ R}
  have hclosed : IsClosed C := by
    simp only [C, Set.ofPred_forall]
    exact isClosed_iInter fun i : Fin n =>
      isClosed_le ((continuous_apply i).abs) continuous_const
  have hsub : D ⊆ C := by
    intro x hx i
    exact (hx i).le
  have hcl : closure D ⊆ C := closure_minimal hsub hclosed
  intro x hx i
  exact hcl hx i

/-- A uniform raw-gradient bound on every compact subset of the original open
source. The finite cover is chosen from `U` and `K`; each summand comes from a
translated centered cube and the level-`max M 0 + 1` lower-truncated energy
estimate. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.uniform_gradient_bound_compact
    {n : ℕ} {p : PParabolic.Exponent} {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (M : ℝ) {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n},
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      (∀ᵐ z ∂volume.restrict U, u z ≤ M) →
      (∫⁻ z in K, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume) ≤ ENNReal.ofReal A := by
  classical
  choose D0 a0 b0 hD0 hc0 hab0 hQ0 hy using (PParabolic.Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder hU)
  have hspace (i : U) : i.val.1 ∈ D0 i := (hy i).1
  have htime (i : U) : i.val.2 ∈ Ioo (a0 i) (b0 i) := (hy i).2
  have hρ_exists (i : U) : ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball i.val.1 ρ ⊆ D0 i :=
    Metric.mem_nhds_iff.mp ((hD0 i).mem_nhds (hspace i))
  choose ρ hρ hball using hρ_exists
  let R (i : U) : ℝ := ρ i / 2
  let a (i : U) : ℝ := a0 i - i.val.2
  let b (i : U) : ℝ := b0 i - i.val.2
  let T (i : U) : ℝ := min (i.val.2-a0 i) (b0 i-i.val.2) / 2
  let r (i : U) : ℝ := min (R i) (T i) / 2
  have hR (i : U) : 0 < R i := by
    dsimp [R]
    exact div_pos (hρ i) (by norm_num)
  have hRltρ (i : U) : R i < ρ i := by dsimp [R]; linarith [hρ i]
  have hT (i : U) : 0 < T i := by
    dsimp [T]
    exact half_pos (lt_min (sub_pos.mpr (htime i).1) (sub_pos.mpr (htime i).2))
  have hr (i : U) : 0 < r i := by
    dsimp [r]
    exact div_pos (lt_min (hR i) (hT i)) (by norm_num)
  have hrR (i : U) : r i < R i := by
    dsimp [r]
    exact (half_lt_self (lt_min (hR i) (hT i))).trans_le (min_le_left _ _)
  have hrT (i : U) : r i ≤ T i := by
    dsimp [r]
    have hmin : 0 ≤ min (R i) (T i) := le_min (hR i).le (hT i).le
    exact (half_le_self hmin).trans (min_le_right _ _)
  have hTleft (i : U) : T i < i.val.2 - a0 i := by
    dsimp [T]
    have hp : 0 < i.val.2 - a0 i := sub_pos.mpr (htime i).1
    have hm := min_le_left (i.val.2 - a0 i) (b0 i - i.val.2)
    linarith
  have hTright (i : U) : T i < b0 i - i.val.2 := by
    dsimp [T]
    have hp : 0 < b0 i - i.val.2 := sub_pos.mpr (htime i).2
    have hm := min_le_right (i.val.2 - a0 i) (b0 i - i.val.2)
    linarith
  have hinnerTime (i : U) : Icc (-(T i)) (T i) ⊆ Ioo (a i) (b i) := by
    intro t ht
    constructor <;> dsimp [a,b] <;> linarith [ht.1, ht.2, hTleft i, hTright i]
  let e (i : U) := Homeomorph.addLeft i.val
  let Q (i : U) : Set (PParabolic.Space n × ℝ) :=
    {x : PParabolic.Space n | ∀ j, |x j| < R i} ×ˢ Ioo (a i) (b i)
  let E (i : U) : Set (PParabolic.Space n × ℝ) :=
    {x : PParabolic.Space n | ∀ j, |x j| < r i} ×ˢ Ioo (-(r i)) (r i)
  let V (i : U) : Set (PParabolic.Space n × ℝ) := e i '' E i
  have hQsource (i : U) : closure {x : PParabolic.Space n | ∀ j, |x j| < R i} ×ˢ Icc (a i) (b i) ⊆
      (fun z => i.val+z) ⁻¹' U := by
    intro z hz
    change i.val + z ∈ U
    have hcoord := Wiener.LocalEnergy.Weak.centered_cube_closure_coord_bound (R := R i) z.1 hz.1
    have hnorm : ‖z.1‖ ≤ R i := by
      apply (pi_norm_le_iff_of_nonneg (hR i).le).2
      intro j
      exact hcoord j
    have hdist : dist (i.val.1+z.1) i.val.1 < ρ i := by
      rw [dist_eq_norm]
      simpa only [add_sub_cancel_left] using hnorm.trans_lt (hRltρ i)
    have hx : i.val.1+z.1 ∈ D0 i := hball i (Metric.mem_ball.mpr hdist)
    have ht : i.val.2+z.2 ∈ Icc (a0 i) (b0 i) := by
      constructor <;> dsimp [a,b] at * <;> linarith [hz.2.1,hz.2.2]
    have hsource := hQ0 i (Set.mk_mem_prod (subset_closure hx) ht)
    exact hsource
  have hEinOpen (i : U) : IsOpen (E i) := by
    dsimp [E]
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (hR := hr i)).1.prod isOpen_Ioo
  have hEclosure (i : U) : closure (E i) =
      closure {x : PParabolic.Space n | ∀ j, |x j| < r i} ×ˢ Icc (-(r i)) (r i) := by
    dsimp [E]
    rw [closure_prod_eq, closure_Ioo (by linarith [hr i])]
  have hEcompact (i : U) : IsCompact (closure (E i)) := by
    rw [hEclosure i]
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (hR := hr i)).2.prod isCompact_Icc
  have hVopen (i : U) : IsOpen (V i) := (e i).isOpenMap _ (hEinOpen i)
  have hVclosure (i : U) : closure (V i) = e i '' closure (E i) := by
    rw [← (e i).image_closure]
  have hVcompact (i : U) : IsCompact (closure (V i)) := by
    rw [hVclosure i]
    exact (hEcompact i).image (e i).continuous
  have hcover : K ⊆ ⋃ i : U, V i := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hKU hz⟩, by
      let i : U := ⟨z,hKU hz⟩
      have hzero : (0 : PParabolic.Space n) ∈ {x | ∀ j, |x j| < r i} := by
        intro j
        simpa using hr i
      have htimezero : (0 : ℝ) ∈ Ioo (-(r i)) (r i) := by
        simp [hr i]
      have hEzero : ((0 : PParabolic.Space n), (0 : ℝ)) ∈ E i := Set.mk_mem_prod hzero htimezero
      have himage : e i ((0 : PParabolic.Space n), (0 : ℝ)) ∈ V i := Set.mem_image_of_mem (e i) hEzero
      simpa [V,E,e,Homeomorph.addLeft,i] using himage⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover V hVopen hcover
  let Kpatch (i : U) : Set (PParabolic.Space n × ℝ) := K ∩ closure (V i)
  have hpatchCompact (i : U) : IsCompact (Kpatch i) := hK.inter_right isClosed_closure
  have hpatchCover : K ⊆ ⋃ i ∈ s, Kpatch i := by
    intro z hz
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp (hs hz)
    refine mem_iUnion₂.mpr ⟨i,hi,⟨hz,?_⟩⟩
    exact subset_closure hzi
  have hlocal (i : U) : ∃ A : ℝ, 0 ≤ A ∧ ∀ {u : PParabolic.Space n × ℝ → ℝ}
      {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}, PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      (∀ᵐ z ∂volume.restrict U, u z ≤ M) →
      (∫⁻ z in Kpatch i, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume) ≤ ENNReal.ofReal A := by
    let z0 := i.val
    let Ui : Set (PParabolic.Space n × ℝ) := (fun z => z0+z) ⁻¹' U
    let Rloc := R i
    let aloc := a i
    let bloc := b i
    let Kl := (e i).symm '' Kpatch i
    have hUloc : IsOpen Ui := hU.preimage (by fun_prop)
    have hKloc : IsCompact Kl := (hpatchCompact i).image (e i).symm.continuous
    have hKlocSub : Kl ⊆ Q i := by
      rintro z ⟨w,hw,rfl⟩
      have hwV : w ∈ closure (V i) := hw.2
      rw [hVclosure i, hEclosure i] at hwV
      obtain ⟨v,hv,rfl⟩ := hwV
      have hvProd : v.1 ∈ closure {x : PParabolic.Space n | ∀ j, |x j| < r i} ∧
          v.2 ∈ Icc (-(r i)) (r i) := hv
      have hQv : v ∈ Q i := by
        constructor
        · intro j
          have hj := Wiener.LocalEnergy.Weak.centered_cube_closure_coord_bound (R := r i) v.1 hvProd.1 j
          exact hj.trans_lt (hrR i)
        · exact hinnerTime i ⟨le_trans (neg_le_neg (hrT i)) hvProd.2.1,
            le_trans hvProd.2.2 (hrT i)⟩
      simpa [Q] using hQv
    have hQloc : closure {x : PParabolic.Space n | ∀ j, |x j| < Rloc} ×ˢ Icc aloc bloc ⊆ Ui := by
      exact hQsource i
    obtain ⟨A,hA,hbound⟩ := Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.uniform_gradient_bound_source_cube
      hUloc M (hR i) (by dsimp [aloc,bloc]; exact sub_lt_sub_right (hab0 i) _)
      hQloc hKloc hKlocSub
    refine ⟨A,hA,?_⟩
    intro u G hu h0 hM
    have hpres : MeasurePreserving (fun z => z0+z) (volume.restrict Ui) (volume.restrict U) := by
      refine ⟨by fun_prop, ?_⟩
      exact Wiener.LocalEnergy.Weak.map_translate_restrict z0 U
    have h0loc : ∀ᵐ z ∂volume.restrict Ui, 0 ≤ u (z0+z) :=
      hpres.quasiMeasurePreserving.ae h0
    have hMloc : ∀ᵐ z ∂volume.restrict Ui, u (z0+z) ≤ M :=
      hpres.quasiMeasurePreserving.ae hM
    have hraw : PParabolic.IsWeakSupersolutionWith p Ui (fun z => u (z0+z)) (fun z => G (z0+z)) :=
      (PParabolic.IsWeakSupersolutionWith.Internal.translate (hu := hu) z0)
    have hpre : Kl = (fun z => z0+z) ⁻¹' Kpatch i := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        simpa [z0,e,Homeomorph.addLeft] using hw
      · intro hz
        exact ⟨z0+z,hz,by simp [z0,e,Homeomorph.addLeft]⟩
    have hmap := Wiener.LocalEnergy.Weak.map_translate_restrict z0 (Kpatch i)
    rw [← hpre] at hmap
    have hf : MeasurableEmbedding (fun z => z0+z) := by
      convert (Homeomorph.addLeft z0).measurableEmbedding using 1
      funext z
      simp [Homeomorph.addLeft]
    have htrans : (∫⁻ z in Kpatch i, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume) =
        ∫⁻ z in Kl, ENNReal.ofReal (‖G (z0+z)‖ ^ p.val) ∂volume := by
      calc
        _ = ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume.restrict (Kpatch i) := rfl
        _ = ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val)
            ∂Measure.map (fun z => z0+z) (volume.restrict Kl) := by rw [← hmap]
        _ = ∫⁻ z in Kl, ENNReal.ofReal (‖G (z0+z)‖ ^ p.val) ∂volume := by
          rw [hf.lintegral_map]
    exact htrans ▸ hbound hraw h0loc hMloc
  choose A hA0 hAbound using hlocal
  let Atotal : ℝ := ∑ i ∈ s, A i
  have hAtotal : 0 ≤ Atotal := Finset.sum_nonneg fun i hi => hA0 i
  have hsumReal : (∑ i ∈ s, ENNReal.ofReal (A i)) = ENNReal.ofReal Atotal := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => hA0 i)]
  refine ⟨Atotal,hAtotal,?_⟩
  intro u G hu h0 hM
  have hunionbound (t : Finset U) :
      (∫⁻ z in ⋃ i ∈ t, Kpatch i, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume) ≤
        ∑ i ∈ t, ∫⁻ z in Kpatch i, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.set_biUnion_insert]
      calc
        _ ≤ (∫⁻ z in Kpatch i, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume) +
            (∫⁻ z in ⋃ j ∈ t, Kpatch j, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume) :=
          lintegral_union_le _ _ _
        _ ≤ (∫⁻ z in Kpatch i, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume) +
            ∑ j ∈ t, ∫⁻ z in Kpatch j, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume :=
          add_le_add_right ih _
        _ = ∑ j ∈ insert i t, ∫⁻ z in Kpatch j, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume := by
          simp [hi]
  have hsum : (∫⁻ z in K, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume) ≤
      ∑ i ∈ s, ENNReal.ofReal (A i) := by
    calc
      _ ≤ ∫⁻ z in ⋃ i ∈ s, Kpatch i, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume :=
        lintegral_mono_set hpatchCover
      _ ≤ ∑ i ∈ s, ∫⁻ z in Kpatch i, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume := hunionbound s
      _ ≤ ∑ i ∈ s, ENNReal.ofReal (A i) := Finset.sum_le_sum fun i hi => hAbound i hu h0 hM
  exact hsumReal ▸ hsum



private theorem rpow_pred_le_one_add_rpow {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) :
    x ^ (p - 1) ≤ 1 + x ^ p := by
  by_cases hx1 : x ≤ 1
  · calc
      x ^ (p - 1) ≤ 1 := Real.rpow_le_one hx hx1 (by linarith)
      _ ≤ 1 + x ^ p := le_add_of_nonneg_right (Real.rpow_nonneg hx _)
  · have h1x : 1 ≤ x := le_of_not_ge hx1
    calc
      x ^ (p - 1) ≤ x ^ p := Real.rpow_le_rpow_of_exponent_le h1x (by linarith)
      _ ≤ 1 + x ^ p := le_add_of_nonneg_left (show 0 ≤ (1 : ℝ) by norm_num)

private theorem restricted_smoothTest_integrable {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    (μ : Measure U) [IsLocallyFiniteMeasure μ] (φ : PParabolic.Analysis.smoothTestSubmodule U) :
    Integrable (fun z : U => φ.val z.val) μ :=
  PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest μ φ

/-- The original-gradient representing measure has uniformly bounded mass on
any fixed compact subset. The cutoff and the finite energy constant are chosen
before the raw solution and its gradient are quantified. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.uniform_original_gradient_source_mass_compact
    {n : ℕ} {p : PParabolic.Exponent} {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (M : ℝ) {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n},
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      (∀ᵐ z ∂volume.restrict U, u z ≤ M) →
      ∃ μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) = ∫ z : U, φ.val z.val ∂μ) ∧
        μ (Subtype.val ⁻¹' K) ≤ ENNReal.ofReal B := by
  classical
  obtain ⟨χ, hχ, hcχ, hχU, hχ01, hχK⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hU hKU
  have hχC1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  obtain ⟨L, hLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcχ hχC1 (by simp)
  let S : Set (PParabolic.Space n × ℝ) := tsupport χ
  have hScompact : IsCompact S := hcχ
  have hSU : S ⊆ U := hχU
  obtain ⟨A, hA, hEnergy⟩ :=
    PParabolic.IsWeakSupersolutionWith.Internal.uniform_gradient_bound_compact (p := p) hU M hScompact hSU
  have hV : 0 ≤ ∫ z in S, (1 : ℝ) ∂volume := integral_nonneg (fun _ => zero_le_one)
  let V : ℝ := ∫ z in S, (1 : ℝ) ∂volume
  have hV0 : 0 ≤ V := hV
  let C0 : ℝ := max M 0 * (L : ℝ)
  let C1 : ℝ := (n : ℝ) * (L : ℝ)
  have hC0 : 0 ≤ C0 := mul_nonneg (le_max_right _ _) (L.coe_nonneg)
  have hC1 : 0 ≤ C1 := mul_nonneg (Nat.cast_nonneg _) (L.coe_nonneg)
  let B : ℝ := C0 * V + C1 * (V + A)
  have hB : 0 ≤ B := add_nonneg (mul_nonneg hC0 hV0)
    (mul_nonneg hC1 (add_nonneg hV0 hA))
  refine ⟨B, hB, ?_⟩
  intro u G hu h0 hM
  obtain ⟨hIntegrable, μ, hμloc, hμreg, hrepr⟩ :=
    (PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := hu) hU)
  let φ : PParabolic.Analysis.smoothTestSubmodule U := ⟨χ, hχ, hcχ, hχU⟩
  let f : C_c(U, ℝ) := PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest φ
  let E : Set U := Subtype.val ⁻¹' K
  have hEcompact : IsCompact E :=
    (Topology.IsEmbedding.subtypeVal).isInducing.isCompact_preimage' hK
      (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hKU)
  have hfint : Integrable (fun z : U => f z) μ := by
    change Integrable (fun z : U => φ.val z.val) μ
    exact @Wiener.LocalEnergy.Weak.restricted_smoothTest_integrable n U μ hμloc φ
  have hfnonneg : 0 ≤ᵐ[μ] fun z : U => f z :=
    Eventually.of_forall (fun z => (hχ01 z.val).1)
  have hfone : ∀ z : U, z ∈ E → 1 ≤ f z := by
    intro z hz
    change 1 ≤ χ z.val
    rw [hχK.self_of_nhdsSet z.val hz]
  have hmass := hfint.measure_le_integral hfnonneg hfone
  have hsource_eq :
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ z) = ∫ z in S, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ z ∂volume := by
    calc
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ z) =
          ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ z ∂volume := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G χ (fun hm => hz (hχU hm))
      _ = ∫ z in S, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ z ∂volume := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G χ hz
  have hrepχ :
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ z) = ∫ z : U, f z ∂μ := by
    simpa only [φ, f, PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest_apply] using hrepr φ
  have hgradEnergy := hEnergy hu h0 hM
  have hGpow : Integrable (fun z => ‖G z‖ ^ p.val) (volume.restrict S) :=
    hu.1.integrable_gradient_power_compact hU hScompact hSU
  have hGpow0 : ∀ᵐ z ∂volume.restrict S, 0 ≤ ‖G z‖ ^ p.val :=
    Eventually.of_forall (fun z => Real.rpow_nonneg (norm_nonneg _) _)
  have hGpowReal : ENNReal.ofReal (∫ z in S, ‖G z‖ ^ p.val ∂volume) =
      ∫⁻ z in S, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume :=
    ofReal_integral_eq_lintegral_ofReal hGpow hGpow0
  have hGpowLe : (∫ z in S, ‖G z‖ ^ p.val ∂volume) ≤ A := by
    apply (ENNReal.ofReal_le_ofReal_iff hA).mp
    rw [hGpowReal]
    exact hgradEnergy
  let : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr hScompact.measure_lt_top.ne
  have hIχ : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ) (volume.restrict U) := hIntegrable φ
  have hIχS : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ) (volume.restrict S) :=
    hIχ.mono_measure (Measure.restrict_mono hSU le_rfl)
  have h0S : ∀ᵐ z ∂volume.restrict S, 0 ≤ u z :=
    ae_mono (Measure.restrict_mono hSU le_rfl) h0
  have hMS : ∀ᵐ z ∂volume.restrict S, u z ≤ M :=
    ae_mono (Measure.restrict_mono hSU le_rfl) hM
  have hLipDeriv (z : PParabolic.Space n × ℝ) : ‖fderiv ℝ χ z‖ ≤ (L : ℝ) :=
    norm_fderiv_le_of_lipschitz ℝ hLip
  have htime : ∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ z| ≤ (L : ℝ) := by
    intro z
    have hdir : ‖((0 : PParabolic.Space n), (1 : ℝ))‖ ≤ 1 := by simp
    have ht : ‖fderiv ℝ χ z ((0 : PParabolic.Space n), (1 : ℝ))‖ ≤ (L : ℝ) := by
      calc
        _ ≤ ‖fderiv ℝ χ z‖ * ‖((0 : PParabolic.Space n), (1 : ℝ))‖ :=
          (fderiv ℝ χ z).le_opNorm _
        _ ≤ (L : ℝ) * 1 := mul_le_mul (hLipDeriv z) hdir (norm_nonneg _) (L.coe_nonneg)
        _ = (L : ℝ) := by ring
    simpa only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, Real.norm_eq_abs] using ht
  have hgrad : ∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z‖ ≤ (n : ℝ) * (L : ℝ) := by
    intro z
    have hcoord (i : Fin n) : |fderiv ℝ χ z (PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ))| ≤ (L : ℝ) := by
      have hdir : ‖(PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ))‖ ≤ 1 := by simp [PParabolic.FunctionSpaces.Internal.basisVec, Pi.norm_single]
      calc
        |fderiv ℝ χ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)| =
            ‖fderiv ℝ χ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖fderiv ℝ χ z‖ * ‖(PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ))‖ :=
            (fderiv ℝ χ z).le_opNorm _
        _ ≤ (L : ℝ) * 1 := mul_le_mul (hLipDeriv z) hdir (norm_nonneg _) (L.coe_nonneg)
        _ = (L : ℝ) := by ring
    calc
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z‖ =
          ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ χ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))‖ := rfl
      _ ≤ ∑ i : Fin n, |fderiv ℝ χ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)| := PParabolic.FunctionSpaces.Internal.norm_ofVec_le_sum_abs _
      _ ≤ ∑ _i : Fin n, (L : ℝ) := Finset.sum_le_sum fun i _ => hcoord i
      _ = (n : ℝ) * (L : ℝ) := by simp
  let H : PParabolic.Space n × ℝ → ℝ := fun z => C0 + C1 * (1 + ‖G z‖ ^ p.val)
  have hOneInt : Integrable (fun z : PParabolic.Space n × ℝ => 1 + ‖G z‖ ^ p.val)
      (volume.restrict S) := (integrable_const (1 : ℝ)).add hGpow
  have hC1Int : Integrable (fun z : PParabolic.Space n × ℝ => C1 * (1 + ‖G z‖ ^ p.val))
      (volume.restrict S) := hOneInt.const_mul C1
  have hC0Int : Integrable (fun _ : PParabolic.Space n × ℝ => C0) (volume.restrict S) :=
    integrable_const C0
  have hHintegrable : Integrable H (volume.restrict S) := by
    change Integrable (fun z => C0 + C1 * (1 + ‖G z‖ ^ p.val)) (volume.restrict S)
    exact hC0Int.add hC1Int
  have hpoint : ∀ᵐ z ∂volume.restrict S,
      |PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ z| ≤ H z := by
    filter_upwards [h0S, hMS] with z hz0 hzM
    have huabs : |u z| ≤ max M 0 := by
      rw [abs_le]
      exact ⟨(neg_nonpos.mpr (le_max_right M 0)).trans hz0,
        hzM.trans (le_max_left _ _)⟩
    have hflux : ‖PParabolic.Equation.pFlux p (G z)‖ ≤ 1 + ‖G z‖ ^ p.val := by
      rw [PParabolic.Equation.Internal.norm_pFlux]
      exact Wiener.LocalEnergy.Weak.rpow_pred_le_one_add_rpow p.one_lt (norm_nonneg _)
    have hinner : |inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z)| ≤
        (1 + ‖G z‖ ^ p.val) * ((n : ℝ) * (L : ℝ)) := by
      calc
        _ ≤ ‖PParabolic.Equation.pFlux p (G z)‖ * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z‖ := abs_real_inner_le_norm _ _
        _ ≤ (1 + ‖G z‖ ^ p.val) * ((n : ℝ) * (L : ℝ)) :=
          mul_le_mul hflux (hgrad z) (norm_nonneg _) (by positivity)
    calc
      _ ≤ |-(u z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ z| +
          |inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z)| := abs_add_le _ _
      _ ≤ (max M 0) * (L : ℝ) +
          (1 + ‖G z‖ ^ p.val) * ((n : ℝ) * (L : ℝ)) := by
        apply add_le_add
        · rw [abs_mul, abs_neg]
          exact mul_le_mul huabs (htime z) (abs_nonneg _) (le_max_right M 0)
        · exact hinner
      _ = H z := by dsimp [H,C0,C1]; ring
  have hRHS :
      (∫ z in S, H z ∂volume) ≤ B := by
    dsimp [H, B]
    have hbase : (∫ z in S, C0 ∂volume) = C0 * V := by
      calc
        _ = volume.real S * C0 := by simp
        _ = C0 * V := by simp [V]; ring
    have hOnePlus :
        (∫ z in S, 1 + ‖G z‖ ^ p.val ∂volume) =
          V + ∫ z in S, ‖G z‖ ^ p.val ∂volume := by
      rw [integral_add (integrable_const (1 : ℝ)) hGpow]
    have hpowterm : (∫ z in S, C1 * (1 + ‖G z‖ ^ p.val) ∂volume) ≤
        C1 * (V + A) := by
      calc
        _ = C1 * ∫ z in S, 1 + ‖G z‖ ^ p.val ∂volume := by rw [integral_const_mul]
        _ = C1 * (V + ∫ z in S, ‖G z‖ ^ p.val ∂volume) := by rw [hOnePlus]
        _ ≤ C1 * (V + A) := by
          apply mul_le_mul_of_nonneg_left _ hC1
          linarith only [hGpowLe]
    calc
      (∫ z in S, H z ∂volume) =
          (∫ z in S, C0 ∂volume) +
            (∫ z in S, C1 * (1 + ‖G z‖ ^ p.val) ∂volume) := by
        change (∫ z in S, (fun z => C0 + C1 * (1 + ‖G z‖ ^ p.val)) z ∂volume) = _
        rw [integral_add hC0Int hC1Int]
      _ = C0 * V + ∫ z in S, C1 * (1 + ‖G z‖ ^ p.val) ∂volume := by rw [hbase]
      _ ≤ C0 * V + C1 * (V + A) := add_le_add_right hpowterm (C0 * V)
  have hsourcele :
      (∫ z in S, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ z ∂volume) ≤ B := by
    calc
      _ ≤ |∫ z in S, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ z ∂volume| := le_abs_self _
      _ ≤ ∫ z in S, |PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ z| ∂volume := by
        have hh := norm_integral_le_integral_norm
          (μ := volume.restrict S) (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ)
        simpa only [Real.norm_eq_abs] using hh
      _ ≤ ∫ z in S, H z ∂volume :=
        integral_mono_ae hIχS.norm hHintegrable hpoint
      _ ≤ B := hRHS
  have hfbound : (∫ z : U, f z ∂μ) ≤ B := by
    calc
      _ = ∫ z in S, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ z ∂volume := hrepχ.symm.trans hsource_eq
      _ ≤ B := hsourcele
  have hmassbound : μ E ≤ ENNReal.ofReal B :=
    hmass.trans (ENNReal.ofReal_le_ofReal hfbound)
  exact ⟨μ, hμloc, hμreg, hrepr, hmassbound⟩

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Set MeasureTheory
open scoped ENNReal
/-- A single fixed constant controls both the original gradient energy and
the mass of its original-gradient representing measure on the compact set. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.uniform_original_gradient_energy_and_source_mass_compact
    {n : ℕ} {p : PParabolic.Exponent} {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (M : ℝ) {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n},
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      (∀ᵐ z ∂volume.restrict U, u z ≤ M) →
      (∫⁻ z in K, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume) ≤ ENNReal.ofReal A ∧
      ∃ μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) = ∫ z : U, φ.val z.val ∂μ) ∧
        μ (Subtype.val ⁻¹' K) ≤ ENNReal.ofReal A := by
  obtain ⟨A, hA, hEnergy⟩ :=
    PParabolic.IsWeakSupersolutionWith.Internal.uniform_gradient_bound_compact (p := p) hU M hK hKU
  obtain ⟨B, hB, hMass⟩ :=
    PParabolic.IsWeakSupersolutionWith.Internal.uniform_original_gradient_source_mass_compact (p := p) hU M hK hKU
  refine ⟨max A B, le_max_of_le_left hA, ?_⟩
  intro u G hu h0 hM
  have hE := hEnergy hu h0 hM
  obtain ⟨μ, hμloc, hμreg, hrepr, hμmass⟩ := hMass hu h0 hM
  refine ⟨hE.trans (ENNReal.ofReal_le_ofReal (le_max_left A B)), μ,
    hμloc, hμreg, hrepr, ?_⟩
  exact hμmass.trans (ENNReal.ofReal_le_ofReal (le_max_right A B))

end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Raw
/-- Forward time average of the original scalar representative. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage {n : ℕ} (u : PParabolic.Space n × ℝ → ℝ)
    (h : ℝ) (y : PParabolic.Space n × ℝ) : ℝ :=
  h⁻¹ * ∫ s in (0 : ℝ)..h, u (y.1, y.2 + s)

/-- Forward time average of the original designated gradient or flux. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage {n : ℕ} (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (h : ℝ) (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  h⁻¹ • ∫ s in (0 : ℝ)..h, G (y.1, y.2 + s)

/-- Literal integrated fixed-h testing expression, after temporal integration by parts. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceAveragedCutoffAction {n : ℕ} (p : PParabolic.Exponent)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (η : PParabolic.Space n × ℝ → ℝ) (M h : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ y, (M - PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)^2 *
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z => (η z) ^ p.val) y) +
  ∫ y, inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage (fun z => PParabolic.Equation.pFlux p (G z)) h y)
    (-(η y ^ p.val) • PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y +
      (p.val * η y ^ (p.val - 1) * (M - PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)) •
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)

/-- Choice of the energy cutoff from the original compact set, before the solution. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.exists_uniform_local_energy_cutoff {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (K : Set (PParabolic.Space n × ℝ)) (_hK : IsCompact K) (_hKU : K ⊆ U)
    (M : ℝ) (_hM : 0 ≤ M) :
    ∃ (C : ℝ) (η : PParabolic.Analysis.smoothTestSubmodule U), 0 < C ∧
      (∀ y, η.val y ∈ Icc 0 1) ∧ (∀ᶠ y in 𝓝ˢ K, η.val y = 1) ∧
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ y ∂volume.restrict U, u y ∈ Icc 0 M) →
      (∫⁻ y, ENNReal.ofReal (η.val y ^ p.val * ‖G y‖ ^ p.val)) ≤ ENNReal.ofReal C := by
  classical
  obtain ⟨η, hη, hcη, hsη, hη01, hηK⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff _hK _hU _hKU
  let S : Set (PParabolic.Space n × ℝ) := tsupport η
  obtain ⟨A, hA, hgradient⟩ :=
    PParabolic.IsWeakSupersolutionWith.Internal.uniform_gradient_bound_compact
      (p := p) _hU M hcη hsη
  let ζ : PParabolic.Analysis.smoothTestSubmodule U := ⟨η, hη, hcη, hsη⟩
  have hweighted {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
      (hη01' : ∀ y, η y ∈ Icc 0 1) :
      (∫⁻ y, ENNReal.ofReal (η y ^ p.val * ‖G y‖ ^ p.val)) ≤
        ∫⁻ y in S, ENNReal.ofReal (‖G y‖ ^ p.val) := by
    have hpoint : ∀ y, ENNReal.ofReal (η y ^ p.val * ‖G y‖ ^ p.val) ≤
        S.indicator (fun z => ENNReal.ofReal (‖G z‖ ^ p.val)) y := by
      intro y
      by_cases hy : y ∈ S
      · rw [Set.indicator_of_mem hy]
        apply ENNReal.ofReal_le_ofReal
        have heta := hη01' y
        have hp : η y ^ p.val ≤ 1 := Real.rpow_le_one heta.1 heta.2 p.pos.le
        have hG : 0 ≤ ‖G y‖ ^ p.val := Real.rpow_nonneg (norm_nonneg _) _
        calc
          η y ^ p.val * ‖G y‖ ^ p.val ≤ 1 * ‖G y‖ ^ p.val := mul_le_mul_of_nonneg_right hp hG
          _ = ‖G y‖ ^ p.val := one_mul _
      · have hηzero : η y = 0 := by
          by_contra hne
          have hys : y ∈ Function.support η := Function.mem_support.mpr hne
          exact hy ((subset_tsupport η) hys)
        simp [Set.indicator, hy, hηzero, Real.zero_rpow, ne_of_gt p.pos]
    calc
      _ ≤ ∫⁻ y, S.indicator (fun z => ENNReal.ofReal (‖G z‖ ^ p.val)) y ∂volume :=
        lintegral_mono hpoint
      _ = ∫⁻ y in S, ENNReal.ofReal (‖G y‖ ^ p.val) := by
        rw [← lintegral_indicator hcη.measurableSet]
  refine ⟨A + 1, ζ, by linarith, hη01, hηK, ?_⟩
  intro u G hu hbound
  have h0 : ∀ᵐ y ∂volume.restrict U, 0 ≤ u y := hbound.mono (fun y hy => hy.1)
  have hM : ∀ᵐ y ∂volume.restrict U, u y ≤ M := hbound.mono (fun y hy => hy.2)
  calc
    _ ≤ ∫⁻ y in S, ENNReal.ofReal (‖G y‖ ^ p.val) := hweighted hη01
    _ ≤ ENNReal.ofReal A := hgradient hu h0 hM
    _ ≤ ENNReal.ofReal (A + 1) := ENNReal.ofReal_le_ofReal (by linarith)

/-- Whole local energy and mass conclusion on every original compact subset. -/
private theorem exists_uniform_local_energy_and_source_bound {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (K : Set (PParabolic.Space n × ℝ)) (_hK : IsCompact K) (_hKU : K ⊆ U)
    (M : ℝ) (_hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ y ∂volume.restrict U, u y ∈ Icc 0 M) →
      ∃ μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict U) ∧
          Integrable (fun y : U => φ.val y.val) μ ∧
          (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) = ∫ y : U, φ.val y.val ∂μ) ∧
        (∫⁻ y in K, ENNReal.ofReal (‖G y‖ ^ p.val)) + μ {y : U | y.val ∈ K}
          ≤ ENNReal.ofReal C := by
  classical
  obtain ⟨A, hA, huniform⟩ :=
    PParabolic.IsWeakSupersolutionWith.Internal.uniform_original_gradient_energy_and_source_mass_compact
      (p := p) _hU M _hK _hKU
  have hApos : 0 < 2 * A + 1 := by linarith
  refine ⟨2 * A + 1, hApos, ?_⟩
  intro u G hu hbound
  have hu0 : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z :=
    hbound.mono (fun z hz => hz.1)
  have huM : ∀ᵐ z ∂volume.restrict U, u z ≤ M :=
    hbound.mono (fun z hz => hz.2)
  obtain ⟨henergy, hsource⟩ := huniform hu hu0 huM
  obtain ⟨μ, hμloc, hμreg, hrepr, hmass⟩ := hsource
  have hintegrable : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict U) :=
    ((PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := hu) _hU)).1
  refine ⟨μ, hμloc, hμreg, ?_, ?_⟩
  · intro φ
    exact ⟨hintegrable φ,
      @restricted_smoothTest_integrable n U μ hμloc φ, hrepr φ⟩
  · calc
      (∫⁻ y in K, ENNReal.ofReal (‖G y‖ ^ p.val)) + μ {y : U | y.val ∈ K}
          ≤ ENNReal.ofReal A + ENNReal.ofReal A := add_le_add henergy hmass
      _ = ENNReal.ofReal (A + A) := by rw [← ENNReal.ofReal_add hA hA]
      _ ≤ ENNReal.ofReal (2 * A + 1) := ENNReal.ofReal_le_ofReal (by linarith)

end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Weak.Raw

/-- The cutoff action is controlled by the original source mass estimate and
Hölder's inequality for the flux term. -/
private theorem exists_uniform_local_source_cutoff_bound {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (K : Set (PParabolic.Space n × ℝ)) (_hK : IsCompact K) (_hKU : K ⊆ U)
    (M : ℝ) (_hM : 0 ≤ M) :
    ∃ (C : ℝ) (ζ : PParabolic.Analysis.smoothTestSubmodule U), 0 < C ∧
      (∀ y, ζ.val y ∈ Icc 0 1) ∧ (∀ᶠ y in 𝓝ˢ K, ζ.val y = 1) ∧
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ y ∂volume.restrict U, u y ∈ Icc 0 M) →
      ∃ μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict U) ∧
          Integrable (fun y : U => φ.val y.val) μ ∧
          (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) = ∫ y : U, φ.val y.val ∂μ) ∧
        MemLp G p.q (volume.restrict (tsupport ζ.val)) ∧
        μ {y : U | y.val ∈ K} ≤ ENNReal.ofReal (∫ y : U, ζ.val y.val ∂μ) ∧
        (∫ y : U, ζ.val y.val ∂μ) ≤
          M * (∫ y, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ.val y|) +
          (eLpNorm G p.q (volume.restrict (tsupport ζ.val))).toReal ^ (p.val - 1) *
          (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ.val) p.q volume).toReal ∧
        (∫⁻ y in tsupport ζ.val, ENNReal.ofReal (‖G y‖ ^ p.val)) ≤ ENNReal.ofReal C ∧
        (∫⁻ y in K, ENNReal.ofReal (‖G y‖ ^ p.val)) + μ {y : U | y.val ∈ K}
          ≤ ENNReal.ofReal C := by
  classical
  obtain ⟨χ, hχ, hcχ, hχU, hχ01, hχK⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff _hK _hU _hKU
  let S : Set (PParabolic.Space n × ℝ) := tsupport χ
  have hScompact : IsCompact S := hcχ
  have hSU : S ⊆ U := hχU
  have hKsubS : K ⊆ S := by
    intro y hy
    have hyone : χ y = 1 := hχK.self_of_nhdsSet y hy
    exact (subset_tsupport χ) (Function.mem_support.mpr (by linarith))
  obtain ⟨A, hA, hEnergy⟩ :=
    PParabolic.IsWeakSupersolutionWith.Internal.uniform_gradient_bound_compact (p := p) _hU M hScompact hSU
  obtain ⟨B, hB, hMass⟩ :=
    PParabolic.IsWeakSupersolutionWith.Internal.uniform_original_gradient_source_mass_compact
      (p := p) _hU M _hK _hKU
  let ζ : PParabolic.Analysis.smoothTestSubmodule U := ⟨χ, hχ, hcχ, hχU⟩
  let C : ℝ := A + B + 1
  have hCpos : 0 < C := by dsimp [C]; linarith
  refine ⟨C, ζ, hCpos, hχ01, hχK, ?_⟩
  intro u G hu hbound
  have h0 : ∀ᵐ y ∂volume.restrict U, 0 ≤ u y := hbound.mono (fun y hy => hy.1)
  have hM : ∀ᵐ y ∂volume.restrict U, u y ≤ M := hbound.mono (fun y hy => hy.2)
  have hE := hEnergy hu h0 hM
  obtain ⟨μ, hμloc, hμreg, hrepr, hmass⟩ := hMass hu h0 hM
  have hIntegrable : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict U) :=
    ((PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := hu) _hU)).1
  have hrepr' : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) = ∫ y : U, φ.val y.val ∂μ := hrepr
  have hζintegrable : Integrable (fun y : U => ζ.val y.val) μ :=
    @restricted_smoothTest_integrable n U μ hμloc ζ
  have hKcompact : IsCompact (Subtype.val ⁻¹' K : Set U) :=
    (Topology.IsEmbedding.subtypeVal).isInducing.isCompact_preimage' _hK
      (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using _hKU)
  have hζnonneg : 0 ≤ᵐ[μ] fun y : U => ζ.val y.val :=
    Eventually.of_forall fun y => (hχ01 y.val).1
  have hζone : ∀ y : U, y ∈ Subtype.val ⁻¹' K → 1 ≤ ζ.val y.val := by
    intro y hy
    change 1 ≤ χ y.val
    rw [hχK.self_of_nhdsSet y.val hy]
  have hmassCutoff : μ (Subtype.val ⁻¹' K) ≤ ENNReal.ofReal (∫ y : U, ζ.val y.val ∂μ) :=
    hζintegrable.measure_le_integral hζnonneg hζone
  have hsourceEq :
      (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ y) =
        ∫ y in S, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ y ∂volume := by
    calc
      _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ y ∂volume := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G χ (fun hm => hy (hχU hm))
      _ = ∫ y in S, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ y ∂volume := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G χ hy
  have hsourceRep :
      (∫ y : U, ζ.val y.val ∂μ) = ∫ y in S, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ y ∂volume := by
    calc
      _ = ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ y := (hrepr' ζ).symm
      _ = _ := hsourceEq
  have hlocal := hu.1.memLp_compact _hU hScompact hSU
  have hGmem : MemLp G p.q (volume.restrict S) := hlocal.2
  have huMem : MemLp u p.q (volume.restrict S) := hlocal.1
  have hgradGlobal : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient ζ.property.1 ζ.property.2.1 p.q volume
  have hgradS : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q (volume.restrict S) := hgradGlobal.restrict S
  have htimeConjGlobal : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ) (ENNReal.ofReal p.conjugate) volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative ζ.property.1 ζ.property.2.1 (ENNReal.ofReal p.conjugate) volume
  have htimeConjS : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ) (ENNReal.ofReal p.conjugate)
      (volume.restrict S) := htimeConjGlobal.restrict S
  have htimeInt : Integrable (fun y => -u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ y) (volume.restrict S) := by
    have hholder : Real.HolderConjugate p.val p.conjugate :=
      Real.HolderConjugate.conjExponent p.one_lt
    let : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) := hholder.ennrealOfReal
    exact huMem.neg.integrable_mul htimeConjS
  have hfluxInt : Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ y))
      (volume.restrict S) := PParabolic.Equation.Internal.integrable_pFlux_inner p hGmem hgradS
  have hweakSplit :
      (∫ y in S, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χ y ∂volume) =
        (∫ y in S, -u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ y ∂volume) +
        (∫ y in S, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ y) ∂volume) := by
    change (∫ y in S, (-u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ y +
      inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ y)) ∂volume) = _
    rw [integral_add htimeInt hfluxInt]
  have htimeOne : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ) 1 volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative ζ.property.1 ζ.property.2.1 1 volume
  have htimeOneInt : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ) volume :=
    memLp_one_iff_integrable.mp htimeOne
  have htimeOneIntS : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ) (volume.restrict S) :=
    htimeOneInt.mono_measure Measure.restrict_le_self
  have htimeAbsIntS : Integrable (fun y => |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ y|) (volume.restrict S) :=
    htimeOneIntS.norm
  have htimeAbsInt : Integrable (fun y => |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ y|) volume := htimeOneInt.norm
  have htimeDom : ∀ᵐ y ∂volume.restrict S,
      -u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ y ≤ M * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ y| := by
    filter_upwards [ae_mono (Measure.restrict_mono hSU le_rfl) h0,
      ae_mono (Measure.restrict_mono hSU le_rfl) hM] with y hy0 hyM
    calc
      -u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ y = -(u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ y) := by ring
      _ ≤ |u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ y| := neg_le_abs _
      _ = |u y| * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ y| := abs_mul _ _
      _ ≤ M * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ y| :=
        mul_le_mul (by rwa [abs_of_nonneg hy0]) le_rfl (abs_nonneg _) _hM
  have htimeBound :
      (∫ y in S, -u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ y ∂volume) ≤
        M * (∫ y, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ y| ∂volume) := by
    calc
      _ ≤ ∫ y in S, M * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ y| ∂volume :=
        integral_mono_ae htimeInt (htimeAbsIntS.const_mul M) htimeDom
      _ = M * ∫ y in S, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ y| ∂volume := by rw [integral_const_mul]
      _ ≤ M * ∫ y, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ y| ∂volume :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral htimeAbsInt (Eventually.of_forall fun y => abs_nonneg _)) _hM
  let F : Lp (PParabolic.HilbertVec n) p.q (volume.restrict S) := hGmem.toLp G
  let H : Lp (PParabolic.HilbertVec n) p.q (volume.restrict S) := hgradS.toLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ)
  have hfluxHolder :
      |∫ y in S, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ y) ∂volume| ≤
        (eLpNorm G p.q (volume.restrict S)).toReal ^ (p.val - 1) *
          (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q (volume.restrict S)).toReal := by
    have h := PParabolic.Existence.Internal.abs_integral_pFlux_inner_le p F H
    have hpair :
        (∫ y, inner ℝ (PParabolic.Equation.pFlux p (F y)) (H y) ∂(volume.restrict S)) =
          ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ y) ∂(volume.restrict S) := by
      apply integral_congr_ae
      filter_upwards [hGmem.coeFn_toLp, hgradS.coeFn_toLp] with y hyG hyD
      rw [hyG, hyD]
    have hnorm : ‖F‖ ^ (p.val - 1) * ‖H‖ =
        (eLpNorm G p.q (volume.restrict S)).toReal ^ (p.val - 1) *
          (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q (volume.restrict S)).toReal := by
      simp only [Lp.norm_def]
      rw [eLpNorm_congr_ae hGmem.coeFn_toLp, eLpNorm_congr_ae hgradS.coeFn_toLp]
    change |∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ y) ∂(volume.restrict S)| ≤ _
    rw [← hpair]
    simpa only [hnorm] using h
  have hgradNormLe :
      (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q (volume.restrict S)).toReal ≤
        (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q volume).toReal := by
    exact ENNReal.toReal_mono hgradGlobal.eLpNorm_lt_top.ne
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hfluxHolder' :
      |∫ y in S, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ y) ∂volume| ≤
        (eLpNorm G p.q (volume.restrict S)).toReal ^ (p.val - 1) *
          (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q volume).toReal :=
    hfluxHolder.trans (mul_le_mul_of_nonneg_left hgradNormLe
      (Real.rpow_nonneg (ENNReal.toReal_nonneg) _))
  have hsourceBound :
      (∫ y : U, ζ.val y.val ∂μ) ≤
        M * (∫ y, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ.val y|) +
          (eLpNorm G p.q (volume.restrict S)).toReal ^ (p.val - 1) *
            (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ.val) p.q volume).toReal := by
    rw [hsourceRep, hweakSplit]
    calc
      _ ≤ (∫ y in S, -u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ y ∂volume) +
          |∫ y in S, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ y) ∂volume| :=
        add_le_add le_rfl (le_abs_self _)
      _ ≤ M * (∫ y, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ y| ∂volume) +
          (eLpNorm G p.q (volume.restrict S)).toReal ^ (p.val - 1) *
            (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q volume).toReal :=
        add_le_add htimeBound hfluxHolder'
  have henergyS :
      (∫⁻ y in S, ENNReal.ofReal (‖G y‖ ^ p.val) ∂volume) ≤ ENNReal.ofReal A :=
    hEnergy hu h0 hM
  have henergyK :
      (∫⁻ y in K, ENNReal.ofReal (‖G y‖ ^ p.val)) ≤ ENNReal.ofReal A :=
    (lintegral_mono_set hKsubS).trans henergyS
  have hsum :
      (∫⁻ y in K, ENNReal.ofReal (‖G y‖ ^ p.val)) + μ (Subtype.val ⁻¹' K) ≤
        ENNReal.ofReal (A + B) := by
    calc
      _ ≤ ENNReal.ofReal A + ENNReal.ofReal B := add_le_add henergyK hmass
      _ = ENNReal.ofReal (A + B) := by rw [← ENNReal.ofReal_add hA hB]
  refine ⟨μ, hμloc, hμreg, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ
    exact ⟨hIntegrable φ, @restricted_smoothTest_integrable n U μ hμloc φ, hrepr' φ⟩
  · exact hGmem
  · exact hmassCutoff
  · exact hsourceBound
  · constructor
    · exact henergyS.trans (ENNReal.ofReal_le_ofReal (show A ≤ C by dsimp [C]; linarith [hB]))
    · exact hsum.trans (ENNReal.ofReal_le_ofReal (show A + B ≤ C by dsimp [C]; linarith))

end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Weak.Raw

private theorem sourceScalarAverage_eq_rawSteklovValue {n : ℕ}
    (u : PParabolic.Space n × ℝ → ℝ) {h : ℝ} (hh : 0 ≤ h) :
    PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h = PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovValue h u := by
  funext y
  simp only [PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage, PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovValue, PParabolic.Analysis.Internal.movingTimeAverage,
    intervalIntegral.integral_of_le hh, smul_eq_mul]

private theorem sourceVectorAverage_eq_rawSteklovGradient {n : ℕ}
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) {h : ℝ} (hh : 0 ≤ h) :
    PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h = PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovGradient h G := by
  funext y
  simp only [PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage, PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovGradient, PParabolic.Analysis.Internal.movingTimeAverage,
    intervalIntegral.integral_of_le hh]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.source_cutoff_power_data {n : ℕ} (p : PParabolic.Exponent)
    {η : PParabolic.Space n × ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcη : HasCompactSupport η) (hη01 : ∀ y, η y ∈ Icc 0 1) :
    ContDiff ℝ 1 (fun y => η y ^ p.val) ∧
    HasCompactSupport (fun y => η y ^ p.val) ∧
    (∃ L : ℝ≥0, LipschitzWith L (fun y => η y ^ p.val)) ∧
    (∀ y, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z => η z ^ p.val) y =
      (p.val * η y ^ (p.val - 1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) ∧
    (∀ y, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z => η z ^ p.val) y =
      p.val * η y ^ (p.val - 1) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) := by
  have hC : ContDiff ℝ 1 (fun y => η y ^ p.val) :=
    (hη.of_le (by simp) : ContDiff ℝ (1 : ℕ) η).rpow_const_of_le (by simpa only [Nat.cast_one] using p.one_lt.le)
  have hs : tsupport (fun y => η y ^ p.val) ⊆ tsupport η := by
    apply closure_mono
    intro y hy
    by_contra hny
    have hz : η y = 0 := Function.notMem_support.mp hny
    exact hy (by change η y ^ p.val = 0; rw [hz, Real.zero_rpow p.pos.ne'])
  have hc : HasCompactSupport (fun y => η y ^ p.val) :=
    hcη.of_isClosed_subset (isClosed_tsupport _) hs
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcη hη (by simp)
  refine ⟨hC, hc, ⟨_, PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_source_cutoff_power hL hη01 p.one_lt.le⟩, ?_, ?_⟩
  · intro y
    have hd := ((hη.differentiable (by simp) y).hasFDerivAt.rpow_const
      (Or.inr p.one_lt.le)).fderiv
    apply PiLp.ext
    intro i
    change fderiv ℝ (fun z => η z ^ p.val) y (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
    rw [hd]
    rfl
  · intro y
    have hd := ((hη.differentiable (by simp) y).hasFDerivAt.rpow_const
      (Or.inr p.one_lt.le)).fderiv
    change fderiv ℝ (fun z => η z ^ p.val) y (0, 1) = _
    rw [hd]
    rfl

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_dual_inner_of_eLpNorm
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    {n : ℕ} (p : PParabolic.Exponent)
    {F V : α → PParabolic.HilbertVec n} {Fs Vs : ι → α → PParabolic.HilbertVec n}
    (hF : MemLp F p.dual.q μ) (hV : MemLp V p.q μ)
    (hm : ∀ᶠ i in l, MemLp (Fs i) p.dual.q μ ∧ MemLp (Vs i) p.q μ)
    (hFt : Tendsto (fun i => eLpNorm (fun x => Fs i x - F x) p.dual.q μ) l (𝓝 0))
    (hVt : Tendsto (fun i => eLpNorm (fun x => Vs i x - V x) p.q μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, inner ℝ (Fs i x) (Vs i x) ∂μ) l
      (𝓝 (∫ x, inner ℝ (F x) (V x) ∂μ)) := by
  let S : Set ι := {i | MemLp (Fs i) p.dual.q μ ∧ MemLp (Vs i) p.q μ}
  let lS : Filter S := l.comap Subtype.val
  have hS : Set.range (Subtype.val : S → ι) ∈ l := by
    rw [Subtype.range_coe]
    exact hm
  apply (Filter.tendsto_comap'_iff (m := fun i => ∫ x, inner ℝ (Fs i x) (Vs i x) ∂μ) hS).mp
  have htF := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun i : S => Fs i.val) (fun i => i.property.1) F hF).2
      (hFt.comp (Filter.tendsto_comap : Tendsto (Subtype.val : S → ι) lS l))
  have htV := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun i : S => Vs i.val) (fun i => i.property.2) V hV).2
      (hVt.comp (Filter.tendsto_comap : Tendsto (Subtype.val : S → ι) lS l))
  let P := PParabolic.Analysis.Internal.fluxLpPairing (μ := μ) (n := n) p
  have ht := P.continuous₂.tendsto (hF.toLp F, hV.toLp V) |>.comp (htF.prodMk_nhds htV)
  have heq (A B : α → PParabolic.HilbertVec n) (hA : MemLp A p.dual.q μ) (hB : MemLp B p.q μ) :
      P (hA.toLp A) (hB.toLp B) = ∫ x, inner ℝ (A x) (B x) ∂μ := by
    rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
    apply integral_congr_ae
    filter_upwards [hA.coeFn_toLp, hB.coeFn_toLp] with x hxA hxB
    rw [hxA, hxB]
  simpa only [Function.comp_def, Function.uncurry_apply_pair, heq] using ht

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.source_averages_tendsto_compact {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (K : Set (PParabolic.Space n × ℝ))
    (hK : IsCompact K) (hKU : K ⊆ U) :
    Tendsto (fun h => eLpNorm (fun y => PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y - u y) p.q
      (volume.restrict K)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun h => eLpNorm (fun y => PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y - G y) p.q
      (volume.restrict K)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun h => eLpNorm
      (fun y => PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage (fun z => PParabolic.Equation.pFlux p (G z)) h y - PParabolic.Equation.pFlux p (G y))
      (ENNReal.ofReal p.conjugate) (volume.restrict K)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨hv, hg, hf⟩ := hu.raw_averages_tendsto_compact hU K hK hKU
  refine ⟨hv.congr' ?_, hg.congr' ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with h hh
    rw [Wiener.LocalEnergy.Weak.Raw.sourceScalarAverage_eq_rawSteklovValue u hh.le]
  · filter_upwards [self_mem_nhdsWithin] with h hh
    rw [Wiener.LocalEnergy.Weak.Raw.sourceVectorAverage_eq_rawSteklovGradient G hh.le]
  · change Tendsto (fun h => eLpNorm
      (fun y => PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage (fun z => PParabolic.Equation.pFlux p (G z)) h y - PParabolic.Equation.pFlux p (G y))
      p.dual.q (volume.restrict K)) _ _
    apply hf.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [Wiener.LocalEnergy.Weak.Raw.sourceVectorAverage_eq_rawSteklovGradient _ hh.le]
    rfl

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.source_averages_memLp_compact_eventually {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (K : Set (PParabolic.Space n × ℝ))
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      MemLp (PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h) p.q (volume.restrict K) ∧
      MemLp (PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h) p.q (volume.restrict K) ∧
      MemLp (PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage (fun z => PParabolic.Equation.pFlux p (G z)) h) p.dual.q
        (volume.restrict K) := by
  filter_upwards [hu.raw_averages_memLp_compact_eventually hU K hK hKU,
    self_mem_nhdsWithin] with h hm hh
  rw [Wiener.LocalEnergy.Weak.Raw.sourceScalarAverage_eq_rawSteklovValue u hh.le,
    Wiener.LocalEnergy.Weak.Raw.sourceVectorAverage_eq_rawSteklovGradient G hh.le,
    Wiener.LocalEnergy.Weak.Raw.sourceVectorAverage_eq_rawSteklovGradient _ hh.le]
  exact hm

private theorem HasEnergyOnOpen.source_averaged_mixed_pairing_tendsto {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (η : PParabolic.Analysis.smoothTestSubmodule U)
    (hη01 : ∀ y, η.val y ∈ Icc 0 1) :
    Tendsto (fun h => ∫ y, η.val y ^ p.val *
      inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage (fun z => PParabolic.Equation.pFlux p (G z)) h y)
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y, η.val y ^ p.val * ‖G y‖ ^ p.val)) := by
  let K := tsupport η.val
  let μ := volume.restrict K
  let w : PParabolic.Space n × ℝ → ℝ := fun y => η.val y ^ p.val
  have hw : MemLp w ∞ μ := by
    apply memLp_top_of_bound
      ((PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.source_cutoff_power_data p η.property.1 η.property.2.1 hη01).1.continuous.aestronglyMeasurable) 1
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hη01 y).1 _)]
    exact Real.rpow_le_one (hη01 y).1 (hη01 y).2 p.pos.le
  have hG := (hu.memLp_compact hU η.property.2.1 η.property.2.2).2
  have hF := PParabolic.Equation.Internal.memLp_pFlux p hG
  obtain ⟨_, htG, htF⟩ := hu.source_averages_tendsto_compact hU K
    η.property.2.1 η.property.2.2
  have hm := hu.source_averages_memLp_compact_eventually hU K
    η.property.2.1 η.property.2.2
  have hwt : Tendsto (fun h => eLpNorm (fun y =>
      w y • PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y - w y • G y) p.q μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htG
      (Eventually.of_forall fun _ => zero_le)
    filter_upwards [hm] with h hh
    apply eLpNorm_mono_ae ((hw.smul (r := p.q) hh.2.1).sub (hw.smul (r := p.q) hG)).aestronglyMeasurable
    filter_upwards with y
    change ‖w y • PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y - w y • G y‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (hη01 y).1 _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.rpow_le_one (hη01 y).1 (hη01 y).2 p.pos.le)
  have ht := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_dual_inner_of_eLpNorm p hF (hw.smul hG)
    (by filter_upwards [hm] with h hh; exact ⟨hh.2.2, hw.smul hh.2.1⟩) htF hwt
  have hsupport (f : PParabolic.Space n × ℝ → ℝ) :
      (∫ y, w y * f y ∂μ) = ∫ y, w y * f y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hz := image_eq_zero_of_notMem_tsupport hy
    simp only [w, hz, Real.zero_rpow p.pos.ne', zero_mul]
  have hpair (F V : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) :
      (∫ y, inner ℝ (F y) (w y • V y) ∂μ) = ∫ y, w y * inner ℝ (F y) (V y) := by
    simp_rw [real_inner_smul_right]
    exact hsupport _
  change Tendsto (fun h => ∫ y, inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage (fun z => PParabolic.Equation.pFlux p (G z)) h y)
    (w y • PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y) ∂μ) _
    (𝓝 (∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (w y • G y) ∂μ)) at ht
  simp_rw [hpair] at ht
  have htarget : (∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (w y • G y) ∂μ) =
      ∫ y, η.val y ^ p.val * ‖G y‖ ^ p.val := by
    rw [hpair]
    congr 1
    funext y
    rw [real_inner_comm, PParabolic.Equation.Internal.inner_self_pFlux]
  have htarget' : (∫ y, w y * inner ℝ (PParabolic.Equation.pFlux p (G y)) (G y)) =
      ∫ y, η.val y ^ p.val * ‖G y‖ ^ p.val := by
    rw [← hpair]
    exact htarget
  rwa [htarget'] at ht

end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Weak.Raw

/-- Fixed-width capped testing on one source cylinder. The permitted width
is determined by the test support before either truncation level is chosen. -/
private theorem IsWeakSupersolutionOn.fixed_h_capped_C1_cylinder {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (c : ℝ) (hcb : c < b) (q : PParabolic.Space n × ℝ → ℝ)
    (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ PParabolic.spaceTimeCylinder D a c) (hq01 : ∀ y, q y ∈ Icc 0 1)
    (k d h : ℝ) (hd : 0 < d) (hh : h ∈ Ioo 0 (b-c)) :
    Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u q G) volume ∧
      0 ≤ ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u q G y := by
  have hsqh : tsupport q ⊆ PParabolic.spaceTimeCylinder D a (b-h) := by
    intro y hy
    exact ⟨(hsq hy).1, (hsq hy).2.1, by linarith only [(hsq hy).2.2, hh.2]⟩
  have hsqb : tsupport q ⊆ PParabolic.spaceTimeCylinder D a b := by
    intro y hy
    exact ⟨(hsq hy).1, (hsq hy).2.1, (hsq hy).2.2.trans hcb⟩
  obtain ⟨hi, heq⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.raw_min_cylinder_identity (hu := hu) D hD hc a b hab hQ k d h hd hh.1
    q hq hcq hsqh)
  have hE := hu.1.2.2 D hD hc a b hab hQ
  have ht := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integral_capped_steklov_time_compact (hE := hE) (hc.isBounded.subset subset_closure)
    hab h hh.1 k d hd.le q hq hcq hsqb)
  have hs := ((PParabolic.IsWeakSupersolutionWith.Internal.integrable_capped_average_pairings (hu := hu) D hD hc a b hab hQ
    k d h hd hh.1 q hq hcq hsqb)).2
  have htest := ((PParabolic.IsWeakSupersolutionWith.Internal.forward_capped_test (hu := hu) D hD hc a b hab hQ h hh.1 k d hd
    q hq hcq hsqh hq01)).2.2
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let A := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u)
  let W := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart d (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u y)
  let S := fun y => ∑ i : Fin n, PParabolic.Analysis.Internal.movingTimeAverage h (fun t =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2 *
      (q y • (if k-d < PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u y ∧
          PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u y < k then -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a b G y else 0) +
        W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q y) i
  have halg : (fun y => A y * (q y * W y) + S y) =
      (fun y => A y * W y * q y + S y) := by funext y; ring
  change 0 ≤ ∫ y, A y * (q y * W y) + S y ∂μ at htest
  rw [halg, integral_add ht.1 hs, ht.2] at htest
  have hTtrans := (PParabolic.Equation.Internal.LocalEnergy.Weak.cutoff_scalar_pairing_transport D a b (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q)
    (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u y))
    ((tsupport_fderiv_apply_subset (f := q) ℝ (0, 1)).trans hsqb)).2
  rw [hTtrans] at heq
  refine ⟨hi, ?_⟩
  rw [heq]
  exact div_nonneg htest hd.le

/-- On an arbitrary open source, one positive time width works for every
cap and level in the compact C1 test. Finite localization is linear in the
cutoff, so all partition derivative terms cancel in the finite sum. -/
private theorem IsWeakSupersolutionOn.fixed_h_capped_C1 {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (q : PParabolic.Space n × ℝ → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ U) (hq01 : ∀ y, q y ∈ Icc 0 1) :
    ∃ h0 : ℝ, 0 < h0 ∧ ∀ k d : ℝ, 0 < d → ∀ h ∈ Ioo 0 h0,
      Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u q G) volume ∧
      0 ≤ ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u q G y := by
  classical
  choose D a b hD hc hab hQ hy using PParabolic.Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder hU
  let V : U → Set (PParabolic.Space n × ℝ) := fun y => PParabolic.spaceTimeCylinder (D y) (a y) (b y)
  have ho (y : U) : IsOpen (V y) := (hD y).prod isOpen_Ioo
  have hb (y : U) : Bornology.IsBounded (V y) := by
    apply ((hc y).prod isCompact_Icc).isBounded.subset
    intro z hz
    exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hcover : tsupport q ⊆ ⋃ y : U, V y := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hsq hz⟩, hy ⟨z, hsq hz⟩⟩
  obtain ⟨s, hs⟩ := hcq.elim_finite_subcover V ho hcover
  let I := {y : U // y ∈ s}
  let : Fintype I := inferInstanceAs (Fintype {y // y ∈ s})
  have hcoverI : tsupport q ⊆ ⋃ i : I, V i.val := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩
  obtain ⟨χ, hχ, hcχ, hsχ, hχ0, hχ1⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_joint_finite_smooth_partition hcq
    (fun i : I => V i.val) (fun i => ho i.val) (fun i => hb i.val) hcoverI
  let ψ : I → PParabolic.Space n × ℝ → ℝ := fun i y => χ i y * q y
  have hψ (i : I) : ContDiff ℝ 1 (ψ i) := ((hχ i).of_le (by simp)).mul hq
  have hcψ (i : I) : HasCompactSupport (ψ i) := (hcχ i).mul_right
  have hsψ (i : I) : tsupport (ψ i) ⊆ V i.val :=
    (tsupport_mul_subset_left (f := χ i) (g := q)).trans (hsχ i)
  have hψ01 (i : I) (y : PParabolic.Space n × ℝ) : ψ i y ∈ Icc 0 1 := by
    refine ⟨mul_nonneg (hχ0 i y) (hq01 y).1, ?_⟩
    by_cases hy : y ∈ tsupport q
    · have hχle : χ i y ≤ 1 := by
        rw [← hχ1 y hy]
        exact Finset.single_le_sum (fun j _ => hχ0 j y) (Finset.mem_univ i)
      exact mul_le_one₀ hχle (hq01 y).1 (hq01 y).2
    · simp only [ψ, image_eq_zero_of_notMem_tsupport hy, mul_zero, zero_le_one]
  have hbuf (i : I) : ∃ c : ℝ, c < b i.val ∧ tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (D i.val) (a i.val) c := by
    obtain ⟨D', _, _, hD'D, α, c, hα, _, hcb, hsupp⟩ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.exists_enclosing_subcylinder (hD i.val) (hab i.val) (hcψ i) (hsψ i)
    refine ⟨c, hcb, ?_⟩
    intro y hyψ
    have hz := hsupp hyψ
    exact ⟨hD'D (subset_closure hz.1), hα.trans hz.2.1, hz.2.2⟩
  choose c hcb hsc using hbuf
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i : I, h < b i.val - c i :=
    eventually_all.mpr fun i => eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (sub_pos.mpr (hcb i)))
  have hepos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h0, hh0, hh0all⟩ := (hepos.and hev).exists
  refine ⟨h0, hh0, ?_⟩
  intro k d hd h hh
  have hlocal (i : I) := (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.fixed_h_capped_C1_cylinder (hu := hu) (D i.val) (hD i.val) (hc i.val)
    (a i.val) (b i.val) (hab i.val) (hQ i.val) (c i) (hcb i)
    (ψ i) (hψ i) (hcψ i) (hsc i) (hψ01 i) k d h hd
    ⟨hh.1, hh.2.trans (hh0all i)⟩)
  have hsum : (∑ i, ψ i) = q := by
    funext y
    simp only [Finset.sum_apply, ψ]
    rw [← Finset.sum_mul]
    by_cases hy : y ∈ tsupport q
    · rw [hχ1 y hy, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hlin := (PParabolic.Equation.Internal.LocalEnergy.Weak.min_h_pairings_sum p k d h u G ψ hψ).1
  rw [hsum] at hlin
  refine ⟨?_, ?_⟩
  · rw [hlin]
    exact integrable_finsetSum Finset.univ (fun i _ => (hlocal i).1)
  · rw [hlin, integral_finsetSum Finset.univ (fun i _ => (hlocal i).1)]
    exact Finset.sum_nonneg (fun i _ => (hlocal i).2)

end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Weak.Raw

/-- Bounded original raw states give bounded literal forward means uniformly
for small widths on every original compact set. The proof uses one spatial
fiber set and the actual compact zero extension. -/
private theorem HasEnergyOnOpen.source_average_bounds_compact {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) {M : ℝ} (hM : 0 ≤ M)
    (hr : ∀ᵐ y ∂volume.restrict U, u y ∈ Icc 0 M)
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Ioo 0 δ,
      ∀ᵐ y ∂volume.restrict K, PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y ∈ Icc 0 M := by
  obtain ⟨δ, hδ, hJU⟩ := hK.exists_cthickening_subset_open hU hKU
  let J := Metric.cthickening δ K
  have hJ : IsCompact J := hK.cthickening
  let v := J.indicator u
  let : IsFiniteMeasure (volume.restrict J) :=
    isFiniteMeasure_restrict.mpr hJ.measure_lt_top.ne
  have hvi : Integrable v volume := by
    apply (integrable_indicator_iff hJ.measurableSet).2
    exact (hu.memLp_compact hU hJ hJU).1.integrable p.q_one_lt.le
  have hvr : ∀ᵐ y ∂volume, v y ∈ Icc 0 M := by
    have hrJ := (ae_restrict_iff' hJ.measurableSet).mp
      (ae_mono (Measure.restrict_mono hJU le_rfl) hr)
    filter_upwards [hrJ] with y hy
    by_cases hyJ : y ∈ J
    · simpa only [v, indicator_of_mem hyJ] using hy hyJ
    · simp only [v, indicator_of_notMem hyJ, mem_Icc, le_refl, true_and, hM]
  rw [Measure.volume_eq_prod] at hvi hvr
  have hrf := Measure.ae_ae_of_ae_prod hvr
  have hgood : ∀ᵐ x ∂volume, ∀ h t : ℝ, 0 < h →
      PParabolic.Analysis.Internal.movingTimeAverage h (fun r => v (x, r)) t ∈ Icc 0 M := by
    filter_upwards [hvi.prod_right_ae, hrf] with x hxi hxr
    intro h t hh
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.scalar_average_mem_Icc hxi hh (sub_lt_self t zero_lt_one)
      (lt_add_one (t+h))
    exact ae_restrict_of_ae hxr
  have hgoodprod : ∀ᵐ y ∂(volume : Measure (PParabolic.Space n × ℝ)), ∀ h : ℝ, 0 < h →
      PParabolic.Analysis.Internal.movingTimeAverage h (fun r => v (y.1, r)) y.2 ∈ Icc 0 M := by
    have hh := (Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure (PParabolic.Space n))) (ν := (volume : Measure ℝ))).ae hgood
    filter_upwards [hh] with y hy
    exact fun h hh => hy h y.2 hh
  refine ⟨δ, hδ, ?_⟩
  intro h hh
  filter_upwards [ae_restrict_of_ae hgoodprod, ae_restrict_mem hK.measurableSet] with y hy hyK
  have heq : PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1, t)) y.2 =
      PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y := by
    rw [sourceScalarAverage_eq_rawSteklovValue u hh.1.le]
    unfold PParabolic.Analysis.Internal.movingTimeAverage PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovValue
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    apply indicator_of_mem
    apply Metric.mem_cthickening_of_dist_le (y.1, y.2+r) y δ K hyK
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
      add_sub_cancel_left, abs_of_pos hr.1]
    exact hr.2.trans hh.2.le
  rw [← heq]
  exact hy h hh.1

end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Weak.Raw

/-- Joint nonnegative smoothing with one compact support, convergence in the
original value exponent, and convergence of the actual spatial gradient in
the same exponent. This uses the literal positive mollifiers. -/
private theorem nonnegative_joint_test_density {n : ℕ} (p : PParabolic.Exponent)
    {U K : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hsf : Function.support f ⊆ K) (hf2 : MemLp f 2 volume) (hfp : MemLp f p.q volume)
    (hg : MemLp g p.q volume) (hf0 : ∀ᵐ y ∂volume, 0 ≤ f y)
    (hweak : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g) :
    ∃ (L : Set (PParabolic.Space n × ℝ)) (φ : ℕ → PParabolic.Analysis.smoothTestSubmodule U),
      IsCompact L ∧ L ⊆ U ∧
      (∀ j, tsupport (φ j).val ⊆ L ∧ ∀ y, 0 ≤ (φ j).val y) ∧
      Tendsto (fun j => eLpNorm (fun y => (φ j).val y - f y) p.q volume) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val y - g y)
        p.q volume) atTop (𝓝 0) := by
  classical
  let f₀ : PParabolic.Space n × ℝ → ℝ := fun y => max (f y) 0
  have heq : f₀ =ᵐ[volume] f := by
    filter_upwards [hf0] with y hy
    exact max_eq_left hy
  have hf₀2 : MemLp f₀ 2 volume := hf2.ae_eq heq.symm
  have hf₀p : MemLp f₀ p.q volume := hfp.ae_eq heq.symm
  have hs₀ : Function.support f₀ ⊆ K := by
    intro y hy
    by_contra hyK
    have hz : f y = 0 := Function.notMem_support.mp (fun h => hyK (hsf h))
    exact hy (by simp only [f₀, hz, max_self])
  have hc₀ : HasCompactSupport f₀ := HasCompactSupport.of_support_subset_isCompact hK hs₀
  have hw₀ : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f₀ g := by
    intro i q hq hcq
    calc
      _ = ∫ z, f z * fderiv ℝ q z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) := by
        apply integral_congr_ae
        filter_upwards [heq] with z hz
        rw [hz]
      _ = _ := hweak i q hq hcq
  let e := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  let fc : PParabolic.Space (n+1) → ℝ := fun y => f₀ (e.symm y)
  let gc : PParabolic.Space (n+1) → PParabolic.HilbertVec n := fun y => g (e.symm y)
  have hfc : MemLp fc p.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hf₀p
  have hgc : MemLp gc p.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hg
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) f₀
  have hψ (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ j) := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.contDiff_jointSmooth p hf₀p _
  obtain ⟨V, hoV, hKV, hVU, hcV⟩ :=
    exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨hcψ, hsψ⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth_support_eventually hc₀ V hoV
    ((closure_minimal hs₀ hK.isClosed).trans hKV)
  have hval : Tendsto (fun j => eLpNorm (fun y => ψ j y - f₀ y) p.q volume)
      atTop (𝓝 0) := by
    have ht := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hfc
    apply ht.congr
    intro j
    have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate (q := p.q)
      (f := fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) fc x - fc x)
      (((PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p hfc _).aestronglyMeasurable).sub hfc.aestronglyMeasurable)
    simpa only [ψ, fc, e, PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth, PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply] using he.symm
  have hgrad : Tendsto (fun j => eLpNorm
      (fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y - g y) p.q volume) atTop (𝓝 0) := by
    have ht := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hgc
    apply ht.congr
    intro j
    have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate (q := p.q)
      (f := fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) gc x - gc x)
      (((PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p hgc _).aestronglyMeasurable).sub hgc.aestronglyMeasurable)
    have hformula (y : PParabolic.Space n × ℝ) :
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y =
          PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) gc (e y) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Density.testSpatialGradient_smooth_pullback p hf₀2 hg hw₀ _ y
    change eLpNorm (fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
      (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) gc (e y) - gc (e y)) p.q volume = _ at he
    simp_rw [← hformula] at he
    simpa only [gc, e, PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply] using he.symm
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsψ
  let φ : ℕ → PParabolic.Analysis.smoothTestSubmodule U := fun j =>
    ⟨ψ (j+N), hψ _, hcψ _, (hN _ (Nat.le_add_left N j)).trans (subset_closure.trans hVU)⟩
  refine ⟨closure V, φ, hcV, hVU, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(hN _ (Nat.le_add_left N j)).trans subset_closure,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth_nonneg _ (fun y => le_max_right (f y) 0)⟩
  · have ht := hval.comp (tendsto_add_atTop_nat N)
    apply ht.congr
    intro j
    apply eLpNorm_congr_ae
    filter_upwards [heq] with y hy
    exact congrArg (fun r => ψ (j+N) y - r) hy
  · exact hgrad.comp (tendsto_add_atTop_nat N)

end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Weak.Raw

/-- The literal affine cutoff action is a continuous polynomial in its
constant level. All terms are genuine integrable functions. -/
private theorem affine_cutoff_action_continuous {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {n : ℕ} (p : PParabolic.Exponent)
    {v q qt : α → ℝ} {F G Q : α → PParabolic.HilbertVec n}
    (hv : MemLp v ∞ μ) (hq : MemLp q ∞ μ) (hqt : Integrable qt μ)
    (hF : MemLp F p.dual.q μ) (hG : MemLp G p.q μ) (hQ : MemLp Q p.q μ) :
    (∀ k : ℝ, Integrable (fun y => (k-v y)^2 * qt y) μ ∧
      Integrable (fun y => inner ℝ (F y) (-q y • G y + (k-v y) • Q y)) μ) ∧
    Continuous (fun k : ℝ => (1/2 : ℝ) * (∫ y, (k-v y)^2 * qt y ∂μ) +
      ∫ y, inner ℝ (F y) (-q y • G y + (k-v y) • Q y) ∂μ) := by
  have hvqt : Integrable (fun y => v y * qt y) μ := by
    simpa only [Pi.mul_apply, mul_comm] using! hqt.mul_of_top_left hv
  have hvv : MemLp (fun y => v y ^ 2) ∞ μ := by
    simpa only [Pi.mul_apply, pow_two] using! hv.mul (r := ∞) hv
  have hvvqt : Integrable (fun y => v y ^ 2 * qt y) μ := by
    simpa only [Pi.mul_apply, mul_comm] using! hqt.mul_of_top_left hvv
  have hFG : Integrable (fun y => inner ℝ (F y) (G y)) μ := PParabolic.Analysis.Internal.integrable_dual_inner p hF hG
  have hqFG : Integrable (fun y => q y * inner ℝ (F y) (G y)) μ := by
    simpa only [Pi.mul_apply, mul_comm] using! hFG.mul_of_top_left hq
  have hFQ : Integrable (fun y => inner ℝ (F y) (Q y)) μ := PParabolic.Analysis.Internal.integrable_dual_inner p hF hQ
  have hvFQ : Integrable (fun y => v y * inner ℝ (F y) (Q y)) μ := by
    simpa only [Pi.mul_apply, mul_comm] using! hFQ.mul_of_top_left hv
  have ht (k : ℝ) :
      (∫ y, (k-v y)^2 * qt y ∂μ) =
        k^2 * (∫ y, qt y ∂μ) - (2*k) * (∫ y, v y * qt y ∂μ) +
          ∫ y, v y ^ 2 * qt y ∂μ := by
    have heq : (fun y => (k-v y)^2 * qt y) =
        (fun y => k^2 * qt y - (2*k) * (v y * qt y) + v y ^ 2 * qt y) := by
      funext y
      ring
    have hadd := integral_add ((hqt.const_mul (k^2)).sub (hvqt.const_mul (2*k))) hvvqt
    have hsub := integral_sub (hqt.const_mul (k^2)) (hvqt.const_mul (2*k))
    simp only [Pi.sub_apply] at hadd
    rw [heq, hadd, hsub, integral_const_mul, integral_const_mul]
  have hs (k : ℝ) :
      (∫ y, inner ℝ (F y) (-q y • G y + (k-v y) • Q y) ∂μ) =
        -(∫ y, q y * inner ℝ (F y) (G y) ∂μ) +
          k * (∫ y, inner ℝ (F y) (Q y) ∂μ) -
            ∫ y, v y * inner ℝ (F y) (Q y) ∂μ := by
    have heq : (fun y => inner ℝ (F y) (-q y • G y + (k-v y) • Q y)) =
        (fun y => -(q y * inner ℝ (F y) (G y)) +
          k * inner ℝ (F y) (Q y) - v y * inner ℝ (F y) (Q y)) := by
      funext y
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      ring
    have hsub := integral_sub (hqFG.neg.add (hFQ.const_mul k)) hvFQ
    have hadd := integral_add hqFG.neg (hFQ.const_mul k)
    simp only [Pi.add_apply, Pi.neg_apply] at hsub hadd
    rw [heq, hsub, hadd, integral_neg, integral_const_mul]
  constructor
  · intro k
    have hkv : MemLp (fun y => k-v y) ∞ μ := (memLp_const k).sub hv
    have hkv2 : MemLp (fun y => (k-v y)^2) ∞ μ := by
      simpa only [Pi.mul_apply, pow_two] using! hkv.mul (r := ∞) hkv
    have hgrad : MemLp (fun y => -q y • G y + (k-v y) • Q y) p.q μ := by
      simpa only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, neg_smul] using!
        (hq.smul (r := p.q) hG).neg.add (hkv.smul (r := p.q) hQ)
    exact ⟨by simpa only [Pi.mul_apply, mul_comm] using! hqt.mul_of_top_left hkv2,
      PParabolic.Analysis.Internal.integrable_dual_inner p hF hgrad⟩
  · simp_rw [ht, hs]
    fun_prop

/-- No truncation breakpoint remains above the original bounded range. -/
private theorem capped_affine_pairing_identity {n : ℕ} {k r : ℝ}
    (hk : 0 ≤ k) (hr : r ∈ Ico 0 k) (q qt : ℝ) (F G Q : PParabolic.HilbertVec n) :
    (k+1) * (-PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationPrimitive k (k+1) r * qt +
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k (k+1) r * inner ℝ F Q +
      q * PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k (k+1) r * inner ℝ F G) =
      (1/2 : ℝ) * (k-r)^2 * qt +
        inner ℝ F (-q • G + (k-r) • Q) - (1/2 : ℝ) * k^2 * qt := by
  have hd : 0 < k+1 := lt_add_one k |>.trans_le' hk
  have ha : k-(k+1) < r ∧ r < k := ⟨by linarith only [hr.1], hr.2⟩
  have hkr : 0 ≤ k-r := sub_nonneg.mpr hr.2.le
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.lower_min_pairing_cap_identity k (k+1) r q qt hd]
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_quadratic hd.le (by linarith only [hr.1]),
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_quadratic hd.le (by linarith only [hk]),
    max_eq_left hkr, max_eq_left hk, if_pos ha]
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart, max_eq_left hkr, min_eq_right (by linarith only [hr.1])]
  field_simp
  simp only [smul_neg, neg_smul]

end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Weak.Raw

/-- All literal averaged-action terms are integrable for small widths, and
the action is continuous in the constant level. -/
private theorem HasEnergyOnOpen.source_action_data_eventually {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (η : PParabolic.Analysis.smoothTestSubmodule U)
    (hη01 : ∀ y, η.val y ∈ Icc 0 1) {M : ℝ} (hM : 0 ≤ M)
    (hr : ∀ᵐ y ∂volume.restrict U, u y ∈ Icc 0 M) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (∀ k : ℝ,
        Integrable (fun y => (k-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)^2 *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z => η.val z ^ p.val) y) volume ∧
        Integrable (fun y => inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage (fun z => PParabolic.Equation.pFlux p (G z)) h y)
          (-(η.val y ^ p.val) • PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y +
            (p.val * η.val y ^ (p.val-1) * (k-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)) •
              PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) volume) ∧
      Continuous (fun k : ℝ => PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceAveragedCutoffAction p u G η.val k h) := by
  let K := tsupport η.val
  let μ := volume.restrict K
  let w : PParabolic.Space n × ℝ → ℝ := fun y => η.val y ^ p.val
  obtain ⟨hC, hc, _, hgrad, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.source_cutoff_power_data p η.property.1 η.property.2.1 hη01
  have hws : tsupport w ⊆ K := by
    apply closure_mono
    intro y hy
    by_contra hny
    have hz : η.val y = 0 := Function.notMem_support.mp hny
    exact hy (by change η.val y ^ p.val = 0; rw [hz, Real.zero_rpow p.pos.ne'])
  have hw : MemLp w ∞ μ := hC.continuous.memLp_of_hasCompactSupport hc
  have hqt : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w) μ :=
    (((hC.continuous_fderiv (by decide)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (0, 1))).mono_measure Measure.restrict_le_self
  have hQ : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w) p.q μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 hC hc p.q μ
  obtain ⟨δ, hδ, hbnd⟩ := (Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen.source_average_bounds_compact (hu := hu) hU hM hr
    η.property.2.1 η.property.2.2)
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 δ := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)] with h hh hhd
    exact ⟨hh, hhd⟩
  filter_upwards [hu.source_averages_memLp_compact_eventually hU K η.property.2.1
    η.property.2.2, hsmall] with h hm hh
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr η.property.2.1.measure_lt_top.ne
  have hv : MemLp (PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h) ∞ μ := by
    apply MemLp.of_bound hm.1.aestronglyMeasurable M
    filter_upwards [hbnd h hh] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    exact hy.2
  let v := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h
  let F := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage (fun z => PParabolic.Equation.pFlux p (G z)) h
  let V := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h
  have ha := affine_cutoff_action_continuous p hv hw hqt hm.2.2 hm.2.1 hQ
  have htzero (y : PParabolic.Space n × ℝ) (hy : y ∉ K) : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w y = 0 := by
    exact image_eq_zero_of_notMem_tsupport
      (fun hz => hy (hws (tsupport_fderiv_apply_subset ℝ (0, 1) hz)))
  have hgzero (y : PParabolic.Space n × ℝ) (hy : y ∉ K) : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w y = 0 := by
    apply PiLp.ext
    intro i
    change fderiv ℝ w y (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = 0
    exact image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ w x (PParabolic.FunctionSpaces.Internal.basisVec i, 0))
      (fun hz => hy (hws (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i, 0) hz)))
  have hvec (k : ℝ) (y : PParabolic.Space n × ℝ) :
      -w y • V y + (k-v y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w y =
        -(η.val y ^ p.val) • PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y +
          (p.val * η.val y ^ (p.val-1) * (k-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)) •
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y := by
    rw [hgrad]
    simp only [smul_smul]
    congr 1
    congr 1
    dsimp only [v]
    ring
  have htime (k : ℝ) :
      (∫ y, (k-v y)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w y ∂μ) =
        ∫ y, (k-v y)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [htzero y hy, mul_zero])
  have hspace (k : ℝ) :
      (∫ y, inner ℝ (F y) (-w y • V y + (k-v y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w y) ∂μ) =
        ∫ y, inner ℝ (F y) (-w y • V y + (k-v y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w y) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      have hz : w y = 0 := image_eq_zero_of_notMem_tsupport (fun hz => hy (hws hz))
      rw [hz, neg_zero, zero_smul, hgzero y hy, smul_zero, add_zero, inner_zero_right])
  have haction (k : ℝ) : PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceAveragedCutoffAction p u G η.val k h =
      (1/2 : ℝ) * (∫ y, (k-v y)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w y ∂μ) +
        ∫ y, inner ℝ (F y) (-w y • V y + (k-v y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w y) ∂μ := by
    rw [htime, hspace]
    simp_rw [hvec]
    rfl
  refine ⟨?_, ha.2.congr (fun k => (haction k).symm)⟩
  intro k
  have hti : Integrable (fun y => (k-v y)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w y) volume := by
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero (ha.1 k).1
    intro y hy
    rw [htzero y hy, mul_zero]
  have hsi : Integrable (fun y => inner ℝ (F y)
      (-w y • V y + (k-v y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w y)) volume := by
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero (ha.1 k).2
    intro y hy
    have hz : w y = 0 := image_eq_zero_of_notMem_tsupport (fun hz => hy (hws hz))
    rw [hz, neg_zero, zero_smul, hgzero y hy, smul_zero, add_zero, inner_zero_right]
  exact ⟨hti, by simpa only [hvec] using hsi⟩

end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Weak.Raw

/-- The actual bounded affine test has nonnegative fixed-h action. Caps are
removed at the constant level while the averaging width remains fixed. -/
private theorem IsWeakSupersolutionOn.source_action_nonneg_eventually {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G) (η : PParabolic.Analysis.smoothTestSubmodule U)
    (hη01 : ∀ y, η.val y ∈ Icc 0 1) {M : ℝ} (hM : 0 ≤ M)
    (hr : ∀ᵐ y ∂volume.restrict U, u y ∈ Icc 0 M) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (∀ᵐ y ∂volume.restrict (tsupport η.val),
        0 ≤ η.val y ^ p.val * (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)) ∧
      0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceAveragedCutoffAction p u G η.val M h := by
  let K := tsupport η.val
  let w : PParabolic.Space n × ℝ → ℝ := fun y => η.val y ^ p.val
  obtain ⟨hC, hc, _, hgrad, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.source_cutoff_power_data p η.property.1 η.property.2.1 hη01
  have hws : tsupport w ⊆ K := by
    apply closure_mono
    intro y hy
    by_contra hny
    have hz : η.val y = 0 := Function.notMem_support.mp hny
    exact hy (by change η.val y ^ p.val = 0; rw [hz, Real.zero_rpow p.pos.ne'])
  have hw01 (y : PParabolic.Space n × ℝ) : w y ∈ Icc 0 1 :=
    ⟨Real.rpow_nonneg (hη01 y).1 _, Real.rpow_le_one (hη01 y).1 (hη01 y).2 p.pos.le⟩
  obtain ⟨h0, hh0, hcap⟩ := (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.fixed_h_capped_C1 (hu := hu) hU w hC hc
    (hws.trans η.property.2.2) hw01)
  obtain ⟨δ, hδ, hbnd⟩ := (Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen.source_average_bounds_compact (hu := hu.1) hU hM hr
    η.property.2.1 η.property.2.2)
  have hs : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 h0 ∧ h ∈ Ioo 0 δ := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hh0),
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)] with h hh hhh hhd
    exact ⟨⟨hh, hhh⟩, ⟨hh, hhd⟩⟩
  have hdtInt : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w) volume := by
    have hi := PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative hC hc (univ : Set (PParabolic.Space n))
    simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using hi
  have hdtZero : (∫ y, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w y) = 0 := by
    have hz := PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integral_const_mul_timeDerivative_eq_zero hC hc
      (univ : Set (PParabolic.Space n)) (1 : ℝ)
    simpa only [one_mul, Measure.restrict_univ, ← Measure.volume_eq_prod] using hz
  filter_upwards [hs, (Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen.source_action_data_eventually (hu := hu.1) hU η hη01 hM hr)] with h hh hdata
  have hrh := hbnd h hh.2
  refine ⟨?_, ?_⟩
  · filter_upwards [hrh] with y hy
    exact mul_nonneg (Real.rpow_nonneg (hη01 y).1 _) (sub_nonneg.mpr hy.2)
  · have hpos (k : ℝ) (hk : M < k) : 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceAveragedCutoffAction p u G η.val k h := by
      have hk0 : 0 ≤ k := hM.trans hk.le
      have hd : 0 < k+1 := by linarith only [hk0]
      obtain ⟨hRi, hRnonneg⟩ := hcap k (k+1) hd h hh.1
      let v := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h
      let F := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage (fun z => PParabolic.Equation.pFlux p (G z)) h
      let V := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h
      let T : PParabolic.Space n × ℝ → ℝ := fun y => (k-v y)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w y
      let P : PParabolic.Space n × ℝ → ℝ := fun y => inner ℝ (F y)
        (-w y • V y + (k-v y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w y)
      let R := PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k (k+1) h u w G
      have hvec (y : PParabolic.Space n × ℝ) :
          -w y • V y + (k-v y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w y =
            -(η.val y ^ p.val) • PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y +
              (p.val * η.val y ^ (p.val-1) * (k-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)) •
                PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y := by
        rw [hgrad, smul_smul]
        congr 1
        congr 1
        dsimp only [v]
        ring
      have hTi : Integrable T volume := (hdata.1 k).1
      have hPi : Integrable P volume := by
        simpa only [P, F, hvec] using (hdata.1 k).2
      have hpoint : ∀ᵐ y ∂volume,
          (k+1) * R y = (1/2 : ℝ) * T y + P y - ((1/2 : ℝ)*k^2) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w y := by
        have hrr := (ae_restrict_iff' η.property.2.1.measurableSet).mp hrh
        filter_upwards [hrr] with y hy
        by_cases hyK : y ∈ K
        · have hval : PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovValue h u = v :=
            (sourceScalarAverage_eq_rawSteklovValue u hh.1.1.le).symm
          have hGval : PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovGradient h G = V :=
            (sourceVectorAverage_eq_rawSteklovGradient G hh.1.1.le).symm
          have hFval : PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovFlux p h G = F :=
            (sourceVectorAverage_eq_rawSteklovGradient (fun z => PParabolic.Equation.pFlux p (G z)) hh.1.1.le).symm
          dsimp only [R, PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand]
          rw [hval, hGval, hFval]
          simpa only [T, P, v, mul_assoc] using capped_affine_pairing_identity hk0 ⟨(hy hyK).1, (hy hyK).2.trans_lt hk⟩
            (w y) (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w y) (F y) (V y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w y)
        · have hyw : y ∉ tsupport w := fun hz => hyK (hws hz)
          have hz : w y = 0 := image_eq_zero_of_notMem_tsupport hyw
          have hzt : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w y = 0 := by
            exact image_eq_zero_of_notMem_tsupport
              (fun hz => hyw (tsupport_fderiv_apply_subset ℝ (0, 1) hz))
          have hzg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w y = 0 := by
            apply PiLp.ext
            intro i
            change fderiv ℝ w y (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = 0
            exact image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ w x (PParabolic.FunctionSpaces.Internal.basisVec i, 0))
              (fun hz => hyw (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i, 0) hz))
          simp only [R, PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand_eq_zero_of_notMem_tsupport p k (k+1) h u w G hyw,
            T, P, hz, hzt, hzg, mul_zero, neg_zero, zero_smul,
            smul_zero, add_zero, inner_zero_right, sub_zero]
      have hInt := integral_congr_ae hpoint
      have hsplit := integral_sub ((hTi.const_mul (1/2 : ℝ)).add hPi)
        (hdtInt.const_mul ((1/2 : ℝ)*k^2))
      simp only [Pi.add_apply] at hsplit
      rw [integral_const_mul, hsplit, integral_add (hTi.const_mul (1/2 : ℝ)) hPi,
        integral_const_mul, integral_const_mul, hdtZero, mul_zero, sub_zero] at hInt
      have haction : PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceAveragedCutoffAction p u G η.val k h =
          (1/2 : ℝ)*(∫ y, T y) + ∫ y, P y := by
        simp_rw [P, hvec]
        rfl
      rw [← haction] at hInt
      rw [← hInt]
      exact mul_nonneg hd.le hRnonneg
    have hbound : ∀ᶠ k in 𝓝[>] M, 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceAveragedCutoffAction p u G η.val k h := by
      have he : ∀ᶠ k in 𝓝[>] M, M < k := self_mem_nhdsWithin
      exact he.mono fun k hk => hpos k hk
    exact ge_of_tendsto ((hdata.2.tendsto M).mono_left nhdsWithin_le_nhds) hbound

end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Weak.Raw

/-- The bounded affine test of the actual forward means has its designated
spatial distribution gradient on a source cylinder, with all global test
memberships derived from the original raw data. -/
private theorem HasEnergyOnOpen.source_affine_test_spatial_cylinder {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hcD : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (c : ℝ) (_hcb : c < b) (q : PParabolic.Space n × ℝ → ℝ)
    (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ PParabolic.spaceTimeCylinder D a c) (hq01 : ∀ y, q y ∈ Icc 0 1)
    {M : ℝ} (_hM : 0 ≤ M) (hr : ∀ᵐ y ∂volume.restrict U, u y ∈ Icc 0 M)
    {h : ℝ} (hh : h ∈ Ioo 0 (b-c)) :
    let f := fun y => q y * (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)
    let g := fun y => -q y • PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y +
      (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q y
    MemLp f 2 volume ∧ MemLp f p.q volume ∧ MemLp g p.q volume ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g := by
  let hb : Bornology.IsBounded D := hcD.isBounded.subset subset_closure
  have hE := hu.2.2 D hD hcD a b hab hQ
  have hsource : PParabolic.spaceTimeCylinder D a b ⊆ U := by
    intro y hy
    exact hQ ⟨subset_closure hy.1, hy.2.1.le, hy.2.2.le⟩
  have hrE : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, u y ∈ Icc 0 M := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ae_mono (Measure.restrict_mono hsource le_rfl) hr
  let V := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u
  let H := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a b G
  let N : ℝ → ℝ := fun r => M-r
  have hN : ContDiff ℝ 1 N := contDiff_const.sub contDiff_id
  have hdN (r : ℝ) : deriv N r = -1 := by
    simpa only [N, zero_sub] using! ((hasDerivAt_const r M).sub (hasDerivAt_id r)).deriv
  have hdNb (r : ℝ) : |deriv N r| ≤ 1 := by rw [hdN, abs_neg, abs_one]
  have hEh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hb hE hh.1 a c
  have hVr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c, V y ∈ Icc 0 M :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue_range hb hE hrE hh.1 le_rfl (by linarith only [hh.2])
  have hVB : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c, ‖V y‖ ≤ M := by
    filter_upwards [hVr] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    exact hy.2
  obtain ⟨hfL2, hgLp⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_memLp hD hb hEh M hVB
    q hq hcq hsq N hN hdNb
  have hw := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_spatialDistribution hD hb hEh M hVB
    q hq hcq hsq N hN hdNb
  have hvalue (y : PParabolic.Space n × ℝ) (hy : y ∈ tsupport q) : PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y = V y := by
    rw [sourceScalarAverage_eq_rawSteklovValue u hh.1.le]
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.movingTimeAverage_sourceTimeExtension_eq u y _).symm
    exact ⟨(hsq hy).2.1, by linarith only [(hsq hy).2.2, hh.2]⟩
  have hGtrans : ∀ᵐ y ∂volume, y.1 ∈ D → y.2 ∈ Ioo a (b-h) →
      PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y = H y := by
    have ht := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_raw_vector_average_eq_extension p hE.gradient_memLp h
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod] at ht
    have ht' := (ae_restrict_iff' (hD.measurableSet.prod MeasurableSet.univ)).mp ht
    filter_upwards [ht'] with y hy hyD hyt
    rw [sourceVectorAverage_eq_rawSteklovGradient G hh.1.le]
    exact hy ⟨hyD, mem_univ _⟩ hyt
  let f : PParabolic.Space n × ℝ → ℝ := fun y => q y * (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)
  let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => -q y • PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y +
    (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q y
  have hfEq : f = PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue q N V := by
    funext y
    by_cases hy : y ∈ tsupport q
    · change q y * (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y) = q y * (M-V y)
      rw [hvalue y hy]
    · simp only [f, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue, image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hgEq : g =ᵐ[volume] PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N V H := by
    filter_upwards [hGtrans] with y hy
    by_cases hyq : y ∈ tsupport q
    · have hyt : y.2 ∈ Ioo a (b-h) :=
        ⟨(hsq hyq).2.1, by linarith only [(hsq hyq).2.2, hh.2]⟩
      dsimp only [g, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient]
      rw [hvalue y hyq, hy (hsq hyq).1 hyt, hdN, mul_neg_one]
    · have hzg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q y = 0 := by
        apply PiLp.ext
        intro i
        exact image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ q z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))
          (fun hz => hyq (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i, 0) hz))
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient_eq_zero q N V H hyq]
      simp only [g, image_eq_zero_of_notMem_tsupport hyq, neg_zero, zero_smul,
        hzg, smul_zero, add_zero]
  have hf2 : MemLp f 2 volume := hfEq.symm ▸ hfL2
  have hg : MemLp g p.q volume := hgLp.ae_eq hgEq.symm
  have hfp : MemLp f p.q volume := by
    let K := tsupport q
    let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hcq.measure_lt_top.ne
    have hKQ : K ⊆ PParabolic.spaceTimeCylinder D a c := hsq
    have hVrK : ∀ᵐ y ∂volume.restrict K, V y ∈ Icc 0 M := by
      have ht := hVr
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod] at ht
      exact ae_mono (Measure.restrict_mono hKQ le_rfl) ht
    have hfK : MemLp f p.q (volume.restrict K) := by
      apply MemLp.of_bound (hf2.aestronglyMeasurable.mono_measure Measure.restrict_le_self) M
      filter_upwards [hVrK, ae_restrict_mem hcq.measurableSet] with y hy hyK
      change ‖q y * (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)‖ ≤ M
      rw [hvalue y hyK, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hq01 y).1, abs_of_nonneg (sub_nonneg.mpr hy.2)]
      exact (mul_le_of_le_one_left (sub_nonneg.mpr hy.2) (hq01 y).2).trans
        (sub_le_self M hy.1)
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_global_of_support hcq.measurableSet hfK
    intro y hy
    exact subset_tsupport q (left_ne_zero_of_mul hy)
  refine ⟨hf2, hfp, hg, ?_⟩
  intro i φ hφ hcφ
  change (∫ y, f y * fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) = -(∫ y, g y i * φ y)
  rw [hfEq, hw i φ hφ hcφ]
  congr 1
  apply integral_congr_ae
  filter_upwards [hgEq] with y hy
  rw [hy]

end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Weak.Raw

/-- Finite compact localization constructs the actual affine averaged test
and its physical gradient on an arbitrary open source. -/
private theorem HasEnergyOnOpen.source_affine_test_spatial {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    (q : PParabolic.Space n × ℝ → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ U) (hq01 : ∀ y, q y ∈ Icc 0 1)
    {M : ℝ} (hM : 0 ≤ M) (hr : ∀ᵐ y ∂volume.restrict U, u y ∈ Icc 0 M) :
    ∃ h0 : ℝ, 0 < h0 ∧ ∀ h ∈ Ioo 0 h0,
      let f := fun y => q y * (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)
      let g := fun y => -q y • PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y +
        (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q y
      MemLp f 2 volume ∧ MemLp f p.q volume ∧ MemLp g p.q volume ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g := by
  classical
  choose D a b hD hc hab hQ hy using PParabolic.Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder hU
  let V : U → Set (PParabolic.Space n × ℝ) := fun y => PParabolic.spaceTimeCylinder (D y) (a y) (b y)
  have ho (y : U) : IsOpen (V y) := (hD y).prod isOpen_Ioo
  have hb (y : U) : Bornology.IsBounded (V y) := by
    apply ((hc y).prod isCompact_Icc).isBounded.subset
    intro z hz
    exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hcover : tsupport q ⊆ ⋃ y : U, V y := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hsq hz⟩, hy ⟨z, hsq hz⟩⟩
  obtain ⟨s, hs⟩ := hcq.elim_finite_subcover V ho hcover
  let I := {y : U // y ∈ s}
  let : Fintype I := inferInstanceAs (Fintype {y // y ∈ s})
  have hcoverI : tsupport q ⊆ ⋃ i : I, V i.val := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩
  obtain ⟨χ, hχ, hcχ, hsχ, hχ0, hχ1⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_joint_finite_smooth_partition hcq
    (fun i : I => V i.val) (fun i => ho i.val) (fun i => hb i.val) hcoverI
  let ψ : I → PParabolic.Space n × ℝ → ℝ := fun i y => χ i y * q y
  have hψ (i : I) : ContDiff ℝ 1 (ψ i) := ((hχ i).of_le (by simp)).mul hq
  have hcψ (i : I) : HasCompactSupport (ψ i) := (hcχ i).mul_right
  have hsψ (i : I) : tsupport (ψ i) ⊆ V i.val :=
    (tsupport_mul_subset_left (f := χ i) (g := q)).trans (hsχ i)
  have hψ01 (i : I) (y : PParabolic.Space n × ℝ) : ψ i y ∈ Icc 0 1 := by
    refine ⟨mul_nonneg (hχ0 i y) (hq01 y).1, ?_⟩
    by_cases hy : y ∈ tsupport q
    · have hχle : χ i y ≤ 1 := by
        rw [← hχ1 y hy]
        exact Finset.single_le_sum (fun j _ => hχ0 j y) (Finset.mem_univ i)
      exact mul_le_one₀ hχle (hq01 y).1 (hq01 y).2
    · simp only [ψ, image_eq_zero_of_notMem_tsupport hy, mul_zero, zero_le_one]
  have hbuf (i : I) : ∃ c : ℝ, c < b i.val ∧ tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (D i.val) (a i.val) c := by
    obtain ⟨D', _, _, hD'D, α, c, hα, _, hcb, hsupp⟩ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.exists_enclosing_subcylinder (hD i.val) (hab i.val) (hcψ i) (hsψ i)
    refine ⟨c, hcb, ?_⟩
    intro y hyψ
    have hz := hsupp hyψ
    exact ⟨hD'D (subset_closure hz.1), hα.trans hz.2.1, hz.2.2⟩
  choose c hcb hsc using hbuf
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i : I, h < b i.val - c i :=
    eventually_all.mpr fun i => eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (sub_pos.mpr (hcb i)))
  have hepos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h0, hh0, hh0all⟩ := (hepos.and hev).exists
  refine ⟨h0, hh0, ?_⟩
  intro h hh

  let f : PParabolic.Space n × ℝ → ℝ := fun y => q y * (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)
  let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => -q y • PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y +
    (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q y
  let fi : I → PParabolic.Space n × ℝ → ℝ := fun i y => ψ i y * (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)
  let gi : I → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun i y => -ψ i y • PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y +
    (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ i) y
  have hlocal (i : I) : MemLp (fi i) 2 volume ∧ MemLp (fi i) p.q volume ∧
      MemLp (gi i) p.q volume ∧ PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient (fi i) (gi i) :=
    (Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen.source_affine_test_spatial_cylinder (hu := hu) (D i.val) (hD i.val) (hc i.val)
      (a i.val) (b i.val) (hab i.val) (hQ i.val) (c i) (hcb i)
      (ψ i) (hψ i) (hcψ i) (hsc i) (hψ01 i) hM hr
      ⟨hh.1, hh.2.trans (hh0all i)⟩)
  have hsum : (∑ i, ψ i) = q := by
    funext y
    simp only [Finset.sum_apply, ψ]
    rw [← Finset.sum_mul]
    by_cases hy : y ∈ tsupport q
    · rw [hχ1 y hy, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hsumAt (y : PParabolic.Space n × ℝ) : ∑ i, ψ i y = q y := by
    simpa only [Finset.sum_apply] using congrFun hsum y
  have hgradAt (y : PParabolic.Space n × ℝ) : ∑ i, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ i) y = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q y := by
    apply PiLp.ext
    intro j
    have hd := congrArg (fun z => fderiv ℝ z y) hsum
    rw [fderiv_sum (fun i _ => (hψ i).differentiable one_ne_zero y)] at hd
    have he := congrArg (fun L => L (PParabolic.FunctionSpaces.Internal.basisVec j, 0)) hd
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    change (∑ i, fderiv ℝ (ψ i) y (PParabolic.FunctionSpaces.Internal.basisVec j, 0)) = fderiv ℝ q y (PParabolic.FunctionSpaces.Internal.basisVec j, 0)
    simpa only [sum_apply] using he
  have hfsum : (fun y => ∑ i, fi i y) = f := by
    funext y
    dsimp only [fi, f]
    rw [← Finset.sum_mul, hsumAt]
  have hgsum : (fun y => ∑ i, gi i y) = g := by
    funext y
    dsimp only [gi, g]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, Finset.sum_neg_distrib,
      ← Finset.smul_sum, hsumAt, hgradAt]
  have hf2 : MemLp f 2 volume := by
    rw [← hfsum]
    exact memLp_finsetSum Finset.univ (fun i _ => (hlocal i).1)
  have hfp : MemLp f p.q volume := by
    rw [← hfsum]
    exact memLp_finsetSum Finset.univ (fun i _ => (hlocal i).2.1)
  have hgp : MemLp g p.q volume := by
    rw [← hgsum]
    exact memLp_finsetSum Finset.univ (fun i _ => (hlocal i).2.2.1)
  refine ⟨hf2, hfp, hgp, ?_⟩
  intro j φ hφ hcφ
  have hdφ : MemLp (fun y => fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec j, 0)) 2 volume :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec j, 0))
  have hφLp : MemLp φ p.dual.q volume := hφ.continuous.memLp_of_hasCompactSupport hcφ
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hLi (i : I) : Integrable (fun y => fi i y * fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec j, 0)) volume :=
    (hlocal i).1.integrable_mul hdφ
  have hRi (i : I) : Integrable (fun y => gi i y j * φ y) volume :=
    ((hlocal i).2.2.1.eval_piLp j).integrable_mul hφLp
  have hleft (y : PParabolic.Space n × ℝ) : f y * fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec j, 0) =
      ∑ i, fi i y * fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec j, 0) := by
    rw [← Finset.sum_mul]
    exact congrArg (fun r => r * fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec j, 0)) (congrFun hfsum y).symm
  have hright (y : PParabolic.Space n × ℝ) : g y j * φ y = ∑ i, gi i y j * φ y := by
    rw [← Finset.sum_mul]
    have he := congrArg (fun z : PParabolic.HilbertVec n => z j) (congrFun hgsum y)
    simp only [WithLp.ofLp_sum, Finset.sum_apply] at he
    exact congrArg (fun r => r * φ y) he.symm
  change (∫ y, f y * fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec j, 0)) = -(∫ y, g y j * φ y)
  simp_rw [hleft, hright]
  rw [integral_finsetSum Finset.univ (fun i _ => hLi i),
    integral_finsetSum Finset.univ (fun i _ => hRi i), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => (hlocal i).2.2.2 j φ hφ hcφ)

end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Weak.Raw

/-- The actual fixed-h affine cutoff admits jointly smooth nonnegative
approximants in any prescribed open neighborhood of its original support. -/
private theorem IsWeakSupersolutionOn.source_cutoff_test_density_eventually {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G) (η : PParabolic.Analysis.smoothTestSubmodule U)
    (hη01 : ∀ y, η.val y ∈ Icc 0 1) {M : ℝ} (hM : 0 ≤ M)
    (hr : ∀ᵐ y ∂volume.restrict U, u y ∈ Icc 0 M)
    (V : Set (PParabolic.Space n × ℝ)) (hV : IsOpen V) (hKV : tsupport η.val ⊆ V) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∃ (L : Set (PParabolic.Space n × ℝ)) (φ : ℕ → PParabolic.Analysis.smoothTestSubmodule V),
        IsCompact L ∧ L ⊆ V ∧
        (∀ j, tsupport (φ j).val ⊆ L ∧ ∀ y, 0 ≤ (φ j).val y) ∧
        Tendsto (fun j => eLpNorm (fun y => (φ j).val y -
          η.val y ^ p.val * (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)) p.q volume) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val y -
          (-(η.val y ^ p.val) • PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y +
            (p.val * η.val y ^ (p.val-1) * (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)) •
              PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) p.q volume) atTop (𝓝 0) := by
  let w : PParabolic.Space n × ℝ → ℝ := fun y => η.val y ^ p.val
  obtain ⟨hC, hc, _, hgrad, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.source_cutoff_power_data p η.property.1 η.property.2.1 hη01
  have hws : tsupport w ⊆ tsupport η.val := by
    apply closure_mono
    intro y hy
    by_contra hny
    exact hy (by change η.val y ^ p.val = 0
                 rw [Function.notMem_support.mp hny, Real.zero_rpow p.pos.ne'])
  have hw01 (y : PParabolic.Space n × ℝ) : w y ∈ Icc 0 1 :=
    ⟨Real.rpow_nonneg (hη01 y).1 _, Real.rpow_le_one (hη01 y).1 (hη01 y).2 p.pos.le⟩
  obtain ⟨h0, hh0, hspatial⟩ := (Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen.source_affine_test_spatial (hu := hu.1) hU w hC hc
    (hws.trans η.property.2.2) hw01 hM hr)
  have hs : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 h0 := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hh0)] with h hh hhsmall
    exact ⟨hh, hhsmall⟩
  filter_upwards [hs, (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.source_action_nonneg_eventually (hu := hu) hU η hη01 hM hr)] with h hh hpos
  obtain ⟨hf2, hfp, hgp, hweak⟩ := hspatial h hh
  let f : PParabolic.Space n × ℝ → ℝ := fun y => w y * (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)
  have hsf : Function.support f ⊆ tsupport η.val := by
    intro y hy
    by_contra hny
    have hz := image_eq_zero_of_notMem_tsupport hny
    exact hy (by simp only [f, w, hz, Real.zero_rpow p.pos.ne', zero_mul])
  have hf0 : ∀ᵐ y ∂volume, 0 ≤ f y := by
    have hpos' := (ae_restrict_iff' η.property.2.1.measurableSet).mp hpos.1
    filter_upwards [hpos'] with y hy
    by_cases hyK : y ∈ tsupport η.val
    · exact hy hyK
    · simp only [f, w, image_eq_zero_of_notMem_tsupport hyK, Real.zero_rpow p.pos.ne', zero_mul, le_refl]
  obtain ⟨L, φ, hL, hLV, hsφ, hval, hgval⟩ := nonnegative_joint_test_density p hV
    η.property.2.1 hKV hsf hf2 hfp hgp hf0 hweak
  refine ⟨L, φ, hL, hLV, hsφ, hval, ?_⟩
  have hgeq (y : PParabolic.Space n × ℝ) :
      -w y • PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y +
        (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w y =
      -(η.val y ^ p.val) • PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y +
        (p.val * η.val y ^ (p.val-1) * (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)) •
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y := by
    rw [hgrad, smul_smul]
    congr 1
    congr 1
    ring
  simpa only [hgeq] using hgval

/-- A compact spacetime set has a strict full-space temporal slab. -/
private theorem exists_compact_time_slab {n : ℕ} {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) :
    ∃ a b : ℝ, a < b ∧ K ⊆ PParabolic.spaceTimeCylinder (univ : Set (PParabolic.Space n)) a b := by
  obtain ⟨R, hR⟩ := hK.bddAbove_image continuous_snd.abs.continuousOn
  let T : ℝ := max R 0 + 1
  have hT : 0 < T := by dsimp only [T]; linarith only [le_max_right R 0]
  refine ⟨-T, T, by linarith only [hT], ?_⟩
  intro y hy
  have hb : |y.2| ≤ R := hR (mem_image_of_mem (fun y => |y.2|) hy)
  have hlt : |y.2| < T := hb.trans_lt (by dsimp only [T]; linarith only [le_max_left R 0])
  exact ⟨mem_univ _, abs_lt.mp hlt⟩

/-- Actual scalar forward means and actual difference quotients satisfy
compact smooth time integration by parts on the full ambient space. -/
private theorem integral_global_forward_difference_test {n : ℕ} (p : PParabolic.Exponent)
    {v : PParabolic.Space n × ℝ → ℝ} (hv : MemLp v p.q volume) (hvi : Integrable v volume)
    {h : ℝ} (hh : 0 < h) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y * φ y) volume ∧
    Integrable (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2 *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y) volume ∧
    (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y * φ y) =
      -(∫ y, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y) := by
  obtain ⟨a, b, _, hsφ⟩ := exists_compact_time_slab hcφ
  let Φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (univ : Set (PParabolic.Space n)) a b) := ⟨φ, hφ, hcφ, hsφ⟩
  have hv' : MemLp v p.q ((volume.restrict (univ : Set (PParabolic.Space n))).prod volume) := by
    simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using hv
  have hi' : Integrable v ((volume.restrict (univ : Set (PParabolic.Space n))).prod volume) := by
    simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using hvi
  obtain ⟨hA, hEq⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.integral_forwardDifferenceQuotient_test hv' hi' hh Φ
  have hAvg : MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2) p.q volume := by
    rw [Measure.volume_eq_prod] at hv ⊢
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage volume p hv hh
  have hdt : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ) p.dual.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative hφ hcφ _ _
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  refine ⟨?_, hAvg.integrable_mul hdt, ?_⟩
  · simpa only [Φ, Measure.restrict_univ, ← Measure.volume_eq_prod] using hA
  · simpa only [Φ, Measure.restrict_univ, ← Measure.volume_eq_prod] using hEq

end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Weak.Raw

/-- Global bounded source data preserve their range under the actual forward
mean; one common fiber set handles every positive width and time. -/
private theorem global_forward_average_bounds {n : ℕ} (p : PParabolic.Exponent)
    {v : PParabolic.Space n × ℝ → ℝ} (hv : MemLp v p.q volume) (hi : Integrable v volume)
    {M : ℝ} (_hM : 0 ≤ M) (hr : ∀ᵐ y ∂volume, v y ∈ Icc 0 M)
    {h : ℝ} (hh : 0 < h) :
    MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2) ∞ volume ∧
      ∀ᵐ y : PParabolic.Space n × ℝ ∂volume, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2 ∈ Icc 0 M := by
  have hvg : MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2)
      p.q volume := by
    rw [Measure.volume_eq_prod] at hv ⊢
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage volume p hv hh
  rw [Measure.volume_eq_prod] at hi hr
  have hrf := Measure.ae_ae_of_ae_prod hr
  have hfib : ∀ᵐ x ∂volume, ∀ t : ℝ,
      PParabolic.Analysis.Internal.movingTimeAverage h (fun r => v (x,r)) t ∈ Icc 0 M := by
    filter_upwards [hi.prod_right_ae, hrf] with x hxi hxr
    intro t
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.scalar_average_mem_Icc hxi hh (sub_lt_self t zero_lt_one)
      (lt_add_one (t+h))
    exact ae_restrict_of_ae hxr
  have havg : ∀ᵐ y : PParabolic.Space n × ℝ ∂volume, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2 ∈ Icc 0 M := by
    have hf := (Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure (PParabolic.Space n))) (ν := (volume : Measure ℝ))).ae hfib
    filter_upwards [hf] with y hy
    exact hy y.2
  refine ⟨memLp_top_of_bound hvg.aestronglyMeasurable M ?_, havg⟩
  filter_upwards [havg] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
  exact hy.2

/-- Compact scalar primitive testing for bounded literal forward means.
No temporal regularity of the original representative is assumed. -/
private theorem integral_global_affine_forward_primitive {n : ℕ} (p : PParabolic.Exponent)
    {v : PParabolic.Space n × ℝ → ℝ} (hv : MemLp v p.q volume) (hi : Integrable v volume)
    {M : ℝ} (hM : 0 ≤ M) (hr : ∀ᵐ y ∂volume, v y ∈ Icc 0 M)
    {h : ℝ} (hh : 0 < h) (q : PParabolic.Space n × ℝ → ℝ)
    (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q) :
    let vh := fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2
    let A := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v
    Integrable (fun y => A y * (M-vh y) * q y) volume ∧
    Integrable (fun y => (M-vh y)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y) volume ∧
    (∫ y, A y * (M-vh y) * q y) =
      (1/2 : ℝ) * (∫ y, (M-vh y)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y) := by
  let vh := fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2
  let A := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v
  obtain ⟨hvh, _⟩ := global_forward_average_bounds p hv hi hM hr hh
  have hvtop : MemLp v ∞ volume := by
    apply memLp_top_of_bound hv.aestronglyMeasurable M
    filter_upwards [hr] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    exact hy.2
  have hAtop : MemLp A ∞ volume := by
    have hv' : MemLp v ∞ ((volume.restrict (univ : Set (PParabolic.Space n))).prod volume) := by
      simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using hvtop
    simpa only [A, Measure.restrict_univ, ← Measure.volume_eq_prod] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient hv' h
  have hW : MemLp (fun y => M-vh y) ∞ volume := (memLp_top_const M).sub hvh
  have hW2 : MemLp (fun y => (M-vh y)^2) ∞ volume := by
    simpa only [Pi.mul_apply, pow_two] using! hW.mul (r := ∞) hW
  have hqI : Integrable q volume := hq.continuous.integrable_of_hasCompactSupport hcq
  have hqtI : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q) volume :=
    ((hq.continuous_fderiv (by decide)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hcq.fderiv_apply ℝ (0, 1))
  have hTi : Integrable (fun y => A y * (M-vh y) * q y) volume := by
    simpa only [Pi.mul_apply, mul_comm, mul_left_comm] using!
      (hqI.mul_of_top_right hW).mul_of_top_right hAtop
  have hEi : Integrable (fun y => (M-vh y)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y) volume := by
    simpa only [Pi.mul_apply, mul_comm] using! hqtI.mul_of_top_right hW2
  refine ⟨hTi, hEi, ?_⟩
  obtain ⟨a, b, hab, hqs⟩ := exists_compact_time_slab hcq
  let J : ℝ → ℝ := fun r => -(1/2 : ℝ) * (M-r)^2
  have hJ : ContDiff ℝ 1 J := by fun_prop
  have hdJ (r : ℝ) : deriv J r = M-r := by
    have hd : HasDerivAt J (M-r) r := by
      convert! (((hasDerivAt_const r M).sub (hasDerivAt_id r)).pow 2).const_mul (-(1/2 : ℝ)) using 1
      simp only [Pi.sub_apply, id_eq]
      ring
    exact hd.deriv
  have hzero (x : PParabolic.Space n) (t : ℝ) (ht : t ∉ Ioo a b) : q (x,t) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz => ht (hqs hz).2)
  have htzero (x : PParabolic.Space n) (t : ℝ) (ht : t ∉ Ioo a b) : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ q y (0, 1))
      (fun hz => ht (hqs (tsupport_fderiv_apply_subset ℝ (0, 1) hz)).2)
  rw [Measure.volume_eq_prod] at hi hTi hEi ⊢
  have hscalar : ∀ᵐ x ∂volume,
      (∫ t, A (x,t) * (M-vh (x,t)) * q (x,t)) =
        (1/2 : ℝ) * ∫ t, (M-vh (x,t))^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t) := by
    filter_upwards [hi.prod_right_ae] with x hx
    have hqx : ContDiff ℝ 1 (fun t => q (x,t)) := hq.comp (contDiff_const.prodMk contDiff_id)
    have hqd (t : ℝ) : deriv (fun r => q (x,r)) t = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t) :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.hasDerivAt_timeSection hq x t).deriv
    have hcalc := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.integral_steklov_nonlinear_time (a := a) (b := b) hx.locallyIntegrable hJ hh
      hqx.contDiffOn.absolutelyContinuousOnInterval
    rw [hzero x b (by simp), hzero x a (by simp), mul_zero, mul_zero, sub_self, zero_sub] at hcalc
    simp_rw [hdJ, hqd] at hcalc
    rw [intervalIntegral.integral_of_le hab.le, ← restrict_Ioo_eq_restrict_Ioc,
      intervalIntegral.integral_of_le hab.le, ← restrict_Ioo_eq_restrict_Ioc] at hcalc
    have hleft : (∫ t in Ioo a b, A (x,t) * (M-vh (x,t)) * q (x,t)) =
        ∫ t, A (x,t) * (M-vh (x,t)) * q (x,t) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by rw [hzero x t ht, mul_zero])
    have hright : (∫ t in Ioo a b, (M-vh (x,t))^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t)) =
        ∫ t, (M-vh (x,t))^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by rw [htzero x t ht, mul_zero])
    have hpoly : (fun t => J (PParabolic.Analysis.Internal.movingTimeAverage h (fun r => v (x,r)) t) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t)) =
        (fun t => -(1/2 : ℝ) * ((M-vh (x,t))^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t))) := by
      funext t
      dsimp only [J, vh]
      ring
    change (∫ t in Ioo a b, A (x,t) * (M-vh (x,t)) * q (x,t)) = _ at hcalc
    rw [hpoly, integral_const_mul, hleft, hright] at hcalc
    linarith only [hcalc]
  rw [integral_prod _ hTi, integral_prod _ hEi, ← integral_const_mul]
  exact integral_congr_ae hscalar

end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Weak.Raw

/-- A bounded compact ambient zero extension agrees with every sufficiently
short original forward window on the prescribed compact set. -/
private theorem HasEnergyOnOpen.exists_bounded_compact_average_extension {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) {M : ℝ} (hM : 0 ≤ M)
    (hr : ∀ᵐ y ∂volume.restrict U, u y ∈ Icc 0 M)
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (δ : ℝ) (v : PParabolic.Space n × ℝ → ℝ), 0 < δ ∧
      MemLp v ∞ volume ∧ Integrable v volume ∧ HasCompactSupport v ∧
      (∀ᵐ y ∂volume, v y ∈ Icc 0 M) ∧ (∀ y ∈ K, v y = u y) ∧
      ∀ h ∈ Ioo 0 δ, ∀ y ∈ K,
        v (y.1,y.2+h) = u (y.1,y.2+h) ∧
        PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2 = PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y := by
  obtain ⟨δ, hδ, hJU⟩ := hK.exists_cthickening_subset_open hU hKU
  let J := Metric.cthickening δ K
  have hJ : IsCompact J := hK.cthickening
  let v := J.indicator u
  let : IsFiniteMeasure (volume.restrict J) := isFiniteMeasure_restrict.mpr hJ.measure_lt_top.ne
  have hvp : MemLp v p.q volume :=
    (memLp_indicator_iff_restrict hJ.measurableSet.nullMeasurableSet).mpr (hu.memLp_compact hU hJ hJU).1
  have hvi : Integrable v volume :=
    (integrable_indicator_iff hJ.measurableSet).mpr
      ((hu.memLp_compact hU hJ hJU).1.integrable p.q_one_lt.le)
  have hvr : ∀ᵐ y ∂volume, v y ∈ Icc 0 M := by
    have hrJ := (ae_restrict_iff' hJ.measurableSet).mp
      (ae_mono (Measure.restrict_mono hJU le_rfl) hr)
    filter_upwards [hrJ] with y hy
    by_cases hyJ : y ∈ J
    · simpa only [v, indicator_of_mem hyJ] using hy hyJ
    · simp only [v, indicator_of_notMem hyJ, mem_Icc, le_refl, true_and, hM]
  have hvtop : MemLp v ∞ volume := memLp_top_of_bound hvp.aestronglyMeasurable M (hvr.mono fun y hy => by
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    exact hy.2)
  have hvs : Function.support v ⊆ J := by
    intro y hy
    by_contra hyJ
    exact hy (indicator_of_notMem hyJ u)
  refine ⟨δ, v, hδ, hvtop, hvi, HasCompactSupport.of_support_subset_isCompact hJ hvs, hvr, ?_, ?_⟩
  · intro y hy
    exact indicator_of_mem (Metric.self_subset_cthickening K hy) u
  · intro h hh y hy
    have hwindow (r : ℝ) (hr : r ∈ Icc 0 h) : (y.1,y.2+r) ∈ J := by
      apply Metric.mem_cthickening_of_dist_le (y.1,y.2+r) y δ K hy
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
        add_sub_cancel_left, abs_of_nonneg hr.1]
      exact hr.2.trans hh.2.le
    refine ⟨indicator_of_mem (hwindow h ⟨hh.1.le, le_rfl⟩) u, ?_⟩
    rw [sourceScalarAverage_eq_rawSteklovValue u hh.1.le]
    unfold PParabolic.Analysis.Internal.movingTimeAverage PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovValue
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact indicator_of_mem (hwindow r ⟨hr.1.le, hr.2⟩) u

/-- On a fixed compact collar the original finite difference belongs to the
dual class, and it is the weak time derivative of the literal scalar mean.
The compact collar is fixed before the averaging width. -/
private theorem HasEnergyOnOpen.source_time_pairing_compact_eventually {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) {M : ℝ} (hM : 0 ≤ M)
    (hr : ∀ᵐ y ∂volume.restrict U, u y ∈ Icc 0 M)
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      let A := fun y : PParabolic.Space n × ℝ => h⁻¹ * (u (y.1,y.2+h)-u y)
      MemLp A p.dual.q (volume.restrict K) ∧
      ∀ (φ : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ K →
        Integrable (fun y => -PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y) volume ∧
        Integrable (fun y => A y * φ y) volume ∧
        (∫ y, -PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y) = ∫ y, A y * φ y := by
  obtain ⟨δ, v, hδ, hvtop, hvi, hcv, _, hvu, havg⟩ :=
    (Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen.exists_bounded_compact_average_extension (hu := hu) hU hM hr hK hKU)
  have hvd : MemLp v p.dual.q volume := hvtop.mono_exponent_of_measure_support_ne_top
    (fun y hy => image_eq_zero_of_notMem_tsupport hy) hcv.measure_lt_top.ne le_top
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)] with h hh hhδ
  have hhh : h ∈ Ioo 0 δ := ⟨hh, hhδ⟩
  let A : PParabolic.Space n × ℝ → ℝ := fun y => h⁻¹ * (u (y.1,y.2+h)-u y)
  have hAeq (y : PParabolic.Space n × ℝ) (hy : y ∈ K) :
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y = A y := by
    unfold PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient A
    rw [hvu y hy, (havg h hhh y hy).1]
  have hALp : MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v) p.dual.q volume := by
    have hv' : MemLp v p.dual.q ((volume.restrict (univ : Set (PParabolic.Space n))).prod volume) := by
      simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using hvd
    simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient hv' h
  refine ⟨(hALp.restrict K).ae_eq ?_, ?_⟩
  · filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    exact hAeq y hy
  · intro φ hφ hcφ hsφ
    obtain ⟨hAi, hTi, hEq⟩ := integral_global_forward_difference_test p.dual hvd hvi hh φ hφ hcφ
    have heA : (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y * φ y) =
        (fun y => A y * φ y) := by
      funext y
      by_cases hy : y ∈ K
      · rw [hAeq y hy]
      · rw [image_eq_zero_of_notMem_tsupport (fun hz => hy (hsφ hz)), mul_zero, mul_zero]
    have heT : (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y) =
        (fun y => PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y) := by
      funext y
      by_cases hy : y ∈ K
      · rw [(havg h hhh y hy).2]
      · have hz : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y = 0 := image_eq_zero_of_notMem_tsupport
          (fun hz => hy (hsφ (tsupport_fderiv_apply_subset ℝ (0, 1) hz)))
        rw [hz, mul_zero, mul_zero]
    rw [heA] at hAi hEq
    rw [heT] at hTi hEq
    refine ⟨?_, hAi, ?_⟩
    · simpa only [neg_mul] using! hTi.neg
    · simpa only [neg_mul, integral_neg] using hEq.symm

end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Weak.Raw

/-- The affine scalar primitive identity on an arbitrary original compact
cutoff. The compact extension is internal and agrees with all literal data
on the short forward windows used in the identity. -/
private theorem HasEnergyOnOpen.source_affine_primitive_eventually {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) {M : ℝ} (hM : 0 ≤ M)
    (hr : ∀ᵐ y ∂volume.restrict U, u y ∈ Icc 0 M)
    (q : PParabolic.Space n × ℝ → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ U) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      let A := fun y : PParabolic.Space n × ℝ => h⁻¹ * (u (y.1,y.2+h)-u y)
      Integrable (fun y => A y * (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y) * q y) volume ∧
      Integrable (fun y => (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y) volume ∧
      (∫ y, A y * (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y) * q y) =
        (1/2 : ℝ) * (∫ y, (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y) := by
  obtain ⟨δ, v, hδ, hvtop, hvi, hcv, hvr, hvu, havg⟩ :=
    (Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen.exists_bounded_compact_average_extension (hu := hu) hU hM hr hcq hsq)
  have hvp : MemLp v p.q volume := hvtop.mono_exponent_of_measure_support_ne_top
    (fun y hy => image_eq_zero_of_notMem_tsupport hy) hcv.measure_lt_top.ne le_top
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)] with h hh hhδ
  have hhh : h ∈ Ioo 0 δ := ⟨hh, hhδ⟩
  obtain ⟨hTi, hEi, hEq⟩ := integral_global_affine_forward_primitive p hvp hvi hM hvr hh q hq hcq
  let A : PParabolic.Space n × ℝ → ℝ := fun y => h⁻¹ * (u (y.1,y.2+h)-u y)
  have heA (y : PParabolic.Space n × ℝ) (hy : y ∈ tsupport q) :
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y = A y := by
    unfold PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient A
    rw [hvu y hy, (havg h hhh y hy).1]
  have heT : (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y *
      (M-PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2) * q y) =
        (fun y => A y * (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y) * q y) := by
    funext y
    by_cases hy : y ∈ tsupport q
    · rw [heA y hy, (havg h hhh y hy).2]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero]
  have heE : (fun y => (M-PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y) =
      (fun y => (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y) := by
    funext y
    by_cases hy : y ∈ tsupport q
    · rw [(havg h hhh y hy).2]
    · have hz : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y = 0 := image_eq_zero_of_notMem_tsupport
        (fun hz => hy (tsupport_fderiv_apply_subset ℝ (0, 1) hz))
      rw [hz, mul_zero, mul_zero]
  change Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y *
    (M-PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2) * q y) volume at hTi
  change Integrable (fun y => (M-PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y) volume at hEi
  change (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y *
    (M-PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2) * q y) =
    (1/2 : ℝ) * (∫ y, (M-PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y) at hEq
  rw [heT] at hTi hEq
  rw [heE] at hEi hEq
  exact ⟨hTi, hEi, hEq⟩

end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Weak.Raw

/-- Fixed-h testing with the actual affine cutoff, including a common
compact sequence of nonnegative smooth tests and convergence of its full
averaged weak action to the literal primitive action. -/
private theorem IsWeakSupersolutionOn.source_cutoff_testing_eventually {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G) (η : PParabolic.Analysis.smoothTestSubmodule U)
    (hη01 : ∀ y, η.val y ∈ Icc 0 1) {M : ℝ} (hM : 0 ≤ M)
    (hr : ∀ᵐ y ∂volume.restrict U, u y ∈ Icc 0 M) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (∀ᵐ y ∂volume.restrict (tsupport η.val),
        0 ≤ η.val y ^ p.val * (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)) ∧
      0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceAveragedCutoffAction p u G η.val M h ∧
      ∃ (L : Set (PParabolic.Space n × ℝ)) (φ : ℕ → PParabolic.Analysis.smoothTestSubmodule U),
        IsCompact L ∧ L ⊆ U ∧
        (∀ j, tsupport (φ j).val ⊆ L ∧ ∀ y, 0 ≤ (φ j).val y) ∧
        Tendsto (fun j => eLpNorm (fun y => (φ j).val y -
          η.val y ^ p.val * (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)) p.q volume) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val y -
          (-(η.val y ^ p.val) • PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y +
            (p.val * η.val y ^ (p.val-1) * (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)) •
              PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) p.q volume) atTop (𝓝 0) ∧
        (∀ j, Integrable (fun y => -PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j).val y +
          inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage (fun z => PParabolic.Equation.pFlux p (G z)) h y)
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val y)) volume) ∧
        Tendsto (fun j => ∫ y, (-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j).val y +
          inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage (fun z => PParabolic.Equation.pFlux p (G z)) h y)
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val y))) atTop
          (𝓝 (PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceAveragedCutoffAction p u G η.val M h)) := by
  let K := tsupport η.val
  obtain ⟨V, hV, hKV, hVU, hcV⟩ := exists_open_between_and_isCompact_closure
    η.property.2.1 hU η.property.2.2
  let L := closure V
  have hKL : K ⊆ L := hKV.trans subset_closure
  let w : PParabolic.Space n × ℝ → ℝ := fun y => η.val y ^ p.val
  obtain ⟨hC, hc, _, hgrad, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.source_cutoff_power_data p η.property.1 η.property.2.1 hη01
  have hws : tsupport w ⊆ K := by
    apply closure_mono
    intro y hy
    by_contra hny
    exact hy (by change η.val y ^ p.val = 0
                 rw [Function.notMem_support.mp hny, Real.zero_rpow p.pos.ne'])
  have hw01 (y : PParabolic.Space n × ℝ) : w y ∈ Icc 0 1 :=
    ⟨Real.rpow_nonneg (hη01 y).1 _, Real.rpow_le_one (hη01 y).1 (hη01 y).2 p.pos.le⟩
  obtain ⟨h0, hh0, hsp⟩ := (Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen.source_affine_test_spatial (hu := hu.1) hU w hC hc
    (hws.trans η.property.2.2) hw01 hM hr)
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 h0 := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hh0)] with h hh hhd
    exact ⟨hh, hhd⟩
  filter_upwards [(Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.source_cutoff_test_density_eventually (hu := hu) hU η hη01 hM hr V hV hKV),
    (Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen.source_time_pairing_compact_eventually (hu := hu.1) hU hM hr hcV hVU),
    hu.1.source_averages_memLp_compact_eventually hU L hcV hVU,
    (Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen.source_affine_primitive_eventually (hu := hu.1) hU hM hr w hC hc (hws.trans η.property.2.2)),
    (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.source_action_nonneg_eventually (hu := hu) hU η hη01 hM hr), hsmall]
      with h hdensity htime hm hprimitive hpos hhsmall
  obtain ⟨L', ψ, hL', hL'V, hsψ, hval, hgval⟩ := hdensity
  let φ : ℕ → PParabolic.Analysis.smoothTestSubmodule U := fun j =>
    ⟨(ψ j).val, (ψ j).property.1, (ψ j).property.2.1,
      (ψ j).property.2.2.trans (subset_closure.trans hVU)⟩
  have hsφ (j : ℕ) : tsupport (φ j).val ⊆ L := (hsψ j).1.trans (hL'V.trans subset_closure)
  let f : PParabolic.Space n × ℝ → ℝ := fun y => w y * (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)
  let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => -(η.val y ^ p.val) • PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y +
    (p.val * η.val y ^ (p.val-1) * (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y
  let F := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage (fun z => PParabolic.Equation.pFlux p (G z)) h
  let A : PParabolic.Space n × ℝ → ℝ := fun y => h⁻¹ * (u (y.1,y.2+h)-u y)
  have hgeq (y : PParabolic.Space n × ℝ) :
      -w y • PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y +
        (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w y = g y := by
    rw [hgrad, smul_smul]
    congr 1
    congr 1
    ring
  obtain ⟨_, hfp, hgp, _⟩ := hsp h hhsmall
  have hg : MemLp g p.q volume := by simpa only [hgeq] using hgp
  have hf : MemLp f p.q volume := hfp
  have hfzero (y : PParabolic.Space n × ℝ) (hy : y ∉ L) : f y = 0 := by
    have hz : η.val y = 0 := image_eq_zero_of_notMem_tsupport (fun hz => hy (hKL hz))
    simp only [f, w, hz, Real.zero_rpow p.pos.ne', zero_mul]
  have hgzero (y : PParabolic.Space n × ℝ) (hy : y ∉ L) : g y = 0 := by
    have hyK : y ∉ tsupport η.val := fun hz => hy (hKL hz)
    have hz : η.val y = 0 := image_eq_zero_of_notMem_tsupport hyK
    have hdz : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y = 0 := by
      apply PiLp.ext
      intro i
      exact image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ η.val z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))
        (fun hz => hyK (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i, 0) hz))
    simp only [g, hz, Real.zero_rpow p.pos.ne', neg_zero, zero_smul, hdz, smul_zero, add_zero]
  let μ := volume.restrict L
  have hA : MemLp A p.dual.q μ := htime.1
  have hF : MemLp F p.dual.q μ := hm.2.2
  have hvalL : Tendsto (fun j => eLpNorm (fun y => (φ j).val y-f y) p.q μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hval (fun _ => zero_le)
      (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hgradL : Tendsto (fun j => eLpNorm (fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val y-g y)
      p.q μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgval (fun _ => zero_le)
      (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hφp (j : ℕ) : MemLp (φ j).val p.q μ :=
    ((φ j).property.1.continuous.memLp_of_hasCompactSupport (φ j).property.2.1).restrict L
  have hφg (j : ℕ) : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val) p.q μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient (φ j).property.1 (φ j).property.2.1 p.q volume).restrict L
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have htA := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed hA (hf.restrict L) hφp hvalL
  have htF := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_dual_inner_of_eLpNorm p hF (hg.restrict L)
    (Eventually.of_forall fun j => ⟨hF, hφg j⟩)
    (by simpa only [sub_self, eLpNorm_zero'] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))) hgradL
  have htimej (j : ℕ) := htime.2 (φ j).val (φ j).property.1 (φ j).property.2.1 (hsφ j)
  have hFgInt (j : ℕ) : Integrable (fun y => inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val y)) volume := by
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero
      (PParabolic.Analysis.Internal.integrable_dual_inner p hF (hφg j))
    intro y hy
    have hz : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val y = 0 := by
      apply PiLp.ext
      intro i
      exact image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ (φ j).val z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))
        (fun hz => hy (hsφ j (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i, 0) hz)))
    rw [hz, inner_zero_right]
  have htermj (j : ℕ) :
      (∫ y, -PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j).val y +
        inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val y)) =
      (∫ y, A y*(φ j).val y ∂μ) +
        ∫ y, inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val y) ∂μ := by
    rw [integral_add (htimej j).1 (hFgInt j), (htimej j).2.2]
    congr 1
    · exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport (fun hz => hy (hsφ j hz)), mul_zero])).symm
    · exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        have hz : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val y = 0 := by
          apply PiLp.ext
          intro i
          exact image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ (φ j).val z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))
            (fun hz => hy (hsφ j (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i, 0) hz)))
        rw [hz, inner_zero_right])).symm
  have hAf : (∫ y, A y*f y ∂μ) = ∫ y, A y*f y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [hfzero y hy, mul_zero])
  have hFg : (∫ y, inner ℝ (F y) (g y) ∂μ) = ∫ y, inner ℝ (F y) (g y) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [hgzero y hy, inner_zero_right])
  have hprimitive' : (∫ y, A y*f y) =
      (1/2 : ℝ) * ∫ y, (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w y := by
    have he : (fun y => A y*f y) =
        (fun y => A y*(M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)*w y) := by
      funext y
      dsimp only [f]
      ring
    rw [he]
    exact hprimitive.2.2
  have ht := htA.add htF
  rw [hAf, hFg, hprimitive'] at ht
  refine ⟨hpos.1, hpos.2, L, φ, hcV, hVU, ?_, hval, hgval, ?_, ?_⟩
  · intro j
    exact ⟨hsφ j, (hsψ j).2⟩
  · intro j
    exact (htimej j).1.add (hFgInt j)
  · change Tendsto (fun j => ∫ y, -PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j).val y +
      inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val y)) atTop _
    simp_rw [htermj]
    exact ht

end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Weak.Raw

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_eLpNorm_of_eventual_norm_le_mul
    {α ι X Y : Type*} [MeasurableSpace α] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {μ : Measure α} {r : ℝ≥0∞} {l : Filter ι} {f : ι → α → X} {g : ι → α → Y} {C : ℝ}
    (hg : Tendsto (fun i => eLpNorm (g i) r μ) l (𝓝 0))
    (hb : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f i x‖ ≤ C * ‖g i x‖)
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ) :
    Tendsto (fun i => eLpNorm (f i) r μ) l (𝓝 0) := by
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hg (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using ht) (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hb, hf] with i hi hmi
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmi hi r

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_mul_fixed_eventually
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    (p : PParabolic.Exponent) {a f : α → ℝ} {fs : ι → α → ℝ}
    (ha : MemLp a p.dual.q μ) (hf : MemLp f p.q μ)
    (hfs : ∀ᶠ i in l, MemLp (fs i) p.q μ)
    (ht : Tendsto (fun i => eLpNorm (fun x => fs i x-f x) p.q μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, a x * fs i x ∂μ) l (𝓝 (∫ x, a x * f x ∂μ)) := by
  let S : Set ι := {i | MemLp (fs i) p.q μ}
  have hS : Set.range (Subtype.val : S → ι) ∈ l := by
    rw [Subtype.range_coe]
    exact hfs
  apply (Filter.tendsto_comap'_iff (m := fun i => ∫ x, a x*fs i x ∂μ) hS).mp
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed ha hf (fun i : S => i.property)
    (ht.comp (Filter.tendsto_comap : Tendsto (Subtype.val : S → ι) (l.comap Subtype.val) l))

private theorem affine_square_difference_bound {M a b : ℝ}
    (ha : a ∈ Icc 0 M) (hb : b ∈ Icc 0 M) :
    |(M-a)^2-(M-b)^2| ≤ (2*M) * |a-b| := by
  have heq : (M-a)^2-(M-b)^2 = (b-a)*((M-a)+(M-b)) := by ring
  have hsum : 0 ≤ (M-a)+(M-b) := add_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
  rw [heq, abs_mul, abs_sub_comm, abs_of_nonneg hsum]
  calc
    |a-b| * ((M-a)+(M-b)) ≤ |a-b| * (2*M) :=
      mul_le_mul_of_nonneg_left (by linarith only [ha.1, hb.1]) (abs_nonneg _)
    _ = _ := mul_comm _ _

/-- The scalar primitive part of the actual averaged action passes to the
original bounded representative in its genuine local Lp class. -/
private theorem HasEnergyOnOpen.source_primitive_pairing_tendsto {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (η : PParabolic.Analysis.smoothTestSubmodule U)
    (hη01 : ∀ y, η.val y ∈ Icc 0 1) {M : ℝ} (hM : 0 ≤ M)
    (hr : ∀ᵐ y ∂volume.restrict U, u y ∈ Icc 0 M) :
    Integrable (fun y => (M-u y)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z => η.val z ^ p.val) y) volume ∧
    Tendsto (fun h => ∫ y, (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)^2 *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z => η.val z ^ p.val) y) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y, (M-u y)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z => η.val z ^ p.val) y)) := by
  let K := tsupport η.val
  let μ := volume.restrict K
  let w : PParabolic.Space n × ℝ → ℝ := fun y => η.val y ^ p.val
  obtain ⟨hC, hc, _, _, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.source_cutoff_power_data p η.property.1 η.property.2.1 hη01
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr η.property.2.1.measure_lt_top.ne
  have huK := (hu.memLp_compact hU η.property.2.1 η.property.2.2).1
  have hrK : ∀ᵐ y ∂μ, u y ∈ Icc 0 M := ae_mono
    (Measure.restrict_mono η.property.2.2 le_rfl) hr
  have huTop : MemLp u ∞ μ := memLp_top_of_bound huK.aestronglyMeasurable M (hrK.mono fun y hy => by
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    exact hy.2)
  have hW : MemLp (fun y => M-u y) ∞ μ := (memLp_const M).sub huTop
  have hSqTop : MemLp (fun y => (M-u y)^2) ∞ μ := by
    simpa only [Pi.mul_apply, pow_two] using! hW.mul (r := ∞) hW
  have hSq : MemLp (fun y => (M-u y)^2) p.q μ := hSqTop.mono_exponent le_top
  have hdt : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w) p.dual.q μ :=
    ((hC.continuous_fderiv (by decide)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ (0, 1))
  obtain ⟨δ, hδ, hbnd⟩ := (Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen.source_average_bounds_compact (hu := hu) hU hM hr η.property.2.1 η.property.2.2)
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 δ := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)] with h hh hhd
    exact ⟨hh, hhd⟩
  have hm := hu.source_averages_memLp_compact_eventually hU K η.property.2.1 η.property.2.2
  have hSqs : ∀ᶠ h in 𝓝[>] (0 : ℝ), MemLp (fun y => (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)^2) p.q μ := by
    filter_upwards [hm, hsmall] with h hh hhd
    have hV : MemLp (PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h) ∞ μ := memLp_top_of_bound hh.1.aestronglyMeasurable M
      ((hbnd h hhd).mono fun y hy => by rw [Real.norm_eq_abs, abs_of_nonneg hy.1]; exact hy.2)
    have hWh : MemLp (fun y => M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y) ∞ μ := (memLp_const M).sub hV
    have hSh : MemLp (fun y => (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)^2) ∞ μ := by
      simpa only [Pi.mul_apply, pow_two] using! hWh.mul (r := ∞) hWh
    exact hSh.mono_exponent le_top
  have htV := (hu.source_averages_tendsto_compact hU K η.property.2.1 η.property.2.2).1
  have htSq : Tendsto (fun h => eLpNorm
      (fun y => (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)^2-(M-u y)^2) p.q μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_eLpNorm_of_eventual_norm_le_mul htV
    · filter_upwards [hsmall] with h hh
      filter_upwards [hbnd h hh, hrK] with y hy huv
      exact affine_square_difference_bound hy huv
    · exact hSqs.mono fun h hh => (hh.sub hSq).aestronglyMeasurable
  have ht := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_mul_fixed_eventually p hdt hSq hSqs htSq
  have hws : tsupport w ⊆ K := by
    apply closure_mono
    intro y hy
    by_contra hny
    exact hy (by change η.val y ^ p.val = 0
                 rw [Function.notMem_support.mp hny, Real.zero_rpow p.pos.ne'])
  have hzero (y : PParabolic.Space n × ℝ) (hy : y ∉ K) : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w y = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ w z (0, 1))
      (fun hz => hy (hws (tsupport_fderiv_apply_subset ℝ (0, 1) hz)))
  have heq (f : PParabolic.Space n × ℝ → ℝ) : (∫ y, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w y * f y ∂μ) =
      ∫ y, f y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [hzero y hy, zero_mul])]
    congr 1
    funext y
    exact mul_comm _ _
  have hI : Integrable (fun y => (M-u y)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w y) volume := by
    let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
    have hi : Integrable (fun y => (M-u y)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w y) μ := by
      simpa only [Pi.mul_apply] using! hSq.integrable_mul hdt
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero hi
    intro y hy
    rw [hzero y hy, mul_zero]
  refine ⟨hI, ?_⟩
  simpa only [heq] using ht

end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Weak.Raw

/-- The cutoff-flux cross term converges with the averaged original flux
and original scalar representative, on arbitrary compact support. -/
private theorem HasEnergyOnOpen.source_cutoff_cross_pairing_tendsto {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (η : PParabolic.Analysis.smoothTestSubmodule U)
    (hη01 : ∀ y, η.val y ∈ Icc 0 1) (M : ℝ) :
    Integrable (fun y => (M-u y) * inner ℝ (PParabolic.Equation.pFlux p (G y))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z => η.val z ^ p.val) y)) volume ∧
    Tendsto (fun h => ∫ y, (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y) *
      inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage (fun z => PParabolic.Equation.pFlux p (G z)) h y)
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z => η.val z ^ p.val) y)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y, (M-u y) * inner ℝ (PParabolic.Equation.pFlux p (G y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z => η.val z ^ p.val) y))) := by
  let K := tsupport η.val
  let μ := volume.restrict K
  let w : PParabolic.Space n × ℝ → ℝ := fun y => η.val y ^ p.val
  let Q := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w
  obtain ⟨hC, hc, _, _, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.source_cutoff_power_data p η.property.1 η.property.2.1 hη01
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr η.property.2.1.measure_lt_top.ne
  have hws : tsupport w ⊆ K := by
    apply closure_mono
    intro y hy
    by_contra hny
    exact hy (by change η.val y ^ p.val = 0
                 rw [Function.notMem_support.mp hny, Real.zero_rpow p.pos.ne'])
  have hQzero (y : PParabolic.Space n × ℝ) (hy : y ∉ K) : Q y = 0 := by
    apply PiLp.ext
    intro i
    exact image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ w z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))
      (fun hz => hy (hws (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i, 0) hz)))
  obtain ⟨C, hCQ⟩ := (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hc).exists_bound_of_continuous
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 hC)
  have hQtop : MemLp Q ∞ μ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 hC hc ∞ μ
  obtain ⟨huK, hGK⟩ := hu.memLp_compact hU η.property.2.1 η.property.2.2
  have hF := PParabolic.Equation.Internal.memLp_pFlux p hGK
  let B : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => (M-u y) • Q y
  let Bs : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun h y => (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y) • Q y
  have hB : MemLp B p.q μ := by
    simpa only [B, Pi.smul_apply] using! ((memLp_const M).sub huK).smul (r := p.q) hQtop
  have hm := hu.source_averages_memLp_compact_eventually hU K η.property.2.1 η.property.2.2
  have hBs : ∀ᶠ h in 𝓝[>] (0 : ℝ), MemLp (Bs h) p.q μ := by
    filter_upwards [hm] with h hh
    simpa only [Bs, Pi.smul_apply] using! ((memLp_const M).sub hh.1).smul (r := p.q) hQtop
  obtain ⟨htV, _, htF⟩ := hu.source_averages_tendsto_compact hU K η.property.2.1 η.property.2.2
  have htB : Tendsto (fun h => eLpNorm (fun y => Bs h y-B y) p.q μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_eLpNorm_of_eventual_norm_le_mul htV
    · apply Eventually.of_forall
      intro h
      filter_upwards with y
      change ‖(M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y) • Q y-(M-u y) • Q y‖ ≤
        C*‖PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y-u y‖
      rw [← sub_smul, norm_smul, Real.norm_eq_abs,
        show (M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)-(M-u y) = u y-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y by ring,
        abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left (hCQ y) (abs_nonneg _)).trans_eq (mul_comm _ _)
    · exact hBs.mono fun h hh => (hh.sub hB).aestronglyMeasurable
  have ht := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_dual_inner_of_eLpNorm p hF hB
    (by filter_upwards [hm, hBs] with h hh hBsh; exact ⟨hh.2.2, hBsh⟩) htF htB
  have heq (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (v : PParabolic.Space n × ℝ → ℝ) :
      (∫ y, inner ℝ (F y) ((M-v y) • Q y) ∂μ) =
        ∫ y, (M-v y) * inner ℝ (F y) (Q y) := by
    simp_rw [real_inner_smul_right]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by rw [hQzero y hy, inner_zero_right, mul_zero])
  have hI : Integrable (fun y => (M-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (Q y)) volume := by
    have hi : Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (G y)) (B y)) μ :=
      PParabolic.Analysis.Internal.integrable_dual_inner p hF hB
    have hi' : Integrable (fun y => (M-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (Q y)) μ := by
      simpa only [B, real_inner_smul_right] using hi
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero hi'
    intro y hy
    rw [hQzero y hy, inner_zero_right, mul_zero]
  refine ⟨hI, ?_⟩
  change Tendsto (fun h => ∫ y, inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage (fun z => PParabolic.Equation.pFlux p (G z)) h y)
    ((M-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y) • Q y) ∂μ) _
    (𝓝 (∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) ((M-u y) • Q y) ∂μ)) at ht
  simpa only [heq] using ht

end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Weak.Raw

/-- The complete literal fixed-h action converges to the original bounded
cutoff action. Both coefficients in each flux pairing converge strongly. -/
private theorem HasEnergyOnOpen.source_action_tendsto {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (η : PParabolic.Analysis.smoothTestSubmodule U)
    (hη01 : ∀ y, η.val y ∈ Icc 0 1) {M : ℝ} (hM : 0 ≤ M)
    (hr : ∀ᵐ y ∂volume.restrict U, u y ∈ Icc 0 M) :
    Tendsto (fun h => PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceAveragedCutoffAction p u G η.val M h) (𝓝[>] (0 : ℝ))
      (𝓝 ((1/2 : ℝ) * (∫ y, (M-u y)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z => η.val z ^ p.val) y) -
        (∫ y, η.val y ^ p.val * ‖G y‖ ^ p.val) +
        ∫ y, (M-u y) * inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z => η.val z ^ p.val) y))) := by
  let K := tsupport η.val
  let μ := volume.restrict K
  let w : PParabolic.Space n × ℝ → ℝ := fun y => η.val y ^ p.val
  let Q := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w
  obtain ⟨hC, hc, _, hgrad, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.source_cutoff_power_data p η.property.1 η.property.2.1 hη01
  have hws : tsupport w ⊆ K := by
    apply closure_mono
    intro y hy
    by_contra hny
    exact hy (by change η.val y ^ p.val = 0
                 rw [Function.notMem_support.mp hny, Real.zero_rpow p.pos.ne'])
  have hwzero (y : PParabolic.Space n × ℝ) (hy : y ∉ K) : w y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz => hy (hws hz))
  have hQzero (y : PParabolic.Space n × ℝ) (hy : y ∉ K) : Q y = 0 := by
    apply PiLp.ext
    intro i
    exact image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ w z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))
      (fun hz => hy (hws (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i, 0) hz)))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr η.property.2.1.measure_lt_top.ne
  have hwtop : MemLp w ∞ μ := hC.continuous.memLp_of_hasCompactSupport hc
  have hQtop : MemLp Q ∞ μ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 hC hc ∞ μ
  have htT := ((Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen.source_primitive_pairing_tendsto (hu := hu) hU η hη01 hM hr)).2
  have htP := (Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen.source_averaged_mixed_pairing_tendsto (hu := hu) hU η hη01)
  have htC := ((Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen.source_cutoff_cross_pairing_tendsto (hu := hu) hU η hη01 M)).2
  have ht := ((htT.const_mul (1/2 : ℝ)).sub htP).add htC
  apply ht.congr'
  filter_upwards [hu.source_averages_memLp_compact_eventually hU K η.property.2.1 η.property.2.2]
      with h hm
  let F := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage (fun z => PParabolic.Equation.pFlux p (G z)) h
  let V := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h
  let v := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h
  have hPiK : Integrable (fun y => w y * inner ℝ (F y) (V y)) μ := by
    have hi := PParabolic.Analysis.Internal.integrable_dual_inner p hm.2.2 (hwtop.smul (r := p.q) hm.2.1)
    change Integrable (fun y => inner ℝ (F y) (w y • V y)) μ at hi
    simpa only [real_inner_smul_right] using hi
  have hB : MemLp (fun y => (M-v y) • Q y) p.q μ := by
    simpa only [Pi.smul_apply] using! ((memLp_const M).sub hm.1).smul (r := p.q) hQtop
  have hCiK : Integrable (fun y => (M-v y) * inner ℝ (F y) (Q y)) μ := by
    simpa only [real_inner_smul_right] using PParabolic.Analysis.Internal.integrable_dual_inner p hm.2.2 hB
  have hPi : Integrable (fun y => w y * inner ℝ (F y) (V y)) volume := by
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero hPiK
    intro y hy
    rw [hwzero y hy, zero_mul]
  have hCi : Integrable (fun y => (M-v y) * inner ℝ (F y) (Q y)) volume := by
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero hCiK
    intro y hy
    rw [hQzero y hy, inner_zero_right, mul_zero]
  have halg (y : PParabolic.Space n × ℝ) :
      inner ℝ (F y) (-(η.val y ^ p.val) • V y +
        (p.val * η.val y ^ (p.val-1) * (M-v y)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y) =
      -(w y * inner ℝ (F y) (V y)) + (M-v y) * inner ℝ (F y) (Q y) := by
    dsimp only [Q]
    rw [hgrad, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right]
    dsimp only [w]
    ring
  have hsplit := integral_add hPi.neg hCi
  simp only [Pi.neg_apply] at hsplit
  change (1/2 : ℝ)*(∫ y, (M-v y)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w y) -
      (∫ y, w y*inner ℝ (F y) (V y)) + (∫ y, (M-v y)*inner ℝ (F y) (Q y)) =
    PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceAveragedCutoffAction p u G η.val M h
  unfold PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceAveragedCutoffAction
  simp_rw [show PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage (fun z => PParabolic.Equation.pFlux p (G z)) h = F from rfl,
    show PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h = V from rfl, show PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h = v from rfl, halg]
  rw [hsplit, integral_neg]
  ring

end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Weak.Raw

/-- The dimension-independent bounded cutoff energy estimate, obtained from
the complete actual averaged action and Young absorption. -/
private theorem exists_bounded_supersolution_cutoff_energy_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (_hn : 2 ≤ n)
      (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U) (η : PParabolic.Analysis.smoothTestSubmodule U),
      (∀ y, η.val y ∈ Icc 0 1) → ∀ M : ℝ, 0 ≤ M →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G → (∀ᵐ y ∂volume.restrict U, u y ∈ Icc 0 M) →
      (∫⁻ y, ENNReal.ofReal (η.val y ^ p.val * ‖G y‖ ^ p.val)) ≤
        ENNReal.ofReal (C * M^2 *
          (∫ y, η.val y ^ (p.val-1) * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y|) +
          C * M ^ p.val * (∫ y, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y‖ ^ p.val)) := by
  obtain ⟨Cy, hCy, hY⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_lower_cutoff_young_constant p p.val le_rfl
  let C := p.val + 2*Cy
  refine ⟨C, add_pos p.pos (mul_pos (by norm_num) hCy), ?_⟩
  intro n _hn U hU η hη01 M hM u G hu hr
  let K := tsupport η.val
  let μ := volume.restrict K
  let w : PParabolic.Space n × ℝ → ℝ := fun y => η.val y ^ p.val
  let E : PParabolic.Space n × ℝ → ℝ := fun y => w y * ‖G y‖ ^ p.val
  let T : PParabolic.Space n × ℝ → ℝ := fun y => (M-u y)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w y
  let X : PParabolic.Space n × ℝ → ℝ := fun y => (M-u y) * inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w y)
  let A : PParabolic.Space n × ℝ → ℝ := fun y => η.val y ^ (p.val-1) * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y|
  let D : PParabolic.Space n × ℝ → ℝ := fun y => ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y‖ ^ p.val
  obtain ⟨hC, hc, _, hgrad, htime⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.source_cutoff_power_data p η.property.1 η.property.2.1 hη01
  have hp1 : 0 < p.val-1 := sub_pos.mpr p.one_lt
  have hws : tsupport w ⊆ K := by
    apply closure_mono
    intro y hy
    by_contra hny
    exact hy (by change η.val y ^ p.val = 0
                 rw [Function.notMem_support.mp hny, Real.zero_rpow p.pos.ne'])
  have hwtop : MemLp w ∞ μ := hC.continuous.memLp_of_hasCompactSupport hc
  have hpow : Integrable (fun y => ‖G y‖ ^ p.val) μ :=
    hu.1.integrable_gradient_power_compact hU η.property.2.1 η.property.2.2
  have hEiK : Integrable E μ := by
    apply (hpow.mul_of_top_right hwtop).congr
    filter_upwards with y
    simp only [Pi.mul_apply, E]
  have hEi : Integrable E volume := by
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero hEiK
    intro y hy
    have hz : w y = 0 := image_eq_zero_of_notMem_tsupport (fun hz => hy (hws hz))
    simp only [E, hz, zero_mul]
  have hEnn (y : PParabolic.Space n × ℝ) : 0 ≤ E y :=
    mul_nonneg (Real.rpow_nonneg (hη01 y).1 _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hTi : Integrable T volume := ((Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen.source_primitive_pairing_tendsto (hu := hu.1) hU η hη01 hM hr)).1
  have hXi : Integrable X volume := ((Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen.source_cutoff_cross_pairing_tendsto (hu := hu.1) hU η hη01 M)).1
  have hAc : Continuous A :=
    (η.property.1.continuous.rpow_const (fun _ => Or.inr hp1.le)).mul
      (((η.property.1.continuous_fderiv (by simp)).clm_apply continuous_const).abs)
  have hAs : Function.support A ⊆ K := by
    intro y hy
    by_contra hny
    exact hy (by simp only [A, image_eq_zero_of_notMem_tsupport hny, Real.zero_rpow hp1.ne', zero_mul])
  have hAi : Integrable A volume := hAc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact η.property.2.1 hAs)
  have hDp := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient η.property.1 η.property.2.1 p.q volume).norm_rpow
    p.q_ne_zero ENNReal.ofReal_ne_top
  have hDi : Integrable D volume := memLp_one_iff_integrable.mp
    (by simpa only [p.q_toReal] using hDp)
  have hAnn (y : PParabolic.Space n × ℝ) : 0 ≤ A y := mul_nonneg (Real.rpow_nonneg (hη01 y).1 _) (abs_nonneg _)
  have hDnn (y : PParabolic.Space n × ℝ) : 0 ≤ D y := Real.rpow_nonneg (norm_nonneg _) _
  have hrK := (ae_restrict_iff' η.property.2.1.measurableSet).mp
    (ae_mono (Measure.restrict_mono η.property.2.2 le_rfl) hr)
  have hTpoint : ∀ᵐ y ∂volume, T y ≤ (p.val*M^2) * A y := by
    filter_upwards [hrK] with y hy
    by_cases hyK : y ∈ K
    · have hbounds := hy hyK
      have hW0 : 0 ≤ M-u y := sub_nonneg.mpr hbounds.2
      have hWM : M-u y ≤ M := sub_le_self M hbounds.1
      have hsq : (M-u y)^2 ≤ M^2 := (sq_le_sq₀ hW0 hM).2 hWM
      calc
        T y ≤ (M-u y)^2 * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w y| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
        _ ≤ M^2 * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w y| := mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
        _ = (p.val*M^2) * A y := by
          rw [htime, abs_mul, abs_mul, abs_of_pos p.pos,
            abs_of_nonneg (Real.rpow_nonneg (hη01 y).1 _)]
          dsimp only [A]
          ring
    · have hz : η.val y = 0 := image_eq_zero_of_notMem_tsupport hyK
      change (M-u y)^2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z => η.val z ^ p.val) y ≤ (p.val*M^2)*A y
      rw [htime y, hz, Real.zero_rpow hp1.ne']
      simp only [A, hz, Real.zero_rpow hp1.ne', mul_zero, zero_mul, le_refl]
  have hXpoint : ∀ᵐ y ∂volume, X y ≤ (1/2 : ℝ)*E y + (Cy*M^p.val)*D y := by
    filter_upwards [hrK] with y hy
    by_cases hyK : y ∈ K
    · have hbounds := hy hyK
      have hW0 : 0 ≤ M-u y := sub_nonneg.mpr hbounds.2
      have hWM : M-u y ≤ M := sub_le_self M hbounds.1
      have hYy := hY (M-u y) ‖G y‖ (η.val y) ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y‖
        hW0 (norm_nonneg _) (hη01 y).1 (norm_nonneg _)
      rw [sub_self, Real.rpow_zero, mul_one] at hYy
      have hinner : inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y) ≤
          ‖PParabolic.Equation.pFlux p (G y)‖ * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have hXB : X y ≤ p.val*(M-u y)*‖G y‖^(p.val-1)*η.val y^(p.val-1)*
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y‖ := by
        calc
          X y = ((M-u y)*(p.val*η.val y^(p.val-1))) *
              inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y) := by
            rw [show X y = (M-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w y) from rfl,
              hgrad, real_inner_smul_right]
            ring
          _ ≤ ((M-u y)*(p.val*η.val y^(p.val-1))) *
              (‖PParabolic.Equation.pFlux p (G y)‖ * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y‖) :=
            mul_le_mul_of_nonneg_left hinner
              (mul_nonneg hW0 (mul_nonneg p.pos.le (Real.rpow_nonneg (hη01 y).1 _)))
          _ = _ := by rw [PParabolic.Equation.Internal.norm_pFlux]; ring
      have hpowM : (M-u y)^p.val ≤ M^p.val := Real.rpow_le_rpow hW0 hWM p.pos.le
      calc
        X y ≤ (1/2 : ℝ)*E y + (Cy*(M-u y)^p.val)*D y := by
          simpa only [E, w, D, mul_assoc] using hXB.trans hYy
        _ ≤ (1/2 : ℝ)*E y + (Cy*M^p.val)*D y := by
          apply add_le_add le_rfl
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowM hCy.le) (hDnn y)
    · have hz : η.val y = 0 := image_eq_zero_of_notMem_tsupport hyK
      have hdη : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y = 0 := by
        apply PiLp.ext
        intro i
        exact image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ η.val z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))
          (fun hz => hyK (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i, 0) hz))
      simp only [X, E, D, w, hgrad, hz, hdη, smul_zero, inner_zero_right, mul_zero,
        Real.zero_rpow p.pos.ne', zero_mul, norm_zero, add_zero, le_refl]
  have hTb := integral_mono_ae hTi (hAi.const_mul (p.val*M^2)) hTpoint
  rw [integral_const_mul] at hTb
  have hXb := integral_mono_ae hXi
    ((hEi.const_mul (1/2 : ℝ)).add (hDi.const_mul (Cy*M^p.val))) hXpoint
  have hsplit := integral_add (hEi.const_mul (1/2 : ℝ)) (hDi.const_mul (Cy*M^p.val))
  change (∫ y, X y) ≤ ∫ y, (1/2 : ℝ)*E y + (Cy*M^p.val)*D y at hXb
  rw [hsplit, integral_const_mul, integral_const_mul] at hXb
  have haction : 0 ≤ (1/2 : ℝ)*(∫ y, T y) - (∫ y, E y) + ∫ y, X y :=
    ge_of_tendsto ((Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen.source_action_tendsto (hu := hu.1) hU η hη01 hM hr))
      (((Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.source_action_nonneg_eventually (hu := hu) hU η hη01 hM hr)).mono fun _ hh => hh.2)
  have hEnergy : (∫ y, E y) ≤ p.val*M^2*(∫ y, A y) + 2*Cy*M^p.val*(∫ y, D y) := by
    linarith only [haction, hTb, hXb]
  have hAint : 0 ≤ ∫ y, A y := integral_nonneg hAnn
  have hDint : 0 ≤ ∫ y, D y := integral_nonneg hDnn
  have hfinal : (∫ y, E y) ≤ C*M^2*(∫ y, A y) + C*M^p.val*(∫ y, D y) := by
    apply hEnergy.trans
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [hCy]) (sq_nonneg M)) hAint
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [p.pos])
          (Real.rpow_nonneg hM _)) hDint
  change (∫⁻ y, ENNReal.ofReal (E y)) ≤
    ENNReal.ofReal (C*M^2*(∫ y, A y) + C*M^p.val*(∫ y, D y))
  rw [← ofReal_integral_eq_lintegral_ofReal hEi (Eventually.of_forall hEnn)]
  exact ENNReal.ofReal_le_ofReal hfinal

end Wiener.LocalEnergy.Weak.Raw

namespace Wiener.LocalEnergy.Weak.Raw

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.exists_bounded_supersolution_cutoff_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (_hn : 2 ≤ n)
      (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
      (η : PParabolic.Analysis.smoothTestSubmodule U), (∀ y, η.val y ∈ Icc 0 1) →
      ∀ (M : ℝ), 0 ≤ M →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ y ∂volume.restrict U, u y ∈ Icc 0 M) →
      (∃ L : ℝ≥0, LipschitzWith L (fun y => η.val y ^ p.val)) ∧
      (∫⁻ y, ENNReal.ofReal (η.val y ^ p.val * ‖G y‖ ^ p.val)) ≤
        ENNReal.ofReal (C * M^2 *
          (∫ y, η.val y ^ (p.val - 1) * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y|) +
          C * M ^ p.val * (∫ y, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y‖ ^ p.val)) ∧
      Tendsto (fun h => eLpNorm
        (fun y => PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y - G y) p.q
        (volume.restrict (tsupport η.val))) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h => eLpNorm
        (fun y => PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage (fun z => PParabolic.Equation.pFlux p (G z)) h y - PParabolic.Equation.pFlux p (G y))
        (ENNReal.ofReal p.conjugate) (volume.restrict (tsupport η.val)))
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h => ∫ y, η.val y ^ p.val *
        inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage (fun z => PParabolic.Equation.pFlux p (G z)) h y)
          (PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y)) (𝓝[>] 0)
        (𝓝 (∫ y, η.val y ^ p.val * ‖G y‖ ^ p.val)) ∧
      (∀ᶠ h in 𝓝[>] (0 : ℝ),
        (∀ᵐ y ∂volume.restrict (tsupport η.val),
          0 ≤ η.val y ^ p.val * (M - PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)) ∧
        0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceAveragedCutoffAction p u G η.val M h ∧
        ∃ (L : Set (PParabolic.Space n × ℝ)) (φ : ℕ → PParabolic.Analysis.smoothTestSubmodule U),
          IsCompact L ∧ L ⊆ U ∧
          (∀ j, tsupport (φ j).val ⊆ L ∧ ∀ y, 0 ≤ (φ j).val y) ∧
          Tendsto (fun j => eLpNorm (fun y => (φ j).val y -
            η.val y ^ p.val * (M - PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)) p.q volume)
            atTop (𝓝 0) ∧
          Tendsto (fun j => eLpNorm (fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val y -
            (-(η.val y ^ p.val) • PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h y +
              (p.val * η.val y ^ (p.val - 1) * (M - PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y)) •
                PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) p.q volume) atTop (𝓝 0) ∧
          (∀ j, Integrable (fun y =>
            -PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j).val y +
            inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage (fun z => PParabolic.Equation.pFlux p (G z)) h y)
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val y)) volume) ∧
          Tendsto (fun j => ∫ y, (-PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage u h y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j).val y +
            inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage (fun z => PParabolic.Equation.pFlux p (G z)) h y)
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val y)))
            atTop (𝓝 (PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceAveragedCutoffAction p u G η.val M h))) := by
  obtain ⟨C, hC, henergy⟩ := Wiener.LocalEnergy.Weak.Raw.exists_bounded_supersolution_cutoff_energy_constant p
  refine ⟨C, hC, ?_⟩
  intro n hn U hU η hη01 M hM u G hu hr
  have havg := hu.1.source_averages_tendsto_compact hU (tsupport η.val)
    η.property.2.1 η.property.2.2
  exact ⟨(PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.source_cutoff_power_data p η.property.1 η.property.2.1 hη01).2.2.1,
    henergy n hn U hU η hη01 M hM u G hu hr, havg.2.1, havg.2.2,
    (Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen.source_averaged_mixed_pairing_tendsto (hu := hu.1) hU η hη01),
    (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.source_cutoff_testing_eventually (hu := hu) hU η hη01 hM hr)⟩

end Wiener.LocalEnergy.Weak.Raw
