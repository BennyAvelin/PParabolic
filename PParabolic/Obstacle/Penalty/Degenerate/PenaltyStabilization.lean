/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.Degenerate.PenaltyWaveSupport
public import PParabolic.Regularity.Singular.Comparison.RestrictedEnergy
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.CutoffMap
public import PParabolic.Existence.CauchyDirichlet.Uniqueness
public import PParabolic.Existence.Reaction.HorizonRestriction
public import PParabolic.Analysis.SmoothCompactCutoff
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.HPath
end Wiener.Evolution.HPath
namespace Wiener.Evolution.IsEvolutionSolution
end Wiener.Evolution.IsEvolutionSolution
namespace Wiener.Evolution.IsEvolutionWitness
end Wiener.Evolution.IsEvolutionWitness
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped ENNReal Topology NNReal
namespace Wiener.Evolution

variable {n : ℕ} {U D : Set (PParabolic.Space n)}

/-- The literal zero extension of an L2 class is again an L2 class. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.memLp_value_zeroExtension (hoU : IsOpen U) (u : PParabolic.FunctionSpaces.ValueLp U) :
    MemLp (U.indicator (u : PParabolic.Space n → ℝ)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
  ((memLp_indicator_iff_restrict hoU.measurableSet.nullMeasurableSet).mpr (Lp.memLp u)).restrict D

@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.valueZeroExtensionFun (hoU : IsOpen U) (u : PParabolic.FunctionSpaces.ValueLp U) : PParabolic.FunctionSpaces.ValueLp D :=
  (PParabolic.Obstacle.Internal.Evolution.memLp_value_zeroExtension hoU u).toLp (U.indicator (u : PParabolic.Space n → ℝ))

private theorem valueZeroExtensionFun_ae (hoU : IsOpen U) (u : PParabolic.FunctionSpaces.ValueLp U) :
    (PParabolic.Obstacle.Internal.Evolution.valueZeroExtensionFun (D := D) hoU u : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      U.indicator (u : PParabolic.Space n → ℝ) :=
  (PParabolic.Obstacle.Internal.Evolution.memLp_value_zeroExtension hoU u).coeFn_toLp

/-- Continuous linear zero extension on the actual spatial L2 carriers. -/
@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.valueZeroExtension (hoU : IsOpen U) (hUD : U ⊆ D) :
    PParabolic.FunctionSpaces.ValueLp U →L[ℝ] PParabolic.FunctionSpaces.ValueLp D :=
  LinearMap.mkContinuous
    { toFun := PParabolic.Obstacle.Internal.Evolution.valueZeroExtensionFun hoU
      map_add' u v := by
        apply Lp.ext
        filter_upwards [Wiener.Evolution.valueZeroExtensionFun_ae (D := D) hoU (u+v),
          Wiener.Evolution.valueZeroExtensionFun_ae (D := D) hoU u,
          Wiener.Evolution.valueZeroExtensionFun_ae (D := D) hoU v,
          Lp.coeFn_add (PParabolic.Obstacle.Internal.Evolution.valueZeroExtensionFun (D := D) hoU u)
            (PParabolic.Obstacle.Internal.Evolution.valueZeroExtensionFun (D := D) hoU v),
          PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae (D := D) (hoU := hoU)
            (Lp.coeFn_add u v)] with x huv hu hv ha hi
        rw [huv, ha, Pi.add_apply, hu, hv, hi]
        exact congrFun (Set.indicator_add U _ _) x
      map_smul' r u := by
        apply Lp.ext
        filter_upwards [Wiener.Evolution.valueZeroExtensionFun_ae (D := D) hoU (r • u),
          Wiener.Evolution.valueZeroExtensionFun_ae (D := D) hoU u,
          Lp.coeFn_smul r (PParabolic.Obstacle.Internal.Evolution.valueZeroExtensionFun (D := D) hoU u),
          PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae (D := D) (hoU := hoU)
            (Lp.coeFn_smul r u)] with x hru hu hs hi
        simp only [RingHom.id_apply]
        rw [hru, hs, Pi.smul_apply, hu, hi]
        exact Set.indicator_const_smul_apply U r (u : PParabolic.Space n → ℝ) x }
    1 (fun u => by
      change ‖PParabolic.Obstacle.Internal.Evolution.valueZeroExtensionFun (D := D) hoU u‖ ≤ 1 * ‖u‖
      rw [one_mul, Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (Wiener.Evolution.valueZeroExtensionFun_ae (D := D) hoU u),
        eLpNorm_indicator_eq_eLpNorm_restrict hoU.measurableSet.nullMeasurableSet]
      change (eLpNorm (u : PParabolic.Space n → ℝ) 2 ((volume.restrict D).restrict U)).toReal ≤
        (eLpNorm (u : PParabolic.Space n → ℝ) 2 (volume.restrict U)).toReal
      rw [Measure.restrict_restrict_of_subset hUD])

theorem _root_.PParabolic.Obstacle.Internal.Evolution.valueZeroExtension_ae (hoU : IsOpen U) (hUD : U ⊆ D) (u : PParabolic.FunctionSpaces.ValueLp U) :
    (PParabolic.Obstacle.Internal.Evolution.valueZeroExtension hoU hUD u : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      U.indicator (u : PParabolic.Space n → ℝ) := Wiener.Evolution.valueZeroExtensionFun_ae hoU u

@[expose] def _root_.PParabolic.FunctionSpaces.Evolution.HPath.spatialZeroExtension (hoU : IsOpen U) (hUD : U ⊆ D)
    {b T : ℝ} (u : PParabolic.FunctionSpaces.Evolution.HPath U b T) : PParabolic.FunctionSpaces.Evolution.HPath D b T :=
  ⟨fun t => PParabolic.Obstacle.Internal.Evolution.valueZeroExtension hoU hUD (u t),
    (PParabolic.Obstacle.Internal.Evolution.valueZeroExtension hoU hUD).continuous.comp u.continuous⟩

/-- Pairing the extended H value with an outer test is the original integral. -/
private theorem valueZeroExtension_inner (hoU : IsOpen U) (hUD : U ⊆ D)
    (u : PParabolic.FunctionSpaces.ValueLp U) (v : PParabolic.FunctionSpaces.ValueLp D) :
    inner ℝ (PParabolic.Obstacle.Internal.Evolution.valueZeroExtension hoU hUD u) v =
      ∫ x, inner ℝ (u x) (v x) ∂PParabolic.FunctionSpaces.spatialMeasure U := by
  rw [L2.inner_def]
  apply PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.integral_eq_inner_of_indicator hoU hUD
  filter_upwards [PParabolic.Obstacle.Internal.Evolution.valueZeroExtension_ae hoU hUD u] with x hx
  rw [hx]
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem hxU, indicator_of_mem hxU]
  · rw [indicator_of_notMem hxU, indicator_of_notMem hxU, inner_zero_left]

variable {hn : 2 ≤ n} {p : PParabolic.Exponent} {hoU : IsOpen U} {hoD : IsOpen D}
  {hbU : Bornology.IsBounded U} {hbD : Bornology.IsBounded D}

/-- The genuine inner test obtained from an arbitrary outer test. -/
@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.cutoffRestriction (hUD : U ⊆ D)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ 1 χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ U) :
    PParabolic.FunctionSpaces.DirichletSpace hn p hoD hbD →L[ℝ] PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU :=
  (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier hn hbU χ hχ hcχ hsχ).comp
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD).comp
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap)

private theorem cutoffRestriction_value_ae (hUD : U ⊆ D)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ 1 χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ U) (v : PParabolic.FunctionSpaces.DirichletSpace hn p hoD hbD) :
    (PParabolic.Obstacle.Internal.Evolution.cutoffRestriction (hoU := hoU) (hbU := hbU) hUD χ hχ hcχ hsχ v).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
      fun x => χ x * v.scalarLp x := by
  filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae hn hbU χ hχ hcχ hsχ
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap v)),
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_value_ae p hoD hoU hUD
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap v)] with x hx hr
  rw [hr, PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst] at hx
  exact hx

private theorem cutoffRestriction_gradient_ae (hUD : U ⊆ D)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ 1 χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ U) (v : PParabolic.FunctionSpaces.DirichletSpace hn p hoD hbD) :
    (PParabolic.Obstacle.Internal.Evolution.cutoffRestriction (hoU := hoU) (hbU := hbU) hUD χ hχ hcχ hsχ v).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
      fun x => χ x • v.gradientLp x + v.scalarLp x • PParabolic.FunctionSpaces.smoothSpatialGradient χ x := by
  filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_gradient_ae hn hbU χ hχ hcχ hsχ
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap v)),
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_value_ae p hoD hoU hUD
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap v),
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_gradient_ae p hoD hoU hUD
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap v)] with x hx hr hg
  rw [hr, hg, PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst,
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] at hx
  exact hx

/-- Vanishing of a Sobolev value on the open collar forces its physical gradient
there to vanish as well. -/
private theorem dirichlet_gradient_zero_off_closed {K : Set (PParabolic.Space n)} (hK : IsClosed K)
    (z : PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU)
    (hz : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, x ∉ K → z.scalarLp x = 0) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, x ∉ K → z.gradientLp x = 0 := by
  have hg := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_zero_off_closed p hoU hK
    (fun i => (Lp.memLp z.gradientLp).eval_piLp i)
    (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap z).property hz
  filter_upwards [Filter.eventually_all.mpr hg] with x hx hnot
  exact PiLp.ext (fun i => hx i hnot)


private theorem zeroExtension_toValueLp_eq (hUD : U ⊆ D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (z : PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU) :
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hoD) (hbD := hbD) hUD z)) hp) =
      PParabolic.Obstacle.Internal.Evolution.valueZeroExtension hoU hUD ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) hp)) := by
  apply Lp.ext
  exact (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_toValueLp_ae hUD hp z).trans
    (PParabolic.Obstacle.Internal.Evolution.valueZeroExtension_ae hoU hUD ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) hp))).symm

private theorem cutoff_one_gradient_zero {K : Set (PParabolic.Space n)}
    {χ : PParabolic.Space n → ℝ} (hχone : ∀ᶠ x in 𝓝ˢ K, χ x = 1) {x : PParabolic.Space n}
    (hx : x ∈ K) : χ x = 1 ∧ PParabolic.FunctionSpaces.smoothSpatialGradient χ x = 0 := by
  have he : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
    eventually_nhdsSet_iff_forall.mp hχone x hx
  refine ⟨he.eq_of_nhds, ?_⟩
  have hd : fderiv ℝ χ x = 0 := he.fderiv_eq.trans (fderiv_const_apply _)
  apply PiLp.ext
  intro i
  change fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
  rw [hd, zero_apply]

private theorem zeroExtension_inner_cutoffRestriction (hUD : U ⊆ D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    {K : Set (PParabolic.Space n)} (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ U)
    (hχone : ∀ᶠ x in 𝓝ˢ K, χ x = 1)
    (u : PParabolic.FunctionSpaces.ValueLp U) (hu : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, x ∉ K → u x = 0)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p hoD hbD) :
    inner ℝ (PParabolic.Obstacle.Internal.Evolution.valueZeroExtension hoU hUD u) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) =
      inner ℝ u ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.Obstacle.Internal.Evolution.cutoffRestriction (hoU := hoU) (hbU := hbU) hUD χ hχ hcχ hsχ v)) hp)) := by
  rw [valueZeroExtension_inner, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,
    (PParabolic.Obstacle.Internal.Evolution.cutoffRestriction (hoU := hoU) (hbU := hbU) hUD χ hχ hcχ hsχ v).toValueLp_ae hp,
    cutoffRestriction_value_ae (hoU := hoU) (hbU := hbU) hUD χ hχ hcχ hsχ v,
    ((v.toValueLp_ae hp).filter_mono (ae_mono (Measure.restrict_mono hUD le_rfl)))]
      with x hx hv hcut hvraw
  rw [hv,hcut,hvraw]
  by_cases hxK : x ∈ K
  · rw [(cutoff_one_gradient_zero hχone hxK).1,one_mul]
  · rw [hx hxK,inner_zero_left,inner_zero_left]

private theorem zeroExtension_flux_cutoffRestriction (hUD : U ⊆ D)
    {K : Set (PParabolic.Space n)} (hK : IsClosed K)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ U)
    (hχone : ∀ᶠ x in 𝓝ˢ K, χ x = 1)
    (z : PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU)
    (hz : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, x ∉ K → z.scalarLp x = 0)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p hoD hbD) :
    (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hoD)
      (hbD := hbD) hUD z).gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
    ∫ x, inner ℝ (PParabolic.Equation.pFlux p (z.gradientLp x))
      ((PParabolic.Obstacle.Internal.Evolution.cutoffRestriction (hoU := hoU) (hbU := hbU) hUD χ hχ hcχ hsχ v).gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure U := by
  have heq : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hoD)
      (hbD := hbD) hUD z).gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (z.gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure U := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.integral_eq_inner_of_indicator hoU hUD
    filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_gradientLp_ae (hoD := hoD)
      (hbD := hbD) hUD z] with x hx
    rw [hx]
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU,indicator_of_mem hxU]
    · rw [indicator_of_notMem hxU,indicator_of_notMem hxU,PParabolic.Equation.Internal.pFlux_zero,inner_zero_left]
  rw [heq]
  apply integral_congr_ae
  filter_upwards [dirichlet_gradient_zero_off_closed hK z hz,
    cutoffRestriction_gradient_ae (hoU := hoU) (hbU := hbU) hUD χ hχ hcχ hsχ v]
    with x hx hcut
  rw [hcut]
  by_cases hxK : x ∈ K
  · obtain ⟨hone,hgrad⟩ := cutoff_one_gradient_zero hχone hxK
    rw [hone,hgrad,one_smul,smul_zero,add_zero]
  · rw [hx hxK,PParabolic.Equation.Internal.pFlux_zero,inner_zero_left,inner_zero_left]


private theorem zeroExtension_reaction_cutoffRestriction (hUD : U ⊆ D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    {K : Set (PParabolic.Space n)} (hKU : K ⊆ U)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ U)
    (hχone : ∀ᶠ x in 𝓝ˢ K, χ x = 1)
    (g : PParabolic.Space n → ℝ → ℝ) (hg : ∀ x, x ∉ K → ∀ s, g x s = 0)
    (u : PParabolic.FunctionSpaces.ValueLp U) (v : PParabolic.FunctionSpaces.DirichletSpace hn p hoD hbD) :
    (∫ x, g x (PParabolic.Obstacle.Internal.Evolution.valueZeroExtension hoU hUD u x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
    ∫ x, g x (u x) *
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.Obstacle.Internal.Evolution.cutoffRestriction (hoU := hoU) (hbU := hbU) hUD χ hχ hcχ hsχ v)) hp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure U := by
  have heq : (∫ x, g x (PParabolic.Obstacle.Internal.Evolution.valueZeroExtension hoU hUD u x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) = ∫ x, g x (u x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure U := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.integral_eq_inner_of_indicator hoU hUD
    filter_upwards [PParabolic.Obstacle.Internal.Evolution.valueZeroExtension_ae hoU hUD u] with x hx
    rw [hx]
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU,indicator_of_mem hxU]
    · have hxK : x ∉ K := fun hx => hxU (hKU hx)
      rw [hg x hxK,zero_mul,indicator_of_notMem hxU]
  rw [heq]
  apply integral_congr_ae
  filter_upwards [
    (PParabolic.Obstacle.Internal.Evolution.cutoffRestriction (hoU := hoU) (hbU := hbU) hUD χ hχ hcχ hsχ v).toValueLp_ae hp,
    cutoffRestriction_value_ae (hoU := hoU) (hbU := hbU) hUD χ hχ hcχ hsχ v,
    (v.toValueLp_ae hp).filter_mono (ae_mono (Measure.restrict_mono hUD le_rfl))]
    with x hv hcut hvraw
  rw [hv,hcut,hvraw]
  by_cases hxK : x ∈ K
  · rw [(cutoff_one_gradient_zero hχone hxK).1,one_mul]
  · rw [hg x hxK,zero_mul,zero_mul]

/-- Extend the time derivative by composing with the actual cutoff test map. -/
@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.cutoffExtensionDual (hUD : U ⊆ D)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ U) :
    PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoU hbU →L[ℝ] PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoD hbD :=
  (ContinuousLinearMap.compL ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p hoD hbD)
    (PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU) ℝ).flip
      (PParabolic.Obstacle.Internal.Evolution.cutoffRestriction (hoU := hoU) (hbU := hbU) hUD χ hχ hcχ hsχ)

/-- The entire weak evolution witness extends through a zero collar. The
physical gradient and equation on the larger domain are conclusions. -/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness.spatialZeroExtension_of_support
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hUD : U ⊆ D)
    {K : Set (PParabolic.Space n)} (hK : IsClosed K) (hKU : K ⊆ U)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ U)
    (hχone : ∀ᶠ x in 𝓝ˢ K, χ x = 1)
    {b T : ℝ} {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : ∀ t x, x ∉ K → ∀ s, g x t s = 0)
    {u : PParabolic.FunctionSpaces.Evolution.HPath U b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoU hbU}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p hoU hbU hp g u z d)
    (hu : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, x ∉ K → u t x = 0) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p hoD hbD hp g (u.spatialZeroExtension hoU hUD)
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hoD) (hbD := hbD) hUD (z t))
      (fun t => PParabolic.Obstacle.Internal.Evolution.cutoffExtensionDual (hoU := hoU) (hbU := hbU) (hoD := hoD)
        (hbD := hbD) hUD χ hχ hcχ hsχ (d t)) := by
  refine ⟨(PParabolic.FunctionSpaces.DirichletSpace.zeroExtension hUD).comp_memLp' h.1,
    (PParabolic.Obstacle.Internal.Evolution.cutoffExtensionDual hUD χ hχ hcχ hsχ).comp_memLp' h.2.1, ?_, ?_, ?_⟩
  · filter_upwards [h.2.2.1] with t ht
    rw [Wiener.Evolution.zeroExtension_toValueLp_eq hUD hp,ht]
    rfl
  · intro v φ hφ hcφ hsφ
    have he := h.2.2.2.1
      (PParabolic.Obstacle.Internal.Evolution.cutoffRestriction (hoU := hoU) (hbU := hbU) hUD χ hχ hcχ hsχ v) φ hφ hcφ hsφ
    calc
      _ = (∫ t, inner ℝ (u.interior t)
          ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.Obstacle.Internal.Evolution.cutoffRestriction (hoU := hoU) (hbU := hbU) hUD χ hχ hcχ hsχ v)) hp)) *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun t => congrArg (fun a : ℝ => a * deriv φ t.val)
          (Wiener.Evolution.zeroExtension_inner_cutoffRestriction hUD hp χ hχ hcχ hsχ hχone
            (u.interior t) (hu (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) v))
      _ = _ := he
  · filter_upwards [h.2.2.1,h.2.2.2.2] with t ht hteq
    have hz : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, x ∉ K → (z t).scalarLp x = 0 := by
      have hzero := hu (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
      change ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, x ∉ K → u.interior t x = 0 at hzero
      rw [← ht] at hzero
      filter_upwards [hzero,(z t).toValueLp_ae hp] with x hx hzx hxK
      rw [← hzx]
      exact hx hxK
    intro v
    have he := hteq (PParabolic.Obstacle.Internal.Evolution.cutoffRestriction (hoU := hoU) (hbU := hbU) hUD χ hχ hcχ hsχ v)
    have hf := Wiener.Evolution.zeroExtension_flux_cutoffRestriction hUD hK χ hχ hcχ hsχ hχone (z t) hz v
    have hr := Wiener.Evolution.zeroExtension_reaction_cutoffRestriction (hoU := hoU) (hbU := hbU) hUD hp hKU χ hχ hcχ hsχ
      hχone (fun x s => g x t s) (hg t) (u.interior t) v
    change d t (PParabolic.Obstacle.Internal.Evolution.cutoffRestriction (hoU := hoU) (hbU := hbU) hUD χ hχ hcχ hsχ v) + _ = _
    rw [hf]
    exact he.trans hr.symm

/-- A genuine zero-data energy solution extends by zero to every larger bounded
open domain whenever it vanishes outside a compact subset of its own domain. -/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.spatialZeroExtension_of_support
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hUD : U ⊆ D)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKU : K ⊆ U)
    {b T : ℝ} (hbt : b < T) {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : ∀ t x, x ∉ K → ∀ s, g x t s = 0)
    {u : PParabolic.FunctionSpaces.Evolution.HPath U b T}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hoU hbU hp hbt 0 g u)
    (hu : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, x ∉ K → u t x = 0) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hoD hbD hp hbt 0 g (u.spatialZeroExtension hoU hUD) := by
  obtain ⟨χ,hχ,hcχ,hsχ,_hχ01,hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hoU hKU
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  obtain ⟨hi,z,d,hw⟩ := h
  refine ⟨?_, _, _, hw.spatialZeroExtension_of_support hp hUD hK.isClosed hKU
    χ hχ1 hcχ hsχ hχone hg hu⟩
  change PParabolic.Obstacle.Internal.Evolution.valueZeroExtension hoU hUD (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) = 0
  rw [hi,map_zero]

end Wiener.Evolution

namespace Wiener.LocalEnergy.Degenerate
open Evolution

/-- The finite-propagation radius in the whole-space obstacle estimate. -/
@[expose] def _root_.PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius (p : PParabolic.Exponent) (R a b t : ℝ) : ℝ :=
  R+1+((p.val-1)/(p.val-2))^(p.val-1)*a^(p.val-2)*(t-b)

theorem _root_.PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding (n : ℕ) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    2*(n:ℝ)/((n:ℝ)+2) < p.val := by
  have hden : (0 : ℝ) < (n:ℝ)+2 := by positivity
  have hfrac : 2*(n:ℝ)/((n:ℝ)+2) < 2 := by
    rw [div_lt_iff₀ hden]
    linarith
  exact hfrac.trans hp

theorem _root_.PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_mono (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R a b : ℝ) (ha : 0 ≤ a) : Monotone (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b) := by
  have hq : 0 < (p.val-1)/(p.val-2) := div_pos (by linarith) (by linarith)
  have hc : 0 ≤ ((p.val-1)/(p.val-2))^(p.val-1)*a^(p.val-2) :=
    mul_nonneg (Real.rpow_nonneg hq.le _) (Real.rpow_nonneg ha _)
  intro s t hst
  change R+1+_ ≤ R+1+_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right hst b) hc)

theorem _root_.PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R a b t : ℝ) (ha : 0 ≤ a) (ht : b ≤ t) :
    R+1 ≤ PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b t := by
  have hq : 0 < (p.val-1)/(p.val-2) := div_pos (by linarith) (by linarith)
  exact le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hq.le _) (Real.rpow_nonneg ha _))
    (sub_nonneg.mpr ht))

/-- Original penalized evolution, its fixed zero collar, and its extended
energy equation on every larger ball. No extension premise is assumed. -/
theorem _root_.PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penalty_zero_collar_extension {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R L L' a b T : ℝ) (hR : 0 < R) (hbt : b < T)
    (hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L) (hLL' : L ≤ L')
    (N : ℝ) (hN : 0 ≤ N) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψc : Continuous ψ) (hψb : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Ioo b T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
      (PParabolic.Analysis.isBounded_euclideanBall L) (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
      hbt 0 (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) P) :
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
      PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 1 ≤ PParabolic.spatialLength x → P t x = 0) ∧
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
      (PParabolic.Analysis.isBounded_euclideanBall L') (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
      hbt 0 (fun x t s => N * max (ψ (x,t.val)-max s 0) 0)
      (P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
        (fun _ hx => lt_of_lt_of_le hx hLL')) := by
  let d := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  have hdR : R+1 ≤ d T := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R a b T ha hbt.le
  have hRL : R < L := by change d T+2 < L at hL; linarith
  have hUD : PParabolic.euclideanBall (n := n) L ⊆ PParabolic.euclideanBall L' := fun _ hx => lt_of_lt_of_le hx hLL'
  let K : Set (PParabolic.Space n) := {x | PParabolic.spatialLength x ≤ d T+1/2}
  have hlen : Continuous (PParabolic.spatialLength : PParabolic.Space n → ℝ) := by
    have heq : (PParabolic.spatialLength : PParabolic.Space n → ℝ) = fun x => ‖PParabolic.HilbertVec.ofVec x‖ :=
      funext PParabolic.Analysis.spatialLength_eq_norm
    rw [heq]
    exact (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hKclosed : IsClosed K := isClosed_le hlen continuous_const
  have hKbound : Bornology.IsBounded K := (PParabolic.Analysis.isBounded_euclideanBall (d T+1)).subset (by
    intro x hx
    change PParabolic.spatialLength x ≤ d T+1/2 at hx
    change PParabolic.spatialLength x < d T+1
    linarith)
  have hK : IsCompact K := hKbound.isCompact_closure.of_isClosed_subset hKclosed subset_closure
  have hKU : K ⊆ PParabolic.euclideanBall L := by
    intro x hx
    change PParabolic.spatialLength x ≤ d T+1/2 at hx
    change PParabolic.spatialLength x < L
    change d T+2 < L at hL
    linarith
  have hzero : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
      x ∉ K → P t x = 0 := by
    by_cases ha0 : a = 0
    · have hi := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_clipped_evolution_interval hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
        (PParabolic.Analysis.isBounded_euclideanBall L) (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
        hbt hN ha ψ hψc hψb P hP
      intro t
      filter_upwards [hi t] with x hx _
      exact le_antisymm (hx.2.trans_eq ha0) hx.1
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hw := (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penalty_whole_space_wave_support hn p
        (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property) R L a b T hR hRL ha' hbt
        N hN ψ hψc hψb hψs P hP).2.2.2.1
      intro t
      filter_upwards [hw t] with x hx hxK
      have hnot : d T+1/2 < PParabolic.spatialLength x := lt_of_not_ge hxK
      have hdt : d t.val ≤ d T := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_mono p.val p.property R a b ha t.property.2
      exact hx (by change d t.val < PParabolic.spatialLength x; linarith)
  refine ⟨?_, ?_⟩
  · intro t
    filter_upwards [hzero t] with x hx hlenx
    apply hx
    intro hxK
    change PParabolic.spatialLength x ≤ d T+1/2 at hxK
    linarith
  · apply PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.spatialZeroExtension_of_support
      (hoU := PParabolic.Analysis.isOpen_euclideanBall L) (hbU := PParabolic.Analysis.isBounded_euclideanBall L)
      (hoD := PParabolic.Analysis.isOpen_euclideanBall L') (hbD := PParabolic.Analysis.isBounded_euclideanBall L')
      (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property) hUD hK hKU hbt _ hP hzero
    intro t x hx s
    have hnot : d T+1/2 < PParabolic.spatialLength x := lt_of_not_ge hx
    apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_clipped_reaction_zero hψs x t.val s
    linarith

end Wiener.LocalEnergy.Degenerate

namespace Wiener.Evolution

/-- The canonical H extension has exactly the same global zero-extended field. -/
private theorem valueZeroExtension_indicator_ae {n : ℕ} {U D : Set (PParabolic.Space n)}
    (hoU : IsOpen U) (hoD : IsOpen D) (hUD : U ⊆ D) (u : PParabolic.FunctionSpaces.ValueLp U) :
    D.indicator (PParabolic.Obstacle.Internal.Evolution.valueZeroExtension hoU hUD u : PParabolic.Space n → ℝ) =ᵐ[volume]
      U.indicator (u : PParabolic.Space n → ℝ) := by
  have he := (ae_eq_restrict_iff_indicator_ae_eq hoD.measurableSet).mp
    (PParabolic.Obstacle.Internal.Evolution.valueZeroExtension_ae hoU hUD u)
  apply he.trans
  apply Eventually.of_forall
  intro x
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem (hUD hxU),indicator_of_mem hxU]
  · by_cases hxD : x ∈ D
    · rw [indicator_of_mem hxD,indicator_of_notMem hxU]
    · rw [indicator_of_notMem hxD,indicator_of_notMem hxU]

end Wiener.Evolution

namespace Wiener.LocalEnergy.Degenerate
open Evolution

/-- The full finite-penalty stabilization estimate for the original obstacle data.
The equation on the larger ball, its traces, uniqueness, and equality of the
global zero extensions are all derived from the original two evolutions. -/
theorem _root_.PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.finite_horizon_penalty_stabilization {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R L L' a b t₁ t₂ T : ℝ) (hR : 0 < R)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T)
    (hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L) (hLL' : L ≤ L')
    (N : ℝ) (hN : 0 ≤ N) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψc : Continuous ψ) (hψb : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T) (Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L') b T)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
      (PParabolic.Analysis.isBounded_euclideanBall L) (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
      (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
      (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) P)
    (hQ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
      (PParabolic.Analysis.isBounded_euclideanBall L') (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
      (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
      (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) Q) :
    (∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      Function.support (fun x => N * max (ψ (x,t.val)-max (P.interior t x) 0) 0) ⊆
        {x | (x,t.val) ∈ tsupport ψ}) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
      N * max (ψ (x,t.val)-max (P.interior t x) 0) 0 =
        N * max (ψ (x,t.val)-P.interior t x) 0) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
      PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T+1 ≤ PParabolic.spatialLength x → P t x = 0) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure
      (PParabolic.euclideanBall L \ closure (PParabolic.euclideanBall (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T+1))),
      P t x = 0) ∧
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
      (PParabolic.Analysis.isBounded_euclideanBall L') (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
      (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
      (fun x t s => N * max (ψ (x,t.val)-max s 0) 0)
      (P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
        (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
    P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
      (fun _ hx => lt_of_lt_of_le hx hLL') = Q ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      (PParabolic.euclideanBall L).indicator (P t : PParabolic.Space n → ℝ) =ᵐ[volume]
        (PParabolic.euclideanBall L').indicator (Q t : PParabolic.Space n → ℝ)) := by
  have hbt : b < T := hbt₁.trans (ht₁t₂.trans_lt ht₂T)
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  have hs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Ioo b T := by
    intro y hy
    obtain ⟨hx,ht⟩ := hψs hy
    exact ⟨hx,hbt₁.trans_le ht.1,ht.2.trans_lt ht₂T⟩
  obtain ⟨hcoll,hExt⟩ := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penalty_zero_collar_extension hn p R L L' a b T hR hbt
    hL hLL' N hN ψ hψc hψb hs P hP
  have hEq := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property) hbt
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_clipped_reaction_bounded (PParabolic.euclideanBall L') b T N a hN ha ψ hψc hψb) hExt hQ
  have hcollar : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure
      (PParabolic.euclideanBall L \ closure (PParabolic.euclideanBall (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T+1))),
      P t x = 0 := by
    let C := PParabolic.euclideanBall (n := n) L \ closure
      (PParabolic.euclideanBall (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T+1))
    have hC : IsOpen C := (PParabolic.Analysis.isOpen_euclideanBall L).sdiff isClosed_closure
    intro t
    filter_upwards [(hcoll t).filter_mono (ae_mono (Measure.restrict_mono
      (sdiff_subset : C ⊆ PParabolic.euclideanBall L) le_rfl)),ae_restrict_mem hC.measurableSet]
      with x hx hxC
    apply hx
    exact le_of_not_gt (fun hh => hxC.2 (subset_closure hh))
  refine ⟨?_, ?_, hcoll, hcollar, hExt, hEq, ?_⟩
  · intro t x hx
    have hpos := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penalty_reaction_support_subset_obstacle_pos N
      (fun x => ψ (x,t.val)) (fun x => P.interior t x) hx
    exact subset_tsupport ψ (Function.mem_support.mpr (ne_of_gt hpos))
  · have hinterval := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_clipped_evolution_interval hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
      (PParabolic.Analysis.isBounded_euclideanBall L) (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
      hbt hN ha ψ hψc hψb P hP
    intro t
    filter_upwards [hinterval (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx
    change 0 ≤ P.interior t x ∧ P.interior t x ≤ a at hx
    rw [max_eq_left hx.1]
  · intro t
    have he := Wiener.Evolution.valueZeroExtension_indicator_ae (PParabolic.Analysis.isOpen_euclideanBall L)
      (PParabolic.Analysis.isOpen_euclideanBall L') (fun _ hx => lt_of_lt_of_le hx hLL') (P t)
    have ht := congrArg (fun f : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L') b T => f t) hEq
    change PParabolic.Obstacle.Internal.Evolution.valueZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
      (fun _ hx => lt_of_lt_of_le hx hLL') (P t) = Q t at ht
    apply he.symm.trans
    exact Eventually.of_forall (fun x => congrArg
      (fun v : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall L') => (PParabolic.euclideanBall L').indicator (v : PParabolic.Space n → ℝ) x) ht)

end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Degenerate
open Evolution

/-- A continuous obstacle supported in the stated cylinder yields an evolution
solution with a fixed zero collar, extensions to larger balls, and uniqueness. -/
theorem _root_.PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.exists_stabilized_penalty_on_large_balls {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R L a b t₁ t₂ T : ℝ) (hR : 0 < R)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T)
    (hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T+2 < L)
    (N : ℝ) (hN : 0 ≤ N) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψc : Continuous ψ) (hψb : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∃ P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
        (PParabolic.Analysis.isBounded_euclideanBall L) (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
        (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
        (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) P ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        Function.support (fun x => N * max (ψ (x,t.val)-max (P.interior t x) 0) 0) ⊆
          {x | (x,t.val) ∈ tsupport ψ}) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
        N * max (ψ (x,t.val)-max (P.interior t x) 0) 0 =
          N * max (ψ (x,t.val)-P.interior t x) 0) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure
        (PParabolic.euclideanBall L \ closure (PParabolic.euclideanBall (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T+1))),
        P t x = 0) ∧
      ∀ L' : ℝ, ∀ hLL' : L ≤ L',
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
          (PParabolic.Analysis.isBounded_euclideanBall L') (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
          (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
          (fun x t s => N * max (ψ (x,t.val)-max s 0) 0)
          (P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
            (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
        ∀ Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L') b T,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
            (PParabolic.Analysis.isBounded_euclideanBall L') (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
            (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
            (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) Q →
          P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
            (fun _ hx => lt_of_lt_of_le hx hLL') = Q ∧
          ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
            (PParabolic.euclideanBall L).indicator (P t : PParabolic.Space n → ℝ) =ᵐ[volume]
              (PParabolic.euclideanBall L').indicator (Q t : PParabolic.Space n → ℝ) := by
  have hbt : b < T := hbt₁.trans (ht₁t₂.trans_lt ht₂T)
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  have hd := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R a b T ha hbt.le
  have hLpos : 0 < L := by linarith
  have hpStrong : 2*(n:ℝ)/((n:ℝ)+1) < p.val.val := by
    have hden : (0 : ℝ) < (n:ℝ)+1 := by positivity
    have hfrac : 2*(n:ℝ)/((n:ℝ)+1) < 2 := by
      rw [div_lt_iff₀ hden]
      linarith
    exact hfrac.trans p.property
  obtain ⟨P,hP,_huniq⟩ := (PParabolic.Obstacle.Internal.Evolution.continuous_obstacle_clipped_evolution n hn p.val hpStrong
    (PParabolic.euclideanBall L) (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hLpos) b T hbt
    N a hN ha (fun x t => ψ (x,t.val))
    (hψc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    (Eventually.of_forall (fun y => hψb (y.1,y.2.val)))).2.2
  have hs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Ioo b T := by
    intro y hy
    obtain ⟨hx,ht⟩ := hψs hy
    exact ⟨hx,hbt₁.trans_le ht.1,ht.2.trans_lt ht₂T⟩
  have hself := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.finite_horizon_penalty_stabilization hn p R L L a b t₁ t₂ T hR
    hbt₁ ht₁t₂ ht₂T hL le_rfl N hN ψ hψc hψb hψs P P hP hP
  refine ⟨P,hP,hself.1,hself.2.1,hself.2.2.2.1,?_⟩
  intro L' hLL'
  have hExt := (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penalty_zero_collar_extension hn p R L L' a b T hR hbt hL hLL'
    N hN ψ hψc hψb hs P hP).2
  refine ⟨hExt,?_⟩
  intro Q hQ
  have he := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.finite_horizon_penalty_stabilization hn p R L L' a b t₁ t₂ T hR
    hbt₁ ht₁t₂ ht₂T hL hLL' N hN ψ hψc hψb hψs P Q hP hQ
  exact he.2.2.2.2.2

end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Degenerate
open Evolution

/-- Continuation solutions on any longer horizon agree after zero extension
through the requested time T. This is the literal restriction used for the
source continuation cylinder `(b,infinity)`. -/
theorem _root_.PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.longer_horizon_penalty_stabilization {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R L L' a b t₁ t₂ T S : ℝ) (hR : 0 < R)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T) (hTS : T ≤ S)
    (hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T+2 < L) (hLL' : L ≤ L')
    (N : ℝ) (hN : 0 ≤ N) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψc : Continuous ψ) (hψb : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b S) (Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L') b S)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
      (PParabolic.Analysis.isBounded_euclideanBall L) (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
      ((hbt₁.trans (ht₁t₂.trans_lt ht₂T)).trans_le hTS) 0
      (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) P)
    (hQ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
      (PParabolic.Analysis.isBounded_euclideanBall L') (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
      ((hbt₁.trans (ht₁t₂.trans_lt ht₂T)).trans_le hTS) 0
      (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) Q) :
    (P.restrictHorizon hTS).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
      (fun _ hx => lt_of_lt_of_le hx hLL') = Q.restrictHorizon hTS ∧
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      (PParabolic.euclideanBall L).indicator (P (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hTS t) : PParabolic.Space n → ℝ) =ᵐ[volume]
        (PParabolic.euclideanBall L').indicator (Q (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hTS t) : PParabolic.Space n → ℝ) := by
  have hbt : b < T := hbt₁.trans (ht₁t₂.trans_lt ht₂T)
  have hPshort := hP.restrictHorizon hbt hTS
  have hQshort := hQ.restrictHorizon hbt hTS
  have he := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.finite_horizon_penalty_stabilization hn p R L L' a b t₁ t₂ T hR
    hbt₁ ht₁t₂ ht₂T hL hLL' N hN ψ hψc hψb hψs
    (P.restrictHorizon hTS) (Q.restrictHorizon hTS) hPshort hQshort
  exact he.2.2.2.2.2

end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Degenerate
open Evolution

/-- AE equality of the two zero extensions becomes pointwise equality for every
continuous spatial representative; the fixed zero collar handles the interface. -/
theorem _root_.PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.continuous_zero_extensions_eq_of_ae {n : ℕ} (L L' c : ℝ)
    (hcL : c < L) (hLL' : L ≤ L') (u v : PParabolic.Space n → ℝ)
    (hu : ContinuousOn u (PParabolic.euclideanBall L)) (hv : ContinuousOn v (PParabolic.euclideanBall L'))
    (hu0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L), c ≤ PParabolic.spatialLength x → u x = 0)
    (hAE : (PParabolic.euclideanBall L).indicator u =ᵐ[volume] (PParabolic.euclideanBall L').indicator v) :
    (PParabolic.euclideanBall L).indicator u = (PParabolic.euclideanBall L').indicator v := by
  have hUD : PParabolic.euclideanBall (n := n) L ⊆ PParabolic.euclideanBall L' := fun _ hx => lt_of_lt_of_le hx hLL'
  have hi : u =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] v := by
    filter_upwards [hAE.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall L).measurableSet] with x hx hxU
    rwa [indicator_of_mem hxU,indicator_of_mem (hUD hxU)] at hx
  have hinside := Measure.eqOn_open_of_ae_eq hi (PParabolic.Analysis.isOpen_euclideanBall L) hu (hv.mono hUD)
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
  let E := PParabolic.euclideanBall (n := n) L' ∩ {x | c < PParabolic.spatialLength x}
  have hE : IsOpen E := (PParabolic.Analysis.isOpen_euclideanBall L').inter (isOpen_lt continuous_const hlen)
  have hufull : ∀ᵐ x ∂volume, x ∈ PParabolic.euclideanBall L → c ≤ PParabolic.spatialLength x → u x = 0 :=
    (ae_restrict_iff' (PParabolic.Analysis.isOpen_euclideanBall L).measurableSet).mp hu0
  have hv0 : v =ᵐ[volume.restrict E] (fun _ => (0 : ℝ)) := by
    filter_upwards [hAE.filter_mono (ae_mono Measure.restrict_le_self),
      hufull.filter_mono (ae_mono Measure.restrict_le_self),ae_restrict_mem hE.measurableSet]
      with x he hx hxE
    by_cases hxU : x ∈ PParabolic.euclideanBall L
    · rw [indicator_of_mem hxU,indicator_of_mem hxE.1] at he
      exact he.symm.trans (hx hxU hxE.2.le)
    · rw [indicator_of_notMem hxU,indicator_of_mem hxE.1] at he
      exact he.symm
  have hzero := Measure.eqOn_open_of_ae_eq hv0 hE (hv.mono inter_subset_left) continuousOn_const
  funext x
  by_cases hxU : x ∈ PParabolic.euclideanBall L
  · rw [indicator_of_mem hxU,indicator_of_mem (hUD hxU)]
    exact hinside hxU
  · rw [indicator_of_notMem hxU]
    by_cases hxD : x ∈ PParabolic.euclideanBall L'
    · rw [indicator_of_mem hxD]
      exact (hzero ⟨hxD,hcL.trans_le (le_of_not_gt hxU)⟩).symm
    · rw [indicator_of_notMem hxD]

/-- Every continuous representative of the original penalized solutions agrees
pointwise after zero extension. No representative is selected in the statement. -/
theorem _root_.PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.finite_horizon_penalty_stabilization_continuous {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R L L' a b t₁ t₂ T : ℝ) (hR : 0 < R)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T)
    (hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T+2 < L) (hLL' : L ≤ L')
    (N : ℝ) (hN : 0 ≤ N) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψc : Continuous ψ) (hψb : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T) (Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L') b T)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
      (PParabolic.Analysis.isBounded_euclideanBall L) (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
      (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
      (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) P)
    (hQ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
      (PParabolic.Analysis.isBounded_euclideanBall L') (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
      (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0
      (fun x t s => N * max (ψ (x,t.val)-max s 0) 0) Q)
    (u v : PParabolic.Space n × ℝ → ℝ)
    (hu : ContinuousOn u (PParabolic.euclideanBall L ×ˢ Icc b T))
    (hv : ContinuousOn v (PParabolic.euclideanBall L' ×ˢ Icc b T))
    (hurep : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (P t : PParabolic.Space n → ℝ))
    (hvrep : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')] (Q t : PParabolic.Space n → ℝ)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      (PParabolic.euclideanBall L).indicator (fun x => u (x,t.val)) =
        (PParabolic.euclideanBall L').indicator (fun x => v (x,t.val)) := by
  have he := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.finite_horizon_penalty_stabilization hn p R L L' a b t₁ t₂ T hR
    hbt₁ ht₁t₂ ht₂T hL hLL' N hN ψ hψc hψb hψs P Q hP hQ
  intro t
  apply PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.continuous_zero_extensions_eq_of_ae L L'
    (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T+1) (by linarith) hLL'
  · exact hu.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx,t.property⟩)
  · exact hv.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx,t.property⟩)
  · filter_upwards [hurep t,he.2.2.1 t] with x hx hzero hnorm
    exact hx.trans (hzero hnorm)
  · exact ((ae_eq_restrict_iff_indicator_ae_eq (PParabolic.Analysis.isOpen_euclideanBall L).measurableSet).mp
      (hurep t)).trans ((he.2.2.2.2.2.2 t).trans
        ((ae_eq_restrict_iff_indicator_ae_eq (PParabolic.Analysis.isOpen_euclideanBall L').measurableSet).mp
          (hvrep t)).symm)

end Wiener.LocalEnergy.Degenerate
