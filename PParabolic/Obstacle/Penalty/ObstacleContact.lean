/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.LocallyUniformPenaltyLimit
public import PParabolic.Regularity.Evolution.PenaltyEquation
public import PParabolic.Existence.Reaction.SupplementRepresentatives.Compatibility
public import PParabolic.Existence.Reaction.IntervalInvariance
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Equation.Weak.Basic.Adapters
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
public import PParabolic.Analysis.TestFunctions.SmoothFunctionalMeasure
public import PParabolic.Analysis.SmoothCompactCutoff
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

namespace Wiener.Evolution.Penalty

private def sourceRawExtension {n : ℕ} {b T : ℝ} {E : Type*} [Zero E]
    (F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → E) : PParabolic.Space n × ℝ → E := fun y =>
  if ht : y.2 ∈ Ioo b T then F (y.1, ⟨y.2, ht⟩) else 0

private theorem sourceRawExtension_aestronglyMeasurable {n : ℕ} {b T : ℝ}
    {D : Set (PParabolic.Space n)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → E)
    (hF : AEStronglyMeasurable F (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    AEStronglyMeasurable (sourceRawExtension F) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
  rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T]
  apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mpr
  have heq : sourceRawExtension F ∘ PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (n := n) (b := b) (T := T) = F := by
    funext y
    rcases y with ⟨x,t⟩
    simp [sourceRawExtension, PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime]
  simpa only [heq] using hF

private theorem penalty_full_energy {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {hD : IsOpen D} {hB : Bornology.IsBounded D}
    {b T : ℝ} (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p hD hB)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hB)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p hD hB hp g u z d)
    (hr : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p hD hB u z U G) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (sourceRawExtension U) (sourceRawExtension G) := by
  let zRaw : ℝ → PParabolic.Sobolev p hD := fun t =>
    if ht : t ∈ Ioo b T then
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z ⟨t, ht⟩)
    else 0
  have hzProfile : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap.comp_memLp' hw.1
  have hzfun : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => zRaw t.val) =
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) := by
    funext t
    dsimp [zRaw]
    rw [dif_pos t.property]
  have hzSub : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => zRaw t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    rw [hzfun]
    exact hzProfile
  have hzRaw : MemLp zRaw p.q (volume.restrict (Ioo b T)) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff (b := b) (T := T) (f := zRaw)).mp hzSub
  have hUmeas := sourceRawExtension_aestronglyMeasurable (D := D) U hr.1
  have hGmeas := sourceRawExtension_aestronglyMeasurable (D := D) G hr.2.1
  have hshare : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((zRaw t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        (fun x => sourceRawExtension U (x,t)) ∧
      ((zRaw t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
        (fun x => sourceRawExtension G (x,t)) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hw.2.2.1, hr.2.2] with t htShare htRep
    have hzAt : zRaw t.val = PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t) := by
      dsimp [zRaw]
      rw [dif_pos t.property]
    have hvalue : ((zRaw t.val).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ) := by
      rw [hzAt, PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst]
      exact (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (z t)).symm.trans
        (Filter.EventuallyEq.of_eq (congrArg (fun v : PParabolic.FunctionSpaces.ValueLp D => (v : PParabolic.Space n → ℝ)) htShare))
    have hgradient : ((zRaw t.val).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
        ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
      rw [hzAt, PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd]
    constructor
    · have hUeq : (fun x : PParabolic.Space n => sourceRawExtension U (x,t.val)) =ᵐ[volume.restrict D]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ) := by
        simpa only [sourceRawExtension, dif_pos t.property] using htRep.1
      exact hvalue.trans hUeq.symm
    · have hGeq : (fun x : PParabolic.Space n => sourceRawExtension G (x,t.val)) =ᵐ[volume.restrict D]
          ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
        simpa only [sourceRawExtension, dif_pos t.property] using htRep.2
      exact hgradient.trans hGeq.symm
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_of_profile hD hB zRaw hzRaw hUmeas hGmeas hshare

private theorem rawOpenEnergy_of_full {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {b T : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (D ×ˢ Ioo b T) V G := by
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (D ×ˢ Ioo b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hmeasure]
    exact hE.value_memLp.aestronglyMeasurable
  · rw [← hmeasure]
    exact hE.gradient_memLp.aestronglyMeasurable
  · intro E hEopen hEcompact s t hst hsub
    by_cases hne : E.Nonempty
    · obtain ⟨x₀,hx₀⟩ := hne
      have hED : E ⊆ D := by
        intro x hx
        have hmid : (x,(s+t)/2) ∈ closure E ×ˢ Icc s t := by
          refine ⟨subset_closure hx, ?_⟩
          constructor <;> dsimp <;> linarith
        exact (hsub hmid).1
      have hbs : b < s := by
        have hleft : (x₀,s) ∈ closure E ×ˢ Icc s t :=
          ⟨subset_closure hx₀, left_mem_Icc.mpr hst.le⟩
        exact ((hsub hleft).2).1
      have htT : t < T := by
        have hright : (x₀,t) ∈ closure E ×ˢ Icc s t :=
          ⟨subset_closure hx₀, right_mem_Icc.mpr hst.le⟩
        exact ((hsub hright).2).2
      exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hE) hED (fun _ ht => ⟨hbs.trans ht.1, ht.2.trans htT⟩))
    · have hEempty : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      subst E
      have hzero : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (∅ : Set (PParabolic.Space n)) s t = 0 := by
        simp [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
      refine ⟨?_, ?_, ?_⟩
      · rw [hzero]
        exact memLp_measure_zero
      · rw [hzero]
        exact memLp_measure_zero
      · filter_upwards with τ
        simp [PParabolic.FunctionSpaces.HasWeakGradientOn, PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn]

private theorem rawPenaltyEquation_of_subtypeEquation {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (b T : ℝ) (N : ℕ)
    (ψ : PParabolic.Space n × ℝ → ℝ) (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (hsource : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ y, -U y * fderiv ℝ φ (y.1,y.2.val) (0,1) +
        inner ℝ (PParabolic.Equation.pFlux p (G y))
          (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ (y.1,y.2.val) (Pi.single i 1,0)))
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
        ∫ y, (N:ℝ) * max (ψ (y.1,y.2.val)-U y) 0 * φ (y.1,y.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo b T),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (sourceRawExtension U) (sourceRawExtension G) φ.val y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, (N:ℝ) * max (ψ y - sourceRawExtension U y) 0 * φ.val y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
  intro φ
  have hs := hsource φ.val φ.property.1 φ.property.2.1 φ.property.2.2
  calc
    _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (sourceRawExtension U) (sourceRawExtension G) φ.val
          (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
            symm
            exact PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T
              (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (sourceRawExtension U) (sourceRawExtension G) φ.val)
    _ = ∫ y, -U y * fderiv ℝ φ.val (y.1,y.2.val) (0,1) +
          inner ℝ (PParabolic.Equation.pFlux p (G y))
            (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ.val (y.1,y.2.val) (Pi.single i 1,0)))
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
            apply integral_congr_ae
            filter_upwards [] with y
            simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,
              sourceRawExtension, PParabolic.FunctionSpaces.Internal.basisVec]
    _ = ∫ y, (N:ℝ) * max (ψ (y.1,y.2.val)-U y) 0 * φ.val (y.1,y.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := hs
    _ = ∫ y, (N:ℝ) * max (ψ (y.1,y.2.val) - sourceRawExtension U (y.1,y.2.val)) 0 *
          φ.val (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
            apply integral_congr_ae
            filter_upwards [] with y
            simp [sourceRawExtension]
    _ = _ := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T
      (fun y => (N:ℝ) * max (ψ y - sourceRawExtension U y) 0 * φ.val y)

private theorem rawPenalty_isSupersolution {n : ℕ} (p : PParabolic.Exponent)
    (Ω : Set (PParabolic.Space n × ℝ)) (N : ℕ) (ψ V : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Ω V G)
    (hEq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ.val y ∂volume.restrict Ω) =
      ∫ y, (N:ℝ) * max (ψ y - V y) 0 * φ.val y ∂volume.restrict Ω) :
    PParabolic.IsWeakSupersolutionWith p Ω V G := by
  refine ⟨hE, ?_⟩
  intro φ hφ
  rw [hEq φ]
  apply integral_nonneg
  intro y
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) (hφ y)

private theorem integral_indicator_one_eq_real {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : Set α}
    (hE : MeasurableSet E) :
    (∫ x, E.indicator (fun _ : α => (1:ℝ)) x ∂μ) = (μ E).toReal := by
  rw [integral_indicator hE, integral_const]
  simp [Measure.real, Measure.restrict_apply]

private theorem uniform_penalty_source_mass_bound {n : ℕ} {p : PParabolic.Exponent}
    {Ω : Set (PParabolic.Space n × ℝ)} (hΩ : IsOpen Ω) (M : ℝ)
    {ψ : PParabolic.Space n × ℝ → ℝ} (hK : IsCompact (tsupport ψ))
    (hKΩ : tsupport ψ ⊆ Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ) (u : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p Ω u G →
      (∀ᵐ y ∂volume.restrict Ω, 0 ≤ u y) →
      (∀ᵐ y ∂volume.restrict Ω, u y ≤ M) →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂volume.restrict Ω) =
          ∫ y, (N:ℝ) * max (ψ y-u y) 0 * φ.val y ∂volume.restrict Ω) →
      ∫ y, (N:ℝ) * max (ψ y-u y) 0 ∂volume.restrict Ω ≤ B := by
  classical
  obtain ⟨χ,hχcont,hcχ,hχΩ,hχ01,hχK⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hΩ hKΩ
  let K' : Set (PParabolic.Space n × ℝ) := tsupport χ
  have hK' : IsCompact K' := hcχ
  have hK'Ω : K' ⊆ Ω := by simpa [K'] using hχΩ
  obtain ⟨B,hB,hMass⟩ :=
    PParabolic.IsWeakSupersolutionWith.Internal.uniform_original_gradient_source_mass_compact
      (p := p) hΩ M hK' hK'Ω
  refine ⟨B,hB,?_⟩
  intro N u G hsup hnonneg hM hEq
  let χtest : PParabolic.Analysis.smoothTestSubmodule Ω := ⟨χ,hχcont,hcχ,hχΩ⟩
  rcases hMass hsup hnonneg hM with ⟨μ',hμloc',hμreg',hrepr',hmass'⟩
  let E : Set Ω := Subtype.val ⁻¹' K'
  have hEmeas : MeasurableSet E := by
    change MeasurableSet (Subtype.val ⁻¹' K')
    exact hK'.isClosed.measurableSet.preimage measurable_subtype_coe
  have hEbound : μ' E ≤ ENNReal.ofReal B := by
    simpa [E,K'] using hmass'
  have hEfinite : μ' E ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) hEbound
  have hχint : Integrable (fun y : Ω => χtest.val y.val) μ' :=
    @PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest
      n Ω μ' hμloc' χtest
  have hIndicatorInt : Integrable (E.indicator (fun _ : Ω => (1:ℝ))) μ' := by
    rw [integrable_indicator_iff hEmeas]
    exact integrableOn_const hEfinite (by simp)
  have hχle : ∀ y : Ω, χtest.val y.val ≤ E.indicator (fun _ : Ω => (1:ℝ)) y := by
    intro y
    by_cases hy : y.val ∈ K'
    · rw [Set.indicator_of_mem (s := E) (by simpa [E] using hy)]
      exact (hχ01 y.val).2
    · have hz : χ y.val = 0 := image_eq_zero_of_notMem_tsupport hy
      have hyE : y ∉ E := by simpa [E] using hy
      change χ y.val ≤ if y ∈ E then 1 else 0
      simp [hyE, hz]
  have hχmass : (∫ y : Ω, χtest.val y.val ∂μ') ≤ (μ' E).toReal := by
    calc
      (∫ y : Ω, χtest.val y.val ∂μ') ≤
          ∫ y : Ω, E.indicator (fun _ : Ω => (1:ℝ)) y ∂μ' :=
        integral_mono_ae hχint hIndicatorInt (Eventually.of_forall hχle)
      _ = (μ' E).toReal := integral_indicator_one_eq_real hEmeas
  have hreal : (μ' E).toReal ≤ B := by
    calc
      (μ' E).toReal ≤ (ENNReal.ofReal B).toReal :=
        ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r := B)) hEbound
      _ = B := ENNReal.toReal_ofReal hB
  have hsourceCut :
      (∫ y, (N:ℝ) * max (ψ y-u y) 0 * χtest.val y ∂volume.restrict Ω) =
      ∫ y, (N:ℝ) * max (ψ y-u y) 0 ∂volume.restrict Ω := by
    apply integral_congr_ae
    filter_upwards [hnonneg] with y hy
    by_cases hyS : y ∈ tsupport ψ
    · have hχone : χtest.val y = 1 := hχK.self_of_nhdsSet y hyS
      rw [hχone, mul_one]
    · have hψzero : ψ y = 0 := image_eq_zero_of_notMem_tsupport hyS
      have hsub : 0-u y ≤ 0 := by linarith [hy]
      rw [hψzero, max_eq_right hsub]
      simp
  have hsourceIntegral :
      (∫ y, (N:ℝ) * max (ψ y-u y) 0 ∂volume.restrict Ω) =
        ∫ y : Ω, χtest.val y.val ∂μ' := by
    calc
      _ = ∫ y, (N:ℝ) * max (ψ y-u y) 0 * χtest.val y ∂volume.restrict Ω :=
        hsourceCut.symm
      _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χtest.val y ∂volume.restrict Ω := (hEq χtest).symm
      _ = ∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G χtest.val y := rfl
      _ = _ := hrepr' χtest
  exact hsourceIntegral.trans_le (hχmass.trans hreal)

private theorem original_penalty_raw_data {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (R a r b T : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (_hr : 0 < r) (hrR : r < R)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (N : ℕ) (hN : 1 ≤ N) :
    ∃ (v : PParabolic.FunctionSpaces.Evolution.HPath (n := n) (PParabolic.euclideanBall R) b T)
      (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R))
      (U0 : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (G0 : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hp hbt 0 (fun x t s => (N:ℝ)*max (ψ (x,t.val)-s) 0) v ∧
      PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        v z U0 G0 ∧
      PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioo b T)
        (sourceRawExtension U0) (sourceRawExtension G0) ∧
      (∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T),
        sourceRawExtension U0 y ∈ Icc 0 a) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R ×ˢ Ioo b T),
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (sourceRawExtension U0) (sourceRawExtension G0) φ.val y
          ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) =
        ∫ y, (N:ℝ) * max (ψ y-sourceRawExtension U0 y) 0 * φ.val y
          ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let ho : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall R
  let hb : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall R
  let Ω : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo b T
  have hΩ : IsOpen Ω := ho.prod isOpen_Ioo
  have hψsupportR : tsupport ψ ⊆ D ×ˢ Ioo b T := by
    intro y hy
    rcases hsψ hy with ⟨hx,ht⟩
    change PParabolic.spatialLength y.1 < r at hx
    constructor
    · change PParabolic.spatialLength y.1 < R
      exact lt_trans hx hrR
    · exact ht
  obtain ⟨v,z,d,U0,G0,hinit,hw,hrep,henergyId,hpathbounds,hsource⟩ :=
    PParabolic.Regularity.Internal.Evolution.exists_penalty_energy_solution n hn p hp R hR b T hbt a ha N hN
      ψ hψ hcψ hψsupportR hψbounds
  let reaction : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ :=
    fun x t s => (N:ℝ)*max (ψ (x,t.val)-s) 0
  have hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 reaction v :=
    ⟨hinit,z,d,hw⟩
  have hfull := penalty_full_energy hn p v z d U0 G0 hp hw hrep
  have hopenEnergy : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Ω (sourceRawExtension U0) (sourceRawExtension G0) := by
    dsimp [Ω,D]
    exact rawOpenEnergy_of_full hfull
  have hsourceEq : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ y, -U0 y * fderiv ℝ φ (y.1,y.2.val) (0,1) +
        inner ℝ (PParabolic.Equation.pFlux p (G0 y))
          (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ (y.1,y.2.val) (Pi.single i 1,0)))
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ y, (N:ℝ) * max (ψ (y.1,y.2.val)-U0 y) 0 * φ (y.1,y.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
    intro φ hφ hc hφsupport
    exact (hsource φ hφ hc hφsupport).2.2
  have hrawEquation := rawPenaltyEquation_of_subtypeEquation p D b T N ψ U0 G0 hsourceEq
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict Ω := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hEq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (sourceRawExtension U0) (sourceRawExtension G0) φ.val y
          ∂volume.restrict Ω) =
        ∫ y, (N:ℝ) * max (ψ y-sourceRawExtension U0 y) 0 * φ.val y
          ∂volume.restrict Ω := by
    intro φ
    rw [← hmeasure]
    exact hrawEquation φ
  have hsup : PParabolic.IsWeakSupersolutionWith p Ω (sourceRawExtension U0) (sourceRawExtension G0) := by
    exact rawPenalty_isSupersolution p Ω N ψ (sourceRawExtension U0)
      (sourceRawExtension G0) hopenEnergy hEq
  have horder : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ (PParabolic.FunctionSpaces.Evolution.HPath.interior v t : PParabolic.Space n → ℝ) x ∧
          (PParabolic.FunctionSpaces.Evolution.HPath.interior v t : PParabolic.Space n → ℝ) x ≤ a := by
    filter_upwards with t
    have ht := hpathbounds (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    filter_upwards [ht] with x hx
    simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hx
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U0 (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior v t : PParabolic.Space n → ℝ) := hrep.2.2.mono (fun t h => h.1)
  have hboundSub := PParabolic.Existence.Internal.Evolution.ae_spaceTime_interval_of_slices hb v a hrep.1 hshare horder
  have hboundCylinder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      sourceRawExtension U0 y ∈ Icc 0 a := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp
    simpa [sourceRawExtension] using hboundSub
  have hbound : ∀ᵐ y ∂volume.restrict Ω, sourceRawExtension U0 y ∈ Icc 0 a := by
    rw [← hmeasure]
    exact hboundCylinder
  refine ⟨v,z,U0,G0,hsol,hrep,hsup,hbound,hEq⟩

private theorem representative_aesm_from_closed_continuity {n : ℕ} {R b T : ℝ}
    (D : Set (PParabolic.Space n)) (U : PParabolic.Space n × ℝ → ℝ)
    (hU : ContinuousOn U ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T))
    (hD : D = PParabolic.euclideanBall R) :
    AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  let S : Set (PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) := D ×ˢ Set.univ
  let coord : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Space n × ℝ := fun y => (y.1,y.2.val)
  have hcoord : Continuous coord := Continuous.prodMk continuous_fst (continuous_subtype_val.comp continuous_snd)
  have hmap : Set.MapsTo coord S ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) := by
    intro y hy
    constructor
    · change PParabolic.spatialLength y.1 ≤ R
      have hx : y.1 ∈ D := hy.1
      rw [hD] at hx
      change PParabolic.spatialLength y.1 < R at hx
      exact le_of_lt hx
    · exact ⟨y.2.property.1.le,y.2.property.2.le⟩
  have hcont : ContinuousOn (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U (y.1,y.2.val)) S := by
    exact hU.comp hcoord.continuousOn hmap
  have hS : MeasurableSet S := by
    change MeasurableSet (D ×ˢ Set.univ)
    rw [hD]
    exact (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet.prod MeasurableSet.univ
  have hmeasure : PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T = (volume.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).restrict S := by
    change (volume.restrict D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = _
    rw [← Measure.prod_restrict (μ := volume) (ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      (s := D) (t := Set.univ)]
    rw [Measure.restrict_univ]
  rw [hmeasure]
  exact hcont.aestronglyMeasurable hS

private theorem penalty_source_bounds_for_representatives {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (R a r b T : ℝ) (hR : 0 < R) (ha : 0 ≤ a)
    (hr : 0 < r) (hrR : r < R) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (n := n) (PParabolic.euclideanBall R) b T)
    (U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ)
    (huniq : ∀ i v, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
      (fun x t s => (i.val:ℝ)*max (ψ (x,t.val)-s) 0) v → v = u i)
    (hUprops : ∀ i, ContinuousOn (U i) ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        U i (x,t.val) = u i t x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      (∫ y, (i.val:ℝ) * max (ψ y - U i y) 0
        ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ≤ C ∧
      (∫ y, max (ψ y - U i y) 0
        ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ≤ C / (i.val:ℝ) := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Ω : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo b T
  let ho : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall R
  let hb : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall R
  have hΩ : IsOpen Ω := ho.prod isOpen_Ioo
  have hsψR : tsupport ψ ⊆ D ×ˢ Ioo b T := by
    intro y hy
    rcases hsψ hy with ⟨hx,ht⟩
    constructor
    · change PParabolic.spatialLength y.1 < R
      change PParabolic.spatialLength y.1 < r at hx
      exact lt_trans hx hrR
    · exact ht
  obtain ⟨C,hC,hMass⟩ := uniform_penalty_source_mass_bound hΩ a hcψ.isCompact hsψR
  refine ⟨C,hC,?_⟩
  intro i
  obtain ⟨v,z,U0,G0,hsol0,hrep0,hsup,hbounds,hEq⟩ :=
    original_penalty_raw_data hn p R a r b T hR ha hr hrR hbt hp ψ hψ hcψ hsψ
      hψbounds i.val i.property
  have hv : v = u i := huniq i v hsol0
  subst v
  have hUIaesm : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    representative_aesm_from_closed_continuity D (U i) (hUprops i).1 rfl
  have hUIshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U i (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Evolution.HPath.interior (u i) t) := by
    filter_upwards with t
    have h := (hUprops i).2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    filter_upwards [h] with x hx
    simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hx
  have hrepUI : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) (u i) z
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)) G0 := by
    refine ⟨hUIaesm,hrep0.2.1,?_⟩
    filter_upwards [hrep0.2.2,hUIshare] with t ht hi
    exact ⟨hi,ht.2⟩
  have hsame := PParabolic.Existence.Internal.Evolution.SupplementRepresentatives.supplied_pairs_transfer
    (u i) z U0 (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)) G0 G0 hrep0 hrepUI
  have heqRaw : ∀ᵐ y ∂volume.restrict Ω, sourceRawExtension U0 y = U i y := by
    rw [← show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict Ω from by
      dsimp [Ω,D]
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]]
    have hsameSub : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
        sourceRawExtension U0 (y.1,y.2.val) = U i (y.1,y.2.val) := by
      filter_upwards [hsame.1] with y hy
      simpa [sourceRawExtension] using hy
    have hsub := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff (D := D) (b := b) (T := T)
      (P := fun y => sourceRawExtension U0 y = U i y)).mp hsameSub
    filter_upwards [hsub] with y hy
    simpa [sourceRawExtension] using hy
  have hnonneg : ∀ᵐ y ∂volume.restrict Ω, 0 ≤ sourceRawExtension U0 y :=
    hbounds.mono (fun y hy => hy.1)
  have hceil : ∀ᵐ y ∂volume.restrict Ω, sourceRawExtension U0 y ≤ a :=
    hbounds.mono (fun y hy => hy.2)
  have hmass := hMass i.val (sourceRawExtension U0) (sourceRawExtension G0)
    hsup hnonneg hceil hEq
  have hsource : (∫ y, (i.val:ℝ) * max (ψ y-sourceRawExtension U0 y) 0
      ∂volume.restrict Ω) ≤ C := hmass
  have hsourceEq : (∫ y, (i.val:ℝ) * max (ψ y-sourceRawExtension U0 y) 0
      ∂volume.restrict Ω) =
      ∫ y, (i.val:ℝ) * max (ψ y-U i y) 0 ∂volume.restrict Ω := by
    apply integral_congr_ae
    filter_upwards [heqRaw] with y hy
    rw [hy]
  have hresEq : (∫ y, max (ψ y-sourceRawExtension U0 y) 0
      ∂volume.restrict Ω) =
      ∫ y, max (ψ y-U i y) 0 ∂volume.restrict Ω := by
    apply integral_congr_ae
    filter_upwards [heqRaw] with y hy
    rw [hy]
  have hNpos : 0 < (i.val:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : i.val ≠ 0))
  have hmul : (∫ y, (i.val:ℝ) * max (ψ y-sourceRawExtension U0 y) 0
      ∂volume.restrict Ω) =
      (i.val:ℝ) * ∫ y, max (ψ y-sourceRawExtension U0 y) 0
        ∂volume.restrict Ω := by rw [integral_const_mul]
  have hresnonneg : 0 ≤ ∫ y, max (ψ y-sourceRawExtension U0 y) 0
      ∂volume.restrict Ω := integral_nonneg (fun _ => le_max_right _ _)
  have hsourceUi : (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
      ∂volume.restrict Ω) ≤ C := by
    calc
      _ = ∫ y, (i.val:ℝ) * max (ψ y-sourceRawExtension U0 y) 0
          ∂volume.restrict Ω := hsourceEq.symm
      _ ≤ C := hsource
  have hmulUi : (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
      ∂volume.restrict Ω) = (i.val:ℝ) *
      ∫ y, max (ψ y-U i y) 0 ∂volume.restrict Ω := by rw [integral_const_mul]
  have hresBound : (∫ y, max (ψ y-U i y) 0 ∂volume.restrict Ω) ≤ C/(i.val:ℝ) := by
    rw [hmulUi] at hsourceUi
    exact (le_div_iff₀ hNpos).2 (by nlinarith [hsourceUi])
  exact ⟨hsourceUi,hresBound⟩

private theorem contact_from_l1_uniform_limit {n : ℕ}
    (R a r b T : ℝ) (ha : 0 ≤ a) (hrR : r < R)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ)
    (hUprops : ∀ i, ContinuousOn (U i) ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
      ∀ t ∈ Icc b T, ∀ x, 0 ≤ U i (x,t) ∧ U i (x,t) ≤ a)
    (V : {z : PParabolic.Space n × ℝ // z ∈ ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T)} → ℝ)
    (hV : Continuous V)
    (hwhole : TendstoUniformly
      (fun k z => U ⟨k+1, by omega⟩ z.1) V atTop)
    (hVbounds : ∀ z, 0 ≤ V z ∧ V z ≤ a)
    (hL1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
        ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ≤ C ∧
      (∫ y, max (ψ y-U i y) 0
        ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ≤ C/(i.val:ℝ)) :
    ∀ z, ψ z.1 ≤ V z := by
  classical
  rcases hL1 with ⟨C,hC,hAll⟩
  have hMass (i : {N : ℕ // 1 ≤ N}) := (hAll i).1
  have hResidual (i : {N : ℕ // 1 ≤ N}) := (hAll i).2
  let K : Set (PParabolic.Space n × ℝ) := {x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T
  let Cyl := {z : PParabolic.Space n × ℝ // z ∈ K}
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Ω : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo b T
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Ω
  have hoD : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall R
  have hbD : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall R
  have hΩ : IsOpen Ω := hoD.prod isOpen_Ioo
  have hΩmeas : MeasurableSet Ω := hΩ.measurableSet
  have hΩsubK : Ω ⊆ K := by
    intro y hy
    rcases hy with ⟨hx,ht⟩
    constructor
    · change PParabolic.spatialLength y.1 ≤ R
      change PParabolic.spatialLength y.1 < R at hx
      exact le_of_lt hx
    · exact ⟨ht.1.le,ht.2.le⟩
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = μ := by
    dsimp [μ,Ω,D]
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr (Metric.isBounded_Ioo b T).measure_lt_top.ne
  have hCylFin : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    infer_instance
  let : IsFiniteMeasure μ := by
    rw [← hmeasure]
    exact hCylFin
  have hUIcont (i : {N : ℕ // 1 ≤ N}) : ContinuousOn (U i) Ω :=
    (hUprops i).1.mono hΩsubK
  have hresCont (i : {N : ℕ // 1 ≤ N}) :
      ContinuousOn (fun y => max (ψ y-U i y) 0) Ω := by
    intro y hy
    exact ((hψ.continuous.continuousAt.continuousWithinAt).sub (hUIcont i y hy)).max
      continuousWithinAt_const
  have hresAesm (i : {N : ℕ // 1 ≤ N}) :
      AEStronglyMeasurable (fun y => max (ψ y-U i y) 0) μ :=
    (hresCont i).aestronglyMeasurable hΩmeas
  have hresBound (i : {N : ℕ // 1 ≤ N}) :
      ∀ᵐ y ∂μ, ‖max (ψ y-U i y) 0‖ ≤ a := by
    filter_upwards [ae_restrict_mem hΩmeas] with y hy
    have hrange := (hUprops i).2 y.2 ⟨hy.2.1.le,hy.2.2.le⟩ y.1
    have hnonneg : 0 ≤ max (ψ y-U i y) 0 := le_max_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact max_le_iff.mpr ⟨by linarith [(hψbounds y).2,hrange.1],ha⟩
  have hresInt (i : {N : ℕ // 1 ≤ N}) :
      Integrable (fun y => max (ψ y-U i y) 0) μ :=
    Integrable.of_bound (hresAesm i) a (hresBound i)
  intro z
  by_contra hnot
  have hy0 : 0 < ψ z.1 - V z := by
    have hv := (hVbounds z).1
    linarith
  have hψpositive : 0 < ψ z.1 := by
    have hv := (hVbounds z).1
    linarith
  let y0 : PParabolic.Space n × ℝ := z.1
  have hy0support : y0 ∈ tsupport ψ := by
    apply subset_closure
    change ψ y0 ≠ 0
    exact ne_of_gt (by simpa [y0] using hψpositive)
  have hy0Ω : y0 ∈ Ω := by
    rcases hsψ hy0support with ⟨hsx,hst⟩
    constructor
    · change PParabolic.spatialLength y0.1 < R
      change PParabolic.spatialLength y0.1 < r at hsx
      exact lt_trans hsx hrR
    · exact hst
  have hy0K : y0 ∈ K := hΩsubK hy0Ω
  let z0 : Cyl := ⟨y0,hy0K⟩
  let q : ℝ := ψ y0 - V z0
  have hq : 0 < q := by simpa [q,y0,z0] using hy0
  let g : Cyl → ℝ := fun w => max (ψ w.1 - V w) 0
  have hg : Continuous g := by
    dsimp [g]
    exact ((hψ.continuous.comp continuous_subtype_val).sub hV).max continuous_const
  have hg0 : g z0 = q := by
    dsimp [g,q]
    rw [max_eq_left hq.le]
  have hgAt : ContinuousAt g z0 := hg.continuousAt
  obtain ⟨δ1,hδ1,hδcontinuity⟩ :=
    (Metric.continuousAt_iff.mp hgAt) (q/4) (by positivity)
  obtain ⟨δ2,hδ2,hδΩ⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hy0Ω)
  let ρ : ℝ := min δ1 δ2
  have hρ : 0 < ρ := lt_min hδ1 hδ2
  let B : Set (PParabolic.Space n × ℝ) := Metric.ball y0 ρ
  have hBsub : B ⊆ Ω := by
    intro y hy
    have hdist : dist y y0 < ρ := by simpa [B] using Metric.mem_ball.mp hy
    have hdist2 : dist y y0 < δ2 := lt_of_lt_of_le hdist (min_le_right δ1 δ2)
    exact hδΩ (Metric.mem_ball.mpr hdist2)
  have hBmeas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hvolB : 0 < volume B := by
    exact Metric.isOpen_ball.measure_pos volume ⟨y0,Metric.mem_ball_self hρ⟩
  have hμB : μ B = volume B := by
    dsimp [μ]
    rw [Measure.restrict_apply hBmeas]
    rw [Set.inter_eq_left.mpr hBsub]
  have hμBtop : μ B ≠ ⊤ := (measure_lt_top μ B).ne
  have hμBpos : 0 < (μ B).toReal :=
    ENNReal.toReal_pos (ne_of_gt (by simpa [hμB] using hvolB)) hμBtop
  have hclose : ∀ᶠ k : ℕ in atTop, ∀ w : Cyl,
      dist (V w) (U ⟨k+1,by omega⟩ w.1) < q/4 := by
    have hset : {p : ℝ × ℝ | dist p.1 p.2 < q/4} ∈ uniformity ℝ :=
      Metric.uniformity_basis_dist.mem_iff.mpr ⟨q/4,by positivity,by intro p hp; exact hp⟩
    have h := hwhole {p : ℝ × ℝ | dist p.1 p.2 < q/4} hset
    simpa only [Set.mem_ofPred_eq] using h
  have hsmallEvent : ∀ᶠ k : ℕ in atTop, C / ((k+1:ℕ):ℝ) < (q/4)*(μ B).toReal := by
    have hlow : 0 < (q/4)*(μ B).toReal := mul_pos (by positivity) hμBpos
    obtain ⟨k₀,hk₀⟩ := exists_nat_gt (C / ((q/4)*(μ B).toReal))
    apply Filter.eventually_atTop.2
    refine ⟨k₀,?_⟩
    intro k hk
    apply (div_lt_iff₀ (by positivity : 0 < ((k+1:ℕ):ℝ))).2
    have hrat : C / ((q/4)*(μ B).toReal) < (k:ℝ) :=
      lt_of_lt_of_le hk₀ (by exact_mod_cast hk)
    have hmul := (div_lt_iff₀ hlow).mp hrat
    have hkcast : (k:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ k
    have hmul' := mul_le_mul_of_nonneg_right hkcast hlow.le
    have hlt : C < ((k+1:ℕ):ℝ) * ((q/4)*(μ B).toReal) := lt_of_lt_of_le hmul hmul'
    simpa [mul_comm] using hlt
  obtain ⟨k,hcloseK,hsmallK⟩ := (hclose.and hsmallEvent).exists
  let i : {N : ℕ // 1 ≤ N} := ⟨k+1,by omega⟩
  have hresLower : ∀ y ∈ B, q/4 ≤ max (ψ y-U i y) 0 := by
    intro y hyB
    have hyΩ := hBsub hyB
    have hyK := hΩsubK hyΩ
    let w : Cyl := ⟨y,hyK⟩
    have hdist : dist w z0 < δ1 := by
      have hraw : dist y y0 < ρ := by
        simpa [B] using Metric.mem_ball.mp hyB
      have hwDist : dist w z0 = dist y y0 := by
        change dist y y0 = dist y y0
        rfl
      rw [hwDist]
      exact lt_of_lt_of_le hraw (min_le_left δ1 δ2)
    have hgclose := hδcontinuity hdist
    have hgAbs : |g w-q| < q/4 := by
      simpa [Real.dist_eq,hg0] using hgclose
    have hgLower : q/2 < g w := by
      have h := (abs_lt.mp hgAbs).1
      dsimp [q] at h
      linarith
    have hpositive : q/2 < ψ y - V w := by
      by_contra hn
      have hle : ψ y - V w ≤ q/2 := le_of_not_gt hn
      have hmax : max (ψ y - V w) 0 ≤ q/2 :=
        max_le_iff.mpr ⟨hle,by positivity⟩
      have : g w ≤ q/2 := by simpa [g] using hmax
      linarith
    have hcloseUi := hcloseK w
    have habs : |V w - U i y| < q/4 := by
      simpa [i,Real.dist_eq] using hcloseUi
    have hleft := (abs_lt.mp habs).1
    have hres : q/4 < ψ y - U i y := by linarith
    exact le_of_lt (lt_of_lt_of_le hres (le_max_left _ _))
  have hIndicatorInt : Integrable (B.indicator (fun _ => q/4)) μ :=
    (integrable_const (q/4 : ℝ)).indicator hBmeas
  have hpoint : (B.indicator (fun _ => q/4)) ≤ᵐ[μ]
      (fun y => max (ψ y-U i y) 0) := by
    filter_upwards [ae_restrict_mem hΩmeas] with y hyΩ
    by_cases hyB : y ∈ B
    · rw [Set.indicator_of_mem hyB]
      exact hresLower y hyB
    · simp [Set.indicator,hyB]
  have hIntegralLower := integral_mono_ae hIndicatorInt (hresInt i) hpoint
  have hIntegralIndicator :
      (∫ y, B.indicator (fun _ => q/4) y ∂μ) = (q/4)*(μ B).toReal := by
    rw [integral_indicator hBmeas, integral_const]
    simp [Measure.real, smul_eq_mul, mul_comm]
  have hsmall : C / (i.val:ℝ) < (q/4)*(μ B).toReal := by
    simpa [i] using hsmallK
  have hupper := hResidual i
  have hpositiveLower : (q/4)*(μ B).toReal ≤
      ∫ y, max (ψ y-U i y) 0 ∂μ := by
    rw [← hIntegralIndicator]
    exact hIntegralLower
  have : (q/4)*(μ B).toReal ≤ C/(i.val:ℝ) := hpositiveLower.trans hupper
  linarith

theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_obstacle_penalty_sequence_contacts_obstacle
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (R a r b T : ℝ)
    (hR : 0 < R) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    ∃ u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (n := n) (PParabolic.euclideanBall R) b T,
    ∃ U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ,
      (∀ i, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
        (fun x t s => (i.val:ℝ)*max (ψ (x,t.val)-s) 0) (u i)) ∧
      (∀ i v, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
        (fun x t s => (i.val:ℝ)*max (ψ (x,t.val)-s) 0) v → v = u i) ∧
      (∀ i, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ u i t x ∧ u i t x ≤ a) ∧
      (∀ i, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        u i t x ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x) ∧
      (∀ i, ContinuousOn (U i) ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          U i (x,t.val) = u i t x) ∧
        (∀ t ∈ Icc b T, ∀ x, R ≤ PParabolic.spatialLength x → U i (x,t) = 0) ∧
        (∀ x, U i (x,b) = 0) ∧
        (∀ t ∈ Icc b T, ∀ x, 0 ≤ U i (x,t) ∧ U i (x,t) ≤ a) ∧
        (∀ s ∈ Icc b T, ∀ t ∈ Icc b T, ∀ x y : PParabolic.Space n,
          |U i (x,t)-U i (y,s)| ≤
            (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
              PParabolic.spatialLength (x-y) + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t-s|)) ∧
      (∀ i, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x, x ∈ PParabolic.euclideanBall R →
        U i (x,t.val) ≤ U ⟨i.val+1, by omega⟩ (x,t.val)) ∧
      (∀ i y, y ∈ PParabolic.euclideanBall R ×ˢ Ioo b T →
        (i.val:ℝ) * max (ψ y-U i y) 0 ≠ 0 → y ∈ tsupport ψ) ∧
      ∃ V : {z : PParabolic.Space n × ℝ //
          z ∈ ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T)} → ℝ,
        Continuous V ∧
        (∃ φ : ℕ → ℕ, StrictMono φ ∧
          TendstoUniformly
            (fun k z => U ⟨φ k + 1, by omega⟩ z.1)
            V atTop) ∧
        TendstoUniformly
          (fun k z => U ⟨k+1, by omega⟩ z.1)
          V atTop ∧
        (∀ z, 0 ≤ V z ∧ V z ≤ a) ∧
        (∀ (x y : PParabolic.Space n) (t s : ℝ) (hx : PParabolic.spatialLength x ≤ R) (ht : t ∈ Icc b T)
            (hy : PParabolic.spatialLength y ≤ R) (hs : s ∈ Icc b T),
          |V ⟨(x,t), ⟨hx,ht⟩⟩ - V ⟨(y,s), ⟨hy,hs⟩⟩| ≤
            (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
              PParabolic.spatialLength (x-y) + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t-s|) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ i,
          (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
            ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ≤ C ∧
          (∫ y, max (ψ y-U i y) 0
            ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ≤ C/(i.val:ℝ) ∧
          (∀ z, ψ z.1 ≤ V z)) ∧
        TendstoUniformly
          (fun k z => max (ψ z.1-U ⟨k+1,by omega⟩ z.1) 0)
          (fun _ : {z : PParabolic.Space n × ℝ //
            z ∈ ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T)} => 0) atTop := by
  classical
  obtain ⟨u,U,hsol,huniq,hbounds,hcap,hprops,horder,V,hV,hsub,hwhole,hVbounds,hVlip⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_obstacle_whole_sequence_locally_uniform_limit hn p R a r b T hR ha hr hrR hbt hp
      ψ hψ hcψ hsψ hψbounds
  have hpropsSource (i : {N : ℕ // 1 ≤ N}) :
      ContinuousOn (U i) ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        U i (x,t.val) = u i t x :=
    ⟨(hprops i).1,(hprops i).2.1⟩
  obtain ⟨C,hC,hsource⟩ := Wiener.Evolution.Penalty.penalty_source_bounds_for_representatives hn p R a r b T
    hR ha hr hrR hbt hp ψ hψ hcψ hsψ hψbounds u U huniq hpropsSource
  have hUrange (i : {N : ℕ // 1 ≤ N}) :
      ContinuousOn (U i) ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
      ∀ t ∈ Icc b T, ∀ x, 0 ≤ U i (x,t) ∧ U i (x,t) ≤ a :=
    ⟨(hprops i).1,(hprops i).2.2.2.2.1⟩
  have hsourceSupport : ∀ i y, y ∈ PParabolic.euclideanBall R ×ˢ Ioo b T →
      (i.val:ℝ) * max (ψ y-U i y) 0 ≠ 0 → y ∈ tsupport ψ := by
    intro i y hy hsourceNe
    have hNne : (i.val:ℝ) ≠ 0 := by
      exact ne_of_gt (by exact_mod_cast (Nat.pos_of_ne_zero (by omega : i.val ≠ 0)))
    have hresNe : max (ψ y-U i y) 0 ≠ 0 := by
      intro hz
      apply hsourceNe
      rw [hz,mul_zero]
    have hrange := (hprops i).2.2.2.2.1 y.2
      ⟨hy.2.1.le,hy.2.2.le⟩ y.1
    have hresPos : 0 < max (ψ y-U i y) 0 :=
      lt_of_le_of_ne (le_max_right _ _) (Ne.symm hresNe)
    have hdiffPos : 0 < ψ y-U i y := by
      by_contra hn
      have hle : ψ y-U i y ≤ 0 := le_of_not_gt hn
      have hzero : max (ψ y-U i y) 0 = 0 := max_eq_right hle
      rw [hzero] at hresPos
      exact (lt_irrefl 0) hresPos
    have hψPos : 0 < ψ y := by linarith [hrange.1]
    apply subset_closure
    change ψ y ≠ 0
    exact ne_of_gt hψPos
  have hcontact := Wiener.Evolution.Penalty.contact_from_l1_uniform_limit R a r b T ha hrR ψ hψ hsψ hψbounds
    U hUrange V hV hwhole hVbounds ⟨C,hC,hsource⟩
  have hresidualTendsto : TendstoUniformly
      (fun k z => max (ψ z.1-U ⟨k+1,by omega⟩ z.1) 0)
      (fun _ : {z : PParabolic.Space n × ℝ //
        z ∈ ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T)} => 0) atTop := by
    change ∀ s ∈ uniformity ℝ, ∀ᶠ k : ℕ in atTop,
      ∀ z : {z : PParabolic.Space n × ℝ // z ∈ ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T)},
        ((0:ℝ),max (ψ z.1-U ⟨k+1,by omega⟩ z.1) 0) ∈ s
    intro s hs
    obtain ⟨ε,hε,hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hs
    have hball : {p : ℝ × ℝ | dist p.1 p.2 < ε} ∈ uniformity ℝ :=
      Metric.uniformity_basis_dist.mem_iff.mpr ⟨ε,hε,by intro p hp; exact hp⟩
    have hevent := hwhole _ hball
    filter_upwards [hevent] with k hk
    intro z
    apply hsub
    change dist (0:ℝ) (max (ψ z.1-U ⟨k+1,by omega⟩ z.1) 0) < ε
    have habs : |V z-U ⟨k+1,by omega⟩ z.1| < ε := by
      simpa only [Set.mem_ofPred_eq,Real.dist_eq] using hk z
    have hdiff : ψ z.1-U ⟨k+1,by omega⟩ z.1 ≤
        |V z-U ⟨k+1,by omega⟩ z.1| := by
      calc
        _ ≤ V z-U ⟨k+1,by omega⟩ z.1 := sub_le_sub_right (hcontact z) _
        _ ≤ |V z-U ⟨k+1,by omega⟩ z.1| := le_abs_self _
    have hres := max_le_iff.mpr ⟨hdiff,abs_nonneg _⟩
    have hdistVal : dist (0:ℝ) (max (ψ z.1-U ⟨k+1,by omega⟩ z.1) 0) =
        max (ψ z.1-U ⟨k+1,by omega⟩ z.1) 0 := by simp [Real.dist_eq]
    rw [hdistVal]
    exact hres.trans_lt habs
  exact ⟨u,U,hsol,huniq,hbounds,hcap,hprops,horder,hsourceSupport,V,hV,hsub,hwhole,hVbounds,hVlip,
    ⟨C,hC,fun i => ⟨(hsource i).1,(hsource i).2,hcontact⟩⟩,hresidualTendsto⟩

end Wiener.Evolution.Penalty
