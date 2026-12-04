/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.SmoothObstacleSourceGlobalEnergy
public import PParabolic.Capacity.Necessity.SmoothPenaltyEnergyMassIdentified
public import PParabolic.Capacity.IntrinsicScaling
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
namespace Wiener.Necessity

private theorem coherent_gradient_congr_on {n : ℕ} (p : PParabolic.Exponent)
    (V : Set (PParabolic.Space n × ℝ)) (hV : IsOpen V)
    (f g : PParabolic.Space n × ℝ → ℝ) (hfg : EqOn f g V)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V f G) :
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V g G := by
  have hAE : f =ᵐ[volume.restrict V] g := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    exact hfg hz
  refine ⟨hG.1, ?step1⟩
  intro D hD a c hac hc hsub
  have hC : PParabolic.spaceTimeCylinder D a c ⊆ V := by
    intro z hz
    exact hsub (subset_closure hz)
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c ≤ volume.restrict V := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_mono hC le_rfl
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hG.2 D hD a c hac hc hsub)) (ae_mono hmeasure hAE) EventuallyEq.rfl)


/-- The original penalties have their energy bound and converge in total
source mass to the Riesz measure of the same continuation obstacle potential. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.smooth_penalty_continuation_mass_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R a r b T : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (hr : 0 < r)
    (hrR : r < R) (hbt : b < T)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let Q := PParabolic.euclideanBall R ×ˢ Ioo b T
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (μ : Measure Ω)
      (G F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ z ∈ Ω, 0 ≤ U z ∧ U z ≤ a ∧
        PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ z = (U z : EReal) ∧
        PParabolic.balayage p R b ψ z = (U z : EReal)) ∧
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω U F ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U F φ.val) (volume.restrict Ω) ∧
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U F φ.val y) = ∫ y : Ω, φ.val y.val ∂μ) ∧
      μ.support ⊆ {z : Ω | z.val ∈ tsupport ψ} ∧ μ univ < ⊤ ∧
      PParabolic.IsWeakSupersolutionWith p Ω U G ∧
      Integrable (fun y => ‖G y‖ ^ p.val) (volume.restrict Ω) ∧
      (∫ y in Ω, ‖G y‖ ^ p.val) ≤ a * (μ univ).toReal ∧
      ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
      ∃ (u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
        (v : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ)
        (z : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p
          (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R))
        (J : {N : ℕ // 1 ≤ N} → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
        (ν : {N : ℕ // 1 ≤ N} → Measure Q),
        PParabolic.Obstacle.Internal.Evolution.Penalty.SmoothObstacleContactOriginalResult hn p R a r b T hbt hpE ψ u v ∧
        (∀ i, PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) (u i) (z i)
          (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v i (y.1,y.2.val)) (J i)) ∧
        (∀ i, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE (z i t) = PParabolic.FunctionSpaces.Evolution.HPath.interior (u i) t) ∧
        (∀ i, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          (∫ y in Q, (i.val : ℝ) * max (ψ y - v i y) 0 * φ.val y) = ∫ y : Q, φ.val y.val ∂ν i) ∧
        (∀ i, IsLocallyFiniteMeasure (ν i) ∧ Measure.Regular (ν i) ∧
          (ν i).support ⊆ {y : Q | y.val ∈ tsupport ψ} ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v i) (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (J i)) φ.val y) =
              ∫ y : Q, φ.val y.val ∂ν i) ∧
        (∀ i, (∫ t, ∫ x, ‖J i (x,t)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
          a * (∫ y in Q, (i.val : ℝ) * max (ψ y - v i y) 0)) ∧
        (∀ i, ENNReal.ofReal (∫ y in Q, (i.val : ℝ) * max (ψ y - v i y) 0) =
          (ν i) univ) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          Tendsto (fun j => ∫ y : Q, φ.val y.val ∂ν ⟨j+1,by omega⟩) atTop
            (𝓝 (∫ y : Ω, φ.val y.val ∂μ))) ∧
        Tendsto (fun j => (ν ⟨j+1,by omega⟩) univ) atTop (𝓝 (μ univ)) := by
  classical
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioo b T
  let C : Set (PParabolic.Space n × ℝ) := {x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQΩ : Q ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hsψQ : tsupport ψ ⊆ Q := by
    intro y hy
    exact ⟨lt_trans (hsψ hy).1 hrR,(hsψ hy).2⟩
  have hsψΩ : tsupport ψ ⊆ Ω := hsψQ.trans hQΩ
  obtain ⟨U,μ,G,F,_hUc,hU,hμloc,hμreg,hF,hμrep,hμsupport,_hμmass,hμfinite,
    hraw,hInt,hE⟩ := PParabolic.Capacity.Internal.Necessity.smooth_obstacle_source_global_energy hn p hp R b a hR ha ψ hψ hcψ
      hsψΩ hψbounds (tsupport ψ) hcψ hsψΩ Subset.rfl
  obtain ⟨hpE,u,v,z,J,ν,V,P,H,μQ,hOriginal,_hVc,_hUniform,_hPc,hPweak,hPred,
    hWP,hWraw,hμQloc,hμQreg,hμQrep,hμQsupport,_hμQfinite,_hHint,_hE,hjoint,
    hvalues,hsource,hν,hWeakConv,hMass,hpenenergy,hpenmass⟩ := PParabolic.Capacity.Internal.Necessity.smooth_penalty_energy_mass_identified_source hn p hp
      R a r b T hR ha hr hrR hbt ψ hψ hcψ hsψ hψbounds
  let W : PParabolic.Space n × ℝ → ℝ := fun y => if hy : y ∈ C then V ⟨y,hy⟩ else 0
  have hWU : EqOn W U Q := by
    intro y hy
    have hPU : P y = U y := EReal.coe_injective ((hPred y (hQΩ hy)).trans (hU y (hQΩ hy)).2.2.1)
    exact (hWP hy).trans hPU
  have hHQ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q U H :=
    Wiener.Necessity.coherent_gradient_congr_on p Q hQ W U hWU H hWraw.1.hasCoherentSpatialGradient
  have hμQrepU (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val) (volume.restrict Q) ∧
      (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val y) = ∫ y : Q, φ.val y.val ∂μQ := by
    have he : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W H φ.val =ᵐ[volume.restrict Q] PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val := by
      filter_upwards [ae_restrict_mem hQ.measurableSet] with y hy
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hWU hy]
    exact ⟨(hμQrep φ).1.congr he,(integral_congr_ae he).symm.trans (hμQrep φ).2⟩
  let : IsLocallyFiniteMeasure μ := hμloc
  have hrestrict := PParabolic.Capacity.Internal.Comparison.weakRieszMeasure_restrict_open_source p Ω Q hΩ hQ hQΩ U
    (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hraw)) F hF μ (fun φ => (hμrep φ).2) μQ hμQloc hμQreg H hHQ hμQrepU
  let : Measure.Regular μ := hμreg
  let : Measure.Regular μQ := hμQreg
  have hμall : μ univ = μ (Subtype.val ⁻¹' tsupport ψ) := by
    apply measure_congr
    filter_upwards [μ.support_mem_ae_of_regular] with y hy
    exact propext (iff_of_true trivial (hμsupport hy))
  have hμQall : μQ univ = μQ (Subtype.val ⁻¹' tsupport ψ) := by
    apply measure_congr
    filter_upwards [μQ.support_mem_ae_of_regular] with y hy
    exact propext (iff_of_true trivial (hμQsupport hy))
  have hμQμ : μQ univ = μ univ := by
    rw [hμQall,hrestrict (tsupport ψ) hsψQ,← hμall]
  have htestMass (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
      (∫ y : Q, φ.val y.val ∂μQ) = ∫ y : Ω, φ.val y.val ∂μ := by
    let φΩ : PParabolic.Analysis.smoothTestSubmodule Ω :=
      ⟨φ.val,φ.property.1,φ.property.2.1,φ.property.2.2.trans hQΩ⟩
    have hFQ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q U F := by
      refine ⟨hF.1.mono_measure (Measure.restrict_mono hQΩ le_rfl), ?step2⟩
      intro D hD c d hcd hc hsub
      exact hF.2 D hD c d hcd hc (hsub.trans hQΩ)
    have hweakQ := PParabolic.IsWeakSupersolution.restrict_open p Ω Q hΩ hQ hQΩ U (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hraw))
    have hpair := PParabolic.Capacity.Internal.Capacity.weakPairing_eq_of_coherent_spatial_gradients p Q hQ U
      hweakQ.1 F H hFQ hHQ φ
    have hzeroQ (y : PParabolic.Space n × ℝ) (hy : y ∉ Q) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U F φ.val y = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p U F φ.val (fun hm => hy (φ.property.2.2 hm))
    have hzeroΩ (y : PParabolic.Space n × ℝ) (hy : y ∉ Ω) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U F φ.val y = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p U F φ.val (fun hm => hy (hQΩ (φ.property.2.2 hm)))
    have hset : (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U F φ.val y) =
        ∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U F φ.val y := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzeroΩ,
        setIntegral_eq_integral_of_forall_compl_eq_zero hzeroQ]
    calc
      (∫ y : Q, φ.val y.val ∂μQ) = ∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val y := (hμQrepU φ).2.symm
      _ = ∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U F φ.val y := hpair.symm
      _ = ∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U F φΩ.val y := hset.symm
      _ = ∫ y : Ω, φ.val y.val ∂μ := (hμrep φΩ).2
  refine ⟨U,μ,G,F,hU,hμloc,hμreg,hF,hμrep,hμsupport,hμfinite,hraw,hInt,hE,
    hpE,u,v,z,J,ν,hOriginal,hjoint,hvalues,hsource,hν,hpenenergy,hpenmass,?step3,?step4⟩
  · intro φ
    rw [← htestMass φ]
    exact hWeakConv φ
  · rw [← hμQμ]
    exact hMass

end Wiener.Necessity
