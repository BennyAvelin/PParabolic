/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.Path
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.Weak
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.Equation.Weak.Basic.Restriction
import PParabolic.Equation.Weak.JointTest
import PParabolic.Equation.Operator.Euler.FluxPairing
import PParabolic.FunctionSpaces.TimeDependent.RealTimeReflection
import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeIdentity
import Mathlib.MeasureTheory.Function.LpSpace.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak Wiener.Resolutivity.Dirichlet
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet

private theorem dd51_tensor_identity_from_raw
    {n : ℕ} (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)} {B : Set (PParabolic.Space n)}
    (hBb : Bornology.IsBounded B) {b T : ℝ}
    (hsubset : closure (PParabolic.spaceTimeCylinder B b T) ⊆ U)
    (u₁ u₂ : PParabolic.Space n × ℝ → ℝ) (G₁ G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hweak : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      Integrable (fun y => -(u₁ y-u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        inner ℝ (PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))
        (volume.restrict U) ∧
      (∫ y in U, -(u₁ y-u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        inner ℝ (PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) = 0)
    (Hraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (zraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hHrawEq : ∀ y, Hraw y = PParabolic.Equation.pFlux p (G₁ (y.1,y.2.val))-PParabolic.Equation.pFlux p (G₂ (y.1,y.2.val)))
    (hzrawEq : ∀ y, zraw y = u₁ (y.1,y.2.val)-u₂ (y.1,y.2.val))
    (hHrawMem : MemLp Hraw p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T))
    (hzrawMem : MemLp zraw p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T))
    (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (hHsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (H t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B] fun x => Hraw (x,t))
    (hzsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (z t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B] fun x => zraw (x,t)) :
    ∀ (g : PParabolic.Space n → ℝ) (_hg : ContDiff ℝ (⊤ : ℕ∞) g)
      (_hgc : HasCompactSupport g) (_hgs : tsupport g ⊆ B)
      (theta : ℝ → ℝ) (_htheta : ContDiff ℝ (⊤ : ℕ∞) theta)
      (_htc : HasCompactSupport theta) (_hts : tsupport theta ⊆ Ioo b T),
      (∫ t, theta t.val * (∫ x, inner ℝ (H t x) (PParabolic.FunctionSpaces.smoothSpatialGradient g x)
        ∂PParabolic.FunctionSpaces.spatialMeasure B) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
      (∫ t, deriv theta t.val * (∫ x, z t x * g x
        ∂PParabolic.FunctionSpaces.spatialMeasure B) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0 := by
  intro g hg hgc hgs theta htheta htc hts
  let phi : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest g theta
  have hphi : ContDiff ℝ (⊤ : ℕ∞) phi := PParabolic.Equation.Internal.LocalEnergy.Weak.contDiff_tensorTest hg htheta
  have hphiC : HasCompactSupport phi := PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_tensorTest hgc htc
  have hphiB : tsupport phi ⊆ PParabolic.spaceTimeCylinder B b T := by
    intro y hy
    have hp := PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_tensorTest_subset g theta hy
    exact ⟨hgs hp.1, hts hp.2⟩
  have hphiU : tsupport phi ⊆ U := fun y hy =>
    hsubset (subset_closure (hphiB hy))
  let testU : PParabolic.Analysis.smoothTestSubmodule U := ⟨phi, hphi, hphiC, hphiU⟩
  let F : PParabolic.Space n × ℝ → ℝ := fun y =>
    -(u₁ y-u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y +
      inner ℝ (PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y)
  let A : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    inner ℝ (Hraw y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (y.1,y.2.val))
  let C : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    zraw y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi (y.1,y.2.val)
  have hFweak (y : PParabolic.Space n × ℝ) :
      F y = PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u₁ G₁ phi y - PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u₂ G₂ phi y := by
    simp [F, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, inner_sub_left]
    ring
  have hFzeroU : ∀ y ∉ U, F y = 0 := by
    intro y hy
    have hnot : y ∉ tsupport phi := fun hp => hy (hphiU hp)
    rw [hFweak y,
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u₁ G₁ phi hnot,
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u₂ G₂ phi hnot]
    simp
  have hFzeroB : ∀ y ∉ PParabolic.spaceTimeCylinder B b T, F y = 0 := by
    intro y hy
    have hnot : y ∉ tsupport phi := fun hp => hy (hphiB hp)
    rw [hFweak y,
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u₁ G₁ phi hnot,
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u₂ G₂ phi hnot]
    simp
  have hUintegral : (∫ y in U, F y) = 0 := by
    simpa [F] using (hweak testU).2
  have hfull : (∫ y, F y ∂(volume.prod volume)) = 0 := by
    calc
      _ = ∫ y in U, F y :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hFzeroU).symm
      _ = 0 := hUintegral
  have hBint : (∫ y, F y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) = 0 := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    calc
      _ = ∫ y, F y ∂(volume.prod volume) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hFzeroB
      _ = 0 := hfull
  have hSTint : (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
      F (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) = 0 := by
    calc
      _ = ∫ y, F y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure B b T F
      _ = 0 := hBint
  have hFiniteB : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr hBb.measure_lt_top.ne
  have hFiniteT : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hFiniteCylinder : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) := by
    change IsFiniteMeasure ((volume.restrict B).prod (volume.restrict (Ioo b T)))
    infer_instance
  have hphiGrad := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hphi hphiC p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T)
  have hphiTime := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative hphi hphiC p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T)
  have hphiGradST : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (y.1,y.2.val)) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hphiGrad
  have hphiTimeST : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi (y.1,y.2.val)) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hphiTime
  have hAint : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      inner ℝ (Hraw y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (y.1,y.2.val)))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hHrawMem hphiGradST
  have hHolder : ENNReal.HolderTriple p.dual.q p.q 1 := p.holder_conjugate.symm
  have hCint : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      zraw y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) := by
    have haux := hzrawMem.integrable_mul hphiTimeST
    convert haux using 1
    rfl
  have hsumInt : (∫ y, A y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) -
      (∫ y, C y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) = 0 := by
    have hFsum (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) :
        F (y.1,y.2.val) = A y - C y := by
      simp [F, A, C, phi,
        PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_tensorTest (hg.of_le (by simp)) (htheta.of_le (by simp)),
        PParabolic.Equation.Internal.LocalEnergy.Weak.testSpatialGradient_tensorTest (hg.of_le (by simp)) (htheta.of_le (by simp)),
        hHrawEq y, hzrawEq y]
      ring
    have hsum : (∫ y, (A y - C y) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) = 0 := by
      calc
        _ = ∫ y, F (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T := by
          apply integral_congr_ae
          exact ae_of_all _ (fun y => (hFsum y).symm)
        _ = 0 := hSTint
    calc
      _ = ∫ y, (A y - C y) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T :=
        (integral_sub hAint hCint).symm
      _ = 0 := hsum
  have hAprod := integral_prod_symm A hAint
  have hCprod := integral_prod_symm C hCint
  have hiter : (∫ t, ∫ x, A (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure B
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
      (∫ t, ∫ x, C (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure B
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0 := by
    rw [← hAprod, ← hCprod]
    exact hsumInt
  have hFluxSection : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      theta t.val * (∫ x, inner ℝ (H t x) (PParabolic.FunctionSpaces.smoothSpatialGradient g x)
        ∂PParabolic.FunctionSpaces.spatialMeasure B) = ∫ x, A (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure B := by
    filter_upwards [hHsec] with t ht
    calc
      theta t.val * (∫ x, inner ℝ (H t x) (PParabolic.FunctionSpaces.smoothSpatialGradient g x)
          ∂PParabolic.FunctionSpaces.spatialMeasure B) =
        ∫ x, theta t.val * inner ℝ (H t x) (PParabolic.FunctionSpaces.smoothSpatialGradient g x)
          ∂PParabolic.FunctionSpaces.spatialMeasure B := (integral_const_mul _ _).symm
      _ = ∫ x, A (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure B := by
        apply integral_congr_ae
        filter_upwards [ht] with x hx
        simp [A, phi, PParabolic.Equation.Internal.LocalEnergy.Weak.testSpatialGradient_tensorTest
          (hg.of_le (by simp)) (htheta.of_le (by simp)), hx, inner_smul_right]
  have hValueSection : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      deriv theta t.val * (∫ x, z t x * g x ∂PParabolic.FunctionSpaces.spatialMeasure B) =
        ∫ x, C (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure B := by
    filter_upwards [hzsec] with t ht
    calc
      deriv theta t.val * (∫ x, z t x * g x ∂PParabolic.FunctionSpaces.spatialMeasure B) =
        ∫ x, deriv theta t.val * (z t x * g x) ∂PParabolic.FunctionSpaces.spatialMeasure B :=
          (integral_const_mul _ _).symm
      _ = ∫ x, C (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure B := by
        apply integral_congr_ae
        filter_upwards [ht] with x hx
        simp [C, phi, PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_tensorTest
          (hg.of_le (by simp)) (htheta.of_le (by simp)), hx]
        ring
  have hFluxOuter :
      (∫ t, theta t.val * (∫ x, inner ℝ (H t x) (PParabolic.FunctionSpaces.smoothSpatialGradient g x)
        ∂PParabolic.FunctionSpaces.spatialMeasure B) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t, ∫ x, A (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
    integral_congr_ae hFluxSection
  have hValueOuter :
      (∫ t, deriv theta t.val * (∫ x, z t x * g x
        ∂PParabolic.FunctionSpaces.spatialMeasure B) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t, ∫ x, C (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
    integral_congr_ae hValueSection
  rw [hFluxOuter, hValueOuter]
  exact hiter

private theorem dd51_time_support_margin {b T : ℝ} (hbt : b < T)
    {eta : ℝ → ℝ} (hc : HasCompactSupport eta)
    (hs : tsupport eta ⊆ Ioo b T) :
    ∃ δ : ℝ, 0 < δ ∧ b + δ ≤ T - δ ∧
      tsupport eta ⊆ Ioo (b + δ) (T - δ) := by
  obtain ⟨a, ha, hla⟩ := hc.exists_forall_le'
    (continuous_id.sub continuous_const).continuousOn
    (fun x hx => sub_pos.mpr (hs hx).1)
  obtain ⟨z, hz, hlz⟩ := hc.exists_forall_le'
    (continuous_const.sub continuous_id).continuousOn
    (fun x hx => sub_pos.mpr (hs hx).2)
  let δ : ℝ := min (min a z / 2) ((T - b) / 4)
  have hmin : 0 < min a z := lt_min ha hz
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδa : δ < a := by
    have hδle : δ ≤ min a z / 2 := min_le_left _ _
    have hmina : min a z ≤ a := min_le_left _ _
    dsimp [δ] at hδle
    nlinarith
  have hδz : δ < z := by
    have hδle : δ ≤ min a z / 2 := min_le_left _ _
    have hminz : min a z ≤ z := min_le_right _ _
    dsimp [δ] at hδle
    nlinarith
  have hδlen : δ ≤ (T - b) / 4 := min_le_right _ _
  refine ⟨δ, hδ, ?_, ?_⟩
  · dsimp [δ] at hδlen ⊢
    nlinarith
  · intro x hx
    have h₁ := hla x hx
    have h₂ := hlz x hx
    change a ≤ x - b at h₁
    change z ≤ T - x at h₂
    constructor <;> dsimp [δ] at * <;> nlinarith

/-- Assuming `hpath` gives the cutoff form and `hU` identifies the continuous `L²` representative, it vanishes at both closed endpoints. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_zero_sourceA3_endpoints {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) {b T : ℝ} (hbt : b < T)
    (chi : PParabolic.Space n → ℝ) (eta : ℝ → ℝ)
    (hceta : HasCompactSupport eta) (hetaSupport : tsupport eta ⊆ Ioo b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hB)
    (hpath : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => eta t.val * chi x * z t x)
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, PParabolic.FunctionSpaces.ValueLp B))
    (hU : (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 ∧ U (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = 0 := by
  obtain ⟨δ, hδ, hgap, hmargin⟩ := Wiener.Resolutivity.Dirichlet.dd51_time_support_margin hbt hceta hetaSupport
  have hηzeroLeft {t : ℝ} (ht : t ∈ Ioo b (b + δ)) : eta t = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have hm := hmargin hs
    linarith [ht.2, hm.1]
  have hηzeroRight {t : ℝ} (ht : t ∈ Ioo (T - δ) T) : eta t = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have hm := hmargin hs
    linarith [ht.1, hm.2]
  have hUleftAE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      t.val ∈ Ioo b (b + δ) → U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = 0 := by
    filter_upwards [hU, hpath] with t hrep hval
    intro ht
    have hη0 := hηzeroLeft ht
    have hv0 : (v t).val.snd = 0 := by
      apply Subtype.ext
      apply AEEqFun.ext
      have hprod : (fun x => eta t.val * chi x * z t x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
          (fun _ => (0 : ℝ)) := ae_of_all _ fun x => by simp [hη0]
      exact hval.trans (hprod.trans AEEqFun.coeFn_zero.symm)
    have hj0 : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t) = 0 := by
      change (v t).val.snd = 0
      exact hv0
    calc
      U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t) := hrep.symm
      _ = 0 := hj0
  have hUrightAE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      t.val ∈ Ioo (T - δ) T → U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = 0 := by
    filter_upwards [hU, hpath] with t hrep hval
    intro ht
    have hη0 := hηzeroRight ht
    have hv0 : (v t).val.snd = 0 := by
      apply Subtype.ext
      apply AEEqFun.ext
      have hprod : (fun x => eta t.val * chi x * z t x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
          (fun _ => (0 : ℝ)) := ae_of_all _ fun x => by simp [hη0]
      exact hval.trans (hprod.trans AEEqFun.coeFn_zero.symm)
    have hj0 : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t) = 0 := by
      change (v t).val.snd = 0
      exact hv0
    calc
      U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t) := hrep.symm
      _ = 0 := hj0
  let clamp : ℝ → ℝ := fun t => min T (max b t)
  have hclamp : Continuous clamp := continuous_const.min (continuous_const.max continuous_id)
  have hclampMem (t : ℝ) : clamp t ∈ Icc b T := by
    constructor
    · exact le_min hbt.le (le_max_left _ _)
    · exact min_le_left _ _
  let inc : ℝ → PParabolic.FunctionSpaces.Evolution.ClosedTime b T := fun t => ⟨clamp t, hclampMem t⟩
  have hinc : Continuous inc := hclamp.subtype_mk hclampMem
  let Uext : ℝ → PParabolic.FunctionSpaces.ValueLp B := fun t => U (inc t)
  have hUext : Continuous Uext := U.continuous.comp hinc
  have hUextInterior (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      Uext t.val = U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
    apply congrArg U
    apply Subtype.ext
    simp [inc, clamp, max_eq_right t.property.1.le, min_eq_right t.property.2.le]
  have hleftSubset : Ioo b (b + δ) ⊆ Ioo b T := by
    intro t ht
    exact ⟨ht.1, lt_of_lt_of_le ht.2 (le_trans hgap (by linarith))⟩
  have hrightSubset : Ioo (T - δ) T ⊆ Ioo b T := by
    intro t ht
    exact ⟨lt_of_le_of_lt (by linarith [hgap]) ht.1, ht.2⟩
  have hleftImp : ∀ᵐ t ∂volume.restrict (Ioo b T),
      t ∈ Ioo b (b + δ) → Uext t = 0 := by
    rw [ae_restrict_iff_subtype measurableSet_Ioo]
    filter_upwards [hUleftAE] with t ht
    intro htl
    rw [hUextInterior]
    exact ht htl
  have hrightImp : ∀ᵐ t ∂volume.restrict (Ioo b T),
      t ∈ Ioo (T - δ) T → Uext t = 0 := by
    rw [ae_restrict_iff_subtype measurableSet_Ioo]
    filter_upwards [hUrightAE] with t ht
    intro htl
    rw [hUextInterior]
    exact ht htl
  have hleftRestr : ∀ᵐ t ∂volume.restrict (Ioo b (b + δ)),
      t ∈ Ioo b (b + δ) → Uext t = 0 :=
    hleftImp.filter_mono (ae_mono (Measure.restrict_mono hleftSubset le_rfl))
  have hrightRestr : ∀ᵐ t ∂volume.restrict (Ioo (T - δ) T),
      t ∈ Ioo (T - δ) T → Uext t = 0 :=
    hrightImp.filter_mono (ae_mono (Measure.restrict_mono hrightSubset le_rfl))
  have hleftZero : Uext =ᵐ[volume.restrict (Ioo b (b + δ))] (fun _ => 0) := by
    filter_upwards [hleftRestr, ae_restrict_mem measurableSet_Ioo] with t ht hm
    exact ht hm
  have hrightZero : Uext =ᵐ[volume.restrict (Ioo (T - δ) T)] (fun _ => 0) := by
    filter_upwards [hrightRestr, ae_restrict_mem measurableSet_Ioo] with t ht hm
    exact ht hm
  have hleftEq : EqOn Uext (fun _ => (0 : PParabolic.FunctionSpaces.ValueLp B)) (Ioo b (b + δ)) :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hleftZero isOpen_Ioo
      hUext.continuousOn continuousOn_const
  have hrightEq : EqOn Uext (fun _ => (0 : PParabolic.FunctionSpaces.ValueLp B)) (Ioo (T - δ) T) :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hrightZero isOpen_Ioo
      hUext.continuousOn continuousOn_const
  have hbclosure : b ∈ closure (Ioo b (b + δ)) := by
    rw [closure_Ioo (ne_of_lt (by linarith : b < b + δ))]
    exact ⟨le_rfl, le_of_lt (by linarith : b < b + δ)⟩
  have hTclosure : T ∈ closure (Ioo (T - δ) T) := by
    rw [closure_Ioo (ne_of_lt (by linarith : T - δ < T))]
    exact ⟨by linarith, le_rfl⟩
  have hbFilter : NeBot (𝓝[Ioo b (b + δ)] b) :=
    mem_closure_iff_nhdsWithin_neBot.mp hbclosure
  have hTFilter : NeBot (𝓝[Ioo (T - δ) T] T) :=
    mem_closure_iff_nhdsWithin_neBot.mp hTclosure
  have hbcont : Tendsto Uext (𝓝[Ioo b (b + δ)] b) (𝓝 (Uext b)) :=
    hUext.continuousAt.mono_left inf_le_left
  have hTcont : Tendsto Uext (𝓝[Ioo (T - δ) T] T) (𝓝 (Uext T)) :=
    hUext.continuousAt.mono_left inf_le_left
  have hbzero : Tendsto Uext (𝓝[Ioo b (b + δ)] b) (𝓝 (0 : PParabolic.FunctionSpaces.ValueLp B)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hleftEq ht).symm
  have hTzero : Tendsto Uext (𝓝[Ioo (T - δ) T] T) (𝓝 (0 : PParabolic.FunctionSpaces.ValueLp B)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hrightEq ht).symm
  have hbeq : Uext b = 0 := tendsto_nhds_unique hbcont hbzero
  have hTeq : Uext T = 0 := tendsto_nhds_unique hTcont hTzero
  constructor
  · simpa [Uext, inc, clamp, PParabolic.FunctionSpaces.Evolution.initialTime,
      max_eq_right hbt.le, min_eq_right hbt.le] using hbeq
  · simpa [Uext, inc, clamp, PParabolic.FunctionSpaces.Evolution.terminalTime] using hTeq

private theorem dd51_sourceA3_energy_data {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) {b T : ℝ} (hbt : b < T)
    (v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hB)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (psi : PParabolic.MixedGraph p hB) (phi : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) phi → HasCompactSupport phi →
      tsupport phi ⊆ Ioo b T →
      (∫ t, f t psi * phi t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB psi) * deriv phi t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, PParabolic.FunctionSpaces.ValueLp B),
      (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
        (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (1 / 2 : ℝ) * ‖U t‖ ^ 2 - (1 / 2 : ℝ) * ‖U s‖ ^ 2 =
          ∫ τ, f τ (v τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  obtain ⟨U, hA3, _huniq⟩ := PParabolic.FunctionSpaces.Internal.Resolutivity.Obstacle.sourceA3_parent
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB) hbt hv hf hweak
  exact ⟨U, hA3.1, hA3.2.2⟩

/-- Assuming `hpath` gives the cutoff path and `hweak` its weak derivative identity, the energy identity and endpoint values give zero total dual work. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_energy_zero {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) {b T : ℝ} (hbt : b < T)
    (chi : PParabolic.Space n → ℝ) (eta : ℝ → ℝ) (hceta : HasCompactSupport eta)
    (hetaSupport : tsupport eta ⊆ Ioo b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hB)
    (hpath : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => eta t.val * chi x * z t x)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (psi : PParabolic.MixedGraph p hB) (phi : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) phi → HasCompactSupport phi →
      tsupport phi ⊆ Ioo b T →
      (∫ t, f t psi * phi t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB psi) * deriv phi t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    (∫ τ, f τ (v τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0 := by
  obtain ⟨U, hU, hEnergy⟩ := Wiener.Resolutivity.Dirichlet.dd51_sourceA3_energy_data p hB hbt v hv f hf hweak
  have hends := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_zero_sourceA3_endpoints p hB hbt chi eta hceta
    hetaSupport z v hpath U hU
  let s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := PParabolic.FunctionSpaces.Evolution.initialTime hbt
  let t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := PParabolic.FunctionSpaces.Evolution.terminalTime hbt
  have henergy' := hEnergy s t hbt.le
  rw [hends.1, hends.2] at henergy'
  have hslice : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t = Set.univ := by
    ext τ
    exact iff_of_true ⟨τ.property.1, τ.property.2.le⟩ (Set.mem_univ τ)
  have hmeasure : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t = PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure, hslice, Measure.restrict_univ]
  rw [hmeasure] at henergy'
  simpa using henergy'.symm

/-- Pairing the time derivative with the separable cutoff path gives the localized
distributional pairing, with the same spatial and temporal cutoff factors
throughout. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_pairing_expand {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) {b T : ℝ}
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hchiCompact : HasCompactSupport chi)
    (eta : ℝ → ℝ) (_heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (_hetaCompact : HasCompactSupport eta)
    (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.spatialMeasure B))
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (Hraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (zraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (Graw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (hHsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (H t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => Hraw (x,t))
    (hzsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (z t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => zraw (x,t))
    (v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hB)
    (hpath : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => eta t.val * chi x * zraw (x,t)) ∧
      ((v t).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => eta t.val • (chi x • Graw (x,t) +
          zraw (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)))
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB))
    (hfFormula : ∀ (t : PParabolic.FunctionSpaces.Evolution.Time b T) (psi : PParabolic.MixedGraph p hB),
        f t psi =
          -(∫ x, eta t.val * inner ℝ (H t x)
              (chi x • psi.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B)
          + ∫ x, (deriv eta t.val * (z t x *
              (chi x * psi.val.fst.val.fst x)) -
              eta t.val * inner ℝ (H t x)
                (psi.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
              ∂PParabolic.FunctionSpaces.spatialMeasure B) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      f t (v t) = ∫ x,
        -(eta t.val * chi x) * inner ℝ (Hraw (x,t))
          (eta t.val • (chi x • Graw (x,t) +
            zraw (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
        + ((deriv eta t.val * chi x * zraw (x,t) -
            inner ℝ (Hraw (x,t)) (eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) *
          (eta t.val * chi x * zraw (x,t))) ∂PParabolic.FunctionSpaces.spatialMeasure B := by
  have hchiTop : MemLp chi ∞ (PParabolic.FunctionSpaces.spatialMeasure B) :=
    (hchi.continuous.memLp_of_hasCompactSupport (p := ∞) hchiCompact).restrict B
  have hchi1 : ContDiff ℝ 1 chi := hchi.of_le (by norm_num)
  have hgradCont := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient hchi1
  have hgradCompact := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient
    hchiCompact
  have hgradTop : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient chi) ∞ (PParabolic.FunctionSpaces.spatialMeasure B) :=
    (hgradCont.memLp_of_hasCompactSupport hgradCompact).restrict B
  filter_upwards [hpath, hHsec, hzsec] with t ht hHt hzt
  have hval : (v t).val.fst.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
      fun x => eta t.val * chi x * zraw (x,t) := by
    have hcommon : (v t).val.fst.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        (v t).val.snd := by
      change (v t).val ∈ PParabolic.MixedGraph p hB
      exact (v t).property
    exact hcommon.trans ht.1
  let gradV : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure B) :=
    (v t).val.fst.val.snd
  let valV : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure B) := (v t).val.fst.val.fst
  let a : PParabolic.Space n → ℝ := fun x =>
    eta t.val * inner ℝ (H t x) (chi x • gradV x)
  let bb : PParabolic.Space n → ℝ := fun x =>
    deriv eta t.val * (z t x * (chi x * valV x))
  let c : PParabolic.Space n → ℝ := fun x =>
    eta t.val * inner ℝ (H t x) (valV x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)
  let : ENNReal.HolderTriple ∞ p.q p.q :=
    (ENNReal.holderTriple_iff ∞ p.q p.q).2 (by simp)
  have hchiGrad : MemLp (fun x => chi x • gradV x) p.q (PParabolic.FunctionSpaces.spatialMeasure B) :=
    (Lp.memLp gradV).smul (p := ∞) (q := p.q) (r := p.q) hchiTop
  have hchiValue : MemLp (fun x => chi x * valV x) p.q (PParabolic.FunctionSpaces.spatialMeasure B) := by
    have h := (Lp.memLp valV).smul (p := ∞) (q := p.q) (r := p.q) hchiTop
    convert h using 1
    ext x
    rfl
  have hIa0 : Integrable (fun x => inner ℝ (H t x)
      (chi x • gradV x)) (PParabolic.FunctionSpaces.spatialMeasure B) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp (H t)) hchiGrad
  have hIa : Integrable a (PParabolic.FunctionSpaces.spatialMeasure B) := by
    exact hIa0.const_mul (eta t.val)
  let : ENNReal.HolderTriple p.dual.q p.q 1 := p.holder_conjugate.symm
  have hIb0 : Integrable (fun x => z t x * (chi x * valV x))
      (PParabolic.FunctionSpaces.spatialMeasure B) := (Lp.memLp (z t)).integrable_mul hchiValue
  have hIb : Integrable bb (PParabolic.FunctionSpaces.spatialMeasure B) := by
    exact hIb0.const_mul (deriv eta t.val)
  let : ENNReal.HolderTriple p.q ∞ p.q :=
    (ENNReal.holderTriple_iff p.q ∞ p.q).2 (by simp)
  have hgradValue : MemLp (fun x => valV x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)
      p.q (PParabolic.FunctionSpaces.spatialMeasure B) :=
    hgradTop.smul (p := p.q) (q := ∞) (r := p.q) (Lp.memLp valV)
  have hIc0 : Integrable (fun x => inner ℝ (H t x)
      (valV x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) (PParabolic.FunctionSpaces.spatialMeasure B) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp (H t)) hgradValue
  have hIc : Integrable c (PParabolic.FunctionSpaces.spatialMeasure B) := by
    exact hIc0.const_mul (eta t.val)
  have hsum : -(∫ x, a x ∂PParabolic.FunctionSpaces.spatialMeasure B) +
      ∫ x, (bb x - c x) ∂PParabolic.FunctionSpaces.spatialMeasure B =
      ∫ x, (-a x + (bb x - c x)) ∂PParabolic.FunctionSpaces.spatialMeasure B := by
    calc
      _ = (∫ x, -a x ∂PParabolic.FunctionSpaces.spatialMeasure B) +
          (∫ x, (bb x - c x) ∂PParabolic.FunctionSpaces.spatialMeasure B) := by
        rw [← integral_neg]
      _ = ∫ x, (-a x + (bb x - c x)) ∂PParabolic.FunctionSpaces.spatialMeasure B :=
        (integral_add hIa.neg (hIb.sub hIc)).symm
  have hpoint : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure B,
      -a x + (bb x - c x) =
        -(eta t.val * chi x) * inner ℝ (Hraw (x,t))
          (eta t.val • (chi x • Graw (x,t) +
            zraw (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
        + ((deriv eta t.val * chi x * zraw (x,t) -
            inner ℝ (Hraw (x,t)) (eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) *
          (eta t.val * chi x * zraw (x,t))) := by
    filter_upwards [hval, ht.2, hHt, hzt] with x hv hg hH hz
    dsimp [a, bb, c]
    rw [hH, hg, hz, hv]
    simp only [inner_smul_right, inner_add_right]
    ring
  have hM2 : f t (v t) =
      -(∫ x, a x ∂PParabolic.FunctionSpaces.spatialMeasure B) +
        ∫ x, (bb x - c x) ∂PParabolic.FunctionSpaces.spatialMeasure B := by
    simpa only [a, bb, c] using hfFormula t (v t)
  calc
    f t (v t) = -(∫ x, a x ∂PParabolic.FunctionSpaces.spatialMeasure B) +
        ∫ x, (bb x - c x) ∂PParabolic.FunctionSpaces.spatialMeasure B := hM2
    _ = ∫ x, (-a x + (bb x - c x)) ∂PParabolic.FunctionSpaces.spatialMeasure B := hsum
    _ = _ := integral_congr_ae hpoint

/-- Integrating the pairing expansion and moving the two spatial cutoff
terms gives the stated integral identity. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_integral_algebra {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A B C : α → ℝ) (hA : Integrable A μ) (hB : Integrable B μ)
    (hC : Integrable C μ)
    (hzero : (∫ x, -A x + B x - C x - C x ∂μ) = 0) :
    (∫ x, A x ∂μ) = (∫ x, B x ∂μ) - 2 * (∫ x, C x ∂μ) := by
  have hrewrite : (fun x => -A x + B x - C x - C x) =
      (fun x => -A x + (B x - C x - C x)) := by
    funext x
    ring
  rw [hrewrite] at hzero
  have hsumBC : Integrable (fun x => B x - C x - C x) μ :=
    (hB.sub hC).sub hC
  have htotal : (∫ x, -A x + (B x - C x - C x) ∂μ) =
      (∫ x, -A x ∂μ) + (∫ x, (B x - C x - C x) ∂μ) :=
    integral_add hA.neg hsumBC
  have hzero' : (∫ x, -A x ∂μ) +
      (∫ x, (B x - C x - C x) ∂μ) = 0 := by
    calc
      _ = ∫ x, -A x + (B x - C x - C x) ∂μ := htotal.symm
      _ = 0 := hzero
  have hneg : (∫ x, -A x ∂μ) = -(∫ x, A x ∂μ) := by
    rw [integral_neg]
  have hBC : (∫ x, (B x - C x - C x) ∂μ) =
      (∫ x, B x ∂μ) - (∫ x, C x ∂μ) - (∫ x, C x ∂μ) := by
    calc
      _ = (∫ x, (B x - C x) ∂μ) - (∫ x, C x ∂μ) :=
        integral_sub (hB.sub hC) hC
      _ = _ := by rw [integral_sub hB hC]
  rw [hneg, hBC] at hzero'
  linarith

/-- The source difference equation tested with the fixed separable cutoff
`zeta x t = chi x * eta t`; all three integrals are over the enclosing
space-time box and retain the original source values and gradients. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_difference_test {n : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    {b T : ℝ} (hbt : b < T)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder B b T)))
    (hsubset : closure (PParabolic.spaceTimeCylinder B b T) ⊆ U)
    (u₁ u₂ : PParabolic.Space n × ℝ → ℝ)
    (hu₁ : PParabolic.IsWeakSolution p U u₁) (hu₂ : PParabolic.IsWeakSolution p U u₂)
    (M : ℝ) (hM : 0 ≤ M)
    (hbounded : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T,
      ‖u₁ y‖ ≤ M ∧ ‖u₂ y‖ ≤ M)
    {K : Set (PParabolic.Space n)} {J : Set ℝ}
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hchiCompact : HasCompactSupport chi) (hchiSupport : tsupport chi ⊆ B)
    (_hchiNonneg : ∀ x, 0 ≤ chi x)
    (hchiBound : ∀ x, ‖chi x‖ ≤ 1)
    (_hchiOne : ∀ x ∈ K, chi x = 1)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hetaCompact : HasCompactSupport eta) (hetaSupport : tsupport eta ⊆ Ioo b T)
    (_hetaNonneg : ∀ t, 0 ≤ eta t)
    (hetaBound : ∀ t, ‖eta t‖ ≤ 1)
    (_hetaOne : ∀ t ∈ J, eta t = 1) :
    ∃ G₁ G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₁ G₁ ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₂ G₂ ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (fun y => -(u₁ y-u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
          inner ℝ (PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))
          (volume.restrict U) ∧
        (∫ y in U, -(u₁ y-u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
          inner ℝ (PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) = 0) ∧
      (∫ t, ∫ x,
        eta t.val ^ 2 * chi x ^ 2 *
          inner ℝ (PParabolic.Equation.pFlux p (G₁ (x,t.val)) - PParabolic.Equation.pFlux p (G₂ (x,t.val)))
            (G₁ (x,t.val) - G₂ (x,t.val))
        ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      (∫ t, ∫ x,
        deriv eta t.val * eta t.val * chi x ^ 2 *
          (u₁ (x,t.val) - u₂ (x,t.val)) ^ 2
        ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
      2 * (∫ t, ∫ x,
        eta t.val ^ 2 * chi x * (u₁ (x,t.val) - u₂ (x,t.val)) *
          inner ℝ (PParabolic.Equation.pFlux p (G₁ (x,t.val)) - PParabolic.Equation.pFlux p (G₂ (x,t.val)))
            (PParabolic.FunctionSpaces.smoothSpatialGradient chi x)
        ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨G₁, G₂, hG₁, hG₂, hweak⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_difference_of_solutions p hU u₁ u₂ hu₁ hu₂
  let HrawReal : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.Equation.pFlux p (G₁ y) - PParabolic.Equation.pFlux p (G₂ y)
  let zrawReal : PParabolic.Space n × ℝ → ℝ := fun y => u₁ y - u₂ y
  let Hraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n := fun y =>
    HrawReal (y.1,y.2.val)
  let zraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    zrawReal (y.1,y.2.val)
  let Graw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n := fun y =>
    G₁ (y.1,y.2.val) - G₂ (y.1,y.2.val)
  let μ := (PParabolic.FunctionSpaces.spatialMeasure B).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure B) :=
    isFiniteMeasure_restrict.mpr hBb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := inferInstance
  let : IsFiniteMeasure μ :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure B).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) := by
    change IsFiniteMeasure ((volume.restrict B).prod (volume.restrict (Ioo b T)))
    infer_instance
  have hE₁ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B b T u₁ G₁ :=
    hG₁.2 B hB b T hbt hcompact hsubset
  have hE₂ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B b T u₂ G₂ :=
    hG₂.2 B hB b T hbt hcompact hsubset
  have hFlux₁ : MemLp (fun y => PParabolic.Equation.pFlux p (G₁ y)) p.dual.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) := PParabolic.Equation.Internal.memLp_pFlux p hE₁.gradient_memLp
  have hFlux₂ : MemLp (fun y => PParabolic.Equation.pFlux p (G₂ y)) p.dual.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) := PParabolic.Equation.Internal.memLp_pFlux p hE₂.gradient_memLp
  have hHraw : MemLp Hraw p.dual.q μ := by
    change MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      HrawReal (y.1,y.2.val)) p.dual.q μ
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).2 (hFlux₁.sub hFlux₂)
  have hGraw : MemLp Graw p.q μ := by
    change MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      (fun y : PParabolic.Space n × ℝ => G₁ y - G₂ y) (y.1,y.2.val)) p.q μ
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).2 (hE₁.gradient_memLp.sub hE₂.gradient_memLp)
  have hZboundCyl : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T,
      ‖zrawReal y‖ ≤ 2 * M := by
    filter_upwards [hbounded] with y hy
    calc
      ‖zrawReal y‖ ≤ ‖u₁ y‖ + ‖u₂ y‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add hy.1 hy.2
      _ = 2 * M := by ring
  have hZrawCyl : MemLp zrawReal p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) := by
    apply MemLp.of_bound
      ((hE₁.value_memLp.sub hE₂.value_memLp).aestronglyMeasurable) (2 * M)
    exact hZboundCyl
  have hZraw : MemLp zraw p.dual.q μ := by
    change MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      zrawReal (y.1,y.2.val)) p.dual.q μ
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).2 hZrawCyl
  have hZbound : ∀ᵐ y ∂μ, ‖zraw y‖ ≤ 2 * M :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff).2 hZboundCyl
  obtain ⟨H, z, hH, hz, hHsec, hzsec⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_spaceTime_profiles p hBb b T Hraw hHraw zraw
      hZraw.aestronglyMeasurable (2 * M) hZbound
  obtain ⟨v, _hG₁', _hG₂', hv, _hvL2, hpathRaw⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_original_difference_path p hB hBb b T hbt hcompact hsubset
      u₁ u₂ G₁ G₂ hG₁ hG₂ M hM hbounded chi (hchi.of_le (by norm_num))
      hchiCompact hchiSupport hchiBound eta (heta.of_le (by norm_num))
      hetaCompact hetaBound
  obtain ⟨f, hf, hfFormula⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_m2_dual_derivative p hB chi hchi
    hchiCompact eta heta hetaCompact H hH z hz
  have hTensor := Wiener.Resolutivity.Dirichlet.dd51_tensor_identity_from_raw p hBb hsubset u₁ u₂ G₁ G₂
    hweak Hraw zraw
    (by intro y; rfl) (by intro y; rfl) hHraw hZraw H z hHsec hzsec
  have hpathProfile : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => eta t.val * chi x * z t x := by
    filter_upwards [hpathRaw, hzsec] with t hform hzt
    filter_upwards [hform.1, hzt] with x hvx hzx
    calc
      (v t).val.snd x = eta t.val * chi x * zraw (x,t) := hvx
      _ = eta t.val * chi x * z t x := by rw [hzx]
  have hA3weak := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_m3_sourceA3_weak p hB chi hchi hchiCompact
    hchiSupport eta heta hetaSupport H hH z hz hTensor v hpathProfile f hf hfFormula
  have hEnergyZero := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_energy_zero p hB hbt chi eta hetaCompact hetaSupport
    z v hpathProfile hv f hf hA3weak
  have hPair := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_pairing_expand p hB chi hchi hchiCompact eta heta
    hetaCompact H z Hraw zraw Graw hHsec hzsec v hpathRaw f hfFormula
  have hIterPair :
      (∫ t, f t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t, ∫ x,
        -(eta t.val * chi x) * inner ℝ (Hraw (x,t))
          (eta t.val • (chi x • Graw (x,t) +
            zraw (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
        + ((deriv eta t.val * chi x * zraw (x,t) -
            inner ℝ (Hraw (x,t)) (eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) *
          (eta t.val * chi x * zraw (x,t)))
        ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
    integral_congr_ae hPair
  let aCoeff : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    eta y.2.val ^ 2 * chi y.1 ^ 2
  let A : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    aCoeff y * inner ℝ (Hraw y) (Graw y)
  let Bfun : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    deriv eta y.2.val * eta y.2.val * chi y.1 ^ 2 * zraw y * zraw y
  let gradChi : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n := fun y =>
    PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1
  let cCoeff : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    eta y.2.val ^ 2 * chi y.1 * zraw y
  let Cfun : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    cCoeff y * inner ℝ (Hraw y) (gradChi y)
  let timeVal : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => y.2.val
  let spaceVal : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Space n := fun y => y.1
  have htimeCont : Continuous timeVal := continuous_subtype_val.comp continuous_snd
  have hspaceCont : Continuous spaceVal := continuous_fst
  have hEtaCont : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => eta y.2.val) :=
    heta.continuous.comp htimeCont
  have hChiCont : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => chi y.1) :=
    hchi.continuous.comp hspaceCont
  have hACoeffCont : Continuous aCoeff := by
    dsimp [aCoeff]
    exact hEtaCont.pow 2 |>.mul (hChiCont.pow 2)
  have hACoeffBound : ∀ y, ‖aCoeff y‖ ≤ 1 := by
    intro y
    have he := hetaBound y.2.val
    have hc := hchiBound y.1
    have he2 : ‖eta y.2.val‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (eta y.2.val)]
    have hc2 : ‖chi y.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (chi y.1)]
    change |eta y.2.val ^ 2 * chi y.1 ^ 2| ≤ 1
    calc
      |eta y.2.val ^ 2 * chi y.1 ^ 2| =
          |eta y.2.val| ^ 2 * |chi y.1| ^ 2 := by
            rw [abs_mul, abs_pow, abs_pow]
      _ ≤ 1 := by
        change |eta y.2.val| ≤ 1 at he
        change |chi y.1| ≤ 1 at hc
        have heSq : |eta y.2.val| ^ 2 ≤ 1 := by
          simpa [Real.norm_eq_abs] using he2
        have hcSq : |chi y.1| ^ 2 ≤ 1 := by
          simpa [Real.norm_eq_abs] using hc2
        calc
          |eta y.2.val| ^ 2 * |chi y.1| ^ 2 ≤ 1 * 1 :=
            mul_le_mul heSq hcSq (sq_nonneg _) (by norm_num)
          _ = 1 := by norm_num
  have hACoeff : MemLp aCoeff ∞ μ :=
    MemLp.of_bound hACoeffCont.aestronglyMeasurable 1
      (ae_of_all _ hACoeffBound)
  let : ENNReal.HolderTriple ∞ p.q p.q :=
    (ENNReal.holderTriple_iff ∞ p.q p.q).2 (by simp)
  have hAWeightedG : MemLp (fun y => aCoeff y • Graw y) p.q μ :=
    hGraw.smul (p := ∞) (q := p.q) (r := p.q) hACoeff
  have hAInner : Integrable (fun y => inner ℝ (Hraw y)
      (aCoeff y • Graw y)) μ := PParabolic.Analysis.Internal.integrable_dual_inner p hHraw hAWeightedG
  have hAeq (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) :
      A y = inner ℝ (Hraw y) (aCoeff y • Graw y) := by
    dsimp [A]
    rw [inner_smul_right]
  have hA : Integrable A μ :=
    hAInner.congr (ae_of_all _ fun y => (hAeq y).symm)
  have hEtaDerivCont : Continuous (deriv eta) :=
    heta.continuous_deriv (by norm_num)
  have hEtaDerivCompact : HasCompactSupport (deriv eta) := hetaCompact.deriv
  let Ceta := (hEtaDerivCont.norm.bddAbove_range_of_hasCompactSupport
    hEtaDerivCompact.norm).choose
  have hCetaUpper : Ceta ∈ upperBounds (range fun t => ‖deriv eta t‖) :=
    (hEtaDerivCont.norm.bddAbove_range_of_hasCompactSupport
      hEtaDerivCompact.norm).choose_spec
  have hCeta0 : 0 ≤ Ceta := le_trans (norm_nonneg (deriv eta 0))
    (hCetaUpper (Set.mem_range_self 0))
  have hCetaBound (t : ℝ) : ‖deriv eta t‖ ≤ Ceta :=
    hCetaUpper (Set.mem_range_self t)
  have hBCoeffCont : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      deriv eta y.2.val * eta y.2.val * chi y.1 ^ 2) := by
    exact (hEtaDerivCont.comp htimeCont).mul hEtaCont |>.mul (hChiCont.pow 2)
  have hBCoeffBound : ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
      ‖deriv eta y.2.val * eta y.2.val * chi y.1 ^ 2‖ ≤ Ceta := by
    intro y
    calc
      ‖deriv eta y.2.val * eta y.2.val * chi y.1 ^ 2‖ =
          ‖deriv eta y.2.val‖ * ‖eta y.2.val‖ * ‖chi y.1‖ ^ 2 := by
            simp only [norm_mul, norm_pow]
      _ ≤ Ceta := by
        have he := hetaBound y.2.val
        have hc := hchiBound y.1
        have hc2 : ‖chi y.1‖ ^ 2 ≤ 1 := by
          nlinarith [norm_nonneg (chi y.1)]
        have hde : ‖deriv eta y.2.val‖ * ‖eta y.2.val‖ ≤ Ceta := by
          calc
            _ ≤ Ceta * 1 :=
              mul_le_mul (hCetaBound y.2.val) he (norm_nonneg _) hCeta0
            _ = Ceta := by ring
        calc
          ‖deriv eta y.2.val‖ * ‖eta y.2.val‖ * ‖chi y.1‖ ^ 2 ≤
              Ceta * 1 :=
            mul_le_mul hde hc2 (sq_nonneg _) hCeta0
          _ = Ceta := by ring
  have hZ2Meas : AEStronglyMeasurable (fun y => zraw y * zraw y) μ :=
    hZraw.aestronglyMeasurable.mul hZraw.aestronglyMeasurable
  have hBMeas : AEStronglyMeasurable Bfun μ :=
    (hBCoeffCont.aestronglyMeasurable.mul hZ2Meas).congr
      (ae_of_all _ (fun y => by simp [Bfun, mul_assoc]))
  have hBBound : ∀ᵐ y ∂μ,
      ‖Bfun y‖ ≤ Ceta * (2 * M) ^ 2 := by
    filter_upwards [hZbound] with y hy
    calc
      ‖Bfun y‖ =
          ‖deriv eta y.2.val * eta y.2.val * chi y.1 ^ 2‖ *
            ‖zraw y‖ * ‖zraw y‖ := by simp [Bfun, norm_mul]
      _ ≤ Ceta * (2 * M) * (2 * M) := by
        have hz0 : 0 ≤ ‖zraw y‖ := norm_nonneg _
        have hcoeff := hBCoeffBound y
        have hfirst :
            ‖deriv eta y.2.val * eta y.2.val * chi y.1 ^ 2‖ * ‖zraw y‖ ≤
              Ceta * ‖zraw y‖ :=
          mul_le_mul hcoeff le_rfl hz0 hCeta0
        calc
          _ ≤ Ceta * ‖zraw y‖ * ‖zraw y‖ :=
            mul_le_mul hfirst le_rfl hz0 (mul_nonneg hCeta0 hz0)
          _ ≤ Ceta * (2 * M) * (2 * M) := by
            have hM' : 0 ≤ 2 * M := by positivity
            calc
              Ceta * ‖zraw y‖ * ‖zraw y‖ ≤
                  Ceta * (2 * M) * ‖zraw y‖ :=
                mul_le_mul (mul_le_mul le_rfl hy hz0 hCeta0) le_rfl hz0
                  (mul_nonneg hCeta0 hM')
              _ ≤ Ceta * (2 * M) * (2 * M) :=
                mul_le_mul le_rfl hy hz0 (mul_nonneg hCeta0 hM')
      _ = Ceta * (2 * M) ^ 2 := by ring
  have hBMem : MemLp Bfun 1 μ :=
    MemLp.of_bound hBMeas (Ceta * (2 * M) ^ 2) hBBound
  have hBint : Integrable Bfun μ := hBMem.integrable le_rfl
  have hgradCont : Continuous (PParabolic.FunctionSpaces.smoothSpatialGradient chi) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hchi.of_le (by norm_num))
  have hgradCompact : HasCompactSupport (PParabolic.FunctionSpaces.smoothSpatialGradient chi) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hchiCompact
  let Cgrad := (hgradCont.norm.bddAbove_range_of_hasCompactSupport
    hgradCompact.norm).choose
  have hCgradUpper : Cgrad ∈ upperBounds (range fun x => ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖) :=
    (hgradCont.norm.bddAbove_range_of_hasCompactSupport hgradCompact.norm).choose_spec
  have hCgrad0 : 0 ≤ Cgrad := le_trans
    (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient chi 0))
    (hCgradUpper (Set.mem_range_self 0))
  have hCgradBound (x : PParabolic.Space n) : ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖ ≤ Cgrad :=
    hCgradUpper (Set.mem_range_self x)
  have hCCoeffCont : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      eta y.2.val ^ 2 * chi y.1) := by
    exact hEtaCont.pow 2 |>.mul hChiCont
  have hCCoeffBound : ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
      ‖eta y.2.val ^ 2 * chi y.1‖ ≤ 1 := by
    intro y
    change |eta y.2.val ^ 2 * chi y.1| ≤ 1
    calc
      |eta y.2.val ^ 2 * chi y.1| =
          |eta y.2.val| ^ 2 * |chi y.1| := by
            rw [abs_mul, abs_pow]
      _ ≤ 1 * 1 := by
        have he : |eta y.2.val| ^ 2 ≤ 1 := by
          simpa [Real.norm_eq_abs] using
            (show ‖eta y.2.val‖ ^ 2 ≤ 1 by
              nlinarith [hetaBound y.2.val, norm_nonneg (eta y.2.val)])
        have hc : |chi y.1| ≤ 1 := by
          simpa [Real.norm_eq_abs] using hchiBound y.1
        exact mul_le_mul he hc (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hCCoeffMeas : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      eta y.2.val ^ 2 * chi y.1 * zraw y) μ := by
    exact (hCCoeffCont.aestronglyMeasurable.mul hZraw.aestronglyMeasurable)
  have hGradChiMeas : AEStronglyMeasurable gradChi μ :=
    hgradCont.comp_aestronglyMeasurable (continuous_fst.aestronglyMeasurable)
  have hCGradMeas : AEStronglyMeasurable (fun y => cCoeff y • gradChi y) μ := by
    exact hCCoeffMeas.smul hGradChiMeas
  have hCGradMem : MemLp (fun y => cCoeff y • gradChi y) p.q μ :=
    MemLp.of_bound hCGradMeas ((2 * M) * Cgrad) (by
      filter_upwards [hZbound] with y hy
      have hgrad := hCgradBound y.1
      dsimp [cCoeff, gradChi]
      rw [norm_smul]
      calc
        ‖eta y.2.val ^ 2 * chi y.1 * zraw y‖ *
            ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1‖ ≤ (2 * M) * Cgrad := by
          have hcoeff : ‖eta y.2.val ^ 2 * chi y.1 * zraw y‖ ≤ 2 * M := by
            rw [norm_mul]
            calc
              ‖eta y.2.val ^ 2 * chi y.1‖ * ‖zraw y‖ ≤ 1 * (2 * M) := by
                exact mul_le_mul (hCCoeffBound y) hy (norm_nonneg _) (by positivity)
              _ = 2 * M := by ring
          exact mul_le_mul hcoeff hgrad (norm_nonneg _) (by positivity))
  have hCInner : Integrable (fun y => inner ℝ (Hraw y)
      (cCoeff y • gradChi y)) μ := PParabolic.Analysis.Internal.integrable_dual_inner p hHraw hCGradMem
  have hCeq (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) :
      Cfun y = inner ℝ (Hraw y) (cCoeff y • gradChi y) := by
    dsimp [Cfun]
    rw [inner_smul_right]
  have hCint : Integrable Cfun μ :=
    hCInner.congr (ae_of_all _ fun y => (hCeq y).symm)
  have hTargetEq (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) :
      (-(eta y.2.val * chi y.1) * inner ℝ (Hraw y)
          (eta y.2.val • (chi y.1 • Graw y +
            zraw y • PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1))
        + ((deriv eta y.2.val * chi y.1 * zraw y -
            inner ℝ (Hraw y) (eta y.2.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1)) *
          (eta y.2.val * chi y.1 * zraw y))) =
      -A y + Bfun y - Cfun y - Cfun y := by
    dsimp [A, aCoeff, Bfun, Cfun, cCoeff]
    simp only [inner_smul_right, inner_add_right]
    ring
  let target : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Space n → ℝ := fun t x =>
    -(eta t.val * chi x) * inner ℝ (Hraw (x,t))
        (eta t.val • (chi x • Graw (x,t) +
          zraw (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
      + ((deriv eta t.val * chi x * zraw (x,t) -
          inner ℝ (Hraw (x,t)) (eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) *
        (eta t.val * chi x * zraw (x,t)))
  have hTargetIterZero :
      (∫ t, ∫ x, target t x ∂PParabolic.FunctionSpaces.spatialMeasure B
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0 := by
    rw [← hIterPair]
    exact hEnergyZero
  have hSumInt : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      -A y + Bfun y - Cfun y - Cfun y) μ :=
    ((hA.neg.add hBint).sub hCint).sub hCint
  have hTargetFun :
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => target y.2 y.1) =ᵐ[μ]
        (fun y => -A y + Bfun y - Cfun y - Cfun y) := by
    filter_upwards [] with y
    exact hTargetEq y
  have hTargetIntegrable : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      target y.2 y.1) μ := hSumInt.congr hTargetFun.symm
  have hTargetProd := integral_prod_symm
    (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => target y.2 y.1) hTargetIntegrable
  have hZeroProduct :
      (∫ y, target y.2 y.1 ∂μ) = 0 := by
    calc
      _ = ∫ t, ∫ x, target t x ∂PParabolic.FunctionSpaces.spatialMeasure B
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := hTargetProd
      _ = 0 := hTargetIterZero
  have hZeroSum :
      (∫ y, -A y + Bfun y - Cfun y - Cfun y ∂μ) = 0 := by
    calc
      _ = ∫ y, target y.2 y.1 ∂μ := integral_congr_ae hTargetFun.symm
      _ = 0 := hZeroProduct
  have hAlgebra := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_integral_algebra μ A Bfun Cfun hA hBint hCint hZeroSum
  have hAProd := integral_prod_symm A hA
  have hBProd := integral_prod_symm Bfun hBint
  have hCProd := integral_prod_symm Cfun hCint
  have hresult : (∫ t, ∫ x, A (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure B
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      (∫ t, ∫ x, Bfun (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure B
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
      2 * (∫ t, ∫ x, Cfun (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure B
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    calc
      _ = ∫ y, A y ∂μ := hAProd.symm
      _ = (∫ y, Bfun y ∂μ) - 2 * (∫ y, Cfun y ∂μ) := hAlgebra
      _ = _ := by rw [hBProd, hCProd]
  refine ⟨G₁, G₂, hG₁, hG₂, hweak, ?_⟩
  convert hresult using 1
  simp only [Bfun, Cfun, cCoeff, gradChi, Hraw, HrawReal,
    zraw, zrawReal, pow_two, mul_assoc]
end Wiener.Resolutivity.Dirichlet

