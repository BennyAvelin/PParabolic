/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.PositivePartEnergy
public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.CanonicalDual
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.TimeDependent.TimeDifferenceQuotients
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach
public import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeChain
public import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
public import PParabolic.Obstacle.Shifted.MovingTruncationSpatial
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.FunctionSpaces.GelfandTriple.Source.PositivePartEnergyChainRule
import PParabolic.Obstacle.Shifted.SourceGraphLattice
import PParabolic.FunctionSpaces.TimeDependent.TimeBoundaryIdentity
import PParabolic.FunctionSpaces.TimeDependent.BochnerPrimitive
import PParabolic.Equation.Evolution.PositiveDifferenceTestDensity
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import PParabolic.Obstacle.Shifted.MovingTruncationScalarIncrements
import PParabolic.Obstacle.Shifted.MovingBoundaryPrimitive
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Equation.Evolution.Equation
import PParabolic.Existence.Rothe.Variational.AffineDerivativeCompactness
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! The source moving-boundary positive-part energy chain. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology ContDiff
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106gGraphNormedSpace2 {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106gCLMNormedSpace2 (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := E) (F := F) (𝕜' := ℝ)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106gCLMModule2 (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Module ℝ (E →L[ℝ] F) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106gCLMNormedSpace2 E F |>.toModule

private def rn106_hpath_boundary_shift {n : ℕ} {D : Set (PParabolic.Space n)} {T : ℝ}
    (C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ)) (one : PParabolic.FunctionSpaces.ValueLp D)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T) : PParabolic.FunctionSpaces.Evolution.HPath D 0 T := by
  have hCOne : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T => C t • one) :=
    (ContinuousLinearMap.toSpanSingleton ℝ one).continuous.comp C.continuous
  have hcont : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T => -C t • one - U t) := by
    convert hCOne.neg.sub U.continuous using 1
    funext t
    simp [neg_smul]
  exact ⟨fun t => -C t • one - U t, hcont⟩

private theorem rn106_hpath_boundary_shift_apply {n : ℕ} {D : Set (PParabolic.Space n)} {T : ℝ}
    (C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ)) (one : PParabolic.FunctionSpaces.ValueLp D)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) :
    rn106_hpath_boundary_shift C one U t = -C t • one - U t := by
  rfl

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_explicit_energy_ac
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {D : Set (PParabolic.Space n)} {T : ℝ} (hT : 0 < T)
    (p : PParabolic.Exponent) (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    {f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ V}
    {w : PParabolic.FunctionSpaces.Evolution.Time 0 T → V}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hEnergyTest : ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t (w t) * φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    ∃ E : ℝ → ℝ, AbsolutelyContinuousOnInterval E 0 T ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T,
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0 = E t.val) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
        E t.val - E s.val =
          ∫ τ, f τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      Integrable (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 T => f τ (w τ))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  let energyPath : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ) :=
    ⟨fun t => PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0,
      PParabolic.FunctionSpaces.Internal.Evolution.continuous_positivePartEnergy_path U 0⟩
  let energy : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ :=
    fun t => PParabolic.Analysis.Internal.Analysis.positivePartEnergy
      (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0
  let pairing : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ := fun t => f t (w t)
  have henergy : Integrable energy (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    obtain ⟨C, hC⟩ := (isCompact_range energyPath.continuous).isBounded.exists_norm_le
    exact (integrable_const C).mono'
      (energyPath.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed 0 T)).aestronglyMeasurable
      (Eventually.of_forall fun t => hC _ (mem_range_self (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
  have hpair : Integrable pairing (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hf hw
  have hweak : ∀ (L : StrongDual ℝ ℝ) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        L (energy t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          L (pairing t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    intro L φ hφ hc hs
    have hL (x : ℝ) : L x = L 1 * x := by
      simpa only [smul_eq_mul, mul_one, mul_comm] using L.map_smul x 1
    have hleft : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => L (energy t) * deriv φ t.val) =
        fun t => L 1 * (energy t * deriv φ t.val) := by
      funext t
      rw [hL]
      ring
    have hright : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => L (pairing t) * φ t.val) =
        fun t => L 1 * (pairing t * φ t.val) := by
      funext t
      rw [hL]
      ring
    rw [hleft, hright, integral_const_mul, integral_const_mul]
    have htest := hEnergyTest φ hφ hc hs
    change (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
      energy t * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = _ at htest
    rw [htest, mul_neg]
  obtain ⟨E, hEac, hEae, hEderiv, hEincrements⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_absolutelyContinuous_representative
      (hbt := hT) (u := energy) (d := pairing) henergy hpair hweak
  have hEcont : ContinuousOn E (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using hEac.continuousOn
  let Epath : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ) :=
    ⟨fun t => E t.val, hEcont.domRestrict⟩
  have hclosed : energyPath = Epath := by
    apply PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hT energyPath Epath
    filter_upwards [hEae] with t ht
    change energy t = E t.val at ht
    exact ht
  refine ⟨E, hEac, ?_, hEincrements, hpair⟩
  intro t
  have ht := congrArg (fun F : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ) => F t) hclosed
  change energyPath t = Epath t at ht
  change PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0 = E t.val
  exact ht

/-- Assuming the weak equations `hweakW` and `hweakC`, the integrability bounds
`hc` and `hdc`, the representative equality `hCAE`, and nonnegativity
`hCnonneg`, this constructs continuous path and energy representatives and
proves the moving-truncation increment and endpoint identities with an
`L^{p'}` flux. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_sourceMovingTruncationEnergy_core
    {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {T : ℝ} (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hweakW : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t, G.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure T) =
        -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure T))
    {c : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ} {dc : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ}
    (hc : MemLp c p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hdc : MemLp dc p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hweakC : ∀ (v : ℝ) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        ((dc t) • (ContinuousLinearMap.id ℝ ℝ)) v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          inner ℝ (c t) v * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    {C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ)}
    (hCAE : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => c t) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hCnonneg : ∀ t, 0 ≤ C t) :
    ∃ one : PParabolic.FunctionSpaces.ValueLp D,
      ((one : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => (1 : ℝ))) ∧
    ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T,
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
    ∃ y : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T → PParabolic.FunctionSpaces.ValueLp D,
      y = (fun t => -C t • one - U t) ∧
    ∃ z : ℝ → PParabolic.MixedGraph p hD,
      z = PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u ∧
      (∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z t.val) =
          Lp.posPart (y (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
      Continuous y ∧ Continuous (fun t => Lp.posPart (y t)) ∧
      (∀ a b : PParabolic.FunctionSpaces.ValueLp D,
        inner ℝ (Lp.posPart a) (b-a) ≤
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy b 0 -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy a 0 ∧
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy b 0 -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy a 0 ≤
            inner ℝ (Lp.posPart b) (b-a)) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD)
            (-C t • one - U t) -
          PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD)
            (-C s • one - U s) =
            ∫ τ, -G.1 τ.val - dc τ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one
              ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∃ flux : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD),
        flux = (fun t => -G.1 t.val - dc t • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one) ∧
        MemLp flux p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) ∧
      (∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo 0 T →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (-C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • one -
              U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 *
            deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          ((-G.1 t.val - dc t • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one)
            (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u t.val)) *
            φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
 := by
  have hFinite : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := by
    constructor
    simpa [PParabolic.FunctionSpaces.spatialMeasure] using hDb.measure_lt_top (μ := volume)
  let one : PParabolic.FunctionSpaces.ValueLp D :=
    @Lp.const (PParabolic.Space n) ℝ _ 2 (PParabolic.FunctionSpaces.spatialMeasure D) inferInstance hFinite 1
  have hOneAe : (one : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => (1 : ℝ) := by
    have hmem : MemLp (fun _ : PParabolic.Space n => (1 : ℝ)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
      exact @memLp_const (PParabolic.Space n) ℝ _ 2 (PParabolic.FunctionSpaces.spatialMeasure D) inferInstance 1 hFinite
    change (hmem.toLp (fun _ => 1) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 1
    exact hmem.coeFn_toLp
  let j : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
  let hA3TimeData := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_sourceA3_time_data hD u G hweakW
  have huTime := hA3TimeData.1
  have hGTime := hA3TimeData.2.1
  have hweakWTime := hA3TimeData.2.2
  let uTime : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD :=
    fun t => (u : ℝ → PParabolic.MixedGraph p hD) t.val
  let GTime : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => (G : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) t.val
  let hA3 := @PParabolic.FunctionSpaces.Internal.Resolutivity.Obstacle.sourceA3_parent (PParabolic.MixedGraph p hD) (PParabolic.FunctionSpaces.ValueLp D)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD)
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD) (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD)
    inferInstance inferInstance inferInstance 0 T p j hT uTime GTime huTime hGTime hweakWTime
  let hA3Exists := hA3.exists
  let U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T := Classical.choose hA3Exists
  have hUfacts := Classical.choose_spec hA3Exists
  have hUae := hUfacts.1
  have hUincDual := hUfacts.2.1
  let y : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T → PParabolic.FunctionSpaces.ValueLp D := fun t => -C t • one - U t
  have hAdjointMap (v : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD v =
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j v := by
    apply ContinuousLinearMap.ext
    intro w
    rfl
  have hScalarInc := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_scalar_A3_increment hT hc hdc hweakC hCAE
  have hBridge := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_sourceProfile_bridge hn hD hDb hT u U one C
    hCnonneg hOneAe hUae
  have hZTime := hBridge.2.1
  have hshared := hBridge.2.2
  let z : ℝ → PParabolic.MixedGraph p hD :=
    PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u
  let k : StrongDual ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one
  let f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => -G.1 t.val - dc t • k
  have hmul : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => dc t • k) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := PParabolic.Equation.Internal.Evolution.memLp_const_smul_source dc hdc k
  have hFluxMemLpDirect : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    let : TopologicalSpace (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
    let : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by infer_instance
    exact hGTime.neg.add hmul.neg
  have hdcIntegrable : Integrable dc (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
    hdc.integrable p.dual.q_one_lt.le
  have hGIntegrable : Integrable (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 T => G.1 τ.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := hGTime.integrable p.dual.q_one_lt.le
  have hBoundaryPrimitiveDual : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j ((Wiener.Resolutivity.Obstacle.rn106_hpath_boundary_shift C one U) t) -
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j ((Wiener.Resolutivity.Obstacle.rn106_hpath_boundary_shift C one U) s) =
          ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    intro s t hst
    have hsliceG : Integrable (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 T => G.1 τ.val)
        (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :=
      hGIntegrable.mono_measure Measure.restrict_le_self
    have hsliceC : Integrable dc (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :=
      hdcIntegrable.mono_measure Measure.restrict_le_self
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_boundary_shift_increment j C one U
      (Wiener.Resolutivity.Obstacle.rn106_hpath_boundary_shift C one U)
      (fun r => Wiener.Resolutivity.Obstacle.rn106_hpath_boundary_shift_apply C one U r) k (hAdjointMap one)
      hUincDual hScalarInc s t hst hsliceG hsliceC
  have hEnergyTest : ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (-C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • one -
            U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 *
            deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          ((-G.1 t.val - dc t • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one)
            (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u t.val)) *
            φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    intro φ hφ hcφ hs
    exact @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_positive_part_energy_test_identity n
      (PParabolic.MixedGraph p hD) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD)
      (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD) (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD)
      p D T hT j (Wiener.Resolutivity.Obstacle.rn106_hpath_boundary_shift C one U)
      f (fun t => z t.val) hFluxMemLpDirect hZTime hBoundaryPrimitiveDual hshared
      φ hφ hcφ hs
  refine ⟨one, hOneAe, U, hUae, y, rfl, z, rfl,
    ?_,
    C.continuous.neg.smul continuous_const |>.sub U.continuous,
    (MeasureTheory.Lp.continuous_posPart (p := (2 : ℝ≥0∞))
      (μ := PParabolic.FunctionSpaces.spatialMeasure D)).comp
      (C.continuous.neg.smul continuous_const |>.sub U.continuous),
    ?_, ?_, ⟨f, ?_, hFluxMemLpDirect⟩, ?_⟩
  · exact hshared
  · intro a b
    have hconvex := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_supporting_bounds
      (ContinuousLinearMap.id ℝ (PParabolic.FunctionSpaces.ValueLp D)) b a (Lp.posPart b) (Lp.posPart a) rfl rfl
    have hlow : inner ℝ (b-a) (Lp.posPart a) ≤
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy b 0 -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy a 0 := by
      simpa only [PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply,
        ContinuousLinearMap.id_apply] using hconvex.1
    have hupp : PParabolic.Analysis.Internal.Analysis.positivePartEnergy b 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy a 0 ≤
        inner ℝ (b-a) (Lp.posPart b) := by
      simpa only [PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply,
        ContinuousLinearMap.id_apply] using hconvex.2
    exact ⟨by simpa only [real_inner_comm] using hlow,
      by simpa only [real_inner_comm] using hupp⟩
  · exact hBoundaryPrimitiveDual
  · rfl
  · exact hEnergyTest

end Wiener.Resolutivity.Obstacle
