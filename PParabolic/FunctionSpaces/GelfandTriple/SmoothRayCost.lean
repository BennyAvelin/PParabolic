/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletBanach

import PParabolic.Capacity.Capacity.SmoothTestDuality
import PParabolic.FunctionSpaces.ParabolicSobolev.FiniteSmoothSourceAction
import PParabolic.FunctionSpaces.ParabolicSobolev.SmoothDirichletSlices
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.Equation.Weak.Testing.TestTimeDerivative
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.Equation.Weak.WeakTruncation
import PParabolic.Regularity.Power.JointCutoff
import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import PParabolic.Analysis.TestFunctions.BoundedSupremum
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Ray estimates for smooth continuation data and their dual cost. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace PParabolic.FunctionSpaces.Evolution

private theorem norm_window {E : Type*} [NormedAddCommGroup E]
    (b T : ℝ) (r : ℝ≥0∞) (f : ℝ → E)
    (hs : Function.support f ⊆ Set.Iio T) :
    eLpNorm f r ((volume.restrict (Set.Ioi b))) =
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val)
        r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  calc
    eLpNorm f r ((volume.restrict (Set.Ioi b))) =
        eLpNorm f r (((volume.restrict (Set.Ioi b))).restrict
          (Set.Iio T)) := (eLpNorm_restrict_eq_of_support_subset hs).symm
    _ = eLpNorm f r (volume.restrict (Set.Ioo b T)) := by
      rw [Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
    _ = eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val)
        r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
      rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_timeMeasure b T]
      exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).eLpNorm_map_measure

private theorem eLpNorm_interval_le_ray {E : Type*} [NormedAddCommGroup E]
    (b T : ℝ) (r : ℝ≥0∞) (f : ℝ → E) :
    eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val)
        r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      eLpNorm f r ((volume.restrict (Set.Ioi b))) := by
  let fT : ℝ → E := fun t => if t < T then f t else 0
  have hfTsupport : Function.support fT ⊆ Set.Iio T := by
    intro t ht
    by_contra htT
    have htge : T ≤ t := le_of_not_gt htT
    have hzero : fT t = 0 := by simp [fT, not_lt.mpr htge]
    exact (Function.mem_support.mp ht) hzero
  calc
    eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val)
        r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => fT t.val)
        r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
          exact eLpNorm_congr_ae (Filter.Eventually.of_forall fun t => by
            simp [fT, t.property.2])
    _ = eLpNorm fT r (volume.restrict (Set.Ioi b)) :=
      (norm_window b T r fT hfTsupport).symm
    _ ≤ eLpNorm f r ((volume.restrict (Set.Ioi b))) := by
      apply eLpNorm_mono
      intro t
      dsimp [fT]
      by_cases ht : t < T <;> simp [ht]

private theorem spaceTime_lintegral {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T : ℝ)
    (f : PParabolic.Space n × ℝ → ℝ≥0∞) :
    ∫⁻ z in D.carrier ×ˢ Set.Ioo b T, f z ∂(volume.prod volume) =
      ∫⁻ z, f (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T := by
  have hmeasure :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T =
        (volume.prod volume).restrict (D.carrier ×ˢ Set.Ioo b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
  calc
    _ = ∫⁻ z, f z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T := by
      rw [hmeasure]
    _ = ∫⁻ z, f (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T := by
      rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D.carrier b T]
      exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
        (n := n) b T).lintegral_map f

private theorem spaceTime_integral {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T : ℝ)
    (f : PParabolic.Space n × ℝ → ℝ) :
    ∫ z in D.carrier ×ˢ Set.Ioo b T, f z ∂(volume.prod volume) =
      ∫ z, f (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T := by
  have hmeasure :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T =
        (volume.prod volume).restrict (D.carrier ×ˢ Set.Ioo b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
  calc
    _ = ∫ z, f z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T := by
      rw [hmeasure]
    _ = ∫ z, f (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
        D.carrier b T f).symm

private theorem set_integral_eq_of_ray_support {n : ℕ}
    (b T : ℝ) (D : Set (PParabolic.Space n))
    (hD : MeasurableSet D)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : ∀ z, z ∈ D ×ˢ Set.Ioi b → z ∉ D ×ˢ Set.Ioo b T → f z = 0) :
    ∫ z in D ×ˢ Set.Ioi b, f z ∂(volume.prod volume) =
      ∫ z in D ×ˢ Set.Ioo b T, f z ∂(volume.prod volume) := by
  have hR : MeasurableSet (D ×ˢ Set.Ioi b) := hD.prod measurableSet_Ioi
  have hI : MeasurableSet (D ×ˢ Set.Ioo b T) := hD.prod measurableSet_Ioo
  rw [← integral_indicator hR, ← integral_indicator hI]
  congr 1
  funext z
  by_cases hzR : z ∈ D ×ˢ Set.Ioi b
  · by_cases hzI : z ∈ D ×ˢ Set.Ioo b T
    · simp [hzR, hzI]
    · simp [hzR, hzI, hf z hzR hzI]
  · by_cases hzI : z ∈ D ×ˢ Set.Ioo b T
    · exact False.elim (hzR ⟨hzI.1, hzI.2.1⟩)
    · simp [hzR, hzI]

set_option linter.style.haveILetI false in
/-- A smooth compactly supported witness has its exact gradient energy
and smooth-duality action bounds on the whole ray. -/
theorem continuation_dual_cost_le_of_smooth_slices
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (w : PParabolic.Space n × ℝ → ℝ)
    (Z : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)
    (H : ℝ → StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1))
    (hZ : MemLp Z p.q ((volume.restrict (Set.Ioi b))))
    (hH : MemLp H p.dual.q ((volume.restrict (Set.Ioi b))))
    (A : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1) p.q
      (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b)))
    (hw : ContDiff ℝ (∞ : ℕ∞ω) w)
    (hcw : HasCompactSupport w)
    (hsw : tsupport w ⊆ D.carrier ×ˢ (Set.univ : Set ℝ))
    (hZcont : Continuous Z) (hHcont : Continuous H)
    (hZrep : ∀ t : ℝ,
      (Z t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (fun x => w (x,t)))
    (hHrep : ∀ t (v : PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1),
      H t v = ∫ x,
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w (x,t) *
          (v.scalarLp : PParabolic.Space n → ℝ) x
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier)
    (hAnorm : ENNReal.ofReal ‖A‖ =
      ⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ D.carrier ×ˢ Set.Ioi b ∧
        (∫⁻ z in D.carrier ×ˢ Set.Ioi b,
          ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val
          ∂(volume.prod volume)) ≤ 1},
        ENNReal.ofReal |∫ z in D.carrier ×ˢ Set.Ioi b,
          w z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z
          ∂(volume.prod volume)|) :
    Integrable
        (fun z => ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w z‖ ^ p.val)
        ((volume.prod volume).restrict (D.carrier ×ˢ Set.Ioi b)) ∧
      (∫ z in D.carrier ×ˢ Set.Ioi b,
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w z‖ ^ p.val
        ∂(volume.prod volume)) =
          ‖hZ.toLp Z‖ ^ p.val ∧
      ‖A‖ ≤ ‖hH.toLp H‖ := by
  classical
  let X := PParabolic.FunctionSpaces.DirichletSpace hn p
    D.geometry.1 D.geometry.2.2.1
  letI : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  obtain ⟨T₀, hT₀, hT₀support⟩ := PParabolic.Capacity.Internal.Capacity.exists_source_horizon b w hcw
  let T := T₀
  let μray := (volume.prod volume).restrict (D.carrier ×ˢ Set.Ioi b)
  let grad : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w
  let F : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal ‖grad z‖ ^ p.val
  have hGradCont : Continuous grad :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
      (hw.of_le (by norm_num))
  have hGradCompact : HasCompactSupport grad :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcw
  have hGradPowCont : Continuous (fun z => ‖grad z‖ ^ p.val) :=
    (Real.continuous_rpow_const p.pos.le).comp hGradCont.norm
  have hGradPowCompact : HasCompactSupport (fun z => ‖grad z‖ ^ p.val) :=
    hGradCompact.norm.rpow_const p.pos.ne'
  have hGradIntAmbient : Integrable (fun z => ‖grad z‖ ^ p.val) (volume.prod volume) :=
    hGradPowCont.integrable_of_hasCompactSupport hGradPowCompact
  have hGradInt : Integrable (fun z => ‖grad z‖ ^ p.val) μray :=
    hGradIntAmbient.mono_measure Measure.restrict_le_self
  have hFsupport : Function.support F ⊆ D.carrier ×ˢ Set.Iio T := by
    intro z hz
    have hzgrad : z ∈ Function.support grad := by
      apply Function.mem_support.mpr
      intro hzero
      apply hz
      simp [F, hzero, p.pos]
    have hzg := PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_testSpatialGradient_subset
      w (subset_tsupport grad hzgrad)
    have hr := hsw hzg
    have ht := hT₀support hzg
    exact ⟨hr.1, ht.2⟩
  have hRayFint :
      (∫⁻ z in D.carrier ×ˢ Set.Ioi b, F z ∂(volume.prod volume)) =
        ∫⁻ z in D.carrier ×ˢ Set.Ioo b T,
          F z ∂(volume.prod volume) := by
    let R := D.carrier ×ˢ Set.Ioi b
    let I := D.carrier ×ˢ Set.Ioo b T
    let FR : PParabolic.Space n × ℝ → ℝ≥0∞ := R.indicator F
    have hR : MeasurableSet R := D.geometry.1.measurableSet.prod measurableSet_Ioi
    have hI : MeasurableSet I := D.geometry.1.measurableSet.prod measurableSet_Ioo
    have hRI : I ⊆ R := by
      intro z hz
      exact ⟨hz.1, hz.2.1⟩
    have hFRsupport : Function.support FR ⊆ I := by
      intro z hz
      have hzR : z ∈ R := by
        by_contra hzR
        exact (Function.mem_support.mp hz) (by simp [FR, hzR])
      have hzF : F z ≠ 0 := by
        intro hz0
        exact (Function.mem_support.mp hz) (by simp [FR, hzR, hz0])
      have hzF' : z ∈ Function.support F := Function.mem_support.mpr hzF
      have hzFt := hFsupport hzF'
      exact ⟨hzFt.1, hzR.2, hzFt.2⟩
    calc
      _ = ∫⁻ z, FR z ∂(volume.prod volume) := by
        rw [← lintegral_indicator hR]
      _ = ∫⁻ z in I, FR z ∂(volume.prod volume) :=
        (setLIntegral_eq_of_support_subset hFRsupport).symm
      _ = ∫⁻ z in I, F z ∂(volume.prod volume) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hI] with z hzI
        simp [FR, hRI hzI]
      _ = _ := by simp [I]
  let ZI : PParabolic.FunctionSpaces.Evolution.Time b T → X := fun t => Z t.val
  let hZI : MemLp ZI p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction hZcont p.q
  let uI : Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hZI.toLp ZI
  have hZsupport : Function.support Z ⊆ Set.Iio T := by
    intro t ht
    by_contra htT
    have htge : T ≤ t := le_of_not_gt htT
    have hwzero (x : PParabolic.Space n) : w (x,t) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hxt
      have htime := (hT₀support hxt).2
      change t < T at htime
      linarith
    have hslice : (Z t).scalarLp = 0 := by
      apply Lp.ext
      filter_upwards [hZrep t,
        Lp.coeFn_zero (E := ℝ) (p := p.q)
          (μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier)] with x hx hzero
      calc
        ((Z t).scalarLp : PParabolic.Space n → ℝ) x = w (x,t) := hx
        _ = 0 := hwzero x
        _ = ((0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D.carrier)) :
            PParabolic.Space n → ℝ) x := hzero.symm
    have hzero : Z t = 0 :=
      PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective hslice
    exact (Function.mem_support.mp ht) hzero
  have hZnorm : ‖hZ.toLp Z‖ = ‖uI‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact congrArg ENNReal.toReal (norm_window b T p.q Z hZsupport)
  have hM5 := PParabolic.FunctionSpaces.DirichletSpace.finite_smooth_source_action_eq_pairing_and_gradient_energy
    hn p hp2 D b T hT₀ w hw hcw hsw Z hZcont hZrep H hHcont hHrep
  obtain ⟨_hZmemT, _hHmemT, _hgradIntT, _hpairIntT, hEnergyT, _hActionT,
      _hA0normT, _hcostT⟩ := hM5
  have hEnergyM5 :
      (∫⁻ z, F (z.1,z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) =
        ENNReal.ofReal ‖uI‖ ^ p.val := by
    simpa [F, grad, uI, ZI] using hEnergyT
  have hRayLintegral :
      ∫⁻ z in D.carrier ×ˢ Set.Ioi b, F z ∂(volume.prod volume) =
        ENNReal.ofReal ‖hZ.toLp Z‖ ^ p.val := by
    calc
      _ = ∫⁻ z in D.carrier ×ˢ Set.Ioo b T,
          F z ∂(volume.prod volume) := hRayFint
      _ = ∫⁻ z, F (z.1,z.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T :=
        spaceTime_lintegral D b T F
      _ = ENNReal.ofReal ‖uI‖ ^ p.val := hEnergyM5
      _ = ENNReal.ofReal ‖hZ.toLp Z‖ ^ p.val := by rw [hZnorm]
  have hGradPowNonneg : ∀ᵐ z ∂μray, 0 ≤ ‖grad z‖ ^ p.val :=
    Filter.Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hRayLIntOfReal :
      ∫⁻ z in D.carrier ×ˢ Set.Ioi b,
        ENNReal.ofReal (‖grad z‖ ^ p.val) ∂(volume.prod volume) =
        ENNReal.ofReal (∫ z in D.carrier ×ˢ Set.Ioi b,
          ‖grad z‖ ^ p.val ∂(volume.prod volume)) :=
    by simpa [μray] using
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hGradInt hGradPowNonneg).symm
  have hF_eq :
      (∫⁻ z in D.carrier ×ˢ Set.Ioi b,
        ENNReal.ofReal (‖grad z‖ ^ p.val) ∂(volume.prod volume)) =
        ∫⁻ z in D.carrier ×ˢ Set.Ioi b, F z ∂(volume.prod volume) := by
    apply lintegral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      change ENNReal.ofReal (‖grad z‖ ^ p.val) = ENNReal.ofReal ‖grad z‖ ^ p.val
      exact (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (grad z)) p.pos.le).symm
  have henergyReal :
      (∫ z in D.carrier ×ˢ Set.Ioi b,
        ‖grad z‖ ^ p.val ∂(volume.prod volume)) = ‖hZ.toLp Z‖ ^ p.val := by
    have hENN : ENNReal.ofReal
        (∫ z in D.carrier ×ˢ Set.Ioi b,
          ‖grad z‖ ^ p.val ∂(volume.prod volume)) =
        ENNReal.ofReal (‖hZ.toLp Z‖ ^ p.val) := by
      calc
        _ = ∫⁻ z in D.carrier ×ˢ Set.Ioi b,
            ENNReal.ofReal (‖grad z‖ ^ p.val) ∂(volume.prod volume) :=
              hRayLIntOfReal.symm
        _ = ∫⁻ z in D.carrier ×ˢ Set.Ioi b,
            F z ∂(volume.prod volume) := hF_eq
        _ = ENNReal.ofReal ‖hZ.toLp Z‖ ^ p.val := hRayLintegral
        _ = ENNReal.ofReal (‖hZ.toLp Z‖ ^ p.val) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ => by positivity)
      (by positivity)).mp hENN
  refine ⟨hGradInt, henergyReal, ?_⟩
  have hdualBound :
      (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ D.carrier ×ˢ Set.Ioi b ∧
        (∫⁻ z in D.carrier ×ˢ Set.Ioi b,
          ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val
          ∂(volume.prod volume)) ≤ 1},
        ENNReal.ofReal |∫ z in D.carrier ×ˢ Set.Ioi b,
          w z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z
          ∂(volume.prod volume)|) ≤ ENNReal.ofReal ‖hH.toLp H‖ := by
    refine iSup_le fun ψ => ?_
    rcases ψ with ⟨ψ, hψ, hcψ, hsψ, hψnorm⟩
    obtain ⟨Tψ, hTψ, hTψsupport⟩ := PParabolic.Capacity.Internal.Capacity.exists_source_horizon b ψ hcψ
    let T' := max T Tψ
    have hT' : b < T' := lt_of_lt_of_le hT₀ (le_max_left _ _)
    have hwT' : tsupport w ⊆ D.carrier ×ˢ Set.Iio T' := by
      intro z hz
      exact ⟨(hsw hz).1,
        show z.2 < T' from lt_of_lt_of_le (hT₀support hz).2 (le_max_left _ _)⟩
    have hψT' : tsupport ψ ⊆ D.carrier ×ˢ Set.Ioo b T' := by
      intro z hz
      have hzD := hsψ hz
      have hzt := (hTψsupport hz).2
      exact ⟨hzD.1, hzD.2, lt_of_lt_of_le hzt (le_max_right _ _)⟩
    have hM5' := PParabolic.FunctionSpaces.DirichletSpace.finite_smooth_source_action_eq_pairing_and_gradient_energy
      hn p hp2 D b T' hT' w hw hcw hsw Z hZcont hZrep H hHcont hHrep
    obtain ⟨_hZmemT', _hHmemT', _hgradIntT', _hpairIntT', _hEnergyT', _hActionT',
      hA0normT', _hcostT'⟩ := hM5'
    let A₀ := PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
      (n := n) (hn := hn) (p := p) (D := D.carrier)
      (ho := D.geometry.1) (hb := D.geometry.2.2.1)
      b T' w hw hcw
    let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T'
    let Hpath : PParabolic.FunctionSpaces.Evolution.Time b T' → StrongDual ℝ X :=
      fun t => H t.val
    let hHint : MemLp Hpath p.dual.q ν :=
      PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction hHcont p.dual.q
    let dI : Lp (StrongDual ℝ X) p.dual.q ν := hHint.toLp Hpath
    have hA₀norm : ‖A₀‖ ≤ ‖dI‖ := by
      simpa [A₀, dI] using hA0normT'
    have hDnorm : ‖dI‖ ≤ ‖hH.toLp H‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp]
      apply ENNReal.toReal_mono (hH.eLpNorm_ne_top)
      exact eLpNorm_interval_le_ray b T' p.dual.q H
    obtain ⟨U, _hU, hUenergy, hUaction⟩ :=
      PParabolic.FunctionSpaces.Internal.Evolution.exists_finite_profile_of_smooth_test
        (n := n) (hn := hn) (p := p) (D := D.carrier)
        (ho := D.geometry.1) (hb := D.geometry.2.2.1)
        b T' hT' w hw hcw ψ hψ hcψ hψT'
    have hUenergyRay :
        (∫⁻ z in D.carrier ×ˢ Set.Ioi b,
          ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z‖ ^ p.val
          ∂(volume.prod volume)) =
          ∫⁻ z, ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ
                (z.1,z.2.val)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T' := by
      have hFsup : Function.support
          (fun z : PParabolic.Space n × ℝ => ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z‖ ^ p.val) ⊆
            PParabolic.spaceTimeCylinder D.carrier b T' := by
        intro z hz
        have hzgrad : z ∈ Function.support
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ) := by
          apply Function.mem_support.mpr
          intro hzero
          apply hz
          simp [hzero, p.pos]
        have hzg := PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_testSpatialGradient_subset
          ψ (subset_tsupport _ hzgrad)
        exact ⟨(hψT' hzg).1, (hψT' hzg).2.1, (hψT' hzg).2.2⟩
      have hEΩ : PParabolic.spaceTimeCylinder D.carrier b T' ⊆ D.carrier ×ˢ Set.Ioi b := by
        intro z hz
        exact ⟨hz.1,hz.2.1⟩
      have hsets :
          (∫⁻ z in D.carrier ×ˢ Set.Ioi b,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z‖ ^ p.val
            ∂(volume.prod volume)) =
          ∫⁻ z in PParabolic.spaceTimeCylinder D.carrier b T',
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z‖ ^ p.val
            ∂(volume.prod volume) := by
        simpa [PParabolic.spaceTimeCylinder] using
          (setLIntegral_eq_of_support_subset (hFsup.trans hEΩ)).trans
            (setLIntegral_eq_of_support_subset hFsup).symm
      calc
        _ = ∫⁻ z in PParabolic.spaceTimeCylinder D.carrier b T',
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z‖ ^ p.val
            ∂(volume.prod volume) := hsets
        _ = _ := spaceTime_lintegral D b T'
          (fun z => ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z‖ ^ p.val)
    have hUbound : ‖U‖ ≤ 1 := by
      have hpow : ‖U‖ ^ p.val ≤ 1 := by
        apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp
        simpa only [← ENNReal.ofReal_one] using (calc
          ENNReal.ofReal (‖U‖ ^ p.val) = ENNReal.ofReal ‖U‖ ^ p.val := by
            rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg U) p.pos.le]
          _ = ∫⁻ z, ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ
                (z.1,z.2.val)‖ ^ p.val
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T' := hUenergy
          _ = ∫⁻ z in D.carrier ×ˢ Set.Ioi b,
              ENNReal.ofReal
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z‖ ^ p.val
              ∂(volume.prod volume) := hUenergyRay.symm
          _ ≤ 1 := hψnorm)
      by_contra hnot
      have hgt : 1 < ‖U‖ := lt_of_not_ge hnot
      have hpowgt : 1 < ‖U‖ ^ p.val := Real.one_lt_rpow hgt p.pos
      exact (not_lt_of_ge hpow) hpowgt
    have hActionRay : A₀ U =
        ∫ z in D.carrier ×ˢ Set.Ioi b,
          w z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z
          ∂(volume.prod volume) := by
      calc
        A₀ U = ∫ z in D.carrier ×ˢ Set.Ioo b T',
            w z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z
            ∂(volume.prod volume) :=
          hUaction.trans (spaceTime_integral D b T' (fun z =>
            w z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z)).symm
        _ = ∫ z in D.carrier ×ˢ Set.Ioi b,
            w z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z
            ∂(volume.prod volume) := by
          symm
          apply set_integral_eq_of_ray_support b T' D.carrier
            D.geometry.1.measurableSet _
          intro z hzR hzI
          have hznot : z.2 ∉ Set.Iio T' := by
            intro hzlt
            exact hzI ⟨hzR.1, hzR.2, hzlt⟩
          have hzge : T' ≤ z.2 := le_of_not_gt hznot
          have hwzero : w z = 0 := image_eq_zero_of_notMem_tsupport (by
            intro hzsup
            have htime := (hT₀support hzsup).2
            change z.2 < T₀ at htime
            exact not_lt_of_ge (le_trans (le_max_left _ _) hzge) htime)
          simp [hwzero]
    apply ENNReal.ofReal_le_ofReal
    calc
      |∫ z in D.carrier ×ˢ Set.Ioi b,
          w z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z
          ∂(volume.prod volume)| = ‖A₀ U‖ := by
            rw [← hActionRay, Real.norm_eq_abs]
      _ ≤ ‖A₀‖ * ‖U‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖dI‖ := by
        calc
          ‖A₀‖ * ‖U‖ ≤ ‖A₀‖ * 1 := mul_le_mul_of_nonneg_left hUbound (norm_nonneg _)
          _ ≤ ‖dI‖ := by simpa only [mul_one] using hA₀norm
      _ ≤ ‖hH.toLp H‖ := hDnorm
  have hnormENN : ENNReal.ofReal ‖A‖ ≤ ENNReal.ofReal ‖hH.toLp H‖ := by
    rw [hAnorm]
    exact hdualBound
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg (hH.toLp H))).mp hnormENN

end PParabolic.FunctionSpaces.Evolution

end
