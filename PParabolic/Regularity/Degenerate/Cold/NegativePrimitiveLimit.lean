/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Degenerate.ColdTailMoment
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
import PParabolic.Equation.Weak.Renormalized.StateBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz
import PParabolic.Regularity.Degenerate.Cold.LiteralDefinitions
import PParabolic.Regularity.Degenerate.Cold.ReflectedPower
import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Continuity
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import PParabolic.Analysis.PositivePartEnergy
import PParabolic.Existence.Reaction.IntervalInvariance
import PParabolic.FunctionSpaces.Sobolev.Nonlinear.WeakCutoff
import PParabolic.Equation.Weak.Testing.ScalarPrimitive
import PParabolic.Equation.Weak.TruncatedEnergySteps
import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.Equation.Weak.AveragedResidual.VectorResidual
import PParabolic.FunctionSpaces.Sobolev.GlobalSobolevChain
import PParabolic.Equation.Weak.Testing.Steklov
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import PParabolic.Analysis.FiniteMeasureNormConvergence
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Necessity.DifferenceEnergy.RawProfiles
import PParabolic.Equation.Operator.FluxLpContinuity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import PParabolic.Regularity.Power.Young
import PParabolic.Regularity.Entropy.Calculus.ODE
import PParabolic.Regularity.Power.Integrability
import all PParabolic.Regularity.Degenerate.Cold.Negative.Averaging
import all PParabolic.Regularity.Degenerate.Cold.Negative.PrimitiveHelpers
import PParabolic.Equation.Weak.ForcedEnergyEquation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Degenerate

local notation3 "coldLocalL2Path" => (fun {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) =>
  ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) → closure E ⊆ D →
    ∀ t ∈ Ico a b,
      MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
      Tendsto (fun tau => eLpNorm (fun x => v (x,tau)-v (x,t)) 2
        (volume.restrict E)) (𝓝[Ico a b] t) (𝓝 0))

local notation3 "coldPowerPrimitive" => (fun (epsilon delta r : ℝ) => ∫ s in (0 : ℝ)..r, (max s 0+delta)^epsilon)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_averaged_primitive_limit (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpembed : 2*(n : ℝ)/((n : ℝ)+2) < p.val)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b : ℝ) (hab : a < b)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hv : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a b) v G)
    (henergy : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hpembed D a b v G)
    (hpath : coldLocalL2Path D a b v)
    (hbound : ∃ L : ℝ, ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b), 1 ≤ v z ∧ v z ≤ L)
    (epsilon : ℝ) (he0 : -1 < epsilon) (he1 : epsilon < 0)
    (E : Set (PParabolic.Space n)) (hE : IsOpen E) (hEb : Bornology.IsBounded E)
    (hEc : IsCompact (closure E)) (hED : closure E ⊆ D)
    (phi : PParabolic.Space n × ℝ → ℝ) (hphi : ∃ K : ℝ≥0, LipschitzWith K phi)
    (hphi01 : ∀ z ∈ D ×ˢ Icc a b, 0 ≤ phi z ∧ phi z ≤ 1)
    (hsupport : ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ E ∧
      ∀ t ∈ Icc a b, tsupport (fun x => phi (x,t)) ⊆ K)
    (c d : ℝ) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (delta : ℝ) (hdelta : 0 < delta) :
    let F := coldPowerPrimitive epsilon delta
    let vh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) => h⁻¹*(∫ t in z.2..z.2+h, v (z.1,t))
    let Q := E ×ˢ Ioo c d
    (∀ t ∈ Ioo a b,
      IntegrableOn (fun x => F (v (x,t))*(phi (x,t))^p.val) E ∧
      Tendsto (fun h => ∫ x in E, F (vh h (x,t))*(phi (x,t))^p.val)
        (𝓝[>] 0) (𝓝 (∫ x in E, F (v (x,t))*(phi (x,t))^p.val))) ∧
    IntegrableOn (fun z => F (v z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z) Q ∧
    Tendsto (fun h => ∫ z in Q,
      F (vh h z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z)
      (𝓝[>] 0) (𝓝 (∫ z in Q,
        F (v z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z)) := by
  dsimp only
  have _ : a < b := hab
  have _ := henergy
  have _ := hbound
  have _ := hsupport
  have _ : c < d := hcd
  let F : ℝ → ℝ := coldPowerPrimitive epsilon delta
  let vh : ℝ → PParabolic.Space n × ℝ → ℝ := fun h z => h⁻¹ * ∫ t in z.2..z.2+h, v (z.1,t)
  let Q : Set (PParabolic.Space n × ℝ) := E ×ˢ Ioo c d
  let μQ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  obtain ⟨A,_hA,hderiv,hLipF⟩ :=
    Wiener.LocalEnergy.Degenerate.cold_primitive_profile_lipschitz epsilon delta he0 he1 hdelta
  have hFzero : F 0 = 0 := by simp [F]
  let μE : Measure (PParabolic.Space n) := volume.restrict E
  have hμEfinite : μE Set.univ < ∞ := by
    change (volume.restrict E) Set.univ < ∞
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hEc.measure_lt_top
  have hμEinst : IsFiniteMeasure μE := ⟨hμEfinite⟩
  obtain ⟨Lphi,hphiLip⟩ := hphi
  let clamp : PParabolic.Space n × ℝ → ℝ := fun z => min (max (phi z) 0) 1
  have hclampLip : LipschitzWith Lphi clamp := (hphiLip.max_const 0).min_const 1
  have hclamp01 (z : PParabolic.Space n × ℝ) : 0 ≤ clamp z ∧ clamp z ≤ 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩
  let cutoff : PParabolic.Space n × ℝ → ℝ := fun z => (clamp z)^p.val
  let Ccut : ℝ≥0 := Real.toNNReal p.val * Lphi
  have hcutLip : LipschitzWith Ccut cutoff := by
    dsimp only [cutoff,Ccut]
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_source_cutoff_power hclampLip hclamp01 (by linarith)
  have hcut01 (z : PParabolic.Space n × ℝ) : 0 ≤ cutoff z ∧ cutoff z ≤ 1 := by
    dsimp only [cutoff]
    exact ⟨Real.rpow_nonneg (hclamp01 z).1 _,
      Real.rpow_le_one (hclamp01 z).1 (hclamp01 z).2 (by linarith)⟩
  have hcut_eq (x : PParabolic.Space n) (hx : x ∈ D) (t : ℝ) (ht : t ∈ Icc a b) :
      cutoff (x,t) = (phi (x,t))^p.val := by
    dsimp only [cutoff,clamp]
    obtain ⟨hlo,hhi⟩ := hphi01 (x,t) ⟨hx,ht⟩
    rw [max_eq_left hlo,min_eq_left hhi]
  have hderivBound (z : PParabolic.Space n × ℝ) :
      |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative cutoff z| ≤ (Ccut : ℝ)*‖((0:PParabolic.Space n),(1:ℝ))‖ := by
    change |fderiv ℝ cutoff z (0,1)| ≤ (Ccut : ℝ)*‖((0:PParabolic.Space n),(1:ℝ))‖
    calc
      |fderiv ℝ cutoff z (0,1)| = ‖fderiv ℝ cutoff z (0,1)‖ := by
        rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ cutoff z‖*‖((0:PParabolic.Space n),(1:ℝ))‖ := (fderiv ℝ cutoff z).le_opNorm _
      _ ≤ (Ccut:ℝ)*‖((0:PParabolic.Space n),(1:ℝ))‖ :=
        mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hcutLip)
          (norm_nonneg _)
  have hsliceAll : ∀ t ∈ Ioo a b,
      IntegrableOn (fun x => F (v (x,t))*(phi (x,t))^p.val) E ∧
      Tendsto (fun h => ∫ x in E, F (vh h (x,t))*(phi (x,t))^p.val)
        (𝓝[>] 0) (𝓝 (∫ x in E, F (v (x,t))*(phi (x,t))^p.val)) := by
    intro t ht
    have htime : t ∈ Ico a b := ⟨ht.1.le,ht.2⟩
    have hvslice := hpath E hE hEc hED t htime
    have hvslice1 : MemLp (fun x => v (x,t)) 1 μE := by
      simpa only [μE] using hvslice.1.mono_exponent (by norm_num)
    have hcutSlice : MemLp (fun x => cutoff (x,t)) ∞ μE := by
      apply memLp_top_of_bound
        (hcutLip.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable 1
      filter_upwards with x
      change ‖cutoff (x,t)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (hcut01 (x,t)).1]
      exact (hcut01 (x,t)).2
    have hconvSlice := Wiener.LocalEnergy.Degenerate.cold_slice_forward_average_l1_tendsto hp hD hv hE hEb hEc hED
      ht.1 ht.2 hpath
    have hweighted := Wiener.LocalEnergy.Degenerate.cold_primitive_weighted_slice_limit hLipF hFzero hvslice1
      hconvSlice.1 hconvSlice.2 hcutSlice
      (Eventually.of_forall fun x => by
        rw [abs_of_nonneg (hcut01 (x,t)).1]
        exact (hcut01 (x,t)).2)
    have hcutAE : (fun x => cutoff (x,t)) =ᵐ[μE]
        fun x => (phi (x,t))^p.val := by
      apply (ae_restrict_iff' hE.measurableSet).2
      filter_upwards with x hx
      exact hcut_eq x (hED (subset_closure hx)) t ⟨ht.1.le,ht.2.le⟩
    have hbaseEq : (fun x => F (v (x,t))*cutoff (x,t)) =ᵐ[μE]
        fun x => F (v (x,t))*(phi (x,t))^p.val := by
      filter_upwards [hcutAE] with x hx
      rw [hx]
    have hbaseInt : Integrable
        (fun x => F (v (x,t))*(phi (x,t))^p.val) μE := hweighted.1.congr hbaseEq
    have hsmallEq (h : ℝ) :
        (∫ x, F (vh h (x,t))*cutoff (x,t) ∂μE) =
        ∫ x, F (vh h (x,t))*(phi (x,t))^p.val ∂μE := by
      apply integral_congr_ae
      filter_upwards [hcutAE] with x hx
      rw [hx]
    have hfunEq : (fun h : ℝ => ∫ x, F (vh h (x,t))*(phi (x,t))^p.val ∂μE) =ᶠ[𝓝[>] 0]
        fun h => ∫ x, F (vh h (x,t))*cutoff (x,t) ∂μE :=
      Eventually.of_forall fun h => (hsmallEq h).symm
    have hlimit := hweighted.2.congr' hfunEq.symm
    have hbaseEqInt : (∫ x, F (v (x,t))*cutoff (x,t) ∂μE) =
        ∫ x, F (v (x,t))*(phi (x,t))^p.val ∂μE := by
      exact integral_congr_ae hbaseEq
    rw [hbaseEqInt] at hlimit
    refine ⟨?_,?_⟩
    · change Integrable (fun x => F (v (x,t))*(phi (x,t))^p.val) μE
      exact hbaseInt
    · simpa only [μE] using hlimit
  have hforward := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_forward_averages_strong_on_interior p hD hEc hED hac hdb hv.1
  obtain ⟨hvm,_hGm,_hFm,havgMem,hstrong,_hGstrong,_hAstrong⟩ := hforward
  have hqreal : 1 < p.q.toReal := by
    rw [PParabolic.Exponent.q_toReal]
    linarith
  have hstrongQ : Tendsto (fun h : ℝ => eLpNorm (fun z => vh h z-v z) p.q μQ)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [μQ,Q] using hstrong
  have hQbounded : Bornology.IsBounded Q :=
    hEb.prod (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self)
  have hμQfinite : μQ Set.univ < ∞ := by
    change (volume.restrict Q) Set.univ < ∞
    rw [Measure.restrict_apply_univ]
    exact hQbounded.measure_lt_top
  have hμQinst : IsFiniteMeasure μQ := ⟨hμQfinite⟩
  have hmemQ : ∀ᶠ h : ℝ in 𝓝[>] 0,
      MemLp (fun z => vh h z-v z) p.q μQ := by
    filter_upwards [havgMem] with h hh
    have hmemvh : MemLp (vh h) p.q μQ := by simpa only [μQ,Q] using hh.1
    have hmemv : MemLp v p.q μQ := by simpa only [μQ,Q] using hvm
    exact hmemvh.sub hmemv
  have hconvQ := Wiener.LocalEnergy.Degenerate.cold_strong_lp_to_l1 p.q_one_lt.le hqreal
    (fun h z => vh h z-v z) hmemQ hstrongQ
  have hbaseQ : MemLp v 1 μQ := by
    have hmem : MemLp v p.q μQ := by simpa only [μQ,Q] using hvm
    exact hmem.mono_exponent p.q_one_lt.le
  have hψQ : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative cutoff) ∞ μQ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_first_partials_lipschitz hcutLip μQ).1
  have hQmeas : MeasurableSet Q := hE.measurableSet.prod measurableSet_Ioo
  have hderivAE : ∀ᵐ z ∂μQ,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative cutoff z =
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z := by
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    have hstrip := Wiener.LocalEnergy.Degenerate.cold_strip_derivatives_eq_on_open (q := cutoff)
      (f := fun y => (phi y)^p.val) hD hcut_eq z
      (hED (subset_closure hz.1)) ⟨hac.trans hz.2.1,hz.2.2.trans hdb⟩
    exact hstrip.2.2
  have hweightedQ := Wiener.LocalEnergy.Degenerate.cold_primitive_weighted_slice_limit hLipF hFzero hbaseQ
    hconvQ.1 hconvQ.2 hψQ (Eventually.of_forall hderivBound)
  have hbaseQeq : (fun z => F (v z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative cutoff z) =ᵐ[μQ]
      fun z => F (v z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z := by
    filter_upwards [hderivAE] with z hz
    rw [hz]
  have hbaseQint : Integrable
      (fun z => F (v z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z) μQ :=
    hweightedQ.1.congr hbaseQeq
  have hprodEq (h : ℝ) :
      (∫ z, F (vh h z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative cutoff z ∂μQ) =
        ∫ z, F (vh h z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z ∂μQ := by
    apply integral_congr_ae
    filter_upwards [hderivAE] with z hz
    rw [hz]
  have hprodFunEq : (fun h : ℝ =>
      ∫ z, F (vh h z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z ∂μQ) =ᶠ[𝓝[>] 0]
      fun h => ∫ z, F (vh h z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative cutoff z ∂μQ :=
    Eventually.of_forall fun h => (hprodEq h).symm
  have hprodLimit := hweightedQ.2.congr' hprodFunEq.symm
  have hbaseQeqInt : (∫ z, F (v z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative cutoff z ∂μQ) =
      ∫ z, F (v z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z ∂μQ :=
    integral_congr_ae hbaseQeq
  rw [hbaseQeqInt] at hprodLimit
  refine ⟨hsliceAll,?_,?_⟩
  · change Integrable (fun z => F (v z)*
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z) μQ
    exact hbaseQint
  · simpa only [μQ,Q] using hprodLimit

end Wiener.LocalEnergy.Degenerate
