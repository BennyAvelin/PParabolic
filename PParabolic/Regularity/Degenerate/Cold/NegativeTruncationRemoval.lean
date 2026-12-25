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
import all PParabolic.Regularity.Degenerate.Cold.NegativeRegularization
import all PParabolic.Regularity.Degenerate.Cold.Negative.TruncationHelpers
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

local notation3 "coldPowerCutoff" => (fun (epsilon delta r : ℝ) => (max r 0+delta)^epsilon)

local notation3 "coldPowerPrimitive" => (fun (epsilon delta r : ℝ) => ∫ s in (0 : ℝ)..r, (max s 0+delta)^epsilon)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_truncation_removal (n : ℕ) (hn : 2 ≤ n)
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
    :
    let Q := E ×ˢ Ioo c d
    let H0 := fun z => (epsilon*(v z)^(epsilon-1)*(phi z)^p.val) • G z +
      (p.val*(v z)^epsilon*(phi z)^(p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z
    let Hd := fun delta z => (epsilon*(v z+delta)^(epsilon-1)*(phi z)^p.val) • G z +
      (p.val*coldPowerCutoff epsilon delta (v z)*(phi z)^(p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z
    MemLp H0 p.q (volume.restrict Q) ∧
    IntegrableOn (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) (H0 z)) Q ∧
    (∀ delta : ℝ, 0 < delta → MemLp (Hd delta) p.q (volume.restrict Q) ∧
      IntegrableOn (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) (Hd delta z)) Q) ∧
    Tendsto (fun delta => eLpNorm (fun z => Hd delta z-H0 z) p.q (volume.restrict Q))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun delta => ∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (G z)) (Hd delta z))
      (𝓝[>] 0) (𝓝 (∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (G z)) (H0 z))) ∧
    Tendsto (fun delta => ∫ z in Q,
      coldPowerPrimitive epsilon delta (v z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z)
      (𝓝[>] 0) (𝓝 (∫ z in Q,
        (v z)^(1+epsilon)/(1+epsilon)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z)) ∧
    (∀ t ∈ Ico a b,
      IntegrableOn (fun x => (v (x,t))^(1+epsilon)*(phi (x,t))^p.val) E ∧
      Tendsto (fun delta => ∫ x in E, coldPowerPrimitive epsilon delta (v (x,t))*(phi (x,t))^p.val)
        (𝓝[>] 0) (𝓝 (∫ x in E, (v (x,t))^(1+epsilon)/(1+epsilon)*(phi (x,t))^p.val))) := by
  dsimp only
  have _hab := hab
  have _henergy := henergy
  have _hsupport := hsupport
  have _hcd := hcd
  let Q : Set (PParabolic.Space n × ℝ) := E ×ˢ Ioo c d
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let : IsFiniteMeasure μ := Wiener.LocalEnergy.Degenerate.cold_HC08_cylinder_finite hEb
  have hsource : Q ⊆ D ×ˢ Ioo a b := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨hED (subset_closure hx), ⟨lt_trans hac ht.1, lt_trans ht.2 hdb⟩⟩
  have hmu : volume.restrict Q ≤ volume.restrict (D ×ˢ Ioo a b) :=
    Measure.restrict_mono hsource le_rfl
  obtain ⟨L,hVrange⟩ := Wiener.LocalEnergy.Degenerate.cold_HC08_range_on_cylinder hED hac hdb hbound
  have hG : MemLp G p.q μ :=
    Wiener.LocalEnergy.Degenerate.cold_HC08_local_source_G_memLp hD hEc hED hac hdb hv.1
  have hVsm : AEStronglyMeasurable v μ := hv.1.1.mono_measure hmu
  rcases hphi with ⟨Kphi,hphiLip⟩
  have hPhiSm : AEStronglyMeasurable phi μ := hphiLip.continuous.aestronglyMeasurable
  have hGradTop := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_first_partials_lipschitz hphiLip μ
  have hGrad : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi) p.q μ :=
    hGradTop.2.mono_exponent le_top
  have hCoeff delta (hdelta : 0 < delta) :=
    Wiener.LocalEnergy.Degenerate.cold_HC08_coefficients_memLp p epsilon delta he0 he1 hp hdelta
      v phi hVsm hPhiSm
  have hCoeff0 := hCoeff 1 zero_lt_one
  let U : PParabolic.Space n × ℝ → ℝ := fun z => max (v z) 1
  let W : PParabolic.Space n × ℝ → ℝ := fun z => min (max (phi z) 0) 1
  let H0c : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    (epsilon*U z^(epsilon-1)*W z^p.val) • G z +
      (p.val*U z^epsilon*W z^(p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z
  have hH0c : MemLp H0c p.q μ :=
    (hCoeff0.1.smul (r := p.q) hG).add (hCoeff0.2.2.1.smul hGrad)
  have hQmeas : MeasurableSet Q := (hE.prod isOpen_Ioo).measurableSet
  have hPhirange : ∀ᵐ z ∂μ, 0 ≤ phi z ∧ phi z ≤ 1 := by
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    exact hphi01 z ⟨hED (subset_closure hz.1), ⟨
      le_of_lt (lt_trans hac hz.2.1), le_of_lt (lt_trans hz.2.2 hdb)⟩⟩
  have hH0eq : H0c =ᵐ[μ] (fun z =>
      (epsilon*v z^(epsilon-1)*phi z^p.val) • G z +
      (p.val*v z^epsilon*phi z^(p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z) := by
    filter_upwards [hVrange,hPhirange] with z hvz hpz
    simp only [H0c,U,W]
    rw [max_eq_left hvz.1, max_eq_left hpz.1, min_eq_left hpz.2]
  have hH0 : MemLp (fun z =>
      (epsilon*v z^(epsilon-1)*phi z^p.val) • G z +
      (p.val*v z^epsilon*phi z^(p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z) p.q μ :=
    hH0c.ae_eq hH0eq
  have hflux : MemLp (fun z => PParabolic.Equation.pFlux p (G z)) p.dual.q μ :=
    PParabolic.Equation.Internal.memLp_pFlux p hG
  have hI0 : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z))
      ((epsilon*v z^(epsilon-1)*phi z^p.val) • G z +
      (p.val*v z^epsilon*phi z^(p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hflux hH0
  let Hdc : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun delta z =>
    (epsilon*(U z+delta)^(epsilon-1)*W z^p.val) • G z +
      (p.val*(U z+delta)^epsilon*W z^(p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z
  have hHdcMem (delta : ℝ) (hdelta : 0 < delta) : MemLp (Hdc delta) p.q μ := by
    have hc := hCoeff delta hdelta
    change MemLp (fun z =>
      (epsilon*(U z+delta)^(epsilon-1)*W z^p.val) • G z +
        (p.val*(U z+delta)^epsilon*W z^(p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)
      p.q μ
    exact (hc.2.1.smul (r := p.q) hG).add (hc.2.2.2.smul hGrad)
  have hHdeq (delta : ℝ) (hdelta : 0 < delta) :
      Hdc delta =ᵐ[μ] (fun z =>
        (epsilon*(v z+delta)^(epsilon-1)*phi z^p.val) • G z +
        (p.val*coldPowerCutoff epsilon delta (v z)*phi z^(p.val-1)) •
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z) := by
    filter_upwards [hVrange,hPhirange] with z hvz hpz
    simp only [Hdc,U,W]
    rw [max_eq_left hvz.1, max_eq_left hpz.1, min_eq_left hpz.2,
      max_eq_left (le_trans (by norm_num) hvz.1)]
  have hHdMem (delta : ℝ) (hdelta : 0 < delta) :
      MemLp (fun z =>
        (epsilon*(v z+delta)^(epsilon-1)*phi z^p.val) • G z +
        (p.val*coldPowerCutoff epsilon delta (v z)*phi z^(p.val-1)) •
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z) p.q μ :=
    (hHdcMem delta hdelta).ae_eq (hHdeq delta hdelta)
  have hHdInt (delta : ℝ) (hdelta : 0 < delta) :
      Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z))
        ((epsilon*(v z+delta)^(epsilon-1)*phi z^p.val) • G z +
        (p.val*coldPowerCutoff epsilon delta (v z)*phi z^(p.val-1)) •
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hflux (hHdMem delta hdelta)
  let H0coefG : PParabolic.Space n × ℝ → ℝ := fun z =>
    epsilon*U z^(epsilon-1)*W z^p.val
  let H0coefD : PParabolic.Space n × ℝ → ℝ := fun z =>
    p.val*U z^epsilon*W z^(p.val-1)
  let HδcoefG : ℝ → PParabolic.Space n × ℝ → ℝ := fun delta z =>
    epsilon*(U z+delta)^(epsilon-1)*W z^p.val
  let HδcoefD : ℝ → PParabolic.Space n × ℝ → ℝ := fun delta z =>
    p.val*(U z+delta)^epsilon*W z^(p.val-1)
  let B : PParabolic.Space n × ℝ → ℝ := fun z =>
    2*(abs epsilon)*‖G z‖ + (2*p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖
  have hBmem : MemLp B p.q μ := by
    have hBg := hG.norm.const_mul (2*(|epsilon|))
    have hBd := hGrad.norm.const_mul (2*p.val)
    exact hBg.add hBd
  have hBnonneg (z : PParabolic.Space n × ℝ) : 0 ≤ B z := by
    dsimp [B]
    positivity
  have hHstrongC : Tendsto (fun delta =>
      eLpNorm (fun z => Hdc delta z-H0c z) p.q μ)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply Wiener.LocalEnergy.Degenerate.cold_HC08_dominated_lp_limit p
    · filter_upwards [self_mem_nhdsWithin] with delta hdelta
      exact (hHdcMem delta hdelta).aestronglyMeasurable
    · exact hH0c.aestronglyMeasurable
    · exact hBmem
    · exact hBnonneg
    · filter_upwards [self_mem_nhdsWithin] with delta hdelta
      have hcb := Wiener.LocalEnergy.Degenerate.cold_HC08_clamped_coefficient_bounds p epsilon delta
        he0 he1 hp hdelta v phi
      filter_upwards with z
      have hsplit : Hdc delta z-H0c z =
          (HδcoefG delta z-H0coefG z) • G z +
          (HδcoefD delta z-H0coefD z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z := by
        simp only [Hdc,H0c,HδcoefG,H0coefG,HδcoefD,H0coefD]
        module
      rw [hsplit]
      have ha : |HδcoefG delta z-H0coefG z| ≤ 2*(|epsilon|) := by
        calc
          (|HδcoefG delta z-H0coefG z|) ≤
              |HδcoefG delta z|+|H0coefG z| := abs_sub _ _
          _ ≤ |epsilon|+|epsilon| := add_le_add (hcb z).2.1 (hcb z).1
          _ = 2*(|epsilon|) := by ring
      have hb : |HδcoefD delta z-H0coefD z| ≤ 2*p.val := by
        calc
          (|HδcoefD delta z-H0coefD z|) ≤
              |HδcoefD delta z|+|H0coefD z| := abs_sub _ _
          _ ≤ p.val+p.val := add_le_add (hcb z).2.2.2 (hcb z).2.2.1
          _ = 2*p.val := by ring
      have hn := norm_add_le
          ((HδcoefG delta z-H0coefG z) • G z)
          ((HδcoefD delta z-H0coefD z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)
      have hns : ‖(HδcoefG delta z-H0coefG z) • G z‖ =
          abs (HδcoefG delta z-H0coefG z)*‖G z‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      have hnt : ‖(HδcoefD delta z-H0coefD z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖ =
          abs (HδcoefD delta z-H0coefD z)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      rw [hns,hnt] at hn
      calc
        ‖(HδcoefG delta z-H0coefG z) • G z+
          (HδcoefD delta z-H0coefD z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖ ≤
            abs (HδcoefG delta z-H0coefG z)*‖G z‖+
            abs (HδcoefD delta z-H0coefD z)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖ := hn
        _ ≤ 2*(abs epsilon)*‖G z‖+2*p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖ := by
          exact add_le_add
            (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
        _ = B z := rfl
    · have hδ : Tendsto (fun delta : ℝ => delta) (𝓝[>] (0:ℝ)) (𝓝 0) :=
        tendsto_id.mono_right nhdsWithin_le_nhds
      filter_upwards with z
      have hUpos : 0 < U z := by
        dsimp [U]
        exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hbase : Tendsto (fun delta : ℝ => U z+delta)
          (𝓝[>] (0:ℝ)) (𝓝 (U z)) := by
        simpa only [add_zero] using tendsto_const_nhds.add hδ
      have hpowG := (Real.continuousAt_rpow_const (U z) (epsilon-1)
        (Or.inl (ne_of_gt hUpos))).tendsto.comp hbase
      have hpowD := (Real.continuousAt_rpow_const (U z) epsilon
        (Or.inl (ne_of_gt hUpos))).tendsto.comp hbase
      have hcoefG : Tendsto (fun delta =>
          HδcoefG delta z) (𝓝[>] (0:ℝ)) (𝓝 (H0coefG z)) := by
        dsimp [HδcoefG,H0coefG]
        exact (tendsto_const_nhds.mul hpowG).mul tendsto_const_nhds
      have hcoefD : Tendsto (fun delta =>
          HδcoefD delta z) (𝓝[>] (0:ℝ)) (𝓝 (H0coefD z)) := by
        dsimp [HδcoefD,H0coefD]
        exact (tendsto_const_nhds.mul hpowD).mul tendsto_const_nhds
      change Tendsto (fun delta => HδcoefG delta z • G z +
          HδcoefD delta z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)
        (𝓝[>] (0:ℝ))
        (𝓝 (H0coefG z • G z +
          H0coefD z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z))
      exact (hcoefG.smul_const (G z)).add
        (hcoefD.smul_const (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z))
  have hHstrong : Tendsto (fun delta =>
      eLpNorm (fun z =>
        (epsilon*(v z+delta)^(epsilon-1)*phi z^p.val) • G z +
          (p.val*coldPowerCutoff epsilon delta (v z)*phi z^(p.val-1)) •
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z -
        ((epsilon*v z^(epsilon-1)*phi z^p.val) • G z+
          (p.val*v z^epsilon*phi z^(p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z))
        p.q μ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have heq : (fun delta => eLpNorm (fun z =>
        (epsilon*(v z+delta)^(epsilon-1)*phi z^p.val) • G z+
          (p.val*coldPowerCutoff epsilon delta (v z)*phi z^(p.val-1)) •
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z-
        ((epsilon*v z^(epsilon-1)*phi z^p.val) • G z+
          (p.val*v z^epsilon*phi z^(p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z))
        p.q μ) =ᶠ[𝓝[>] (0:ℝ)]
        (fun delta => eLpNorm (fun z => Hdc delta z-H0c z) p.q μ) := by
      filter_upwards [self_mem_nhdsWithin] with delta hdelta
      have hEq : (fun z =>
          (epsilon*(v z+delta)^(epsilon-1)*phi z^p.val) • G z+
            (p.val*coldPowerCutoff epsilon delta (v z)*phi z^(p.val-1)) •
              PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z-
          ((epsilon*v z^(epsilon-1)*phi z^p.val) • G z+
            (p.val*v z^epsilon*phi z^(p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z))
          =ᵐ[μ] (fun z => Hdc delta z-H0c z) :=
        (hHdeq delta hdelta).symm.sub hH0eq.symm
      exact eLpNorm_congr_ae hEq
    exact Tendsto.congr' heq.symm hHstrongC
  have hPairLimit := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_dual_inner_of_eLpNorm p hflux hH0
    (by
      filter_upwards [self_mem_nhdsWithin] with delta hdelta
      exact ⟨hflux,hHdMem delta hdelta⟩)
    (by simpa only [sub_self, eLpNorm_zero'] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞))
        (𝓝[>] (0:ℝ)) (𝓝 0)))
    hHstrong
  refine ⟨hH0, hI0, ?_, hHstrong, hPairLimit, ?_, ?_⟩
  · intro delta hdelta
    exact ⟨hHdMem delta hdelta, hHdInt delta hdelta⟩
  · obtain ⟨q, Cq, hqLip, hq01, hqEq⟩ :=
      Wiener.LocalEnergy.Degenerate.cold_HC08_clamp_power p hphiLip hphi01
    let w : PParabolic.Space n × ℝ → ℝ :=
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y ^ p.val)
    have hWae : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q =ᵐ[μ] w := by
      filter_upwards [ae_restrict_mem hQmeas] with z hz
      have htime : z.2 ∈ Ioo a b :=
        ⟨lt_trans hac hz.2.1, lt_trans hz.2.2 hdb⟩
      exact (Wiener.LocalEnergy.Degenerate.cold_HC08_strip_derivatives_eq_on_open hD
        (fun x hx t ht => hqEq x hx t ht) z
        (hED (subset_closure hz.1)) htime).2.2
    have hqGrad := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_first_partials_lipschitz hqLip μ
    have hw0 : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q) μ :=
      hqGrad.1.integrable (by simp : 1 ≤ (∞ : ℝ≥0∞))
    have hw : Integrable w μ := by
      dsimp [w]
      exact hw0.congr hWae
    have hMeas : ∀ᶠ delta in 𝓝[>] (0:ℝ),
        AEStronglyMeasurable
          (fun z => coldPowerPrimitive epsilon delta (v z)*w z) μ := by
      filter_upwards [self_mem_nhdsWithin] with delta hdelta
      have hprof := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_regularized_test_profile epsilon delta
        he0 he1 hdelta
      have hFcont : Continuous (coldPowerPrimitive epsilon delta) := by
        apply continuous_iff_continuousAt.mpr
        intro r
        exact (hprof.2.2.2.2.1 r).continuousAt
      exact (hFcont.comp_aestronglyMeasurable hVsm).mul
        hw.aestronglyMeasurable
    have hlimit := Wiener.LocalEnergy.Degenerate.cold_HC08_weighted_primitive_integral_limit
      epsilon L he0 he1 v w hw hVrange hMeas
    simpa only [μ, w] using hlimit
  · intro t ht
    obtain ⟨Lsource, hboundSource⟩ := hbound
    have hsliceRange := Wiener.LocalEnergy.Degenerate.cold_HC08_range_on_each_slice hE hEb hEc hED
      hpath hboundSource t ht
    have hsliceMem := hpath E hE hEc hED t ht |>.1
    let : IsFiniteMeasure (volume.restrict E) := Wiener.LocalEnergy.Degenerate.cold_HC08_spatial_finite hEb
    obtain ⟨q, Cq, hqLip, hq01, hqEq⟩ :=
      Wiener.LocalEnergy.Degenerate.cold_HC08_clamp_power p hphiLip hphi01
    let w : PParabolic.Space n → ℝ := fun x => q (x,t)
    have hsliceCont : Continuous (fun x : PParabolic.Space n => (x,t)) :=
      continuous_id.prodMk continuous_const
    have hwsm : AEStronglyMeasurable w (volume.restrict E) := by
      exact (hqLip.continuous.comp hsliceCont).aestronglyMeasurable
    have hwint : Integrable w (volume.restrict E) := by
      apply Integrable.mono' (integrable_const (1:ℝ)) hwsm
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hq01 (x,t)).1]
      exact (hq01 (x,t)).2
    have hMeas : ∀ᶠ delta in 𝓝[>] (0:ℝ),
        AEStronglyMeasurable
          (fun x => coldPowerPrimitive epsilon delta (v (x,t))*w x)
          (volume.restrict E) := by
      filter_upwards [self_mem_nhdsWithin] with delta hdelta
      have hprof := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_regularized_test_profile epsilon delta
        he0 he1 hdelta
      have hFcont : Continuous (coldPowerPrimitive epsilon delta) := by
        apply continuous_iff_continuousAt.mpr
        intro r
        exact (hprof.2.2.2.2.1 r).continuousAt
      have hvsm : AEStronglyMeasurable (fun x => v (x,t))
          (volume.restrict E) := hsliceMem.aestronglyMeasurable
      exact (hFcont.comp_aestronglyMeasurable hvsm).mul
        hwsm
    have hlim := Wiener.LocalEnergy.Degenerate.cold_HC08_weighted_primitive_integral_limit
      epsilon Lsource he0 he1 (fun x => v (x,t)) w hwint hsliceRange hMeas
    have htargetW : ∀ x ∈ E, w x = (phi (x,t))^p.val := by
      intro x hx
      exact hqEq x (hED (subset_closure hx)) t ⟨ht.1, ht.2.le⟩
    have hsourceEq : (fun delta => ∫ x in E,
        coldPowerPrimitive epsilon delta (v (x,t))*(phi (x,t))^p.val) =ᶠ[𝓝[>] (0:ℝ)]
        (fun delta => ∫ x, coldPowerPrimitive epsilon delta (v (x,t))*w x
          ∂volume.restrict E) := by
      filter_upwards with delta
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hE.measurableSet] with x hx
      rw [htargetW x hx]
    have hlimitEq : (∫ x, v (x,t)^(1+epsilon)/(1+epsilon)*w x
        ∂volume.restrict E) =
        (∫ x in E, v (x,t)^(1+epsilon)/(1+epsilon)*(phi (x,t))^p.val) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hE.measurableSet] with x hx
      rw [htargetW x hx]
    have hlimitTarget := Tendsto.congr' hsourceEq.symm hlim
    rw [hlimitEq] at hlimitTarget
    have hTargetInt : IntegrableOn
        (fun x => v (x,t)^(1+epsilon)*(phi (x,t))^p.val) E volume := by
      let L' : ℝ := max Lsource 1
      let C : ℝ := (L')^(1+epsilon)
      have hL' : 1 ≤ L' := le_max_right _ _
      have hbase : 0 ≤ L' := le_trans (by norm_num) hL'
      have hC : 0 ≤ C := Real.rpow_nonneg hbase _
      let g : PParabolic.Space n → ℝ := fun x =>
        (max (v (x,t)) 1)^(1+epsilon) * q (x,t)
      have hgsm : AEStronglyMeasurable g (volume.restrict E) := by
        have hvsm : AEStronglyMeasurable (fun x => v (x,t))
            (volume.restrict E) := hsliceMem.aestronglyMeasurable
        have hpowcont := Wiener.LocalEnergy.Degenerate.cold_HC08_positive_clamped_rpow_continuous (1+epsilon)
        exact (hpowcont.comp_aestronglyMeasurable hvsm).mul hwsm
      have hgbound : ∀ᵐ x ∂volume.restrict E, ‖g x‖ ≤ C := by
        filter_upwards [hsliceRange] with x hx
        have hvL : max (v (x,t)) 1 ≤ L' :=
          max_le (hx.2.trans (le_max_left _ _)) (le_max_right _ _)
        have hpownonneg : 0 ≤ (max (v (x,t)) 1)^(1+epsilon) :=
          Real.rpow_nonneg (le_trans (by norm_num) (le_max_right _ _)) _
        have hq := hq01 (x,t)
        have hmul := mul_le_of_le_one_right hpownonneg hq.2
        have hpowL : (max (v (x,t)) 1)^(1+epsilon) ≤ C := by
          dsimp [C]
          exact Real.rpow_le_rpow (le_trans (by norm_num) (le_max_right _ _))
            hvL (by linarith : 0 ≤ 1+epsilon)
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg hpownonneg hq.1)]
        exact hmul.trans hpowL
      have hgint : Integrable g (volume.restrict E) := by
        apply (integrable_const C).mono' hgsm
        filter_upwards [hgbound] with x hx
        simpa only [Real.norm_eq_abs, abs_of_nonneg hC] using hx
      have hgeq : g =ᵐ[volume.restrict E]
          (fun x => v (x,t)^(1+epsilon)*(phi (x,t))^p.val) := by
        filter_upwards [hsliceRange, ae_restrict_mem hE.measurableSet] with x hx hxE
        have hq := hqEq x (hED (subset_closure hxE)) t
          ⟨ht.1, ht.2.le⟩
        change (max (v (x,t)) 1)^(1+epsilon)*q (x,t) = _
        rw [max_eq_left hx.1, hq]
      exact hgint.congr hgeq
    exact ⟨hTargetInt, hlimitTarget⟩

end Wiener.LocalEnergy.Degenerate
