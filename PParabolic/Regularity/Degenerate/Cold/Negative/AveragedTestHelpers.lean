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
import PParabolic.Equation.Weak.ForcedEnergyEquation
public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Degenerate

local notation3 "coldPowerCutoff" => (fun (epsilon delta r : ℝ) => (max r 0+delta)^epsilon)
local notation3 "coldPowerPrimitive" => (fun (epsilon delta r : ℝ) => ∫ s in (0 : ℝ)..r, (max s 0+delta)^epsilon)
local notation3 "coldLocalL2Path" => (fun {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) =>
  ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) → closure E ⊆ D →
    ∀ t ∈ Ico a b,
      MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
      Tendsto (fun tau => eLpNorm (fun x => v (x,tau)-v (x,t)) 2
        (volume.restrict E)) (𝓝[Ico a b] t) (𝓝 0))

private theorem cold_spatial_lipschitz_weak {n : ℕ} {E : Set (PParabolic.Space n)}
    {q : PParabolic.Space n → ℝ} {L : ℝ≥0} (hq : LipschitzWith L q) :
    PParabolic.FunctionSpaces.HasWeakGradientOn E q (fun x i => fderiv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
  intro i ψ hψ hcψ hsψ
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcψ hψ (by simp)
  have hi := hq.integral_lineDeriv_mul_eq (μ := (volume : Measure (PParabolic.Space n)))
    hC hcψ (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hl : (∫ x, lineDeriv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i)*ψ x) =
      ∫ x, fderiv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i)*ψ x := by
    apply integral_congr_ae
    filter_upwards [hq.ae_differentiableAt (μ := (volume : Measure (PParabolic.Space n)))] with x hx
    rw [hx.lineDeriv_eq_fderiv]
  have hr : (∫ x, lineDeriv ℝ ψ x (-PParabolic.FunctionSpaces.Internal.basisVec i)*q x) =
      -(∫ x, q x*fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    rw [(hψ.differentiable (by simp) x).lineDeriv_eq_fderiv,map_neg]
    ring
  rw [hl,hr] at hi
  have heq : (∫ x, q x*fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      -(∫ x, fderiv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i)*ψ x) := by linarith only [hi]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport
      (fun hy => hx (hsψ (tsupport_fderiv_apply_subset ℝ _ hy))),mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (hsψ hy)),mul_zero])]
  exact heq

private theorem cold_lipschitz_spatial_sections {n : ℕ} {E : Set (PParabolic.Space n)}
    {a b : ℝ} {q : PParabolic.Space n × ℝ → ℝ} {L : ℝ≥0} (hq : LipschitzWith L q) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      PParabolic.FunctionSpaces.HasWeakGradientOn E (fun x => q (x,t))
        (fun x i => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q (x,t) i) := by
  let : (volume : Measure (PParabolic.Space n × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hj : ∀ᵐ y ∂(volume.restrict E).prod (volume.restrict (Ioo a b)),
      DifferentiableAt ℝ q y :=
    (hq.ae_differentiableAt (μ := (volume : Measure (PParabolic.Space n × ℝ)))).filter_mono
      (ae_mono (show (volume.restrict E).prod (volume.restrict (Ioo a b)) ≤
          (volume : Measure (PParabolic.Space n × ℝ)) from by
        rw [Measure.volume_eq_prod]
        exact Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))
  filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hj] with t ht
  have hqt : LipschitzWith L (fun x => q (x,t)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg)] using hq.dist_le_mul (x,t) (y,t)
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (cold_spatial_lipschitz_weak (E := E) hqt)) EventuallyEq.rfl)
  intro i
  filter_upwards [ht] with x hx
  have hd := hx.hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x))
  simp only [Function.comp_def,id_eq] at hd
  change fderiv ℝ (fun x => q (x,t)) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
    fderiv ℝ q (x,t) (PParabolic.FunctionSpaces.Internal.basisVec i,0)
  rw [hd.fderiv]
  rfl

private theorem cold_composition_energy {n : ℕ} (p : PParabolic.Exponent)
    {E : Set (PParabolic.Space n)} (hE : IsOpen E) (hb : Bornology.IsBounded E)
    {a b : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (he : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a b V G) {T : ℝ → ℝ}
    (hT : ContDiff ℝ 1 T) {A : ℝ} (hA : ∀ r, |deriv T r| ≤ A) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a b (fun z => T (V z))
      (fun z => deriv T (V z) • G z) := by
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict E).prod (volume.restrict (Ioo a b))))
  refine ⟨PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp he.value_memLp hT hA,
    PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound he.value_memLp.aestronglyMeasurable he.gradient_memLp hT hA,?_⟩
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p he.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p he.gradient_memLp,he.weakGradient] with t hv hg hw
  let u : PParabolic.FunctionSpaces.W1pFunction E p.q :=
    { toFun := fun x => V (x,t)
      grad := fun x i => G (x,t) i
      memLp := hv
      gradMemLp := fun i => hg.eval_piLp i
      hasWeakGradient := hw }
  exact PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.local_weakGradient_comp p hE hb u hT hA

private theorem cold_lipschitz_product_energy {n : ℕ} (p : PParabolic.Exponent)
    {E : Set (PParabolic.Space n)} (hE : IsOpen E) (hb : Bornology.IsBounded E)
    {a b : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (he : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a b V G)
    {q : PParabolic.Space n × ℝ → ℝ} {L : ℝ≥0} (hq : LipschitzWith L q)
    (hq01 : ∀ z, 0 ≤ q z ∧ q z ≤ 1) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a b (fun z => q z*V z)
      (fun z => q z • G z + V z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q z) := by
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a b
  have hqm : MemLp q ∞ μ := memLp_top_of_bound hq.continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hq01 z).1]; exact (hq01 z).2)
  have hgm := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_first_partials_lipschitz hq μ).2
  refine ⟨hqm.mul he.value_memLp,
    (hqm.smul he.gradient_memLp).add (he.value_memLp.smul hgm),?_⟩
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p he.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p he.gradient_memLp,he.weakGradient,
    cold_lipschitz_spatial_sections (E := E) (a := a) (b := b) hq] with t hv hg hw hqw
  have hqv : MemLp (fun x => q (x,t)) ∞ (volume.restrict E) :=
    memLp_top_of_bound (hq.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hq01 (x,t)).1]; exact (hq01 (x,t)).2)
  have hqg (i : Fin n) : MemLp (fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q (x,t) i) ∞
      (volume.restrict E) := by
    apply memLp_top_of_bound
      ((measurable_fderiv_apply_const ℝ q (PParabolic.FunctionSpaces.Internal.basisVec i,0)).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable ((L:ℝ)*‖(PParabolic.FunctionSpaces.Internal.basisVec i,(0:ℝ))‖)
    filter_upwards with x
    exact ((fderiv ℝ q (x,t)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hq) (norm_nonneg _))
  let qt : PParabolic.FunctionSpaces.W1pFunction E ∞ :=
    { toFun := fun x => q (x,t)
      grad := fun x i => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q (x,t) i
      memLp := hqv
      gradMemLp := hqg
      hasWeakGradient := hqw }
  let u : PParabolic.FunctionSpaces.W1pFunction E p.q :=
    { toFun := fun x => V (x,t)
      grad := fun x i => G (x,t) i
      memLp := hv
      gradMemLp := fun i => hg.eval_piLp i
      hasWeakGradient := hw }
  exact PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.weakGradient_mul_w1infty p hE qt u

private theorem cold_compact_energy_dirichlet_profile {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {E K : Set (PParabolic.Space n)} (hE : IsOpen E)
    (hb : Bornology.IsBounded E) (hK : IsCompact K) (hKE : K ⊆ E)
    {a b : ℝ} {W : PParabolic.Space n × ℝ → ℝ} {H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (he : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a b W H)
    (hs : ∀ t ∈ Ioo a b, ∀ x ∉ K, W (x,t) = 0) :
    ∃ Z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.DirichletSpace hn p hE hb,
      MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (Z t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E] (fun x => W (x,t.val)) ∧
        (Z t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E] (fun x => H (x,t.val)) := by
  obtain ⟨χ,hχ,hcχ,hsχ,_,hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hE hKE
  have hχ1 : ∀ x ∈ K, χ x = 1 := fun x hx => subset_of_mem_nhdsSet hχone hx
  obtain ⟨z,hz,hshare⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := he) hE hb)
  let M := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier (p := p) (ho := hE) hn hb χ
    (hχ.of_le (by simp)) hcχ hsχ
  let Z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.DirichletSpace hn p hE hb := fun t => M (z t.val)
  have hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    M.comp_memLp' (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hz)
  have hshareT := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hshare
  have hclass : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (Z t) = z t.val := by
    filter_upwards [hshareT] with t ht
    apply PParabolic.Sobolev.value_injective p hE
    apply Lp.ext
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae hn hb χ
      (hχ.of_le (by simp)) hcχ hsχ (z t.val), ht.1] with x hcut hx
    change (Z t).scalarLp x = (z t.val).val.fst x
    change (Z t).scalarLp x = χ x*(z t.val).val.fst x at hcut
    rw [hcut]
    by_cases hxK : x ∈ K
    · rw [hχ1 x hxK,one_mul]
    · rw [hx,hs t.val t.property x hxK,mul_zero]
  refine ⟨Z,hZ,?_⟩
  filter_upwards [hclass,hshareT] with t ht hst
  have hv := congrArg (fun z : PParabolic.Sobolev p hE => z.val.fst) ht
  have hg := congrArg (fun z : PParabolic.Sobolev p hE => z.val.snd) ht
  change (Z t).scalarLp = (z t.val).val.fst at hv
  change (Z t).gradientLp = (z t.val).val.snd at hg
  rw [hv,hg]
  exact hst

private theorem cold_l2_average_continuous (μ : Measure ℝ)
    [IsFiniteMeasure μ] [NullSingletonClass μ] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq : q = 2) (h : ℝ) (hh : 0 < h) :
    Continuous (fun y : Lp ℝ q μ × ℝ =>
      h⁻¹ * ∫ s in Ioc y.2 (y.2+h), y.1 s ∂μ) := by
  subst q
  let C : ℝ := |h⁻¹| *‖Lp.const 2 μ (1 : ℝ)‖
  have hC : 0 ≤ C := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  apply continuous_prod_of_continuous_lipschitzWith _ ⟨C,hC⟩
  · intro f
    have hi : Integrable (f : ℝ → ℝ) μ := (Lp.memLp f).integrable (by norm_num)
    have hP := hi.continuous_primitive (0 : ℝ)
    have heq (t : ℝ) : (∫ s in Ioc t (t+h), f s ∂μ) =
        (∫ s in (0 : ℝ)..t+h, f s ∂μ) - ∫ s in (0 : ℝ)..t, f s ∂μ := by
      rw [← intervalIntegral.integral_of_le (le_add_of_nonneg_right hh.le)]
      exact (intervalIntegral.integral_interval_sub_left hi.intervalIntegrable
        hi.intervalIntegrable).symm
    simp_rw [heq]
    exact ((hP.comp (continuous_id.add continuous_const)).sub hP).const_mul _
  · intro t
    let k : Lp ℝ 2 μ := indicatorConstLp (s := Ioc t (t+h)) 2 measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)
    have hk : ‖k‖ ≤ ‖Lp.const 2 μ (1 : ℝ)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [indicatorConstLp_coeFn (s := Ioc t (t+h)) (p := (2 : ℝ≥0∞))
        (μ := μ) (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
        Lp.coeFn_const 2 μ (1 : ℝ)] with s hs hc
      change ‖k s‖ ≤ ‖Lp.const 2 μ (1 : ℝ) s‖
      rw [hc]
      change ‖(indicatorConstLp (s := Ioc t (t+h)) 2 measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) :
        Lp ℝ 2 μ) s‖ ≤ ‖(1 : ℝ)‖
      rw [hs]
      by_cases hst : s ∈ Ioc t (t+h)
      · rw [indicator_of_mem hst]
      · rw [indicator_of_notMem hst,norm_zero]
        exact norm_nonneg _
    have hmean (f : Lp ℝ 2 μ) : (∫ s in Ioc t (t+h), f s ∂μ) = inner ℝ k f := by
      simpa only [k,RCLike.inner_apply,conj_trivial,one_mul,mul_one] using
        (L2.inner_indicatorConstLp_eq_setIntegral_inner (s := Ioc t (t+h)) ℝ f measurableSet_Ioc
          (1 : ℝ) (measure_ne_top _ _)).symm
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [hmean f,hmean g,Real.dist_eq,dist_eq_norm]
    change |h⁻¹*inner ℝ k f-h⁻¹*inner ℝ k g| ≤ C*‖f-g‖
    rw [← mul_sub,← inner_sub_right,abs_mul]
    calc
      _ ≤ |h⁻¹| *(‖k‖*‖f-g‖) := mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) k (f-g)) (abs_nonneg _)
      _ ≤ |h⁻¹| *(‖Lp.const 2 μ (1 : ℝ)‖*‖f-g‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (norm_nonneg _)) (abs_nonneg _)
      _ = C*‖f-g‖ := by dsimp only [C]; ring

private theorem cold_moving_average_set_integral (f : ℝ → ℝ)
    {h : ℝ} (hh : 0 ≤ h) (t : ℝ) :
    PParabolic.Analysis.Internal.movingTimeAverage h f t = h⁻¹ * ∫ s in Ioc t (t+h), f s := by
  unfold PParabolic.Analysis.Internal.movingTimeAverage
  rw [← intervalIntegral.integral_of_le hh,
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hh)]
  congr 1
  simpa only [add_zero] using
    (intervalIntegral.integral_comp_add_left f t (a := 0) (b := h))

private theorem cold_source_primitive_chain {n : ℕ} {E : Set (PParabolic.Space n)}
    (hb : Bornology.IsBounded E) {a b h : ℝ} (hh : 0 < h)
    {V : PParabolic.Space n × ℝ → ℝ} (he : MemLp V 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a b))
    {F N : ℝ → ℝ} (hF : ∀ r, HasDerivAt F (N r) r) (hN : Continuous N) :
    let v0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b V
    let u := fun z : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v0 (z.1,t)) z.2
    let A := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v0
    ∀ᵐ z ∂(volume.restrict E).prod volume,
      deriv (fun t => F (u (z.1,t))) z.2 = A z*N (u z) := by
  let μ : Measure (PParabolic.Space n) := volume.restrict E
  let ν : Measure ℝ := volume.restrict (Ioo a b)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a b) := inferInstanceAs (IsFiniteMeasure (μ.prod ν))
  let p2 : PParabolic.Exponent := ⟨2,by norm_num⟩
  have hp2 : p2.q = 2 := by norm_num [p2,PParabolic.Exponent.q]
  let v0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b V
  let u := fun z : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v0 (z.1,t)) z.2
  let A := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v0
  have hswap : MemLp (fun z : ℝ × PParabolic.Space n => V (z.2,z.1)) p2.q (ν.prod μ) := by
    rw [hp2]
    exact he.comp_measurePreserving (Measure.measurePreserving_swap (μ := ν) (ν := μ))
  obtain ⟨Z,hZ,hZs⟩ := PParabolic.Analysis.Internal.exists_lp_sections (μ := ν) (ν := μ) p2
    (fun z : ℝ × PParabolic.Space n => V (z.2,z.1)) hswap
  borelize ↥(Lp ℝ p2.q ν)
  let av := fun (f : Lp ℝ p2.q ν) (t : ℝ) => h⁻¹ * ∫ s in Ioc t (t+h), f s ∂ν
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun r => (hF r).continuousAt
  have hparam : Continuous (fun z : Lp ℝ p2.q ν × ℝ => F (av z.1 z.2)) :=
    hFc.comp (cold_l2_average_continuous ν p2.q hp2 h hh)
  let D := fun z : PParabolic.Space n × ℝ => deriv (fun t => F (av (Z z.1) t)) z.2
  let R := fun z : PParabolic.Space n × ℝ => A z*N (u z)
  have hDm : AEStronglyMeasurable D (μ.prod volume) := by
    have hm := measurable_deriv_with_param (f := fun f t => F (av f t)) hparam
    exact (hm.comp_aemeasurable
      ((hZ.aestronglyMeasurable.comp_fst).prodMk measurable_snd.aestronglyMeasurable).aemeasurable).aestronglyMeasurable
  have hv0 : MemLp v0 2 (μ.prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V he
  have hu0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage μ p2
    (by simpa only [hp2] using hv0) hh
  rw [hp2] at hu0
  have hAm : MemLp A 2 (μ.prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient hv0 h
  have hRm : AEStronglyMeasurable R (μ.prod volume) :=
    hAm.aestronglyMeasurable.mul (hN.comp_aestronglyMeasurable hu0.aestronglyMeasurable)
  have hv0i : Integrable v0 (μ.prod volume) := by
    apply memLp_one_iff_integrable.mp
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V
      (memLp_one_iff_integrable.mpr (he.integrable (by norm_num)))
  have hav (x : PParabolic.Space n)
      (hx : (Z x : ℝ → ℝ) =ᵐ[ν] fun t => V (x,t)) (t : ℝ) :
      av (Z x) t = u (x,t) := by
    have hv0x : (fun s => v0 (x,s)) = (Ioo a b).indicator (fun s => V (x,s)) := by
      funext s
      by_cases hs : s ∈ Ioo a b
      · simp only [v0,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,
          indicator_of_mem (show (x,s) ∈ univ ×ˢ Ioo a b from ⟨mem_univ _,hs⟩),
          indicator_of_mem hs]
      · simp only [v0,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,
          indicator_of_notMem (show (x,s) ∉ univ ×ˢ Ioo a b from fun ht => hs ht.2),
          indicator_of_notMem hs]
    change h⁻¹ * (∫ s in Ioc t (t+h), Z x s ∂ν) = PParabolic.Analysis.Internal.movingTimeAverage h (fun s => v0 (x,s)) t
    rw [cold_moving_average_set_integral _ hh.le t,hv0x]
    congr 1
    calc
      _ = ∫ s in Ioc t (t+h), V (x,s) ∂ν :=
        integral_congr_ae (hx.filter_mono (ae_mono Measure.restrict_le_self))
      _ = _ := by
        rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo]
        change (∫ s, V (x,s) ∂(volume.restrict (Ioo a b)).restrict (Ioc t (t+h))) = _
        rw [Measure.restrict_restrict measurableSet_Ioc,inter_comm]
  have hsec : ∀ᵐ x ∂μ, ∀ᵐ t ∂volume, D (x,t) = R (x,t) := by
    filter_upwards [hZs,hv0i.prod_right_ae] with x hx hxi
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ae_hasDerivAt_movingTimeAverage hxi.locallyIntegrable hh] with t ht
    have hd := (hF (u (x,t))).comp t ht
    have heq : (fun s => F (av (Z x) s)) = fun s => F (u (x,s)) :=
      funext fun s => congrArg F (hav x hx s)
    change deriv (fun s => F (av (Z x) s)) t = A (x,t)*N (u (x,t))
    rw [heq]
    have hd' : deriv (fun s => F (u (x,s))) t =
        N (u (x,t))*(h⁻¹*(v0 (x,t+h)-v0 (x,t))) := by
      simpa only [Function.comp_def,smul_eq_mul,u] using hd.deriv
    rw [hd']
    dsimp only [A,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient]
    ring
  have heqSwap := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
    (hDm.comp_measurePreserving (Measure.measurePreserving_swap (μ := volume) (ν := μ)))
    (hRm.comp_measurePreserving (Measure.measurePreserving_swap (μ := volume) (ν := μ))) hsec
  have heq := (Measure.measurePreserving_swap (μ := μ) (ν := volume)).quasiMeasurePreserving.ae heqSwap
  have hfull : ∀ᵐ x ∂μ, ∀ t, av (Z x) t = u (x,t) :=
    hZs.mono fun x hx t => hav x hx t
  have hfullprod := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure ℝ))).ae hfull
  filter_upwards [heq,hfullprod] with z hz hzx
  have hf : (fun t => F (u (z.1,t))) = fun t => F (av (Z z.1) t) :=
    funext fun t => congrArg F (hzx t).symm
  change deriv (fun t => F (u (z.1,t))) z.2 = R z
  rw [hf]
  exact hz

private theorem cold_source_primitive_time {n : ℕ} (p : PParabolic.Exponent)
    {E : Set (PParabolic.Space n)} (hb : Bornology.IsBounded E)
    {a b c d h : ℝ} (hcd : c ≤ d) (hh : 0 < h)
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (he : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a b V G)
    {F N : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hN : Continuous N)
    (hFN : ∀ r, deriv F r = N r) {C : ℝ} (hNb : ∀ r, |N r| ≤ C)
    {q : PParabolic.Space n × ℝ → ℝ} {L : ℝ≥0} (hq : LipschitzWith L q)
    (hq01 : ∀ z, 0 ≤ q z ∧ q z ≤ 1) :
    let v0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b V
    let u := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b V
    let A := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v0
    let T := fun z => A z*N (u z)*q z
    let P := fun z => F (u z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z
    Integrable T (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E c d) ∧
    Integrable P (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E c d) ∧
    (∀ t, Integrable (fun x => F (u (x,t))*q (x,t)) (volume.restrict E)) ∧
    (∫ z, T z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E c d) =
      (∫ x in E, F (u (x,d))*q (x,d)) -
      (∫ x in E, F (u (x,c))*q (x,c)) -
      (∫ z, P z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E c d) := by
  let μ := volume.restrict E
  let ν := volume.restrict (Ioo c d)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict E).prod (volume.restrict (Ioo a b))))
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E c d) := inferInstanceAs
    (IsFiniteMeasure (μ.prod ν))
  let v0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b V
  let u := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b V
  let A := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v0
  let T := fun z => A z*N (u z)*q z
  let P := fun z => F (u z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z
  have hFbd : ∀ r, |deriv F r| ≤ C := fun r => (hFN r) ▸ hNb r
  have hvi : Integrable v0 (μ.prod volume) := memLp_one_iff_integrable.mp
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V
      (memLp_one_iff_integrable.mpr (he.value_memLp.integrable p.q_one_lt.le)))
  have hAi : Integrable A (μ.prod volume) := memLp_one_iff_integrable.mp
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient (memLp_one_iff_integrable.mpr hvi) h)
  have havg := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hb he hh c d
  have hNm : MemLp (fun z => N (u z)) ∞ (μ.prod ν) :=
    memLp_top_of_bound (hN.comp_aestronglyMeasurable havg.value_memLp.aestronglyMeasurable) C
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hNb (u z))
  have hqm : MemLp q ∞ (μ.prod ν) := memLp_top_of_bound hq.continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hq01 z).1]; exact (hq01 z).2)
  have hdqm := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_first_partials_lipschitz hq (μ.prod ν)).1
  have hTi : Integrable T (μ.prod ν) := by
    have ha : Integrable A (μ.prod ν) := hAi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    have han : Integrable (fun z => A z*N (u z)) (μ.prod ν) := by
      apply (ha.smul_of_top_right hNm).congr
      filter_upwards with z
      exact mul_comm _ _
    apply (han.smul_of_top_right hqm).congr
    filter_upwards with z
    exact mul_comm _ _
  have hFu : Integrable (fun z => F (u z)) (μ.prod ν) :=
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp havg.value_memLp hF hFbd).integrable p.q_one_lt.le
  have hPi : Integrable P (μ.prod ν) := by
    apply (hFu.smul_of_top_right hdqm).congr
    filter_upwards with z
    exact mul_comm _ _
  have hend (t : ℝ) : Integrable (fun x => F (u (x,t))*q (x,t)) μ := by
    have hft : Integrable (fun x => F (u (x,t))) μ := memLp_one_iff_integrable.mp
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp (memLp_one_iff_integrable.mpr
        ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_averagedValue_section (hE := he) hb h t))) hF hFbd)
    have hqt : MemLp (fun x => q (x,t)) ∞ μ := memLp_top_of_bound
      (hq.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hq01 (x,t)).1]; exact (hq01 (x,t)).2)
    apply (hft.smul_of_top_right hqt).congr
    filter_upwards with x
    exact mul_comm _ _
  refine ⟨hTi,hPi,hend,?_⟩
  have hscalar : ∀ᵐ x ∂μ,
      (∫ t in Ioo c d, T (x,t)) = F (u (x,d))*q (x,d)-F (u (x,c))*q (x,c)-
        ∫ t in Ioo c d, P (x,t) := by
    filter_upwards [hvi.prod_right_ae,PParabolic.Equation.Internal.LocalEnergy.Weak.ae_deriv_lipschitz_time_section hq E] with x hx hder
    have hqx : AbsolutelyContinuousOnInterval (fun t => q (x,t)) c d :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_time_section hq x).lipschitzOnWith.absolutelyContinuousOnInterval
    have hi := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.integral_steklov_nonlinear_time hx.locallyIntegrable hF hh hqx
    have hdi : (∫ t in c..d, F (PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v0 (x,t)) t)*
        deriv (fun s => q (x,s)) t) =
        ∫ t in c..d, F (PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v0 (x,t)) t)*
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hder] with t ht _
      rw [ht]
    rw [hdi] at hi
    simp only [hFN,intervalIntegral.integral_of_le hcd,
      ← restrict_Ioo_eq_restrict_Ioc] at hi
    exact hi
  change (∫ z, T z ∂μ.prod ν) = (∫ x, F (u (x,d))*q (x,d) ∂μ)-
    (∫ x, F (u (x,c))*q (x,c) ∂μ)-(∫ z, P z ∂μ.prod ν)
  rw [integral_prod _ hTi,integral_prod _ hPi]
  calc
    _ = ∫ x, F (u (x,d))*q (x,d)-F (u (x,c))*q (x,c)-
        ∫ t, P (x,t) ∂ν ∂μ := integral_congr_ae hscalar
    _ = _ := by
      have hi := integral_sub ((hend d).sub (hend c)) hPi.integral_prod_left
      have he := integral_sub (hend d) (hend c)
      simp only [Pi.sub_apply] at hi he
      rw [he] at hi
      exact hi

private theorem cold_normalized_power_cutoff {n : ℕ} (p : PParabolic.Exponent)
    {a b : ℝ} {φ : PParabolic.Space n × ℝ → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    (h01 : ∀ x t, t ∈ Icc a b → 0 ≤ φ (x,t) ∧ φ (x,t) ≤ 1) :
    ∃ (q : PParabolic.Space n × ℝ → ℝ) (C : ℝ≥0), LipschitzWith C q ∧
      (∀ z, 0 ≤ q z ∧ q z ≤ 1) ∧ ∀ x t, t ∈ Icc a b → q (x,t) = (φ (x,t))^p.val := by
  let ζ := fun z => min (max (φ z) 0) 1
  have hζ : LipschitzWith L ζ := (hφ.max_const 0).min_const 1
  have hζ01 (z : PParabolic.Space n × ℝ) : 0 ≤ ζ z ∧ ζ z ≤ 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩
  refine ⟨fun z => (ζ z)^p.val,Real.toNNReal p.val*L,
    PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_source_cutoff_power hζ hζ01 p.one_lt.le,?_,?_⟩
  · intro z
    exact ⟨Real.rpow_nonneg (hζ01 z).1 _,Real.rpow_le_one
      (hζ01 z).1 (hζ01 z).2 p.pos.le⟩
  · intro x t ht
    dsimp only [ζ]
    rw [max_eq_left (h01 x t ht).1,min_eq_left (h01 x t ht).2]

private theorem cold_strip_derivatives_eq {n : ℕ} {a b : ℝ}
    {q f : PParabolic.Space n × ℝ → ℝ}
    (he : ∀ x t, t ∈ Icc a b → q (x,t) = f (x,t))
    (z : PParabolic.Space n × ℝ) (hz : z.2 ∈ Ioo a b) :
    q z = f z ∧ PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q z = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z ∧
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z := by
  have hnear : q =ᶠ[𝓝 z] f := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show z ∈ univ ×ˢ Ioo a b from ⟨mem_univ _,hz⟩)] with y hy
    exact he y.1 y.2 ⟨hy.2.1.le,hy.2.2.le⟩
  refine ⟨he z.1 z.2 ⟨hz.1.le,hz.2.le⟩,?_,?_⟩
  · apply PiLp.ext
    intro i
    change fderiv ℝ q z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i,0)
    rw [hnear.fderiv_eq]
  · exact congrArg (fun A : (PParabolic.Space n × ℝ) →L[ℝ] ℝ => A (0,1)) hnear.fderiv_eq

private theorem cold_compact_energy_distribution {n : ℕ} (p : PParabolic.Exponent)
    {E K : Set (PParabolic.Space n)} (hE : IsOpen E) (hb : Bornology.IsBounded E)
    (hK : IsCompact K) (hKE : K ⊆ E) {a b : ℝ}
    {W : PParabolic.Space n × ℝ → ℝ} {H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (he : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a b W H)
    (hs : ∀ t ∈ Ioo a b, ∀ x ∉ K, W (x,t) = 0)
    {B : ℝ} (hB : ∀ z ∈ E ×ˢ Ioo a b, ‖W z‖ ≤ B) :
    let Q := E ×ˢ Ioo a b
    MemLp (Q.indicator W) 2 volume ∧ MemLp (Q.indicator H) p.q volume ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient (Q.indicator W) (Q.indicator H) := by
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict E).prod (volume.restrict (Ioo a b))))
  let Q := E ×ˢ Ioo a b
  have hQ : MeasurableSet Q := hE.measurableSet.prod measurableSet_Ioo
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a b = volume.restrict Q := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  have hw2 : MemLp W 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a b) := by
    apply MemLp.of_bound he.value_memLp.aestronglyMeasurable B
    rw [hμ]
    filter_upwards [ae_restrict_mem hQ] with z hz
    exact hB z hz
  have hf : MemLp (Q.indicator W) 2 volume :=
    (memLp_indicator_iff_restrict hQ.nullMeasurableSet).mpr (hμ ▸ hw2)
  have hg : MemLp (Q.indicator H) p.q volume :=
    (memLp_indicator_iff_restrict hQ.nullMeasurableSet).mpr (hμ ▸ he.gradient_memLp)
  refine ⟨hf,hg,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.spatialDistribution_of_ae_sections p hf hg ?_⟩
  have hdata : ∀ᵐ t ∂volume.restrict (Ioo a b),
      MemLp (fun x => W (x,t)) p.q (volume.restrict E) ∧
      MemLp (fun x => H (x,t)) p.q (volume.restrict E) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn E (fun x => W (x,t)) (fun x i => H (x,t) i) := by
    filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p he.value_memLp,
      PParabolic.Analysis.Internal.ae_memLp_sections p he.gradient_memLp,he.weakGradient] with t hv hg hw
    exact ⟨hv,hg,hw⟩
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hdata] with t ht
  by_cases htime : t ∈ Ioo a b
  · obtain ⟨hv,hg,hw⟩ := ht htime
    let u : PParabolic.FunctionSpaces.W1pFunction E p.q :=
      { toFun := fun x => W (x,t)
        grad := fun x i => H (x,t) i
        memLp := hv
        gradMemLp := fun i => hg.eval_piLp i
        hasWeakGradient := hw }
    have hext := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_zeroExtension p hE hK hKE u
      (Eventually.of_forall fun x hx => hs t htime x hx)
    have heval : (fun x => Q.indicator W (x,t)) = E.indicator (fun x => W (x,t)) := by
      funext x
      by_cases hx : x ∈ E
      · rw [indicator_of_mem (show (x,t) ∈ Q from ⟨hx,htime⟩),indicator_of_mem hx]
      · rw [indicator_of_notMem (show (x,t) ∉ Q from fun hh => hx hh.1),indicator_of_notMem hx]
    have hegrad (i : Fin n) : (fun x => Q.indicator H (x,t) i) =
        E.indicator (fun x => H (x,t) i) := by
      funext x
      by_cases hx : x ∈ E
      · rw [indicator_of_mem (show (x,t) ∈ Q from ⟨hx,htime⟩),indicator_of_mem hx]
      · rw [indicator_of_notMem (show (x,t) ∉ Q from fun hh => hx hh.1),
          indicator_of_notMem hx,PiLp.zero_apply]
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hext))
    · exact Eventually.of_forall fun x => (congrFun heval x).symm
    · intro i
      exact Eventually.of_forall fun x => (congrFun (hegrad i) x).symm
  · intro i ψ _ _ _
    have hnot (x : PParabolic.Space n) : (x,t) ∉ Q := fun hh => htime hh.2
    change (∫ x in univ, Q.indicator W (x,t)*fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      -(∫ x in univ, Q.indicator H (x,t) i*ψ x)
    simp only [indicator_of_notMem (hnot _),PiLp.zero_apply,zero_mul,integral_zero,neg_zero]

private theorem cold_inner_coordinates {n : ℕ} (v w : PParabolic.HilbertVec n) :
    inner ℝ v w = ∑ i, v i*w i := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply,conj_trivial]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

private theorem cold_compact_forward_test {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {V : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hv : PParabolic.IsWeakSupersolutionWith p U V G)
    {E K : Set (PParabolic.Space n)} (hE : IsOpen E) (hcE : IsCompact (closure E))
    (hK : IsCompact K) (hKE : K ⊆ E)
    {a b c d h : ℝ} (hab : a < b) (hU : closure E ×ˢ Icc a b ⊆ U)
    (hh : 0 < h) (hac : a < c) (hdhb : d+h < b)
    {W : PParabolic.Space n × ℝ → ℝ} {H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (he : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E c d W H)
    (hs : ∀ t ∈ Ioo c d, ∀ x ∉ K, W (x,t) = 0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ z ∈ E ×ˢ Ioo c d, ‖W z‖ ≤ B)
    (hW0 : ∀ z ∈ E ×ˢ Ioo c d, 0 ≤ W z) :
    let A := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b V)
    let F := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.averagedSourceFlux p a b h G
    Integrable (fun z => A z*W z) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E c d) ∧
    Integrable (fun z => inner ℝ (F z) (H z)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E c d) ∧
    0 ≤ ∫ z, A z*W z+inner ℝ (F z) (H z) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E c d := by
  let μ := (volume.restrict E).prod (volume : Measure ℝ)
  let Q := E ×ˢ Ioo c d
  let A := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b V)
  let F := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.averagedSourceFlux p a b h G
  let f := Q.indicator W
  let g := Q.indicator H
  have hbE : Bornology.IsBounded E := hcE.isBounded.subset subset_closure
  obtain ⟨hf,hg,hweak⟩ := cold_compact_energy_distribution p hE hbE hK hKE he hs hB
  have hQ : MeasurableSet Q := hE.measurableSet.prod measurableSet_Ioo
  have hμQ : μ.restrict Q = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E c d := by
    dsimp only [μ,Q,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    rw [← Measure.prod_restrict,Measure.restrict_restrict hE.measurableSet,inter_self]
  have hsupport : Function.support f ⊆ K ×ˢ Icc c d := by
    intro z hz
    have hzQ : z ∈ Q := by
      by_contra hnot
      exact hz (indicator_of_notMem hnot W)
    have hxK : z.1 ∈ K := by
      by_contra hnot
      exact hz ((indicator_of_mem hzQ W).trans (hs z.2 hzQ.2 z.1 hnot))
    exact ⟨hxK,hzQ.2.1.le,hzQ.2.2.le⟩
  have hKQ : K ×ˢ Icc c d ⊆ PParabolic.spaceTimeCylinder E a (b-h) := by
    intro z hz
    exact ⟨hKE hz.1,hac.trans_le hz.2.1,by linarith only [hz.2.2,hdhb]⟩
  have hfb : ∀ z, ‖f z‖ ≤ B := by
    intro z
    by_cases hz : z ∈ Q
    · rw [show f z = W z from indicator_of_mem hz W]
      exact hB z hz
    · rw [show f z = 0 from indicator_of_notMem hz W,norm_zero]
      exact hB0
  have hf0 : ∀ z, 0 ≤ f z := by
    intro z
    by_cases hz : z ∈ Q
    · rw [show f z = W z from indicator_of_mem hz W]
      exact hW0 z hz
    · rw [show f z = 0 from indicator_of_notMem hz W]
  obtain ⟨hAi,hFi,hpos⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.forward_bounded_test (hu := hv) E hE hcE a b hab hU h hh
    (K ×ˢ Icc c d) (hK.prod isCompact_Icc) hKQ f g hsupport hf.aestronglyMeasurable B hfb hf0 hg hweak)
  have hFg : Integrable (fun z => inner ℝ (F z) (g z)) μ := by
    apply (integrable_finsetSum Finset.univ (fun i _ => hFi i)).congr
    filter_upwards with z
    exact (cold_inner_coordinates (F z) (g z)).symm
  have hAfun : (fun z => A z*f z) = Q.indicator (fun z => A z*W z) := by
    funext z
    by_cases hz : z ∈ Q
    · rw [indicator_of_mem hz,show f z = W z from indicator_of_mem hz W]
    · rw [indicator_of_notMem hz,show f z = 0 from indicator_of_notMem hz W,mul_zero]
  have hFfun : (fun z => inner ℝ (F z) (g z)) =
      Q.indicator (fun z => inner ℝ (F z) (H z)) := by
    funext z
    by_cases hz : z ∈ Q
    · rw [indicator_of_mem hz,show g z = H z from indicator_of_mem hz H]
    · rw [indicator_of_notMem hz,show g z = 0 from indicator_of_notMem hz H,inner_zero_right]
  have hAiQ : Integrable (fun z => A z*W z) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E c d) := by
    rw [hAfun] at hAi
    rw [← hμQ]
    exact (integrable_indicator_iff hQ).mp hAi
  have hFiQ : Integrable (fun z => inner ℝ (F z) (H z)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E c d) := by
    rw [hFfun] at hFg
    rw [← hμQ]
    exact (integrable_indicator_iff hQ).mp hFg
  refine ⟨hAiQ,hFiQ,?_⟩
  have hposeq : (fun z => A z*f z+∑ i, F z i*g z i) =
      Q.indicator (fun z => A z*W z+inner ℝ (F z) (H z)) := by
    funext z
    rw [← cold_inner_coordinates,congrFun hAfun z,congrFun hFfun z]
    exact (congrFun (indicator_add Q _ _) z).symm
  change 0 ≤ ∫ z, A z*f z+∑ i, F z i*g z i ∂μ at hpos
  rw [hposeq,integral_indicator hQ,hμQ] at hpos
  exact hpos

end Wiener.LocalEnergy.Degenerate
