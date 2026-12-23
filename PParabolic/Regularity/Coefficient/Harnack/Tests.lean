/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PParabolic.Equation.Coefficient.AffineTransport
public import PParabolic.FunctionSpaces.API.DirichletDualMap
public import PParabolic.Regularity.Coefficient.Propagation.Receiver
public import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Regularity.Annular.Energy
public import PParabolic.Regularity.Power.Young
public import PParabolic.Regularity.Degenerate.MeasureToPoint.CenteredTransfer
public import PParabolic.Equation.Weak.TruncatedEnergy
public import PParabolic.Supersolutions.Majorants
public import PParabolic.Equation.Weak.Renormalized.NonlinearTest
public import PParabolic.Equation.Weak.WeakMinLimit
public import PParabolic.Equation.Weak.AveragedResidual.ForwardResidual
/-! # Coefficient nonlinear testing

Local testing for `eq:weak-harnack` in `sec:coefficient-wiener` (forthcoming revision of
arXiv:2610.26466). -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology InnerProductSpace ContDiff

namespace PParabolic.Coefficient.Harnack

/-- Two pointwise inequalities used by the power, logarithmic and mass tests. (`eq:weak-harnack`) -/
theorem ae_flux_bounds {n : ℕ} (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {μ : Measure (Space n × ℝ)} (hμ : μ ≤ volume) :
    ∀ᵐ z ∂μ, ∀ G D : HilbertVec n,
      ν * ‖G‖^p.val ≤ inner ℝ (A z G) G ∧
      |inner ℝ (A z G) D| ≤ Λ * ‖G‖^(p.val-1) * ‖D‖ := by
  filter_upwards [
    (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)).filter_mono (ae_mono hμ),
    (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)).filter_mono (ae_mono hμ)]
    with z hc hg G D
  exact ⟨hc G, (abs_real_inner_le_norm (A z G) D).trans
    (mul_le_mul_of_nonneg_right (hg G) (norm_nonneg D))⟩

/-- Hot logarithmic power test. The loss is structural and independent of the
regularizing shift, the field, and the particular gradient. (`eq:weak-harnack`) -/
theorem exists_negative_power_coefficient_flux_lower_constant (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (F G D : HilbertVec n) (v φ : ℝ),
      0 < v → 0 ≤ φ → ν * ‖G‖^p.val ≤ inner ℝ F G →
      |inner ℝ F D| ≤ Λ * ‖G‖^(p.val-1) * ‖D‖ →
      (ν/2)*v^(-p.val)*‖G‖^p.val*φ^p.val - C*‖D‖^p.val ≤
        inner ℝ F ((φ^p.val*((p.val-1)*v^(-p.val))) • G +
          (-v^(1-p.val)) • ((p.val*φ^(p.val-1)) • D)) := by
  obtain ⟨C, hC, hY⟩ :=
    Regularity.Internal.LocalEnergy.Hot.exists_negative_power_cutoff_young_constant p
  refine ⟨ν*C*(Λ/ν)^p.val, by positivity, ?_⟩
  intro n F G D v φ hv hφ hcoer hgrowth
  have hratio : 0 ≤ Λ/ν := (div_pos hΛ hν).le
  have hy := mul_le_mul_of_nonneg_left
    (hY v ‖G‖ φ ((Λ/ν)*‖D‖) hv (norm_nonneg _) hφ (mul_nonneg hratio (norm_nonneg _))) hν.le
  rw [Real.mul_rpow hratio (norm_nonneg _)] at hy
  have hleft :
      ν * (p.val * v^(1-p.val) * ‖G‖^(p.val-1) * φ^(p.val-1) * (Λ/ν*‖D‖)) =
        (v^(1-p.val)*(p.val*φ^(p.val-1))) * (Λ*‖G‖^(p.val-1)*‖D‖) := by
    have hc : ν * (Λ/ν) = Λ := mul_div_cancel₀ _ hν.ne'
    calc
      _ = (ν*(Λ/ν)) * (p.val * v^(1-p.val) * ‖G‖^(p.val-1) * φ^(p.val-1) * ‖D‖) := by ring
      _ = _ := by rw [hc]; ring
  have hright :
      ν * (1/2 * v^(-p.val)*‖G‖^p.val*φ^p.val + C*((Λ/ν)^p.val*‖D‖^p.val)) =
        (ν/2)*v^(-p.val)*‖G‖^p.val*φ^p.val + (ν*C*(Λ/ν)^p.val)*‖D‖^p.val := by ring
  rw [hleft, hright] at hy
  have hp₁ : 0 ≤ p.val - 1 := sub_nonneg.mpr p.one_lt.le
  have hcross := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hgrowth)
    (show 0 ≤ v^(1-p.val)*(p.val*φ^(p.val-1)) by positivity)
  have hc := mul_le_mul_of_nonneg_left hcoer
    (show 0 ≤ φ^p.val*((p.val-1)*v^(-p.val)) by positivity)
  have hgap := mul_nonneg (show 0 ≤ p.val - 2 by linarith)
    (show 0 ≤ ν*v^(-p.val)*‖G‖^p.val*φ^p.val by positivity)
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
  nlinarith only [hy, hcross, hc, hgap]

open Analysis.Internal (movingTimeAverage)
open Equation.Internal.LocalEnergy.Weak.AveragedResidual
  (sourceTimeExtension sourceTimeExtension_memLp forwardDifferenceQuotient)

open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testSpatialGradient testTimeDerivative)
open Equation.Internal.LocalEnergy.Weak (memLp_joint_vector_average
  movingTimeAverage_hilbertVec_coord_ae)
open Equation.Internal.LocalEnergy.Weak.Renormalized (averagedValue averagedGradient
  averaged_hasEnergyOn nonlinearValue nonlinearGradient continuous_testSpatialGradient_C1
  memLp_testSpatialGradient_C1 tsupport_spatial_section_subset hasCompactSupport_spatial_section
  fderiv_spatial_section)

open FunctionSpaces (DirichletSpace spatialMeasure smoothSpatialGradient)
open FunctionSpaces.Evolution (Time timeMeasure)
open Equation.Internal.LocalEnergy.Weak.Trace (productTest contDiff_productTest
  hasCompactSupport_productTest tsupport_productTest productTest_spatialGradient)
open Equation.Internal.LocalEnergy.Weak.AveragedResidual
  (forwardDifference_forced_residual memLp_spatialMovingTimeAverage)

open Equation.Internal.LocalEnergy.Weak.Density Analysis.Internal.SpatialLpMollification in
/-- Joint convolution approximates the bounded tests in `eq:coefficient-equation` (forthcoming
revision of arXiv:2610.26466) in the conjugate value norm and the physical gradient norm. -/
private theorem nonnegative_spatial_density_conjugate {n : ℕ} (p : Exponent)
    (Ω K : Set (Space n × ℝ)) (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (f : Space n × ℝ → ℝ) (g : Space n × ℝ → HilbertVec n)
    (hsupp : Function.support f ⊆ K) (hf2 : MemLp f 2 volume)
    (hfd : MemLp f p.dual.q volume) (hf0 : ∀ y, 0 ≤ f y)
    (hg : MemLp g p.q volume) (hweak : HasSpatialDistributionGradient f g) :
    ∃ ψ : ℕ → Space n × ℝ → ℝ,
      (∀ j, ContDiff ℝ ∞ (ψ j) ∧ HasCompactSupport (ψ j) ∧ ∀ y, 0 ≤ ψ j y) ∧
      (∀ᶠ j in atTop, tsupport (ψ j) ⊆ Ω) ∧
      Tendsto (fun j => eLpNorm (fun y => ψ j y-f y) p.dual.q volume) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun y => testSpatialGradient (ψ j) y-g y) p.q volume)
        atTop (𝓝 0) := by
  let e := spaceTimeCoordinate (n := n)
  let fc : Space (n+1) → ℝ := fun x => f (e.symm x)
  let gc : Space (n+1) → HilbertVec n := fun x => g (e.symm x)
  let Kc := e '' K
  let Ωc := e '' Ω
  have hfc : MemLp fc p.dual.q volume := spaceTimeCoordinate_symmPullback_memLp hfd
  have hgc : MemLp gc p.q volume := spaceTimeCoordinate_symmPullback_memLp hg
  have hKc : IsCompact Kc := hK.image e.continuous
  have hΩc : IsOpen Ωc := e.toHomeomorph.isOpenMap Ω hΩ
  have hKcΩ : Kc ⊆ Ωc := Set.image_mono hKΩ
  have hfs : Function.support fc ⊆ Kc := by
    intro x hx
    exact ⟨e.symm x, hsupp hx, e.apply_symm_apply x⟩
  let φ : ℕ → Space (n+1) → ℝ := fun j => smooth (sequenceRadius j) fc
  let ψ : ℕ → Space n × ℝ → ℝ := fun j => jointSmooth (sequenceRadius j) f
  have hφ (j : ℕ) : ContDiff ℝ ∞ (φ j) := contDiff_smooth p.dual hfc _
  have hcφ (j : ℕ) : HasCompactSupport (φ j) :=
    (hasCompactSupport_kernel (n+1) (sequenceRadius j)).convolution
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (HasCompactSupport.of_support_subset_isCompact hKc hfs)
  have hψ (j : ℕ) : ContDiff ℝ ∞ (ψ j) := (hφ j).comp e.contDiff
  have hcψ (j : ℕ) : HasCompactSupport (ψ j) := (hcφ j).comp_homeomorph e.toHomeomorph
  obtain ⟨δ, hδ, hδΩ⟩ := hKc.exists_cthickening_subset_open hΩc hKcΩ
  have hsmall : ∀ᶠ j in atTop, (sequenceRadius j).val < δ :=
    tendsto_sequenceRadius.eventually (gt_mem_nhds hδ)
  have hsupport : ∀ᶠ j in atTop, tsupport (ψ j) ⊆ Ω := by
    filter_upwards [hsmall] with j hj
    have hφs : Function.support (φ j) ⊆ Metric.cthickening δ Kc := by
      intro x hx
      obtain ⟨y, hy, z, hz, hsum⟩ := support_convolution_subset
        (L := ContinuousLinearMap.lsmul ℝ ℝ) hx
      have hzK := hfs hz
      have hylen := norm_le_radius_of_kernel_ne_zero (sequenceRadius j) hy
      rw [Metric.mem_cthickening_iff]
      calc
        Metric.infEDist x Kc ≤ edist x z := Metric.infEDist_le_edist_of_mem hzK
        _ = ENNReal.ofReal ‖y‖ := by rw [← hsum]; simp only [edist_dist, dist_eq_norm, add_sub_cancel_right]
        _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (hylen.trans hj.le)
    have hφts : tsupport (φ j) ⊆ Ωc :=
      (closure_minimal hφs Metric.isClosed_cthickening).trans hδΩ
    have hpre : tsupport (ψ j) = e ⁻¹' tsupport (φ j) :=
      tsupport_comp_eq_preimage (φ j) e.toHomeomorph
    intro y hy
    rw [hpre] at hy
    obtain ⟨z, hz, hez⟩ := hφts hy
    exact (e.injective hez) ▸ hz
  have hval := tendsto_eLpNorm_smooth_sub p.dual hfc
  have hgrad := tendsto_eLpNorm_smooth_sub p hgc
  refine ⟨ψ, fun j => ⟨hψ j, hcψ j, jointSmooth_nonneg _ hf0⟩, hsupport, ?_, ?_⟩
  · have heq (j : ℕ) : eLpNorm (fun y => ψ j y-f y) p.dual.q volume =
        eLpNorm (fun x => φ j x-fc x) p.dual.q volume := by
      have he := eLpNorm_comp_spaceTimeCoordinate (q := p.dual.q)
        (f := fun x => φ j x-fc x)
        ((hφ j).continuous.aestronglyMeasurable.sub hfc.1)
      simpa only [φ, ψ, fc, e, jointSmooth, spaceTimeCoordinate.symm_apply_apply] using he
    exact hval.congr (fun j => (heq j).symm)
  · have heq (j : ℕ) : eLpNorm (fun y => testSpatialGradient (ψ j) y-g y) p.q volume =
        eLpNorm (fun x => smooth (sequenceRadius j) gc x-gc x) p.q volume := by
      have he := eLpNorm_comp_spaceTimeCoordinate (q := p.q)
        (f := fun x => smooth (sequenceRadius j) gc x-gc x)
        ((memLp_smooth p hgc _).1.sub hgc.1)
      have hformula (y : Space n × ℝ) :
          testSpatialGradient (ψ j) y = smooth (sequenceRadius j) gc (e y) :=
        testSpatialGradient_smooth_pullback p hf2 hg hweak _ y
      change eLpNorm (fun y => smooth (sequenceRadius j) gc (e y)-gc (e y)) p.q volume = _ at he
      simp_rw [← hformula] at he
      simpa only [gc, e, spaceTimeCoordinate.symm_apply_apply] using he
    exact hgrad.congr (fun j => (heq j).symm)

open Equation.Internal.LocalEnergy.Weak.Density in
/-- The compact tests of `eq:coefficient-equation` (forthcoming revision of arXiv:2610.26466) pair
with the original scalar residual in Lᵖ and the original flux in its conjugate space. -/
private theorem bounded_residual_nonpos {n : ℕ} (p : Exponent)
    {D : Set (Space n)} {a c : ℝ} (hD : IsOpen D)
    {K : Set (Space n × ℝ)} (hK : IsCompact K) (hKQ : K ⊆ spaceTimeCylinder D a c)
    {f : Space n × ℝ → ℝ} {g : Space n × ℝ → HilbertVec n}
    (hs : Function.support f ⊆ K) (hf2 : MemLp f 2 volume) (hfd : MemLp f p.dual.q volume)
    (hf0 : ∀ᵐ z ∂volume, 0 ≤ f z) (hg : MemLp g p.q volume)
    (hweak : HasSpatialDistributionGradient f g)
    {Q : Space n × ℝ → ℝ} {F : Space n × ℝ → HilbertVec n}
    (hQ : MemLp Q p.q ((volume.restrict D).prod volume))
    (hF : MemLp F p.dual.q ((volume.restrict D).prod volume))
    (hres : ∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a c), (∀ z, 0 ≤ φ.val z) →
      (∫ z, Q z * φ.val z + inner ℝ (F z) (testSpatialGradient φ.val z)
        ∂(volume.restrict D).prod volume) ≤ 0) :
    (∫ z, Q z * f z + inner ℝ (F z) (g z) ∂(volume.restrict D).prod volume) ≤ 0 := by
  let μ : Measure (Space n × ℝ) := (volume.restrict D).prod volume
  have hμ : μ ≤ volume := Measure.prod_mono Measure.restrict_le_self le_rfl
  let f₀ := fun z => max (f z) 0
  have he : f₀ =ᵐ[volume] f := hf0.mono fun _ hz => max_eq_left hz
  have hs₀ : Function.support f₀ ⊆ K := by
    intro z hz
    exact hs (fun hz₀ => hz (by simp only [f₀, hz₀, max_self]))
  have hweak₀ : HasSpatialDistributionGradient f₀ g := by
    intro i φ hφ hcφ
    exact (integral_congr_ae (he.mono fun z hz =>
      congrArg (· * fderiv ℝ φ z (FunctionSpaces.Internal.basisVec i, 0)) hz)).trans
        (hweak i φ hφ hcφ)
  obtain ⟨ψ, hψ, hsψ, hval, hgrad⟩ :=
    nonnegative_spatial_density_conjugate p _ K (hD.prod isOpen_Ioo) hK hKQ f₀ g
      hs₀ (hf2.ae_eq he.symm) (hfd.ae_eq he.symm) (fun _ => le_max_right _ _) hg hweak₀
  have hfμ := hfd.mono_measure hμ
  have hgμ := hg.mono_measure hμ
  have hψm (j : ℕ) : MemLp (ψ j) p.dual.q μ :=
    (hψ j).1.continuous.memLp_of_hasCompactSupport (hψ j).2.1
  have hdψm (j : ℕ) : MemLp (testSpatialGradient (ψ j)) p.q μ :=
    (memLp_testSpatialGradient_C1 ((hψ j).1.of_le (by simp)) (hψ j).2.1 p.q volume).mono_measure hμ
  have hvalt : Tendsto (fun j => eLpNorm (fun z => ψ j z - f z) p.dual.q μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hval (fun _ => bot_le)
    intro j
    have heμ : f₀ =ᵐ[μ] f := ae_mono hμ he
    change eLpNorm (fun z => ψ j z - f z) p.dual.q μ ≤ eLpNorm (fun z => ψ j z - f₀ z) p.dual.q volume
    rw [← eLpNorm_congr_ae (heμ.mono fun z hz => congrArg (ψ j z - ·) hz)]
    exact eLpNorm_mono_measure _ hμ
  have hgradt : Tendsto (fun j => eLpNorm (fun z => testSpatialGradient (ψ j) z - g z) p.q μ)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgrad
      (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hμ)
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have ht := Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed
    hQ hfμ hψm hvalt
  have hFt : Tendsto (fun _ : ℕ => eLpNorm (fun z => F z - F z) p.dual.q μ) atTop (𝓝 0) := by
    simp only [sub_self, ← Pi.zero_def, eLpNorm_zero]
    exact tendsto_const_nhds
  have hx := Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_strong_pair p hF hgμ
    (fun _ => hF) hdψm hFt hgradt
  rw [integral_add (f := fun z => Q z * f z) (hQ.integrable_mul hfμ)
    (Analysis.Internal.integrable_dual_inner p hF hgμ)]
  apply le_of_tendsto (ht.add hx)
  filter_upwards [hsψ] with j hj
  rw [← integral_add (f := fun z => Q z * ψ j z) (hQ.integrable_mul (hψm j)) (Analysis.Internal.integrable_dual_inner p hF (hdψm j))]
  exact hres ⟨ψ j, (hψ j).1, (hψ j).2.1, hj⟩ (hψ j).2.2

/-- The bounded nonlinear multiplier for `eq:coefficient-equation` (forthcoming revision of
arXiv:2610.26466) has the chain-rule gradient on the full product cylinder. -/
private theorem hasEnergyOn_comp {n : ℕ} {p : Exponent} {D : Set (Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {a c : ℝ}
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hE : HasEnergyOn p D a c u G) {N : ℝ → ℝ} (hN : ContDiff ℝ 1 N)
    {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L) :
    HasEnergyOn p D a c (fun z => N (u z)) (fun z => deriv N (u z) • G z) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D a c) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a c))))
  refine ⟨FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hE.value_memLp hN hL,
    FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound
      hE.value_memLp.1 hE.gradient_memLp hN hL, ?_⟩
  filter_upwards [Analysis.Internal.ae_memLp_sections p hE.value_memLp,
    Analysis.Internal.ae_memLp_sections p hE.gradient_memLp, hE.weakGradient] with t hu hG hw
  let v : FunctionSpaces.W1pFunction D p.q :=
    ⟨fun x => u (x,t), fun x i => G (x,t) i, hu, fun i => hG.eval_piLp i, hw⟩
  simpa only [PiLp.smul_apply, smul_eq_mul] using
    FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.local_weakGradient_comp p ho hb v hN hL

open Equation.Internal.LocalEnergy.Weak.Density in
/-- The actual forced forward residual of `eq:coefficient-equation` (forthcoming revision of
arXiv:2610.26466) acts on bounded compact Sobolev tests at every energy exponent. -/
private theorem forward_forced_test_nonpos {n : ℕ} {p : Exponent}
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c h : ℝ} (hh : 0 < h) {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G f)
    (hE : HasEnergyOn p D a c u G)
    {K : Set (Space n × ℝ)} (hK : IsCompact K) (hKQ : K ⊆ spaceTimeCylinder D a (c - h))
    {v : Space n × ℝ → ℝ} {H : Space n × ℝ → HilbertVec n}
    (hvs : Function.support v ⊆ K) (hv2 : MemLp v 2 volume) (hvd : MemLp v p.dual.q volume)
    (hv0 : ∀ᵐ z ∂volume, 0 ≤ v z) (hH : MemLp H p.q volume)
    (hweak : HasSpatialDistributionGradient v H) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let Q := forwardDifferenceQuotient h (sourceTimeExtension a c u)
    let R := fun z : Space n × ℝ => movingTimeAverage h (fun r => sourceTimeExtension a c f (z.1,r)) z.2
    let Fh := fun z : Space n × ℝ => movingTimeAverage h
      (fun r => (Ioo a c).indicator (fun r => A (z.1,r) (G (z.1,r))) r) z.2
    (∫ z, (Q z - R z) * v z + inner ℝ (Fh z) (H z) ∂μ) ≤ 0 := by
  dsimp only
  let μx := spatialMeasure D
  let μ := μx.prod (volume : Measure ℝ)
  let U := sourceTimeExtension a c u
  let S := sourceTimeExtension a c f
  let B := (univ ×ˢ Ioo a c).indicator (fun z => A z (G z))
  let Q := forwardDifferenceQuotient h U
  let R := fun z : Space n × ℝ => movingTimeAverage h (fun r => S (z.1,r)) z.2
  let F := fun z : Space n × ℝ => movingTimeAverage h (fun r => B (z.1,r)) z.2
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D a c) :=
    inferInstanceAs (IsFiniteMeasure (μx.prod (volume.restrict (Ioo a c))))
  have hU := sourceTimeExtension_memLp u hE.value_memLp
  have hUi := sourceTimeExtension_memLp u (memLp_one_iff_integrable.mpr
    (hE.value_memLp.integrable p.q_one_lt.le))
  have hf : MemLp f ⊤ (cylinderMeasure D a c) := by
    rw [show cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c)
      from Measure.prod_restrict D (Ioo a c)]
    exact hu.1.source_memLp
  have hS : MemLp S p.dual.q μ := sourceTimeExtension_memLp f (hf.mono_exponent le_top)
  have hSp : MemLp S p.q μ := sourceTimeExtension_memLp f (hf.mono_exponent le_top)
  have hB : MemLp B p.dual.q μ := by
    rw [show B = (univ ×ˢ Ioo a c).indicator (fun z => A z (G z)) from rfl,
      memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioo),
      ← Measure.prod_restrict (μ := μx) (ν := volume), Measure.restrict_univ]
    exact Propagation.memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hE.gradient_memLp
  have hQ : MemLp Q p.q μ :=
    Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient hU h
  have hR : MemLp R p.q μ := memLp_spatialMovingTimeAverage μx p hSp hh
  have hF : MemLp F p.dual.q μ := memLp_joint_vector_average μx p.dual hB hh
  have hres (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a c))
      (hφ : ∀ z, 0 ≤ φ.val z) :
      (∫ z, -U z * testTimeDerivative φ.val z + (∑ i, B z i *
        testSpatialGradient φ.val z i) - S z * φ.val z ∂μ) ≤ 0 := by
    have h := hu.2 φ hφ
    rw [← show cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c)
      from Measure.prod_restrict D (Ioo a c)] at h
    have heq : (fun z => -U z * testTimeDerivative φ.val z + (∑ i, B z i *
          testSpatialGradient φ.val z i) - S z * φ.val z) =
        sourceTimeExtension a c (fun z => weakIntegrand A u G φ z - f z * φ.val z) := by
      funext z
      by_cases hz : z ∈ (univ : Set (Space n)) ×ˢ Ioo a c
      · simp only [U, B, S, sourceTimeExtension, indicator_of_mem hz, weakIntegrand,
          PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        simp_rw [mul_comm (A z (G z) _)]
      · simp only [U, B, S, sourceTimeExtension, indicator_of_notMem hz,
          PiLp.zero_apply, zero_mul, neg_zero, Finset.sum_const_zero, add_zero, sub_zero]
    rw [heq]
    change (∫ z, (univ ×ˢ Ioo a c).indicator
      (fun z => weakIntegrand A u G φ z - f z * φ.val z) z ∂μ) ≤ 0
    rw [integral_indicator (MeasurableSet.univ.prod measurableSet_Ioo),
      ← Measure.prod_restrict, Measure.restrict_univ, integral_sub]
    · exact sub_nonpos.mpr h
    · rw [show (μx.prod (volume.restrict (Ioo a c))) =
          volume.restrict (spaceTimeCylinder D a c) from Measure.prod_restrict D (Ioo a c)]
      exact hu.1.integrableTests φ
    · exact (hf.integrable_mul (φ.property.1.continuous.memLp_of_hasCompactSupport
        φ.property.2.1 : MemLp φ.val 1 (cylinderMeasure D a c)))
  have hsign (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a (c-h)))
      (hφ : ∀ z, 0 ≤ φ.val z) :
      (∫ z, (Q z - R z) * φ.val z + inner ℝ (F z) (testSpatialGradient φ.val z) ∂μ) ≤ 0 := by
    obtain ⟨_, _, _, hresφ⟩ := forwardDifference_forced_residual p U (fun i z => B z i)
      S hU (memLp_one_iff_integrable.mp hUi) (fun i => hB.eval_piLp i) hS hres hh φ hφ
    refine (integral_congr_ae ?_).trans_le hresφ
    filter_upwards [movingTimeAverage_hilbertVec_coord_ae μx p.dual hB h] with z hz
    have hinner : inner ℝ (F z) (testSpatialGradient φ.val z) =
        ∑ i, movingTimeAverage h (fun t => B (z.1,t) i) z.2 * testSpatialGradient φ.val z i := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm]
      exact congrArg (· * _) (hz i)
    rw [hinner]
    dsimp only [Q, R]
    ring
  have hresult := bounded_residual_nonpos p ho hK hKQ hvs hv2 hvd hv0 hH hweak (hQ.sub hR) hF hsign
  refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans_le hresult
  have hF_eq : (movingTimeAverage h (fun r => (Ioo a c).indicator (fun r => A (z.1,r) (G (z.1,r))) r) z.2) = F z := by
    apply congrArg (fun J => movingTimeAverage h J z.2)
    funext r
    by_cases hr : r ∈ Ioo a c <;> simp [B, hr]
  rw [hF_eq]
  rfl

/-- The compact smooth state multiplier used for the deficit in
`lem:persistence` is a legitimate test of the actual averaged equation. -/
private theorem integral_forward_nonlinear_nonpos {n : ℕ} {p : Exponent}
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c d e h : ℝ} (hh : 0 < h) (had : a ≤ d) (hde : d < e) (hec : e ≤ c - h)
    {u f₀ : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G f₀)
    (hE : HasEnergyOn p D a c u G)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D d e) (hφ0 : ∀ z, 0 ≤ φ z)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r)
    (hN0 : ∀ᵐ z ∂cylinderMeasure D d e, 0 ≤ N (averagedValue h a c u z))
    (hN1 : ∀ r, |N r| ≤ 1)
    {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L) :
    let V := averagedValue h a c u
    let H := averagedGradient h a c G
    let Fh := fun z : Space n × ℝ => movingTimeAverage h
      (fun r => (Ioo a c).indicator (fun r => A (z.1,r) (G (z.1,r))) r) z.2;
    let R := fun z : Space n × ℝ => movingTimeAverage h
      (fun r => sourceTimeExtension a c f₀ (z.1,r)) z.2;
    -(∫ z, J (V z) * testTimeDerivative φ z ∂cylinderMeasure D d e) +
      (∫ z, inner ℝ (Fh z) (nonlinearGradient φ N V H z) ∂cylinderMeasure D d e) ≤
      ∫ z, R z * nonlinearValue φ N V z ∂cylinderMeasure D d e := by
  dsimp only
  let μx := volume.restrict D
  let μt := volume.restrict (Ioo d e)
  let μ := cylinderMeasure D d e
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  let V := averagedValue h a c u
  let H := averagedGradient h a c G
  let f := sourceTimeExtension a c u
  let Q := forwardDifferenceQuotient h f
  let R := fun z : Space n × ℝ => movingTimeAverage h
    (fun r => sourceTimeExtension a c f₀ (z.1,r)) z.2
  let : IsFiniteMeasure (volume.restrict (Ioo a c) : Measure ℝ) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D a c) :=
    inferInstanceAs (IsFiniteMeasure (μx.prod (volume.restrict (Ioo a c))))
  have hsource : MemLp f₀ ⊤ (cylinderMeasure D a c) := by
    rw [show cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c)
      from Measure.prod_restrict D (Ioo a c)]
    exact hu.1.source_memLp
  let F : Space n × ℝ → HilbertVec n :=
    (Set.univ ×ˢ Ioo a c).indicator (fun z => A z (G z))
  let Fh : Space n × ℝ → HilbertVec n := fun z => movingTimeAverage h
    (fun r => (Ioo a c).indicator (fun r => A (z.1,r) (G (z.1,r))) r) z.2
  have hF : MemLp F p.dual.q (μx.prod volume) := by
    change MemLp ((Set.univ ×ˢ Ioo a c).indicator (fun z => A z (G z))) p.dual.q _
    rw [memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioo),
      ← Measure.prod_restrict (μ := μx) (ν := volume), Measure.restrict_univ]
    exact Propagation.memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hE.gradient_memLp
  have hμ : μ ≤ μx.prod volume := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hFh : MemLp Fh p.dual.q μ := by
    apply ((memLp_joint_vector_average μx p.dual hF hh).mono_measure hμ).ae_eq
    filter_upwards with z
    apply congrArg (fun F => movingTimeAverage h F z.2)
    funext r
    by_cases hr : r ∈ Ioo a c <;> simp [F,hr]
  have hAv := averaged_hasEnergyOn hb hE hh d e
  have hf := sourceTimeExtension_memLp u hE.value_memLp
  have hQ := (Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient
    hf h).mono_measure hμ
  have hNb : MemLp (fun z => N (V z)) ⊤ μ :=
    memLp_top_of_bound (hN.continuous.comp_aestronglyMeasurable hAv.value_memLp.1) 1
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hN1 _)
  have hφtop : MemLp φ ⊤ μ := hφ.continuous.memLp_of_hasCompactSupport hcφ
  have hNVtop : MemLp (nonlinearValue φ N V) ⊤ μ := by
    change MemLp (φ * fun z => N (V z)) ⊤ μ
    exact MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hNb hφtop
  have hNVp : MemLp (nonlinearValue φ N V) p.q μ := hNVtop.mono_exponent le_top
  have hmain := FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound
    hAv.value_memLp.1 hAv.gradient_memLp hN hL
  have hg : MemLp (nonlinearGradient φ N V H) p.q μ := by
    have hg₁ : MemLp (fun z => φ z • (deriv N (V z) • H z)) p.q μ := hmain.smul hφtop
    have hg₂ : MemLp (fun z => N (V z) • testSpatialGradient φ z) p.q μ :=
      (memLp_testSpatialGradient_C1 hφ hcφ ⊤ μ).smul (hNb.mono_exponent le_top : MemLp (fun z => N (V z)) p.q μ)
    apply (hg₁.add hg₂).ae_eq
    filter_upwards with z
    change φ z • (deriv N (V z) • H z) + N (V z) • testSpatialGradient φ z =
      nonlinearGradient φ N V H z
    rw [nonlinearGradient, smul_smul]
  have hi : Integrable (fun z => Q z * nonlinearValue φ N V z) μ :=
    (hQ.integrable p.q_one_lt.le).mul_of_top_left hNVtop
  have hR : MemLp R p.dual.q μ := (memLp_spatialMovingTimeAverage μx p.dual
    (sourceTimeExtension_memLp f₀ (hsource.mono_exponent le_top)) hh).mono_measure hμ
  have hr : Integrable (fun z => R z * nonlinearValue φ N V z) μ := by
    let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    exact hR.integrable_mul hNVp
  have hj : Integrable (fun z => inner ℝ (Fh z) (nonlinearGradient φ N V H z)) μ :=
    Analysis.Internal.integrable_dual_inner p hFh hg
  let γ := nonlinearValue φ N V
  let Γ := nonlinearGradient φ N V H
  have hs : tsupport φ ⊆ spaceTimeCylinder D a (c-h) :=
    hsφ.trans (Set.prod_mono subset_rfl (Ioo_subset_Ioo had hec))
  have hcomp := hasEnergyOn_comp ho hb (averaged_hasEnergyOn hb hE hh a (c-h)) hN hL
  have hbound : ∀ᵐ z ∂cylinderMeasure D a (c-h), ‖N (V z)‖ ≤ 1 :=
    Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hN1 _
  have hid : ∀ r, |deriv (id : ℝ → ℝ) r| ≤ 1 := by simp only [deriv_id, abs_one, le_refl, implies_true]
  have hΓeq : nonlinearGradient φ id (fun z => N (V z)) (fun z => deriv N (V z) • H z) = Γ := by
    funext z
    simp only [nonlinearGradient, id_eq, deriv_id, mul_one, smul_smul, Γ]
  obtain ⟨hγ, hΓ⟩ := Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_memLp
    ho hb hcomp 1 hbound φ hφ hcφ hs id contDiff_id hid
  change MemLp γ 2 volume at hγ
  rw [hΓeq] at hΓ
  have hw := Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_spatialDistribution
    ho hb hcomp 1 hbound φ hφ hcφ hs id contDiff_id hid
  rw [hΓeq] at hw
  have hgZero (z : Space n × ℝ) (hz : z ∉ spaceTimeCylinder D d e) : Γ z = 0 :=
    Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient_eq_zero φ N V H
      (fun hz' => hz (hsφ hz'))
  have hvZero (z : Space n × ℝ) (hz : z ∉ spaceTimeCylinder D d e) : γ z = 0 :=
    Function.notMem_support.mp fun hz' =>
      hz (hsφ (Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue_support φ N V hz'))
  have hγ0 : ∀ᵐ z ∂volume, 0 ≤ γ z := by
    rw [show cylinderMeasure D d e = volume.restrict (spaceTimeCylinder D d e) from Measure.prod_restrict D (Ioo d e)] at hN0
    filter_upwards [(ae_restrict_iff' (ho.measurableSet.prod measurableSet_Ioo)).mp hN0] with z hz
    by_cases hzQ : z ∈ spaceTimeCylinder D d e
    · exact mul_nonneg (hφ0 z) (hz hzQ)
    · rw [hvZero z hzQ]
  have hγd : MemLp γ p.dual.q volume := by
    obtain ⟨B, hB⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hcφ.norm
    let : IsFiniteMeasure (volume.restrict (tsupport φ)) := isFiniteMeasure_restrict.mpr hcφ.measure_lt_top.ne
    refine Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_global_of_support
      (isClosed_tsupport φ).measurableSet (MemLp.of_bound hγ.1.restrict B ?_)
      (Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue_support φ N V)
    exact Eventually.of_forall fun z => by
      rw [show ‖γ z‖ = ‖φ z‖ * |N (V z)| from norm_mul _ _]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hN1 _)).trans (hB (mem_range_self _))
  have h := forward_forced_test_nonpos ho hb hh (ν := ν) (Λ := Λ) hu hE
    (K := tsupport φ) hcφ hs (Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue_support φ N V)
    hγ hγd hγ0 hΓ hw
  have hμr : μ = (μx.prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioo d e) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    rfl
  change (∫ z, (Q z - R z) * γ z + inner ℝ (Fh z) (Γ z) ∂μx.prod volume) ≤ 0 at h
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := univ ×ˢ Ioo d e)
    (fun z hz => by
      have hzQ : z ∉ spaceTimeCylinder D d e := fun hzQ => hz ⟨mem_univ _, hzQ.2⟩
      simp only [hvZero z hzQ, hgZero z hzQ, mul_zero, inner_zero_right, add_zero]), ← hμr] at h
  change (∫ z, (Q z - R z) * γ z + inner ℝ (Fh z) (Γ z) ∂μ) ≤ 0 at h
  simp_rw [sub_mul] at h
  rw [integral_add (f := fun z => Q z * γ z - R z * γ z) (hi.sub hr) hj,
    integral_sub (f := fun z => Q z * γ z) hi hr] at h
  have hle : (∫ z, Q z * γ z ∂μ) + (∫ z, inner ℝ (Fh z) (Γ z) ∂μ) ≤ ∫ z, R z * γ z ∂μ := by
    linarith only [h]
  have hψt : MemLp (testTimeDerivative φ) ⊤ μ :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply ℝ (0,1))
  have hJV : MemLp (fun z => J (V z)) p.q μ :=
    FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hAv.value_memLp hJ
      (fun r => by rw [(hder r).deriv]; exact hN1 _)
  have hJi : Integrable (fun z => J (V z) * testTimeDerivative φ z) μ :=
    (hJV.integrable p.q_one_lt.le).mul_of_top_left hψt
  have htime : (∫ z, Q z * nonlinearValue φ N V z ∂μ) =
      -(∫ z, J (V z) * testTimeDerivative φ z ∂μ) := by
    change (∫ z, Q z * nonlinearValue φ N V z ∂μx.prod μt) =
      -(∫ z, J (V z) * testTimeDerivative φ z ∂μx.prod μt)
    rw [integral_prod _ hi, integral_prod _ hJi, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers μx p hf] with x hx
    let ψ : ℝ → ℝ := fun t => φ (x,t)
    have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_const.prodMk contDiff_id)
    have hψd : ψ d = 0 := by
      change φ (x,d) = 0
      exact image_eq_zero_of_notMem_tsupport (fun hz => (lt_irrefl d) (hsφ hz).2.1)
    have hψe : ψ e = 0 := by
      change φ (x,e) = 0
      exact image_eq_zero_of_notMem_tsupport (fun hz => (lt_irrefl e) (hsφ hz).2.2)
    have h := Equation.Internal.LocalEnergy.Weak.Testing.integral_steklov_nonlinear_time
      (hx.locallyIntegrable p.q_one_lt.le) hJ hh
      (hψ.contDiffOn.absolutelyContinuousOnInterval (a := d) (b := e))
    rw [hψd, hψe, mul_zero, mul_zero, sub_self, zero_sub, intervalIntegral.integral_of_le hde.le,
      intervalIntegral.integral_of_le hde.le, ← restrict_Ioo_eq_restrict_Ioc] at h
    have hderJ : deriv J = N := funext fun r => (hder r).deriv
    have hderψ : deriv ψ = fun b => testTimeDerivative φ (x,b) :=
      funext fun b => by
        have h := (hφ.differentiable (by simp) (x,b)).hasFDerivAt.comp_hasDerivAt b
          ((hasDerivAt_const b x).prodMk (hasDerivAt_id b))
        exact h.deriv
    rw [hderJ, hderψ] at h
    convert h using 1
    · apply integral_congr_ae
      filter_upwards with b
      simp only [Q, V, forwardDifferenceQuotient, averagedValue, nonlinearValue, ψ]
      ring
    · rfl
  change (∫ z, Q z * nonlinearValue φ N V z ∂μ) +
    (∫ z, inner ℝ (Fh z) (nonlinearGradient φ N V H z) ∂μ) ≤ ∫ z, R z * nonlinearValue φ N V z ∂μ at hle
  exact htime ▸ hle

/-- Strong convergence of the two chain-rule gradient terms at a fixed
smooth level in the proof of `lem:persistence`. -/
private theorem tendsto_nonlinearGradient_of_strong {n : ℕ} (p : Exponent)
    {μ : Measure (Space n × ℝ)} {φ : Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    {N : ℝ → ℝ} (hN : ContDiff ℝ 1 N) {L : ℝ} (hL : ∀ s, |deriv N s| ≤ L)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {v : ℕ → Space n × ℝ → ℝ} {H : ℕ → Space n × ℝ → HilbertVec n}
    (hu : AEStronglyMeasurable u μ) (hG : MemLp G p.q μ)
    (hv : ∀ j, AEStronglyMeasurable (v j) μ) (hH : ∀ j, MemLp (H j) p.q μ)
    (hvlim : Tendsto (fun j => eLpNorm (v j - u) p.q μ) atTop (𝓝 0))
    (hHlim : Tendsto (fun j => eLpNorm (H j - G) p.q μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (nonlinearGradient φ N (v j) (H j) -
      nonlinearGradient φ N u G) p.q μ) atTop (𝓝 0) := by
  let dφ := testSpatialGradient φ
  have hdφ := continuous_testSpatialGradient_C1 hφ
  obtain ⟨C, hC⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hcφ.norm
  obtain ⟨B, hB⟩ := hdφ.norm.bddAbove_range_of_hasCompactSupport
    (Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcφ).norm
  have hpt := FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.tendsto_deriv_smul p
    hv hu hH hG hvlim hHlim hN hL
  let f (j : ℕ) (z : Space n × ℝ) :=
    φ z • (deriv N (v j z) • H j z - deriv N (u z) • G z)
  let g (j : ℕ) (z : Space n × ℝ) := (N (v j z) - N (u z)) • dφ z
  have h₁ := Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul
    hpt (C := C) (f := f) (fun j => Eventually.of_forall fun z => by
      dsimp only [f]
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC (mem_range_self _)) (norm_nonneg _))
  have hL0 := FunctionSpaces.Internal.deriv_bound_nonneg hL
  have h₂ := Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul
    hvlim (C := L * B) (f := g) (fun j => Eventually.of_forall fun z => by
      have h := (FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hN hL).dist_le_mul
        (v j z) (u z)
      have hh : ‖N (v j z) - N (u z)‖ ≤ L * ‖v j z - u z‖ := by
        simpa only [Real.dist_eq, Real.norm_eq_abs, Real.coe_toNNReal _ hL0] using h
      dsimp only [g, Pi.sub_apply]
      rw [norm_smul]
      exact (mul_le_mul hh (hB (mem_range_self _)) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hderc := hN.continuous_deriv (by norm_num)
  apply (Analysis.Internal.tendsto_eLpNorm_add_zero p.q_one_lt.le
    (fun j => hφ.continuous.aestronglyMeasurable.smul
      (((hderc.comp_aestronglyMeasurable (hv j)).smul (hH j).1).sub
        ((hderc.comp_aestronglyMeasurable hu).smul hG.1)))
    (fun j => ((hN.continuous.comp_aestronglyMeasurable (hv j)).sub
        (hN.continuous.comp_aestronglyMeasurable hu)).smul hdφ.aestronglyMeasurable)
    h₁ h₂).congr
  intro j
  apply eLpNorm_congr_ae
  filter_upwards with z
  change f j z + g j z = nonlinearGradient φ N (v j) (H j) z - nonlinearGradient φ N u G z
  dsimp only [f, g, nonlinearGradient, dφ]
  rw [smul_sub, sub_smul, smul_smul, smul_smul]
  abel

/-- At each fixed smooth level the original coefficient flux is recovered
before discarding the coercive term in the proof of `lem:persistence`. -/
private theorem renormalized_sub_le_source_of_average_nonneg {n : ℕ} {p : Exponent}
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c d e : ℝ} (had : a ≤ d) (hde : d < e) (hec : e < c)
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G f)
    (hE : HasEnergyOn p D a c u G)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D d e) (hφ0 : ∀ z, 0 ≤ φ z)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r)
    (hN0 : ∀ h : ℝ, 0 < h → e ≤ c-h →
      ∀ᵐ z ∂cylinderMeasure D d e, 0 ≤ N (averagedValue h a c u z))
    (hN1 : ∀ r, |N r| ≤ 1)
    {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L) :
    -(∫ z, J (u z) * testTimeDerivative φ z ∂cylinderMeasure D d e) +
      (∫ z, inner ℝ (A z (G z)) (nonlinearGradient φ N u G z) ∂cylinderMeasure D d e) ≤
      ∫ z, f z * nonlinearValue φ N u z ∂cylinderMeasure D d e := by
  let μx := volume.restrict D
  let μt := volume.restrict (Ioo d e)
  let μ := cylinderMeasure D d e
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hepos (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have helim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let V (j : ℕ) := averagedValue (ε j) a c u
  let H (j : ℕ) := averagedGradient (ε j) a c G
  let Fh (j : ℕ) (z : Space n × ℝ) := movingTimeAverage (ε j)
    (fun r => (Ioo a c).indicator (fun r => A (z.1,r) (G (z.1,r))) r) z.2
  obtain ⟨hFm, hVt, hHt, hFt⟩ := Propagation.tendsto_forwardAverages_on_cylinder ho had hec.le
    (ν := ν) (Λ := Λ) (A := A) hE.value_memLp hE.gradient_memLp hepos helim
  have hEz (j : ℕ) := averaged_hasEnergyOn hb hE (hepos j) d e
  have hsub : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo had hec.le) le_rfl)
  have hUm := hE.value_memLp.mono_measure hsub
  have hGm := hE.gradient_memLp.mono_measure hsub
  have hFm₀ := (Propagation.memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hE.gradient_memLp).mono_measure hsub
  have hφtop : MemLp φ ⊤ μ := hφ.continuous.memLp_of_hasCompactSupport hcφ
  have hdφtop := memLp_testSpatialGradient_C1 hφ hcφ ⊤ μ
  have hgm {v : Space n × ℝ → ℝ} {g : Space n × ℝ → HilbertVec n}
      (hv : MemLp v p.q μ) (hg : MemLp g p.q μ) : MemLp (nonlinearGradient φ N v g) p.q μ := by
    have h₁ : MemLp (fun z => φ z • (deriv N (v z) • g z)) p.q μ :=
      (FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound hv.1 hg hN hL).smul hφtop
    have h₂ : MemLp (fun z => N (v z) • testSpatialGradient φ z) p.q μ :=
      hdφtop.smul (FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hv hN hL)
    apply (h₁.add h₂).ae_eq
    filter_upwards with z
    change φ z • (deriv N (v z) • g z) + N (v z) • testSpatialGradient φ z =
      nonlinearGradient φ N v g z
    rw [nonlinearGradient, smul_smul]
  have hgt := tendsto_nonlinearGradient_of_strong p hφ hcφ hN hL hUm.1 hGm
    (fun j => (hEz j).value_memLp.1) (fun j => (hEz j).gradient_memLp) hVt hHt
  have hflux := Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_strong_pair p
    hFm₀ (hgm hUm hGm) hFm (fun j => hgm (hEz j).value_memLp (hEz j).gradient_memLp) hFt hgt
  have hJ' (r : ℝ) : |deriv J r| ≤ 1 := by rw [(hder r).deriv]; exact hN1 _
  have hJt := Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul
    hVt (C := 1) (f := fun j z => J (V j z) - J (u z))
    (fun j => Eventually.of_forall fun z => by
      have hh := (FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hJ hJ').dist_le_mul
        (V j z) (u z)
      simpa only [Real.dist_eq, Real.norm_eq_abs, NNReal.coe_one, Real.toNNReal_one,
        Pi.sub_apply, one_mul] using hh)
  have hdt : MemLp (testTimeDerivative φ) p.dual.q μ :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply ℝ (0,1))
  have ht := Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_mul_fixed_eventually p
    hdt (FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hUm hJ hJ')
    (Eventually.of_forall fun j => FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp
      (hEz j).value_memLp hJ hJ') hJt
  have ht' : Tendsto (fun j => -(∫ z, J (V j z) * testTimeDerivative φ z ∂μ)) atTop
      (𝓝 (-(∫ z, J (u z) * testTimeDerivative φ z ∂μ))) := by simpa only [mul_comm] using ht.neg
  let : IsFiniteMeasure (volume.restrict (Ioo a c) : Measure ℝ) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D a c) :=
    inferInstanceAs (IsFiniteMeasure (μx.prod (volume.restrict (Ioo a c))))
  have hf : MemLp f ⊤ (cylinderMeasure D a c) := by
    rw [show cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c)
      from Measure.prod_restrict D (Ioo a c)]
    exact hu.1.source_memLp
  let S := sourceTimeExtension a c f
  let R (j : ℕ) (z : Space n × ℝ) :=
    movingTimeAverage (ε j) (fun r => S (z.1,r)) z.2
  have hS : MemLp S p.dual.q (μx.prod volume) :=
    sourceTimeExtension_memLp f (hf.mono_exponent le_top)
  have hμ : μ ≤ μx.prod volume := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hR (j : ℕ) : MemLp (R j) p.dual.q μ :=
    (memLp_spatialMovingTimeAverage μx p.dual hS (hepos j)).mono_measure hμ
  have hSe : S =ᵐ[μ] f := by
    have hm : μ ≤ volume.restrict (spaceTimeCylinder D a c) := by
      rw [← show cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c)
        from Measure.prod_restrict D (Ioo a c)]
      exact hsub
    filter_upwards [ae_mono hm (ae_restrict_mem ((ho.measurableSet).prod measurableSet_Ioo))]
      with z hz
    change (univ ×ˢ Ioo a c).indicator f z = f z
    exact indicator_of_mem (show z ∈ univ ×ˢ Ioo a c from ⟨mem_univ _, hz.2⟩) _
  have hRt := Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_average_sub
    μx p.dual hS hepos helim
  have hRt' : Tendsto (fun j => eLpNorm (fun z => R j z - f z) p.dual.q μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRt
      (fun _ => bot_le) (fun j => ?_)
    rw [← eLpNorm_congr_ae (hSe.mono fun z hz => congrArg (R j z - ·) hz :
      (fun z => R j z - S z) =ᵐ[μ] fun z => R j z - f z)]
    exact eLpNorm_mono_measure _ hμ
  have hNV {v : Space n × ℝ → ℝ} (hv : MemLp v p.q μ) :
      MemLp (nonlinearValue φ N v) p.q μ := by
    exact MemLp.mul (p := ⊤) (q := p.q) (r := p.q)
      (FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hv hN hL) hφtop
  obtain ⟨B, hB⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hcφ.norm
  have hL0 := FunctionSpaces.Internal.deriv_bound_nonneg hL
  have hNVt := Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul
    hVt (C := B * L) (f := fun j z => nonlinearValue φ N (V j) z - nonlinearValue φ N u z)
    (fun j => Eventually.of_forall fun z => by
      have hh := (FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hN hL).dist_le_mul
        (V j z) (u z)
      have hd : ‖N (V j z) - N (u z)‖ ≤ L * ‖V j z - u z‖ := by
        simpa only [Real.dist_eq, Real.norm_eq_abs, Real.coe_toNNReal _ hL0] using hh
      rw [nonlinearValue, nonlinearValue, ← mul_sub, norm_mul, Pi.sub_apply]
      exact (mul_le_mul (hB (mem_range_self _)) hd (norm_nonneg _)
        (le_trans (norm_nonneg _) (hB (mem_range_self z)))).trans_eq (by ring))
  have hsource := Equation.Internal.LocalEnergy.Weak.tendsto_integral_mul_of_strong_pair p
    ((hf.mono_exponent le_top).mono_measure hsub) (hNV hUm) hR
    (fun j => hNV (hEz j).value_memLp) hRt' hNVt
  apply le_of_tendsto_of_tendsto (ht'.add hflux) hsource
  filter_upwards [helim.eventually (gt_mem_nhds (sub_pos.mpr hec))] with j hj
  exact integral_forward_nonlinear_nonpos ho hb (hepos j) had hde (by linarith)
    (ν := ν) (Λ := Λ) hu hE hφ hcφ hsφ hφ0 hN hJ hder (hN0 _ (hepos j) (by linarith)) hN1 hL

/-- The nonnegative renormalized multiplier on the reflected weak state in
`lem:persistence`, with no L² requirement on the state before truncation. -/
theorem Internal.renormalized_sub_nonpos_of_bounded_multiplier {n : ℕ} {p : Exponent}
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c d e : ℝ} (had : a ≤ d) (hde : d < e) (hec : e < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G)
    (hE : HasEnergyOn p D a c u G)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D d e) (hφ0 : ∀ z, 0 ≤ φ z)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r) (hN0 : ∀ r, 0 ≤ N r) (hN1 : ∀ r, N r ≤ 1)
    {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L) :
    -(∫ z, J (u z) * testTimeDerivative φ z ∂cylinderMeasure D d e) +
      (∫ z, inner ℝ (A z (G z)) (nonlinearGradient φ N u G z) ∂cylinderMeasure D d e) ≤ 0 := by
  simpa only [Pi.zero_apply, zero_mul, integral_zero] using
    renormalized_sub_le_source_of_average_nonneg ho hb had hde hec (ν := ν) (Λ := Λ)
      hu hE hφ hcφ hsφ hφ0 hN hJ hder (fun _ _ _ => Eventually.of_forall fun _ => hN0 _)
      (fun r => (abs_of_nonneg (hN0 r)).symm ▸ hN1 r) hL

/-- The subsolution test in `eq:weak-harnack` with its bounded source. -/
theorem Internal.renormalized_sub_le_source {n : ℕ} (_hn : 2 ≤ n) {p : Exponent}
    (_hp : 2 < p.val) {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c d e : ℝ} (had : a ≤ d) (hde : d < e) (hec : e < c)
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G f)
    (hE : HasEnergyOn p D a c u G)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D d e) (hφ0 : ∀ z, 0 ≤ φ z)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r) (hN0 : ∀ r, 0 ≤ N r) (hN1 : ∀ r, N r ≤ 1)
    {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L) :
    -(∫ z, J (u z) * testTimeDerivative φ z ∂cylinderMeasure D d e) +
      (∫ z, inner ℝ (A z (G z)) (nonlinearGradient φ N u G z) ∂cylinderMeasure D d e) ≤
      ∫ z, f z * nonlinearValue φ N u z ∂cylinderMeasure D d e :=
  renormalized_sub_le_source_of_average_nonneg ho hb had hde hec (ν := ν) (Λ := Λ)
    hu hE hφ hcφ hsφ hφ0 hN hJ hder (fun _ _ _ => Eventually.of_forall fun _ => hN0 _)
    (fun r => (abs_of_nonneg (hN0 r)).symm ▸ hN1 r) hL

/-- The compact quadratic subsolution test used for lower levels in
`eq:weak-harnack`. The positivity condition is needed only on the range
of the independently averaged states. -/
theorem Internal.quadratic_sub_nonpos {n : ℕ} (_hn : 2 ≤ n) {p : Exponent}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c d e : ℝ} (had : a ≤ d) (hde : d < e) (hec : e < c)
    {w : Space n × ℝ → ℝ} {H : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) w H)
    (hE : HasEnergyOn p D a c w H) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ᵐ z ∂cylinderMeasure D a c, 0 ≤ w z ∧ w z ≤ M)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D d e) (hφ0 : ∀ z, 0 ≤ φ z) :
    -(∫ z, (w z)^2/2 * testTimeDerivative φ z ∂cylinderMeasure D d e) +
      (∫ z, inner ℝ (A z (H z)) (φ z • H z + w z • testSpatialGradient φ z)
        ∂cylinderMeasure D d e) ≤ 0 := by
  let χ : ContDiffBump (0 : ℝ) :=
    ⟨M+1, M+2, by positivity, by linarith⟩
  let N := fun r : ℝ => r * χ r
  have hN : ContDiff ℝ ∞ N := contDiff_id.mul χ.contDiff
  have hcN : HasCompactSupport N := χ.hasCompactSupport.mul_left
  obtain ⟨C, hC⟩ := hN.continuous.norm.bddAbove_range_of_hasCompactSupport hcN.norm
  obtain ⟨L, hL⟩ := (hN.continuous_deriv (by simp)).norm.bddAbove_range_of_hasCompactSupport hcN.deriv.norm
  let B := max 1 C
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let N' := fun r => B⁻¹ * N r
  have hN' : ContDiff ℝ 1 N' := contDiff_const.mul (hN.of_le (by simp))
  have hN'd (r : ℝ) : HasDerivAt N' (B⁻¹ * deriv N r) r :=
    ((hN.differentiable (by simp) r).hasDerivAt).const_mul _
  have hN0 (r : ℝ) (hr : 0 ≤ r) : 0 ≤ N' r :=
    mul_nonneg (inv_nonneg.mpr hB.le) (mul_nonneg hr χ.nonneg)
  have hNB (r : ℝ) : |N' r| ≤ 1 := by
    change |B⁻¹*N r| ≤ 1
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hB.le), ← div_eq_inv_mul]
    exact (div_le_one hB).mpr ((hC (mem_range_self r)).trans (le_max_right _ _))
  have hNL (r : ℝ) : |deriv N' r| ≤ B⁻¹*L := by
    rw [(hN'd r).deriv, abs_mul, abs_of_nonneg (inv_nonneg.mpr hB.le)]
    exact mul_le_mul_of_nonneg_left (hL (mem_range_self r)) (inv_nonneg.mpr hB.le)
  let J := fun r : ℝ => ∫ x in (0:ℝ)..r, N' x
  have hJd (r : ℝ) : HasDerivAt J (N' r) r :=
    intervalIntegral.integral_hasDerivAt_right (hN'.continuous.intervalIntegrable 0 r)
      hN'.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hN'.continuous.continuousAt
  have hJ : ContDiff ℝ 1 J := contDiff_one_iff_deriv.mpr
    ⟨fun r => (hJd r).differentiableAt, by
      rw [show deriv J = N' from funext fun r => (hJd r).deriv]
      exact hN'.continuous⟩
  have hN'eq (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ M) :
      N' r = B⁻¹*r ∧ deriv N' r = B⁻¹ := by
    have hr : r ∈ Metric.ball (0 : ℝ) χ.rIn := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr₀]
      exact hr₁.trans_lt (lt_add_one _)
    have hχ := χ.eventuallyEq_one_of_mem_ball hr
    have he : N' =ᶠ[𝓝 r] fun x => B⁻¹ * x :=
      hχ.mono fun x hx => by dsimp only [N', N]; rw [hx, Pi.one_apply, mul_one]
    exact ⟨he.eq_of_nhds, ((hasDerivAt_id r).const_mul B⁻¹ |>.congr_of_eventuallyEq he).deriv.trans (mul_one _)⟩
  have hJeq (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ M) : J r = B⁻¹ * (r^2/2) := by
    have h (x : ℝ) (hx : x ∈ uIcc 0 r) :
        HasDerivAt (fun y : ℝ => B⁻¹ * (y^2/2)) (N' x) x := by
      rw [uIcc_of_le hr₀] at hx
      rw [(hN'eq x hx.1 (hx.2.trans hr₁)).1]
      have h := (((hasDerivAt_id x).pow 2).div_const 2).const_mul B⁻¹
      have he : B⁻¹ * ((2:ℕ) * id x ^ (2-1:ℕ) * 1 / 2) = B⁻¹ * x := by
        norm_num [id]
      rw [he] at h
      exact h
    dsimp only [J]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (hN'.continuous.intervalIntegrable 0 r)]
    ring
  have hA (h : ℝ) (hh : 0 < h) (heh : e ≤ c-h) :
      ∀ᵐ z ∂cylinderMeasure D d e, 0 ≤ N' (averagedValue h a c w z) :=
    (Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue_range hb hE hw hh had
      (by linarith)).mono fun z hz => hN0 _ hz.1
  have h := renormalized_sub_le_source_of_average_nonneg (ν := ν) (Λ := Λ) ho hb
    had hde hec hu hE hφ hcφ hsφ hφ0 hN' hJ hJd hA hNB hNL
  simp only [Pi.zero_apply, zero_mul, integral_zero] at h
  have hsub : cylinderMeasure D d e ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo had hec.le) le_rfl)
  have hJ' : (fun z => J (w z) * testTimeDerivative φ z) =ᵐ[cylinderMeasure D d e]
      fun z => B⁻¹ * ((w z)^2/2 * testTimeDerivative φ z) := by
    filter_upwards [ae_mono hsub hw] with z hz
    rw [hJeq _ hz.1 hz.2, mul_assoc]
  have hF' : (fun z => inner ℝ (A z (H z)) (nonlinearGradient φ N' w H z))
      =ᵐ[cylinderMeasure D d e] fun z => B⁻¹ *
        inner ℝ (A z (H z)) (φ z • H z + w z • testSpatialGradient φ z) := by
    filter_upwards [ae_mono hsub hw] with z hz
    simp only [nonlinearGradient, (hN'eq _ hz.1 hz.2).1, (hN'eq _ hz.1 hz.2).2,
      inner_add_right, real_inner_smul_right]
    ring
  rw [integral_congr_ae hJ', integral_congr_ae hF', integral_const_mul, integral_const_mul,
    ← mul_neg, ← mul_add] at h
  exact nonpos_of_mul_nonpos_right h (inv_pos.mpr hB)

/-- Supersolution testing via the identified, reflected carrier and the
same field. Reflect both scalar functions to preserve the primitive identity. (`eq:weak-harnack`) -/
theorem Internal.source_le_renormalized_super {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hn : 2 ≤ n) (hp : 2 < p.val)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c d e : ℝ} (had : a ≤ d) (hde : d < e) (hec : e < c)
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSupersolutionWith p A (spaceTimeCylinder D a c) u G f)
    (hE : HasEnergyOn p D a c u G)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D d e) (hφ0 : ∀ z, 0 ≤ φ z)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r) (hN0 : ∀ r, 0 ≤ N r) (hN1 : ∀ r, N r ≤ 1)
    {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L) :
    (∫ z, f z * nonlinearValue φ N u z ∂cylinderMeasure D d e) ≤
      -(∫ z, J (u z) * testTimeDerivative φ z ∂cylinderMeasure D d e) +
      (∫ z, inner ℝ (A z (G z)) (nonlinearGradient φ N u G z) ∂cylinderMeasure D d e) := by
  let Nr := fun r : ℝ => N (-r)
  let Jr := fun r : ℝ => -J (-r)
  have hNr : ContDiff ℝ 1 Nr := hN.comp contDiff_neg
  have hJr : ContDiff ℝ 1 Jr := (hJ.comp contDiff_neg).neg
  have hderNr (r : ℝ) : HasDerivAt Nr (-deriv N (-r)) r := by
    have hh := ((hN.differentiable (by simp) (-r)).hasDerivAt).comp r (hasDerivAt_neg r)
    change HasDerivAt Nr (deriv N (-r) * (-1)) r at hh
    rwa [mul_neg, mul_one] at hh
  have hderJr (r : ℝ) : HasDerivAt Jr (Nr r) r := by
    have hh := ((hder (-r)).comp r (hasDerivAt_neg r)).neg
    change HasDerivAt Jr (-(N (-r) * (-1))) r at hh
    rwa [mul_neg, mul_one, neg_neg] at hh
  have hu' := hu.neg (ν := ν) (Λ := Λ)
  have h := Internal.renormalized_sub_le_source hn hp ho hb had hde hec (ν := ν) (Λ := Λ) hu' (HasEnergyOn.Internal.neg_value_gradient hE) hφ hcφ hsφ hφ0
    hNr hJr hderJr (fun r => hN0 (-r)) (fun r => hN1 (-r))
    (fun r => by rw [(hderNr r).deriv, abs_neg]; exact hL (-r))
  have hμ : cylinderMeasure D d e ≤ volume := by
    rw [show cylinderMeasure D d e = volume.restrict (spaceTimeCylinder D d e)
      from Measure.prod_restrict D (Ioo d e)]
    exact Measure.restrict_le_self
  have hg (z : Space n × ℝ) : nonlinearGradient φ Nr (-u) (-G) z =
      nonlinearGradient φ N u G z := by
    simp only [nonlinearGradient, Pi.neg_apply, (hderNr (-u z)).deriv, Nr, neg_neg,
      mul_neg, neg_smul_neg]
  have hFlux : (fun z => inner ℝ (A z ((-G) z)) (nonlinearGradient φ Nr (-u) (-G) z))
      =ᵐ[cylinderMeasure D d e] fun z => -inner ℝ (A z (G z)) (nonlinearGradient φ N u G z) := by
    filter_upwards [ae_mono hμ (IsPStructure.odd (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))]
      with z hz
    rw [hg, Pi.neg_apply, hz, inner_neg_left]
  rw [integral_congr_ae hFlux, integral_neg] at h
  simp only [Jr, Pi.neg_apply, neg_neg, neg_mul, integral_neg] at h
  simp only [nonlinearValue, Nr, Pi.neg_apply, neg_neg] at h ⊢
  linarith only [h]

/-- The homogeneous nonlinear test in `eq:weak-harnack`. -/
theorem Internal.renormalized_sub_nonpos {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    (hp : 2 < p.val) {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c d e : ℝ} (had : a ≤ d) (hde : d < e) (hec : e < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G)
    (hE : HasEnergyOn p D a c u G)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D d e) (hφ0 : ∀ z, 0 ≤ φ z)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r) (hN0 : ∀ r, 0 ≤ N r) (hN1 : ∀ r, N r ≤ 1)
    {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L) :
    -(∫ z, J (u z) * testTimeDerivative φ z ∂cylinderMeasure D d e) +
      (∫ z, inner ℝ (A z (G z)) (nonlinearGradient φ N u G z) ∂cylinderMeasure D d e) ≤ 0 := by
  simpa only [Pi.zero_apply, zero_mul, integral_zero] using
    Internal.renormalized_sub_le_source hn hp ho hb had hde hec (ν := ν) (Λ := Λ) hu hE (hφ.of_le (by simp)) hcφ hsφ hφ0 hN hJ hder hN0 hN1 hL

/-- The homogeneous nonlinear test in `eq:weak-harnack`. -/
theorem Internal.renormalized_super_nonneg {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hn : 2 ≤ n) (hp : 2 < p.val)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c d e : ℝ} (had : a ≤ d) (hde : d < e) (hec : e < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSupersolutionWith p A (spaceTimeCylinder D a c) u G)
    (hE : HasEnergyOn p D a c u G)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D d e) (hφ0 : ∀ z, 0 ≤ φ z)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r) (hN0 : ∀ r, 0 ≤ N r) (hN1 : ∀ r, N r ≤ 1)
    {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L) :
    0 ≤ -(∫ z, J (u z) * testTimeDerivative φ z ∂cylinderMeasure D d e) +
      (∫ z, inner ℝ (A z (G z)) (nonlinearGradient φ N u G z) ∂cylinderMeasure D d e) := by
  simpa only [Pi.zero_apply, zero_mul, integral_zero] using
    Internal.source_le_renormalized_super (ν := ν) (Λ := Λ) hn hp ho hb had hde hec hu hE (hφ.of_le (by simp)) hcφ hsφ hφ0 hN hJ hder hN0 hN1 hL

/-- The nonlinear primitive and actual flux pairings are integrable
on each bounded cutoff cylinder. (`eq:weak-harnack`) -/
theorem renormalized_pairings_integrable {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : Bornology.IsBounded D) {s c : ℝ}
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : MemLp u p.q (cylinderMeasure D s c))
    (hG : MemLp G p.q (cylinderMeasure D s c))
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r) {M L : ℝ}
    (hNb : ∀ r, |N r| ≤ M) (hNL : ∀ r, |deriv N r| ≤ L) :
    let μ := cylinderMeasure D s c
    Integrable (fun z => J (u z) * testTimeDerivative φ z) μ ∧
    Integrable (fun z => inner ℝ (A z (G z)) (nonlinearGradient φ N u G z)) μ := by
  let μ := cylinderMeasure D s c
  have hμ : μ ≤ volume := by
    change cylinderMeasure D s c ≤ volume
    rw [show cylinderMeasure D s c = volume.restrict (spaceTimeCylinder D s c)
      from Measure.prod_restrict D (Ioo s c)]
    exact Measure.restrict_le_self
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo s c)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo s c))))
  have hφTop : MemLp φ ⊤ μ := hφ.continuous.memLp_of_hasCompactSupport hcφ
  have hJN : ∀ r, |deriv J r| ≤ M := fun r => (hder r).deriv.symm ▸ hNb r
  have hJU := FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp
    hu hJ hJN
  have hNU := FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp
    hu hN hNL
  have hdt : MemLp (testTimeDerivative φ) ⊤ μ :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply ℝ (0,1))
  have hdφ := Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 hφ hcφ ⊤ μ
  have hg1 : MemLp (fun z => φ z • (deriv N (u z) • G z)) p.q μ :=
    (FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound
      hu.1 hG hN hNL).smul hφTop
  have hg2 : MemLp (fun z => N (u z) • testSpatialGradient φ z) p.q μ := hdφ.smul hNU
  have hg : MemLp (nonlinearGradient φ N u G) p.q μ := by
    apply (hg1.add hg2).ae_eq
    filter_upwards with z
    change φ z • (deriv N (u z) • G z) + N (u z) • testSpatialGradient φ z =
      nonlinearGradient φ N u G z
    rw [nonlinearGradient, smul_smul]
  exact ⟨(hJU.integrable p.q_one_lt.le).mul_of_top_left hdt,
    Analysis.Internal.integrable_dual_inner p (memLp_flux p (ν := ν) (Λ := Λ) A hμ hG) hg⟩

/-- The primitive of the smooth positive multiplier used in `lem:persistence`
approximates the positive part with error at most the transition width. -/
theorem Internal.integral_smoothTransition_bounds {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    let J := ∫ t in (0 : ℝ)..r, Real.smoothTransition (t / ε)
    0 ≤ J ∧ J ≤ max r 0 ∧ max r 0 - ε ≤ J := by
  let N := fun t => Real.smoothTransition (t / ε)
  have hc : Continuous N := Real.smoothTransition.continuous.comp (continuous_id.div_const ε)
  have hN0 (t : ℝ) : 0 ≤ N t := Real.smoothTransition.nonneg _
  have hN1 (t : ℝ) : N t ≤ 1 := Real.smoothTransition.le_one _
  change 0 ≤ (∫ t in (0 : ℝ)..r, N t) ∧ (∫ t in (0 : ℝ)..r, N t) ≤ max r 0 ∧
    max r 0 - ε ≤ (∫ t in (0 : ℝ)..r, N t)
  rcases le_or_gt r 0 with hr | hr
  · have hzero : (∫ t in (0 : ℝ)..r, N t) = 0 := by
      rw [intervalIntegral.integral_symm, neg_eq_zero]
      rw [intervalIntegral.integral_of_le hr]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc r 0) measurableSet_Ioc] with t ht
      exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht.2 hε.le)
    simp [hzero, max_eq_right hr, hε.le]
  · have h0 := intervalIntegral.integral_nonneg_of_forall hr.le hN0 (μ := volume)
    have h1 : (∫ t in (0 : ℝ)..r, N t) ≤ r := by
      calc
        _ ≤ ∫ _ in (0 : ℝ)..r, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hr.le (hc.intervalIntegrable _ _)
            (intervalIntegrable_const) (fun t _ => hN1 t)
        _ = _ := by simp
    rw [max_eq_left hr.le]
    refine ⟨h0, h1, ?_⟩
    by_cases h : r ≤ ε
    · exact (sub_nonpos.mpr h).trans h0
    have hh : ε ≤ r := le_of_not_ge h
    have htail : (∫ t in ε..r, N t) = r - ε := by
      calc
        _ = ∫ _ in ε..r, (1 : ℝ) := intervalIntegral.integral_congr fun t ht =>
          Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).mpr
            (by rw [one_mul, ← min_eq_left hh]; exact ht.1))
        _ = _ := by simp
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 ε) (hc.intervalIntegrable ε r), htail]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg_of_forall hε.le hN0)

open Equation.Internal.LocalEnergy.Weak
  (cappedPositivePart cappedPositiveEnergy memLp_cappedPositiveEnergy lipschitz_joint_residual_nonneg)
open Equation.Internal.LocalEnergy.Weak.Renormalized
  (testTimeDerivative_eq_zero_of_notMem_tsupport nonlinearGradient_eq_zero)

/-- Taking a primitive preserves the derivative required by the signed test in
`eq:coefficient-equation` (forthcoming revision of arXiv:2610.26466). -/
private theorem primitive_contDiff_hasDerivAt {N : ℝ → ℝ} (hN : Continuous N) :
    ContDiff ℝ 1 (fun r => ∫ s in (0 : ℝ)..r, N s) ∧
      ∀ r, HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, N s) (N r) r := by
  have hd (r : ℝ) := intervalIntegral.integral_hasDerivAt_right (hN.intervalIntegrable 0 r)
    (hN.stronglyMeasurableAtFilter volume (𝓝 r)) hN.continuousAt
  exact ⟨contDiff_one_iff_deriv.mpr ⟨fun r => (hd r).differentiableAt,
    (funext fun r => (hd r).deriv).symm ▸ hN⟩, hd⟩

/-- Smooth caps with derivative in `[0,1]` give the strict-band test in
`lem:perron-irregularity`. The two corner values are handled on the original gradient. -/
private theorem exists_smooth_caps (M : ℝ) (hM : 0 < M) :
    ∃ W : ℕ → ℝ → ℝ, (∀ j, ContDiff ℝ 1 (W j)) ∧ (∀ j r, 0 ≤ W j r ∧ W j r ≤ M) ∧
      (∀ j r, 0 ≤ deriv (W j) r ∧ deriv (W j) r ≤ 1) ∧
      (∀ r, Tendsto (fun j => W j r) atTop (𝓝 (cappedPositivePart M r))) ∧
      ∀ r, r ≠ 0 → r ≠ M →
        Tendsto (fun j => deriv (W j) r) atTop (𝓝 (if 0 < r ∧ r < M then 1 else 0)) := by
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have he (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have helim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let N (j : ℕ) (r : ℝ) := Real.smoothTransition (r / ε j)
  let J (j : ℕ) (r : ℝ) := ∫ t in (0 : ℝ)..r, N j t
  let W (j : ℕ) (r : ℝ) := J j r - J j (r - M)
  have hN (j : ℕ) : Continuous (N j) :=
    Real.smoothTransition.continuous.comp (continuous_id.div_const _)
  have hJ (j : ℕ) := primitive_contDiff_hasDerivAt (hN j)
  have hW (j : ℕ) : ContDiff ℝ 1 (W j) :=
    (hJ j).1.sub ((hJ j).1.comp (contDiff_id.sub contDiff_const))
  have hd (j : ℕ) (r : ℝ) : HasDerivAt (W j) (N j r - N j (r - M)) r := by
    have hshift : HasDerivAt (fun x : ℝ => x-M) 1 r := (hasDerivAt_id r).sub_const M
    have hc : HasDerivAt (fun x => J j (x-M)) (N j (r-M)) r := by
      simpa only [Function.comp_def, mul_one] using ((hJ j).2 (r-M)).comp r hshift
    exact ((hJ j).2 r).sub hc
  have hWb (j : ℕ) (r : ℝ) : 0 ≤ W j r ∧ W j r ≤ M := by
    have hw : W j r = ∫ t in (r-M)..r, N j t := by
      dsimp only [W, J]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hN j).intervalIntegrable 0 (r-M)) ((hN j).intervalIntegrable (r-M) r)]
      ring
    rw [hw]
    have hr : r-M ≤ r := sub_le_self _ hM.le
    refine ⟨intervalIntegral.integral_nonneg_of_forall hr (fun _ => Real.smoothTransition.nonneg _), ?_⟩
    calc
      _ ≤ ∫ _ in (r-M)..r, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hr ((hN j).intervalIntegrable _ _)
          intervalIntegrable_const (fun _ _ => Real.smoothTransition.le_one _)
      _ = M := by simp
  have hJlim (r : ℝ) : Tendsto (fun j => J j r) atTop (𝓝 (max r 0)) := by
    have hl : Tendsto (fun j => max r 0 - ε j) atTop (𝓝 (max r 0)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := max r 0)).sub helim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun j => (Internal.integral_smoothTransition_bounds (he j) r).2.2)
      (fun j => (Internal.integral_smoothTransition_bounds (he j) r).2.1)
  have hNlim (r : ℝ) : Tendsto (fun j => N j r) atTop (𝓝 (if 0 < r then 1 else 0)) := by
    by_cases hr : 0 < r
    · rw [if_pos hr]
      apply tendsto_const_nhds.congr'
      filter_upwards [helim.eventually (gt_mem_nhds hr)] with j hj
      exact (Real.smoothTransition.one_of_one_le ((le_div_iff₀ (he j)).2
        (by simpa only [one_mul] using hj.le))).symm
    · rw [if_neg hr]
      exact tendsto_const_nhds.congr fun j =>
        (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (le_of_not_gt hr) (he j).le)).symm
  refine ⟨W, hW, hWb, ?_, ?_, ?_⟩
  · intro j r
    rw [(hd j r).deriv]
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_self r hM.le) (he j).le)),
      (sub_le_self _ (Real.smoothTransition.nonneg _)).trans (Real.smoothTransition.le_one _)⟩
  · intro r
    have hh := (hJlim r).sub (hJlim (r-M))
    have hr : max r 0 - max (r-M) 0 = cappedPositivePart M r := by
      unfold cappedPositivePart
      rcases le_or_gt r 0 with h | h
      · rw [max_eq_right h, max_eq_right (by linarith), min_eq_right hM.le, sub_zero]
      rw [max_eq_left h.le]
      rcases le_or_gt r M with h' | h'
      · rw [max_eq_right (sub_nonpos.mpr h'), min_eq_right h', sub_zero]
      · rw [max_eq_left (sub_nonneg.mpr h'.le), min_eq_left h'.le]; ring
    rw [← hr]
    exact hh
  · intro r _hr hM'
    have hh := (hNlim r).sub (hNlim (r-M))
    simp only [show (fun j => deriv (W j) r) = fun j => N j r - N j (r-M)
      from funext fun j => (hd j r).deriv]
    convert hh using 2
    rcases le_or_gt r 0 with h | h
    · simp [not_lt.mpr h, show ¬ 0 < r-M by linarith]
    rcases lt_or_gt_of_ne hM' with h' | h'
    · simp [h, h', not_lt.mpr (sub_nonpos.mpr h'.le)]
    · simp [h, sub_pos.mpr h', not_lt.mpr h'.le]

/-- The buffered smooth-cutoff form of the cap in `lem:perron-irregularity`. -/
private theorem capped_smooth_distribution {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    (hp : 2 < p.val) {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {a b c : ℝ} (hac : a < c) (hcb : c < b)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSupersolutionWith p A (spaceTimeCylinder D a b) u G)
    (hE : HasEnergyOn p D a b u G) (k M : ℝ) (hM : 0 < M)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D a c) (hφ01 : ∀ z, 0 ≤ φ z ∧ φ z ≤ 1) :
    let E := fun z => cappedPositiveEnergy M (k-u z)
    let B := fun z => if k-M < u z ∧ u z < k then inner ℝ (A z (G z)) (G z) else 0
    let F := fun z => cappedPositivePart M (k-u z) • A z (G z)
    0 ≤ (∫ z, E z * testTimeDerivative φ z ∂cylinderMeasure D a b) -
      (∫ z, B z * φ z ∂cylinderMeasure D a b) +
      ∫ z, inner ℝ (F z) (testSpatialGradient φ z) ∂cylinderMeasure D a b := by
  let μ := cylinderMeasure D a b
  let P := fun z => A z (G z)
  let E := fun z => cappedPositiveEnergy M (k-u z)
  let B := fun z => if k-M < u z ∧ u z < k then inner ℝ (P z) (G z) else 0
  let F := fun z => cappedPositivePart M (k-u z) • P z
  have hμ : μ ≤ volume := by
    rw [show μ = volume.restrict (spaceTimeCylinder D a b) from Measure.prod_restrict _ _]
    exact Measure.restrict_le_self
  have hloc (f : Space n × ℝ → ℝ) (hf : ∀ z ∉ tsupport φ, f z = 0) :
      (∫ z, f z ∂cylinderMeasure D a c) = ∫ z, f z ∂μ := by
    rw [show cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c) from Measure.prod_restrict _ _,
      show μ = volume.restrict (spaceTimeCylinder D a b) from Measure.prod_restrict _ _]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hf z (fun h => hz (hsφ h))),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := spaceTimeCylinder D a b) (fun z hz => hf z
        (fun h => hz ((Set.prod_mono subset_rfl (Ioo_subset_Ioo_right hcb.le)) (hsφ h))))]
  obtain ⟨W, hW, hWb, hdW, hWlim, hdlim⟩ := exists_smooth_caps M hM
  let J (j : ℕ) (r : ℝ) := ∫ s in (0 : ℝ)..r, W j s
  have hJ (j : ℕ) := primitive_contDiff_hasDerivAt (hW j).continuous
  have hJb (j : ℕ) (r : ℝ) : ‖J j r‖ ≤ M * ‖r‖ := by
    simpa only [J, sub_zero, Real.norm_eq_abs] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r)
        (f := W j) (fun s _ => by rw [Real.norm_of_nonneg (hWb j s).1]; exact (hWb j s).2))
  have hJlim (r : ℝ) : Tendsto (fun j => J j r) atTop (𝓝 (cappedPositiveEnergy M r)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    · exact Eventually.of_forall fun j => (hW j).continuous.aestronglyMeasurable
    · exact Eventually.of_forall fun j => Eventually.of_forall fun s _ => by
        rw [Real.norm_of_nonneg (hWb j s).1]; exact (hWb j s).2
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun s _ => hWlim s
  let N (j : ℕ) (r : ℝ) := (W j (k-r))/M
  let I (j : ℕ) (r : ℝ) := (-J j (k-r))/M
  have hN (j : ℕ) : ContDiff ℝ 1 (N j) :=
    ((hW j).comp (contDiff_const.sub contDiff_id)).div_const M
  have hI (j : ℕ) : ContDiff ℝ 1 (I j) :=
    (((hJ j).1.comp (contDiff_const.sub contDiff_id)).neg).div_const M
  have hdN (j : ℕ) (r : ℝ) : HasDerivAt (N j) (-(deriv (W j) (k-r))/M) r := by
    simpa only [N, Function.comp_apply, id_eq, zero_sub, mul_neg, mul_one] using
      ((((hW j).differentiable (by simp) (k-r)).hasDerivAt.comp r
        ((hasDerivAt_const r k).sub (hasDerivAt_id r))).div_const M)
  have hdI (j : ℕ) (r : ℝ) : HasDerivAt (I j) (N j r) r := by
    simpa only [I, J, N, Pi.neg_apply, Function.comp_apply, id_eq, zero_sub, mul_neg, mul_one, neg_neg] using
      ((((hJ j).2 (k-r)).comp r ((hasDerivAt_const r k).sub (hasDerivAt_id r))).neg.div_const M)
  have hP := Propagation.memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hE.gradient_memLp
  have hinner := Analysis.Internal.integrable_dual_inner p hP hE.gradient_memLp
  have hcross := Analysis.Internal.integrable_dual_inner p hP
    ((memLp_testSpatialGradient_C1 hφ hcφ p.q volume).mono_measure hμ)
  have hφtop : MemLp φ ⊤ μ :=
    memLp_top_of_bound hφ.continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hφ01 z).1]; exact (hφ01 z).2)
  have hdt : MemLp (testTimeDerivative φ) ⊤ μ :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (μ := volume) (hcφ.fderiv_apply ℝ (0,1))).mono_measure hμ
  let T (j : ℕ) := fun z => J j (k-u z) * testTimeDerivative φ z
  let C (j : ℕ) := fun z => deriv (W j) (k-u z) * (inner ℝ (P z) (G z)*φ z)
  let X (j : ℕ) := fun z => W j (k-u z) * inner ℝ (P z) (testSpatialGradient φ z)
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hU := (integrable_const k).sub (hE.value_memLp.integrable p.q_one_lt.le)
  have hCt := hinner.mul_of_top_left hφtop
  have hC (j : ℕ) : Integrable (C j) μ := hCt.norm.mono'
    (((hW j).continuous_deriv (by simp)).comp_aestronglyMeasurable hU.1 |>.mul hCt.1)
    (Eventually.of_forall fun z => by
      dsimp only [C]
      rw [norm_mul, Real.norm_of_nonneg (hdW j _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hdW j _).2)
  have hX (j : ℕ) : Integrable (X j) μ := (hcross.norm.const_mul M).mono'
    (((hW j).continuous.comp_aestronglyMeasurable hU.1).mul hcross.1)
    (Eventually.of_forall fun z => by
      dsimp only [X]
      rw [norm_mul, Real.norm_of_nonneg (hWb j _).1]
      exact mul_le_mul_of_nonneg_right (hWb j _).2 (norm_nonneg _))
  have hsgn (j : ℕ) : 0 ≤ (∫ z, T j z ∂μ) - (∫ z, C j z ∂μ) + ∫ z, X j z ∂μ := by
    have h := Internal.source_le_renormalized_super (ν := ν) (Λ := Λ) hn hp hD hbD le_rfl hac hcb
      hu hE hφ hcφ hsφ (fun z => (hφ01 z).1) (hN j) (hI j) (hdI j)
      (fun r => div_nonneg (hWb j _).1 hM.le) (fun r => (div_le_one hM).2 (hWb j _).2)
      (L := 1/M) (fun r => by
        rw [(hdN j r).deriv, abs_div, abs_neg, abs_of_pos hM, abs_of_nonneg (hdW j _).1]
        exact div_le_div_of_nonneg_right (hdW j _).2 hM.le)
    simp only [Pi.zero_apply, zero_mul, integral_zero] at h
    rw [hloc _ (fun z hz => by rw [testTimeDerivative_eq_zero_of_notMem_tsupport hz, mul_zero]),
      hloc _ (fun z hz => by rw [nonlinearGradient_eq_zero φ (N j) u G hz, inner_zero_right])] at h
    have ht : (fun z => I j (u z) * testTimeDerivative φ z) = fun z => -(T j z / M) := by
      funext z; dsimp only [I, T]; ring
    have hx : (fun z => inner ℝ (P z) (nonlinearGradient φ (N j) u G z)) =
        fun z => M⁻¹ * (-C j z + X j z) := by
      funext z
      simp only [nonlinearGradient, (hdN j _).deriv, inner_add_right, real_inner_smul_right,
        N, C, X]
      ring
    change 0 ≤ -(∫ z, I j (u z) * testTimeDerivative φ z ∂μ) +
      ∫ z, inner ℝ (P z) (nonlinearGradient φ (N j) u G z) ∂μ at h
    have hadd := integral_add (hC j).neg (hX j)
    simp only [Pi.neg_apply] at hadd
    rw [ht, hx, integral_neg, integral_div, integral_const_mul, hadd, integral_neg,
      neg_neg, div_eq_mul_inv] at h
    apply nonneg_of_mul_nonneg_right _ (inv_pos.mpr hM)
    linarith only [h]
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun z => M * ‖k-u z‖ * ‖testTimeDerivative φ z‖)
    (Eventually.of_forall fun j => ((hJ j).1.continuous.comp_aestronglyMeasurable hU.1).mul hdt.1)
    (Eventually.of_forall fun j => Eventually.of_forall fun z => by
      change ‖J j (k-u z) * testTimeDerivative φ z‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hJb j _) (norm_nonneg _))
    (hU.norm.const_mul M |>.mul_of_top_left hdt.norm)
    (Eventually.of_forall fun z => (hJlim (k-u z)).mul tendsto_const_nhds)
  have hx := tendsto_integral_filter_of_dominated_convergence
    (fun z => M * ‖inner ℝ (P z) (testSpatialGradient φ z)‖)
    (Eventually.of_forall fun j => (hX j).1)
    (Eventually.of_forall fun j => Eventually.of_forall fun z => by
      change ‖W j (k-u z) * inner ℝ (P z) (testSpatialGradient φ z)‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (hWb j _).1]
      exact mul_le_mul_of_nonneg_right (hWb j _).2 (norm_nonneg _))
    (hcross.norm.const_mul M)
    (Eventually.of_forall fun z => (hWlim (k-u z)).mul tendsto_const_nhds)
  have hd : ∀ᵐ z ∂μ, Tendsto (fun j => C j z) atTop (𝓝 (B z * φ z)) := by
    filter_upwards [HasEnergyOn.Internal.gradient_zero_on_level hE hD hbD k,
      HasEnergyOn.Internal.gradient_zero_on_level hE hD hbD (k-M)] with z hz₁ hz₂
    by_cases h₁ : u z = k
    · simp [C, B, h₁, hz₁ h₁]
    by_cases h₂ : u z = k-M
    · simp [C, B, h₂, hz₂ h₂]
    have h := (hdlim (k-u z) (by exact sub_ne_zero.mpr (Ne.symm h₁)) (by
      intro he; apply h₂; linarith only [he])).mul
      (tendsto_const_nhds (x := inner ℝ (P z) (G z)*φ z))
    by_cases hw : k-M < u z ∧ u z < k
    · have h' : 0 < k-u z ∧ k-u z < M := ⟨by linarith [hw.2], by linarith [hw.1]⟩
      simpa only [C, B, if_pos hw, if_pos h', one_mul] using h
    · have h' : ¬ (0 < k-u z ∧ k-u z < M) :=
        fun h'' => hw ⟨by linarith [h''.2], by linarith [h''.1]⟩
      simpa only [C, B, if_neg hw, if_neg h', zero_mul] using h
  have hc := tendsto_integral_filter_of_dominated_convergence (fun z => ‖inner ℝ (P z) (G z) * φ z‖)
    (Eventually.of_forall fun j => (hC j).1)
    (Eventually.of_forall fun j => Eventually.of_forall fun z => by
      change ‖deriv (W j) (k-u z) * (inner ℝ (P z) (G z) * φ z)‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (hdW j _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hdW j _).2)
    hCt.norm hd
  simpa only [F, real_inner_smul_left] using
    ge_of_tendsto ((ht.sub hc).add hx) (Eventually.of_forall hsgn)

/-- Local capped lower testing for `lem:perron-irregularity` with the actual
flux and a compact Lipschitz cutoff. Both ends of the weak cylinder have room. -/
theorem capped_lipschitz_distribution {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    (hp : 2 < p.val) {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSupersolutionWith p A U u G)
    (D : Set (Space n)) (hD : IsOpen D) (hcD : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (k M : ℝ) (hM : 0 < M) (c : ℝ) (hcb : c < b)
    (η : Space n × ℝ → ℝ) (L : ℝ≥0) (hη : LipschitzWith L η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ spaceTimeCylinder D a c) (hη01 : ∀ z, 0 ≤ η z ∧ η z ≤ 1) :
    let μ := cylinderMeasure D a b
    let E := fun z => cappedPositiveEnergy M (k-u z)
    let B := fun z => if k-M < u z ∧ u z < k then inner ℝ (A z (G z)) (G z) else 0
    let X := fun z => min M (max (k-u z) 0) * inner ℝ (A z (G z)) (testSpatialGradient η z)
    Integrable (fun z => E z * testTimeDerivative η z) μ ∧ Integrable (fun z => B z * η z) μ ∧
      Integrable X μ ∧ (∫ z, B z * η z ∂μ) ≤
        (∫ z, E z * testTimeDerivative η z ∂μ) + ∫ z, X z ∂μ := by
  let μ := cylinderMeasure D a b
  let E := fun z => cappedPositiveEnergy M (k-u z)
  let B := fun z => if k-M < u z ∧ u z < k then inner ℝ (A z (G z)) (G z) else 0
  let W := fun z => cappedPositivePart M (k-u z)
  let F := fun z => W z • A z (G z)
  have hμ : μ ≤ volume := by
    rw [show μ = volume.restrict (spaceTimeCylinder D a b) from Measure.prod_restrict _ _]
    exact Measure.restrict_le_self
  have hbD := hcD.isBounded.subset subset_closure
  have hE := hu.1.rawEnergy.2.2 D hD hcD a b hab hQ
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hEm : MemLp E p.q μ := memLp_cappedPositiveEnergy hE.value_memLp k M hM.le
  have hP := Propagation.memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hE.gradient_memLp
  have hW : MemLp W ⊤ μ := by
    apply memLp_top_of_bound (((Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz M).continuous).comp_aestronglyMeasurable (aestronglyMeasurable_const.sub hE.value_memLp.1)) M
    filter_upwards with z
    change ‖min M (max (k-u z) 0)‖ ≤ M
    rw [Real.norm_of_nonneg (le_min hM.le (le_max_right _ _))]
    exact min_le_left _ _
  have hBm : Integrable B μ := by
    have hs : NullMeasurableSet {z | k-M < u z ∧ u z < k} μ :=
      (nullMeasurableSet_lt aemeasurable_const hE.value_memLp.1.aemeasurable).inter
        (nullMeasurableSet_lt hE.value_memLp.1.aemeasurable aemeasurable_const)
    apply ((Analysis.Internal.integrable_dual_inner p hP hE.gradient_memLp).indicator₀ hs).congr
    exact Eventually.of_forall fun z => by simp only [B, Set.indicator_apply, Set.mem_ofPred_eq]
  have hsign (φ : Space n × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
      (hsφ : tsupport φ ⊆ spaceTimeCylinder D a c) (hφ01 : ∀ z, 0 ≤ φ z ∧ φ z ≤ 1) :
      0 ≤ (∫ z, E z * testTimeDerivative φ z ∂μ) - (∫ z, B z * φ z ∂μ) +
        ∫ z, inner ℝ (F z) (testSpatialGradient φ z) ∂μ := by
    by_cases hac : a < c
    · exact capped_smooth_distribution (ν := ν) (Λ := Λ) hn hp hD hbD hac hcb
        (hu.restrict (hD.prod isOpen_Ioo) ((Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hQ))
        hE k M hM hφ hcφ hsφ hφ01
    · have hzero : φ = 0 := by
        funext z
        exact image_eq_zero_of_notMem_tsupport (fun hz => not_lt_of_ge (le_of_not_gt hac)
          ((hsφ hz).2.1.trans (hsφ hz).2.2))
      have hg (z : Space n × ℝ) : testSpatialGradient φ z = 0 := by
        rw [hzero]
        ext i
        simp [testSpatialGradient]
      simp only [hg, inner_zero_right, integral_zero, add_zero]
      simp [hzero, testTimeDerivative]
  obtain ⟨hTi, hAi, hXi, hineq⟩ := lipschitz_joint_residual_nonneg p hμ
    (spaceTimeCylinder D a c) (hD.prod isOpen_Ioo) E B F hEm hBm (hP.smul hW)
    hsign hη hcη hsη hη01
  simp only [F, W, cappedPositivePart, real_inner_smul_left] at hXi hineq
  exact ⟨hTi, hAi, hXi, by linarith only [hineq]⟩

/-- The integral sign in the capped test for `lem:perron-irregularity`
forces the time derivative to vanish on the active band of a falling cutoff. -/
private theorem falling_cutoff_forces_inactive {n : ℕ}
    {u : Space n × ℝ → ℝ} {F : Space n × ℝ → HilbertVec n}
    {η : Space n × ℝ → ℝ} {μ : Measure (Space n × ℝ)} {k M : ℝ} (hM : 0 < M)
    (hsp : ∀ᵐ y ∂μ, u y < k → testSpatialGradient η y = 0)
    (htime : ∀ᵐ y ∂μ, u y < k → testTimeDerivative η y ≤ 0)
    (hTi : Integrable (fun y => cappedPositiveEnergy M (k-u y)*testTimeDerivative η y) μ)
    (hineq : 0 ≤ (∫ y, cappedPositiveEnergy M (k-u y)*testTimeDerivative η y ∂μ) +
      ∫ y, cappedPositivePart M (k-u y)*inner ℝ (F y) (testSpatialGradient η y) ∂μ) :
    ∀ᵐ y ∂μ, u y < k → testTimeDerivative η y = 0 := by
  have hXzero : (fun y => cappedPositivePart M (k-u y)*
      inner ℝ (F y) (testSpatialGradient η y)) =ᵐ[μ] 0 := by
    filter_upwards [hsp] with y hy
    by_cases hactive : u y < k
    · simp only [hy hactive, inner_zero_right, mul_zero, Pi.zero_apply]
    · have hz : cappedPositivePart M (k-u y) = 0 := by
        rw [cappedPositivePart, max_eq_right (sub_nonpos.mpr (le_of_not_gt hactive)), min_eq_right hM.le]
      rw [hz, zero_mul]; rfl
  have hTnonpos : ∀ᵐ y ∂μ,
      cappedPositiveEnergy M (k-u y)*testTimeDerivative η y ≤ 0 := by
    filter_upwards [htime] with y hy
    by_cases hactive : u y < k
    · exact mul_nonpos_of_nonneg_of_nonpos (Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hM.le _) (hy hactive)
    · rw [Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_zero_of_nonpos hM.le (sub_nonpos.mpr (le_of_not_gt hactive)), zero_mul]
  have hTnonneg : 0 ≤ ∫ y, cappedPositiveEnergy M (k-u y)*testTimeDerivative η y
      ∂μ := by
    rw [integral_congr_ae hXzero] at hineq
    simp only [Pi.zero_apply, integral_zero, add_zero] at hineq
    exact hineq
  have hTzero : (∫ y, cappedPositiveEnergy M (k-u y)*testTimeDerivative η y
      ∂μ) = 0 :=
    le_antisymm (integral_nonpos_of_ae hTnonpos) hTnonneg
  have hnegzero : (∫ y, -(cappedPositiveEnergy M (k-u y)*testTimeDerivative η y)
      ∂μ) = 0 := by rw [integral_neg, hTzero, neg_zero]
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (hTnonpos.mono fun _ h => neg_nonneg.mpr h) hTi.neg).mp hnegzero
  filter_upwards [hae] with y hy hactive
  have hepos := PParabolic.Supersolutions.Internal.Comparison.cappedPositiveEnergy_pos hM (sub_pos.mpr hactive)
  have hprod : cappedPositiveEnergy M (k-u y)*testTimeDerivative η y = 0 := neg_eq_zero.mp hy
  exact (mul_eq_zero.mp hprod).resolve_left hepos.ne'

/-- The falling-cutoff application of `lem:perron-irregularity` to a
reflected comparator, with its designated reflected gradient. -/
theorem reflected_falling_cutoff_forces_inactive {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    (hp : 2 < p.val) {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {U : Set (Space n × ℝ)} {v : Space n × ℝ → ℝ}
    {H : Space n × ℝ → HilbertVec n} (hv : IsWeakSubsolutionWith p A U v H)
    (D : Set (Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (k M : ℝ) (hM : 0 < M) (c : ℝ) (hcb : c < b)
    (η : Space n × ℝ → ℝ) (L : ℝ≥0) (hη : LipschitzWith L η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ spaceTimeCylinder D a c)
    (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1)
    (hsp : ∀ᵐ y ∂cylinderMeasure D a b,
      -v y < k → testSpatialGradient η y = 0)
    (htime : ∀ᵐ y ∂cylinderMeasure D a b,
      -v y < k → testTimeDerivative η y ≤ 0) :
    ∀ᵐ y ∂cylinderMeasure D a b,
      -v y < k → testTimeDerivative η y = 0 := by
  let u := -v
  let G := -H
  have hu : IsWeakSupersolutionWith p A U u G := by
    simpa only [neg_zero] using hv.neg (ν := ν) (Λ := Λ)
  change ∀ᵐ y ∂cylinderMeasure D a b, u y < k → testTimeDerivative η y = 0
  change (∀ᵐ y ∂cylinderMeasure D a b, u y < k → testSpatialGradient η y = 0) at hsp
  change (∀ᵐ y ∂cylinderMeasure D a b, u y < k → testTimeDerivative η y ≤ 0) at htime
  obtain ⟨hTi, _, _, hineq⟩ :=
    capped_lipschitz_distribution (ν := ν) (Λ := Λ) hn hp hu D hD hc a b hab hQ k M hM c hcb η L hη hcη hsη hη01
  dsimp only at hTi hineq
  have hμ : cylinderMeasure D a b ≤ volume := by
    rw [show cylinderMeasure D a b = volume.restrict (spaceTimeCylinder D a b)
      from Measure.prod_restrict _ _]
    exact Measure.restrict_le_self
  have hA0 : 0 ≤ ∫ y, (if k-M < u y ∧ u y < k then inner ℝ (A y (G y)) (G y) else 0)*η y
      ∂cylinderMeasure D a b := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_flux_bounds p (ν := ν) (Λ := Λ) A hμ] with y hy
    apply mul_nonneg _ (hη01 y).1
    split_ifs
    · exact (mul_nonneg (IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)).le
        (Real.rpow_nonneg (norm_nonneg _) _)).trans (hy (G y) 0).1
    · exact le_rfl
  change _ ≤ _ + ∫ y, cappedPositivePart M (k-u y) * inner ℝ (A y (G y)) (testSpatialGradient η y) ∂cylinderMeasure D a b at hineq
  exact falling_cutoff_forces_inactive hM hsp htime hTi (hA0.trans hineq)

/-- A regularized power multiplier for the KP tests in
`subsec:homogeneous-lower` and the logarithmic primitive at exponent `-1`.
The normalized multiplier agrees with the prescribed test on the full
bounded range, including the derivatives at either endpoint. -/
theorem exists_regularized_power_test {ρ M e : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M) :
    ∃ (B : ℝ) (N J : ℝ → ℝ) (K : ℝ), 0 < B ∧
      ContDiff ℝ 1 N ∧ ContDiff ℝ 1 J ∧ (∀ r, HasDerivAt J (N r) r) ∧
      (∀ r, 0 ≤ N r ∧ N r ≤ 1 ∧ |deriv N r| ≤ K) ∧
      ∀ r ∈ Icc 0 M, N r = (r+ρ)^e/B ∧ deriv N r = e*(r+ρ)^(e-1)/B ∧
        J r = (if e = -1 then Real.log (r+ρ) else (r+ρ)^(e+1)/(e+1))/B := by
  let θ (r : ℝ) := Real.smoothTransition (2+4*r/ρ)
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp (by fun_prop)
  let V (r : ℝ) := ρ/2 + (r+ρ/2)*θ r
  have hV : ContDiff ℝ ∞ V :=
    contDiff_const.add ((contDiff_id.add contDiff_const).mul hθ)
  have hVpos (r : ℝ) : 0 < V r := by
    rcases le_or_gt r (-ρ/2) with hr | hr
    · have hzero : θ r = 0 := by
        apply Real.smoothTransition.zero_of_nonpos
        have h := (div_le_iff₀ hρ).2 (show 4*r ≤ -2*ρ by linarith)
        linarith
      simp only [V, hzero, mul_zero, add_zero]
      positivity
    · exact add_pos_of_pos_of_nonneg (by positivity)
        (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))
  have hVe (r : ℝ) (hr : 0 ≤ r) : V =ᶠ[𝓝 r] fun x => x+ρ := by
    filter_upwards [lt_mem_nhds (show -ρ/4 < r by linarith)] with x hx
    have hh : θ x = 1 := Real.smoothTransition.one_of_one_le (by
      have h := (le_div_iff₀ hρ).2 (show -1*ρ ≤ 4*x by linarith)
      linarith)
    simp only [V, hh, mul_one]
    ring
  let χ : ContDiffBump (0 : ℝ) := ⟨M+1,M+2,by positivity,by linarith⟩
  let F (r : ℝ) := (V r)^e*χ r
  have hF : ContDiff ℝ 1 F :=
    ((hV.of_le (by simp)).rpow_const_of_ne fun r => (hVpos r).ne').mul χ.contDiff
  have hcF : HasCompactSupport F := χ.hasCompactSupport.mul_left
  obtain ⟨B₀,hB₀⟩ := hF.continuous.norm.bddAbove_range_of_hasCompactSupport hcF.norm
  let B := max B₀ 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  let N (r : ℝ) := F r/B
  have hN : ContDiff ℝ 1 N := hF.div_const B
  have hcN : HasCompactSupport N := by
    apply HasCompactSupport.of_support_subset_isCompact hcF.isCompact
    intro x hx
    apply subset_tsupport F
    intro hzero
    exact hx (show N x = 0 by change F x / B = 0; rw [hzero, zero_div])
  obtain ⟨K,hK⟩ := (hN.continuous_deriv (by simp)).norm.bddAbove_range_of_hasCompactSupport hcN.deriv.norm
  let P (r : ℝ) := (if e = -1 then Real.log (r+ρ) else (r+ρ)^(e+1)/(e+1))/B
  let J (r : ℝ) := P 0 + ∫ s in (0:ℝ)..r, N s
  have hprim := primitive_contDiff_hasDerivAt hN.continuous
  have hNd (r : ℝ) (hr : r ∈ Icc 0 M) :
      HasDerivAt N (e*(r+ρ)^(e-1)/B) r ∧ N r = (r+ρ)^e/B := by
    have hball : r ∈ Metric.ball (0:ℝ) χ.rIn := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      exact hr.2.trans_lt (lt_add_one _)
    have heq : N =ᶠ[𝓝 r] fun x => (x+ρ)^e/B := by
      filter_upwards [χ.eventuallyEq_one_of_mem_ball hball, hVe r hr.1] with x hx hv
      simp only [N,F,hv,hx,Pi.one_apply,mul_one]
    have h := (((hasDerivAt_id r).add_const ρ).rpow_const
      (p := e) (Or.inl (add_pos_of_nonneg_of_pos hr.1 hρ).ne')).div_const B
    exact ⟨(by simpa only [id_eq,one_mul] using h.congr_of_eventuallyEq heq), heq.eq_of_nhds⟩
  refine ⟨B,N,J,K,hB, hN, contDiff_const.add hprim.1,
    fun r => (hprim.2 r).const_add _, ?_, ?_⟩
  · intro r
    have hF0 : 0 ≤ F r := mul_nonneg (Real.rpow_nonneg (hVpos r).le _) χ.nonneg
    have hFB : F r ≤ B := (le_abs_self _).trans ((hB₀ (mem_range_self r)).trans (le_max_left _ _))
    exact ⟨div_nonneg hF0 hB.le, (div_le_one hB).2 hFB,
      by simpa only [Real.norm_eq_abs] using hK (mem_range_self r)⟩
  · intro r hr
    refine ⟨(hNd r hr).2, (hNd r hr).1.deriv, ?_⟩
    change J r = P r
    have hP (x : ℝ) (hx : x ∈ uIcc 0 r) : HasDerivAt P (N x) x := by
      rw [uIcc_of_le hr.1] at hx
      rw [(hNd x ⟨hx.1,hx.2.trans hr.2⟩).2]
      have hpos := add_pos_of_nonneg_of_pos hx.1 hρ
      by_cases he : e = -1
      · simp only [P, he, if_true, Real.rpow_neg_one]
        simpa only [Function.comp_def, id_eq, mul_one] using
          (((Real.hasDerivAt_log hpos.ne').comp x ((hasDerivAt_id x).add_const ρ)).div_const B)
      · have he' : e+1 ≠ 0 := by intro hz; apply he; linarith
        have h := (((hasDerivAt_id x).add_const ρ).rpow_const
          (p := e+1) (Or.inl hpos.ne')).div_const (e+1) |>.div_const B
        simpa only [P, if_neg he, id_eq, one_mul, add_sub_cancel_right,
          mul_div_cancel_left₀ _ he'] using h
    dsimp only [J]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP (hN.continuous.intervalIntegrable _ _)]
    ring

/-- The compact regularized power test on the actual solution range for
`subsec:homogeneous-lower` and `lem:reception`, including the signed time
cutoff term. Exponent `-1` gives the logarithmic time primitive. -/
theorem regularized_power_test_signs {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    (hp : 2 < p.val) {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {a b d t : ℝ} (had : a ≤ d) (hdt : d < t) (htb : t < b)
    {ρ M e : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {U : Set (Space n × ℝ)} (hQ : closure D ×ˢ Icc a b ⊆ U)
    (hRange : ∀ᵐ z ∂cylinderMeasure D d t, u z ∈ Icc 0 M)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D d t) (hφ0 : ∀ z, 0 ≤ φ z) :
    let V := fun z => u z + ρ
    let P := fun z => if e = -1 then Real.log (V z) else (V z)^(e+1)/(e+1)
    let μ := cylinderMeasure D d t
    let R := -(∫ z, P z * testTimeDerivative φ z ∂μ) +
      (∫ z, inner ℝ (A z (G z))
        ((φ z*(e*(V z)^(e-1))) • G z + (V z)^e • testSpatialGradient φ z) ∂μ)
    let Q := ∫ z, f z * (φ z*(V z)^e) ∂μ
    (IsWeakSubsolutionWith p A U u G f → R ≤ Q) ∧
      (IsWeakSupersolutionWith p A U u G f → Q ≤ R) := by
  obtain ⟨B,N,J,K,hB,hN,hJ,hNJ,hBnd,hOn⟩ := exists_regularized_power_test (e := e) hρ hM
  let V := fun z => u z + ρ
  let P := fun z => if e = -1 then Real.log (V z) else (V z)^(e+1)/(e+1)
  let μ := cylinderMeasure D d t
  have htime : (fun z => J (u z) * testTimeDerivative φ z) =ᵐ[μ]
      fun z => B⁻¹*(P z * testTimeDerivative φ z) := by
    filter_upwards [hRange] with z hz
    rw [(hOn _ hz).2.2]
    dsimp only [V,P]
    ring
  have hflux : (fun z => inner ℝ (A z (G z)) (nonlinearGradient φ N u G z)) =ᵐ[μ]
      fun z => B⁻¹ * inner ℝ (A z (G z))
        ((φ z*(e*(V z)^(e-1))) • G z + (V z)^e • testSpatialGradient φ z) := by
    filter_upwards [hRange] with z hz
    simp only [nonlinearGradient, (hOn _ hz).1, (hOn _ hz).2.1, V, inner_add_right, real_inner_smul_right]
    ring
  have hsrc : (fun z => f z * nonlinearValue φ N u z) =ᵐ[μ]
      fun z => B⁻¹ * (f z * (φ z*(V z)^e)) := by
    filter_upwards [hRange] with z hz
    simp only [nonlinearValue, (hOn _ hz).1, V]
    ring
  constructor
  · intro hu
    have hab := had.trans_lt (hdt.trans htb)
    have hE := hu.1.rawEnergy.2.2 D hD hbD.isCompact_closure a b hab hQ
    have hW := hu.restrict (hD.prod isOpen_Ioo) (fun z hz =>
      hQ ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)
    have h := Internal.renormalized_sub_le_source (ν := ν) (Λ := Λ) hn hp hD hbD had hdt htb
      hW hE hφ hcφ hsφ hφ0 hN hJ hNJ (fun r => (hBnd r).1) (fun r => (hBnd r).2.1)
      (fun r => (hBnd r).2.2)
    rw [integral_congr_ae htime, integral_congr_ae hflux, integral_congr_ae hsrc,
      integral_const_mul, integral_const_mul, integral_const_mul, ← mul_neg, ← mul_add] at h
    exact (mul_le_mul_iff_right₀ (inv_pos.mpr hB)).1 h
  · intro hu
    have hab := had.trans_lt (hdt.trans htb)
    have hE := hu.1.rawEnergy.2.2 D hD hbD.isCompact_closure a b hab hQ
    have hW := hu.restrict (hD.prod isOpen_Ioo) (fun z hz =>
      hQ ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)
    have h := Internal.source_le_renormalized_super (ν := ν) (Λ := Λ) hn hp hD hbD had hdt htb
      hW hE hφ hcφ hsφ hφ0 hN hJ hNJ (fun r => (hBnd r).1) (fun r => (hBnd r).2.1)
      (fun r => (hBnd r).2.2)
    rw [integral_congr_ae htime, integral_congr_ae hflux, integral_congr_ae hsrc,
      integral_const_mul, integral_const_mul, integral_const_mul, ← mul_neg, ← mul_add] at h
    exact (mul_le_mul_iff_right₀ (inv_pos.mpr hB)).1 h

/-- The compact subsolution test in `eq:weak-harnack` with bounded source. -/
theorem renormalized_sub_le_source {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    (hp : 2 < p.val) {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c d e : ℝ} (had : a ≤ d) (hde : d < e) (hec : e < c)
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {U : Set (Space n × ℝ)} (hQ : closure D ×ˢ Icc a c ⊆ U)
    (hu : IsWeakSubsolutionWith p A U u G f)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D d e) (hφ0 : ∀ z, 0 ≤ φ z)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r) (hN0 : ∀ r, 0 ≤ N r) (hN1 : ∀ r, N r ≤ 1)
    {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L) :
    -(∫ z, J (u z) * testTimeDerivative φ z ∂cylinderMeasure D d e) +
      (∫ z, inner ℝ (A z (G z)) (nonlinearGradient φ N u G z) ∂cylinderMeasure D d e) ≤
      ∫ z, f z * nonlinearValue φ N u z ∂cylinderMeasure D d e := by
  have hac := had.trans_lt (hde.trans hec)
  have hE := hu.1.rawEnergy.2.2 D ho hb.isCompact_closure a c hac hQ
  have hW := hu.restrict (ho.prod isOpen_Ioo) (fun z hz =>
    hQ ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)
  exact Internal.renormalized_sub_le_source (ν := ν) (Λ := Λ) hn hp ho hb had hde hec hW hE hφ hcφ hsφ hφ0 hN hJ hder hN0 hN1 hL

/-- The unshifted compact quadratic subsolution test in `lem:reception`. -/
theorem quadratic_sub_nonpos {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c d e : ℝ} (had : a ≤ d) (hde : d < e) (hec : e < c)
    {w : Space n × ℝ → ℝ} {H : Space n × ℝ → HilbertVec n}
    {U : Set (Space n × ℝ)} (hQ : closure D ×ˢ Icc a c ⊆ U)
    (hu : IsWeakSubsolutionWith p A U w H)
    {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ᵐ z ∂cylinderMeasure D a c, 0 ≤ w z ∧ w z ≤ M)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D d e) (hφ0 : ∀ z, 0 ≤ φ z) :
    -(∫ z, (w z)^2/2 * testTimeDerivative φ z ∂cylinderMeasure D d e) +
      (∫ z, inner ℝ (A z (H z)) (φ z • H z + w z • testSpatialGradient φ z)
        ∂cylinderMeasure D d e) ≤ 0 := by
  have hac := had.trans_lt (hde.trans hec)
  have hE := hu.1.rawEnergy.2.2 D ho hb.isCompact_closure a c hac hQ
  have hW := hu.restrict (ho.prod isOpen_Ioo) (fun z hz =>
    hQ ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)
  exact Internal.quadratic_sub_nonpos (ν := ν) (Λ := Λ) hn ho hb had hde hec hW hE hM hw hφ hcφ hsφ hφ0

/-- The compact supersolution test in `eq:weak-harnack` with bounded source. -/
theorem source_le_renormalized_super {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hn : 2 ≤ n) (hp : 2 < p.val)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c d e : ℝ} (had : a ≤ d) (hde : d < e) (hec : e < c)
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {U : Set (Space n × ℝ)} (hQ : closure D ×ˢ Icc a c ⊆ U)
    (hu : IsWeakSupersolutionWith p A U u G f)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D d e) (hφ0 : ∀ z, 0 ≤ φ z)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r) (hN0 : ∀ r, 0 ≤ N r) (hN1 : ∀ r, N r ≤ 1)
    {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L) :
    (∫ z, f z * nonlinearValue φ N u z ∂cylinderMeasure D d e) ≤
      -(∫ z, J (u z) * testTimeDerivative φ z ∂cylinderMeasure D d e) +
      (∫ z, inner ℝ (A z (G z)) (nonlinearGradient φ N u G z) ∂cylinderMeasure D d e) := by
  have hac := had.trans_lt (hde.trans hec)
  have hE := hu.1.rawEnergy.2.2 D ho hb.isCompact_closure a c hac hQ
  have hW := hu.restrict (ho.prod isOpen_Ioo) (fun z hz =>
    hQ ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)
  exact Internal.source_le_renormalized_super (ν := ν) (Λ := Λ) hn hp ho hb had hde hec hW hE hφ hcφ hsφ hφ0 hN hJ hder hN0 hN1 hL

/-- The compact homogeneous nonlinear subsolution test in `eq:weak-harnack`. -/
theorem renormalized_sub_nonpos {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    (hp : 2 < p.val) {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c d e : ℝ} (had : a ≤ d) (hde : d < e) (hec : e < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {U : Set (Space n × ℝ)} (hQ : closure D ×ˢ Icc a c ⊆ U)
    (hu : IsWeakSubsolutionWith p A U u G)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D d e) (hφ0 : ∀ z, 0 ≤ φ z)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r) (hN0 : ∀ r, 0 ≤ N r) (hN1 : ∀ r, N r ≤ 1)
    {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L) :
    -(∫ z, J (u z) * testTimeDerivative φ z ∂cylinderMeasure D d e) +
      (∫ z, inner ℝ (A z (G z)) (nonlinearGradient φ N u G z) ∂cylinderMeasure D d e) ≤ 0 := by
  have hac := had.trans_lt (hde.trans hec)
  have hE := hu.1.rawEnergy.2.2 D ho hb.isCompact_closure a c hac hQ
  have hW := hu.restrict (ho.prod isOpen_Ioo) (fun z hz =>
    hQ ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)
  exact Internal.renormalized_sub_nonpos (ν := ν) (Λ := Λ) hn hp ho hb had hde hec hW hE hφ hcφ hsφ hφ0 hN hJ hder hN0 hN1 hL

/-- The compact homogeneous nonlinear supersolution test in `eq:weak-harnack`. -/
theorem renormalized_super_nonneg {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hn : 2 ≤ n) (hp : 2 < p.val)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c d e : ℝ} (had : a ≤ d) (hde : d < e) (hec : e < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {U : Set (Space n × ℝ)} (hQ : closure D ×ˢ Icc a c ⊆ U)
    (hu : IsWeakSupersolutionWith p A U u G)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D d e) (hφ0 : ∀ z, 0 ≤ φ z)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r) (hN0 : ∀ r, 0 ≤ N r) (hN1 : ∀ r, N r ≤ 1)
    {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L) :
    0 ≤ -(∫ z, J (u z) * testTimeDerivative φ z ∂cylinderMeasure D d e) +
      (∫ z, inner ℝ (A z (G z)) (nonlinearGradient φ N u G z) ∂cylinderMeasure D d e) := by
  have hac := had.trans_lt (hde.trans hec)
  have hE := hu.1.rawEnergy.2.2 D ho hb.isCompact_closure a c hac hQ
  have hW := hu.restrict (ho.prod isOpen_Ioo) (fun z hz =>
    hQ ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)
  exact Internal.renormalized_super_nonneg (ν := ν) (Λ := Λ) hn hp ho hb had hde hec hW hE hφ hcφ hsφ hφ0 hN hJ hder hN0 hN1 hL

/-- The buffered cap of `lem:perron-irregularity` for the p-Laplace
specialization in every dimension and for every original exponent. -/
theorem capped_lipschitz_distribution_pLaplace {n : ℕ} {p : Exponent}
    {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (Space n)) (hD : IsOpen D) (hcD : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (k M : ℝ) (hM : 0 < M) (c : ℝ) (hcb : c < b)
    (η : Space n × ℝ → ℝ) (L : ℝ≥0) (hη : LipschitzWith L η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ spaceTimeCylinder D a c) (hη01 : ∀ z, 0 ≤ η z ∧ η z ≤ 1) :
    let μ := cylinderMeasure D a b
    let E := fun z => cappedPositiveEnergy M (k-u z)
    let B := fun z => if k-M < u z ∧ u z < k then ‖G z‖^p.val else 0
    let X := fun z => min M (max (k-u z) 0) * inner ℝ (Equation.pFlux p (G z)) (testSpatialGradient η z)
    Integrable (fun z => E z * testTimeDerivative η z) μ ∧ Integrable (fun z => B z * η z) μ ∧
      Integrable X μ ∧ (∫ z, B z * η z ∂μ) ≤
        (∫ z, E z * testTimeDerivative η z ∂μ) + ∫ z, X z ∂μ := by
  exact PParabolic.IsWeakSupersolutionWith.Internal.capped_lipschitz_distribution
    hu D hD hcD a b hab hQ k M hM c hcb η L hη hcη hsη hη01

/-- The reflected falling-cutoff step of `lem:perron-irregularity` on the
full p-Laplace prototype range. -/
theorem reflected_falling_cutoff_forces_inactive_pLaplace {n : ℕ} {p : Exponent}
    {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n} (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (k M : ℝ) (hM : 0 < M) (c : ℝ) (hcb : c < b)
    (η : Space n × ℝ → ℝ) (L : ℝ≥0) (hη : LipschitzWith L η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ spaceTimeCylinder D a c)
    (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1)
    (hsp : ∀ᵐ y ∂cylinderMeasure D a b,
      u y < k → testSpatialGradient η y = 0)
    (htime : ∀ᵐ y ∂cylinderMeasure D a b,
      u y < k → testTimeDerivative η y ≤ 0) :
    ∀ᵐ y ∂cylinderMeasure D a b,
      u y < k → testTimeDerivative η y = 0 := by
  obtain ⟨hTi, _, _, hineq⟩ := capped_lipschitz_distribution_pLaplace hu
    D hD hc a b hab hQ k M hM c hcb η L hη hcη hsη hη01
  dsimp only at hTi hineq
  apply falling_cutoff_forces_inactive hM hsp htime hTi
  refine (integral_nonneg (fun y => ?_)).trans hineq
  apply mul_nonneg _ (hη01 y).1
  split_ifs <;> positivity

/-- The unshifted `eq:annular-energy` test with multiplier `u ξ^p`.
The source-free weak sign and the actual cutoff give both Caccioppoli errors. -/
theorem exists_annular_cutoff_energy_constant (p : Exponent) {ν Λ : ℝ}
    (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n →
      ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
        (U : Set (Space n × ℝ)) (D : Set (Space n)) (a b s t : ℝ)
        (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      IsOpen D → Bornology.IsBounded D → a ≤ s → s < t → t < b →
      closure D ×ˢ Icc a b ⊆ U → IsWeakSubsolutionWith p A U u G →
      ∀ (M : ℝ), 0 ≤ M → (∀ᵐ z ∂cylinderMeasure D a b, 0 ≤ u z ∧ u z ≤ M) →
      ∀ (ξ : Space n × ℝ → ℝ), ContDiff ℝ 1 ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ spaceTimeCylinder D s t → (∀ z, 0 ≤ ξ z ∧ ξ z ≤ 1) →
      let μ := cylinderMeasure D s t
      let E := fun z => ξ z^p.val * ‖G z‖^p.val
      let T := fun z => (u z)^2/2 * |testTimeDerivative (fun y => ξ y^p.val) z|
      let X := fun z => |u z|^p.val * ‖testSpatialGradient ξ z‖^p.val
      Integrable E μ ∧ Integrable T μ ∧ Integrable X μ ∧
        (ν/2)*(∫ z, E z ∂μ) ≤ (∫ z, T z ∂μ) + C*(∫ z, X z ∂μ) := by
  obtain ⟨C,hC,hYoung⟩ := Propagation.exists_structural_cutoff_young_constant p hν hΛ
  refine ⟨C,hC,?_⟩
  intro n hn A _ U D a b s t u G hD hb has hst htb hQ hu M hM huM ξ hξ hcξ hsξ hξ01 μ E T X
  let φ := fun z => ξ z^p.val
  have hφ : ContDiff ℝ 1 φ := hξ.rpow_const_of_le (by simpa using p.one_lt.le)
  have hcφ : HasCompactSupport φ := hcξ.rpow_const p.pos.ne'
  have hsφ : tsupport φ ⊆ spaceTimeCylinder D s t := by
    apply (closure_minimal _ (isClosed_tsupport ξ)).trans hsξ
    intro z hz
    apply subset_tsupport
    exact fun h => hz (by simp only [φ,h,Real.zero_rpow p.pos.ne'])
  have hφ0 (z : Space n × ℝ) : 0 ≤ φ z := Real.rpow_nonneg (hξ01 z).1 _
  have hsign := quadratic_sub_nonpos (ν := ν) (Λ := Λ) hn hD hb has hst htb
    hQ hu hM huM hφ hcφ hsφ hφ0
  have hEc := hu.1.rawEnergy.2.2 D hD hb.isCompact_closure a b (has.trans_lt (hst.trans htb)) hQ
  have hE := HasEnergyOn.Internal.restrict hEc subset_rfl (Ioo_subset_Ioo has htb.le)
  have hsub : μ ≤ cylinderMeasure D a b :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo has htb.le) le_rfl)
  have hμ : μ ≤ volume := by
    rw [show μ = volume.restrict (spaceTimeCylinder D s t) from Measure.prod_restrict _ _]
    exact Measure.restrict_le_self
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo s t)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((volume.restrict D).prod (volume.restrict (Ioo s t))))
  have huB : MemLp u ⊤ μ := by
    refine memLp_top_of_bound hE.value_memLp.1 M ?_
    filter_upwards [ae_mono hsub huM] with z hz
    simpa only [Real.norm_of_nonneg hz.1] using hz.2
  have hφB := (hφ.continuous.memLp_of_hasCompactSupport hcφ : MemLp φ ⊤ μ)
  have hG := Propagation.memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hE.gradient_memLp
  have hGp : Integrable (fun z => ‖G z‖^p.val) μ := by
    simpa only [p.q_toReal] using hE.gradient_memLp.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  have hEi : Integrable E μ := by
    exact (hGp.mul_of_top_left hφB).congr (Eventually.of_forall fun z => mul_comm _ _)
  have hDφ := (memLp_testSpatialGradient_C1 hφ hcφ p.q volume).mono_measure hμ
  have hDξ := (memLp_testSpatialGradient_C1 hξ hcξ p.q volume).mono_measure hμ
  have hXi : Integrable X μ := by
    have hi : Integrable (fun z => ‖u z • testSpatialGradient ξ z‖^p.val) μ := by
      have hd : MemLp (fun z => u z • testSpatialGradient ξ z) p.q μ :=
        MemLp.smul (p := ⊤) (q := p.q) (r := p.q) hDξ huB
      simpa only [p.q_toReal] using hd.integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
    simpa only [X, norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)] using hi
  have htφ : MemLp (testTimeDerivative φ) 1 μ :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply ℝ (0,1))
  have htφi : Integrable (testTimeDerivative φ) μ := memLp_one_iff_integrable.mp htφ
  have hu2 : MemLp (fun z => (u z)^2/2) ⊤ μ := by
    have h := (MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) huB huB).const_mul (1/2 : ℝ)
    exact h.ae_eq (Eventually.of_forall fun z => by simp only [Pi.mul_apply]; ring)
  have hTi : Integrable T μ := by
    apply (htφi.norm.mul_of_top_left hu2).congr
    exact Eventually.of_forall fun z => by
      change ‖testTimeDerivative φ z‖ * (u z ^ 2 / 2) = T z
      simp only [T, Real.norm_eq_abs, φ, mul_comm]
  have htime : (∫ z, (u z)^2/2 * testTimeDerivative φ z ∂μ) ≤ ∫ z, T z ∂μ := by
    have hi : Integrable (fun z => (u z)^2/2 * testTimeDerivative φ z) μ :=
      (htφi.mul_of_top_left hu2).congr (Eventually.of_forall fun z => mul_comm _ _)
    apply integral_mono_ae hi hTi
    exact Eventually.of_forall fun z =>
      mul_le_mul_of_nonneg_left (le_abs_self (testTimeDerivative φ z))
        (div_nonneg (sq_nonneg (u z)) (by norm_num))
  have hFi : Integrable
      (fun z => inner ℝ (A z (G z)) (φ z • G z + u z • testSpatialGradient φ z)) μ :=
    Analysis.Internal.integrable_dual_inner p hG
      ((MemLp.smul (p := ⊤) (q := p.q) (r := p.q) hE.gradient_memLp hφB).add
        (MemLp.smul (p := ⊤) (q := p.q) (r := p.q) hDφ huB))
  have hlower : ∀ᵐ z ∂μ, (ν/2)*E z - C*X z ≤
      inner ℝ (A z (G z)) (φ z • G z + u z • testSpatialGradient φ z) := by
    filter_upwards [ae_flux_bounds p (ν := ν) (Λ := Λ) A hμ,
      ae_mono hμ (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz hzg
    have hd := (hξ.differentiable (by simp) z).hasFDerivAt.rpow_const (p := p.val) (Or.inr p.one_lt.le)
    have hgrad : testSpatialGradient φ z = (p.val*ξ z^(p.val-1)) • testSpatialGradient ξ z := by
      apply PiLp.ext
      intro i
      simp only [testSpatialGradient, hd.fderiv, smul_apply, smul_eq_mul,
        HilbertVec.ofVec, PiLp.toLp_apply, PiLp.smul_apply, φ]
    have hp₁ := mul_le_mul_of_nonneg_left (hz (G z) 0).1 (hφ0 z)
    have hp₂ := hYoung (A z (G z)) (G z) (testSpatialGradient ξ z) (u z) (ξ z)
      (hξ01 z).1 (hzg (G z))
    have hp₃ := (neg_abs_le ((p.val * ξ z^(p.val-1) * u z) *
      inner ℝ (A z (G z)) (testSpatialGradient ξ z))).trans' (neg_le_neg hp₂)
    rw [hgrad, inner_add_right, smul_smul, real_inner_smul_right, real_inner_smul_right]
    dsimp only [E, X, φ] at *
    linarith only [hp₁, hp₃]
  have hflux := integral_mono_ae ((hEi.const_mul (ν/2)).sub (hXi.const_mul C)) hFi hlower
  change (∫ z, (ν/2)*E z - C*X z ∂μ) ≤ _ at hflux
  rw [integral_sub (hEi.const_mul (ν/2)) (hXi.const_mul C), integral_const_mul, integral_const_mul] at hflux
  exact ⟨hEi,hTi,hXi,by linarith only [hflux,htime,hsign]⟩

open Regularity.Internal.LocalEnergy.Annular in
/-- The full p-Laplace prototype of `eq:annular-energy` on the source-free collar. -/
theorem exists_annular_gradient_energy_constant_pLaplace (n : ℕ) (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (D : Set (Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
      (_hD : outerAnnulus n ⊆ D) (b T : ℝ)
      (_hbtime : b < -67 / 16) (_hTtime : -25 / 16 < T)
      (u : FunctionSpaces.Evolution.HPath D b T) (z : FunctionSpaces.Evolution.Time b T → Sobolev p ho)
      (d : FunctionSpaces.Evolution.Time b T → FunctionSpaces.Evolution.DirichletDual hn p ho hb)
      (U f : Space n × FunctionSpaces.Evolution.Time b T → ℝ) (Mu Mf : ℝ),
      FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d →
      Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d →
      AEStronglyMeasurable U (FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
      (∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t)) =ᵐ[FunctionSpaces.spatialMeasure D] u.interior t) →
      (∀ᵐ y ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T, |U y| ≤ Mu) →
      AEStronglyMeasurable f (FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
      (∀ᵐ y ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f y| ≤ Mf) →
      (∀ᵐ y ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T,
        y.1 ∈ outerAnnulus n → y.2.val ∈ outerTime → f y = 0) →
    ∀ (M : ℝ), 0 ≤ M →
      (∀ᵐ y ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T,
        y.1 ∈ closedOuterAnnulus n → y.2.val ∈ closedOuterTime → |U y| ≤ M) →
    ∃ a : Lp (HilbertVec n) p.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T),
      (∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => a (x,t)) =ᵐ[FunctionSpaces.spatialMeasure D] (z t).val.snd) ∧
      IntegrableOn (fun y => ‖a y‖ ^ p.val)
        {y : Space n × FunctionSpaces.Evolution.Time b T | y.1 ∈ innerAnnulus n ∧ y.2.val ∈ innerTime}
        (FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      (∫ y in {y : Space n × FunctionSpaces.Evolution.Time b T |
          y.1 ∈ innerAnnulus n ∧ y.2.val ∈ innerTime},
        ‖a y‖ ^ p.val ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ C * (M ^ p.val + M ^ 2) :=
  Regularity.Internal.LocalEnergy.Annular.exists_annular_gradient_energy_constant n hn p hp

end PParabolic.Coefficient.Harnack
