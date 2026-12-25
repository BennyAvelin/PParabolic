/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.SpatialLpMollification
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletZeroExtension
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.InteriorCutoffs
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.CutoffMap
public import PParabolic.FunctionSpaces.Sobolev.Restriction.ZeroExtension
public import PParabolic.Analysis.SmoothApproximation.RangePreservingMollifier
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
public import PParabolic.FunctionSpaces.Sobolev.Poincare.BallMeanL1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! Linear smoothing operators and convolution estimates for Dirichlet profiles. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Set Filter Function ContinuousLinearMap
open scoped ENNReal Topology ContDiff Convolution

namespace PParabolic.FunctionSpaces.DirichletSpace

private abbrev c10gLOne (n : ℕ) := Lp ℝ 1 (volume : Measure (PParabolic.Space n))

private theorem zeroExtension_injective {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    Function.Injective
      (PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionL1ContinuousLinearMap :
        PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb →L[ℝ] c10gLOne n) := by
  intro u v huv
  have h0 : u.toZeroExtensionL1 = v.toZeroExtensionL1 := by
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionL1ContinuousLinearMap_apply] using huv
  apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
  apply Lp.ext
  apply (ae_eq_restrict_iff_indicator_ae_eq hD.measurableSet).2
  exact u.toZeroExtensionL1_ae.symm.trans
    ((by rw [h0] : (u.toZeroExtensionL1 : PParabolic.Space n → ℝ) =ᵐ[volume]
      (v.toZeroExtensionL1 : PParabolic.Space n → ℝ)).trans v.toZeroExtensionL1_ae)

private theorem smooth_convolution_exists {n : ℕ}
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius)
    (u : c10gLOne n) :
    ConvolutionExists
      (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r)
      (u : PParabolic.Space n → ℝ) (lsmul ℝ ℝ) volume := by
  exact HasCompactSupport.convolutionExists_left (L := lsmul ℝ ℝ) (μ := volume)
    (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r)
    (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r).continuous
    ((Lp.memLp u).locallyIntegrable Fact.out)

private theorem smooth_add {n : ℕ}
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius)
    (u v : c10gLOne n) :
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
        ((u + v : c10gLOne n) : PParabolic.Space n → ℝ) =
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth r u +
        PParabolic.Analysis.Internal.SpatialLpMollification.smooth r v := by
  change
    PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r ⋆[lsmul ℝ ℝ, volume]
        ((u + v : c10gLOne n) : PParabolic.Space n → ℝ) =
      _
  calc
    _ = PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r ⋆[lsmul ℝ ℝ, volume]
        (fun x => (u : PParabolic.Space n → ℝ) x + (v : PParabolic.Space n → ℝ) x) := by
          exact MeasureTheory.convolution_congr (L := lsmul ℝ ℝ) (μ := volume)
            EventuallyEq.rfl (Lp.coeFn_add u v)
    _ = PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r ⋆[lsmul ℝ ℝ, volume]
          (u : PParabolic.Space n → ℝ) +
        PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r ⋆[lsmul ℝ ℝ, volume]
          (v : PParabolic.Space n → ℝ) :=
      (smooth_convolution_exists r u).distrib_add
        (smooth_convolution_exists r v)

private theorem smooth_smul {n : ℕ}
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius)
    (a : ℝ) (u : c10gLOne n) :
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
        ((a • u : c10gLOne n) : PParabolic.Space n → ℝ) =
      a • PParabolic.Analysis.Internal.SpatialLpMollification.smooth r u := by
  change
    PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r ⋆[lsmul ℝ ℝ, volume]
        ((a • u : c10gLOne n) : PParabolic.Space n → ℝ) = _
  calc
    _ = PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r ⋆[lsmul ℝ ℝ, volume]
        (fun x => a • (u : PParabolic.Space n → ℝ) x) := by
          exact MeasureTheory.convolution_congr (L := lsmul ℝ ℝ) (μ := volume)
            EventuallyEq.rfl (Lp.coeFn_smul a u)
    _ = a • (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r ⋆[lsmul ℝ ℝ, volume]
          (u : PParabolic.Space n → ℝ)) := MeasureTheory.convolution_smul

private def smoothL1LinearMap {n : ℕ}
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    c10gLOne n →ₗ[ℝ] c10gLOne n where
  toFun u :=
    (PParabolic.FunctionSpaces.Internal.SpatialLpMollification.memLp_smooth_l1
      (Lp.memLp u) r).toLp
      (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r u)
  map_add' u v := by
    apply Lp.ext
    filter_upwards
      [MemLp.coeFn_toLp
          (PParabolic.FunctionSpaces.Internal.SpatialLpMollification.memLp_smooth_l1
            (Lp.memLp (u + v)) r),
        MemLp.coeFn_toLp
          (PParabolic.FunctionSpaces.Internal.SpatialLpMollification.memLp_smooth_l1
            (Lp.memLp u) r),
        MemLp.coeFn_toLp
          (PParabolic.FunctionSpaces.Internal.SpatialLpMollification.memLp_smooth_l1
            (Lp.memLp v) r),
        Lp.coeFn_add
          ((PParabolic.FunctionSpaces.Internal.SpatialLpMollification.memLp_smooth_l1
            (Lp.memLp u) r).toLp
            (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r u))
          ((PParabolic.FunctionSpaces.Internal.SpatialLpMollification.memLp_smooth_l1
            (Lp.memLp v) r).toLp
            (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r v))]
      with x hsum hsU hsV hOutAdd
    rw [hsum, hOutAdd, Pi.add_apply, hsU, hsV]
    exact congrFun (smooth_add r u v) x
  map_smul' a u := by
    apply Lp.ext
    filter_upwards
      [MemLp.coeFn_toLp
          (PParabolic.FunctionSpaces.Internal.SpatialLpMollification.memLp_smooth_l1
            (Lp.memLp (a • u)) r),
        MemLp.coeFn_toLp
          (PParabolic.FunctionSpaces.Internal.SpatialLpMollification.memLp_smooth_l1
            (Lp.memLp u) r),
        Lp.coeFn_smul a
          ((PParabolic.FunctionSpaces.Internal.SpatialLpMollification.memLp_smooth_l1
            (Lp.memLp u) r).toLp
            (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r u))]
      with x hmul hsU hOutSmul
    simp only [RingHom.id_apply] at hOutSmul ⊢
    rw [hmul, hOutSmul, Pi.smul_apply, hsU]
    exact congrFun (smooth_smul r a u) x

private theorem smoothL1LinearMap_bound {n : ℕ}
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius)
    (u : c10gLOne n) : ‖smoothL1LinearMap r u‖ ≤ 1 * ‖u‖ := by
  have hconv := PParabolic.FunctionSpaces.Internal.SpatialLpMollification.eLpNorm_convolution_le_l1
    (Lp.memLp u)
    (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r).continuous
    (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r)
    (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r)
    (PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n r)
  have hreal := ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) hconv
  change ‖(PParabolic.FunctionSpaces.Internal.SpatialLpMollification.memLp_smooth_l1
      (Lp.memLp u) r).toLp
      (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r u)‖ ≤ 1 * ‖u‖
  rw [Lp.norm_toLp, Lp.norm_def, one_mul]
  exact hreal

private noncomputable def smoothL1CLM {n : ℕ}
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    c10gLOne n →L[ℝ] c10gLOne n :=
  (smoothL1LinearMap r).mkContinuous 1 (smoothL1LinearMap_bound r)

private theorem smoothL1CLM_norm_le {n : ℕ}
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    ‖smoothL1CLM (n := n) r‖ ≤ 1 := by
  exact LinearMap.mkContinuous_norm_le (smoothL1LinearMap r) (by norm_num)
    (smoothL1LinearMap_bound r)

private theorem smoothL1CLM_apply_ae {n : ℕ}
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius)
    (u : c10gLOne n) :
    (smoothL1CLM (n := n) r u : PParabolic.Space n → ℝ) =ᵐ[volume]
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth r u := by
  change ((smoothL1LinearMap r).mkContinuous 1
    (smoothL1LinearMap_bound r) u : PParabolic.Space n → ℝ) =ᵐ[volume] _
  rw [LinearMap.mkContinuous_apply]
  exact MemLp.coeFn_toLp
    (PParabolic.FunctionSpaces.Internal.SpatialLpMollification.memLp_smooth_l1
      (Lp.memLp u) r)

private theorem integrable_kernel_pairing {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (κ : PParabolic.Space n → F) (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (x : PParabolic.Space n) (u : c10gLOne n) :
    Integrable (fun y => u y • κ (x - y)) volume := by
  have hu : Integrable (u : PParabolic.Space n → ℝ) volume :=
    memLp_one_iff_integrable.mp (Lp.memLp u)
  obtain ⟨C, hC⟩ := hκ.norm.bounded_above_of_compact_support hcκ.norm
  have hC1 : ∀ z, ‖κ z‖ ≤ C := fun z => by simpa only [norm_norm] using hC z
  have hf : AEStronglyMeasurable (fun y => u y • κ (x - y)) volume := by
    apply hu.aestronglyMeasurable.smul
    exact (hκ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  apply (hu.norm.const_mul C).mono' hf
  filter_upwards with y
  calc
    ‖u y • κ (x - y)‖ = ‖u y‖ * ‖κ (x - y)‖ := norm_smul _ _
    _ ≤ ‖u y‖ * C := mul_le_mul_of_nonneg_left (hC1 _) (norm_nonneg _)
    _ = C * ‖u y‖ := mul_comm _ _

private noncomputable def kernelPairingLinearMap {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (κ : PParabolic.Space n → F) (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (x : PParabolic.Space n) : c10gLOne n →ₗ[ℝ] F where
  toFun u := ∫ y, u y • κ (x - y)
  map_add' u v := by
    have hu := integrable_kernel_pairing κ hκ hcκ x u
    have hv := integrable_kernel_pairing κ hκ hcκ x v
    calc
      (∫ y, (u + v) y • κ (x - y)) =
          ∫ y, (u y • κ (x - y)) + (v y • κ (x - y)) := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_add u v] with y hy
            simp only [hy, Pi.add_apply, add_smul]
      _ = (∫ y, u y • κ (x - y)) + (∫ y, v y • κ (x - y)) := integral_add hu hv
  map_smul' a u := by
    have hu := integrable_kernel_pairing κ hκ hcκ x u
    calc
      (∫ y, (a • u) y • κ (x - y)) = ∫ y, a • (u y • κ (x - y)) := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul a u] with y hy
        simp only [hy, Pi.smul_apply, smul_eq_mul, smul_smul]
      _ = a • (∫ y, u y • κ (x - y)) := integral_smul _ _

private theorem kernelPairingLinearMap_bound {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (κ : PParabolic.Space n → F) (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (x : PParabolic.Space n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : c10gLOne n,
      ‖kernelPairingLinearMap κ hκ hcκ x u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC⟩ := hκ.norm.bounded_above_of_compact_support hcκ.norm
  have hC1 : ∀ z, ‖κ z‖ ≤ C := fun z => by simpa only [norm_norm] using hC z
  have hC0 : 0 ≤ C := (norm_nonneg (κ 0)).trans (hC1 0)
  refine ⟨C, hC0, fun u => ?_⟩
  have hu := integrable_kernel_pairing κ hκ hcκ x u
  have hu' : Integrable (fun y => C * ‖u y‖) volume :=
    ((memLp_one_iff_integrable.mp (Lp.memLp u)).norm.const_mul C)
  calc
    ‖kernelPairingLinearMap κ hκ hcκ x u‖ ≤
        ∫ y, ‖u y • κ (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, C * ‖u y‖ := integral_mono hu.norm hu' (fun y => by
      calc
        ‖u y • κ (x - y)‖ = ‖u y‖ * ‖κ (x - y)‖ := norm_smul _ _
        _ ≤ ‖u y‖ * C := mul_le_mul_of_nonneg_left (hC1 _) (norm_nonneg _)
        _ = C * ‖u y‖ := mul_comm _ _)
    _ = C * ∫ y, ‖u y‖ := integral_const_mul C _
    _ = C * ‖u‖ := by rw [← L1.norm_eq_integral_norm]

private noncomputable def kernelPairingCLM {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (κ : PParabolic.Space n → F) (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (x : PParabolic.Space n) : c10gLOne n →L[ℝ] F := by
  let h := kernelPairingLinearMap_bound κ hκ hcκ x
  exact (kernelPairingLinearMap κ hκ hcκ x).mkContinuous
    (Classical.choose h) (Classical.choose_spec h).2

private theorem kernelPairingCLM_apply {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (κ : PParabolic.Space n → F) (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (x : PParabolic.Space n) (u : c10gLOne n) :
    kernelPairingCLM κ hκ hcκ x u = ∫ y, u y • κ (x - y) := by
  simp [kernelPairingCLM, kernelPairingLinearMap]

/-- The ambient zero extension is injective, literal spatial mollification extends
to a contractive ambient L1 CLM, and every continuous compactly supported
Banach-valued kernel defines the bounded integral pairing in its stated formula.
-/
theorem zeroExtend_injective_and_l1_smoothing_bounds {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    Function.Injective
        (PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionL1ContinuousLinearMap :
          PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb →L[ℝ]
            Lp ℝ 1 (volume : Measure (PParabolic.Space n))) ∧
      (∀ r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius,
        ∃ C : Lp ℝ 1 (volume : Measure (PParabolic.Space n)) →L[ℝ]
            Lp ℝ 1 (volume : Measure (PParabolic.Space n)),
          ‖C‖ ≤ 1 ∧ ∀ u,
            (C u : PParabolic.Space n → ℝ) =ᵐ[volume]
              PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
                (u : PParabolic.Space n → ℝ)) ∧
      (∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
          (κ : PParabolic.Space n → F) (_hκ : Continuous κ)
          (_hcκ : HasCompactSupport κ),
        ∃ B : PParabolic.Space n →
            Lp ℝ 1 (volume : Measure (PParabolic.Space n)) →L[ℝ] F,
          ∀ x u, B x u = ∫ y, u y • κ (x - y)) := by
  constructor
  · exact zeroExtension_injective hn p hD hDb
  constructor
  · intro r
    exact ⟨smoothL1CLM (n := n) r, smoothL1CLM_norm_le (n := n) r,
      smoothL1CLM_apply_ae (n := n) r⟩
  · intro F _ _ _ κ hκ hcκ
    exact ⟨fun x => kernelPairingCLM κ hκ hcκ x,
      fun x u => kernelPairingCLM_apply κ hκ hcκ x u⟩


private def raw {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {hD : IsOpen D} {hDb : Bornology.IsBounded D}
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb) : PParabolic.Space n → ℝ :=
  PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
    (D.indicator (v.scalarLp : PParabolic.Space n → ℝ))

private theorem raw_linear_add {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius)
    (L : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb →L[ℝ] PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb)
    (u v : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb) :
    raw r (L (u + v)) = raw r (L u) + raw r (L v) := by
  let κ := PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r
  have hsource : D.indicator ((L (u + v)).scalarLp : PParabolic.Space n → ℝ) =ᵐ[volume]
      D.indicator ((L u).scalarLp : PParabolic.Space n → ℝ) +
        D.indicator ((L v).scalarLp : PParabolic.Space n → ℝ) := by
    have hlin : ((L (u + v)).toZeroExtensionL1 : PParabolic.Space n → ℝ) =ᵐ[volume]
        ((L u).toZeroExtensionL1 : PParabolic.Space n → ℝ) +
          ((L v).toZeroExtensionL1 : PParabolic.Space n → ℝ) := by
      have hlinLp : (L (u + v)).toZeroExtensionL1 =
          (L u).toZeroExtensionL1 + (L v).toZeroExtensionL1 := by
        rw [L.map_add, PParabolic.FunctionSpaces.DirichletSpace.toZeroExtensionL1_add]
      calc
        ((L (u + v)).toZeroExtensionL1 : PParabolic.Space n → ℝ) =ᵐ[volume]
            ((L u).toZeroExtensionL1 + (L v).toZeroExtensionL1 :
              Lp ℝ 1 (volume : Measure (PParabolic.Space n))) := by
          exact Filter.Eventually.of_forall fun x =>
            congrFun (congrArg (fun z : Lp ℝ 1 (volume : Measure (PParabolic.Space n)) =>
              (z : PParabolic.Space n → ℝ)) hlinLp) x
        _ =ᵐ[volume] (L u).toZeroExtensionL1 + (L v).toZeroExtensionL1 :=
          Lp.coeFn_add _ _
    calc
      D.indicator ((L (u + v)).scalarLp : PParabolic.Space n → ℝ) =ᵐ[volume]
          (L (u + v)).toZeroExtensionL1 := (L (u + v)).toZeroExtensionL1_ae.symm
      _ =ᵐ[volume] (L u).toZeroExtensionL1 + (L v).toZeroExtensionL1 :=
        hlin
      _ =ᵐ[volume] D.indicator ((L u).scalarLp : PParabolic.Space n → ℝ) +
          D.indicator ((L v).scalarLp : PParabolic.Space n → ℝ) :=
        (L u).toZeroExtensionL1_ae.add (L v).toZeroExtensionL1_ae
  have hmem (w : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb) :
      MeasureTheory.MemLp (D.indicator (w.scalarLp : PParabolic.Space n → ℝ)) p.q volume :=
    (MeasureTheory.memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).2
      (MeasureTheory.Lp.memLp w.scalarLp)
  have hconv (w : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb) :
      MeasureTheory.ConvolutionExists κ (D.indicator (w.scalarLp : PParabolic.Space n → ℝ))
        (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p
      (hmem w) (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r).continuous
      (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r)
  have hcongr : κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      D.indicator ((L (u + v)).scalarLp : PParabolic.Space n → ℝ) =
      κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (D.indicator ((L u).scalarLp : PParabolic.Space n → ℝ) +
          D.indicator ((L v).scalarLp : PParabolic.Space n → ℝ)) :=
    MeasureTheory.convolution_congr (L := ContinuousLinearMap.lsmul ℝ ℝ)
      Filter.EventuallyEq.rfl hsource
  calc
    raw r (L (u + v)) =
        κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          D.indicator ((L (u + v)).scalarLp : PParabolic.Space n → ℝ) := by
      rfl
    _ = κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (D.indicator ((L u).scalarLp : PParabolic.Space n → ℝ) +
            D.indicator ((L v).scalarLp : PParabolic.Space n → ℝ)) := hcongr
    _ = κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          D.indicator ((L u).scalarLp : PParabolic.Space n → ℝ) +
        κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          D.indicator ((L v).scalarLp : PParabolic.Space n → ℝ) :=
      (hconv (L u)).distrib_add (hconv (L v))
    _ = raw r (L u) + raw r (L v) := rfl

private theorem raw_linear_smul {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius)
    (L : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb →L[ℝ] PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb)
    (c : ℝ) (u : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb) :
    raw r (L (c • u)) = c • raw r (L u) := by
  let κ := PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r
  have hsource : D.indicator ((L (c • u)).scalarLp : PParabolic.Space n → ℝ) =ᵐ[volume]
      c • D.indicator ((L u).scalarLp : PParabolic.Space n → ℝ) := by
    have hlin : ((L (c • u)).toZeroExtensionL1 : PParabolic.Space n → ℝ) =ᵐ[volume]
        c • ((L u).toZeroExtensionL1 : PParabolic.Space n → ℝ) := by
      have hlinLp : (L (c • u)).toZeroExtensionL1 = c • (L u).toZeroExtensionL1 := by
        rw [L.map_smul, PParabolic.FunctionSpaces.DirichletSpace.toZeroExtensionL1_smul]
      calc
        ((L (c • u)).toZeroExtensionL1 : PParabolic.Space n → ℝ) =ᵐ[volume]
            (c • (L u).toZeroExtensionL1 : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) := by
          exact Filter.Eventually.of_forall fun x =>
            congrFun (congrArg (fun z : Lp ℝ 1 (volume : Measure (PParabolic.Space n)) =>
              (z : PParabolic.Space n → ℝ)) hlinLp) x
        _ =ᵐ[volume] c • (L u).toZeroExtensionL1 := Lp.coeFn_smul c _
    calc
      D.indicator ((L (c • u)).scalarLp : PParabolic.Space n → ℝ) =ᵐ[volume]
          (L (c • u)).toZeroExtensionL1 := (L (c • u)).toZeroExtensionL1_ae.symm
      _ =ᵐ[volume] c • (L u).toZeroExtensionL1 := hlin
      _ =ᵐ[volume] c • D.indicator ((L u).scalarLp : PParabolic.Space n → ℝ) := by
        filter_upwards [(L u).toZeroExtensionL1_ae] with x hx
        simp [hx]
  have hcongr : κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      D.indicator ((L (c • u)).scalarLp : PParabolic.Space n → ℝ) =
      κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (c • D.indicator ((L u).scalarLp : PParabolic.Space n → ℝ)) :=
    MeasureTheory.convolution_congr (L := ContinuousLinearMap.lsmul ℝ ℝ)
      Filter.EventuallyEq.rfl hsource
  calc
    raw r (L (c • u)) =
        κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          D.indicator ((L (c • u)).scalarLp : PParabolic.Space n → ℝ) := rfl
    _ = κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (c • D.indicator ((L u).scalarLp : PParabolic.Space n → ℝ)) := hcongr
    _ = c • (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          D.indicator ((L u).scalarLp : PParabolic.Space n → ℝ)) :=
      MeasureTheory.convolution_smul (L := ContinuousLinearMap.lsmul ℝ ℝ)
    _ = c • raw r (L u) := rfl


/-! Signed slice estimates for spatial mollification. -/

private theorem signed_slice {n : ℕ}
    (p : PParabolic.Exponent) {D K : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.cthickening δ K ⊆ D ∧
      ∃ r : ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius,
        Tendsto (fun k => (r k).val) atTop (𝓝 0) ∧
        (∀ k, (r k).val ≤ δ) ∧
        ∀ (u : PParabolic.FunctionSpaces.W1pFunction D p.q),
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
            x ∉ K → u.toFun x = 0) →
          ∃ φ : ℕ → PParabolic.Space n → ℝ,
            (∀ k, φ k = PParabolic.Analysis.Internal.SpatialLpMollification.smooth
              (r k) (K.indicator u.toFun)) ∧
            (∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k)) ∧
            (∀ k, HasCompactSupport (φ k)) ∧
            (∀ k, tsupport (φ k) ⊆ D) ∧
            (∀ i : Fin n, Tendsto (fun k => eLpNorm
              (fun x => (fderiv ℝ (φ k) x)
                (PParabolic.FunctionSpaces.Internal.basisVec i) - u.grad x i)
              p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0)) := by
  obtain ⟨δ, hδ, hbuffer⟩ := hK.exists_cthickening_subset_open hD hKD
  let r : ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius := fun k =>
    ⟨min δ (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).val,
      lt_min hδ (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).property⟩
  have hr : Tendsto (fun k => (r k).val) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds : Tendsto (fun _ : ℕ => δ) atTop (𝓝 δ)).min
      PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius
    simpa only [min_eq_right hδ.le] using ht
  refine ⟨δ, hδ, hbuffer, r, hr, fun k => (min_le_left _ _).trans_eq rfl, ?_⟩
  intro u hu
  let F : PParabolic.Space n → ℝ := K.indicator u.toFun
  let G : PParabolic.Space n → PParabolic.Space n :=
    fun x i => D.indicator (fun y => u.grad y i) x
  have hF : MemLp F p.q volume :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2
      (u.memLp.mono_measure (Measure.restrict_mono hKD le_rfl))
  have hG (i : Fin n) : MemLp (fun x => G x i) p.q volume :=
    (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).2 (u.gradMemLp i)
  have hFzero : F =ᵐ[volume] D.indicator u.toFun := by
    have h := (ae_restrict_iff' hD.measurableSet).1 hu
    filter_upwards [h] with x hx
    dsimp only [F]
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK, indicator_of_mem (hKD hxK)]
    · rw [indicator_of_notMem hxK]
      by_cases hxD : x ∈ D
      · rw [indicator_of_mem hxD, hx hxD hxK]
      · rw [indicator_of_notMem hxD]
  have hweak : PParabolic.FunctionSpaces.HasWeakGradientOn univ F G :=
    (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae
      (hu := (PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_zeroExtension
        p hD hK hKD u hu))
      (hFzero.symm.filter_mono (ae_mono Measure.restrict_le_self))
      (fun _ => EventuallyEq.rfl))
  have hFs : support F ⊆ K := by
    intro x hx
    by_contra hxK
    exact hx (indicator_of_notMem hxK _)
  let a : ℕ → PParabolic.Space n → ℝ := fun k =>
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) F
  have ha (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a k) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hF _
  have hac (k : ℕ) : HasCompactSupport (a k) :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n (r k)).convolution
      (lsmul ℝ ℝ) (HasCompactSupport.intro hK fun x hx => by
        exact notMem_support.mp (fun hy => hx (hFs hy)))
  have has (k : ℕ) : tsupport (a k) ⊆ D :=
    (PParabolic.FunctionSpaces.Internal.CompactSobolev.tsupport_smooth_subset_cthickening
      hFs (r k)).trans
      ((Metric.cthickening_mono (min_le_left _ _) K).trans hbuffer)
  have hconv {f : PParabolic.Space n → ℝ} (hf : MemLp f p.q volume) :
      Tendsto (fun k => eLpNorm
        (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) f x - f x)
        p.q volume) atTop (𝓝 0) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub p hf
      (fun k => (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n (r k)).continuous)
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n (r k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n (r k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n (r k)) hr
      (fun k _ hx => PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero (r k) hx)
  have hGu (i : Fin n) :
      (fun x => G x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => u.grad x i) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hxD
    exact indicator_of_mem hxD _
  have hgrad (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => (fderiv ℝ (a k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) - u.grad x i)
      p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
    have ht : Tendsto (fun k => eLpNorm
        (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k)
          (fun y => G y i) x - G x i)
        p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv (hG i))
        (fun _ => zero_le) (fun _ => eLpNorm_restrict_le _ _ _ _)
    apply ht.congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [hGu i] with x hx
    rw [PParabolic.FunctionSpaces.Internal.SpatialLpMollification.fderiv_smooth_apply
      p hF (hweak i) (r k), hx]
  exact ⟨a, fun _ => rfl, ha, hac, has, hgrad⟩

/-- Dirichlet-space realization of the fixed-slice mollifications supplied by
`tc_c10g_smooth_w_interior_localization_compact_slice`. This is the compact
support, order, and strong gradient-norm convergence substep.
-/

private theorem dirichlet_signed_slice {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) {D K : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.cthickening δ K ⊆ D ∧
      ∃ r : ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius,
        Tendsto (fun k => (r k).val) atTop (𝓝 0) ∧
        (∀ k, (r k).val ≤ δ) ∧
        ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb),
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
            x ∉ K → v.scalarLp x = 0) →
          ∃ u : PParabolic.FunctionSpaces.W1pFunction D p.q,
            (v.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              u.toFun ∧
          ∃ φ : ℕ → PParabolic.Space n → ℝ,
            (∀ k, φ k = PParabolic.Analysis.Internal.SpatialLpMollification.smooth
              (r k) (K.indicator u.toFun)) ∧
            (∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k)) ∧
            (∀ k, HasCompactSupport (φ k)) ∧
            (∀ k, tsupport (φ k) ⊆ D) ∧
          ∃ A : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb,
            (∀ k, (A k).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ k) ∧
            (∀ k, (A k).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              PParabolic.FunctionSpaces.smoothSpatialGradient (φ k)) ∧
            Tendsto A atTop (𝓝 v) := by
  obtain ⟨δ, hδ, hbuffer, r, hr, hrδ, hslices⟩ :=
    signed_slice p hD hK hKD
  refine ⟨δ, hδ, hbuffer, r, hr, hrδ, ?_⟩
  intro v hzero
  obtain ⟨u, huv, hgrad⟩ := v.toClass.property
  have hzero' : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      x ∉ K → u.toFun x = 0 := by
    filter_upwards [huv, hzero] with x hx hvx
    rw [← hx]
    exact hvx
  obtain ⟨φ, hφeq, hφsmooth, hφcompact, hφsupport, hcoord⟩ :=
    hslices u.toW1pFunction hzero'
  let A : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb := fun k =>
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
      (φ k) (hφsmooth k) (hφcompact k) (hφsupport k)
  have hAvalue (k : ℕ) :
      (A k).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ k := by
    exact (((hφsmooth k).continuous.memLp_of_hasCompactSupport (hφcompact k)).restrict D).coeFn_toLp
  have hAgrad (k : ℕ) :
      (A k).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        PParabolic.FunctionSpaces.smoothSpatialGradient (φ k) := by
    filter_upwards [(PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient
      p (hφsmooth k) (hφcompact k)).coeFn_toLp] with x hx
    exact hx
  have hvgrad : v.gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) := by
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.gradientLp] using hgrad
  have hcoordA (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => (((A k).gradientLp - v.gradientLp) x) i)
      p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
    apply (hcoord i).congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub (A k).gradientLp v.gradientLp,
      hAgrad k, hvgrad] with x hsub hxA hxg
    rw [hsub]
    change (fderiv ℝ (φ k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) -
      u.grad x i = ((A k).gradientLp x - v.gradientLp x) i
    rw [hxA, hxg]
    rfl
  have hmeas (k : ℕ) : AEStronglyMeasurable
      (fun x => ((A k).gradientLp - v.gradientLp) x)
      (PParabolic.FunctionSpaces.spatialMeasure D) := by
    have hm := ((Lp.memLp (A k).gradientLp).sub (Lp.memLp v.gradientLp)).aestronglyMeasurable
    exact hm.congr (Lp.coeFn_sub (A k).gradientLp v.gradientLp).symm
  have hvec := PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates
    p hmeas hcoordA
  have hvec' : Tendsto (fun k => eLpNorm
      (fun x => (A k).gradientLp x - v.gradientLp x)
      p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
    apply hvec.congr
    intro k
    exact eLpNorm_congr_ae (Lp.coeFn_sub (A k).gradientLp v.gradientLp)
  have hLp : Tendsto (fun k => (A k).gradientLp) atTop (𝓝 v.gradientLp) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k => (A k).gradientLp) v.gradientLp).2 hvec'
  have hnorm : Tendsto (fun k => ‖(A k).gradientLp - v.gradientLp‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero).1 hLp
  have hA : Tendsto A atTop (𝓝 v) := by
    apply (tendsto_iff_norm_sub_tendsto_zero).2
    apply hnorm.congr
    intro k
    symm
    rw [PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient,
      PParabolic.FunctionSpaces.DirichletSpace.gradientLp_sub]
  exact ⟨u.toW1pFunction, huv, φ, hφeq, hφsmooth, hφcompact, hφsupport,
    A, hAvalue, hAgrad, hA⟩

/-- The one family is the literal spatial convolution after the fixed outer multiplier. -/
theorem exists_spatial_smoothing_slice_operator {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D) :
    let M : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb →L[ℝ] PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb :=
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier hn hDb ψ
        (hψ.of_le (by norm_num)) hcψ hsψ).comp
        PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap
    ∃ δ : ℝ, 0 < δ ∧ Metric.cthickening δ (tsupport ψ) ⊆ D ∧
      ∃ r : ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius,
        Tendsto (fun k => (r k).val) atTop (𝓝 0) ∧
        (∀ k, (r k).val ≤ δ) ∧
        ∃ S : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb →ₗ[ℝ] PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb,
          (∀ k v, (S k v).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k)
              (D.indicator ((M v).scalarLp : PParabolic.Space n → ℝ))) ∧
          (∀ k v, (S k v).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            PParabolic.FunctionSpaces.smoothSpatialGradient
              (PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k)
                (D.indicator ((M v).scalarLp : PParabolic.Space n → ℝ)))) ∧
          (∀ k v, ContDiff ℝ (⊤ : ℕ∞)
            (PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k)
              (D.indicator ((M v).scalarLp : PParabolic.Space n → ℝ)))) ∧
          (∀ k v, tsupport
              (PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k)
                (D.indicator ((M v).scalarLp : PParabolic.Space n → ℝ))) ⊆
              Metric.cthickening δ (tsupport ψ)) ∧
          (∀ k v, 0 ≤ (M v).scalarLp → ∀ x,
            0 ≤ PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k)
              (D.indicator ((M v).scalarLp : PParabolic.Space n → ℝ)) x) ∧
          (∀ v, Tendsto (fun k => S k v) atTop (𝓝 (M v))) := by
  classical
  dsimp only
  let K : Set (PParabolic.Space n) := tsupport ψ
  have hK : IsCompact K := hcψ
  have hKD : K ⊆ D := hsψ
  let M : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb →L[ℝ] PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb :=
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier hn hDb ψ
      (hψ.of_le (by norm_num)) hcψ hsψ).comp
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap
  obtain ⟨δ, hδ, hbuffer, r, hr, hrδ, hslices⟩ :=
    dirichlet_signed_slice hn p hD hDb hK hKD
  have hMvalue (v : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb) :
      (M v).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => ψ x * v.scalarLp x := by
    have hcut := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae
      hn hDb ψ (hψ.of_le (by norm_num)) hcψ hsψ
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap v)
    change (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement hn hDb ψ
      (hψ.of_le (by norm_num)) hcψ hsψ
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap v)).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => ψ x * v.scalarLp x
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst] using hcut
  have hMzero (v : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb) :
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → (M v).scalarLp x = 0 := by
    filter_upwards [hMvalue v] with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]
  have hdata : ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb,
      ∃ φ : ℕ → PParabolic.Space n → ℝ,
        (∀ k, φ k = raw (r k) (M v)) ∧
        (∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k)) ∧
        (∀ k, HasCompactSupport (φ k)) ∧
        (∀ k, tsupport (φ k) ⊆ Metric.cthickening δ K) ∧
        ∃ A : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb,
          (∀ k, (A k).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ k) ∧
          Tendsto A atTop (𝓝 (M v)) := by
    intro v
    obtain ⟨u, huv, φ, hφeq, hφsmooth, hφcompact, hφsupport,
        A, hAvalue, _hAgrad, hAstrong⟩ :=
      hslices (M v) (hMzero v)
    have huzero : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        x ∉ K → u.toFun x = 0 := by
      filter_upwards [huv, hMzero v] with x hx hzero hxK
      rw [← hx]
      exact hzero hxK
    have hKzero : K.indicator u.toFun =ᵐ[volume] D.indicator u.toFun := by
      have huzero' := (ae_restrict_iff' hD.measurableSet).1 huzero
      filter_upwards [huzero'] with x hx
      by_cases hxK : x ∈ K
      · have hxD := hKD hxK
        simp [hxK, hxD]
      · by_cases hxD : x ∈ D
        · simp [hxK, hxD, hx hxD hxK]
        · simp [hxK, hxD]
    have hvalue : D.indicator u.toFun =ᵐ[volume]
        D.indicator ((M v).scalarLp : PParabolic.Space n → ℝ) := by
      exact (ae_eq_restrict_iff_indicator_ae_eq hD.measurableSet).1 huv |>.symm
    have hsource : K.indicator u.toFun =ᵐ[volume]
        D.indicator ((M v).scalarLp : PParabolic.Space n → ℝ) := hKzero.trans hvalue
    have hFsupport : support (K.indicator u.toFun) ⊆ K := by
      intro x hx
      by_contra hxK
      exact hx (indicator_of_notMem hxK _)
    have hφraw (k : ℕ) : φ k = raw (r k) (M v) := by
      calc
        φ k = PParabolic.Analysis.Internal.SpatialLpMollification.smooth
            (r k) (K.indicator u.toFun) := hφeq k
        _ = PParabolic.Analysis.Internal.SpatialLpMollification.smooth
            (r k) (D.indicator ((M v).scalarLp : PParabolic.Space n → ℝ)) := by
          unfold PParabolic.Analysis.Internal.SpatialLpMollification.smooth
          exact MeasureTheory.convolution_congr (L := ContinuousLinearMap.lsmul ℝ ℝ)
            Filter.EventuallyEq.rfl hsource
        _ = raw (r k) (M v) := rfl
    refine ⟨φ, hφraw, hφsmooth, hφcompact, ?_, A, hAvalue, hAstrong⟩
    intro k
    have hφtight : tsupport (φ k) ⊆ Metric.cthickening (r k).val K := by
      rw [hφeq k]
      exact PParabolic.FunctionSpaces.Internal.CompactSobolev.tsupport_smooth_subset_cthickening
        hFsupport (r k)
    exact hφtight.trans (Metric.cthickening_mono (hrδ k) K)
  choose φ hφraw hφsmooth hφcompact hφtight A hAvalue hAstrong using hdata
  have hrawsmooth (k : ℕ) (v : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb) :
      ContDiff ℝ (⊤ : ℕ∞) (raw (r k) (M v)) :=
    hφraw v k ▸ hφsmooth v k
  have hrawcompact (k : ℕ) (v : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb) :
      HasCompactSupport (raw (r k) (M v)) :=
    hφraw v k ▸ hφcompact v k
  have hrawtight (k : ℕ) (v : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb) :
      tsupport (raw (r k) (M v)) ⊆ Metric.cthickening δ K :=
    (hφraw v k).symm ▸ hφtight v k
  let sval (k : ℕ) (v : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb) :=
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := hD) (hb := hDb)
      (raw (r k) (M v)) (hrawsmooth k v) (hrawcompact k v)
      ((hrawtight k v).trans hbuffer)
  have hsvalscalar (k : ℕ) (v : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb) :
      (sval k v).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        raw (r k) (M v) :=
    (((hrawsmooth k v).continuous.memLp_of_hasCompactSupport (hrawcompact k v)).restrict D).coeFn_toLp
  have hmem (v : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb) :
      MemLp (D.indicator ((M v).scalarLp : PParabolic.Space n → ℝ)) p.q volume :=
    (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).2 (Lp.memLp (M v).scalarLp)
  have hnonneg (v : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb)
      (hv : 0 ≤ (M v).scalarLp) :
      ∀ᵐ x ∂volume, 0 ≤ D.indicator ((M v).scalarLp : PParabolic.Space n → ℝ) x := by
    have hv' : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (M v).scalarLp x :=
      (Lp.coeFn_nonneg (M v).scalarLp).mpr hv
    have hv'' := (ae_restrict_iff' hD.measurableSet).1 hv'
    filter_upwards [hv''] with x hx
    by_cases hxD : x ∈ D
    · simp [hxD, hx hxD]
    · simp [hxD]
  let S : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb →ₗ[ℝ]
      PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb := fun k =>
    { toFun := sval k
      map_add' := by
        intro u v
        apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
        rw [PParabolic.FunctionSpaces.DirichletSpace.scalarLp_add]
        apply Lp.ext
        filter_upwards [hsvalscalar k (u + v), hsvalscalar k u, hsvalscalar k v,
          Lp.coeFn_add (sval k u).scalarLp (sval k v).scalarLp] with x hsum hu hv hadd
        calc
          ((sval k (u + v)).scalarLp : PParabolic.Space n → ℝ) x =
              raw (r k) (M (u + v)) x := hsum
          _ =
              raw (r k) (M u) x + raw (r k) (M v) x :=
            congrFun (raw_linear_add hn p hD hDb (r k) M u v) x
          _ = ((sval k u).scalarLp : PParabolic.Space n → ℝ) x +
                ((sval k v).scalarLp : PParabolic.Space n → ℝ) x := by rw [← hu, ← hv]
          _ = (((sval k u).scalarLp + (sval k v).scalarLp :
                Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
                PParabolic.Space n → ℝ) x := hadd.symm
      map_smul' := by
        intro c u
        apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
        rw [PParabolic.FunctionSpaces.DirichletSpace.scalarLp_smul]
        apply Lp.ext
        filter_upwards [hsvalscalar k (c • u), hsvalscalar k u,
          Lp.coeFn_smul c (sval k u).scalarLp] with x hsmul hu hmul
        rw [hsmul]
        calc
          raw (r k) (M (c • u)) x = c • raw (r k) (M u) x :=
            congrFun (raw_linear_smul hn p hD hDb (r k) M c u) x
          _ = c • ((sval k u).scalarLp : PParabolic.Space n → ℝ) x := by rw [← hu]
          _ = ((c • (sval k u).scalarLp : Lp ℝ p.q
                (PParabolic.FunctionSpaces.spatialMeasure D)) :
                PParabolic.Space n → ℝ) x := hmul.symm }
  have hSscalar (k : ℕ) (v : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb) :
      (S k v).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        raw (r k) (M v) := hsvalscalar k v
  have hSgradient (k : ℕ) (v : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb) :
      (S k v).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        PParabolic.FunctionSpaces.smoothSpatialGradient (raw (r k) (M v)) := by
    exact (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p
      (hrawsmooth k v) (hrawcompact k v)).coeFn_toLp
  refine ⟨δ, hδ, ?_, r, hr, hrδ, S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [K] using hbuffer
  · intro k v
    simpa only [raw] using hSscalar k v
  · intro k v
    simpa only [raw] using hSgradient k v
  · intro k v
    exact hrawsmooth k v
  · intro k v
    simpa only [K, raw] using hrawtight k v
  · intro k v hv x
    exact PParabolic.Analysis.Internal.spatial_mollification_preserves_ae_nonneg p
      (hmem v) (hnonneg v hv) (r k) x
  · intro v
    have hSA (k : ℕ) : S k v = A v k := by
      apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
      apply Lp.ext
      have hrawφ : raw (r k) (M v) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          φ v k := Filter.Eventually.of_forall fun x => congrFun (hφraw v k).symm x
      exact (hSscalar k v).trans (hrawφ.trans (hAvalue v k).symm)
    have hfun : (fun k => S k v) = A v := by
      funext k
      exact hSA k
    rw [hfun]
    exact hAstrong v




variable {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
  {D : Set (PParabolic.Space n)} (hD : IsOpen D)
  (hDb : Bornology.IsBounded D)

local notation "X" => PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb
local notation "LOne" => Lp ℝ 1 (volume : Measure (PParabolic.Space n))
local notation "μD" => PParabolic.FunctionSpaces.spatialMeasure D

private theorem factor_clm
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (i : F →L[ℝ] G) (hi : Function.Injective i)
    (T : E →ₗ[ℝ] F) (S : E →L[ℝ] G)
    (h : ∀ x, i (T x) = S x) :
    ∃ L : E →L[ℝ] F, ∀ x, L x = T x := by
  have hclosed : Continuous T := T.continuous_of_seq_closed_graph (by
    intro u x y hx hy
    apply hi
    have hy' : Tendsto (fun k => i (T (u k))) atTop (𝓝 (i y)) :=
      (i.continuous.tendsto y).comp hy
    have hx' : Tendsto (fun k => i (T (u k))) atTop (𝓝 (S x)) := by
      simpa only [Function.comp_def, h] using (S.continuous.tendsto x).comp hx
    exact (tendsto_nhds_unique hy' hx').trans (h x).symm)
  exact ⟨⟨T, hclosed⟩, fun _ => rfl⟩

private theorem uniform_bound_of_strong_convergence
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℕ → E →L[ℝ] F) (M : E →L[ℝ] F)
    (hpoint : ∀ x, Tendsto (fun k => T k x) atTop (𝓝 (M x))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖T k - M‖ ≤ C := by
  have hzero (x : E) : Tendsto (fun k => (T k - M) x) atTop (𝓝 0) := by
    simpa only [sub_apply, sub_self] using
      (hpoint x).sub (tendsto_const_nhds (x := M x))
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun k => T k - M) (by
    intro x
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (hzero x)).exists_norm_le
    exact ⟨C, fun k => hC _ (mem_range_self k)⟩)
  exact ⟨max C 0, le_max_right _ _, fun k => (hC k).trans (le_max_left _ _)⟩

private theorem ambient_formula
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius)
    (M : X →L[ℝ] X) (S : X →ₗ[ℝ] X)
    (C : LOne →L[ℝ] LOne)
    (hC : ∀ u : LOne,
      (C u : PParabolic.Space n → ℝ) =ᵐ[volume]
        PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
          (u : PParabolic.Space n → ℝ))
    (hscalar : ∀ v, (S v).scalarLp =ᵐ[μD]
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
        (D.indicator ((M v).scalarLp : PParabolic.Space n → ℝ)))
    (hsupport : ∀ v, tsupport
      (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
        (D.indicator ((M v).scalarLp : PParabolic.Space n → ℝ))) ⊆ D)
    (v : X) :
    PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionL1ContinuousLinearMap (S v) =
      C (PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionL1ContinuousLinearMap (M v)) := by
  let f : PParabolic.Space n → ℝ :=
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
      (D.indicator ((M v).scalarLp : PParabolic.Space n → ℝ))
  have hleft :
      ((PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionL1ContinuousLinearMap (S v) : LOne) :
        PParabolic.Space n → ℝ) =ᵐ[volume] f := by
    have hzero := (S v).toZeroExtensionL1_ae
    have hscalar' :
        D.indicator ((S v).scalarLp : PParabolic.Space n → ℝ) =ᵐ[volume] D.indicator f :=
      (ae_eq_restrict_iff_indicator_ae_eq hD.measurableSet).1 (hscalar v)
    have hfs : D.indicator f =ᵐ[volume] f := by
      filter_upwards [] with x
      by_cases hx : x ∈ D
      · simp only [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        exact (image_eq_zero_of_notMem_tsupport (fun hfx => hx (hsupport v hfx))).symm
    have hzero' :
        ((PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionL1ContinuousLinearMap (S v) : LOne) :
          PParabolic.Space n → ℝ) =ᵐ[volume]
          D.indicator ((S v).scalarLp : PParabolic.Space n → ℝ) := by
      simpa only [PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionL1ContinuousLinearMap_apply]
        using hzero
    exact hzero'.trans (hscalar'.trans hfs)
  have hinput :
      ((PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionL1ContinuousLinearMap (M v) : LOne) :
        PParabolic.Space n → ℝ) =ᵐ[volume]
        D.indicator ((M v).scalarLp : PParabolic.Space n → ℝ) :=
    (M v).toZeroExtensionL1_ae
  have hsmooth :
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
        ((PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionL1ContinuousLinearMap (M v) : LOne) :
          PParabolic.Space n → ℝ) =ᵐ[volume] f := by
    unfold PParabolic.Analysis.Internal.SpatialLpMollification.smooth f
    filter_upwards [] with x
    exact congrFun (MeasureTheory.convolution_congr (L := ContinuousLinearMap.lsmul ℝ ℝ)
      Filter.EventuallyEq.rfl hinput) x
  have hright :
      ((C (PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionL1ContinuousLinearMap (M v)) : LOne) :
        PParabolic.Space n → ℝ) =ᵐ[volume] f :=
    (hC _).trans hsmooth
  apply Lp.ext
  exact hleft.trans hright.symm

/-- The literal scalar slice identity gives a closed graph through the ambient
zero extension, and strong convergence then supplies one uniform operator bound.
-/
theorem exists_uniformly_bounded_spatial_smoothing_operators
    (M : X →L[ℝ] X)
    (r : ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius)
    (S : ℕ → X →ₗ[ℝ] X)
    (hscalar : ∀ k v, (S k v).scalarLp =ᵐ[μD]
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k)
        (D.indicator ((M v).scalarLp : PParabolic.Space n → ℝ)))
    (hsupport : ∀ k v, tsupport
      (PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k)
        (D.indicator ((M v).scalarLp : PParabolic.Space n → ℝ))) ⊆ D)
    (hstrong : ∀ v, Tendsto (fun k => S k v) atTop (𝓝 (M v))) :
    ∃ T : ℕ → X →L[ℝ] X,
      (∀ k v, T k v = S k v) ∧
      (∀ v, Tendsto (fun k => T k v) atTop (𝓝 (M v))) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖T k - M‖ ≤ C := by
  have hinjective :=
    (PParabolic.FunctionSpaces.DirichletSpace.zeroExtend_injective_and_l1_smoothing_bounds.{0} hn p hD hDb).1
  have hoperators :=
    (PParabolic.FunctionSpaces.DirichletSpace.zeroExtend_injective_and_l1_smoothing_bounds.{0} hn p hD hDb).2.1
  let i : X →L[ℝ] LOne :=
    PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionL1ContinuousLinearMap
  have hi : Function.Injective i := hinjective
  have hfactor : ∀ k, ∃ L : X →L[ℝ] X, ∀ v, L v = S k v := by
    intro k
    obtain ⟨C, _hCnorm, hC⟩ := hoperators (r k)
    refine factor_clm i hi (S k) (C.comp (i.comp M)) ?_
    intro v
    exact ambient_formula hn p hD hDb (r k) M (S k) C hC
      (fun v => hscalar k v) (fun v => hsupport k v) v
  choose T hT using hfactor
  have hTstrong : ∀ v, Tendsto (fun k => T k v) atTop (𝓝 (M v)) := by
    intro v
    exact (hstrong v).congr' (Filter.Eventually.of_forall fun k => (hT k v).symm)
  obtain ⟨C, hCnonneg, hCbound⟩ := uniform_bound_of_strong_convergence T M hTstrong
  exact ⟨T, hT, hTstrong, C, hCnonneg, hCbound⟩



end PParabolic.FunctionSpaces.DirichletSpace
end
