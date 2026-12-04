/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.IntrinsicAffineEnergyTransport
public import PParabolic.Equation.Scaling.Norms
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.Trace.ProductTest
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import PParabolic.Regularity.Continuity.BackgroundAffineMeasure
import PParabolic.Regularity.Continuity.PerronLegacy.CutoffPair
import PParabolic.Regularity.Degenerate.MeasureToPointBackwardEnergy
import PParabolic.Regularity.Degenerate.MeasureToPoint.IterationSlices
import PParabolic.FunctionSpaces.Sobolev.Multiplier.SmoothSobolevMultiplier
import PParabolic.Regularity.Continuity.BackwardTruncationCutoffs
import PParabolic.Regularity.Continuity.LowerTruncationEnergy
import PParabolic.Regularity.Continuity.ParabolicSobolevAllDimensions
import PParabolic.Regularity.Continuity.LowerLevelIterationRecurrence
import PParabolic.Regularity.Degenerate.MeasureToPoint.NonlinearIteration
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
noncomputable section
open Set MeasureTheory
open Wiener.LocalEnergy
open Filter
open scoped Topology ENNReal

namespace Wiener.Resolutivity.Regularity

/-- Intrinsic scaling of a raw weak supersolution, retaining the literal
scaled spatial gradient. -/
private theorem dr811_raw_intrinsic_scaling_translated {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (y : PParabolic.Space n) (q r b : ℝ) (hq : 0 < q) (hr : 0 < r) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y b r s
    PParabolic.IsWeakSupersolutionWith p (T ⁻¹' U)
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y b r s q u)
      (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y b r s q G) := by
  let s := q ^ (2 - p.val) * r ^ p.val
  let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y b r s
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  have hscale : s * q ^ (p.val - 2) / r ^ p.val = 1 := by
    have he : q ^ (2 - p.val) * q ^ (p.val - 2) = 1 := by
      rw [← Real.rpow_add hq]
      have hz : 2 - p.val + (p.val - 2) = 0 := by ring
      rw [hz, Real.rpow_zero]
    dsimp only [s]
    rw [mul_right_comm, he, one_mul, div_self (Real.rpow_pos_of_pos hr _).ne']
  have henergy := PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_open_energy_translated p U u G hu.1.1
    hu.1.coherent y q r s b hq hr hs
  have hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (T ⁻¹' U)
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y b r s q u)
      (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y b r s q G) :=
    PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy henergy.1.1 henergy.2
  refine ⟨hraw, ?_⟩
  intro φ hφ
  let ψ : PParabolic.Analysis.smoothTestSubmodule U :=
    ⟨PParabolic.Equation.LocalEnergy.Scaling.pushedTest y b r s φ,
      PParabolic.Regularity.Internal.LocalEnergy.Weak.translated_pushedTest_open_mem U y r s b hr hs φ⟩
  change 0 ≤ ∫ z in T ⁻¹' U,
    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y b r s q u)
      (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y b r s q G) φ.val z ∂volume
  rw [PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_translated_affine_open_residual p U u G y q r s b hq hr hs hscale φ]
  exact mul_nonneg (inv_pos.mpr (mul_pos hq (pow_pos hr n))).le
    (hu.2 ψ (fun z => hφ _))

/-- The actual averaged right L¹ trace is preserved by the intrinsic affine
normalization on the literal affine preimage of its spatial set. -/
private theorem dr811_affine_l1_right_trace {n : ℕ}
    (y : PParabolic.Space n) (s : ℝ) (D : Set (PParabolic.Space n)) {R τ M : ℝ}
    (hR : 0 < R) (hτ : 0 < τ) (_hM : 0 < M)
    (u : PParabolic.Space n × ℝ → ℝ) (u0 : PParabolic.Space n → ℝ)
    (hu0 : u0 = fun x => u (x,s))
    (hmem : MemLp u0 1 (volume.restrict D))
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h,
        eLpNorm (fun x => u (x,s+a)-u0 x) 1 (volume.restrict D))
      (𝓝[>] 0) (𝓝 0)) :
    MemLp (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R τ M u (x,0)) 1
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y R ⁻¹' D)) ∧
    (∀ h : ℝ,
      eLpNorm
          (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R τ M u (x,h) -
            PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R τ M u (x,0))
          1 (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y R ⁻¹' D)) =
        ‖(M⁻¹ : ℝ)‖ₑ * ENNReal.ofReal ((R^n)⁻¹) *
          eLpNorm (fun x => u (x,s+τ*h)-u0 x) 1 (volume.restrict D)) ∧
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h,
        eLpNorm
          (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R τ M u (x,a) -
            PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R τ M u (x,0))
          1 (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y R ⁻¹' D)))
      (𝓝[>] 0) (𝓝 0) := by
  let D' := PParabolic.Equation.LocalEnergy.Scaling.affineSpace y R ⁻¹' D
  let A : ℝ≥0∞ := ‖(M⁻¹ : ℝ)‖ₑ * ENNReal.ofReal ((R^n)⁻¹)
  have hA : A ≠ ∞ := by
    dsimp only [A]
    exact ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top
  have hmem' : MemLp (fun x => u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y R x)) 1
      (volume.restrict D') :=
    (PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff y hR D u0 1).mpr hmem
  have hmemscaled : MemLp (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R τ M u (x,0)) 1
      (volume.restrict D') := by
    have heq : (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R τ M u (x,0)) =
        M⁻¹ • (u0 ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpace y R) := by
      funext x
      simp [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, hu0]
    rw [heq]
    exact hmem'.const_smul _
  have hmul : Tendsto (fun h : ℝ => τ*h) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hc : Continuous (fun h : ℝ => τ*h) := continuous_const.mul continuous_id
      simpa only [mul_zero] using (hc.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact mul_pos hτ hh
  have htraceComp := htrace.comp hmul
  have hnorm (h : ℝ) :
      eLpNorm
          (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R τ M u (x,h) -
            PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R τ M u (x,0))
          1 (volume.restrict D') =
        A * eLpNorm (fun x => u (x,s+τ*h)-u0 x) 1 (volume.restrict D) := by
    have hfun : (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R τ M u (x,h) -
        PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R τ M u (x,0)) =
        M⁻¹ • ((fun x => u (x,s+τ*h)-u0 x) ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpace y R) := by
      funext x
      simp [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, hu0, mul_sub]
    rw [hfun, MeasureTheory.eLpNorm_const_smul,
      PParabolic.Equation.Internal.LocalEnergy.Scaling.eLpNorm_affineSpace y hR D _ 1]
    simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one, A]
    ac_rfl
  have htime (h : ℝ) (hh : 0 < h) :
      ∫⁻ a in Ioo 0 h,
        eLpNorm (fun x => u (x,s+τ*a)-u0 x) 1 (volume.restrict D) =
      ENNReal.ofReal τ⁻¹ *
        ∫⁻ a in Ioo 0 (τ*h),
          eLpNorm (fun x => u (x,s+a)-u0 x) 1 (volume.restrict D) := by
    let I : Set ℝ := Ioo 0 (τ*h)
    let g := fun a : ℝ => eLpNorm (fun x => u (x,s+a)-u0 x) 1 (volume.restrict D)
    have hpre : PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 τ ⁻¹' I = Ioo 0 h := by
      dsimp only [I]
      simpa only [zero_add, mul_zero] using
        (PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo (0:ℝ) hτ 0 h)
    have hm := PParabolic.Equation.Internal.LocalEnergy.Scaling.map_affineTime_restrict (0:ℝ) hτ I
    rw [hpre] at hm
    have he := MeasureTheory.lintegral_map_equiv (μ := volume.restrict (Ioo 0 h))
      (f := g) (PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeEquiv (0:ℝ) hτ)
    simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.coe_affineTimeEquiv] at he
    rw [hm, MeasureTheory.lintegral_smul_measure] at he
    simpa only [I, g, PParabolic.Equation.LocalEnergy.Scaling.affineTime, mul_zero, add_zero, zero_add,
      smul_eq_mul] using he.symm
  have havg (h : ℝ) (hh : 0 < h) :
      ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h,
          eLpNorm
            (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R τ M u (x,a) -
              PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R τ M u (x,0))
            1 (volume.restrict D') =
      A * (ENNReal.ofReal (τ*h)⁻¹ *
        ∫⁻ a in Ioo 0 (τ*h),
          eLpNorm (fun x => u (x,s+a)-u0 x) 1 (volume.restrict D)) := by
    simp_rw [hnorm]
    rw [MeasureTheory.lintegral_const_mul' A _ hA, htime h hh]
    have hinv : ENNReal.ofReal h⁻¹ * ENNReal.ofReal τ⁻¹ =
        ENNReal.ofReal (τ*h)⁻¹ := by
      rw [← ENNReal.ofReal_mul (p := h⁻¹) (q := τ⁻¹)
        (inv_nonneg.mpr hh.le)]
      congr 1
      field_simp [ne_of_gt hh, ne_of_gt hτ]
    calc
      _ = A * ((ENNReal.ofReal h⁻¹ * ENNReal.ofReal τ⁻¹) *
          ∫⁻ a in Ioo 0 (τ*h),
            eLpNorm (fun x => u (x,s+a)-u0 x) 1 (volume.restrict D)) := by ac_rfl
      _ = A * (ENNReal.ofReal (τ*h)⁻¹ *
          ∫⁻ a in Ioo 0 (τ*h),
            eLpNorm (fun x => u (x,s+a)-u0 x) 1 (volume.restrict D)) := by rw [hinv]
  refine ⟨hmemscaled, ?_, ?_⟩
  · intro h
    simpa only [A] using hnorm h
  have hlim := ENNReal.Tendsto.const_mul htraceComp (Or.inr hA)
  simp only [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := by simpa using hh
  simpa only [Function.comp_apply, D'] using (havg h hh').symm

/-- The intrinsic rescaling transfers the raw supersolution, nonnegativity,
full-slice lower bound, and averaged right `L¹` trace to the normalized
cylinder. -/
private theorem dr811_step1_claim1 {n : ℕ} (p : PParabolic.Exponent) (_hn : 1 ≤ n)
    (_hp2 : p.val < 2) (y : PParabolic.Space n) (s R M θ : ℝ)
    (hR : 0 < R) (hM : 0 < M) (_hθ : 0 < θ) (_hθ1 : θ ≤ 1)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hclosed : closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
      Icc s (s + M^(2-p.val)*R^p.val*θ) ⊆ U)
    (hnonneg : ∀ᵐ z ∂((volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
      (volume.restrict (Ioo s (s + M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z)
    (hslice : ∀ᵐ x ∂volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s))
    (hmem : MemLp (fun x => u (x,s)) 1
      (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h,
        eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
      (𝓝[>] 0) (𝓝 0)) :
    let T : ℝ := M^(2-p.val)*R^p.val
    let K0 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
    let K : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < R}
    let I0 : Set ℝ := Ioo 0 θ
    let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s R T
    IsOpen (F ⁻¹' U) ∧
    closure (K0 ×ˢ Icc (0:ℝ) θ) ⊆ F ⁻¹' U ∧
    (T * M^(p.val-2) * R^(-p.val) = 1) ∧
    PParabolic.IsWeakSupersolutionWith p (F ⁻¹' U)
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u)
      (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R T M G) ∧
    (∀ᵐ z ∂((volume.restrict K0).prod (volume.restrict I0)),
      0 ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u z) ∧
    (∀ᵐ x ∂volume.restrict K0,
      1 ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u (x,0)) ∧
    MemLp (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u (x,0)) 1
      (volume.restrict K0) ∧
    (∀ h : ℝ,
      eLpNorm
        (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u (x,h) -
          PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u (x,0))
        1 (volume.restrict K0) =
      ‖(M⁻¹:ℝ)‖ₑ * ENNReal.ofReal ((R^n)⁻¹) *
        eLpNorm (fun x => u (x,s+T*h)-u (x,s)) 1
          (volume.restrict K)) ∧
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h,
        eLpNorm
          (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u (x,a) -
            PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u (x,0))
          1 (volume.restrict K0))
      (𝓝[>] 0) (𝓝 0) := by
  let T : ℝ := M^(2-p.val)*R^p.val
  let K0 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let K : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < R}
  let I0 : Set ℝ := Ioo 0 θ
  let Ip : Set ℝ := Ioo s (s+T*θ)
  let S : PParabolic.Space n → PParabolic.Space n := PParabolic.Equation.LocalEnergy.Scaling.affineSpace y R
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s R T
  have hT : 0 < T := mul_pos (Real.rpow_pos_of_pos hM _)
    (Real.rpow_pos_of_pos hR _)
  have hKpre : S ⁻¹' K = K0 := by
    simpa only [S,K,K0] using
      PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_preimage_coordinate_cube y R hR
  have hKimage : S '' K0 = K := by
    have he := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hR).image_preimage K
    simpa only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceHomeomorph,S,K,hKpre] using he
  have hIpre : PParabolic.Equation.LocalEnergy.Scaling.affineTime s T ⁻¹' Ip = I0 := by
    simpa only [Ip,I0,mul_zero,add_zero] using
      PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo s hT 0 θ
  have hIimage : PParabolic.Equation.LocalEnergy.Scaling.affineTime s T '' I0 = Ip := by
    have he := (PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeEquiv s hT).image_preimage Ip
    simpa only [PParabolic.Equation.Internal.LocalEnergy.Scaling.coe_affineTimeEquiv,Ip,I0,hIpre] using he
  have hder : ∀ t ∈ I0, HasDerivAt (PParabolic.Equation.LocalEnergy.Scaling.affineTime s T) T t := by
    intro t _
    change HasDerivAt (fun x => s+T*x) T t
    simpa only [id_def,mul_one] using ((hasDerivAt_id t).const_mul T).const_add s
  have hinj : Set.InjOn (PParabolic.Equation.LocalEnergy.Scaling.affineTime s T) I0 := by
    intro a _ b _ hab
    have hmul : T*a = T*b := by
      dsimp only [PParabolic.Equation.LocalEnergy.Scaling.affineTime] at hab
      exact add_left_cancel hab
    exact mul_left_cancel₀ hT.ne' hmul
  have hweight : AEMeasurable (fun _ : ℝ => ENNReal.ofReal |T|)
      (volume.restrict I0) := aemeasurable_const
  have hweightpos : ∀ᵐ t ∂volume.restrict I0,
      ENNReal.ofReal |T| ≠ 0 := by
    filter_upwards with t
    exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr hT.ne')).ne'
  have hqmp := PParabolic.Regularity.Internal.affine_space_time_quasiMeasurePreserving_on_sets
    y hR (I := I0) (J := Ip) measurableSet_Ioo
    (PParabolic.Equation.LocalEnergy.Scaling.affineTime s T) (fun _ => T) (PParabolic.Equation.Internal.LocalEnergy.Scaling.measurable_affineTime s T)
    hinj hIimage hder hweight hweightpos K0
  have hqmp' : Measure.QuasiMeasurePreserving F
      ((volume.restrict K0).prod (volume.restrict I0))
      ((volume.restrict K).prod (volume.restrict Ip)) := by
    change Measure.QuasiMeasurePreserving
      (fun z : PParabolic.Space n × ℝ => (S z.1, PParabolic.Equation.LocalEnergy.Scaling.affineTime s T z.2))
      ((volume.restrict K0).prod (volume.restrict I0))
      ((volume.restrict K).prod (volume.restrict Ip))
    rw [← hKimage]
    change Measure.QuasiMeasurePreserving
      (fun z : PParabolic.Space n × ℝ => (S z.1, PParabolic.Equation.LocalEnergy.Scaling.affineTime s T z.2))
      ((volume.restrict K0).prod (volume.restrict I0))
      ((volume.restrict (S '' K0)).prod (volume.restrict Ip)) at hqmp
    exact hqmp
  have hspaceMap : Measure.map S (volume.restrict K0) =
      ENNReal.ofReal ((R^n)⁻¹) • volume.restrict K := by
    have hm := PParabolic.Equation.LocalEnergy.Scaling.map_affineSpace_restrict y hR K
    rw [hKpre] at hm
    exact hm
  have hspaceQMP : Measure.QuasiMeasurePreserving S
      (volume.restrict K0) (volume.restrict K) := by
    refine ⟨PParabolic.Equation.LocalEnergy.Scaling.measurable_affineSpace y R, ?_⟩
    rw [hspaceMap]
    exact Measure.smul_absolutelyContinuous
  have hslice' := hspaceQMP.ae hslice
  have hscaledSlice : ∀ᵐ x ∂volume.restrict K0,
      1 ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u (x,0) := by
    filter_upwards [hslice'] with x hx
    have hmul : M⁻¹*M = 1 := inv_mul_cancel₀ hM.ne'
    have hle : 1 ≤ M⁻¹*u (S x,s) := by
      calc
        1 = M⁻¹*M := hmul.symm
        _ ≤ M⁻¹*u (S x,s) :=
          mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hM.le)
    simpa [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,S,PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using hle
  have hnonneg' := hqmp'.ae hnonneg
  have hscaledNonneg : ∀ᵐ z ∂((volume.restrict K0).prod (volume.restrict I0)),
      0 ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u z := by
    filter_upwards [hnonneg'] with z hz
    exact mul_nonneg (inv_nonneg.mpr hM.le) hz
  have htrace' := dr811_affine_l1_right_trace y s K hR hT hM u
    (fun x => u (x,s)) rfl hmem htrace
  have htraceK0 :
      MemLp (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u (x,0)) 1
          (volume.restrict K0) ∧
      (∀ h : ℝ,
        eLpNorm
            (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u (x,h) -
              PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u (x,0))
            1 (volume.restrict K0) =
          ‖(M⁻¹:ℝ)‖ₑ * ENNReal.ofReal ((R^n)⁻¹) *
            eLpNorm (fun x => u (x,s+T*h)-u (x,s)) 1
              (volume.restrict K)) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h,
          eLpNorm
            (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u (x,a) -
              PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u (x,0))
            1 (volume.restrict K0))
        (𝓝[>] 0) (𝓝 0) := by
    simpa only [S, K, K0, hKpre] using htrace'
  have hflux : T*M^(p.val-2)*R^(-p.val)=1 := by
    dsimp only [T]
    have hMpow : M^(2-p.val)*M^(p.val-2)=1 := by
      rw [← Real.rpow_add hM]
      have he : 2-p.val+(p.val-2)=0 := by ring
      rw [he, Real.rpow_zero]
    have hRpow : R^p.val*R^(-p.val)=1 := by
      rw [← Real.rpow_add hR]
      have he : p.val+(-p.val)=0 := by ring
      rw [he, Real.rpow_zero]
    calc
      _ = (M^(2-p.val)*M^(p.val-2))*(R^p.val*R^(-p.val)) := by ac_rfl
      _ = 1 := by rw [hMpow,hRpow]; ring
  have hopen : IsOpen (F ⁻¹' U) := by
    exact hU.preimage (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph y s hR hT).continuous
  have hScl : S '' closure K0 ⊆ closure K := by
    rw [← hKimage]
    calc
      S '' closure K0 = closure (S '' K0) := by
        simpa only [S,PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceHomeomorph] using
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hR).image_closure K0
      _ ⊆ closure (S '' K0) := Set.Subset.rfl
  have hclosure : closure (K0 ×ˢ Icc (0:ℝ) θ) ⊆ F ⁻¹' U := by
    intro z hz
    have hz' : z ∈ closure K0 ×ˢ Icc (0:ℝ) θ := by
      rw [closure_prod_eq,closure_Icc] at hz
      exact hz
    have htimeLo : s ≤ s+T*z.2 := by nlinarith [mul_nonneg hT.le hz'.2.1]
    have htimeHi : s+T*z.2 ≤ s+T*θ := by
      have hmul' := mul_le_mul_of_nonneg_left hz'.2.2 hT.le
      linarith
    have hF : F z ∈ closure K ×ˢ Icc s (s+T*θ) :=
      ⟨hScl ⟨z.1,hz'.1,rfl⟩,⟨htimeLo,htimeHi⟩⟩
    exact hclosed hF
  have hraw := dr811_raw_intrinsic_scaling_translated p U u G hu y M R s hM hR
  refine ⟨hopen,hclosure,hflux,?_,hscaledNonneg,hscaledSlice,
    htraceK0.1,?_,htraceK0.2.2⟩
  · simpa only [T] using hraw
  · intro h
    simpa only [T] using htraceK0.2.1 h

private theorem dr811_inverse_receiver {n : ℕ} (p : PParabolic.Exponent)
    (y : PParabolic.Space n) (s R M θ : ℝ) (hR : 0 < R) (hM : 0 < M)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hscaled : ∀ᵐ z ∂((volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i| < (1/2:ℝ)}).prod
      (volume.restrict (Ioo (0:ℝ) θ))),
        (1/2:ℝ) ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R (M^(2-p.val)*R^p.val) M u z) :
    ∀ᵐ z ∂((volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R/2}).prod
      (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), M/2 ≤ u z := by
  let T : ℝ := M^(2-p.val)*R^p.val
  have hT : 0 < T := by dsimp [T]; positivity
  let Khalf : Set (PParabolic.Space n) := {x | ∀ i, |x i| < (1/2:ℝ)}
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < R/2}
  let I : Set ℝ := Ioo s (s+T*θ)
  have hD : PParabolic.Equation.LocalEnergy.Scaling.affineSpace y R ⁻¹' D = Khalf := by
    ext x
    simp only [Set.mem_preimage,D,Khalf,Set.mem_ofPred_eq]
    have hcoord (x : PParabolic.Space n) (i : Fin n) :
        |(PParabolic.Equation.LocalEnergy.Scaling.affineSpace y R x) i-y i| = |R*x i| := by
      simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpace,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        add_sub_cancel_left]
    have hscalar (a : ℝ) : |R*a| < R/2 ↔ |a| < (1/2:ℝ) := by
      have hh : R/2 = R*(1/2:ℝ) := by ring
      rw [abs_mul,abs_of_pos hR,hh]
      exact mul_lt_mul_iff_right₀ hR
    constructor
    · intro hx i
      have hxi : |R*x i| < R/2 := by rw [← hcoord]; exact hx i
      exact (hscalar (x i)).1 hxi
    · intro hx i
      have hxi : |R*x i| < R/2 := (hscalar (x i)).2 (hx i)
      rw [hcoord]
      exact hxi
  have hI : PParabolic.Equation.LocalEnergy.Scaling.affineTime s T ⁻¹' I = Ioo (0:ℝ) θ := by
    simpa [I,PParabolic.Equation.LocalEnergy.Scaling.affineTime,T,mul_zero] using
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo s hT 0 θ)
  have hscaledPre : ∀ᵐ z ∂((volume.restrict
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y R ⁻¹' D)).prod
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime s T ⁻¹' I))),
      (1/2:ℝ) ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u z := by
    simpa only [hD,hI] using hscaled
  have hscaledPhysical : ∀ᵐ z ∂((volume.restrict
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y R ⁻¹' D)).prod
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime s T ⁻¹' I))),
      M/2 ≤ u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s R T z) := by
    filter_upwards [hscaledPre] with z hz
    have hvalue : PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u z =
        M⁻¹*u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s R T z) := by
      simp [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime]
    rw [hvalue] at hz
    have hmul : M*(M⁻¹*u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s R T z)) =
        u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s R T z) := by
      rw [← mul_assoc,mul_inv_cancel₀ hM.ne',one_mul]
    have hhalf : M/2 = M*(1/2:ℝ) := by ring
    have hh := mul_le_mul_of_nonneg_left hz hM.le
    rw [← hhalf,hmul] at hh
    exact hh
  have hphysical :=
    (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff y s hR hT D I
      (fun z => M/2 ≤ u z)).1 hscaledPhysical
  simpa [D,I,T] using hphysical

/-- The intrinsic rescaling estimate for the supersolution data. -/
private theorem dr811_step1 {n : ℕ} (p : PParabolic.Exponent) (_hn : 1 ≤ n)
    (_hp2 : p.val < 2) (y : PParabolic.Space n) (s R M θ : ℝ)
    (hR : 0 < R) (hM : 0 < M) (_hθ : 0 < θ) (_hθ1 : θ ≤ 1)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hclosed : closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
      Icc s (s + M^(2-p.val)*R^p.val*θ) ⊆ U)
    (hnonneg : ∀ᵐ z ∂((volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
      (volume.restrict (Ioo s (s + M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z)
    (hslice : ∀ᵐ x ∂volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s))
    (hmem : MemLp (fun x => u (x,s)) 1
      (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h,
        eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
      (𝓝[>] 0) (𝓝 0)) :
    let T : ℝ := M^(2-p.val)*R^p.val
    let K0 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
    let K : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < R}
    let I0 : Set ℝ := Ioo 0 θ
    let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s R T
    IsOpen (F ⁻¹' U) ∧
    closure (K0 ×ˢ Icc (0:ℝ) θ) ⊆ F ⁻¹' U ∧
    (T * M^(p.val-2) * R^(-p.val) = 1) ∧
    PParabolic.IsWeakSupersolutionWith p (F ⁻¹' U)
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u)
      (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R T M G) ∧
    (∀ᵐ z ∂((volume.restrict K0).prod (volume.restrict I0)),
      0 ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u z) ∧
    (∀ᵐ x ∂volume.restrict K0,
      1 ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u (x,0)) ∧
    MemLp (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u (x,0)) 1
      (volume.restrict K0) ∧
    (∀ h : ℝ,
      eLpNorm
        (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u (x,h) -
          PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u (x,0))
        1 (volume.restrict K0) =
      ‖(M⁻¹:ℝ)‖ₑ * ENNReal.ofReal ((R^n)⁻¹) *
        eLpNorm (fun x => u (x,s+T*h)-u (x,s)) 1
          (volume.restrict K)) ∧
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h,
        eLpNorm
          (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u (x,a) -
            PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u (x,0))
          1 (volume.restrict K0))
      (𝓝[>] 0) (𝓝 0) ∧
    ((∀ᵐ z ∂((volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < (1/2:ℝ)}).prod
      (volume.restrict (Ioo (0:ℝ) θ))),
        (1/2:ℝ) ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u z) →
     ∀ᵐ z ∂((volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R/2}).prod
      (volume.restrict (Ioo s (s+T*θ)))), M/2 ≤ u z) := by
  have hstep := @dr811_step1_claim1 n p _hn _hp2 y s R M θ hR hM _hθ _hθ1 U hU u G hu hclosed hnonneg hslice hmem htrace
  rcases hstep with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩
  exact ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,dr811_inverse_receiver p y s R M θ hR hM u⟩

end Wiener.Resolutivity.Regularity
end

public section
noncomputable section
open Set MeasureTheory Filter
open Wiener.LocalEnergy
open Wiener.Resolutivity.Perron
open Wiener.LocalEnergy.Degenerate
open Wiener.LocalEnergy.Weak
open ContinuousLinearMap
open scoped Topology ENNReal ContDiff Convolution

namespace Wiener.Resolutivity.Regularity

private theorem dr811_spatial_smoothing_support_bound {n : ℕ} {f : PParabolic.Space n → ℝ}
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (x₀ : PParabolic.Space n) {R : ℝ}
    (hs : Function.support f ⊆ Metric.ball x₀ R) :
    Function.support (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f) ⊆
      Metric.ball x₀ (R + r.val) := by
  intro x hx
  obtain ⟨v,hv,z,hz,hsum⟩ := support_convolution_subset
    (L := lsmul ℝ ℝ) hx
  change PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r v ≠ 0 at hv
  rw [Metric.mem_ball]
  rw [← hsum]
  calc
    dist (v+z) x₀ ≤ dist (v+z) z + dist z x₀ := dist_triangle _ _ _
    _ = dist v 0 + dist z x₀ := by
      rw [show dist (v+z) z = dist v 0 by
        rw [dist_eq_norm, dist_eq_norm, show v+z-z=v by abel]
        simp]
    _ < R + r.val := by
      have hkernel : dist v 0 ≤ r.val := by
        simpa only [dist_eq_norm, sub_zero] using
          PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero r hv
      have hramp := Metric.mem_ball.mp (hs hz)
      calc
        _ < r.val + R := add_lt_add_of_le_of_lt hkernel hramp
        _ = R + r.val := by ring
    _ = R + r.val := rfl

private theorem dr811_spatial_smoothing_lipschitz {n : ℕ}
    {f : PParabolic.Space n → ℝ} {L : NNReal} (hf : LipschitzWith L f)
    (hc : HasCompactSupport f) (p : PParabolic.Exponent)
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    LipschitzWith L (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f) := by
  let κ := PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r
  have hmem : MemLp f p.q volume := hf.continuous.memLp_of_hasCompactSupport hc
  have hκc : Continuous κ := (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r).continuous
  have hκs : HasCompactSupport κ := PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r
  have hκ0 : ∀ z, 0 ≤ κ z := PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r
  have hκi : ∫ z, κ z = 1 := PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n r
  have hI (x : PParabolic.Space n) : Integrable (fun z => κ z*f (x-z)) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p hmem hκc hκs x
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let H : PParabolic.Space n → ℝ := fun z => f (z+x-y)-f z
  have hshift : Continuous (fun z : PParabolic.Space n => z+x-y) :=
    (continuous_id.add continuous_const).sub continuous_const
  have hHcont : Continuous H := (hf.continuous.comp hshift).sub hf.continuous
  have hHmeas : AEStronglyMeasurable H volume := hHcont.aestronglyMeasurable
  have hHbound (z : PParabolic.Space n) : dist (H z) 0 ≤ (L:ℝ)*dist x y := by
    have hz : dist (z+x-y) z = dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    calc
      dist (H z) 0 = dist (f (z+x-y)) (f z) := by simp [H, dist_eq_norm]
      _ ≤ (L:ℝ)*dist (z+x-y) z := hf.dist_le_mul (z+x-y) z
      _ = (L:ℝ)*dist x y := by rw [hz]
  have hIxy :
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x-PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f y =
        (κ ⋆[lsmul ℝ ℝ, volume] H) y := by
    change (∫ z, κ z*f (x-z))-(∫ z, κ z*f (y-z)) =
      ∫ z, κ z*H (y-z)
    rw [← integral_sub (hI x) (hI y)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [H]
    ring_nf
  have hsupport : Function.support κ ⊆ Metric.ball (0 : PParabolic.Space n) (2*r.val) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    exact (PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero r hz).trans_lt
      (by linarith [r.property])
  have hb := dist_convolution_le (g := H) (x₀ := y) (R := 2*r.val)
      (ε := (L:ℝ)*dist x y) (z₀ := 0)
      (mul_nonneg (NNReal.coe_nonneg L) (dist_nonneg)) hsupport hκ0 hκi hHmeas
      (fun z _hz => hHbound z)
  have hdist : dist (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x)
      (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f y) =
        dist (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x-
          PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f y) 0 := by
    rw [dist_eq_norm, dist_eq_norm]
    simp
  rw [← hIxy] at hb
  rw [hdist]
  exact hb

private theorem dr811_spatial_smoothing_eq_one_of_plateau {n : ℕ}
    (p : PParabolic.Exponent) {f : PParabolic.Space n → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {x₀ : PParabolic.Space n} {R : ℝ} (hone : ∀ y, dist y x₀ ≤ R → f y = 1)
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (x : PParabolic.Space n)
    (hx : dist x x₀ + r.val ≤ R) :
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x = 1 := by
  have hmem : MemLp f p.q volume := hf.memLp_of_hasCompactSupport hc
  have hκc : Continuous (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r) :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r).continuous
  have hκs : HasCompactSupport (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r
  have hi : Integrable (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r z*f (x-z)) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p hmem hκc hκs x
  have hcongr : (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r z*f (x-z)) =ᵐ[volume]
      (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r z) := by
    filter_upwards with z
    by_cases hk : PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r z = 0
    · simp [hk]
    · have hz := PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero r hk
      have hdist : dist (x-z) x₀ ≤ R := by
        calc
          dist (x-z) x₀ ≤ dist (x-z) x + dist x x₀ := dist_triangle _ _ _
          _ = dist z 0 + dist x x₀ := by
            rw [show dist (x-z) x = dist z 0 by
              rw [dist_eq_norm, dist_eq_norm, show x-z-x=-z by abel, norm_neg]
              simp]
          _ ≤ r.val + dist x x₀ := add_le_add (by
            simpa only [dist_eq_norm, sub_zero] using hz) le_rfl
          _ ≤ R := by linarith
      rw [hone (x-z) hdist]
      simp only [mul_one]
  change (∫ z, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r z*f (x-z)) = 1
  rw [integral_congr_ae hcongr, PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel]

private theorem dr811_time_smoothing_eq_one_of_plateau
    (f : ℝ → ℝ) (hf : Continuous f) (ε : {r : ℝ // 0 < r}) {a b : ℝ}
    (hone : ∀ s, s ∈ Set.Icc a b → f s = 1) (t : ℝ)
    (ht : a+ε.val ≤ t ∧ t ≤ b-ε.val) :
    PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f t = 1 := by
  have hk : HasCompactSupport (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) :=
    PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε
  have hc : HasCompactSupport (fun s => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s*f (t-s)) := by
    apply HasCompactSupport.of_support_subset_isCompact hk.isCompact
    intro s hs
    exact subset_tsupport _ (fun hz => hs (by simp [hz]))
  have hi : Integrable (fun s => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s*f (t-s)) :=
    ((PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).continuous.mul
      (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hc
  have hcongr : (fun s => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s*f (t-s)) =ᵐ[volume]
      (fun s => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s) := by
    filter_upwards with s
    by_cases hk0 : PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s = 0
    · simp [hk0]
    · have hs : s ∈ Function.support (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) := hk0
      have hs' : -ε.val < s ∧ s < ε.val := by
        exact Set.mem_Ioo.mp (by simpa only [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel] using hs)
      have ht' : t-s ∈ Set.Icc a b := by constructor <;> linarith
      rw [hone (t-s) ht']
      simp only [mul_one]
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing_eq_integral]
  calc
    (∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s • f (t-s)) =
        ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s*f (t-s) := by simp only [smul_eq_mul]
    _ = ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s := integral_congr_ae hcongr
    _ = 1 := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel ε

private theorem dr811_ball_coordinate_cube {n : ℕ} {r : ℝ} (hr : 0 < r) :
    Metric.ball (0 : PParabolic.Space n) r = {x | ∀ i, |x i| < r} := by
  ext x
  rw [Metric.mem_ball, dist_eq_norm, sub_zero, Pi.norm_def]
  let q : NNReal := Real.toNNReal r
  have hq : (q : ℝ) = r := Real.coe_toNNReal _ hr.le
  have hqpos : 0 < q := (NNReal.coe_pos.mp (by rw [hq]; exact hr))
  let s : NNReal := Finset.univ.sup (fun i : Fin n => ‖x i‖₊)
  have hc : (↑s : ℝ) < r ↔ s < q := by
    rw [← hq]
    exact NNReal.coe_lt_coe
  have hs0 : s < q ↔ ∀ i : Fin n, ‖x i‖₊ < q := by
    simpa [s] using
      (Finset.sup_lt_iff (s := Finset.univ) (f := fun i : Fin n => ‖x i‖₊) hqpos)
  have hs1 : (∀ i : Fin n, ‖x i‖₊ < q) ↔ ∀ i : Fin n, |x i| < r := by
    constructor
    · intro h i
      have hi' : (↑‖x i‖₊ : ℝ) < (↑q : ℝ) := NNReal.coe_lt_coe.mpr (h i)
      simpa only [coe_nnnorm, Real.norm_eq_abs, hq] using hi'
    · intro h i
      apply NNReal.coe_lt_coe.mp
      have hi' : (↑‖x i‖₊ : ℝ) < (↑q : ℝ) := by
        simpa only [coe_nnnorm, Real.norm_eq_abs, hq] using h i
      exact hi'
  change (↑s : ℝ) < r ↔ x ∈ {x | ∀ i, |x i| < r}
  rw [hc, hs0, hs1]
  rfl

private theorem dr811_spatial_smoothing_range {n : ℕ} (p : PParabolic.Exponent)
    {f : PParabolic.Space n → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius)
    (x : PParabolic.Space n) :
    0 ≤ PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x ∧
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x ≤ 1 := by
  have hmem : MemLp f p.q volume := hf.memLp_of_hasCompactSupport hc
  have hκc : Continuous (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r) :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r).continuous
  have hκs : HasCompactSupport (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r
  have hκi : Integrable (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r) :=
    hκc.integrable_of_hasCompactSupport hκs
  have hi : Integrable (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r z*f (x-z)) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p hmem hκc hκs x
  constructor
  · change 0 ≤ ∫ z, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r z*f (x-z)
    exact integral_nonneg fun z => mul_nonneg
      (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r z) (hf01 (x-z)).1
  · change (∫ z, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r z*f (x-z)) ≤ 1
    calc
      _ ≤ ∫ z, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r z := by
        apply integral_mono hi hκi
        intro z
        exact mul_le_of_le_one_right
          (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r z) (hf01 (x-z)).2
      _ = 1 := PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n r

/-- The nested spatial cutoffs and lower truncation at one level. The compactly
supported product has zero-trace slices on the intermediate cube, and its
gradient is induced by the raw gradient of the normalized supersolution. -/
private theorem dr811_spatial_cutoffs_independent_of_time {n : ℕ} (p : PParabolic.Exponent) :
    ∀ j : ℕ,
      let rj : ℝ := 1/2 + (1/2:ℝ)^(j+1)
      ∃ η ζ : PParabolic.Space n → ℝ,
        let rnext : ℝ := 1/2 + (1/2:ℝ)^(j+2)
        let rmid : ℝ := rnext + (rj-rnext)*3/4
      ∃ Lη Lζ : NNReal,
        LipschitzWith Lη η ∧ LipschitzWith Lζ ζ ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ {x | ∀ i, |x i| < rmid} ∧
        (∀ x, (∀ i, |x i| < rnext) → η x = 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
        tsupport ζ ⊆ {x | ∀ i, |x i| < rj} ∧
        (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport η ⊆ N ∧
          ∀ x ∈ N, ζ x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ + ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤
          (64*(n:ℝ))*(2:ℝ)^j) := by
  intro j
  let rj : ℝ := 1/2 + (1/2:ℝ)^(j+1)
  let rnext : ℝ := 1/2 + (1/2:ℝ)^(j+2)
  let Δ : ℝ := rj-rnext
  let Rηi : ℝ := rnext+Δ/8
  let Rηo : ℝ := rnext+Δ/2
  let Rζi : ℝ := rnext+5*Δ/8
  let Rζo : ℝ := rnext+7*Δ/8
  let Rmid : ℝ := rnext+3*Δ/4
  let Rnbr : ℝ := rnext+9*Δ/16
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < Rmid}
  have hΔ : Δ = (1/2:ℝ)^(j+2) := by
    dsimp [Δ,rj,rnext]
    rw [pow_succ]
    ring
  have hΔpos : 0 < Δ := by rw [hΔ]; positivity
  have hrnext : 0 < rnext := by dsimp [rnext]; positivity
  have hrj : 0 < rj := by dsimp [rj]; positivity
  have hRηi : 0 < Rηi := by dsimp [Rηi]; positivity
  have hRζi : 0 < Rζi := by dsimp [Rζi]; positivity
  let δx : PParabolic.Analysis.Internal.SpatialLpMollification.Radius := ⟨Δ/128, by positivity⟩
  let δtη : {r : ℝ // 0 < r} := ⟨min (Rηi^p.val/2) (1/2), by positivity⟩
  let δtζ : {r : ℝ // 0 < r} := ⟨min (Rζi^p.val/2) (1/2), by positivity⟩
  let ψ : PParabolic.Space n → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial (0:PParabolic.Space n) Rηi Rηo δx
  let χ : PParabolic.Space n → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial (0:PParabolic.Space n) Rζi Rζo δx
  let ηfull : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffPair p 0 0 Rηi Rηo 1 2 δx δtη
  let ζfull : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffPair p 0 0 Rζi Rζo 1 2 δx δtζ
  let η : PParabolic.Space n → ℝ := fun x => ηfull (x,0)
  let ζ : PParabolic.Space n → ℝ := fun x => ζfull (x,0)
  have hRηgap : Rηi < Rηo := by dsimp [Rηi,Rηo]; nlinarith [hΔpos]
  have hRζgap : Rζi < Rζo := by dsimp [Rζi,Rζo]; nlinarith [hΔpos]
  have hRηmid : Rηo+δx.val < Rmid := by
    dsimp [Rηo,Rmid,δx]
    nlinarith [hΔpos]
  have hRζouter : Rζo+δx.val < rj := by
    dsimp [Rζo,δx]
    nlinarith [hΔpos]
  have hRηnbr : Rηo+δx.val < Rnbr := by
    dsimp [Rηo,Rnbr,δx]
    nlinarith [hΔpos]
  have hRnbrζ : Rnbr+δx.val < Rζi := by
    dsimp [Rnbr,Rζi,δx]
    nlinarith [hΔpos]
  have hRmidOne : Rmid < 1 := by
    have hpow : (1/2:ℝ)^(j+1) ≤ 1/2 := by
      rw [pow_succ]
      calc
        (1/2:ℝ)^j*(1/2) ≤ 1*(1/2) :=
          mul_le_mul_of_nonneg_right
            (pow_le_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) ≤ 1))
            (by norm_num)
        _ = 1/2 := by ring
    have hpow2 : (1/2:ℝ)^(j+2) ≤ 1/4 := by
      rw [pow_succ]
      nlinarith [hpow]
    dsimp [Rmid,rnext,Δ,rj]
    nlinarith [hpow2]
  have hRmidpos : 0 < Rmid := by
    dsimp [Rmid]
    linarith [hrnext, hΔpos]
  have hpowScaled : Δ*(2:ℝ)^j = 1/4 := by
    rw [hΔ]
    have hhalf : (1/2:ℝ)^(j+2) = ((2:ℝ)^(j+2))⁻¹ := by
      rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, inv_pow]
    have hpow : (2:ℝ)^(j+2) = (2:ℝ)^j*4 := by
      rw [pow_add]
      norm_num
    rw [hhalf,hpow]
    field_simp
  have hDball : D = Metric.ball 0 Rmid := by
    dsimp [D]
    exact (dr811_ball_coordinate_cube (n := n) hRmidpos).symm
  have hDopen : IsOpen D := by
    rw [hDball]
    exact Metric.isOpen_ball
  have hDcompact : IsCompact (closure D) := by
    have hclosedball : IsCompact (Metric.closedBall (0:PParabolic.Space n) Rmid) :=
      isCompact_closedBall _ _
    apply hclosedball.of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    have hxball : x ∈ Metric.ball (0:PParabolic.Space n) Rmid := by
      rw [← hDball]
      exact hx
    exact Metric.ball_subset_closedBall hxball
  have hDbounded : Bornology.IsBounded D := hDcompact.isBounded.subset subset_closure
  have hDsub : D ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 1} := by
    intro x hx i
    have hxnorm : dist x 0 < Rmid := Metric.mem_ball.mp (by
      rw [← hDball]
      exact hx)
    have hcoord : |x i| ≤ dist x 0 := by
      rw [dist_eq_norm, sub_zero]
      calc
        |x i| = ‖x i‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖x‖ := norm_le_pi_norm x i
    linarith
  have hrampsη := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_ramp_facts p (0:PParabolic.Space n) 0 Rηi Rηo 1 2
    (by linarith [hRηi]) hRηgap (by norm_num)
  rcases hrampsη with ⟨_hrangeη,honeη,hzeroη,hLipη,_hgradη,hcompactη,
    _htRangeη,htoneη,_htzeroη,_htcompactη,htLipη,_htderivη⟩
  have hrampsζ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_ramp_facts p (0:PParabolic.Space n) 0 Rζi Rζo 1 2
    (by linarith [hRζi]) hRζgap (by norm_num)
  rcases hrampsζ with ⟨_hrangeζ,honeζ,hzeroζ,hLipζ,_hgradζ,hcompactζ,
    _htRangeζ,htoneζ,_htzeroζ,_htcompactζ,htLipζ,_htderivζ⟩
  have htimeRampOneη : ∀ s, s ∈ Icc (-Rηi^p.val) 1 →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p 0 Rηi Rηo 1 2 s = 1 := by
    intro s hs
    exact htoneη s (by simpa using hs.1) (by simpa using hs.2)
  have htimeRampOneζ : ∀ s, s ∈ Icc (-Rζi^p.val) 1 →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p 0 Rζi Rζo 1 2 s = 1 := by
    intro s hs
    exact htoneζ s (by simpa using hs.1) (by simpa using hs.2)
  have htime0η : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime p 0 Rηi Rηo 1 2 δtη 0 = 1 := by
    apply dr811_time_smoothing_eq_one_of_plateau
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p 0 Rηi Rηo 1 2) htLipη.continuous δtη
    · exact htimeRampOneη
    · constructor
      · have hδ : δtη.val ≤ Rηi^p.val := by
          have ht : δtη.val ≤ Rηi^p.val/2 := min_le_left _ _
          have hp : 0 ≤ Rηi^p.val := by positivity
          linarith
        change -Rηi^p.val + δtη.val ≤ 0
        linarith [hδ]
      · have ht : δtη.val ≤ (1/2:ℝ) := min_le_right _ _
        change 0 ≤ 1-δtη.val
        linarith
  have htime0ζ : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime p 0 Rζi Rζo 1 2 δtζ 0 = 1 := by
    apply dr811_time_smoothing_eq_one_of_plateau
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p 0 Rζi Rζo 1 2) htLipζ.continuous δtζ
    · exact htimeRampOneζ
    · constructor
      · have hδ : δtζ.val ≤ Rζi^p.val := by
          have ht : δtζ.val ≤ Rζi^p.val/2 := min_le_left _ _
          have hp : 0 ≤ Rζi^p.val := by positivity
          linarith
        change -Rζi^p.val + δtζ.val ≤ 0
        linarith [hδ]
      · have ht : δtζ.val ≤ (1/2:ℝ) := min_le_right _ _
        change 0 ≤ 1-δtζ.val
        linarith
  have hRampηSupport : Function.support (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp (0:PParabolic.Space n) Rηi Rηo) ⊆
      Metric.ball 0 Rηo := by
    intro x hx
    apply Metric.mem_ball.mpr
    by_contra hdist
    exact hx (hzeroη x (le_of_not_gt hdist))
  have hRampζSupport : Function.support (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp (0:PParabolic.Space n) Rζi Rζo) ⊆
      Metric.ball 0 Rζo := by
    intro x hx
    apply Metric.mem_ball.mpr
    by_contra hdist
    exact hx (hzeroζ x (le_of_not_gt hdist))
  have hψmem : MemLp (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp (0:PParabolic.Space n) Rηi Rηo) p.q volume :=
    hLipη.continuous.memLp_of_hasCompactSupport hcompactη
  have hχmem : MemLp (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp (0:PParabolic.Space n) Rζi Rζo) p.q volume :=
    hLipζ.continuous.memLp_of_hasCompactSupport hcompactζ
  have hψsmooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hψmem δx
  have hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ :=
    PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hχmem δx
  have hηeq : η = ψ := by
    funext x
    change PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffPair p 0 0 Rηi Rηo 1 2 δx δtη (x,0) = ψ x
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffPair, PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest]
    simp only [ψ, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial]
    rw [htime0η]
    simp
  have hζeq : ζ = χ := by
    funext x
    change PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffPair p 0 0 Rζi Rζo 1 2 δx δtζ (x,0) = χ x
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffPair, PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest]
    simp only [χ, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial]
    rw [htime0ζ]
    simp
  have hψlip := dr811_spatial_smoothing_lipschitz hLipη hcompactη p δx
  have hχlip := dr811_spatial_smoothing_lipschitz hLipζ hcompactζ p δx
  have hηspatialLip : LipschitzWith (Real.toNNReal (1/(Rηo-Rηi))) η := by
    rw [hηeq]
    exact hψlip
  have hζspatialLip : LipschitzWith (Real.toNNReal (1/(Rζo-Rζi))) ζ := by
    rw [hζeq]
    exact hχlip
  have hcoreη := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_smooth_cutoff_pair_core p (0:PParabolic.Space n) 0 Rηi Rηo 1 2
    (by linarith [hRηi]) hRηgap (by norm_num) δx δtη
  have hcoreζ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_smooth_cutoff_pair_core p (0:PParabolic.Space n) 0 Rζi Rζo 1 2
    (by linarith [hRζi]) hRζgap (by norm_num) δx δtζ
  rcases hcoreη with ⟨hfullηsmooth,_hfullηcompact,_hfullηlip,hfullηrange,hfullηgrad,_⟩
  rcases hcoreζ with ⟨hfullζsmooth,_hfullζcompact,_hfullζlip,hfullζrange,hfullζgrad,_⟩
  have hηspatialRange : ∀ x, 0 ≤ η x ∧ η x ≤ 1 := by
    intro x
    have h := hfullηrange (x,0)
    simpa [η,ηfull] using h
  have hζspatialRange : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1 := by
    intro x
    have h := hfullζrange (x,0)
    simpa [ζ,ζfull] using h
  have hηsmooth : ContDiff ℝ (⊤ : ℕ∞) η := hηeq ▸ hψsmooth
  have hζsmooth : ContDiff ℝ (⊤ : ℕ∞) ζ := hζeq ▸ hχsmooth
  have hηcompact : HasCompactSupport η := by
    have hts : tsupport η ⊆ Metric.closedBall (0:PParabolic.Space n) (Rηo+δx.val) := by
      have htsψ : tsupport ψ ⊆ Metric.closedBall (0:PParabolic.Space n) (Rηo+δx.val) := by
        apply closure_minimal _ Metric.isClosed_closedBall
        intro x hx
        exact Metric.ball_subset_closedBall
          (dr811_spatial_smoothing_support_bound δx (0:PParabolic.Space n) hRampηSupport hx)
      simpa only [hηeq] using htsψ
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0:PParabolic.Space n) (Rηo+δx.val))
    intro x hx
    exact hts (subset_tsupport _ hx)
  have hζcompact : HasCompactSupport ζ := by
    have hts : tsupport ζ ⊆ Metric.closedBall (0:PParabolic.Space n) (Rζo+δx.val) := by
      have htsχ : tsupport χ ⊆ Metric.closedBall (0:PParabolic.Space n) (Rζo+δx.val) := by
        apply closure_minimal _ Metric.isClosed_closedBall
        intro x hx
        exact Metric.ball_subset_closedBall
          (dr811_spatial_smoothing_support_bound δx (0:PParabolic.Space n) hRampζSupport hx)
      simpa only [hζeq] using htsχ
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0:PParabolic.Space n) (Rζo+δx.val))
    intro x hx
    exact hts (subset_tsupport _ hx)
  have hηrange : ∀ x, 0 ≤ η x ∧ η x ≤ 1 := by
    intro x
    have h := hfullηrange (x,0)
    simpa only [η,ηfull] using h
  have hζrange : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1 := by
    intro x
    have h := hfullζrange (x,0)
    simpa only [ζ,ζfull] using h
  have hηgrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ (n:ℝ)*16*(2:ℝ)^j := by
    intro x
    have hgrad := hfullηgrad (x,0)
    have hgradEq : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ηfull (x,0) = PParabolic.FunctionSpaces.smoothSpatialGradient ψ x := by
      change PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ψ
        (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing δtη
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p 0 Rηi Rηo 1 2))) (x,0) = _
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hψsmooth
        (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeSmoothing δtη htLipη.continuous.locallyIntegrable)]
      rw [show PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing δtη
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p 0 Rηi Rηo 1 2) 0 = 1 from htime0η]
      simp
    have hbound : ‖PParabolic.FunctionSpaces.smoothSpatialGradient ψ x‖ ≤
        (n:ℝ)*Real.toNNReal (1/(Rηo-Rηi)) := by
      have hh := hgrad
      rw [hgradEq] at hh
      exact hh
    have hcoef : (Real.toNNReal (1/(Rηo-Rηi)):ℝ) = 1/(Rηo-Rηi) :=
      Real.coe_toNNReal _ (by positivity)
    have hgap : Rηo-Rηi=3*Δ/8 := by dsimp [Rηo,Rηi]; ring
    have hscaled : 1/(Rηo-Rηi) ≤ 16*(2:ℝ)^j := by
      rw [hgap]
      apply (div_le_iff₀ (by positivity)).2
      have hmul : (16*(2:ℝ)^j)*(3*Δ/8) = 6*(Δ*(2:ℝ)^j) := by ring
      rw [hmul,hpowScaled]
      norm_num
    rw [hcoef] at hbound
    calc
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ (n:ℝ)*(1/(Rηo-Rηi)) := by
        rw [hηeq]
        exact hbound
      _ ≤ (n:ℝ)*(16*(2:ℝ)^j) := mul_le_mul_of_nonneg_left hscaled (by positivity)
      _ = (n:ℝ)*16*(2:ℝ)^j := by ring
  have hζgrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (n:ℝ)*16*(2:ℝ)^j := by
    intro x
    have hgrad := hfullζgrad (x,0)
    have hgradEq : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζfull (x,0) = PParabolic.FunctionSpaces.smoothSpatialGradient χ x := by
      change PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest χ
        (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing δtζ
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p 0 Rζi Rζo 1 2))) (x,0) = _
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hχsmooth
        (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeSmoothing δtζ htLipζ.continuous.locallyIntegrable)]
      rw [show PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing δtζ
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p 0 Rζi Rζo 1 2) 0 = 1 from htime0ζ]
      simp
    have hbound : ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖ ≤
        (n:ℝ)*Real.toNNReal (1/(Rζo-Rζi)) := by
      have hh := hgrad
      rw [hgradEq] at hh
      exact hh
    have hcoef : (Real.toNNReal (1/(Rζo-Rζi)):ℝ) = 1/(Rζo-Rζi) :=
      Real.coe_toNNReal _ (by positivity)
    have hgap : Rζo-Rζi=Δ/4 := by dsimp [Rζo,Rζi]; ring
    have hscaled : 1/(Rζo-Rζi) ≤ 16*(2:ℝ)^j := by
      rw [hgap]
      apply (div_le_iff₀ (by positivity)).2
      have hmul : (16*(2:ℝ)^j)*(Δ/4) = 4*(Δ*(2:ℝ)^j) := by ring
      rw [hmul,hpowScaled]
      norm_num
    rw [hcoef] at hbound
    calc
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (n:ℝ)*(1/(Rζo-Rζi)) := by
        rw [hζeq]
        exact hbound
      _ ≤ (n:ℝ)*(16*(2:ℝ)^j) := mul_le_mul_of_nonneg_left hscaled (by positivity)
      _ = (n:ℝ)*16*(2:ℝ)^j := by ring
  have hηsupport : tsupport η ⊆ {x | ∀ i, |x i| < Rmid} := by
    intro x hx i
    have hdist : dist x 0 ≤ Rηo+δx.val := by
      have hts := hηcompact.isCompact
      have hball : x ∈ Metric.closedBall (0:PParabolic.Space n) (Rηo+δx.val) := by
        have htsψ : tsupport ψ ⊆ Metric.closedBall (0:PParabolic.Space n) (Rηo+δx.val) := by
          apply closure_minimal _ Metric.isClosed_closedBall
          intro y hy
          have hyψ : y ∈ Function.support ψ := by
            simpa only [hηeq] using hy
          exact Metric.ball_subset_closedBall
            (dr811_spatial_smoothing_support_bound δx (0:PParabolic.Space n) hRampηSupport hyψ)
        exact htsψ (by simpa only [hηeq] using hx)
      exact Metric.mem_closedBall.mp hball
    have hcoord : |x i| ≤ dist x 0 := by
      rw [dist_eq_norm, sub_zero]
      calc
        |x i| = ‖x i‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖x‖ := norm_le_pi_norm x i
    linarith [hRηmid]
  have hζsupport : tsupport ζ ⊆ {x | ∀ i, |x i| < rj} := by
    intro x hx i
    have htsχ : tsupport χ ⊆ Metric.closedBall (0:PParabolic.Space n) (Rζo+δx.val) := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro y hy
      have hyχ : y ∈ Function.support χ := by
        simpa only [hζeq] using hy
      exact Metric.ball_subset_closedBall
        (dr811_spatial_smoothing_support_bound δx (0:PParabolic.Space n) hRampζSupport hyχ)
    have hball : x ∈ Metric.closedBall (0:PParabolic.Space n) (Rζo+δx.val) := by
      exact htsχ (by simpa only [hζeq] using hx)
    have hdist : dist x 0 ≤ Rζo+δx.val := Metric.mem_closedBall.mp hball
    have hcoord : |x i| ≤ dist x 0 := by
      rw [dist_eq_norm, sub_zero]
      calc
        |x i| = ‖x i‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖x‖ := norm_le_pi_norm x i
    linarith [hRζouter]
  have hηplateau : ∀ x, (∀ i, |x i| < rnext) → η x = 1 := by
    intro x hx
    have hxK : x ∈ {x : PParabolic.Space n | ∀ i, |x i| < rnext} := hx
    have hxball : x ∈ Metric.ball (0:PParabolic.Space n) rnext := by
      rw [dr811_ball_coordinate_cube (n := n) hrnext]
      exact hxK
    have hball : dist x 0 < rnext := Metric.mem_ball.mp hxball
    have hdist : dist x 0 + δx.val ≤ Rηi := by
      dsimp [Rηi,δx]
      linarith
    rw [hηeq]
    apply dr811_spatial_smoothing_eq_one_of_plateau p hLipη.continuous hcompactη
      honeη δx x
    dsimp [Rηi,δx]
    linarith
  have hneighborhood : ∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport η ⊆ N ∧
      ∀ x ∈ N, ζ x = 1 := by
    let N : Set (PParabolic.Space n) := Metric.ball 0 Rnbr
    refine ⟨N,Metric.isOpen_ball,?_,?_⟩
    · intro x hx
      have hηclosed := hηcompact.isCompact
      have hts : tsupport η ⊆ Metric.closedBall (0:PParabolic.Space n) (Rηo+δx.val) := by
        apply closure_minimal _ Metric.isClosed_closedBall
        intro y hy
        have hyψ : y ∈ Function.support ψ := by
          simpa only [hηeq] using hy
        exact Metric.ball_subset_closedBall
          (dr811_spatial_smoothing_support_bound δx (0:PParabolic.Space n) hRampηSupport hyψ)
      have hd := Metric.mem_closedBall.mp (hts hx)
      exact Metric.mem_ball.mpr (hd.trans_lt hRηnbr)
    · intro x hx
      have hdist : dist x 0 < Rnbr := Metric.mem_ball.mp hx
      have hdist' : dist x 0 + δx.val ≤ Rζi := by
        dsimp [Rζi,Rnbr,δx]
        have hdist'' : dist x 0 < rnext + 9*Δ/16 := by
          simpa only [Rnbr] using hdist
        linarith [hdist'', hΔpos]
      rw [hζeq]
      exact dr811_spatial_smoothing_eq_one_of_plateau p hLipζ.continuous hcompactζ
        honeζ δx x hdist'
  have hgradSum : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖+
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j := by
    intro x
    have ha := hηgrad x
    have hb := hζgrad x
    nlinarith [ha,hb]
  refine ⟨η,ζ,Real.toNNReal (1/(Rηo-Rηi)),Real.toNNReal (1/(Rζo-Rζi)),
    hηspatialLip,hζspatialLip,hηspatialRange,hζspatialRange,
    hηsmooth,hηcompact,?_,?_,hζsmooth,hζcompact,?_,hneighborhood,hgradSum⟩
  · have heq : Rmid = rnext + (rj-rnext)*3/4 := by dsimp [Rmid,Δ]; ring
    simpa only [heq,rj,rnext] using hηsupport
  · simpa only [rnext] using hηplateau
  · simpa only [rj] using hζsupport

private theorem dr811_fixed_cutoff_energy {n : ℕ} (p : PParabolic.Exponent)
    (θ : ℝ) (hθ : 0 < θ)
    (U : Set (PParabolic.Space n × ℝ))
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hV : PParabolic.IsWeakSupersolutionWith p U V G)
    (hclosed : closure ({x : PParabolic.Space n | ∀ i, |x i| < 1} ×ˢ Icc (0:ℝ) θ) ⊆ U)
    (j : ℕ) (η : PParabolic.Space n → ℝ)
    (hηsmooth : ContDiff ℝ (⊤ : ℕ∞) η) (hηcompact : HasCompactSupport η)
    (hηsupport : tsupport η ⊆ {x | ∀ i, |x i| <
      (1/2+(1/2:ℝ)^(j+2)) +
      ((1/2+(1/2:ℝ)^(j+1))-(1/2+(1/2:ℝ)^(j+2)))*3/4}) :
      let rj : ℝ := 1/2 + (1/2:ℝ)^(j+1)
      let rnext : ℝ := 1/2 + (1/2:ℝ)^(j+2)
      let rmid : ℝ := rnext + (rj-rnext)*3/4
      let kj : ℝ := rj
      let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V z) 0
      let Fj : PParabolic.Space n × ℝ → ℝ := fun z => wj z * η z.1
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U wj
        (fun z => if V z < kj then -G z else 0) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p {x | ∀ i, |x i| < rmid} 0 θ Fj
        (fun z => η z.1 • (if V z < kj then -G z else 0) +
          wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 θ),
        ∃ f : PParabolic.FunctionSpaces.W10pFunction {x | ∀ i, |x i| < rmid} p.q,
          (fun x => Fj (x,t)) =ᵐ[volume.restrict {x | ∀ i, |x i| < rmid}]
            f.toW1pFunction.toFun ∧
          (fun x => η x • (if V (x,t) < kj then -G (x,t) else 0) +
            wj (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient η x) =ᵐ[volume.restrict
              {x | ∀ i, |x i| < rmid}]
            (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x))) := by
  let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
  let rnext : ℝ := 1/2+(1/2:ℝ)^(j+2)
  let Δ : ℝ := rj-rnext
  let Rmid : ℝ := rnext+3*Δ/4
  let kj : ℝ := rj
  let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V z) 0
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < Rmid}
  let Fj : PParabolic.Space n × ℝ → ℝ := fun z => wj z*η z.1
  have hΔ : Δ = (1/2:ℝ)^(j+2) := by
    dsimp [Δ,rj,rnext]
    rw [pow_succ]
    ring
  have hΔpos : 0 < Δ := by rw [hΔ]; positivity
  have hrnext : 0 < rnext := by dsimp [rnext]; positivity
  have hRmidOne : Rmid < 1 := by
    have hpow : (1/2:ℝ)^(j+1) ≤ 1/2 := by
      rw [pow_succ]
      calc
        (1/2:ℝ)^j*(1/2) ≤ 1*(1/2) :=
          mul_le_mul_of_nonneg_right
            (pow_le_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) ≤ 1))
            (by norm_num)
        _ = 1/2 := by ring
    have hpow2 : (1/2:ℝ)^(j+2) ≤ 1/4 := by
      rw [pow_succ]
      nlinarith [hpow]
    dsimp [Rmid,rnext,Δ,rj]
    nlinarith [hpow2]
  have hRmidpos : 0 < Rmid := by
    dsimp [Rmid]
    linarith [hrnext, hΔpos]
  have hDball : D = Metric.ball 0 Rmid := by
    dsimp [D]
    exact (dr811_ball_coordinate_cube (n := n) hRmidpos).symm
  have hDopen : IsOpen D := by
    rw [hDball]
    exact Metric.isOpen_ball
  have hDcompact : IsCompact (closure D) := by
    have hclosedball : IsCompact (Metric.closedBall (0:PParabolic.Space n) Rmid) :=
      isCompact_closedBall _ _
    apply hclosedball.of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    have hxball : x ∈ Metric.ball (0:PParabolic.Space n) Rmid := by
      rw [← hDball]
      exact hx
    exact Metric.ball_subset_closedBall hxball
  have hDbounded : Bornology.IsBounded D := hDcompact.isBounded.subset subset_closure
  have hDsub : D ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 1} := by
    intro x hx i
    have hxnorm : dist x 0 < Rmid := Metric.mem_ball.mp (by
      rw [← hDball]
      exact hx)
    have hcoord : |x i| ≤ dist x 0 := by
      rw [dist_eq_norm, sub_zero]
      calc
        |x i| = ‖x i‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖x‖ := norm_le_pi_norm x i
    linarith
  have hDclosed : closure D ×ˢ Icc (0:ℝ) θ ⊆ U := by
    have hprod : closure D ×ˢ Icc (0:ℝ) θ ⊆
        closure ({x : PParabolic.Space n | ∀ i, |x i| < 1} ×ˢ Icc (0:ℝ) θ) := by
      intro z hz
      rcases Set.mem_prod.mp hz with ⟨hx,ht⟩
      rw [Metric.mem_closure_iff] at hx ⊢
      intro ε hε
      obtain ⟨x',hx'D,hdx⟩ := hx ε hε
      refine ⟨(x',z.2),⟨hDsub hx'D,ht⟩,?_⟩
      calc
        dist z (x',z.2) ≤ dist z.1 x' := by
          rw [dist_eq_norm, dist_eq_norm]
          change ‖(z.1-x',z.2-z.2)‖ ≤ ‖z.1-x'‖
          simp
        _ < ε := hdx
    exact hprod.trans hclosed
  have heq : Rmid = rnext+(rj-rnext)*3/4 := by dsimp [Rmid,Δ]; ring
  have hηsupportD : tsupport η ⊆ D := by
    simpa only [D,heq,rj,rnext] using hηsupport
  let δtt : {r : ℝ // 0 < r} := ⟨1/4, by norm_num⟩
  let τ : ℝ → ℝ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime p 0 1 2 (θ+1) (θ+2) δtt
  let χst : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η τ
  have hrampsTime := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_ramp_facts p (0:PParabolic.Space n) 0 1 2
    (θ+1) (θ+2) (by norm_num) (by norm_num) (by linarith)
  rcases hrampsTime with ⟨_,_,_,_,_,_,_,htoneTime,_,hcompactTime,hlipTime,_⟩
  have hrampTimeOne : ∀ s, s ∈ Icc (-1:ℝ) (θ+1) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p 0 1 2 (θ+1) (θ+2) s = 1 := by
    intro s hs
    have hleft : 0-(1:ℝ)^p.val ≤ s := by simpa using hs.1
    have hright : s ≤ 0+(θ+1) := by simpa using hs.2
    exact htoneTime s hleft hright
  have hτone : ∀ t ∈ Icc (0:ℝ) θ, τ t = 1 := by
    intro t ht
    dsimp [τ]
    apply dr811_time_smoothing_eq_one_of_plateau
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p 0 1 2 (θ+1) (θ+2))
      hlipTime.continuous δtt (a := -1) (b := θ+1) hrampTimeOne t
    constructor
    · norm_num [δtt]
      linarith [ht.1]
    · norm_num [δtt]
      linarith [ht.2]
  have hτsmooth : ContDiff ℝ (⊤:ℕ∞) τ :=
    PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeSmoothing δtt hlipTime.continuous.locallyIntegrable
  have hτcompact : HasCompactSupport τ :=
    (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel δtt).convolution
      (L := lsmul ℝ ℝ) hcompactTime
  have hχsmooth : ContDiff ℝ (⊤:ℕ∞) χst :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hηsmooth hτsmooth
  have hχcompact : HasCompactSupport χst :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hηcompact hτcompact
  have hχslice (t : ℝ) (ht : t ∈ Ioo 0 θ) :
      (fun x => χst (x,t)) = η := by
    funext x
    change η x*τ t = η x
    rw [hτone t ⟨ht.1.le,ht.2.le⟩]
    ring
  have hχsupport : ∀ t ∈ Ioo 0 θ,
      tsupport (fun x => χst (x,t)) ⊆ D := by
    intro t ht
    rw [hχslice t ht]
    exact hηsupportD
  have hWraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U wj
      (fun z => if V z < kj then -G z else 0) := hV.1.lower_positivePart kj
  have hWenergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D 0 θ Fj
      (fun z => η z.1 • (if V z < kj then -G z else 0) +
        wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) := by
    have henergyRaw := hWraw.2.2 D hDopen hDcompact 0 θ hθ hDclosed
    have hmult := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.mul_compact_C1 (hu := henergyRaw) hDopen hDbounded
      (hχsmooth.of_le (by norm_num)) hχcompact hχsupport)
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ = volume.restrict (D ×ˢ Ioo 0 θ) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hmeas : MeasurableSet (D ×ˢ Ioo (0:ℝ) θ) :=
      hDopen.measurableSet.prod measurableSet_Ioo
    have hvalue : (fun z => χst z*wj z) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ] Fj := by
      rw [hmeasure]
      filter_upwards [ae_restrict_mem hmeas] with z hz
      have hs := congrFun (hχslice z.2 ⟨hz.2.1,hz.2.2⟩) z.1
      simp only [Fj]
      rw [hs]
      ring
    have hgradient :
        (fun z => χst z • (if V z < kj then -G z else 0) +
          wj z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χst z) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ]
        (fun z => η z.1 • (if V z < kj then -G z else 0) +
          wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) := by
      rw [hmeasure]
      filter_upwards [ae_restrict_mem hmeas] with z hz
      have ht : z.2 ∈ Ioo 0 θ := hz.2
      have hs := congrFun (hχslice z.2 ht) z.1
      have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χst z =
          τ z.2 • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1 := by
        change PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η τ) z = _
        exact PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hηsmooth hτsmooth z
      rw [hs, hg, hτone z.2 ⟨ht.1.le,ht.2.le⟩]
      simp
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hmult) hvalue hgradient)
  have hzeroTrace : ∀ᵐ t ∂volume.restrict (Ioo 0 θ),
      ∃ f : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => Fj (x,t)) =ᵐ[volume.restrict D] f.toW1pFunction.toFun ∧
        (fun x => η x • (if V (x,t) < kj then -G (x,t) else 0) +
          wj (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient η x) =ᵐ[volume.restrict D]
          (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x)) := by
    obtain ⟨z,hz,hprofile⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hWenergy) hDopen hDbounded)
    filter_upwards [hprofile] with t ht
    obtain ⟨w,hwv,hwg⟩ :=
      (PParabolic.FunctionSpaces.Internal.isSobolevPair_iff_exists_w1p p (z t).val).mp (z t).property
    have hFval : (fun x => Fj (x,t)) =ᵐ[volume.restrict D] w.toFun :=
      ht.1.symm.trans hwv
    have hHgrad : (fun x => η x • (if V (x,t) < kj then -G (x,t) else 0) +
        wj (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient η x) =ᵐ[volume.restrict D]
        (fun x => PParabolic.HilbertVec.ofVec (w.grad x)) := ht.2.symm.trans hwg
    have hzeroAE : ∀ᵐ x ∂volume.restrict D,
        x ∉ tsupport η → w.toFun x = 0 := by
      filter_upwards [hFval] with x hx hxN
      rw [← hx]
      have hηzero : η x = 0 := image_eq_zero_of_notMem_tsupport hxN
      simp [Fj,hηzero]
    have hηtsupportCompact : IsCompact (tsupport η) := by
      exact hηcompact.isCompact
    obtain ⟨f,hf⟩ := PParabolic.FunctionSpaces.Internal.CompactSobolev.exists_w10p_of_compact_ae_support
      p hDopen hηtsupportCompact hηsupportD w hzeroAE
    have hfvalue : (fun x => f.toW1pFunction.toFun x) =ᵐ[volume.restrict D]
        w.toFun := by
      filter_upwards with x
      rw [hf]
    have hfgrad : (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x)) =ᵐ[
        volume.restrict D] (fun x => PParabolic.HilbertVec.ofVec (w.grad x)) := by
      filter_upwards with x
      rw [hf]
    exact ⟨f,hFval.trans hfvalue.symm,hHgrad.trans hfgrad.symm⟩
  have hDsource : D = {x : PParabolic.Space n | ∀ i, |x i| < rnext+(rj-rnext)*3/4} := by
    ext x
    simp only [D, Set.mem_ofPred_eq]
    rw [heq]
  rw [hDsource] at hWenergy hzeroTrace
  exact ⟨by simpa only [wj,kj,rj] using hWraw,
    by simpa only [Fj,wj,kj,rj,rnext] using hWenergy,
    by simpa only [Fj,wj,kj,rj,rnext] using hzeroTrace⟩

private theorem dr811_step2_cutoffs_of_normalized_data {n : ℕ} (p : PParabolic.Exponent) (_hn : 1 ≤ n)
    (θ : ℝ) (hθ : 0 < θ) (_hθ1 : θ ≤ 1)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hV : PParabolic.IsWeakSupersolutionWith p U V G)
    (hclosed : closure ({x : PParabolic.Space n | ∀ i, |x i| < 1} ×ˢ Icc (0:ℝ) θ) ⊆ U) :
    ∀ j : ℕ,
      let rj : ℝ := 1/2 + (1/2:ℝ)^(j+1)
      let kj : ℝ := 1/2 + (1/2:ℝ)^(j+1)
      let Qj : Set (PParabolic.Space n × ℝ) :=
        {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo 0 θ}
      let _Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V z < kj}
      let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V z) 0
      ∃ η ζ : PParabolic.Space n → ℝ,
        let Fj : PParabolic.Space n × ℝ → ℝ := fun z => wj z * η z.1
        let rnext : ℝ := 1/2 + (1/2:ℝ)^(j+2)
        let rmid : ℝ := rnext + (rj-rnext)*3/4
      ∃ Lη Lζ : NNReal,
        LipschitzWith Lη η ∧ LipschitzWith Lζ ζ ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ {x | ∀ i, |x i| < rmid} ∧
        (∀ x, (∀ i, |x i| < rnext) → η x = 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
        tsupport ζ ⊆ {x | ∀ i, |x i| < rj} ∧
        (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport η ⊆ N ∧
          ∀ x ∈ N, ζ x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ + ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤
          (64*(n:ℝ))*(2:ℝ)^j) ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U wj
          (fun z => if V z < kj then -G z else 0) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p {x | ∀ i, |x i| < rmid} 0 θ Fj
          (fun z => η z.1 • (if V z < kj then -G z else 0) +
            wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 θ),
          ∃ f : PParabolic.FunctionSpaces.W10pFunction {x | ∀ i, |x i| < rmid} p.q,
            (fun x => Fj (x,t)) =ᵐ[volume.restrict {x | ∀ i, |x i| < rmid}]
              f.toW1pFunction.toFun ∧
            (fun x => η x • (if V (x,t) < kj then -G (x,t) else 0) +
              wj (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient η x) =ᵐ[volume.restrict
                {x | ∀ i, |x i| < rmid}]
              (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x))) := by
  intro j
  let rj : ℝ := 1/2 + (1/2:ℝ)^(j+1)
  let rnext : ℝ := 1/2 + (1/2:ℝ)^(j+2)
  let Δ : ℝ := rj-rnext
  let Rηi : ℝ := rnext+Δ/8
  let Rηo : ℝ := rnext+Δ/2
  let Rζi : ℝ := rnext+5*Δ/8
  let Rζo : ℝ := rnext+7*Δ/8
  let Rmid : ℝ := rnext+3*Δ/4
  let Rnbr : ℝ := rnext+9*Δ/16
  let kj : ℝ := 1/2+(1/2:ℝ)^(j+1)
  let Qj : Set (PParabolic.Space n × ℝ) := {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo 0 θ}
  let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V z) 0
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < Rmid}
  have hΔ : Δ = (1/2:ℝ)^(j+2) := by
    dsimp [Δ,rj,rnext]
    rw [pow_succ]
    ring
  have hΔpos : 0 < Δ := by rw [hΔ]; positivity
  have hrnext : 0 < rnext := by dsimp [rnext]; positivity
  have hrj : 0 < rj := by dsimp [rj]; positivity
  have hRηi : 0 < Rηi := by dsimp [Rηi]; positivity
  have hRζi : 0 < Rζi := by dsimp [Rζi]; positivity
  let δx : PParabolic.Analysis.Internal.SpatialLpMollification.Radius := ⟨Δ/128, by positivity⟩
  let δtη : {r : ℝ // 0 < r} := ⟨min (Rηi^p.val/2) (1/2), by positivity⟩
  let δtζ : {r : ℝ // 0 < r} := ⟨min (Rζi^p.val/2) (1/2), by positivity⟩
  let ψ : PParabolic.Space n → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial (0:PParabolic.Space n) Rηi Rηo δx
  let χ : PParabolic.Space n → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial (0:PParabolic.Space n) Rζi Rζo δx
  let ηfull : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffPair p 0 0 Rηi Rηo 1 2 δx δtη
  let ζfull : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffPair p 0 0 Rζi Rζo 1 2 δx δtζ
  let η : PParabolic.Space n → ℝ := fun x => ηfull (x,0)
  let ζ : PParabolic.Space n → ℝ := fun x => ζfull (x,0)
  let Fj : PParabolic.Space n × ℝ → ℝ := fun z => wj z * η z.1
  have hRηgap : Rηi < Rηo := by dsimp [Rηi,Rηo]; nlinarith [hΔpos]
  have hRζgap : Rζi < Rζo := by dsimp [Rζi,Rζo]; nlinarith [hΔpos]
  have hRηmid : Rηo+δx.val < Rmid := by
    dsimp [Rηo,Rmid,δx]
    nlinarith [hΔpos]
  have hRζouter : Rζo+δx.val < rj := by
    dsimp [Rζo,δx]
    nlinarith [hΔpos]
  have hRηnbr : Rηo+δx.val < Rnbr := by
    dsimp [Rηo,Rnbr,δx]
    nlinarith [hΔpos]
  have hRnbrζ : Rnbr+δx.val < Rζi := by
    dsimp [Rnbr,Rζi,δx]
    nlinarith [hΔpos]
  have hRmidOne : Rmid < 1 := by
    have hpow : (1/2:ℝ)^(j+1) ≤ 1/2 := by
      rw [pow_succ]
      calc
        (1/2:ℝ)^j*(1/2) ≤ 1*(1/2) :=
          mul_le_mul_of_nonneg_right
            (pow_le_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) ≤ 1))
            (by norm_num)
        _ = 1/2 := by ring
    have hpow2 : (1/2:ℝ)^(j+2) ≤ 1/4 := by
      rw [pow_succ]
      nlinarith [hpow]
    dsimp [Rmid,rnext,Δ,rj]
    nlinarith [hpow2]
  have hRmidpos : 0 < Rmid := by
    dsimp [Rmid]
    linarith [hrnext, hΔpos]
  have hpowScaled : Δ*(2:ℝ)^j = 1/4 := by
    rw [hΔ]
    have hhalf : (1/2:ℝ)^(j+2) = ((2:ℝ)^(j+2))⁻¹ := by
      rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, inv_pow]
    have hpow : (2:ℝ)^(j+2) = (2:ℝ)^j*4 := by
      rw [pow_add]
      norm_num
    rw [hhalf,hpow]
    field_simp
  have hDball : D = Metric.ball 0 Rmid := by
    dsimp [D]
    exact (dr811_ball_coordinate_cube (n := n) hRmidpos).symm
  have hDopen : IsOpen D := by
    rw [hDball]
    exact Metric.isOpen_ball
  have hDcompact : IsCompact (closure D) := by
    have hclosedball : IsCompact (Metric.closedBall (0:PParabolic.Space n) Rmid) :=
      isCompact_closedBall _ _
    apply hclosedball.of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    have hxball : x ∈ Metric.ball (0:PParabolic.Space n) Rmid := by
      rw [← hDball]
      exact hx
    exact Metric.ball_subset_closedBall hxball
  have hDbounded : Bornology.IsBounded D := hDcompact.isBounded.subset subset_closure
  have hDsub : D ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 1} := by
    intro x hx i
    have hxnorm : dist x 0 < Rmid := Metric.mem_ball.mp (by
      rw [← hDball]
      exact hx)
    have hcoord : |x i| ≤ dist x 0 := by
      rw [dist_eq_norm, sub_zero]
      calc
        |x i| = ‖x i‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖x‖ := norm_le_pi_norm x i
    linarith
  have hDclosed : closure D ×ˢ Icc (0:ℝ) θ ⊆ U := by
    have hprod : closure D ×ˢ Icc (0:ℝ) θ ⊆
        closure ({x : PParabolic.Space n | ∀ i, |x i| < 1} ×ˢ Icc (0:ℝ) θ) := by
      intro z hz
      rcases Set.mem_prod.mp hz with ⟨hx,ht⟩
      rw [Metric.mem_closure_iff] at hx ⊢
      intro ε hε
      obtain ⟨x',hx'D,hdx⟩ := hx ε hε
      refine ⟨(x',z.2),⟨hDsub hx'D,ht⟩,?_⟩
      calc
        dist z (x',z.2) ≤ dist z.1 x' := by
          rw [dist_eq_norm, dist_eq_norm]
          change ‖(z.1-x',z.2-z.2)‖ ≤ ‖z.1-x'‖
          simp
        _ < ε := hdx
    exact hprod.trans hclosed
  have hrampsη := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_ramp_facts p (0:PParabolic.Space n) 0 Rηi Rηo 1 2
    (by linarith [hRηi]) hRηgap (by norm_num)
  rcases hrampsη with ⟨_hrangeη,honeη,hzeroη,hLipη,_hgradη,hcompactη,
    _htRangeη,htoneη,_htzeroη,_htcompactη,htLipη,_htderivη⟩
  have hrampsζ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_ramp_facts p (0:PParabolic.Space n) 0 Rζi Rζo 1 2
    (by linarith [hRζi]) hRζgap (by norm_num)
  rcases hrampsζ with ⟨_hrangeζ,honeζ,hzeroζ,hLipζ,_hgradζ,hcompactζ,
    _htRangeζ,htoneζ,_htzeroζ,_htcompactζ,htLipζ,_htderivζ⟩
  have htimeRampOneη : ∀ s, s ∈ Icc (-Rηi^p.val) 1 →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p 0 Rηi Rηo 1 2 s = 1 := by
    intro s hs
    exact htoneη s (by simpa using hs.1) (by simpa using hs.2)
  have htimeRampOneζ : ∀ s, s ∈ Icc (-Rζi^p.val) 1 →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p 0 Rζi Rζo 1 2 s = 1 := by
    intro s hs
    exact htoneζ s (by simpa using hs.1) (by simpa using hs.2)
  have htime0η : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime p 0 Rηi Rηo 1 2 δtη 0 = 1 := by
    apply dr811_time_smoothing_eq_one_of_plateau
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p 0 Rηi Rηo 1 2) htLipη.continuous δtη
    · exact htimeRampOneη
    · constructor
      · have hδ : δtη.val ≤ Rηi^p.val := by
          have ht : δtη.val ≤ Rηi^p.val/2 := min_le_left _ _
          have hp : 0 ≤ Rηi^p.val := by positivity
          linarith
        change -Rηi^p.val + δtη.val ≤ 0
        linarith [hδ]
      · have ht : δtη.val ≤ (1/2:ℝ) := min_le_right _ _
        change 0 ≤ 1-δtη.val
        linarith
  have htime0ζ : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime p 0 Rζi Rζo 1 2 δtζ 0 = 1 := by
    apply dr811_time_smoothing_eq_one_of_plateau
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p 0 Rζi Rζo 1 2) htLipζ.continuous δtζ
    · exact htimeRampOneζ
    · constructor
      · have hδ : δtζ.val ≤ Rζi^p.val := by
          have ht : δtζ.val ≤ Rζi^p.val/2 := min_le_left _ _
          have hp : 0 ≤ Rζi^p.val := by positivity
          linarith
        change -Rζi^p.val + δtζ.val ≤ 0
        linarith [hδ]
      · have ht : δtζ.val ≤ (1/2:ℝ) := min_le_right _ _
        change 0 ≤ 1-δtζ.val
        linarith
  have hRampηSupport : Function.support (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp (0:PParabolic.Space n) Rηi Rηo) ⊆
      Metric.ball 0 Rηo := by
    intro x hx
    apply Metric.mem_ball.mpr
    by_contra hdist
    exact hx (hzeroη x (le_of_not_gt hdist))
  have hRampζSupport : Function.support (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp (0:PParabolic.Space n) Rζi Rζo) ⊆
      Metric.ball 0 Rζo := by
    intro x hx
    apply Metric.mem_ball.mpr
    by_contra hdist
    exact hx (hzeroζ x (le_of_not_gt hdist))
  have hψmem : MemLp (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp (0:PParabolic.Space n) Rηi Rηo) p.q volume :=
    hLipη.continuous.memLp_of_hasCompactSupport hcompactη
  have hχmem : MemLp (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp (0:PParabolic.Space n) Rζi Rζo) p.q volume :=
    hLipζ.continuous.memLp_of_hasCompactSupport hcompactζ
  have hψsmooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hψmem δx
  have hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ :=
    PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hχmem δx
  have hηeq : η = ψ := by
    funext x
    change PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffPair p 0 0 Rηi Rηo 1 2 δx δtη (x,0) = ψ x
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffPair, PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest]
    simp only [ψ, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial]
    rw [htime0η]
    simp
  have hζeq : ζ = χ := by
    funext x
    change PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffPair p 0 0 Rζi Rζo 1 2 δx δtζ (x,0) = χ x
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffPair, PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest]
    simp only [χ, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial]
    rw [htime0ζ]
    simp
  have hψlip := dr811_spatial_smoothing_lipschitz hLipη hcompactη p δx
  have hχlip := dr811_spatial_smoothing_lipschitz hLipζ hcompactζ p δx
  have hηspatialLip : LipschitzWith (Real.toNNReal (1/(Rηo-Rηi))) η := by
    rw [hηeq]
    exact hψlip
  have hζspatialLip : LipschitzWith (Real.toNNReal (1/(Rζo-Rζi))) ζ := by
    rw [hζeq]
    exact hχlip
  have hcoreη := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_smooth_cutoff_pair_core p (0:PParabolic.Space n) 0 Rηi Rηo 1 2
    (by linarith [hRηi]) hRηgap (by norm_num) δx δtη
  have hcoreζ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_smooth_cutoff_pair_core p (0:PParabolic.Space n) 0 Rζi Rζo 1 2
    (by linarith [hRζi]) hRζgap (by norm_num) δx δtζ
  rcases hcoreη with ⟨hfullηsmooth,_hfullηcompact,_hfullηlip,hfullηrange,hfullηgrad,_⟩
  rcases hcoreζ with ⟨hfullζsmooth,_hfullζcompact,_hfullζlip,hfullζrange,hfullζgrad,_⟩
  have hηspatialRange : ∀ x, 0 ≤ η x ∧ η x ≤ 1 := by
    intro x
    have h := hfullηrange (x,0)
    simpa [η,ηfull] using h
  have hζspatialRange : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1 := by
    intro x
    have h := hfullζrange (x,0)
    simpa [ζ,ζfull] using h
  have hηsmooth : ContDiff ℝ (⊤ : ℕ∞) η := hηeq ▸ hψsmooth
  have hζsmooth : ContDiff ℝ (⊤ : ℕ∞) ζ := hζeq ▸ hχsmooth
  have hηcompact : HasCompactSupport η := by
    have hts : tsupport η ⊆ Metric.closedBall (0:PParabolic.Space n) (Rηo+δx.val) := by
      have htsψ : tsupport ψ ⊆ Metric.closedBall (0:PParabolic.Space n) (Rηo+δx.val) := by
        apply closure_minimal _ Metric.isClosed_closedBall
        intro x hx
        exact Metric.ball_subset_closedBall
          (dr811_spatial_smoothing_support_bound δx (0:PParabolic.Space n) hRampηSupport hx)
      simpa only [hηeq] using htsψ
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0:PParabolic.Space n) (Rηo+δx.val))
    intro x hx
    exact hts (subset_tsupport _ hx)
  have hζcompact : HasCompactSupport ζ := by
    have hts : tsupport ζ ⊆ Metric.closedBall (0:PParabolic.Space n) (Rζo+δx.val) := by
      have htsχ : tsupport χ ⊆ Metric.closedBall (0:PParabolic.Space n) (Rζo+δx.val) := by
        apply closure_minimal _ Metric.isClosed_closedBall
        intro x hx
        exact Metric.ball_subset_closedBall
          (dr811_spatial_smoothing_support_bound δx (0:PParabolic.Space n) hRampζSupport hx)
      simpa only [hζeq] using htsχ
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0:PParabolic.Space n) (Rζo+δx.val))
    intro x hx
    exact hts (subset_tsupport _ hx)
  have hηrange : ∀ x, 0 ≤ η x ∧ η x ≤ 1 := by
    intro x
    have h := hfullηrange (x,0)
    simpa only [η,ηfull] using h
  have hζrange : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1 := by
    intro x
    have h := hfullζrange (x,0)
    simpa only [ζ,ζfull] using h
  have hηgrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ (n:ℝ)*16*(2:ℝ)^j := by
    intro x
    have hgrad := hfullηgrad (x,0)
    have hgradEq : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ηfull (x,0) = PParabolic.FunctionSpaces.smoothSpatialGradient ψ x := by
      change PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ψ
        (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing δtη
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p 0 Rηi Rηo 1 2))) (x,0) = _
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hψsmooth
        (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeSmoothing δtη htLipη.continuous.locallyIntegrable)]
      rw [show PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing δtη
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p 0 Rηi Rηo 1 2) 0 = 1 from htime0η]
      simp
    have hbound : ‖PParabolic.FunctionSpaces.smoothSpatialGradient ψ x‖ ≤
        (n:ℝ)*Real.toNNReal (1/(Rηo-Rηi)) := by
      have hh := hgrad
      rw [hgradEq] at hh
      exact hh
    have hcoef : (Real.toNNReal (1/(Rηo-Rηi)):ℝ) = 1/(Rηo-Rηi) :=
      Real.coe_toNNReal _ (by positivity)
    have hgap : Rηo-Rηi=3*Δ/8 := by dsimp [Rηo,Rηi]; ring
    have hscaled : 1/(Rηo-Rηi) ≤ 16*(2:ℝ)^j := by
      rw [hgap]
      apply (div_le_iff₀ (by positivity)).2
      have hmul : (16*(2:ℝ)^j)*(3*Δ/8) = 6*(Δ*(2:ℝ)^j) := by ring
      rw [hmul,hpowScaled]
      norm_num
    rw [hcoef] at hbound
    calc
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ (n:ℝ)*(1/(Rηo-Rηi)) := by
        rw [hηeq]
        exact hbound
      _ ≤ (n:ℝ)*(16*(2:ℝ)^j) := mul_le_mul_of_nonneg_left hscaled (by positivity)
      _ = (n:ℝ)*16*(2:ℝ)^j := by ring
  have hζgrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (n:ℝ)*16*(2:ℝ)^j := by
    intro x
    have hgrad := hfullζgrad (x,0)
    have hgradEq : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζfull (x,0) = PParabolic.FunctionSpaces.smoothSpatialGradient χ x := by
      change PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest χ
        (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing δtζ
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p 0 Rζi Rζo 1 2))) (x,0) = _
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hχsmooth
        (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeSmoothing δtζ htLipζ.continuous.locallyIntegrable)]
      rw [show PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing δtζ
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p 0 Rζi Rζo 1 2) 0 = 1 from htime0ζ]
      simp
    have hbound : ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖ ≤
        (n:ℝ)*Real.toNNReal (1/(Rζo-Rζi)) := by
      have hh := hgrad
      rw [hgradEq] at hh
      exact hh
    have hcoef : (Real.toNNReal (1/(Rζo-Rζi)):ℝ) = 1/(Rζo-Rζi) :=
      Real.coe_toNNReal _ (by positivity)
    have hgap : Rζo-Rζi=Δ/4 := by dsimp [Rζo,Rζi]; ring
    have hscaled : 1/(Rζo-Rζi) ≤ 16*(2:ℝ)^j := by
      rw [hgap]
      apply (div_le_iff₀ (by positivity)).2
      have hmul : (16*(2:ℝ)^j)*(Δ/4) = 4*(Δ*(2:ℝ)^j) := by ring
      rw [hmul,hpowScaled]
      norm_num
    rw [hcoef] at hbound
    calc
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (n:ℝ)*(1/(Rζo-Rζi)) := by
        rw [hζeq]
        exact hbound
      _ ≤ (n:ℝ)*(16*(2:ℝ)^j) := mul_le_mul_of_nonneg_left hscaled (by positivity)
      _ = (n:ℝ)*16*(2:ℝ)^j := by ring
  have hηsupport : tsupport η ⊆ {x | ∀ i, |x i| < Rmid} := by
    intro x hx i
    have hdist : dist x 0 ≤ Rηo+δx.val := by
      have hts := hηcompact.isCompact
      have hball : x ∈ Metric.closedBall (0:PParabolic.Space n) (Rηo+δx.val) := by
        have htsψ : tsupport ψ ⊆ Metric.closedBall (0:PParabolic.Space n) (Rηo+δx.val) := by
          apply closure_minimal _ Metric.isClosed_closedBall
          intro y hy
          have hyψ : y ∈ Function.support ψ := by
            simpa only [hηeq] using hy
          exact Metric.ball_subset_closedBall
            (dr811_spatial_smoothing_support_bound δx (0:PParabolic.Space n) hRampηSupport hyψ)
        exact htsψ (by simpa only [hηeq] using hx)
      exact Metric.mem_closedBall.mp hball
    have hcoord : |x i| ≤ dist x 0 := by
      rw [dist_eq_norm, sub_zero]
      calc
        |x i| = ‖x i‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖x‖ := norm_le_pi_norm x i
    linarith [hRηmid]
  have hζsupport : tsupport ζ ⊆ {x | ∀ i, |x i| < rj} := by
    intro x hx i
    have htsχ : tsupport χ ⊆ Metric.closedBall (0:PParabolic.Space n) (Rζo+δx.val) := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro y hy
      have hyχ : y ∈ Function.support χ := by
        simpa only [hζeq] using hy
      exact Metric.ball_subset_closedBall
        (dr811_spatial_smoothing_support_bound δx (0:PParabolic.Space n) hRampζSupport hyχ)
    have hball : x ∈ Metric.closedBall (0:PParabolic.Space n) (Rζo+δx.val) := by
      exact htsχ (by simpa only [hζeq] using hx)
    have hdist : dist x 0 ≤ Rζo+δx.val := Metric.mem_closedBall.mp hball
    have hcoord : |x i| ≤ dist x 0 := by
      rw [dist_eq_norm, sub_zero]
      calc
        |x i| = ‖x i‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖x‖ := norm_le_pi_norm x i
    linarith [hRζouter]
  have hηplateau : ∀ x, (∀ i, |x i| < rnext) → η x = 1 := by
    intro x hx
    have hxK : x ∈ {x : PParabolic.Space n | ∀ i, |x i| < rnext} := hx
    have hxball : x ∈ Metric.ball (0:PParabolic.Space n) rnext := by
      rw [dr811_ball_coordinate_cube (n := n) hrnext]
      exact hxK
    have hball : dist x 0 < rnext := Metric.mem_ball.mp hxball
    have hdist : dist x 0 + δx.val ≤ Rηi := by
      dsimp [Rηi,δx]
      linarith
    rw [hηeq]
    apply dr811_spatial_smoothing_eq_one_of_plateau p hLipη.continuous hcompactη
      honeη δx x
    dsimp [Rηi,δx]
    linarith
  have hneighborhood : ∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport η ⊆ N ∧
      ∀ x ∈ N, ζ x = 1 := by
    let N : Set (PParabolic.Space n) := Metric.ball 0 Rnbr
    refine ⟨N,Metric.isOpen_ball,?_,?_⟩
    · intro x hx
      have hηclosed := hηcompact.isCompact
      have hts : tsupport η ⊆ Metric.closedBall (0:PParabolic.Space n) (Rηo+δx.val) := by
        apply closure_minimal _ Metric.isClosed_closedBall
        intro y hy
        have hyψ : y ∈ Function.support ψ := by
          simpa only [hηeq] using hy
        exact Metric.ball_subset_closedBall
          (dr811_spatial_smoothing_support_bound δx (0:PParabolic.Space n) hRampηSupport hyψ)
      have hd := Metric.mem_closedBall.mp (hts hx)
      exact Metric.mem_ball.mpr (hd.trans_lt hRηnbr)
    · intro x hx
      have hdist : dist x 0 < Rnbr := Metric.mem_ball.mp hx
      have hdist' : dist x 0 + δx.val ≤ Rζi := by
        dsimp [Rζi,Rnbr,δx]
        have hdist'' : dist x 0 < rnext + 9*Δ/16 := by
          simpa only [Rnbr] using hdist
        linarith [hdist'', hΔpos]
      rw [hζeq]
      exact dr811_spatial_smoothing_eq_one_of_plateau p hLipζ.continuous hcompactζ
        honeζ δx x hdist'
  have hgradSum : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖+
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j := by
    intro x
    have ha := hηgrad x
    have hb := hζgrad x
    nlinarith [ha,hb]
  let δtt : {r : ℝ // 0 < r} := ⟨1/4, by norm_num⟩
  let τ : ℝ → ℝ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime p 0 1 2 (θ+1) (θ+2) δtt
  let χst : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η τ
  have hrampsTime := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_ramp_facts p (0:PParabolic.Space n) 0 1 2
    (θ+1) (θ+2) (by norm_num) (by norm_num) (by linarith)
  rcases hrampsTime with ⟨_,_,_,_,_,_,_,htoneTime,_,hcompactTime,hlipTime,_⟩
  have hrampTimeOne : ∀ s, s ∈ Icc (-1:ℝ) (θ+1) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p 0 1 2 (θ+1) (θ+2) s = 1 := by
    intro s hs
    have hleft : 0-(1:ℝ)^p.val ≤ s := by simpa using hs.1
    have hright : s ≤ 0+(θ+1) := by simpa using hs.2
    exact htoneTime s hleft hright
  have hτone : ∀ t ∈ Icc (0:ℝ) θ, τ t = 1 := by
    intro t ht
    dsimp [τ]
    apply dr811_time_smoothing_eq_one_of_plateau
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p 0 1 2 (θ+1) (θ+2))
      hlipTime.continuous δtt (a := -1) (b := θ+1) hrampTimeOne t
    constructor
    · norm_num [δtt]
      linarith [ht.1]
    · norm_num [δtt]
      linarith [ht.2]
  have hτsmooth : ContDiff ℝ (⊤:ℕ∞) τ :=
    PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeSmoothing δtt hlipTime.continuous.locallyIntegrable
  have hτcompact : HasCompactSupport τ :=
    (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel δtt).convolution
      (L := lsmul ℝ ℝ) hcompactTime
  have hχsmooth : ContDiff ℝ (⊤:ℕ∞) χst :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hηsmooth hτsmooth
  have hχcompact : HasCompactSupport χst :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hηcompact hτcompact
  have hχslice (t : ℝ) (ht : t ∈ Ioo 0 θ) :
      (fun x => χst (x,t)) = η := by
    funext x
    change η x*τ t = η x
    rw [hτone t ⟨ht.1.le,ht.2.le⟩]
    ring
  have hχsupport : ∀ t ∈ Ioo 0 θ,
      tsupport (fun x => χst (x,t)) ⊆ D := by
    intro t ht
    rw [hχslice t ht]
    exact hηsupport
  have hWraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U wj
      (fun z => if V z < kj then -G z else 0) := hV.1.lower_positivePart kj
  have hWenergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D 0 θ Fj
      (fun z => η z.1 • (if V z < kj then -G z else 0) +
        wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) := by
    have henergyRaw := hWraw.2.2 D hDopen hDcompact 0 θ hθ hDclosed
    have hmult := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.mul_compact_C1 (hu := henergyRaw) hDopen hDbounded
      (hχsmooth.of_le (by norm_num)) hχcompact hχsupport)
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ = volume.restrict (D ×ˢ Ioo 0 θ) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hmeas : MeasurableSet (D ×ˢ Ioo (0:ℝ) θ) :=
      hDopen.measurableSet.prod measurableSet_Ioo
    have hvalue : (fun z => χst z*wj z) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ] Fj := by
      rw [hmeasure]
      filter_upwards [ae_restrict_mem hmeas] with z hz
      have hs := congrFun (hχslice z.2 ⟨hz.2.1,hz.2.2⟩) z.1
      simp only [Fj]
      rw [hs]
      ring
    have hgradient :
        (fun z => χst z • (if V z < kj then -G z else 0) +
          wj z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χst z) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ]
        (fun z => η z.1 • (if V z < kj then -G z else 0) +
          wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) := by
      rw [hmeasure]
      filter_upwards [ae_restrict_mem hmeas] with z hz
      have ht : z.2 ∈ Ioo 0 θ := hz.2
      have hs := congrFun (hχslice z.2 ht) z.1
      have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χst z =
          τ z.2 • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1 := by
        change PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η τ) z = _
        exact PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hηsmooth hτsmooth z
      rw [hs, hg, hτone z.2 ⟨ht.1.le,ht.2.le⟩]
      simp
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hmult) hvalue hgradient)
  have hzeroTrace : ∀ᵐ t ∂volume.restrict (Ioo 0 θ),
      ∃ f : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => Fj (x,t)) =ᵐ[volume.restrict D] f.toW1pFunction.toFun ∧
        (fun x => η x • (if V (x,t) < kj then -G (x,t) else 0) +
          wj (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient η x) =ᵐ[volume.restrict D]
          (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x)) := by
    obtain ⟨z,hz,hprofile⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hWenergy) hDopen hDbounded)
    filter_upwards [hprofile] with t ht
    obtain ⟨w,hwv,hwg⟩ :=
      (PParabolic.FunctionSpaces.Internal.isSobolevPair_iff_exists_w1p p (z t).val).mp (z t).property
    have hFval : (fun x => Fj (x,t)) =ᵐ[volume.restrict D] w.toFun :=
      ht.1.symm.trans hwv
    have hHgrad : (fun x => η x • (if V (x,t) < kj then -G (x,t) else 0) +
        wj (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient η x) =ᵐ[volume.restrict D]
        (fun x => PParabolic.HilbertVec.ofVec (w.grad x)) := ht.2.symm.trans hwg
    have hzeroAE : ∀ᵐ x ∂volume.restrict D,
        x ∉ tsupport η → w.toFun x = 0 := by
      filter_upwards [hFval] with x hx hxN
      rw [← hx]
      have hηzero : η x = 0 := image_eq_zero_of_notMem_tsupport hxN
      simp [Fj,hηzero]
    have hηtsupportCompact : IsCompact (tsupport η) := by
      exact hηcompact.isCompact
    obtain ⟨f,hf⟩ := PParabolic.FunctionSpaces.Internal.CompactSobolev.exists_w10p_of_compact_ae_support
      p hDopen hηtsupportCompact hηsupport w hzeroAE
    have hfvalue : (fun x => f.toW1pFunction.toFun x) =ᵐ[volume.restrict D]
        w.toFun := by
      filter_upwards with x
      rw [hf]
    have hfgrad : (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x)) =ᵐ[
        volume.restrict D] (fun x => PParabolic.HilbertVec.ofVec (w.grad x)) := by
      filter_upwards with x
      rw [hf]
    exact ⟨f,hFval.trans hfvalue.symm,hHgrad.trans hfgrad.symm⟩
  refine ⟨η,ζ,?_⟩
  have hRmidSource : Rmid = rnext+(rj-rnext)*3/4 := by
    dsimp [Rmid,Δ]
    ring
  have hDsource : D = {x : PParabolic.Space n | ∀ i, |x i| < rnext+(rj-rnext)*3/4} := by
    ext x
    simp only [D, Set.mem_ofPred_eq]
    rw [hRmidSource]
  have hηsupportSource : tsupport η ⊆
      {x : PParabolic.Space n | ∀ i, |x i| < rnext+(rj-rnext)*3/4} := by
    simpa only [hRmidSource] using hηsupport
  have hWenergySource := hWenergy
  rw [hDsource] at hWenergySource
  have hzeroTraceSource := hzeroTrace
  rw [hDsource] at hzeroTraceSource
  refine ⟨Real.toNNReal (1/(Rηo-Rηi)),Real.toNNReal (1/(Rζo-Rζi)),
    hηspatialLip,hζspatialLip,hηspatialRange,hζspatialRange,
    hηsmooth,hηcompact,hηsupportSource,?_,
    hζsmooth,hζcompact,?_,
    hneighborhood,hgradSum,?_,?_,?_⟩
  · simpa only [rnext] using hηplateau
  · simpa only [rj] using hζsupport
  · simpa only [wj,kj,rj] using hWraw
  · simpa only [Fj,wj,kj,rj,rnext] using hWenergySource
  · simpa only [Fj,wj,kj,rj,rnext] using hzeroTraceSource

/-- The cutoff construction on the original cylinder using the intrinsic
normalization. -/
private theorem dr811_step2_claim1 {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (hp2 : p.val < 2) (y : PParabolic.Space n) (s R M θ : ℝ) (hR : 0 < R)
    (hM : 0 < M) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hclosed : closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
        Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U)
    (hnonneg : ∀ᵐ z ∂((volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
      (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z)
    (hslice : ∀ᵐ x ∂volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s))
    (hmem : MemLp (fun x => u (x,s)) 1
      (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h,
        eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
      (𝓝[>] 0) (𝓝 0)) :
    let T : ℝ := M^(2-p.val)*R^p.val
    let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s R T
    let U0 : Set (PParabolic.Space n × ℝ) := F ⁻¹' U
    let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u
    let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R T M G
    ∀ j : ℕ,
      let rj : ℝ := 1/2 + (1/2:ℝ)^(j+1)
      let kj : ℝ := 1/2 + (1/2:ℝ)^(j+1)
      let Qj : Set (PParabolic.Space n × ℝ) :=
        {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo 0 θ}
      let _Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V0 z < kj}
      let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V0 z) 0
      ∃ η ζ : PParabolic.Space n → ℝ,
        let Fj : PParabolic.Space n × ℝ → ℝ := fun z => wj z * η z.1
        let rnext : ℝ := 1/2 + (1/2:ℝ)^(j+2)
        let rmid : ℝ := rnext + (rj-rnext)*3/4
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ {x | ∀ i, |x i| < rmid} ∧
        (∀ x, (∀ i, |x i| < rnext) → η x = 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
        tsupport ζ ⊆ {x | ∀ i, |x i| < rj} ∧
        (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport η ⊆ N ∧
          ∀ x ∈ N, ζ x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ + ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤
          (64*(n:ℝ))*(2:ℝ)^j) ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U0 wj
          (fun z => if V0 z < kj then -G0 z else 0) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p {x | ∀ i, |x i| < rmid} 0 θ Fj
          (fun z => η z.1 • (if V0 z < kj then -G0 z else 0) +
            wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 θ),
          ∃ f : PParabolic.FunctionSpaces.W10pFunction {x | ∀ i, |x i| < rmid} p.q,
            (fun x => Fj (x,t)) =ᵐ[volume.restrict {x | ∀ i, |x i| < rmid}]
              f.toW1pFunction.toFun ∧
            (fun x => η x • (if V0 (x,t) < kj then -G0 (x,t) else 0) +
              wj (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient η x) =ᵐ[volume.restrict
                {x | ∀ i, |x i| < rmid}]
              (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x))) := by
  let T : ℝ := M^(2-p.val)*R^p.val
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s R T
  let U0 : Set (PParabolic.Space n × ℝ) := F ⁻¹' U
  let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u
  let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R T M G
  let K0 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  have hstep1 := dr811_step1_claim1 p hn hp2 y s R M θ hR hM hθ hθ1
    U hU u G hu hclosed hnonneg hslice hmem htrace
  rcases hstep1 with ⟨hopen,hclosure,_hcoeff,hV0,_hnonneg0,_hslice0,
    _hmem0,_hidentity,_htrace0⟩
  dsimp only
  intro j
  obtain ⟨η,ζ,Lη,Lζ,_hηlip,_hζlip,_hηrange,_hζrange,hresult⟩ :=
    dr811_step2_cutoffs_of_normalized_data p hn θ hθ hθ1 U0 hopen V0 G0 hV0 hclosure j
  exact ⟨η,ζ,hresult⟩

/-- The cutoff and lower-truncation construction for the original source data. -/
private theorem dr811_step2 {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (hp2 : p.val < 2) (y : PParabolic.Space n) (s R M θ : ℝ) (hR : 0 < R)
    (hM : 0 < M) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hclosed : closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
        Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U)
    (hnonneg : ∀ᵐ z ∂((volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
      (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z)
    (hslice : ∀ᵐ x ∂volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s))
    (hmem : MemLp (fun x => u (x,s)) 1
      (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h,
        eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
      (𝓝[>] 0) (𝓝 0)) :
    let T : ℝ := M^(2-p.val)*R^p.val
    let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s R T
    let U0 : Set (PParabolic.Space n × ℝ) := F ⁻¹' U
    let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u
    let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R T M G
    ∀ j : ℕ,
      let rj : ℝ := 1/2 + (1/2:ℝ)^(j+1)
      let kj : ℝ := 1/2 + (1/2:ℝ)^(j+1)
      let Qj : Set (PParabolic.Space n × ℝ) :=
        {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo 0 θ}
      let _Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V0 z < kj}
      let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V0 z) 0
      ∃ η ζ : PParabolic.Space n → ℝ,
        let Fj : PParabolic.Space n × ℝ → ℝ := fun z => wj z * η z.1
        let rnext : ℝ := 1/2 + (1/2:ℝ)^(j+2)
        let rmid : ℝ := rnext + (rj-rnext)*3/4
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ {x | ∀ i, |x i| < rmid} ∧
        (∀ x, (∀ i, |x i| < rnext) → η x = 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
        tsupport ζ ⊆ {x | ∀ i, |x i| < rj} ∧
        (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport η ⊆ N ∧
          ∀ x ∈ N, ζ x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ + ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤
          (64*(n:ℝ))*(2:ℝ)^j) ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U0 wj
          (fun z => if V0 z < kj then -G0 z else 0) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p {x | ∀ i, |x i| < rmid} 0 θ Fj
          (fun z => η z.1 • (if V0 z < kj then -G0 z else 0) +
            wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 θ),
          ∃ f : PParabolic.FunctionSpaces.W10pFunction {x | ∀ i, |x i| < rmid} p.q,
            (fun x => Fj (x,t)) =ᵐ[volume.restrict {x | ∀ i, |x i| < rmid}]
              f.toW1pFunction.toFun ∧
            (fun x => η x • (if V0 (x,t) < kj then -G0 (x,t) else 0) +
              wj (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient η x) =ᵐ[volume.restrict
                {x | ∀ i, |x i| < rmid}]
              (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x))) := by
  exact dr811_step2_claim1 p hn hp2 y s R M θ hR hM hθ hθ1 U hU u G hu
    hclosed hnonneg hslice hmem htrace

private def dr811_initialTimeRamp (ε t : ℝ) : ℝ :=
  max 0 (min (t/ε) 1)

private theorem dr811_initialTimeRamp_lipschitz {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal ε⁻¹) (dr811_initialTimeRamp ε) := by
  have hclamp : LipschitzWith 1 (fun t : ℝ => max 0 (min t 1)) := by
    simpa only [id_eq] using
      (LipschitzWith.id.min_const (1:ℝ)).const_max (0:ℝ)
  have hlin : LipschitzWith (Real.toNNReal ε⁻¹) (fun t : ℝ => t/ε) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    have hinv : (Real.toNNReal ε⁻¹ : ℝ) = ε⁻¹ :=
      Real.coe_toNNReal _ (by positivity)
    rw [hinv]
    have hdiv : x/ε-y/ε=(x-y)/ε := by ring
    rw [hdiv, abs_div, abs_of_pos hε]
    rw [div_eq_mul_inv]
    apply le_of_eq
    ring
  change LipschitzWith (Real.toNNReal ε⁻¹)
    ((fun t : ℝ => max 0 (min t 1)) ∘ (fun t => t/ε))
  simpa only [one_mul] using hclamp.comp hlin

private theorem dr811_initialTimeRamp_range {ε : ℝ} (_hε : 0 < ε) (t : ℝ) :
    0 ≤ dr811_initialTimeRamp ε t ∧ dr811_initialTimeRamp ε t ≤ 1 := by
  simp only [dr811_initialTimeRamp]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)

private theorem dr811_initialTimeRamp_deriv {ε t : ℝ}
    (hε : 0 < ε) (ht0 : 0 < t) (htε : t < ε) :
    DifferentiableAt ℝ (dr811_initialTimeRamp ε) t ∧
      deriv (dr811_initialTimeRamp ε) t = ε⁻¹ := by
  have hloc : dr811_initialTimeRamp ε =ᶠ[𝓝 t] (fun s : ℝ => s/ε) := by
    filter_upwards [Ioo_mem_nhds ht0 htε] with s hs
    have hspos : 0 < s/ε := div_pos hs.1 hε
    have hslt : s/ε < 1 := (div_lt_one hε).2 hs.2
    simp [dr811_initialTimeRamp, hspos.le, hslt.le]
  have hlin : HasDerivAt (fun s : ℝ => s/ε) ε⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const ε
  have hder := hlin.congr_of_eventuallyEq hloc
  exact ⟨hder.differentiableAt,hder.deriv⟩

private theorem dr811_initialTimeRamp_deriv_after {ε t : ℝ}
    (hε : 0 < ε) (hεt : ε < t) :
    deriv (dr811_initialTimeRamp ε) t = 0 := by
  have hloc : dr811_initialTimeRamp ε =ᶠ[𝓝 t] fun _ : ℝ => (1:ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hεt] with s hs
    have hslt : 1 < s/ε := (one_lt_div hε).2 hs
    simp [dr811_initialTimeRamp,hslt.le]
  exact (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq hloc |>.deriv

private theorem dr811_productTest_timeDerivative_at {n : ℕ}
    {ζ : PParabolic.Space n → ℝ} {χ : ℝ → ℝ}
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) {z : PParabolic.Space n × ℝ}
    (hχ : DifferentiableAt ℝ χ z.2) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χ) z =
      ζ z.1 * deriv χ z.2 := by
  have hf : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => ζ y.1) z :=
    (hζ.differentiable (by simp)).differentiableAt.comp z differentiableAt_fst
  have hg : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => χ y.2) z :=
    hχ.comp z differentiableAt_snd
  unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest
  change (fderiv ℝ ((fun y : PParabolic.Space n × ℝ => ζ y.1) *
    (fun y => χ y.2)) z) (0,1) = _
  have hdf : fderiv ℝ (fun y : PParabolic.Space n × ℝ => ζ y.1) z =
      (fderiv ℝ ζ z.1).comp (ContinuousLinearMap.fst ℝ (PParabolic.Space n) ℝ) :=
    by simpa only [fderiv_fst,Function.comp_def] using
      (fderiv_comp z (hζ.differentiable (by simp)).differentiableAt
        differentiableAt_fst)
  have hdt : fderiv ℝ (fun y : PParabolic.Space n × ℝ => χ y.2) z =
      (fderiv ℝ χ z.2).comp (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) :=
    by simpa only [fderiv_snd,Function.comp_def] using
      (fderiv_comp z hχ differentiableAt_snd)
  rw [fderiv_mul hf hg,hdf,hdt]
  change ζ z.1 * (fderiv ℝ χ z.2) 1 +
    χ z.2 * (fderiv ℝ ζ z.1) 0 = _
  rw [map_zero,mul_zero,add_zero,fderiv_apply_one_eq_deriv]

private theorem dr811_ramp_time_integrand_bound_ae {n : ℕ}
    (D : Set (PParabolic.Space n)) (hDmeas : MeasurableSet D) (ε θ : ℝ)
    (hε : 0 < ε) (ζ : PParabolic.Space n → ℝ)
    (hζsmooth : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζrange : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (w : PParabolic.Space n × ℝ → ℝ) :
    ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ,
      ENNReal.ofReal (w z^2 *
        PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z *
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z|) ≤
      Set.indicator (D ×ˢ Ioo (0:ℝ) ε)
        (fun z => ENNReal.ofReal (ε⁻¹ * (w z^2 * ζ z.1^2))) z := by
  let μx : Measure (PParabolic.Space n) := volume.restrict D
  let μt : Measure ℝ := volume.restrict (Ioo (0:ℝ) θ)
  let μ : Measure (PParabolic.Space n × ℝ) := μx.prod μt
  have hzero : (volume : Measure ℝ) ({ε} : Set ℝ) = 0 :=
    Set.Countable.measure_zero (Set.countable_singleton ε) volume
  have hnotVolume : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ ε := by
    rw [MeasureTheory.ae_iff]
    apply measure_mono_null
    · intro t ht
      change ¬ t ≠ ε at ht
      exact Set.mem_singleton_iff.mpr (not_ne_iff.mp ht)
    · exact hzero
  have hnotTime : ∀ᵐ t ∂μt, t ≠ ε :=
    Filter.Eventually.filter_mono
      (MeasureTheory.ae_mono Measure.restrict_le_self) hnotVolume
  have hDmeas' : MeasurableSet {z : PParabolic.Space n × ℝ | z.1 ∈ D} :=
    hDmeas.preimage measurable_fst
  have hTmeas : MeasurableSet {z : PParabolic.Space n × ℝ | z.2 ∈ Ioo (0:ℝ) θ} :=
    isOpen_Ioo.measurableSet.preimage measurable_snd
  have hNotMeas : MeasurableSet {z : PParabolic.Space n × ℝ | z.2 ≠ ε} := by
    convert (MeasurableSet.singleton ε).compl.preimage measurable_snd using 1
    ext z
    simp
  have hDmem : ∀ᵐ z ∂μ, z.1 ∈ D := by
    rw [MeasureTheory.Measure.ae_prod_iff_ae_ae hDmeas']
    exact (ae_restrict_mem hDmeas).mono fun x hx =>
      Filter.Eventually.of_forall fun _ => hx
  have hTmem : ∀ᵐ z ∂μ, z.2 ∈ Ioo (0:ℝ) θ := by
    rw [MeasureTheory.Measure.ae_prod_iff_ae_ae hTmeas]
    exact Filter.Eventually.of_forall fun _ => ae_restrict_mem isOpen_Ioo.measurableSet
  have hNotMem : ∀ᵐ z ∂μ, z.2 ≠ ε := by
    rw [MeasureTheory.Measure.ae_prod_iff_ae_ae hNotMeas]
    exact Filter.Eventually.of_forall fun _ => hnotTime
  have hpoint : ∀ z, z.1 ∈ D → z.2 ∈ Ioo (0:ℝ) θ → z.2 ≠ ε →
      ENNReal.ofReal (w z^2 *
        PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z *
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z|) ≤
      Set.indicator (D ×ˢ Ioo (0:ℝ) ε)
        (fun z => ENNReal.ofReal (ε⁻¹ * (w z^2 * ζ z.1^2))) z := by
    intro z hzD ht hne
    by_cases htε : z.2 < ε
    · have hRamp := dr811_initialTimeRamp_deriv hε ht.1 htε
      have hχval : dr811_initialTimeRamp ε z.2 = z.2/ε := by
        dsimp only [dr811_initialTimeRamp]
        have hp : 0 < z.2/ε := div_pos ht.1 hε
        have hu : z.2/ε < 1 := (div_lt_one hε).2 htε
        simp [hp.le,hu.le]
      have hdt := dr811_productTest_timeDerivative_at hζsmooth hRamp.1
      have hreal : w z^2 *
          PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z *
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z| ≤
          ε⁻¹ * (w z^2 * ζ z.1^2) := by
        rw [hdt,hRamp.2,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest,hχval,abs_of_nonneg
          (mul_nonneg (hζrange z.1).1 (le_of_lt (inv_pos.mpr hε)))]
        have hfactor : (z.2/ε) * ε⁻¹ ≤ ε⁻¹ := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (le_of_lt ((div_lt_one hε).2 htε))
              (le_of_lt (inv_pos.mpr hε))
        have hscale : 0 ≤ w z^2 * ζ z.1^2 :=
          mul_nonneg (sq_nonneg _) (sq_nonneg _)
        calc
          _ = (w z^2 * ζ z.1^2) * ((z.2/ε) * ε⁻¹) := by ring
          _ ≤ (w z^2 * ζ z.1^2) * ε⁻¹ :=
            mul_le_mul_of_nonneg_left hfactor hscale
          _ = _ := by ring
      have hset : z ∈ D ×ˢ Ioo (0:ℝ) ε := ⟨hzD,ht.1,htε⟩
      simp only [Set.indicator_of_mem hset]
      exact ENNReal.ofReal_le_ofReal hreal
    · have hεz : ε < z.2 :=
        lt_of_le_of_ne (le_of_not_gt htε) hne.symm
      have hderiv := dr811_initialTimeRamp_deriv_after hε hεz
      have hdt := dr811_productTest_timeDerivative_at hζsmooth
        (by
          have hloc : dr811_initialTimeRamp ε =ᶠ[𝓝 z.2] fun _ : ℝ => (1:ℝ) := by
            filter_upwards [isOpen_Ioi.mem_nhds hεz] with t ht'
            have hratio : 1 < t/ε := (one_lt_div hε).2 ht'
            simp [dr811_initialTimeRamp,hratio.le]
          exact (hasDerivAt_const z.2 (1:ℝ)).congr_of_eventuallyEq hloc |>.differentiableAt)
      have hset : z ∉ D ×ˢ Ioo (0:ℝ) ε := by
        rintro ⟨_,_,hzε⟩
        exact (not_lt_of_ge (le_of_not_gt htε)) hzε
      simp [Set.indicator_of_notMem hset,hdt,hderiv]
  change ∀ᵐ z ∂μ,
    ENNReal.ofReal (w z^2 *
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z *
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z|) ≤
    Set.indicator (D ×ˢ Ioo (0:ℝ) ε)
      (fun z => ENNReal.ofReal (ε⁻¹ * (w z^2 * ζ z.1^2))) z
  filter_upwards [hDmem,hTmem,hNotMem] with z hzD ht hne
  exact hpoint z hzD ht hne

private theorem dr811_ramp_time_term_bound {n : ℕ}
    (D : Set (PParabolic.Space n)) (hDmeas : MeasurableSet D) (ε θ : ℝ)
    (hε : 0 < ε) (hεθ : ε < θ) (ζ : PParabolic.Space n → ℝ)
    (hζsmooth : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζrange : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hw : AEMeasurable w (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ)) :
    ∫⁻ z, ENNReal.ofReal (w z^2 *
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z *
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ ≤
      ENNReal.ofReal ε⁻¹ *
        (∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in D,
          ENNReal.ofReal (w (x,t)^2 * ζ x^2)) := by
  let Sε : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo (0:ℝ) ε
  let Sθ : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo (0:ℝ) θ
  let με : Measure (PParabolic.Space n × ℝ) := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 ε
  let μθ : Measure (PParabolic.Space n × ℝ) := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ
  let g : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (w z^2 * ζ z.1^2)
  let c : ℝ≥0∞ := ENNReal.ofReal ε⁻¹
  have hSεmeas : MeasurableSet Sε := hDmeas.prod isOpen_Ioo.measurableSet
  have hSθmeas : MeasurableSet Sθ := hDmeas.prod isOpen_Ioo.measurableSet
  have hSsub : Sε ⊆ Sθ := by
    intro z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.trans hεθ⟩
  have hμθ : μθ = volume.restrict Sθ := by
    dsimp only [μθ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Sθ]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have hμε : με = volume.restrict Sε := by
    dsimp only [με,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Sε]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have hrestrict : μθ.restrict Sε = με := by
    rw [hμθ,Measure.restrict_restrict_of_subset hSsub,← hμε]
  have hμle : με ≤ μθ := by
    dsimp only [με,μθ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    apply Measure.prod_mono le_rfl
    apply Measure.restrict_mono
    · intro t ht
      exact ⟨ht.1,ht.2.trans hεθ⟩
    · exact le_rfl
  have hwε : AEMeasurable w με := hw.mono_measure hμle
  have hζmeas : AEMeasurable (fun z : PParabolic.Space n × ℝ => ζ z.1) με :=
    (hζsmooth.continuous.comp continuous_fst).measurable.aemeasurable
  have hg : AEMeasurable g με :=
    ((hwε.pow_const 2).mul (hζmeas.pow_const 2)).ennreal_ofReal
  have heqg : (fun z => ENNReal.ofReal (ε⁻¹ * (w z^2 * ζ z.1^2))) =
      fun z => c * g z := by
    funext z
    dsimp only [c,g]
    rw [ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr hε))]
  have hfg : AEMeasurable
      (fun z => ENNReal.ofReal (ε⁻¹ * (w z^2 * ζ z.1^2))) με := by
    rw [heqg]
    exact hg.const_mul c
  have hbound := dr811_ramp_time_integrand_bound_ae D hDmeas ε θ hε
    ζ hζsmooth hζrange w
  calc
    _ ≤ ∫⁻ z, Set.indicator Sε
        (fun z => ENNReal.ofReal (ε⁻¹ * (w z^2 * ζ z.1^2))) z ∂μθ := by
      apply lintegral_mono_ae
      change ∀ᵐ z ∂μθ, _ ≤ _
      simpa only [Sε,μθ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hbound
    _ = ∫⁻ z in Sε,
        ENNReal.ofReal (ε⁻¹ * (w z^2 * ζ z.1^2)) ∂μθ :=
      lintegral_indicator hSεmeas _
    _ = ∫⁻ z, ENNReal.ofReal (ε⁻¹ * (w z^2 * ζ z.1^2)) ∂με := by
      rw [hrestrict]
    _ = ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in D,
        ENNReal.ofReal (ε⁻¹ * (w (x,t)^2 * ζ x^2)) := by
      dsimp only [με,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
      rw [MeasureTheory.lintegral_prod_symm _ hfg]
    _ = ∫⁻ t in Ioo (0:ℝ) ε, c *
        (∫⁻ x in D, ENNReal.ofReal (w (x,t)^2 * ζ x^2)) := by
      apply lintegral_congr
      intro t
      calc
        _ = ∫⁻ x in D, c * ENNReal.ofReal (w (x,t)^2 * ζ x^2) := by
          apply lintegral_congr
          intro x
          simpa only [c,g] using congrFun heqg (x,t)
        _ = c * (∫⁻ x in D, ENNReal.ofReal (w (x,t)^2 * ζ x^2)) :=
          MeasureTheory.lintegral_const_mul' c _ ENNReal.ofReal_ne_top
    _ = c * (∫⁻ t in Ioo (0:ℝ) ε,
        ∫⁻ x in D, ENNReal.ofReal (w (x,t)^2 * ζ x^2)) := by
      exact MeasureTheory.lintegral_const_mul' c _ ENNReal.ofReal_ne_top

private theorem dr811_ramp_time_term_bound_all {n : ℕ}
    (D : Set (PParabolic.Space n)) (hDmeas : MeasurableSet D) (ε θ : ℝ)
    (hε : 0 < ε) (ζ : PParabolic.Space n → ℝ)
    (hζsmooth : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζrange : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hw : AEMeasurable w (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ)) :
    ∫⁻ z, ENNReal.ofReal (w z^2 *
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z *
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ ≤
      ENNReal.ofReal ε⁻¹ *
        (∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in D,
          ENNReal.ofReal (w (x,t)^2 * ζ x^2)) := by
  by_cases hεθ : ε < θ
  · exact dr811_ramp_time_term_bound D hDmeas ε θ hε hεθ ζ hζsmooth hζrange w hw
  · have hθε : θ ≤ ε := le_of_not_gt hεθ
    let μθ : Measure (PParabolic.Space n × ℝ) := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ
    let g : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (w z^2 * ζ z.1^2)
    let c : ℝ≥0∞ := ENNReal.ofReal ε⁻¹
    have hζmeas : AEMeasurable (fun z : PParabolic.Space n × ℝ => ζ z.1) μθ :=
      (hζsmooth.continuous.comp continuous_fst).measurable.aemeasurable
    have hg : AEMeasurable g μθ :=
      ((hw.pow_const 2).mul (hζmeas.pow_const 2)).ennreal_ofReal
    have hfg : AEMeasurable (fun z => c*g z) μθ := hg.const_mul c
    have hbound := dr811_ramp_time_integrand_bound_ae D hDmeas ε θ hε
      ζ hζsmooth hζrange w
    have hpoint : ∀ᵐ z ∂μθ,
      ENNReal.ofReal (w z^2 *
        PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z *
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z|) ≤ c*g z := by
      filter_upwards [hbound] with z hz
      refine hz.trans ?_
      by_cases hmem : z ∈ D ×ˢ Ioo (0:ℝ) ε
      · simp only [Set.indicator_of_mem hmem, c, g]
        rw [ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr hε))]
      · simp [Set.indicator_of_notMem hmem]
    calc
      _ ≤ ∫⁻ z, c*g z ∂μθ := lintegral_mono_ae hpoint
      _ = ∫⁻ t in Ioo (0:ℝ) θ, ∫⁻ x in D, c*g (x,t) := by
        dsimp only [μθ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
        rw [MeasureTheory.lintegral_prod_symm _ hfg]
      _ = c * (∫⁻ t in Ioo (0:ℝ) θ, ∫⁻ x in D,
          ENNReal.ofReal (w (x,t)^2 * ζ x^2)) := by
        have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
        calc
          _ = ∫⁻ t in Ioo (0:ℝ) θ, c * (∫⁻ x in D,
              ENNReal.ofReal (w (x,t)^2 * ζ x^2)) := by
            apply lintegral_congr
            intro t
            exact lintegral_const_mul' c _ hc
          _ = _ := lintegral_const_mul' c _ hc
      _ ≤ c * (∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in D,
          ENNReal.ofReal (w (x,t)^2 * ζ x^2)) := by
        apply mul_le_mul_of_nonneg_left _ bot_le
        apply lintegral_mono_set
        intro t ht
        exact ⟨ht.1,lt_of_lt_of_le ht.2 hθε⟩

private theorem dr811_compact_energy_from_vanishing_error
    (c base compactEnergy : ℝ≥0∞) (δ : ℝ) (hδ : 0 < δ)
    (τ : ℝ → ℝ≥0∞)
    (hτ : Tendsto τ (𝓝[>] 0) (𝓝 0))
    (hc : c ≠ ⊤)
    (hcompact : ∀ ε : ℝ, 0 < ε → ε < δ →
      compactEnergy ≤ base + c * τ ε) : compactEnergy ≤ base := by
  by_cases hbase : base = ⊤
  · simp [hbase]
  · apply ENNReal.le_of_forall_pos_le_add
    intro e he _
    have hmul : Tendsto (fun ε => c * τ ε) (𝓝[>] 0) (𝓝 0) := by
      have h := (ENNReal.continuous_const_mul hc).continuousAt.tendsto.comp hτ
      simpa only [Function.comp_def,mul_zero] using h
    have heENN : (e : ℝ≥0∞) > 0 := ENNReal.coe_pos.mpr he
    have hevProd : ∀ᶠ ε : ℝ in 𝓝[>] 0, c * τ ε ≤ e :=
      (ENNReal.tendsto_nhds_zero.mp hmul) (e : ℝ≥0∞) heENN
    have hevδ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < δ := by
      exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (isOpen_Iio.mem_nhds hδ)
    have hevPos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hε
    have hEventual : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        0 < ε ∧ ε < δ ∧ c * τ ε ≤ e := by
      filter_upwards [hevPos,hevδ,hevProd] with ε hε hεδ hprod
      exact ⟨hε,hεδ,hprod⟩
    obtain ⟨ε,⟨hε,hεδ,hprod⟩⟩ := hEventual.exists
    calc
      compactEnergy ≤ base + c * τ ε := hcompact ε hε hεδ
      _ = c * τ ε + base := add_comm _ _
      _ ≤ e + base := add_le_add_left hprod _
      _ = base + e := add_comm _ _

private theorem dr811_productTest_lipschitz {n : ℕ}
    {ζ : PParabolic.Space n → ℝ} {χ : ℝ → ℝ} {Lζ Lχ : NNReal}
    (hζ : LipschitzWith Lζ ζ) (hχ : LipschitzWith Lχ χ)
    (hζrange : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (hχrange : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1) :
    LipschitzWith (Lζ+Lχ) (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χ) := by
  apply LipschitzWith.of_dist_le_mul
  intro z z'
  have hζdist := hζ.dist_le_mul z.1 z'.1
  have hχdist := hχ.dist_le_mul z.2 z'.2
  have hfst := LipschitzWith.prod_fst.dist_le_mul z z'
  have hsnd := LipschitzWith.prod_snd.dist_le_mul z z'
  have hsp : dist z.1 z'.1 ≤ dist z z' := by simpa using hfst
  have htm : dist z.2 z'.2 ≤ dist z z' := by simpa using hsnd
  have hζabs (x : PParabolic.Space n) : |ζ x| ≤ 1 := abs_le.mpr ⟨by linarith [(hζrange x).1],(hζrange x).2⟩
  have hχabs (t : ℝ) : |χ t| ≤ 1 := abs_le.mpr ⟨by linarith [(hχrange t).1],(hχrange t).2⟩
  have hdecomp : ζ z.1*χ z.2-ζ z'.1*χ z'.2 =
      (ζ z.1-ζ z'.1)*χ z.2+ζ z'.1*(χ z.2-χ z'.2) := by ring
  have hζdist' : |ζ z.1-ζ z'.1| ≤ (Lζ:ℝ)*dist z.1 z'.1 := by
    simpa only [Real.dist_eq] using hζdist
  have hχdist' : |χ z.2-χ z'.2| ≤ (Lχ:ℝ)*dist z.2 z'.2 := by
    simpa only [Real.dist_eq] using hχdist
  change |ζ z.1*χ z.2-ζ z'.1*χ z'.2| ≤ _
  rw [hdecomp]
  calc
    abs ((ζ z.1-ζ z'.1)*χ z.2+ζ z'.1*(χ z.2-χ z'.2)) ≤
        abs ((ζ z.1-ζ z'.1)*χ z.2)+abs (ζ z'.1*(χ z.2-χ z'.2)) := abs_add_le _ _
    _ = abs (ζ z.1-ζ z'.1)*abs (χ z.2)+
        abs (ζ z'.1)*abs (χ z.2-χ z'.2) := by rw [abs_mul,abs_mul]
    _ ≤ (Lζ:ℝ)*dist z.1 z'.1+(Lχ:ℝ)*dist z.2 z'.2 := by
      refine add_le_add ?_ ?_
      · calc
          abs (ζ z.1-ζ z'.1)*abs (χ z.2) ≤
              ((Lζ:ℝ)*dist z.1 z'.1)*1 :=
            mul_le_mul hζdist' (hχabs _) (abs_nonneg _) (by positivity)
          _ = (Lζ:ℝ)*dist z.1 z'.1 := by ring
      · calc
          abs (ζ z'.1)*abs (χ z.2-χ z'.2) ≤
              1*((Lχ:ℝ)*dist z.2 z'.2) :=
            mul_le_mul (hζabs _) hχdist' (abs_nonneg _) (by positivity)
          _ = (Lχ:ℝ)*dist z.2 z'.2 := by ring
    _ ≤ ((Lζ:ℝ)+(Lχ:ℝ))*dist z z' := by
      calc
        _ ≤ (Lζ:ℝ)*dist z z'+(Lχ:ℝ)*dist z z' :=
          add_le_add
            (mul_le_mul_of_nonneg_left hsp (by positivity))
            (mul_le_mul_of_nonneg_left htm (by positivity))
        _ = _ := by ring

private theorem dr811_productTest_spatialGradient_at {n : ℕ}
    {ζ : PParabolic.Space n → ℝ} {χ : ℝ → ℝ}
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) {z : PParabolic.Space n × ℝ}
    (hχ : DifferentiableAt ℝ χ z.2) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χ) z =
      χ z.2 • PParabolic.FunctionSpaces.smoothSpatialGradient ζ z.1 := by
  have hf : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => ζ y.1) z :=
    (hζ.differentiable (by simp)).differentiableAt.comp z differentiableAt_fst
  have hg : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => χ y.2) z :=
    hχ.comp z differentiableAt_snd
  apply PiLp.ext
  intro i
  unfold PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest PParabolic.FunctionSpaces.smoothSpatialGradient
  simp only [PParabolic.HilbertVec.ofVec, PiLp.smul_apply, smul_eq_mul]
  change (fderiv ℝ ((fun y : PParabolic.Space n × ℝ => ζ y.1) *
    (fun y => χ y.2)) z) (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
  have hdf : fderiv ℝ (fun y : PParabolic.Space n × ℝ => ζ y.1) z =
      (fderiv ℝ ζ z.1).comp (ContinuousLinearMap.fst ℝ (PParabolic.Space n) ℝ) :=
    by simpa only [fderiv_fst, Function.comp_def] using
      (fderiv_comp z (hζ.differentiable (by simp)).differentiableAt
        differentiableAt_fst)
  have hdt : fderiv ℝ (fun y : PParabolic.Space n × ℝ => χ y.2) z =
      (fderiv ℝ χ z.2).comp (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) :=
    by simpa only [fderiv_snd, Function.comp_def] using
      (fderiv_comp z hχ differentiableAt_snd)
  rw [fderiv_mul hf hg, hdf, hdt]
  change ζ z.1 * (fderiv ℝ χ z.2) 0 +
    χ z.2 * (fderiv ℝ ζ z.1) (PParabolic.FunctionSpaces.Internal.basisVec i) = _
  rw [map_zero, mul_zero, zero_add]

private theorem dr811_productTest_spatialGradient_of_differentiable {n : ℕ}
    {ζ : PParabolic.Space n → ℝ} {χ : ℝ → ℝ}
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) {z : PParabolic.Space n × ℝ}
    (hφ : DifferentiableAt ℝ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χ) z) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χ) z =
      χ z.2 • PParabolic.FunctionSpaces.smoothSpatialGradient ζ z.1 := by
  let e : PParabolic.Space n → PParabolic.Space n × ℝ := fun x => (x,z.2)
  have he : HasFDerivAt e (ContinuousLinearMap.inl ℝ (PParabolic.Space n) ℝ) z.1 := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) z.1).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) z.2 z.1)
    have hlin : (ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod
        (0 : PParabolic.Space n →L[ℝ] ℝ) = ContinuousLinearMap.inl ℝ (PParabolic.Space n) ℝ := by
      rfl
    change HasFDerivAt (fun x => (x,z.2))
      (ContinuousLinearMap.inl ℝ (PParabolic.Space n) ℝ) z.1
    rw [← hlin]
    exact h
  have hcomp := fderiv_comp z.1 hφ he.differentiableAt
  have hsection : (fun x : PParabolic.Space n => PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χ (x,z.2)) =
      fun x => χ z.2 * ζ x := by
    funext x
    simp [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest,mul_comm]
  have hsectionF : fderiv ℝ (fun x : PParabolic.Space n =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χ (x,z.2)) z.1 =
      (fderiv ℝ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χ) z).comp
        (ContinuousLinearMap.inl ℝ (PParabolic.Space n) ℝ) := by
    calc
      _ = fderiv ℝ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χ ∘ e) z.1 := by
        congr 1
      _ = _ := by simpa [e,he.fderiv] using hcomp
  have hsectionF' : fderiv ℝ (fun x : PParabolic.Space n =>
      χ z.2 * ζ x) z.1 = χ z.2 • fderiv ℝ ζ z.1 := by
    exact fderiv_const_mul
      ((hζ.differentiable (by simp)).differentiableAt) (χ z.2)
  apply PiLp.ext
  intro i
  unfold PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient PParabolic.FunctionSpaces.smoothSpatialGradient
  simp only [PParabolic.HilbertVec.ofVec, PiLp.smul_apply, smul_eq_mul]
  have hcoord : fderiv ℝ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χ) z (PParabolic.FunctionSpaces.Internal.basisVec i,0) =
      fderiv ℝ (fun x : PParabolic.Space n => χ z.2*ζ x) z.1 (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    simpa [hsection,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply] using
      (congrArg (fun L : PParabolic.Space n →L[ℝ] ℝ => L (PParabolic.FunctionSpaces.Internal.basisVec i)) hsectionF).symm
  rw [hcoord,hsectionF']
  change χ z.2 * (fderiv ℝ ζ z.1) (PParabolic.FunctionSpaces.Internal.basisVec i) = _
  rfl

private theorem dr811_spatial_error_integral_bound {n : ℕ} (p : PParabolic.Exponent)
    (hp2 : p.val < 2) (j : ℕ) (θ : ℝ) (_hθ : 0 < θ)
    (U : Set (PParabolic.Space n × ℝ)) (V : PParabolic.Space n × ℝ → ℝ)
    (ζ : PParabolic.Space n → ℝ) (χ : ℝ → ℝ)
    (hζsmooth : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζrange : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (hχrange : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1)
    (hgrad : ∀ x,
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j)
    (hQmeas : MeasurableSet
      {z : PParabolic.Space n × ℝ | (∀ i, |z.1 i| < 1/2+(1/2:ℝ)^(j+1)) ∧
        z.2 ∈ Ioo 0 θ})
    (hQsub : {z : PParabolic.Space n × ℝ |
        (∀ i, |z.1 i| < 1/2+(1/2:ℝ)^(j+1)) ∧ z.2 ∈ Ioo 0 θ} ⊆ U)
    (hWmeas : AEMeasurable
      (fun z : PParabolic.Space n × ℝ => max (1/2+(1/2:ℝ)^(j+1)-V z) 0)
      (volume.restrict U))
    (hnonneg : ∀ᵐ z ∂(volume.restrict
      {z : PParabolic.Space n × ℝ | (∀ i, |z.1 i| < 1/2+(1/2:ℝ)^(j+1)) ∧
        z.2 ∈ Ioo 0 θ}), 0 ≤ V z) :
    let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
    let kj : ℝ := 1/2+(1/2:ℝ)^(j+1)
    let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
    let Q : Set (PParabolic.Space n × ℝ) :=
      {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo 0 θ}
    let A : Set (PParabolic.Space n × ℝ) := Q ∩ {z | V z < kj}
    let w : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V z) 0
    let μ : Measure (PParabolic.Space n × ℝ) := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ
    let φ : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χ
    ∫⁻ z, ENNReal.ofReal
      (w z^p.val*φ z^(2-p.val)*
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val) ∂μ ≤
      ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) * volume A := by
  let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
  let kj : ℝ := 1/2+(1/2:ℝ)^(j+1)
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
  let Q : Set (PParabolic.Space n × ℝ) :=
    {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo 0 θ}
  let A : Set (PParabolic.Space n × ℝ) := Q ∩ {z | V z < kj}
  let w : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V z) 0
  let μ : Measure (PParabolic.Space n × ℝ) := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ
  let φ : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χ
  have hμ : μ = volume.restrict Q := by
    dsimp [μ,D,Q]
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    congr 1
  have hQsubU : Q ⊆ U := by simpa only [Q,rj] using hQsub
  have hμle : μ ≤ volume.restrict U := by
    rw [hμ]
    exact Measure.restrict_mono hQsubU le_rfl
  have hμac : μ ≪ volume.restrict U := Measure.absolutelyContinuous_of_le hμle
  have hWmeasμ : AEMeasurable w μ := by
    exact hWmeas.mono_ac hμac
  have hlow : NullMeasurableSet {z | 0 < w z} μ :=
    hWmeasμ.nullMeasurableSet_preimage measurableSet_Ioi
  have hAnull : NullMeasurableSet A μ := by
    have hA' : NullMeasurableSet (Q ∩ {z | 0 < w z}) μ :=
      hQmeas.nullMeasurableSet.inter hlow
    have hEq : A = Q ∩ {z | 0 < w z} := by
      ext z
      constructor
      · intro hz
        refine ⟨hz.1,?_⟩
        have hsub : 0 < kj-V z := sub_pos.mpr hz.2
        dsimp [w]
        rw [max_eq_left hsub.le]
        exact hsub
      · rintro ⟨hzQ,hpos⟩
        refine ⟨hzQ,?_⟩
        dsimp [w] at hpos
        by_contra hnot
        have hle : kj ≤ V z := le_of_not_gt hnot
        have hsub : kj-V z ≤ 0 := sub_nonpos.mpr hle
        rw [max_eq_right hsub] at hpos
        exact (lt_irrefl 0) hpos
    rw [hEq]
    exact hA'
  have hAsubQ : A ⊆ Q := Set.inter_subset_left
  have hmass : μ A = volume A := by
    rw [hμ, Measure.restrict_apply' hQmeas, inter_eq_left.mpr hAsubQ]
  have hpointwise : ∀ᵐ z ∂μ,
      ENNReal.ofReal (w z^p.val*φ z^(2-p.val)*
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val) ≤
        A.indicator (fun _ => ENNReal.ofReal
          ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ)))) z := by
    have hnonnegμ : ∀ᵐ z ∂μ, 0 ≤ V z := by
      rw [hμ]
      simpa [Q,rj] using hnonneg
    have hQmem : ∀ᵐ z ∂μ, z ∈ Q := by
      rw [hμ]
      exact ae_restrict_mem hQmeas
    filter_upwards [hQmem, hnonnegμ] with z hzQ hVz
    have hV0 : 0 ≤ V z := hVz
    have hkj : 1/2+(1/2:ℝ)^(j+1) ≤ 1 := by
      have hp : (1/2:ℝ)^(j+1) ≤ 1/2 := by
        rw [pow_succ]
        calc
          (1/2:ℝ)^j * (1/2:ℝ) ≤ 1 * (1/2:ℝ) :=
            mul_le_mul_of_nonneg_right
              (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
          _ = 1/2 := by ring
      change (1/2:ℝ)+(1/2:ℝ)^(j+1) ≤ 1
      linarith
    have hφrange : 0 ≤ φ z ∧ φ z ≤ 1 := by
      change 0 ≤ ζ z.1 * χ z.2 ∧ ζ z.1 * χ z.2 ≤ 1
      constructor
      · exact mul_nonneg (hζrange z.1).1 (hχrange z.2).1
      · calc
          ζ z.1 * χ z.2 ≤ ζ z.1 * 1 :=
            mul_le_mul_of_nonneg_left (hχrange z.2).2 (hζrange z.1).1
          _ = ζ z.1 := mul_one _
          _ ≤ 1 := (hζrange z.1).2
    have hgradζ : ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ z.1‖ ≤
        (64*(n:ℝ))*(2:ℝ)^j := hgrad z.1
    have hgradφ : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ≤
        (64*(n:ℝ))*(2:ℝ)^j := by
      by_cases hdiff : DifferentiableAt ℝ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χ) z
      · rw [dr811_productTest_spatialGradient_of_differentiable hζsmooth hdiff]
        rw [norm_smul, Real.norm_of_nonneg (hχrange z.2).1]
        calc
          χ z.2*‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ z.1‖ ≤
              1*‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ z.1‖ :=
            mul_le_mul_of_nonneg_right (hχrange z.2).2 (norm_nonneg _)
          _ ≤ (64*(n:ℝ))*(2:ℝ)^j := by simpa using hgradζ
      · have hfd := fderiv_zero_of_not_differentiableAt hdiff
        have hvec : (fun i : Fin n => (0:ℝ)) = (0:PParabolic.Space n) := by
          funext i
          rfl
        calc
          _ = 0 := by simp [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,φ,hfd,hvec]
          _ ≤ (64*(n:ℝ))*(2:ℝ)^j := by positivity
    by_cases hlowV : V z < kj
    · have hzA : z ∈ A := by exact ⟨hzQ,hlowV⟩
      rw [Set.indicator_of_mem hzA]
      have hw0 : 0 ≤ w z := le_max_right _ _
      have hw1 : w z ≤ 1 := by
        dsimp [w,kj]
        exact max_le ((sub_le_self _ hV0).trans hkj) (by norm_num)
      have hwp : w z^p.val ≤ 1 := by
        calc
          w z^p.val ≤ (1:ℝ)^p.val :=
            Real.rpow_le_rpow hw0 hw1 p.pos.le
          _ = 1 := Real.one_rpow _
      have hφp : φ z^(2-p.val) ≤ 1 := by
        calc
          φ z^(2-p.val) ≤ (1:ℝ)^(2-p.val) :=
            Real.rpow_le_rpow hφrange.1 hφrange.2 (by linarith)
          _ = 1 := Real.one_rpow _
      have hgradp : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val ≤
          ((64*(n:ℝ))*(2:ℝ)^j)^p.val :=
        Real.rpow_le_rpow (norm_nonneg _) hgradφ p.pos.le
      have hbound :
          w z^p.val*φ z^(2-p.val)*
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val ≤
            (64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ)) := by
        have hK : 0 ≤ (64*(n:ℝ))*(2:ℝ)^j := by positivity
        have hφp0 : 0 ≤ φ z^(2-p.val) := Real.rpow_nonneg hφrange.1 _
        calc
          _ ≤ 1*1*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val := by
            exact mul_le_mul (mul_le_mul hwp hφp hφp0 (by positivity)) le_rfl
              (by positivity) (by positivity)
          _ ≤ 1*1*((64*(n:ℝ))*(2:ℝ)^j)^p.val := by
            gcongr
          _ = (64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ)) := by
            rw [one_mul, one_mul, Real.mul_rpow (by positivity) (by positivity)]
            have hpow : ((2:ℝ)^j)^p.val = (2:ℝ)^(p.val*(j:ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
              rw [mul_comm]
            exact congrArg (fun x : ℝ => (64*(n:ℝ))^p.val*x) hpow
      exact ENNReal.ofReal_le_ofReal hbound
    · have hwzero : w z = 0 := by
        dsimp [w,kj]
        rw [max_eq_right]
        exact sub_nonpos.mpr (le_of_not_gt hlowV)
      have hzA : z ∉ A := by
        intro h
        exact hlowV h.2
      rw [Set.indicator_of_notMem hzA]
      simp [hwzero, Real.zero_rpow (ne_of_gt p.pos)]
  calc
    _ ≤ ∫⁻ z, A.indicator (fun _ => ENNReal.ofReal
        ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ)))) z ∂μ :=
      lintegral_mono_ae hpointwise
    _ = ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) * μ A := by
      rw [lintegral_indicator₀ hAnull]
      simp only [lintegral_const, Measure.restrict_apply_univ]
    _ = ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) * volume A := by
      rw [hmass]

noncomputable def _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant (p : PParabolic.Exponent) (hp2 : p.val < 2) : ℝ :=
  Classical.choose (PParabolic.Regularity.Internal.dr1_lower_truncation_energy p 2
    (max_le_iff.mpr ⟨hp2.le,le_rfl⟩))

/-- The fixed spatial cutoff and initial time ramp are admissible tests for
the local energy inequality, with spatial error supported on the low set. -/
private theorem dr811_step3_claim1_internal {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (hp2 : p.val < 2) (y : PParabolic.Space n) (s R M θ : ℝ) (hR : 0 < R)
    (hM : 0 < M) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hclosed : closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
      Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U)
    (hnonneg : ∀ᵐ z ∂((volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
      (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z)
    (hslice : ∀ᵐ x ∂volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s))
    (hmem : MemLp (fun x => u (x,s)) 1
      (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h,
        eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
      (𝓝[>] 0) (𝓝 0)) :
    let Cp : ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2
    0 < Cp ∧
    let T : ℝ := M^(2-p.val)*R^p.val
    let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s R T
    let U0 : Set (PParabolic.Space n × ℝ) := F ⁻¹' U
    let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u
    let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R T M G
    ∀ j : ℕ,
      let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
      let kj : ℝ := 1/2+(1/2:ℝ)^(j+1)
      let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
      let Qj : Set (PParabolic.Space n × ℝ) :=
        {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo 0 θ}
      let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V0 z < kj}
      let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V0 z) 0
      ∃ ζ : PParabolic.Space n → ℝ, ∃ Lζ : NNReal,
        LipschitzWith Lζ ζ ∧
        (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
        tsupport ζ ⊆ Dj ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
        (∀ ε : ℝ, 0 < ε →
          let χε : ℝ → ℝ := fun t => max 0 (min (t/ε) 1)
          let φ : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χε
          LipschitzWith (Lζ+Real.toNNReal ε⁻¹) φ ∧
          (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
          (∀ t ∈ Icc (0:ℝ) θ,
            tsupport (fun x : PParabolic.Space n => φ (x,t)) ⊆ closure Dj) ∧
          (∀ x, φ (x,0)=0) ∧
          (∀ᵐ t ∂volume.restrict (Ioo 0 θ),
            PParabolic.FunctionSpaces.HasWeakGradientOn Dj (fun x => wj (x,t))
              (fun x i => if V0 (x,t)<kj then -G0 (x,t) i else 0)) ∧
          (essSup (fun t => ∫⁻ x in Dj,
              ENNReal.ofReal (φ (x,t)^2*wj (x,t)^2))
              (volume.restrict (Ioo 0 θ)) +
            ∫⁻ z, ENNReal.ofReal
              (φ z^2 * ‖if V0 z < kj then -G0 z else 0‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal Cp *
              ∫⁻ z, ENNReal.ofReal
                (wj z^p.val*φ z^(2-p.val)*
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val +
                 wj z^2*φ z^(2-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z|)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) ∧
          (∫⁻ z, ENNReal.ofReal
              (wj z^p.val*φ z^(2-p.val)*
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
              volume Aj)) ∧
        ∃ η : PParabolic.Space n → ℝ,
          let rnext : ℝ := 1/2+(1/2:ℝ)^(j+2)
          let rmid : ℝ := rnext + (rj-rnext)*3/4
          let Fj : PParabolic.Space n × ℝ → ℝ := fun z => wj z*η z.1
          let Hj : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
            η z.1 • (if V0 z < kj then -G0 z else 0) +
              wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1
          (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
          ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
          tsupport η ⊆ {x | ∀ i, |x i| < rmid} ∧
          (∀ x, (∀ i, |x i| < rnext) → η x = 1) ∧
          (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport η ⊆ N ∧
            ∀ x ∈ N, ζ x = 1) ∧
          (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ +
            ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
          PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U0 wj
            (fun z => if V0 z < kj then -G0 z else 0) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p {x | ∀ i, |x i| < rmid} 0 θ Fj Hj ∧
          (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
            ∃ f : PParabolic.FunctionSpaces.W10pFunction {x | ∀ i, |x i| < rmid} p.q,
              (fun x => Fj (x,t)) =ᵐ[volume.restrict {x | ∀ i, |x i| < rmid}]
                f.toW1pFunction.toFun ∧
              (fun x => η x • (if V0 (x,t) < kj then -G0 (x,t) else 0) +
                wj (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient η x) =ᵐ[volume.restrict
                  {x | ∀ i, |x i| < rmid}]
                (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x))) := by
  let T : ℝ := M^(2-p.val)*R^p.val
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s R T
  let U0 : Set (PParabolic.Space n × ℝ) := F ⁻¹' U
  let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u
  let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R T M G
  let K0 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  have hstep1 := dr811_step1_claim1 p hn hp2 y s R M θ hR hM hθ hθ1
    U hU u G hu hclosed hnonneg hslice hmem htrace
  rcases hstep1 with ⟨_hopen,hclosure,_hflux,hV0,hnonneg0,_hslice0,
    _hmem0,_hidentity,_htrace0⟩
  let Cp : ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2
  have hchoose := Classical.choose_spec (PParabolic.Regularity.Internal.dr1_lower_truncation_energy p 2
    (max_le_iff.mpr ⟨hp2.le,le_rfl⟩))
  have hCp : 0 < Cp := by simpa [Cp,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant] using hchoose.1
  have hDR1 := hchoose.2
  refine ⟨hCp,?_⟩
  dsimp only
  intro j
  let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
  let kj : ℝ := 1/2+(1/2:ℝ)^(j+1)
  let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
  let Qj : Set (PParabolic.Space n × ℝ) :=
    {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo 0 θ}
  let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V0 z < kj}
  let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V0 z) 0
  have hcut := dr811_step2_cutoffs_of_normalized_data p hn θ hθ hθ1
    U0 _hopen V0 G0 hV0 hclosure j
  obtain ⟨η,ζ,Lη,Lζ,hηlip,hζlip,hηrange,hζrange,hresult⟩ := hcut
  rcases hresult with ⟨hηsmooth,hηcompact,hηsupport,hηplateau,
    hζsmooth,hζcompact,hζsupport,hneighborhood,hgradSum,
    hWraw,hFenergy,hzeroTrace⟩
  have hgradζ : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j := by
    intro x
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hgradSum x)
  have hrjpos : 0 < rj := by dsimp [rj]; positivity
  have hDjopen : IsOpen Dj := by
    dsimp only [Dj]
    rw [← dr811_ball_coordinate_cube (n := n) hrjpos]
    exact Metric.isOpen_ball
  have hDjball : Dj = Metric.ball (0:PParabolic.Space n) rj := by
    dsimp only [Dj]
    exact (dr811_ball_coordinate_cube (n := n) hrjpos).symm
  have hDjcompact : IsCompact (closure Dj) := by
    apply (isCompact_closedBall (0:PParabolic.Space n) rj).of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    have hxball : x ∈ Metric.ball (0:PParabolic.Space n) rj := by
      rw [← hDjball]
      exact hx
    exact Metric.ball_subset_closedBall hxball
  have hQjmeas : MeasurableSet Qj := by
    exact hDjopen.measurableSet.prod isOpen_Ioo.measurableSet
  have hrjle : rj ≤ 1 := by
    have hp : (1/2:ℝ)^(j+1) ≤ 1/2 := by
      rw [pow_succ]
      calc
        (1/2:ℝ)^j*(1/2:ℝ) ≤ 1*(1/2:ℝ) :=
          mul_le_mul_of_nonneg_right
            (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
        _ = 1/2 := by ring
    dsimp [rj]
    linarith
  have hQjsub : Qj ⊆ U0 := by
    intro z hz
    have hzbase : z ∈ {x : PParabolic.Space n | ∀ i, |x i| < 1} ×ˢ Icc (0:ℝ) θ := by
      refine ⟨?_,⟨hz.2.1.le,hz.2.2.le⟩⟩
      intro i
      exact (hz.1 i).trans_le hrjle
    exact hclosure (subset_closure hzbase)
  have hVmeas : AEMeasurable V0 (volume.restrict U0) := hV0.1.1.aemeasurable
  have hWmeas : AEMeasurable (fun z => max (kj-V0 z) 0)
      (volume.restrict U0) := by
    have hsub : AEMeasurable (fun z => kj-V0 z) (volume.restrict U0) :=
      aemeasurable_const.sub hVmeas
    exact hsub.max aemeasurable_const
  have hQjsubK0 : Qj ⊆ ({x : PParabolic.Space n | ∀ i, |x i| < 1} ×ˢ Ioo 0 θ) := by
    intro z hz
    exact ⟨fun i => (hz.1 i).trans_le hrjle,hz.2⟩
  have hnonnegQ : ∀ᵐ z ∂volume.restrict Qj, 0 ≤ V0 z := by
    have hle : volume.restrict Qj ≤
        (volume.restrict K0).prod (volume.restrict (Ioo (0:ℝ) θ)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact Measure.restrict_mono hQjsubK0 le_rfl
    have hnonnegProd : ∀ᵐ z ∂((volume.restrict K0).prod
        (volume.restrict (Ioo (0:ℝ) θ))), 0 ≤ V0 z := hnonneg0
    exact Filter.Eventually.filter_mono (MeasureTheory.ae_mono hle) hnonnegProd
  have hDjsubK0 : Dj ⊆ K0 := by
    intro x hx
    exact fun i => (hx i).trans_le hrjle
  have hDjclosureSub : closure Dj ×ˢ Icc (0:ℝ) θ ⊆ U0 := by
    intro z hz
    apply hclosure
    rw [closure_prod_eq,closure_Icc]
    exact ⟨closure_mono hDjsubK0 hz.1,hz.2⟩
  refine ⟨ζ,Lζ,hζlip,hζrange,hζsmooth,hζcompact,hζsupport,hgradζ,?_,?_⟩
  intro ε hε
  let χ : ℝ → ℝ := dr811_initialTimeRamp ε
  let φ : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χ
  have hχlip := dr811_initialTimeRamp_lipschitz hε
  have hχrange : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1 := fun t =>
    dr811_initialTimeRamp_range hε t
  have hχeq : χ = fun t => max 0 (min (t/ε) 1) := by
    funext t
    rfl
  have hφlip : LipschitzWith (Lζ+Real.toNNReal ε⁻¹) φ := by
    simpa only [φ,χ] using dr811_productTest_lipschitz hζlip hχlip hζrange hχrange
  have hφrange : ∀ z, 0 ≤ φ z ∧ φ z ≤ 1 := by
    intro z
    change 0 ≤ ζ z.1*χ z.2 ∧ ζ z.1*χ z.2 ≤ 1
    constructor
    · exact mul_nonneg (hζrange z.1).1 (hχrange z.2).1
    · calc
        ζ z.1*χ z.2 ≤ ζ z.1*1 :=
          mul_le_mul_of_nonneg_left (hχrange z.2).2 (hζrange z.1).1
        _ = ζ z.1 := mul_one _
        _ ≤ 1 := (hζrange z.1).2
  have hsupport : ∀ t ∈ Icc (0:ℝ) θ,
      tsupport (fun x : PParabolic.Space n => φ (x,t)) ⊆ closure Dj := by
    intro t ht
    apply closure_minimal _ isClosed_closure
    intro x hx
    have hne : ζ x*χ t ≠ 0 := by
      simpa [φ,χ,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest] using hx
    exact subset_closure (hζsupport (subset_tsupport ζ (left_ne_zero_of_mul hne)))
  have hbottom : ∀ x, φ (x,0)=0 := by
    intro x
    simp [φ,χ,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest,dr811_initialTimeRamp]
  have hQjsubDR1 :
      {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < rj} ×ˢ Ioo (0:ℝ) θ ⊆ U0 := by
    rintro z ⟨hx,ht⟩
    apply hQjsub
    refine ⟨?_,ht⟩
    change ∀ i, |z.1 i-(0:PParabolic.Space n) i| < rj at hx
    simpa only [Pi.zero_apply, sub_zero] using hx
  have hsupportDR1 : ∀ t ∈ Icc (0:ℝ) θ,
      tsupport (fun x : PParabolic.Space n => φ (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < rj} := by
    simpa only [Dj, Pi.zero_apply, sub_zero] using hsupport
  have happ := hDR1 n hn U0 _hopen V0 G0 hV0 (0:PParabolic.Space n) rj 0 θ kj
    hrjpos (by linarith [hθ]) hQjsubDR1 φ
    (Lζ+Real.toNNReal ε⁻¹) hφlip hφrange hsupportDR1 hbottom
  have hrealExp : (2:ℝ)-1=1 := by norm_num
  have hnatExp : (2:ℕ)-1=1 := by norm_num
  have hspatial := dr811_spatial_error_integral_bound p hp2 j θ hθ
    U0 V0 ζ χ hζsmooth hζrange hχrange hgradζ hQjmeas hQjsub hWmeas hnonnegQ
  refine ⟨hφlip,hφrange,hsupport,hbottom,?_,?_,?_⟩
  · have hgradD := happ.1 Dj hDjopen hDjcompact 0 θ (by linarith [hθ]) hDjclosureSub
    simpa only [Dj,wj,kj] using hgradD
  · simpa only [Dj,rj,wj,kj,φ,V0,G0,T,hχeq,Pi.zero_apply,sub_zero,
      Real.rpow_natCast,Real.rpow_ofNat,hrealExp,hnatExp,Real.rpow_one,
      pow_one,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant] using happ.2
  · simpa only [Dj,rj,Aj,wj,kj,φ,V0,T,hχeq,Pi.zero_apply,sub_zero] using hspatial
  · refine ⟨η,?_⟩
    refine ⟨hηrange,?_⟩
    refine ⟨hηsmooth,?_⟩
    refine ⟨hηcompact,?_⟩
    refine ⟨(by simpa only [Dj,rj] using hηsupport),?_⟩
    refine ⟨(by simpa only [rj,kj] using hηplateau),?_⟩
    refine ⟨hneighborhood,?_⟩
    refine ⟨hgradSum,?_⟩
    exact ⟨(by simpa only [Dj,rj,kj,wj,V0,T,G0] using hWraw),
      (by simpa only [Dj,rj,kj,wj,V0,T] using hFenergy),
      (by simpa only [Dj,rj,kj,wj,V0,T] using hzeroTrace)⟩

private theorem dr811_ramp_compact_gradient_limit {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : MeasurableSet D) (a b : ℝ) (ha : 0 < a)
    (ζ : PParabolic.Space n → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) :
    Tendsto (fun ε : ℝ => ∫⁻ z in D ×ˢ Icc a b,
      ENNReal.ofReal ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^2 * ‖g z‖^p.val))
      (𝓝[>] 0) (𝓝 (∫⁻ z in D ×ˢ Icc a b,
        ENNReal.ofReal (ζ z.1^2 * ‖g z‖^p.val))) := by
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ha)] with ε hε hεa
  have hεpos : 0 < ε := hε
  have hset : MeasurableSet (D ×ˢ Icc a b) := hD.prod measurableSet_Icc
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hset] with z hz
  have hεt : ε ≤ z.2 := hεa.le.trans hz.2.1
  have hratio : 1 ≤ z.2/ε := (one_le_div hεpos).2 hεt
  simp [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest,dr811_initialTimeRamp,hratio]

private theorem dr811_ramp_compact_slice_limit {n : ℕ}
    (D : Set (PParabolic.Space n)) (a b : ℝ) (ha : 0 < a)
    (ζ : PParabolic.Space n → ℝ) (w : PParabolic.Space n × ℝ → ℝ) :
    Tendsto (fun ε : ℝ => essSup (fun t => ∫⁻ x in D,
      ENNReal.ofReal ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) (x,t))^2 * w (x,t)^2))
      (volume.restrict (Icc a b))) (𝓝[>] 0)
      (𝓝 (essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (ζ x^2 * w (x,t)^2))
        (volume.restrict (Icc a b)))) := by
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ha)] with ε hε hεa
  have hεpos : 0 < ε := hε
  apply essSup_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hεt : ε ≤ t := hεa.le.trans ht.1
  have hratio : 1 ≤ t/ε := (one_le_div hεpos).2 hεt
  simp [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest,dr811_initialTimeRamp,hratio]

private theorem dr811_ramp_cube_gradient_limit {n : ℕ} (p : PParabolic.Exponent)
    (j : ℕ) (ζ : PParabolic.Space n → ℝ) (a b : ℝ) (ha : 0 < a)
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) :
    let k : ℝ := 1/2+(1/2:ℝ)^(j+1)
    let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < k}
    let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if V z < k then -G z else 0
    Tendsto (fun ε : ℝ => ∫⁻ z in D ×ˢ Icc a b,
      ENNReal.ofReal ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^2 * ‖g z‖^p.val))
      (𝓝[>] 0) (𝓝 (∫⁻ z in D ×ˢ Icc a b,
        ENNReal.ofReal (ζ z.1^2 * ‖g z‖^p.val))) := by
  have hk : 0 < 1/2+(1/2:ℝ)^(j+1) := by positivity
  have hopen : IsOpen {x : PParabolic.Space n | ∀ i, |x i| < 1/2+(1/2:ℝ)^(j+1)} := by
    rw [← dr811_ball_coordinate_cube (n := n) hk]
    exact Metric.isOpen_ball
  exact dr811_ramp_compact_gradient_limit p _ hopen.measurableSet a b ha ζ _

private theorem dr811_deficit_unweighted {n : ℕ}
    {D K0 : Set (PParabolic.Space n)} {θ k : ℝ} {V : PParabolic.Space n × ℝ → ℝ}
    (hDsubK0 : D ⊆ K0) (hk : k ≤ 1)
    (hnonneg : ∀ᵐ z ∂((volume.restrict K0).prod
      (volume.restrict (Ioo (0:ℝ) θ))), 0 ≤ V z)
    (hslice : ∀ᵐ x ∂volume.restrict K0, 1 ≤ V (x,0)) :
    LipschitzWith 1 (fun r : ℝ => max (k-r) 0) ∧
    (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
      ∀ᵐ x ∂volume.restrict D,
        0 ≤ max (k-V (x,t)) 0 ∧ max (k-V (x,t)) 0 ≤ 1 ∧
        (max (k-V (x,t)) 0)^2 ≤
          |max (k-V (x,t)) 0-max (k-V (x,0)) 0| ∧
        |max (k-V (x,t)) 0-max (k-V (x,0)) 0| ≤ |V (x,t)-V (x,0)|) := by
  have hbase : LipschitzWith 1 (fun r : ℝ => k-r) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show k-x-(k-y) = -(x-y) by ring, abs_neg]
  have hL : LipschitzWith 1 (fun r : ℝ => max (k-r) 0) := hbase.max_const 0
  refine ⟨hL,?_⟩
  have hswap : ∀ᵐ z ∂((volume.restrict (Ioo (0:ℝ) θ)).prod
      (volume.restrict K0)), 0 ≤ V (z.2,z.1) := by
    exact (Measure.measurePreserving_swap
      (μ := volume.restrict (Ioo (0:ℝ) θ)) (ν := volume.restrict K0)).quasiMeasurePreserving.ae hnonneg
  have hsections := Measure.ae_ae_of_ae_prod hswap
  have hs : ∀ᵐ x ∂volume.restrict D, 1 ≤ V (x,0) :=
    hslice.filter_mono (MeasureTheory.ae_mono (Measure.restrict_mono hDsubK0 le_rfl))
  filter_upwards [hsections] with t ht
  have ht' : ∀ᵐ x ∂volume.restrict D, 0 ≤ V (x,t) :=
    ht.filter_mono (MeasureTheory.ae_mono (Measure.restrict_mono hDsubK0 le_rfl))
  filter_upwards [hs,ht'] with x h0 hpos
  have hzero : max (k-V (x,0)) 0 = 0 := by
    have hkx : k ≤ V (x,0) := hk.trans h0
    simp [max_eq_right (sub_nonpos.mpr hkx)]
  have hw0 : 0 ≤ max (k-V (x,t)) 0 := le_max_right _ _
  have hw1 : max (k-V (x,t)) 0 ≤ 1 := by
    apply max_le
    · exact (sub_le_self _ hpos).trans hk
    · norm_num
  have hsq : (max (k-V (x,t)) 0)^2 ≤ max (k-V (x,t)) 0 := by
    nlinarith [mul_nonneg hw0 (sub_nonneg.mpr hw1)]
  have hdist := hL.dist_le_mul (V (x,t)) (V (x,0))
  refine ⟨hw0,hw1,?_,?_⟩
  · simpa [hzero,abs_of_nonneg hw0] using hsq
  · simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hdist

private theorem dr811_deficit_from_source {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (hp2 : p.val < 2) (y : PParabolic.Space n) (s R M θ : ℝ) (hR : 0 < R)
    (hM : 0 < M) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hclosed : closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
      Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U)
    (hnonneg : ∀ᵐ z ∂((volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
      (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z)
    (hslice : ∀ᵐ x ∂volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s))
    (hmem : MemLp (fun x => u (x,s)) 1
      (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h,
        eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
      (𝓝[>] 0) (𝓝 0)) :
    ∀ j : ℕ,
      let k : ℝ := 1/2+(1/2:ℝ)^(j+1)
      let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < k}
      let V : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R
        (M^(2-p.val)*R^p.val) M u
      LipschitzWith 1 (fun r : ℝ => max (k-r) 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ), ∀ᵐ x ∂volume.restrict D,
        0 ≤ max (k-V (x,t)) 0 ∧ max (k-V (x,t)) 0 ≤ 1 ∧
        (max (k-V (x,t)) 0)^2 ≤ |max (k-V (x,t)) 0-max (k-V (x,0)) 0| ∧
        |max (k-V (x,t)) 0-max (k-V (x,0)) 0| ≤ |V (x,t)-V (x,0)|) := by
  have hstep := dr811_step1_claim1 p hn hp2 y s R M θ hR hM hθ hθ1
    U hU u G hu hclosed hnonneg hslice hmem htrace
  rcases hstep with ⟨_,_,_,_,hnonneg0,hslice0,_⟩
  intro j
  dsimp only
  have hk : 1/2+(1/2:ℝ)^(j+1) ≤ 1 := by
    have hp : (1/2:ℝ)^(j+1) ≤ 1/2 := by
      rw [pow_succ]
      calc
        (1/2:ℝ)^j*(1/2:ℝ) ≤ 1*(1/2:ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
        _ = 1/2 := by ring
    linarith
  have hsub : {x : PParabolic.Space n | ∀ i, |x i| < 1/2+(1/2:ℝ)^(j+1)} ⊆
      {x : PParabolic.Space n | ∀ i, |x i| < (1:ℝ)} := by
    intro x hx i
    exact (hx i).trans_le hk
  exact dr811_deficit_unweighted hsub hk hnonneg0 hslice0

private theorem dr811_step3_claim1_prior {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (hp2 : p.val < 2) (y : PParabolic.Space n) (s R M θ : ℝ) (hR : 0 < R)
    (hM : 0 < M) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hclosed : closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
      Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U)
    (hnonneg : ∀ᵐ z ∂((volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
      (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z)
    (hslice : ∀ᵐ x ∂volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s))
    (hmem : MemLp (fun x => u (x,s)) 1
      (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h,
        eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
      (𝓝[>] 0) (𝓝 0)) :
    let Cp : ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2
    0 < Cp ∧
    let T : ℝ := M^(2-p.val)*R^p.val
    let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s R T
    let U0 : Set (PParabolic.Space n × ℝ) := F ⁻¹' U
    let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u
    let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R T M G
    ∀ j : ℕ,
      let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
      let kj : ℝ := 1/2+(1/2:ℝ)^(j+1)
      let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
      let Qj : Set (PParabolic.Space n × ℝ) :=
        {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo 0 θ}
      let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V0 z < kj}
      let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V0 z) 0
      ∃ ζ : PParabolic.Space n → ℝ, ∃ Lζ : NNReal,
        LipschitzWith Lζ ζ ∧
        (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
        tsupport ζ ⊆ Dj ∧
        (∀ (ε t : ℝ), 0 < ε →
          HasCompactSupport (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ
            (fun τ => max 0 (min (τ/ε) 1)) (x,t)) ∧
          tsupport (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ
            (fun τ => max 0 (min (τ/ε) 1)) (x,t)) ⊆ Dj) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
        (∀ ε : ℝ, 0 < ε →
          let χε : ℝ → ℝ := fun t => max 0 (min (t/ε) 1)
          let φ : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χε
          LipschitzWith (Lζ+Real.toNNReal ε⁻¹) φ ∧
          (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
          (∀ t ∈ Icc (0:ℝ) θ,
            tsupport (fun x : PParabolic.Space n => φ (x,t)) ⊆ closure Dj) ∧
          (∀ x, φ (x,0)=0) ∧
          (∀ᵐ t ∂volume.restrict (Ioo 0 θ),
            PParabolic.FunctionSpaces.HasWeakGradientOn Dj (fun x => wj (x,t))
              (fun x i => if V0 (x,t)<kj then -G0 (x,t) i else 0)) ∧
          (essSup (fun t => ∫⁻ x in Dj,
              ENNReal.ofReal (φ (x,t)^2*wj (x,t)^2))
              (volume.restrict (Ioo 0 θ)) +
            ∫⁻ z, ENNReal.ofReal
              (φ z^2 * ‖if V0 z < kj then -G0 z else 0‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal Cp *
              ∫⁻ z, ENNReal.ofReal
                (wj z^p.val*φ z^(2-p.val)*
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val +
                 wj z^2*φ z^(2-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z|)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) ∧
          (∫⁻ z, ENNReal.ofReal
              (wj z^p.val*φ z^(2-p.val)*
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
              volume Aj)) ∧
        ∃ η : PParabolic.Space n → ℝ,
          let rnext : ℝ := 1/2+(1/2:ℝ)^(j+2)
          let rmid : ℝ := rnext + (rj-rnext)*3/4
          let Fj : PParabolic.Space n × ℝ → ℝ := fun z => wj z*η z.1
          let Hj : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
            η z.1 • (if V0 z < kj then -G0 z else 0) +
              wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1
          (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
          ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
          tsupport η ⊆ {x | ∀ i, |x i| < rmid} ∧
          (∀ x, (∀ i, |x i| < rnext) → η x = 1) ∧
          (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport η ⊆ N ∧
            ∀ x ∈ N, ζ x = 1) ∧
          (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ +
            ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
          PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U0 wj
            (fun z => if V0 z < kj then -G0 z else 0) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p {x | ∀ i, |x i| < rmid} 0 θ Fj Hj ∧
          (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
            ∃ f : PParabolic.FunctionSpaces.W10pFunction {x | ∀ i, |x i| < rmid} p.q,
              (fun x => Fj (x,t)) =ᵐ[volume.restrict {x | ∀ i, |x i| < rmid}]
                f.toW1pFunction.toFun ∧
              (fun x => η x • (if V0 (x,t) < kj then -G0 (x,t) else 0) +
                wj (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient η x) =ᵐ[volume.restrict
                  {x | ∀ i, |x i| < rmid}]
                (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x))) := by
  have h := dr811_step3_claim1_internal p hn hp2 y s R M θ hR hM hθ hθ1
    U hU u G hu hclosed hnonneg hslice hmem htrace
  rcases h with ⟨hCp,hdata⟩
  refine ⟨hCp,?_⟩
  dsimp only
  intro j
  obtain ⟨ζ,Lζ,hLip,hRange,hSmooth,hCompact,hSupport,hrest⟩ := hdata j
  refine ⟨ζ,Lζ,hLip,hRange,hSmooth,hCompact,hSupport,?_,hrest⟩
  intro ε t _hε
  have hprod : (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ
      (fun τ => max 0 (min (τ/ε) 1)) (x,t)) =
      ζ * (fun _ => max 0 (min (t/ε) 1)) := by
    funext x
    rfl
  rw [hprod]
  exact ⟨hCompact.mul_right,tsupport_mul_subset_left.trans hSupport⟩

private theorem dr811_step3_claim1_fixed {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (hp2 : p.val < 2) (y : PParabolic.Space n) (s R M θ : ℝ) (hR : 0 < R)
    (hM : 0 < M) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hclosed : closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
      Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U)
    (hnonneg : ∀ᵐ z ∂((volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
      (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z)
    (hslice : ∀ᵐ x ∂volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s))
    (hmem : MemLp (fun x => u (x,s)) 1
      (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h,
        eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
      (𝓝[>] 0) (𝓝 0))
    (ηseq ζseq : ℕ → PParabolic.Space n → ℝ) (Lηseq Lζseq : ℕ → NNReal)
    (hgeom :
    ∀ j : ℕ,
      let rj : ℝ := 1/2 + (1/2:ℝ)^(j+1);
      let η := ηseq j;
      let ζ := ζseq j;
      let rnext : ℝ := 1/2 + (1/2:ℝ)^(j+2);
      let rmid : ℝ := rnext + (rj-rnext)*3/4;
      let Lη := Lηseq j;
      let Lζ := Lζseq j;
        LipschitzWith Lη η ∧ LipschitzWith Lζ ζ ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ {x | ∀ i, |x i| < rmid} ∧
        (∀ x, (∀ i, |x i| < rnext) → η x = 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
        tsupport ζ ⊆ {x | ∀ i, |x i| < rj} ∧
        (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport η ⊆ N ∧
          ∀ x ∈ N, ζ x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ + ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤
          (64*(n:ℝ))*(2:ℝ)^j)) :
    let Cp : ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2
    0 < Cp ∧
    let T : ℝ := M^(2-p.val)*R^p.val
    let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s R T
    let U0 : Set (PParabolic.Space n × ℝ) := F ⁻¹' U
    let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u
    let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R T M G
    ∀ j : ℕ,
      let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
      let kj : ℝ := 1/2+(1/2:ℝ)^(j+1)
      let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
      let Qj : Set (PParabolic.Space n × ℝ) :=
        {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo 0 θ}
      let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V0 z < kj}
      let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V0 z) 0
      let ζ := ζseq j;
      let Lζ := Lζseq j;
        LipschitzWith Lζ ζ ∧
        (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
        tsupport ζ ⊆ Dj ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
        (∀ ε : ℝ, 0 < ε →
          let χε : ℝ → ℝ := fun t => max 0 (min (t/ε) 1)
          let φ : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χε
          LipschitzWith (Lζ+Real.toNNReal ε⁻¹) φ ∧
          (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
          (∀ t ∈ Icc (0:ℝ) θ,
            tsupport (fun x : PParabolic.Space n => φ (x,t)) ⊆ closure Dj) ∧
          (∀ x, φ (x,0)=0) ∧
          (∀ᵐ t ∂volume.restrict (Ioo 0 θ),
            PParabolic.FunctionSpaces.HasWeakGradientOn Dj (fun x => wj (x,t))
              (fun x i => if V0 (x,t)<kj then -G0 (x,t) i else 0)) ∧
          (essSup (fun t => ∫⁻ x in Dj,
              ENNReal.ofReal (φ (x,t)^2*wj (x,t)^2))
              (volume.restrict (Ioo 0 θ)) +
            ∫⁻ z, ENNReal.ofReal
              (φ z^2 * ‖if V0 z < kj then -G0 z else 0‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal Cp *
              ∫⁻ z, ENNReal.ofReal
                (wj z^p.val*φ z^(2-p.val)*
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val +
                 wj z^2*φ z^(2-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z|)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) ∧
          (∫⁻ z, ENNReal.ofReal
              (wj z^p.val*φ z^(2-p.val)*
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
              volume Aj)) ∧
        let η := ηseq j;
          let rnext : ℝ := 1/2+(1/2:ℝ)^(j+2)
          let rmid : ℝ := rnext + (rj-rnext)*3/4
          let Fj : PParabolic.Space n × ℝ → ℝ := fun z => wj z*η z.1
          let Hj : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
            η z.1 • (if V0 z < kj then -G0 z else 0) +
              wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1
          (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
          ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
          tsupport η ⊆ {x | ∀ i, |x i| < rmid} ∧
          (∀ x, (∀ i, |x i| < rnext) → η x = 1) ∧
          (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport η ⊆ N ∧
            ∀ x ∈ N, ζ x = 1) ∧
          (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ +
            ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
          PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U0 wj
            (fun z => if V0 z < kj then -G0 z else 0) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p {x | ∀ i, |x i| < rmid} 0 θ Fj Hj ∧
          (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
            ∃ f : PParabolic.FunctionSpaces.W10pFunction {x | ∀ i, |x i| < rmid} p.q,
              (fun x => Fj (x,t)) =ᵐ[volume.restrict {x | ∀ i, |x i| < rmid}]
                f.toW1pFunction.toFun ∧
              (fun x => η x • (if V0 (x,t) < kj then -G0 (x,t) else 0) +
                wj (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient η x) =ᵐ[volume.restrict
                  {x | ∀ i, |x i| < rmid}]
                (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x))) := by
  let T : ℝ := M^(2-p.val)*R^p.val
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s R T
  let U0 : Set (PParabolic.Space n × ℝ) := F ⁻¹' U
  let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u
  let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R T M G
  let K0 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  have hstep1 := dr811_step1_claim1 p hn hp2 y s R M θ hR hM hθ hθ1
    U hU u G hu hclosed hnonneg hslice hmem htrace
  rcases hstep1 with ⟨_hopen,hclosure,_hflux,hV0,hnonneg0,_hslice0,
    _hmem0,_hidentity,_htrace0⟩
  let Cp : ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2
  have hchoose := Classical.choose_spec (PParabolic.Regularity.Internal.dr1_lower_truncation_energy p 2
    (max_le_iff.mpr ⟨hp2.le,le_rfl⟩))
  have hCp : 0 < Cp := by simpa [Cp,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant] using hchoose.1
  have hDR1 := hchoose.2
  refine ⟨hCp,?_⟩
  dsimp only
  intro j
  let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
  let kj : ℝ := 1/2+(1/2:ℝ)^(j+1)
  let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
  let Qj : Set (PParabolic.Space n × ℝ) :=
    {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo 0 θ}
  let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V0 z < kj}
  let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V0 z) 0
  let η := ηseq j
  let ζ := ζseq j
  let Lη := Lηseq j
  let Lζ := Lζseq j
  have hg := hgeom j
  dsimp only at hg
  rcases hg with ⟨hηlip,hζlip,hηrange,hζrange,hηsmooth,hηcompact,
    hηsupport,hηplateau,hζsmooth,hζcompact,hζsupport,hneighborhood,hgradSum⟩
  have hcut := dr811_fixed_cutoff_energy p θ hθ U0 V0 G0 hV0 hclosure j η
    hηsmooth hηcompact hηsupport
  rcases hcut with ⟨hWraw,hFenergy,hzeroTrace⟩
  have hgradζ : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j := by
    intro x
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hgradSum x)
  have hrjpos : 0 < rj := by dsimp [rj]; positivity
  have hDjopen : IsOpen Dj := by
    dsimp only [Dj]
    rw [← dr811_ball_coordinate_cube (n := n) hrjpos]
    exact Metric.isOpen_ball
  have hDjball : Dj = Metric.ball (0:PParabolic.Space n) rj := by
    dsimp only [Dj]
    exact (dr811_ball_coordinate_cube (n := n) hrjpos).symm
  have hDjcompact : IsCompact (closure Dj) := by
    apply (isCompact_closedBall (0:PParabolic.Space n) rj).of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    have hxball : x ∈ Metric.ball (0:PParabolic.Space n) rj := by
      rw [← hDjball]
      exact hx
    exact Metric.ball_subset_closedBall hxball
  have hQjmeas : MeasurableSet Qj := by
    exact hDjopen.measurableSet.prod isOpen_Ioo.measurableSet
  have hrjle : rj ≤ 1 := by
    have hp : (1/2:ℝ)^(j+1) ≤ 1/2 := by
      rw [pow_succ]
      calc
        (1/2:ℝ)^j*(1/2:ℝ) ≤ 1*(1/2:ℝ) :=
          mul_le_mul_of_nonneg_right
            (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
        _ = 1/2 := by ring
    dsimp [rj]
    linarith
  have hQjsub : Qj ⊆ U0 := by
    intro z hz
    have hzbase : z ∈ {x : PParabolic.Space n | ∀ i, |x i| < 1} ×ˢ Icc (0:ℝ) θ := by
      refine ⟨?_,⟨hz.2.1.le,hz.2.2.le⟩⟩
      intro i
      exact (hz.1 i).trans_le hrjle
    exact hclosure (subset_closure hzbase)
  have hVmeas : AEMeasurable V0 (volume.restrict U0) := hV0.1.1.aemeasurable
  have hWmeas : AEMeasurable (fun z => max (kj-V0 z) 0)
      (volume.restrict U0) := by
    have hsub : AEMeasurable (fun z => kj-V0 z) (volume.restrict U0) :=
      aemeasurable_const.sub hVmeas
    exact hsub.max aemeasurable_const
  have hQjsubK0 : Qj ⊆ ({x : PParabolic.Space n | ∀ i, |x i| < 1} ×ˢ Ioo 0 θ) := by
    intro z hz
    exact ⟨fun i => (hz.1 i).trans_le hrjle,hz.2⟩
  have hnonnegQ : ∀ᵐ z ∂volume.restrict Qj, 0 ≤ V0 z := by
    have hle : volume.restrict Qj ≤
        (volume.restrict K0).prod (volume.restrict (Ioo (0:ℝ) θ)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact Measure.restrict_mono hQjsubK0 le_rfl
    have hnonnegProd : ∀ᵐ z ∂((volume.restrict K0).prod
        (volume.restrict (Ioo (0:ℝ) θ))), 0 ≤ V0 z := hnonneg0
    exact Filter.Eventually.filter_mono (MeasureTheory.ae_mono hle) hnonnegProd
  have hDjsubK0 : Dj ⊆ K0 := by
    intro x hx
    exact fun i => (hx i).trans_le hrjle
  have hDjclosureSub : closure Dj ×ˢ Icc (0:ℝ) θ ⊆ U0 := by
    intro z hz
    apply hclosure
    rw [closure_prod_eq,closure_Icc]
    exact ⟨closure_mono hDjsubK0 hz.1,hz.2⟩
  refine ⟨hζlip,hζrange,hζsmooth,hζcompact,hζsupport,hgradζ,?_,?_⟩
  intro ε hε
  let χ : ℝ → ℝ := dr811_initialTimeRamp ε
  let φ : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χ
  have hχlip := dr811_initialTimeRamp_lipschitz hε
  have hχrange : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1 := fun t =>
    dr811_initialTimeRamp_range hε t
  have hχeq : χ = fun t => max 0 (min (t/ε) 1) := by
    funext t
    rfl
  have hφlip : LipschitzWith (Lζ+Real.toNNReal ε⁻¹) φ := by
    simpa only [φ,χ] using dr811_productTest_lipschitz hζlip hχlip hζrange hχrange
  have hφrange : ∀ z, 0 ≤ φ z ∧ φ z ≤ 1 := by
    intro z
    change 0 ≤ ζ z.1*χ z.2 ∧ ζ z.1*χ z.2 ≤ 1
    constructor
    · exact mul_nonneg (hζrange z.1).1 (hχrange z.2).1
    · calc
        ζ z.1*χ z.2 ≤ ζ z.1*1 :=
          mul_le_mul_of_nonneg_left (hχrange z.2).2 (hζrange z.1).1
        _ = ζ z.1 := mul_one _
        _ ≤ 1 := (hζrange z.1).2
  have hsupport : ∀ t ∈ Icc (0:ℝ) θ,
      tsupport (fun x : PParabolic.Space n => φ (x,t)) ⊆ closure Dj := by
    intro t ht
    apply closure_minimal _ isClosed_closure
    intro x hx
    have hne : ζ x*χ t ≠ 0 := by
      simpa [φ,χ,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest] using hx
    exact subset_closure (hζsupport (subset_tsupport ζ (left_ne_zero_of_mul hne)))
  have hbottom : ∀ x, φ (x,0)=0 := by
    intro x
    simp [φ,χ,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest,dr811_initialTimeRamp]
  have hQjsubDR1 :
      {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < rj} ×ˢ Ioo (0:ℝ) θ ⊆ U0 := by
    rintro z ⟨hx,ht⟩
    apply hQjsub
    refine ⟨?_,ht⟩
    change ∀ i, |z.1 i-(0:PParabolic.Space n) i| < rj at hx
    simpa only [Pi.zero_apply, sub_zero] using hx
  have hsupportDR1 : ∀ t ∈ Icc (0:ℝ) θ,
      tsupport (fun x : PParabolic.Space n => φ (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < rj} := by
    simpa only [Dj, Pi.zero_apply, sub_zero] using hsupport
  have happ := hDR1 n hn U0 _hopen V0 G0 hV0 (0:PParabolic.Space n) rj 0 θ kj
    hrjpos (by linarith [hθ]) hQjsubDR1 φ
    (Lζ+Real.toNNReal ε⁻¹) hφlip hφrange hsupportDR1 hbottom
  have hrealExp : (2:ℝ)-1=1 := by norm_num
  have hnatExp : (2:ℕ)-1=1 := by norm_num
  have hspatial := dr811_spatial_error_integral_bound p hp2 j θ hθ
    U0 V0 ζ χ hζsmooth hζrange hχrange hgradζ hQjmeas hQjsub hWmeas hnonnegQ
  refine ⟨hφlip,hφrange,hsupport,hbottom,?_,?_,?_⟩
  · have hgradD := happ.1 Dj hDjopen hDjcompact 0 θ (by linarith [hθ]) hDjclosureSub
    simpa only [Dj,wj,kj] using hgradD
  · simpa only [Dj,rj,wj,kj,φ,V0,G0,T,hχeq,Pi.zero_apply,sub_zero,
      Real.rpow_natCast,Real.rpow_ofNat,hrealExp,hnatExp,Real.rpow_one,
      pow_one,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant] using happ.2
  · simpa only [Dj,rj,Aj,wj,kj,φ,V0,T,hχeq,Pi.zero_apply,sub_zero] using hspatial
  · refine ⟨hηrange,?_⟩
    refine ⟨hηsmooth,?_⟩
    refine ⟨hηcompact,?_⟩
    refine ⟨(by simpa only [Dj,rj] using hηsupport),?_⟩
    refine ⟨(by simpa only [rj,kj] using hηplateau),?_⟩
    refine ⟨hneighborhood,?_⟩
    refine ⟨hgradSum,?_⟩
    exact ⟨(by simpa only [Dj,rj,kj,wj,V0,T,G0] using hWraw),
      (by simpa only [Dj,rj,kj,wj,V0,T] using hFenergy),
      (by simpa only [Dj,rj,kj,wj,V0,T] using hzeroTrace)⟩

private theorem dr811_ramp_time_error_tendsto {n : ℕ}
    {D K0 : Set (PParabolic.Space n)} {θ k : ℝ} {ζ : PParabolic.Space n → ℝ}
    {V : PParabolic.Space n × ℝ → ℝ}
    (hDsubK0 : D ⊆ K0) (hk : k ≤ 1) (hθ : 0 < θ)
    (hζrange : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (hnonneg : ∀ᵐ z ∂((volume.restrict K0).prod
      (volume.restrict (Ioo (0:ℝ) θ))), 0 ≤ V z)
    (hslice : ∀ᵐ x ∂volume.restrict K0, 1 ≤ V (x,0))
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ t in Ioo 0 h,
        eLpNorm (fun x => V (x,t)-V (x,0)) 1 (volume.restrict K0))
      (𝓝[>] 0) (𝓝 0)) :
    (∀ᵐ x ∂volume.restrict D, max (k-V (x,0)) 0 = 0) ∧
    (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
      ∀ᵐ x ∂volume.restrict D,
        (max (k-V (x,t)) 0)^2 * ζ x^2 ≤ |V (x,t)-V (x,0)|) ∧
    (∀ ε : ℝ, 0 < ε → ε < θ →
      ENNReal.ofReal ε⁻¹ *
        ∫⁻ t in Ioo 0 ε, ∫⁻ x in D,
          ENNReal.ofReal ((max (k-V (x,t)) 0)^2 * ζ x^2) ≤
      ENNReal.ofReal ε⁻¹ *
        ∫⁻ t in Ioo 0 ε,
          eLpNorm (fun x => V (x,t)-V (x,0)) 1 (volume.restrict K0)) ∧
    Tendsto (fun ε : ℝ => ENNReal.ofReal ε⁻¹ *
      ∫⁻ t in Ioo 0 ε, ∫⁻ x in D,
        ENNReal.ofReal ((max (k-V (x,t)) 0)^2 * ζ x^2))
      (𝓝[>] 0) (𝓝 0) := by
  let μx : Measure (PParabolic.Space n) := volume.restrict K0
  let μt : Measure ℝ := volume.restrict (Ioo (0:ℝ) θ)
  have hnonnegSwap : ∀ᵐ z ∂(μt.prod μx), 0 ≤ V (z.2,z.1) := by
    exact (Measure.measurePreserving_swap (μ := μt) (ν := μx)).quasiMeasurePreserving.ae
      hnonneg
  have hnonnegSections : ∀ᵐ t ∂μt, ∀ᵐ x ∂μx, 0 ≤ V (x,t) :=
    Measure.ae_ae_of_ae_prod hnonnegSwap
  have hsliceD : ∀ᵐ x ∂volume.restrict D, 1 ≤ V (x,0) := by
    exact hslice.filter_mono
      (MeasureTheory.ae_mono (Measure.restrict_mono hDsubK0 le_rfl))
  have hzero : ∀ᵐ x ∂volume.restrict D, max (k-V (x,0)) 0 = 0 := by
    filter_upwards [hsliceD] with x hx
    have hkx : k ≤ V (x,0) := hk.trans hx
    simp [max_eq_right (sub_nonpos.mpr hkx)]
  have hnonnegD (t : ℝ) (ht : ∀ᵐ x ∂μx, 0 ≤ V (x,t)) :
      ∀ᵐ x ∂volume.restrict D, 0 ≤ V (x,t) := by
    exact ht.filter_mono
      (MeasureTheory.ae_mono (Measure.restrict_mono hDsubK0 le_rfl))
  have hpointwise (t : ℝ) (ht : ∀ᵐ x ∂μx, 0 ≤ V (x,t)) :
      ∀ᵐ x ∂volume.restrict D,
        (max (k-V (x,t)) 0)^2 * ζ x^2 ≤ |V (x,t)-V (x,0)| := by
    filter_upwards [hsliceD, hnonnegD t ht] with x hx0 hxt
    have hk0 : k ≤ V (x,0) := hk.trans hx0
    have hw0 : 0 ≤ max (k-V (x,t)) 0 := le_max_right _ _
    have hw1 : max (k-V (x,t)) 0 ≤ 1 := by
      apply max_le
      · calc
          k-V (x,t) ≤ k := sub_le_self _ hxt
          _ ≤ 1 := hk
      · norm_num
    have hζ0 : 0 ≤ ζ x := (hζrange x).1
    have hζ1 : ζ x ≤ 1 := (hζrange x).2
    have h1w : 0 ≤ 1-max (k-V (x,t)) 0 := by linarith [hw1]
    have h1ζ : 0 ≤ 1-ζ x := by linarith [hζ1]
    have hwSq : (max (k-V (x,t)) 0)^2 ≤ max (k-V (x,t)) 0 := by
      nlinarith [mul_nonneg hw0 h1w]
    have hζSq : ζ x^2 ≤ 1 := by nlinarith [mul_nonneg hζ0 h1ζ]
    have hprod :
        (max (k-V (x,t)) 0)^2 * ζ x^2 ≤ max (k-V (x,t)) 0 := by
      calc
        _ ≤ (max (k-V (x,t)) 0)^2 * 1 :=
          mul_le_mul_of_nonneg_left hζSq (sq_nonneg _)
        _ = (max (k-V (x,t)) 0)^2 := by ring
        _ ≤ max (k-V (x,t)) 0 := hwSq
    have hdiff : max (k-V (x,t)) 0 ≤ |V (x,t)-V (x,0)| := by
      apply max_le
      · calc
          k-V (x,t) ≤ V (x,0)-V (x,t) := sub_le_sub_right hk0 _
          _ = -(V (x,t)-V (x,0)) := by ring
          _ ≤ |V (x,t)-V (x,0)| := by
            simpa only [abs_neg] using le_abs_self (-(V (x,t)-V (x,0)))
      · exact abs_nonneg _
    exact hprod.trans hdiff
  have hspaceBound (t : ℝ) (ht : ∀ᵐ x ∂μx, 0 ≤ V (x,t)) :
      (∫⁻ x in D, ENNReal.ofReal
        ((max (k-V (x,t)) 0)^2 * ζ x^2)) ≤
        eLpNorm (fun x => V (x,t)-V (x,0)) 1 μx := by
    have hpoint : ∀ᵐ x ∂volume.restrict D,
        ENNReal.ofReal ((max (k-V (x,t)) 0)^2 * ζ x^2) ≤
          ‖V (x,t)-V (x,0)‖ₑ := by
      filter_upwards [hsliceD,hnonnegD t ht] with x hx0 hxt
      have hk0 : k ≤ V (x,0) := hk.trans hx0
      have hw0 : 0 ≤ max (k-V (x,t)) 0 := le_max_right _ _
      have hw1 : max (k-V (x,t)) 0 ≤ 1 := by
        apply max_le
        · calc
            k-V (x,t) ≤ k := sub_le_self _ hxt
            _ ≤ 1 := hk
        · norm_num
      have hζ0 : 0 ≤ ζ x := (hζrange x).1
      have hζ1 : ζ x ≤ 1 := (hζrange x).2
      have h1w : 0 ≤ 1-max (k-V (x,t)) 0 := by linarith [hw1]
      have h1ζ : 0 ≤ 1-ζ x := by linarith [hζ1]
      have hwSq : (max (k-V (x,t)) 0)^2 ≤ max (k-V (x,t)) 0 := by
        nlinarith [mul_nonneg hw0 h1w]
      have hζSq : ζ x^2 ≤ 1 := by
        nlinarith [mul_nonneg hζ0 h1ζ]
      have hprod :
          (max (k-V (x,t)) 0)^2 * ζ x^2 ≤ max (k-V (x,t)) 0 := by
        calc
          _ ≤ (max (k-V (x,t)) 0)^2 * 1 :=
            mul_le_mul_of_nonneg_left hζSq (sq_nonneg _)
          _ = (max (k-V (x,t)) 0)^2 := by ring
          _ ≤ max (k-V (x,t)) 0 := hwSq
      have hdiff : max (k-V (x,t)) 0 ≤ |V (x,t)-V (x,0)| := by
        apply max_le
        · calc
            k-V (x,t) ≤ V (x,0)-V (x,t) := sub_le_sub_right hk0 _
            _ = -(V (x,t)-V (x,0)) := by ring
            _ ≤ |V (x,t)-V (x,0)| := by
              simpa only [abs_neg] using le_abs_self (-(V (x,t)-V (x,0)))
        · exact abs_nonneg _
      have hreal := ENNReal.ofReal_le_ofReal (hprod.trans hdiff)
      simpa only [Real.enorm_eq_ofReal_abs] using hreal
    calc
      _ ≤ ∫⁻ x in D, ‖V (x,t)-V (x,0)‖ₑ := lintegral_mono_ae hpoint
      _ ≤ ∫⁻ x in K0, ‖V (x,t)-V (x,0)‖ₑ := lintegral_mono_set hDsubK0
      _ = eLpNorm (fun x => V (x,t)-V (x,0)) 1 μx := by
        rw [eLpNorm_one_eq_lintegral_enorm]
  have hsections : ∀ᵐ t ∂μt,
      (∫⁻ x in D, ENNReal.ofReal
        ((max (k-V (x,t)) 0)^2 * ζ x^2)) ≤
        eLpNorm (fun x => V (x,t)-V (x,0)) 1 μx := by
    filter_upwards [hnonnegSections] with t ht
    exact hspaceBound t ht
  have hbound (ε : ℝ) (hε : 0 < ε) (hεθ : ε < θ) :
      ENNReal.ofReal ε⁻¹ *
        ∫⁻ t in Ioo 0 ε, ∫⁻ x in D,
          ENNReal.ofReal ((max (k-V (x,t)) 0)^2 * ζ x^2) ≤
      ENNReal.ofReal ε⁻¹ *
        ∫⁻ t in Ioo 0 ε,
          eLpNorm (fun x => V (x,t)-V (x,0)) 1 μx := by
    have hI : Ioo (0:ℝ) ε ⊆ Ioo 0 θ := by
      intro t ht
      exact ⟨ht.1,ht.2.trans hεθ⟩
    have hsectionsε : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) ε),
        (∫⁻ x in D, ENNReal.ofReal
          ((max (k-V (x,t)) 0)^2 * ζ x^2)) ≤
          eLpNorm (fun x => V (x,t)-V (x,0)) 1 μx := by
      exact hsections.filter_mono
        (MeasureTheory.ae_mono (Measure.restrict_mono hI le_rfl))
    have htime := lintegral_mono_ae hsectionsε
    calc
      _ ≤ ENNReal.ofReal ε⁻¹ *
          ∫⁻ t in Ioo 0 ε, eLpNorm (fun x => V (x,t)-V (x,0)) 1 μx := by
        gcongr
      _ = _ := rfl
  have hevent : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < θ := by
    exact (eventually_lt_nhds hθ).filter_mono nhdsWithin_le_nhds
  let err : ℝ → ℝ≥0∞ := fun ε => ENNReal.ofReal ε⁻¹ *
    ∫⁻ t in Ioo 0 ε, ∫⁻ x in D,
      ENNReal.ofReal ((max (k-V (x,t)) 0)^2 * ζ x^2)
  let clippedErr : ℝ → ℝ≥0∞ := fun ε =>
    if 0 < ε ∧ ε < θ then err ε else 0
  have hupper (ε : ℝ) : clippedErr ε ≤
      ENNReal.ofReal ε⁻¹ *
        ∫⁻ t in Ioo 0 ε,
          eLpNorm (fun x => V (x,t)-V (x,0)) 1 μx := by
    by_cases hε : 0 < ε ∧ ε < θ
    · simpa [clippedErr,err,hε] using hbound ε hε.1 hε.2
    · simp only [clippedErr, if_neg hε]
      exact bot_le
  have hclipped : Tendsto clippedErr (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htrace
      (fun _ => bot_le) hupper
  have heq : clippedErr =ᶠ[𝓝[>] 0] err := by
    filter_upwards [self_mem_nhdsWithin,hevent] with ε hε hεθ
    have hε0 : 0 < ε := hε
    simp [clippedErr,hε0,hεθ]
  refine ⟨hzero, ?_, ?_, hclipped.congr' heq⟩
  · filter_upwards [hnonnegSections] with t ht
    exact hpointwise t ht
  · intro ε hε hεθ
    exact hbound ε hε hεθ

/-- The initial-ramp time error tends to zero on the normalized data, with
the actual right L¹ trace and full-slice lower bound. -/
private theorem dr811_initial_ramp_time_error_tendsto_source {n : ℕ}
    (p : PParabolic.Exponent) (hn : 1 ≤ n) (hp2 : p.val < 2)
    (y : PParabolic.Space n) (s R M θ : ℝ) (hR : 0 < R) (hM : 0 < M)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hclosed : closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
      Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U)
    (hnonneg : ∀ᵐ z ∂((volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
      (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z)
    (hslice : ∀ᵐ x ∂volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s))
    (hmem : MemLp (fun x => u (x,s)) 1
      (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h,
        eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
      (𝓝[>] 0) (𝓝 0)) :
    ∀ j : ℕ, ∀ ζ : PParabolic.Space n → ℝ, (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) →
      (∀ᵐ x ∂volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i| < 1/2+(1/2:ℝ)^(j+1)},
        max (1/2+(1/2:ℝ)^(j+1) -
          PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R (M^(2-p.val)*R^p.val) M u (x,0)) 0 = 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
        ∀ᵐ x ∂volume.restrict
          {x : PParabolic.Space n | ∀ i, |x i| < 1/2+(1/2:ℝ)^(j+1)},
          (max (1/2+(1/2:ℝ)^(j+1) -
            PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R (M^(2-p.val)*R^p.val) M u (x,t)) 0)^2 * ζ x^2 ≤
            |PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R (M^(2-p.val)*R^p.val) M u (x,t) -
              PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R (M^(2-p.val)*R^p.val) M u (x,0)|) ∧
      (∀ ε : ℝ, 0 < ε → ε < θ →
        ENNReal.ofReal ε⁻¹ *
          ∫⁻ t in Ioo 0 ε, ∫⁻ x in
            {x : PParabolic.Space n | ∀ i, |x i| < 1/2+(1/2:ℝ)^(j+1)},
            ENNReal.ofReal ((max (1/2+(1/2:ℝ)^(j+1) -
              PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R (M^(2-p.val)*R^p.val) M u (x,t)) 0)^2 * ζ x^2) ≤
        ENNReal.ofReal ε⁻¹ *
          ∫⁻ t in Ioo 0 ε,
            eLpNorm (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R
              (M^(2-p.val)*R^p.val) M u (x,t) -
              PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R (M^(2-p.val)*R^p.val) M u (x,0)) 1
              (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1})) ∧
      Tendsto (fun ε : ℝ => ENNReal.ofReal ε⁻¹ *
        ∫⁻ t in Ioo 0 ε, ∫⁻ x in
          {x : PParabolic.Space n | ∀ i, |x i| < 1/2+(1/2:ℝ)^(j+1)},
          ENNReal.ofReal
            ((max (1/2+(1/2:ℝ)^(j+1) -
              PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R (M^(2-p.val)*R^p.val) M u (x,t)) 0)^2 *
              ζ x^2))
        (𝓝[>] 0) (𝓝 0) := by
  let T : ℝ := M^(2-p.val)*R^p.val
  let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u
  let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R T M G
  let K0 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  have hstep1 := dr811_step1_claim1 p hn hp2 y s R M θ hR hM hθ hθ1
    U hU u G hu hclosed hnonneg hslice hmem htrace
  rcases hstep1 with ⟨_hopen,_hclosure,_hflux,hV0,hnonneg0,
    hslice0,_hmem0,_hidentity,htrace0⟩
  intro j ζ hζrange
  let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
  let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
  have hrjle : rj ≤ 1 := by
    have hp : (1/2:ℝ)^(j+1) ≤ 1/2 := by
      rw [pow_succ]
      calc
        (1/2:ℝ)^j*(1/2:ℝ) ≤ 1*(1/2:ℝ) :=
          mul_le_mul_of_nonneg_right
            (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
        _ = 1/2 := by ring
    dsimp [rj]
    linarith
  have hDjsubK0 : Dj ⊆ K0 := by
    intro x hx
    exact fun i => (hx i).trans_le hrjle
  have htendsto := dr811_ramp_time_error_tendsto
    (D := Dj) (K0 := K0) (θ := θ) (k := rj) (ζ := ζ) (V := V0)
    hDjsubK0 hrjle hθ hζrange hnonneg0 hslice0 htrace0
  simpa only [Dj,rj,V0,T] using htendsto

private theorem dr811_compact_endpoint_energy {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (δ θ : ℝ) (hDmeas : MeasurableSet D)
    (hδ : 0 < δ) (ζ : PParabolic.Space n → ℝ)
    (χ : ℝ → ℝ) (w : PParabolic.Space n × ℝ → ℝ)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (RHS : ℝ≥0∞)
    (hχ : ∀ t ∈ Ioo δ θ, χ t = 1)
    (hDR1 :
      essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χ (x,t))^2 * w (x,t)^2))
          (volume.restrict (Ioo 0 θ)) +
      ∫⁻ z, ENNReal.ofReal
        ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χ z)^2 * ‖g z‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ ≤ RHS) :
    essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (ζ x^2 * w (x,t)^2))
        (volume.restrict (Ioo δ θ)) +
      ∫⁻ z, ENNReal.ofReal (ζ z.1^2 * ‖g z‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D δ θ ≤ RHS := by
  let Iδ : Set ℝ := Ioo δ θ
  let I0 : Set ℝ := Ioo (0:ℝ) θ
  let Sδ : Set (PParabolic.Space n × ℝ) := D ×ˢ Iδ
  let S0 : Set (PParabolic.Space n × ℝ) := D ×ˢ I0
  let φ : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χ
  have hIδsub : Iδ ⊆ I0 := by
    intro t ht
    exact ⟨lt_trans hδ ht.1,ht.2⟩
  have hSδsub : Sδ ⊆ S0 := Set.prod_mono Set.Subset.rfl hIδsub
  have hSδmeas : MeasurableSet Sδ := hDmeas.prod isOpen_Ioo.measurableSet
  have hS0meas : MeasurableSet S0 := hDmeas.prod isOpen_Ioo.measurableSet
  have hμδ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D δ θ = volume.restrict Sδ := by
    dsimp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Sδ, Iδ]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hμ0 : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ = volume.restrict S0 := by
    dsimp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, S0, I0]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hsupEq :
      essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal (ζ x^2*w (x,t)^2)) (volume.restrict Iδ) =
      essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal (φ (x,t)^2*w (x,t)^2)) (volume.restrict Iδ) := by
    apply essSup_congr_ae
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht
    have hχt := hχ t ht
    simp only [φ,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest,hχt,mul_one]
  have hνle : volume.restrict Iδ ≤ volume.restrict I0 :=
    Measure.restrict_mono hIδsub le_rfl
  have hsupMono :
      essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal (φ (x,t)^2*w (x,t)^2)) (volume.restrict Iδ) ≤
      essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal (φ (x,t)^2*w (x,t)^2)) (volume.restrict I0) :=
    essSup_mono_measure (Measure.absolutelyContinuous_of_le hνle)
  have hgradEq :
      ∫⁻ z, ENNReal.ofReal (ζ z.1^2 * ‖g z‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D δ θ =
      ∫⁻ z, ENNReal.ofReal (φ z^2 * ‖g z‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D δ θ := by
    rw [hμδ]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hSδmeas] with z hz
    have hzt : z.2 ∈ Iδ := hz.2
    have hχz := hχ z.2 hzt
    simp only [φ,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest,hχz,mul_one]
  have hgradMono :
      ∫⁻ z, ENNReal.ofReal (φ z^2 * ‖g z‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D δ θ ≤
      ∫⁻ z, ENNReal.ofReal (φ z^2 * ‖g z‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ := by
    rw [hμδ,hμ0]
    exact lintegral_mono_set hSδsub
  calc
    _ = essSup (fun t => ∫⁻ x in D,
          ENNReal.ofReal (φ (x,t)^2*w (x,t)^2)) (volume.restrict Iδ) +
        ∫⁻ z, ENNReal.ofReal (φ z^2 * ‖g z‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D δ θ := by rw [hsupEq,hgradEq]
    _ ≤ essSup (fun t => ∫⁻ x in D,
          ENNReal.ofReal (φ (x,t)^2*w (x,t)^2)) (volume.restrict I0) +
        ∫⁻ z, ENNReal.ofReal (φ z^2 * ‖g z‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ := add_le_add hsupMono hgradMono
    _ ≤ RHS := hDR1

private theorem dr811_compact_endpoint_energy_of_ramps {n : ℕ}
    (p : PParabolic.Exponent) (Cp : ℝ)
    (D : Set (PParabolic.Space n)) (hDmeas : MeasurableSet D) (δ θ : ℝ)
    (hδ : 0 < δ) (hδθ : δ < θ) (ζ : PParabolic.Space n → ℝ)
    (hζsmooth : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (Lζ : NNReal) (hζlip : LipschitzWith Lζ ζ)
    (hζrange : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (w : PParabolic.Space n × ℝ → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hw : AEMeasurable w (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ))
    (spatialBound : ℝ≥0∞)
    (hspatial : ∀ ε : ℝ, 0 < ε →
      ∫⁻ z, ENNReal.ofReal
        (w z^p.val *
          (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-p.val) *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ ≤ spatialBound)
    (τ : ℝ → ℝ≥0∞)
    (hτ : Tendsto τ (𝓝[>] 0) (𝓝 0))
    (hτspec : ∀ ε : ℝ, 0 < ε → ε < θ →
      τ ε = ENNReal.ofReal ε⁻¹ *
        (∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in D,
          ENNReal.ofReal (w (x,t)^2 * ζ x^2)))
    (hDR1 : ∀ ε : ℝ, 0 < ε →
      essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal
          ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) (x,t))^2 *
            w (x,t)^2)) (volume.restrict (Ioo (0:ℝ) θ)) +
      ∫⁻ z, ENNReal.ofReal
        ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^2 *
          ‖g z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ ≤
      ENNReal.ofReal Cp *
        (∫⁻ z, ENNReal.ofReal
          (w z^p.val *
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
              (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z‖^p.val +
           w z^2 *
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-1) *
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
              (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ)) :
    essSup (fun t => ∫⁻ x in D,
      ENNReal.ofReal (ζ x^2*w (x,t)^2)) (volume.restrict (Ioo δ θ)) +
      ∫⁻ z, ENNReal.ofReal (ζ z.1^2 * ‖g z‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D δ θ ≤ ENNReal.ofReal Cp * spatialBound := by
  let c : ℝ≥0∞ := ENNReal.ofReal Cp
  let compactEnergy : ℝ≥0∞ :=
    essSup (fun t => ∫⁻ x in D,
      ENNReal.ofReal (ζ x^2*w (x,t)^2)) (volume.restrict (Ioo δ θ)) +
      ∫⁻ z, ENNReal.ofReal (ζ z.1^2 * ‖g z‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D δ θ
  let err : ℝ → ℝ≥0∞ := τ
  have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcompact : ∀ ε : ℝ, 0 < ε → ε < δ →
      compactEnergy ≤ c * spatialBound + c * err ε := by
    intro ε hε hεδ
    have hεθ : ε < θ := hεδ.trans hδθ
    have hχone : ∀ t ∈ Ioo δ θ, dr811_initialTimeRamp ε t = 1 := by
      intro t ht
      have hεt : ε < t := hεδ.trans ht.1
      have hratio : 1 < t/ε := (one_lt_div hε).2 hεt
      simp [dr811_initialTimeRamp,hratio.le]
    have hDR1ε := hDR1 ε hε
    have hcompactε := dr811_compact_endpoint_energy p D δ θ hDmeas
      hδ ζ (dr811_initialTimeRamp ε) w g
      (ENNReal.ofReal Cp *
        (∫⁻ z, ENNReal.ofReal
          (w z^p.val *
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
              (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z‖^p.val +
           w z^2 *
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-1) *
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
              (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ)) hχone hDR1ε
    have htime := dr811_ramp_time_term_bound D hDmeas ε θ hε hεθ ζ
      hζsmooth hζrange w hw
    have hχlip := dr811_initialTimeRamp_lipschitz hε
    have hχrange : ∀ t, 0 ≤ dr811_initialTimeRamp ε t ∧
        dr811_initialTimeRamp ε t ≤ 1 :=
      fun t => dr811_initialTimeRamp_range hε t
    have hφlip : LipschitzWith (Lζ+Real.toNNReal ε⁻¹)
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) :=
      dr811_productTest_lipschitz hζlip hχlip hζrange hχrange
    have hpartialMem := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_first_partials_lipschitz hφlip
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ)
    have hφmeas : AEMeasurable
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε))
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ) := hφlip.continuous.aemeasurable
    have htimeMeas : AEMeasurable
        (fun z => ENNReal.ofReal
          (w z^2 *
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-1) *
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
              (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z|))
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ) := by
      have habs : Measurable (fun x : ℝ => |x|) := continuous_abs.measurable
      have hderivAbs : AEMeasurable
          (fun z => |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z|)
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ) :=
        habs.comp_aemeasurable hpartialMem.1.aestronglyMeasurable.aemeasurable
      exact ((((hw.pow_const 2).mul (hφmeas.pow_const (2-1))).mul
        hderivAbs).ennreal_ofReal)
    have hsp0 : ∀ z, 0 ≤ w z^p.val *
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-p.val) *
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z‖^p.val := by
      intro z
      have hφpos : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ
          (dr811_initialTimeRamp ε) z := by
        change 0 ≤ ζ z.1*dr811_initialTimeRamp ε z.2
        exact mul_nonneg (hζrange z.1).1 (hχrange z.2).1
      exact mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (hw0 z) _)
          (Real.rpow_nonneg hφpos _))
        (Real.rpow_nonneg (norm_nonneg
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z)) _)
    have htime0 : ∀ z, 0 ≤ w z^2 *
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-1) *
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z| := by
      intro z
      have hφpos : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ
          (dr811_initialTimeRamp ε) z := by
        change 0 ≤ ζ z.1*dr811_initialTimeRamp ε z.2
        exact mul_nonneg (hζrange z.1).1 (hχrange z.2).1
      positivity
    have hsum :
        ∫⁻ z, ENNReal.ofReal
          (w z^p.val *
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
              (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z‖^p.val +
           w z^2 *
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-1) *
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
              (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ ≤ spatialBound + err ε := by
      have heq :
          (fun z => ENNReal.ofReal
            (w z^p.val *
              (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-p.val) *
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z‖^p.val +
             w z^2 *
              (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-1) *
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
                (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z|)) =
          (fun z => ENNReal.ofReal
              (w z^p.val *
                (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-p.val) *
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                  (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z‖^p.val) +
            ENNReal.ofReal
              (w z^2 *
                (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-1) *
                |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
                  (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z|)) := by
        funext z
        rw [ENNReal.ofReal_add (hsp0 z) (htime0 z)]
      calc
        _ = ∫⁻ z, ENNReal.ofReal
              (w z^p.val *
                (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-p.val) *
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                  (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z‖^p.val) +
            ENNReal.ofReal
              (w z^2 *
                (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-1) *
                |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
                  (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z|)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ := by rw [heq]
        _ = _ := MeasureTheory.lintegral_add_right' _ htimeMeas
        _ ≤ spatialBound + err ε := by
          dsimp only [err]
          rw [hτspec ε hε hεθ]
          have htime' :
              ∫⁻ z, ENNReal.ofReal
                (w z^2 * (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ
                  (dr811_initialTimeRamp ε) z)^(2-1) *
                  |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
                    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z|)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ ≤
              ENNReal.ofReal ε⁻¹ *
                (∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in D,
                  ENNReal.ofReal (w (x,t)^2 * ζ x^2)) := by
            simpa only [show (2:ℕ)-1=1 by norm_num, pow_one] using htime
          exact add_le_add (hspatial ε hε) htime' 
    have hRHS : c *
        (∫⁻ z, ENNReal.ofReal
          (w z^p.val *
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
              (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z‖^p.val +
           w z^2 *
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-1) *
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
              (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ) ≤ c*spatialBound+c*err ε := by
      calc
        _ ≤ c*(spatialBound+err ε) := by
          calc
            c * _ = _ * c := mul_comm c _
            _ ≤ _ * c := (mul_le_mul_left hsum) c
            _ = c * _ := mul_comm _ c
        _ = c*spatialBound+c*err ε := by rw [mul_add]
    dsimp only [compactEnergy,c,err] at hcompactε ⊢
    exact hcompactε.trans hRHS
  have hfinal := dr811_compact_energy_from_vanishing_error c
    (ENNReal.ofReal Cp * spatialBound) compactEnergy δ hδ τ hτ hc hcompact
  simpa only [compactEnergy,c,err] using hfinal

private theorem dr811_endpoint_energy_from_compacts {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : MeasurableSet D) (θ : ℝ) (hθ : 0 < θ)
    (slice : ℝ → ℝ≥0∞) (gradEnergy : PParabolic.Space n × ℝ → ℝ≥0∞)
    (hgradMeas : AEMeasurable gradEnergy (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ))
    (E : ℝ≥0∞)
    (hcompact : ∀ δ : ℝ, 0 < δ → δ < θ →
      essSup slice (volume.restrict (Ioo δ θ)) +
        ∫⁻ z in D ×ˢ Ioo δ θ, gradEnergy z ∂volume ≤ E) :
    essSup slice (volume.restrict (Ioo (0:ℝ) θ)) +
      ∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ ≤ E := by
  let e : ℕ → ℝ := fun m => θ / ((m:ℝ)+2)
  let I0 : Set ℝ := Ioo (0:ℝ) θ
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ I0
  let Em : ℕ → Set ℝ := fun m => Ioo (e m) θ
  let Qm : ℕ → Set (PParabolic.Space n × ℝ) := fun m => D ×ˢ Em m
  let Tm : ℕ → Set (PParabolic.Space n × ℝ) := fun m => {z | z.2 ∈ Em m}
  let μ : Measure (PParabolic.Space n × ℝ) := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ
  let S : ℕ → ℝ≥0∞ := fun m => essSup slice (volume.restrict (Em m))
  let I : ℕ → ℝ≥0∞ := fun m => ∫⁻ z in Qm m, gradEnergy z ∂volume
  let g' : PParabolic.Space n × ℝ → ℝ≥0∞ := AEMeasurable.mk gradEnergy hgradMeas
  let fm : ℕ → PParabolic.Space n × ℝ → ℝ≥0∞ := fun m z =>
    if z.2 ∈ Em m then g' z else 0
  have hepos : ∀ m, 0 < e m := by
    intro m
    dsimp [e]
    exact div_pos hθ (by positivity)
  have helt : ∀ m, e m < θ := by
    intro m
    dsimp [e]
    have hden : (1:ℝ) < (m:ℝ)+2 := by
      have hm0 : 0 ≤ (m:ℝ) := Nat.cast_nonneg m
      linarith
    have h := div_lt_div_of_pos_left hθ (by norm_num : 0 < (1:ℝ)) hden
    simpa using h
  have heanti : ∀ i j, i ≤ j → e j ≤ e i := by
    intro i j hij
    dsimp [e]
    apply div_le_div_of_nonneg_left hθ.le (by positivity)
    exact_mod_cast Nat.add_le_add_right hij 2
  have heCover : ∀ t ∈ I0, ∃ m, e m < t := by
    intro t ht
    obtain ⟨m,hm⟩ := exists_nat_gt (θ/t)
    have hratio : θ/t < (m:ℝ)+2 := by linarith
    have hmul : θ < ((m:ℝ)+2)*t := (div_lt_iff₀ ht.1).mp hratio
    have hden : 0 < (m:ℝ)+2 := by positivity
    refine ⟨m, (div_lt_iff₀ hden).2 ?_⟩
    nlinarith [hmul]
  have hEmSubFull (m : ℕ) : Em m ⊆ I0 := by
    intro t ht
    exact ⟨(hepos m).trans ht.1,ht.2⟩
  have hEmSub (i j : ℕ) (hij : i ≤ j) : Em i ⊆ Em j := by
    intro t ht
    exact ⟨(heanti i j hij).trans_lt ht.1,ht.2⟩
  have hEmMeas (m : ℕ) : MeasurableSet (Em m) := by
    dsimp [Em]
    exact isOpen_Ioo.measurableSet
  have hI0Meas : MeasurableSet I0 := isOpen_Ioo.measurableSet
  have hQMeas : MeasurableSet Q := hD.prod hI0Meas
  have hQmMeas (m : ℕ) : MeasurableSet (Qm m) := hD.prod (hEmMeas m)
  have hTMeas (m : ℕ) : MeasurableSet (Tm m) := by
    dsimp [Tm]
    exact (hEmMeas m).preimage measurable_snd
  have hQmSubQ (m : ℕ) : Qm m ⊆ Q :=
    Set.prod_mono Set.Subset.rfl (hEmSubFull m)
  have hμQ : μ = volume.restrict Q := by
    dsimp only [μ,Q,I0,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hμmVolume (m : ℕ) : μ.restrict (Tm m) = volume.restrict (Qm m) := by
    have hinter : Tm m ∩ Q = Qm m := by
      ext z
      change (z.2 ∈ Em m ∧ z.1 ∈ D ∧ z.2 ∈ I0) ↔
        (z.1 ∈ D ∧ z.2 ∈ Em m)
      constructor
      · rintro ⟨hzt,hzD,_⟩
        exact ⟨hzD,hzt⟩
      · rintro ⟨hzD,hzt⟩
        exact ⟨hzt,hzD,hEmSubFull m hzt⟩
    calc
      μ.restrict (Tm m) = volume.restrict (Tm m ∩ Q) := by
        rw [hμQ,Measure.restrict_restrict (hTMeas m)]
      _ = volume.restrict (Qm m) := by rw [hinter]
  have hμm (m : ℕ) : μ.restrict (Tm m) = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (e m) θ := by
    calc
      μ.restrict (Tm m) = volume.restrict (Qm m) := hμmVolume m
      _ = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (e m) θ := by
        symm
        dsimp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Qm,Em]
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hessSupBounds (ν : Measure ℝ) :
      IsCoboundedUnder (fun a b : ℝ≥0∞ => a ≤ b) (ae ν) slice ∧
      IsBoundedUnder (fun a b : ℝ≥0∞ => a ≤ b) (ae ν) slice := by
    constructor
    · change Filter.IsCobounded (fun a b : ℝ≥0∞ => a ≤ b)
        (Filter.map slice (ae ν))
      exact ⟨0, fun a _ => bot_le⟩
    · change Filter.IsBounded (fun a b : ℝ≥0∞ => a ≤ b)
        (Filter.map slice (ae ν))
      refine ⟨⊤, ?_⟩
      exact Filter.Eventually.of_forall (fun _ => le_top)
  have hSmono : Monotone S := by
    intro i j hij
    apply essSup_mono_measure
      (Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono (hEmSub i j hij) le_rfl))
      (hνf := (hessSupBounds (volume.restrict (Em i))).1)
      (hμf := (hessSupBounds (volume.restrict (Em j))).2)
  have hImono : Monotone I := by
    intro i j hij
    exact MeasureTheory.lintegral_mono_set
      (Set.prod_mono Set.Subset.rfl (hEmSub i j hij))
  have hSle : essSup slice (volume.restrict I0) ≤ ⨆ m, S m := by
    refine essSup_le_of_ae_le (⨆ m, S m) ?_
      (hessSupBounds (volume.restrict I0)).1
    have hbase : ∀ᵐ t ∂volume, ∀ m, t ∈ Em m → slice t ≤ ⨆ m, S m :=
      (MeasureTheory.ae_all_iff).2 fun m => by
        have hlocal : ∀ᵐ t ∂volume.restrict (Em m), slice t ≤ S m :=
          ae_le_essSup (hessSupBounds (volume.restrict (Em m))).2
        have hlocal' : ∀ᵐ t ∂volume.restrict (Em m),
            slice t ≤ ⨆ m, S m := hlocal.mono fun t ht =>
          ht.trans (le_iSup S m)
        exact (MeasureTheory.ae_restrict_iff' (hEmMeas m)).mp hlocal'
    have hbase' : ∀ᵐ t ∂volume, t ∈ I0 → slice t ≤ ⨆ m, S m := by
      filter_upwards [hbase] with t ht htI
      obtain ⟨m,hm⟩ := heCover t htI
      exact ht m ⟨hm,htI.2⟩
    exact (MeasureTheory.ae_restrict_iff' hI0Meas).2 hbase'
  have hSge : (⨆ m, S m) ≤ essSup slice (volume.restrict I0) := by
    apply iSup_le
    intro m
    apply essSup_mono_measure
      (Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono (hEmSubFull m) le_rfl))
      (hνf := (hessSupBounds (volume.restrict (Em m))).1)
      (hμf := (hessSupBounds (volume.restrict I0)).2)
  have hSeq : essSup slice (volume.restrict I0) = ⨆ m, S m := le_antisymm hSle hSge
  have hrep : gradEnergy =ᵐ[μ] g' := hgradMeas.ae_eq_mk
  have hgm : Measurable g' := AEMeasurable.measurable_mk hgradMeas
  have hfmMeas (m : ℕ) : Measurable (fm m) := by
    dsimp [fm]
    exact Measurable.ite (hTMeas m) hgm measurable_const
  have hfmMono : Monotone fm := by
    intro i j hij z
    by_cases hz : z.2 ∈ Em i
    · have hzj : z.2 ∈ Em j := hEmSub i j hij hz
      simp [fm,hz,hzj]
    · simp [fm,hz]
  have hQae : ∀ᵐ z ∂μ, z.2 ∈ I0 := by
    rw [hμQ]
    filter_upwards [ae_restrict_mem hQMeas] with z hz
    exact hz.2
  have hfmSup : (fun z => ⨆ m, fm m z) =ᵐ[μ] g' := by
    filter_upwards [hQae] with z hz
    apply le_antisymm
    · apply iSup_le
      intro m
      dsimp [fm]
      split_ifs with hzm
      · rfl
      · exact zero_le
    · obtain ⟨m,hm⟩ := heCover z.2 hz
      have hzm : z.2 ∈ Em m := ⟨hm,hz.2⟩
      exact le_iSup_of_le m (by simp [fm,hzm])
  have hfmIntegral (m : ℕ) :
      ∫⁻ z, fm m z ∂μ = I m := by
    have hindicator : fm m = (Tm m).indicator g' := by
      funext z
      by_cases hzt : z.2 ∈ Em m
      · simp [fm,Tm,hzt]
      · simp [fm,Tm,hzt]
    have hrepM : gradEnergy =ᵐ[volume.restrict (Qm m)] g' := by
      rw [← hμmVolume m]
      have hμle : μ.restrict (Tm m) ≤ μ :=
        by simpa using (Measure.restrict_mono (Set.subset_univ (Tm m)) (show μ ≤ μ from le_rfl))
      exact hrep.filter_mono (MeasureTheory.ae_mono hμle)
    calc
      ∫⁻ z, fm m z ∂μ = ∫⁻ z in Tm m, g' z ∂μ := by
        rw [hindicator,MeasureTheory.lintegral_indicator (hTMeas m)]
      _ = ∫⁻ z, g' z ∂(μ.restrict (Tm m)) := rfl
      _ = ∫⁻ z, g' z ∂volume.restrict (Qm m) := by rw [hμmVolume m]
      _ = ∫⁻ z in Qm m, g' z ∂volume := rfl
      _ = I m := by
        dsimp only [I]
        exact MeasureTheory.lintegral_congr_ae hrepM.symm
  have hIfull : ∫⁻ z, gradEnergy z ∂μ = ⨆ m, I m := by
    calc
      ∫⁻ z, gradEnergy z ∂μ = ∫⁻ z, g' z ∂μ :=
        MeasureTheory.lintegral_congr_ae hrep
      _ = ∫⁻ z, (⨆ m, fm m z) ∂μ :=
        (MeasureTheory.lintegral_congr_ae hfmSup).symm
      _ = ⨆ m, ∫⁻ z, fm m z ∂μ := MeasureTheory.lintegral_iSup hfmMeas hfmMono
      _ = ⨆ m, I m := by congr 1; funext m; exact hfmIntegral m
  have hdirect : ∀ i j, ∃ k, S i + I j ≤ S k + I k := by
    intro i j
    refine ⟨max i j, ?_⟩
    exact add_le_add (hSmono (le_max_left i j)) (hImono (le_max_right i j))
  calc
    essSup slice (volume.restrict I0) +
        ∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ =
      (⨆ m, S m) + (⨆ m, I m) := by
        rw [hSeq, ← hIfull]
    _ = ⨆ m, S m + I m := ENNReal.iSup_add_iSup hdirect
    _ ≤ E := by
      apply iSup_le
      intro m
      simpa [S,I,Em,Qm] using hcompact (e m) (hepos m) (helt m)

private theorem dr811_norm_add_rpow {n : ℕ} (p : PParabolic.Exponent)
    (a b : PParabolic.HilbertVec n) :
    ‖a+b‖^p.val ≤ (2:ℝ)^p.val*(‖a‖^p.val+‖b‖^p.val) := by
  let A : ℝ := ‖a‖
  let B : ℝ := ‖b‖
  have hAB : A+B ≤ 2*max A B := by
    have hA := le_max_left A B
    have hB := le_max_right A B
    dsimp only [A,B] at hA hB ⊢
    nlinarith
  have hnorm : ‖a+b‖ ≤ 2*max A B := (norm_add_le a b).trans hAB
  have hpow := Real.rpow_le_rpow (norm_nonneg _) hnorm p.pos.le
  have hmax : (max A B)^p.val ≤ A^p.val+B^p.val := by
    rcases le_total A B with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg a) _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg b) _)
  have hmul : (2*max A B)^p.val = (2:ℝ)^p.val*(max A B)^p.val := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2)
      (le_trans (norm_nonneg a) (le_max_left A B))]
  calc
    ‖a+b‖^p.val ≤ (2*max A B)^p.val := hpow
    _ = (2:ℝ)^p.val*(max A B)^p.val := hmul
    _ ≤ (2:ℝ)^p.val*(A^p.val+B^p.val) :=
      mul_le_mul_of_nonneg_left hmax
        (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)

private theorem dr811_cutoff_gradient_error_bound {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (θ k C : ℝ) (hD : MeasurableSet D)
    (V : PParabolic.Space n × ℝ → ℝ)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hw : w = fun z => max (k-V z) 0)
    (η : PParabolic.Space n → ℝ)
    (hW : AEMeasurable w (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ))
    (hV : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ, 0 ≤ V z)
    (hk : k ≤ 1) (hgrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ C) :
    ∫⁻ z, ENNReal.ofReal (w z^p.val *
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖^p.val)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ ≤
    ENNReal.ofReal (C^p.val) *
      volume ((D ×ˢ Ioo (0:ℝ) θ) ∩ {z | V z < k}) := by
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo (0:ℝ) θ
  let A : Set (PParabolic.Space n × ℝ) := Q ∩ {z | V z < k}
  let μ : Measure (PParabolic.Space n × ℝ) := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ
  have hQmeas : MeasurableSet Q := hD.prod isOpen_Ioo.measurableSet
  have hμ : μ = volume.restrict Q := by
    dsimp only [μ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Q]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have hWμ : AEMeasurable w μ := hW
  have hlow : NullMeasurableSet {z | 0 < w z} μ :=
    hWμ.nullMeasurableSet_preimage measurableSet_Ioi
  have hAnull : NullMeasurableSet A μ := by
    have hA' : NullMeasurableSet (Q ∩ {z | 0 < w z}) μ :=
      hQmeas.nullMeasurableSet.inter hlow
    have hEq : A = Q ∩ {z | 0 < w z} := by
      ext z
      constructor
      · intro hz
        refine ⟨hz.1,?_⟩
        change 0 < w z
        rw [hw]
        change 0 < max (k-V z) 0
        have hsub : 0 < k-V z := sub_pos.mpr hz.2
        rw [max_eq_left hsub.le]
        exact hsub
      · rintro ⟨hzQ,hpos⟩
        refine ⟨hzQ,?_⟩
        change 0 < w z at hpos
        rw [hw] at hpos
        change 0 < max (k-V z) 0 at hpos
        by_contra hnot
        have hle : k ≤ V z := le_of_not_gt hnot
        have hsub : k-V z ≤ 0 := sub_nonpos.mpr hle
        rw [max_eq_right hsub] at hpos
        exact (lt_irrefl 0) hpos
    rw [hEq]
    exact hA'
  have hAsubQ : A ⊆ Q := Set.inter_subset_left
  have hmass : μ A = volume A := by
    rw [hμ,Measure.restrict_apply' hQmeas,inter_eq_left.mpr hAsubQ]
  have hC : 0 ≤ C := (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient η 0)).trans (hgrad 0)
  have hQmem : ∀ᵐ z ∂μ, z ∈ Q := by
    rw [hμ]
    exact ae_restrict_mem hQmeas
  have hpoint : ∀ᵐ z ∂μ,
      ENNReal.ofReal (w z^p.val*
        ‖PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖^p.val) ≤
      A.indicator (fun _ => ENNReal.ofReal (C^p.val)) z := by
    filter_upwards [hQmem,hV] with z hzQ hVz
    by_cases hlowV : V z < k
    · have hzA : z ∈ A := ⟨hzQ,hlowV⟩
      rw [Set.indicator_of_mem hzA]
      rw [hw]
      have hw0 : 0 ≤ max (k-V z) 0 := le_max_right _ _
      have hw1 : max (k-V z) 0 ≤ 1 :=
        max_le ((sub_le_self _ hVz).trans hk) (by norm_num)
      have hwp : (max (k-V z) 0)^p.val ≤ 1 := by
        calc
          (max (k-V z) 0)^p.val ≤ (1:ℝ)^p.val :=
            Real.rpow_le_rpow hw0 hw1 p.pos.le
          _ = 1 := Real.one_rpow _
      have hgp : ‖PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖^p.val ≤ C^p.val :=
        Real.rpow_le_rpow (norm_nonneg _) (hgrad z.1) p.pos.le
      have hprod : (max (k-V z) 0)^p.val *
          ‖PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖^p.val ≤ C^p.val := by
        calc
          _ ≤ 1*‖PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖^p.val :=
            mul_le_mul_of_nonneg_right hwp
              (Real.rpow_nonneg (norm_nonneg _) _)
          _ ≤ 1*C^p.val := mul_le_mul_of_nonneg_left hgp (by norm_num)
          _ = C^p.val := by simp
      exact ENNReal.ofReal_le_ofReal hprod
    · have hwzero : max (k-V z) 0 = 0 := by
        rw [max_eq_right]
        exact sub_nonpos.mpr (le_of_not_gt hlowV)
      have hzA : z ∉ A := fun h => hlowV h.2
      rw [Set.indicator_of_notMem hzA]
      rw [hw]
      change ENNReal.ofReal ((max (k-V z) 0)^p.val *
        ‖PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖^p.val) ≤ 0
      rw [hwzero]
      simp [Real.zero_rpow (ne_of_gt p.pos)]
  calc
    _ ≤ ∫⁻ z, A.indicator (fun _ => ENNReal.ofReal (C^p.val)) z ∂μ :=
      lintegral_mono_ae hpoint
    _ = ENNReal.ofReal (C^p.val)*μ A := by
      rw [lintegral_indicator₀ hAnull]
      simp only [lintegral_const,Measure.restrict_apply_univ]
    _ = ENNReal.ofReal (C^p.val)*volume A := by rw [hmass]
    _ = _ := rfl

/-- Assuming `f` vanishes on `B \ A` (`hf`), its integrals over `A` and `B`
agree. -/
private theorem dr811_restrict_energy_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A B : Set α) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A ⊆ B) (f : α → ℝ≥0∞) (hf : ∀ x, x ∈ B → x ∉ A → f x = 0) :
    (∫⁻ x in A, f x ∂μ) = ∫⁻ x in B, f x ∂μ := by
  rw [← lintegral_indicator hA, ← lintegral_indicator hB]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ A
  · simp [hx, hAB hx]
  · by_cases hy : x ∈ B
    · simp [hx, hy, hf x hy hx]
    · simp [hx, hy]
private theorem dr811_cutoff_zero_outside {n : ℕ} (η : PParabolic.Space n → ℝ)
    (D : Set (PParabolic.Space n)) (hη : tsupport η ⊆ D) {x : PParabolic.Space n}
    (hx : x ∉ D) : η x = 0 ∧ PParabolic.FunctionSpaces.smoothSpatialGradient η x = 0 := by
  have hx' : x ∉ tsupport η := fun h => hx (hη h)
  have he : η x = 0 := by
    by_contra hh
    exact hx' (subset_closure (Function.mem_support.mpr hh))
  refine ⟨he, ?_⟩
  apply PiLp.ext
  intro i
  change fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
  rw [fderiv_of_notMem_tsupport ℝ hx', zero_apply]

private theorem dr811_step3_claim2_prior {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (hp2 : p.val < 2) (y : PParabolic.Space n) (s R M θ : ℝ) (hR : 0 < R)
    (hM : 0 < M) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hclosed : closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
      Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U)
    (hnonneg : ∀ᵐ z ∂((volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
      (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z)
    (hslice : ∀ᵐ x ∂volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s))
    (hmem : MemLp (fun x => u (x,s)) 1
      (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h,
        eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
      (𝓝[>] 0) (𝓝 0)) :
    let Cp : ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2
    0 < Cp ∧
    let T : ℝ := M^(2-p.val)*R^p.val
    let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u
    let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R T M G
    ∀ j : ℕ,
      let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
      let kj : ℝ := 1/2+(1/2:ℝ)^(j+1)
      let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
      let Qj : Set (PParabolic.Space n × ℝ) :=
        {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo 0 θ}
      let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V0 z < kj}
      let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V0 z) 0
      ∃ ζ : PParabolic.Space n → ℝ, ∃ Lζ : NNReal,
        LipschitzWith Lζ ζ ∧ (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ Dj ∧
        Tendsto (fun ε : ℝ => ENNReal.ofReal ε⁻¹ *
          ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
            ENNReal.ofReal (wj (x,t)^2*ζ x^2)) (𝓝[>] 0) (𝓝 0) ∧
        (∀ ε : ℝ, 0 < ε →
          let χε : ℝ → ℝ := fun t => max 0 (min (t/ε) 1)
          ∫⁻ z, ENNReal.ofReal
            (wj z^2 * PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χε z *
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χε) z|)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal ε⁻¹ *
              ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
                ENNReal.ofReal (wj (x,t)^2*ζ x^2)) ∧
        (∀ᵐ x ∂volume.restrict Dj, wj (x,0) = 0) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
          ∀ᵐ x ∂volume.restrict Dj,
            wj (x,t)^2*ζ x^2 ≤ |V0 (x,t)-V0 (x,0)|) ∧
        (∀ ε : ℝ, 0 < ε → ε < θ →
          ENNReal.ofReal ε⁻¹ *
            ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
              ENNReal.ofReal (wj (x,t)^2*ζ x^2) ≤
          ENNReal.ofReal ε⁻¹ *
            ∫⁻ t in Ioo (0:ℝ) ε,
              eLpNorm (fun x => V0 (x,t)-V0 (x,0)) 1
                (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < (1:ℝ)})) ∧
        (essSup (fun t => ∫⁻ x in Dj,
            ENNReal.ofReal (ζ x^2*wj (x,t)^2))
            (volume.restrict (Ioo (0:ℝ) θ)) +
          ∫⁻ z, ENNReal.ofReal
            (ζ z.1^2 * ‖if V0 z < kj then -G0 z else 0‖^p.val)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
          ENNReal.ofReal Cp *
            (ENNReal.ofReal
              ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) * volume Aj)) ∧
        ∃ η : PParabolic.Space n → ℝ,
            let rnext : ℝ := 1/2+(1/2:ℝ)^(j+2)
            let rmid : ℝ := rnext+(rj-rnext)*3/4
            let Dmid : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rmid}
            let Fj : PParabolic.Space n × ℝ → ℝ := fun z => wj z*η z.1
            let Hj : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
              η z.1 • (if V0 z < kj then -G0 z else 0) +
                wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1
            (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
            ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
            tsupport η ⊆ Dmid ∧
            (∀ x, (∀ i, |x i| < rnext) → η x = 1) ∧
            (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport η ⊆ N ∧
              ∀ x ∈ N, ζ x = 1) ∧
            (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖+
              ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Dmid 0 θ Fj Hj ∧
            (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
              ∃ f : PParabolic.FunctionSpaces.W10pFunction Dmid p.q,
                (fun x => Fj (x,t)) =ᵐ[volume.restrict Dmid]
                  f.toW1pFunction.toFun ∧
                (fun x => η x • (if V0 (x,t) < kj then -G0 (x,t) else 0) +
                  wj (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient η x) =ᵐ[volume.restrict Dmid]
                  (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x))) ∧
            (essSup (fun t => ∫⁻ x in Dmid,
                ENNReal.ofReal (Fj (x,t)^2))
                (volume.restrict (Ioo (0:ℝ) θ)) +
              ∫⁻ z, ENNReal.ofReal (‖Hj z‖^p.val)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ ≤
              ENNReal.ofReal (4*(Cp+1)) *
                (ENNReal.ofReal
                  ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) * volume Aj)) ∧
            (∀ t : ℝ, (∫⁻ x in Dmid, ENNReal.ofReal (Fj (x,t)^2)) =
              ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2)) ∧
            ((∫⁻ z, ENNReal.ofReal (‖Hj z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) =
              ∫⁻ z in Qj, ENNReal.ofReal (‖Hj z‖^p.val) ∂volume) ∧
            (essSup (fun t => ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2))
                (volume.restrict (Ioo (0:ℝ) θ)) +
              ∫⁻ z in Qj, ENNReal.ofReal (‖Hj z‖^p.val) ∂volume ≤
              ENNReal.ofReal (4*(Cp+1)) *
                (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) * volume Aj)) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
        (∀ ε : ℝ, 0 < ε →
          let χε : ℝ → ℝ := fun t => max 0 (min (t/ε) 1)
          let φ : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χε
          LipschitzWith (Lζ+Real.toNNReal ε⁻¹) φ ∧
          (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
          (∀ t ∈ Icc (0:ℝ) θ,
            tsupport (fun x : PParabolic.Space n => φ (x,t)) ⊆ closure Dj) ∧
          (∀ x, φ (x,0)=0) ∧
          (∀ᵐ t ∂volume.restrict (Ioo 0 θ),
            PParabolic.FunctionSpaces.HasWeakGradientOn Dj (fun x => wj (x,t))
              (fun x i => if V0 (x,t)<kj then -G0 (x,t) i else 0)) ∧
          (essSup (fun t => ∫⁻ x in Dj,
              ENNReal.ofReal (φ (x,t)^2*wj (x,t)^2))
              (volume.restrict (Ioo 0 θ)) +
            ∫⁻ z, ENNReal.ofReal
              (φ z^2 * ‖if V0 z < kj then -G0 z else 0‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal Cp *
              ∫⁻ z, ENNReal.ofReal
                (wj z^p.val*φ z^(2-p.val)*
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val +
                 wj z^2*φ z^(2-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z|)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) ∧
          (∫⁻ z, ENNReal.ofReal
              (wj z^p.val*φ z^(2-p.val)*
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
              volume Aj)):= by
  let T : ℝ := M^(2-p.val)*R^p.val
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s R T
  let U0 : Set (PParabolic.Space n × ℝ) := F ⁻¹' U
  let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u
  let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R T M G
  have hstep3 := dr811_step3_claim1_internal p hn hp2 y s R M θ hR hM hθ hθ1
    U hU u G hu hclosed hnonneg hslice hmem htrace
  let Cp : ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2
  rcases hstep3 with ⟨hCp,hdata⟩
  refine ⟨hCp,?_⟩
  dsimp only
  intro j
  let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
  let kj : ℝ := 1/2+(1/2:ℝ)^(j+1)
  let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
  let Qj : Set (PParabolic.Space n × ℝ) :=
    {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo 0 θ}
  let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V0 z < kj}
  let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V0 z) 0
  obtain ⟨ζ,Lζ,hζlip,hζrange,hζsmooth,hζcompact,hζsupport,hζgrad,
    hramps,hcutoffs⟩ := hdata j
  rcases hcutoffs with ⟨η,hηrange,hηsmooth,hηcompact,hηsupport,
    hηplateau,hneighborhood,hgradSum,hWraw,hFenergy,hzeroTrace⟩
  have hstep1 := dr811_step1_claim1 p hn hp2 y s R M θ hR hM hθ hθ1
    U hU u G hu hclosed hnonneg hslice hmem htrace
  rcases hstep1 with ⟨_hopen,hclosure,_hflux,_hV0,hnonneg0,
    _hslice0,_hmem0,_hidentity,_htrace0⟩
  let K0 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  have hrjpos : 0 < rj := by dsimp [rj]; positivity
  have hrjle : rj ≤ 1 := by
    have hp : (1/2:ℝ)^(j+1) ≤ 1/2 := by
      rw [pow_succ]
      calc
        (1/2:ℝ)^j*(1/2:ℝ) ≤ 1*(1/2:ℝ) :=
          mul_le_mul_of_nonneg_right
            (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
        _ = 1/2 := by ring
    dsimp [rj]
    linarith
  have hDjopen : IsOpen Dj := by
    dsimp only [Dj]
    rw [← dr811_ball_coordinate_cube (n := n) hrjpos]
    exact Metric.isOpen_ball
  have hDmeas : MeasurableSet Dj := hDjopen.measurableSet
  have hQeq : Dj ×ˢ Ioo (0:ℝ) θ = Qj := by
    ext z
    rfl
  have hQsub : Qj ⊆ U0 := by
    intro z hz
    apply hclosure
    apply subset_closure
    refine ⟨?_,⟨hz.2.1.le,hz.2.2.le⟩⟩
    intro i
    exact (hz.1 i).trans_le hrjle
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ = volume.restrict Qj := by
    rw [← hQeq]
    dsimp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have hμle : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤ volume.restrict U0 := by
    rw [hμ]
    exact Measure.restrict_mono hQsub le_rfl
  have hWmeas : AEMeasurable wj (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) := by
    have hW : AEMeasurable wj (volume.restrict U0) := hWraw.1.aemeasurable
    rw [hμ]
    exact hW.mono_measure (Measure.restrict_mono hQsub le_rfl)
  let gj : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    if V0 z < kj then -G0 z else 0
  have hGmeas : AEMeasurable gj (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) := by
    have hG : AEMeasurable gj (volume.restrict U0) := hWraw.2.1.aemeasurable
    rw [hμ]
    exact hG.mono_measure (Measure.restrict_mono hQsub le_rfl)
  let spatialBound : ℝ≥0∞ :=
    ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) * volume Aj
  have hspatial : ∀ ε : ℝ, 0 < ε →
      ∫⁻ z, ENNReal.ofReal
        (wj z^p.val *
          (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-p.val) *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤ spatialBound := by
    intro ε hε
    have h := (hramps ε hε).2.2.2.2.2.2
    exact h
  let τ : ℝ → ℝ≥0∞ := fun ε => ENNReal.ofReal ε⁻¹ *
    ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
      ENNReal.ofReal (wj (x,t)^2*ζ x^2)
  have hdetail :
      (∀ᵐ x ∂volume.restrict Dj, wj (x,0) = 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
        ∀ᵐ x ∂volume.restrict Dj,
          wj (x,t)^2*ζ x^2 ≤ |V0 (x,t)-V0 (x,0)|) ∧
      (∀ ε : ℝ, 0 < ε → ε < θ →
        ENNReal.ofReal ε⁻¹ *
          ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
            ENNReal.ofReal (wj (x,t)^2*ζ x^2) ≤
        ENNReal.ofReal ε⁻¹ *
          ∫⁻ t in Ioo (0:ℝ) ε,
            eLpNorm (fun x => V0 (x,t)-V0 (x,0)) 1
              (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < (1:ℝ)})) ∧
      Tendsto τ (𝓝[>] 0) (𝓝 0) := by
    have h := dr811_initial_ramp_time_error_tendsto_source p hn hp2
      y s R M θ hR hM hθ hθ1 U hU u G hu hclosed hnonneg hslice hmem htrace j ζ hζrange
    simpa only [τ,Dj,rj,kj,wj,V0,T] using h
  rcases hdetail with ⟨hzeroRamp,hpointRamp,havgRamp,hτ⟩
  have htimeBound : ∀ ε : ℝ, 0 < ε →
      let χε : ℝ → ℝ := fun t => max 0 (min (t/ε) 1)
      ∫⁻ z, ENNReal.ofReal
        (wj z^2 * PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χε z *
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χε) z|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
      ENNReal.ofReal ε⁻¹ *
        ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
          ENNReal.ofReal (wj (x,t)^2*ζ x^2) := by
    intro ε hε
    dsimp only [dr811_initialTimeRamp]
    exact dr811_ramp_time_term_bound_all Dj hDmeas ε θ hε ζ
      hζsmooth hζrange wj hWmeas
  have hτspec : ∀ ε : ℝ, 0 < ε → ε < θ →
      τ ε = ENNReal.ofReal ε⁻¹ *
        (∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
          ENNReal.ofReal (wj (x,t)^2*ζ x^2)) := by
    intro ε hε hεθ
    rfl
  have hDR1 : ∀ ε : ℝ, 0 < ε →
      essSup (fun t => ∫⁻ x in Dj,
        ENNReal.ofReal
          ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) (x,t))^2 *
            wj (x,t)^2)) (volume.restrict (Ioo (0:ℝ) θ)) +
      ∫⁻ z, ENNReal.ofReal
        ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^2 *
          ‖gj z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
      ENNReal.ofReal Cp *
        (∫⁻ z, ENNReal.ofReal
          (wj z^p.val *
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
              (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z‖^p.val +
           wj z^2 *
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-1) *
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
              (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) := by
    intro ε hε
    have h := (hramps ε hε).2.2.2.2.2.1
    exact h
  let slice : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in Dj,
    ENNReal.ofReal (ζ x^2*wj (x,t)^2)
  let gradEnergy : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (ζ z.1^2*‖gj z‖^p.val)
  have hζmeas : AEMeasurable (fun z : PParabolic.Space n × ℝ => ζ z.1)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) := by
    have hc : Continuous (fun z : PParabolic.Space n × ℝ => ζ z.1) :=
      hζsmooth.continuous.comp continuous_fst
    exact hc.measurable.aemeasurable
  have hnormmeas : AEMeasurable (fun z : PParabolic.Space n × ℝ => ‖gj z‖)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) := hGmeas.norm
  have hgradEnergyMeas : AEMeasurable gradEnergy
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) := by
    exact ((hζmeas.pow_const 2).mul (hnormmeas.pow_const p.val)).ennreal_ofReal
  have hcompact : ∀ δ : ℝ, 0 < δ → δ < θ →
      essSup slice (volume.restrict (Ioo δ θ)) +
        ∫⁻ z in Dj ×ˢ Ioo δ θ, gradEnergy z ∂volume ≤
      ENNReal.ofReal Cp * spatialBound := by
    intro δ hδ hδθ
    have h := dr811_compact_endpoint_energy_of_ramps p Cp Dj hDmeas
      δ θ hδ hδθ ζ hζsmooth Lζ hζlip hζrange wj
      (fun z => le_max_right _ _) gj hWmeas spatialBound hspatial τ hτ hτspec hDR1
    simpa only [slice,gradEnergy,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,
      ← Measure.volume_eq_prod] using h
  have hfull := dr811_endpoint_energy_from_compacts Dj hDmeas θ hθ
    slice gradEnergy hgradEnergyMeas (ENNReal.ofReal Cp*spatialBound) hcompact
  let rnext : ℝ := 1/2+(1/2:ℝ)^(j+2)
  let rmid : ℝ := rnext+(rj-rnext)*3/4
  let Dmid : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rmid}
  let Qmid : Set (PParabolic.Space n × ℝ) := Dmid ×ˢ Ioo (0:ℝ) θ
  let Fj : PParabolic.Space n × ℝ → ℝ := fun z => wj z*η z.1
  let Hj : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    η z.1 • gj z + wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1
  have hpowers : (1/2:ℝ)^(j+2) ≤ (1/2:ℝ)^(j+1) := by
    rw [show j+2=(j+1)+1 by omega, pow_succ]
    calc
      (1/2:ℝ)^(j+1)*(1/2) ≤ (1/2:ℝ)^(j+1)*1 :=
        mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (1/2:ℝ)^(j+1) := by ring
  have hrnextle : rnext ≤ rj := by
    dsimp [rnext,rj]
    linarith
  have hrnextpos : 0 < rnext := by dsimp [rnext]; positivity
  have hrmidle : rmid ≤ rj := by
    dsimp [rmid]
    nlinarith [hrnextle]
  have hrmidpos : 0 < rmid := by
    dsimp [rmid]
    nlinarith [hrnextpos,hrnextle]
  have hDmidSub : Dmid ⊆ Dj := by
    intro x hx i
    exact (hx i).trans_le hrmidle
  have hDmidK0 : Dmid ⊆ K0 := by
    intro x hx i
    exact (hx i).trans_le (hrmidle.trans hrjle)
  have hQmidSub : Qmid ⊆ Qj := by
    rintro z ⟨hx,ht⟩
    exact ⟨hDmidSub hx,ht⟩
  have hQmidBase : Qmid ⊆ K0 ×ˢ Ioo (0:ℝ) θ :=
    Set.prod_mono hDmidK0 (Set.Subset.rfl)
  have hDmidOpen : IsOpen Dmid := by
    dsimp only [Dmid]
    rw [← dr811_ball_coordinate_cube (n := n) hrmidpos]
    exact Metric.isOpen_ball
  have hDmidMeas : MeasurableSet Dmid := hDmidOpen.measurableSet
  have hQmidEq : Dmid ×ˢ Ioo (0:ℝ) θ = Qmid := by
    ext z
    rfl
  have hμmid : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ = volume.restrict Qmid := by
    rw [← hQmidEq]
    dsimp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have hμmidle : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ ≤
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ := by
    rw [hμmid,hμ]
    exact Measure.restrict_mono hQmidSub le_rfl
  have hWmeasMid : AEMeasurable wj (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) :=
    hWmeas.mono_measure hμmidle
  have hμbase : (volume.restrict K0).prod
      (volume.restrict (Ioo (0:ℝ) θ)) =
        volume.restrict (K0 ×ˢ Ioo (0:ℝ) θ) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have hnonnegBase : ∀ᵐ z ∂volume.restrict (K0 ×ˢ Ioo (0:ℝ) θ),
      0 ≤ V0 z := by
    rw [← hμbase]
    exact hnonneg0
  have hnonnegMid : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ, 0 ≤ V0 z := by
    rw [hμmid]
    have hle : volume.restrict Qmid ≤ volume.restrict (K0 ×ˢ Ioo (0:ℝ) θ) :=
      Measure.restrict_mono hQmidBase le_rfl
    exact Filter.Eventually.filter_mono (MeasureTheory.ae_mono hle) hnonnegBase
  have hEtaZeta : ∀ x, η x ≠ 0 → ζ x = 1 := by
    obtain ⟨N,_hNopen,hηN,hNζ⟩ := hneighborhood
    intro x hηx
    apply hNζ x (hηN (subset_closure (Function.mem_support.mpr hηx)))
  let Cgrad : ℝ := (64*(n:ℝ))*(2:ℝ)^j
  have hgradEta : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ Cgrad := by
    intro x
    dsimp [Cgrad]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hgradSum x)
  have hkjle1 : kj ≤ 1 := by simpa [kj,rj] using hrjle
  have hErrorRaw := dr811_cutoff_gradient_error_bound p Dmid θ kj Cgrad
    hDmidMeas V0 wj rfl η hWmeasMid hnonnegMid hkjle1 hgradEta
  have hCgradPow : Cgrad^p.val =
      (64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ)) := by
    dsimp [Cgrad]
    rw [Real.mul_rpow (by positivity) (by positivity)]
    have hpow : ((2:ℝ)^j)^p.val = (2:ℝ)^(p.val*(j:ℝ)) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      rw [mul_comm]
    rw [hpow]
  have hLowSubAj :
      (Dmid ×ˢ Ioo (0:ℝ) θ) ∩ {z | V0 z < kj} ⊆ Aj := by
    intro z hz
    exact ⟨⟨hDmidSub hz.1.1,hz.1.2⟩,hz.2⟩
  have hError :
      ∫⁻ z, ENNReal.ofReal
        (wj z^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ ≤ spatialBound := by
    calc
      _ ≤ ENNReal.ofReal (Cgrad^p.val) *
          volume ((Dmid ×ˢ Ioo (0:ℝ) θ) ∩ {z | V0 z < kj}) := by
        simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hErrorRaw
      _ = ENNReal.ofReal ((64*(n:ℝ))^p.val*
            (2:ℝ)^(p.val*(j:ℝ))) *
          volume ((Dmid ×ˢ Ioo (0:ℝ) θ) ∩ {z | V0 z < kj}) := by
        rw [hCgradPow]
      _ ≤ spatialBound := by
        dsimp [spatialBound,Aj,Qj]
        exact mul_le_mul_of_nonneg_left (measure_mono hLowSubAj) (by positivity)
  let errorDensity : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (wj z^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖^p.val)
  have hgradηContinuous : Continuous
      (fun z : PParabolic.Space n × ℝ => PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) := by
    exact (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
      (hηsmooth.of_le (by norm_num))).comp continuous_fst
  have herrorMeas : AEMeasurable errorDensity
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) := by
    have hwpow : AEMeasurable (fun z => wj z^p.val)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) := hWmeasMid.pow_const _
    have hgradpow : AEMeasurable
        (fun z => ‖PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖^p.val)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) :=
      hgradηContinuous.norm.aemeasurable.pow_const _
    exact (hwpow.mul hgradpow).ennreal_ofReal
  have hgradEnergyMeasMid : AEMeasurable gradEnergy
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) :=
    hgradEnergyMeas.mono_measure hμmidle
  have hSlicePoint : ∀ t : ℝ,
      (∫⁻ x in Dmid, ENNReal.ofReal (Fj (x,t)^2)) ≤ slice t := by
    intro t
    calc
      _ ≤ ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2) :=
        lintegral_mono_set hDmidSub
      _ ≤ slice t := by
        apply lintegral_mono
        intro x
        by_cases hηx : η x = 0
        · simp [Fj,hηx]
        · have hζx := hEtaZeta x hηx
          apply ENNReal.ofReal_le_ofReal
          dsimp only [Fj]
          rw [hζx]
          have hηsq : η x^2 ≤ 1 := by nlinarith [(hηrange x).1,(hηrange x).2]
          calc
            (wj (x,t)*η x)^2 = η x^2*wj (x,t)^2 := by ring
            _ ≤ 1*wj (x,t)^2 :=
              mul_le_mul_of_nonneg_right hηsq (sq_nonneg (wj (x,t)))
            _ = 1^2*wj (x,t)^2 := by norm_num
  have hSupF : essSup (fun t => ∫⁻ x in Dmid,
        ENNReal.ofReal (Fj (x,t)^2))
        (volume.restrict (Ioo (0:ℝ) θ)) ≤ essSup slice
          (volume.restrict (Ioo (0:ℝ) θ)) :=
    essSup_mono_ae (Filter.Eventually.of_forall hSlicePoint)
  have hgradF :
      ∫⁻ z, ENNReal.ofReal (‖Hj z‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ ≤
      ENNReal.ofReal ((2:ℝ)^p.val) *
        ((∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ)+spatialBound) := by
    let f1 : PParabolic.Space n × ℝ → ℝ := fun z => ζ z.1^2*‖gj z‖^p.val
    let f2 : PParabolic.Space n × ℝ → ℝ := fun z =>
      wj z^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖^p.val
    have hf10 : ∀ z, 0 ≤ f1 z := by
      intro z
      dsimp [f1]
      positivity
    have hf20 : ∀ z, 0 ≤ f2 z := by
      intro z
      dsimp [f2]
      positivity
    have hpoint : ∀ z,
        ENNReal.ofReal (‖Hj z‖^p.val) ≤
          ENNReal.ofReal ((2:ℝ)^p.val*(f1 z+f2 z)) := by
      intro z
      have hfirst : ‖η z.1 • gj z‖^p.val ≤ f1 z := by
        by_cases hηx : η z.1 = 0
        · simp only [smul_eq_zero.mpr (Or.inl hηx), norm_zero,
            Real.zero_rpow (ne_of_gt p.pos)]
          exact mul_nonneg (sq_nonneg (ζ z.1))
            (Real.rpow_nonneg (norm_nonneg (gj z)) _)
        · have hζx := hEtaZeta z.1 hηx
          dsimp only [f1]
          rw [hζx]
          have hη0 := (hηrange z.1).1
          have hη1 := (hηrange z.1).2
          rw [norm_smul,Real.norm_of_nonneg hη0,
            Real.mul_rpow hη0 (norm_nonneg _)]
          calc
            η z.1^p.val*‖gj z‖^p.val ≤ 1^p.val*‖gj z‖^p.val :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hη0 hη1 p.pos.le)
                (Real.rpow_nonneg (norm_nonneg (gj z)) _)
            _ = 1^2*‖gj z‖^p.val := by simp
      have hsecond : ‖wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖^p.val = f2 z := by
        dsimp [f2]
        rw [norm_smul,Real.norm_of_nonneg (le_max_right _ _),
          Real.mul_rpow (le_max_right _ _) (norm_nonneg _)]
      have hsum := dr811_norm_add_rpow p
        (η z.1 • gj z) (wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)
      apply ENNReal.ofReal_le_ofReal
      calc
        ‖Hj z‖^p.val ≤ (2:ℝ)^p.val *
            (‖η z.1 • gj z‖^p.val+
              ‖wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖^p.val) := by
          simpa [Hj] using hsum
        _ ≤ (2:ℝ)^p.val*(f1 z+f2 z) := by
          exact mul_le_mul_of_nonneg_left
            (add_le_add hfirst (le_of_eq hsecond))
            (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _)
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal ((2:ℝ)^p.val*(f1 z+f2 z))
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ :=
        lintegral_mono_ae (Filter.Eventually.of_forall hpoint)
      _ = ENNReal.ofReal ((2:ℝ)^p.val) *
          ((∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ)+
            ∫⁻ z, errorDensity z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) := by
        have heq : (fun z => ENNReal.ofReal
            ((2:ℝ)^p.val*(f1 z+f2 z))) = fun z =>
              ENNReal.ofReal ((2:ℝ)^p.val) *
                (gradEnergy z+errorDensity z) := by
          funext z
          rw [ENNReal.ofReal_mul
              (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _),
            ENNReal.ofReal_add (hf10 z) (hf20 z)]
        rw [heq,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right' _ herrorMeas]
      _ ≤ ENNReal.ofReal ((2:ℝ)^p.val) *
          ((∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ)+spatialBound) := by
        apply mul_le_mul_of_nonneg_left _ (bot_le)
        have hOuter : ∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ ≤
            ∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ := by
          rw [hμmid,hμ]
          exact lintegral_mono_set hQmidSub
        exact add_le_add hOuter hError
  have h2pow : ENNReal.ofReal ((2:ℝ)^p.val) ≤ 4 := by
    have hreal : (2:ℝ)^p.val ≤ 4 := by
      calc
        (2:ℝ)^p.val ≤ (2:ℝ)^2 :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2.le
        _ = 4 := by norm_num
    calc
      ENNReal.ofReal ((2:ℝ)^p.val) ≤ ENNReal.ofReal (4:ℝ) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = 4 := by norm_num
  have hscaleSlice : essSup slice
      (volume.restrict (Ioo (0:ℝ) θ)) ≤
        4*essSup slice (volume.restrict (Ioo (0:ℝ) θ)) := by
    calc
      _ = 1*essSup slice (volume.restrict (Ioo (0:ℝ) θ)) := by simp
      _ ≤ 4*essSup slice (volume.restrict (Ioo (0:ℝ) θ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) bot_le
  have hbaseBound : essSup slice (volume.restrict (Ioo (0:ℝ) θ))+
        (∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ)+spatialBound ≤
      (ENNReal.ofReal Cp+1)*spatialBound := by
    calc
      _ ≤ ENNReal.ofReal Cp*spatialBound+spatialBound :=
        add_le_add hfull le_rfl
      _ = (ENNReal.ofReal Cp+1)*spatialBound := by rw [add_mul]; simp
  have hconst : ENNReal.ofReal (4*(Cp+1)) =
      4*(ENNReal.ofReal Cp+1) := by
    dsimp only [Cp]
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add hCp.le (by norm_num)]
    norm_num
  have hFbound :
      essSup (fun t => ∫⁻ x in Dmid,
          ENNReal.ofReal (Fj (x,t)^2))
          (volume.restrict (Ioo (0:ℝ) θ))+
        ∫⁻ z, ENNReal.ofReal (‖Hj z‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ ≤
        ENNReal.ofReal (4*(Cp+1))*spatialBound := by
    calc
      _ ≤ essSup slice (volume.restrict (Ioo (0:ℝ) θ))+
            ENNReal.ofReal ((2:ℝ)^p.val)*
              ((∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ)+spatialBound) :=
        add_le_add hSupF hgradF
      _ ≤ essSup slice (volume.restrict (Ioo (0:ℝ) θ))+
            4*((∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ)+spatialBound) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_right h2pow (add_nonneg bot_le bot_le))
      _ ≤ 4*(essSup slice (volume.restrict (Ioo (0:ℝ) θ))+
            (∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ)+spatialBound) := by
        calc
          _ = essSup slice (volume.restrict (Ioo (0:ℝ) θ))+
                (4*(∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ)+
                  4*spatialBound) := by rw [mul_add]
          _ ≤ 4*essSup slice (volume.restrict (Ioo (0:ℝ) θ))+
                (4*(∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ)+
                  4*spatialBound) := add_le_add hscaleSlice le_rfl
          _ = _ := by rw [mul_add,mul_add]; ac_rfl
      _ ≤ 4*((ENNReal.ofReal Cp+1)*spatialBound) :=
        mul_le_mul_of_nonneg_left hbaseBound (by norm_num)
      _ = ENNReal.ofReal (4*(Cp+1))*spatialBound := by rw [hconst]; ac_rfl
  have hFsliceEq (t : ℝ) :
      (∫⁻ x in Dmid, ENNReal.ofReal (Fj (x,t)^2)) =
        ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2) := by
    apply dr811_restrict_energy_eq volume Dmid Dj hDmidMeas hDmeas hDmidSub
    intro x _hxD hxmid
    have hz := dr811_cutoff_zero_outside η Dmid hηsupport hxmid
    simp [Fj, hz.1]
  have hHintegralEq :
      (∫⁻ z, ENNReal.ofReal (‖Hj z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) =
        ∫⁻ z, ENNReal.ofReal (‖Hj z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ := by
    rw [hμmid,hμ]
    apply dr811_restrict_energy_eq volume Qmid Qj
      (hDmidMeas.prod measurableSet_Ioo) (hDmeas.prod measurableSet_Ioo) hQmidSub
    intro z hzQ hzmid
    have hxmid : z.1 ∉ Dmid := by
      intro hx
      exact hzmid ⟨hx,hzQ.2⟩
    have hz := dr811_cutoff_zero_outside η Dmid hηsupport hxmid
    simp [Hj, hz.1, hz.2, ne_of_gt p.pos]
  have hFboundDj :
      essSup (fun t => ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2))
          (volume.restrict (Ioo (0:ℝ) θ)) +
        ∫⁻ z, ENNReal.ofReal (‖Hj z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
        ENNReal.ofReal (4*(Cp+1))*spatialBound := by
    have hslices : (fun t => ∫⁻ x in Dmid, ENNReal.ofReal (Fj (x,t)^2)) =
        (fun t => ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2)) := funext hFsliceEq
    rw [← hslices, ← hHintegralEq]
    exact hFbound
  refine ⟨ζ,Lζ,hζlip,hζrange,hζsmooth,hζcompact,hζsupport,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [τ,Dj,rj,kj,wj,V0,T] using hτ
  · simpa only [Dj,rj,kj,wj,V0,T] using htimeBound
  · simpa only [Dj,wj] using hzeroRamp
  · simpa only [Dj,wj,V0] using hpointRamp
  · simpa only [Dj,wj,V0,K0] using havgRamp
  · simpa only [slice,gradEnergy,spatialBound,gj,Aj,Qj,Dj,wj,kj,V0,T] using hfull
  · refine ⟨η,hηrange,hηsmooth,hηcompact,?_,hηplateau, hneighborhood,
      hgradSum,?_,?_,?_,?_,?_,?_,hζgrad,hramps⟩
    · simpa only [Dmid,rmid,rnext,rj] using hηsupport
    · simpa only [PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn,Dmid,rmid,rnext,rj,kj,wj,Fj,Hj,gj,V0,T]
        using hFenergy
    · simpa only [Dmid,rmid,rnext,rj,kj,wj,Fj,Hj,gj,V0,T] using hzeroTrace
    · simpa only [spatialBound,Aj,Qj,Dj,Dmid,rmid,rnext,rj,kj,wj,Fj,Hj,gj,V0,T]
        using hFbound
    · simpa only [Dj,Dmid,rmid,rnext,rj,kj,wj,Fj,Hj,gj,V0,T] using hFsliceEq
    · simpa only [hμ,Dj,Dmid,rmid,rnext,rj,kj,wj,Fj,Hj,gj,V0,T,Qj] using hHintegralEq
    · simpa only [hμ,spatialBound,Aj,Qj,Dj,Dmid,rmid,rnext,rj,kj,wj,Fj,Hj,gj,V0,T]
        using hFboundDj

private theorem dr811_step3_claim2_fixed {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (hp2 : p.val < 2) (y : PParabolic.Space n) (s R M θ : ℝ) (hR : 0 < R)
    (hM : 0 < M) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hclosed : closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
      Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U)
    (hnonneg : ∀ᵐ z ∂((volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
      (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z)
    (hslice : ∀ᵐ x ∂volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s))
    (hmem : MemLp (fun x => u (x,s)) 1
      (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h,
        eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
      (𝓝[>] 0) (𝓝 0))
    (ηseq ζseq : ℕ → PParabolic.Space n → ℝ) (Lηseq Lζseq : ℕ → NNReal)
    (hgeom :
    ∀ j : ℕ,
      let rj : ℝ := 1/2 + (1/2:ℝ)^(j+1);
      let η := ηseq j;
      let ζ := ζseq j;
      let rnext : ℝ := 1/2 + (1/2:ℝ)^(j+2);
      let rmid : ℝ := rnext + (rj-rnext)*3/4;
      let Lη := Lηseq j;
      let Lζ := Lζseq j;
        LipschitzWith Lη η ∧ LipschitzWith Lζ ζ ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ {x | ∀ i, |x i| < rmid} ∧
        (∀ x, (∀ i, |x i| < rnext) → η x = 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
        tsupport ζ ⊆ {x | ∀ i, |x i| < rj} ∧
        (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport η ⊆ N ∧
          ∀ x ∈ N, ζ x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ + ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤
          (64*(n:ℝ))*(2:ℝ)^j)) :
    let Cp : ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2
    0 < Cp ∧
    let T : ℝ := M^(2-p.val)*R^p.val
    let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u
    let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R T M G
    ∀ j : ℕ,
      let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
      let kj : ℝ := 1/2+(1/2:ℝ)^(j+1)
      let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
      let Qj : Set (PParabolic.Space n × ℝ) :=
        {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo 0 θ}
      let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V0 z < kj}
      let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V0 z) 0
      let ζ := ζseq j;
      let Lζ := Lζseq j;
        LipschitzWith Lζ ζ ∧ (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ Dj ∧
        Tendsto (fun ε : ℝ => ENNReal.ofReal ε⁻¹ *
          ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
            ENNReal.ofReal (wj (x,t)^2*ζ x^2)) (𝓝[>] 0) (𝓝 0) ∧
        (∀ ε : ℝ, 0 < ε →
          let χε : ℝ → ℝ := fun t => max 0 (min (t/ε) 1)
          ∫⁻ z, ENNReal.ofReal
            (wj z^2 * PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χε z *
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χε) z|)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal ε⁻¹ *
              ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
                ENNReal.ofReal (wj (x,t)^2*ζ x^2)) ∧
        (∀ᵐ x ∂volume.restrict Dj, wj (x,0) = 0) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
          ∀ᵐ x ∂volume.restrict Dj,
            wj (x,t)^2*ζ x^2 ≤ |V0 (x,t)-V0 (x,0)|) ∧
        (∀ ε : ℝ, 0 < ε → ε < θ →
          ENNReal.ofReal ε⁻¹ *
            ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
              ENNReal.ofReal (wj (x,t)^2*ζ x^2) ≤
          ENNReal.ofReal ε⁻¹ *
            ∫⁻ t in Ioo (0:ℝ) ε,
              eLpNorm (fun x => V0 (x,t)-V0 (x,0)) 1
                (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < (1:ℝ)})) ∧
        (essSup (fun t => ∫⁻ x in Dj,
            ENNReal.ofReal (ζ x^2*wj (x,t)^2))
            (volume.restrict (Ioo (0:ℝ) θ)) +
          ∫⁻ z, ENNReal.ofReal
            (ζ z.1^2 * ‖if V0 z < kj then -G0 z else 0‖^p.val)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
          ENNReal.ofReal Cp *
            (ENNReal.ofReal
              ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) * volume Aj)) ∧
        let η := ηseq j;
            let rnext : ℝ := 1/2+(1/2:ℝ)^(j+2)
            let rmid : ℝ := rnext+(rj-rnext)*3/4
            let Dmid : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rmid}
            let Fj : PParabolic.Space n × ℝ → ℝ := fun z => wj z*η z.1
            let Hj : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
              η z.1 • (if V0 z < kj then -G0 z else 0) +
                wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1
            (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
            ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
            tsupport η ⊆ Dmid ∧
            (∀ x, (∀ i, |x i| < rnext) → η x = 1) ∧
            (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport η ⊆ N ∧
              ∀ x ∈ N, ζ x = 1) ∧
            (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖+
              ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Dmid 0 θ Fj Hj ∧
            (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
              ∃ f : PParabolic.FunctionSpaces.W10pFunction Dmid p.q,
                (fun x => Fj (x,t)) =ᵐ[volume.restrict Dmid]
                  f.toW1pFunction.toFun ∧
                (fun x => η x • (if V0 (x,t) < kj then -G0 (x,t) else 0) +
                  wj (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient η x) =ᵐ[volume.restrict Dmid]
                  (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x))) ∧
            (essSup (fun t => ∫⁻ x in Dmid,
                ENNReal.ofReal (Fj (x,t)^2))
                (volume.restrict (Ioo (0:ℝ) θ)) +
              ∫⁻ z, ENNReal.ofReal (‖Hj z‖^p.val)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ ≤
              ENNReal.ofReal (4*(Cp+1)) *
                (ENNReal.ofReal
                  ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) * volume Aj)) ∧
            (∀ t : ℝ, (∫⁻ x in Dmid, ENNReal.ofReal (Fj (x,t)^2)) =
              ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2)) ∧
            ((∫⁻ z, ENNReal.ofReal (‖Hj z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) =
              ∫⁻ z in Qj, ENNReal.ofReal (‖Hj z‖^p.val) ∂volume) ∧
            (essSup (fun t => ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2))
                (volume.restrict (Ioo (0:ℝ) θ)) +
              ∫⁻ z in Qj, ENNReal.ofReal (‖Hj z‖^p.val) ∂volume ≤
              ENNReal.ofReal (4*(Cp+1)) *
                (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) * volume Aj)) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
        (∀ ε : ℝ, 0 < ε →
          let χε : ℝ → ℝ := fun t => max 0 (min (t/ε) 1)
          let φ : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χε
          LipschitzWith (Lζ+Real.toNNReal ε⁻¹) φ ∧
          (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
          (∀ t ∈ Icc (0:ℝ) θ,
            tsupport (fun x : PParabolic.Space n => φ (x,t)) ⊆ closure Dj) ∧
          (∀ x, φ (x,0)=0) ∧
          (∀ᵐ t ∂volume.restrict (Ioo 0 θ),
            PParabolic.FunctionSpaces.HasWeakGradientOn Dj (fun x => wj (x,t))
              (fun x i => if V0 (x,t)<kj then -G0 (x,t) i else 0)) ∧
          (essSup (fun t => ∫⁻ x in Dj,
              ENNReal.ofReal (φ (x,t)^2*wj (x,t)^2))
              (volume.restrict (Ioo 0 θ)) +
            ∫⁻ z, ENNReal.ofReal
              (φ z^2 * ‖if V0 z < kj then -G0 z else 0‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal Cp *
              ∫⁻ z, ENNReal.ofReal
                (wj z^p.val*φ z^(2-p.val)*
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val +
                 wj z^2*φ z^(2-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z|)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) ∧
          (∫⁻ z, ENNReal.ofReal
              (wj z^p.val*φ z^(2-p.val)*
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
              volume Aj)):= by
  let T : ℝ := M^(2-p.val)*R^p.val
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s R T
  let U0 : Set (PParabolic.Space n × ℝ) := F ⁻¹' U
  let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u
  let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R T M G
  have hstep3 := dr811_step3_claim1_fixed p hn hp2 y s R M θ hR hM hθ hθ1
    U hU u G hu hclosed hnonneg hslice hmem htrace ηseq ζseq Lηseq Lζseq hgeom
  let Cp : ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2
  rcases hstep3 with ⟨hCp,hdata⟩
  refine ⟨hCp,?_⟩
  dsimp only
  intro j
  let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
  let kj : ℝ := 1/2+(1/2:ℝ)^(j+1)
  let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
  let Qj : Set (PParabolic.Space n × ℝ) :=
    {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo 0 θ}
  let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V0 z < kj}
  let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V0 z) 0
  let η := ηseq j
  let ζ := ζseq j
  let Lζ := Lζseq j
  have hd := hdata j
  dsimp only at hd
  rcases hd with ⟨hζlip,hζrange,hζsmooth,hζcompact,hζsupport,hζgrad,
    hramps,hcutoffs⟩
  rcases hcutoffs with ⟨hηrange,hηsmooth,hηcompact,hηsupport,
    hηplateau,hneighborhood,hgradSum,hWraw,hFenergy,hzeroTrace⟩
  have hstep1 := dr811_step1_claim1 p hn hp2 y s R M θ hR hM hθ hθ1
    U hU u G hu hclosed hnonneg hslice hmem htrace
  rcases hstep1 with ⟨_hopen,hclosure,_hflux,_hV0,hnonneg0,
    _hslice0,_hmem0,_hidentity,_htrace0⟩
  let K0 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  have hrjpos : 0 < rj := by dsimp [rj]; positivity
  have hrjle : rj ≤ 1 := by
    have hp : (1/2:ℝ)^(j+1) ≤ 1/2 := by
      rw [pow_succ]
      calc
        (1/2:ℝ)^j*(1/2:ℝ) ≤ 1*(1/2:ℝ) :=
          mul_le_mul_of_nonneg_right
            (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
        _ = 1/2 := by ring
    dsimp [rj]
    linarith
  have hDjopen : IsOpen Dj := by
    dsimp only [Dj]
    rw [← dr811_ball_coordinate_cube (n := n) hrjpos]
    exact Metric.isOpen_ball
  have hDmeas : MeasurableSet Dj := hDjopen.measurableSet
  have hQeq : Dj ×ˢ Ioo (0:ℝ) θ = Qj := by
    ext z
    rfl
  have hQsub : Qj ⊆ U0 := by
    intro z hz
    apply hclosure
    apply subset_closure
    refine ⟨?_,⟨hz.2.1.le,hz.2.2.le⟩⟩
    intro i
    exact (hz.1 i).trans_le hrjle
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ = volume.restrict Qj := by
    rw [← hQeq]
    dsimp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have hμle : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤ volume.restrict U0 := by
    rw [hμ]
    exact Measure.restrict_mono hQsub le_rfl
  have hWmeas : AEMeasurable wj (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) := by
    have hW : AEMeasurable wj (volume.restrict U0) := hWraw.1.aemeasurable
    rw [hμ]
    exact hW.mono_measure (Measure.restrict_mono hQsub le_rfl)
  let gj : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    if V0 z < kj then -G0 z else 0
  have hGmeas : AEMeasurable gj (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) := by
    have hG : AEMeasurable gj (volume.restrict U0) := hWraw.2.1.aemeasurable
    rw [hμ]
    exact hG.mono_measure (Measure.restrict_mono hQsub le_rfl)
  let spatialBound : ℝ≥0∞ :=
    ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) * volume Aj
  have hspatial : ∀ ε : ℝ, 0 < ε →
      ∫⁻ z, ENNReal.ofReal
        (wj z^p.val *
          (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-p.val) *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤ spatialBound := by
    intro ε hε
    have h := (hramps ε hε).2.2.2.2.2.2
    exact h
  let τ : ℝ → ℝ≥0∞ := fun ε => ENNReal.ofReal ε⁻¹ *
    ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
      ENNReal.ofReal (wj (x,t)^2*ζ x^2)
  have hdetail :
      (∀ᵐ x ∂volume.restrict Dj, wj (x,0) = 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
        ∀ᵐ x ∂volume.restrict Dj,
          wj (x,t)^2*ζ x^2 ≤ |V0 (x,t)-V0 (x,0)|) ∧
      (∀ ε : ℝ, 0 < ε → ε < θ →
        ENNReal.ofReal ε⁻¹ *
          ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
            ENNReal.ofReal (wj (x,t)^2*ζ x^2) ≤
        ENNReal.ofReal ε⁻¹ *
          ∫⁻ t in Ioo (0:ℝ) ε,
            eLpNorm (fun x => V0 (x,t)-V0 (x,0)) 1
              (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < (1:ℝ)})) ∧
      Tendsto τ (𝓝[>] 0) (𝓝 0) := by
    have h := dr811_initial_ramp_time_error_tendsto_source p hn hp2
      y s R M θ hR hM hθ hθ1 U hU u G hu hclosed hnonneg hslice hmem htrace j ζ hζrange
    simpa only [τ,Dj,rj,kj,wj,V0,T] using h
  rcases hdetail with ⟨hzeroRamp,hpointRamp,havgRamp,hτ⟩
  have htimeBound : ∀ ε : ℝ, 0 < ε →
      let χε : ℝ → ℝ := fun t => max 0 (min (t/ε) 1)
      ∫⁻ z, ENNReal.ofReal
        (wj z^2 * PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χε z *
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χε) z|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
      ENNReal.ofReal ε⁻¹ *
        ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
          ENNReal.ofReal (wj (x,t)^2*ζ x^2) := by
    intro ε hε
    dsimp only [dr811_initialTimeRamp]
    exact dr811_ramp_time_term_bound_all Dj hDmeas ε θ hε ζ
      hζsmooth hζrange wj hWmeas
  have hτspec : ∀ ε : ℝ, 0 < ε → ε < θ →
      τ ε = ENNReal.ofReal ε⁻¹ *
        (∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
          ENNReal.ofReal (wj (x,t)^2*ζ x^2)) := by
    intro ε hε hεθ
    rfl
  have hDR1 : ∀ ε : ℝ, 0 < ε →
      essSup (fun t => ∫⁻ x in Dj,
        ENNReal.ofReal
          ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) (x,t))^2 *
            wj (x,t)^2)) (volume.restrict (Ioo (0:ℝ) θ)) +
      ∫⁻ z, ENNReal.ofReal
        ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^2 *
          ‖gj z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
      ENNReal.ofReal Cp *
        (∫⁻ z, ENNReal.ofReal
          (wj z^p.val *
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
              (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z‖^p.val +
           wj z^2 *
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε) z)^(2-1) *
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
              (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (dr811_initialTimeRamp ε)) z|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) := by
    intro ε hε
    have h := (hramps ε hε).2.2.2.2.2.1
    exact h
  let slice : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in Dj,
    ENNReal.ofReal (ζ x^2*wj (x,t)^2)
  let gradEnergy : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (ζ z.1^2*‖gj z‖^p.val)
  have hζmeas : AEMeasurable (fun z : PParabolic.Space n × ℝ => ζ z.1)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) := by
    have hc : Continuous (fun z : PParabolic.Space n × ℝ => ζ z.1) :=
      hζsmooth.continuous.comp continuous_fst
    exact hc.measurable.aemeasurable
  have hnormmeas : AEMeasurable (fun z : PParabolic.Space n × ℝ => ‖gj z‖)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) := hGmeas.norm
  have hgradEnergyMeas : AEMeasurable gradEnergy
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) := by
    exact ((hζmeas.pow_const 2).mul (hnormmeas.pow_const p.val)).ennreal_ofReal
  have hcompact : ∀ δ : ℝ, 0 < δ → δ < θ →
      essSup slice (volume.restrict (Ioo δ θ)) +
        ∫⁻ z in Dj ×ˢ Ioo δ θ, gradEnergy z ∂volume ≤
      ENNReal.ofReal Cp * spatialBound := by
    intro δ hδ hδθ
    have h := dr811_compact_endpoint_energy_of_ramps p Cp Dj hDmeas
      δ θ hδ hδθ ζ hζsmooth Lζ hζlip hζrange wj
      (fun z => le_max_right _ _) gj hWmeas spatialBound hspatial τ hτ hτspec hDR1
    simpa only [slice,gradEnergy,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,
      ← Measure.volume_eq_prod] using h
  have hfull := dr811_endpoint_energy_from_compacts Dj hDmeas θ hθ
    slice gradEnergy hgradEnergyMeas (ENNReal.ofReal Cp*spatialBound) hcompact
  let rnext : ℝ := 1/2+(1/2:ℝ)^(j+2)
  let rmid : ℝ := rnext+(rj-rnext)*3/4
  let Dmid : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rmid}
  let Qmid : Set (PParabolic.Space n × ℝ) := Dmid ×ˢ Ioo (0:ℝ) θ
  let Fj : PParabolic.Space n × ℝ → ℝ := fun z => wj z*η z.1
  let Hj : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    η z.1 • gj z + wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1
  have hpowers : (1/2:ℝ)^(j+2) ≤ (1/2:ℝ)^(j+1) := by
    rw [show j+2=(j+1)+1 by omega, pow_succ]
    calc
      (1/2:ℝ)^(j+1)*(1/2) ≤ (1/2:ℝ)^(j+1)*1 :=
        mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (1/2:ℝ)^(j+1) := by ring
  have hrnextle : rnext ≤ rj := by
    dsimp [rnext,rj]
    linarith
  have hrnextpos : 0 < rnext := by dsimp [rnext]; positivity
  have hrmidle : rmid ≤ rj := by
    dsimp [rmid]
    nlinarith [hrnextle]
  have hrmidpos : 0 < rmid := by
    dsimp [rmid]
    nlinarith [hrnextpos,hrnextle]
  have hDmidSub : Dmid ⊆ Dj := by
    intro x hx i
    exact (hx i).trans_le hrmidle
  have hDmidK0 : Dmid ⊆ K0 := by
    intro x hx i
    exact (hx i).trans_le (hrmidle.trans hrjle)
  have hQmidSub : Qmid ⊆ Qj := by
    rintro z ⟨hx,ht⟩
    exact ⟨hDmidSub hx,ht⟩
  have hQmidBase : Qmid ⊆ K0 ×ˢ Ioo (0:ℝ) θ :=
    Set.prod_mono hDmidK0 (Set.Subset.rfl)
  have hDmidOpen : IsOpen Dmid := by
    dsimp only [Dmid]
    rw [← dr811_ball_coordinate_cube (n := n) hrmidpos]
    exact Metric.isOpen_ball
  have hDmidMeas : MeasurableSet Dmid := hDmidOpen.measurableSet
  have hQmidEq : Dmid ×ˢ Ioo (0:ℝ) θ = Qmid := by
    ext z
    rfl
  have hμmid : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ = volume.restrict Qmid := by
    rw [← hQmidEq]
    dsimp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have hμmidle : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ ≤
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ := by
    rw [hμmid,hμ]
    exact Measure.restrict_mono hQmidSub le_rfl
  have hWmeasMid : AEMeasurable wj (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) :=
    hWmeas.mono_measure hμmidle
  have hμbase : (volume.restrict K0).prod
      (volume.restrict (Ioo (0:ℝ) θ)) =
        volume.restrict (K0 ×ˢ Ioo (0:ℝ) θ) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have hnonnegBase : ∀ᵐ z ∂volume.restrict (K0 ×ˢ Ioo (0:ℝ) θ),
      0 ≤ V0 z := by
    rw [← hμbase]
    exact hnonneg0
  have hnonnegMid : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ, 0 ≤ V0 z := by
    rw [hμmid]
    have hle : volume.restrict Qmid ≤ volume.restrict (K0 ×ˢ Ioo (0:ℝ) θ) :=
      Measure.restrict_mono hQmidBase le_rfl
    exact Filter.Eventually.filter_mono (MeasureTheory.ae_mono hle) hnonnegBase
  have hEtaZeta : ∀ x, η x ≠ 0 → ζ x = 1 := by
    obtain ⟨N,_hNopen,hηN,hNζ⟩ := hneighborhood
    intro x hηx
    apply hNζ x (hηN (subset_closure (Function.mem_support.mpr hηx)))
  let Cgrad : ℝ := (64*(n:ℝ))*(2:ℝ)^j
  have hgradEta : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ Cgrad := by
    intro x
    dsimp [Cgrad]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hgradSum x)
  have hkjle1 : kj ≤ 1 := by simpa [kj,rj] using hrjle
  have hErrorRaw := dr811_cutoff_gradient_error_bound p Dmid θ kj Cgrad
    hDmidMeas V0 wj rfl η hWmeasMid hnonnegMid hkjle1 hgradEta
  have hCgradPow : Cgrad^p.val =
      (64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ)) := by
    dsimp [Cgrad]
    rw [Real.mul_rpow (by positivity) (by positivity)]
    have hpow : ((2:ℝ)^j)^p.val = (2:ℝ)^(p.val*(j:ℝ)) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      rw [mul_comm]
    rw [hpow]
  have hLowSubAj :
      (Dmid ×ˢ Ioo (0:ℝ) θ) ∩ {z | V0 z < kj} ⊆ Aj := by
    intro z hz
    exact ⟨⟨hDmidSub hz.1.1,hz.1.2⟩,hz.2⟩
  have hError :
      ∫⁻ z, ENNReal.ofReal
        (wj z^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ ≤ spatialBound := by
    calc
      _ ≤ ENNReal.ofReal (Cgrad^p.val) *
          volume ((Dmid ×ˢ Ioo (0:ℝ) θ) ∩ {z | V0 z < kj}) := by
        simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hErrorRaw
      _ = ENNReal.ofReal ((64*(n:ℝ))^p.val*
            (2:ℝ)^(p.val*(j:ℝ))) *
          volume ((Dmid ×ˢ Ioo (0:ℝ) θ) ∩ {z | V0 z < kj}) := by
        rw [hCgradPow]
      _ ≤ spatialBound := by
        dsimp [spatialBound,Aj,Qj]
        exact mul_le_mul_of_nonneg_left (measure_mono hLowSubAj) (by positivity)
  let errorDensity : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (wj z^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖^p.val)
  have hgradηContinuous : Continuous
      (fun z : PParabolic.Space n × ℝ => PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) := by
    exact (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
      (hηsmooth.of_le (by norm_num))).comp continuous_fst
  have herrorMeas : AEMeasurable errorDensity
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) := by
    have hwpow : AEMeasurable (fun z => wj z^p.val)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) := hWmeasMid.pow_const _
    have hgradpow : AEMeasurable
        (fun z => ‖PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖^p.val)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) :=
      hgradηContinuous.norm.aemeasurable.pow_const _
    exact (hwpow.mul hgradpow).ennreal_ofReal
  have hgradEnergyMeasMid : AEMeasurable gradEnergy
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) :=
    hgradEnergyMeas.mono_measure hμmidle
  have hSlicePoint : ∀ t : ℝ,
      (∫⁻ x in Dmid, ENNReal.ofReal (Fj (x,t)^2)) ≤ slice t := by
    intro t
    calc
      _ ≤ ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2) :=
        lintegral_mono_set hDmidSub
      _ ≤ slice t := by
        apply lintegral_mono
        intro x
        by_cases hηx : η x = 0
        · simp [Fj,hηx]
        · have hζx := hEtaZeta x hηx
          apply ENNReal.ofReal_le_ofReal
          dsimp only [Fj]
          rw [hζx]
          have hηsq : η x^2 ≤ 1 := by nlinarith [(hηrange x).1,(hηrange x).2]
          calc
            (wj (x,t)*η x)^2 = η x^2*wj (x,t)^2 := by ring
            _ ≤ 1*wj (x,t)^2 :=
              mul_le_mul_of_nonneg_right hηsq (sq_nonneg (wj (x,t)))
            _ = 1^2*wj (x,t)^2 := by norm_num
  have hSupF : essSup (fun t => ∫⁻ x in Dmid,
        ENNReal.ofReal (Fj (x,t)^2))
        (volume.restrict (Ioo (0:ℝ) θ)) ≤ essSup slice
          (volume.restrict (Ioo (0:ℝ) θ)) :=
    essSup_mono_ae (Filter.Eventually.of_forall hSlicePoint)
  have hgradF :
      ∫⁻ z, ENNReal.ofReal (‖Hj z‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ ≤
      ENNReal.ofReal ((2:ℝ)^p.val) *
        ((∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ)+spatialBound) := by
    let f1 : PParabolic.Space n × ℝ → ℝ := fun z => ζ z.1^2*‖gj z‖^p.val
    let f2 : PParabolic.Space n × ℝ → ℝ := fun z =>
      wj z^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖^p.val
    have hf10 : ∀ z, 0 ≤ f1 z := by
      intro z
      dsimp [f1]
      positivity
    have hf20 : ∀ z, 0 ≤ f2 z := by
      intro z
      dsimp [f2]
      positivity
    have hpoint : ∀ z,
        ENNReal.ofReal (‖Hj z‖^p.val) ≤
          ENNReal.ofReal ((2:ℝ)^p.val*(f1 z+f2 z)) := by
      intro z
      have hfirst : ‖η z.1 • gj z‖^p.val ≤ f1 z := by
        by_cases hηx : η z.1 = 0
        · simp only [smul_eq_zero.mpr (Or.inl hηx), norm_zero,
            Real.zero_rpow (ne_of_gt p.pos)]
          exact mul_nonneg (sq_nonneg (ζ z.1))
            (Real.rpow_nonneg (norm_nonneg (gj z)) _)
        · have hζx := hEtaZeta z.1 hηx
          dsimp only [f1]
          rw [hζx]
          have hη0 := (hηrange z.1).1
          have hη1 := (hηrange z.1).2
          rw [norm_smul,Real.norm_of_nonneg hη0,
            Real.mul_rpow hη0 (norm_nonneg _)]
          calc
            η z.1^p.val*‖gj z‖^p.val ≤ 1^p.val*‖gj z‖^p.val :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hη0 hη1 p.pos.le)
                (Real.rpow_nonneg (norm_nonneg (gj z)) _)
            _ = 1^2*‖gj z‖^p.val := by simp
      have hsecond : ‖wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖^p.val = f2 z := by
        dsimp [f2]
        rw [norm_smul,Real.norm_of_nonneg (le_max_right _ _),
          Real.mul_rpow (le_max_right _ _) (norm_nonneg _)]
      have hsum := dr811_norm_add_rpow p
        (η z.1 • gj z) (wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)
      apply ENNReal.ofReal_le_ofReal
      calc
        ‖Hj z‖^p.val ≤ (2:ℝ)^p.val *
            (‖η z.1 • gj z‖^p.val+
              ‖wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖^p.val) := by
          simpa [Hj] using hsum
        _ ≤ (2:ℝ)^p.val*(f1 z+f2 z) := by
          exact mul_le_mul_of_nonneg_left
            (add_le_add hfirst (le_of_eq hsecond))
            (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _)
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal ((2:ℝ)^p.val*(f1 z+f2 z))
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ :=
        lintegral_mono_ae (Filter.Eventually.of_forall hpoint)
      _ = ENNReal.ofReal ((2:ℝ)^p.val) *
          ((∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ)+
            ∫⁻ z, errorDensity z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) := by
        have heq : (fun z => ENNReal.ofReal
            ((2:ℝ)^p.val*(f1 z+f2 z))) = fun z =>
              ENNReal.ofReal ((2:ℝ)^p.val) *
                (gradEnergy z+errorDensity z) := by
          funext z
          rw [ENNReal.ofReal_mul
              (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _),
            ENNReal.ofReal_add (hf10 z) (hf20 z)]
        rw [heq,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right' _ herrorMeas]
      _ ≤ ENNReal.ofReal ((2:ℝ)^p.val) *
          ((∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ)+spatialBound) := by
        apply mul_le_mul_of_nonneg_left _ (bot_le)
        have hOuter : ∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ ≤
            ∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ := by
          rw [hμmid,hμ]
          exact lintegral_mono_set hQmidSub
        exact add_le_add hOuter hError
  have h2pow : ENNReal.ofReal ((2:ℝ)^p.val) ≤ 4 := by
    have hreal : (2:ℝ)^p.val ≤ 4 := by
      calc
        (2:ℝ)^p.val ≤ (2:ℝ)^2 :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2.le
        _ = 4 := by norm_num
    calc
      ENNReal.ofReal ((2:ℝ)^p.val) ≤ ENNReal.ofReal (4:ℝ) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = 4 := by norm_num
  have hscaleSlice : essSup slice
      (volume.restrict (Ioo (0:ℝ) θ)) ≤
        4*essSup slice (volume.restrict (Ioo (0:ℝ) θ)) := by
    calc
      _ = 1*essSup slice (volume.restrict (Ioo (0:ℝ) θ)) := by simp
      _ ≤ 4*essSup slice (volume.restrict (Ioo (0:ℝ) θ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) bot_le
  have hbaseBound : essSup slice (volume.restrict (Ioo (0:ℝ) θ))+
        (∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ)+spatialBound ≤
      (ENNReal.ofReal Cp+1)*spatialBound := by
    calc
      _ ≤ ENNReal.ofReal Cp*spatialBound+spatialBound :=
        add_le_add hfull le_rfl
      _ = (ENNReal.ofReal Cp+1)*spatialBound := by rw [add_mul]; simp
  have hconst : ENNReal.ofReal (4*(Cp+1)) =
      4*(ENNReal.ofReal Cp+1) := by
    dsimp only [Cp]
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add hCp.le (by norm_num)]
    norm_num
  have hFbound :
      essSup (fun t => ∫⁻ x in Dmid,
          ENNReal.ofReal (Fj (x,t)^2))
          (volume.restrict (Ioo (0:ℝ) θ))+
        ∫⁻ z, ENNReal.ofReal (‖Hj z‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ ≤
        ENNReal.ofReal (4*(Cp+1))*spatialBound := by
    calc
      _ ≤ essSup slice (volume.restrict (Ioo (0:ℝ) θ))+
            ENNReal.ofReal ((2:ℝ)^p.val)*
              ((∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ)+spatialBound) :=
        add_le_add hSupF hgradF
      _ ≤ essSup slice (volume.restrict (Ioo (0:ℝ) θ))+
            4*((∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ)+spatialBound) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_right h2pow (add_nonneg bot_le bot_le))
      _ ≤ 4*(essSup slice (volume.restrict (Ioo (0:ℝ) θ))+
            (∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ)+spatialBound) := by
        calc
          _ = essSup slice (volume.restrict (Ioo (0:ℝ) θ))+
                (4*(∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ)+
                  4*spatialBound) := by rw [mul_add]
          _ ≤ 4*essSup slice (volume.restrict (Ioo (0:ℝ) θ))+
                (4*(∫⁻ z, gradEnergy z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ)+
                  4*spatialBound) := add_le_add hscaleSlice le_rfl
          _ = _ := by rw [mul_add,mul_add]; ac_rfl
      _ ≤ 4*((ENNReal.ofReal Cp+1)*spatialBound) :=
        mul_le_mul_of_nonneg_left hbaseBound (by norm_num)
      _ = ENNReal.ofReal (4*(Cp+1))*spatialBound := by rw [hconst]; ac_rfl
  have hFsliceEq (t : ℝ) :
      (∫⁻ x in Dmid, ENNReal.ofReal (Fj (x,t)^2)) =
        ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2) := by
    apply dr811_restrict_energy_eq volume Dmid Dj hDmidMeas hDmeas hDmidSub
    intro x _hxD hxmid
    have hz := dr811_cutoff_zero_outside η Dmid hηsupport hxmid
    simp [Fj, hz.1]
  have hHintegralEq :
      (∫⁻ z, ENNReal.ofReal (‖Hj z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) =
        ∫⁻ z, ENNReal.ofReal (‖Hj z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ := by
    rw [hμmid,hμ]
    apply dr811_restrict_energy_eq volume Qmid Qj
      (hDmidMeas.prod measurableSet_Ioo) (hDmeas.prod measurableSet_Ioo) hQmidSub
    intro z hzQ hzmid
    have hxmid : z.1 ∉ Dmid := by
      intro hx
      exact hzmid ⟨hx,hzQ.2⟩
    have hz := dr811_cutoff_zero_outside η Dmid hηsupport hxmid
    simp [Hj, hz.1, hz.2, ne_of_gt p.pos]
  have hFboundDj :
      essSup (fun t => ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2))
          (volume.restrict (Ioo (0:ℝ) θ)) +
        ∫⁻ z, ENNReal.ofReal (‖Hj z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
        ENNReal.ofReal (4*(Cp+1))*spatialBound := by
    have hslices : (fun t => ∫⁻ x in Dmid, ENNReal.ofReal (Fj (x,t)^2)) =
        (fun t => ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2)) := funext hFsliceEq
    rw [← hslices, ← hHintegralEq]
    exact hFbound
  refine ⟨hζlip,hζrange,hζsmooth,hζcompact,hζsupport,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [τ,Dj,rj,kj,wj,V0,T] using hτ
  · simpa only [Dj,rj,kj,wj,V0,T] using htimeBound
  · simpa only [Dj,wj] using hzeroRamp
  · simpa only [Dj,wj,V0] using hpointRamp
  · simpa only [Dj,wj,V0,K0] using havgRamp
  · simpa only [slice,gradEnergy,spatialBound,gj,Aj,Qj,Dj,wj,kj,V0,T] using hfull
  · refine ⟨hηrange,hηsmooth,hηcompact,?_,hηplateau, hneighborhood,
      hgradSum,?_,?_,?_,?_,?_,?_,hζgrad,hramps⟩
    · simpa only [Dmid,rmid,rnext,rj] using hηsupport
    · simpa only [PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn,Dmid,rmid,rnext,rj,kj,wj,Fj,Hj,gj,V0,T]
        using hFenergy
    · simpa only [Dmid,rmid,rnext,rj,kj,wj,Fj,Hj,gj,V0,T] using hzeroTrace
    · simpa only [spatialBound,Aj,Qj,Dj,Dmid,rmid,rnext,rj,kj,wj,Fj,Hj,gj,V0,T]
        using hFbound
    · simpa only [Dj,Dmid,rmid,rnext,rj,kj,wj,Fj,Hj,gj,V0,T] using hFsliceEq
    · simpa only [hμ,Dj,Dmid,rmid,rnext,rj,kj,wj,Fj,Hj,gj,V0,T,Qj] using hHintegralEq
    · simpa only [hμ,spatialBound,Aj,Qj,Dj,Dmid,rmid,rnext,rj,kj,wj,Fj,Hj,gj,V0,T]
        using hFboundDj

private theorem dr811_step3_claim1 {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (hp2 : p.val < 2) (y : PParabolic.Space n) (s R M θ : ℝ) (hR : 0 < R)
    (hM : 0 < M) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hclosed : closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
      Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U)
    (hnonneg : ∀ᵐ z ∂((volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
      (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z)
    (hslice : ∀ᵐ x ∂volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s))
    (hmem : MemLp (fun x => u (x,s)) 1
      (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h,
        eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
      (𝓝[>] 0) (𝓝 0)) :
    (
    let Cp : ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2
    0 < Cp ∧
    let T : ℝ := M^(2-p.val)*R^p.val
    let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s R T
    let U0 : Set (PParabolic.Space n × ℝ) := F ⁻¹' U
    let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u
    let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R T M G
    ∀ j : ℕ,
      let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
      let kj : ℝ := 1/2+(1/2:ℝ)^(j+1)
      let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
      let Qj : Set (PParabolic.Space n × ℝ) :=
        {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo 0 θ}
      let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V0 z < kj}
      let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V0 z) 0
      ∃ ζ : PParabolic.Space n → ℝ, ∃ Lζ : NNReal,
        LipschitzWith Lζ ζ ∧
        (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
        tsupport ζ ⊆ Dj ∧
        (∀ (ε t : ℝ), 0 < ε →
          HasCompactSupport (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ
            (fun τ => max 0 (min (τ/ε) 1)) (x,t)) ∧
          tsupport (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ
            (fun τ => max 0 (min (τ/ε) 1)) (x,t)) ⊆ Dj) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
        (∀ ε : ℝ, 0 < ε →
          let χε : ℝ → ℝ := fun t => max 0 (min (t/ε) 1)
          let φ : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χε
          LipschitzWith (Lζ+Real.toNNReal ε⁻¹) φ ∧
          (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
          (∀ t ∈ Icc (0:ℝ) θ,
            tsupport (fun x : PParabolic.Space n => φ (x,t)) ⊆ closure Dj) ∧
          (∀ x, φ (x,0)=0) ∧
          (∀ᵐ t ∂volume.restrict (Ioo 0 θ),
            PParabolic.FunctionSpaces.HasWeakGradientOn Dj (fun x => wj (x,t))
              (fun x i => if V0 (x,t)<kj then -G0 (x,t) i else 0)) ∧
          (essSup (fun t => ∫⁻ x in Dj,
              ENNReal.ofReal (φ (x,t)^2*wj (x,t)^2))
              (volume.restrict (Ioo 0 θ)) +
            ∫⁻ z, ENNReal.ofReal
              (φ z^2 * ‖if V0 z < kj then -G0 z else 0‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal Cp *
              ∫⁻ z, ENNReal.ofReal
                (wj z^p.val*φ z^(2-p.val)*
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val +
                 wj z^2*φ z^(2-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z|)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) ∧
          (∫⁻ z, ENNReal.ofReal
              (wj z^p.val*φ z^(2-p.val)*
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
              volume Aj)) ∧
        ∃ η : PParabolic.Space n → ℝ,
          let rnext : ℝ := 1/2+(1/2:ℝ)^(j+2)
          let rmid : ℝ := rnext + (rj-rnext)*3/4
          let Fj : PParabolic.Space n × ℝ → ℝ := fun z => wj z*η z.1
          let Hj : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
            η z.1 • (if V0 z < kj then -G0 z else 0) +
              wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1
          (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
          ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
          tsupport η ⊆ {x | ∀ i, |x i| < rmid} ∧
          (∀ x, (∀ i, |x i| < rnext) → η x = 1) ∧
          (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport η ⊆ N ∧
            ∀ x ∈ N, ζ x = 1) ∧
          (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ +
            ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
          PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U0 wj
            (fun z => if V0 z < kj then -G0 z else 0) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p {x | ∀ i, |x i| < rmid} 0 θ Fj Hj ∧
          (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
            ∃ f : PParabolic.FunctionSpaces.W10pFunction {x | ∀ i, |x i| < rmid} p.q,
              (fun x => Fj (x,t)) =ᵐ[volume.restrict {x | ∀ i, |x i| < rmid}]
                f.toW1pFunction.toFun ∧
              (fun x => η x • (if V0 (x,t) < kj then -G0 (x,t) else 0) +
                wj (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient η x) =ᵐ[volume.restrict
                  {x | ∀ i, |x i| < rmid}]
                (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x)))
    ) ∧ (
    ∀ j : ℕ,
      let k : ℝ := 1/2+(1/2:ℝ)^(j+1)
      let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < k}
      let V : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R
        (M^(2-p.val)*R^p.val) M u
      LipschitzWith 1 (fun r : ℝ => max (k-r) 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ), ∀ᵐ x ∂volume.restrict D,
        0 ≤ max (k-V (x,t)) 0 ∧ max (k-V (x,t)) 0 ≤ 1 ∧
        (max (k-V (x,t)) 0)^2 ≤ |max (k-V (x,t)) 0-max (k-V (x,0)) 0| ∧
        |max (k-V (x,t)) 0-max (k-V (x,0)) 0| ≤ |V (x,t)-V (x,0)|)
    ) := by
  exact ⟨dr811_step3_claim1_prior p hn hp2 y s R M θ hR hM hθ hθ1 U hU u G hu hclosed hnonneg hslice hmem htrace,
    dr811_deficit_from_source p hn hp2 y s R M θ hR hM hθ hθ1 U hU u G hu hclosed hnonneg hslice hmem htrace⟩

private theorem dr811_step3_claim2 {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (hp2 : p.val < 2) (y : PParabolic.Space n) (s R M θ : ℝ) (hR : 0 < R)
    (hM : 0 < M) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hclosed : closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
      Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U)
    (hnonneg : ∀ᵐ z ∂((volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
      (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z)
    (hslice : ∀ᵐ x ∂volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s))
    (hmem : MemLp (fun x => u (x,s)) 1
      (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h,
        eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
      (𝓝[>] 0) (𝓝 0)) :
    (
    let Cp : ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2
    0 < Cp ∧
    let T : ℝ := M^(2-p.val)*R^p.val
    let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u
    let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R T M G
    ∀ j : ℕ,
      let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
      let kj : ℝ := 1/2+(1/2:ℝ)^(j+1)
      let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
      let Qj : Set (PParabolic.Space n × ℝ) :=
        {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo 0 θ}
      let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V0 z < kj}
      let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V0 z) 0
      ∃ ζ : PParabolic.Space n → ℝ, ∃ Lζ : NNReal,
        LipschitzWith Lζ ζ ∧ (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ Dj ∧
        Tendsto (fun ε : ℝ => ENNReal.ofReal ε⁻¹ *
          ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
            ENNReal.ofReal (wj (x,t)^2*ζ x^2)) (𝓝[>] 0) (𝓝 0) ∧
        (∀ ε : ℝ, 0 < ε →
          let χε : ℝ → ℝ := fun t => max 0 (min (t/ε) 1)
          ∫⁻ z, ENNReal.ofReal
            (wj z^2 * PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χε z *
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χε) z|)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal ε⁻¹ *
              ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
                ENNReal.ofReal (wj (x,t)^2*ζ x^2)) ∧
        (∀ᵐ x ∂volume.restrict Dj, wj (x,0) = 0) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
          ∀ᵐ x ∂volume.restrict Dj,
            wj (x,t)^2*ζ x^2 ≤ |V0 (x,t)-V0 (x,0)|) ∧
        (∀ ε : ℝ, 0 < ε → ε < θ →
          ENNReal.ofReal ε⁻¹ *
            ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
              ENNReal.ofReal (wj (x,t)^2*ζ x^2) ≤
          ENNReal.ofReal ε⁻¹ *
            ∫⁻ t in Ioo (0:ℝ) ε,
              eLpNorm (fun x => V0 (x,t)-V0 (x,0)) 1
                (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < (1:ℝ)})) ∧
        (essSup (fun t => ∫⁻ x in Dj,
            ENNReal.ofReal (ζ x^2*wj (x,t)^2))
            (volume.restrict (Ioo (0:ℝ) θ)) +
          ∫⁻ z, ENNReal.ofReal
            (ζ z.1^2 * ‖if V0 z < kj then -G0 z else 0‖^p.val)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
          ENNReal.ofReal Cp *
            (ENNReal.ofReal
              ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) * volume Aj)) ∧
        ∃ η : PParabolic.Space n → ℝ,
            let rnext : ℝ := 1/2+(1/2:ℝ)^(j+2)
            let rmid : ℝ := rnext+(rj-rnext)*3/4
            let Dmid : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rmid}
            let Fj : PParabolic.Space n × ℝ → ℝ := fun z => wj z*η z.1
            let Hj : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
              η z.1 • (if V0 z < kj then -G0 z else 0) +
                wj z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1
            (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
            ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
            tsupport η ⊆ Dmid ∧
            (∀ x, (∀ i, |x i| < rnext) → η x = 1) ∧
            (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport η ⊆ N ∧
              ∀ x ∈ N, ζ x = 1) ∧
            (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖+
              ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Dmid 0 θ Fj Hj ∧
            (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
              ∃ f : PParabolic.FunctionSpaces.W10pFunction Dmid p.q,
                (fun x => Fj (x,t)) =ᵐ[volume.restrict Dmid]
                  f.toW1pFunction.toFun ∧
                (fun x => η x • (if V0 (x,t) < kj then -G0 (x,t) else 0) +
                  wj (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient η x) =ᵐ[volume.restrict Dmid]
                  (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x))) ∧
            (essSup (fun t => ∫⁻ x in Dmid,
                ENNReal.ofReal (Fj (x,t)^2))
                (volume.restrict (Ioo (0:ℝ) θ)) +
              ∫⁻ z, ENNReal.ofReal (‖Hj z‖^p.val)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ ≤
              ENNReal.ofReal (4*(Cp+1)) *
                (ENNReal.ofReal
                  ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) * volume Aj)) ∧
            (∀ t : ℝ, (∫⁻ x in Dmid, ENNReal.ofReal (Fj (x,t)^2)) =
              ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2)) ∧
            ((∫⁻ z, ENNReal.ofReal (‖Hj z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) =
              ∫⁻ z in Qj, ENNReal.ofReal (‖Hj z‖^p.val) ∂volume) ∧
            (essSup (fun t => ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2))
                (volume.restrict (Ioo (0:ℝ) θ)) +
              ∫⁻ z in Qj, ENNReal.ofReal (‖Hj z‖^p.val) ∂volume ≤
              ENNReal.ofReal (4*(Cp+1)) *
                (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) * volume Aj)) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
        (∀ ε : ℝ, 0 < ε →
          let χε : ℝ → ℝ := fun t => max 0 (min (t/ε) 1)
          let φ : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ χε
          LipschitzWith (Lζ+Real.toNNReal ε⁻¹) φ ∧
          (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
          (∀ t ∈ Icc (0:ℝ) θ,
            tsupport (fun x : PParabolic.Space n => φ (x,t)) ⊆ closure Dj) ∧
          (∀ x, φ (x,0)=0) ∧
          (∀ᵐ t ∂volume.restrict (Ioo 0 θ),
            PParabolic.FunctionSpaces.HasWeakGradientOn Dj (fun x => wj (x,t))
              (fun x i => if V0 (x,t)<kj then -G0 (x,t) i else 0)) ∧
          (essSup (fun t => ∫⁻ x in Dj,
              ENNReal.ofReal (φ (x,t)^2*wj (x,t)^2))
              (volume.restrict (Ioo 0 θ)) +
            ∫⁻ z, ENNReal.ofReal
              (φ z^2 * ‖if V0 z < kj then -G0 z else 0‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal Cp *
              ∫⁻ z, ENNReal.ofReal
                (wj z^p.val*φ z^(2-p.val)*
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val +
                 wj z^2*φ z^(2-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z|)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) ∧
          (∫⁻ z, ENNReal.ofReal
              (wj z^p.val*φ z^(2-p.val)*
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
              volume Aj))
    ) ∧ (
    ∀ j : ℕ,
      let k : ℝ := 1/2+(1/2:ℝ)^(j+1)
      let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < k}
      let V : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R
        (M^(2-p.val)*R^p.val) M u
      LipschitzWith 1 (fun r : ℝ => max (k-r) 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ), ∀ᵐ x ∂volume.restrict D,
        0 ≤ max (k-V (x,t)) 0 ∧ max (k-V (x,t)) 0 ≤ 1 ∧
        (max (k-V (x,t)) 0)^2 ≤ |max (k-V (x,t)) 0-max (k-V (x,0)) 0| ∧
        |max (k-V (x,t)) 0-max (k-V (x,0)) 0| ≤ |V (x,t)-V (x,0)|)
    ) ∧ (
    ∀ (j : ℕ) (ζ : PParabolic.Space n → ℝ) (a b : ℝ), 0 < a → a ≤ b → b < θ →
      let V : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R (M^(2-p.val)*R^p.val) M u
      let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G
    let k : ℝ := 1/2+(1/2:ℝ)^(j+1)
    let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < k}
    let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if V z < k then -G0 z else 0
    Tendsto (fun ε : ℝ => ∫⁻ z in D ×ˢ Icc a b,
      ENNReal.ofReal ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ ((fun t => max 0 (min (t/ε) 1))) z)^2 * ‖g z‖^p.val))
      (𝓝[>] 0) (𝓝 (∫⁻ z in D ×ˢ Icc a b,
        ENNReal.ofReal (ζ z.1^2 * ‖g z‖^p.val))) ∧
    Tendsto (fun ε : ℝ => essSup (fun t => ∫⁻ x in D,
      ENNReal.ofReal ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (fun τ => max 0 (min (τ/ε) 1)) (x,t))^2 *
        (max (k-V (x,t)) 0)^2)) (volume.restrict (Icc a b))) (𝓝[>] 0)
      (𝓝 (essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal (ζ x^2 * (max (k-V (x,t)) 0)^2))
        (volume.restrict (Icc a b))))    ) := by
  refine ⟨dr811_step3_claim2_prior p hn hp2 y s R M θ hR hM hθ hθ1 U hU u G hu hclosed hnonneg hslice hmem htrace,
    dr811_deficit_from_source p hn hp2 y s R M θ hR hM hθ hθ1 U hU u G hu hclosed hnonneg hslice hmem htrace,?_⟩
  intro j ζ a b ha _hab _hb
  refine ⟨?_,?_⟩
  · exact dr811_ramp_cube_gradient_limit p j ζ a b ha
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R (M^(2-p.val)*R^p.val) M u)
      (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G)
  · exact dr811_ramp_compact_slice_limit
      {x : PParabolic.Space n | ∀ i, |x i| < 1/2+(1/2:ℝ)^(j+1)} a b ha ζ
      (fun z => max (1/2+(1/2:ℝ)^(j+1) -
        PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R (M^(2-p.val)*R^p.val) M u z) 0)

private theorem dr811_unit_cube_volume (n : ℕ) :
    volume {x : PParabolic.Space n | ∀ i, |x i| < (1:ℝ)} = ENNReal.ofReal ((2:ℝ)^n) := by
  have hset : {x : PParabolic.Space n | ∀ i, |x i| < (1:ℝ)} =
      (Set.univ : Set (Fin n)).pi (fun _ => Ioo (-1:ℝ) 1) := by
    ext x
    simp [abs_lt]
  rw [hset, Real.volume_pi_Ioo]
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

private theorem dr811_DR2_moment_bound {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (Cs : ℝ) (_hCs : 0 < Cs)
    (hSob : ∀ (x₀ : PParabolic.Space n) (R : ℝ), 0 < R →
      ∀ (a b : ℝ), a < b →
      let K : Set (PParabolic.Space n) := {x | ∀ i, |x i-x₀ i| < R}
      let μx : Measure (PParabolic.Space n) := volume.restrict K
      let μt : Measure ℝ := volume.restrict (Ioo a b)
      let μ : Measure (PParabolic.Space n × ℝ) := μx.prod μt
      ∀ (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        AEStronglyMeasurable v μ → MemLp g p.q μ →
        (∀ᵐ t ∂μt, ∃ f : PParabolic.FunctionSpaces.W10pFunction K p.q,
          (fun x => v (x,t)) =ᵐ[μx] f.toW1pFunction.toFun ∧
          (fun x => g (x,t)) =ᵐ[μx]
            (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x)) ∧
          MemLp (fun x => v (x,t)) 2 μx) →
        essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ^(2:ℝ) ∂μx) μt ≠ ⊤ →
        (∫⁻ z, ‖v z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂μ) ≤
          ENNReal.ofReal Cs *
            (essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ^(2:ℝ) ∂μx) μt)^(p.val/(n:ℝ)) *
              (∫⁻ z, ‖g z‖ₑ^p.val ∂μ))
    (ρ θ : ℝ) (hρ : 0 < ρ) (hθ : 0 < θ)
    (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p {x | ∀ i, |x i| < ρ} 0 θ v g)
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
      ∃ f : PParabolic.FunctionSpaces.W10pFunction {x | ∀ i, |x i| < ρ} p.q,
        (fun x => v (x,t)) =ᵐ[volume.restrict {x | ∀ i, |x i| < ρ}]
          f.toW1pFunction.toFun ∧
        (fun x => g (x,t)) =ᵐ[volume.restrict {x | ∀ i, |x i| < ρ}]
          (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x)))
    (hbound : ∀ᵐ z ∂((volume.restrict {x | ∀ i, |x i| < ρ}).prod
      (volume.restrict (Ioo (0:ℝ) θ))), ‖v z‖ ≤ 1)
    (E : ℝ≥0∞)
    (hE : essSup (fun t => ∫⁻ x in {x | ∀ i, |x i| < ρ},
        ENNReal.ofReal (v (x,t)^2)) (volume.restrict (Ioo (0:ℝ) θ)) +
      ∫⁻ z, ENNReal.ofReal (‖g z‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x | ∀ i, |x i| < ρ} 0 θ ≤ E)
    (hEtop : E ≠ ⊤) :
    (∫⁻ z, ‖v z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ))
        ∂((volume.restrict {x | ∀ i, |x i| < ρ}).prod
          (volume.restrict (Ioo (0:ℝ) θ)))) ≤
        ENNReal.ofReal Cs * E^(1+p.val/(n:ℝ)) := by
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < ρ}
  let K0 : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < ρ}
  let μx : Measure (PParabolic.Space n) := volume.restrict D
  let μt : Measure ℝ := volume.restrict (Ioo (0:ℝ) θ)
  let μ : Measure (PParabolic.Space n × ℝ) := μx.prod μt
  let S : ℝ≥0∞ := essSup (fun t => ∫⁻ x in D, ‖v (x,t)‖ₑ^(2:ℝ) ∂volume) μt
  let J : ℝ≥0∞ := ∫⁻ z, ‖g z‖ₑ^p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ
  let α : ℝ := p.val/(n:ℝ)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hα : 0 ≤ α := by dsimp [α]; exact div_nonneg p.pos.le hn0.le
  have hD0 : D = K0 := by
    ext x
    simp [D,K0]
  have hsupEq (t : ℝ) :
      (∫⁻ x in D, ENNReal.ofReal (v (x,t)^2)) =
        ∫⁻ x, ‖v (x,t)‖ₑ^(2:ℝ) ∂μx := by
    apply lintegral_congr_ae
    filter_upwards with x
    rw [Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  have hSupEq : S = essSup (fun t => ∫⁻ x in D,
      ENNReal.ofReal (v (x,t)^2)) μt := by
    apply essSup_congr_ae
    filter_upwards with t
    calc
      (∫⁻ x in D, ‖v (x,t)‖ₑ^(2:ℝ) ∂volume) =
          ∫⁻ x, ‖v (x,t)‖ₑ^(2:ℝ) ∂μx := by simp [μx,D]
      _ = ∫⁻ x in D, ENNReal.ofReal (v (x,t)^2) := (hsupEq t).symm
  have hSbound : S ≤ E := by
    rw [hSupEq]
    dsimp only [S,J,μt,D] at *
    exact (le_add_right le_rfl).trans hE
  have hSfinite : S ≠ ⊤ := ne_top_of_le_ne_top hEtop hSbound
  have hboundSections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hbound
  have hDbounded : Bornology.IsBounded D := by
    apply (isBounded_iff_forall_norm_le).2
    refine ⟨ρ, ?_⟩
    intro x hx
    exact (pi_norm_le_iff_of_nonneg hρ.le).2 (fun i => (hx i).le)
  have hfiniteD : volume D < ⊤ := hDbounded.measure_lt_top (μ := volume)
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hfiniteD.ne
  have hsliceL2 : ∀ᵐ t ∂μt,
      ∃ f : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => v (x,t)) =ᵐ[μx] f.toW1pFunction.toFun ∧
        (fun x => g (x,t)) =ᵐ[μx]
          (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x)) ∧
        MemLp (fun x => v (x,t)) 2 μx := by
    filter_upwards [hslices,hboundSections] with t ht hb
    rcases ht with ⟨f,hv,hg⟩
    have hvmeas : AEStronglyMeasurable (fun x => v (x,t)) μx :=
      f.toW1pFunction.memLp.aestronglyMeasurable.congr hv.symm
    refine ⟨f,hv,hg,MemLp.of_bound hvmeas 1 ?_⟩
    filter_upwards [hb] with x hx
    simpa only [Real.norm_eq_abs] using hx
  have hsliceL20 : ∀ᵐ t ∂μt,
      ∃ f : PParabolic.FunctionSpaces.W10pFunction {x | ∀ i, |x i-(0:PParabolic.Space n) i| < ρ} p.q,
        (fun x => v (x,t)) =ᵐ[volume.restrict {x | ∀ i, |x i-(0:PParabolic.Space n) i| < ρ}]
          f.toW1pFunction.toFun ∧
        (fun x => g (x,t)) =ᵐ[volume.restrict {x | ∀ i, |x i-(0:PParabolic.Space n) i| < ρ}]
          (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x)) ∧
        MemLp (fun x => v (x,t)) 2
          (volume.restrict {x | ∀ i, |x i-(0:PParabolic.Space n) i| < ρ}) := by
    dsimp only [μx] at hsliceL2
    rw [hD0] at hsliceL2
    simpa only [μt] using hsliceL2
  have hjoint : AEStronglyMeasurable v μ := by
    simpa only [μ,μx,μt,D,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using
      henergy.value_memLp.aestronglyMeasurable
  have hgrad : MemLp g p.q μ := by
    simpa only [μ,μx,μt,D,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using henergy.gradient_memLp
  have hjoint0 : AEStronglyMeasurable v
      ((volume.restrict {x | ∀ i, |x i-(0:PParabolic.Space n) i| < ρ}).prod
        (volume.restrict (Ioo (0:ℝ) θ))) := by
    simpa only [sub_zero, Pi.zero_apply] using hjoint
  have hgrad0 : MemLp g p.q
      ((volume.restrict {x | ∀ i, |x i-(0:PParabolic.Space n) i| < ρ}).prod
        (volume.restrict (Ioo (0:ℝ) θ))) := by
    simpa only [sub_zero, Pi.zero_apply] using hgrad
  have hSfiniteSob : essSup
      (fun t => ∫⁻ x in {x | ∀ i, |x i-(0:PParabolic.Space n) i| < ρ},
        ‖v (x,t)‖ₑ^(2:ℝ) ∂volume) μt ≠ ⊤ := by
    simpa only [S,D,sub_zero,Pi.zero_apply] using hSfinite
  have hSobIneq := hSob (0:PParabolic.Space n) ρ hρ 0 θ hθ v g hjoint0 hgrad0 hsliceL20 hSfiniteSob
  have hgradBound : J ≤ E := by
    have hgradEq : J = ∫⁻ z, ENNReal.ofReal (‖g z‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 θ := by
      dsimp only [J]
      apply lintegral_congr_ae
      filter_upwards with z
      calc
        ‖g z‖ₑ^p.val = ENNReal.ofReal (‖g z‖)^p.val := by
          exact congrArg (fun a : ℝ≥0∞ => a^p.val) (ofReal_norm (x := g z)).symm
        _ = ENNReal.ofReal (‖g z‖^p.val) :=
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le
    rw [hgradEq]
    exact (le_add_left le_rfl).trans hE
  have hSupP : (S)^α ≤ E^α := ENNReal.rpow_le_rpow hSbound hα
  have hMomentE :
      (∫⁻ z, ‖v z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂μ) ≤
        ENNReal.ofReal Cs * E^α * E := by
    have hSob' :
        (∫⁻ z, ‖v z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂μ) ≤
          ENNReal.ofReal Cs * S^α * J := by
      simpa only [S,J,μ,μx,μt,D,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,α,
        sub_zero,Pi.zero_apply] using hSobIneq
    calc
      _ ≤ ENNReal.ofReal Cs * S^α * J := hSob'
      _ ≤ ENNReal.ofReal Cs * E^α * E := by
        calc
          _ = ENNReal.ofReal Cs * (S^α * J) := by ac_rfl
          _ ≤ ENNReal.ofReal Cs * (E^α * E) := by
            apply mul_le_mul_of_nonneg_left
            · exact mul_le_mul hSupP hgradBound bot_le bot_le
            · exact bot_le
          _ = _ := by ac_rfl
  have hpow : E^α*E = E^(1+α) := by
    calc
      E^α*E = E^α*E^(1:ℝ) :=
        congrArg (fun z : ℝ≥0∞ => E^α*z) (ENNReal.rpow_one E).symm
      _ = E^(α+1) :=
        (ENNReal.rpow_add_of_nonneg (x:=E) α 1 hα zero_le_one).symm
      _ = E^(1+α) := by rw [show α+1 = 1+α by ring]
  have hMomentE' :
      (∫⁻ z, ‖v z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂μ) ≤
        ENNReal.ofReal Cs * (E^α*E) := by
    simpa only [mul_assoc] using hMomentE
  simpa only [μ,μx,μt,D,α,hpow] using hMomentE'

/-! The moment estimate and level recurrence for the fixed normalized low-set
family. -/

/-- The source cutoff product at level `j`, with the single fixed cutoff family
chosen in the level-iteration argument. -/
@[expose] def _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_cutoff_product {n : ℕ}
    (V0 : PParabolic.Space n × ℝ → ℝ) (ηseq : ℕ → PParabolic.Space n → ℝ) (j : ℕ) :
    PParabolic.Space n × ℝ → ℝ := fun z =>
      max ((1/2+(1/2:ℝ)^(j+1))-V0 z) 0 * ηseq j z.1

/-- The source energy quantity attached to the level set `A j`. -/
@[expose] def _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_level_energy {n : ℕ} (p : PParabolic.Exponent)
    (Cenergy : ℝ) (A : ℕ → Set (PParabolic.Space n × ℝ)) (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Cenergy*(2:ℝ)^(p.val*(j:ℝ))) * volume (A j)

/-- Objects used in the normalized low-set iteration. -/
@[expose] def _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_time_scale (p : PParabolic.Exponent) (R M : ℝ) : ℝ :=
  M^(2-p.val)*R^p.val

@[expose] def _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value {n : ℕ} (p : PParabolic.Exponent)
    (y : PParabolic.Space n) (s R M : ℝ) (u : PParabolic.Space n × ℝ → ℝ) :
    PParabolic.Space n × ℝ → ℝ :=
  PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_time_scale p R M) M u

@[expose] def _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_unit_cube (n : ℕ) : Set (PParabolic.Space n) :=
  {x | ∀ i, |x i| < (1:ℝ)}

@[expose] def _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set {n : ℕ} (V0 : PParabolic.Space n × ℝ → ℝ)
    (θ : ℝ) (j : ℕ) : Set (PParabolic.Space n × ℝ) :=
  ({z | (∀ i, |z.1 i| < 1/2+(1/2:ℝ)^(j+1)) ∧ z.2 ∈ Ioo (0:ℝ) θ} ∩
    {z | V0 z < 1/2+(1/2:ℝ)^(j+1)})

@[expose] def _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass {n : ℕ}
    (V0 : PParabolic.Space n × ℝ → ℝ) (θ : ℝ) (j : ℕ) : ℝ :=
  (volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set V0 θ j)).toReal /
    ((volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_unit_cube n)).toReal*θ)

@[expose] def _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_energy_constant {n : ℕ} (p : PParabolic.Exponent)
    (hp2 : p.val < 2) : ℝ :=
  (4*(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2+1)*(64*(n:ℝ))^p.val+1)^p.val+
    (4*(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2+1)*(64*(n:ℝ))^p.val+1)^2

private theorem dr811_endpoint_coefficient_le_energy {n : ℕ}
    (p : PParabolic.Exponent) (hp2 : p.val < 2) :
    4*(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2+1)*(64*(n:ℝ))^p.val ≤
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_energy_constant (n := n) p hp2 := by
  have hCp : 0 < PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2 := by
    simpa only [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant] using
      (PParabolic.Regularity.Internal.dr1_lower_truncation_energy p 2 (max_le_iff.mpr ⟨hp2.le,le_rfl⟩)).choose_spec.1
  let q : ℝ := 4*(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2+1)*(64*(n:ℝ))^p.val
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hp : 0 ≤ (q+1)^p.val := Real.rpow_nonneg (by linarith) _
  have hs := sq_nonneg q
  change q ≤ (q+1)^p.val+(q+1)^2
  nlinarith

/-- The three level estimates for the fixed cutoff family: the level gap, its
explicit value, and the moment estimate with its source energy. -/
private def dr811_step3_cutoff_estimates {n : ℕ} (p : PParabolic.Exponent)
    (Cenergy Cmoment θ sSob : ℝ) (V0 : PParabolic.Space n × ℝ → ℝ)
    (A : ℕ → Set (PParabolic.Space n × ℝ)) (ηseq : ℕ → PParabolic.Space n → ℝ) : Prop :=
  ∀ j : ℕ,
    (∀ z, z ∈ A (j+1) → PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_cutoff_product V0 ηseq j z ≥
      (1/2+(1/2:ℝ)^(j+1))-(1/2+(1/2:ℝ)^(j+2))) ∧
    (1/2+(1/2:ℝ)^(j+1))-(1/2+(1/2:ℝ)^(j+2)) = (1/2:ℝ)^(j+2) ∧
    (∫⁻ z, ‖PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_cutoff_product V0 ηseq j z‖ₑ^sSob
      ∂volume.restrict ({x | ∀ i, |x i| < (1:ℝ)} ×ˢ Ioo (0:ℝ) θ)) ≤
      ENNReal.ofReal Cmoment *
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_level_energy p Cenergy A j)^(1+p.val/(n:ℝ))

/-- The fixed-family level iteration with its normalized and unnormalized
recurrences, cutoff gap, and moment estimate. -/
private def dr811_step3_level_iteration_estimates {n : ℕ} (p : PParabolic.Exponent)
    (β d sSob B Cstep C0 Cmoment Cenergy θ : ℝ)
    (V0 : PParabolic.Space n × ℝ → ℝ) (A : ℕ → Set (PParabolic.Space n × ℝ))
    (ηseq : ℕ → PParabolic.Space n → ℝ) : Prop :=
  (∀ j : ℕ,
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass V0 θ (j+1) ≤
      C0*θ^d*B^j*(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass V0 θ j)^(1+d)) ∧
  (∀ j : ℕ,
    (volume (A (j+1))).toReal ≤
      Cstep*(2:ℝ)^(j*(1+p.val*β))*((volume (A j)).toReal)^(1+d)) ∧
  dr811_step3_cutoff_estimates p Cenergy Cmoment θ sSob V0 A ηseq

/-- The cutoff, moment, gap, and recurrence estimates for the scaled
supersolution. -/
private def dr811_step3_source_eta_data {n : ℕ} (p : PParabolic.Exponent)
    (Cp θ : ℝ) (V0 : PParabolic.Space n × ℝ → ℝ) (G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ζ η : PParabolic.Space n → ℝ) (j : ℕ) : Prop :=
  let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
  let rnext : ℝ := 1/2+(1/2:ℝ)^(j+2)
  let rmid : ℝ := rnext+(rj-rnext)*3/4
  let Dmid : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rmid}
  let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
  let Qj : Set (PParabolic.Space n × ℝ) :=
    {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo (0:ℝ) θ}
  let Fj : PParabolic.Space n × ℝ → ℝ := fun z => max (rj-V0 z) 0 * η z.1
  let Hj : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    η z.1 • (if V0 z < rj then -G0 z else 0) +
      max (rj-V0 z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1
  (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
  ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
  tsupport η ⊆ Dmid ∧
  (∀ x, (∀ i, |x i| < rnext) → η x = 1) ∧
  (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport η ⊆ N ∧
    ∀ x ∈ N, ζ x = 1) ∧
  (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖+
    ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
  PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Dmid 0 θ
    (fun z => max (rj-V0 z) 0 * η z.1)
    (fun z => η z.1 • (if V0 z < rj then -G0 z else 0) +
      max (rj-V0 z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) ∧
  (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
    ∃ f : PParabolic.FunctionSpaces.W10pFunction Dmid p.q,
      (fun x => max (rj-V0 (x,t)) 0 * η x) =ᵐ[volume.restrict Dmid]
        f.toW1pFunction.toFun ∧
      (fun x => η x • (if V0 (x,t) < rj then -G0 (x,t) else 0) +
        max (rj-V0 (x,t)) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient η x) =ᵐ[volume.restrict Dmid]
        (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x))) ∧
  (essSup (fun t => ∫⁻ x in Dmid,
      ENNReal.ofReal ((max (rj-V0 (x,t)) 0 * η x)^2))
      (volume.restrict (Ioo (0:ℝ) θ)) +
    ∫⁻ z, ENNReal.ofReal
      (‖η z.1 • (if V0 z < rj then -G0 z else 0) +
        max (rj-V0 z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖^p.val)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ ≤
    ENNReal.ofReal (4*(Cp+1)) *
      (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
        volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set V0 θ j))) ∧
  (∀ t : ℝ, (∫⁻ x in Dmid, ENNReal.ofReal (Fj (x,t)^2)) =
    ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2)) ∧
  ((∫⁻ z, ENNReal.ofReal (‖Hj z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) =
    ∫⁻ z in Qj, ENNReal.ofReal (‖Hj z‖^p.val) ∂volume) ∧
  (essSup (fun t => ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2))
      (volume.restrict (Ioo (0:ℝ) θ)) +
    ∫⁻ z in Qj, ENNReal.ofReal (‖Hj z‖^p.val) ∂volume ≤
    ENNReal.ofReal (4*(Cp+1)) *
      (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
        volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set V0 θ j)))

private def dr811_step3_source_cutoff_family {n : ℕ} (p : PParabolic.Exponent)
    (Cp θ : ℝ) (V0 : PParabolic.Space n × ℝ → ℝ)
    (G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ζseq : ℕ → PParabolic.Space n → ℝ) (Lζseq : ℕ → NNReal)
    (ηseq : ℕ → PParabolic.Space n → ℝ) : Prop :=
  ∀ j : ℕ,
    let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
    let kj : ℝ := 1/2+(1/2:ℝ)^(j+1)
    let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
    let Qj : Set (PParabolic.Space n × ℝ) :=
      {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo (0:ℝ) θ}
    let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V0 z < kj}
    let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V0 z) 0
    LipschitzWith (Lζseq j) (ζseq j) ∧
    (∀ x, 0 ≤ ζseq j x ∧ ζseq j x ≤ 1) ∧
    ContDiff ℝ (⊤ : ℕ∞) (ζseq j) ∧ HasCompactSupport (ζseq j) ∧
    tsupport (ζseq j) ⊆ Dj ∧
    (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (ζseq j) x‖ ≤
      (64*(n:ℝ))*(2:ℝ)^j) ∧
    (∀ ε : ℝ, 0 < ε →
      let χε : ℝ → ℝ := fun t => max 0 (min (t/ε) 1)
      let φ : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j) χε
      LipschitzWith (Lζseq j+Real.toNNReal ε⁻¹) φ ∧
      (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      (∀ t ∈ Icc (0:ℝ) θ,
        tsupport (fun x : PParabolic.Space n => φ (x,t)) ⊆ closure Dj) ∧
      (∀ x, φ (x,0)=0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
        PParabolic.FunctionSpaces.HasWeakGradientOn Dj (fun x => wj (x,t))
          (fun x i => if V0 (x,t)<kj then -G0 (x,t) i else 0)) ∧
      (essSup (fun t => ∫⁻ x in Dj,
          ENNReal.ofReal (φ (x,t)^2*wj (x,t)^2))
          (volume.restrict (Ioo (0:ℝ) θ)) +
        ∫⁻ z, ENNReal.ofReal
          (φ z^2 * ‖if V0 z < kj then -G0 z else 0‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
        ENNReal.ofReal Cp *
          ∫⁻ z, ENNReal.ofReal
            (wj z^p.val*φ z^(2-p.val)*
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val +
             wj z^2*φ z^(2-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z|)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) ∧
      (∫⁻ z, ENNReal.ofReal
          (wj z^p.val*φ z^(2-p.val)*
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
        ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
          volume Aj)) ∧
    Tendsto (fun ε : ℝ => ENNReal.ofReal ε⁻¹ *
      ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
        ENNReal.ofReal (wj (x,t)^2*(ζseq j x)^2))
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε →
      ∫⁻ z, ENNReal.ofReal
        (wj z^2 * PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j)
          (fun t => max 0 (min (t/ε) 1)) z *
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j)
              (fun t => max 0 (min (t/ε) 1))) z|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
      ENNReal.ofReal ε⁻¹ *
        ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
          ENNReal.ofReal (wj (x,t)^2*(ζseq j x)^2)) ∧
    (∀ᵐ x ∂volume.restrict Dj, wj (x,0) = 0) ∧
    (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
      ∀ᵐ x ∂volume.restrict Dj,
        wj (x,t)^2*(ζseq j x)^2 ≤ |V0 (x,t)-V0 (x,0)|) ∧
    (∀ ε : ℝ, 0 < ε → ε < θ →
      ENNReal.ofReal ε⁻¹ *
        ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
          ENNReal.ofReal (wj (x,t)^2*(ζseq j x)^2) ≤
      ENNReal.ofReal ε⁻¹ *
        ∫⁻ t in Ioo (0:ℝ) ε,
          eLpNorm (fun x => V0 (x,t)-V0 (x,0)) 1
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < (1:ℝ)})) ∧
    (essSup (fun t => ∫⁻ x in Dj,
        ENNReal.ofReal ((ζseq j x)^2*wj (x,t)^2))
        (volume.restrict (Ioo (0:ℝ) θ)) +
      ∫⁻ z, ENNReal.ofReal
        ((ζseq j z.1)^2 * ‖if V0 z < kj then -G0 z else 0‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
      ENNReal.ofReal Cp *
        (ENNReal.ofReal
          ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) * volume Aj)) ∧
    dr811_step3_source_eta_data p Cp θ V0 G0 (ζseq j) (ηseq j) j

private def dr811_step3_claim3_estimates {n : ℕ} (p : PParabolic.Exponent)
    (β d sSob B Cstep C0 Cmoment Cenergy θ : ℝ)
    (y : PParabolic.Space n) (s R M : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (Cp : ℝ) : Prop :=
  (volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_unit_cube n)).toReal = (2:ℝ)^n ∧
  C0 = Cstep*((volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_unit_cube n)).toReal)^d ∧
  PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass
    (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ 0 ≤ 1 ∧
  ∃ ζseq : ℕ → PParabolic.Space n → ℝ, ∃ Lζseq : ℕ → NNReal,
    ∃ ηseq : ℕ → PParabolic.Space n → ℝ,
    dr811_step3_source_cutoff_family p Cp θ
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) G0 ζseq Lζseq ηseq ∧
    dr811_step3_level_iteration_estimates p β d sSob B Cstep C0 Cmoment
      Cenergy θ (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u)
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ) ηseq

private def dr811_step3_fixed_claim3_estimates {n : ℕ} (p : PParabolic.Exponent)
    (β d sSob B Cstep C0 Cmoment Cenergy θ : ℝ)
    (y : PParabolic.Space n) (s R M : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (Cp : ℝ)
    (ζseq : ℕ → PParabolic.Space n → ℝ) (Lζseq : ℕ → NNReal)
    (ηseq : ℕ → PParabolic.Space n → ℝ) : Prop :=
  (volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_unit_cube n)).toReal = (2:ℝ)^n ∧
  C0 = Cstep*((volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_unit_cube n)).toReal)^d ∧
  PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass
    (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ 0 ≤ 1 ∧
  dr811_step3_source_cutoff_family p Cp θ
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) G0 ζseq Lζseq ηseq ∧
    dr811_step3_level_iteration_estimates p β d sSob B Cstep C0 Cmoment
      Cenergy θ (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u)
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ) ηseq

private theorem dr811_step3_unnormalized_recurrence {n : ℕ}
    (p : PParabolic.Exponent) (β d B Cstep C0 : ℝ)
    (A : ℕ → Set (PParabolic.Space n × ℝ))
    (hC0 : C0 = Cstep*((2:ℝ)^n)^d)
    (hd : d = 1/((n:ℝ)+2))
    (hB : B = (2:ℝ)^(1+p.val*β))
    (hrec : ∀ j : ℕ,
      (volume (A (j+1))).toReal/((2:ℝ)^n) ≤
        C0*B^j*((volume (A j)).toReal/((2:ℝ)^n))^(1+d)) :
    ∀ j : ℕ,
      (volume (A (j+1))).toReal ≤
        Cstep*(2:ℝ)^(j*(1+p.val*β))*((volume (A j)).toReal)^(1+d) := by
  intro j
  let V : ℝ := (2:ℝ)^n
  let X : ℝ := (volume (A j)).toReal
  let Z : ℝ := (volume (A (j+1))).toReal
  have hV : 0 < V := by dsimp [V]; positivity
  have hX : 0 ≤ X := by dsimp [X]; exact ENNReal.toReal_nonneg
  have hKpow : ((2:ℝ)^n)^d = (2:ℝ)^((n:ℝ)/((n:ℝ)+2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    rw [hd]
    ring
  have hC0eq : C0 = Cstep*((2:ℝ)^n)^d := hC0
  have hVfull : V^(1+d) = (2:ℝ)^((n:ℝ)*(1+d)) := by
    dsimp only [V]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hVexp : V^d*V = V^(1+d) := by
    calc
      V^d*V = (2:ℝ)^((n:ℝ)/((n:ℝ)+2))*(2:ℝ)^n := by rw [hKpow]
      _ = (2:ℝ)^((n:ℝ)/((n:ℝ)+2)+(n:ℝ)) := by
        rw [(Real.rpow_natCast (2:ℝ) n).symm,
          ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      _ = (2:ℝ)^((n:ℝ)*(1+d)) := by
        congr 1
        rw [hd]
        field_simp
        ring
      _ = V^(1+d) := hVfull.symm
  have hVd : V^d ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hV d)
  have hfactor : C0*B^j*(X/V)^(1+d)*V = Cstep*B^j*X^(1+d) := by
    rw [hC0eq, Real.div_rpow hX hV.le, hVexp.symm]
    have hcancel : V^d*(X^(1+d)/(V^d*V))*V = X^(1+d) := by
      field_simp [hVd,ne_of_gt hV]
    calc
      Cstep*V^d*B^j*(X^(1+d)/(V^d*V))*V =
          Cstep*B^j*(V^d*(X^(1+d)/(V^d*V))*V) := by ac_rfl
      _ = Cstep*B^j*X^(1+d) :=
        congrArg (fun q : ℝ => Cstep*B^j*q) hcancel
  have hscaled : Z/V ≤ C0*B^j*(X/V)^(1+d) := by
    change (volume (A (j+1))).toReal/((2:ℝ)^n) ≤
      C0*B^j*((volume (A j)).toReal/((2:ℝ)^n))^(1+d)
    exact hrec j
  have hvol : Z ≤ C0*B^j*(X/V)^(1+d)*V :=
    (div_le_iff₀ hV).mp hscaled
  have hBpow : B^j = (2:ℝ)^(j*(1+p.val*β)) := by
    rw [hB]
    rw [← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  have hvol' : Z ≤ Cstep*(2:ℝ)^(j*(1+p.val*β))*X^(1+d) := by
    calc
      Z ≤ C0*B^j*(X/V)^(1+d)*V := hvol
      _ = Cstep*(2:ℝ)^(j*(1+p.val*β))*X^(1+d) := by
        calc
          _ = Cstep*B^j*X^(1+d) := hfactor
          _ = Cstep*(2:ℝ)^(j*(1+p.val*β))*X^(1+d) := by rw [hBpow]
  simpa only [X,Z] using hvol'

private theorem dr811_step3_choose_source_cutoff_family {n : ℕ}
    (p : PParabolic.Exponent) (hn : 1 ≤ n) (hp2 : p.val < 2)
    (y : PParabolic.Space n) (s R M θ : ℝ) (hR : 0 < R) (hM : 0 < M)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hclosed : closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
      Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U)
    (hnonneg : ∀ᵐ z ∂((volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
      (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z)
    (hslice : ∀ᵐ x ∂volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s))
    (hmem : MemLp (fun x => u (x,s)) 1
      (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h,
        eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
      (𝓝[>] 0) (𝓝 0)) :
    ∃ ζseq : ℕ → PParabolic.Space n → ℝ, ∃ Lζseq : ℕ → NNReal,
      ∃ ηseq : ℕ → PParabolic.Space n → ℝ,
        dr811_step3_source_cutoff_family p (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2) θ
          (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R (M^(2-p.val)*R^p.val) M u)
          (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G)
          ζseq Lζseq ηseq := by
  let T : ℝ := M^(2-p.val)*R^p.val
  let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u
  let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R T M G
  let Cp : ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2
  have hstep3data := dr811_step3_claim2_prior p hn hp2 y s R M θ
    hR hM hθ hθ1 U hU u G hu hclosed hnonneg hslice hmem htrace
  change 0 < PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2 ∧ _ at hstep3data
  rcases hstep3data with ⟨_hCp,hstepData⟩
  classical
  let ζseq : ℕ → PParabolic.Space n → ℝ := fun k => Classical.choose (hstepData k)
  have hLζexists (k : ℕ) := Classical.choose_spec (hstepData k)
  let Lζseq : ℕ → NNReal := fun k => Classical.choose (hLζexists k)
  have hζdata (k : ℕ) := Classical.choose_spec (hLζexists k)
  have hcutoffData (k : ℕ) :
      ∃ η : PParabolic.Space n → ℝ,
        dr811_step3_source_eta_data p Cp θ V0 G0 (ζseq k) η k := by
    rcases hζdata k with ⟨_,_,_,_,_,_,_,_,_,_,_,hcutoffs⟩
    rcases hcutoffs with ⟨η,hηrange,hηsmooth,hηcompact,hηsupport,hηplateau,
      hneighborhood,hgradSum,hFenergy,hzeroTrace,hFbound,hFsliceEq,hHintegralEq,hFboundDj,_hζgrad,_hramps⟩
    refine ⟨η,?_⟩
    exact ⟨hηrange,hηsmooth,hηcompact,hηsupport,hηplateau,
      hneighborhood,hgradSum,hFenergy,hzeroTrace,hFbound,hFsliceEq,hHintegralEq,hFboundDj⟩
  let ηseq : ℕ → PParabolic.Space n → ℝ := fun k => Classical.choose (hcutoffData k)
  have hηdata (k : ℕ) := Classical.choose_spec (hcutoffData k)
  have hsourceFamily : dr811_step3_source_cutoff_family p Cp θ V0 G0
      ζseq Lζseq ηseq := by
    intro k
    rcases hζdata k with ⟨hζlip,hζrange,hζsmooth,hζcompact,hζsupport,
      hτ,hTime,hzero,hpoint,havg,hDR1,hcutoffs⟩
    rcases hcutoffs with ⟨_η,_hηrange,_hηsmooth,_hηcompact,_hηsupport,
      _hηplateau,_hneighborhood,_hgradSum,_hFenergy,_hzeroTrace,_hFbound,
      _hFsliceEq,_hHintegralEq,_hFboundDj,hζgrad,hramps⟩
    exact ⟨hζlip,hζrange,hζsmooth,hζcompact,hζsupport,hζgrad,
      hramps,hτ,hTime,hzero,hpoint,havg,hDR1,hηdata k⟩
  exact ⟨ζseq,Lζseq,ηseq,hsourceFamily⟩

private theorem dr811_step3_fixed_source_cutoff_family {n : ℕ}
    (p : PParabolic.Exponent) (hn : 1 ≤ n) (hp2 : p.val < 2)
    (y : PParabolic.Space n) (s R M θ : ℝ) (hR : 0 < R) (hM : 0 < M)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hclosed : closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
      Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U)
    (hnonneg : ∀ᵐ z ∂((volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
      (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z)
    (hslice : ∀ᵐ x ∂volume.restrict
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s))
    (hmem : MemLp (fun x => u (x,s)) 1
      (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h,
        eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
      (𝓝[>] 0) (𝓝 0))
    (ηseq ζseq : ℕ → PParabolic.Space n → ℝ) (Lηseq Lζseq : ℕ → NNReal)
    (hgeom :
    ∀ j : ℕ,
      let rj : ℝ := 1/2 + (1/2:ℝ)^(j+1);
      let η := ηseq j;
      let ζ := ζseq j;
      let rnext : ℝ := 1/2 + (1/2:ℝ)^(j+2);
      let rmid : ℝ := rnext + (rj-rnext)*3/4;
      let Lη := Lηseq j;
      let Lζ := Lζseq j;
        LipschitzWith Lη η ∧ LipschitzWith Lζ ζ ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ {x | ∀ i, |x i| < rmid} ∧
        (∀ x, (∀ i, |x i| < rnext) → η x = 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
        tsupport ζ ⊆ {x | ∀ i, |x i| < rj} ∧
        (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport η ⊆ N ∧
          ∀ x ∈ N, ζ x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ + ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤
          (64*(n:ℝ))*(2:ℝ)^j)) :
    dr811_step3_source_cutoff_family p (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2) θ
          (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R (M^(2-p.val)*R^p.val) M u)
          (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G)
          ζseq Lζseq ηseq := by
  let T : ℝ := M^(2-p.val)*R^p.val
  let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u
  let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R T M G
  let Cp : ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2
  have hstep3data := dr811_step3_claim2_fixed p hn hp2 y s R M θ
    hR hM hθ hθ1 U hU u G hu hclosed hnonneg hslice hmem htrace ηseq ζseq Lηseq Lζseq hgeom
  change 0 < PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2 ∧ _ at hstep3data
  rcases hstep3data with ⟨_hCp,hstepData⟩
  have hζdata (k : ℕ) := hstepData k
  have hηdata (k : ℕ) :
      dr811_step3_source_eta_data p Cp θ V0 G0 (ζseq k) (ηseq k) k := by
    rcases hζdata k with ⟨_,_,_,_,_,_,_,_,_,_,_,hcutoffs⟩
    rcases hcutoffs with ⟨hηrange,hηsmooth,hηcompact,hηsupport,hηplateau,
      hneighborhood,hgradSum,hFenergy,hzeroTrace,hFbound,hFsliceEq,hHintegralEq,hFboundDj,_hζgrad,_hramps⟩
    exact ⟨hηrange,hηsmooth,hηcompact,hηsupport,hηplateau,
      hneighborhood,hgradSum,hFenergy,hzeroTrace,hFbound,hFsliceEq,hHintegralEq,hFboundDj⟩
  have hsourceFamily : dr811_step3_source_cutoff_family p Cp θ V0 G0
      ζseq Lζseq ηseq := by
    intro k
    rcases hζdata k with ⟨hζlip,hζrange,hζsmooth,hζcompact,hζsupport,
      hτ,hTime,hzero,hpoint,havg,hDR1,hcutoffs⟩
    rcases hcutoffs with ⟨_hηrange,_hηsmooth,_hηcompact,_hηsupport,
      _hηplateau,_hneighborhood,_hgradSum,_hFenergy,_hzeroTrace,_hFbound,
      _hFsliceEq,_hHintegralEq,_hFboundDj,hζgrad,hramps⟩
    exact ⟨hζlip,hζrange,hζsmooth,hζcompact,hζsupport,hζgrad,
      hramps,hτ,hTime,hzero,hpoint,havg,hDR1,hηdata k⟩
  exact hsourceFamily

private theorem dr811_same_energy_endpoint {n : ℕ} (p : PParabolic.Exponent)
    (hp2 : p.val < 2) (θ : ℝ) (V0 : PParabolic.Space n × ℝ → ℝ)
    (G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ζseq ηseq : ℕ → PParabolic.Space n → ℝ) (Lζseq : ℕ → NNReal)
    (hsource : dr811_step3_source_cutoff_family p (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2)
      θ V0 G0 ζseq Lζseq ηseq) :
    ∀ j : ℕ,
      let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
      let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
      let Qj : Set (PParabolic.Space n × ℝ) := {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo (0:ℝ) θ}
      let Fj : PParabolic.Space n × ℝ → ℝ := fun z => max (rj-V0 z) 0 * ηseq j z.1
      let Hj : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
        ηseq j z.1 • (if V0 z < rj then -G0 z else 0) +
          max (rj-V0 z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) z.1
      essSup (fun t => ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2))
        (volume.restrict (Ioo (0:ℝ) θ)) +
        ∫⁻ z in Qj, ENNReal.ofReal (‖Hj z‖^p.val) ∂volume ≤
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_level_energy p (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_energy_constant (n := n) p hp2)
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set V0 θ) j := by
  intro j
  rcases hsource j with ⟨_hζlip,_hζrange,_hζsmooth,_hζcompact,
    _hζsupport,_hζgrad,_hramps,_hτ,_hTime,_hzero,_hpoint,_havg,_hDR1,hηdata⟩
  rcases hηdata with ⟨_hηrange,_hηsmooth,_hηcompact,_hηsupport,_hηplateau,
    _hneighborhood,_hgradSum,_hFenergy,_hzeroTrace,_hFbound,_hFsliceEq,_hHintegralEq,hbound⟩
  apply hbound.trans
  dsimp only [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_level_energy]
  have hCp : 0 < PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2 := by
    simpa only [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant] using
      (PParabolic.Regularity.Internal.dr1_lower_truncation_energy p 2 (max_le_iff.mpr ⟨hp2.le,le_rfl⟩)).choose_spec.1
  have hcoef : 0 ≤ 4*(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2+1) := by positivity
  have hpow : 0 ≤ (2:ℝ)^(p.val*(j:ℝ)) := by positivity
  rw [← mul_assoc, ← ENNReal.ofReal_mul hcoef]
  have hh := mul_le_mul_of_nonneg_right (dr811_endpoint_coefficient_le_energy (n := n) p hp2) hpow
  have hreal : 4*(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2+1)*
      ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) ≤
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_energy_constant (n := n) p hp2*(2:ℝ)^(p.val*(j:ℝ)) := by
    simpa only [mul_assoc] using hh
  exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal hreal)) _

private theorem dr811_step3_claim3_internal {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (hp2 : p.val < 2) :
    ∃ Cstep C0 Cmoment : ℝ, 0 < Cstep ∧ 0 < C0 ∧ 0 < Cmoment ∧
      let β : ℝ := ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))
      let d : ℝ := 1/((n:ℝ)+2)
      let sSob : ℝ := p.val*((n:ℝ)+2)/(n:ℝ)
      let B : ℝ := (2:ℝ)^(1+p.val*β)
      1 < B ∧
      (1+p.val/(n:ℝ))/sSob = β ∧
      1-1/sSob+β = 1+d ∧
      ∀ (y : PParabolic.Space n) (s R M θ : ℝ), 0 < R → 0 < M → 0 < θ → θ ≤ 1 →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
        Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U →
      (∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
        (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s)) →
      MemLp (fun x => u (x,s)) 1
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}) →
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h,
          eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
        (𝓝[>] 0) (𝓝 0) →
      dr811_step3_claim3_estimates p β d sSob B Cstep C0 Cmoment
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_energy_constant (n := n) p hp2) θ y s R M u
        (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G)
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2) := by
  obtain ⟨Cs,hCs,hSob⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.exists_dr2_parabolic_sobolev n hn p
  let Cp : ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2
  let β : ℝ := ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))
  let d : ℝ := 1/((n:ℝ)+2)
  let sSob : ℝ := p.val*((n:ℝ)+2)/(n:ℝ)
  let B : ℝ := (2:ℝ)^(1+p.val*β)
  let Cenergy : ℝ :=
    (4*(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2+1)*(64*(n:ℝ))^p.val+1)^p.val+
      (4*(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2+1)*(64*(n:ℝ))^p.val+1)^2
  let H0 : ℝ := 4*(Cp+1)*(64*(n:ℝ))^p.val
  let Miter : ℝ := H0+1
  let Msum : ℝ := Miter^p.val+Miter^2
  let aiter : ℝ := 1-(1/2:ℝ)/Miter
  let Cstep : ℝ := 4*Cs^(1/sSob)*Msum^β
  let C0 : ℝ := Cstep*(2:ℝ)^((n:ℝ)/((n:ℝ)+2))
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : 0 < (n:ℝ)+2 := by linarith
  have hβ : 0 < β := by
    dsimp [β]
    exact div_pos (add_pos hn0 p.pos) (mul_pos p.pos hn2)
  have hd : 0 < d := by dsimp [d]; exact one_div_pos.mpr hn2
  have hsSob : 1 < sSob := by
    dsimp [sSob]
    apply (lt_div_iff₀ hn0).2
    have h := mul_pos (sub_pos.mpr p.one_lt) hn0
    nlinarith only [h,p.pos]
  have hCp : 0 < Cp := by
    dsimp [Cp,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant]
    exact (PParabolic.Regularity.Internal.dr1_lower_truncation_energy p 2
      (max_le_iff.mpr ⟨hp2.le,le_rfl⟩)).choose_spec.1
  have hH0 : 0 < H0 := by dsimp [H0]; positivity
  have hMiter : 0 < Miter := by dsimp [Miter]; linarith
  have hMsum : 0 < Msum := by dsimp [Msum]; positivity
  have hgapParam : (1-aiter)*Miter = (1/2:ℝ) := by
    dsimp [aiter]
    field_simp [hMiter.ne']
    ring
  have hMsumH0 : H0 ≤ Msum := by
    dsimp [Msum,Miter]
    have hh : 0 ≤ H0 := hH0.le
    have hpow : 0 ≤ (H0+1)^p.val := Real.rpow_nonneg (by linarith) _
    nlinarith [sq_nonneg H0]
  have hCstep : 0 < Cstep := by dsimp [Cstep]; positivity
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  have hB : 1 < B := by
    dsimp [B]
    have he : 0 < 1+p.val*β := add_pos one_pos (mul_pos p.pos hβ)
    simpa only [Real.one_rpow] using
      Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 1)
        (by norm_num : (1:ℝ) < 2) he
  have hβid : (1+p.val/(n:ℝ))/sSob = β := by
    dsimp [sSob,β]
    field_simp [hn0.ne',p.pos.ne']
  have hdid : 1-1/sSob+β = 1+d := by
    dsimp [sSob,β,d]
    field_simp [hn0.ne',p.pos.ne']
    ring
  have hC0eq : C0 = Cstep*(2:ℝ)^((n:ℝ)/((n:ℝ)+2)) := rfl
  refine ⟨Cstep,C0,Cs,hCstep,hC0,hCs,hB,hβid,hdid,?_⟩
  intro y s R M θ hR hM hθ hθ1 U hU u G hu hclosed hnonneg hslice hmem htrace
  unfold dr811_step3_claim3_estimates
  let T : ℝ := M^(2-p.val)*R^p.val
  let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u
  let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R T M G
  let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    ({z | (∀ i, |z.1 i| < 1/2+(1/2:ℝ)^(j+1)) ∧ z.2 ∈ Ioo (0:ℝ) θ} ∩
      {z | V0 z < 1/2+(1/2:ℝ)^(j+1)})
  let Y : ℕ → ℝ := fun j =>
    (volume (A j)).toReal/((volume K1).toReal*θ)
  let Qbase : Set (PParabolic.Space n × ℝ) := K1 ×ˢ Ioo (0:ℝ) θ
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Qbase
  have hK1Vol : volume K1 = ENNReal.ofReal ((2:ℝ)^n) := by
    simpa only [K1] using dr811_unit_cube_volume n
  have hK1toReal : (volume K1).toReal = (2:ℝ)^n := by
    rw [hK1Vol,ENNReal.toReal_ofReal]
    positivity
  have hQbaseMeas : MeasurableSet Qbase := by
    dsimp only [Qbase,K1]
    have hK1open : IsOpen {x : PParabolic.Space n | ∀ i, |x i| < (1:ℝ)} := by
      rw [← dr811_ball_coordinate_cube (n := n) (by norm_num : (0:ℝ)<1)]
      exact Metric.isOpen_ball
    exact hK1open.measurableSet.prod isOpen_Ioo.measurableSet
  have hQbaseVol : volume Qbase = ENNReal.ofReal ((2:ℝ)^n*θ) := by
    have hprod : volume Qbase = volume K1*volume (Ioo (0:ℝ) θ) := by
      dsimp only [Qbase]
      rw [Measure.volume_eq_prod,Measure.prod_prod]
    rw [hprod,hK1Vol,Real.volume_Ioo]
    rw [← ENNReal.ofReal_mul]
    · simp
    · positivity
  have hQbaseTop : volume Qbase ≠ ⊤ := by rw [hQbaseVol]; exact ENNReal.ofReal_ne_top
  have hK0 : Set (PParabolic.Space n) := K1
  have hstep1 := dr811_step1_claim1 p hn hp2 y s R M θ hR hM hθ hθ1
    U hU u G hu hclosed hnonneg hslice hmem htrace
  rcases hstep1 with ⟨_hopen,hclosure,_hflux,hV0raw,hnonneg0,
    _hslice0,_hmem0,_hidentity,_htrace0⟩
  have hQbaseSubU0 : Qbase ⊆ PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s R T ⁻¹' U := by
    intro z hz
    apply hclosure
    apply subset_closure
    exact ⟨hz.1,⟨hz.2.1.le,hz.2.2.le⟩⟩
  have hμleU0 : μ ≤ volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s R T ⁻¹' U) := by
    dsimp only [μ]
    exact Measure.restrict_mono hQbaseSubU0 le_rfl
  have hμbase : (volume.restrict K1).prod (volume.restrict (Ioo (0:ℝ) θ)) = μ := by
    dsimp only [μ,Qbase]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have hnonnegBase : ∀ᵐ z ∂μ, 0 ≤ V0 z := by
    rw [← hμbase]
    exact hnonneg0
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [K1,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_unit_cube] using hK1toReal
  · have hpow : ((2:ℝ)^n)^d = (2:ℝ)^((n:ℝ)/((n:ℝ)+2)) := by
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      dsimp [d]
      ring
    calc
      C0 = Cstep*(2:ℝ)^((n:ℝ)/((n:ℝ)+2)) := hC0eq
      _ = Cstep*((volume K1).toReal)^d := by rw [hK1toReal,← hpow]
  · change (volume (A 0)).toReal/((volume K1).toReal*θ) ≤ 1
    have hA0sub : A 0 ⊆ Qbase := by
      intro z hz
      refine ⟨?_,hz.1.2⟩
      intro i
      have hi := hz.1.1 i
      norm_num [A] at hi ⊢
      exact hi
    have hA0vol : volume (A 0) ≤ volume Qbase := measure_mono hA0sub
    have hA0toReal : (volume (A 0)).toReal ≤ (2:ℝ)^n*θ := by
      have hto := ENNReal.toReal_mono hQbaseTop hA0vol
      rw [hQbaseVol,ENNReal.toReal_ofReal (mul_nonneg
        (pow_nonneg (by norm_num) _) hθ.le)] at hto
      exact hto
    change (volume (A 0)).toReal/((volume K1).toReal*θ) ≤ 1
    rw [hK1toReal]
    apply (div_le_iff₀ (mul_pos (pow_pos (by norm_num) n) hθ)).2
    simpa only [one_mul] using hA0toReal
  · classical
    have hV0ae : ∀ᵐ z ∂μ, 0 ≤ V0 z := hnonnegBase
    have hV0meas : AEMeasurable V0 μ := by
      exact hV0raw.1.1.aemeasurable.mono_measure hμleU0
    let rseq : ℕ → ℝ := fun k => 1/2+(1/2:ℝ)^(k+1)
    let rnextseq : ℕ → ℝ := fun k => 1/2+(1/2:ℝ)^(k+2)
    let rmidseq : ℕ → ℝ := fun k => rnextseq k+(rseq k-rnextseq k)*3/4
    let kseq : ℕ → ℝ := rseq
    let Qseq : ℕ → Set (PParabolic.Space n × ℝ) := fun k =>
      {z | (∀ i, |z.1 i| < rseq k) ∧ z.2 ∈ Ioo (0:ℝ) θ}
    let Aseq : ℕ → Set (PParabolic.Space n × ℝ) := fun k => Qseq k ∩ {z | V0 z < kseq k}
    let wseq : ℕ → PParabolic.Space n × ℝ → ℝ := fun k z => max (kseq k-V0 z) 0
    let Dseq : ℕ → Set (PParabolic.Space n) := fun k => {x | ∀ i, |x i| < rmidseq k}
    let Fof : ℕ → (PParabolic.Space n → ℝ) → PParabolic.Space n × ℝ → ℝ := fun k η z =>
      wseq k z*η z.1
    let Hof : ℕ → (PParabolic.Space n → ℝ) → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun k η z =>
      η z.1 • (if V0 z < kseq k then -G0 z else 0) +
        wseq k z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1
    -- Choose the cutoff witnesses from the fixed terminal data. These are used
    -- below for the moment and level-gap estimates.
    obtain ⟨ζseq,Lζseq,ηseq,hsourceFamily⟩ :=
      dr811_step3_choose_source_cutoff_family p hn hp2 y s R M θ
        hR hM hθ hθ1 U hU u G hu hclosed hnonneg hslice hmem htrace
    have hηspec (k : ℕ) :
        let rj : ℝ := 1/2+(1/2:ℝ)^(k+1)
        let rnext : ℝ := 1/2+(1/2:ℝ)^(k+2)
        let rmid : ℝ := rnext+(rj-rnext)*3/4
        let Dmid : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rmid}
        ∃ ζ : PParabolic.Space n → ℝ,
          (∀ x, 0 ≤ ηseq k x ∧ ηseq k x ≤ 1) ∧
          ContDiff ℝ (⊤ : ℕ∞) (ηseq k) ∧ HasCompactSupport (ηseq k) ∧
          tsupport (ηseq k) ⊆ Dmid ∧
          (∀ x, (∀ i, |x i| < rnext) → ηseq k x = 1) ∧
          (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq k) x‖+
            ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^k) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Dmid 0 θ
            (fun z => max (rj-V0 z) 0 * ηseq k z.1)
            (fun z => ηseq k z.1 • (if V0 z < rj then -G0 z else 0) +
              max (rj-V0 z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq k) z.1) ∧
          (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
            ∃ f : PParabolic.FunctionSpaces.W10pFunction Dmid p.q,
              (fun x => max (rj-V0 (x,t)) 0 * ηseq k x) =ᵐ[volume.restrict Dmid]
                f.toW1pFunction.toFun ∧
              (fun x => ηseq k x • (if V0 (x,t) < rj then -G0 (x,t) else 0) +
                max (rj-V0 (x,t)) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq k) x) =ᵐ[
                  volume.restrict Dmid]
                (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x))) ∧
          (essSup (fun t => ∫⁻ x in Dmid,
              ENNReal.ofReal ((max (rj-V0 (x,t)) 0 * ηseq k x)^2))
              (volume.restrict (Ioo (0:ℝ) θ)) +
            ∫⁻ z, ENNReal.ofReal
              (‖ηseq k z.1 • (if V0 z < rj then -G0 z else 0) +
                max (rj-V0 z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq k) z.1‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ ≤
            ENNReal.ofReal (4*(Cp+1)) *
              (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(k:ℝ))) *
                volume (Aseq k))) := by
      dsimp only
      rcases hsourceFamily k with ⟨_hζlip,_hζrange,_hζsmooth,_hζcompact,
        _hζsupport,_hζgrad,_hramps,_hτ,_hTime,_hzero,_hpoint,_havg,_hDR1,
        hηdata⟩
      rcases hηdata with ⟨hηrange,hηsmooth,hηcompact,hηsupport,hηplateau,
        hneighborhood,hgradSum,hFenergy,hzeroTrace,hFbound,_hFsliceEq,_hHintegralEq,_hFboundDj⟩
      exact ⟨ζseq k,hηrange,hηsmooth,hηcompact,hηsupport,hηplateau,
        hgradSum,hFenergy,hzeroTrace,hFbound⟩
    let Fseq : ℕ → PParabolic.Space n × ℝ → ℝ := fun k => Fof k (ηseq k)
    let Hseq : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun k => Hof k (ηseq k)
    let Qmidseq : ℕ → Set (PParabolic.Space n × ℝ) := fun k => Dseq k ×ˢ Ioo (0:ℝ) θ
    have hhalfPow (k : ℕ) : (1/2:ℝ)^(k+1) ≤ 1/2 := by
      rw [pow_succ]
      calc
        (1/2:ℝ)^k*(1/2) ≤ 1*(1/2) := by
          exact mul_le_mul_of_nonneg_right
            (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2)
              (by norm_num : (1/2:ℝ) ≤ 1)) (by norm_num)
        _ = 1/2 := by ring
    have hRadGap (k : ℕ) : 0 < rseq k-rnextseq k := by
      have hp : 0 < (1/2:ℝ)^(k+1) := pow_pos (by norm_num) _
      have hpow : (1/2:ℝ)^(k+2) = (1/2:ℝ)^(k+1)*(1/2) := by
        rw [show k+2=(k+1)+1 by omega,pow_succ]
      dsimp [rseq,rnextseq]
      rw [hpow]
      nlinarith
    have hrseqLeOne (k : ℕ) : rseq k ≤ 1 := by
      dsimp [rseq]
      linarith [hhalfPow k]
    have hrnextLeR (k : ℕ) : rnextseq k < rseq k := by
      have h := hRadGap k
      dsimp only [rseq,rnextseq] at h ⊢
      linarith
    have hrmidLeOne (k : ℕ) : rmidseq k ≤ 1 := by
      have hgap := hRadGap k
      have hr := hrseqLeOne k
      dsimp [rmidseq]
      nlinarith
    have hrmidPos (k : ℕ) : 0 < rmidseq k := by
      have hnext : 0 < rnextseq k := by dsimp [rnextseq]; positivity
      have hgap := hRadGap k
      dsimp [rmidseq]
      positivity
    have hrnextEq (k : ℕ) : rseq (k+1) = rnextseq k := by
      dsimp [rseq,rnextseq]
    have hDseqOpen (k : ℕ) : IsOpen (Dseq k) := by
      dsimp only [Dseq]
      rw [← dr811_ball_coordinate_cube (n := n) (hrmidPos k)]
      exact Metric.isOpen_ball
    have hQmidMeas (k : ℕ) : MeasurableSet (Qmidseq k) := by
      dsimp only [Qmidseq]
      exact (hDseqOpen k).measurableSet.prod isOpen_Ioo.measurableSet
    have hμmidProd (k : ℕ) :
        (volume.restrict (Dseq k)).prod (volume.restrict (Ioo (0:ℝ) θ)) =
          volume.restrict (Qmidseq k) := by
      dsimp only [Qmidseq]
      rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    have hQmidSubbase (k : ℕ) : Qmidseq k ⊆ Qbase := by
      intro z hz
      refine ⟨?_,hz.2⟩
      intro i
      exact (hz.1 i).trans_le (hrmidLeOne k)
    have hμmidLe (k : ℕ) : volume.restrict (Qmidseq k) ≤ μ := by
      dsimp only [μ]
      exact Measure.restrict_mono (hQmidSubbase k) le_rfl
    have hV0aeMid (k : ℕ) :
        ∀ᵐ z ∂((volume.restrict (Dseq k)).prod
          (volume.restrict (Ioo (0:ℝ) θ))), 0 ≤ V0 z := by
      have h := hV0ae.filter_mono (ae_mono (hμmidLe k))
      rw [hμmidProd k]
      exact h
    have hQseqMeas (k : ℕ) : MeasurableSet (Qseq k) := by
      have hr : 0 < rseq k := by dsimp [rseq]; positivity
      have hcube : IsOpen {x : PParabolic.Space n | ∀ i, |x i| < rseq k} := by
        rw [← dr811_ball_coordinate_cube (n := n) hr]
        exact Metric.isOpen_ball
      dsimp only [Qseq]
      exact hcube.measurableSet.prod isOpen_Ioo.measurableSet
    have hAmeas (k : ℕ) : NullMeasurableSet (Aseq k) μ := by
      have hpre : NullMeasurableSet {z | V0 z < kseq k} μ :=
        hV0meas.nullMeasurableSet_preimage measurableSet_Iio
      change NullMeasurableSet (Qseq k ∩ {z | V0 z < kseq k}) μ
      exact (hQseqMeas k).nullMeasurableSet.inter hpre
    have hAnest (k : ℕ) : Aseq (k+1) ⊆ Aseq k := by
      intro z hz
      change z ∈ Qseq (k+1) ∧ V0 z < kseq (k+1) at hz
      change z ∈ Qseq k ∧ V0 z < kseq k
      refine ⟨?_,?_
      ⟩
      · change (∀ i, |z.1 i| < rseq k) ∧ z.2 ∈ Ioo (0:ℝ) θ
        refine ⟨?_,hz.1.2⟩
        intro i
        have hzball : ∀ i, |z.1 i| < rseq (k+1) := hz.1.1
        rw [hrnextEq k] at hzball
        exact (hzball i).trans_le (le_of_lt (hrnextLeR k))
      · have hlevels : kseq (k+1) < kseq k := by
          dsimp [kseq,rseq]
          have hgap := hRadGap k
          dsimp [rseq,rnextseq] at hgap
          linarith
        exact lt_of_lt_of_le hz.2 (le_of_lt hlevels)
    have hAsubbase (k : ℕ) : Aseq k ⊆ Qbase := by
      intro z hz
      change z ∈ Qseq k ∧ V0 z < kseq k at hz
      refine ⟨?_,hz.1.2⟩
      intro i
      exact (hz.1.1 i).trans_le (hrseqLeOne k)
    have hmass (k : ℕ) : μ (Aseq k) = volume (Aseq k) := by
      dsimp only [μ]
      rw [Measure.restrict_apply' hQbaseMeas,
        inter_eq_left.mpr (hAsubbase k)]
    have hAkVolBound (k : ℕ) : μ (Aseq k) ≤ ENNReal.ofReal ((2:ℝ)^n) := by
      calc
        μ (Aseq k) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        _ = volume Qbase := by simp [μ]
        _ = ENNReal.ofReal ((2:ℝ)^n*θ) := hQbaseVol
        _ ≤ ENNReal.ofReal ((2:ℝ)^n) := by
          apply ENNReal.ofReal_le_ofReal
          calc
            (2:ℝ)^n*θ ≤ (2:ℝ)^n*1 :=
              mul_le_mul_of_nonneg_left hθ1 (by positivity)
            _ = (2:ℝ)^n := by ring
    have hFmeas (k : ℕ) : AEStronglyMeasurable (Fseq k) μ := by
      rcases hηspec k with ⟨ζ,hηrange,hηsmooth,hηcompact,hηsupport,
        hηplateau,hgradSum,hFenergy,hzeroTrace,hFbound⟩
      have heta : AEMeasurable (fun z : PParabolic.Space n × ℝ => ηseq k z.1) μ :=
        (hηsmooth.continuous.comp continuous_fst).aemeasurable
      have hw : AEMeasurable (fun z : PParabolic.Space n × ℝ => wseq k z) μ :=
        (aemeasurable_const.sub hV0meas).max aemeasurable_const
      dsimp only [Fseq,Fof]
      exact (hw.mul heta).aestronglyMeasurable
    have hlevelGap (k : ℕ) :
        (1-aiter)*Miter/(2:ℝ)^(k+1) = kseq k-kseq (k+1) := by
      have hhalf : (1/2:ℝ)^(k+2) = (1/2:ℝ)^(k+1)/2 := by
        rw [show k+2=(k+1)+1 by omega,pow_succ]
        ring
      have hinvpow (m : ℕ) : (2:ℝ)^m*(1/2:ℝ)^m = 1 := by
        rw [show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num, ← mul_pow]
        simp
      rw [hgapParam]
      dsimp [kseq,rseq]
      rw [show (k+1)+1=k+2 by omega,hhalf]
      field_simp [pow_ne_zero (k+1) (by norm_num : (2:ℝ) ≠ 0)]
      ring_nf
      nlinarith only [hinvpow k]
    have hFgap (k : ℕ) (z : PParabolic.Space n × ℝ)
        (hz : z ∈ Aseq (k+1)) :
        (1-aiter)*Miter/(2:ℝ)^(k+1) ≤ Fseq k z := by
      change z ∈ Qseq (k+1) ∧ V0 z < kseq (k+1) at hz
      have hηone : ηseq k z.1 = 1 := by
        rcases hηspec k with ⟨ζ,hηrange,hηsmooth,hηcompact,hηsupport,
          hηplateau,hgradSum,hFenergy,hzeroTrace,hFbound⟩
        apply hηplateau
        intro i
        exact (hz.1.1 i).trans_eq (hrnextEq k)
      have hwdiff :
          (1-aiter)*Miter/(2:ℝ)^(k+1) ≤ kseq k-V0 z := by
        rw [hlevelGap k]
        linarith
      have hw : (1-aiter)*Miter/(2:ℝ)^(k+1) ≤ wseq k z := by
        dsimp [wseq]
        exact hwdiff.trans (le_max_left _ _)
      simpa [Fseq,Fof,hηone] using hw
    have hFboundOne (k : ℕ) :
        ∀ᵐ z ∂((volume.restrict (Dseq k)).prod
          (volume.restrict (Ioo (0:ℝ) θ))), ‖Fseq k z‖ ≤ 1 := by
      filter_upwards [hV0aeMid k] with z hzV
      rcases hηspec k with ⟨ζ,hηrange,hηsmooth,hηcompact,hηsupport,
        hηplateau,hgradSum,hFenergy,hzeroTrace,hFbound⟩
      have ⟨hη0,hη1⟩ := hηrange z.1
      have hkw : 0 ≤ kseq k := by dsimp [kseq,rseq]; positivity
      have hkle : kseq k ≤ 1 := by dsimp [kseq,rseq]; linarith [hhalfPow k]
      have hw0 : 0 ≤ wseq k z := by dsimp [wseq]; exact le_max_right _ _
      have hwle : wseq k z ≤ kseq k := by
        dsimp [wseq]
        by_cases hv : kseq k-V0 z ≤ 0
        · rw [max_eq_right hv]
          exact hkw
        · rw [max_eq_left (le_of_lt (lt_of_not_ge hv))]
          linarith
      rw [Real.norm_eq_abs]
      calc
        |Fseq k z| = |wseq k z * ηseq k z.1| := by rfl
        _ = wseq k z * ηseq k z.1 := abs_of_nonneg (mul_nonneg hw0 hη0)
        _ ≤ wseq k z := by nlinarith [hη1,hw0]
        _ ≤ 1 := hwle.trans hkle
    have hFmoment (k : ℕ) :
        (∫⁻ z, ‖Fseq k z‖ₑ^sSob ∂μ) ≤
          ENNReal.ofReal Cs *
            (ENNReal.ofReal (Msum*(2:ℝ)^(p.val*(k:ℝ))) * μ (Aseq k))^
              (1+p.val/(n:ℝ)) := by
      rcases hηspec k with ⟨ζ,hηrange,hηsmooth,hηcompact,hηsupport,
        hηplateau,hgradSum,hFenergy,hzeroTrace,hFbound⟩
      let Ek : ℝ≥0∞ := ENNReal.ofReal (Miter*(2:ℝ)^(p.val*(k:ℝ))) *
        μ (Aseq k)
      have hcoeff0 : 4*(Cp+1)*(64*(n:ℝ))^p.val ≤ Miter := by
        dsimp [Miter,H0]
        linarith
      have hcoeff :
          4*(Cp+1)*((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(k:ℝ))) ≤
            Miter*(2:ℝ)^(p.val*(k:ℝ)) := by
        calc
          _ = (4*(Cp+1)*(64*(n:ℝ))^p.val)*(2:ℝ)^(p.val*(k:ℝ)) := by ring
          _ ≤ Miter*(2:ℝ)^(p.val*(k:ℝ)) :=
            mul_le_mul_of_nonneg_right hcoeff0 (Real.rpow_nonneg (by norm_num) _)
      have hboundEN :
          ENNReal.ofReal (4*(Cp+1)) *
            (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(k:ℝ))) *
              volume (Aseq k)) ≤ Ek := by
        calc
          _ = (ENNReal.ofReal (4*(Cp+1)) *
                ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(k:ℝ)))) *
                volume (Aseq k) := by ac_rfl
          _ = ENNReal.ofReal
                (4*(Cp+1)*((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(k:ℝ)))) *
                volume (Aseq k) := by
              rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4*(Cp+1))]
          _ ≤ ENNReal.ofReal (Miter*(2:ℝ)^(p.val*(k:ℝ))) *
                volume (Aseq k) := by
              exact mul_le_mul_of_nonneg_right
                (ENNReal.ofReal_le_ofReal hcoeff) bot_le
          _ = Ek := by simp [Ek,← hmass k]
      have hE :
          essSup (fun t => ∫⁻ x in Dseq k,
              ENNReal.ofReal (Fseq k (x,t)^2))
              (volume.restrict (Ioo (0:ℝ) θ)) +
            ∫⁻ z, ENNReal.ofReal (‖Hseq k z‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Dseq k) 0 θ ≤ Ek := by
        calc
          _ ≤ ENNReal.ofReal (4*(Cp+1)) *
              (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(k:ℝ))) *
                volume (Aseq k)) := hFbound
          _ ≤ Ek := hboundEN
      have hEtop : Ek ≠ ⊤ := by
        dsimp [Ek]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hAkVolBound k))
      have hMomMid := dr811_DR2_moment_bound p hn Cs hCs hSob
        (rmidseq k) θ (hrmidPos k) hθ (Fseq k) (Hseq k)
        hFenergy hzeroTrace (hFboundOne k) Ek hE hEtop
      have hMsumLe : Miter ≤ Msum := by
        dsimp [Msum]
        have h1 : 1 ≤ Miter := by dsimp [Miter]; linarith
        have hprod : 0 ≤ (Miter-1)*Miter :=
          mul_nonneg (sub_nonneg.mpr h1) hMiter.le
        have hsq : Miter ≤ Miter^2 := by nlinarith only [hprod]
        have hpown : 0 ≤ Miter^p.val := Real.rpow_nonneg hMiter.le _
        exact le_trans hsq (le_add_of_nonneg_left hpown)
      have hscale :
          ENNReal.ofReal (Miter*(2:ℝ)^(p.val*(k:ℝ))) ≤
            ENNReal.ofReal (Msum*(2:ℝ)^(p.val*(k:ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right hMsumLe
          (Real.rpow_nonneg (by norm_num) _)
      have htarget : Ek ≤
          ENNReal.ofReal (Msum*(2:ℝ)^(p.val*(k:ℝ))) * μ (Aseq k) := by
        dsimp [Ek]
        exact mul_le_mul_of_nonneg_right hscale bot_le
      have hrpow : 0 ≤ 1+p.val/(n:ℝ) := by
        have hqnonneg : 0 ≤ p.val/(n:ℝ) := div_nonneg p.pos.le hn0.le
        linarith
      have hMomScale := ENNReal.rpow_le_rpow htarget hrpow
      have hMom : ENNReal.ofReal Cs * Ek^(1+p.val/(n:ℝ)) ≤
          ENNReal.ofReal Cs *
            (ENNReal.ofReal (Msum*(2:ℝ)^(p.val*(k:ℝ))) * μ (Aseq k))^
              (1+p.val/(n:ℝ)) :=
        mul_le_mul_of_nonneg_left hMomScale bot_le
      have hMiddled := hMomMid.trans hMom
      have hμint :
          (∫⁻ z, ‖Fseq k z‖ₑ^sSob ∂μ) =
            ∫⁻ z, ‖Fseq k z‖ₑ^sSob ∂(volume.restrict (Qmidseq k)) := by
        have hsupportZero : ∀ᵐ z ∂(μ.restrict (Qmidseq k)ᶜ), Fseq k z = 0 := by
          apply (ae_restrict_iff' (hQmidMeas k).compl).2
          filter_upwards [ae_restrict_mem hQbaseMeas] with z hzbase hzmid
          have hxout : z.1 ∉ Dseq k := by
            intro hx
            exact hzmid ⟨hx,hzbase.2⟩
          have hηzero : ηseq k z.1 = 0 := by
            by_contra hne
            have hts : z.1 ∈ tsupport (ηseq k) :=
              subset_closure (by simpa [Function.mem_support] using hne)
            exact hxout ((hηsupport hts))
          simp [Fseq,Fof,hηzero]
        have hzeroInt :
            (∫⁻ z, ‖Fseq k z‖ₑ^sSob ∂(μ.restrict (Qmidseq k)ᶜ)) = 0 := by
          apply lintegral_eq_zero_of_ae_eq_zero
          filter_upwards [hsupportZero] with z hz
          have hsp : 0 < sSob := by linarith
          simp [hz,hsp]
        have hsplit :
            (∫⁻ z, ‖Fseq k z‖ₑ^sSob ∂μ) =
              (∫⁻ z, ‖Fseq k z‖ₑ^sSob ∂(μ.restrict (Qmidseq k))) +
                (∫⁻ z, ‖Fseq k z‖ₑ^sSob ∂(μ.restrict (Qmidseq k)ᶜ)) := by
          rw [← lintegral_add_compl (f := fun z => ‖Fseq k z‖ₑ^sSob)
            (hQmidMeas k)]
        rw [hsplit,hzeroInt,add_zero]
        have hrestrict : μ.restrict (Qmidseq k) = volume.restrict (Qmidseq k) := by
          dsimp [μ]
          exact Measure.restrict_restrict_of_subset (hQmidSubbase k)
        exact congrArg (fun ν : Measure (PParabolic.Space n × ℝ) =>
          ∫⁻ z, ‖Fseq k z‖ₑ^sSob ∂ν) hrestrict
      rw [hμint]
      rw [← hμmidProd k]
      simpa only [sSob] using hMiddled
    have haiterlt : aiter < 1 := by
      dsimp [aiter]
      exact sub_lt_self _ (div_pos (by norm_num) hMiter)
    have hlevelIter := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.level_iteration_recurrence
      (μ := μ) n (by omega : 0 < n) p aiter Miter Cs haiterlt hMiter hCs
    obtain ⟨Cgen,Bgen,hCgenPos,hBgenGt,hCgenEq,hBgenEq,_hqgen,hrec⟩ := hlevelIter
    have hvolIter (j : ℕ) : μ (Aseq j) ≤
        ENNReal.ofReal ((2:ℝ)^n*(1:ℝ)^((n:ℝ)+p.val)) := by
      simpa only [Real.one_rpow,mul_one] using hAkVolBound j
    have hmomentIter (j : ℕ) :
        (∫⁻ z, ‖Fseq j z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂μ) ≤
          ENNReal.ofReal Cs *
            (ENNReal.ofReal ((Miter^p.val+Miter^2)*(2:ℝ)^(p.val*(j:ℝ))*
              (1:ℝ)^(-p.val))*μ (Aseq j))^(1+p.val/(n:ℝ)) := by
      simpa [sSob,Msum,Real.one_rpow] using hFmoment j
    have hsourceRec := hrec (r := (1:ℝ)) (by norm_num) Aseq Fseq
      hAmeas hAnest hvolIter hFmeas hFgap hmomentIter
    have hCsExp : 1/(p.val*((n:ℝ)+2)/(n:ℝ)) = 1/sSob := by
      dsimp [sSob]
    have hCgenC0 : Cgen = C0 := by
      rw [hCgenEq,hgapParam,hβid,hCsExp]
      dsimp [C0,Cstep]
      field_simp
      ring
    have hBgenB : Bgen = B := by
      change Bgen = (2:ℝ)^(1+p.val*β)
      rw [hBgenEq,hβid]
    have hAseqEq (j : ℕ) : A j = Aseq j := by rfl
    have hYeq (j : ℕ) :
        Y j = (μ (Aseq j)).toReal/((2:ℝ)^n*θ) := by
      dsimp only [Y]
      rw [hAseqEq j,hK1toReal,← hmass j]
    have hbar (j : ℕ) :
        (μ (Aseq j)).toReal/((2:ℝ)^n) = θ*Y j := by
      rw [hYeq j]
      field_simp [ne_of_gt hθ,ne_of_gt (pow_pos (by norm_num : (0:ℝ)<2) n)]
    have hYnonneg (j : ℕ) : 0 ≤ Y j := by
      rw [hYeq j]
      exact div_nonneg ENNReal.toReal_nonneg
        (mul_pos (pow_pos (by norm_num : (0:ℝ)<2) n) hθ).le
    have hKpow : ((2:ℝ)^n)^d = (2:ℝ)^((n:ℝ)/((n:ℝ)+2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      dsimp [d]
      ring
    have hC0volume : C0 = Cstep*((2:ℝ)^n)^d := by
      rw [hC0eq,hKpow]
    have hbarRec (j : ℕ) :
        (μ (Aseq (j+1))).toReal/((2:ℝ)^n) ≤
          C0*B^j*((μ (Aseq j)).toReal/((2:ℝ)^n))^(1+d) := by
      rcases hsourceRec j with ⟨_hholder,_hexponents,_hpower,_hnormalization,hrecY⟩
      rw [hCgenC0,hBgenB] at hrecY
      simpa [Real.one_rpow,d,div_eq_mul_inv] using hrecY
    refine ⟨ζseq,Lζseq,ηseq,hsourceFamily,?_⟩
    change (∀ j : ℕ,
        Y (j+1) ≤ C0*θ^d*B^j*(Y j)^(1+d)) ∧
      (∀ j : ℕ,
        (volume (A (j+1))).toReal ≤
          Cstep*(2:ℝ)^(j*(1+p.val*β))*((volume (A j)).toReal)^(1+d)) ∧
      dr811_step3_cutoff_estimates p Cenergy Cs θ sSob V0 A ηseq
    refine ⟨?_,?_,?_⟩
    · intro j
      have hbarRec := hbarRec j
      calc
        Y (j+1) = (μ (Aseq (j+1))).toReal/((2:ℝ)^n*θ) := hYeq (j+1)
        _ = ((μ (Aseq (j+1))).toReal/((2:ℝ)^n))/θ := by
          field_simp [ne_of_gt hθ,ne_of_gt (pow_pos (by norm_num : (0:ℝ)<2) n)]
        _ ≤ (C0*B^j*((μ (Aseq j)).toReal/((2:ℝ)^n))^(1+d))/θ :=
          div_le_div_of_nonneg_right hbarRec hθ.le
        _ = C0*θ^d*B^j*(Y j)^(1+d) := by
          rw [hbar j,Real.mul_rpow hθ.le (hYnonneg j),Real.rpow_add hθ,
            Real.rpow_one]
          field_simp [ne_of_gt hθ]
    · intro j
      have hvolRec : ∀ k : ℕ,
          (volume (Aseq (k+1))).toReal/((2:ℝ)^n) ≤
            C0*B^k*((volume (Aseq k)).toReal/((2:ℝ)^n))^(1+d) := by
        intro k
        rw [← hmass (k+1),← hmass k]
        exact hbarRec k
      have hUnnormalized := dr811_step3_unnormalized_recurrence
        p β d B Cstep C0 Aseq hC0volume (by rfl) (by rfl) hvolRec
      simpa only [hAseqEq] using hUnnormalized j
    · intro j
      let Dmid : Set (PParabolic.Space n) :=
        {x | ∀ i, |x i| < (1/2+(1/2:ℝ)^(j+2))+
          ((1/2+(1/2:ℝ)^(j+1))-(1/2+(1/2:ℝ)^(j+2)))*3/4}
      let Fj : PParabolic.Space n × ℝ → ℝ := fun z => Fseq j z
      let Cenergy : ℝ :=
        (4*(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2+1)*(64*(n:ℝ))^p.val+1)^p.val+
          (4*(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2+1)*(64*(n:ℝ))^p.val+1)^2
      let Ej : ℝ≥0∞ := ENNReal.ofReal
        (Cenergy*(2:ℝ)^(p.val*(j:ℝ))) * volume (A j)
      have hgapValue :
          (1/2+(1/2:ℝ)^(j+1))-(1/2+(1/2:ℝ)^(j+2)) =
            (1/2:ℝ)^(j+2) := by
        have htwice : (1/2:ℝ)^(j+1) = 2*(1/2:ℝ)^(j+2) := by
          have hpow1 : (1/2:ℝ)^(j+1) = (1/2:ℝ)^j*(1/2:ℝ) := by
            rw [pow_succ]
          have hpow2 : (1/2:ℝ)^(j+2) =
              (1/2:ℝ)^(j+1)*(1/2:ℝ) := by
            rw [show j+2=(j+1)+1 by omega,pow_succ]
          rw [hpow1,hpow2]
          ring
        rw [htwice]
        ring
      have hgapPow : kseq j-kseq (j+1) = (1/2:ℝ)^(j+2) := by
        dsimp [kseq,rseq]
        rw [show j+2=(j+1)+1 by omega,pow_succ]
        ring
      have hgap : ∀ z, z ∈ A (j+1) →
          PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_cutoff_product V0 ηseq j z ≥
            (1/2+(1/2:ℝ)^(j+1))-(1/2+(1/2:ℝ)^(j+2)) := by
        intro z hz
        have hz' : z ∈ Aseq (j+1) := by
          rw [← hAseqEq (j+1)]
          exact hz
        have h := hFgap j z hz'
        have hlev : (1-aiter)*Miter/(2:ℝ)^(j+1) = (1/2:ℝ)^(j+2) :=
          (hlevelGap j).trans hgapPow
        have hsource : (1/2:ℝ)^(j+2) ≤ Fseq j z := by
          rw [← hlev]
          exact h
        change (1/2+(1/2:ℝ)^(j+1))-(1/2+(1/2:ℝ)^(j+2)) ≤ Fseq j z
        rw [hgapValue]
        exact hsource
      have hmoment := hFmoment j
      have hAeq : Aseq j = A j := by rfl
      have hEj : Ej =
          ENNReal.ofReal (Msum*(2:ℝ)^(p.val*(j:ℝ))) * μ (Aseq j) := by
        dsimp only [Ej]
        rw [← hAeq,← hmass j]
      have hμcube : (volume.restrict K1).prod
          (volume.restrict (Ioo (0:ℝ) θ)) =
            volume.restrict (K1 ×ˢ Ioo (0:ℝ) θ) := by
        rw [Measure.prod_restrict,← Measure.volume_eq_prod]
      have hmomentCube :
          (∫⁻ z, ‖Fseq j z‖ₑ^sSob
            ∂volume.restrict (K1 ×ˢ Ioo (0:ℝ) θ)) ≤
            ENNReal.ofReal Cs *
              (ENNReal.ofReal (Msum*(2:ℝ)^(p.val*(j:ℝ))) * μ (Aseq j))^
                (1+p.val/(n:ℝ)) := by
        rw [← hμcube,hμbase]
        exact hmoment
      have hmoment' :
          (∫⁻ z in ({x | ∀ i, |x i| < (1:ℝ)} ×ˢ Ioo (0:ℝ) θ),
            ‖Fj z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂volume) ≤
            ENNReal.ofReal Cs * Ej^(1+p.val/(n:ℝ)) := by
        change (∫⁻ z, ‖Fseq j z‖ₑ^sSob
          ∂volume.restrict (K1 ×ˢ Ioo (0:ℝ) θ)) ≤
            ENNReal.ofReal Cs * Ej^(1+p.val/(n:ℝ))
        rw [hEj]
        exact hmomentCube
      constructor
      · exact hgap
      constructor
      · exact hgapValue
      · exact hmoment'

private theorem dr811_step3_claim3 {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (hp2 : p.val < 2) :
    ∃ Cstep C0 Cmoment : ℝ, 0 < Cstep ∧ 0 < C0 ∧ 0 < Cmoment ∧
      let β : ℝ := ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))
      let d : ℝ := 1/((n:ℝ)+2)
      let sSob : ℝ := p.val*((n:ℝ)+2)/(n:ℝ)
      let B : ℝ := (2:ℝ)^(1+p.val*β)
      1 < B ∧
      (1+p.val/(n:ℝ))/sSob = β ∧
      1-1/sSob+β = 1+d ∧
      ∀ (y : PParabolic.Space n) (s R M θ : ℝ), 0 < R → 0 < M → 0 < θ → θ ≤ 1 →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
        Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U →
      (∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
        (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s)) →
      MemLp (fun x => u (x,s)) 1
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}) →
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h,
          eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
        (𝓝[>] 0) (𝓝 0) →
      (fun {n : ℕ} (p : PParabolic.Exponent)
    (β d sSob B Cstep C0 Cmoment Cenergy θ : ℝ)
    (y : PParabolic.Space n) (s R M : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (Cp : ℝ) =>
  (volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_unit_cube n)).toReal = (2:ℝ)^n ∧
  C0 = Cstep*((volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_unit_cube n)).toReal)^d ∧
  PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass
    (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ 0 ≤ 1 ∧
  ∃ ζseq : ℕ → PParabolic.Space n → ℝ, ∃ Lζseq : ℕ → NNReal,
    ∃ ηseq : ℕ → PParabolic.Space n → ℝ,
    (fun {n : ℕ} (p : PParabolic.Exponent)
    (Cp θ : ℝ) (V0 : PParabolic.Space n × ℝ → ℝ)
    (G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ζseq : ℕ → PParabolic.Space n → ℝ) (Lζseq : ℕ → NNReal)
    (ηseq : ℕ → PParabolic.Space n → ℝ) =>
  ∀ j : ℕ,
    let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
    let kj : ℝ := 1/2+(1/2:ℝ)^(j+1)
    let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
    let Qj : Set (PParabolic.Space n × ℝ) :=
      {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo (0:ℝ) θ}
    let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V0 z < kj}
    let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V0 z) 0
    LipschitzWith (Lζseq j) (ζseq j) ∧
    (∀ x, 0 ≤ ζseq j x ∧ ζseq j x ≤ 1) ∧
    ContDiff ℝ (⊤ : ℕ∞) (ζseq j) ∧ HasCompactSupport (ζseq j) ∧
    tsupport (ζseq j) ⊆ Dj ∧
    (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (ζseq j) x‖ ≤
      (64*(n:ℝ))*(2:ℝ)^j) ∧
    (∀ ε : ℝ, 0 < ε →
      let χε : ℝ → ℝ := fun t => max 0 (min (t/ε) 1)
      let φ : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j) χε
      LipschitzWith (Lζseq j+Real.toNNReal ε⁻¹) φ ∧
      (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      (∀ t ∈ Icc (0:ℝ) θ,
        tsupport (fun x : PParabolic.Space n => φ (x,t)) ⊆ closure Dj) ∧
      (∀ x, φ (x,0)=0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
        PParabolic.FunctionSpaces.HasWeakGradientOn Dj (fun x => wj (x,t))
          (fun x i => if V0 (x,t)<kj then -G0 (x,t) i else 0)) ∧
      (essSup (fun t => ∫⁻ x in Dj,
          ENNReal.ofReal (φ (x,t)^2*wj (x,t)^2))
          (volume.restrict (Ioo (0:ℝ) θ)) +
        ∫⁻ z, ENNReal.ofReal
          (φ z^2 * ‖if V0 z < kj then -G0 z else 0‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
        ENNReal.ofReal Cp *
          ∫⁻ z, ENNReal.ofReal
            (wj z^p.val*φ z^(2-p.val)*
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val +
             wj z^2*φ z^(2-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z|)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) ∧
      (∫⁻ z, ENNReal.ofReal
          (wj z^p.val*φ z^(2-p.val)*
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
        ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
          volume Aj)) ∧
    Tendsto (fun ε : ℝ => ENNReal.ofReal ε⁻¹ *
      ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
        ENNReal.ofReal (wj (x,t)^2*(ζseq j x)^2))
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε →
      ∫⁻ z, ENNReal.ofReal
        (wj z^2 * PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j)
          (fun t => max 0 (min (t/ε) 1)) z *
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j)
              (fun t => max 0 (min (t/ε) 1))) z|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
      ENNReal.ofReal ε⁻¹ *
        ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
          ENNReal.ofReal (wj (x,t)^2*(ζseq j x)^2)) ∧
    (∀ᵐ x ∂volume.restrict Dj, wj (x,0) = 0) ∧
    (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
      ∀ᵐ x ∂volume.restrict Dj,
        wj (x,t)^2*(ζseq j x)^2 ≤ |V0 (x,t)-V0 (x,0)|) ∧
    (∀ ε : ℝ, 0 < ε → ε < θ →
      ENNReal.ofReal ε⁻¹ *
        ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
          ENNReal.ofReal (wj (x,t)^2*(ζseq j x)^2) ≤
      ENNReal.ofReal ε⁻¹ *
        ∫⁻ t in Ioo (0:ℝ) ε,
          eLpNorm (fun x => V0 (x,t)-V0 (x,0)) 1
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < (1:ℝ)})) ∧
    (essSup (fun t => ∫⁻ x in Dj,
        ENNReal.ofReal ((ζseq j x)^2*wj (x,t)^2))
        (volume.restrict (Ioo (0:ℝ) θ)) +
      ∫⁻ z, ENNReal.ofReal
        ((ζseq j z.1)^2 * ‖if V0 z < kj then -G0 z else 0‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
      ENNReal.ofReal Cp *
        (ENNReal.ofReal
          ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) * volume Aj)) ∧
    (fun {n : ℕ} (p : PParabolic.Exponent)
    (Cp θ : ℝ) (V0 : PParabolic.Space n × ℝ → ℝ) (G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ζ η : PParabolic.Space n → ℝ) (j : ℕ) =>
  let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
  let rnext : ℝ := 1/2+(1/2:ℝ)^(j+2)
  let rmid : ℝ := rnext+(rj-rnext)*3/4
  let Dmid : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rmid}
  let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
  let Qj : Set (PParabolic.Space n × ℝ) :=
    {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo (0:ℝ) θ}
  let Fj : PParabolic.Space n × ℝ → ℝ := fun z => max (rj-V0 z) 0 * η z.1
  let Hj : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    η z.1 • (if V0 z < rj then -G0 z else 0) +
      max (rj-V0 z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1
  (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
  ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
  tsupport η ⊆ Dmid ∧
  (∀ x, (∀ i, |x i| < rnext) → η x = 1) ∧
  (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport η ⊆ N ∧
    ∀ x ∈ N, ζ x = 1) ∧
  (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖+
    ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
  PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Dmid 0 θ
    (fun z => max (rj-V0 z) 0 * η z.1)
    (fun z => η z.1 • (if V0 z < rj then -G0 z else 0) +
      max (rj-V0 z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) ∧
  (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
    ∃ f : PParabolic.FunctionSpaces.W10pFunction Dmid p.q,
      (fun x => max (rj-V0 (x,t)) 0 * η x) =ᵐ[volume.restrict Dmid]
        f.toW1pFunction.toFun ∧
      (fun x => η x • (if V0 (x,t) < rj then -G0 (x,t) else 0) +
        max (rj-V0 (x,t)) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient η x) =ᵐ[volume.restrict Dmid]
        (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x))) ∧
  (essSup (fun t => ∫⁻ x in Dmid,
      ENNReal.ofReal ((max (rj-V0 (x,t)) 0 * η x)^2))
      (volume.restrict (Ioo (0:ℝ) θ)) +
    ∫⁻ z, ENNReal.ofReal
      (‖η z.1 • (if V0 z < rj then -G0 z else 0) +
        max (rj-V0 z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖^p.val)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ ≤
    ENNReal.ofReal (4*(Cp+1)) *
      (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
        volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set V0 θ j))) ∧
  (∀ t : ℝ, (∫⁻ x in Dmid, ENNReal.ofReal (Fj (x,t)^2)) =
    ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2)) ∧
  ((∫⁻ z, ENNReal.ofReal (‖Hj z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) =
    ∫⁻ z in Qj, ENNReal.ofReal (‖Hj z‖^p.val) ∂volume) ∧
  (essSup (fun t => ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2))
      (volume.restrict (Ioo (0:ℝ) θ)) +
    ∫⁻ z in Qj, ENNReal.ofReal (‖Hj z‖^p.val) ∂volume ≤
    ENNReal.ofReal (4*(Cp+1)) *
      (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
        volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set V0 θ j)))
) p Cp θ V0 G0 (ζseq j) (ηseq j) j
) p Cp θ
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) G0 ζseq Lζseq ηseq ∧
    (fun {n : ℕ} (p : PParabolic.Exponent)
    (β d sSob B Cstep C0 Cmoment Cenergy θ : ℝ)
    (V0 : PParabolic.Space n × ℝ → ℝ) (A : ℕ → Set (PParabolic.Space n × ℝ))
    (ηseq : ℕ → PParabolic.Space n → ℝ) =>
  (∀ j : ℕ,
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass V0 θ (j+1) ≤
      C0*θ^d*B^j*(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass V0 θ j)^(1+d)) ∧
  (∀ j : ℕ,
    (volume (A (j+1))).toReal ≤
      Cstep*(2:ℝ)^(j*(1+p.val*β))*((volume (A j)).toReal)^(1+d)) ∧
  (fun {n : ℕ} (p : PParabolic.Exponent)
    (Cenergy Cmoment θ sSob : ℝ) (V0 : PParabolic.Space n × ℝ → ℝ)
    (A : ℕ → Set (PParabolic.Space n × ℝ)) (ηseq : ℕ → PParabolic.Space n → ℝ) =>
  ∀ j : ℕ,
    (∀ z, z ∈ A (j+1) → PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_cutoff_product V0 ηseq j z ≥
      (1/2+(1/2:ℝ)^(j+1))-(1/2+(1/2:ℝ)^(j+2))) ∧
    (1/2+(1/2:ℝ)^(j+1))-(1/2+(1/2:ℝ)^(j+2)) = (1/2:ℝ)^(j+2) ∧
    (∫⁻ z, ‖PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_cutoff_product V0 ηseq j z‖ₑ^sSob
      ∂volume.restrict ({x | ∀ i, |x i| < (1:ℝ)} ×ˢ Ioo (0:ℝ) θ)) ≤
      ENNReal.ofReal Cmoment *
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_level_energy p Cenergy A j)^(1+p.val/(n:ℝ))
) p Cenergy Cmoment θ sSob V0 A ηseq
) p β d sSob B Cstep C0 Cmoment
      Cenergy θ (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u)
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ) ηseq
) p β d sSob B Cstep C0 Cmoment
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_energy_constant (n := n) p hp2) θ y s R M u
        (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G)
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2) := by
  exact dr811_step3_claim3_internal p hn hp2

private theorem dr811_step3_claim3_fixed {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (hp2 : p.val < 2) :
    ∃ Cstep C0 Cmoment : ℝ, 0 < Cstep ∧ 0 < C0 ∧ 0 < Cmoment ∧
      let β : ℝ := ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))
      let d : ℝ := 1/((n:ℝ)+2)
      let sSob : ℝ := p.val*((n:ℝ)+2)/(n:ℝ)
      let B : ℝ := (2:ℝ)^(1+p.val*β)
      1 < B ∧
      (1+p.val/(n:ℝ))/sSob = β ∧
      1-1/sSob+β = 1+d ∧
      ∀ (y : PParabolic.Space n) (s R M θ : ℝ), 0 < R → 0 < M → 0 < θ → θ ≤ 1 →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
        Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U →
      (∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
        (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s)) →
      MemLp (fun x => u (x,s)) 1
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}) →
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h,
          eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
        (𝓝[>] 0) (𝓝 0) →
      ∀ (ζseq : ℕ → PParabolic.Space n → ℝ) (Lζseq : ℕ → NNReal)
        (ηseq : ℕ → PParabolic.Space n → ℝ),
      dr811_step3_source_cutoff_family p (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2) θ
        (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R (M^(2-p.val)*R^p.val) M u)
        (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G)
        ζseq Lζseq ηseq →
      dr811_step3_fixed_claim3_estimates p β d sSob B Cstep C0 Cmoment
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_energy_constant (n := n) p hp2) θ y s R M u
        (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G)
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2) ζseq Lζseq ηseq := by
  obtain ⟨Cs,hCs,hSob⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.exists_dr2_parabolic_sobolev n hn p
  let Cp : ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2
  let β : ℝ := ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))
  let d : ℝ := 1/((n:ℝ)+2)
  let sSob : ℝ := p.val*((n:ℝ)+2)/(n:ℝ)
  let B : ℝ := (2:ℝ)^(1+p.val*β)
  let Cenergy : ℝ :=
    (4*(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2+1)*(64*(n:ℝ))^p.val+1)^p.val+
      (4*(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2+1)*(64*(n:ℝ))^p.val+1)^2
  let H0 : ℝ := 4*(Cp+1)*(64*(n:ℝ))^p.val
  let Miter : ℝ := H0+1
  let Msum : ℝ := Miter^p.val+Miter^2
  let aiter : ℝ := 1-(1/2:ℝ)/Miter
  let Cstep : ℝ := 4*Cs^(1/sSob)*Msum^β
  let C0 : ℝ := Cstep*(2:ℝ)^((n:ℝ)/((n:ℝ)+2))
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : 0 < (n:ℝ)+2 := by linarith
  have hβ : 0 < β := by
    dsimp [β]
    exact div_pos (add_pos hn0 p.pos) (mul_pos p.pos hn2)
  have hd : 0 < d := by dsimp [d]; exact one_div_pos.mpr hn2
  have hsSob : 1 < sSob := by
    dsimp [sSob]
    apply (lt_div_iff₀ hn0).2
    have h := mul_pos (sub_pos.mpr p.one_lt) hn0
    nlinarith only [h,p.pos]
  have hCp : 0 < Cp := by
    dsimp [Cp,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant]
    exact (PParabolic.Regularity.Internal.dr1_lower_truncation_energy p 2
      (max_le_iff.mpr ⟨hp2.le,le_rfl⟩)).choose_spec.1
  have hH0 : 0 < H0 := by dsimp [H0]; positivity
  have hMiter : 0 < Miter := by dsimp [Miter]; linarith
  have hMsum : 0 < Msum := by dsimp [Msum]; positivity
  have hgapParam : (1-aiter)*Miter = (1/2:ℝ) := by
    dsimp [aiter]
    field_simp [hMiter.ne']
    ring
  have hMsumH0 : H0 ≤ Msum := by
    dsimp [Msum,Miter]
    have hh : 0 ≤ H0 := hH0.le
    have hpow : 0 ≤ (H0+1)^p.val := Real.rpow_nonneg (by linarith) _
    nlinarith [sq_nonneg H0]
  have hCstep : 0 < Cstep := by dsimp [Cstep]; positivity
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  have hB : 1 < B := by
    dsimp [B]
    have he : 0 < 1+p.val*β := add_pos one_pos (mul_pos p.pos hβ)
    simpa only [Real.one_rpow] using
      Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 1)
        (by norm_num : (1:ℝ) < 2) he
  have hβid : (1+p.val/(n:ℝ))/sSob = β := by
    dsimp [sSob,β]
    field_simp [hn0.ne',p.pos.ne']
  have hdid : 1-1/sSob+β = 1+d := by
    dsimp [sSob,β,d]
    field_simp [hn0.ne',p.pos.ne']
    ring
  have hC0eq : C0 = Cstep*(2:ℝ)^((n:ℝ)/((n:ℝ)+2)) := rfl
  refine ⟨Cstep,C0,Cs,hCstep,hC0,hCs,hB,hβid,hdid,?_⟩
  intro y s R M θ hR hM hθ hθ1 U hU u G hu hclosed hnonneg hslice hmem htrace ζseq Lζseq ηseq hsourceFamily
  unfold dr811_step3_fixed_claim3_estimates
  let T : ℝ := M^(2-p.val)*R^p.val
  let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u
  let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R T M G
  let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    ({z | (∀ i, |z.1 i| < 1/2+(1/2:ℝ)^(j+1)) ∧ z.2 ∈ Ioo (0:ℝ) θ} ∩
      {z | V0 z < 1/2+(1/2:ℝ)^(j+1)})
  let Y : ℕ → ℝ := fun j =>
    (volume (A j)).toReal/((volume K1).toReal*θ)
  let Qbase : Set (PParabolic.Space n × ℝ) := K1 ×ˢ Ioo (0:ℝ) θ
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Qbase
  have hK1Vol : volume K1 = ENNReal.ofReal ((2:ℝ)^n) := by
    simpa only [K1] using dr811_unit_cube_volume n
  have hK1toReal : (volume K1).toReal = (2:ℝ)^n := by
    rw [hK1Vol,ENNReal.toReal_ofReal]
    positivity
  have hQbaseMeas : MeasurableSet Qbase := by
    dsimp only [Qbase,K1]
    have hK1open : IsOpen {x : PParabolic.Space n | ∀ i, |x i| < (1:ℝ)} := by
      rw [← dr811_ball_coordinate_cube (n := n) (by norm_num : (0:ℝ)<1)]
      exact Metric.isOpen_ball
    exact hK1open.measurableSet.prod isOpen_Ioo.measurableSet
  have hQbaseVol : volume Qbase = ENNReal.ofReal ((2:ℝ)^n*θ) := by
    have hprod : volume Qbase = volume K1*volume (Ioo (0:ℝ) θ) := by
      dsimp only [Qbase]
      rw [Measure.volume_eq_prod,Measure.prod_prod]
    rw [hprod,hK1Vol,Real.volume_Ioo]
    rw [← ENNReal.ofReal_mul]
    · simp
    · positivity
  have hQbaseTop : volume Qbase ≠ ⊤ := by rw [hQbaseVol]; exact ENNReal.ofReal_ne_top
  have hK0 : Set (PParabolic.Space n) := K1
  have hstep1 := dr811_step1_claim1 p hn hp2 y s R M θ hR hM hθ hθ1
    U hU u G hu hclosed hnonneg hslice hmem htrace
  rcases hstep1 with ⟨_hopen,hclosure,_hflux,hV0raw,hnonneg0,
    _hslice0,_hmem0,_hidentity,_htrace0⟩
  have hQbaseSubU0 : Qbase ⊆ PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s R T ⁻¹' U := by
    intro z hz
    apply hclosure
    apply subset_closure
    exact ⟨hz.1,⟨hz.2.1.le,hz.2.2.le⟩⟩
  have hμleU0 : μ ≤ volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s R T ⁻¹' U) := by
    dsimp only [μ]
    exact Measure.restrict_mono hQbaseSubU0 le_rfl
  have hμbase : (volume.restrict K1).prod (volume.restrict (Ioo (0:ℝ) θ)) = μ := by
    dsimp only [μ,Qbase]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have hnonnegBase : ∀ᵐ z ∂μ, 0 ≤ V0 z := by
    rw [← hμbase]
    exact hnonneg0
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [K1,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_unit_cube] using hK1toReal
  · have hpow : ((2:ℝ)^n)^d = (2:ℝ)^((n:ℝ)/((n:ℝ)+2)) := by
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      dsimp [d]
      ring
    calc
      C0 = Cstep*(2:ℝ)^((n:ℝ)/((n:ℝ)+2)) := hC0eq
      _ = Cstep*((volume K1).toReal)^d := by rw [hK1toReal,← hpow]
  · change (volume (A 0)).toReal/((volume K1).toReal*θ) ≤ 1
    have hA0sub : A 0 ⊆ Qbase := by
      intro z hz
      refine ⟨?_,hz.1.2⟩
      intro i
      have hi := hz.1.1 i
      norm_num [A] at hi ⊢
      exact hi
    have hA0vol : volume (A 0) ≤ volume Qbase := measure_mono hA0sub
    have hA0toReal : (volume (A 0)).toReal ≤ (2:ℝ)^n*θ := by
      have hto := ENNReal.toReal_mono hQbaseTop hA0vol
      rw [hQbaseVol,ENNReal.toReal_ofReal (mul_nonneg
        (pow_nonneg (by norm_num) _) hθ.le)] at hto
      exact hto
    change (volume (A 0)).toReal/((volume K1).toReal*θ) ≤ 1
    rw [hK1toReal]
    apply (div_le_iff₀ (mul_pos (pow_pos (by norm_num) n) hθ)).2
    simpa only [one_mul] using hA0toReal
  · classical
    have hV0ae : ∀ᵐ z ∂μ, 0 ≤ V0 z := hnonnegBase
    have hV0meas : AEMeasurable V0 μ := by
      exact hV0raw.1.1.aemeasurable.mono_measure hμleU0
    let rseq : ℕ → ℝ := fun k => 1/2+(1/2:ℝ)^(k+1)
    let rnextseq : ℕ → ℝ := fun k => 1/2+(1/2:ℝ)^(k+2)
    let rmidseq : ℕ → ℝ := fun k => rnextseq k+(rseq k-rnextseq k)*3/4
    let kseq : ℕ → ℝ := rseq
    let Qseq : ℕ → Set (PParabolic.Space n × ℝ) := fun k =>
      {z | (∀ i, |z.1 i| < rseq k) ∧ z.2 ∈ Ioo (0:ℝ) θ}
    let Aseq : ℕ → Set (PParabolic.Space n × ℝ) := fun k => Qseq k ∩ {z | V0 z < kseq k}
    let wseq : ℕ → PParabolic.Space n × ℝ → ℝ := fun k z => max (kseq k-V0 z) 0
    let Dseq : ℕ → Set (PParabolic.Space n) := fun k => {x | ∀ i, |x i| < rmidseq k}
    let Fof : ℕ → (PParabolic.Space n → ℝ) → PParabolic.Space n × ℝ → ℝ := fun k η z =>
      wseq k z*η z.1
    let Hof : ℕ → (PParabolic.Space n → ℝ) → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun k η z =>
      η z.1 • (if V0 z < kseq k then -G0 z else 0) +
        wseq k z • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1
    have hηspec (k : ℕ) :
        let rj : ℝ := 1/2+(1/2:ℝ)^(k+1)
        let rnext : ℝ := 1/2+(1/2:ℝ)^(k+2)
        let rmid : ℝ := rnext+(rj-rnext)*3/4
        let Dmid : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rmid}
        ∃ ζ : PParabolic.Space n → ℝ,
          (∀ x, 0 ≤ ηseq k x ∧ ηseq k x ≤ 1) ∧
          ContDiff ℝ (⊤ : ℕ∞) (ηseq k) ∧ HasCompactSupport (ηseq k) ∧
          tsupport (ηseq k) ⊆ Dmid ∧
          (∀ x, (∀ i, |x i| < rnext) → ηseq k x = 1) ∧
          (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq k) x‖+
            ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^k) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Dmid 0 θ
            (fun z => max (rj-V0 z) 0 * ηseq k z.1)
            (fun z => ηseq k z.1 • (if V0 z < rj then -G0 z else 0) +
              max (rj-V0 z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq k) z.1) ∧
          (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
            ∃ f : PParabolic.FunctionSpaces.W10pFunction Dmid p.q,
              (fun x => max (rj-V0 (x,t)) 0 * ηseq k x) =ᵐ[volume.restrict Dmid]
                f.toW1pFunction.toFun ∧
              (fun x => ηseq k x • (if V0 (x,t) < rj then -G0 (x,t) else 0) +
                max (rj-V0 (x,t)) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq k) x) =ᵐ[
                  volume.restrict Dmid]
                (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x))) ∧
          (essSup (fun t => ∫⁻ x in Dmid,
              ENNReal.ofReal ((max (rj-V0 (x,t)) 0 * ηseq k x)^2))
              (volume.restrict (Ioo (0:ℝ) θ)) +
            ∫⁻ z, ENNReal.ofReal
              (‖ηseq k z.1 • (if V0 z < rj then -G0 z else 0) +
                max (rj-V0 z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq k) z.1‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ ≤
            ENNReal.ofReal (4*(Cp+1)) *
              (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(k:ℝ))) *
                volume (Aseq k))) := by
      dsimp only
      rcases hsourceFamily k with ⟨_hζlip,_hζrange,_hζsmooth,_hζcompact,
        _hζsupport,_hζgrad,_hramps,_hτ,_hTime,_hzero,_hpoint,_havg,_hDR1,
        hηdata⟩
      rcases hηdata with ⟨hηrange,hηsmooth,hηcompact,hηsupport,hηplateau,
        hneighborhood,hgradSum,hFenergy,hzeroTrace,hFbound,_hFsliceEq,_hHintegralEq,_hFboundDj⟩
      exact ⟨ζseq k,hηrange,hηsmooth,hηcompact,hηsupport,hηplateau,
        hgradSum,hFenergy,hzeroTrace,hFbound⟩
    let Fseq : ℕ → PParabolic.Space n × ℝ → ℝ := fun k => Fof k (ηseq k)
    let Hseq : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun k => Hof k (ηseq k)
    let Qmidseq : ℕ → Set (PParabolic.Space n × ℝ) := fun k => Dseq k ×ˢ Ioo (0:ℝ) θ
    have hhalfPow (k : ℕ) : (1/2:ℝ)^(k+1) ≤ 1/2 := by
      rw [pow_succ]
      calc
        (1/2:ℝ)^k*(1/2) ≤ 1*(1/2) := by
          exact mul_le_mul_of_nonneg_right
            (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2)
              (by norm_num : (1/2:ℝ) ≤ 1)) (by norm_num)
        _ = 1/2 := by ring
    have hRadGap (k : ℕ) : 0 < rseq k-rnextseq k := by
      have hp : 0 < (1/2:ℝ)^(k+1) := pow_pos (by norm_num) _
      have hpow : (1/2:ℝ)^(k+2) = (1/2:ℝ)^(k+1)*(1/2) := by
        rw [show k+2=(k+1)+1 by omega,pow_succ]
      dsimp [rseq,rnextseq]
      rw [hpow]
      nlinarith
    have hrseqLeOne (k : ℕ) : rseq k ≤ 1 := by
      dsimp [rseq]
      linarith [hhalfPow k]
    have hrnextLeR (k : ℕ) : rnextseq k < rseq k := by
      have h := hRadGap k
      dsimp only [rseq,rnextseq] at h ⊢
      linarith
    have hrmidLeOne (k : ℕ) : rmidseq k ≤ 1 := by
      have hgap := hRadGap k
      have hr := hrseqLeOne k
      dsimp [rmidseq]
      nlinarith
    have hrmidPos (k : ℕ) : 0 < rmidseq k := by
      have hnext : 0 < rnextseq k := by dsimp [rnextseq]; positivity
      have hgap := hRadGap k
      dsimp [rmidseq]
      positivity
    have hrnextEq (k : ℕ) : rseq (k+1) = rnextseq k := by
      dsimp [rseq,rnextseq]
    have hDseqOpen (k : ℕ) : IsOpen (Dseq k) := by
      dsimp only [Dseq]
      rw [← dr811_ball_coordinate_cube (n := n) (hrmidPos k)]
      exact Metric.isOpen_ball
    have hQmidMeas (k : ℕ) : MeasurableSet (Qmidseq k) := by
      dsimp only [Qmidseq]
      exact (hDseqOpen k).measurableSet.prod isOpen_Ioo.measurableSet
    have hμmidProd (k : ℕ) :
        (volume.restrict (Dseq k)).prod (volume.restrict (Ioo (0:ℝ) θ)) =
          volume.restrict (Qmidseq k) := by
      dsimp only [Qmidseq]
      rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    have hQmidSubbase (k : ℕ) : Qmidseq k ⊆ Qbase := by
      intro z hz
      refine ⟨?_,hz.2⟩
      intro i
      exact (hz.1 i).trans_le (hrmidLeOne k)
    have hμmidLe (k : ℕ) : volume.restrict (Qmidseq k) ≤ μ := by
      dsimp only [μ]
      exact Measure.restrict_mono (hQmidSubbase k) le_rfl
    have hV0aeMid (k : ℕ) :
        ∀ᵐ z ∂((volume.restrict (Dseq k)).prod
          (volume.restrict (Ioo (0:ℝ) θ))), 0 ≤ V0 z := by
      have h := hV0ae.filter_mono (ae_mono (hμmidLe k))
      rw [hμmidProd k]
      exact h
    have hQseqMeas (k : ℕ) : MeasurableSet (Qseq k) := by
      have hr : 0 < rseq k := by dsimp [rseq]; positivity
      have hcube : IsOpen {x : PParabolic.Space n | ∀ i, |x i| < rseq k} := by
        rw [← dr811_ball_coordinate_cube (n := n) hr]
        exact Metric.isOpen_ball
      dsimp only [Qseq]
      exact hcube.measurableSet.prod isOpen_Ioo.measurableSet
    have hAmeas (k : ℕ) : NullMeasurableSet (Aseq k) μ := by
      have hpre : NullMeasurableSet {z | V0 z < kseq k} μ :=
        hV0meas.nullMeasurableSet_preimage measurableSet_Iio
      change NullMeasurableSet (Qseq k ∩ {z | V0 z < kseq k}) μ
      exact (hQseqMeas k).nullMeasurableSet.inter hpre
    have hAnest (k : ℕ) : Aseq (k+1) ⊆ Aseq k := by
      intro z hz
      change z ∈ Qseq (k+1) ∧ V0 z < kseq (k+1) at hz
      change z ∈ Qseq k ∧ V0 z < kseq k
      refine ⟨?_,?_
      ⟩
      · change (∀ i, |z.1 i| < rseq k) ∧ z.2 ∈ Ioo (0:ℝ) θ
        refine ⟨?_,hz.1.2⟩
        intro i
        have hzball : ∀ i, |z.1 i| < rseq (k+1) := hz.1.1
        rw [hrnextEq k] at hzball
        exact (hzball i).trans_le (le_of_lt (hrnextLeR k))
      · have hlevels : kseq (k+1) < kseq k := by
          dsimp [kseq,rseq]
          have hgap := hRadGap k
          dsimp [rseq,rnextseq] at hgap
          linarith
        exact lt_of_lt_of_le hz.2 (le_of_lt hlevels)
    have hAsubbase (k : ℕ) : Aseq k ⊆ Qbase := by
      intro z hz
      change z ∈ Qseq k ∧ V0 z < kseq k at hz
      refine ⟨?_,hz.1.2⟩
      intro i
      exact (hz.1.1 i).trans_le (hrseqLeOne k)
    have hmass (k : ℕ) : μ (Aseq k) = volume (Aseq k) := by
      dsimp only [μ]
      rw [Measure.restrict_apply' hQbaseMeas,
        inter_eq_left.mpr (hAsubbase k)]
    have hAkVolBound (k : ℕ) : μ (Aseq k) ≤ ENNReal.ofReal ((2:ℝ)^n) := by
      calc
        μ (Aseq k) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        _ = volume Qbase := by simp [μ]
        _ = ENNReal.ofReal ((2:ℝ)^n*θ) := hQbaseVol
        _ ≤ ENNReal.ofReal ((2:ℝ)^n) := by
          apply ENNReal.ofReal_le_ofReal
          calc
            (2:ℝ)^n*θ ≤ (2:ℝ)^n*1 :=
              mul_le_mul_of_nonneg_left hθ1 (by positivity)
            _ = (2:ℝ)^n := by ring
    have hFmeas (k : ℕ) : AEStronglyMeasurable (Fseq k) μ := by
      rcases hηspec k with ⟨ζ,hηrange,hηsmooth,hηcompact,hηsupport,
        hηplateau,hgradSum,hFenergy,hzeroTrace,hFbound⟩
      have heta : AEMeasurable (fun z : PParabolic.Space n × ℝ => ηseq k z.1) μ :=
        (hηsmooth.continuous.comp continuous_fst).aemeasurable
      have hw : AEMeasurable (fun z : PParabolic.Space n × ℝ => wseq k z) μ :=
        (aemeasurable_const.sub hV0meas).max aemeasurable_const
      dsimp only [Fseq,Fof]
      exact (hw.mul heta).aestronglyMeasurable
    have hlevelGap (k : ℕ) :
        (1-aiter)*Miter/(2:ℝ)^(k+1) = kseq k-kseq (k+1) := by
      have hhalf : (1/2:ℝ)^(k+2) = (1/2:ℝ)^(k+1)/2 := by
        rw [show k+2=(k+1)+1 by omega,pow_succ]
        ring
      have hinvpow (m : ℕ) : (2:ℝ)^m*(1/2:ℝ)^m = 1 := by
        rw [show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num, ← mul_pow]
        simp
      rw [hgapParam]
      dsimp [kseq,rseq]
      rw [show (k+1)+1=k+2 by omega,hhalf]
      field_simp [pow_ne_zero (k+1) (by norm_num : (2:ℝ) ≠ 0)]
      ring_nf
      nlinarith only [hinvpow k]
    have hFgap (k : ℕ) (z : PParabolic.Space n × ℝ)
        (hz : z ∈ Aseq (k+1)) :
        (1-aiter)*Miter/(2:ℝ)^(k+1) ≤ Fseq k z := by
      change z ∈ Qseq (k+1) ∧ V0 z < kseq (k+1) at hz
      have hηone : ηseq k z.1 = 1 := by
        rcases hηspec k with ⟨ζ,hηrange,hηsmooth,hηcompact,hηsupport,
          hηplateau,hgradSum,hFenergy,hzeroTrace,hFbound⟩
        apply hηplateau
        intro i
        exact (hz.1.1 i).trans_eq (hrnextEq k)
      have hwdiff :
          (1-aiter)*Miter/(2:ℝ)^(k+1) ≤ kseq k-V0 z := by
        rw [hlevelGap k]
        linarith
      have hw : (1-aiter)*Miter/(2:ℝ)^(k+1) ≤ wseq k z := by
        dsimp [wseq]
        exact hwdiff.trans (le_max_left _ _)
      simpa [Fseq,Fof,hηone] using hw
    have hFboundOne (k : ℕ) :
        ∀ᵐ z ∂((volume.restrict (Dseq k)).prod
          (volume.restrict (Ioo (0:ℝ) θ))), ‖Fseq k z‖ ≤ 1 := by
      filter_upwards [hV0aeMid k] with z hzV
      rcases hηspec k with ⟨ζ,hηrange,hηsmooth,hηcompact,hηsupport,
        hηplateau,hgradSum,hFenergy,hzeroTrace,hFbound⟩
      have ⟨hη0,hη1⟩ := hηrange z.1
      have hkw : 0 ≤ kseq k := by dsimp [kseq,rseq]; positivity
      have hkle : kseq k ≤ 1 := by dsimp [kseq,rseq]; linarith [hhalfPow k]
      have hw0 : 0 ≤ wseq k z := by dsimp [wseq]; exact le_max_right _ _
      have hwle : wseq k z ≤ kseq k := by
        dsimp [wseq]
        by_cases hv : kseq k-V0 z ≤ 0
        · rw [max_eq_right hv]
          exact hkw
        · rw [max_eq_left (le_of_lt (lt_of_not_ge hv))]
          linarith
      rw [Real.norm_eq_abs]
      calc
        |Fseq k z| = |wseq k z * ηseq k z.1| := by rfl
        _ = wseq k z * ηseq k z.1 := abs_of_nonneg (mul_nonneg hw0 hη0)
        _ ≤ wseq k z := by nlinarith [hη1,hw0]
        _ ≤ 1 := hwle.trans hkle
    have hFmoment (k : ℕ) :
        (∫⁻ z, ‖Fseq k z‖ₑ^sSob ∂μ) ≤
          ENNReal.ofReal Cs *
            (ENNReal.ofReal (Msum*(2:ℝ)^(p.val*(k:ℝ))) * μ (Aseq k))^
              (1+p.val/(n:ℝ)) := by
      rcases hηspec k with ⟨ζ,hηrange,hηsmooth,hηcompact,hηsupport,
        hηplateau,hgradSum,hFenergy,hzeroTrace,hFbound⟩
      let Ek : ℝ≥0∞ := ENNReal.ofReal (Miter*(2:ℝ)^(p.val*(k:ℝ))) *
        μ (Aseq k)
      have hcoeff0 : 4*(Cp+1)*(64*(n:ℝ))^p.val ≤ Miter := by
        dsimp [Miter,H0]
        linarith
      have hcoeff :
          4*(Cp+1)*((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(k:ℝ))) ≤
            Miter*(2:ℝ)^(p.val*(k:ℝ)) := by
        calc
          _ = (4*(Cp+1)*(64*(n:ℝ))^p.val)*(2:ℝ)^(p.val*(k:ℝ)) := by ring
          _ ≤ Miter*(2:ℝ)^(p.val*(k:ℝ)) :=
            mul_le_mul_of_nonneg_right hcoeff0 (Real.rpow_nonneg (by norm_num) _)
      have hboundEN :
          ENNReal.ofReal (4*(Cp+1)) *
            (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(k:ℝ))) *
              volume (Aseq k)) ≤ Ek := by
        calc
          _ = (ENNReal.ofReal (4*(Cp+1)) *
                ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(k:ℝ)))) *
                volume (Aseq k) := by ac_rfl
          _ = ENNReal.ofReal
                (4*(Cp+1)*((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(k:ℝ)))) *
                volume (Aseq k) := by
              rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4*(Cp+1))]
          _ ≤ ENNReal.ofReal (Miter*(2:ℝ)^(p.val*(k:ℝ))) *
                volume (Aseq k) := by
              exact mul_le_mul_of_nonneg_right
                (ENNReal.ofReal_le_ofReal hcoeff) bot_le
          _ = Ek := by simp [Ek,← hmass k]
      have hE :
          essSup (fun t => ∫⁻ x in Dseq k,
              ENNReal.ofReal (Fseq k (x,t)^2))
              (volume.restrict (Ioo (0:ℝ) θ)) +
            ∫⁻ z, ENNReal.ofReal (‖Hseq k z‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Dseq k) 0 θ ≤ Ek := by
        calc
          _ ≤ ENNReal.ofReal (4*(Cp+1)) *
              (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(k:ℝ))) *
                volume (Aseq k)) := hFbound
          _ ≤ Ek := hboundEN
      have hEtop : Ek ≠ ⊤ := by
        dsimp [Ek]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hAkVolBound k))
      have hMomMid := dr811_DR2_moment_bound p hn Cs hCs hSob
        (rmidseq k) θ (hrmidPos k) hθ (Fseq k) (Hseq k)
        hFenergy hzeroTrace (hFboundOne k) Ek hE hEtop
      have hMsumLe : Miter ≤ Msum := by
        dsimp [Msum]
        have h1 : 1 ≤ Miter := by dsimp [Miter]; linarith
        have hprod : 0 ≤ (Miter-1)*Miter :=
          mul_nonneg (sub_nonneg.mpr h1) hMiter.le
        have hsq : Miter ≤ Miter^2 := by nlinarith only [hprod]
        have hpown : 0 ≤ Miter^p.val := Real.rpow_nonneg hMiter.le _
        exact le_trans hsq (le_add_of_nonneg_left hpown)
      have hscale :
          ENNReal.ofReal (Miter*(2:ℝ)^(p.val*(k:ℝ))) ≤
            ENNReal.ofReal (Msum*(2:ℝ)^(p.val*(k:ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right hMsumLe
          (Real.rpow_nonneg (by norm_num) _)
      have htarget : Ek ≤
          ENNReal.ofReal (Msum*(2:ℝ)^(p.val*(k:ℝ))) * μ (Aseq k) := by
        dsimp [Ek]
        exact mul_le_mul_of_nonneg_right hscale bot_le
      have hrpow : 0 ≤ 1+p.val/(n:ℝ) := by
        have hqnonneg : 0 ≤ p.val/(n:ℝ) := div_nonneg p.pos.le hn0.le
        linarith
      have hMomScale := ENNReal.rpow_le_rpow htarget hrpow
      have hMom : ENNReal.ofReal Cs * Ek^(1+p.val/(n:ℝ)) ≤
          ENNReal.ofReal Cs *
            (ENNReal.ofReal (Msum*(2:ℝ)^(p.val*(k:ℝ))) * μ (Aseq k))^
              (1+p.val/(n:ℝ)) :=
        mul_le_mul_of_nonneg_left hMomScale bot_le
      have hMiddled := hMomMid.trans hMom
      have hμint :
          (∫⁻ z, ‖Fseq k z‖ₑ^sSob ∂μ) =
            ∫⁻ z, ‖Fseq k z‖ₑ^sSob ∂(volume.restrict (Qmidseq k)) := by
        have hsupportZero : ∀ᵐ z ∂(μ.restrict (Qmidseq k)ᶜ), Fseq k z = 0 := by
          apply (ae_restrict_iff' (hQmidMeas k).compl).2
          filter_upwards [ae_restrict_mem hQbaseMeas] with z hzbase hzmid
          have hxout : z.1 ∉ Dseq k := by
            intro hx
            exact hzmid ⟨hx,hzbase.2⟩
          have hηzero : ηseq k z.1 = 0 := by
            by_contra hne
            have hts : z.1 ∈ tsupport (ηseq k) :=
              subset_closure (by simpa [Function.mem_support] using hne)
            exact hxout ((hηsupport hts))
          simp [Fseq,Fof,hηzero]
        have hzeroInt :
            (∫⁻ z, ‖Fseq k z‖ₑ^sSob ∂(μ.restrict (Qmidseq k)ᶜ)) = 0 := by
          apply lintegral_eq_zero_of_ae_eq_zero
          filter_upwards [hsupportZero] with z hz
          have hsp : 0 < sSob := by linarith
          simp [hz,hsp]
        have hsplit :
            (∫⁻ z, ‖Fseq k z‖ₑ^sSob ∂μ) =
              (∫⁻ z, ‖Fseq k z‖ₑ^sSob ∂(μ.restrict (Qmidseq k))) +
                (∫⁻ z, ‖Fseq k z‖ₑ^sSob ∂(μ.restrict (Qmidseq k)ᶜ)) := by
          rw [← lintegral_add_compl (f := fun z => ‖Fseq k z‖ₑ^sSob)
            (hQmidMeas k)]
        rw [hsplit,hzeroInt,add_zero]
        have hrestrict : μ.restrict (Qmidseq k) = volume.restrict (Qmidseq k) := by
          dsimp [μ]
          exact Measure.restrict_restrict_of_subset (hQmidSubbase k)
        exact congrArg (fun ν : Measure (PParabolic.Space n × ℝ) =>
          ∫⁻ z, ‖Fseq k z‖ₑ^sSob ∂ν) hrestrict
      rw [hμint]
      rw [← hμmidProd k]
      simpa only [sSob] using hMiddled
    have haiterlt : aiter < 1 := by
      dsimp [aiter]
      exact sub_lt_self _ (div_pos (by norm_num) hMiter)
    have hlevelIter := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.level_iteration_recurrence
      (μ := μ) n (by omega : 0 < n) p aiter Miter Cs haiterlt hMiter hCs
    obtain ⟨Cgen,Bgen,hCgenPos,hBgenGt,hCgenEq,hBgenEq,_hqgen,hrec⟩ := hlevelIter
    have hvolIter (j : ℕ) : μ (Aseq j) ≤
        ENNReal.ofReal ((2:ℝ)^n*(1:ℝ)^((n:ℝ)+p.val)) := by
      simpa only [Real.one_rpow,mul_one] using hAkVolBound j
    have hmomentIter (j : ℕ) :
        (∫⁻ z, ‖Fseq j z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂μ) ≤
          ENNReal.ofReal Cs *
            (ENNReal.ofReal ((Miter^p.val+Miter^2)*(2:ℝ)^(p.val*(j:ℝ))*
              (1:ℝ)^(-p.val))*μ (Aseq j))^(1+p.val/(n:ℝ)) := by
      simpa [sSob,Msum,Real.one_rpow] using hFmoment j
    have hsourceRec := hrec (r := (1:ℝ)) (by norm_num) Aseq Fseq
      hAmeas hAnest hvolIter hFmeas hFgap hmomentIter
    have hCsExp : 1/(p.val*((n:ℝ)+2)/(n:ℝ)) = 1/sSob := by
      dsimp [sSob]
    have hCgenC0 : Cgen = C0 := by
      rw [hCgenEq,hgapParam,hβid,hCsExp]
      dsimp [C0,Cstep]
      field_simp
      ring
    have hBgenB : Bgen = B := by
      change Bgen = (2:ℝ)^(1+p.val*β)
      rw [hBgenEq,hβid]
    have hAseqEq (j : ℕ) : A j = Aseq j := by rfl
    have hYeq (j : ℕ) :
        Y j = (μ (Aseq j)).toReal/((2:ℝ)^n*θ) := by
      dsimp only [Y]
      rw [hAseqEq j,hK1toReal,← hmass j]
    have hbar (j : ℕ) :
        (μ (Aseq j)).toReal/((2:ℝ)^n) = θ*Y j := by
      rw [hYeq j]
      field_simp [ne_of_gt hθ,ne_of_gt (pow_pos (by norm_num : (0:ℝ)<2) n)]
    have hYnonneg (j : ℕ) : 0 ≤ Y j := by
      rw [hYeq j]
      exact div_nonneg ENNReal.toReal_nonneg
        (mul_pos (pow_pos (by norm_num : (0:ℝ)<2) n) hθ).le
    have hKpow : ((2:ℝ)^n)^d = (2:ℝ)^((n:ℝ)/((n:ℝ)+2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      dsimp [d]
      ring
    have hC0volume : C0 = Cstep*((2:ℝ)^n)^d := by
      rw [hC0eq,hKpow]
    have hbarRec (j : ℕ) :
        (μ (Aseq (j+1))).toReal/((2:ℝ)^n) ≤
          C0*B^j*((μ (Aseq j)).toReal/((2:ℝ)^n))^(1+d) := by
      rcases hsourceRec j with ⟨_hholder,_hexponents,_hpower,_hnormalization,hrecY⟩
      rw [hCgenC0,hBgenB] at hrecY
      simpa [Real.one_rpow,d,div_eq_mul_inv] using hrecY
    refine ⟨hsourceFamily,?_⟩
    change (∀ j : ℕ,
        Y (j+1) ≤ C0*θ^d*B^j*(Y j)^(1+d)) ∧
      (∀ j : ℕ,
        (volume (A (j+1))).toReal ≤
          Cstep*(2:ℝ)^(j*(1+p.val*β))*((volume (A j)).toReal)^(1+d)) ∧
      dr811_step3_cutoff_estimates p Cenergy Cs θ sSob V0 A ηseq
    refine ⟨?_,?_,?_⟩
    · intro j
      have hbarRec := hbarRec j
      calc
        Y (j+1) = (μ (Aseq (j+1))).toReal/((2:ℝ)^n*θ) := hYeq (j+1)
        _ = ((μ (Aseq (j+1))).toReal/((2:ℝ)^n))/θ := by
          field_simp [ne_of_gt hθ,ne_of_gt (pow_pos (by norm_num : (0:ℝ)<2) n)]
        _ ≤ (C0*B^j*((μ (Aseq j)).toReal/((2:ℝ)^n))^(1+d))/θ :=
          div_le_div_of_nonneg_right hbarRec hθ.le
        _ = C0*θ^d*B^j*(Y j)^(1+d) := by
          rw [hbar j,Real.mul_rpow hθ.le (hYnonneg j),Real.rpow_add hθ,
            Real.rpow_one]
          field_simp [ne_of_gt hθ]
    · intro j
      have hvolRec : ∀ k : ℕ,
          (volume (Aseq (k+1))).toReal/((2:ℝ)^n) ≤
            C0*B^k*((volume (Aseq k)).toReal/((2:ℝ)^n))^(1+d) := by
        intro k
        rw [← hmass (k+1),← hmass k]
        exact hbarRec k
      have hUnnormalized := dr811_step3_unnormalized_recurrence
        p β d B Cstep C0 Aseq hC0volume (by rfl) (by rfl) hvolRec
      simpa only [hAseqEq] using hUnnormalized j
    · intro j
      let Dmid : Set (PParabolic.Space n) :=
        {x | ∀ i, |x i| < (1/2+(1/2:ℝ)^(j+2))+
          ((1/2+(1/2:ℝ)^(j+1))-(1/2+(1/2:ℝ)^(j+2)))*3/4}
      let Fj : PParabolic.Space n × ℝ → ℝ := fun z => Fseq j z
      let Cenergy : ℝ :=
        (4*(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2+1)*(64*(n:ℝ))^p.val+1)^p.val+
          (4*(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2+1)*(64*(n:ℝ))^p.val+1)^2
      let Ej : ℝ≥0∞ := ENNReal.ofReal
        (Cenergy*(2:ℝ)^(p.val*(j:ℝ))) * volume (A j)
      have hgapValue :
          (1/2+(1/2:ℝ)^(j+1))-(1/2+(1/2:ℝ)^(j+2)) =
            (1/2:ℝ)^(j+2) := by
        have htwice : (1/2:ℝ)^(j+1) = 2*(1/2:ℝ)^(j+2) := by
          have hpow1 : (1/2:ℝ)^(j+1) = (1/2:ℝ)^j*(1/2:ℝ) := by
            rw [pow_succ]
          have hpow2 : (1/2:ℝ)^(j+2) =
              (1/2:ℝ)^(j+1)*(1/2:ℝ) := by
            rw [show j+2=(j+1)+1 by omega,pow_succ]
          rw [hpow1,hpow2]
          ring
        rw [htwice]
        ring
      have hgapPow : kseq j-kseq (j+1) = (1/2:ℝ)^(j+2) := by
        dsimp [kseq,rseq]
        rw [show j+2=(j+1)+1 by omega,pow_succ]
        ring
      have hgap : ∀ z, z ∈ A (j+1) →
          PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_cutoff_product V0 ηseq j z ≥
            (1/2+(1/2:ℝ)^(j+1))-(1/2+(1/2:ℝ)^(j+2)) := by
        intro z hz
        have hz' : z ∈ Aseq (j+1) := by
          rw [← hAseqEq (j+1)]
          exact hz
        have h := hFgap j z hz'
        have hlev : (1-aiter)*Miter/(2:ℝ)^(j+1) = (1/2:ℝ)^(j+2) :=
          (hlevelGap j).trans hgapPow
        have hsource : (1/2:ℝ)^(j+2) ≤ Fseq j z := by
          rw [← hlev]
          exact h
        change (1/2+(1/2:ℝ)^(j+1))-(1/2+(1/2:ℝ)^(j+2)) ≤ Fseq j z
        rw [hgapValue]
        exact hsource
      have hmoment := hFmoment j
      have hAeq : Aseq j = A j := by rfl
      have hEj : Ej =
          ENNReal.ofReal (Msum*(2:ℝ)^(p.val*(j:ℝ))) * μ (Aseq j) := by
        dsimp only [Ej]
        rw [← hAeq,← hmass j]
      have hμcube : (volume.restrict K1).prod
          (volume.restrict (Ioo (0:ℝ) θ)) =
            volume.restrict (K1 ×ˢ Ioo (0:ℝ) θ) := by
        rw [Measure.prod_restrict,← Measure.volume_eq_prod]
      have hmomentCube :
          (∫⁻ z, ‖Fseq j z‖ₑ^sSob
            ∂volume.restrict (K1 ×ˢ Ioo (0:ℝ) θ)) ≤
            ENNReal.ofReal Cs *
              (ENNReal.ofReal (Msum*(2:ℝ)^(p.val*(j:ℝ))) * μ (Aseq j))^
                (1+p.val/(n:ℝ)) := by
        rw [← hμcube,hμbase]
        exact hmoment
      have hmoment' :
          (∫⁻ z in ({x | ∀ i, |x i| < (1:ℝ)} ×ˢ Ioo (0:ℝ) θ),
            ‖Fj z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂volume) ≤
            ENNReal.ofReal Cs * Ej^(1+p.val/(n:ℝ)) := by
        change (∫⁻ z, ‖Fseq j z‖ₑ^sSob
          ∂volume.restrict (K1 ×ˢ Ioo (0:ℝ) θ)) ≤
            ENNReal.ofReal Cs * Ej^(1+p.val/(n:ℝ))
        rw [hEj]
        exact hmomentCube
      constructor
      · exact hgap
      constructor
      · exact hgapValue
      · exact hmoment'

private theorem dr811_step3_claim4_internal {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (hp2 : p.val < 2) :
    ∃ Cstep C0 Cmoment : ℝ, 0 < Cstep ∧ 0 < C0 ∧ 0 < Cmoment ∧
      let β : ℝ := ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))
      let d : ℝ := 1/((n:ℝ)+2)
      let sSob : ℝ := p.val*((n:ℝ)+2)/(n:ℝ)
      let B : ℝ := (2:ℝ)^(1+p.val*β)
      let N : ℝ := 1/d
      1 < B ∧
      ∃ ν0 : ℝ, 0 < ν0 ∧ ν0 < 1 ∧
      C0*ν0^d*B^(1/d) ≤ 1 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ ν0 →
      ∀ (y : PParabolic.Space n) (s R M : ℝ), 0 < R → 0 < M →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
        Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U →
      (∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
        (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s)) →
      MemLp (fun x => u (x,s)) 1
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}) →
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h,
          eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
        (𝓝[>] 0) (𝓝 0) →
      dr811_step3_claim3_estimates p β d sSob B Cstep C0 Cmoment
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_energy_constant (n := n) p hp2) θ y s R M u
        (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G)
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2) ∧
      1 ≤ (C0*θ^d)^(-N)*B^(-(N^2)) ∧
      Tendsto (fun j => PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ j) atTop (𝓝 0) ∧
      ∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i| < (1/2:ℝ)}).prod
        (volume.restrict (Ioo (0:ℝ) θ))),
        1/2 ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R
          (M^(2-p.val)*R^p.val) M u z := by
  obtain ⟨Cstep,C0,Cmoment,hCstep,hC0,hCmoment,hB,_hβid,_hdid,hAll⟩ :=
    dr811_step3_claim3 p hn hp2
  let β : ℝ := ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))
  let d : ℝ := 1/((n:ℝ)+2)
  let B : ℝ := (2:ℝ)^(1+p.val*β)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : 0 < (n:ℝ)+2 := by linarith
  have hd : 0 < d := by dsimp [d]; positivity
  have hB' : 1 < B := hB
  let L : ℝ := C0*B^(1/d)
  let δ : ℝ := L^(-1/d)
  let ν0 : ℝ := min (1/2:ℝ) δ
  have hL : 0 < L := by dsimp [L]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hνpos : 0 < ν0 := by dsimp [ν0]; exact lt_min (by norm_num) hδ
  have hνlt : ν0 < 1 := by
    dsimp [ν0]
    exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hνleδ : ν0 ≤ δ := by dsimp [ν0]; exact min_le_right _ _
  have hδpow : δ^d = L⁻¹ := by
    dsimp [δ]
    rw [← Real.rpow_mul hL.le]
    have hexp : (-1/d)*d = -1 := by field_simp [hd.ne']
    rw [hexp,Real.rpow_neg hL.le]
    simp [Real.rpow_one]
  have hνpow : ν0^d ≤ δ^d := Real.rpow_le_rpow hνpos.le hνleδ hd.le
  have hsmallν : C0*ν0^d*B^(1/d) ≤ 1 := by
    calc
      C0*ν0^d*B^(1/d) = L*ν0^d := by dsimp [L]; ring
      _ ≤ L*δ^d := mul_le_mul_of_nonneg_left hνpow hL.le
      _ = 1 := by rw [hδpow]; dsimp [L]; field_simp [hL.ne']
  refine ⟨Cstep,C0,Cmoment,hCstep,hC0,hCmoment,?_⟩
  dsimp only
  refine ⟨hB,ν0,hνpos,hνlt,hsmallν,?_⟩
  intro θ hθ hθν y s R M hR hM U hU u G hu hclosed hnonneg hslice hmem htrace
  let T : ℝ := M^(2-p.val)*R^p.val
  have hθ1 : θ ≤ 1 := le_trans hθν hνlt.le
  have hdata := hAll y s R M θ hR hM hθ hθ1 U hU u G hu
    hclosed hnonneg hslice hmem htrace
  let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u
  let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    ({z | (∀ i, |z.1 i| < 1/2+(1/2:ℝ)^(j+1)) ∧ z.2 ∈ Ioo 0 θ} ∩
      {z | V0 z < 1/2+(1/2:ℝ)^(j+1)})
  let Y : ℕ → ℝ := fun j =>
    (volume (A j)).toReal/((volume K1).toReal*θ)
  have hclaim3 := hdata
  rcases hdata with ⟨hKvol,_hC0eq,hY0,hrec⟩
  rcases hrec with ⟨_ζseq,_Lζseq,_ηseq,_hsource,hrec,
    _hUnnormalized,_hCutoffEstimates⟩
  have hYnonneg (j : ℕ) : 0 ≤ Y j := by
    dsimp [Y]
    exact div_nonneg ENNReal.toReal_nonneg
      (mul_nonneg ENNReal.toReal_nonneg hθ.le)
  let N : ℝ := 1/d
  let Cuse : ℝ := C0*θ^d
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hN : N = 1/d := rfl
  have hCuse : 0 < Cuse := by dsimp [Cuse]; positivity
  have hparamθ : C0*θ^d*B^(1/d) ≤ 1 := by
    have hpθ : θ^d ≤ ν0^d := Real.rpow_le_rpow hθ.le hθν hd.le
    calc
      C0*θ^d*B^(1/d) ≤ C0*ν0^d*B^(1/d) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpθ hC0.le)
          (Real.rpow_nonneg (by linarith) _)
      _ ≤ 1 := hsmallν
  have hBpos : 0 < B := zero_lt_one.trans hB'
  have hXpos : 0 < Cuse*B^N := by
    exact mul_pos hCuse (Real.rpow_pos_of_pos hBpos _)
  have hXle : Cuse*B^N ≤ 1 := by
    simpa only [Cuse,N] using hparamθ
  have hthresholdEq : Cuse^(-N)*B^(-(N^2)) = (Cuse*B^N)^(-N) := by
    have hBN : (B^N)^(-N) = B^(-(N^2)) := by
      rw [← Real.rpow_mul hBpos.le]
      congr 1
      ring
    rw [hBN.symm]
    exact (Real.mul_rpow hCuse.le (Real.rpow_nonneg hBpos.le _)).symm
  have hXpowLe : (Cuse*B^N)^N ≤ 1 := by
    calc
      (Cuse*B^N)^N ≤ (1:ℝ)^N :=
        Real.rpow_le_rpow hXpos.le hXle hNpos.le
      _ = 1 := Real.one_rpow _
  have hXpowPos : 0 < (Cuse*B^N)^N := Real.rpow_pos_of_pos hXpos _
  have hthreshold : 1 ≤ Cuse^(-N)*B^(-(N^2)) := by
    rw [hthresholdEq,Real.rpow_neg hXpos.le]
    exact (one_le_inv₀ hXpowPos).2 hXpowLe
  have hsmall : Y 0 ≤ Cuse^(-N)*B^(-(N^2)) := hY0.trans hthreshold
  have hrecUse (j : ℕ) : Y (j+1) ≤ Cuse*B^j*(Y j)^(1+1/N) := by
    have hr := hrec j
    have hNexp : 1/N = d := by dsimp [N]; field_simp [hd.ne']
    change Y (j+1) ≤ C0*θ^d*B^j*(Y j)^(1+d) at hr
    simpa [Cuse,hNexp] using hr
  have hiteration := PParabolic.Regularity.Internal.nonlinear_iteration_threshold
    N Cuse B hNpos hCuse hB' Y hYnonneg hrecUse hsmall
  have hYlim : Tendsto Y atTop (𝓝 0) := hiteration.2
  let Khalf : Set (PParabolic.Space n) := {x | ∀ i, |x i| < (1/2:ℝ)}
  let Qhalf : Set (PParabolic.Space n × ℝ) := Khalf ×ˢ Ioo (0:ℝ) θ
  let bad : Set (PParabolic.Space n × ℝ) := Qhalf ∩ {z | V0 z < 1/2}
  have hden : 0 < (2:ℝ)^n*θ := mul_pos (pow_pos (by norm_num) n) hθ
  have hYeq (j : ℕ) : Y j = (volume (A j)).toReal/((2:ℝ)^n*θ) := by
    dsimp [Y]
    have hk : (volume K1).toReal = (2:ℝ)^n := by
      simpa only [K1,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_unit_cube] using hKvol
    rw [hk]
  have hvolEq (j : ℕ) : (volume (A j)).toReal = Y j*((2:ℝ)^n*θ) := by
    rw [hYeq j]
    field_simp [ne_of_gt hden]
  have hvolLim : Tendsto (fun j => (volume (A j)).toReal) atTop (𝓝 0) := by
    have hh := hYlim.mul_const ((2:ℝ)^n*θ)
    simpa only [hvolEq,zero_mul] using hh
  have hQhalfSubbase : Qhalf ⊆ K1 ×ˢ Ioo (0:ℝ) θ := by
    intro z hz
    refine ⟨?_,hz.2⟩
    intro i
    exact (hz.1 i).trans (by norm_num)
  have hbadSubbase : bad ⊆ K1 ×ˢ Ioo (0:ℝ) θ := by
    exact fun z hz => hQhalfSubbase hz.1
  have hKhalfMeas : MeasurableSet Khalf := by
    dsimp only [Khalf]
    rw [← dr811_ball_coordinate_cube (n := n) (by norm_num : (0:ℝ)<1/2)]
    exact Metric.isOpen_ball.measurableSet
  have hQhalfMeas : MeasurableSet Qhalf := by
    dsimp only [Qhalf]
    exact hKhalfMeas.prod isOpen_Ioo.measurableSet
  have hbadSubA (j : ℕ) : bad ⊆ A j := by
    intro z hz
    refine ⟨?_,?_
    ⟩
    · change (∀ i, |z.1 i| < 1/2+(1/2:ℝ)^(j+1)) ∧
        z.2 ∈ Ioo (0:ℝ) θ
      refine ⟨?_,hz.1.2⟩
      intro i
      exact lt_trans (hz.1.1 i) (lt_add_of_pos_right _ (pow_pos (by norm_num) _))
    · change V0 z < 1/2+(1/2:ℝ)^(j+1)
      exact lt_trans hz.2 (lt_add_of_pos_right _ (pow_pos (by norm_num) _))
  have hbadZero : volume bad = 0 := by
    have hQvolume : volume (K1 ×ˢ Ioo (0:ℝ) θ) =
        ENNReal.ofReal ((2:ℝ)^n*θ) := by
      have hprod : volume (K1 ×ˢ Ioo (0:ℝ) θ) =
          volume K1*volume (Ioo (0:ℝ) θ) := by
        rw [Measure.volume_eq_prod,Measure.prod_prod]
      rw [hprod,dr811_unit_cube_volume,Real.volume_Ioo]
      rw [← ENNReal.ofReal_mul]
      · simp
      · positivity
    have hQtop : volume (K1 ×ˢ Ioo (0:ℝ) θ) ≠ ⊤ := by
      rw [hQvolume]
      exact ENNReal.ofReal_ne_top
    have hbadTop : volume bad ≠ ⊤ :=
      ne_top_of_le_ne_top hQtop (measure_mono hbadSubbase)
    by_contra hnotzero
    have hbadPos : 0 < volume bad := bot_lt_iff_ne_bot.mpr hnotzero
    have hbadRealPos : 0 < (volume bad).toReal :=
      ENNReal.toReal_pos hbadPos.ne' hbadTop
    have hbadLe (j : ℕ) : volume bad ≤ volume (A j) := measure_mono (hbadSubA j)
    have hAjSubQ (j : ℕ) : A j ⊆ K1 ×ˢ Ioo (0:ℝ) θ := by
      intro z hz
      refine ⟨?_,hz.1.2⟩
      intro i
      exact (hz.1.1 i).trans_le (by
        have hp : (1/2:ℝ)^(j+1) ≤ 1/2 := by
          rw [pow_succ]
          calc
            (1/2:ℝ)^j*(1/2) ≤ 1*(1/2) := by
              exact mul_le_mul_of_nonneg_right
                (pow_le_one₀ (by norm_num : (0:ℝ)≤1/2)
                  (by norm_num : (1/2:ℝ)≤1)) (by norm_num)
            _ = 1/2 := by ring
        linarith)
    have hAjTop (j : ℕ) : volume (A j) ≠ ⊤ :=
      ne_top_of_le_ne_top hQtop (measure_mono (hAjSubQ j))
    have hto (j : ℕ) : (volume bad).toReal ≤ (volume (A j)).toReal :=
      ENNReal.toReal_mono (hAjTop j) (hbadLe j)
    have hev := hvolLim.eventually (Iio_mem_nhds hbadRealPos)
    obtain ⟨j,hj⟩ := hev.exists
    exact (not_lt_of_ge (hto j)) hj
  have hbadAE : ∀ᵐ z ∂volume, z ∉ bad := by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_mem_eq] using hbadZero
  have hμhalf : (volume.restrict Khalf).prod (volume.restrict (Ioo (0:ℝ) θ)) =
      volume.restrict Qhalf := by
    dsimp only [Qhalf]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  rw [hμhalf]
  refine ⟨hclaim3,?_⟩
  refine ⟨?_,?_⟩
  · simpa only [Cuse] using hthreshold
  · refine ⟨hYlim,?_⟩
    apply (ae_restrict_iff' hQhalfMeas).2
    filter_upwards [hbadAE] with z hz
    intro hzQ
    by_contra hnot
    apply hz
    exact ⟨hzQ,lt_of_not_ge hnot⟩


private theorem dr811_step3_claim4 {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (hp2 : p.val < 2) :
    ∃ Cstep C0 Cmoment : ℝ, 0 < Cstep ∧ 0 < C0 ∧ 0 < Cmoment ∧
      let β : ℝ := ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))
      let d : ℝ := 1/((n:ℝ)+2)
      let sSob : ℝ := p.val*((n:ℝ)+2)/(n:ℝ)
      let B : ℝ := (2:ℝ)^(1+p.val*β)
      let N : ℝ := 1/d
      1 < B ∧
      ∃ ν0 : ℝ, 0 < ν0 ∧ ν0 < 1 ∧
      C0*ν0^d*B^(1/d) ≤ 1 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ ν0 →
      ∀ (y : PParabolic.Space n) (s R M : ℝ), 0 < R → 0 < M →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
        Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U →
      (∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
        (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s)) →
      MemLp (fun x => u (x,s)) 1
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}) →
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h,
          eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
        (𝓝[>] 0) (𝓝 0) →
      (fun {n : ℕ} (p : PParabolic.Exponent)
    (β d sSob B Cstep C0 Cmoment Cenergy θ : ℝ)
    (y : PParabolic.Space n) (s R M : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (Cp : ℝ) =>
  (volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_unit_cube n)).toReal = (2:ℝ)^n ∧
  C0 = Cstep*((volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_unit_cube n)).toReal)^d ∧
  PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass
    (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ 0 ≤ 1 ∧
  ∃ ζseq : ℕ → PParabolic.Space n → ℝ, ∃ Lζseq : ℕ → NNReal,
    ∃ ηseq : ℕ → PParabolic.Space n → ℝ,
    (fun {n : ℕ} (p : PParabolic.Exponent)
    (Cp θ : ℝ) (V0 : PParabolic.Space n × ℝ → ℝ)
    (G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ζseq : ℕ → PParabolic.Space n → ℝ) (Lζseq : ℕ → NNReal)
    (ηseq : ℕ → PParabolic.Space n → ℝ) =>
  ∀ j : ℕ,
    let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
    let kj : ℝ := 1/2+(1/2:ℝ)^(j+1)
    let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
    let Qj : Set (PParabolic.Space n × ℝ) :=
      {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo (0:ℝ) θ}
    let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V0 z < kj}
    let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V0 z) 0
    LipschitzWith (Lζseq j) (ζseq j) ∧
    (∀ x, 0 ≤ ζseq j x ∧ ζseq j x ≤ 1) ∧
    ContDiff ℝ (⊤ : ℕ∞) (ζseq j) ∧ HasCompactSupport (ζseq j) ∧
    tsupport (ζseq j) ⊆ Dj ∧
    (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (ζseq j) x‖ ≤
      (64*(n:ℝ))*(2:ℝ)^j) ∧
    (∀ ε : ℝ, 0 < ε →
      let χε : ℝ → ℝ := fun t => max 0 (min (t/ε) 1)
      let φ : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j) χε
      LipschitzWith (Lζseq j+Real.toNNReal ε⁻¹) φ ∧
      (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      (∀ t ∈ Icc (0:ℝ) θ,
        tsupport (fun x : PParabolic.Space n => φ (x,t)) ⊆ closure Dj) ∧
      (∀ x, φ (x,0)=0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
        PParabolic.FunctionSpaces.HasWeakGradientOn Dj (fun x => wj (x,t))
          (fun x i => if V0 (x,t)<kj then -G0 (x,t) i else 0)) ∧
      (essSup (fun t => ∫⁻ x in Dj,
          ENNReal.ofReal (φ (x,t)^2*wj (x,t)^2))
          (volume.restrict (Ioo (0:ℝ) θ)) +
        ∫⁻ z, ENNReal.ofReal
          (φ z^2 * ‖if V0 z < kj then -G0 z else 0‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
        ENNReal.ofReal Cp *
          ∫⁻ z, ENNReal.ofReal
            (wj z^p.val*φ z^(2-p.val)*
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val +
             wj z^2*φ z^(2-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z|)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) ∧
      (∫⁻ z, ENNReal.ofReal
          (wj z^p.val*φ z^(2-p.val)*
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
        ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
          volume Aj)) ∧
    Tendsto (fun ε : ℝ => ENNReal.ofReal ε⁻¹ *
      ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
        ENNReal.ofReal (wj (x,t)^2*(ζseq j x)^2))
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε →
      ∫⁻ z, ENNReal.ofReal
        (wj z^2 * PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j)
          (fun t => max 0 (min (t/ε) 1)) z *
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j)
              (fun t => max 0 (min (t/ε) 1))) z|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
      ENNReal.ofReal ε⁻¹ *
        ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
          ENNReal.ofReal (wj (x,t)^2*(ζseq j x)^2)) ∧
    (∀ᵐ x ∂volume.restrict Dj, wj (x,0) = 0) ∧
    (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
      ∀ᵐ x ∂volume.restrict Dj,
        wj (x,t)^2*(ζseq j x)^2 ≤ |V0 (x,t)-V0 (x,0)|) ∧
    (∀ ε : ℝ, 0 < ε → ε < θ →
      ENNReal.ofReal ε⁻¹ *
        ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
          ENNReal.ofReal (wj (x,t)^2*(ζseq j x)^2) ≤
      ENNReal.ofReal ε⁻¹ *
        ∫⁻ t in Ioo (0:ℝ) ε,
          eLpNorm (fun x => V0 (x,t)-V0 (x,0)) 1
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < (1:ℝ)})) ∧
    (essSup (fun t => ∫⁻ x in Dj,
        ENNReal.ofReal ((ζseq j x)^2*wj (x,t)^2))
        (volume.restrict (Ioo (0:ℝ) θ)) +
      ∫⁻ z, ENNReal.ofReal
        ((ζseq j z.1)^2 * ‖if V0 z < kj then -G0 z else 0‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
      ENNReal.ofReal Cp *
        (ENNReal.ofReal
          ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) * volume Aj)) ∧
    (fun {n : ℕ} (p : PParabolic.Exponent)
    (Cp θ : ℝ) (V0 : PParabolic.Space n × ℝ → ℝ) (G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ζ η : PParabolic.Space n → ℝ) (j : ℕ) =>
  let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
  let rnext : ℝ := 1/2+(1/2:ℝ)^(j+2)
  let rmid : ℝ := rnext+(rj-rnext)*3/4
  let Dmid : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rmid}
  let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
  let Qj : Set (PParabolic.Space n × ℝ) :=
    {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo (0:ℝ) θ}
  let Fj : PParabolic.Space n × ℝ → ℝ := fun z => max (rj-V0 z) 0 * η z.1
  let Hj : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    η z.1 • (if V0 z < rj then -G0 z else 0) +
      max (rj-V0 z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1
  (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
  ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
  tsupport η ⊆ Dmid ∧
  (∀ x, (∀ i, |x i| < rnext) → η x = 1) ∧
  (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport η ⊆ N ∧
    ∀ x ∈ N, ζ x = 1) ∧
  (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖+
    ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
  PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Dmid 0 θ
    (fun z => max (rj-V0 z) 0 * η z.1)
    (fun z => η z.1 • (if V0 z < rj then -G0 z else 0) +
      max (rj-V0 z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) ∧
  (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
    ∃ f : PParabolic.FunctionSpaces.W10pFunction Dmid p.q,
      (fun x => max (rj-V0 (x,t)) 0 * η x) =ᵐ[volume.restrict Dmid]
        f.toW1pFunction.toFun ∧
      (fun x => η x • (if V0 (x,t) < rj then -G0 (x,t) else 0) +
        max (rj-V0 (x,t)) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient η x) =ᵐ[volume.restrict Dmid]
        (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x))) ∧
  (essSup (fun t => ∫⁻ x in Dmid,
      ENNReal.ofReal ((max (rj-V0 (x,t)) 0 * η x)^2))
      (volume.restrict (Ioo (0:ℝ) θ)) +
    ∫⁻ z, ENNReal.ofReal
      (‖η z.1 • (if V0 z < rj then -G0 z else 0) +
        max (rj-V0 z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖^p.val)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ ≤
    ENNReal.ofReal (4*(Cp+1)) *
      (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
        volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set V0 θ j))) ∧
  (∀ t : ℝ, (∫⁻ x in Dmid, ENNReal.ofReal (Fj (x,t)^2)) =
    ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2)) ∧
  ((∫⁻ z, ENNReal.ofReal (‖Hj z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) =
    ∫⁻ z in Qj, ENNReal.ofReal (‖Hj z‖^p.val) ∂volume) ∧
  (essSup (fun t => ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2))
      (volume.restrict (Ioo (0:ℝ) θ)) +
    ∫⁻ z in Qj, ENNReal.ofReal (‖Hj z‖^p.val) ∂volume ≤
    ENNReal.ofReal (4*(Cp+1)) *
      (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
        volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set V0 θ j)))
) p Cp θ V0 G0 (ζseq j) (ηseq j) j
) p Cp θ
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) G0 ζseq Lζseq ηseq ∧
    (fun {n : ℕ} (p : PParabolic.Exponent)
    (β d sSob B Cstep C0 Cmoment Cenergy θ : ℝ)
    (V0 : PParabolic.Space n × ℝ → ℝ) (A : ℕ → Set (PParabolic.Space n × ℝ))
    (ηseq : ℕ → PParabolic.Space n → ℝ) =>
  (∀ j : ℕ,
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass V0 θ (j+1) ≤
      C0*θ^d*B^j*(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass V0 θ j)^(1+d)) ∧
  (∀ j : ℕ,
    (volume (A (j+1))).toReal ≤
      Cstep*(2:ℝ)^(j*(1+p.val*β))*((volume (A j)).toReal)^(1+d)) ∧
  (fun {n : ℕ} (p : PParabolic.Exponent)
    (Cenergy Cmoment θ sSob : ℝ) (V0 : PParabolic.Space n × ℝ → ℝ)
    (A : ℕ → Set (PParabolic.Space n × ℝ)) (ηseq : ℕ → PParabolic.Space n → ℝ) =>
  ∀ j : ℕ,
    (∀ z, z ∈ A (j+1) → PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_cutoff_product V0 ηseq j z ≥
      (1/2+(1/2:ℝ)^(j+1))-(1/2+(1/2:ℝ)^(j+2))) ∧
    (1/2+(1/2:ℝ)^(j+1))-(1/2+(1/2:ℝ)^(j+2)) = (1/2:ℝ)^(j+2) ∧
    (∫⁻ z, ‖PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_cutoff_product V0 ηseq j z‖ₑ^sSob
      ∂volume.restrict ({x | ∀ i, |x i| < (1:ℝ)} ×ˢ Ioo (0:ℝ) θ)) ≤
      ENNReal.ofReal Cmoment *
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_level_energy p Cenergy A j)^(1+p.val/(n:ℝ))
) p Cenergy Cmoment θ sSob V0 A ηseq
) p β d sSob B Cstep C0 Cmoment
      Cenergy θ (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u)
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ) ηseq
) p β d sSob B Cstep C0 Cmoment
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_energy_constant (n := n) p hp2) θ y s R M u
        (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G)
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2) ∧
      1 ≤ (C0*θ^d)^(-N)*B^(-(N^2)) ∧
      Tendsto (fun j => PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ j) atTop (𝓝 0) ∧
      ∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i| < (1/2:ℝ)}).prod
        (volume.restrict (Ioo (0:ℝ) θ))),
        1/2 ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R
          (M^(2-p.val)*R^p.val) M u z := by
  exact dr811_step3_claim4_internal p hn hp2

/-- The fixed-family estimates and normalized receiver conclusion. -/
private abbrev dr811_step3_receiver {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (hp2 : p.val < 2) := dr811_step3_claim4 (n := n) p hn hp2


/-- The fixed cutoff family with its ramp, time, moment, gap, recurrence, and
receiver estimates. -/
private theorem dr811_step3_prior {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (hp2 : p.val < 2) :    ∃ Cstep C0 Cmoment : ℝ, 0 < Cstep ∧ 0 < C0 ∧ 0 < Cmoment ∧
      let β : ℝ := ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))
      let d : ℝ := 1/((n:ℝ)+2)
      let sSob : ℝ := p.val*((n:ℝ)+2)/(n:ℝ)
      let B : ℝ := (2:ℝ)^(1+p.val*β)
      let N : ℝ := 1/d
      1 < B ∧ (1+p.val/(n:ℝ))/sSob = β ∧
      1-1/sSob+β = 1+d ∧
      4*(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2+1)*(64*(n:ℝ))^p.val ≤
        PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_energy_constant (n := n) p hp2 ∧
      ∃ (ζseq ηseq : ℕ → PParabolic.Space n → ℝ) (Lζseq Lηseq : ℕ → NNReal),
      (∀ j : ℕ,
      let rj : ℝ := 1/2 + (1/2:ℝ)^(j+1);
      let η := ηseq j;
      let ζ := ζseq j;
      let rnext : ℝ := 1/2 + (1/2:ℝ)^(j+2);
      let rmid : ℝ := rnext + (rj-rnext)*3/4;
      let Lη := Lηseq j;
      let Lζ := Lζseq j;
        LipschitzWith Lη η ∧ LipschitzWith Lζ ζ ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ {x | ∀ i, |x i| < rmid} ∧
        (∀ x, (∀ i, |x i| < rnext) → η x = 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
        tsupport ζ ⊆ {x | ∀ i, |x i| < rj} ∧
        (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport η ⊆ N ∧
          ∀ x ∈ N, ζ x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ + ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤
          (64*(n:ℝ))*(2:ℝ)^j)) ∧
      (∀ (j : ℕ) (ε t : ℝ), 0 < ε →
        HasCompactSupport (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j)
          (fun τ => max 0 (min (τ/ε) 1)) (x,t)) ∧
        tsupport (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j)
          (fun τ => max 0 (min (τ/ε) 1)) (x,t)) ⊆
          {x | ∀ i, |x i| < 1/2+(1/2:ℝ)^(j+1)}) ∧
      (∀ (θ : ℝ), 0 < θ → θ ≤ 1 →
      ∀ (y : PParabolic.Space n) (s R M : ℝ), 0 < R → 0 < M →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
        Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U →
      (∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
        (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s)) →
      MemLp (fun x => u (x,s)) 1
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}) →
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h,
          eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
        (𝓝[>] 0) (𝓝 0) →
      ((volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_unit_cube n)).toReal = (2:ℝ)^n ∧
      C0 = Cstep*((volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_unit_cube n)).toReal)^d ∧
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ 0 ≤ 1 ∧
        (∀ j : ℕ,
          let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
          let kj : ℝ := 1/2+(1/2:ℝ)^(j+1)
          let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
          let Qj : Set (PParabolic.Space n × ℝ) :=
            {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo (0:ℝ) θ}
          let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < kj}
          let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z) 0
          LipschitzWith (Lζseq j) (ζseq j) ∧
          (∀ x, 0 ≤ ζseq j x ∧ ζseq j x ≤ 1) ∧
          ContDiff ℝ (⊤ : ℕ∞) (ζseq j) ∧ HasCompactSupport (ζseq j) ∧
          tsupport (ζseq j) ⊆ Dj ∧
          (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (ζseq j) x‖ ≤
            (64*(n:ℝ))*(2:ℝ)^j) ∧
          (∀ ε : ℝ, 0 < ε →
            let χε : ℝ → ℝ := fun t => max 0 (min (t/ε) 1)
            let φ : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j) χε
            LipschitzWith (Lζseq j+Real.toNNReal ε⁻¹) φ ∧
            (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
            (∀ t ∈ Icc (0:ℝ) θ,
              tsupport (fun x : PParabolic.Space n => φ (x,t)) ⊆ closure Dj) ∧
            (∀ x, φ (x,0)=0) ∧
            (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
              PParabolic.FunctionSpaces.HasWeakGradientOn Dj (fun x => wj (x,t))
                (fun x i => if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)<kj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) (x,t) i else 0)) ∧
            (essSup (fun t => ∫⁻ x in Dj,
                ENNReal.ofReal (φ (x,t)^2*wj (x,t)^2))
                (volume.restrict (Ioo (0:ℝ) θ)) +
              ∫⁻ z, ENNReal.ofReal
                (φ z^2 * ‖if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < kj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) z else 0‖^p.val)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
              ENNReal.ofReal (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2) *
                ∫⁻ z, ENNReal.ofReal
                  (wj z^p.val*φ z^(2-p.val)*
                    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val +
                   wj z^2*φ z^(2-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z|)
                  ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) ∧
            (∫⁻ z, ENNReal.ofReal
                (wj z^p.val*φ z^(2-p.val)*
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
              ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
                volume Aj)) ∧
          Tendsto (fun ε : ℝ => ENNReal.ofReal ε⁻¹ *
            ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
              ENNReal.ofReal (wj (x,t)^2*(ζseq j x)^2))
            (𝓝[>] 0) (𝓝 0) ∧
          (∀ ε : ℝ, 0 < ε →
            ∫⁻ z, ENNReal.ofReal
              (wj z^2 * PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j)
                (fun t => max 0 (min (t/ε) 1)) z *
                |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j)
                  (fun t => max 0 (min (t/ε) 1))) z|)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal ε⁻¹ *
              ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
                ENNReal.ofReal (wj (x,t)^2*(ζseq j x)^2)) ∧
          (∀ᵐ x ∂volume.restrict Dj, wj (x,0)=0) ∧
          (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
            ∀ᵐ x ∂volume.restrict Dj,
              wj (x,t)^2*(ζseq j x)^2 ≤ |(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,0)|) ∧
          (∀ ε : ℝ, 0 < ε → ε < θ →
            ENNReal.ofReal ε⁻¹ *
              ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
                ENNReal.ofReal (wj (x,t)^2*(ζseq j x)^2) ≤
            ENNReal.ofReal ε⁻¹ *
              ∫⁻ t in Ioo (0:ℝ) ε,
                eLpNorm (fun x => (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,0)) 1
                  (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < (1:ℝ)})) ∧
          (essSup (fun t => ∫⁻ x in Dj,
              ENNReal.ofReal ((ζseq j x)^2*wj (x,t)^2))
              (volume.restrict (Ioo (0:ℝ) θ)) +
            ∫⁻ z, ENNReal.ofReal
              ((ζseq j z.1)^2 * ‖if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < kj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) z else 0‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2) *
              (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
                volume Aj)) ∧
          (let rnext : ℝ := 1/2+(1/2:ℝ)^(j+2)
           let rmid : ℝ := rnext+(rj-rnext)*3/4
           let Dmid : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rmid}
           (∀ x, 0 ≤ ηseq j x ∧ ηseq j x ≤ 1) ∧
           ContDiff ℝ (⊤ : ℕ∞) (ηseq j) ∧ HasCompactSupport (ηseq j) ∧
           tsupport (ηseq j) ⊆ Dmid ∧
           (∀ x, (∀ i, |x i| < rnext) → ηseq j x = 1) ∧
           (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport (ηseq j) ⊆ N ∧
             ∀ x ∈ N, ζseq j x = 1) ∧
           (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) x‖+
             ‖PParabolic.FunctionSpaces.smoothSpatialGradient (ζseq j) x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
           PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Dmid 0 θ
             (fun z => max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z) 0 * ηseq j z.1)
             (fun z => ηseq j z.1 •
                 (if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < rj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) z else 0) +
               max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) z.1) ∧
           (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
             ∃ f : PParabolic.FunctionSpaces.W10pFunction Dmid p.q,
               (fun x => max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)) 0 * ηseq j x) =ᵐ[
                 volume.restrict Dmid] f.toW1pFunction.toFun ∧
               (fun x => ηseq j x •
                   (if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t) < rj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) (x,t) else 0) +
                 max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) x) =ᵐ[
                 volume.restrict Dmid]
                 (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x))) ∧
           (essSup (fun t => ∫⁻ x in Dmid,
               ENNReal.ofReal ((max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)) 0 * ηseq j x)^2))
               (volume.restrict (Ioo (0:ℝ) θ)) +
             ∫⁻ z, ENNReal.ofReal
               (‖ηseq j z.1 •
                   (if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < rj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) z else 0) +
                 max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) z.1‖^p.val)
               ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ ≤
             ENNReal.ofReal (4*((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2)+1)) *
               (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
                 volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ j))) ∧
           (∀ t : ℝ, (∫⁻ x in Dmid, ENNReal.ofReal ((max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)) 0 * ηseq j x)^2)) =
             ∫⁻ x in Dj, ENNReal.ofReal ((max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)) 0 * ηseq j x)^2)) ∧
           ((∫⁻ z, ENNReal.ofReal (‖(ηseq j z.1 • (if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < rj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) z else 0) +
                  max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) z.1)‖^p.val)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) =
             ∫⁻ z in Qj, ENNReal.ofReal (‖(ηseq j z.1 • (if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < rj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) z else 0) +
                  max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) z.1)‖^p.val)
                ∂volume) ∧
           (essSup (fun t => ∫⁻ x in Dj, ENNReal.ofReal ((max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)) 0 * ηseq j x)^2))
               (volume.restrict (Ioo (0:ℝ) θ)) +
             ∫⁻ z in Qj, ENNReal.ofReal (‖(ηseq j z.1 • (if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < rj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) z else 0) +
                  max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) z.1)‖^p.val)
               ∂volume ≤
             ENNReal.ofReal (4*((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2)+1)) *
               (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
                 volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ j))))) ∧
        (∀ j : ℕ,
          PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ (j+1) ≤
            C0*θ^d*B^j*(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ j)^(1+d)) ∧
        (∀ j : ℕ,
          (volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ (j+1))).toReal ≤
            Cstep*(2:ℝ)^(j*(1+p.val*β))*((volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ j)).toReal)^(1+d)) ∧
        (∀ j : ℕ,
          (∀ z, z ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ (j+1) →
            PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_cutoff_product (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) ηseq j z ≥
              (1/2+(1/2:ℝ)^(j+1))-(1/2+(1/2:ℝ)^(j+2))) ∧
          (1/2+(1/2:ℝ)^(j+1))-(1/2+(1/2:ℝ)^(j+2)) = (1/2:ℝ)^(j+2) ∧
          (∫⁻ z, ‖PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_cutoff_product (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) ηseq j z‖ₑ^sSob
            ∂volume.restrict ({x | ∀ i, |x i| < (1:ℝ)} ×ˢ Ioo (0:ℝ) θ)) ≤
            ENNReal.ofReal Cmoment *
              (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_level_energy p (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_energy_constant (n := n) p hp2) (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ) j)^(1+p.val/(n:ℝ))))) ∧
      (∀ (θ : ℝ), 0 < θ → θ ≤ 1 →
      ∀ (y : PParabolic.Space n) (s R M : ℝ), 0 < R → 0 < M →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
        Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U →
      (∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
        (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s)) →
      MemLp (fun x => u (x,s)) 1
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}) →
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h,
          eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
        (𝓝[>] 0) (𝓝 0) →
      let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u
      let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
        PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G
      ∀ j : ℕ,
        let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
        let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
        let Qj : Set (PParabolic.Space n × ℝ) := {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo (0:ℝ) θ}
        let Fj : PParabolic.Space n × ℝ → ℝ := fun z => max (rj-V0 z) 0 * ηseq j z.1
        let Hj : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
          ηseq j z.1 • (if V0 z < rj then -G0 z else 0) +
            max (rj-V0 z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) z.1
        essSup (fun t => ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2))
          (volume.restrict (Ioo (0:ℝ) θ)) +
          ∫⁻ z in Qj, ENNReal.ofReal (‖Hj z‖^p.val) ∂volume ≤
        PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_level_energy p (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_energy_constant (n := n) p hp2)
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set V0 θ) j) ∧
      ∃ ν0 : ℝ, 0 < ν0 ∧ ν0 < 1 ∧
      C0*ν0^d*B^(1/d) ≤ 1 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ ν0 →
      ∀ (y : PParabolic.Space n) (s R M : ℝ), 0 < R → 0 < M →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
        Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U →
      (∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
        (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s)) →
      MemLp (fun x => u (x,s)) 1
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}) →
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h,
          eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
        (𝓝[>] 0) (𝓝 0) →
      1 ≤ (C0*θ^d)^(-N)*B^(-(N^2)) ∧
      Tendsto (fun j => PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ j) atTop (𝓝 0) ∧
      ∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i| < (1/2:ℝ)}).prod
        (volume.restrict (Ioo (0:ℝ) θ))),
        1/2 ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R
          (M^(2-p.val)*R^p.val) M u z  := by
  obtain ⟨Cstep,C0,Cmoment,hCstep,hC0,hCmoment,hB,hβid,hdid,hAll⟩ :=
    dr811_step3_claim3_fixed p hn hp2
  let β : ℝ := ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))
  let d : ℝ := 1/((n:ℝ)+2)
  let sSob : ℝ := p.val*((n:ℝ)+2)/(n:ℝ)
  let B : ℝ := (2:ℝ)^(1+p.val*β)
  classical
  let hc := dr811_spatial_cutoffs_independent_of_time (n := n) p
  let ηseq : ℕ → PParabolic.Space n → ℝ := fun j => Classical.choose (hc j)
  let hη (j : ℕ) := Classical.choose_spec (hc j)
  let ζseq : ℕ → PParabolic.Space n → ℝ := fun j => Classical.choose (hη j)
  let hζ (j : ℕ) := Classical.choose_spec (hη j)
  let Lηseq : ℕ → NNReal := fun j => Classical.choose (hζ j)
  let hLη (j : ℕ) := Classical.choose_spec (hζ j)
  let Lζseq : ℕ → NNReal := fun j => Classical.choose (hLη j)
  have hgeom : ∀ j : ℕ,
      let rj : ℝ := 1/2 + (1/2:ℝ)^(j+1);
      let η := ηseq j;
      let ζ := ζseq j;
      let rnext : ℝ := 1/2 + (1/2:ℝ)^(j+2);
      let rmid : ℝ := rnext + (rj-rnext)*3/4;
      let Lη := Lηseq j;
      let Lζ := Lζseq j;
        LipschitzWith Lη η ∧ LipschitzWith Lζ ζ ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ {x | ∀ i, |x i| < rmid} ∧
        (∀ x, (∀ i, |x i| < rnext) → η x = 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
        tsupport ζ ⊆ {x | ∀ i, |x i| < rj} ∧
        (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport η ⊆ N ∧
          ∀ x ∈ N, ζ x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ + ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤
          (64*(n:ℝ))*(2:ℝ)^j) := by
    intro j
    exact Classical.choose_spec (hLη j)
  have hProductSupport : ∀ (j : ℕ) (ε t : ℝ), 0 < ε →
        HasCompactSupport (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j)
          (fun τ => max 0 (min (τ/ε) 1)) (x,t)) ∧
        tsupport (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j)
          (fun τ => max 0 (min (τ/ε) 1)) (x,t)) ⊆
          {x | ∀ i, |x i| < 1/2+(1/2:ℝ)^(j+1)} := by
    intro j ε t _hε
    have hg := hgeom j
    dsimp only at hg
    rcases hg with ⟨_,_,_,_,_,_,_,_,_,hcompact,hsupport,_⟩
    have hprod : (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j)
        (fun τ => max 0 (min (τ/ε) 1)) (x,t)) =
        (ζseq j) * (fun _ => max 0 (min (t/ε) 1)) := by
      funext x
      rfl
    rw [hprod]
    exact ⟨hcompact.mul_right,tsupport_mul_subset_left.trans hsupport⟩
  have hAllTheta :
      ∀ (θ : ℝ), 0 < θ → θ ≤ 1 →
      ∀ (y : PParabolic.Space n) (s R M : ℝ), 0 < R → 0 < M →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
        Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U →
      (∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
        (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s)) →
      MemLp (fun x => u (x,s)) 1
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}) →
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h,
          eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
        (𝓝[>] 0) (𝓝 0) →
      ((volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_unit_cube n)).toReal = (2:ℝ)^n ∧
      C0 = Cstep*((volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_unit_cube n)).toReal)^d ∧
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ 0 ≤ 1 ∧
        (∀ j : ℕ,
          let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
          let kj : ℝ := 1/2+(1/2:ℝ)^(j+1)
          let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
          let Qj : Set (PParabolic.Space n × ℝ) :=
            {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo (0:ℝ) θ}
          let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < kj}
          let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z) 0
          LipschitzWith (Lζseq j) (ζseq j) ∧
          (∀ x, 0 ≤ ζseq j x ∧ ζseq j x ≤ 1) ∧
          ContDiff ℝ (⊤ : ℕ∞) (ζseq j) ∧ HasCompactSupport (ζseq j) ∧
          tsupport (ζseq j) ⊆ Dj ∧
          (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (ζseq j) x‖ ≤
            (64*(n:ℝ))*(2:ℝ)^j) ∧
          (∀ ε : ℝ, 0 < ε →
            let χε : ℝ → ℝ := fun t => max 0 (min (t/ε) 1)
            let φ : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j) χε
            LipschitzWith (Lζseq j+Real.toNNReal ε⁻¹) φ ∧
            (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
            (∀ t ∈ Icc (0:ℝ) θ,
              tsupport (fun x : PParabolic.Space n => φ (x,t)) ⊆ closure Dj) ∧
            (∀ x, φ (x,0)=0) ∧
            (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
              PParabolic.FunctionSpaces.HasWeakGradientOn Dj (fun x => wj (x,t))
                (fun x i => if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)<kj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) (x,t) i else 0)) ∧
            (essSup (fun t => ∫⁻ x in Dj,
                ENNReal.ofReal (φ (x,t)^2*wj (x,t)^2))
                (volume.restrict (Ioo (0:ℝ) θ)) +
              ∫⁻ z, ENNReal.ofReal
                (φ z^2 * ‖if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < kj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) z else 0‖^p.val)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
              ENNReal.ofReal (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2) *
                ∫⁻ z, ENNReal.ofReal
                  (wj z^p.val*φ z^(2-p.val)*
                    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val +
                   wj z^2*φ z^(2-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z|)
                  ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) ∧
            (∫⁻ z, ENNReal.ofReal
                (wj z^p.val*φ z^(2-p.val)*
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
              ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
                volume Aj)) ∧
          Tendsto (fun ε : ℝ => ENNReal.ofReal ε⁻¹ *
            ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
              ENNReal.ofReal (wj (x,t)^2*(ζseq j x)^2))
            (𝓝[>] 0) (𝓝 0) ∧
          (∀ ε : ℝ, 0 < ε →
            ∫⁻ z, ENNReal.ofReal
              (wj z^2 * PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j)
                (fun t => max 0 (min (t/ε) 1)) z *
                |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j)
                  (fun t => max 0 (min (t/ε) 1))) z|)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal ε⁻¹ *
              ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
                ENNReal.ofReal (wj (x,t)^2*(ζseq j x)^2)) ∧
          (∀ᵐ x ∂volume.restrict Dj, wj (x,0)=0) ∧
          (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
            ∀ᵐ x ∂volume.restrict Dj,
              wj (x,t)^2*(ζseq j x)^2 ≤ |(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,0)|) ∧
          (∀ ε : ℝ, 0 < ε → ε < θ →
            ENNReal.ofReal ε⁻¹ *
              ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
                ENNReal.ofReal (wj (x,t)^2*(ζseq j x)^2) ≤
            ENNReal.ofReal ε⁻¹ *
              ∫⁻ t in Ioo (0:ℝ) ε,
                eLpNorm (fun x => (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,0)) 1
                  (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < (1:ℝ)})) ∧
          (essSup (fun t => ∫⁻ x in Dj,
              ENNReal.ofReal ((ζseq j x)^2*wj (x,t)^2))
              (volume.restrict (Ioo (0:ℝ) θ)) +
            ∫⁻ z, ENNReal.ofReal
              ((ζseq j z.1)^2 * ‖if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < kj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) z else 0‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2) *
              (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
                volume Aj)) ∧
          (let rnext : ℝ := 1/2+(1/2:ℝ)^(j+2)
           let rmid : ℝ := rnext+(rj-rnext)*3/4
           let Dmid : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rmid}
           (∀ x, 0 ≤ ηseq j x ∧ ηseq j x ≤ 1) ∧
           ContDiff ℝ (⊤ : ℕ∞) (ηseq j) ∧ HasCompactSupport (ηseq j) ∧
           tsupport (ηseq j) ⊆ Dmid ∧
           (∀ x, (∀ i, |x i| < rnext) → ηseq j x = 1) ∧
           (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport (ηseq j) ⊆ N ∧
             ∀ x ∈ N, ζseq j x = 1) ∧
           (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) x‖+
             ‖PParabolic.FunctionSpaces.smoothSpatialGradient (ζseq j) x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
           PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Dmid 0 θ
             (fun z => max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z) 0 * ηseq j z.1)
             (fun z => ηseq j z.1 •
                 (if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < rj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) z else 0) +
               max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) z.1) ∧
           (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
             ∃ f : PParabolic.FunctionSpaces.W10pFunction Dmid p.q,
               (fun x => max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)) 0 * ηseq j x) =ᵐ[
                 volume.restrict Dmid] f.toW1pFunction.toFun ∧
               (fun x => ηseq j x •
                   (if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t) < rj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) (x,t) else 0) +
                 max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) x) =ᵐ[
                 volume.restrict Dmid]
                 (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x))) ∧
           (essSup (fun t => ∫⁻ x in Dmid,
               ENNReal.ofReal ((max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)) 0 * ηseq j x)^2))
               (volume.restrict (Ioo (0:ℝ) θ)) +
             ∫⁻ z, ENNReal.ofReal
               (‖ηseq j z.1 •
                   (if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < rj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) z else 0) +
                 max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) z.1‖^p.val)
               ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ ≤
             ENNReal.ofReal (4*((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2)+1)) *
               (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
                 volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ j))) ∧
           (∀ t : ℝ, (∫⁻ x in Dmid, ENNReal.ofReal ((max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)) 0 * ηseq j x)^2)) =
             ∫⁻ x in Dj, ENNReal.ofReal ((max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)) 0 * ηseq j x)^2)) ∧
           ((∫⁻ z, ENNReal.ofReal (‖(ηseq j z.1 • (if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < rj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) z else 0) +
                  max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) z.1)‖^p.val)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) =
             ∫⁻ z in Qj, ENNReal.ofReal (‖(ηseq j z.1 • (if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < rj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) z else 0) +
                  max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) z.1)‖^p.val)
                ∂volume) ∧
           (essSup (fun t => ∫⁻ x in Dj, ENNReal.ofReal ((max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)) 0 * ηseq j x)^2))
               (volume.restrict (Ioo (0:ℝ) θ)) +
             ∫⁻ z in Qj, ENNReal.ofReal (‖(ηseq j z.1 • (if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < rj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) z else 0) +
                  max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) z.1)‖^p.val)
               ∂volume ≤
             ENNReal.ofReal (4*((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2)+1)) *
               (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
                 volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ j))))) ∧
        (∀ j : ℕ,
          PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ (j+1) ≤
            C0*θ^d*B^j*(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ j)^(1+d)) ∧
        (∀ j : ℕ,
          (volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ (j+1))).toReal ≤
            Cstep*(2:ℝ)^(j*(1+p.val*β))*((volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ j)).toReal)^(1+d)) ∧
        (∀ j : ℕ,
          (∀ z, z ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ (j+1) →
            PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_cutoff_product (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) ηseq j z ≥
              (1/2+(1/2:ℝ)^(j+1))-(1/2+(1/2:ℝ)^(j+2))) ∧
          (1/2+(1/2:ℝ)^(j+1))-(1/2+(1/2:ℝ)^(j+2)) = (1/2:ℝ)^(j+2) ∧
          (∫⁻ z, ‖PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_cutoff_product (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) ηseq j z‖ₑ^sSob
            ∂volume.restrict ({x | ∀ i, |x i| < (1:ℝ)} ×ˢ Ioo (0:ℝ) θ)) ≤
            ENNReal.ofReal Cmoment *
              (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_level_energy p (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_energy_constant (n := n) p hp2) (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ) j)^(1+p.val/(n:ℝ)))) := by
    intro θ hθ hθ1 y s R M hR hM U hU u G hu hclosed hnonneg hslice hmem htrace
    have hsource := dr811_step3_fixed_source_cutoff_family p hn hp2 y s R M θ
      hR hM hθ hθ1 U hU u G hu hclosed hnonneg hslice hmem htrace
      ηseq ζseq Lηseq Lζseq hgeom
    have hdata := hAll y s R M θ hR hM hθ hθ1 U hU u G hu hclosed
      hnonneg hslice hmem htrace ζseq Lζseq ηseq hsource
    simpa only [dr811_step3_fixed_claim3_estimates,
      dr811_step3_source_cutoff_family, dr811_step3_source_eta_data,
      dr811_step3_level_iteration_estimates, dr811_step3_cutoff_estimates]
      using hdata
  have hEndpoint :
      ∀ (θ : ℝ), 0 < θ → θ ≤ 1 →
      ∀ (y : PParabolic.Space n) (s R M : ℝ), 0 < R → 0 < M →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
        Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U →
      (∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
        (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s)) →
      MemLp (fun x => u (x,s)) 1
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}) →
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h,
          eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
        (𝓝[>] 0) (𝓝 0) →
      let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u
      let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
        PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G
      ∀ j : ℕ,
        let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
        let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
        let Qj : Set (PParabolic.Space n × ℝ) := {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo (0:ℝ) θ}
        let Fj : PParabolic.Space n × ℝ → ℝ := fun z => max (rj-V0 z) 0 * ηseq j z.1
        let Hj : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
          ηseq j z.1 • (if V0 z < rj then -G0 z else 0) +
            max (rj-V0 z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) z.1
        essSup (fun t => ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2))
          (volume.restrict (Ioo (0:ℝ) θ)) +
          ∫⁻ z in Qj, ENNReal.ofReal (‖Hj z‖^p.val) ∂volume ≤
        PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_level_energy p (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_energy_constant (n := n) p hp2)
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set V0 θ) j := by
    intro θ hθ hθ1 y s R M hR hM U hU u G hu hclosed hnonneg hslice hmem htrace
    have hsource := dr811_step3_fixed_source_cutoff_family p hn hp2 y s R M θ
      hR hM hθ hθ1 U hU u G hu hclosed hnonneg hslice hmem htrace
      ηseq ζseq Lηseq Lζseq hgeom
    exact dr811_same_energy_endpoint p hp2 θ
        (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R (M^(2-p.val)*R^p.val) M u)
        (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G)
        ζseq ηseq Lζseq hsource
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : 0 < (n:ℝ)+2 := by linarith
  have hd : 0 < d := by dsimp [d]; positivity
  have hB' : 1 < B := hB
  let L : ℝ := C0*B^(1/d)
  let δ : ℝ := L^(-1/d)
  let ν0 : ℝ := min (1/2:ℝ) δ
  have hL : 0 < L := by dsimp [L]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hνpos : 0 < ν0 := by dsimp [ν0]; exact lt_min (by norm_num) hδ
  have hνlt : ν0 < 1 := by
    dsimp [ν0]
    exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hνleδ : ν0 ≤ δ := by dsimp [ν0]; exact min_le_right _ _
  have hδpow : δ^d = L⁻¹ := by
    dsimp [δ]
    rw [← Real.rpow_mul hL.le]
    have hexp : (-1/d)*d = -1 := by field_simp [hd.ne']
    rw [hexp,Real.rpow_neg hL.le]
    simp [Real.rpow_one]
  have hνpow : ν0^d ≤ δ^d := Real.rpow_le_rpow hνpos.le hνleδ hd.le
  have hsmallν : C0*ν0^d*B^(1/d) ≤ 1 := by
    calc
      C0*ν0^d*B^(1/d) = L*ν0^d := by dsimp [L]; ring
      _ ≤ L*δ^d := mul_le_mul_of_nonneg_left hνpow hL.le
      _ = 1 := by rw [hδpow]; dsimp [L]; field_simp [hL.ne']
  refine ⟨Cstep,C0,Cmoment,hCstep,hC0,hCmoment,?_⟩
  dsimp only
  refine ⟨hB,hβid,hdid,dr811_endpoint_coefficient_le_energy p hp2,ζseq,ηseq,Lζseq,Lηseq,hgeom,hProductSupport,hAllTheta,hEndpoint,ν0,hνpos,hνlt,hsmallν,?_⟩
  intro θ hθ hθν y s R M hR hM U hU u G hu hclosed hnonneg hslice hmem htrace
  let T : ℝ := M^(2-p.val)*R^p.val
  have hθ1 : θ ≤ 1 := le_trans hθν hνlt.le
  have hsource := dr811_step3_fixed_source_cutoff_family p hn hp2 y s R M θ
    hR hM hθ hθ1 U hU u G hu hclosed hnonneg hslice hmem htrace
    ηseq ζseq Lηseq Lζseq hgeom
  have hdata := hAll y s R M θ hR hM hθ hθ1 U hU u G hu
    hclosed hnonneg hslice hmem htrace ζseq Lζseq ηseq hsource
  let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R T M u
  let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    ({z | (∀ i, |z.1 i| < 1/2+(1/2:ℝ)^(j+1)) ∧ z.2 ∈ Ioo 0 θ} ∩
      {z | V0 z < 1/2+(1/2:ℝ)^(j+1)})
  let Y : ℕ → ℝ := fun j =>
    (volume (A j)).toReal/((volume K1).toReal*θ)
  unfold dr811_step3_fixed_claim3_estimates at hdata
  rcases hdata with ⟨hKvol,_hC0eq,hY0,hrec⟩
  rcases hrec with ⟨_hsource,hrec,
    _hUnnormalized,_hCutoffEstimates⟩
  have hYnonneg (j : ℕ) : 0 ≤ Y j := by
    dsimp [Y]
    exact div_nonneg ENNReal.toReal_nonneg
      (mul_nonneg ENNReal.toReal_nonneg hθ.le)
  let N : ℝ := 1/d
  let Cuse : ℝ := C0*θ^d
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hN : N = 1/d := rfl
  have hCuse : 0 < Cuse := by dsimp [Cuse]; positivity
  have hparamθ : C0*θ^d*B^(1/d) ≤ 1 := by
    have hpθ : θ^d ≤ ν0^d := Real.rpow_le_rpow hθ.le hθν hd.le
    calc
      C0*θ^d*B^(1/d) ≤ C0*ν0^d*B^(1/d) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpθ hC0.le)
          (Real.rpow_nonneg (by linarith) _)
      _ ≤ 1 := hsmallν
  have hBpos : 0 < B := zero_lt_one.trans hB'
  have hXpos : 0 < Cuse*B^N := by
    exact mul_pos hCuse (Real.rpow_pos_of_pos hBpos _)
  have hXle : Cuse*B^N ≤ 1 := by
    simpa only [Cuse,N] using hparamθ
  have hthresholdEq : Cuse^(-N)*B^(-(N^2)) = (Cuse*B^N)^(-N) := by
    have hBN : (B^N)^(-N) = B^(-(N^2)) := by
      rw [← Real.rpow_mul hBpos.le]
      congr 1
      ring
    rw [hBN.symm]
    exact (Real.mul_rpow hCuse.le (Real.rpow_nonneg hBpos.le _)).symm
  have hXpowLe : (Cuse*B^N)^N ≤ 1 := by
    calc
      (Cuse*B^N)^N ≤ (1:ℝ)^N :=
        Real.rpow_le_rpow hXpos.le hXle hNpos.le
      _ = 1 := Real.one_rpow _
  have hXpowPos : 0 < (Cuse*B^N)^N := Real.rpow_pos_of_pos hXpos _
  have hthreshold : 1 ≤ Cuse^(-N)*B^(-(N^2)) := by
    rw [hthresholdEq,Real.rpow_neg hXpos.le]
    exact (one_le_inv₀ hXpowPos).2 hXpowLe
  have hsmall : Y 0 ≤ Cuse^(-N)*B^(-(N^2)) := hY0.trans hthreshold
  have hrecUse (j : ℕ) : Y (j+1) ≤ Cuse*B^j*(Y j)^(1+1/N) := by
    have hr := hrec j
    have hNexp : 1/N = d := by dsimp [N]; field_simp [hd.ne']
    change Y (j+1) ≤ C0*θ^d*B^j*(Y j)^(1+d) at hr
    simpa [Cuse,hNexp] using hr
  have hiteration := PParabolic.Regularity.Internal.nonlinear_iteration_threshold
    N Cuse B hNpos hCuse hB' Y hYnonneg hrecUse hsmall
  have hYlim : Tendsto Y atTop (𝓝 0) := hiteration.2
  let Khalf : Set (PParabolic.Space n) := {x | ∀ i, |x i| < (1/2:ℝ)}
  let Qhalf : Set (PParabolic.Space n × ℝ) := Khalf ×ˢ Ioo (0:ℝ) θ
  let bad : Set (PParabolic.Space n × ℝ) := Qhalf ∩ {z | V0 z < 1/2}
  have hden : 0 < (2:ℝ)^n*θ := mul_pos (pow_pos (by norm_num) n) hθ
  have hYeq (j : ℕ) : Y j = (volume (A j)).toReal/((2:ℝ)^n*θ) := by
    dsimp [Y]
    have hk : (volume K1).toReal = (2:ℝ)^n := by
      simpa only [K1,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_unit_cube] using hKvol
    rw [hk]
  have hvolEq (j : ℕ) : (volume (A j)).toReal = Y j*((2:ℝ)^n*θ) := by
    rw [hYeq j]
    field_simp [ne_of_gt hden]
  have hvolLim : Tendsto (fun j => (volume (A j)).toReal) atTop (𝓝 0) := by
    have hh := hYlim.mul_const ((2:ℝ)^n*θ)
    simpa only [hvolEq,zero_mul] using hh
  have hQhalfSubbase : Qhalf ⊆ K1 ×ˢ Ioo (0:ℝ) θ := by
    intro z hz
    refine ⟨?_,hz.2⟩
    intro i
    exact (hz.1 i).trans (by norm_num)
  have hbadSubbase : bad ⊆ K1 ×ˢ Ioo (0:ℝ) θ := by
    exact fun z hz => hQhalfSubbase hz.1
  have hKhalfMeas : MeasurableSet Khalf := by
    dsimp only [Khalf]
    rw [← dr811_ball_coordinate_cube (n := n) (by norm_num : (0:ℝ)<1/2)]
    exact Metric.isOpen_ball.measurableSet
  have hQhalfMeas : MeasurableSet Qhalf := by
    dsimp only [Qhalf]
    exact hKhalfMeas.prod isOpen_Ioo.measurableSet
  have hbadSubA (j : ℕ) : bad ⊆ A j := by
    intro z hz
    refine ⟨?_,?_
    ⟩
    · change (∀ i, |z.1 i| < 1/2+(1/2:ℝ)^(j+1)) ∧
        z.2 ∈ Ioo (0:ℝ) θ
      refine ⟨?_,hz.1.2⟩
      intro i
      exact lt_trans (hz.1.1 i) (lt_add_of_pos_right _ (pow_pos (by norm_num) _))
    · change V0 z < 1/2+(1/2:ℝ)^(j+1)
      exact lt_trans hz.2 (lt_add_of_pos_right _ (pow_pos (by norm_num) _))
  have hbadZero : volume bad = 0 := by
    have hQvolume : volume (K1 ×ˢ Ioo (0:ℝ) θ) =
        ENNReal.ofReal ((2:ℝ)^n*θ) := by
      have hprod : volume (K1 ×ˢ Ioo (0:ℝ) θ) =
          volume K1*volume (Ioo (0:ℝ) θ) := by
        rw [Measure.volume_eq_prod,Measure.prod_prod]
      rw [hprod,dr811_unit_cube_volume,Real.volume_Ioo]
      rw [← ENNReal.ofReal_mul]
      · simp
      · positivity
    have hQtop : volume (K1 ×ˢ Ioo (0:ℝ) θ) ≠ ⊤ := by
      rw [hQvolume]
      exact ENNReal.ofReal_ne_top
    have hbadTop : volume bad ≠ ⊤ :=
      ne_top_of_le_ne_top hQtop (measure_mono hbadSubbase)
    by_contra hnotzero
    have hbadPos : 0 < volume bad := bot_lt_iff_ne_bot.mpr hnotzero
    have hbadRealPos : 0 < (volume bad).toReal :=
      ENNReal.toReal_pos hbadPos.ne' hbadTop
    have hbadLe (j : ℕ) : volume bad ≤ volume (A j) := measure_mono (hbadSubA j)
    have hAjSubQ (j : ℕ) : A j ⊆ K1 ×ˢ Ioo (0:ℝ) θ := by
      intro z hz
      refine ⟨?_,hz.1.2⟩
      intro i
      exact (hz.1.1 i).trans_le (by
        have hp : (1/2:ℝ)^(j+1) ≤ 1/2 := by
          rw [pow_succ]
          calc
            (1/2:ℝ)^j*(1/2) ≤ 1*(1/2) := by
              exact mul_le_mul_of_nonneg_right
                (pow_le_one₀ (by norm_num : (0:ℝ)≤1/2)
                  (by norm_num : (1/2:ℝ)≤1)) (by norm_num)
            _ = 1/2 := by ring
        linarith)
    have hAjTop (j : ℕ) : volume (A j) ≠ ⊤ :=
      ne_top_of_le_ne_top hQtop (measure_mono (hAjSubQ j))
    have hto (j : ℕ) : (volume bad).toReal ≤ (volume (A j)).toReal :=
      ENNReal.toReal_mono (hAjTop j) (hbadLe j)
    have hev := hvolLim.eventually (Iio_mem_nhds hbadRealPos)
    obtain ⟨j,hj⟩ := hev.exists
    exact (not_lt_of_ge (hto j)) hj
  have hbadAE : ∀ᵐ z ∂volume, z ∉ bad := by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_mem_eq] using hbadZero
  have hμhalf : (volume.restrict Khalf).prod (volume.restrict (Ioo (0:ℝ) θ)) =
      volume.restrict Qhalf := by
    dsimp only [Qhalf]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  rw [hμhalf]
  refine ⟨?_,?_⟩
  · simpa only [Cuse] using hthreshold
  · refine ⟨hYlim,?_⟩
    apply (ae_restrict_iff' hQhalfMeas).2
    filter_upwards [hbadAE] with z hz
    intro hzQ
    by_contra hnot
    apply hz
    exact ⟨hzQ,lt_of_not_ge hnot⟩


private theorem dr811_step3 {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (hp2 : p.val < 2) :
    (
    ∃ Cstep C0 Cmoment : ℝ, 0 < Cstep ∧ 0 < C0 ∧ 0 < Cmoment ∧
      let β : ℝ := ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))
      let d : ℝ := 1/((n:ℝ)+2)
      let sSob : ℝ := p.val*((n:ℝ)+2)/(n:ℝ)
      let B : ℝ := (2:ℝ)^(1+p.val*β)
      let N : ℝ := 1/d
      1 < B ∧ (1+p.val/(n:ℝ))/sSob = β ∧
      1-1/sSob+β = 1+d ∧
      4*(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2+1)*(64*(n:ℝ))^p.val ≤
        PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_energy_constant (n := n) p hp2 ∧
      ∃ (ζseq ηseq : ℕ → PParabolic.Space n → ℝ) (Lζseq Lηseq : ℕ → NNReal),
      (∀ j : ℕ,
      let rj : ℝ := 1/2 + (1/2:ℝ)^(j+1);
      let η := ηseq j;
      let ζ := ζseq j;
      let rnext : ℝ := 1/2 + (1/2:ℝ)^(j+2);
      let rmid : ℝ := rnext + (rj-rnext)*3/4;
      let Lη := Lηseq j;
      let Lζ := Lζseq j;
        LipschitzWith Lη η ∧ LipschitzWith Lζ ζ ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ {x | ∀ i, |x i| < rmid} ∧
        (∀ x, (∀ i, |x i| < rnext) → η x = 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
        tsupport ζ ⊆ {x | ∀ i, |x i| < rj} ∧
        (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport η ⊆ N ∧
          ∀ x ∈ N, ζ x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ + ‖PParabolic.FunctionSpaces.smoothSpatialGradient ζ x‖ ≤
          (64*(n:ℝ))*(2:ℝ)^j)) ∧
      (∀ (j : ℕ) (ε t : ℝ), 0 < ε →
        HasCompactSupport (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j)
          (fun τ => max 0 (min (τ/ε) 1)) (x,t)) ∧
        tsupport (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j)
          (fun τ => max 0 (min (τ/ε) 1)) (x,t)) ⊆
          {x | ∀ i, |x i| < 1/2+(1/2:ℝ)^(j+1)}) ∧
      (∀ (θ : ℝ), 0 < θ → θ ≤ 1 →
      ∀ (y : PParabolic.Space n) (s R M : ℝ), 0 < R → 0 < M →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
        Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U →
      (∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
        (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s)) →
      MemLp (fun x => u (x,s)) 1
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}) →
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h,
          eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
        (𝓝[>] 0) (𝓝 0) →
      ((volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_unit_cube n)).toReal = (2:ℝ)^n ∧
      C0 = Cstep*((volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_unit_cube n)).toReal)^d ∧
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ 0 ≤ 1 ∧
        (∀ j : ℕ,
          let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
          let kj : ℝ := 1/2+(1/2:ℝ)^(j+1)
          let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
          let Qj : Set (PParabolic.Space n × ℝ) :=
            {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo (0:ℝ) θ}
          let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < kj}
          let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z) 0
          LipschitzWith (Lζseq j) (ζseq j) ∧
          (∀ x, 0 ≤ ζseq j x ∧ ζseq j x ≤ 1) ∧
          ContDiff ℝ (⊤ : ℕ∞) (ζseq j) ∧ HasCompactSupport (ζseq j) ∧
          tsupport (ζseq j) ⊆ Dj ∧
          (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (ζseq j) x‖ ≤
            (64*(n:ℝ))*(2:ℝ)^j) ∧
          (∀ ε : ℝ, 0 < ε →
            let χε : ℝ → ℝ := fun t => max 0 (min (t/ε) 1)
            let φ : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j) χε
            LipschitzWith (Lζseq j+Real.toNNReal ε⁻¹) φ ∧
            (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
            (∀ t ∈ Icc (0:ℝ) θ,
              tsupport (fun x : PParabolic.Space n => φ (x,t)) ⊆ closure Dj) ∧
            (∀ x, φ (x,0)=0) ∧
            (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
              PParabolic.FunctionSpaces.HasWeakGradientOn Dj (fun x => wj (x,t))
                (fun x i => if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)<kj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) (x,t) i else 0)) ∧
            (essSup (fun t => ∫⁻ x in Dj,
                ENNReal.ofReal (φ (x,t)^2*wj (x,t)^2))
                (volume.restrict (Ioo (0:ℝ) θ)) +
              ∫⁻ z, ENNReal.ofReal
                (φ z^2 * ‖if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < kj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) z else 0‖^p.val)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
              ENNReal.ofReal (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2) *
                ∫⁻ z, ENNReal.ofReal
                  (wj z^p.val*φ z^(2-p.val)*
                    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val +
                   wj z^2*φ z^(2-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z|)
                  ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ) ∧
            (∫⁻ z, ENNReal.ofReal
                (wj z^p.val*φ z^(2-p.val)*
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖^p.val)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
              ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
                volume Aj)) ∧
          Tendsto (fun ε : ℝ => ENNReal.ofReal ε⁻¹ *
            ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
              ENNReal.ofReal (wj (x,t)^2*(ζseq j x)^2))
            (𝓝[>] 0) (𝓝 0) ∧
          (∀ ε : ℝ, 0 < ε →
            ∫⁻ z, ENNReal.ofReal
              (wj z^2 * PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j)
                (fun t => max 0 (min (t/ε) 1)) z *
                |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (ζseq j)
                  (fun t => max 0 (min (t/ε) 1))) z|)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal ε⁻¹ *
              ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
                ENNReal.ofReal (wj (x,t)^2*(ζseq j x)^2)) ∧
          (∀ᵐ x ∂volume.restrict Dj, wj (x,0)=0) ∧
          (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
            ∀ᵐ x ∂volume.restrict Dj,
              wj (x,t)^2*(ζseq j x)^2 ≤ |(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,0)|) ∧
          (∀ ε : ℝ, 0 < ε → ε < θ →
            ENNReal.ofReal ε⁻¹ *
              ∫⁻ t in Ioo (0:ℝ) ε, ∫⁻ x in Dj,
                ENNReal.ofReal (wj (x,t)^2*(ζseq j x)^2) ≤
            ENNReal.ofReal ε⁻¹ *
              ∫⁻ t in Ioo (0:ℝ) ε,
                eLpNorm (fun x => (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,0)) 1
                  (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < (1:ℝ)})) ∧
          (essSup (fun t => ∫⁻ x in Dj,
              ENNReal.ofReal ((ζseq j x)^2*wj (x,t)^2))
              (volume.restrict (Ioo (0:ℝ) θ)) +
            ∫⁻ z, ENNReal.ofReal
              ((ζseq j z.1)^2 * ‖if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < kj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) z else 0‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj 0 θ ≤
            ENNReal.ofReal (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2) *
              (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
                volume Aj)) ∧
          (let rnext : ℝ := 1/2+(1/2:ℝ)^(j+2)
           let rmid : ℝ := rnext+(rj-rnext)*3/4
           let Dmid : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rmid}
           (∀ x, 0 ≤ ηseq j x ∧ ηseq j x ≤ 1) ∧
           ContDiff ℝ (⊤ : ℕ∞) (ηseq j) ∧ HasCompactSupport (ηseq j) ∧
           tsupport (ηseq j) ⊆ Dmid ∧
           (∀ x, (∀ i, |x i| < rnext) → ηseq j x = 1) ∧
           (∃ N : Set (PParabolic.Space n), IsOpen N ∧ tsupport (ηseq j) ⊆ N ∧
             ∀ x ∈ N, ζseq j x = 1) ∧
           (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) x‖+
             ‖PParabolic.FunctionSpaces.smoothSpatialGradient (ζseq j) x‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
           PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Dmid 0 θ
             (fun z => max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z) 0 * ηseq j z.1)
             (fun z => ηseq j z.1 •
                 (if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < rj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) z else 0) +
               max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) z.1) ∧
           (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ),
             ∃ f : PParabolic.FunctionSpaces.W10pFunction Dmid p.q,
               (fun x => max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)) 0 * ηseq j x) =ᵐ[
                 volume.restrict Dmid] f.toW1pFunction.toFun ∧
               (fun x => ηseq j x •
                   (if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t) < rj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) (x,t) else 0) +
                 max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) x) =ᵐ[
                 volume.restrict Dmid]
                 (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x))) ∧
           (essSup (fun t => ∫⁻ x in Dmid,
               ENNReal.ofReal ((max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)) 0 * ηseq j x)^2))
               (volume.restrict (Ioo (0:ℝ) θ)) +
             ∫⁻ z, ENNReal.ofReal
               (‖ηseq j z.1 •
                   (if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < rj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) z else 0) +
                 max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) z.1‖^p.val)
               ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ ≤
             ENNReal.ofReal (4*((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2)+1)) *
               (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
                 volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ j))) ∧
           (∀ t : ℝ, (∫⁻ x in Dmid, ENNReal.ofReal ((max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)) 0 * ηseq j x)^2)) =
             ∫⁻ x in Dj, ENNReal.ofReal ((max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)) 0 * ηseq j x)^2)) ∧
           ((∫⁻ z, ENNReal.ofReal (‖(ηseq j z.1 • (if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < rj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) z else 0) +
                  max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) z.1)‖^p.val)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dmid 0 θ) =
             ∫⁻ z in Qj, ENNReal.ofReal (‖(ηseq j z.1 • (if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < rj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) z else 0) +
                  max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) z.1)‖^p.val)
                ∂volume) ∧
           (essSup (fun t => ∫⁻ x in Dj, ENNReal.ofReal ((max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) (x,t)) 0 * ηseq j x)^2))
               (volume.restrict (Ioo (0:ℝ) θ)) +
             ∫⁻ z in Qj, ENNReal.ofReal (‖(ηseq j z.1 • (if (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z < rj then -(PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G) z else 0) +
                  max (rj-(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) z.1)‖^p.val)
               ∂volume ≤
             ENNReal.ofReal (4*((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_DR1Constant p hp2)+1)) *
               (ENNReal.ofReal ((64*(n:ℝ))^p.val*(2:ℝ)^(p.val*(j:ℝ))) *
                 volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ j))))) ∧
        (∀ j : ℕ,
          PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ (j+1) ≤
            C0*θ^d*B^j*(PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ j)^(1+d)) ∧
        (∀ j : ℕ,
          (volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ (j+1))).toReal ≤
            Cstep*(2:ℝ)^(j*(1+p.val*β))*((volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ j)).toReal)^(1+d)) ∧
        (∀ j : ℕ,
          (∀ z, z ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ (j+1) →
            PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_cutoff_product (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) ηseq j z ≥
              (1/2+(1/2:ℝ)^(j+1))-(1/2+(1/2:ℝ)^(j+2))) ∧
          (1/2+(1/2:ℝ)^(j+1))-(1/2+(1/2:ℝ)^(j+2)) = (1/2:ℝ)^(j+2) ∧
          (∫⁻ z, ‖PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_cutoff_product (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) ηseq j z‖ₑ^sSob
            ∂volume.restrict ({x | ∀ i, |x i| < (1:ℝ)} ×ˢ Ioo (0:ℝ) θ)) ≤
            ENNReal.ofReal Cmoment *
              (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_level_energy p (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_energy_constant (n := n) p hp2) (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ) j)^(1+p.val/(n:ℝ))))) ∧
      (∀ (θ : ℝ), 0 < θ → θ ≤ 1 →
      ∀ (y : PParabolic.Space n) (s R M : ℝ), 0 < R → 0 < M →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
        Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U →
      (∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
        (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s)) →
      MemLp (fun x => u (x,s)) 1
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}) →
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h,
          eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
        (𝓝[>] 0) (𝓝 0) →
      let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u
      let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
        PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G
      ∀ j : ℕ,
        let rj : ℝ := 1/2+(1/2:ℝ)^(j+1)
        let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i| < rj}
        let Qj : Set (PParabolic.Space n × ℝ) := {z | (∀ i, |z.1 i| < rj) ∧ z.2 ∈ Ioo (0:ℝ) θ}
        let Fj : PParabolic.Space n × ℝ → ℝ := fun z => max (rj-V0 z) 0 * ηseq j z.1
        let Hj : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
          ηseq j z.1 • (if V0 z < rj then -G0 z else 0) +
            max (rj-V0 z) 0 • PParabolic.FunctionSpaces.smoothSpatialGradient (ηseq j) z.1
        essSup (fun t => ∫⁻ x in Dj, ENNReal.ofReal (Fj (x,t)^2))
          (volume.restrict (Ioo (0:ℝ) θ)) +
          ∫⁻ z in Qj, ENNReal.ofReal (‖Hj z‖^p.val) ∂volume ≤
        PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_level_energy p (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_energy_constant (n := n) p hp2)
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_low_set V0 θ) j) ∧
      ∃ ν0 : ℝ, 0 < ν0 ∧ ν0 < 1 ∧
      C0*ν0^d*B^(1/d) ≤ 1 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ ν0 →
      ∀ (y : PParabolic.Space n) (s R M : ℝ), 0 < R → 0 < M →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
        Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U →
      (∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
        (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s)) →
      MemLp (fun x => u (x,s)) 1
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}) →
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h,
          eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
        (𝓝[>] 0) (𝓝 0) →
      1 ≤ (C0*θ^d)^(-N)*B^(-(N^2)) ∧
      Tendsto (fun j => PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_normalized_low_mass
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811_step3_scaled_value p y s R M u) θ j) atTop (𝓝 0) ∧
      ∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i| < (1/2:ℝ)}).prod
        (volume.restrict (Ioo (0:ℝ) θ))),
        1/2 ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R
          (M^(2-p.val)*R^p.val) M u z 
    ) ∧
    (∀ (θ : ℝ), 0 < θ → θ ≤ 1 →
      ∀ (y : PParabolic.Space n) (s R M : ℝ), 0 < R → 0 < M →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
        Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U →
      (∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
        (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s)) →
      MemLp (fun x => u (x,s)) 1
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}) →
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h,
          eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
        (𝓝[>] 0) (𝓝 0) →
    ∀ j : ℕ,
      let k : ℝ := 1/2+(1/2:ℝ)^(j+1)
      let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < k}
      let V : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R
        (M^(2-p.val)*R^p.val) M u
      LipschitzWith 1 (fun r : ℝ => max (k-r) 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) θ), ∀ᵐ x ∂volume.restrict D,
        0 ≤ max (k-V (x,t)) 0 ∧ max (k-V (x,t)) 0 ≤ 1 ∧
        (max (k-V (x,t)) 0)^2 ≤ |max (k-V (x,t)) 0-max (k-V (x,0)) 0| ∧
        |max (k-V (x,t)) 0-max (k-V (x,0)) 0| ≤ |V (x,t)-V (x,0)|)
    ) ∧
    (∀ (θ : ℝ), 0 < θ → θ ≤ 1 →
      ∀ (y : PParabolic.Space n) (s R M : ℝ), 0 < R → 0 < M →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
        Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U →
      (∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
        (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s)) →
      MemLp (fun x => u (x,s)) 1
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}) →
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h,
          eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
        (𝓝[>] 0) (𝓝 0) →
    ∀ (j : ℕ) (ζ : PParabolic.Space n → ℝ) (a b : ℝ), 0 < a → a ≤ b → b < θ →
      let V : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R (M^(2-p.val)*R^p.val) M u
      let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G
    let k : ℝ := 1/2+(1/2:ℝ)^(j+1)
    let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < k}
    let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if V z < k then -G0 z else 0
    Tendsto (fun ε : ℝ => ∫⁻ z in D ×ˢ Icc a b,
      ENNReal.ofReal ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ ((fun t => max 0 (min (t/ε) 1))) z)^2 * ‖g z‖^p.val))
      (𝓝[>] 0) (𝓝 (∫⁻ z in D ×ˢ Icc a b,
        ENNReal.ofReal (ζ z.1^2 * ‖g z‖^p.val))) ∧
    Tendsto (fun ε : ℝ => essSup (fun t => ∫⁻ x in D,
      ENNReal.ofReal ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ζ (fun τ => max 0 (min (τ/ε) 1)) (x,t))^2 *
        (max (k-V (x,t)) 0)^2)) (volume.restrict (Icc a b))) (𝓝[>] 0)
      (𝓝 (essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal (ζ x^2 * (max (k-V (x,t)) 0)^2))
        (volume.restrict (Icc a b))))    ) := by
  refine ⟨dr811_step3_prior p hn hp2,?_,?_⟩
  · intro θ hθ hθ1 y s R M hR hM U hU u G hu hclosed hnonneg hslice hmem htrace
    exact dr811_deficit_from_source p hn hp2 y s R M θ hR hM hθ hθ1 U hU u G hu hclosed hnonneg hslice hmem htrace
  · intro θ _hθ _hθ1 y s R M _hR _hM U _hU u G _hu _hclosed _hnonneg _hslice _hmem _htrace j ζ a b ha _hab _hb
    refine ⟨?_,?_⟩
    · exact dr811_ramp_cube_gradient_limit p j ζ a b ha
        (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R (M^(2-p.val)*R^p.val) M u)
        (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s R (M^(2-p.val)*R^p.val) M G)
    · exact dr811_ramp_compact_slice_limit
        {x : PParabolic.Space n | ∀ i, |x i| < 1/2+(1/2:ℝ)^(j+1)} a b ha ζ
        (fun z => max (1/2+(1/2:ℝ)^(j+1) -
          PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s R (M^(2-p.val)*R^p.val) M u z) 0)

/-- Forward positivity on the physical cylinder, obtained by inverse intrinsic
scaling of the normalized receiver bound. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811 {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (hp2 : p.val < 2) :
    ∃ ν0 : ℝ, 0 < ν0 ∧ ν0 < 1 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ ν0 →
      ∀ (y : PParabolic.Space n) (s R M : ℝ), 0 < R → 0 < M →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ
        Icc s (s+M^(2-p.val)*R^p.val*θ) ⊆ U →
      (∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}).prod
        (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R}, M ≤ u (x,s)) →
      MemLp (fun x => u (x,s)) 1
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}) →
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h,
          eLpNorm (fun x => u (x,s+a)-u (x,s)) 1
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < R}))
        (𝓝[>] 0) (𝓝 0) →
      ∀ᵐ z ∂((volume.restrict
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R/2}).prod
        (volume.restrict (Ioo s (s+M^(2-p.val)*R^p.val*θ)))),
        M/2 ≤ u z := by
  rcases (Wiener.Resolutivity.Regularity.dr811_step3 p hn hp2).1 with ⟨_,_,_,_,_,_,hstep⟩
  dsimp only at hstep
  rcases hstep with ⟨_hB,_hβ,_hd,_hcoeff,_ζseq,_ηseq,_Lζseq,_Lηseq,
    _hgeom,_hProductSupport,_hall,_hEndpoint,ν0,hν0,hν1,_hsmall,hstep⟩
  refine ⟨ν0,hν0,hν1,?_⟩
  intro θ hθ hθν y s R M hR hM U hU u G hu hclosed hnonneg hslice hmem htrace
  have hscaled := hstep θ hθ hθν y s R M hR hM U hU u G hu hclosed hnonneg
    hslice hmem htrace
  rcases hscaled with ⟨_hthreshold,_hYlim,hscaled⟩
  exact Wiener.Resolutivity.Regularity.dr811_inverse_receiver p y s R M θ hR hM u hscaled






end Wiener.Resolutivity.Regularity
end
