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
theorem dr811_step1_claim1 {n : ℕ} (p : PParabolic.Exponent) (_hn : 1 ≤ n)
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
    refine ⟨(PParabolic.Equation.LocalEnergy.Scaling.measurable_affineSpace y R).aemeasurable, ?_⟩
    rw [hspaceMap]
    exact Measure.smul_absolutelyContinuous
  have hslice' := QuasiMeasurePreserving.ae hspaceQMP hslice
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
  have hnonneg' := QuasiMeasurePreserving.ae hqmp' hnonneg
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

theorem dr811_inverse_receiver {n : ℕ} (p : PParabolic.Exponent)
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

theorem dr811_ball_coordinate_cube {n : ℕ} {r : ℝ} (hr : 0 < r) :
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
theorem dr811_spatial_cutoffs_independent_of_time {n : ℕ} (p : PParabolic.Exponent) :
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

theorem dr811_fixed_cutoff_energy {n : ℕ} (p : PParabolic.Exponent)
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

theorem dr811_step2_cutoffs_of_normalized_data {n : ℕ} (p : PParabolic.Exponent) (_hn : 1 ≤ n)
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

end Wiener.Resolutivity.Regularity
end
