/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Equation.Scaling.Equation
public import PParabolic.Analysis.TestFunctions.SmoothFunctionalMeasure
public import PParabolic.FunctionSpaces.TimeDependent.FullEnergy
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.Equation.Scaling.InitialTrace
public import PParabolic.Analysis.Standard.Measure
import Mathlib.Tactic
public import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Scaling
end Wiener.LocalEnergy.Scaling

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal ContDiff
namespace Wiener.LocalEnergy.Scaling
open Wiener.Evolution
@[expose] def _root_.PParabolic.Equation.LocalEnergy.Scaling.heightMap {n : ℕ} (p : PParabolic.Exponent) (a b : ℝ)
    (y : PParabolic.Space n × ℝ) : PParabolic.Space n × ℝ := (y.1,a^(p.val-2)*(y.2-b))
@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.heightValue {n : ℕ} (p : PParabolic.Exponent) (a b : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n × ℝ) : ℝ :=
  a⁻¹*u (y.1,b+a^(2-p.val)*y.2)
@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.heightGradient {n : ℕ} (p : PParabolic.Exponent) (a b : ℝ)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  a⁻¹ • g (y.1,b+a^(2-p.val)*y.2)
/-- Riesz representation is transported as well as the raw equation and global height. -/
private theorem height_riesz_transport {n : ℕ} (p : PParabolic.Exponent) (R a b c : ℝ)
    (hR : 0 < R) (ha : 0 < a) (hbc : b < c)
    (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p (PParabolic.euclideanBall R) b c u g)
    (mu : Measure (PParabolic.Space n × ℝ)) [IsLocallyFiniteMeasure mu]
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hs : mu Kᶜ = 0)
    (hr : ∀ phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g phi y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b c) =
        ∫ y, phi.val y ∂mu) :
    let S := PParabolic.Equation.LocalEnergy.Scaling.heightMap (n := n) p a b
    let v := PParabolic.Equation.Internal.LocalEnergy.Scaling.heightValue p a b u
    let G := PParabolic.Equation.Internal.LocalEnergy.Scaling.heightGradient p a b g
    let ca := a^(p.val-2)*(c-b)
    let nu := ENNReal.ofReal a⁻¹ • Measure.map S mu
    (∃ H : (PParabolic.Space n × ℝ) ≃ₜ (PParabolic.Space n × ℝ), ∀ y, H y = S y) ∧
    PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p (PParabolic.euclideanBall R) 0 ca v G ∧
    (∀ phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) 0 ca),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g (fun z => phi.val (S z)) y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b c) =
      a*∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G phi.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) 0 ca) ∧
    (∀ phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) 0 ca),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G phi.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) 0 ca) =
        ∫ y, phi.val y ∂nu) ∧
    Measure.map S mu = ENNReal.ofReal a • nu ∧
    mu K = ENNReal.ofReal a * nu (S '' K) ∧
    (∀ y, PParabolic.Equation.Internal.LocalEnergy.Scaling.heightValue p a b u (S y) = a⁻¹*u y) ∧
    (∀ y, (0 ≤ u y ∧ u y ≤ a) ↔ (0 ≤ v (S y) ∧ v (S y) ≤ 1)) ∧
    (∀ t, ((fun x => u (x,t)) = fun _ => 0) ↔ ((fun x => v (x,a^(p.val-2)*(t-b))) = fun _ => 0)) := by
  classical
  have _ := hR
  have _ := hbc
  have _ := hK
  have _ := hKQ
  have _ := hs
  let T : ℝ := a^(2-p.val)
  have hT : 0 < T := Real.rpow_pos_of_pos ha _
  have hprod : T*a^(p.val-2) = 1 := by
    dsimp only [T]
    rw [← Real.rpow_add ha]
    have he : 2-p.val+(p.val-2) = 0 := by ring
    rw [he, Real.rpow_zero]
  have hTi : T⁻¹ = a^(p.val-2) := by
    exact (inv_eq_of_mul_eq_one_right hprod)
  let H := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) b (by norm_num : (0:ℝ)<1) hT).symm
  have hH (y : PParabolic.Space n × ℝ) : H y = PParabolic.Equation.LocalEnergy.Scaling.heightMap p a b y := by
    simp only [H, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply, PParabolic.Equation.LocalEnergy.Scaling.heightMap, inv_one, sub_zero,
      one_smul, div_eq_mul_inv, hTi]
    congr 1
    ring
  have hpre : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ⁻¹' PParabolic.euclideanBall R = PParabolic.euclideanBall R := by
    ext x
    change PParabolic.spatialLength (0+1 • x) < R ↔ PParabolic.spatialLength x < R
    rw [one_smul, zero_add]
  have hca : (c-b)/T = a^(p.val-2)*(c-b) := by rw [div_eq_mul_inv, hTi, mul_comm]
  have hv : PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0 : PParabolic.Space n) b 1 T a u = PParabolic.Equation.Internal.LocalEnergy.Scaling.heightValue p a b u := by
    funext y
    simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue, PParabolic.Equation.Internal.LocalEnergy.Scaling.heightValue, zero_add, one_smul, T]
  have hg : PParabolic.Equation.LocalEnergy.Scaling.scaledGradient (0 : PParabolic.Space n) b 1 T a g = PParabolic.Equation.Internal.LocalEnergy.Scaling.heightGradient p a b g := by
    funext y
    simp only [PParabolic.Equation.LocalEnergy.Scaling.scaledGradient, PParabolic.Equation.Internal.LocalEnergy.Scaling.heightGradient, one_div, zero_add, one_smul, T]
  have henergy := PParabolic.Equation.Internal.LocalEnergy.Scaling.hasLocalEnergy_scaled (PParabolic.Analysis.isOpen_euclideanBall R) hE
    (0 : PParabolic.Space n) b (by norm_num : (0:ℝ)<1) hT ha
  simp only [one_smul, zero_add, sub_self, zero_div, hca, hv, hg] at henergy
  have hscale : T*a^(p.val-2)/(1:ℝ)^p.val = 1 := by rw [Real.one_rpow, div_one, hprod]
  have hpushed (phi : PParabolic.Space n × ℝ → ℝ) : PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b 1 T phi =
      fun y => phi (PParabolic.Equation.LocalEnergy.Scaling.heightMap p a b y) := by
    funext y
    simp only [PParabolic.Equation.LocalEnergy.Scaling.pushedTest, PParabolic.Equation.LocalEnergy.Scaling.heightMap, inv_one, sub_zero, one_smul, div_eq_mul_inv, hTi]
    congr 1
    congr 1
    ring
  have hraw (phi : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) 0 (a^(p.val-2)*(c-b)))) :
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g (fun z => phi.val (PParabolic.Equation.LocalEnergy.Scaling.heightMap p a b z)) y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b c) =
      a*∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Equation.Internal.LocalEnergy.Scaling.heightValue p a b u) (PParabolic.Equation.Internal.LocalEnergy.Scaling.heightGradient p a b g) phi.val y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) 0 (a^(p.val-2)*(c-b)) := by
    have he := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_weakIntegrand_scaled p (0 : PParabolic.Space n) b
      (by norm_num : (0:ℝ)<1) hT ha hscale (PParabolic.euclideanBall R) b c u g phi.property.1
    simp only [hpre, sub_self, zero_div, hca, hv, hg, hpushed, one_pow, one_mul] at he
    have hcoef : T/a*T⁻¹ = a⁻¹ := by field_simp
    rw [hcoef] at he
    rw [he, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have hinverse (y : PParabolic.Space n × ℝ) : PParabolic.Equation.Internal.LocalEnergy.Scaling.heightValue p a b u (PParabolic.Equation.LocalEnergy.Scaling.heightMap p a b y) = a⁻¹*u y := by
    unfold PParabolic.Equation.Internal.LocalEnergy.Scaling.heightValue PParabolic.Equation.LocalEnergy.Scaling.heightMap
    have he : b+T*(a^(p.val-2)*(y.2-b)) = y.2 := by
      calc
        _ = b+(T*a^(p.val-2))*(y.2-b) := by ring
        _ = y.2 := by rw [hprod]; ring
    change a⁻¹*u (y.1,b+T*(a^(p.val-2)*(y.2-b))) = _
    rw [he]
  dsimp only
  refine ⟨⟨H,hH⟩, henergy, hraw, ?_, ?_, ?_, hinverse, ?_, ?_⟩
  · intro phi
    have htest : (fun z => phi.val (PParabolic.Equation.LocalEnergy.Scaling.heightMap p a b z)) ∈
        PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) := by
      let phi' : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ⁻¹' PParabolic.euclideanBall R) ((b-b)/T) ((c-b)/T)) :=
        ⟨phi.val, by simpa only [hpre, sub_self, zero_div, hca] using phi.property⟩
      have hmem := PParabolic.Equation.Internal.LocalEnergy.Scaling.pushedTest_mem (0 : PParabolic.Space n) b (by norm_num : (0:ℝ)<1) hT
        (PParabolic.euclideanBall R) b c phi'
      simpa only [hpushed, phi'] using hmem
    have hrep := hr ⟨_,htest⟩
    change (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g (fun z => phi.val (PParabolic.Equation.LocalEnergy.Scaling.heightMap p a b z)) y
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b c) =
      ∫ y, phi.val (PParabolic.Equation.LocalEnergy.Scaling.heightMap p a b y) ∂mu at hrep
    rw [hraw] at hrep
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le)]
    have hmap : Measurable (PParabolic.Equation.LocalEnergy.Scaling.heightMap (n := n) p a b) := by
      simpa only [← funext hH] using H.continuous.measurable
    rw [integral_map hmap.aemeasurable phi.property.1.continuous.aestronglyMeasurable]
    rw [← hrep, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  · rw [smul_smul, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
      ENNReal.ofReal_one, one_smul]
  · have himage : PParabolic.Equation.LocalEnergy.Scaling.heightMap p a b '' K = H '' K := by rw [funext hH]
    rw [← funext hH, Measure.smul_apply, ENNReal.ofReal_inv_of_pos ha,
      smul_eq_mul, H.measurableEmbedding.map_apply, H.injective.preimage_image,
      ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ha).ne'
        ENNReal.ofReal_ne_top, one_mul]
  · intro y
    rw [hinverse]
    constructor
    · rintro ⟨h0,h1⟩
      refine ⟨mul_nonneg (inv_nonneg.mpr ha.le) h0, ?_⟩
      calc
        a⁻¹*u y ≤ a⁻¹*a := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ha.le)
        _ = 1 := inv_mul_cancel₀ ha.ne' 
    · rintro ⟨h0,h1⟩
      constructor
      · exact nonneg_of_mul_nonneg_right h0 (inv_pos.mpr ha)
      · have h := mul_le_mul_of_nonneg_left h1 ha.le
        simpa only [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, mul_one] using h
  · intro t
    constructor
    · intro ht
      funext x
      have hx := congrFun ht x
      change PParabolic.Equation.Internal.LocalEnergy.Scaling.heightValue p a b u (PParabolic.Equation.LocalEnergy.Scaling.heightMap p a b (x,t)) = 0
      rw [hinverse, hx, mul_zero]
    · intro ht
      funext x
      have hx := congrFun ht x
      change PParabolic.Equation.Internal.LocalEnergy.Scaling.heightValue p a b u (PParabolic.Equation.LocalEnergy.Scaling.heightMap p a b (x,t)) = 0 at hx
      rw [hinverse, mul_eq_zero] at hx
      exact hx.resolve_left (inv_ne_zero ha.ne')
/-- Zero initial L1 trace transports with no regularity at the bottom. -/
private theorem height_zero_initial_trace {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (a b c : ℝ) (ha : 0 < a) (hbc : b < c) (u : PParabolic.Space n × ℝ → ℝ)
    (ht : Tendsto (fun t => eLpNorm (fun x => u (x,t)) 1 (PParabolic.FunctionSpaces.spatialMeasure D))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c) (𝓝 0)) :
    Tendsto (fun t => eLpNorm (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.heightValue p a b u (x,t)) 1 (PParabolic.FunctionSpaces.spatialMeasure D))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 (a^(p.val-2)*(c-b))) (𝓝 0) := by
  have _ := hbc
  let T : ℝ := a^(2-p.val)
  have hT : 0 < T := Real.rpow_pos_of_pos ha _
  have hprod : a^(p.val-2)*T = 1 := by
    dsimp only [T]
    rw [← Real.rpow_add ha]
    have he : p.val-2+(2-p.val) = 0 := by ring
    rw [he, Real.rpow_zero]
  have hend : b+T*(a^(p.val-2)*(c-b)) = c := by
    calc
      b+T*(a^(p.val-2)*(c-b)) = b+(a^(p.val-2)*T)*(c-b) := by ring
      _ = c := by rw [hprod]; ring
  have hmaps : MapsTo (PParabolic.Equation.LocalEnergy.Scaling.affineTime b T) (Ioo 0 (a^(p.val-2)*(c-b))) (Ioo b c) := by
    intro t ht
    constructor
    · change b < b+T*t
      exact lt_add_of_pos_right b (mul_pos hT ht.1)
    · change b+T*t < c
      rw [← hend]
      exact add_lt_add_right (mul_lt_mul_of_pos_left ht.2 hT) b
  have hc : Continuous (PParabolic.Equation.LocalEnergy.Scaling.affineTime b T) := by unfold PParabolic.Equation.LocalEnergy.Scaling.affineTime; fun_prop
  have hn : Tendsto (PParabolic.Equation.LocalEnergy.Scaling.affineTime b T) (𝓝[Ioo 0 (a^(p.val-2)*(c-b))] 0)
      (𝓝[Ioo b c] b) := by
    simpa only [PParabolic.Equation.LocalEnergy.Scaling.affineTime, mul_zero, add_zero] using
      (hc.continuousAt (x := 0)).continuousWithinAt.tendsto_nhdsWithin hmaps
  have hae := Measure.tendsto_ae_map (PParabolic.Equation.Internal.LocalEnergy.Scaling.measurable_affineTime b T).aemeasurable
    (μ := (volume : Measure ℝ))
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.map_affineTime_volume b hT,
    Measure.ae_ennreal_smul_measure_eq (by positivity)] at hae
  have hf : Tendsto (PParabolic.Equation.LocalEnergy.Scaling.affineTime b T)
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 (a^(p.val-2)*(c-b))) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c) := by
    exact tendsto_inf.mpr ⟨hn.mono_left inf_le_left, hae.mono_left inf_le_right⟩
  have hlim := ENNReal.Tendsto.const_mul (ht.comp hf)
    (Or.inr enorm_ne_top : (0 : ℝ≥0∞) ≠ 0 ∨ ‖a⁻¹‖ₑ ≠ (⊤ : ℝ≥0∞))
  have he (t : ℝ) :
      eLpNorm (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.heightValue p a b u (x,t)) 1 (PParabolic.FunctionSpaces.spatialMeasure D) =
        ‖a⁻¹‖ₑ * eLpNorm (fun x => u (x,PParabolic.Equation.LocalEnergy.Scaling.affineTime b T t)) 1 (PParabolic.FunctionSpaces.spatialMeasure D) := by
    change eLpNorm (a⁻¹ • (fun x => u (x,PParabolic.Equation.LocalEnergy.Scaling.affineTime b T t))) 1 (PParabolic.FunctionSpaces.spatialMeasure D) = _
    exact eLpNorm_const_smul a⁻¹ (fun x => u (x,PParabolic.Equation.LocalEnergy.Scaling.affineTime b T t)) 1 (PParabolic.FunctionSpaces.spatialMeasure D)
  simp_rw [he]
  simpa only [Function.comp_apply, mul_zero] using hlim
/-- Zero lateral Sobolev trace is preserved on every continuation slab. -/
private theorem height_zero_lateral_profile {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (a b c : ℝ) (ha : 0 < a) (hbc : b < c)
    (z : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (u : PParabolic.Space n × ℝ → ℝ)
    (hz : MemLp z p.q (volume.restrict (Ioo b c)))
    (hzu : ∀ᵐ t ∂volume.restrict (Ioo b c),
      ((z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u (x,t))) :
    MemLp (fun t => a⁻¹ • z (b+a^(2-p.val)*t)) p.q
      (volume.restrict (Ioo 0 (a^(p.val-2)*(c-b)))) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 (a^(p.val-2)*(c-b))),
      ((a⁻¹ • z (b+a^(2-p.val)*t)).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.heightValue p a b u (x,t))) := by
  have _ := hbc
  let T : ℝ := a^(2-p.val)
  have hT : 0 < T := Real.rpow_pos_of_pos ha _
  have hprod : a^(p.val-2)*T = 1 := by
    dsimp only [T]
    rw [← Real.rpow_add ha]
    have he : p.val-2+(2-p.val) = 0 := by ring
    rw [he, Real.rpow_zero]
  have hend : (c-b)/T = a^(p.val-2)*(c-b) := by
    apply (div_eq_iff hT.ne').mpr
    calc
      c-b = (c-b)*1 := (mul_one _).symm
      _ = (a^(p.val-2)*T)*(c-b) := by rw [hprod]; ring
      _ = _ := by ring
  have hpre : PParabolic.Equation.LocalEnergy.Scaling.affineTime b T ⁻¹' Ioo b c = Ioo 0 (a^(p.val-2)*(c-b)) := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv b hT, sub_self, zero_div, hend]
  have hm : MemLp (z ∘ PParabolic.Equation.LocalEnergy.Scaling.affineTime b T) p.q
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime b T ⁻¹' Ioo b c)) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeEquiv b hT).memLp_map_measure_iff.mp
    rw [show (PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeEquiv b hT : ℝ → ℝ) = PParabolic.Equation.LocalEnergy.Scaling.affineTime b T from rfl,
      PParabolic.Equation.Internal.LocalEnergy.Scaling.map_affineTime_restrict b hT]
    exact hz.smul_measure ENNReal.ofReal_ne_top
  have he : ∀ᵐ t ∂volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime b T ⁻¹' Ioo b c),
      ((z (PParabolic.Equation.LocalEnergy.Scaling.affineTime b T t)).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => u (x,PParabolic.Equation.LocalEnergy.Scaling.affineTime b T t)) :=
    (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineTime_iff b hT (Ioo b c) _).mpr hzu
  rw [hpre] at hm he
  refine ⟨hm.const_smul a⁻¹, ?_⟩
  filter_upwards [he] with t ht
  rw [PParabolic.FunctionSpaces.DirichletSpace.scalarLp_smul]
  filter_upwards [Lp.coeFn_smul a⁻¹ (z (PParabolic.Equation.LocalEnergy.Scaling.affineTime b T t)).scalarLp, ht] with x hx hxu
  change (a⁻¹ • (z (PParabolic.Equation.LocalEnergy.Scaling.affineTime b T t)).scalarLp) x = _ at hx
  change (a⁻¹ • (z (PParabolic.Equation.LocalEnergy.Scaling.affineTime b T t)).scalarLp) x = _
  rw [hx, Pi.smul_apply, smul_eq_mul, hxu]
  rfl
end Wiener.LocalEnergy.Scaling
