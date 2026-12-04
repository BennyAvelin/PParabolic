/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.NormalizedLowSetIteration.TransformedReactionEnergy
import Mathlib.Tactic
import PParabolic.Regularity.Continuity.ZeroSetPoincareOnCube
import PParabolic.Regularity.Continuity.LogarithmicChangeOfVariables
import PParabolic.Regularity.Continuity.CutoffTransportEstimate
import PParabolic.Regularity.Continuity.NormalizedReactionRecurrence.Energy
import PParabolic.Equation.Weak.TruncatedEnergySteps
import PParabolic.Regularity.Moser.Cutoff.Measures
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped ENNReal NNReal
namespace Wiener.Resolutivity.Regularity

private theorem dr8_step3_cylinder_univ {n : ℕ}
    (D : Set (PParabolic.Space n)) (a b : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b Set.univ =
      volume D * ENNReal.ofReal (b-a) := by
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, ← Set.univ_prod_univ, Measure.prod_prod,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ, Real.volume_Ioo]

private theorem dr8_step3_cube_measure {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : 0 < r) :
    volume {x : PParabolic.Space n | ∀ i, |x i| < r} = ENNReal.ofReal ((2*r)^n) := by
  have hset : {x : PParabolic.Space n | ∀ i, |x i| < r} = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r (0 : PParabolic.Space n) := by
    ext x
    simp [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube, sub_zero]
  have hball : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r (0 : PParabolic.Space n) = Metric.ball (0 : PParabolic.Space n) r :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn hr (0 : PParabolic.Space n)
  have hfinite : volume {x : PParabolic.Space n | ∀ i, |x i| < r} < ⊤ := by
    rw [hset, hball]
    exact Metric.isBounded_ball.measure_lt_top
  rw [← ENNReal.ofReal_toReal hfinite.ne, PParabolic.Regularity.Internal.dr6_1_cube_volume hr]

private theorem dr8_step3_volume_ratio {n : ℕ} (hn : 1 ≤ n)
    (τ H : ℝ) (hH : 0 < H) :
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        {x : PParabolic.Space n | ∀ i, |x i| < 16} τ (τ+2*H) Set.univ =
      ENNReal.ofReal ((2:ℝ)^(n+1)) *
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Metric.ball (0:PParabolic.Space n) 8)
          (τ+H) (τ+2*H) Set.univ := by
  have hcube16 := dr8_step3_cube_measure hn (r := (16:ℝ)) (by norm_num)
  have hcube8 := dr8_step3_cube_measure hn (r := (8:ℝ)) (by norm_num)
  have hset8 : {x : PParabolic.Space n | ∀ i, |x i| < (8:ℝ)} = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0 : PParabolic.Space n) := by
    ext x
    simp [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube, sub_zero]
  have hball8 : {x : PParabolic.Space n | ∀ i, |x i| < (8:ℝ)} = Metric.ball (0:PParabolic.Space n) 8 := by
    rw [hset8]
    exact PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (r := (8:ℝ)) (by norm_num) (0:PParabolic.Space n)
  have hcube8ball : volume (Metric.ball (0:PParabolic.Space n) 8) = ENNReal.ofReal ((16:ℝ)^n) := by
    rw [← hball8, hcube8]
    congr 1
    norm_num
  rw [dr8_step3_cylinder_univ, dr8_step3_cylinder_univ, hcube16,
    hcube8ball]
  have hlen₁ : τ + 2*H - τ = 2*H := by ring
  have hlen₂ : τ + 2*H - (τ+H) = H := by ring
  rw [hlen₁, hlen₂]
  have hHnn : 0 ≤ H := le_of_lt hH
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [mul_pow, pow_succ]
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^n),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^n)]
  ac_rfl

private theorem dr8_step3_cutoff_support {n : ℕ} (p : PParabolic.Exponent)
    (hn : 1 ≤ n) (τ H : ℝ) (hH : 0 < H) :
    let χ : PParabolic.Space n → ℝ :=
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp (0 : PParabolic.Space n) 8 15
    let θ : ℝ → ℝ := fun t =>
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp ((t-τ)/H)
    let ζ : PParabolic.Space n × ℝ → ℝ := fun z => χ z.1 * θ z.2
    Function.support χ ⊆ Metric.ball (0 : PParabolic.Space n) 16 ∧
    tsupport χ ⊆ Metric.ball (0 : PParabolic.Space n) 16 ∧
    (∀ t, HasCompactSupport (fun x : PParabolic.Space n => ζ (x,t)) ∧
      tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆ Metric.ball (0 : PParabolic.Space n) 16) := by
  dsimp only
  let χ : PParabolic.Space n → ℝ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp (0 : PParabolic.Space n) 8 15
  let θ : ℝ → ℝ := fun t =>
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp ((t-τ)/H)
  let ζ : PParabolic.Space n × ℝ → ℝ := fun z => χ z.1 * θ z.2
  have hcut := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_ramp_cutoff_facts p hn τ H hH
  rcases hcut with ⟨_,_,_,_,_,hζcompact,_,_,_,_,_,_,_,_⟩
  have hcutX := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_ramp_facts
    p (0 : PParabolic.Space n) 0 8 15 0 1 (by norm_num) (by norm_num) (by norm_num)
  rcases hcutX with ⟨_,_,hzero,_,_,_,_,_,_,_,_,_⟩
  have hsuppX : Function.support χ ⊆ Metric.ball (0 : PParabolic.Space n) 15 := by
    intro x hx
    apply Metric.mem_ball.mpr
    by_contra hnot
    exact hx (hzero x (le_of_not_gt hnot))
  constructor
  · exact hsuppX.trans (Metric.ball_subset_ball (by norm_num))
  · constructor
    · have hclosedX : tsupport χ ⊆ Metric.closedBall (0:PParabolic.Space n) 15 := by
        change closure (Function.support χ) ⊆ _
        apply closure_minimal ?_ Metric.isClosed_closedBall
        exact hsuppX.trans Metric.ball_subset_closedBall
      exact hclosedX.trans (Metric.closedBall_subset_ball (by norm_num))
    · intro t
      constructor
      · exact hζcompact t
      · have hsuppProduct :
          Function.support (fun x : PParabolic.Space n => χ x * θ t) ⊆ Function.support χ := by
          intro x hx
          exact (mul_ne_zero_iff.mp hx).1
        have hclosed :
            tsupport (fun x : PParabolic.Space n => χ x * θ t) ⊆ Metric.closedBall (0:PParabolic.Space n) 15 := by
          change closure (Function.support (fun x : PParabolic.Space n => χ x * θ t)) ⊆ _
          apply closure_minimal ?_ Metric.isClosed_closedBall
          exact hsuppProduct.trans (hsuppX.trans Metric.ball_subset_closedBall)
        calc
          tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆ Metric.closedBall (0:PParabolic.Space n) 15 := by
            simpa [ζ] using hclosed
          _ ⊆ Metric.ball (0:PParabolic.Space n) 16 := Metric.closedBall_subset_ball (by norm_num)

private theorem dr8_step3_cutoff_derivative_bounds {n : ℕ} (p : PParabolic.Exponent)
    (hn : 1 ≤ n) (τ H : ℝ) (hH : 0 < H) :
    let χ : PParabolic.Space n → ℝ :=
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp (0 : PParabolic.Space n) 8 15
    let θ : ℝ → ℝ := fun t =>
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp ((t-τ)/H)
    let ζ : PParabolic.Space n × ℝ → ℝ := fun z => χ z.1 * θ z.2
    ∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ (n:ℝ)/7 ∧
      |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ 1/H := by
  dsimp only
  let χ : PParabolic.Space n → ℝ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp (0 : PParabolic.Space n) 8 15
  let θ : ℝ → ℝ := fun t =>
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp ((t-τ)/H)
  let ζ : PParabolic.Space n × ℝ → ℝ := fun z => χ z.1 * θ z.2
  let Lx : NNReal := Real.toNNReal (1/((15:ℝ)-8))
  let Lt : NNReal := Real.toNNReal (1/H)
  have hfacts := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_ramp_cutoff_facts p hn τ H hH
  rcases hfacts with ⟨hχlip,hχrange,_,_,_,_,hθlip,hθrange,_,_,_,_,_,_⟩
  have hLx : (Lx:ℝ) = 1/7 := by
    dsimp [Lx]
    norm_num
  have hLt : (Lt:ℝ) = 1/H := by
    dsimp [Lt]
    exact Real.coe_toNNReal _ (by positivity)
  have hspace : ∀ t, LipschitzWith Lx (fun x : PParabolic.Space n => ζ (x,t)) := by
    intro t
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hχdist : |χ x-χ y| ≤ (Lx:ℝ)*dist x y := by
      simpa only [Real.dist_eq] using hχlip.dist_le_mul x y
    have hθabs : |θ t| ≤ 1 := by
      rcases hθrange t with ⟨hθ0,hθ1⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    change |χ x*θ t-χ y*θ t| ≤ (Lx:ℝ)*dist x y
    rw [show χ x*θ t-χ y*θ t = (χ x-χ y)*θ t by ring, abs_mul]
    calc
      abs (χ x-χ y)*abs (θ t) ≤ ((Lx:ℝ)*dist x y)*1 := by
        exact mul_le_mul hχdist hθabs (abs_nonneg _) (by positivity)
      _ = (Lx:ℝ)*dist x y := by ring
  have htime : ∀ x, LipschitzWith Lt (fun t : ℝ => ζ (x,t)) := by
    intro x
    apply LipschitzWith.of_dist_le_mul
    intro s t
    have hχabs : |χ x| ≤ 1 := by
      rcases hχrange x with ⟨hχ0,hχ1⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hθdist : |θ s-θ t| ≤ (Lt:ℝ)*dist s t := by
      simpa only [Real.dist_eq] using hθlip.dist_le_mul s t
    change |χ x*θ s-χ x*θ t| ≤ (Lt:ℝ)*dist s t
    rw [show χ x*θ s-χ x*θ t = χ x*(θ s-θ t) by ring, abs_mul]
    calc
      abs (χ x)*abs (θ s-θ t) ≤ 1*((Lt:ℝ)*dist s t) := by
        exact mul_le_mul hχabs hθdist (abs_nonneg _) (by positivity)
      _ = (Lt:ℝ)*dist s t := by ring
  have hpartial := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_slice_derivative_bounds ζ Lx Lt hspace htime
  intro z
  rcases hpartial z with ⟨hgrad,htime⟩
  constructor
  · rw [hLx] at hgrad
    simpa [ζ, χ, θ, div_eq_mul_inv] using hgrad
  · rw [hLt] at htime
    simpa [ζ, χ, θ, div_eq_mul_inv] using htime

private theorem dr8_step3_static_spatial_gradient {n : ℕ}
    (χ : PParabolic.Space n → ℝ) (Lx : ℝ≥0)
    (hχlip : LipschitzWith Lx χ) :
    ∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
      (fun z : PParabolic.Space n × ℝ => χ z.1) z‖ ≤ (n:ℝ)*Lx := by
  let f : PParabolic.Space n × ℝ → ℝ := fun z => χ z.1
  have hspace : ∀ t, LipschitzWith Lx (fun x : PParabolic.Space n => f (x,t)) := by
    intro t
    simpa [f] using hχlip
  have htime : ∀ x, LipschitzWith (0:ℝ≥0) (fun t : ℝ => f (x,t)) := by
    intro x
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simp [f]
  have hpartial := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_slice_derivative_bounds f Lx 0 hspace htime
  intro z
  exact (hpartial z).1

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_step3_claim1 {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp1 : 1 < p.val) (hp2 : p.val < 2)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ Cenergy : ℝ, 0 < Cenergy ∧
    ∀ (ell : ℝ), 0 < ell →
    ∀ (M ρ : ℝ), 0 < M → 0 < ρ →
    ∀ (s : ℝ) (y : PParabolic.Space n) (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
    ∀ (u : PParabolic.Space n × ℝ → ℝ),
      PParabolic.IsWeakSupersolution p U u →
      let a : ℝ := 2-p.val
      let T : ℝ := δ*M^a*ρ^p.val
      closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y) ×ˢ Icc s (s+T) ⊆ U →
      (∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Ioo s (s+T)), 0 ≤ u z) →
      ∃ Gsrc : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.IsWeakSupersolutionWith p U u Gsrc ∧
        let Ω : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
        let v : PParabolic.Space n × ℝ → ℝ := fun z =>
          M⁻¹*Real.exp (z.2/a)*u
            (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
        let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
          (ρ*(M⁻¹*Real.exp (z.2/a))) •
            Gsrc (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ Ioi (0:ℝ)) v g ∧
        ∀ (τ0 : ℝ), 0 < τ0 →
          let a : ℝ := 2-p.val
          let k0 : ℝ := ell*Real.exp (τ0/a)
          let H : ℝ := k0^a
          let t0 : ℝ := τ0+H
          let t1 : ℝ := τ0+2*H
          let D16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
          let D8 : Set (PParabolic.Space n) := Metric.ball (0:PParabolic.Space n) 8
          let χ : PParabolic.Space n → ℝ :=
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp (0:PParabolic.Space n) 8 15
          let θ : ℝ → ℝ := fun t =>
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp ((t-τ0)/H)
          let ζ : PParabolic.Space n × ℝ → ℝ := fun z => χ z.1*θ z.2
          let Lx : ℝ≥0 := Real.toNNReal (1/((15:ℝ)-8))
          let Lt : ℝ≥0 := Real.toNNReal (1/H)
          (LipschitzWith Lx χ ∧
            (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
            (∀ x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n), χ x = 1) ∧
            HasCompactSupport χ ∧ Function.support χ ⊆ D16 ∧
            tsupport χ ⊆ D16 ∧ LipschitzWith Lt θ ∧
            (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧
            θ τ0 = 0 ∧ θ (τ0+H) = 1 ∧
            (∀ t, |deriv θ t| ≤ 1/H) ∧
            LipschitzWith (Lx+Lt) ζ ∧
            (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧
            (∀ x, ζ (x,τ0) = 0) ∧
            (∀ t, HasCompactSupport (fun x : PParabolic.Space n => ζ (x,t)) ∧
              tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆ D16) ∧
            (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                (fun z : PParabolic.Space n × ℝ => χ z.1) z‖ ≤ (n:ℝ)/7) ∧
            (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ (n:ℝ)/7 ∧
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ 1/H)) ∧
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D16 τ0 t1 Set.univ =
            ENNReal.ofReal ((2:ℝ)^(n+1)) *
              PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1 Set.univ ∧
          ∀ j : ℕ,
            let kj : ℝ := k0/(2:ℝ)^j
            let W : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-v z) 0
            let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
              if v z < kj then -g z else 0
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D8 t0 t1 W GW ∧
            (∫⁻ z, ENNReal.ofReal (‖GW z‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1) ≤
              ENNReal.ofReal (Cenergy*kj^p.val) *
                PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1 Set.univ := by
  obtain ⟨Cp,hCp,hparent⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr89_parent p hp2
  let Cgrad : ℝ := (n:ℝ)/7
  let Cenergy : ℝ := (Cp/δ)*(δ*Cgrad^p.val+1)*(2:ℝ)^(n+1)
  have hCgrad : 0 ≤ Cgrad := by positivity
  have hCenergy : 0 < Cenergy := by
    dsimp [Cenergy]
    positivity
  refine ⟨Cenergy,hCenergy,?_⟩
  intro ell hell M ρ hM hρ s y U hU u hu a T hcover hnonneg
  have hVU :
      {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*ρ} ×ˢ Ioo s (s+T) ⊆ U := by
    intro z hz
    apply hcover
    refine ⟨?_,⟨hz.2.1.le,hz.2.2.le⟩⟩
    exact subset_closure (by simpa [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube] using hz.1)
  have htransform := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr85_logarithmic_change_of_variables
    hn p hp1 hp2 M ρ δ hM hρ hδ y s U hU u hu hVU
  rcases htransform with ⟨Gsrc,hsrc,hraw,hgradient,hweak,hpositive⟩
  have hnonnegSource :
      ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i-y i| < 16*ρ} ×ˢ Ioo s (s+T)),
        0 ≤ u z := by
    simpa only [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube] using hnonneg
  have hpositiveV := hpositive hnonnegSource
  refine ⟨Gsrc,hsrc,hraw,?_⟩
  intro τ0 hτ0
  dsimp only
  let aWin : ℝ := 2-p.val
  let k0 : ℝ := ell*Real.exp (τ0/aWin)
  let H : ℝ := k0^aWin
  let t0 : ℝ := τ0+H
  let t1 : ℝ := τ0+2*H
  let D16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  let D8 : Set (PParabolic.Space n) := Metric.ball (0:PParabolic.Space n) 8
  let χ : PParabolic.Space n → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp (0:PParabolic.Space n) 8 15
  let θ : ℝ → ℝ := fun t => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp ((t-τ0)/H)
  let ζ : PParabolic.Space n × ℝ → ℝ := fun z => χ z.1*θ z.2
  let Lx : ℝ≥0 := Real.toNNReal (1/((15:ℝ)-8))
  let Lt : ℝ≥0 := Real.toNNReal (1/H)
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    M⁻¹*Real.exp (z.2/aWin)*u (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
  let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    (ρ*(M⁻¹*Real.exp (z.2/aWin))) •
      Gsrc (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
  have ha : 0 < aWin := by dsimp [aWin]; linarith
  have hk0 : 0 < k0 := by dsimp [k0]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have ht01 : t0 < t1 := by dsimp [t0,t1]; linarith
  have hball16 : Metric.ball (0:PParabolic.Space n) 16 = D16 := by
    rw [← PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (r := (16:ℝ)) (by norm_num) (0:PParabolic.Space n)]
    ext x
    simp [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube, D16, sub_zero]
  have hball8 : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n) = D8 :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (r := (8:ℝ)) (by norm_num) (0:PParabolic.Space n)
  have hratio := Wiener.Resolutivity.Regularity.dr8_step3_volume_ratio hn τ0 H hH
  have hvolume : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D16 τ0 t1 Set.univ =
      ENNReal.ofReal ((2:ℝ)^(n+1)) *
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1 Set.univ := by
    simpa [D16,D8,t0,t1] using hratio
  have hcutFacts := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_ramp_cutoff_facts p hn τ0 H hH
  rcases hcutFacts with ⟨hχlip,hχrange,hχplateau,hχcompact,hζclosure,
    hζcompact,hθlip,hθrange,hθbottom,hθone,hθderiv,hζlip,hζrange,hζbottom⟩
  have hcutSupport := Wiener.Resolutivity.Regularity.dr8_step3_cutoff_support p hn τ0 H hH
  rcases hcutSupport with ⟨hχsupport,hχtsupport,hζsupport⟩
  have hcutDerivative := Wiener.Resolutivity.Regularity.dr8_step3_cutoff_derivative_bounds p hn τ0 H hH
  have hχsupportD : Function.support χ ⊆ D16 := by
    simpa only [← hball16] using hχsupport
  have hχtsupportD : tsupport χ ⊆ D16 := by
    simpa only [← hball16] using hχtsupport
  have hζsupportD : ∀ t, HasCompactSupport (fun x : PParabolic.Space n => ζ (x,t)) ∧
      tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆ D16 := by
    intro t
    rcases hζsupport t with ⟨hc,hs⟩
    exact ⟨hc,by simpa only [← hball16] using hs⟩
  have hcutout :
      LipschitzWith Lx χ ∧
        (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
        (∀ x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n), χ x = 1) ∧
        HasCompactSupport χ ∧ Function.support χ ⊆ D16 ∧
        tsupport χ ⊆ D16 ∧ LipschitzWith Lt θ ∧
        (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧
        θ τ0 = 0 ∧ θ (τ0+H) = 1 ∧
        (∀ t, |deriv θ t| ≤ 1/H) ∧
        LipschitzWith (Lx+Lt) ζ ∧
        (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧
        (∀ x, ζ (x,τ0) = 0) ∧
        (∀ t, HasCompactSupport (fun x : PParabolic.Space n => ζ (x,t)) ∧
          tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆ D16) ∧
        (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (fun z : PParabolic.Space n × ℝ => χ z.1) z‖ ≤ (n:ℝ)/7) ∧
        (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ (n:ℝ)/7 ∧
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ 1/H) := by
    have hLx : (Lx:ℝ) = 1/7 := by dsimp [Lx]; norm_num
    have hχgrad : ∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (fun z : PParabolic.Space n × ℝ => χ z.1) z‖ ≤ (n:ℝ)/7 := by
      simpa [hLx,div_eq_mul_inv] using
        Wiener.Resolutivity.Regularity.dr8_step3_static_spatial_gradient χ Lx hχlip
    refine ⟨hχlip,hχrange,hχplateau,hχcompact,hχsupportD,hχtsupportD,
      hθlip,hθrange,hθbottom,hθone,hθderiv,hζlip,hζrange,hζbottom,
      hζsupportD,hχgrad,?_⟩
    simpa [χ,θ,ζ,Lx,Lt,div_eq_mul_inv] using hcutDerivative
  have hBigSubset : D16 ×ˢ Ioo τ0 t1 ⊆
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioi (0:ℝ)) := by
    intro z hz
    exact ⟨hz.1,lt_trans hτ0 hz.2.1⟩
  have hrawBig₀ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_raw_energy_restrict_open hBigSubset hraw
  have hrawBig : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 16} ×ˢ Ioo τ0 t1) v g := by
    simpa [D16, v, g, Pi.zero_apply, sub_zero] using hrawBig₀
  have hweakBig₀ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_positive_reaction_restrict_open p δ aWin⁻¹ hBigSubset hweak
  have hweakBig : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 16} ×ˢ Ioo τ0 t1),
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z,
        (-v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (g z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          aWin⁻¹*v z*(φ : PParabolic.Space n × ℝ → ℝ) z)
        ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 16} ×ˢ Ioo τ0 t1) := by
    simpa [D16, v, g, Pi.zero_apply, sub_zero] using hweakBig₀
  have hnonnegBig₀ : ∀ᵐ z ∂volume.restrict (D16 ×ˢ Ioo τ0 t1), 0 ≤ v z := by
    have hpos : ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioi (0:ℝ)), 0 ≤ v z := by
      simpa only [D16] using hpositiveV
    exact hpos.filter_mono (ae_mono (Measure.restrict_mono hBigSubset le_rfl))
  have hnonnegBig : ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 16} ×ˢ Ioo τ0 t1), 0 ≤ v z := by
    simpa [D16, v, Pi.zero_apply, sub_zero] using hnonnegBig₀
  have hζbottom' : ∀ x, ζ (x,τ0) = 0 := hζbottom
  refine ⟨hcutout,hvolume,?_⟩
  intro j
  let kj : ℝ := k0/(2:ℝ)^j
  let W : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-v z) 0
  let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if v z < kj then -g z else 0
  have hpow : 1 ≤ (2:ℝ)^j := by
    exact one_le_pow₀ (by norm_num)
  have hk : 0 < kj := by
    dsimp [kj]
    positivity
  have hkk : kj ≤ k0 := by
    dsimp [kj]
    exact div_le_self hk0.le hpow
  have hrawW : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioi (0:ℝ)) W GW := by
    simpa only [W,GW] using hraw.lower_positivePart kj
  have hclosureD8 : closure D8 ⊆ Metric.closedBall (0:PParabolic.Space n) 8 := by
    simpa only [D8] using Metric.closure_ball_subset_closedBall
  have hclosureCompact : IsCompact (closure D8) := by
    exact (isCompact_closedBall (0:PParabolic.Space n) 8).of_isClosed_subset
      isClosed_closure hclosureD8
  have hclosureΩ : closure D8 ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 16} := by
    have hclosedball : Metric.closedBall (0:PParabolic.Space n) 8 ⊆ Metric.ball (0:PParabolic.Space n) 16 :=
      Metric.closedBall_subset_ball (by norm_num)
    have hcoord : Metric.ball (0:PParabolic.Space n) 16 ⊆
        {x : PParabolic.Space n | ∀ i, |x i| < 16} := by
      rw [← PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (r := (16:ℝ)) (by norm_num) (0:PParabolic.Space n)]
      intro x hx
      simpa [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube, sub_zero] using hx
    exact hclosureD8.trans (hclosedball.trans hcoord)
  have ht0pos : 0 < t0 := by dsimp [t0]; linarith [hτ0,hH]
  have hτ0t0 : τ0 < t0 := by dsimp [t0]; linarith
  have hclosureTime : closure D8 ×ˢ Icc t0 t1 ⊆
      {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioi (0:ℝ) := by
    intro z hz
    exact ⟨hclosureΩ hz.1,
      Set.mem_Ioi.mpr (lt_trans hτ0 (lt_of_lt_of_le hτ0t0 hz.2.1))⟩
  have hWenergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D8 t0 t1 W GW := by
    exact hrawW.2.2 D8 Metric.isOpen_ball hclosureCompact t0 t1 ht01 hclosureTime
  have hcutoffSupport₀ : ∀ t ∈ Icc τ0 t1,
      tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i| < 16} := by
    intro t ht
    exact (hζsupportD t).2.trans subset_closure
  have hcutoffSupport : ∀ t ∈ Icc τ0 t1,
      tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 16} := by
    simpa [Pi.zero_apply, sub_zero] using hcutoffSupport₀
  have hparentApplied := hparent n hn 16 (0:PParabolic.Space n) τ0 t1 δ aWin⁻¹
    (by norm_num) (by dsimp [t0,t1]; linarith) hδ (by positivity)
    v g hrawBig hnonnegBig hweakBig kj hk ζ (Lx+Lt) hζlip hζrange
    hcutoffSupport hζbottom'
  rcases hparentApplied with ⟨hparentGradient,hparentEnergy⟩
  let Dbig : Set (PParabolic.Space n) :=
    {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 16}
  let Q : Set (PParabolic.Space n × ℝ) := D8 ×ˢ Ioo t0 t1
  let B : Set (PParabolic.Space n × ℝ) := Dbig ×ˢ Ioo τ0 t1
  let Iweighted : ℝ≥0∞ :=
    ∫⁻ z, ENNReal.ofReal (ζ z^2*‖GW z‖^p.val)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dbig τ0 t1
  let Ierror : ℝ≥0∞ :=
    ∫⁻ z, ENNReal.ofReal
      (δ*(max (kj-v z) 0)^p.val*ζ z^(2-p.val)*
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
        (max (kj-v z) 0)^2*ζ z*
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dbig τ0 t1
  have hnonnegCyl : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dbig τ0 t1,
      0 ≤ v z := by
    rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
    change ∀ᵐ z ∂volume.restrict (Dbig ×ˢ Ioo τ0 t1), 0 ≤ v z
    simpa [Dbig,D16,Pi.zero_apply,sub_zero] using hnonnegBig
  have hHscale : H = k0^(2-p.val) := by
    dsimp [H,aWin]
  have hgradζ : ∀ z,
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ Cgrad := by
    intro z
    simpa [Cgrad] using (hcutDerivative z).1
  have htimeζ : ∀ z,
      |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ 1/H := by
    intro z
    exact (hcutDerivative z).2
  have herror := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_integrated_cutoff_error p hp2 kj k0 H δ Cgrad
    hk hk0 hHscale hkk hδ hCgrad v ζ Dbig τ0 t1 hnonnegCyl
    hζrange hgradζ htimeζ
  have hparentDrop : ENNReal.ofReal δ*Iweighted ≤ ENNReal.ofReal Cp*Ierror := by
    calc
      ENNReal.ofReal δ*Iweighted = 0 + ENNReal.ofReal δ*Iweighted := by simp
      _ ≤ essSup (fun t => ∫⁻ x in
            {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 16},
              ENNReal.ofReal (ζ (x,t)^2*W (x,t)^2))
            (volume.restrict (Ioo τ0 t1)) + ENNReal.ofReal δ*Iweighted := by
        have hsupNonneg : (0:ENNReal) ≤ essSup (fun t =>
            ∫⁻ x in {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 16},
              ENNReal.ofReal (ζ (x,t)^2*W (x,t)^2))
            (volume.restrict (Ioo τ0 t1)) := bot_le
        exact add_le_add_left hsupNonneg (ENNReal.ofReal δ*Iweighted)
      _ ≤ ENNReal.ofReal Cp*Ierror := by
        simpa [Dbig,Iweighted,Ierror,W,GW,Pi.zero_apply,sub_zero] using hparentEnergy
  have herrorBound : Ierror ≤
      ENNReal.ofReal ((δ*Cgrad^p.val+1)*kj^p.val) *
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dbig τ0 t1 Set.univ := by
    simpa [Dbig,Ierror] using herror
  have henergyBig : ENNReal.ofReal δ*Iweighted ≤
      ENNReal.ofReal Cp *
        (ENNReal.ofReal ((δ*Cgrad^p.val+1)*kj^p.val) *
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dbig τ0 t1 Set.univ) := by
    exact le_trans hparentDrop
      (by gcongr)
  have hvolumeBig :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dbig τ0 t1 Set.univ =
        ENNReal.ofReal ((2:ℝ)^(n+1)) *
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1 Set.univ := by
    simpa [Dbig,D16,Pi.zero_apply,sub_zero] using hvolume
  have hD8sub : D8 ⊆ D16 := by
    intro x hx
    have hx8 : x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n) := by rw [hball8]; exact hx
    intro i
    have hxi : |x i| < 8 := by simpa [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube,Pi.zero_apply,sub_zero] using hx8 i
    exact lt_trans hxi (by norm_num)
  have hD8subBig : D8 ⊆ Dbig := by
    intro x hx
    have hx16 := hD8sub hx
    simpa [Dbig,D16,Pi.zero_apply,sub_zero] using hx16
  have hQsub : Q ⊆ B := by
    intro z hz
    exact ⟨hD8subBig hz.1,⟨lt_trans hτ0t0 hz.2.1,hz.2.2⟩⟩
  have hθone : ∀ t ∈ Ioo t0 t1, θ t = 1 := by
    intro t ht
    have htlo : τ0+H < t := by simpa [t0] using ht.1
    have hHle : H ≤ t-τ0 := by linarith
    have hHle' : (1:ℝ)*H ≤ t-τ0 := by simpa using hHle
    have harg : 1 ≤ (t-τ0)/H := (le_div_iff₀ hH).2 hHle'
    change PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp ((t-τ0)/H) = 1
    simp [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp, harg]
  have hχone : ∀ x ∈ D8, χ x = 1 := by
    intro x hx
    have hx8 : x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n) := by rw [hball8]; exact hx
    exact hχplateau x hx8
  have hζoneQ : ∀ z ∈ Q, ζ z = 1 := by
    intro z hz
    have hχz := hχone z.1 hz.1
    have hθz := hθone z.2 hz.2
    change χ z.1*θ z.2 = 1
    rw [hχz,hθz]
    norm_num
  have hQmeas : MeasurableSet Q := by
    exact Metric.isOpen_ball.prod isOpen_Ioo |>.measurableSet
  have hsmallEq :
      (∫⁻ z, ENNReal.ofReal (‖GW z‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1) =
      ∫⁻ z, ENNReal.ofReal (ζ z^2*‖GW z‖^p.val)
        ∂volume.restrict Q := by
    rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    rw [hζoneQ z hz]
    simp
  have hsmallLe :
      (∫⁻ z, ENNReal.ofReal (ζ z^2*‖GW z‖^p.val)
        ∂volume.restrict Q) ≤ Iweighted := by
    calc
      (∫⁻ z, ENNReal.ofReal (ζ z^2*‖GW z‖^p.val)
          ∂volume.restrict Q) =
        ∫⁻ z in Q, ENNReal.ofReal (ζ z^2*‖GW z‖^p.val) ∂volume := rfl
      _ ≤ ∫⁻ z in B, ENNReal.ofReal (ζ z^2*‖GW z‖^p.val) ∂volume :=
        lintegral_mono_set hQsub
      _ = Iweighted := by
        change (∫⁻ z, ENNReal.ofReal (ζ z^2*‖GW z‖^p.val)
          ∂volume.restrict (Dbig ×ˢ Ioo τ0 t1)) = Iweighted
        dsimp only [Iweighted]
        rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict Dbig τ0 t1]
        rfl
  have hsmallEnergy := hsmallEq.trans_le hsmallLe
  have hcoeffReal :
      Cp*((δ*Cgrad^p.val+1)*kj^p.val)*(2:ℝ)^(n+1) =
        δ*(Cenergy*kj^p.val) := by
    dsimp [Cenergy]
    field_simp [ne_of_gt hδ]
  have hcoeffENN :
      ENNReal.ofReal Cp *
        (ENNReal.ofReal ((δ*Cgrad^p.val+1)*kj^p.val) *
          ENNReal.ofReal ((2:ℝ)^(n+1))) =
        ENNReal.ofReal δ*ENNReal.ofReal (Cenergy*kj^p.val) := by
    have hcoeffReal' :
        Cp * (((δ*Cgrad^p.val+1)*kj^p.val)*(2:ℝ)^(n+1)) =
          δ*(Cenergy*kj^p.val) := by
      convert hcoeffReal using 1; ring
    have hleft :
        ENNReal.ofReal Cp *
          (ENNReal.ofReal ((δ*Cgrad^p.val+1)*kj^p.val) *
            ENNReal.ofReal ((2:ℝ)^(n+1))) =
          ENNReal.ofReal
            (Cp * (((δ*Cgrad^p.val+1)*kj^p.val)*(2:ℝ)^(n+1))) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (δ*Cgrad^p.val+1)*kj^p.val),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ Cp)]
    have hright : ENNReal.ofReal δ*ENNReal.ofReal (Cenergy*kj^p.val) =
        ENNReal.ofReal (δ*(Cenergy*kj^p.val)) := by
      rw [← ENNReal.ofReal_mul hδ.le]
    calc
      _ = ENNReal.ofReal
          (Cp * (((δ*Cgrad^p.val+1)*kj^p.val)*(2:ℝ)^(n+1))) := hleft
      _ = ENNReal.ofReal (δ*(Cenergy*kj^p.val)) := by rw [hcoeffReal']
      _ = _ := hright.symm
  have hcancelled :
      ENNReal.ofReal δ *
        (∫⁻ z, ENNReal.ofReal (‖GW z‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1) ≤
      ENNReal.ofReal δ *
        (ENNReal.ofReal (Cenergy*kj^p.val) *
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1 Set.univ) := by
    have hmulSmall : ENNReal.ofReal δ *
        (∫⁻ z, ENNReal.ofReal (‖GW z‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1) ≤
        ENNReal.ofReal δ * Iweighted := by gcongr
    have henergyCompare :
        ENNReal.ofReal Cp *
            (ENNReal.ofReal ((δ*Cgrad^p.val+1)*kj^p.val) *
              PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dbig τ0 t1 Set.univ) =
          ENNReal.ofReal δ *
            (ENNReal.ofReal (Cenergy*kj^p.val) *
              PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1 Set.univ) := by
      rw [hvolumeBig]
      calc
        _ = (ENNReal.ofReal Cp *
              (ENNReal.ofReal ((δ*Cgrad^p.val+1)*kj^p.val) *
                ENNReal.ofReal ((2:ℝ)^(n+1)))) *
              PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1 Set.univ := by ac_rfl
        _ = (ENNReal.ofReal δ*ENNReal.ofReal (Cenergy*kj^p.val)) *
              PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1 Set.univ := by
          exact congrArg (fun q : ENNReal => q *
            PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1 Set.univ) hcoeffENN
        _ = ENNReal.ofReal δ *
              (ENNReal.ofReal (Cenergy*kj^p.val) *
                PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1 Set.univ) := by ac_rfl
    exact le_trans hmulSmall (le_trans henergyBig henergyCompare.le)
  have hδzero : ENNReal.ofReal δ ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr hδ)
  have hδtop : ENNReal.ofReal δ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcancelled' :
      (∫⁻ z, ENNReal.ofReal (‖GW z‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1) * ENNReal.ofReal δ ≤
      (ENNReal.ofReal (Cenergy*kj^p.val) *
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1 Set.univ) * ENNReal.ofReal δ := by
    simpa [mul_comm] using hcancelled
  have hQenergy := (ENNReal.mul_le_mul_iff_left hδzero hδtop).1 hcancelled'
  exact ⟨hWenergy,hQenergy⟩

end Wiener.Resolutivity.Regularity
