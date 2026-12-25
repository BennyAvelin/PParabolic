/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Regularity.Continuity.PerronLegacy.CutoffPair
public import PParabolic.Equation.Scaling.Definitions
public import PParabolic.Equation.Scaling.Geometry
import PParabolic.Equation.Weak.TruncatedEnergy
import PParabolic.Equation.Scaling.Tests
import PParabolic.Equation.Scaling.Equation
import PParabolic.Regularity.Continuity.NormalizedReactionRecurrence.Cutoffs
import PParabolic.Regularity.Continuity.NormalizedReactionRecurrence.Energy
import PParabolic.Regularity.Degenerate.MeasureToPoint.NonlinearIteration
import PParabolic.Regularity.Degenerate.MeasureToPoint.CylinderGeometry
import PParabolic.Regularity.Continuity.ParabolicSobolevAllDimensions
import PParabolic.Regularity.Continuity.LowerLevelIterationRecurrence
import PParabolic.Regularity.Continuity.IntrinsicAffineEnergyTransport
import PParabolic.Regularity.Continuity.PiecewiseRawEnergyCarrier
import PParabolic.Regularity.Moser.Cutoff.Measures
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
open Wiener.LocalEnergy.Weak
open scoped NNReal ENNReal
namespace Wiener.Resolutivity.Regularity

private theorem dr810_normalized_raw_carrier {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (Ω : Set (PParabolic.Space n)) (hΩ : IsOpen Ω) (k h b : ℝ)
    (hk : 0 < k) (hh : h ∈ Set.Icc (Real.rpow k (2-p.val)/2) (Real.rpow k (2-p.val)))
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ Set.Ioo (b-h) b) v G)
    (hnonneg : ∀ᵐ z ∂volume.restrict (Ω ×ˢ Set.Ioo (b-h) b), 0 ≤ v z) :
    let σ := Real.rpow k (2-p.val)
    let θ := h/σ
    let I := Set.Ioo (-θ) 0
    θ ∈ Set.Icc (1/2:ℝ) 1 ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ I)
        (fun z => v (z.1,b+σ*z.2)/k)
        (fun z => (1/k) • G (z.1,b+σ*z.2)) ∧
      (∀ᵐ z ∂volume.restrict (Ω ×ˢ I),
        0 ≤ v (z.1,b+σ*z.2)/k) := by
  let σ : ℝ := Real.rpow k (2-p.val)
  let θ : ℝ := h/σ
  let I : Set ℝ := Set.Ioo (-θ) 0
  let J : Set ℝ := Set.Ioo (b-h) b
  let t : ℝ → ℝ := fun s => b+σ*s
  let dt : ℝ → ℝ := fun _ => σ
  let A : ℝ → ℝ := fun _ => 1/k
  let g : ℝ → ℝ := fun s => (s-b)/σ
  let dg : ℝ → ℝ := fun _ => 1/σ
  let U : Set (PParabolic.Space n × ℝ) := Ω ×ˢ J
  have hσ : 0 < σ := Real.rpow_pos_of_pos hk _
  have hσ' : 0 < Real.rpow k (2-p.val) := by simpa [σ] using hσ
  have hθ : θ ∈ Set.Icc (1/2:ℝ) 1 := by
    dsimp only [θ,σ]
    constructor
    · apply (le_div_iff₀ hσ).2
      nlinarith [hh.1]
    · exact (div_le_one hσ).2 hh.2
  have hI : IsOpen I := isOpen_Ioo
  have hJ : IsOpen J := isOpen_Ioo
  have hIbetween : ∀ x z y : ℝ, x ∈ I → y ∈ I → x ≤ z → z ≤ y → z ∈ I := by
    intro x z y hx hy hxz hzy
    exact ⟨lt_of_lt_of_le hx.1 hxz, lt_of_le_of_lt hzy hy.2⟩
  have hJbetween : ∀ x z y : ℝ, x ∈ J → y ∈ J → x ≤ z → z ≤ y → z ∈ J := by
    intro x z y hx hy hxz hzy
    exact ⟨lt_of_lt_of_le hx.1 hxz, lt_of_le_of_lt hzy hy.2⟩
  have htC1 : ContDiffOn ℝ 1 t I := by
    dsimp only [t]
    fun_prop
  have hgC1 : ContDiffOn ℝ 1 g J := by
    dsimp only [g]
    fun_prop
  have hgt : ∀ s ∈ I, g (t s) = s := by
    intro s hs
    dsimp only [g,t]
    field_simp
    ring
  have htg : ∀ s ∈ J, t (g s) = s := by
    intro s hs
    dsimp only [t,g]
    field_simp
    ring
  have hgder : ∀ s ∈ J, HasDerivAt g (dg s) s := by
    intro s hs
    dsimp only [g,dg]
    exact (hasDerivAt_id s).sub_const b |>.div_const σ
  have hdgcont : ContinuousOn dg J := by
    exact continuousOn_const
  have hJopen : IsOpen J := hJ
  have hdtcont : ContinuousOn dt I := by
    exact continuousOn_const
  have hAcont : ContinuousOn A I := by
    exact continuousOn_const
  have hgMem : ∀ s ∈ J, g s ∈ I := by
    intro s hs
    dsimp only [I,g,θ,σ]
    change b-h < s ∧ s < b at hs
    constructor
    · have hnum : -h < s-b := by linarith [hs.1]
      simpa only [neg_div] using div_lt_div_of_pos_right hnum hσ'
    · exact div_neg_of_neg_of_pos (by linarith [hs.2]) hσ'
  have htg' : ∀ s ∈ J, t (g s) = s := by
    intro s hs
    dsimp only [t,g]
    field_simp
    ring
  have htmono : StrictMonoOn t I := by
    intro x hx y hy hxy
    dsimp only [t]
    nlinarith [mul_lt_mul_of_pos_left hxy hσ]
  have htimage : t '' I = J := by
    ext s
    constructor
    · rintro ⟨τ,hτ,rfl⟩
      dsimp only [t,I,θ,σ] at hτ ⊢
      simp only [Set.mem_Ioo] at hτ
      constructor
      · have hτ' : (-h) / Real.rpow k (2-p.val) < τ := by
          simpa only [neg_div] using hτ.1
        have hh' := (div_lt_iff₀ hσ').1 hτ'
        nlinarith [hh']
      · have hh' := mul_lt_mul_of_pos_left hτ.2 hσ
        nlinarith [hh']
    · intro hs
      change b-h < s ∧ s < b at hs
      refine ⟨(s-b)/σ, ?_, ?_⟩
      · dsimp only [I,θ,σ]
        constructor
        · have hnum : -h < s-b := by linarith [hs.1]
          simpa only [neg_div] using div_lt_div_of_pos_right hnum hσ'
        · exact div_neg_of_neg_of_pos (by linarith [hs.2]) hσ'
      · dsimp only [t]
        field_simp [hσ.ne']
        ring
  have hU : U = (fun z : PParabolic.Space n × ℝ => (0 + (1:ℝ) • z.1,t z.2)) '' (Ω ×ˢ I) := by
    ext z
    constructor
    · rintro ⟨hzx,hzt⟩
      refine ⟨(z.1,g z.2), ⟨hzx,hgMem z.2 hzt⟩, ?_⟩
      apply Prod.ext
      · simp
      · exact htg' z.2 hzt
    · rintro ⟨w,hw,hwz⟩
      simp only [zero_add, one_smul] at hwz
      rcases Prod.mk.inj hwz with ⟨hxe,hte⟩
      change z.1 ∈ Ω ∧ z.2 ∈ J
      constructor
      · rw [← hxe]
        exact hw.1
      · rw [← hte]
        exact htimage ▸ Set.mem_image_of_mem t hw.2
  have hpiece : ∀ s ∈ I, I.piecewise t 0 s = t s := by
    intro s hs
    simp [hs]
  have htder : ∀ s ∈ I, HasDerivAt t (dt s) s := by
    intro s hs
    dsimp only [t,dt]
    simpa [mul_comm] using (hasDerivAt_id s).const_mul σ |>.const_add b
  have hdtpos : ∀ s ∈ I, 0 < dt s := by
    intro s hs
    exact hσ
  have hApos : ∀ s ∈ I, 0 < A s := by
    intro s hs
    dsimp only [A]
    exact one_div_pos.mpr hk
  have hraw' := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr813_raw_carrier (p := p) (Ω := Ω) (U := U) hΩ
    (0 : PParabolic.Space n) (ρ := (1:ℝ)) (by norm_num) I J hI hJbetween t dt A g dg
    htC1 hgC1 hgt htg hgder hdgcont hJopen hdtcont hAcont htmono htimage htder
    hdtpos hApos hU v G (by simpa [U,J] using hraw) hn hIbetween
  rcases hraw' with ⟨_,hcarrier,hpos⟩
  have hpos' := hpos (by simpa [U,J] using hnonneg)
  have hcarrier' : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ I)
      (fun z => v (z.1,b+σ*z.2)/k)
      (fun z => (1/k) • G (z.1,b+σ*z.2)) := by
    convert hcarrier using 1 <;> funext z <;> simp [A,t,div_eq_mul_inv,mul_comm]
  refine ⟨hθ, hcarrier', ?_⟩
  filter_upwards [hpos'] with z hz
  simpa [A,t,σ,div_eq_mul_inv, mul_comm] using hz

private theorem dr810_normalized_reaction_inequality {n : ℕ} (p : PParabolic.Exponent)
    (Ω : Set (PParabolic.Space n)) (k h b δ c : ℝ) (hk : 0 < k)
    (hδ : 0 < δ) (hc : 0 ≤ c)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hweak : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder Ω (b-h) b),
      (∀ z, 0 ≤ (ψ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z,
        -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ : PParabolic.Space n × ℝ → ℝ) z +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ : PParabolic.Space n × ℝ → ℝ) z) -
          c * v z * (ψ : PParabolic.Space n × ℝ → ℝ) z
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ω (b-h) b) :
    let σ := Real.rpow k (2-p.val)
    let θ := h/σ
    0 < δ ∧ 0 ≤ c*σ ∧
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder Ω (-θ) 0),
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z,
        -(PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 b 1 σ k v z) *
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ * inner ℝ
            (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 b 1 σ k G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          (c*σ) * PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 b 1 σ k v z *
            (φ : PParabolic.Space n × ℝ → ℝ) z
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ω (-θ) 0 := by
  let σ : ℝ := Real.rpow k (2-p.val)
  let θ : ℝ := h/σ
  let I : Set ℝ := Set.Ioo (-θ) 0
  let J : Set ℝ := Set.Ioo (b-h) b
  let Φ : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b 1 σ
  let ψfun : (PParabolic.Space n × ℝ → ℝ) → (PParabolic.Space n × ℝ → ℝ) :=
    PParabolic.Equation.LocalEnergy.Scaling.pushedTest 0 b 1 σ
  have hσ : 0 < σ := Real.rpow_pos_of_pos hk _
  have hbottom : (b-h-b)/σ = -θ := by
    dsimp only [θ]
    ring
  have htop : (b-b)/σ = 0 := by ring
  have hspace : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ⁻¹' Ω = Ω := by
    ext x
    simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
  have hIeq : PParabolic.Equation.LocalEnergy.Scaling.affineTime b σ ⁻¹' J = I := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv b hσ]
    simp only [Ioo, hbottom, htop, I]
  have hdom :
      PParabolic.spaceTimeCylinder (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ⁻¹' Ω)
        ((b-h-b)/σ) ((b-b)/σ) = PParabolic.spaceTimeCylinder Ω (-θ) 0 := by
    rw [hspace,hbottom,htop]
  have hscale : σ * k ^ (p.val-2) / (1:ℝ)^p.val = 1 := by
    have hpow : Real.rpow k (2-p.val) * Real.rpow k (p.val-2) = 1 := by
      have hneg : Real.rpow k (p.val-2) = (Real.rpow k (2-p.val))⁻¹ := by
        calc
          Real.rpow k (p.val-2) = Real.rpow k (-(2-p.val)) := by congr 1; ring
          _ = (Real.rpow k (2-p.val))⁻¹ := Real.rpow_neg hk.le _
      rw [hneg]
      exact mul_inv_cancel₀ (Real.rpow_pos_of_pos hk _).ne'
    dsimp only [σ]
    rw [Real.one_rpow, div_one]
    exact hpow
  dsimp only
  refine ⟨hδ, mul_nonneg hc hσ.le, ?_⟩
  intro φ hφ
  let φ₀ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ⁻¹' Ω)
        ((b-h-b)/σ) ((b-b)/σ)) :=
    ⟨φ.val, φ.property.1, φ.property.2.1, by
      simpa only [hdom] using φ.property.2.2⟩
  let ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder Ω (b-h) b) :=
    ⟨ψfun φ₀.val, PParabolic.Equation.Internal.LocalEnergy.Scaling.pushedTest_mem (0 : PParabolic.Space n) b
      (by norm_num : (0:ℝ) < 1) hσ Ω (b-h) b φ₀⟩
  have hφ₀val : φ₀.val = φ.val := by
    rfl
  have hψfun : ψ.val = ψfun φ₀.val := by rfl
  have hψval : ψ.val = ψfun φ.val := by simpa [hφ₀val] using hψfun
  have hψval' : ψ.val = PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b 1 σ φ.val := by
    simpa [ψfun] using hψval
  have hψnonneg : ∀ z, 0 ≤ (ψ : PParabolic.Space n × ℝ → ℝ) z := by
    intro z
    rw [hψval]
    exact hφ _
  have hsource := hweak ψ hψnonneg
  let fsrc : PParabolic.Space n × ℝ → ℝ := fun z =>
    -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ : PParabolic.Space n × ℝ → ℝ) z +
      δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ : PParabolic.Space n × ℝ → ℝ) z) -
      c * v z * (ψ : PParabolic.Space n × ℝ → ℝ) z
  let ftgt : PParabolic.Space n × ℝ → ℝ := fun z =>
    -(PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 b 1 σ k v z) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
      δ * inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 b 1 σ k G z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
      (c*σ) * PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 b 1 σ k v z *
        (φ : PParabolic.Space n × ℝ → ℝ) z
  have hpoint (z : PParabolic.Space n × ℝ) : ftgt z = (σ/k) * fsrc (Φ z) := by
    have hbase := PParabolic.Equation.Internal.LocalEnergy.Scaling.weakIntegrand_scaled p (0 : PParabolic.Space n) b
      (by norm_num : (0:ℝ)<1) hσ hk hscale v G
      (φ := φ.val) φ.property.1 z
    have hcoord : ((1:ℝ)⁻¹ • ((Φ z).1 - 0), ((Φ z).2-b)/σ) = z := by
      apply Prod.ext
      · simp [Φ, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
      · dsimp [Φ, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineTime]
        apply (div_eq_iff hσ.ne').2
        ring
    have htime : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val (Φ z) =
        σ⁻¹ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
      have ht := PParabolic.Equation.Internal.LocalEnergy.Scaling.testTimeDerivative_pushedTest (0 : PParabolic.Space n) b 1 σ
        φ.property.1 (Φ z)
      rw [← hψval', hcoord] at ht
      exact ht
    have hgrad : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val (Φ z) =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z := by
      have hg := PParabolic.Equation.Internal.LocalEnergy.Scaling.testSpatialGradient_pushedTest (0 : PParabolic.Space n) b 1 σ
        φ.property.1 (Φ z)
      rw [← hψval', hcoord] at hg
      simpa using hg
    have htest : (ψ : PParabolic.Space n × ℝ → ℝ) (Φ z) = φ.val z := by
      rw [hψval']
      change φ.val ((1:ℝ)⁻¹ • ((Φ z).1 - 0), ((Φ z).2-b)/σ) = φ.val z
      rw [hcoord]
    have hcoeff : (1/k)^(p.val-1) = σ/k := by
      have hscale' : σ * k^(p.val-2) = 1 := by
        simpa only [Real.one_rpow, div_one] using hscale
      have hpow : k^(p.val-1) = k^(p.val-2) * k := by
        calc
          k^(p.val-1) = k^((p.val-2)+1) := by congr 1; ring
          _ = k^(p.val-2) * k := by rw [Real.rpow_add hk, Real.rpow_one]
      calc
        (1/k)^(p.val-1) = (k^(p.val-1))⁻¹ := by
          rw [one_div, Real.inv_rpow hk.le]
        _ = (k^(p.val-2) * k)⁻¹ := by rw [hpow]
        _ = σ/k := by
          field_simp [hk.ne']
          nlinarith [hscale']
    have htimeTerm :
        -(PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 b 1 σ k v z) *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z =
        (σ/k) * (-v (Φ z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val (Φ z)) := by
      rw [htime]
      dsimp [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue, Φ, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
        PParabolic.Equation.LocalEnergy.Scaling.affineTime]
      field_simp [hk.ne', hσ.ne']
    have hflux : inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 b 1 σ k G z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) =
        (σ/k) * inner ℝ (PParabolic.Equation.pFlux p (G (Φ z)))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val (Φ z)) := by
      change inner ℝ (PParabolic.Equation.pFlux p ((1/k) • G (Φ z)))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) = _
      rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p (one_div_pos.mpr hk) (G (Φ z)),
        real_inner_smul_left, hcoeff, hgrad]
    change -(PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 b 1 σ k v z) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        δ * inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 b 1 σ k G z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) -
        (c*σ) * PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 b 1 σ k v z * φ.val z =
      (σ/k) * (-v (Φ z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val (Φ z) +
        δ * inner ℝ (PParabolic.Equation.pFlux p (G (Φ z)))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val (Φ z)) -
        c * v (Φ z) * ψ.val (Φ z))
    rw [htimeTerm, hflux, htest]
    dsimp [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue, Φ, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime]
    field_simp [hk.ne']
  have hchange :
      (∫ z, fsrc (Φ z) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ω (-θ) 0) =
        (1/σ) * ∫ z, fsrc z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ω (b-h) b := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpaceTime (0 : PParabolic.Space n) b
      (by norm_num : (0:ℝ)<1) hσ Ω J fsrc
    simpa [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Φ,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime,
      Set.prod, hspace,hIeq, I, J] using h
  have hintegral :
      (∫ z, ftgt z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ω (-θ) 0) =
        (1/k) * ∫ z, fsrc z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ω (b-h) b := by
    calc
      _ = ∫ z, (σ/k)*fsrc (Φ z) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ω (-θ) 0 := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hpoint
      _ = (σ/k) * ∫ z, fsrc (Φ z) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ω (-θ) 0 := by
        rw [integral_const_mul]
      _ = (σ/k) * ((1/σ) * ∫ z, fsrc z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ω (b-h) b) := by
        rw [hchange]
      _ = (1/k) * ∫ z, fsrc z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ω (b-h) b := by
        field_simp [hk.ne',hσ.ne']
  have hnonneg : 0 ≤ (1/k:ℝ) := le_of_lt (one_div_pos.mpr hk)
  rw [hintegral]
  exact mul_nonneg hnonneg hsource

private theorem dr810_step1_claim1 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (_hp1 : 1 < p.val) (_hp2 : p.val < 2) (δ k h b c : ℝ)
    (hδ : 0 < δ) (hk : 0 < k)
    (hh : h ∈ Set.Icc (Real.rpow k (2-p.val)/2) (Real.rpow k (2-p.val)))
    (hc : 0 ≤ c) (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      ({x : PParabolic.Space n | ∀ i, |x i| < 8} ×ˢ Set.Ioo (b-h) b) v G)
    (hnonneg : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      {x : PParabolic.Space n | ∀ i, |x i| < 8} (b-h) b, 0 ≤ v z)
    (hweak : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder {x : PParabolic.Space n | ∀ i, |x i| < 8} (b-h) b),
      (∀ z, 0 ≤ (ψ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z,
        -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ : PParabolic.Space n × ℝ → ℝ) z +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ : PParabolic.Space n × ℝ → ℝ) z) -
          c * v z * (ψ : PParabolic.Space n × ℝ → ℝ) z
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < 8} (b-h) b) :
    let σ := Real.rpow k (2-p.val)
    let θ := h/σ
    let τ : ℝ → ℝ := fun t => (t-b)/σ
    let V : PParabolic.Space n × ℝ → ℝ := fun z => v (z.1,b+σ*z.2)/k
    let K8 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 8}
    let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
    θ ∈ Set.Icc (1/2:ℝ) 1 ∧
    (∀ t, τ t = (t-b)/σ) ∧
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (K8 ×ˢ Set.Ioo (-θ) 0) V
      (fun z => (1/k) • G (z.1,b+σ*z.2)) ∧
    (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (-θ) 0, 0 ≤ V z) ∧
    (0 < δ ∧ 0 ≤ c*σ ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder K8 (-θ) 0),
        (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z,
          -V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
            δ * inner ℝ (PParabolic.Equation.pFlux p ((1/k) • G (z.1,b+σ*z.2)))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
            (c*σ) * V z * (φ : PParabolic.Space n × ℝ → ℝ) z
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (-θ) 0) ∧
    ((∫ z, (if V z < 1 then (1:ℝ) else 0)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (-θ) 0) *
      (∫ _z, (1:ℝ) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (b-h) b) =
      (∫ z, (if v z < k then (1:ℝ) else 0)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (b-h) b) *
      (∫ _z, (1:ℝ) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (-θ) 0)) ∧
    ((∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K4 (-θ/4) 0, 1/2 ≤ V z) ↔
      ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K4 (b-h/4) b, k/2 ≤ v z) := by
  let σ : ℝ := Real.rpow k (2-p.val)
  let θ : ℝ := h/σ
  let τ : ℝ → ℝ := fun t => (t-b)/σ
  let V : PParabolic.Space n × ℝ → ℝ := fun z => v (z.1,b+σ*z.2)/k
  let K8 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 8}
  let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
  have hσ : 0 < σ := Real.rpow_pos_of_pos hk _
  have hK8open : IsOpen K8 := by
    rw [show K8 = ⋂ i : Fin n, {x : PParabolic.Space n | |x i| < 8} by ext x; simp [K8]]
    exact isOpen_iInter_of_finite (fun i =>
      isOpen_lt (continuous_apply i).abs continuous_const)
  have hnorm := dr810_normalized_raw_carrier p hn K8 hK8open k h b hk hh v G
    (by simpa [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, K8] using hraw)
    (by simpa [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, K8, Measure.prod_restrict,
      ← Measure.volume_eq_prod] using hnonneg)
  rcases hnorm with ⟨hθ,hrawNorm,hnonnegNorm⟩
  have hnonnegNorm' : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (-θ) 0, 0 ≤ V z := by
    simpa [V, σ, θ, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
      ← Measure.volume_eq_prod] using
      hnonnegNorm
  have hweakNorm := dr810_normalized_reaction_inequality p K8 k h b δ c hk hδ hc
    v G (by simpa [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, K8] using hweak)
  have hweakNorm' :
      0 < δ ∧ 0 ≤ c*σ ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder K8 (-θ) 0),
        (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z,
          -V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
            δ * inner ℝ (PParabolic.Equation.pFlux p ((1/k) • G (z.1,b+σ*z.2)))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
            (c*σ) * V z * (φ : PParabolic.Space n × ℝ → ℝ) z
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (-θ) 0 := by
    simpa [V, σ, θ, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue, PParabolic.Equation.LocalEnergy.Scaling.scaledGradient,
      div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hweakNorm
  have hspace8 : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ⁻¹' K8 = K8 := by
    ext x
    simp [K8, PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
  have htime8 : PParabolic.Equation.LocalEnergy.Scaling.affineTime b σ ⁻¹' Set.Ioo (b-h) b =
      Set.Ioo (-θ) 0 := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv b hσ]
    congr 1
    · dsimp [θ]
      ring
    · simp
  let f : PParabolic.Space n × ℝ → ℝ := fun z => if v z < k then 1 else 0
  have hlow :
      (∫ z, f (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b 1 σ z)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (-θ) 0) =
      (1/σ) * ∫ z, f z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (b-h) b := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpaceTime (0 : PParabolic.Space n) b
      (by norm_num : (0:ℝ)<1) hσ K8 (Set.Ioo (b-h) b) f
    simpa [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, hspace8, htime8, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime] using h
  have hlowpoint (z : PParabolic.Space n × ℝ) :
      (if V z < 1 then (1:ℝ) else 0) =
        f (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b 1 σ z) := by
    simp [V, f, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime, div_lt_one hk]
  have hlowNorm :
      (∫ z, (if V z < 1 then (1:ℝ) else 0)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (-θ) 0) =
      (1/σ) * (∫ z, (if v z < k then (1:ℝ) else 0)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (b-h) b) := by
    calc
      _ = ∫ z, f (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b 1 σ z)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (-θ) 0 := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hlowpoint
      _ = _ := hlow
  have hvolume :
      (∫ z, (1:ℝ) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (-θ) 0) =
        (1/σ) * ∫ z, (1:ℝ) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (b-h) b := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpaceTime (0 : PParabolic.Space n) b
      (by norm_num : (0:ℝ)<1) hσ K8 (Set.Ioo (b-h) b) (fun _ => (1:ℝ))
    simpa [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, hspace8, htime8, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime] using h
  have hfraction :
      (∫ z, (if V z < 1 then (1:ℝ) else 0)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (-θ) 0) *
        (∫ z, (1:ℝ) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (b-h) b) =
      (∫ z, (if v z < k then (1:ℝ) else 0)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (b-h) b) *
        (∫ z, (1:ℝ) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (-θ) 0) := by
    rw [hlowNorm, hvolume]
    field_simp [hσ.ne']
  have htime4 : PParabolic.Equation.LocalEnergy.Scaling.affineTime b σ ⁻¹' Set.Ioo (b-h/4) b =
      Set.Ioo (-θ/4) 0 := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv b hσ]
    congr 1
    · dsimp [θ]
      ring
    · simp
  have hspace4 : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ⁻¹' K4 = K4 := by
    ext x
    simp [K4, PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
  have htargetPoint (z : PParabolic.Space n × ℝ) :
      (1/2:ℝ) ≤ V z ↔ k/2 ≤ v (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b 1 σ z) := by
    simpa [V, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime, le_div_iff₀ hk] using
      (show (1/2:ℝ) ≤ v (z.1,b+σ*z.2)/k ↔ k/2 ≤ v (z.1,b+σ*z.2) by
        rw [le_div_iff₀ hk]
        constructor <;> intro h <;> nlinarith)
  have hae := PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff (0 : PParabolic.Space n) b
    (by norm_num : (0:ℝ)<1) hσ K4 (Set.Ioo (b-h/4) b)
    (fun z => k/2 ≤ v z)
  have htarget :
      (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K4 (-θ/4) 0, 1/2 ≤ V z) ↔
      ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K4 (b-h/4) b, k/2 ≤ v z := by
    have hleft :
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K4 (-θ/4) 0, 1/2 ≤ V z) ↔
        ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K4 (-θ/4) 0,
          k/2 ≤ v (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b 1 σ z) := by
      constructor
      · intro h
        filter_upwards [h] with z hz
        exact (htargetPoint z).1 hz
      · intro h
        filter_upwards [h] with z hz
        exact (htargetPoint z).2 hz
    rw [hleft]
    simpa [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, hspace4, htime4,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime] using hae
  refine ⟨hθ, ?_, hrawNorm, hnonnegNorm', hweakNorm', hfraction, htarget⟩
  intro t
  rfl

private theorem dr810_step1 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (_hp1 : 1 < p.val) (_hp2 : p.val < 2) (δ k h b c : ℝ)
    (hδ : 0 < δ) (hk : 0 < k)
    (hh : h ∈ Set.Icc (Real.rpow k (2-p.val)/2) (Real.rpow k (2-p.val)))
    (hc : 0 ≤ c) (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      ({x : PParabolic.Space n | ∀ i, |x i| < 8} ×ˢ Set.Ioo (b-h) b) v G)
    (hnonneg : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      {x : PParabolic.Space n | ∀ i, |x i| < 8} (b-h) b, 0 ≤ v z)
    (hweak : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder {x : PParabolic.Space n | ∀ i, |x i| < 8} (b-h) b),
      (∀ z, 0 ≤ (ψ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z,
        -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ : PParabolic.Space n × ℝ → ℝ) z +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ : PParabolic.Space n × ℝ → ℝ) z) -
          c * v z * (ψ : PParabolic.Space n × ℝ → ℝ) z
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < 8} (b-h) b) :
    let σ := Real.rpow k (2-p.val)
    let θ := h/σ
    let τ : ℝ → ℝ := fun t => (t-b)/σ
    let V : PParabolic.Space n × ℝ → ℝ := fun z => v (z.1,b+σ*z.2)/k
    let K8 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 8}
    let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
    θ ∈ Set.Icc (1/2:ℝ) 1 ∧
    (∀ t, τ t = (t-b)/σ) ∧
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (K8 ×ˢ Set.Ioo (-θ) 0) V
      (fun z => (1/k) • G (z.1,b+σ*z.2)) ∧
    (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (-θ) 0, 0 ≤ V z) ∧
    (0 < δ ∧ 0 ≤ c*σ ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder K8 (-θ) 0),
        (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z,
          -V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
            δ * inner ℝ (PParabolic.Equation.pFlux p ((1/k) • G (z.1,b+σ*z.2)))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
            (c*σ) * V z * (φ : PParabolic.Space n × ℝ → ℝ) z
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (-θ) 0) ∧
    ((∫ z, (if V z < 1 then (1:ℝ) else 0)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (-θ) 0) *
      (∫ _z, (1:ℝ) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (b-h) b) =
      (∫ z, (if v z < k then (1:ℝ) else 0)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (b-h) b) *
      (∫ _z, (1:ℝ) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 (-θ) 0)) ∧
    ((∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K4 (-θ/4) 0, 1/2 ≤ V z) ↔
      ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K4 (b-h/4) b, k/2 ≤ v z) := by
  exact dr810_step1_claim1 hn p _hp1 _hp2 δ k h b c hδ hk hh hc v G hraw hnonneg hweak


private theorem dr810_slice_support_domain {n : ℕ} (r ε : ℝ) (hε : 0 < ε)
    (η ζ : PParabolic.Space n × ℝ → ℝ)
    (hmargin : ∀ t, tsupport (fun x => ζ (x,t)) ⊆ Metric.closedBall (0:PParabolic.Space n) (r-ε))
    (hnested : ∀ z, z ∈ tsupport η → z.2 ≤ 0 → ζ z = 1) :
    ∃ E : Set (PParabolic.Space n), IsOpen E ∧ IsCompact (closure E) ∧
      closure E ⊆ {x | ∀ i, |x i-(0:PParabolic.Space n) i| < r} ∧
      (∀ t, t ≤ 0 → tsupport (fun x => η (x,t)) ⊆ E) := by
  let E : Set (PParabolic.Space n) := Metric.ball 0 (r-ε/2)
  have hclosure : closure E ⊆ Metric.closedBall (0:PParabolic.Space n) (r-ε/2) := Metric.closure_ball_subset_closedBall
  have hcompact : IsCompact (closure E) :=
    (isCompact_closedBall (0:PParabolic.Space n) (r-ε/2)).of_isClosed_subset isClosed_closure hclosure
  refine ⟨E, Metric.isOpen_ball, hcompact, ?_, ?_⟩
  · intro x hx i
    have hd := Metric.mem_closedBall.mp (hclosure hx)
    have hc : |x i-(0:PParabolic.Space n) i| ≤ dist x 0 := by
      simpa [dist_eq_norm] using (norm_le_pi_norm x i)
    linarith
  · intro t ht x hx
    have hs : (x,t) ∈ tsupport η := by
      have hh : tsupport (fun x => η (x,t)) ⊆
          (fun x : PParabolic.Space n => (x,t)) ⁻¹' tsupport η := by
        apply closure_minimal
        · intro y hy
          exact subset_tsupport η hy
        · exact isClosed_closure.preimage (continuous_id.prodMk continuous_const)
      exact hh hx
    have hz : ζ (x,t) = 1 := hnested (x,t) hs ht
    have hzsup : x ∈ tsupport (fun x => ζ (x,t)) := by
      apply subset_tsupport
      change ζ (x,t) ≠ 0
      rw [hz]
      norm_num
    have hd := Metric.mem_closedBall.mp (hmargin t hzsup)
    apply Metric.mem_ball.mpr
    linarith

private theorem dr810_scaled_cutoffs_admissible {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2) (θ : ℝ)
    (hθ : θ ∈ Set.Icc (1/2:ℝ) 1) (j : ℕ) :
    let rj : ℝ := 4+4/(2:ℝ)^j
    let rnext : ℝ := 4+4/(2:ℝ)^(j+1)
    let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < rj}
    let aj : ℝ := -θ*(rj/8)^p.val
    ∃ (ζ η : PParabolic.Space n × ℝ → ℝ) (Lζ Lη : ℝ≥0) (ε : ℝ) (E : Set (PParabolic.Space n)),
      LipschitzWith Lζ ζ ∧ LipschitzWith Lη η ∧
      ContDiff ℝ (⊤:ℕ∞) ζ ∧ ContDiff ℝ (⊤:ℕ∞) η ∧
      HasCompactSupport ζ ∧ HasCompactSupport η ∧
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧ (∀ z, 0 ≤ η z ∧ η z ≤ 1) ∧
      (∀ x t, t ≤ aj → ζ (x,t) = 0) ∧ 0 < ε ∧
      (∀ t, tsupport (fun x => ζ (x,t)) ⊆ Metric.closedBall (0:PParabolic.Space n) (rj-ε)) ∧
      IsOpen E ∧ IsCompact (closure E) ∧ closure E ⊆ Dj ∧
      (∀ t, t ≤ 0 → tsupport (fun x => η (x,t)) ⊆ E) ∧
      (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
      (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
      (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤
        (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j) ∧
      (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η z| ≤
        (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j) ∧
      (∀ x t, dist x 0 < rnext → -θ*(rnext/8)^p.val < t → t < 0 → η (x,t)=1) ∧
      (∀ z, z.2 ≤ 0 → η z ≠ 0 → ζ z = 1) := by
  let a : ℝ := (1/2:ℝ)^j
  let rj : ℝ := 4+4*a
  let rnext : ℝ := 4+2*a
  let qj := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j
  let R : ℝ := rj/qj
  let T : ℝ := θ/(8:ℝ)^p.val
  let hR : 0 < R := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_scaled_radius_pos j
  let δx := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius R hR j
  let δt := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p R hR j
  let η₀ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff (n := n) p R 0 0 j δx δt
  let ζ₀ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff (n := n) p R 0 0 j δx δt
  let η : PParabolic.Space n × ℝ → ℝ := fun z => η₀ (z.1,z.2/T)
  let ζ : PParabolic.Space n × ℝ → ℝ := fun z => ζ₀ (z.1,z.2/T)
  let ε : ℝ := 15*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta R j/128
  have hc := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_step2_scaled_cutoffs p hn hp1 hp2 θ hθ j
  change (∃ Lζ : ℝ≥0, LipschitzWith Lζ ζ) ∧
    (∃ Lη : ℝ≥0, LipschitzWith Lη η) ∧
    ContDiff ℝ (⊤:ℕ∞) ζ ∧ ContDiff ℝ (⊤:ℕ∞) η ∧
    HasCompactSupport ζ ∧ HasCompactSupport η ∧
    (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧ (∀ z, 0 ≤ η z ∧ η z ≤ 1) ∧
    (∀ x t, t ≤ -θ*(rj/8)^p.val → ζ (x,t)=0) ∧
    0 < ε ∧
    (∀ t, tsupport (fun x => ζ (x,t)) ⊆ Metric.closedBall (0:PParabolic.Space n) (rj-ε)) ∧
    (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
    (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
    (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ (2*(8:ℝ)^p.val*
      (64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j) ∧
    (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η z| ≤ (2*(8:ℝ)^p.val*
      (64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j) ∧
    (∀ x t, dist x 0 < rnext → -θ*(rnext/8)^p.val < t → t < 0 → η (x,t)=1) ∧
    (∃ W : Set (PParabolic.Space n × ℝ), IsOpen W ∧
      (∀ z, z ∈ tsupport η → z.2 ≤ 0 → z ∈ W) ∧ (∀ z ∈ W, ζ z = 1)) at hc
  rcases hc with ⟨⟨Lζ,hLζ⟩,⟨Lη,hLη⟩,hsζ,hsη,hcζ,hcη,hrζ,hrη,
    hb,hε,hm,hgζ,hgη,htζ,htη,hplateau,⟨W,_,hW,hζW⟩⟩
  have hnested : ∀ z, z ∈ tsupport η → z.2 ≤ 0 → ζ z = 1 :=
    fun z hz ht => hζW z (hW z hz ht)
  obtain ⟨E,hEopen,hEcompact,hEsub,hEsupport⟩ :=
    dr810_slice_support_domain rj ε hε η ζ hm hnested
  have hpoint : ∀ z, z.2 ≤ 0 → η z ≠ 0 → ζ z = 1 := by
    intro z ht hη
    exact hnested z (subset_tsupport η hη) ht
  have hnext : rnext = 4+4/(2:ℝ)^(j+1) := by
    dsimp [rnext,a]
    rw [pow_succ, show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, inv_pow]
    ring
  have hcur : rj = 4+4/(2:ℝ)^j := by
    dsimp [rj,a]
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, inv_pow]
    ring
  refine ⟨ζ,η,Lζ,Lη,ε,E,hLζ,hLη,hsζ,hsη,hcζ,hcη,hrζ,hrη,?_,hε,?_,
    hEopen,hEcompact,?_,hEsupport,hgζ,hgη,htζ,htη,?_,hpoint⟩
  · simpa only [hcur] using hb
  · simpa only [hcur] using hm
  · simpa only [hcur] using hEsub
  · simpa only [hnext] using hplateau

private theorem dr810_scaled_endpoint_gap (p : PParabolic.Exponent) (θ : ℝ)
    (hθ : θ ∈ Set.Icc (1/2:ℝ) 1) (j : ℕ) :
    let a : ℝ := (1/2:ℝ)^j
    let r : ℝ := 4+4*a
    let rnext : ℝ := 4+4*(1/2:ℝ)^(j+1)
    let cp : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p *
      (1/2:ℝ)^(p.val-1) / 8
    0 < cp ∧ cp*a ≤ θ*((r/8)^p.val-(rnext/8)^p.val) := by
  dsimp only
  let a : ℝ := (1/2:ℝ)^j
  have ha : 0 < a := by dsimp [a]; positivity
  have hnxt : (1/2:ℝ)^(j+1) = a/2 := by dsimp [a]; rw [pow_succ]; ring
  have hx : (3/4:ℝ)*(1/2:ℝ) ≤ (4+4*(1/2:ℝ)^(j+1))/8 := by
    rw [hnxt]
    nlinarith only [ha]
  have hxy : (4+4*(1/2:ℝ)^(j+1))/8 ≤ (4+4*a)/8 := by
    rw [hnxt]
    nlinarith only [ha]
  have hg := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_cutoff_power_gap p (1/2)
    ((4+4*(1/2:ℝ)^(j+1))/8) ((4+4*a)/8) (by norm_num) hx hxy
  have hcp : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p := hg.1
  have hp : 0 < (1/2:ℝ)^(p.val-1) := Real.rpow_pos_of_pos (by norm_num) _
  constructor
  · positivity
  · have hgap : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p *
        (1/2:ℝ)^(p.val-1)*(a/4) ≤
        ((4+4*a)/8)^p.val-((4+4*(1/2:ℝ)^(j+1))/8)^p.val := by
      convert hg.2 using 1
      rw [hnxt]
      ring
    have hm := mul_le_mul_of_nonneg_left hgap (show 0 ≤ θ by linarith [hθ.1])
    have ht : (1/2:ℝ) ≤ θ := hθ.1
    have hbase : 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p *
        (1/2:ℝ)^(p.val-1)*a := by positivity
    nlinarith only [hm,ht,hbase]


private theorem dr810_essSup_extend_bottom (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ≥0∞)
    (hzero : ∀ t, t < 0 → t ≤ b → f t = 0) :
    essSup f (volume.restrict (Ioo a 0)) ≤ essSup f (volume.restrict (Ioo b 0)) := by
  have heq : f =ᵐ[volume.restrict (Ioo a 0)] (Ioo b 0).indicator f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    by_cases htb : b < t
    · rw [Set.indicator_of_mem (show t ∈ Ioo b 0 from ⟨htb,ht.2⟩)]
    · rw [Set.indicator_of_notMem (show t ∉ Ioo b 0 from fun hx => htb hx.1)]
      exact hzero t ht.2 (le_of_not_gt htb)
  rw [essSup_congr_ae heq, ENNReal.essSup_indicator_eq_essSup_restrict measurableSet_Ioo.nullMeasurableSet,
    Measure.restrict_restrict measurableSet_Ioo]
  have hsub : Ioo b 0 ⊆ Ioo a 0 := fun _ ht => ⟨lt_of_le_of_lt hab ht.1,ht.2⟩
  rw [Set.inter_eq_left.mpr hsub]

private theorem dr810_gradient_coefficient_bound {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp2 : p.val < 2) (j : ℕ) (X M : ℝ≥0∞)
    (h : X ≤ ENNReal.ofReal ((64*(n:ℝ))^p.val * (2:ℝ)^(p.val*(j:ℝ))) * M) :
    X ≤ ENNReal.ofReal ((64*(n:ℝ))^2 * (2:ℝ)^(p.val*(j:ℝ))) * M := by
  have hnreal : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hbase : (1:ℝ) ≤ 64*(n:ℝ) := by linarith
  have hpower : (64*(n:ℝ))^p.val ≤ (64*(n:ℝ))^2 := by
    calc
      _ ≤ (64*(n:ℝ))^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hbase hp2.le
      _ = _ := Real.rpow_two _
  have hscale : 0 ≤ (2:ℝ)^(p.val*(j:ℝ)) := Real.rpow_nonneg (by norm_num) _
  exact h.trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpower hscale)) bot_le)

private theorem dr810_full_time_energy (a θ : ℝ) (ha : -θ ≤ a)
    (B : ℝ → ℝ≥0∞) (G R : ℝ≥0∞)
    (hz : ∀ t, t < 0 → t ≤ a → B t = 0)
    (h : essSup B (volume.restrict (Ioo a 0)) + G ≤ R) :
    essSup B (volume.restrict (Ioo (-θ) 0)) + G ≤ R := by
  have he := add_le_add_right (dr810_essSup_extend_bottom (-θ) a ha B hz) G
  have he' : essSup B (volume.restrict (Ioo (-θ) 0)) + G ≤
      essSup B (volume.restrict (Ioo a 0)) + G := by
    simpa only [add_comm] using he
  exact he'.trans h

private theorem dr810_step2_energy_composed {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C89 D : ℝ, 0 < C89 ∧ 0 < D ∧
      D = ((2:ℝ)^(p.val-1) + (2:ℝ)^(p.val-1)/δ) * C89 *
            (δ*(64*(n:ℝ))^p.val +
              2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8)) +
          (2:ℝ)^(p.val-1)*(64*(n:ℝ))^p.val ∧
      ∀ θ : ℝ, θ ∈ Set.Icc (1/2:ℝ) 1 → ∀ j : ℕ,
        let rj : ℝ := 4+4/(2:ℝ)^j
        let rnext : ℝ := 4+4/(2:ℝ)^(j+1)
        let kj : ℝ := 1/2+1/(2:ℝ)^(j+1)
        let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < rj}
        let aj : ℝ := -θ*(rj/8)^p.val
        let Qj : Set (PParabolic.Space n × ℝ) := Dj ×ˢ Ioo aj 0
        ∃ (ζ η : PParabolic.Space n × ℝ → ℝ) (Lζ Lη : ℝ≥0) (ε : ℝ) (E : Set (PParabolic.Space n)),
      LipschitzWith Lζ ζ ∧ LipschitzWith Lη η ∧
      ContDiff ℝ (⊤:ℕ∞) ζ ∧ ContDiff ℝ (⊤:ℕ∞) η ∧
      HasCompactSupport ζ ∧ HasCompactSupport η ∧
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧ (∀ z, 0 ≤ η z ∧ η z ≤ 1) ∧
      (∀ x t, t ≤ aj → ζ (x,t) = 0) ∧ 0 < ε ∧
      (∀ t, tsupport (fun x => ζ (x,t)) ⊆ Metric.closedBall (0:PParabolic.Space n) (rj-ε)) ∧
      (∀ t, tsupport (fun x => ζ (x,t)) ⊆ closure Dj) ∧
      IsOpen E ∧ IsCompact (closure E) ∧ closure E ⊆ Dj ∧
      (∀ t, t ≤ 0 → tsupport (fun x => η (x,t)) ⊆ E) ∧
      (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
      (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
      (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤
        (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j) ∧
      (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η z| ≤
        (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j) ∧
      (∀ x t, dist x 0 < rnext → -θ*(rnext/8)^p.val < t → t < 0 → η (x,t)=1) ∧
      (∀ z, z.2 ≤ 0 → η z ≠ 0 → ζ z = 1) ∧
      (let cp : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p *
        (1/2:ℝ)^(p.val-1)/8;
        0 < cp ∧ cp*(1/2:ℝ)^j ≤ θ*((rj/8)^p.val-(rnext/8)^p.val)) ∧
      (∀ U : Set (PParabolic.Space n × ℝ), IsOpen U →
          closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (-θ) 0 ⊆ U →
          ∀ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
            0 ≤ c →
            PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U V G →
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
              (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
              0 ≤ ∫ z,
                (-V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
                  δ*inner ℝ (PParabolic.Equation.pFlux p (G z))
                    (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
                  c*V z*(φ : PParabolic.Space n × ℝ → ℝ) z)
                ∂volume.restrict U) →
            (∀ᵐ z ∂volume.restrict U, 0 ≤ V z) →
            let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V z < kj}
            let W : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V z) 0
            let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if V z < kj then -G z else 0
                  let F : PParabolic.Space n × ℝ → ℝ := fun z => η z * W z
                  let HF : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
                    η z • GW z + W z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z
                  (∀ φ : PParabolic.Analysis.smoothTestSubmodule Qj, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
                    0 ≤ ∫ z,
                      (-V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
                        δ*inner ℝ (PParabolic.Equation.pFlux p (G z))
                          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z))
                      ∂volume.restrict Qj) ∧
                  PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Qj W GW ∧
                  (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0, 0 ≤ W z ∧ W z ≤ 1) ∧
                  (essSup (fun t => ∫⁻ x in Dj,
                      ENNReal.ofReal (ζ (x,t)^2*W (x,t)^2)) (volume.restrict (Ioo aj 0)) +
                    ENNReal.ofReal δ *
                      (∫⁻ z, ENNReal.ofReal (ζ z^2*‖GW z‖^p.val)
                        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0) ≤
                    ENNReal.ofReal C89 *
                      (∫⁻ z, ENNReal.ofReal
                        (δ*W z^p.val*ζ z^(2-p.val)*
                            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
                          W z^2*ζ z*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
                        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0)) ∧
                  (∀ s t : ℝ, aj < s → s < t → t < 0 →
                    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E s t F HF ∧
                    ∀ᵐ τ ∂volume.restrict (Ioo s t),
                      ∃ f : PParabolic.FunctionSpaces.W10pFunction E p.q,
                        (fun x => F (x,τ)) =ᵐ[volume.restrict E] f.toFun ∧
                        (fun x => HF (x,τ)) =ᵐ[volume.restrict E]
                          (fun x => PParabolic.HilbertVec.ofVec (f.grad x))) ∧
                  PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0 Aj = volume Aj ∧
                  (∫⁻ z, ENNReal.ofReal
                      (δ*W z^p.val*ζ z^(2-p.val)*
                          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
                        W z^2*ζ z*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
                    ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0 ≤
                    ENNReal.ofReal
                      ((δ*(64*(n:ℝ))^p.val +
                        2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8)) *
                        (2:ℝ)^(p.val*(j:ℝ))) * volume Aj) ∧
                  (∫⁻ z, ENNReal.ofReal
                      (W z^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖^p.val)
                    ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0 ≤
                    ENNReal.ofReal ((64*(n:ℝ))^p.val*
                      (2:ℝ)^(p.val*(j:ℝ))) * volume Aj) ∧
                  (∫⁻ z, ENNReal.ofReal
                      (W z^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖^p.val)
                    ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0 ≤
                    ENNReal.ofReal ((64*(n:ℝ))^2*
                      (2:ℝ)^(p.val*(j:ℝ))) * volume Aj) ∧
                  essSup (fun t => ∫⁻ x in Dj, ENNReal.ofReal (F (x,t)^2))
                      (volume.restrict (Ioo aj 0)) +
                    ∫⁻ z, ENNReal.ofReal (‖HF z‖^p.val)
                      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0 ≤
                    ENNReal.ofReal D *
                      ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume Aj ∧
                  essSup (fun t => ∫⁻ x in Dj, ENNReal.ofReal (F (x,t)^2))
                      (volume.restrict (Ioo (-θ) 0)) +
                    ∫⁻ z, ENNReal.ofReal (‖HF z‖^p.val)
                      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0 ≤
                    ENNReal.ofReal D *
                      ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume Aj) := by
  obtain ⟨C89,D,hC89,hD,hDformula,henergy⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_claim2_composition p hn hp2 δ hδ
  refine ⟨C89,D,hC89,hD,hDformula,?_⟩
  intro θ hθ j
  obtain ⟨ζ,η,Lζ,Lη,ε,E,hcut⟩ := dr810_scaled_cutoffs_admissible hn p hp1 hp2 θ hθ j
  have hLζ : LipschitzWith Lζ ζ := hcut.1
  have hLη : LipschitzWith Lη η := hcut.2.1
  have hsζ : ContDiff ℝ (⊤:ℕ∞) ζ := hcut.2.2.1
  have hsη : ContDiff ℝ (⊤:ℕ∞) η := hcut.2.2.2.1
  have hcζ : HasCompactSupport ζ := hcut.2.2.2.2.1
  have hcη : HasCompactSupport η := hcut.2.2.2.2.2.1
  have hrζ : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1 := hcut.2.2.2.2.2.2.1
  have hrη : ∀ z, 0 ≤ η z ∧ η z ≤ 1 := hcut.2.2.2.2.2.2.2.1
  have hbottom : ∀ x t, t ≤ -θ*((4+4/(2:ℝ)^j)/8)^p.val → ζ (x,t) = 0 := hcut.2.2.2.2.2.2.2.2.1
  have hε : 0 < ε := hcut.2.2.2.2.2.2.2.2.2.1
  have hmargin : ∀ t, tsupport (fun x => ζ (x,t)) ⊆ Metric.closedBall (0:PParabolic.Space n) (4+4/(2:ℝ)^j-ε) := hcut.2.2.2.2.2.2.2.2.2.2.1
  have hEopen : IsOpen E := hcut.2.2.2.2.2.2.2.2.2.2.2.1
  have hEcompact : IsCompact (closure E) := hcut.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEsub : closure E ⊆ {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} := hcut.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEsupport : ∀ t, t ≤ 0 → tsupport (fun x => η (x,t)) ⊆ E := hcut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgradζ : ∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ (64*(n:ℝ))*(2:ℝ)^j := hcut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgradη : ∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖ ≤ (64*(n:ℝ))*(2:ℝ)^j := hcut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htimeζ : ∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j := hcut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htimeη : ∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η z| ≤ (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j := hcut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hplateau : ∀ x t, dist x 0 < 4+4/(2:ℝ)^(j+1) → -θ*((4+4/(2:ℝ)^(j+1))/8)^p.val < t → t < 0 → η (x,t)=1 := hcut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnested : ∀ z, z.2 ≤ 0 → η z ≠ 0 → ζ z = 1 := hcut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hgap := dr810_scaled_endpoint_gap p θ hθ j
  have hcur : 4+4*(1/2:ℝ)^j = 4+4/(2:ℝ)^j := by
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, inv_pow]
    ring
  have hnxt : 4+4*(1/2:ℝ)^(j+1) = 4+4/(2:ℝ)^(j+1) := by
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, inv_pow]
    ring
  dsimp only at hgap
  rw [hcur,hnxt] at hgap
  have hζsupportAll : ∀ t, tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
      closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} := by
    intro t x hx
    apply subset_closure
    intro i
    have hd := Metric.mem_closedBall.mp (hmargin t hx)
    have hi : |x i-(0:PParabolic.Space n) i| ≤ dist x 0 := by
      simpa [dist_eq_norm] using norm_le_pi_norm x i
    linarith
  refine ⟨ζ,η,Lζ,Lη,ε,E,?_⟩
  constructor
  · exact hLζ
  constructor
  · exact hLη
  constructor
  · exact hsζ
  constructor
  · exact hsη
  constructor
  · exact hcζ
  constructor
  · exact hcη
  constructor
  · exact hrζ
  constructor
  · exact hrη
  constructor
  · exact hbottom
  constructor
  · exact hε
  constructor
  · exact hmargin
  constructor
  · exact hζsupportAll
  constructor
  · exact hEopen
  constructor
  · exact hEcompact
  constructor
  · exact hEsub
  constructor
  · exact hEsupport
  constructor
  · exact hgradζ
  constructor
  · exact hgradη
  constructor
  · exact htimeζ
  constructor
  · exact htimeη
  constructor
  · exact hplateau
  constructor
  · exact hnested
  constructor
  · exact hgap

  intro U hU hUsub V G c hc hraw hweak hnonneg
  have hζsupport : ∀ t ∈ Icc (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0,
      tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} := by
    intro t _ x hx
    apply subset_closure
    intro i
    have hd := Metric.mem_closedBall.mp (hmargin t hx)
    have hi : |x i-(0:PParabolic.Space n) i| ≤ dist x 0 := by
      simpa [dist_eq_norm] using norm_le_pi_norm x i
    linarith
  have hηsupport : ∀ t ∈ Icc (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0,
      tsupport (fun x : PParabolic.Space n => η (x,t)) ⊆ E := by
    intro t ht
    exact hEsupport t ht.2
  have hηsmooth : ContDiff ℝ 1 η := hsη.of_le (by simp)
  have hζzero : ∀ x, ζ (x,-θ*((4+4/(2:ℝ)^j)/8)^p.val) = 0 := by
    intro x
    exact hbottom x _ le_rfl
  have hpoint : ∀ z ∈ ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
      Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0), η z ≠ 0 → ζ z = 1 := by
    intro z hz hη
    exact hnested z hz.2.2.le hη
  have hresult := henergy θ hθ.1 hθ.2 j U hU hUsub V G c hc hraw hweak hnonneg
    ζ Lζ hLζ hrζ hζsupport hζzero hgradζ htimeζ η hηsmooth hcη hrη
    E hEopen hEcompact hEsub hηsupport hgradη hpoint
  rcases hresult with ⟨hhom,htrunc,hrange,hfirst,hproduct,hmeasure,herror,hgrad,hfinal⟩
  have hgrad_n := dr810_gradient_coefficient_bound hn p hp2 j _ _ hgrad
  constructor
  · exact hhom
  constructor
  · exact htrunc
  constructor
  · exact hrange
  constructor
  · exact hfirst
  constructor
  · exact hproduct
  constructor
  · exact hmeasure
  constructor
  · exact herror
  constructor
  · exact hgrad
  constructor
  · exact hgrad_n
  constructor
  · exact hfinal
  let r : ℝ := 4+4/(2:ℝ)^j
  let a : ℝ := -θ*(r/8)^p.val
  let K : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < r}
  let W : PParabolic.Space n × ℝ → ℝ := fun z => max (1/2+1/(2:ℝ)^(j+1)-V z) 0
  let F : PParabolic.Space n × ℝ → ℝ := fun z => η z * W z
  let B : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in K, ENNReal.ofReal (F (x,t)^2)
  have hrpos : 0 ≤ r := by dsimp [r]; positivity
  have hpow : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hratio : r/8 ≤ 1 := by
    have heq : r = 4+4*(1/2:ℝ)^j := by dsimp [r]; exact hcur.symm
    rw [heq]
    linarith
  have hrpow : (r/8)^p.val ≤ 1 := Real.rpow_le_one (by positivity) hratio p.pos.le
  have hθnonneg : 0 ≤ θ := le_trans (by norm_num) hθ.1
  have halow : -θ ≤ a := by dsimp [a]; nlinarith [hrpow, hθnonneg]
  have hzero : ∀ t, t < 0 → t ≤ a → B t = 0 := by
    intro t ht hta
    have hηzero : ∀ x, η (x,t) = 0 := by
      intro x
      by_contra hη
      have hζone := hnested (x,t) ht.le hη
      have hζzero := hbottom x t hta
      linarith
    dsimp [B,F]
    simp only [hηzero,zero_mul]
    norm_num
  exact dr810_full_time_energy a θ halow B _ _ hzero hfinal


private theorem dr810_step2_claim2_actual {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C89 D : ℝ, 0 < C89 ∧ 0 < D ∧
      D = ((2:ℝ)^(p.val-1) + (2:ℝ)^(p.val-1)/δ) * C89 *
            (δ*(64*(n:ℝ))^p.val +
              2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8)) +
          (2:ℝ)^(p.val-1)*(64*(n:ℝ))^p.val ∧
      ∀ θ : ℝ, θ ∈ Set.Icc (1/2:ℝ) 1 → ∀ j : ℕ,
        let rj : ℝ := 4+4/(2:ℝ)^j
        let rnext : ℝ := 4+4/(2:ℝ)^(j+1)
        let kj : ℝ := 1/2+1/(2:ℝ)^(j+1)
        let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < rj}
        let aj : ℝ := -θ*(rj/8)^p.val
        let Qj : Set (PParabolic.Space n × ℝ) := Dj ×ˢ Ioo aj 0
        ∃ (ζ η : PParabolic.Space n × ℝ → ℝ) (Lζ Lη : ℝ≥0) (ε : ℝ) (E : Set (PParabolic.Space n)),
      LipschitzWith Lζ ζ ∧ LipschitzWith Lη η ∧
      ContDiff ℝ (⊤:ℕ∞) ζ ∧ ContDiff ℝ (⊤:ℕ∞) η ∧
      HasCompactSupport ζ ∧ HasCompactSupport η ∧
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧ (∀ z, 0 ≤ η z ∧ η z ≤ 1) ∧
      (∀ x t, t ≤ aj → ζ (x,t) = 0) ∧ 0 < ε ∧
      (∀ t, tsupport (fun x => ζ (x,t)) ⊆ Metric.closedBall (0:PParabolic.Space n) (rj-ε)) ∧
      (∀ t, tsupport (fun x => ζ (x,t)) ⊆ closure Dj) ∧
      IsOpen E ∧ IsCompact (closure E) ∧ closure E ⊆ Dj ∧
      (∀ t, t ≤ 0 → tsupport (fun x => η (x,t)) ⊆ E) ∧
      (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
      (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
      (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤
        (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j) ∧
      (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η z| ≤
        (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j) ∧
      (∀ x t, dist x 0 < rnext → -θ*(rnext/8)^p.val < t → t < 0 → η (x,t)=1) ∧
      (∀ z, z.2 ≤ 0 → η z ≠ 0 → ζ z = 1) ∧
      (let cp : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p *
        (1/2:ℝ)^(p.val-1)/8;
        0 < cp ∧ cp*(1/2:ℝ)^j ≤ θ*((rj/8)^p.val-(rnext/8)^p.val)) ∧
      (∀ U : Set (PParabolic.Space n × ℝ), IsOpen U →
          closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (-θ) 0 ⊆ U →
          ∀ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
            0 ≤ c →
            PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U V G →
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
              (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
              0 ≤ ∫ z,
                (-V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
                  δ*inner ℝ (PParabolic.Equation.pFlux p (G z))
                    (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
                  c*V z*(φ : PParabolic.Space n × ℝ → ℝ) z)
                ∂volume.restrict U) →
            (∀ᵐ z ∂volume.restrict U, 0 ≤ V z) →
            let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V z < kj}
            let W : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V z) 0
            let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if V z < kj then -G z else 0
                  let F : PParabolic.Space n × ℝ → ℝ := fun z => η z * W z
                  let HF : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
                    η z • GW z + W z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z
                  (∀ φ : PParabolic.Analysis.smoothTestSubmodule Qj, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
                    0 ≤ ∫ z,
                      (-V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
                        δ*inner ℝ (PParabolic.Equation.pFlux p (G z))
                          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z))
                      ∂volume.restrict Qj) ∧
                  PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Qj W GW ∧
                  (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0, 0 ≤ W z ∧ W z ≤ 1) ∧
                  (essSup (fun t => ∫⁻ x in Dj,
                      ENNReal.ofReal (ζ (x,t)^2*W (x,t)^2)) (volume.restrict (Ioo aj 0)) +
                    ENNReal.ofReal δ *
                      (∫⁻ z, ENNReal.ofReal (ζ z^2*‖GW z‖^p.val)
                        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0) ≤
                    ENNReal.ofReal C89 *
                      (∫⁻ z, ENNReal.ofReal
                        (δ*W z^p.val*ζ z^(2-p.val)*
                            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
                          W z^2*ζ z*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
                        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0)) ∧
                  (∀ s t : ℝ, aj < s → s < t → t < 0 →
                    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E s t F HF ∧
                    ∀ᵐ τ ∂volume.restrict (Ioo s t),
                      ∃ f : PParabolic.FunctionSpaces.W10pFunction E p.q,
                        (fun x => F (x,τ)) =ᵐ[volume.restrict E] f.toFun ∧
                        (fun x => HF (x,τ)) =ᵐ[volume.restrict E]
                          (fun x => PParabolic.HilbertVec.ofVec (f.grad x))) ∧
                  PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0 Aj = volume Aj ∧
                  (∫⁻ z, ENNReal.ofReal
                      (δ*W z^p.val*ζ z^(2-p.val)*
                          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
                        W z^2*ζ z*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
                    ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0 ≤
                    ENNReal.ofReal
                      ((δ*(64*(n:ℝ))^p.val +
                        2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8)) *
                        (2:ℝ)^(p.val*(j:ℝ))) * volume Aj) ∧
                  (∫⁻ z, ENNReal.ofReal
                      (W z^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖^p.val)
                    ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0 ≤
                    ENNReal.ofReal ((64*(n:ℝ))^p.val*
                      (2:ℝ)^(p.val*(j:ℝ))) * volume Aj) ∧
                  (∫⁻ z, ENNReal.ofReal
                      (W z^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖^p.val)
                    ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0 ≤
                    ENNReal.ofReal ((64*(n:ℝ))^2*
                      (2:ℝ)^(p.val*(j:ℝ))) * volume Aj) ∧
                  essSup (fun t => ∫⁻ x in Dj, ENNReal.ofReal (F (x,t)^2))
                      (volume.restrict (Ioo aj 0)) +
                    ∫⁻ z, ENNReal.ofReal (‖HF z‖^p.val)
                      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0 ≤
                    ENNReal.ofReal D *
                      ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume Aj ∧
                  essSup (fun t => ∫⁻ x in Dj, ENNReal.ofReal (F (x,t)^2))
                      (volume.restrict (Ioo (-θ) 0)) +
                    ∫⁻ z, ENNReal.ofReal (‖HF z‖^p.val)
                      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0 ≤
                    ENNReal.ofReal D *
                      ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume Aj) := by
  exact dr810_step2_energy_composed hn p hp1 hp2 δ hδ

open Filter
open scoped Topology

/-- The literal level gap in the next low set. -/
private theorem dr810_level_gap (j : ℕ) (v η : ℝ) (hη : η = 1)
    (hv : v < (1/2:ℝ)+1/(2:ℝ)^(j+2)) :
    1/(2:ℝ)^(j+2) ≤ η * max ((1/2:ℝ)+1/(2:ℝ)^(j+1)-v) 0 := by
  have hd : 0 < (2:ℝ)^j := pow_pos (by norm_num) _
  have hgap : ((1/2:ℝ)+1/(2:ℝ)^(j+1)) -
      ((1/2:ℝ)+1/(2:ℝ)^(j+2)) = 1/(2:ℝ)^(j+2) := by
    rw [pow_succ, show j+2 = (j+1)+1 by omega, pow_succ, pow_succ]
    field_simp
    ring
  rw [hη,one_mul]
  have hle : (1/2:ℝ)+1/(2:ℝ)^(j+1)-v ≤
      max ((1/2:ℝ)+1/(2:ℝ)^(j+1)-v) 0 := le_max_left _ _
  linarith

/-- Every low point of the limiting cylinder belongs to every source low set. -/
private theorem dr810_receiver_low_set_subset {n : ℕ} (p : PParabolic.Exponent) (θ : ℝ)
    (hθ : 0 < θ) (V : PParabolic.Space n × ℝ → ℝ) (j : ℕ) :
    let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 4}
    let rj : ℝ := 4+4/(2:ℝ)^j
    let kj : ℝ := 1/2+1/(2:ℝ)^(j+1)
    let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < rj}
    let aj : ℝ := -θ*(rj/8)^p.val
    (K4 ×ˢ Ioo (-θ*(2:ℝ)^(-p.val)) 0) ∩ {z | V z < 1/2} ⊆
      (Dj ×ˢ Ioo aj 0) ∩ {z | V z < kj} := by
  dsimp only
  have hpow : 0 < (2:ℝ)^j := pow_pos (by norm_num) _
  have hr : (4:ℝ) < 4+4/(2:ℝ)^j := lt_add_of_pos_right _ (div_pos (by norm_num) hpow)
  have hbase : (1/2:ℝ) ≤ (4+4/(2:ℝ)^j)/8 := by linarith
  have hp : (1/2:ℝ)^p.val ≤ ((4+4/(2:ℝ)^j)/8)^p.val :=
    Real.rpow_le_rpow (by norm_num) hbase p.pos.le
  have hpoweq : (1/2:ℝ)^p.val = (2:ℝ)^(-p.val) := by
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
  have htime : -θ*((4+4/(2:ℝ)^j)/8)^p.val ≤ -θ*(2:ℝ)^(-p.val) := by
    rw [← hpoweq]
    nlinarith only [hp,hθ]
  have hk : (1/2:ℝ) ≤ 1/2+1/(2:ℝ)^(j+1) :=
    le_add_of_nonneg_right (div_nonneg zero_le_one (pow_nonneg (by norm_num) _))
  intro z hz
  refine ⟨⟨?_,⟨lt_of_le_of_lt htime hz.1.2.1,hz.1.2.2⟩⟩,lt_of_lt_of_le hz.2 hk⟩
  intro i
  exact lt_trans (hz.1.1 i) hr

/-- The fixed product vanishes outside its source low set at negative times. -/
private theorem dr810_product_zero_outside {n : ℕ} (D E : Set (PParabolic.Space n)) (a k : ℝ)
    (V η ζ : PParabolic.Space n × ℝ → ℝ)
    (hE : E ⊆ D)
    (hsupport : ∀ t, t ≤ 0 → tsupport (fun x => η (x,t)) ⊆ E)
    (hbottom : ∀ x t, t ≤ a → ζ (x,t) = 0)
    (hnested : ∀ z, z.2 ≤ 0 → η z ≠ 0 → ζ z = 1)
    (z : PParabolic.Space n × ℝ) (ht : z.2 < 0)
    (hz : z ∉ (D ×ˢ Ioo a 0) ∩ {z | V z < k}) :
    η z * max (k-V z) 0 = 0 := by
  by_cases hη : η z = 0
  · rw [hη,zero_mul]
  · have hx : z.1 ∈ D := hE (hsupport z.2 ht.le (subset_tsupport _ hη))
    have ha : a < z.2 := by
      by_contra h
      have hone := hnested z ht.le hη
      have hzero := hbottom z.1 z.2 (le_of_not_gt h)
      linarith
    have hV : ¬ V z < k := by
      intro hlt
      exact hz ⟨⟨hx,ha,ht⟩,hlt⟩
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hV)),mul_zero]

/-- The low sets are contained in finite source cylinders. -/
private theorem dr810_low_set_finite {n : ℕ} (p : PParabolic.Exponent) (θ : ℝ)
    (V : PParabolic.Space n × ℝ → ℝ) (j : ℕ) :
    volume (({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
      Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0) ∩
        {z | V z < 1/2+1/(2:ℝ)^(j+1)}) ≠ ⊤ := by
  let r : ℝ := 4+4/(2:ℝ)^j
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < r}
  let a : ℝ := -θ*(r/8)^p.val
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hD : D = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube (0:PParabolic.Space n) r := rfl
  have hQ : volume (D ×ˢ Ioo a 0) ≠ ⊤ := by
    change ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ)) (D ×ˢ Ioo a 0) ≠ ⊤
    rw [Measure.prod_prod,hD,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_volume _ hr,Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top hQ (measure_mono inter_subset_left)

/-- Vanishing normalized source low-set measures give the limiting receiver. -/
private theorem dr810_receiver_of_low_set_limit {n : ℕ} (p : PParabolic.Exponent) (θ : ℝ)
    (hθ : 0 < θ) (V : PParabolic.Space n × ℝ → ℝ) (q0 : ℝ) (hq0 : 0 < q0)
    (hlimit : Tendsto (fun j : ℕ => (volume
      (({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
        Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0) ∩
          {z | V z < 1/2+1/(2:ℝ)^(j+1)})).toReal/q0) atTop (𝓝 0)) :
    ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4} ×ˢ
        Ioo (-θ*(2:ℝ)^(-p.val)) 0), (1/2:ℝ) ≤ V z := by
  let K : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 4}
  let Q : Set (PParabolic.Space n × ℝ) := K ×ˢ Ioo (-θ*(2:ℝ)^(-p.val)) 0
  let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
      Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0) ∩
        {z | V z < 1/2+1/(2:ℝ)^(j+1)}
  let E : Set (PParabolic.Space n × ℝ) := Q ∩ {z | V z < 1/2}
  let Y : ℕ → ℝ := fun j => (volume (A j)).toReal/q0
  have hsub (j : ℕ) : E ⊆ A j := dr810_receiver_low_set_subset p θ hθ V j
  have hfinite (j : ℕ) : volume (A j) ≠ ⊤ := dr810_low_set_finite p θ V j
  have hEtop : volume E ≠ ⊤ := ne_top_of_le_ne_top (hfinite 0) (measure_mono (hsub 0))
  have hbound (j : ℕ) : (volume E).toReal ≤ Y j*q0 := by
    have hm := ENNReal.toReal_mono (hfinite j) (measure_mono (hsub j))
    have heq : Y j*q0 = (volume (A j)).toReal := div_mul_cancel₀ _ hq0.ne'
    rw [heq]
    exact hm
  have hlim : Tendsto (fun j => Y j*q0) atTop (𝓝 0) := by
    simpa only [zero_mul] using hlimit.mul_const q0
  have hzero : (volume E).toReal = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound) ENNReal.toReal_nonneg
  have hEzero : volume E = 0 := by
    have h := ENNReal.ofReal_toReal hEtop
    rw [hzero,ENNReal.ofReal_zero] at h
    exact h.symm
  have hKopen : IsOpen K := by
    have h := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_open_compact
      (0:PParabolic.Space n) (by norm_num : (0:ℝ)<4)).1
    simpa [K,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube] using h
  have hQmeas : MeasurableSet Q := hKopen.measurableSet.prod measurableSet_Ioo
  rw [ae_iff,Measure.restrict_apply' hQmeas]
  have heq : {z | ¬ (1/2:ℝ) ≤ V z} ∩ Q = E := by
    ext z
    simp only [E,mem_inter_iff,mem_ofPred_eq,not_le]
    exact and_comm
  rw [heq]
  exact hEzero

/-- A strict threshold for the source normalized nonlinear recurrence. -/
private theorem dr810_iteration_threshold (n : ℕ) (C B : ℝ) (hC : 0 < C) (hB : 1 < B) :
    let d : ℝ := 1/((n:ℝ)+2)
    ∃ ν : ℝ, 0 < ν ∧ ν < min 1 (C^(-1/d)*B^(-1/d^2)) ∧
      ∀ Y : ℕ → ℝ, (∀ j, 0 ≤ Y j) →
        (∀ j, Y (j+1) ≤ C*B^j*(Y j)^(1+d)) → Y 0 ≤ ν →
        (∀ j, Y j ≤ C^(-((n:ℝ)+2))*B^(-((n:ℝ)+2)*(j:ℝ)-((n:ℝ)+2)^2)) ∧
          Tendsto Y atTop (𝓝 0) := by
  let N : ℝ := (n:ℝ)+2
  let d : ℝ := 1/N
  let T : ℝ := C^(-N)*B^(-N^2)
  let ν : ℝ := min 1 T/2
  have hN : 0 < N := by dsimp [N]; positivity
  have hBpos : 0 < B := lt_trans zero_lt_one hB
  have hT : 0 < T := mul_pos (Real.rpow_pos_of_pos hC _)
    (Real.rpow_pos_of_pos hBpos _)
  have hmin : 0 < min 1 T := lt_min zero_lt_one hT
  have hν : 0 < ν := div_pos hmin (by norm_num)
  have hνmin : ν < min 1 T := by dsimp [ν]; linarith
  have hdexp : -1/d = -N := by dsimp [d]; field_simp
  have hdexp2 : -1/d^2 = -N^2 := by dsimp [d]; field_simp
  have hTsource : T = C^(-1/d)*B^(-1/d^2) := by rw [hdexp,hdexp2]
  refine ⟨ν,hν,?_,?_⟩
  · simpa only [d,N,← hTsource] using hνmin
  · intro Y hY hrec hsmall
    have hsmallT : Y 0 ≤ T := le_trans hsmall (le_trans hνmin.le (min_le_right _ _))
    have hrec' : ∀ j, Y (j+1) ≤ C*B^j*(Y j)^(1+1/N) := hrec
    exact PParabolic.Regularity.Internal.nonlinear_iteration_threshold N C B hN hC hB Y hY hrec' hsmallT

/-- The final time interval lies inside the limiting receiver. -/
private theorem dr810_receiver_time_restriction (p : PParabolic.Exponent) (hp : p.val < 2)
    (θ : ℝ) (hθ : 0 < θ) :
    (1/4:ℝ) < (2:ℝ)^(-p.val) ∧
    Ioo (-θ/4) 0 ⊆ Ioo (-θ*(2:ℝ)^(-p.val)) 0 := by
  have he : (-2:ℝ) < -p.val := by linarith
  have hpow := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 2 by norm_num) he
  have htwo : (2:ℝ)^(-2:ℝ) = 1/4 := by norm_num [Real.rpow_neg,Real.rpow_two]
  rw [htwo] at hpow
  refine ⟨hpow,?_⟩
  intro t ht
  constructor
  · have hmul := mul_lt_mul_of_pos_left hpow hθ
    nlinarith only [hmul,ht.1]
  · exact ht.2

/-- The recurrence, when available for the source low sets, yields both receivers. -/
private theorem dr810_recurrence_receiver {n : ℕ} (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (C B : ℝ) (hC : 0 < C) (hB : 1 < B) :
    let d : ℝ := 1/((n:ℝ)+2)
    ∃ ν : ℝ, 0 < ν ∧ ν < min 1 (C^(-1/d)*B^(-1/d^2)) ∧
      ∀ (θ : ℝ), 0 < θ → ∀ (V : PParabolic.Space n × ℝ → ℝ) (q0 : ℝ), 0 < q0 →
      let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
        ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
          Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0) ∩
            {z | V z < 1/2+1/(2:ℝ)^(j+1)}
      let Y : ℕ → ℝ := fun j => (volume (A j)).toReal/q0
      (∀ j, Y (j+1) ≤ C*B^j*(Y j)^(1+d)) → Y 0 ≤ ν →
      (∀ j, Y j ≤ C^(-((n:ℝ)+2))*B^(-((n:ℝ)+2)*(j:ℝ)-((n:ℝ)+2)^2)) ∧
      Tendsto Y atTop (𝓝 0) ∧
      (∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4} ×ˢ
          Ioo (-θ*(2:ℝ)^(-p.val)) 0), (1/2:ℝ) ≤ V z) ∧
      (1/4:ℝ) < (2:ℝ)^(-p.val) ∧
      (∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4} ×ˢ
          Ioo (-θ/4) 0), (1/2:ℝ) ≤ V z) := by
  obtain ⟨ν,hν,hνsmall,hiter⟩ := dr810_iteration_threshold n C B hC hB
  refine ⟨ν,hν,hνsmall,?_⟩
  intro θ hθ V q0 hq0
  dsimp only
  intro hrec hsmall
  let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
      Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0) ∩
        {z | V z < 1/2+1/(2:ℝ)^(j+1)}
  let Y : ℕ → ℝ := fun j => (volume (A j)).toReal/q0
  have hY : ∀ j, 0 ≤ Y j := fun _ => div_nonneg ENNReal.toReal_nonneg hq0.le
  obtain ⟨hbound,hlim⟩ := hiter Y hY hrec hsmall
  have hreceiver := dr810_receiver_of_low_set_limit p θ hθ V q0 hq0 hlim
  obtain ⟨hpower,hsub⟩ := dr810_receiver_time_restriction p hp2 θ hθ
  have hQsub :
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4} ×ˢ Ioo (-θ/4) 0) ⊆
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4} ×ˢ
        Ioo (-θ*(2:ℝ)^(-p.val)) 0) := Set.prod_mono_right hsub
  have hsmallReceiver := ae_mono (Measure.restrict_mono_set volume hQsub) hreceiver
  exact ⟨hbound,hlim,hreceiver,hpower,hsmallReceiver⟩

/-- The initial source cylinder has exactly theta times the mass of K8. -/
private theorem dr810_initial_cylinder_volume {n : ℕ} (θ : ℝ) (hθ : θ ∈ Icc (1/2:ℝ) 1) :
    let K : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 8}
    volume (K ×ˢ Ioo (-θ) 0) = ENNReal.ofReal θ * volume K ∧
    (volume (K ×ˢ Ioo (-θ) 0)).toReal = θ*(16:ℝ)^n ∧
    0 < (volume (K ×ˢ Ioo (-θ) 0)).toReal ∧
    (volume (K ×ˢ Ioo (-θ) 0)).toReal ≤ (volume K).toReal := by
  let K : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 8}
  have hθpos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ.1
  have hK : K = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube (0:PParabolic.Space n) 8 := rfl
  have hKvol : volume K = ENNReal.ofReal ((16:ℝ)^n) := by
    rw [hK,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_volume _ (by norm_num)]
    norm_num
  have hQ : volume (K ×ˢ Ioo (-θ) 0) =
      ENNReal.ofReal θ * volume K := by
    change ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ)) (K ×ˢ Ioo (-θ) 0) = _
    rw [Measure.prod_prod,Real.volume_Ioo]
    simp only [zero_sub,neg_neg,mul_comm]
  have hQreal : (volume (K ×ˢ Ioo (-θ) 0)).toReal = θ*(16:ℝ)^n := by
    rw [hQ,hKvol,ENNReal.toReal_mul,ENNReal.toReal_ofReal hθpos.le,
      ENNReal.toReal_ofReal (by positivity)]
  have hKreal : (volume K).toReal = (16:ℝ)^n := by
    rw [hKvol,ENNReal.toReal_ofReal (by positivity)]
  refine ⟨hQ,hQreal,?_,?_⟩
  · rw [hQreal]
    positivity
  · rw [hQreal,hKreal]
    calc
      θ*(16:ℝ)^n ≤ 1*(16:ℝ)^n := mul_le_mul_of_nonneg_right hθ.2 (by positivity)
      _ = _ := one_mul _

/-- Normalize the source measure recurrence by the initial cylinder mass. -/
private theorem dr810_normalize_recurrence (C B d q q8 : ℝ)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hd : 0 ≤ d) (hq : 0 < q)
    (hqq : q ≤ q8) (A : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j)
    (hrec : ∀ j, A (j+1) ≤ C*B^j*(A j)^(1+d)) :
    ∀ j, A (j+1)/q ≤ C*q^d*B^j*(A j/q)^(1+d) ∧
      C*q^d*B^j*(A j/q)^(1+d) ≤ C*q8^d*B^j*(A j/q)^(1+d) := by
  intro j
  have hqp : 0 < q^(1+d) := Real.rpow_pos_of_pos hq _
  have hqpow : q^(1+d) = q*q^d := by rw [Real.rpow_add hq,Real.rpow_one]
  have hratio : (A j/q)^(1+d) = (A j)^(1+d)/q^(1+d) :=
    Real.div_rpow (hA j) hq.le _
  have hiden : C*q^d*B^j*(A j/q)^(1+d) = C*B^j*(A j)^(1+d)/q := by
    rw [hratio,hqpow]
    field_simp [hq.ne', (Real.rpow_pos_of_pos hq d).ne']
  have h1 : A (j+1)/q ≤ C*q^d*B^j*(A j/q)^(1+d) := by
    rw [hiden]
    exact div_le_div_of_nonneg_right (hrec j) hq.le
  have hqd : q^d ≤ q8^d := Real.rpow_le_rpow hq.le hqq hd
  have htail : 0 ≤ B^j*(A j/q)^(1+d) :=
    mul_nonneg (pow_nonneg hB j) (Real.rpow_nonneg (div_nonneg (hA j) hq.le) _)
  have h2 : C*q^d*B^j*(A j/q)^(1+d) ≤ C*q8^d*B^j*(A j/q)^(1+d) := by
    have h := mul_le_mul_of_nonneg_left hqd hC
    have h' := mul_le_mul_of_nonneg_right h htail
    simpa only [mul_assoc] using h'
  exact ⟨h1,h2⟩

/-- The source initial small-set inequality starts the normalized iteration. -/
private theorem dr810_initial_fraction_bound {n : ℕ} (θ ν : ℝ)
    (hθ : θ ∈ Icc (1/2:ℝ) 1) (hν : 0 ≤ ν)
    (A : Set (PParabolic.Space n × ℝ))
    (hsmall : volume A ≤ ENNReal.ofReal ν * volume
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Ioo (-θ) 0)) :
    (volume A).toReal / (volume
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Ioo (-θ) 0)).toReal ≤ ν := by
  let K : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 8}
  let Q : Set (PParabolic.Space n × ℝ) := K ×ˢ Ioo (-θ) 0
  have hvol := dr810_initial_cylinder_volume (n:=n) θ hθ
  have hqpos : 0 < (volume Q).toReal := hvol.2.2.1
  have hK : K = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube (0:PParabolic.Space n) 8 := rfl
  have hKtop : volume K ≠ ⊤ := by
    rw [hK,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_volume _ (by norm_num)]
    exact ENNReal.ofReal_ne_top
  have hQtop : volume Q ≠ ⊤ := by
    rw [hvol.1]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKtop
  have hfinite : ENNReal.ofReal ν * volume Q ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQtop
  have hreal := ENNReal.toReal_mono hfinite hsmall
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hν] at hreal
  exact (div_le_iff₀ hqpos).2 hreal

/-- The actual source low sets decrease at successive indices. -/
private theorem dr810_low_set_nested {n : ℕ} (p : PParabolic.Exponent) (θ : ℝ) (hθ : 0 ≤ θ)
    (V : PParabolic.Space n × ℝ → ℝ) (j : ℕ) :
    let A : ℕ → Set (PParabolic.Space n × ℝ) := fun m =>
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^m} ×ˢ
        Ioo (-θ*((4+4/(2:ℝ)^m)/8)^p.val) 0) ∩
          {z | V z < 1/2+1/(2:ℝ)^(m+1)}
    A (j+1) ⊆ A j := by
  dsimp only
  have htwo : 0 < (2:ℝ)^j := pow_pos (by norm_num) _
  have hj : 1/(2:ℝ)^(j+1) ≤ 1/(2:ℝ)^j := by
    rw [pow_succ]
    apply div_le_div_of_nonneg_left zero_le_one htwo
    nlinarith only [htwo]
  have hk : 1/(2:ℝ)^(j+1+1) ≤ 1/(2:ℝ)^(j+1) := by
    have hp : 0 < (2:ℝ)^(j+1) := pow_pos (by norm_num) _
    rw [pow_succ]
    apply div_le_div_of_nonneg_left zero_le_one hp
    nlinarith only [hp]
  have hr : 4+4/(2:ℝ)^(j+1) ≤ 4+4/(2:ℝ)^j := by
    have h := mul_le_mul_of_nonneg_left hj (show (0:ℝ) ≤ 4 by norm_num)
    simpa only [div_eq_mul_inv,one_mul,add_comm] using add_le_add_left h 4
  have hbase : 0 ≤ (4+4/(2:ℝ)^(j+1))/8 := by positivity
  have hp : ((4+4/(2:ℝ)^(j+1))/8)^p.val ≤ ((4+4/(2:ℝ)^j)/8)^p.val :=
    Real.rpow_le_rpow hbase (by linarith) p.pos.le
  have ht : -θ*((4+4/(2:ℝ)^j)/8)^p.val ≤
      -θ*((4+4/(2:ℝ)^(j+1))/8)^p.val := by nlinarith only [hp,hθ]
  intro z hz
  refine ⟨⟨?_,⟨lt_of_le_of_lt ht hz.1.2.1,hz.1.2.2⟩⟩,?_⟩
  · intro i
    exact lt_of_lt_of_le (hz.1.1 i) hr
  · change V z < 1/2+1/(2:ℝ)^(j+1)
    have hzval : V z < 1/2+1/(2:ℝ)^(j+1+1) := hz.2
    linarith only [hzval,hk]

/-- Apply the strict threshold to the original source small-set premise. -/
private theorem dr810_source_iteration_receiver {n : ℕ} (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (C B : ℝ) (hC : 0 < C) (hB : 1 < B) :
    let d : ℝ := 1/((n:ℝ)+2)
    ∃ ν : ℝ, 0 < ν ∧ ν < min 1 (C^(-1/d)*B^(-1/d^2)) ∧
      ∀ (θ : ℝ), θ ∈ Icc (1/2:ℝ) 1 → ∀ (V : PParabolic.Space n × ℝ → ℝ),
      let K : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 8}
      let Q0 : Set (PParabolic.Space n × ℝ) := K ×ˢ Ioo (-θ) 0
      let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
        ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
          Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0) ∩
            {z | V z < 1/2+1/(2:ℝ)^(j+1)}
      let Y : ℕ → ℝ := fun j => (volume (A j)).toReal/(volume Q0).toReal
      (∀ j, Y (j+1) ≤ C*B^j*(Y j)^(1+d)) →
      volume (A 0) ≤ ENNReal.ofReal ν * volume Q0 →
      Y 0 ≤ ν ∧
      (∀ j, Y j ≤ C^(-((n:ℝ)+2))*B^(-((n:ℝ)+2)*(j:ℝ)-((n:ℝ)+2)^2)) ∧
      Tendsto Y atTop (𝓝 0) ∧
      (∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4} ×ˢ
          Ioo (-θ*(2:ℝ)^(-p.val)) 0), (1/2:ℝ) ≤ V z) ∧
      (1/4:ℝ) < (2:ℝ)^(-p.val) ∧
      (∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4} ×ˢ
          Ioo (-θ/4) 0), (1/2:ℝ) ≤ V z) := by
  obtain ⟨ν,hν,hνsmall,hreceive⟩ := dr810_recurrence_receiver (n:=n) p hp2 C B hC hB
  refine ⟨ν,hν,hνsmall,?_⟩
  intro θ hθ V
  dsimp only
  intro hrec hsmall
  let K : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 8}
  let Q0 : Set (PParabolic.Space n × ℝ) := K ×ˢ Ioo (-θ) 0
  let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
      Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0) ∩
        {z | V z < 1/2+1/(2:ℝ)^(j+1)}
  let Y : ℕ → ℝ := fun j => (volume (A j)).toReal/(volume Q0).toReal
  have hYsmall : Y 0 ≤ ν := dr810_initial_fraction_bound θ ν hθ hν.le (A 0) hsmall
  have hqpos : 0 < (volume Q0).toReal := (dr810_initial_cylinder_volume (n:=n) θ hθ).2.2.1
  have hθpos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ.1
  exact ⟨hYsmall,hreceive θ hθpos V (volume Q0).toReal hqpos hrec hYsmall⟩

/-- The second cutoff has full-cylinder energy and zero-trace slices. -/
private theorem dr810_full_product_carrier {n : ℕ} (p : PParabolic.Exponent) (θ : ℝ)
    (hθ : θ ∈ Icc (1/2:ℝ) 1) (j : ℕ) (U : Set (PParabolic.Space n × ℝ))
    (hU : closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ
      Icc (-θ) 0 ⊆ U)
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U V G) (η : PParabolic.Space n × ℝ → ℝ)
    (hηsmooth : ContDiff ℝ (⊤:ℕ∞) η) (hηcompact : HasCompactSupport η)
    (E : Set (PParabolic.Space n))
    (hEsub : closure E ⊆ {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j})
    (hEsupport : ∀ t, t ≤ 0 → tsupport (fun x => η (x,t)) ⊆ E) :
    let r : ℝ := 4+4/(2:ℝ)^j
    let k : ℝ := 1/2+1/(2:ℝ)^(j+1)
    let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < r}
    let a : ℝ := -θ*(r/8)^p.val
    let F : PParabolic.Space n × ℝ → ℝ := fun z => η z*max (k-V z) 0
    let HF : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
      η z • (if V z < k then -G z else 0) + max (k-V z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a 0 F HF ∧
      ∀ᵐ t ∂volume.restrict (Ioo a 0), ∃ f : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => F (x,t)) =ᵐ[volume.restrict D] f.toFun ∧
        (fun x => HF (x,t)) =ᵐ[volume.restrict D]
          (fun x => PParabolic.HilbertVec.ofVec (f.grad x)) := by
  let r : ℝ := 4+4/(2:ℝ)^j
  let k : ℝ := 1/2+1/(2:ℝ)^(j+1)
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < r}
  let K : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 8}
  let a : ℝ := -θ*(r/8)^p.val
  have hr : 0 < r := by dsimp [r]; positivity
  have hθpos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ.1
  have ha : a < 0 := by
    dsimp [a]
    simpa only [neg_mul] using
      (neg_lt_zero.mpr (mul_pos hθpos
        (Real.rpow_pos_of_pos (show 0 < r/8 by positivity) p.val)))
  have hp : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hrle : r ≤ 8 := by
    dsimp [r]
    have heq : 4/(2:ℝ)^j = 4*(1/2:ℝ)^j := by
      rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, inv_pow]
      ring
    rw [heq]
    linarith
  have hDsub : D ⊆ K := by
    intro x hx i
    exact lt_of_lt_of_le (hx i) hrle
  have hDopen : IsOpen D := by
    have h := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_open_compact
      (0:PParabolic.Space n) hr).1
    exact h
  have hDcompact : IsCompact (closure D) := by
    have h := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_open_compact
      (0:PParabolic.Space n) hr).2
    exact h
  have hratio : r/8 ≤ 1 := by linarith
  have hrpow : (r/8)^p.val ≤ 1 := Real.rpow_le_one (by positivity) hratio p.pos.le
  have halow : -θ ≤ a := by dsimp [a]; nlinarith [hrpow,hθpos]
  have hclosed : closure D ×ˢ Icc a 0 ⊆ U := by
    intro z hz
    apply hU
    exact ⟨closure_mono hDsub hz.1,halow.trans hz.2.1,hz.2.2⟩
  have hηD : ∀ t ∈ Ioo a 0, tsupport (fun x => η (x,t)) ⊆ D := by
    intro t ht x hx
    exact hEsub (subset_closure (hEsupport t ht.2.le hx))
  have hrawW : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => max (k-V z) 0)
      (fun z => if V z < k then -G z else 0) := hraw.lower_positivePart k
  exact PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_lower_truncation_product_carrier p k hrawW hDopen hDcompact ha
    hclosed η (hηsmooth.of_le (by simp)) hηcompact hηD

/-- The local energy inequality on a full-cylinder product with finite energy. -/
private theorem dr810_sobolev_from_energy (n : ℕ) (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r a b : ℝ), 0 < r → a < b →
      let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < r}
      let μx : Measure (PParabolic.Space n) := volume.restrict D
      let μt : Measure ℝ := volume.restrict (Ioo a b)
      let μ : Measure (PParabolic.Space n × ℝ) := μx.prod μt
      ∀ (f : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (E : ℝ≥0∞), E ≠ ⊤ →
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b f g →
        (∀ᵐ t ∂μt, ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
          (fun x => f (x,t)) =ᵐ[μx] w.toFun ∧
          (fun x => g (x,t)) =ᵐ[μx] (fun x => PParabolic.HilbertVec.ofVec (w.grad x))) →
        essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (f (x,t)^2)) μt +
          (∫⁻ z, ENNReal.ofReal (‖g z‖^p.val) ∂μ) ≤ E →
        (∫⁻ z, ‖f z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂μ) ≤
          ENNReal.ofReal C * E^(1+p.val/(n:ℝ)) := by
  obtain ⟨C,hC,hSob⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.exists_dr2_parabolic_sobolev n hn p
  refine ⟨C,hC,?_⟩
  intro r a b hr hab
  dsimp only
  intro f g E hEfin henergy hslices hbound
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < r}
  let μx : Measure (PParabolic.Space n) := volume.restrict D
  let μt : Measure ℝ := volume.restrict (Ioo a b)
  let μ : Measure (PParabolic.Space n × ℝ) := μx.prod μt
  let S : ℝ≥0∞ := essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (f (x,t)^2)) μt
  let α : ℝ := p.val/(n:ℝ)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hα : 0 ≤ α := div_nonneg p.pos.le hn0.le
  have hSbound : S ≤ E := (le_add_right le_rfl).trans hbound
  have hSfinite : S ≠ ⊤ := ne_top_of_le_ne_top hEfin hSbound
  have hfull : ∀ᵐ t ∂μt, ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => f (x,t)) =ᵐ[μx] w.toFun ∧
      (fun x => g (x,t)) =ᵐ[μx] (fun x => PParabolic.HilbertVec.ofVec (w.grad x)) ∧
      MemLp (fun x => f (x,t)) 2 μx := by
    filter_upwards [hslices, ENNReal.ae_le_essSup (μ:=μt)
      (fun t => ∫⁻ x in D, ENNReal.ofReal (f (x,t)^2))] with t hslice ht
    obtain ⟨w,hw,hg⟩ := hslice
    have hmeas : AEStronglyMeasurable (fun x => f (x,t)) μx :=
      w.toW1pFunction.memLp.aestronglyMeasurable.congr hw.symm
    have hfin : (∫⁻ x in D, ENNReal.ofReal (f (x,t)^2)) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt ht (lt_top_iff_ne_top.mpr hSfinite))
    have hm : AEMeasurable (fun x => ENNReal.ofReal (f (x,t)^2)) μx :=
      (hmeas.aemeasurable.pow_const 2).ennreal_ofReal
    have hi : Integrable (fun x => f (x,t)^2) μx := by
      have hh := integrable_toReal_of_lintegral_ne_top hm hfin
      convert hh using 1
      funext x
      exact (ENNReal.toReal_ofReal (sq_nonneg (f (x,t)))).symm
    exact ⟨w,hw,hg,(memLp_two_iff_integrable_sq hmeas).2 hi⟩
  have hSeq (t : ℝ) :
      (∫⁻ x in D, ENNReal.ofReal (f (x,t)^2)) =
      ∫⁻ x in D, ‖f (x,t)‖ₑ^(2:ℝ) := by
    apply lintegral_congr_ae
    filter_upwards with x
    rw [Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),Real.rpow_two,sq_abs]
  have hSeq' : S = essSup (fun t => ∫⁻ x, ‖f (x,t)‖ₑ^(2:ℝ) ∂μx) μt :=
    essSup_congr_ae (ae_of_all μt hSeq)
  have hSfinite' : essSup (fun t => ∫⁻ x, ‖f (x,t)‖ₑ^(2:ℝ) ∂μx) μt ≠ ⊤ := by
    rw [← hSeq']
    exact hSfinite
  have hJoint : AEStronglyMeasurable f μ := henergy.value_memLp.aestronglyMeasurable
  have hGrad : MemLp g p.q μ := henergy.gradient_memLp
  have hSob' := hSob (0:PParabolic.Space n) r hr a b hab f g hJoint hGrad hfull hSfinite'
  rw [← hSeq'] at hSob'
  have hgBound : (∫⁻ z, ENNReal.ofReal (‖g z‖^p.val) ∂μ) ≤ E :=
    (le_add_left le_rfl).trans hbound
  have hgEq : (∫⁻ z, ‖g z‖ₑ^p.val ∂μ) =
      ∫⁻ z, ENNReal.ofReal (‖g z‖^p.val) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards with z
    rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
  have hgBound' : (∫⁻ z, ‖g z‖ₑ^p.val ∂μ) ≤ E := hgEq.trans_le hgBound
  have hpow : S^α ≤ E^α := ENNReal.rpow_le_rpow hSbound hα
  have hmoment : (∫⁻ z, ‖f z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂μ) ≤
      ENNReal.ofReal C * E^α * E := by
    calc
      _ ≤ ENNReal.ofReal C * S^α * (∫⁻ z, ‖g z‖ₑ^p.val ∂μ) := hSob'
      _ ≤ ENNReal.ofReal C * E^α * E := by gcongr
  have hpower : E^α*E = E^(1+α) := by
    calc
      _ = E^α*E^(1:ℝ) := by rw [ENNReal.rpow_one]
      _ = E^(α+1) := (ENNReal.rpow_add_of_nonneg α 1 hα zero_le_one).symm
      _ = E^(1+α) := by rw [add_comm]
  rw [← hpower]
  simpa only [mul_assoc] using hmoment

/-- Apply the Sobolev energy bridge to the actual source truncation product. -/
private theorem dr810_product_sobolev_bound {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (θ : ℝ), θ ∈ Icc (1/2:ℝ) 1 → ∀ j : ℕ,
      let r : ℝ := 4+4/(2:ℝ)^j
      let k : ℝ := 1/2+1/(2:ℝ)^(j+1)
      let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < r}
      let a : ℝ := -θ*(r/8)^p.val
      let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a 0
      ∀ (U : Set (PParabolic.Space n × ℝ)),
        closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (-θ) 0 ⊆ U →
      ∀ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U V G →
      ∀ (η : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ (⊤:ℕ∞) η → HasCompactSupport η →
      ∀ E : Set (PParabolic.Space n), closure E ⊆ D →
        (∀ t, t ≤ 0 → tsupport (fun x => η (x,t)) ⊆ E) →
      ∀ H : ℝ, 0 ≤ H →
      let A : Set (PParabolic.Space n × ℝ) := Q ∩ {z | V z < k}
      let F : PParabolic.Space n × ℝ → ℝ := fun z => η z*max (k-V z) 0
      let HF : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
        η z • (if V z < k then -G z else 0) + max (k-V z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z
      essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (F (x,t)^2))
        (volume.restrict (Ioo a 0)) +
          (∫⁻ z, ENNReal.ofReal (‖HF z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a 0) ≤
        ENNReal.ofReal H * ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume A →
      (∫⁻ z, ‖F z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a 0) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal H * ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume A)^
            (1+p.val/(n:ℝ)) := by
  obtain ⟨C,hC,hSob⟩ := dr810_sobolev_from_energy n hn p
  refine ⟨C,hC,?_⟩
  intro θ hθ j
  dsimp only
  intro U hU V G hraw η hηsmooth hηcompact E hEsub hEsupport H _hH hbound
  let r : ℝ := 4+4/(2:ℝ)^j
  let k : ℝ := 1/2+1/(2:ℝ)^(j+1)
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < r}
  let a : ℝ := -θ*(r/8)^p.val
  let A : Set (PParabolic.Space n × ℝ) := (D ×ˢ Ioo a 0) ∩ {z | V z < k}
  let F : PParabolic.Space n × ℝ → ℝ := fun z => η z*max (k-V z) 0
  let HF : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    η z • (if V z < k then -G z else 0) + max (k-V z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z
  let M : ℝ≥0∞ := ENNReal.ofReal H * ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume A
  have hr : 0 < r := by dsimp [r]; positivity
  have hθpos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ.1
  have ha : a < 0 := by
    dsimp [a]
    simpa only [neg_mul] using (neg_lt_zero.mpr (mul_pos hθpos
      (Real.rpow_pos_of_pos (show 0 < r/8 by positivity) p.val)))
  have hAfinite : volume A ≠ ⊤ := dr810_low_set_finite p θ V j
  have hMfinite : M ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hAfinite
  obtain ⟨hprod,hslices⟩ := dr810_full_product_carrier p θ hθ j U hU V G hraw η
    hηsmooth hηcompact E hEsub hEsupport
  have hsob := hSob r a 0 hr ha F HF M hMfinite hprod hslices
  have hbound' : essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (F (x,t)^2))
      (volume.restrict (Ioo a 0)) +
      (∫⁻ z, ENNReal.ofReal (‖HF z‖^p.val)
        ∂((volume.restrict D).prod (volume.restrict (Ioo a 0)))) ≤ M := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hbound
  have hout := hsob hbound'
  simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hout

/-- The product satisfies the moment estimate under the stated energy bound. -/
private theorem dr810_actual_product_moment {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ Cs H : ℝ, 0 < Cs ∧ 0 < H ∧
      ∀ (θ : ℝ), θ ∈ Icc (1/2:ℝ) 1 → ∀ j : ℕ,
      let r : ℝ := 4+4/(2:ℝ)^j
      let k : ℝ := 1/2+1/(2:ℝ)^(j+1)
      let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < r}
      let a : ℝ := -θ*(r/8)^p.val
      let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a 0
      ∃ (η : PParabolic.Space n × ℝ → ℝ) (E : Set (PParabolic.Space n)),
        ContDiff ℝ (⊤:ℕ∞) η ∧ HasCompactSupport η ∧ closure E ⊆ D ∧
        (∀ t, t ≤ 0 → tsupport (fun x => η (x,t)) ⊆ E) ∧
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (-θ) 0 ⊆ U →
      ∀ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
        0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U V G →
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
          0 ≤ ∫ z, (-V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
            δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
            c*V z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
        (∀ᵐ z ∂volume.restrict U, 0 ≤ V z) →
      let A : Set (PParabolic.Space n × ℝ) := Q ∩ {z | V z < k}
      let F : PParabolic.Space n × ℝ → ℝ := fun z => η z*max (k-V z) 0
      let HF : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
        η z • (if V z < k then -G z else 0) + max (k-V z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z
      (essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (F (x,t)^2))
        (volume.restrict (Ioo a 0)) +
          (∫⁻ z, ENNReal.ofReal (‖HF z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a 0) ≤
        ENNReal.ofReal H * ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume A) ∧
      (∫⁻ z, ‖F z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a 0) ≤
        ENNReal.ofReal Cs *
          (ENNReal.ofReal H * ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume A)^
            (1+p.val/(n:ℝ)) ∧
      (∀ z ∈ ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^(j+1)} ×ˢ
          Ioo (-θ*((4+4/(2:ℝ)^(j+1))/8)^p.val) 0) ∩
            {z | V z < 1/2+1/(2:ℝ)^(j+1+1)}, 1/(2:ℝ)^(j+2) ≤ F z) ∧
      (∀ z, z.2 < 0 → z ∉ A → F z = 0) := by
  obtain ⟨Cs,hCs,hSob⟩ := dr810_product_sobolev_bound hn p
  obtain ⟨C89,H,_hC89,hH,_hformula,hcut⟩ :=
    dr810_step2_energy_composed hn p hp1 hp2 δ hδ
  refine ⟨Cs,H,hCs,hH,?_⟩
  intro θ hθ j
  obtain ⟨ζ,η,Lζ,Lη,ε,E,hLζ,hLη,hsζ,hsη,hcζ,hcη,hrζ,hrη,hbottom,hε,
    hmargin,hζsupport,hEopen,hEcompact,hEsub,hEsupport,hgradζ,hgradη,htimeζ,htimeη,
    hplateau,hnested,hgap,hdata⟩ := hcut θ hθ j
  refine ⟨η,E,hsη,hcη,hEsub,hEsupport,?_⟩
  intro U hU hUsub V G c hc hraw hweak hnonneg
  have h := hdata U hU hUsub V G c hc hraw hweak hnonneg
  rcases h with ⟨hhom,htrunc,hrange,hfirst,hproduct,hmeasure,herror,hgrad,hgrad_n,henergy,henergyFull⟩
  have hmoment := hSob θ hθ j U hUsub V G hraw η hsη hcη E hEsub hEsupport H hH.le henergy
  refine ⟨henergy,hmoment,?_,?_⟩
  · intro z hz
    have hrnext : 0 < 4+4/(2:ℝ)^(j+1) := by positivity
    have hx : dist z.1 0 < 4+4/(2:ℝ)^(j+1) := by
      rw [dist_eq_norm]
      apply (pi_norm_lt_iff hrnext).2
      intro i
      simpa only [Pi.zero_apply,sub_zero,Real.norm_eq_abs] using hz.1.1 i
    have hηone := hplateau z.1 z.2 hx hz.1.2.1 hz.1.2.2
    have hv : V z < (1/2:ℝ)+1/(2:ℝ)^(j+1+1) := hz.2
    have hlevel : V z < (1/2:ℝ)+1/(2:ℝ)^(j+2) := by
      simpa only [Nat.add_assoc] using hv
    exact dr810_level_gap j (V z) (η z) hηone hlevel
  · intro z ht hz
    have hEsub' : E ⊆ {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} :=
      fun x hx => hEsub (subset_closure hx)
    exact dr810_product_zero_outside _ E _ _ V η ζ hEsub' hEsupport hbottom hnested z ht hz

private theorem dr810_holder_energy_powers (n : ℕ) (hn : 0 < n) (p : PParabolic.Exponent)
    (S L V P : ℝ≥0∞)
    (hP : P ≤ S*(L*V)^(1+p.val/(n:ℝ))) :
    P^(1/(p.val*(n+2)/(n:ℝ)))*V^(1-1/(p.val*(n+2)/(n:ℝ))) ≤
      S^(1/(p.val*(n+2)/(n:ℝ))) * L^(((n:ℝ)+p.val)/(p.val*(n+2))) *
        V^(1+1/((n:ℝ)+2)) := by
  let q := p.val*(n+2)/(n:ℝ)
  let γ := ((n:ℝ)+p.val)/(p.val*(n+2))
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hq : 1 < q := by
    dsimp only [q]
    apply (lt_div_iff₀ hn0).2
    have h := mul_pos (sub_pos.mpr p.one_lt) hn0
    nlinarith only [h,p.pos]
  have hqi : 0 ≤ 1/q := div_nonneg zero_le_one (zero_lt_one.trans hq).le
  have hγ : 0 ≤ γ := by
    dsimp only [γ]
    exact div_nonneg (add_nonneg (Nat.cast_nonneg n) p.pos.le)
      (mul_pos p.pos (by positivity)).le
  have hθ : 0 ≤ 1-1/q := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hq)).2 hq.le)
  have heγ : (1+p.val/(n:ℝ))*(1/q) = γ := by
    dsimp only [q,γ]
    field_simp [hn0.ne',p.pos.ne']
  have heV : γ+(1-1/q) = 1+1/((n:ℝ)+2) := by
    dsimp only [q,γ]
    field_simp [hn0.ne',p.pos.ne']
    ring
  have h := mul_le_mul' (ENNReal.rpow_le_rpow hP hqi) (le_refl (V^(1-1/q)))
  change P^(1/q)*V^(1-1/q) ≤ _
  calc
    _ ≤ (S*(L*V)^(1+p.val/(n:ℝ)))^(1/q)*V^(1-1/q) := h
    _ = (S^(1/q)*(L*V)^γ)*V^(1-1/q) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hqi,← ENNReal.rpow_mul,heγ]
    _ = S^(1/q)*L^γ*(V^γ*V^(1-1/q)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hγ]
      ac_rfl
    _ = _ := by rw [← ENNReal.rpow_add_of_nonneg _ _ hγ hθ,heV]



/-- The exact fixed-radius Hölder recurrence from a source moment bound. -/
private theorem dr810_holder_recurrence {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (n : ℕ) (hn : 0 < n) (p : PParabolic.Exponent) (Cs H : ℝ) (hCs : 0 < Cs) (hH : 0 < H)
    (j : ℕ) (A Bset : Set α) (hAfinite : μ A ≠ ⊤) (hBmeas : NullMeasurableSet Bset μ)
    (hBA : Bset ⊆ A) (f : α → ℝ) (hf : AEStronglyMeasurable f μ)
    (hgap : ∀ x ∈ Bset, 1/(2:ℝ)^(j+2) ≤ f x)
    (hmoment : (∫⁻ x, ‖f x‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂μ) ≤
      ENNReal.ofReal Cs *
        (ENNReal.ofReal (H*(2:ℝ)^(p.val*(j:ℝ)))*μ A)^(1+p.val/(n:ℝ))) :
    let s : ℝ := p.val*((n:ℝ)+2)/(n:ℝ)
    let β : ℝ := ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))
    let d : ℝ := 1/((n:ℝ)+2)
    let Cstar : ℝ := 4*Cs^(1/s)*H^β
    let B : ℝ := (2:ℝ)^(1+p.val*β)
    1 < B ∧ (μ Bset).toReal ≤ Cstar*B^j*(μ A).toReal^(1+d) := by
  let s : ℝ := p.val*((n:ℝ)+2)/(n:ℝ)
  let β : ℝ := ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))
  let d : ℝ := 1/((n:ℝ)+2)
  let L : ℝ := H*(2:ℝ)^(p.val*(j:ℝ))
  let P : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ^s ∂μ
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hs : 1 < s := by
    dsimp [s]
    apply (lt_div_iff₀ hn0).2
    have h := mul_pos (sub_pos.mpr p.one_lt) hn0
    nlinarith only [h,p.pos]
  have hβ : 0 < β := by
    dsimp [β]
    exact div_pos (add_pos hn0 p.pos) (mul_pos p.pos (by positivity))
  have hd : 0 < d := by dsimp [d]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hgap0 : 0 ≤ 1/(2:ℝ)^(j+2) := by positivity
  have hraw := PParabolic.Regularity.Internal.lower_set_holder μ (⟨s,hs⟩ : PParabolic.Exponent) f hf A Bset hBmeas hBA
    (1/(2:ℝ)^(j+2)) hgap
  have hm : P ≤ ENNReal.ofReal Cs*(ENNReal.ofReal L*μ A)^(1+p.val/(n:ℝ)) := hmoment
  have hpowers := dr810_holder_energy_powers n hn p (ENNReal.ofReal Cs) (ENNReal.ofReal L) (μ A) P hm
  have hh := hraw.trans hpowers
  have hright : ENNReal.ofReal Cs^(1/s)*ENNReal.ofReal L^β*(μ A)^(1+d) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one (zero_lt_one.trans hs).le) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hβ.le ENNReal.ofReal_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg (by linarith [hd]) hAfinite)
  have hreal : (1/(2:ℝ)^(j+2))*(μ Bset).toReal ≤
      Cs^(1/s)*L^β*(μ A).toReal^(1+d) := by
    have h := ENNReal.toReal_mono hright hh
    simpa only [ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal hCs.le,
      ENNReal.toReal_ofReal hL.le,ENNReal.toReal_ofReal hgap0] using h
  have hB : 1 < (2:ℝ)^(1+p.val*β) := by
    have hp : 0 < 1+p.val*β := add_pos zero_lt_one (mul_pos p.pos hβ)
    simpa only [Real.one_rpow] using
      Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2) hp
  refine ⟨hB,?_⟩
  have htwopos : 0 < (2:ℝ)^(j+2) := pow_pos (by norm_num) _
  have hscaled : (μ Bset).toReal ≤
      (2:ℝ)^(j+2)*(Cs^(1/s)*L^β*(μ A).toReal^(1+d)) := by
    have h := mul_le_mul_of_nonneg_left hreal htwopos.le
    have heq : (2:ℝ)^(j+2) * (1/(2:ℝ)^(j+2)) = 1 := by
      field_simp
    rw [← mul_assoc,heq,one_mul] at h
    exact h
  have hbase : ((2:ℝ)^(1+p.val*β))^j =
      (2:ℝ)^(j:ℝ)*(2:ℝ)^(p.val*(j:ℝ)*β) := by
    rw [← Real.rpow_natCast ((2:ℝ)^(1+p.val*β)) j,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    have he : (1+p.val*β)*(j:ℝ) = (j:ℝ)+p.val*(j:ℝ)*β := by ring
    rw [he,Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  have hcoeff : (2:ℝ)^(j+2)*(Cs^(1/s)*L^β) =
      (4*Cs^(1/s)*H^β)*((2:ℝ)^(1+p.val*β))^j := by
    dsimp [L]
    rw [Real.mul_rpow hH.le (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),hbase,pow_add,
      ← Real.rpow_natCast (2:ℝ) j]
    norm_num
    ring
  calc
    _ ≤ (2:ℝ)^(j+2)*(Cs^(1/s)*L^β*(μ A).toReal^(1+d)) := hscaled
    _ = (4*Cs^(1/s)*H^β)*((2:ℝ)^(1+p.val*β))^j*(μ A).toReal^(1+d) := by
      rw [← hcoeff]
      ring

/-- Every source cylinder lies in the initial cylinder and its neighborhood. -/
private theorem dr810_level_cylinder_subset {n : ℕ} (p : PParabolic.Exponent) (θ : ℝ)
    (hθ : θ ∈ Icc (1/2:ℝ) 1) (j : ℕ) :
    ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
      Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0) ⊆
    ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Ioo (-θ) 0) := by
  let r : ℝ := 4+4/(2:ℝ)^j
  have hr : 0 < r := by dsimp [r]; positivity
  have hθ0 : 0 ≤ θ := le_trans (by norm_num) hθ.1
  have hp : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hrle : r ≤ 8 := by
    dsimp [r]
    have heq : 4/(2:ℝ)^j = 4*(1/2:ℝ)^j := by
      rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, inv_pow]
      ring
    rw [heq]
    linarith
  have hratio : r/8 ≤ 1 := by linarith
  have hrpow : (r/8)^p.val ≤ 1 := Real.rpow_le_one (by positivity) hratio p.pos.le
  have ha : -θ ≤ -θ*(r/8)^p.val := by nlinarith [hrpow,hθ0]
  intro z hz
  refine ⟨?_,⟨lt_of_le_of_lt ha hz.2.1,hz.2.2⟩⟩
  intro i
  exact lt_of_lt_of_le (hz.1 i) hrle

/-- The fixed-radius recurrence on the original source low sets. -/
private theorem dr810_actual_moment_with_sobolev {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2) (Cs : ℝ)
    (hSob :
∀ (θ : ℝ), θ ∈ Icc (1/2:ℝ) 1 → ∀ j : ℕ,
      let r : ℝ := 4+4/(2:ℝ)^j
      let k : ℝ := 1/2+1/(2:ℝ)^(j+1)
      let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < r}
      let a : ℝ := -θ*(r/8)^p.val
      let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a 0
      ∀ (U : Set (PParabolic.Space n × ℝ)),
        closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (-θ) 0 ⊆ U →
      ∀ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U V G →
      ∀ (η : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ (⊤:ℕ∞) η → HasCompactSupport η →
      ∀ E : Set (PParabolic.Space n), closure E ⊆ D →
        (∀ t, t ≤ 0 → tsupport (fun x => η (x,t)) ⊆ E) →
      ∀ H : ℝ, 0 ≤ H →
      let A : Set (PParabolic.Space n × ℝ) := Q ∩ {z | V z < k}
      let F : PParabolic.Space n × ℝ → ℝ := fun z => η z*max (k-V z) 0
      let HF : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
        η z • (if V z < k then -G z else 0) + max (k-V z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z
      essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (F (x,t)^2))
        (volume.restrict (Ioo a 0)) +
          (∫⁻ z, ENNReal.ofReal (‖HF z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a 0) ≤
        ENNReal.ofReal H * ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume A →
      (∫⁻ z, ‖F z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a 0) ≤
        ENNReal.ofReal Cs *
          (ENNReal.ofReal H * ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume A)^
            (1+p.val/(n:ℝ))) (δ : ℝ) (hδ : 0 < δ) :
    ∃ H : ℝ, 0 < H ∧
      ∀ (θ : ℝ), θ ∈ Icc (1/2:ℝ) 1 → ∀ j : ℕ,
      let r : ℝ := 4+4/(2:ℝ)^j
      let k : ℝ := 1/2+1/(2:ℝ)^(j+1)
      let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < r}
      let a : ℝ := -θ*(r/8)^p.val
      let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a 0
      ∃ (η : PParabolic.Space n × ℝ → ℝ) (E : Set (PParabolic.Space n)),
        ContDiff ℝ (⊤:ℕ∞) η ∧ HasCompactSupport η ∧ closure E ⊆ D ∧
        (∀ t, t ≤ 0 → tsupport (fun x => η (x,t)) ⊆ E) ∧
        (∃ (ζ : PParabolic.Space n × ℝ → ℝ) (Lζ Lη : ℝ≥0) (ε : ℝ),
          LipschitzWith Lζ ζ ∧ LipschitzWith Lη η ∧
          ContDiff ℝ (⊤:ℕ∞) ζ ∧ HasCompactSupport ζ ∧
          (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧ (∀ z, 0 ≤ η z ∧ η z ≤ 1) ∧
          (∀ x t, t ≤ a → ζ (x,t) = 0) ∧ 0 < ε ∧
          (∀ t, tsupport (fun x => ζ (x,t)) ⊆ Metric.closedBall (0:PParabolic.Space n) (r-ε)) ∧
          (∀ t, tsupport (fun x => ζ (x,t)) ⊆ closure D) ∧
          IsOpen E ∧ IsCompact (closure E) ∧
          (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
          (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
          (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤
            (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j) ∧
          (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η z| ≤
            (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j) ∧
          (∀ x t, dist x 0 < 4+4/(2:ℝ)^(j+1) →
            -θ*((4+4/(2:ℝ)^(j+1))/8)^p.val < t → t < 0 → η (x,t)=1) ∧
          (∀ z, z.2 ≤ 0 → η z ≠ 0 → ζ z = 1)) ∧
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (-θ) 0 ⊆ U →
      ∀ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
        0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U V G →
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
          0 ≤ ∫ z, (-V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
            δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
            c*V z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
        (∀ᵐ z ∂volume.restrict U, 0 ≤ V z) →
      let A : Set (PParabolic.Space n × ℝ) := Q ∩ {z | V z < k}
      let F : PParabolic.Space n × ℝ → ℝ := fun z => η z*max (k-V z) 0
      let HF : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
        η z • (if V z < k then -G z else 0) + max (k-V z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z
      (essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (F (x,t)^2))
        (volume.restrict (Ioo a 0)) +
          (∫⁻ z, ENNReal.ofReal (‖HF z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a 0) ≤
        ENNReal.ofReal H * ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume A) ∧
      (∫⁻ z, ‖F z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a 0) ≤
        ENNReal.ofReal Cs *
          (ENNReal.ofReal H * ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume A)^
            (1+p.val/(n:ℝ)) ∧
      (∀ z ∈ ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^(j+1)} ×ˢ
          Ioo (-θ*((4+4/(2:ℝ)^(j+1))/8)^p.val) 0) ∩
            {z | V z < 1/2+1/(2:ℝ)^(j+1+1)}, 1/(2:ℝ)^(j+2) ≤ F z) ∧
      (∀ z, z.2 < 0 → z ∉ A → F z = 0) := by
  obtain ⟨C89,H,_hC89,hH,_hformula,hcut⟩ :=
    dr810_step2_energy_composed hn p hp1 hp2 δ hδ
  refine ⟨H,hH,?_⟩
  intro θ hθ j
  obtain ⟨ζ,η,Lζ,Lη,ε,E,hLζ,hLη,hsζ,hsη,hcζ,hcη,hrζ,hrη,hbottom,hε,
    hmargin,hζsupport,hEopen,hEcompact,hEsub,hEsupport,hgradζ,hgradη,htimeζ,htimeη,
    hplateau,hnested,hgap,hdata⟩ := hcut θ hθ j
  refine ⟨η,E,hsη,hcη,hEsub,hEsupport,?_,?_⟩
  · exact ⟨ζ,Lζ,Lη,ε,hLζ,hLη,hsζ,hcζ,hrζ,hrη,hbottom,hε,hmargin,
      hζsupport,hEopen,hEcompact,hgradζ,hgradη,htimeζ,htimeη,hplateau,hnested⟩
  intro U hU hUsub V G c hc hraw hweak hnonneg
  have h := hdata U hU hUsub V G c hc hraw hweak hnonneg
  rcases h with ⟨hhom,htrunc,hrange,hfirst,hproduct,hmeasure,herror,hgrad,hgrad_n,henergy,henergyFull⟩
  have hmoment := hSob θ hθ j U hUsub V G hraw η hsη hcη E hEsub hEsupport H hH.le henergy
  refine ⟨henergy,hmoment,?_,?_⟩
  · intro z hz
    have hrnext : 0 < 4+4/(2:ℝ)^(j+1) := by positivity
    have hx : dist z.1 0 < 4+4/(2:ℝ)^(j+1) := by
      rw [dist_eq_norm]
      apply (pi_norm_lt_iff hrnext).2
      intro i
      simpa only [Pi.zero_apply,sub_zero,Real.norm_eq_abs] using hz.1.1 i
    have hηone := hplateau z.1 z.2 hx hz.1.2.1 hz.1.2.2
    have hv : V z < (1/2:ℝ)+1/(2:ℝ)^(j+1+1) := hz.2
    have hlevel : V z < (1/2:ℝ)+1/(2:ℝ)^(j+2) := by
      simpa only [Nat.add_assoc] using hv
    exact dr810_level_gap j (V z) (η z) hηone hlevel
  · intro z ht hz
    have hEsub' : E ⊆ {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} :=
      fun x hx => hEsub (subset_closure hx)
    exact dr810_product_zero_outside _ E _ _ V η ζ hEsub' hEsupport hbottom hnested z ht hz

private theorem dr810_recurrence_from_fixed_moment {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (δ Cs H : ℝ) (hCs : 0 < Cs) (hH : 0 < H)
    (hactual :
      ∀ (θ : ℝ), θ ∈ Icc (1/2:ℝ) 1 → ∀ j : ℕ,
      let r : ℝ := 4+4/(2:ℝ)^j
      let k : ℝ := 1/2+1/(2:ℝ)^(j+1)
      let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < r}
      let a : ℝ := -θ*(r/8)^p.val
      let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a 0
      ∃ (η : PParabolic.Space n × ℝ → ℝ) (E : Set (PParabolic.Space n)),
        ContDiff ℝ (⊤:ℕ∞) η ∧ HasCompactSupport η ∧ closure E ⊆ D ∧
        (∀ t, t ≤ 0 → tsupport (fun x => η (x,t)) ⊆ E) ∧
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (-θ) 0 ⊆ U →
      ∀ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
        0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U V G →
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
          0 ≤ ∫ z, (-V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
            δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
            c*V z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
        (∀ᵐ z ∂volume.restrict U, 0 ≤ V z) →
      let A : Set (PParabolic.Space n × ℝ) := Q ∩ {z | V z < k}
      let F : PParabolic.Space n × ℝ → ℝ := fun z => η z*max (k-V z) 0
      let HF : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
        η z • (if V z < k then -G z else 0) + max (k-V z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z
      (essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (F (x,t)^2))
        (volume.restrict (Ioo a 0)) +
          (∫⁻ z, ENNReal.ofReal (‖HF z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a 0) ≤
        ENNReal.ofReal H * ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume A) ∧
      (∫⁻ z, ‖F z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a 0) ≤
        ENNReal.ofReal Cs *
          (ENNReal.ofReal H * ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume A)^
            (1+p.val/(n:ℝ)) ∧
      (∀ z ∈ ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^(j+1)} ×ˢ
          Ioo (-θ*((4+4/(2:ℝ)^(j+1))/8)^p.val) 0) ∩
            {z | V z < 1/2+1/(2:ℝ)^(j+1+1)}, 1/(2:ℝ)^(j+2) ≤ F z) ∧
      (∀ z, z.2 < 0 → z ∉ A → F z = 0)) :
    ∀ (θ : ℝ), θ ∈ Icc (1/2:ℝ) 1 →
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (-θ) 0 ⊆ U →
    ∀ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
      0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U V G →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z, (-V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*V z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ V z) →
    let s : ℝ := p.val*((n:ℝ)+2)/(n:ℝ)
    let β : ℝ := ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))
    let d : ℝ := 1/((n:ℝ)+2)
    let Cstar : ℝ := 4*Cs^(1/s)*H^β
    let B : ℝ := (2:ℝ)^(1+p.val*β)
    let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
        Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0) ∩
          {z | V z < 1/2+1/(2:ℝ)^(j+1)}
    1 < B ∧ ∀ j, (volume (A (j+1))).toReal ≤
      Cstar*B^j*(volume (A j)).toReal^(1+d) := by
  intro θ hθ U hU hUsub V G c hc hraw hweak hnonneg
  dsimp only
  have hθ0 : 0 ≤ θ := le_trans (by norm_num) hθ.1
  let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
      Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0) ∩
        {z | V z < 1/2+1/(2:ℝ)^(j+1)}
  have hstep (j : ℕ) :
      1 < (2:ℝ)^(1+p.val*(((n:ℝ)+p.val)/(p.val*((n:ℝ)+2)))) ∧
      (volume (A (j+1))).toReal ≤
        (4*Cs^(1/(p.val*((n:ℝ)+2)/(n:ℝ)))*H^(((n:ℝ)+p.val)/(p.val*((n:ℝ)+2)))) *
          ((2:ℝ)^(1+p.val*(((n:ℝ)+p.val)/(p.val*((n:ℝ)+2)))))^j *
            (volume (A j)).toReal^(1+1/((n:ℝ)+2)) := by
    let r : ℝ := 4+4/(2:ℝ)^j
    let k : ℝ := 1/2+1/(2:ℝ)^(j+1)
    let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < r}
    let a : ℝ := -θ*(r/8)^p.val
    let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a 0
    let μ : Measure (PParabolic.Space n × ℝ) := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a 0
    obtain ⟨η,E,hsη,hcη,hEsub,hEsupport,hdata⟩ := hactual θ hθ j
    let F : PParabolic.Space n × ℝ → ℝ := fun z => η z*max (k-V z) 0
    obtain ⟨henergy,hmoment,hlevel,hzero⟩ := hdata U hU hUsub V G c hc hraw hweak hnonneg
    have hQsub0 := dr810_level_cylinder_subset (n:=n) p θ hθ j
    have hQsubU : Q ⊆ U := by
      intro z hz
      have hz0 := hQsub0 hz
      exact hUsub ⟨subset_closure hz0.1,hz0.2.1.le,hz0.2.2.le⟩
    have hμeq : μ = volume.restrict Q := PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict D a 0
    have hVmeas : AEStronglyMeasurable V μ := by
      rw [hμeq]
      exact hraw.1.mono_measure (Measure.restrict_mono_set volume hQsubU)
    have hQmeas (i : ℕ) : MeasurableSet
        ({x : PParabolic.Space n | ∀ t, |x t-(0:PParabolic.Space n) t| < 4+4/(2:ℝ)^i} ×ˢ
          Ioo (-θ*((4+4/(2:ℝ)^i)/8)^p.val) 0) := by
      have hr : 0 < 4+4/(2:ℝ)^i := by positivity
      have hopen := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_open_compact (0:PParabolic.Space n) hr).1
      exact hopen.measurableSet.prod measurableSet_Ioo
    have hAmeas (i : ℕ) : NullMeasurableSet (A i) μ := by
      exact (hQmeas i).nullMeasurableSet.inter
        (nullMeasurableSet_lt hVmeas.aemeasurable aemeasurable_const)
    have hnest : A (j+1) ⊆ A j := dr810_low_set_nested p θ hθ0 V j
    have hAsub : A j ⊆ Q := inter_subset_left
    have hBsub : A (j+1) ⊆ Q := hnest.trans hAsub
    have hAeq : μ (A j) = volume (A j) :=
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_source_cylinder_measure_identity D a 0 (A j) (hμeq ▸ hAmeas j) hAsub
    have hBeq : μ (A (j+1)) = volume (A (j+1)) :=
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_source_cylinder_measure_identity D a 0 (A (j+1)) (hμeq ▸ hAmeas (j+1)) hBsub
    have hAfinite : μ (A j) ≠ ⊤ := by rw [hAeq]; exact dr810_low_set_finite p θ V j
    have hprod := dr810_full_product_carrier p θ hθ j U hUsub V G hraw η hsη hcη E hEsub hEsupport
    have hf : AEStronglyMeasurable F μ := hprod.1.value_memLp.aestronglyMeasurable
    have hmoment' : (∫⁻ x, ‖F x‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂μ) ≤
        ENNReal.ofReal Cs *
          (ENNReal.ofReal (H*(2:ℝ)^(p.val*(j:ℝ)))*μ (A j))^(1+p.val/(n:ℝ)) := by
      rw [ENNReal.ofReal_mul hH.le,hAeq]
      exact hmoment
    have hholder := dr810_holder_recurrence μ n (by omega) p Cs H hCs hH j
      (A j) (A (j+1)) hAfinite (hAmeas (j+1)) hnest F hf hlevel hmoment'
    rw [hAeq,hBeq] at hholder
    exact hholder
  exact ⟨(hstep 0).1,fun j => (hstep j).2⟩

private theorem dr810_actual_low_set_recurrence {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ Cs H : ℝ, 0 < Cs ∧ 0 < H ∧
    ∀ (θ : ℝ), θ ∈ Icc (1/2:ℝ) 1 →
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (-θ) 0 ⊆ U →
    ∀ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
      0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U V G →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z, (-V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*V z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ V z) →
    let s : ℝ := p.val*((n:ℝ)+2)/(n:ℝ)
    let β : ℝ := ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))
    let d : ℝ := 1/((n:ℝ)+2)
    let Cstar : ℝ := 4*Cs^(1/s)*H^β
    let B : ℝ := (2:ℝ)^(1+p.val*β)
    let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
        Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0) ∩
          {z | V z < 1/2+1/(2:ℝ)^(j+1)}
    1 < B ∧ ∀ j, (volume (A (j+1))).toReal ≤
      Cstar*B^j*(volume (A j)).toReal^(1+d) := by
  obtain ⟨Cs,H,hCs,hH,hactual⟩ := dr810_actual_product_moment hn p hp1 hp2 δ hδ
  refine ⟨Cs,H,hCs,hH,?_⟩
  intro θ hθ U hU hUsub V G c hc hraw hweak hnonneg
  dsimp only
  have hθ0 : 0 ≤ θ := le_trans (by norm_num) hθ.1
  let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
      Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0) ∩
        {z | V z < 1/2+1/(2:ℝ)^(j+1)}
  have hstep (j : ℕ) :
      1 < (2:ℝ)^(1+p.val*(((n:ℝ)+p.val)/(p.val*((n:ℝ)+2)))) ∧
      (volume (A (j+1))).toReal ≤
        (4*Cs^(1/(p.val*((n:ℝ)+2)/(n:ℝ)))*H^(((n:ℝ)+p.val)/(p.val*((n:ℝ)+2)))) *
          ((2:ℝ)^(1+p.val*(((n:ℝ)+p.val)/(p.val*((n:ℝ)+2)))))^j *
            (volume (A j)).toReal^(1+1/((n:ℝ)+2)) := by
    let r : ℝ := 4+4/(2:ℝ)^j
    let k : ℝ := 1/2+1/(2:ℝ)^(j+1)
    let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < r}
    let a : ℝ := -θ*(r/8)^p.val
    let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a 0
    let μ : Measure (PParabolic.Space n × ℝ) := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a 0
    obtain ⟨η,E,hsη,hcη,hEsub,hEsupport,hdata⟩ := hactual θ hθ j
    let F : PParabolic.Space n × ℝ → ℝ := fun z => η z*max (k-V z) 0
    obtain ⟨henergy,hmoment,hlevel,hzero⟩ := hdata U hU hUsub V G c hc hraw hweak hnonneg
    have hQsub0 := dr810_level_cylinder_subset (n:=n) p θ hθ j
    have hQsubU : Q ⊆ U := by
      intro z hz
      have hz0 := hQsub0 hz
      exact hUsub ⟨subset_closure hz0.1,hz0.2.1.le,hz0.2.2.le⟩
    have hμeq : μ = volume.restrict Q := PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict D a 0
    have hVmeas : AEStronglyMeasurable V μ := by
      rw [hμeq]
      exact hraw.1.mono_measure (Measure.restrict_mono_set volume hQsubU)
    have hQmeas (i : ℕ) : MeasurableSet
        ({x : PParabolic.Space n | ∀ t, |x t-(0:PParabolic.Space n) t| < 4+4/(2:ℝ)^i} ×ˢ
          Ioo (-θ*((4+4/(2:ℝ)^i)/8)^p.val) 0) := by
      have hr : 0 < 4+4/(2:ℝ)^i := by positivity
      have hopen := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_open_compact (0:PParabolic.Space n) hr).1
      exact hopen.measurableSet.prod measurableSet_Ioo
    have hAmeas (i : ℕ) : NullMeasurableSet (A i) μ := by
      exact (hQmeas i).nullMeasurableSet.inter
        (nullMeasurableSet_lt hVmeas.aemeasurable aemeasurable_const)
    have hnest : A (j+1) ⊆ A j := dr810_low_set_nested p θ hθ0 V j
    have hAsub : A j ⊆ Q := inter_subset_left
    have hBsub : A (j+1) ⊆ Q := hnest.trans hAsub
    have hAeq : μ (A j) = volume (A j) :=
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_source_cylinder_measure_identity D a 0 (A j) (hμeq ▸ hAmeas j) hAsub
    have hBeq : μ (A (j+1)) = volume (A (j+1)) :=
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_source_cylinder_measure_identity D a 0 (A (j+1)) (hμeq ▸ hAmeas (j+1)) hBsub
    have hAfinite : μ (A j) ≠ ⊤ := by rw [hAeq]; exact dr810_low_set_finite p θ V j
    have hprod := dr810_full_product_carrier p θ hθ j U hUsub V G hraw η hsη hcη E hEsub hEsupport
    have hf : AEStronglyMeasurable F μ := hprod.1.value_memLp.aestronglyMeasurable
    have hmoment' : (∫⁻ x, ‖F x‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂μ) ≤
        ENNReal.ofReal Cs *
          (ENNReal.ofReal (H*(2:ℝ)^(p.val*(j:ℝ)))*μ (A j))^(1+p.val/(n:ℝ)) := by
      rw [ENNReal.ofReal_mul hH.le,hAeq]
      exact hmoment
    have hholder := dr810_holder_recurrence μ n (by omega) p Cs H hCs hH j
      (A j) (A (j+1)) hAfinite (hAmeas (j+1)) hnest F hf hlevel hmoment'
    rw [hAeq,hBeq] at hholder
    exact hholder
  exact ⟨(hstep 0).1,fun j => (hstep j).2⟩

/-- Normalized source recurrence and its measure-to-point receiver. -/
private theorem dr810_normalized_receiver {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ Cs H Cstar B C0 ν : ℝ,
      0 < Cs ∧ 0 < H ∧
      Cstar = 4*Cs^(1/(p.val*((n:ℝ)+2)/(n:ℝ)))*
        H^(((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))) ∧
      B = (2:ℝ)^(1+p.val*(((n:ℝ)+p.val)/(p.val*((n:ℝ)+2)))) ∧
      C0 = Cstar*((16:ℝ)^n)^(1/((n:ℝ)+2)) ∧
      0 < Cstar ∧ 1 < B ∧ 0 < C0 ∧ 0 < ν ∧
      ν < min 1 (C0^(-1/(1/((n:ℝ)+2)))*B^(-1/(1/((n:ℝ)+2))^2)) ∧
    ∀ (θ : ℝ), θ ∈ Icc (1/2:ℝ) 1 →
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (-θ) 0 ⊆ U →
    ∀ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
      0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U V G →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z, (-V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*V z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ V z) →
    let K : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 8}
    let Q0 : Set (PParabolic.Space n × ℝ) := K ×ˢ Ioo (-θ) 0
    let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
        Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0) ∩
          {z | V z < 1/2+1/(2:ℝ)^(j+1)}
    let Y : ℕ → ℝ := fun j => (volume (A j)).toReal/(volume Q0).toReal
    volume (A 0) ≤ ENNReal.ofReal ν * volume Q0 →
    (volume Q0).toReal = θ*(volume K).toReal ∧
    (volume Q0).toReal ≤ (volume K).toReal ∧
    (∀ j, Y (j+1) ≤ Cstar*((volume Q0).toReal)^(1/((n:ℝ)+2))*B^j*
          Y j^(1+1/((n:ℝ)+2)) ∧
      Cstar*((volume Q0).toReal)^(1/((n:ℝ)+2))*B^j*
          Y j^(1+1/((n:ℝ)+2)) ≤ C0*B^j*Y j^(1+1/((n:ℝ)+2))) ∧
    Y 0 ≤ ν ∧ Tendsto Y atTop (𝓝 0) ∧
    (∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4} ×ˢ
        Ioo (-θ*(2:ℝ)^(-p.val)) 0), (1/2:ℝ) ≤ V z) ∧
    (1/4:ℝ) < (2:ℝ)^(-p.val) ∧
    (∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4} ×ˢ
        Ioo (-θ/4) 0), (1/2:ℝ) ≤ V z) := by
  obtain ⟨Cs,H,hCs,hH,hsource⟩ := dr810_actual_low_set_recurrence hn p hp1 hp2 δ hδ
  let β : ℝ := ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))
  let d : ℝ := 1/((n:ℝ)+2)
  let s : ℝ := p.val*((n:ℝ)+2)/(n:ℝ)
  let Cstar : ℝ := 4*Cs^(1/s)*H^β
  let B : ℝ := (2:ℝ)^(1+p.val*β)
  let C0 : ℝ := Cstar*((16:ℝ)^n)^d
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hβ : 0 < β := by dsimp [β]; exact div_pos (add_pos hn0 p.pos) (mul_pos p.pos (by positivity))
  have hCstar : 0 < Cstar := by dsimp [Cstar]; positivity
  have hB : 1 < B := by
    dsimp [B]
    have hp : 0 < 1+p.val*β := add_pos zero_lt_one (mul_pos p.pos hβ)
    simpa only [Real.one_rpow] using
      Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2) hp
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  obtain ⟨ν,hν,hνsmall,hreceiver⟩ := dr810_source_iteration_receiver (n:=n) p hp2 C0 B hC0 hB
  refine ⟨Cs,H,Cstar,B,C0,ν,hCs,hH,rfl,rfl,rfl,hCstar,hB,hC0,hν,hνsmall,?_⟩
  intro θ hθ U hU hUsub V G c hc hraw hweak hnonneg
  dsimp only
  intro hsmall
  let K : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 8}
  let Q0 : Set (PParabolic.Space n × ℝ) := K ×ˢ Ioo (-θ) 0
  let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
      Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0) ∩
        {z | V z < 1/2+1/(2:ℝ)^(j+1)}
  let Y : ℕ → ℝ := fun j => (volume (A j)).toReal/(volume Q0).toReal
  let q : ℝ := (volume Q0).toReal
  let q8 : ℝ := (16:ℝ)^n
  have hvol := dr810_initial_cylinder_volume (n:=n) θ hθ
  have hq : 0 < q := hvol.2.2.1
  have hqle : q ≤ q8 := by
    have hK : K = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube (0:PParabolic.Space n) 8 := rfl
    have hKvol : (volume K).toReal = q8 := by
      rw [hK,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_volume _ (by norm_num),
        ENNReal.toReal_ofReal (by positivity)]
      norm_num [q8]
    rw [← hKvol]
    exact hvol.2.2.2
  have hA : ∀ j, 0 ≤ (volume (A j)).toReal := fun _ => ENNReal.toReal_nonneg
  have hrec := (hsource θ hθ U hU hUsub V G c hc hraw hweak hnonneg).2
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hnorm := dr810_normalize_recurrence Cstar B d q q8 hCstar.le
    (zero_lt_one.trans hB).le hd hq hqle (fun j => (volume (A j)).toReal) hA hrec
  have hrecY : ∀ j, Y (j+1) ≤ C0*B^j*(Y j)^(1+d) := fun j =>
    ((hnorm j).1.trans (hnorm j).2)
  have hreceive := hreceiver θ hθ V hrecY hsmall
  rcases hreceive with ⟨hYsmall,_hbound,hYlim,hbig,hpower,hfinal⟩
  have hKreal : (volume K).toReal = q8 := by
    have hK : K = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube (0:PParabolic.Space n) 8 := rfl
    rw [hK,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_volume _ (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
    norm_num [q8]
  have hQformula : (volume Q0).toReal = θ*(volume K).toReal := by
    rw [hKreal]
    exact hvol.2.1
  exact ⟨hQformula,hvol.2.2.2,hnorm,hYsmall,hYlim,hbig,hpower,hfinal⟩

/-- The radii, levels and time endpoints converge to their source limits. -/
private theorem dr810_nested_cylinder_limits (p : PParabolic.Exponent) (θ : ℝ) :
    Tendsto (fun j : ℕ => 4+4/(2:ℝ)^j) atTop (𝓝 (4:ℝ)) ∧
    Tendsto (fun j : ℕ => 1/2+1/(2:ℝ)^(j+1)) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun j : ℕ => -θ*((4+4/(2:ℝ)^j)/8)^p.val) atTop
      (𝓝 (-θ*(2:ℝ)^(-p.val))) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  have hb : (1/2:ℝ) = (2:ℝ)⁻¹ := by norm_num
  rw [hb] at hp
  have hr : Tendsto (fun j : ℕ => 4+4/(2:ℝ)^j) atTop (𝓝 (4:ℝ)) := by
    simpa [div_eq_mul_inv,inv_pow] using
      (hp.const_mul 4).const_add 4
  have hk : Tendsto (fun j : ℕ => 1/2+1/(2:ℝ)^(j+1)) atTop (𝓝 (1/2:ℝ)) := by
    have h := (hp.mul_const (1/2:ℝ)).const_add (1/2:ℝ)
    simpa [div_eq_mul_inv,inv_pow,pow_succ,mul_comm] using h
  have hr8 : Tendsto (fun j : ℕ => (4+4/(2:ℝ)^j)/8) atTop (𝓝 (1/2:ℝ)) := by
    have h := hr.div_const 8
    norm_num at h ⊢
    exact h
  have hpowers : Tendsto (fun j : ℕ => ((4+4/(2:ℝ)^j)/8)^p.val) atTop
      (𝓝 ((2:ℝ)^(-p.val))) := by
    have h := (Real.continuousAt_rpow_const (1/2:ℝ) p.val (Or.inl (by norm_num))).tendsto.comp hr8
    have heq : (1/2:ℝ)^p.val = (2:ℝ)^(-p.val) := by
      rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),Real.rpow_neg (by norm_num)]
    rw [heq] at h
    exact h
  exact ⟨hr,hk,hpowers.const_mul (-θ)⟩

/-- The source measure-to-point conclusion in normalized coordinates. -/
private theorem dr810_normalized_parent {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧
    ∀ (θ : ℝ), θ ∈ Icc (1/2:ℝ) 1 →
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (-θ) 0 ⊆ U →
    ∀ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
      0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U V G →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z, (-V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*V z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ V z) →
      volume (({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Ioo (-θ) 0) ∩
        {z | V z < 1}) ≤ ENNReal.ofReal ν * volume
          ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Ioo (-θ) 0) →
      ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4} ×ˢ Ioo (-θ/4) 0), (1/2:ℝ) ≤ V z := by
  obtain ⟨Cs,H,Cstar,B,C0,ν,hCs,hH,hCstar,hB,hC0,hCstarpos,hBpos,hC0pos,hν,hνsmall,hresult⟩ :=
    dr810_normalized_receiver hn p hp1 hp2 δ hδ
  refine ⟨ν,hν,lt_of_lt_of_le hνsmall (min_le_left _ _),?_⟩
  intro θ hθ U hU hUsub V G c hc hraw hweak hnonneg hsmall
  have hsmall' : volume
      (({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^0} ×ˢ
        Ioo (-θ*((4+4/(2:ℝ)^0)/8)^p.val) 0) ∩
          {z | V z < 1/2+1/(2:ℝ)^(0+1)}) ≤
      ENNReal.ofReal ν * volume
        ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Ioo (-θ) 0) := by
    norm_num [Real.one_rpow] at hsmall ⊢
    exact hsmall
  have h := hresult θ hθ U hU hUsub V G c hc hraw hweak hnonneg hsmall'
  exact h.2.2.2.2.2.2.2

/-- Intrinsic affine normalization on the original open neighborhood. -/
private theorem dr810_open_normalized_carrier {n : ℕ} (p : PParabolic.Exponent) (k b : ℝ) (hk : 0 < k)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G)
    (hpositive : ∀ᵐ z ∂volume.restrict U, 0 ≤ v z) :
    let σ : ℝ := k^(2-p.val)
    let Φ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) b 1 σ
    let V := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0:PParabolic.Space n) b 1 σ k v
    let GV := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient (0:PParabolic.Space n) b 1 σ k G
    IsOpen (Φ ⁻¹' U) ∧ PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Φ ⁻¹' U) V GV ∧
      (∀ᵐ z ∂volume.restrict (Φ ⁻¹' U), 0 ≤ V z) := by
  let σ : ℝ := k^(2-p.val)
  let Φ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) b 1 σ
  let V := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0:PParabolic.Space n) b 1 σ k v
  let GV := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient (0:PParabolic.Space n) b 1 σ k G
  have hσ : 0 < σ := Real.rpow_pos_of_pos hk _
  have hΦ : Continuous Φ := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0:PParabolic.Space n) b zero_lt_one hσ).continuous
  have hraw' : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Φ ⁻¹' U) V GV :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_raw_energy_translated p U v G hraw 0 k 1 σ b hk (by norm_num) hσ
  have hm := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv (0:PParabolic.Space n) b zero_lt_one hσ).measurableEmbedding.ae_map_iff
    (μ := volume.restrict (Φ ⁻¹' U)) (p := fun z => 0 ≤ v z)
  change (∀ᵐ z ∂Measure.map Φ (volume.restrict (Φ ⁻¹' U)), 0 ≤ v z) ↔
    (∀ᵐ z ∂volume.restrict (Φ ⁻¹' U), 0 ≤ v (Φ z)) at hm
  rw [PParabolic.Regularity.Internal.LocalEnergy.Weak.intrinsic_affine_jacobian U (0:PParabolic.Space n) 1 σ b (by norm_num) hσ,
    Measure.ae_ennreal_smul_measure_iff (by positivity)] at hm
  have hpositive' : ∀ᵐ z ∂volume.restrict (Φ ⁻¹' U), 0 ≤ v (Φ z) := hm.mp hpositive
  refine ⟨hU.preimage hΦ,hraw',?_⟩
  filter_upwards [hpositive'] with z hz
  change 0 ≤ k⁻¹ * v (Φ z)
  exact mul_nonneg (inv_pos.mpr hk).le hz

/-- The positive-reaction weak inequality under the same open affine map. -/
private theorem dr810_open_normalized_weak {n : ℕ} (p : PParabolic.Exponent) (k b δ c : ℝ) (hk : 0 < k)
    (U : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hweak : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (ψ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z, (-v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ : PParabolic.Space n × ℝ → ℝ) z +
        δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ : PParabolic.Space n × ℝ → ℝ) z) -
        c*v z*(ψ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) :
    let σ : ℝ := k^(2-p.val)
    let Φ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) b 1 σ
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule (Φ ⁻¹' U), (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z,
        -(PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 b 1 σ k v z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
        δ*inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 b 1 σ k G z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
        (c*σ)*PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 b 1 σ k v z*(φ : PParabolic.Space n × ℝ → ℝ) z
        ∂volume.restrict (Φ ⁻¹' U) := by
  let σ : ℝ := k^(2-p.val)
  let Φ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) b 1 σ
  have hσ : 0 < σ := Real.rpow_pos_of_pos hk _
  have hscale : σ * k ^ (p.val-2) / (1:ℝ)^p.val = 1 := by
    have hpow : Real.rpow k (2-p.val) * Real.rpow k (p.val-2) = 1 := by
      have hneg : Real.rpow k (p.val-2) = (Real.rpow k (2-p.val))⁻¹ := by
        calc
          Real.rpow k (p.val-2) = Real.rpow k (-(2-p.val)) := by congr 1; ring
          _ = (Real.rpow k (2-p.val))⁻¹ := Real.rpow_neg hk.le _
      rw [hneg]
      exact mul_inv_cancel₀ (Real.rpow_pos_of_pos hk _).ne' 
    dsimp only [σ]
    rw [Real.one_rpow,div_one]
    exact hpow
  dsimp only
  intro φ hφ
  let ψ : PParabolic.Analysis.smoothTestSubmodule U := ⟨PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0:PParabolic.Space n) b 1 σ φ.val,
    PParabolic.Regularity.Internal.LocalEnergy.Weak.translated_pushedTest_open_mem U 0 1 σ b (by norm_num) hσ φ⟩
  have hψval : ψ.val = PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0:PParabolic.Space n) b 1 σ φ.val := rfl
  have hψval' : ψ.val = PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0:PParabolic.Space n) b 1 σ φ.val := rfl
  have hψnonneg : ∀ z, 0 ≤ (ψ : PParabolic.Space n × ℝ → ℝ) z := by
    intro z
    rw [hψval]
    exact hφ _
  have hsource := hweak ψ hψnonneg
  let fsrc : PParabolic.Space n × ℝ → ℝ := fun z =>
    -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z + δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z) - c * v z * ψ.val z
  let ftgt : PParabolic.Space n × ℝ → ℝ := fun z =>
    -(PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 b 1 σ k v z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
      δ*inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 b 1 σ k G z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) -
      (c*σ)*PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 b 1 σ k v z*φ.val z
  have hpoint (z : PParabolic.Space n × ℝ) : ftgt z = (σ/k) * fsrc (Φ z) := by
    have hbase := PParabolic.Equation.Internal.LocalEnergy.Scaling.weakIntegrand_scaled p (0 : PParabolic.Space n) b
      (by norm_num : (0:ℝ)<1) hσ hk hscale v G
      (φ := φ.val) φ.property.1 z
    have hcoord : ((1:ℝ)⁻¹ • ((Φ z).1 - 0), ((Φ z).2-b)/σ) = z := by
      apply Prod.ext
      · simp [Φ, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
      · dsimp [Φ, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineTime]
        apply (div_eq_iff hσ.ne').2
        ring
    have htime : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val (Φ z) =
        σ⁻¹ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
      have ht := PParabolic.Equation.Internal.LocalEnergy.Scaling.testTimeDerivative_pushedTest (0 : PParabolic.Space n) b 1 σ
        φ.property.1 (Φ z)
      rw [← hψval', hcoord] at ht
      exact ht
    have hgrad : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val (Φ z) =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z := by
      have hg := PParabolic.Equation.Internal.LocalEnergy.Scaling.testSpatialGradient_pushedTest (0 : PParabolic.Space n) b 1 σ
        φ.property.1 (Φ z)
      rw [← hψval', hcoord] at hg
      simpa using hg
    have htest : (ψ : PParabolic.Space n × ℝ → ℝ) (Φ z) = φ.val z := by
      rw [hψval']
      change φ.val ((1:ℝ)⁻¹ • ((Φ z).1 - 0), ((Φ z).2-b)/σ) = φ.val z
      rw [hcoord]
    have hcoeff : (1/k)^(p.val-1) = σ/k := by
      have hscale' : σ * k^(p.val-2) = 1 := by
        simpa only [Real.one_rpow, div_one] using hscale
      have hpow : k^(p.val-1) = k^(p.val-2) * k := by
        calc
          k^(p.val-1) = k^((p.val-2)+1) := by congr 1; ring
          _ = k^(p.val-2) * k := by rw [Real.rpow_add hk, Real.rpow_one]
      calc
        (1/k)^(p.val-1) = (k^(p.val-1))⁻¹ := by
          rw [one_div, Real.inv_rpow hk.le]
        _ = (k^(p.val-2) * k)⁻¹ := by rw [hpow]
        _ = σ/k := by
          field_simp [hk.ne']
          nlinarith [hscale']
    have htimeTerm :
        -(PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 b 1 σ k v z) *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z =
        (σ/k) * (-v (Φ z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val (Φ z)) := by
      rw [htime]
      dsimp [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue, Φ, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
        PParabolic.Equation.LocalEnergy.Scaling.affineTime]
      field_simp [hk.ne', hσ.ne']
    have hflux : inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 b 1 σ k G z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) =
        (σ/k) * inner ℝ (PParabolic.Equation.pFlux p (G (Φ z)))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val (Φ z)) := by
      change inner ℝ (PParabolic.Equation.pFlux p ((1/k) • G (Φ z)))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) = _
      rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p (one_div_pos.mpr hk) (G (Φ z)),
        real_inner_smul_left, hcoeff, hgrad]
    change -(PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 b 1 σ k v z) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        δ * inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 b 1 σ k G z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) -
        (c*σ) * PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 b 1 σ k v z * φ.val z =
      (σ/k) * (-v (Φ z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val (Φ z) +
        δ * inner ℝ (PParabolic.Equation.pFlux p (G (Φ z)))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val (Φ z)) -
        c * v (Φ z) * ψ.val (Φ z))
    rw [htimeTerm, hflux, htest]
    dsimp [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue, Φ, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime]
    field_simp [hk.ne']
  have hchange :
      (∫ z, fsrc (Φ z) ∂volume.restrict (Φ ⁻¹' U)) =
        (1/σ) * ∫ z, fsrc z ∂volume.restrict U := by
    have h := PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_open_integral_change U (0:PParabolic.Space n) b 1 σ
      (by norm_num) hσ fsrc
    simpa [Φ] using h
  have hintegral :
      (∫ z, ftgt z ∂volume.restrict (Φ ⁻¹' U)) =
        (1/k) * ∫ z, fsrc z ∂volume.restrict U := by
    calc
      _ = ∫ z, (σ/k)*fsrc (Φ z) ∂volume.restrict (Φ ⁻¹' U) :=
        integral_congr_ae (Filter.Eventually.of_forall hpoint)
      _ = (σ/k) * ∫ z, fsrc (Φ z) ∂volume.restrict (Φ ⁻¹' U) := integral_const_mul _ _
      _ = (σ/k) * ((1/σ) * ∫ z, fsrc z ∂volume.restrict U) := by rw [hchange]
      _ = (1/k) * ∫ z, fsrc z ∂volume.restrict U := by field_simp [hk.ne',hσ.ne']
  rw [hintegral]
  exact mul_nonneg (one_div_pos.mpr hk).le hsource

/-- The positive time dilation transports arbitrary source-set volume. -/
private theorem dr810_affine_preimage_volume {n : ℕ} (b σ : ℝ) (hσ : 0 < σ)
    (S : Set (PParabolic.Space n × ℝ)) :
    volume (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) b 1 σ ⁻¹' S) =
      ENNReal.ofReal σ⁻¹ * volume S := by
  let Φ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) b 1 σ
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0:PParabolic.Space n) b zero_lt_one hσ
  have himage : Φ '' (Φ ⁻¹' S) = S := e.surjective.image_preimage S
  have hv := PParabolic.Regularity.Internal.LocalEnergy.Weak.affineSpaceTime_volume_image (0:PParabolic.Space n) b 1 σ (by norm_num) hσ (Φ ⁻¹' S)
  rw [himage] at hv
  have hv' : volume S = ENNReal.ofReal σ * volume (Φ ⁻¹' S) := by
    simpa using hv
  have hfac : ENNReal.ofReal σ⁻¹ * ENNReal.ofReal σ = 1 := by
    rw [← ENNReal.ofReal_mul (inv_pos.mpr hσ).le,inv_mul_cancel₀ hσ.ne',ENNReal.ofReal_one]
  calc
    volume (Φ ⁻¹' S) = 1*volume (Φ ⁻¹' S) := by simp
    _ = (ENNReal.ofReal σ⁻¹ * ENNReal.ofReal σ)*volume (Φ ⁻¹' S) := by rw [hfac]
    _ = ENNReal.ofReal σ⁻¹*(ENNReal.ofReal σ*volume (Φ ⁻¹' S)) := by rw [mul_assoc]
    _ = ENNReal.ofReal σ⁻¹*volume S := by rw [← hv']

/-- The normalized cylinder and low set are literal affine preimages. -/
private theorem dr810_affine_source_sets {n : ℕ} (p : PParabolic.Exponent) (k h b : ℝ) (hk : 0 < k)
    (D : Set (PParabolic.Space n)) (v : PParabolic.Space n × ℝ → ℝ) :
    let σ : ℝ := k^(2-p.val)
    let Φ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) b 1 σ
    let V := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0:PParabolic.Space n) b 1 σ k v
    Φ ⁻¹' (D ×ˢ Ioo (b-h) b) = D ×ˢ Ioo (-h/σ) 0 ∧
    Φ ⁻¹' ((D ×ˢ Ioo (b-h) b) ∩ {z | v z < k}) =
      (D ×ˢ Ioo (-h/σ) 0) ∩ {z | V z < 1} := by
  let σ : ℝ := k^(2-p.val)
  let Φ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) b 1 σ
  let V := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0:PParabolic.Space n) b 1 σ k v
  have hσ : 0 < σ := Real.rpow_pos_of_pos hk _
  have hspace : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0:PParabolic.Space n) 1 ⁻¹' D = D := by
    ext x
    simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
  have hbottom : (b-h-b)/σ = -h/σ := by ring
  have htop : (b-b)/σ = 0 := by simp
  have hQ : Φ ⁻¹' (D ×ˢ Ioo (b-h) b) = D ×ˢ Ioo (-h/σ) 0 := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Scaling.affine_cylinder_preimage (0:PParabolic.Space n) b (R:=1) hσ D (b-h) b
    simpa only [PParabolic.spaceTimeCylinder,hspace,hbottom,htop,Φ] using h
  refine ⟨hQ,?_⟩
  rw [Set.preimage_inter,hQ]
  congr 1
  ext z
  change v (Φ z) < k ↔ V z < 1
  change v (Φ z) < k ↔ k⁻¹ * v (Φ z) < 1
  rw [inv_mul_eq_div,div_lt_one hk]

/-- The normalized neighborhood contains the entire source closed cylinder. -/
private theorem dr810_affine_neighborhood {n : ℕ} (p : PParabolic.Exponent) (k h b : ℝ) (hk : 0 < k)
    (U : Set (PParabolic.Space n × ℝ))
    (hU : closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ
      Icc (b-h) b ⊆ U) :
    let σ : ℝ := k^(2-p.val)
    closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (-h/σ) 0 ⊆
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) b 1 σ ⁻¹' U := by
  let σ : ℝ := k^(2-p.val)
  have hσ : 0 < σ := Real.rpow_pos_of_pos hk _
  dsimp only
  intro z hz
  simp only [Set.mem_preimage,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
    PParabolic.Equation.LocalEnergy.Scaling.affineTime,zero_add,one_smul]
  apply hU
  refine ⟨hz.1,?_,?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hz.2.1 hσ.le
    have heq : σ*(-h/σ) = -h := by field_simp
    rw [heq] at hmul
    linarith
  · have h := mul_nonpos_of_nonneg_of_nonpos hσ.le hz.2.2
    linarith

/-- Almost-everywhere lower bounds return under the same affine map. -/
private theorem dr810_affine_receiver {n : ℕ} (p : PParabolic.Exponent) (k h b : ℝ) (hk : 0 < k)
    (D : Set (PParabolic.Space n)) (v : PParabolic.Space n × ℝ → ℝ)
    (hscaled : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo (-(h/k^(2-p.val))/4) 0),
      (1/2:ℝ) ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0:PParabolic.Space n) b 1 (k^(2-p.val)) k v z) :
    ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo (b-h/4) b), k/2 ≤ v z := by
  let σ : ℝ := k^(2-p.val)
  let Φ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) b 1 σ
  let S : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo (b-h/4) b
  have hσ : 0 < σ := Real.rpow_pos_of_pos hk _
  have hsets := (dr810_affine_source_sets p k (h/4) b hk D v).1
  have hpre : Φ ⁻¹' S = D ×ˢ Ioo (-(h/σ)/4) 0 := by
    have heq : -(h/4)/σ = -(h/σ)/4 := by ring
    simpa only [Φ,S,σ,heq] using hsets
  have hpreAE : ∀ᵐ z ∂volume.restrict (Φ ⁻¹' S), k/2 ≤ v (Φ z) := by
    rw [hpre]
    filter_upwards [hscaled] with z hz
    change (1/2:ℝ) ≤ k⁻¹*v (Φ z) at hz
    rw [inv_mul_eq_div,le_div_iff₀ hk] at hz
    linarith
  have hm := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv (0:PParabolic.Space n) b zero_lt_one hσ).measurableEmbedding.ae_map_iff
    (μ := volume.restrict (Φ ⁻¹' S)) (p := fun z => k/2 ≤ v z)
  change (∀ᵐ z ∂Measure.map Φ (volume.restrict (Φ ⁻¹' S)), k/2 ≤ v z) ↔
    (∀ᵐ z ∂volume.restrict (Φ ⁻¹' S), k/2 ≤ v (Φ z)) at hm
  rw [PParabolic.Regularity.Internal.LocalEnergy.Weak.intrinsic_affine_jacobian S (0:PParabolic.Space n) 1 σ b (by norm_num) hσ,
    Measure.ae_ennreal_smul_measure_iff (by positivity)] at hm
  exact hm.mpr hpreAE

/-- Positive affine time scaling preserves the low-set fraction. -/
private theorem dr810_affine_small_set {n : ℕ} (p : PParabolic.Exponent) (k h b ν : ℝ) (hk : 0 < k)
    (D : Set (PParabolic.Space n)) (v : PParabolic.Space n × ℝ → ℝ)
    (hsmall : volume ((D ×ˢ Ioo (b-h) b) ∩ {z | v z < k}) ≤
      ENNReal.ofReal ν * volume (D ×ˢ Ioo (b-h) b)) :
    let σ : ℝ := k^(2-p.val)
    let V := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0:PParabolic.Space n) b 1 σ k v
    volume ((D ×ˢ Ioo (-h/σ) 0) ∩ {z | V z < 1}) ≤
      ENNReal.ofReal ν * volume (D ×ˢ Ioo (-h/σ) 0) := by
  let σ : ℝ := k^(2-p.val)
  let Φ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) b 1 σ
  have hσ : 0 < σ := Real.rpow_pos_of_pos hk _
  obtain ⟨hQ,hA⟩ := dr810_affine_source_sets p k h b hk D v
  have hQvol := dr810_affine_preimage_volume b σ hσ (D ×ˢ Ioo (b-h) b)
  have hAvol := dr810_affine_preimage_volume b σ hσ
    ((D ×ˢ Ioo (b-h) b) ∩ {z | v z < k})
  rw [hQ] at hQvol
  rw [hA] at hAvol
  dsimp only
  rw [hAvol,hQvol]
  calc
    ENNReal.ofReal σ⁻¹ * volume ((D ×ˢ Ioo (b-h) b) ∩ {z | v z < k}) ≤
        ENNReal.ofReal σ⁻¹ * (ENNReal.ofReal ν * volume (D ×ˢ Ioo (b-h) b)) :=
      mul_le_mul_of_nonneg_left hsmall bot_le
    _ = ENNReal.ofReal ν * (ENNReal.ofReal σ⁻¹ * volume (D ×ˢ Ioo (b-h) b)) := by ac_rfl

/-- The physical cylinder volume is spatial volume times its time length. -/
private theorem dr810_physical_cylinder_volume {n : ℕ} (D : Set (PParabolic.Space n)) (b h : ℝ) :
    volume (D ×ˢ Ioo (b-h) b) = volume D * ENNReal.ofReal h := by
  change ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ)) (D ×ˢ Ioo (b-h) b) = _
  rw [Measure.prod_prod,Real.volume_Ioo]
  congr 1
  ring

/-- Backward measure-to-point estimate for a nonnegative supersolution with
positive reaction. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_parent {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧
    ∀ (k h b : ℝ), 0 < k →
      h ∈ Icc (k^(2-p.val)/2) (k^(2-p.val)) →
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (b-h) b ⊆ U →
    ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
      0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z, (-v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*v z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ v z) →
      volume (({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Ioo (b-h) b) ∩
        {z | v z < k}) ≤ ENNReal.ofReal ν *
          volume {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} * ENNReal.ofReal h →
      ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4} ×ˢ Ioo (b-h/4) b), k/2 ≤ v z := by
  obtain ⟨ν,hν,hν1,hnormalized⟩ := Wiener.Resolutivity.Regularity.dr810_normalized_parent hn p hp1 hp2 δ hδ
  refine ⟨ν,hν,hν1,?_⟩
  intro k h b hk hh U hU hUsub v G c hc hraw hweak hnonneg hsmall
  let σ : ℝ := k^(2-p.val)
  let θ : ℝ := h/σ
  let Φ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) b 1 σ
  let V := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0:PParabolic.Space n) b 1 σ k v
  let GV := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient (0:PParabolic.Space n) b 1 σ k G
  let K8 : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 8}
  have hσ : 0 < σ := Real.rpow_pos_of_pos hk _
  have hθ : θ ∈ Icc (1/2:ℝ) 1 := by
    constructor
    · apply (le_div_iff₀ hσ).2
      nlinarith [hh.1]
    · exact (div_le_one hσ).2 hh.2
  obtain ⟨hUopen,hVraw,hVnonneg⟩ := Wiener.Resolutivity.Regularity.dr810_open_normalized_carrier p k b hk U hU v G hraw hnonneg
  have hUcl : closure K8 ×ˢ Icc (-θ) 0 ⊆ Φ ⁻¹' U := by
    simpa only [θ,neg_div,Φ,σ,K8] using Wiener.Resolutivity.Regularity.dr810_affine_neighborhood p k h b hk U hUsub
  have hVweak := Wiener.Resolutivity.Regularity.dr810_open_normalized_weak p k b δ c hk U v G hweak
  have hsmallQ : volume ((K8 ×ˢ Ioo (b-h) b) ∩ {z | v z < k}) ≤
      ENNReal.ofReal ν * volume (K8 ×ˢ Ioo (b-h) b) := by
    rw [Wiener.Resolutivity.Regularity.dr810_physical_cylinder_volume]
    simpa only [mul_assoc] using hsmall
  have hsmallV := Wiener.Resolutivity.Regularity.dr810_affine_small_set p k h b ν hk K8 v hsmallQ
  have hsmallV' : volume ((K8 ×ˢ Ioo (-θ) 0) ∩ {z | V z < 1}) ≤
      ENNReal.ofReal ν * volume (K8 ×ˢ Ioo (-θ) 0) := by
    simpa only [θ,neg_div,V,σ] using hsmallV
  have hscaled := hnormalized θ hθ (Φ ⁻¹' U) hUopen hUcl V GV (c*σ)
    (mul_nonneg hc hσ.le) hVraw hVweak hVnonneg hsmallV'
  exact Wiener.Resolutivity.Regularity.dr810_affine_receiver p k h b hk
    {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4} v hscaled

/-- The intersection of the finite source low sets has zero measure. -/
private theorem dr810_low_set_intersection_zero {n : ℕ} (p : PParabolic.Exponent) (θ : ℝ)
    (V : PParabolic.Space n × ℝ → ℝ) (q : ℝ) (hq : 0 < q)
    (hlimit : Tendsto (fun j : ℕ => (volume
      (({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
        Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0) ∩
          {z | V z < 1/2+1/(2:ℝ)^(j+1)})).toReal/q) atTop (𝓝 0)) :
    volume (⋂ j : ℕ,
      (({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
        Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0) ∩
          {z | V z < 1/2+1/(2:ℝ)^(j+1)})) = 0 := by
  let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
      Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0) ∩
        {z | V z < 1/2+1/(2:ℝ)^(j+1)}
  let E : Set (PParabolic.Space n × ℝ) := ⋂ j, A j
  let Y : ℕ → ℝ := fun j => (volume (A j)).toReal/q
  have hsub (j : ℕ) : E ⊆ A j := iInter_subset A j
  have hfinite (j : ℕ) : volume (A j) ≠ ⊤ := dr810_low_set_finite p θ V j
  have hEtop : volume E ≠ ⊤ := ne_top_of_le_ne_top (hfinite 0) (measure_mono (hsub 0))
  have hbound (j : ℕ) : (volume E).toReal ≤ Y j*q := by
    have hm := ENNReal.toReal_mono (hfinite j) (measure_mono (hsub j))
    have heq : Y j*q = (volume (A j)).toReal := div_mul_cancel₀ _ hq.ne'
    rw [heq]
    exact hm
  have hlim : Tendsto (fun j => Y j*q) atTop (𝓝 0) := by
    simpa only [zero_mul] using hlimit.mul_const q
  have hzero : (volume E).toReal = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound) ENNReal.toReal_nonneg
  have h := ENNReal.ofReal_toReal hEtop
  rw [hzero,ENNReal.ofReal_zero] at h
  exact h.symm

/-- The threshold, limiting bound, and receiver estimates for the source data. -/
private theorem dr810_step3_claim2 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ Cstar B C0 ν : ℝ, 0 < Cstar ∧
      B = (2:ℝ)^(1+p.val*(((n:ℝ)+p.val)/(p.val*((n:ℝ)+2)))) ∧
      C0 = Cstar*((16:ℝ)^n)^(1/((n:ℝ)+2)) ∧
      1 < B ∧ 0 < C0 ∧ 0 < ν ∧
      ν < min 1 (C0^(-1/(1/((n:ℝ)+2)))*B^(-1/(1/((n:ℝ)+2))^2)) ∧
    ∀ (θ : ℝ), θ ∈ Icc (1/2:ℝ) 1 →
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (-θ) 0 ⊆ U →
    ∀ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
      0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U V G →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z, (-V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*V z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ V z) →
    let K8 : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 8}
    let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 4}
    let Q0 : Set (PParabolic.Space n × ℝ) := K8 ×ˢ Ioo (-θ) 0
    let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
        Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0) ∩
          {z | V z < 1/2+1/(2:ℝ)^(j+1)}
    let Y : ℕ → ℝ := fun j => (volume (A j)).toReal/(volume Q0).toReal
    volume (A 0) ≤ ENNReal.ofReal ν * volume Q0 →
    Y 0 ≤ ν ∧ Tendsto Y atTop (𝓝 0) ∧
    (∀ j, A (j+1) ⊆ A j) ∧
    (∀ j, (K4 ×ˢ Ioo (-θ*(2:ℝ)^(-p.val)) 0) ∩ {z | V z < 1/2} ⊆ A j) ∧
    volume (⋂ j, A j) = 0 ∧
    Tendsto (fun j : ℕ => 4+4/(2:ℝ)^j) atTop (𝓝 (4:ℝ)) ∧
    Tendsto (fun j : ℕ => 1/2+1/(2:ℝ)^(j+1)) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun j : ℕ => -θ*((4+4/(2:ℝ)^j)/8)^p.val) atTop
      (𝓝 (-θ*(2:ℝ)^(-p.val))) ∧
    (∀ᵐ z ∂volume.restrict (K4 ×ˢ Ioo (-θ*(2:ℝ)^(-p.val)) 0), (1/2:ℝ) ≤ V z) ∧
    (1/4:ℝ) < (2:ℝ)^(-p.val) ∧
    (∀ᵐ z ∂volume.restrict (K4 ×ˢ Ioo (-θ/4) 0), (1/2:ℝ) ≤ V z) := by
  obtain ⟨Cs,H,Cstar,B,C0,ν,hCs,hH,hCstar,hB,hC0,hCstarpos,hBpos,hC0pos,hν,hνsmall,hresult⟩ :=
    dr810_normalized_receiver hn p hp1 hp2 δ hδ
  refine ⟨Cstar,B,C0,ν,hCstarpos,hB,hC0,hBpos,hC0pos,hν,hνsmall,?_⟩
  intro θ hθ U hU hUsub V G c hc hraw hweak hnonneg
  dsimp only
  intro hsmall
  have h := hresult θ hθ U hU hUsub V G c hc hraw hweak hnonneg hsmall
  rcases h with ⟨hQeq,hQle,hnorm,hYsmall,hYlim,hbig,hpower,hfinal⟩
  have hθpos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ.1
  have hqpos := (dr810_initial_cylinder_volume (n:=n) θ hθ).2.2.1
  have hzero := dr810_low_set_intersection_zero p θ V _ hqpos hYlim
  obtain ⟨hrlim,hklim,htlim⟩ := dr810_nested_cylinder_limits p θ
  exact ⟨hYsmall,hYlim,dr810_low_set_nested p θ hθpos.le V,
    dr810_receiver_low_set_subset p θ hθpos V,hzero,hrlim,hklim,htlim,hbig,hpower,hfinal⟩

/-- The level estimates for one fixed cutoff family and one set of constants. -/
private theorem dr810_step3_complete {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ (δ : ℝ), 0 < δ →
    ∃ H Cstar B C0 ν : ℝ,
      let s : ℝ := p.val*((n:ℝ)+2)/(n:ℝ)
      let β : ℝ := ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))
      let d : ℝ := 1/((n:ℝ)+2)
      s = p.val*((n:ℝ)+2)/(n:ℝ) ∧ β = ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2)) ∧
      d = 1/((n:ℝ)+2) ∧ 0 < H ∧
      Cstar = 4*Cs^(1/(p.val*((n:ℝ)+2)/(n:ℝ)))*
        H^(((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))) ∧
      B = (2:ℝ)^(1+p.val*(((n:ℝ)+p.val)/(p.val*((n:ℝ)+2)))) ∧
      C0 = Cstar*((volume {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8}).toReal)^(1/((n:ℝ)+2)) ∧
      0 < Cstar ∧ 1 < B ∧ 0 < C0 ∧ 0 < ν ∧
      ν < min 1 (C0^(-1/(1/((n:ℝ)+2)))*B^(-1/(1/((n:ℝ)+2))^2)) ∧
    ∀ (θ : ℝ) (_hθ : θ ∈ Icc (1/2:ℝ) 1),
    ∃ (η : ℕ → PParabolic.Space n × ℝ → ℝ) (E : ℕ → Set (PParabolic.Space n)),
      (∀ j, ContDiff ℝ (⊤:ℕ∞) (η j) ∧ HasCompactSupport (η j) ∧
        closure (E j) ⊆ {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ∧
        (∀ t, t ≤ 0 → tsupport (fun x => η j (x,t)) ⊆ E j) ∧
        (∃ (ζ : PParabolic.Space n × ℝ → ℝ) (Lζ Lη : ℝ≥0) (ε : ℝ),
          LipschitzWith Lζ ζ ∧ LipschitzWith Lη (η j) ∧
          ContDiff ℝ (⊤:ℕ∞) ζ ∧ HasCompactSupport ζ ∧
          (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧ (∀ z, 0 ≤ η j z ∧ η j z ≤ 1) ∧
          (∀ x t, t ≤ -θ*((4+4/(2:ℝ)^j)/8)^p.val → ζ (x,t) = 0) ∧ 0 < ε ∧
          (∀ t, tsupport (fun x => ζ (x,t)) ⊆ Metric.closedBall (0:PParabolic.Space n) (4+4/(2:ℝ)^j-ε)) ∧
          (∀ t, tsupport (fun x => ζ (x,t)) ⊆ closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j}) ∧
          IsOpen (E j) ∧ IsCompact (closure (E j)) ∧
          (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
          (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (η j) z‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
          (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤
            (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j) ∧
          (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (η j) z| ≤
            (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j) ∧
          (∀ x t, dist x 0 < 4+4/(2:ℝ)^(j+1) →
            -θ*((4+4/(2:ℝ)^(j+1))/8)^p.val < t → t < 0 → η j (x,t)=1) ∧
          (∀ z, z.2 ≤ 0 → η j z ≠ 0 → ζ z = 1)) ) ∧
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (-θ) 0 ⊆ U →
    ∀ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
      0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U V G →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z, (-V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*V z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ V z) →
    let K8 : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 8}
    let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 4}
    let Q0 : Set (PParabolic.Space n × ℝ) := K8 ×ˢ Ioo (-θ) 0
    let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
        Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0) ∩
          {z | V z < 1/2+1/(2:ℝ)^(j+1)}
    let Y : ℕ → ℝ := fun j => (volume (A j)).toReal/(volume Q0).toReal
    (∀ j,
      let r : ℝ := 4+4/(2:ℝ)^j
      let k : ℝ := 1/2+1/(2:ℝ)^(j+1)
      let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < r}
      let a : ℝ := -θ*(r/8)^p.val
      let F : PParabolic.Space n × ℝ → ℝ := fun z => η j z*max (k-V z) 0
      let HF : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => η j z • (if V z < k then -G z else 0) +
        max (k-V z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (η j) z
      (essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (F (x,t)^2)) (volume.restrict (Ioo a 0)) +
        (∫⁻ z, ENNReal.ofReal (‖HF z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a 0) ≤
        ENNReal.ofReal H * ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume (A j)) ∧
      (∫⁻ z, ‖F z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a 0) ≤
        ENNReal.ofReal Cs * (ENNReal.ofReal H * ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume (A j))^
          (1+p.val/(n:ℝ)) ∧
      (∀ z ∈ A (j+1), 1/(2:ℝ)^(j+2) ≤ F z) ∧
      (∀ z ∈ A (j+1), (2:ℝ)^(-(j:ℝ)-2) ≤ F z) ∧
      (∀ z, z.2 < 0 → z ∉ A j → F z = 0) ∧
      (∀ z ∈ Q0, Q0.indicator F z = F z) ∧
      (∀ z, z ∉ A j → Q0.indicator F z = 0)) ∧
    (volume Q0).toReal = θ*(volume K8).toReal ∧
    (volume Q0).toReal ≤ (volume K8).toReal ∧
    (∀ j, (volume (A (j+1))).toReal ≤ Cstar*B^j*(volume (A j)).toReal^(1+1/((n:ℝ)+2))) ∧
    (∀ j, Y (j+1) ≤ Cstar*((volume Q0).toReal)^(1/((n:ℝ)+2))*B^j*Y j^(1+1/((n:ℝ)+2)) ∧
      Cstar*((volume Q0).toReal)^(1/((n:ℝ)+2))*B^j*Y j^(1+1/((n:ℝ)+2)) ≤ C0*B^j*Y j^(1+1/((n:ℝ)+2))) ∧
    (volume (A 0) ≤ ENNReal.ofReal ν * volume Q0 →
      Y 0 ≤ ν ∧ Tendsto Y atTop (𝓝 0) ∧
      (∀ j, A (j+1) ⊆ A j) ∧
      (∀ j, (K4 ×ˢ Ioo (-θ*(2:ℝ)^(-p.val)) 0) ∩ {z | V z < 1/2} ⊆ A j) ∧
      volume (⋂ j, A j) = 0 ∧
      Tendsto (fun j : ℕ => 4+4/(2:ℝ)^j) atTop (𝓝 (4:ℝ)) ∧
      Tendsto (fun j : ℕ => 1/2+1/(2:ℝ)^(j+1)) atTop (𝓝 (1/2:ℝ)) ∧
      Tendsto (fun j : ℕ => -θ*((4+4/(2:ℝ)^j)/8)^p.val) atTop (𝓝 (-θ*(2:ℝ)^(-p.val))) ∧
      (∀ᵐ z ∂volume.restrict (K4 ×ˢ Ioo (-θ*(2:ℝ)^(-p.val)) 0), (1/2:ℝ) ≤ V z) ∧
      (1/4:ℝ) < (2:ℝ)^(-p.val) ∧
      (∀ᵐ z ∂volume.restrict (K4 ×ˢ Ioo (-θ/4) 0), (1/2:ℝ) ≤ V z)) := by
  obtain ⟨Cs,hCs,hSob⟩ := dr810_product_sobolev_bound hn p
  refine ⟨Cs,hCs,?_⟩
  intro δ hδ
  obtain ⟨H,hH,hactual⟩ := dr810_actual_moment_with_sobolev hn p hp1 hp2 Cs hSob δ hδ
  let β : ℝ := ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))
  let d : ℝ := 1/((n:ℝ)+2)
  let s : ℝ := p.val*((n:ℝ)+2)/(n:ℝ)
  let Cstar : ℝ := 4*Cs^(1/s)*H^β
  let B : ℝ := (2:ℝ)^(1+p.val*β)
  let C0 : ℝ := Cstar*((16:ℝ)^n)^d
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hβ : 0 < β := by dsimp [β]; exact div_pos (add_pos hn0 p.pos) (mul_pos p.pos (by positivity))
  have hCstar : 0 < Cstar := by dsimp [Cstar]; positivity
  have hB : 1 < B := by
    dsimp [B]
    have hp : 0 < 1+p.val*β := add_pos zero_lt_one (mul_pos p.pos hβ)
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2) hp
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  obtain ⟨ν,hν,hνsmall,hreceiver⟩ := dr810_source_iteration_receiver (n:=n) p hp2 C0 B hC0 hB
  choose η E hsmooth hcompact hsub hsupport hcutpair hdata using hactual
  have hactualPinned :
      ∀ (θ : ℝ), θ ∈ Icc (1/2:ℝ) 1 → ∀ j : ℕ,
      let r : ℝ := 4+4/(2:ℝ)^j
      let k : ℝ := 1/2+1/(2:ℝ)^(j+1)
      let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < r}
      let a : ℝ := -θ*(r/8)^p.val
      let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a 0
      ∃ (η : PParabolic.Space n × ℝ → ℝ) (E : Set (PParabolic.Space n)),
        ContDiff ℝ (⊤:ℕ∞) η ∧ HasCompactSupport η ∧ closure E ⊆ D ∧
        (∀ t, t ≤ 0 → tsupport (fun x => η (x,t)) ⊆ E) ∧
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (-θ) 0 ⊆ U →
      ∀ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
        0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U V G →
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
          0 ≤ ∫ z, (-V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
            δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
            c*V z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
        (∀ᵐ z ∂volume.restrict U, 0 ≤ V z) →
      let A : Set (PParabolic.Space n × ℝ) := Q ∩ {z | V z < k}
      let F : PParabolic.Space n × ℝ → ℝ := fun z => η z*max (k-V z) 0
      let HF : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
        η z • (if V z < k then -G z else 0) + max (k-V z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z
      (essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (F (x,t)^2))
        (volume.restrict (Ioo a 0)) +
          (∫⁻ z, ENNReal.ofReal (‖HF z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a 0) ≤
        ENNReal.ofReal H * ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume A) ∧
      (∫⁻ z, ‖F z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a 0) ≤
        ENNReal.ofReal Cs *
          (ENNReal.ofReal H * ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume A)^
            (1+p.val/(n:ℝ)) ∧
      (∀ z ∈ ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^(j+1)} ×ˢ
          Ioo (-θ*((4+4/(2:ℝ)^(j+1))/8)^p.val) 0) ∩
            {z | V z < 1/2+1/(2:ℝ)^(j+1+1)}, 1/(2:ℝ)^(j+2) ≤ F z) ∧
      (∀ z, z.2 < 0 → z ∉ A → F z = 0) := by
    intro θ hθ j
    exact ⟨η θ hθ j,E θ hθ j,hsmooth θ hθ j,hcompact θ hθ j,
      hsub θ hθ j,hsupport θ hθ j,hdata θ hθ j⟩
  have hsource := dr810_recurrence_from_fixed_moment hn p δ Cs H hCs hH hactualPinned
  have hK8mass : (volume {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8}).toReal = (16:ℝ)^n := by
    have hK : {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} =
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube (0:PParabolic.Space n) 8 := rfl
    rw [hK,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_volume _ (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
    norm_num
  have hC0eq : C0 = Cstar*((volume {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8}).toReal)^d := by
    rw [hK8mass]
  refine ⟨H,Cstar,B,C0,ν,rfl,rfl,rfl,hH,rfl,rfl,hC0eq,hCstar,hB,hC0,hν,hνsmall,?_⟩
  intro θ hθ
  refine ⟨η θ hθ,E θ hθ,?_,?_⟩
  · intro j
    exact ⟨hsmooth θ hθ j,hcompact θ hθ j,hsub θ hθ j,hsupport θ hθ j,hcutpair θ hθ j⟩
  · intro U hU hUsub V G c hc hraw hweak hnonneg
    dsimp only
    let K8 : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 8}
    let Q0 : Set (PParabolic.Space n × ℝ) := K8 ×ˢ Ioo (-θ) 0
    let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
        Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0) ∩
          {z | V z < 1/2+1/(2:ℝ)^(j+1)}
    let Y : ℕ → ℝ := fun j => (volume (A j)).toReal/(volume Q0).toReal
    let q : ℝ := (volume Q0).toReal
    let q8 : ℝ := (16:ℝ)^n
    have hvol := dr810_initial_cylinder_volume (n:=n) θ hθ
    have hq : 0 < q := hvol.2.2.1
    have hKreal : (volume K8).toReal = q8 := by
      have hK : K8 = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube (0:PParabolic.Space n) 8 := rfl
      rw [hK,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_volume _ (by norm_num),
        ENNReal.toReal_ofReal (by positivity)]
      norm_num [q8]
    have hqle : q ≤ q8 := by rw [← hKreal]; exact hvol.2.2.2
    have hA : ∀ j, 0 ≤ (volume (A j)).toReal := fun _ => ENNReal.toReal_nonneg
    have hrec := (hsource θ hθ U hU hUsub V G c hc hraw hweak hnonneg).2
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hnorm := dr810_normalize_recurrence Cstar B d q q8 hCstar.le
      (zero_lt_one.trans hB).le hd hq hqle (fun j => (volume (A j)).toReal) hA hrec
    have hrecY : ∀ j, Y (j+1) ≤ C0*B^j*(Y j)^(1+d) := fun j => ((hnorm j).1.trans (hnorm j).2)
    have hQformula : (volume Q0).toReal = θ*(volume K8).toReal := by rw [hKreal]; exact hvol.2.1
    refine ⟨?_,hQformula,hvol.2.2.2,hrec,hnorm,?_⟩
    · intro j
      obtain ⟨henergy,hmoment,hlevel,hzero⟩ :=
        hdata θ hθ j U hU hUsub V G c hc hraw hweak hnonneg
      have hpoweq : (2:ℝ)^(-(j:ℝ)-2) = 1/(2:ℝ)^(j+2) := by
        have he : -(j:ℝ)-2 = -((j+2:ℕ):ℝ) := by push_cast; ring
        rw [he,Real.rpow_neg (by norm_num),Real.rpow_natCast]
        exact (one_div _).symm
      have hlevelpow : ∀ z ∈ A (j+1), (2:ℝ)^(-(j:ℝ)-2) ≤
          (η θ hθ j z)*max (1/2+1/(2:ℝ)^(j+1)-V z) 0 := by
        rw [hpoweq]
        exact hlevel
      refine ⟨henergy,hmoment,hlevel,hlevelpow,hzero,?_,?_⟩
      · intro z hz
        exact Set.indicator_of_mem hz _
      · intro z hzA
        by_cases hzQ : z ∈ Q0
        · rw [Set.indicator_of_mem hzQ]
          exact hzero z hzQ.2.2 hzA
        · rw [Set.indicator_of_notMem hzQ]
    · intro hsmall
      have hh := hreceiver θ hθ V hrecY hsmall
      rcases hh with ⟨hYsmall,hYbound,hYlim,hbig,hpower,hfinal⟩
      have hθpos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ.1
      have hzero := dr810_low_set_intersection_zero p θ V q hq hYlim
      obtain ⟨hrlim,hklim,htlim⟩ := dr810_nested_cylinder_limits p θ
      exact ⟨hYsmall,hYlim,dr810_low_set_nested p θ hθpos.le V,
        dr810_receiver_low_set_subset p θ hθpos V,hzero,hrlim,hklim,htlim,hbig,hpower,hfinal⟩

private theorem dr810_step3_claim1_complete {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ (δ : ℝ), 0 < δ →
    ∃ H Cstar B C0 ν : ℝ,
      let s : ℝ := p.val*((n:ℝ)+2)/(n:ℝ)
      let β : ℝ := ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))
      let d : ℝ := 1/((n:ℝ)+2)
      s = p.val*((n:ℝ)+2)/(n:ℝ) ∧ β = ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2)) ∧
      d = 1/((n:ℝ)+2) ∧ 0 < H ∧
      Cstar = 4*Cs^(1/(p.val*((n:ℝ)+2)/(n:ℝ)))*
        H^(((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))) ∧
      B = (2:ℝ)^(1+p.val*(((n:ℝ)+p.val)/(p.val*((n:ℝ)+2)))) ∧
      C0 = Cstar*((volume {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8}).toReal)^(1/((n:ℝ)+2)) ∧
      0 < Cstar ∧ 1 < B ∧ 0 < C0 ∧ 0 < ν ∧
      ν < min 1 (C0^(-1/(1/((n:ℝ)+2)))*B^(-1/(1/((n:ℝ)+2))^2)) ∧
    ∀ (θ : ℝ) (_hθ : θ ∈ Icc (1/2:ℝ) 1),
    ∃ (η : ℕ → PParabolic.Space n × ℝ → ℝ) (E : ℕ → Set (PParabolic.Space n)),
      (∀ j, ContDiff ℝ (⊤:ℕ∞) (η j) ∧ HasCompactSupport (η j) ∧
        closure (E j) ⊆ {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ∧
        (∀ t, t ≤ 0 → tsupport (fun x => η j (x,t)) ⊆ E j) ∧
        (∃ (ζ : PParabolic.Space n × ℝ → ℝ) (Lζ Lη : ℝ≥0) (ε : ℝ),
          LipschitzWith Lζ ζ ∧ LipschitzWith Lη (η j) ∧
          ContDiff ℝ (⊤:ℕ∞) ζ ∧ HasCompactSupport ζ ∧
          (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧ (∀ z, 0 ≤ η j z ∧ η j z ≤ 1) ∧
          (∀ x t, t ≤ -θ*((4+4/(2:ℝ)^j)/8)^p.val → ζ (x,t) = 0) ∧ 0 < ε ∧
          (∀ t, tsupport (fun x => ζ (x,t)) ⊆ Metric.closedBall (0:PParabolic.Space n) (4+4/(2:ℝ)^j-ε)) ∧
          (∀ t, tsupport (fun x => ζ (x,t)) ⊆ closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j}) ∧
          IsOpen (E j) ∧ IsCompact (closure (E j)) ∧
          (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
          (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (η j) z‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
          (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤
            (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j) ∧
          (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (η j) z| ≤
            (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j) ∧
          (∀ x t, dist x 0 < 4+4/(2:ℝ)^(j+1) →
            -θ*((4+4/(2:ℝ)^(j+1))/8)^p.val < t → t < 0 → η j (x,t)=1) ∧
          (∀ z, z.2 ≤ 0 → η j z ≠ 0 → ζ z = 1)) ) ∧
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (-θ) 0 ⊆ U →
    ∀ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
      0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U V G →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z, (-V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*V z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ V z) →
    let K8 : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 8}
    let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 4}
    let Q0 : Set (PParabolic.Space n × ℝ) := K8 ×ˢ Ioo (-θ) 0
    let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
        Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0) ∩
          {z | V z < 1/2+1/(2:ℝ)^(j+1)}
    let Y : ℕ → ℝ := fun j => (volume (A j)).toReal/(volume Q0).toReal
    (∀ j,
      let r : ℝ := 4+4/(2:ℝ)^j
      let k : ℝ := 1/2+1/(2:ℝ)^(j+1)
      let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < r}
      let a : ℝ := -θ*(r/8)^p.val
      let F : PParabolic.Space n × ℝ → ℝ := fun z => η j z*max (k-V z) 0
      let HF : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => η j z • (if V z < k then -G z else 0) +
        max (k-V z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (η j) z
      (essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (F (x,t)^2)) (volume.restrict (Ioo a 0)) +
        (∫⁻ z, ENNReal.ofReal (‖HF z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a 0) ≤
        ENNReal.ofReal H * ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume (A j)) ∧
      (∫⁻ z, ‖F z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a 0) ≤
        ENNReal.ofReal Cs * (ENNReal.ofReal H * ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume (A j))^
          (1+p.val/(n:ℝ)) ∧
      (∀ z ∈ A (j+1), 1/(2:ℝ)^(j+2) ≤ F z) ∧
      (∀ z ∈ A (j+1), (2:ℝ)^(-(j:ℝ)-2) ≤ F z) ∧
      (∀ z, z.2 < 0 → z ∉ A j → F z = 0) ∧
      (∀ z ∈ Q0, Q0.indicator F z = F z) ∧
      (∀ z, z ∉ A j → Q0.indicator F z = 0)) ∧
    (volume Q0).toReal = θ*(volume K8).toReal ∧
    (volume Q0).toReal ≤ (volume K8).toReal ∧
    (∀ j, (volume (A (j+1))).toReal ≤ Cstar*B^j*(volume (A j)).toReal^(1+1/((n:ℝ)+2))) ∧
    (∀ j, Y (j+1) ≤ Cstar*((volume Q0).toReal)^(1/((n:ℝ)+2))*B^j*Y j^(1+1/((n:ℝ)+2)) ∧
      Cstar*((volume Q0).toReal)^(1/((n:ℝ)+2))*B^j*Y j^(1+1/((n:ℝ)+2)) ≤ C0*B^j*Y j^(1+1/((n:ℝ)+2))) ∧
    (volume (A 0) ≤ ENNReal.ofReal ν * volume Q0 →
      Y 0 ≤ ν ∧ Tendsto Y atTop (𝓝 0) ∧
      (∀ j, A (j+1) ⊆ A j) ∧
      (∀ j, (K4 ×ˢ Ioo (-θ*(2:ℝ)^(-p.val)) 0) ∩ {z | V z < 1/2} ⊆ A j) ∧
      volume (⋂ j, A j) = 0 ∧
      Tendsto (fun j : ℕ => 4+4/(2:ℝ)^j) atTop (𝓝 (4:ℝ)) ∧
      Tendsto (fun j : ℕ => 1/2+1/(2:ℝ)^(j+1)) atTop (𝓝 (1/2:ℝ)) ∧
      Tendsto (fun j : ℕ => -θ*((4+4/(2:ℝ)^j)/8)^p.val) atTop (𝓝 (-θ*(2:ℝ)^(-p.val))) ∧
      (∀ᵐ z ∂volume.restrict (K4 ×ˢ Ioo (-θ*(2:ℝ)^(-p.val)) 0), (1/2:ℝ) ≤ V z) ∧
      (1/4:ℝ) < (2:ℝ)^(-p.val) ∧
      (∀ᵐ z ∂volume.restrict (K4 ×ˢ Ioo (-θ/4) 0), (1/2:ℝ) ≤ V z)) :=
  dr810_step3_complete hn p hp1 hp2

private theorem dr810_step3_claim2_complete {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ (δ : ℝ), 0 < δ →
    ∃ H Cstar B C0 ν : ℝ,
      let s : ℝ := p.val*((n:ℝ)+2)/(n:ℝ)
      let β : ℝ := ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))
      let d : ℝ := 1/((n:ℝ)+2)
      s = p.val*((n:ℝ)+2)/(n:ℝ) ∧ β = ((n:ℝ)+p.val)/(p.val*((n:ℝ)+2)) ∧
      d = 1/((n:ℝ)+2) ∧ 0 < H ∧
      Cstar = 4*Cs^(1/(p.val*((n:ℝ)+2)/(n:ℝ)))*
        H^(((n:ℝ)+p.val)/(p.val*((n:ℝ)+2))) ∧
      B = (2:ℝ)^(1+p.val*(((n:ℝ)+p.val)/(p.val*((n:ℝ)+2)))) ∧
      C0 = Cstar*((volume {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8}).toReal)^(1/((n:ℝ)+2)) ∧
      0 < Cstar ∧ 1 < B ∧ 0 < C0 ∧ 0 < ν ∧
      ν < min 1 (C0^(-1/(1/((n:ℝ)+2)))*B^(-1/(1/((n:ℝ)+2))^2)) ∧
    ∀ (θ : ℝ) (_hθ : θ ∈ Icc (1/2:ℝ) 1),
    ∃ (η : ℕ → PParabolic.Space n × ℝ → ℝ) (E : ℕ → Set (PParabolic.Space n)),
      (∀ j, ContDiff ℝ (⊤:ℕ∞) (η j) ∧ HasCompactSupport (η j) ∧
        closure (E j) ⊆ {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ∧
        (∀ t, t ≤ 0 → tsupport (fun x => η j (x,t)) ⊆ E j) ∧
        (∃ (ζ : PParabolic.Space n × ℝ → ℝ) (Lζ Lη : ℝ≥0) (ε : ℝ),
          LipschitzWith Lζ ζ ∧ LipschitzWith Lη (η j) ∧
          ContDiff ℝ (⊤:ℕ∞) ζ ∧ HasCompactSupport ζ ∧
          (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧ (∀ z, 0 ≤ η j z ∧ η j z ≤ 1) ∧
          (∀ x t, t ≤ -θ*((4+4/(2:ℝ)^j)/8)^p.val → ζ (x,t) = 0) ∧ 0 < ε ∧
          (∀ t, tsupport (fun x => ζ (x,t)) ⊆ Metric.closedBall (0:PParabolic.Space n) (4+4/(2:ℝ)^j-ε)) ∧
          (∀ t, tsupport (fun x => ζ (x,t)) ⊆ closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j}) ∧
          IsOpen (E j) ∧ IsCompact (closure (E j)) ∧
          (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
          (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (η j) z‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) ∧
          (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤
            (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j) ∧
          (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (η j) z| ≤
            (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j) ∧
          (∀ x t, dist x 0 < 4+4/(2:ℝ)^(j+1) →
            -θ*((4+4/(2:ℝ)^(j+1))/8)^p.val < t → t < 0 → η j (x,t)=1) ∧
          (∀ z, z.2 ≤ 0 → η j z ≠ 0 → ζ z = 1)) ) ∧
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (-θ) 0 ⊆ U →
    ∀ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
      0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U V G →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z, (-V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*V z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ V z) →
    let K8 : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 8}
    let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 4}
    let Q0 : Set (PParabolic.Space n × ℝ) := K8 ×ˢ Ioo (-θ) 0
    let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4+4/(2:ℝ)^j} ×ˢ
        Ioo (-θ*((4+4/(2:ℝ)^j)/8)^p.val) 0) ∩
          {z | V z < 1/2+1/(2:ℝ)^(j+1)}
    let Y : ℕ → ℝ := fun j => (volume (A j)).toReal/(volume Q0).toReal
    (∀ j,
      let r : ℝ := 4+4/(2:ℝ)^j
      let k : ℝ := 1/2+1/(2:ℝ)^(j+1)
      let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < r}
      let a : ℝ := -θ*(r/8)^p.val
      let F : PParabolic.Space n × ℝ → ℝ := fun z => η j z*max (k-V z) 0
      let HF : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => η j z • (if V z < k then -G z else 0) +
        max (k-V z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (η j) z
      (essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (F (x,t)^2)) (volume.restrict (Ioo a 0)) +
        (∫⁻ z, ENNReal.ofReal (‖HF z‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a 0) ≤
        ENNReal.ofReal H * ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume (A j)) ∧
      (∫⁻ z, ‖F z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a 0) ≤
        ENNReal.ofReal Cs * (ENNReal.ofReal H * ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume (A j))^
          (1+p.val/(n:ℝ)) ∧
      (∀ z ∈ A (j+1), 1/(2:ℝ)^(j+2) ≤ F z) ∧
      (∀ z ∈ A (j+1), (2:ℝ)^(-(j:ℝ)-2) ≤ F z) ∧
      (∀ z, z.2 < 0 → z ∉ A j → F z = 0) ∧
      (∀ z ∈ Q0, Q0.indicator F z = F z) ∧
      (∀ z, z ∉ A j → Q0.indicator F z = 0)) ∧
    (volume Q0).toReal = θ*(volume K8).toReal ∧
    (volume Q0).toReal ≤ (volume K8).toReal ∧
    (∀ j, (volume (A (j+1))).toReal ≤ Cstar*B^j*(volume (A j)).toReal^(1+1/((n:ℝ)+2))) ∧
    (∀ j, Y (j+1) ≤ Cstar*((volume Q0).toReal)^(1/((n:ℝ)+2))*B^j*Y j^(1+1/((n:ℝ)+2)) ∧
      Cstar*((volume Q0).toReal)^(1/((n:ℝ)+2))*B^j*Y j^(1+1/((n:ℝ)+2)) ≤ C0*B^j*Y j^(1+1/((n:ℝ)+2))) ∧
    (volume (A 0) ≤ ENNReal.ofReal ν * volume Q0 →
      Y 0 ≤ ν ∧ Tendsto Y atTop (𝓝 0) ∧
      (∀ j, A (j+1) ⊆ A j) ∧
      (∀ j, (K4 ×ˢ Ioo (-θ*(2:ℝ)^(-p.val)) 0) ∩ {z | V z < 1/2} ⊆ A j) ∧
      volume (⋂ j, A j) = 0 ∧
      Tendsto (fun j : ℕ => 4+4/(2:ℝ)^j) atTop (𝓝 (4:ℝ)) ∧
      Tendsto (fun j : ℕ => 1/2+1/(2:ℝ)^(j+1)) atTop (𝓝 (1/2:ℝ)) ∧
      Tendsto (fun j : ℕ => -θ*((4+4/(2:ℝ)^j)/8)^p.val) atTop (𝓝 (-θ*(2:ℝ)^(-p.val))) ∧
      (∀ᵐ z ∂volume.restrict (K4 ×ˢ Ioo (-θ*(2:ℝ)^(-p.val)) 0), (1/2:ℝ) ≤ V z) ∧
      (1/4:ℝ) < (2:ℝ)^(-p.val) ∧
      (∀ᵐ z ∂volume.restrict (K4 ×ˢ Ioo (-θ/4) 0), (1/2:ℝ) ≤ V z)) :=
  dr810_step3_complete hn p hp1 hp2

end Wiener.Resolutivity.Regularity
