/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.InteriorCutoffs
public import PParabolic.Equation.Weak.TruncatedEnergyOpen
public import PParabolic.Equation.Weak.Trace.ProductTest
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.SmoothSobolevMultiplier
public import PParabolic.Equation.Weak.TruncatedEnergySteps
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.HasEnergyOn
end Wiener.LocalEnergy.Weak.HasEnergyOn

/-! Backward-cylinder energy construction using the symmetric cylinder and
original energy data. -/
public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal ContDiff
namespace Wiener.LocalEnergy.Degenerate

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube {n : ℕ} (x₀ : PParabolic.Space n) (R : ℝ) : Set (PParabolic.Space n) :=
  {x | ∀ i, |x i - x₀ i| < R}

@[expose] def _root_.PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder {n : ℕ}
    (x₀ : PParabolic.Space n) (t₀ r : ℝ) (p : PParabolic.Exponent) : Set (PParabolic.Space n × ℝ) :=
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ r ×ˢ
    Ioo (t₀ - Real.rpow r p.val) (t₀ + Real.rpow r p.val)

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder {n : ℕ}
    (x₀ : PParabolic.Space n) (t₀ r : ℝ) (p : PParabolic.Exponent) : Set (PParabolic.Space n × ℝ) :=
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ r ×ˢ Ioo (t₀ - Real.rpow r p.val) t₀

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel (μ M a : ℝ) (j : ℕ) : ℝ :=
  μ + a*M + (1-a)*M/(2:ℝ)^j

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j : ℕ) : ℝ :=
  3/4 + (1/2:ℝ)^(j+2)

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder {n : ℕ}
    (x₀ : PParabolic.Space n) (t₀ r : ℝ) (p : PParabolic.Exponent) (j : ℕ) : Set (PParabolic.Space n × ℝ) :=
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ (r * PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j) ×ˢ
    Ioo (t₀ - Real.rpow (r * PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j) p.val) t₀

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet {n : ℕ}
    (x₀ : PParabolic.Space n) (t₀ r : ℝ) (p : PParabolic.Exponent) (u : PParabolic.Space n × ℝ → ℝ)
    (μ M a : ℝ) (j : ℕ) : Set (PParabolic.Space n × ℝ) :=
  {y | y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j ∧
    u y < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j}

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardTruncation {n : ℕ}
    (u ζ : PParabolic.Space n × ℝ → ℝ) (μ M a : ℝ) (j : ℕ) (p : PParabolic.Exponent) :
    PParabolic.Space n × ℝ → ℝ := fun y =>
  Real.rpow (ζ y) (max p.val 2 / min p.val 2) *
    max (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j - u y) 0

/-- Quantitative spatial cutoffs on the literal source cubes, with their
constant fixed before all centers and radii. -/
private theorem exists_measureToPoint_cube_cutoff (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : PParabolic.Space n) (ρ R : ℝ), 0 ≤ ρ → ρ < R →
      ∃ χ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R ∧
        (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
        (∀ x ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ ρ, χ x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖ ≤ C / (R-ρ)) := by
  obtain ⟨C, hC, hcut⟩ := PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_quantitative_interior_cutoff n hn
  refine ⟨4*C, by positivity, ?_⟩
  intro x₀ ρ R hρ hρR
  let D := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R
  have hR : 0 < R := lt_of_le_of_lt hρ hρR
  have hD : IsOpen D := by
    dsimp only [D, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube]
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i : Fin n =>
      isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
  have hbD : Bornology.IsBounded D := by
    apply (isBounded_iff_forall_norm_le).2
    refine ⟨R+‖x₀‖, ?_⟩
    intro x hx
    have hxnorm : ‖x-x₀‖ ≤ R := by
      apply (pi_norm_le_iff_of_nonneg hR.le).2
      intro i
      exact (hx i).le
    calc
      ‖x‖ = ‖(x-x₀)+x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x-x₀‖+‖x₀‖ := norm_add_le _ _
      _ ≤ R+‖x₀‖ := add_le_add hxnorm le_rfl
  let ε := (R-ρ)/4
  have hε : 0 < ε := div_pos (sub_pos.mpr hρR) (by norm_num)
  obtain ⟨χ, hχ, hcχ, hsχ, hχ01, hχone, hχgrad, _⟩ := hcut D hD hbD ε hε
  refine ⟨χ, hχ, hcχ, hsχ, hχ01, ?_, ?_⟩
  · intro x hx
    have hxD : x ∈ D := fun i => (hx i).trans hρR
    have hn0 : 0 < n := lt_of_lt_of_le (by norm_num : 0 < 2) hn
    let i₀ : Fin n := ⟨0, hn0⟩
    have hnonempty : Dᶜ.Nonempty := by
      refine ⟨fun i => x₀ i+R, ?_⟩
      intro hz
      have hi := hz i₀
      simp only [add_sub_cancel_left, abs_of_pos hR] at hi
      exact (lt_irrefl R) hi
    have hdist : R-ρ ≤ Metric.infDist x Dᶜ := by
      apply (Metric.le_infDist hnonempty).2
      intro z hz
      have hz' : ¬ ∀ i, |z i-x₀ i| < R := hz
      push Not at hz'
      obtain ⟨i, hi⟩ := hz'
      have hd : |z i-x i| ≤ dist x z := by
        simpa only [Real.dist_eq, dist_comm z x] using dist_le_pi_dist z x i
      have htri : |z i-x₀ i| ≤ |z i-x i|+|x i-x₀ i| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (z i-x i) (x i-x₀ i)
      have hh := (hi.trans htri).trans (add_le_add hd (hx i).le)
      linarith only [hh]
    apply hχone x hxD
    exact (show 3*ε < R-ρ by dsimp [ε]; linarith only [hρR]).trans_le hdist
  · intro x
    calc
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖ ≤ C/ε := hχgrad x
      _ = 4*C/(R-ρ) := by dsimp only [ε]; field_simp

/-- A compact smooth temporal cutoff that is one up to and at the common
upper time. Its derivative constant precedes all time data. -/
private theorem exists_measureToPoint_time_cutoff :
    ∃ B : ℝ, 0 < B ∧ ∀ (s c t : ℝ), s < c → c ≤ t →
      ∃ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
        (∀ τ, 0 ≤ θ τ ∧ θ τ ≤ 1) ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ τ, τ ≤ s+ε → θ τ = 0) ∧
        (∀ τ ∈ Icc c t, θ τ = 1) ∧
        (∀ τ, |deriv θ τ| ≤ B/(c-s)) := by
  obtain ⟨B, hB, hbound⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_cappedEnergyTimeKernel_bound
  refine ⟨4*B, by positivity, ?_⟩
  intro s c t hsc hct
  let ε := (c-s)/4
  have hε : 0 < ε := div_pos (sub_pos.mpr hsc) (by norm_num)
  have hgap : s+ε ≤ t := by dsimp only [ε]; linarith only [hsc, hct]
  let θ := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s t ε
  have hs := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_support hε hgap
  refine ⟨θ, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff s t ε,
    isCompact_Icc.of_isClosed_subset isClosed_closure hs,
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_unit_interval hε hgap, ⟨ε, hε, ?_⟩, ?_, ?_⟩
  · intro τ hτ
    have h1 : 1 ≤ 1+(s+ε-τ)/ε := by
      exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hτ) hε.le)
    have h2 : 1 ≤ 1+(t-τ)/ε := by
      exact le_add_of_nonneg_right
        (div_nonneg (sub_nonneg.mpr (hτ.trans hgap)) hε.le)
    change PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s t ε τ = 0
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow, Real.smoothTransition.one_of_one_le h1,
      Real.smoothTransition.one_of_one_le h2, sub_self]
  · intro τ hτ
    have h1 : 1 ≤ 1+(t-τ)/ε :=
      le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hτ.2) hε.le)
    have h2 : 1+(s+ε-τ)/ε ≤ 0 := by
      have hle : s+2*ε ≤ τ := by dsimp only [ε]; linarith only [hτ.1, hsc]
      have hd : (s+ε-τ)/ε ≤ -1 := (div_le_iff₀ hε).2 (by linarith only [hle])
      linarith only [hd]
    change PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s t ε τ = 1
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow, Real.smoothTransition.one_of_one_le h1,
      Real.smoothTransition.zero_of_nonpos h2, sub_zero]
  · intro τ
    change |deriv (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s t ε) τ| ≤ _
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_deriv]
    have h1 := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_nonneg hε (s+ε-τ)
    have h2 := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_nonneg hε (t-τ)
    have h3 := hbound ε hε (s+ε-τ)
    have h4 := hbound ε hε (t-τ)
    have habs : |PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (s+ε-τ)-
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (t-τ)| ≤ B/ε :=
      abs_le.mpr ⟨by linarith only [h1, h4], by linarith only [h2, h3]⟩
    exact habs.trans_eq (by dsimp only [ε]; field_simp)

/-- Literal product cutoff on nested source cubes and time intervals. -/
private theorem exists_measureToPoint_product_cutoff :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ), 2 ≤ n → ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : PParabolic.Space n) (ρ R s c t : ℝ), 0 ≤ ρ → ρ < R → s < c → c ≤ t →
      ∃ ζ : PParabolic.Space n × ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
        (∀ y, 0 ≤ ζ y ∧ ζ y ≤ 1) ∧
        (∀ τ, tsupport (fun x => ζ (x,τ)) ⊆ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R) ∧
        (∀ x τ, (∃ i, |x i-x₀ i| = R) → ζ (x,τ) = 0) ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ x τ, τ ≤ s+ε → ζ (x,τ) = 0) ∧
        (∀ y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ ρ ×ˢ Icc c t, ζ y = 1) ∧
        (∀ y, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y‖ ≤ C/(R-ρ)) ∧
        (∀ y, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y| ≤ B/(c-s)) := by
  obtain ⟨B, hB, htime⟩ := exists_measureToPoint_time_cutoff
  refine ⟨B, hB, ?_⟩
  intro n hn
  obtain ⟨C, hC, hspace⟩ := exists_measureToPoint_cube_cutoff n hn
  refine ⟨C, hC, ?_⟩
  intro x₀ ρ R s c t hρ hρR hsc hct
  obtain ⟨χ, hχ, hcχ, hsχ, hχ01, hχ1, hχgrad⟩ := hspace x₀ ρ R hρ hρR
  obtain ⟨θ, hθ, hcθ, hθ01, hθbottom, hθ1, hθderiv⟩ := htime s c t hsc hct
  let ζ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest χ θ
  refine ⟨ζ, PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hχ hθ,
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hcχ hcθ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    exact ⟨mul_nonneg (hχ01 y.1).1 (hθ01 y.2).1,
      mul_le_one₀ (hχ01 y.1).2 (hθ01 y.2).1 (hθ01 y.2).2⟩
  · intro τ
    exact tsupport_mul_subset_left.trans hsχ
  · intro x τ hx
    obtain ⟨i, hi⟩ := hx
    have hxD : x ∉ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R := fun hx =>
      (lt_irrefl R) (hi ▸ hx i)
    have hxχ : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxD (hsχ h))
    change χ x*θ τ = 0
    rw [hxχ, zero_mul]
  · obtain ⟨ε, hε, hb⟩ := hθbottom
    refine ⟨ε, hε, ?_⟩
    intro x τ hτ
    change χ x*θ τ = 0
    rw [hb τ hτ, mul_zero]
  · intro y hy
    change χ y.1*θ y.2 = 1
    rw [hχ1 y.1 hy.1, hθ1 y.2 hy.2, mul_one]
  · intro y
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hχ hθ, norm_smul,
      Real.norm_of_nonneg (hθ01 y.2).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hθ01 y.2).2).trans (hχgrad y.1)
  · intro y
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hχ hθ, abs_mul,
      abs_of_nonneg (hχ01 y.1).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ01 y.1).2).trans (hθderiv y.2)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds (j : ℕ) :
    (3:ℝ)/4 ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j ≤ 1 := by
  have hp : 0 ≤ (1/2:ℝ)^j := pow_nonneg (by norm_num) _
  have hple : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius]
  rw [pow_add]
  norm_num only [show (1/2:ℝ)^2 = 1/4 by norm_num]
  constructor <;> nlinarith only [hp, hple]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_gap (j : ℕ) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1) =
      (1/8:ℝ)*(1/2:ℝ)^j := by
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius]
  rw [show j+1+2 = j+3 by omega, pow_add, pow_add]
  norm_num
  ring

/-- The time gap is uniformly controlled in the full exponent range. -/
private theorem measureToPointBackwardRadius_rpow_gap (p : PParabolic.Exponent) (j : ℕ) :
    (3/4:ℝ)^(p.val-1) *
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1)) ≤
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j)^p.val-
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1))^p.val := by
  let x := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j
  let y := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1)
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).1
  have hy : 0 < y := lt_of_lt_of_le (by norm_num) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds (j+1)).1
  have hxy : y ≤ x := by
    have hg : 0 ≤ x-y := by
      dsimp only [x, y]
      rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_gap]
      positivity
    exact sub_nonneg.mp hg
  have hp : 0 ≤ p.val-1 := sub_nonneg.mpr p.one_lt.le
  have hpow := Real.rpow_le_rpow hy.le hxy hp
  have hybase := Real.rpow_le_rpow (by norm_num : 0 ≤ (3/4:ℝ))
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds (j+1)).1 hp
  have heq (v : ℝ) (hv : 0 < v) : v^p.val = v*v^(p.val-1) := by
    calc
      v^p.val = v^(1+(p.val-1)) := by congr 1; ring
      _ = v^(1:ℝ)*v^(p.val-1) := Real.rpow_add hv 1 (p.val-1)
      _ = v*v^(p.val-1) := by rw [Real.rpow_one]
  change (3/4:ℝ)^(p.val-1)*(x-y) ≤ x^p.val-y^p.val
  rw [heq x hx, heq y hy]
  have hnonneg : 0 ≤ x*(x^(p.val-1)-y^(p.val-1)) :=
    mul_nonneg hx.le (sub_nonneg.mpr hpow)
  have hgap := mul_le_mul_of_nonneg_right hybase (sub_nonneg.mpr hxy)
  nlinarith only [hnonneg, hgap]

private theorem measureToPoint_scaled_spatial_gap_bound {r C : ℝ} (hr : 0 < r) (j : ℕ) :
    C/(r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j-r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1)) =
      (8*C)*(2:ℝ)^j/r := by
  rw [← mul_sub, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_gap]
  simp only [one_div, inv_pow]
  field_simp

/-- The prescribed source temporal derivative bound after physical scaling. -/
private theorem measureToPoint_scaled_time_gap_bound (p : PParabolic.Exponent) {r B : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (j : ℕ) :
    B/((r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j)^p.val-
        (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1))^p.val) ≤
      (8*B/(3/4:ℝ)^(p.val-1))*Real.rpow 2 ((j:ℝ)*p.val)/r^p.val := by
  let d : ℝ := (3/4:ℝ)^(p.val-1)
  have hd : 0 < d := Real.rpow_pos_of_pos (by norm_num) _
  have hrp : 0 < r^p.val := Real.rpow_pos_of_pos hr _
  have hδ : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1) := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_gap]
    positivity
  have hden : 0 < r^p.val*d*
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1)) :=
    mul_pos (mul_pos hrp hd) hδ
  have hgap : r^p.val*d*
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1)) ≤
      (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j)^p.val-
        (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1))^p.val := by
    rw [Real.mul_rpow hr.le (by linarith only [(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).1]),
      Real.mul_rpow hr.le (by linarith only [(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds (j+1)).1]),
      ← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (measureToPointBackwardRadius_rpow_gap p j) hrp.le
  have hpow : (2:ℝ)^j ≤ Real.rpow 2 ((j:ℝ)*p.val) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith only [p.one_lt.le, (Nat.cast_nonneg j : (0:ℝ) ≤ (j:ℝ))])
  calc
    _ ≤ B/(r^p.val*d*
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1))) :=
      div_le_div_of_nonneg_left hB hden hgap
    _ = (8*B/d)*(2:ℝ)^j/r^p.val := by
      rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_gap]
      simp only [one_div, inv_pow]
      field_simp
    _ ≤ (8*B/d)*Real.rpow 2 ((j:ℝ)*p.val)/r^p.val :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by positivity)) hrp.le

/-- The cutoff estimates for the backward De Giorgi inequality have a time
constant depending only on `p`; the spatial constant is independent of the
centers and radii. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_measureToPoint_backward_cutoffs (p : PParabolic.Exponent) :
    ∃ Ct : ℝ, 0 < Ct ∧ ∀ (n : ℕ), 2 ≤ n → ∃ Csp : ℝ, 0 < Csp ∧
    ∀ (x₀ : PParabolic.Space n) (t₀ r : ℝ), 0 < r →
      ∃ ζ : ℕ → PParabolic.Space n × ℝ → ℝ, ∀ j,
        ContDiff ℝ (⊤ : ℕ∞) (ζ j) ∧ HasCompactSupport (ζ j) ∧
        (∀ y, 0 ≤ ζ j y ∧ ζ j y ≤ 1) ∧
        (∀ t, tsupport (fun x => ζ j (x,t)) ⊆
          PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j)) ∧
        (∀ x t, (∃ i, |x i-x₀ i| = r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j) →
          ζ j (x,t) = 0) ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ x t,
          t ≤ t₀-(r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j)^p.val+ε → ζ j (x,t) = 0) ∧
        (∀ y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p (j+1), ζ j y = 1) ∧
        (∀ y, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ζ j) y‖ ≤ Csp*(2:ℝ)^j/r) ∧
        (∀ y, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ζ j) y| ≤
          Ct*Real.rpow 2 ((j:ℝ)*p.val)/r^p.val) := by
  classical
  obtain ⟨B, hB, hproduct⟩ := Wiener.LocalEnergy.Degenerate.exists_measureToPoint_product_cutoff
  refine ⟨8*B/(3/4:ℝ)^(p.val-1), by positivity, ?_⟩
  intro n hn
  obtain ⟨C, hC, hproduct⟩ := hproduct n hn
  refine ⟨8*C, by positivity, ?_⟩
  intro x₀ t₀ r hr
  have hradius (j : ℕ) : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j :=
    lt_of_lt_of_le (by norm_num) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).1
  have hRR (j : ℕ) : r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1) <
      r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j := by
    apply mul_lt_mul_of_pos_left _ hr
    apply sub_pos.mp
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_gap]
    positivity
  have hsc (j : ℕ) : t₀-(r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j)^p.val <
      t₀-(r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1))^p.val := by
    exact sub_lt_sub_left
      (Real.rpow_lt_rpow (mul_pos hr (hradius (j+1))).le (hRR j) p.pos) t₀
  have hct (j : ℕ) : t₀-(r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1))^p.val ≤ t₀ :=
    sub_le_self _ (Real.rpow_nonneg (mul_pos hr (hradius (j+1))).le _)
  choose ζ hζ using fun j => hproduct x₀
    (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1)) (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j)
    (t₀-(r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j)^p.val)
    (t₀-(r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1))^p.val) t₀
    (mul_pos hr (hradius (j+1))).le (hRR j) (hsc j) (hct j)
  refine ⟨ζ, ?_⟩
  intro j
  obtain ⟨hζsmooth, hζcompact, hζ01, hζsupport, hζlateral, hζbottom,
    hζone, hζspace, hζtime⟩ := hζ j
  refine ⟨hζsmooth, hζcompact, hζ01, hζsupport, hζlateral, hζbottom, ?_, ?_, ?_⟩
  · intro y hy
    exact hζone y ⟨hy.1, hy.2.1.le, hy.2.2.le⟩
  · intro y
    exact (hζspace y).trans_eq (Wiener.LocalEnergy.Degenerate.measureToPoint_scaled_spatial_gap_bound hr j)
  · intro y
    have heq : (t₀-(r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1))^p.val)-
        (t₀-(r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j)^p.val) =
        (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j)^p.val-
          (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1))^p.val := by ring
    exact (hζtime y).trans (by rw [heq]; exact Wiener.LocalEnergy.Degenerate.measureToPoint_scaled_time_gap_bound p hr hB.le j)

end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Weak

/-- A compact C1 multiplier with interior spatial slice support preserves raw
energy, with the literal physical product gradient. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.mul_compact_C1 {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hbD : Bornology.IsBounded D) {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G)
    {χ : PParabolic.Space n × ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hcχ : HasCompactSupport χ)
    (hsχ : ∀ t ∈ Ioo a b, tsupport (fun x => χ (x,t)) ⊆ D) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b (fun y => χ y*u y)
      (fun y => χ y • G y+u y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ y) := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hgcont : Continuous (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 hχ
  have hgcompact : HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) := by
    apply HasCompactSupport.intro hcχ.isCompact
    intro y hy
    have hd : fderiv ℝ χ y = 0 := fderiv_of_notMem_tsupport ℝ hy
    apply PiLp.ext
    intro i
    change fderiv ℝ χ y (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
    rw [hd, zero_apply]
  have hχmem : MemLp χ ∞ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    hχ.continuous.memLp_of_hasCompactSupport hcχ
  have hgmem : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) ∞ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    hgcont.memLp_of_hasCompactSupport hgcompact
  refine ⟨hχmem.mul hu.value_memLp,
    (hχmem.smul hu.gradient_memLp).add (hu.value_memLp.smul hgmem), ?_⟩
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hu.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p hu.gradient_memLp, hu.weakGradient,
    ae_restrict_mem measurableSet_Ioo] with t hut hGt hwt ht
  let w : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := fun x => u (x,t)
      grad := fun x i => G (x,t) i
      memLp := hut
      gradMemLp := fun i => hGt.eval_piLp i
      hasWeakGradient := hwt }
  have hsec : ContDiff ℝ 1 (fun x => χ (x,t)) :=
    hχ.comp (contDiff_id.prodMk contDiff_const)
  have hw := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.local_weakGradient_mul_C1 p hD w hsec
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section hcχ t) (hsχ t ht)
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) EventuallyEq.rfl)
  intro i
  filter_upwards with x
  change χ (x,t)*G (x,t) i+u (x,t)*
    fderiv ℝ (fun y => χ (y,t)) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.fderiv_spatial_section (hχ.differentiable (by simp))]
  rfl

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Degenerate

/-- Noninteger cutoff powers are C1, including the exponent-one endpoint.
The formulas at cutoff zeros follow from the C1 real-power rule. -/
private theorem measureToPoint_cutoff_power_data {n : ℕ} {ζ : PParabolic.Space n × ℝ → ℝ}
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcζ : HasCompactSupport ζ)
    {α : ℝ} (hα : 1 ≤ α) :
    ContDiff ℝ 1 (fun y => ζ y^α) ∧ HasCompactSupport (fun y => ζ y^α) ∧
    (∀ y, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z => ζ z^α) y =
      (α*ζ y^(α-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y) ∧
    (∀ y, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z => ζ z^α) y =
      α*ζ y^(α-1)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y) := by
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hs : tsupport (fun y => ζ y^α) ⊆ tsupport ζ := by
    apply closure_mono
    intro y hy
    by_contra hyζ
    exact hy (by change ζ y^α = 0; rw [Function.notMem_support.mp hyζ, Real.zero_rpow hαpos.ne'])
  refine ⟨(hζ.of_le (by simp) : ContDiff ℝ (1:ℕ) ζ).rpow_const_of_le (by simpa only [Nat.cast_one] using hα),
    hcζ.of_isClosed_subset (isClosed_tsupport _) hs, ?_, ?_⟩
  · intro y
    have hd := ((hζ.differentiable (by simp) y).hasFDerivAt.rpow_const (Or.inr hα)).fderiv
    apply PiLp.ext
    intro i
    change fderiv ℝ (fun z => ζ z^α) y (PParabolic.FunctionSpaces.Internal.basisVec i,0) = _
    rw [hd]
    rfl
  · intro y
    have hd := ((hζ.differentiable (by simp) y).hasFDerivAt.rpow_const (Or.inr hα)).fderiv
    change fderiv ℝ (fun z => ζ z^α) y (0,1) = _
    rw [hd]
    rfl

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_power_ratio_ge_one (p : PParabolic.Exponent) :
    1 ≤ max p.val 2 / min p.val 2 := by
  have hmin : 0 < min p.val 2 := lt_min p.pos (by norm_num)
  exact (one_le_div hmin).2 ((min_le_left _ _).trans (le_max_left _ _))

/-- The lower-truncation cutoff product has its actual weak spatial gradient
on an original source cylinder; no product membership is supplied as data. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_lower_cutoff_energy_membership {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hcD : IsCompact (closure D)) {a b : ℝ} (hab : a < b)
    (hQ : closure D ×ˢ Icc a b ⊆ U)
    {ζ : PParabolic.Space n × ℝ → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hcζ : HasCompactSupport ζ)
    (hsζ : ∀ t ∈ Ioo a b, tsupport (fun x => ζ (x,t)) ⊆ D) (k : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b
      (fun y => ζ y^(max p.val 2/min p.val 2)*max (k-u y) 0)
      (fun y => ζ y^(max p.val 2/min p.val 2) •
          (if u y < k then -G y else 0) +
        max (k-u y) 0 •
          ((max p.val 2/min p.val 2*ζ y^(max p.val 2/min p.val 2-1)) •
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y)) := by
  let α := max p.val 2/min p.val 2
  have hα := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_power_ratio_ge_one p
  obtain ⟨hpower, hcpower, hgrad, _⟩ := Wiener.LocalEnergy.Degenerate.measureToPoint_cutoff_power_data hζ hcζ hα
  have hw := (hu.lower_positivePart k).2.2 D hD hcD a b hab hQ
  have hspower : ∀ t ∈ Ioo a b, tsupport (fun x => ζ (x,t)^α) ⊆ D := by
    intro t ht
    apply subset_trans _ (hsζ t ht)
    apply closure_mono
    intro x hx
    by_contra hxζ
    exact hx (by change ζ (x,t)^α = 0; rw [Function.notMem_support.mp hxζ,
      Real.zero_rpow (lt_of_lt_of_le zero_lt_one hα).ne'])
  have hmul := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.mul_compact_C1 (hu := hw) hD (hcD.isBounded.subset subset_closure) hpower hcpower hspower)
  convert hmul using 1
  funext y
  rw [hgrad]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_closure {n : ℕ} (x₀ : PParabolic.Space n) {R : ℝ} (hR : 0 < R) :
    closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R) = {x | ∀ i, |x i-x₀ i| ≤ R} := by
  have hbox : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R =
      Set.pi univ (fun i : Fin n => Ioo (x₀ i-R) (x₀ i+R)) := by
    ext x
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube, mem_ofPred_eq, Set.mem_pi, mem_univ,
      forall_const, mem_Ioo, abs_lt]
    constructor <;> intro hx i <;> obtain ⟨h1,h2⟩ := hx i <;> constructor <;> linarith
  have hc (i : Fin n) : closure (Ioo (x₀ i-R) (x₀ i+R)) =
      Icc (x₀ i-R) (x₀ i+R) := closure_Ioo (by linarith only [hR])
  rw [hbox, closure_pi_set]
  simp_rw [hc]
  ext x
  simp only [Set.mem_pi, mem_univ, forall_const, mem_Icc, mem_ofPred_eq, abs_le]
  constructor <;> intro hx i <;> obtain ⟨h1,h2⟩ := hx i <;> constructor <;> linarith

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_open_compact {n : ℕ} (x₀ : PParabolic.Space n)
    {R : ℝ} (hR : 0 < R) :
    IsOpen (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R) ∧
      IsCompact (closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R)) := by
  have hopen : IsOpen (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R) := by
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube]
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i : Fin n =>
      isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
  have hb : Bornology.IsBounded (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R) := by
    apply (isBounded_iff_forall_norm_le).2
    refine ⟨R+‖x₀‖, ?_⟩
    intro x hx
    have hxnorm : ‖x-x₀‖ ≤ R :=
      (pi_norm_le_iff_of_nonneg hR.le).2 fun i => (hx i).le
    calc
      ‖x‖ = ‖(x-x₀)+x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x-x₀‖+‖x₀‖ := norm_add_le _ _
      _ ≤ R+‖x₀‖ := add_le_add hxnorm le_rfl
  exact ⟨hopen, hb.isCompact_closure⟩

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_closed_nested_subset {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (t₀ : ℝ) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j)) ×ˢ
      Icc (t₀-(r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j)^p.val) t₀ ⊆
      closure (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p) := by
  have hrad : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j :=
    lt_of_lt_of_le (by norm_num) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).1
  have hrr : r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j ≤ r :=
    mul_le_of_le_one_right hr.le (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).2
  have hrpow : 0 < Real.rpow r p.val := Real.rpow_pos_of_pos hr _
  have hpow : Real.rpow (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j) p.val ≤ Real.rpow r p.val :=
    Real.rpow_le_rpow (mul_pos hr hrad).le hrr p.pos.le
  rw [PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder, closure_prod_eq,
    closure_Ioo (by linarith only [hrpow]),
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_closure x₀ hr,
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_closure x₀ (mul_pos hr hrad)]
  intro y hy
  exact ⟨fun i => (hy.1 i).trans hrr,
    (sub_le_sub_left hpow t₀).trans hy.2.1,
    hy.2.2.trans (le_add_of_nonneg_right hrpow.le)⟩

/-- Both source cutoff densities are bounded on the actual low set and vanish
elsewhere. The bound retains the two distinct powers of M. -/
private theorem measureToPoint_cutoff_rhs_pointwise (p : PParabolic.Exponent) {q μ k M v z g d S T : ℝ}
    (hqp : p.val ≤ q) (hq1 : 1 ≤ q) (hM : 0 ≤ M) (hμ : μ ≤ v)
    (hk : k ≤ μ+M) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hg0 : 0 ≤ g) (hg : g ≤ S) (hd0 : 0 ≤ d) (hd : d ≤ T) :
    (max (k-v) 0)^p.val*z^(q-p.val)*g^p.val +
      (max (k-v) 0)^2*z^(q-1)*d ≤
      if v < k then M^p.val*S^p.val+M^2*T else 0 := by
  by_cases hv : v < k
  · rw [if_pos hv]
    have hw0 : 0 ≤ max (k-v) 0 := le_max_right _ _
    have hwM : max (k-v) 0 ≤ M := max_le (by linarith only [hμ, hk]) hM
    have hwp := Real.rpow_le_rpow hw0 hwM p.pos.le
    have hw2 : (max (k-v) 0)^2 ≤ M^2 := sq_le_sq₀ hw0 hM |>.2 hwM
    have hzq := Real.rpow_le_one hz0 hz1 (sub_nonneg.mpr hqp)
    have hzq1 := Real.rpow_le_one hz0 hz1 (sub_nonneg.mpr hq1)
    have hgpow := Real.rpow_le_rpow hg0 hg p.pos.le
    apply add_le_add
    · exact mul_le_mul
        ((mul_le_of_le_one_right (Real.rpow_nonneg hw0 _) hzq).trans hwp)
        hgpow (Real.rpow_nonneg hg0 _) (Real.rpow_nonneg hM _)
    · exact mul_le_mul
        ((mul_le_of_le_one_right (sq_nonneg _) hzq1).trans hw2)
        hd hd0 (sq_nonneg _)
  · rw [if_neg hv, max_eq_right (sub_nonpos.mpr (le_of_not_gt hv)),
      Real.zero_rpow p.pos.ne', zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_mul, zero_mul, zero_mul, zero_mul, zero_add]

/-- Integrating the source cutoff bound charges precisely the original low
set. This uses nonnegative extended integrals throughout. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_cutoff_rhs_lintegral_bound {n : ℕ} (p : PParabolic.Exponent)
    (ν : Measure (PParabolic.Space n × ℝ)) {q μ k M S T : ℝ}
    (hqp : p.val ≤ q) (hq1 : 1 ≤ q) (hM : 0 ≤ M)
    {u ζ : PParabolic.Space n × ℝ → ℝ} (hu : AEMeasurable u ν)
    (hμ : ∀ᵐ y ∂ν, μ ≤ u y) (hk : k ≤ μ+M)
    (hζ01 : ∀ y, 0 ≤ ζ y ∧ ζ y ≤ 1)
    (hspace : ∀ y, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y‖ ≤ S)
    (htime : ∀ y, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y| ≤ T) :
    (∫⁻ y, ENNReal.ofReal
      ((max (k-u y) 0)^p.val*ζ y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y‖^p.val +
        (max (k-u y) 0)^2*ζ y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y|) ∂ν) ≤
      ENNReal.ofReal (M^p.val*S^p.val+M^2*T)*ν {y | u y < k} := by
  have hlow : NullMeasurableSet {y | u y < k} ν :=
    nullMeasurableSet_lt hu aemeasurable_const
  calc
    _ ≤ ∫⁻ y, ({y | u y < k}).indicator
        (fun _ => ENNReal.ofReal (M^p.val*S^p.val+M^2*T)) y ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hμ] with y hy
      have hb := Wiener.LocalEnergy.Degenerate.measureToPoint_cutoff_rhs_pointwise p hqp hq1 hM hy hk
        (hζ01 y).1 (hζ01 y).2 (norm_nonneg _) (hspace y) (abs_nonneg _) (htime y)
      have he := ENNReal.ofReal_le_ofReal hb
      by_cases hyk : u y < k
      · simpa only [Set.indicator_apply, mem_ofPred_eq, hyk, ite_true] using he
      · simpa only [Set.indicator_apply, mem_ofPred_eq, hyk, ite_false,
          ENNReal.ofReal_zero] using he
    _ = ENNReal.ofReal (M^p.val*S^p.val+M^2*T)*ν {y | u y < k} := by
      rw [lintegral_indicator₀ hlow, lintegral_const, Measure.restrict_apply_univ]

private theorem measureToPoint_lintegral_translate_cube {n : ℕ}
    (x₀ : PParabolic.Space n) (R : ℝ) (f : PParabolic.Space n → ℝ≥0∞) :
    (∫⁻ x in {x : PParabolic.Space n | ∀ i, |x i| < R}, f (x₀+x)) =
      ∫⁻ x in PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R, f x := by
  have hpre : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x₀ 1 ⁻¹' PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R =
      {x : PParabolic.Space n | ∀ i, |x i| < R} := by
    ext x
    simp only [mem_preimage, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, one_smul,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube, mem_ofPred_eq, Pi.add_apply, add_sub_cancel_left]
  have hm := PParabolic.Equation.LocalEnergy.Scaling.map_affineSpace_restrict x₀ (R := 1) zero_lt_one
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R)
  rw [hpre] at hm
  have he : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x₀ 1 = fun x => x₀+x := by
    funext x
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpace, one_smul]
  rw [he] at hm
  simp only [one_pow, inv_one, ENNReal.ofReal_one, one_smul] at hm
  calc
    _ = ∫⁻ x, f x ∂Measure.map (fun x => x₀+x)
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < R}) :=
      ((Homeomorph.addLeft x₀).measurableEmbedding.lintegral_map f).symm
    _ = _ := by rw [hm]

private theorem measureToPoint_lintegral_translate_cylinder {n : ℕ}
    (x₀ : PParabolic.Space n) (R a b : ℝ) (f : PParabolic.Space n × ℝ → ℝ≥0∞) :
    (∫⁻ y, f ((x₀,0)+y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R} a b) =
      ∫⁻ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R) a b := by
  have hpre : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x₀ 1 ⁻¹' PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R =
      {x : PParabolic.Space n | ∀ i, |x i| < R} := by
    ext x
    simp only [mem_preimage, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, one_smul,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube, mem_ofPred_eq, Pi.add_apply, add_sub_cancel_left]
  have hm := PParabolic.Equation.LocalEnergy.Scaling.map_affineSpaceTime_restrict x₀ 0 (R := 1) (T := 1)
    zero_lt_one zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R) (Ioo a b)
  rw [hpre] at hm
  have ht : PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 1 = (id : ℝ → ℝ) := by
    funext t
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineTime, one_mul, zero_add, id_eq]
  rw [ht, preimage_id_eq] at hm
  have he : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x₀ 0 1 1 = fun y => (x₀,0)+y := by
    funext y
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime,
      one_smul, one_mul, zero_add]
    apply Prod.ext
    · rfl
    · exact (zero_add y.2).symm
  rw [he] at hm
  simp only [one_pow, one_mul, inv_one, ENNReal.ofReal_one, one_smul, id_eq] at hm
  calc
    _ = ∫⁻ y, f y ∂Measure.map (fun y => (x₀,0)+y)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R} a b) :=
      ((Homeomorph.addLeft (x₀,(0:ℝ))).measurableEmbedding.lintegral_map f).symm
    _ = _ := by rw [show Measure.map (fun y => (x₀,0)+y)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R} a b) =
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R) a b from hm]

/-- On an open domain containing the centered backward cube, with q ≥ max(p, 2), the weak
supersolution energy estimate uses a smooth compactly supported space-time cutoff in [0, 1]
vanishing at the initial slice. Translation preserves the cutoff derivatives and both extended
energies. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_measureToPoint_centered_truncated_energy (p : PParabolic.Exponent) (q : ℝ)
    (hq : max p.val 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (x₀ : PParabolic.Space n) (R a b k : ℝ), 0 < R → a < b →
      (let D := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R
       D ×ˢ Ioo a b ⊆ U →
       ∀ (ζ : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ →
       (∀ y, 0 ≤ ζ y ∧ ζ y ≤ 1) →
       (∀ t ∈ Icc a b, tsupport (fun x => ζ (x,t)) ⊆ D) →
       (∀ x, ζ (x,a) = 0) →
       (essSup (fun t => ∫⁻ x in D, ENNReal.ofReal
          (ζ (x,t)^q*(max (k-u (x,t)) 0)^2)) (volume.restrict (Ioo a b))) +
         (∫⁻ y, ENNReal.ofReal
           (ζ y^q*‖if u y < k then -G y else 0‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
         ENNReal.ofReal C*(∫⁻ y, ENNReal.ofReal
           ((max (k-u y) 0)^p.val*ζ y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y‖^p.val +
            (max (k-u y) 0)^2*ζ y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y|)
             ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) := by
  obtain ⟨C, hC, henergy⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_lower_truncated_energy_constant_extended_open_source p q hq
  refine ⟨C, hC, ?_⟩
  intro n U hU u G hu x₀ R a b k hR hab
  dsimp only
  intro hQ ζ hζ hcζ hζ01 hsζ hbζ
  let z₀ : PParabolic.Space n × ℝ := (x₀,0)
  let u' : PParabolic.Space n × ℝ → ℝ := fun y => u (z₀+y)
  let G' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => G (z₀+y)
  let ζ' : PParabolic.Space n × ℝ → ℝ := fun y => ζ (z₀+y)
  have hU' : IsOpen ((fun y => z₀+y) ⁻¹' U) :=
    hU.preimage (continuous_const.add continuous_id)
  have hu' := (PParabolic.IsWeakSupersolutionWith.Internal.translate (hu := hu) z₀)
  have hQ' : ({x : PParabolic.Space n | ∀ i, |x i| < R}) ×ˢ Ioo a b ⊆
      (fun y => z₀+y) ⁻¹' U := by
    intro y hy
    apply hQ
    change (∀ i, |(x₀+y.1) i-x₀ i| < R) ∧ 0+y.2 ∈ Ioo a b
    exact ⟨fun i => by simpa only [Pi.add_apply, add_sub_cancel_left] using hy.1 i,
      by simpa only [zero_add] using hy.2⟩
  have hζ' : ContDiff ℝ (⊤ : ℕ∞) ζ' :=
    hζ.comp (contDiff_const.add contDiff_id)
  have hcζ' : HasCompactSupport ζ' := hcζ.comp_homeomorph (Homeomorph.addLeft z₀)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcζ' hζ' (by simp)
  have hsζ' : ∀ t ∈ Icc a b, tsupport (fun x => ζ' (x,t)) ⊆
      closure {x : PParabolic.Space n | ∀ i, |x i| < R} := by
    intro t ht
    have he : (fun x => ζ' (x,t)) =
        (fun x => ζ (x,t)) ∘ (Homeomorph.addLeft x₀) := by
      funext x
      simp only [ζ', z₀, Prod.mk_add_mk, zero_add, Function.comp_apply]
      rfl
    rw [he, tsupport_comp_eq_preimage]
    intro x hx
    apply subset_closure
    have hh := hsζ t ht hx
    change ∀ i, |(x₀+x) i-x₀ i| < R at hh
    simpa only [mem_ofPred_eq, Pi.add_apply, add_sub_cancel_left] using hh
  have hbζ' : ∀ x, ζ' (x,a) = 0 := by
    intro x
    simpa only [ζ', z₀, Prod.mk_add_mk, zero_add] using hbζ (x₀+x)
  have hd (y : PParabolic.Space n × ℝ) : fderiv ℝ ζ' y = fderiv ℝ ζ (z₀+y) := by
    have hh := ((hζ.differentiable (by simp) (z₀+y)).hasFDerivAt.comp y
      (HasFDerivAt.const_add z₀ (hasFDerivAt_id y))).fderiv
    simpa only [ζ', Function.comp_def, ContinuousLinearMap.comp_id] using hh
  have hg (y : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ' y =
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ (z₀+y) := by
    apply PiLp.ext
    intro i
    change fderiv ℝ ζ' y (PParabolic.FunctionSpaces.Internal.basisVec i,0) = _
    rw [hd]
    rfl
  have ht (y : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ' y =
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (z₀+y) := by
    change fderiv ℝ ζ' y (0,1) = _
    rw [hd]
    rfl
  have he := henergy n _ hU' u' G' hu' R a b k hR hab hQ' ζ' L hL
    (fun y => hζ01 (z₀+y)) hsζ' hbζ'
  simp_rw [hg, ht] at he
  have hterminal (t : ℝ) :
      (∫⁻ x in {x : PParabolic.Space n | ∀ i, |x i| < R}, ENNReal.ofReal
        (ζ' (x,t)^q*(max (k-u' (x,t)) 0)^2)) =
      ∫⁻ x in PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R, ENNReal.ofReal
        (ζ (x,t)^q*(max (k-u (x,t)) 0)^2) := by
    simpa only [ζ', u', z₀, Prod.mk_add_mk, zero_add] using
      Wiener.LocalEnergy.Degenerate.measureToPoint_lintegral_translate_cube x₀ R
        (fun x => ENNReal.ofReal (ζ (x,t)^q*(max (k-u (x,t)) 0)^2))
  have hgradient :
      (∫⁻ y, ENNReal.ofReal (ζ' y^q*‖if u' y < k then -G' y else 0‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R} a b) =
      ∫⁻ y, ENNReal.ofReal (ζ y^q*‖if u y < k then -G y else 0‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R) a b := by
    exact Wiener.LocalEnergy.Degenerate.measureToPoint_lintegral_translate_cylinder x₀ R a b
      (fun y => ENNReal.ofReal (ζ y^q*‖if u y < k then -G y else 0‖^p.val))
  have hrhs :
      (∫⁻ y, ENNReal.ofReal
        ((max (k-u' y) 0)^p.val*ζ' y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ (z₀+y)‖^p.val +
          (max (k-u' y) 0)^2*ζ' y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (z₀+y)|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R} a b) =
      ∫⁻ y, ENNReal.ofReal
        ((max (k-u y) 0)^p.val*ζ y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y‖^p.val +
          (max (k-u y) 0)^2*ζ y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R) a b := by
    exact Wiener.LocalEnergy.Degenerate.measureToPoint_lintegral_translate_cylinder x₀ R a b
      (fun y => ENNReal.ofReal
        ((max (k-u y) 0)^p.val*ζ y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y‖^p.val +
          (max (k-u y) 0)^2*ζ y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y|))
  simp_rw [hterminal] at he
  rw [hgradient, hrhs] at he
  exact he

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel_le {μ M a : ℝ} (hM : 0 ≤ M)
    (ha : a ≤ 1) (j : ℕ) : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j ≤ μ+M := by
  have hnum : 0 ≤ (1-a)*M := mul_nonneg (sub_nonneg.mpr ha) hM
  have hden : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have hh := div_le_self hnum hden
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel]
  nlinarith only [hh]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_nested_subset {n : ℕ} (p : PParabolic.Exponent) (x₀ : PParabolic.Space n)
    (t₀ : ℝ) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j ⊆ PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p := by
  have hrad : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j :=
    lt_of_lt_of_le (by norm_num) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).1
  have hrr : r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j ≤ r :=
    mul_le_of_le_one_right hr.le (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).2
  have hpow : Real.rpow (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j) p.val ≤ Real.rpow r p.val :=
    Real.rpow_le_rpow (mul_pos hr hrad).le hrr p.pos.le
  intro y hy
  exact ⟨fun i => (hy.1 i).trans_le hrr,
    (sub_le_sub_left hpow t₀).trans_lt hy.2.1,
    hy.2.2.trans_le (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _))⟩

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_scaled_rhs_coefficient (p : PParabolic.Exponent) {M Csp Ct r : ℝ}
    (hM : 0 ≤ M) (hCsp : 0 ≤ Csp) (hCt : 0 ≤ Ct) (hr : 0 < r) (j : ℕ) :
    M^p.val*(Csp*(2:ℝ)^j/r)^p.val+
      M^2*(Ct*Real.rpow 2 ((j:ℝ)*p.val)/r^p.val) ≤
      (Csp^p.val+Ct)*(2^p.val)^j*(M^p.val+M^2)*r^(-p.val) := by
  have htwo : ((2:ℝ)^j)^p.val = Real.rpow 2 ((j:ℝ)*p.val) := by
    change ((2:ℝ)^j)^p.val = (2:ℝ)^((j:ℝ)*p.val)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hb : Real.rpow 2 ((j:ℝ)*p.val) = (2^p.val)^j := by
    change (2:ℝ)^((j:ℝ)*p.val) = ((2:ℝ)^p.val)^j
    rw [show (j:ℝ)*p.val = p.val*(j:ℝ) by ring,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hcoeff : M^p.val*Csp^p.val+M^2*Ct ≤ (Csp^p.val+Ct)*(M^p.val+M^2) := by
    have h1 := mul_nonneg (Real.rpow_nonneg hM p.val) hCt
    have h2 := mul_nonneg (sq_nonneg M) (Real.rpow_nonneg hCsp p.val)
    nlinarith only [h1, h2]
  rw [Real.div_rpow (mul_nonneg hCsp (pow_nonneg (by norm_num) _)) hr.le,
    Real.mul_rpow hCsp (pow_nonneg (by norm_num) _), htwo, hb, Real.rpow_neg hr.le]
  calc
    _ = (M^p.val*Csp^p.val+M^2*Ct)*(2^p.val)^j*(r^p.val)⁻¹ := by ring
    _ ≤ ((Csp^p.val+Ct)*(M^p.val+M^2))*(2^p.val)^j*(r^p.val)⁻¹ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (by positivity) _))
        (inv_nonneg.mpr (Real.rpow_nonneg hr.le _))
    _ = _ := by ring

private theorem measureToPoint_unit_rpow_antitone {z s t : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hs : 0 ≤ s) (hst : s ≤ t) : z^t ≤ z^s := by
  by_cases hz : z = 0
  · subst z
    by_cases hs0 : s = 0
    · rw [hs0, Real.rpow_zero]
      exact Real.rpow_le_one (by norm_num) (by norm_num) (hs.trans hst)
    · rw [Real.zero_rpow hs0, Real.zero_rpow (ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne hs (Ne.symm hs0)) hst))]
  · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hz0 (Ne.symm hz)) hz1 hst

private theorem measureToPoint_product_exponents (p : PParabolic.Exponent) :
    max p.val 2 ≤ (max p.val 2/min p.val 2)*p.val ∧
    max p.val 2 ≤ 2*(max p.val 2/min p.val 2) := by
  have hmin : 0 < min p.val 2 := lt_min p.pos (by norm_num)
  have hα : 0 ≤ max p.val 2/min p.val 2 :=
    (lt_of_lt_of_le zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_power_ratio_ge_one p)).le
  have hEq := div_mul_cancel₀ (max p.val 2) hmin.ne'
  have hp := mul_le_mul_of_nonneg_left (min_le_left p.val 2) hα
  have h2 := mul_le_mul_of_nonneg_left (min_le_right p.val 2) hα
  constructor <;> nlinarith only [hEq, hp, h2]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_product_square_bound (p : PParabolic.Exponent) {z w : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (z^(max p.val 2/min p.val 2)*w)^2 ≤ z^(max p.val 2)*w^2 := by
  let α := max p.val 2/min p.val 2
  have hpow : z^(α*2) ≤ z^(max p.val 2) :=
    Wiener.LocalEnergy.Degenerate.measureToPoint_unit_rpow_antitone hz0 hz1 ((p.pos.trans_le (le_max_left _ _)).le)
      (by nlinarith only [(Wiener.LocalEnergy.Degenerate.measureToPoint_product_exponents p).2])
  calc
    _ = z^(α*2)*w^2 := by rw [Real.rpow_mul hz0, Real.rpow_two, mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (sq_nonneg w)

/-- Literal weak-product gradient bound, valid at cutoff zeros and for all p. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_product_gradient_bound {n : ℕ} (p : PParabolic.Exponent)
    {z w : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hw0 : 0 ≤ w)
    (v d : PParabolic.HilbertVec n) :
    ‖z^(max p.val 2/min p.val 2) • v +
      w • ((max p.val 2/min p.val 2*z^(max p.val 2/min p.val 2-1)) • d)‖^p.val ≤
    (2^(p.val-1)*(1+(max p.val 2/min p.val 2)^p.val))*
      (z^(max p.val 2)*‖v‖^p.val + w^p.val*z^(max p.val 2-p.val)*‖d‖^p.val) := by
  let α := max p.val 2/min p.val 2
  let q := max p.val 2
  have hα : 1 ≤ α := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_power_ratio_ge_one p
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  have hq0 : 0 ≤ q := (p.pos.trans_le (le_max_left _ _)).le
  have hqp : 0 ≤ q-p.val := sub_nonneg.mpr (le_max_left _ _)
  have hpow1 : z^(α*p.val) ≤ z^q :=
    Wiener.LocalEnergy.Degenerate.measureToPoint_unit_rpow_antitone hz0 hz1 hq0 (Wiener.LocalEnergy.Degenerate.measureToPoint_product_exponents p).1
  have hpow2 : z^((α-1)*p.val) ≤ z^(q-p.val) :=
    Wiener.LocalEnergy.Degenerate.measureToPoint_unit_rpow_antitone hz0 hz1 hqp
      (by nlinarith only [(Wiener.LocalEnergy.Degenerate.measureToPoint_product_exponents p).1])
  have ha : ‖z^α • v‖^p.val ≤ z^q*‖v‖^p.val := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hz0 _),
      Real.mul_rpow (Real.rpow_nonneg hz0 _) (norm_nonneg _), ← Real.rpow_mul hz0]
    exact mul_le_mul_of_nonneg_right hpow1 (Real.rpow_nonneg (norm_nonneg _) _)
  have hb : ‖w • ((α*z^(α-1)) • d)‖^p.val ≤
      α^p.val*(w^p.val*z^(q-p.val)*‖d‖^p.val) := by
    have hcoef : 0 ≤ α*z^(α-1) := mul_nonneg hα0 (Real.rpow_nonneg hz0 _)
    calc
      _ = w^p.val*α^p.val*z^((α-1)*p.val)*‖d‖^p.val := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hw0, Real.norm_of_nonneg hcoef,
          Real.mul_rpow hw0 (mul_nonneg hcoef (norm_nonneg _)),
          Real.mul_rpow hcoef (norm_nonneg _),
          Real.mul_rpow hα0 (Real.rpow_nonneg hz0 _), ← Real.rpow_mul hz0]
        ring
      _ ≤ α^p.val*(w^p.val*z^(q-p.val)*‖d‖^p.val) := by
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow2
            (mul_nonneg (Real.rpow_nonneg hw0 p.val) (Real.rpow_nonneg hα0 p.val)))
          (Real.rpow_nonneg (norm_nonneg d) p.val)
        nlinarith only [h]
  have hnorm : ‖z^α • v+w • ((α*z^(α-1)) • d)‖^p.val ≤
      2^(p.val-1)*(‖z^α • v‖^p.val+‖w • ((α*z^(α-1)) • d)‖^p.val) := by
    have h := NNReal.rpow_add_le_mul_rpow_add_rpow
      ‖z^α • v‖₊ ‖w • ((α*z^(α-1)) • d)‖₊ p.one_lt.le
    have hreal : (‖z^α • v‖+‖w • ((α*z^(α-1)) • d)‖)^p.val ≤
        2^(p.val-1)*(‖z^α • v‖^p.val+‖w • ((α*z^(α-1)) • d)‖^p.val) := by
      exact_mod_cast h
    exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) p.pos.le).trans hreal
  have hA0 : 0 ≤ z^q*‖v‖^p.val := by positivity
  have hB0 : 0 ≤ w^p.val*z^(q-p.val)*‖d‖^p.val := by positivity
  have hαp0 : 0 ≤ α^p.val := Real.rpow_nonneg hα0 _
  have hsum : ‖z^α • v‖^p.val+‖w • ((α*z^(α-1)) • d)‖^p.val ≤
      (1+α^p.val)*(z^q*‖v‖^p.val+w^p.val*z^(q-p.val)*‖d‖^p.val) := by
    have hcross := mul_nonneg hαp0 hA0
    nlinarith only [ha, hb, hcross, hB0]
  exact hnorm.trans (by
    calc
      _ ≤ 2^(p.val-1)*((1+α^p.val)*
          (z^q*‖v‖^p.val+w^p.val*z^(q-p.val)*‖d‖^p.val)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring)

/-- The backward-cylinder energy estimate, with structural constants fixed
before the original data. -/
private theorem measureToPoint_backward_energy :
  ∀ (p : PParabolic.Exponent), ∃ b : ℝ, 1 < b ∧
    ∃ Ct : ℝ, 0 < Ct ∧
    ∀ (n : ℕ), 2 ≤ n → ∃ Csp Ce : ℝ,
      0 < Csp ∧ 0 < Ce ∧
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (x₀ : PParabolic.Space n) (t₀ r μ M a : ℝ),
        0 < r → 0 < M → 0 < a → a < 1 →
        closure (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p) ⊆ U →
        ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          PParabolic.IsWeakSupersolutionWith p U u G →
          (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p), μ ≤ u y) →
          ∃ ζ : ℕ → PParabolic.Space n × ℝ → ℝ,
            (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ζ j) ∧ HasCompactSupport (ζ j) ∧
              (∀ y, 0 ≤ ζ j y ∧ ζ j y ≤ 1) ∧
              (∀ t ∈ Icc
                (t₀ - Real.rpow (r * PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j) p.val) t₀,
                tsupport (fun x => ζ j (x,t)) ⊆
                  closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ (r * PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j))) ∧
              (∀ x t, (∃ i, |x i - x₀ i| = r * PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j) →
                ζ j (x,t) = 0) ∧
              (∃ ε : ℝ, 0 < ε ∧
                ∀ x t, t ≤ t₀ - Real.rpow (r * PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j) p.val + ε →
                  ζ j (x,t) = 0) ∧
              (∀ y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p (j+1), ζ j y = 1) ∧
              (∀ y, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ζ j) y‖ ≤
                Csp * (2:ℝ)^j / r) ∧
              (∀ y, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ζ j) y| ≤
                Ct * Real.rpow 2 ((j:ℝ)*p.val) / Real.rpow r p.val)) ∧
            ∀ j, ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
                (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ (r * PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j))
                (t₀ - Real.rpow (r * PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j) p.val) t₀
                (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardTruncation u (ζ j) μ M a j p) H ∧
              (essSup (fun t => ∫⁻ x in
                  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ (r * PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j),
                    ENNReal.ofReal
                      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardTruncation u (ζ j) μ M a j p (x,t)^2))
                  (volume.restrict
                    (Ioo (t₀ - Real.rpow
                      (r * PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j) p.val) t₀)) +
                ∫⁻ y, ENNReal.ofReal (Real.rpow ‖H y‖ p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                  (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ (r * PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j))
                  (t₀ - Real.rpow (r * PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j) p.val) t₀) ≤
                ENNReal.ofReal
                  (Ce * b^j * (Real.rpow M p.val + M^2) * Real.rpow r (-p.val)) *
                  volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j)
 := by
  intro p
  let α := max p.val 2/min p.val 2
  let K : ℝ := 2^(p.val-1)*(1+α^p.val)
  have hα0 : 0 ≤ α := zero_le_one.trans (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_power_ratio_ge_one p)
  have hK : 0 ≤ K := mul_nonneg (by positivity)
    (add_nonneg zero_le_one (Real.rpow_nonneg hα0 p.val))
  obtain ⟨C, hC, hsource⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_measureToPoint_centered_truncated_energy p (max p.val 2) le_rfl
  let Cprod : ℝ := (1+K)*(C+1)
  have hCprod : 0 < Cprod := mul_pos (by linarith only [hK]) (by linarith only [hC])
  obtain ⟨Ct, hCt, hcut⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_measureToPoint_backward_cutoffs p
  refine ⟨2^p.val, ?_, Ct, hCt, ?_⟩
  · simpa only [Real.one_rpow] using
      Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2) p.pos
  intro n hn
  obtain ⟨Csp, hCsp, hcut⟩ := hcut n hn
  refine ⟨Csp, Cprod*(Csp^p.val+Ct), hCsp, ?_, ?_⟩
  · exact mul_pos hCprod (add_pos (Real.rpow_pos_of_pos hCsp _) hCt)
  intro U hU x₀ t₀ r μ M a hr hM ha ha1 hQ u G hu hμ
  obtain ⟨ζ, hζ⟩ := hcut x₀ t₀ r hr
  refine ⟨ζ, ?_, ?_⟩
  · intro j
    obtain ⟨hs, hc, h01, hsupport, hlateral, hbottom, hone, hspace, htime⟩ := hζ j
    exact ⟨hs, hc, h01, fun t _ => (hsupport t).trans subset_closure,
      hlateral, hbottom, hone, hspace, htime⟩
  · intro j
    let D := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j)
    let s := t₀-(r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j)^p.val
    let k := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j
    let ν := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t₀
    let w : PParabolic.Space n × ℝ → ℝ := fun y => max (k-u y) 0
    let v : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => if u y < k then -G y else 0
    let f := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardTruncation u (ζ j) μ M a j p
    let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
      ζ j y^α • v y+w y • ((α*ζ j y^(α-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ζ j) y)
    obtain ⟨hs, hc, h01, hsupport, _, hbottom, _, hspace, htime⟩ := hζ j
    have hrad : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j :=
      lt_of_lt_of_le (by norm_num) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).1
    have hR : 0 < r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j := mul_pos hr hrad
    obtain ⟨hD, hcD⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_open_compact x₀ hR
    have hab : s < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
    have hclosed : closure D ×ˢ Icc s t₀ ⊆ U :=
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_closed_nested_subset p x₀ t₀ hr j).trans hQ
    have hE := hu.1.2.2 D hD hcD s t₀ hab hclosed
    have hwE := (hu.1.lower_positivePart k).2.2 D hD hcD s t₀ hab hclosed
    have hfE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D s t₀ f H :=
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_lower_cutoff_energy_membership p hu.1 hD hcD hab hclosed
        hs hc (fun t _ => hsupport t) k
    refine ⟨H, hfE, ?_⟩
    let A : PParabolic.Space n × ℝ → ℝ := fun y => ζ j y^(max p.val 2)*‖v y‖^p.val
    let B : PParabolic.Space n × ℝ → ℝ := fun y => w y^p.val*ζ j y^(max p.val 2-p.val)*
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ζ j) y‖^p.val
    let T : PParabolic.Space n × ℝ → ℝ := fun y => w y^2*ζ j y^(max p.val 2-1)*
      |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ζ j) y|
    let W : PParabolic.Space n × ℝ → ℝ := fun y => B y+T y
    let E : ℝ≥0∞ := essSup (fun t => ∫⁻ x in D,
      ENNReal.ofReal (ζ j (x,t)^(max p.val 2)*w (x,t)^2)) (volume.restrict (Ioo s t₀))
    let GA : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (A y) ∂ν
    let RHS : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (W y) ∂ν
    let EF : ℝ≥0∞ := essSup (fun t => ∫⁻ x in D,
      ENNReal.ofReal (f (x,t)^2)) (volume.restrict (Ioo s t₀))
    let GH : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (‖H y‖^p.val) ∂ν
    have hA0 (y) : 0 ≤ A y := by have hz := (h01 y).1; dsimp only [A]; positivity
    have hT0 (y) : 0 ≤ T y := by
      have hz := (h01 y).1
      have hw : 0 ≤ w y := le_max_right _ _
      dsimp only [T]
      positivity
    have hW0 (y) : 0 ≤ W y := by
      have hz := (h01 y).1
      have hw : 0 ≤ w y := le_max_right _ _
      dsimp only [W, B]
      exact add_nonneg (by positivity) (hT0 y)
    have hAmeas : AEMeasurable (fun y => ENNReal.ofReal (A y)) ν :=
      (((hs.continuous.aemeasurable.pow_const (max p.val 2)).mul
        (hwE.gradient_memLp.aestronglyMeasurable.norm.aemeasurable.pow_const p.val)).ennreal_ofReal)
    have hterm : EF ≤ E :=
      essSup_mono_ae (Eventually.of_forall fun t => lintegral_mono fun x =>
        ENNReal.ofReal_le_ofReal
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_product_square_bound p (w := w (x,t))
            (h01 (x,t)).1 (h01 (x,t)).2))
    have hpoint (y) : ‖H y‖^p.val ≤ K*(A y+W y) := by
      have hp := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_product_gradient_bound p (h01 y).1 (h01 y).2
        (le_max_right (k-u y) 0) (v y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ζ j) y)
      change ‖H y‖^p.val ≤ K*(A y+B y) at hp
      exact hp.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (le_add_of_nonneg_right (hT0 y))) hK)
    have hGH : GH ≤ ENNReal.ofReal K*(GA+RHS) := by
      calc
        _ ≤ ∫⁻ y, ENNReal.ofReal (K*(A y+W y)) ∂ν :=
          lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hpoint y)
        _ = ENNReal.ofReal K*(GA+RHS) := by
          have heq (y) : ENNReal.ofReal (K*(A y+W y)) =
              ENNReal.ofReal K*(ENNReal.ofReal (A y)+ENNReal.ofReal (W y)) := by
            rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_add (hA0 y) (hW0 y)]
          simp_rw [heq]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hAmeas]
    obtain ⟨ε, hε, hb⟩ := hbottom
    have hzero : ∀ x, ζ j (x,s) = 0 := fun x =>
      hb x s (le_add_of_nonneg_right hε.le)
    have hQopen : D ×ˢ Ioo s t₀ ⊆ U := fun y hy =>
      hclosed ⟨subset_closure hy.1, hy.2.1.le, hy.2.2.le⟩
    have he := hsource n U hU u G hu x₀ (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j)
      s t₀ k hR hab hQopen (ζ j) hs hc h01 (fun t _ => hsupport t) hzero
    change E+GA ≤ ENNReal.ofReal C*RHS at he
    have hνeq : ν = volume.restrict (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j) :=
      Measure.prod_restrict D (Ioo s t₀)
    have hνle : ν ≤ volume.restrict (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p) := by
      rw [hνeq]
      exact Measure.restrict_mono_set volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_nested_subset p x₀ t₀ hr j)
    have hfloor : ∀ᵐ y ∂ν, μ ≤ u y := (Measure.absolutelyContinuous_of_le hνle).ae_le hμ
    have hlowmeasure : ν {y | u y < k} =
        volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j) := by
      rw [hνeq]
      change (volume.restrict (D ×ˢ Ioo s t₀)) {y | u y < k} = _
      rw [Measure.restrict_apply' (hD.measurableSet.prod measurableSet_Ioo)]
      congr 1
      ext y
      exact and_comm
    have hrhs := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_cutoff_rhs_lintegral_bound p ν
      (le_max_left p.val 2) ((show (1:ℝ) ≤ 2 by norm_num).trans (le_max_right p.val 2))
      hM.le hE.value_memLp.aestronglyMeasurable.aemeasurable hfloor (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel_le hM.le ha1.le j)
      h01 hspace htime
    change RHS ≤ ENNReal.ofReal
      (M^p.val*(Csp*(2:ℝ)^j/r)^p.val+
        M^2*(Ct*Real.rpow 2 ((j:ℝ)*p.val)/r^p.val))*ν {y | u y < k} at hrhs
    rw [hlowmeasure] at hrhs
    have hL1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal (1+K) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hK)
    have hLK : ENNReal.ofReal K ≤ ENNReal.ofReal (1+K) :=
      ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)
    change EF+GH ≤ ENNReal.ofReal
      ((Cprod*(Csp^p.val+Ct))*(2^p.val)^j*(M^p.val+M^2)*r^(-p.val))*
      volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j)
    calc
      EF+GH ≤ E+ENNReal.ofReal K*(GA+RHS) := add_le_add hterm hGH
      _ ≤ ENNReal.ofReal (1+K)*E+ENNReal.ofReal (1+K)*(GA+RHS) := by
        apply add_le_add
        · simpa only [one_mul] using mul_le_mul_of_nonneg_right hL1 (show (0:ℝ≥0∞) ≤ E by positivity)
        · exact mul_le_mul_of_nonneg_right hLK (by positivity)
      _ = ENNReal.ofReal (1+K)*(E+GA+RHS) := by ring
      _ ≤ ENNReal.ofReal (1+K)*(ENNReal.ofReal C*RHS+RHS) :=
        mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by positivity)
      _ = ENNReal.ofReal Cprod*RHS := by
        dsimp only [Cprod]
        rw [ENNReal.ofReal_mul (by linarith only [hK]),
          ENNReal.ofReal_add hC.le zero_le_one, ENNReal.ofReal_one]
        ring
      _ ≤ ENNReal.ofReal Cprod*(ENNReal.ofReal
          (M^p.val*(Csp*(2:ℝ)^j/r)^p.val+
            M^2*(Ct*Real.rpow 2 ((j:ℝ)*p.val)/r^p.val))*
          volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j)) :=
        mul_le_mul_of_nonneg_left hrhs (by positivity)
      _ = ENNReal.ofReal
          (Cprod*(M^p.val*(Csp*(2:ℝ)^j/r)^p.val+
            M^2*(Ct*Real.rpow 2 ((j:ℝ)*p.val)/r^p.val)))*
          volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j) := by
        rw [ENNReal.ofReal_mul hCprod.le, mul_assoc]
      _ ≤ ENNReal.ofReal
          (Cprod*((Csp^p.val+Ct)*(2^p.val)^j*(M^p.val+M^2)*r^(-p.val)))*
          volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j) :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left
            (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_scaled_rhs_coefficient p hM.le hCsp.le hCt.le hr j) hCprod.le)) (by positivity)
      _ = _ := by
        congr 1
        congr 1
        ring

/-- The literal source level-gap identity. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel_gap (μ M a : ℝ) (j : ℕ) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a (j+1) =
      (1-a)*M/(2:ℝ)^(j+1) := by
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel]
  rw [pow_succ]
  field_simp
  ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel_antitone {μ M a : ℝ} (hM : 0 ≤ M) (ha : a ≤ 1) :
    Antitone (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a) := by
  apply antitone_nat_of_succ_le
  intro j
  apply sub_nonneg.mp
  rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel_gap]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr ha) hM) (pow_nonneg (by norm_num) _)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_antitone : Antitone PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius := by
  apply antitone_nat_of_succ_le
  intro j
  apply sub_nonneg.mp
  rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_gap]
  positivity

private theorem tendsto_measureToPointBackwardLevel (μ M a : ℝ) :
    Tendsto (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a) atTop (𝓝 (μ+a*M)) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  change Tendsto (fun j => μ+a*M+(1-a)*M/(2:ℝ)^j) atTop (𝓝 (μ+a*M))
  simpa only [div_eq_mul_inv, one_mul, inv_pow, mul_zero, add_zero] using (hp.const_mul ((1-a)*M)).const_add (μ+a*M)

private theorem tendsto_measureToPointBackwardRadius :
    Tendsto PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius atTop (𝓝 ((3:ℝ)/4)) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  change Tendsto (fun j => (3:ℝ)/4+(1/2:ℝ)^(j+2)) atTop (𝓝 ((3:ℝ)/4))
  simpa only [pow_add, zero_mul, add_zero] using
    (hp.mul_const ((1/2:ℝ)^2)).const_add ((3:ℝ)/4)

end Wiener.LocalEnergy.Degenerate
