/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.MeasureToPointBackwardEnergy
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
public import PParabolic.Equation.Weak.Basic.Profiles
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

/- Energy estimates for measure-to-point iteration with tests supported in the
interior of the cylinder. The support condition remains in the open interior
rather than being enlarged to the closure. -/
public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal ContDiff
namespace Wiener.LocalEnergy.Degenerate
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_backward_energy_interior :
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
                  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ (r * PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j)) ∧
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
    exact ⟨hs, hc, h01, fun t _ => hsupport t,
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


end Wiener.LocalEnergy.Degenerate
