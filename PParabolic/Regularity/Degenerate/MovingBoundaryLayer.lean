/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Degenerate

/-- The bracket is negative on one structural interval next to zero. -/
private theorem plateau_bracket_negative_interval (n : ℕ) {p : ℝ} (hp : 2 < p) :
    ∃ z0 : ℝ, 0 < z0 ∧ z0 < 1 ∧
      ∀ z ∈ Ioo (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
        (z < z0 → p*((p-1)/(p-2))*z^2-(p-1)+
          ((n : ℝ)-1)*c*z*(1-z^2) < 0) ∧
        (0 < -deriv (fun u => (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p u)^(p-1)) z +
          ((n : ℝ)-1)*c*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p z)^(p-1) → z0 ≤ z) := by
  let gamma := (p-1)/(p-2)
  let D := p*gamma+(n : ℝ)
  let z0 := min (1/2) ((p-1)/(2*D))
  have hg : 0 < gamma := div_pos (by linarith) (by linarith)
  have hD : 0 < D := add_pos_of_pos_of_nonneg (mul_pos (by linarith) hg) (Nat.cast_nonneg n)
  have hz0 : 0 < z0 := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  refine ⟨z0,hz0,lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
  intro z hz c hc
  have hbase : 0 < 1-z^2 := by nlinarith only [hz.1,hz.2]
  have hcurv : ((n : ℝ)-1)*c*z*(1-z^2) ≤ (n : ℝ)*z := by
    have hax : c*(1-z^2) ≤ 1 := by nlinarith only [hc.1,hc.2,hbase,sq_nonneg z]
    by_cases hn : (1 : ℝ) ≤ n
    · have h := mul_le_mul_of_nonneg_left hax (by linarith : 0 ≤ (n : ℝ)-1)
      have h' := mul_le_mul_of_nonneg_right h hz.1.le
      nlinarith only [h',hz.1]
    · have hneg : ((n : ℝ)-1)*c*z*(1-z^2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) hc.1) hz.1.le) hbase.le
      exact hneg.trans (mul_nonneg (Nat.cast_nonneg n) hz.1.le)
  have hH : p*gamma*z^2-(p-1)+((n : ℝ)-1)*c*z*(1-z^2) ≤ D*z-(p-1) := by
    have hzz : z^2 ≤ z := by nlinarith only [hz.1,hz.2]
    have hmul := mul_le_mul_of_nonneg_left hzz (mul_pos (by linarith : 0 < p) hg).le
    dsimp only [D]
    nlinarith only [hcurv,hmul]
  have hneg : z < z0 → p*gamma*z^2-(p-1)+((n : ℝ)-1)*c*z*(1-z^2) < 0 := by
    intro hzz
    have hzbound : z < (p-1)/(2*D) := lt_of_lt_of_le hzz (min_le_right _ _)
    have hh := (lt_div_iff₀ (by positivity : 0 < 2*D)).mp hzbound
    nlinarith only [hh,hH,hp]
  refine ⟨hneg,?_⟩
  intro hpos
  by_contra hh
  have h := hneg (lt_of_not_ge hh)
  rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_layer_bracket_factor n hp hz] at hpos
  have hpre : 0 ≤ (2*gamma)^(p-1)*z^(p-2)*(1-z^2)^(gamma-1) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith only [hg]) _)
      (Real.rpow_nonneg hz.1.le _)) (Real.rpow_nonneg hbase.le _)
  have hprod := mul_nonpos_of_nonneg_of_nonpos hpre h.le
  exact (not_lt_of_ge hprod) hpos

/-- A classical plateau boundary layer for `p > 2`. -/
private theorem exists_classical_plateau_boundary_layer (n : ℕ)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ p.val*C ≤ K ∧
      (∀ z a : ℝ, z ∈ Ioo 0 1 → a ∈ Icc 0 1 →
        let g := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val
        let bracket := -deriv (fun z => (g z)^(p.val-1)) z +
          (n-1 : ℝ)*a*(g z)^(p.val-1)
        bracket = (2*((p.val-1)/(p.val-2)))^(p.val-1) *
          z^(p.val-2)*(1-z^2)^((p.val-1)/(p.val-2)-1) *
          (p.val*((p.val-1)/(p.val-2))*z^2-(p.val-1)+(n-1 : ℝ)*a*z*(1-z^2)) ∧
        max bracket 0 ≤ C*z*g z) ∧
      ∀ b R s : ℝ, 0 < b → 0 < R →
        let S := s+(R/2)^p.val/(K*b^(p.val-2))
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s S = R/2 ∧
        (∀ t : ℝ, s < t → (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t ≤ R/2 ↔ t ≤ S)) ∧
        ∃ B : PParabolic.Space n × ℝ → ℝ,
        (∀ y : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerDomain (n := n) p.val K b s R,
          B y.val = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayer p.val K b s R y) ∧
        PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S)
          B (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B) ∧
        (∀ t ∈ Ioc s S, ∀ x : PParabolic.Space n, PParabolic.spatialLength x = R → B (x,t) = b) ∧
        (∀ x ∈ PParabolic.euclideanBall (n := n) R,
          Tendsto (fun t => B (x,t)) (𝓝[>] s) (𝓝 0)) ∧
        (∀ t ∈ Ioc s S, ∀ x : PParabolic.Space n,
          PParabolic.spatialLength x ≤ R-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t → B (x,t) = 0) ∧
        (∀ y : PParabolic.Space n × ℝ,
          s < y.2 → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 ≤ R/2 →
          PParabolic.spatialLength y.1 ∈ Ioo (R-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2) R →
          let l := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2
          let z := (R-PParabolic.spatialLength y.1)/l
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative B y =
            b * deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s) y.2 / l * z *
              PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val z ∧
          (∑ i : Fin n, fderiv ℝ
            (fun x : PParabolic.Space n => PParabolic.Equation.pFlux p
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B (x,y.2)) i) y.1 (PParabolic.FunctionSpaces.Internal.basisVec i)) =
            b^(p.val-1)/l^p.val *
              (-deriv (fun z => (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val z)^(p.val-1)) z +
                (n-1 : ℝ)*l/PParabolic.spatialLength y.1*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val z)^(p.val-1))) ∧
        (∀ t ∈ Ioc s S, ∀ x : PParabolic.Space n,
          PParabolic.spatialLength x = R-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t →
            B (x,t) = 0 ∧ PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B (x,t)) = 0) ∧
        (B = fun y : PParabolic.Space n × ℝ =>
          b*(max (1-((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2)^2) 0)^((p.val-1)/(p.val-2))) := by
  obtain ⟨C,hC,hscalar⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_plateau_scalar_bound n p.val hp
  let K := p.val*(C+1)
  have hK : 0 < K := mul_pos (lt_trans (by norm_num) hp) (by linarith only [hC])
  refine ⟨K,C,hK,hC,?_,?_,?_⟩
  · dsimp only [K]; nlinarith only [hp]
  · intro z a hz ha
    exact ⟨PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_layer_bracket_factor n hp hz, hscalar z a hz ha⟩
  · intro b R s hb hR
    have hlife := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_layer_lifetime (lt_trans (by norm_num) hp) hK hb hR s
    refine ⟨hlife.1, hlife.2, ?_⟩
    let S := s+(R/2)^p.val/(K*b^(p.val-2))
    let B := fun y : PParabolic.Space n × ℝ =>
      b*(max (1-((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2)^2) 0)^((p.val-1)/(p.val-2))
    have hgamma : 0 < (p.val-1)/(p.val-2) := div_pos (by linarith only [hp]) (by linarith only [hp])
    have hzero : ∀ t : ℝ, s < t → ∀ x : PParabolic.Space n,
        PParabolic.spatialLength x ≤ R-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t → B (x,t) = 0 := by
      intro t ht x hx
      dsimp only [B]
      rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_zero hgamma (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos hK hb ht)
        (by linarith only [hx] : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t ≤ R-PParabolic.spatialLength x), mul_zero]
    have hagree : ∀ y : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerDomain (n := n) p.val K b s R,
        B y.val = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayer p.val K b s R y := by
      intro y
      obtain ⟨_,_,_,_,hyR,hyt,_⟩ := y.property
      have hw := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos (p := p.val) hK hb hyt
      unfold PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayer
      split_ifs with hf
      · dsimp only [B]
        rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_active hw (sub_nonneg.mpr hyR)
          (by linarith only [hf] : R-PParabolic.spatialLength y.val.1 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.val.2)]
      · exact hzero y.val.2 hyt y.val.1 (le_of_not_gt hf)
    have hlateral : ∀ t ∈ Ioc s S, ∀ x : PParabolic.Space n, PParabolic.spatialLength x = R → B (x,t) = b := by
      intro t _ x hx
      dsimp only [B]
      rw [hx]
      norm_num
    have hinitial : ∀ x ∈ PParabolic.euclideanBall (n := n) R,
        Tendsto (fun t => B (x,t)) (𝓝[>] s) (𝓝 0) := by
      intro x hx
      have hxR : PParabolic.spatialLength x < R := hx
      have hwidth := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.tendsto_plateauLayerWidth_initial (lt_trans (by norm_num) hp) K b s).mono_left
        (show 𝓝[>] s ≤ 𝓝 s from nhdsWithin_le_nhds)
      have heq : (fun t => B (x,t)) =ᶠ[𝓝[>] s] (fun _ => (0 : ℝ)) := by
        filter_upwards [self_mem_nhdsWithin, hwidth.eventually (gt_mem_nhds (sub_pos.mpr hxR))] with t ht hw
        exact hzero t ht x (by linarith only [hw])
      exact tendsto_const_nhds.congr' heq.symm
    have hregular : ∀ y : PParabolic.Space n × ℝ, s < y.2 → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 ≤ R/2 →
        ContDiffAt ℝ 1 B y := by
      intro y hyt hyw
      exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_plateau_layer_formula hp hK hb hyt (by linarith only [hyw,hR]) y.1
    refine ⟨B,hagree,?_,hlateral,hinitial,?_,?_,?_,?_⟩
    · have henergy : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S)
          B (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B) := by
        apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.local_contDiff_hasEnergyOnOpen p _ ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo) B
        intro y hy
        exact hregular y hy.2.1 ((hlife.2 y.2 hy.2.1).mpr hy.2.2.le)
      refine ⟨henergy,?_⟩
      have hannular : ∀ y : PParabolic.Space n × ℝ, y ∈ PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S →
          R-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 < PParabolic.spatialLength y.1 →
          0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative B y -
            ∑ i : Fin n, fderiv ℝ (fun x : PParabolic.Space n => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B (x,y.2)) i)
              y.1 (PParabolic.FunctionSpaces.Internal.basisVec i) := by
        intro y hy hfront
        have hwle := (hlife.2 y.2 hy.2.1).mpr hy.2.2.le
        have hw := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos (p := p.val) hK hb hy.2.1
        have hrpos : 0 < PParabolic.spatialLength y.1 := by linarith only [hfront,hwle,hR]
        have hz : (R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 ∈ Ioo 0 1 :=
          ⟨div_pos (sub_pos.mpr hy.1) hw,(div_lt_one hw).mpr (by linarith only [hfront])⟩
        have ha : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2/PParabolic.spatialLength y.1 ∈ Icc 0 1 :=
          ⟨(div_pos hw hrpos).le,(div_le_one hrpos).mpr (by linarith only [hwle,hfront])⟩
        have hlen := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasFDerivAt_spatialLength hrpos).differentiableAt
        have hwidth := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_plateauLayerWidth (p := p.val) hK hb hy.2.1).differentiableAt
        have htime := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_profile_time_identity p.val b R PParabolic.spatialLength (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s)
          y.1 y.2 (deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s) y.2) hlen hwidth.hasDerivAt hw
          (sub_pos.mpr hy.1) (by linarith only [hfront])
        have hspace := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_profile_pLaplacian p hp hb (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s)
          hrpos hwidth hw hz
        change PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative B y = _ at htime
        change (∑ i : Fin n, fderiv ℝ (fun x : PParabolic.Space n => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B (x,y.2)) i)
          y.1 (PParabolic.FunctionSpaces.Internal.basisVec i)) = _ at hspace
        rw [htime,hspace,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_time_coefficient (lt_trans (by norm_num) hp) hK hb hy.2.1]
        have hKp : C ≤ K/p.val := by
          dsimp only [K]
          rw [mul_div_cancel_left₀ _ (lt_trans (by norm_num) hp).ne']
          linarith only []
        have hscalar' := hscalar _ _ hz ha
        have hzg : 0 ≤ ((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2)*
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val ((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2) :=
          mul_nonneg hz.1.le (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope_pos hp hz).le
        have hbnd := (le_max_left _ (0 : ℝ)).trans hscalar'
        have hmul := mul_le_mul_of_nonneg_right hKp hzg
        have hcpos : 0 ≤ b^(p.val-1)/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2)^p.val :=
          (div_pos (Real.rpow_pos_of_pos hb _) (Real.rpow_pos_of_pos hw _)).le
        have hbnd' :
            -deriv (fun z => (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val z)^(p.val-1))
                ((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2) +
              (n-1 : ℝ)*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2/PParabolic.spatialLength y.1*
                (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val ((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2))^(p.val-1) ≤
              K/p.val*((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2)*
                PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val ((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2) := by
          calc
            _ ≤ C*((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2)*
                PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val ((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2) := by
              simpa only [mul_div_assoc] using hbnd
            _ ≤ _ := by simpa only [mul_assoc] using hmul
        exact sub_nonneg.mpr (by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbnd' hcpos)
      have hfluxreg : ∀ y ∈ PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S,
          ContDiffAt ℝ 1 (fun z => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B z)) y := by
        intro y hy
        have hwl := (hlife.2 y.2 hy.2.1).mpr hy.2.2.le
        exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_plateau_flux p hp hb (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s) hy.1
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_plateauLayerWidth hK hb hy.2.1)
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos hK hb hy.2.1) (by linarith only [hwl,hR])
      have hfrontnull := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_front_volume_zero (n := n) (lt_trans (by norm_num) hp) hK hb R s
      have havoid := (measure_eq_zero_iff_ae_notMem).mp hfrontnull
      have hsign : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S),
          0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative B y-∑ i : Fin n,
            fderiv ℝ (fun x : PParabolic.Space n => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B (x,y.2)) i) y.1 (PParabolic.FunctionSpaces.Internal.basisVec i) := by
        filter_upwards [ae_restrict_of_ae havoid,
          ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo).measurableSet] with y hyfront hy
        by_cases hann : R-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 < PParabolic.spatialLength y.1
        · exact hannular y hy hann
        · have hcore : PParabolic.spatialLength y.1+PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 < R := by
            have hne : PParabolic.spatialLength y.1 ≠ R-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 := by
              intro he
              exact hyfront ⟨hy.2.1,he⟩
            have hh := lt_of_le_of_ne (le_of_not_gt hann) hne
            linarith only [hh]
          have hezero : B =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.extended_plateau_eventually_zero hp (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s)
              (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_plateauLayerWidth hK hb hy.2.1).continuousAt
              (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos hK hb hy.2.1) hcore
          have hdf : fderiv ℝ B y = 0 :=
            ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq hezero).fderiv
          have hdt : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative B y = 0 := by
            change fderiv ℝ B y (0,1) = 0
            rw [hdf,zero_apply]
          have hfzero := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.eventually_zero_spatial_pFlux p hezero
          have hsec : (fun x : PParabolic.Space n => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B (x,y.2))) =ᶠ[𝓝 y.1]
              (fun _ => (0 : PParabolic.HilbertVec n)) :=
            (show ContinuousAt (fun x : PParabolic.Space n => (x,y.2)) y.1 from
              continuousAt_id.prodMk continuousAt_const).eventually hfzero
          have hdiv (i : Fin n) :
              fderiv ℝ (fun x : PParabolic.Space n => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B (x,y.2)) i) y.1 (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
            have hcoord : (fun x : PParabolic.Space n => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B (x,y.2)) i) =ᶠ[𝓝 y.1]
                (fun _ => (0 : ℝ)) := hsec.mono (fun _ he => congrArg (fun v : PParabolic.HilbertVec n => v i) he)
            rw [((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y.1).congr_of_eventuallyEq hcoord).fderiv,zero_apply]
          rw [hdt]
          simp only [hdiv,Finset.sum_const_zero,sub_self,le_refl]
      have hweak := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.raw_supersolution_of_local_classical p (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S)
        ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo) B
        (fun y hy => hregular y hy.2.1 ((hlife.2 y.2 hy.2.1).mpr hy.2.2.le)) hfluxreg hsign
      exact hweak.2
    · intro t ht x hx
      exact hzero t ht.1 x hx
    · intro y hyt hywidth hyann
      dsimp only
      refine ⟨?_,?_⟩
      · have hrpos : 0 < PParabolic.spatialLength y.1 := by linarith only [hyann.1,hywidth,hR]
        have hxvec : PParabolic.HilbertVec.ofVec y.1 ≠ 0 := by
          intro he
          have hz : PParabolic.spatialLength y.1 = 0 := by rw [PParabolic.Analysis.spatialLength_eq_norm, he, norm_zero]
          linarith only [hrpos,hz]
        have hlen : DifferentiableAt ℝ (fun x : PParabolic.Space n => PParabolic.spatialLength x) y.1 := by
          simp_rw [PParabolic.Analysis.spatialLength_eq_norm]
          exact (PParabolic.HilbertVec.ofVecL n).differentiableAt.norm ℝ hxvec
        have hl : HasDerivAt (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s)
            (deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s) y.2) y.2 :=
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_plateauLayerWidth (p := p.val) hK hb hyt).differentiableAt.hasDerivAt
        exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_profile_time_identity p.val b R PParabolic.spatialLength (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s)
          y.1 y.2 (deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s) y.2) hlen hl
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos hK hb hyt) (sub_pos.mpr hyann.2) (by linarith only [hyann.1])
      · have hrpos : 0 < PParabolic.spatialLength y.1 := by linarith only [hyann.1,hywidth,hR]
        have hw := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos (p := p.val) hK hb hyt
        have hz : (R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 ∈ Ioo 0 1 :=
          ⟨div_pos (sub_pos.mpr hyann.2) hw,
            (div_lt_one hw).mpr (by linarith only [hyann.1])⟩
        exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_profile_pLaplacian p hp hb (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s) hrpos
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_plateauLayerWidth (p := p.val) hK hb hyt).differentiableAt hw hz
    · intro t ht x hx
      refine ⟨hzero t ht.1 x (by rw [hx]),?_⟩
      have hw := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos (p := p.val) hK hb ht.1
      have hwle : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t ≤ R/2 := hlife.2 t ht.1 |>.mpr ht.2
      have hr0 : 0 < PParabolic.spatialLength x := by rw [hx]; linarith only [hwle,hR]
      have hxvec : PParabolic.HilbertVec.ofVec x ≠ 0 := by
        intro he
        have hz : PParabolic.spatialLength x = 0 := by rw [PParabolic.Analysis.spatialLength_eq_norm, he, norm_zero]
        linarith only [hr0,hz]
      have hvec : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec y.1) (x,t) :=
        (PParabolic.HilbertVec.ofVecL n).differentiableAt.comp (x,t) differentiableAt_fst
      have hlen : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) (x,t) := by
        simp_rw [PParabolic.Analysis.spatialLength_eq_norm]
        exact hvec.norm ℝ hxvec
      have hwidth : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2) (x,t) := by
        have hdw : DifferentiableAt ℝ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s) t :=
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_plateauLayerWidth (p := p.val) hK hb ht.1).differentiableAt
        have hds : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => y.2) (x,t) := differentiableAt_snd
        simpa only [Function.comp_apply] using! hdw.comp (x,t) hds
      have hnum : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => R-PParabolic.spatialLength y.1) (x,t) := by
        simpa only [Pi.sub_apply] using! (differentiableAt_const R).sub hlen
      have hden : (fun y : PParabolic.Space n × ℝ => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2) (x,t) ≠ 0 := hw.ne'
      have hquot := hnum.mul (hwidth.inv hden)
      have hin : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ =>
          1-((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2)^2) (x,t) := by
        simpa only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv] using!
          (differentiableAt_const (1 : ℝ)).sub (hquot.pow 2)
      have hin0 : 1-((R-PParabolic.spatialLength x)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t)^2 = 0 := by
        rw [hx, sub_sub_cancel, div_self hw.ne']
        norm_num
      have hg1 : 1 < (p.val-1)/(p.val-2) := by
        apply (lt_div_iff₀ (sub_pos.mpr hp)).mpr
        linarith only []
      have hflat := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasFDerivAt_positive_rpow_flat hin hin0 hg1).const_mul b
      have hfder : fderiv ℝ B (x,t) = 0 := by
        have hf := hflat.fderiv
        change fderiv ℝ (fun y : PParabolic.Space n × ℝ => b*(max (1-((R-PParabolic.spatialLength y.1)/
          PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2)^2) 0)^((p.val-1)/(p.val-2))) (x,t) = 0
        simpa only [smul_zero] using hf
      have hgzero : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B (x,t) = 0 := by
        apply PiLp.ext
        intro i
        change fderiv ℝ B (x,t) (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
        rw [hfder, zero_apply]
      rw [hgzero, PParabolic.Equation.Internal.pFlux_zero]
    · rfl

/-- Distributional time and divergence identities for a local C1 profile and flux. -/
private theorem local_classical_distributional_identities {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : PParabolic.Space n × ℝ → ℝ)
    (hf : ∀ y ∈ U, ContDiffAt ℝ 1 f y)
    (hflux : ∀ y ∈ U, ContDiffAt ℝ 1 (fun z => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z)) y)
    (τ L : PParabolic.Space n × ℝ → ℝ)
    (ht : τ =ᵐ[volume.restrict U] PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f)
    (hL : L =ᵐ[volume.restrict U] fun y => ∑ i : Fin n,
      fderiv ℝ (fun x : PParabolic.Space n => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (x,y.2)) i) y.1 (PParabolic.FunctionSpaces.Internal.basisVec i))
    (phi : PParabolic.Analysis.smoothTestSubmodule U) :
    Integrable (fun y => τ y*phi.val y) (volume.restrict U) ∧
    Integrable (fun y => L y*phi.val y) (volume.restrict U) ∧
    (∫ y, f y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y ∂volume.restrict U) =
      -(∫ y, τ y*phi.val y ∂volume.restrict U) ∧
    (∫ y, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val y)
      ∂volume.restrict U) = -(∫ y, L y*phi.val y ∂volume.restrict U) := by
  let J := fun z => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z)
  let Ji := fun i : Fin n => fun z : PParabolic.Space n × ℝ => J z i
  have hpsi := phi.property.1
  have hc := phi.property.2.1
  have hs := phi.property.2.2
  have hfi : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 1 (Ji i) y := by
    intro i y hy
    exact (contDiffAt_piLp 2).mp (hflux y hy) i
  have htime := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.compact_test_local_integration_by_parts f phi.val
    (fun y hy => hf y (hs hy)) hpsi hc (0,1)
  have hspace (i : Fin n) := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.compact_test_local_integration_by_parts (Ji i) phi.val
    (fun y hy => hfi i y (hs hy)) hpsi hc (PParabolic.FunctionSpaces.Internal.basisVec i,0)
  have heqG (y : PParabolic.Space n × ℝ) : inner ℝ (J y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val y) =
      ∑ i : Fin n, Ji i y*fderiv ℝ phi.val y (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply,conj_trivial,PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have hdiv : Integrable (fun y => ∑ i : Fin n, fderiv ℝ (Ji i) y (PParabolic.FunctionSpaces.Internal.basisVec i,0)*phi.val y) volume :=
    integrable_finsetSum Finset.univ (fun i _ => (hspace i).2.1)
  have he (y : PParabolic.Space n × ℝ) (hy : y ∈ U) (i : Fin n) :
      fderiv ℝ (Ji i) y (PParabolic.FunctionSpaces.Internal.basisVec i,0) =
        fderiv ℝ (fun x : PParabolic.Space n => J (x,y.2) i) y.1 (PParabolic.FunctionSpaces.Internal.basisVec i) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.fderiv_spatial_section_apply ((hfi i y hy).differentiableAt one_ne_zero) (PParabolic.FunctionSpaces.Internal.basisVec i)).symm
  have ht' : (fun y => τ y*phi.val y) =ᵐ[volume.restrict U]
      (fun y => fderiv ℝ f y (0,1)*phi.val y) := ht.fun_mul (Filter.EventuallyEq.rfl)
  have hL' : (fun y => L y*phi.val y) =ᵐ[volume.restrict U]
      (fun y => ∑ i : Fin n, fderiv ℝ (Ji i) y (PParabolic.FunctionSpaces.Internal.basisVec i,0)*phi.val y) := by
    filter_upwards [hL] with y hy
    by_cases hyU : y ∈ U
    · rw [hy,Finset.sum_mul]
      simp_rw [he y hyU]
      rfl
    · have hz : phi.val y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hyU (hs h))
      simp only [hz,mul_zero,Finset.sum_const_zero]
  refine ⟨htime.2.1.restrict.congr ht'.symm,hdiv.restrict.congr hL'.symm,?_,?_⟩
  · rw [integral_congr_ae ht']
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_)]
    · exact htime.2.2
    · rw [show phi.val y = 0 from image_eq_zero_of_notMem_tsupport (fun h => hy (hs h)),mul_zero]
    · have hd := fderiv_of_notMem_tsupport ℝ (f := phi.val) (fun h => hy (hs h))
      change f y * (fderiv ℝ phi.val y (0,1)) = 0
      rw [hd,zero_apply,mul_zero]
  · rw [integral_congr_ae hL']
    change (∫ y, inner ℝ (J y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val y) ∂volume.restrict U) = _
    simp_rw [heqG]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_)]
    · rw [integral_finsetSum _ (fun i _ => (hspace i).1),
        integral_finsetSum _ (fun i _ => (hspace i).2.1)]
      simp only [(hspace _).2.2,Finset.sum_neg_distrib]
    · rw [show phi.val y = 0 from image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))]
      simp only [mul_zero,Finset.sum_const_zero]
    · have hd := fderiv_of_notMem_tsupport ℝ (f := phi.val) (fun h => hy (hs h))
      simp only [hd,zero_apply,mul_zero,Finset.sum_const_zero]

/-- Actual radial derivatives in the active annulus. -/
private theorem extended_plateau_radial_derivatives {p b R l r : ℝ}
    (hp : 2 < p) (hb : 0 < b) (hl : 0 < l) (hr : R-l < r) (hrR : r < R) :
    let w := fun ρ : ℝ => b*(max (1-((R-ρ)/l)^2) 0)^((p-1)/(p-2))
    let z := (R-r)/l
    deriv w r = b/l*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p z ∧
    deriv (fun ρ => |deriv w ρ|^(p-2)*deriv w ρ) r =
      -(b^(p-1)/l^p)*deriv (fun z => (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p z)^(p-1)) z := by
  let w := fun ρ : ℝ => b*(max (1-((R-ρ)/l)^2) 0)^((p-1)/(p-2))
  have hd (ρ : ℝ) (hρ : ρ ∈ Ioo (R-l) R) : HasDerivAt w (b/l*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p ((R-ρ)/l)) ρ := by
    have hz : (R-ρ)/l ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr hρ.2) hl,(div_lt_one hl).mpr (by linarith only [hρ.1])⟩
    have hh := ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_extended_plateau_profile (z := (R-ρ)/l) hp).comp ρ
      (((hasDerivAt_id ρ).const_sub R).div_const l)).const_mul b
    have hbase : 0 ≤ 1-((R-ρ)/l)^2 := by nlinarith only [hz.1,hz.2]
    simp only [Function.comp_apply,id_eq] at hh
    convert hh using 1 <;> try rfl
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope]
    rw [max_eq_left hbase]
    ring
  have hz : (R-r)/l ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hrR) hl,(div_lt_one hl).mpr (by linarith only [hr])⟩
  have hflux (ρ : ℝ) (hρ : ρ ∈ Ioo (R-l) R) :
      |deriv w ρ|^(p-2)*deriv w ρ = b^(p-1)/l^(p-1)*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p ((R-ρ)/l))^(p-1) := by
    have hzρ : (R-ρ)/l ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr hρ.2) hl,(div_lt_one hl).mpr (by linarith only [hρ.1])⟩
    rw [(hd ρ hρ).deriv]
    have hpos := mul_pos (div_pos hb hl) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope_pos hp hzρ)
    rw [abs_of_pos hpos]
    calc
      _ = (b/l*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p ((R-ρ)/l))^(p-1) := by
        rw [show p-1 = (p-2)+1 by ring,Real.rpow_add hpos,Real.rpow_one]
      _ = _ := by rw [Real.mul_rpow (div_pos hb hl).le (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope_pos hp hzρ).le,
        Real.div_rpow hb.le hl.le]
  have heq : (fun ρ => |deriv w ρ|^(p-2)*deriv w ρ) =ᶠ[𝓝 r]
      (fun ρ => b^(p-1)/l^(p-1)*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p ((R-ρ)/l))^(p-1)) := by
    filter_upwards [Ioo_mem_nhds hr hrR] with ρ hρ
    exact hflux ρ hρ
  have hraw := ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.differentiableAt_plateauLayerSlope_rpow hp hz).hasDerivAt.comp r
    (((hasDerivAt_id r).const_sub R).div_const l)).const_mul (b^(p-1)/l^(p-1))
  refine ⟨(hd r ⟨hr,hrR⟩).deriv,?_⟩
  simp only [Function.comp_apply,id_eq] at hraw
  rw [heq.deriv_eq,hraw.deriv]
  have hpow : l^p = l^(p-1)*l := by
    calc
      _ = l^((p-1)+1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hl,Real.rpow_one]
  rw [hpow]
  ring
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.movingBoundaryLayer {n : ℕ} (p : {p : PParabolic.Exponent // 2 < p.val})
    (K b R : {r : ℝ // 0 < r}) (s : ℝ)
    (y : {y : PParabolic.Space n × ℝ // s < y.2 ∧ PParabolic.spatialLength y.1 ≤ R.val ∧
      (K.val*b.val^(p.val.val-2)*(y.2-s))^(1/p.val.val) ≤ R.val/2}) : ℝ :=
  let ell := (K.val*b.val^(p.val.val-2)*(y.val.2-s))^(1/p.val.val)
  if PParabolic.spatialLength y.val.1 = R.val then b.val else
    if R.val-ell < PParabolic.spatialLength y.val.1 then
      b.val*(1-((R.val-PParabolic.spatialLength y.val.1)/ell)^2)^((p.val.val-1)/(p.val.val-2)) else 0

/-- All constants precede b,R,s,S. Distributional identities exclude both front atoms. -/
private theorem exists_moving_boundary_layer {n : ℕ} (hn : 1 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) :
    let γ := (p.val.val-1)/(p.val.val-2)
    let f := fun z : ℝ => (1-z^2)^γ
    let g := fun z : ℝ => 2*γ*z*(1-z^2)^(γ-1)
    let bracket := fun z c : ℝ =>
      -(deriv (fun u : ℝ => (g u)^(p.val.val-1)) z) + ((n : ℝ)-1)*c*(g z)^(p.val.val-1)
    ∃ (K : {r : ℝ // 0 < r}) (A z0 : ℝ), 0 < A ∧ 0 < z0 ∧ z0 < 1 ∧ p.val.val*A ≤ K.val ∧
      (∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f (-g z) z) ∧
      (∀ z ∈ Ioo (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
        bracket z c = (2*γ)^(p.val.val-1)*z^(p.val.val-2)*(1-z^2)^(γ-1)*
          (p.val.val*γ*z^2-(p.val.val-1)+((n : ℝ)-1)*c*z*(1-z^2)) ∧
        (z < z0 → p.val.val*γ*z^2-(p.val.val-1)+((n : ℝ)-1)*c*z*(1-z^2) < 0) ∧
        (0 < bracket z c → z0 ≤ z) ∧ max 0 (bracket z c) ≤ A*z*g z) ∧
      f 1 = 0 ∧ g 1 = 0 ∧
      ∀ (b R : {r : ℝ // 0 < r}) (s S : ℝ), s < S →
        K.val*b.val^(p.val.val-2)*(S-s) ≤ (R.val/2)^p.val.val →
        let ell := fun t : ℝ => (K.val*b.val^(p.val.val-2)*(t-s))^(1/p.val.val)
        ∃ (B : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
          (w : ℝ × ℝ → ℝ) (τ L : PParabolic.Space n × ℝ → ℝ),
          (∀ y (hy : s < y.2 ∧ PParabolic.spatialLength y.1 ≤ R.val ∧ ell y.2 ≤ R.val/2),
            B y = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.movingBoundaryLayer p K b R s ⟨y,hy⟩) ∧
          (∀ r t, 0 ≤ r → r ≤ R.val → t ∈ Ioo s S →
            w (r,t) = if r = R.val then b.val else
              if R.val-ell t < r then b.val*f ((R.val-r)/ell t) else 0) ∧
          (∀ x t, PParabolic.spatialLength x ≤ R.val → t ∈ Ioo s S → B (x,t) = w (PParabolic.spatialLength x,t)) ∧
          (∀ t ∈ Ioo s S, 0 < ell t ∧ ell t ≤ R.val/2 ∧
            (ell t)^(p.val.val-1)*deriv ell t = K.val*b.val^(p.val.val-2)/p.val.val) ∧
          (∀ r t, t ∈ Ioo s S → R.val-ell t < r → r < R.val →
            let z := (R.val-r)/ell t
            R.val/2 ≤ r ∧ ell t/r ≤ 1 ∧
            HasDerivAt (fun u => w (r,u)) (b.val*deriv ell t/ell t*z*g z) t ∧
            deriv (fun ρ => |deriv (fun u => w (u,t)) ρ|^(p.val.val-2)*
              deriv (fun u => w (u,t)) ρ) r +
              ((n : ℝ)-1)/r*(|deriv (fun u => w (u,t)) r|^(p.val.val-2)*deriv (fun u => w (u,t)) r) =
                b.val^(p.val.val-1)/(ell t)^p.val.val*bracket z (ell t/r) ∧
            0 ≤ b.val*deriv ell t/ell t*z*g z -
                b.val^(p.val.val-1)/(ell t)^p.val.val*bracket z (ell t/r)) ∧
          ContinuousOn B ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R.val} ×ˢ Ioo s S) ∧
          ContinuousOn (fun y => PParabolic.Equation.pFlux p.val (G y)) (PParabolic.euclideanBall R.val ×ˢ Ioo s S) ∧
          (∀ x t, t ∈ Ioo s S → PParabolic.spatialLength x = R.val-ell t →
            B (x,t) = 0 ∧ PParabolic.Equation.pFlux p.val (G (x,t)) = 0) ∧
          (∀ x t, t ∈ Ioo s S → PParabolic.spatialLength x = R.val → B (x,t) = b.val) ∧
          (∀ x ∈ PParabolic.euclideanBall (n := n) R.val,
            Tendsto (fun t => B (x,t)) (𝓝[>] s) (𝓝 0)) ∧
          (∀ x t, t ∈ Ioo s S → PParabolic.spatialLength x < R.val →
            let r := PParabolic.spatialLength x
            let z := (R.val-r)/ell t
            τ (x,t) = (if R.val-ell t < r then b.val*deriv ell t/ell t*z*g z else 0) ∧
            L (x,t) = (if R.val-ell t < r then
              b.val^(p.val.val-1)/(ell t)^p.val.val*bracket z (ell t/r) else 0)) ∧
          (∀ phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R.val ×ˢ Ioo s S),
            Integrable (fun y => τ y*phi.val y) (volume.restrict (PParabolic.euclideanBall R.val ×ˢ Ioo s S)) ∧
            Integrable (fun y => L y*phi.val y) (volume.restrict (PParabolic.euclideanBall R.val ×ˢ Ioo s S)) ∧
            (∫ y, B y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y ∂volume.restrict (PParabolic.euclideanBall R.val ×ˢ Ioo s S)) =
              -(∫ y, τ y*phi.val y ∂volume.restrict (PParabolic.euclideanBall R.val ×ˢ Ioo s S)) ∧
            (∫ y, inner ℝ (PParabolic.Equation.pFlux p.val (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val y)
              ∂volume.restrict (PParabolic.euclideanBall R.val ×ˢ Ioo s S)) =
              -(∫ y, L y*phi.val y ∂volume.restrict (PParabolic.euclideanBall R.val ×ˢ Ioo s S))) ∧
          PParabolic.IsWeakSupersolutionWith p.val (PParabolic.euclideanBall R.val ×ˢ Ioo s S) B G := by
  have _hn : 1 ≤ n := hn
  dsimp only
  obtain ⟨K,A,hK,hA,hKA,hscalar,hbuild⟩ := exists_classical_plateau_boundary_layer n p.val p.property
  obtain ⟨z0,hz0,hz1,hneg⟩ := plateau_bracket_negative_interval n p.property
  refine ⟨⟨K,hK⟩,A,z0,hA,hz0,hz1,hKA,?_,?_,?_,?_,?_⟩
  · intro z hz
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_plateauLayerProfile hz
  · intro z hz c hc
    exact ⟨(hscalar z c hz hc).1,(hneg z hz c hc).1,(hneg z hz c hc).2,
      by simpa only [max_comm,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope] using (hscalar z c hz hc).2⟩
  · have hg : (0 : ℝ) < (p.val.val-1)/(p.val.val-2) := div_pos (by linarith [p.property]) (by linarith [p.property])
    simp only [one_pow,sub_self,Real.zero_rpow hg.ne']
  · have hg : (0 : ℝ) < (p.val.val-1)/(p.val.val-2)-1 := by
      apply sub_pos.mpr
      apply (lt_div_iff₀ (sub_pos.mpr p.property)).mpr
      linarith only []
    simp only [one_pow,sub_self,Real.zero_rpow hg.ne',mul_zero]
  · intro b R s S hsS htime
    let ell := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val.val K b.val s
    let T := s+(R.val/2)^p.val.val/(K*b.val^(p.val.val-2))
    have hc : 0 < K*b.val^(p.val.val-2) := mul_pos hK (Real.rpow_pos_of_pos b.property _)
    have hST : S ≤ T := by
      have hh : S-s ≤ (R.val/2)^p.val.val/(K*b.val^(p.val.val-2)) :=
        (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using htime)
      dsimp only [T]
      linarith only [hh]
    have hlife := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_layer_lifetime (by linarith [p.property] : 0 < p.val.val) hK b.property R.property s
    have hwle (t : ℝ) (ht : t ∈ Ioo s S) : ell t ≤ R.val/2 :=
      (hlife.2 t ht.1).mpr (ht.2.le.trans hST)
    have hwpos (t : ℝ) (ht : s < t) : 0 < ell t := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos hK b.property ht
    obtain ⟨_,_,B,hagree,hweak,hlateral,hinitial,hzero,hann,hfront,hB⟩ := hbuild b.val R.val s b.property R.property
    subst B
    let B := fun y : PParabolic.Space n × ℝ => b.val*(max (1-((R.val-PParabolic.spatialLength y.1)/ell y.2)^2) 0)^((p.val.val-1)/(p.val.val-2))
    let w := fun y : ℝ × ℝ => b.val*(max (1-((R.val-y.1)/ell y.2)^2) 0)^((p.val.val-1)/(p.val.val-2))
    let G := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B
    let bracket := fun z c : ℝ => -deriv (fun u => (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val.val u)^(p.val.val-1)) z +
      ((n : ℝ)-1)*c*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val.val z)^(p.val.val-1)
    let τ := fun y : PParabolic.Space n × ℝ => if R.val-ell y.2 < PParabolic.spatialLength y.1 then
      b.val*deriv ell y.2/ell y.2*((R.val-PParabolic.spatialLength y.1)/ell y.2)*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val.val ((R.val-PParabolic.spatialLength y.1)/ell y.2) else 0
    let L := fun y : PParabolic.Space n × ℝ => if R.val-ell y.2 < PParabolic.spatialLength y.1 then
      b.val^(p.val.val-1)/(ell y.2)^p.val.val*bracket ((R.val-PParabolic.spatialLength y.1)/ell y.2) (ell y.2/PParabolic.spatialLength y.1) else 0
    have hregular (y : PParabolic.Space n × ℝ) (hy : y ∈ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R.val} ×ˢ Ioo s S) : ContDiffAt ℝ 1 B y :=
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_plateau_layer_formula p.property hK b.property hy.2.1
        (by linarith only [hwle y.2 hy.2,R.property]) y.1
    have hfluxreg (y : PParabolic.Space n × ℝ) (hy : y ∈ PParabolic.euclideanBall R.val ×ˢ Ioo s S) :
        ContDiffAt ℝ 1 (fun z => PParabolic.Equation.pFlux p.val (G z)) y :=
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_plateau_flux p.val p.property b.property ell hy.1
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_plateauLayerWidth hK b.property hy.2.1)
        (hwpos y.2 hy.2.1) (by linarith only [hwle y.2 hy.2,R.property])
    have hnull := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_front_volume_zero (n := n) (by linarith [p.property] : 0 < p.val.val) hK b.property R.val s
    have hae : (fun y => (τ y,L y)) =ᵐ[volume.restrict (PParabolic.euclideanBall R.val ×ˢ Ioo s S)]
        (fun y => (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative B y,∑ i : Fin n,
          fderiv ℝ (fun x : PParabolic.Space n => PParabolic.Equation.pFlux p.val (G (x,y.2)) i) y.1 (PParabolic.FunctionSpaces.Internal.basisVec i))) := by
      filter_upwards [ae_restrict_of_ae ((measure_eq_zero_iff_ae_notMem).mp hnull),
        ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall R.val).prod isOpen_Ioo).measurableSet] with y hyfront hy
      by_cases ha : R.val-ell y.2 < PParabolic.spatialLength y.1
      · have hh := hann y hy.2.1 (hwle y.2 hy.2) ⟨ha,hy.1⟩
        dsimp only [τ,L]
        rw [if_pos ha,if_pos ha]
        apply Prod.ext
        · exact hh.1.symm
        · simpa only [bracket,mul_div_assoc] using hh.2.symm
      · have hcore : PParabolic.spatialLength y.1+ell y.2 < R.val := by
          have hne : PParabolic.spatialLength y.1 ≠ R.val-ell y.2 := fun he => hyfront ⟨hy.2.1,he⟩
          have hh := lt_of_le_of_ne (le_of_not_gt ha) hne
          linarith only [hh]
        have hezero : B =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
          PParabolic.Regularity.Internal.LocalEnergy.Degenerate.extended_plateau_eventually_zero p.property ell
            (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_plateauLayerWidth hK b.property hy.2.1).continuousAt (hwpos y.2 hy.2.1) hcore
        have hdf : fderiv ℝ B y = 0 := ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq hezero).fderiv
        have hfzero := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.eventually_zero_spatial_pFlux p.val hezero
        have hsec : (fun x : PParabolic.Space n => PParabolic.Equation.pFlux p.val (G (x,y.2))) =ᶠ[𝓝 y.1] (fun _ => (0 : PParabolic.HilbertVec n)) :=
          (show ContinuousAt (fun x : PParabolic.Space n => (x,y.2)) y.1 from continuousAt_id.prodMk continuousAt_const).eventually hfzero
        have hdiv (i : Fin n) : fderiv ℝ (fun x : PParabolic.Space n => PParabolic.Equation.pFlux p.val (G (x,y.2)) i) y.1 (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
          have hcoord := hsec.mono (fun _ he => congrArg (fun v : PParabolic.HilbertVec n => v i) he)
          rw [((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y.1).congr_of_eventuallyEq hcoord).fderiv,zero_apply]
        dsimp only [τ,L]
        rw [if_neg ha,if_neg ha]
        apply Prod.ext
        · change 0 = fderiv ℝ B y (0,1)
          rw [hdf,zero_apply]
        · simp only [hdiv,Finset.sum_const_zero]
    refine ⟨B,G,w,τ,L,?_,?_,?_,?_,?_,?_,?_,?_,?_,hinitial,?_,?_,?_⟩
    · intro y hy
      have hw := hwpos y.2 hy.1
      dsimp only [B,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.movingBoundaryLayer]
      split_ifs with hf ha
      · rw [hf]
        norm_num
      · change R.val-ell y.2 < PParabolic.spatialLength y.1 at ha
        exact congrArg (fun v : ℝ => b.val*v)
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_active hw (sub_nonneg.mpr hy.2.1) (by linarith only [ha]))
      · change ¬R.val-ell y.2 < PParabolic.spatialLength y.1 at ha
        change b.val*(max (1-((R.val-PParabolic.spatialLength y.1)/ell y.2)^2) 0)^((p.val.val-1)/(p.val.val-2)) = 0
        rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_zero (div_pos (by linarith [p.property]) (by linarith [p.property])) hw
          (by linarith only [ha]),mul_zero]
    · intro r t _hr hrR ht
      have hw := hwpos t ht.1
      change b.val*(max (1-((R.val-r)/ell t)^2) 0)^((p.val.val-1)/(p.val.val-2)) =
        if r = R.val then b.val else if R.val-ell t < r then b.val*(1-((R.val-r)/ell t)^2)^((p.val.val-1)/(p.val.val-2)) else 0
      split_ifs with hf ha
      · rw [hf]
        norm_num
      · exact congrArg (fun v : ℝ => b.val*v)
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_active hw (sub_nonneg.mpr hrR) (by linarith only [ha]))
      · rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_zero (div_pos (by linarith [p.property]) (by linarith [p.property])) hw
          (by linarith only [ha]),mul_zero]
    · intro x t _hx _ht
      rfl
    · intro t ht
      exact ⟨hwpos t ht.1,hwle t ht,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_clock (by linarith [p.property]) hK b.property ht.1⟩
    · intro r t ht hr hrR
      change R.val-ell t < r at hr
      have hw := hwpos t ht.1
      have hz : (R.val-r)/ell t ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos (sub_pos.mpr hrR) hw,(div_lt_one hw).mpr (by linarith only [hr])⟩
      have hrpos : 0 < r := by linarith only [hwle t ht,hr,R.property]
      have ha : ell t/r ∈ Icc (0 : ℝ) 1 :=
        ⟨(div_pos hw hrpos).le,(div_le_one hrpos).mpr (by linarith only [hwle t ht,hr])⟩
      have hrad := extended_plateau_radial_derivatives p.property b.property hw hr hrR
      have htime' := ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_extended_plateau_profile (z := (R.val-r)/ell t) p.property).comp t
        ((hasDerivAt_const t (R.val-r)).div
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_plateauLayerWidth hK b.property ht.1).differentiableAt.hasDerivAt hw.ne')).const_mul b.val
      have hbase : 0 ≤ 1-((R.val-r)/ell t)^2 := by nlinarith only [hz.1,hz.2]
      have htder : HasDerivAt (fun u => w (r,u))
          (b.val*deriv ell t/ell t*((R.val-r)/ell t)*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val.val ((R.val-r)/ell t)) t := by
        change HasDerivAt (fun u => w (r,u))
          (b.val * (-(2*((p.val.val-1)/(p.val.val-2))*((R.val-r)/ell t)*
            (max (1-((R.val-r)/ell t)^2) 0)^((p.val.val-1)/(p.val.val-2)-1)) *
            ((0*ell t-(R.val-r)*deriv ell t)/(ell t)^2))) t at htime'
        convert htime' using 1
        dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope]
        rw [max_eq_left hbase]
        field_simp [hw.ne']
        ring
      have hflux : |deriv (fun u => w (u,t)) r|^(p.val.val-2)*deriv (fun u => w (u,t)) r =
          b.val^(p.val.val-1)/(ell t)^(p.val.val-1)*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val.val ((R.val-r)/ell t))^(p.val.val-1) := by
        rw [hrad.1]
        have hpz := mul_pos (div_pos b.property hw) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope_pos p.property hz)
        rw [abs_of_pos hpz]
        calc
          _ = (b.val/ell t*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val.val ((R.val-r)/ell t))^(p.val.val-1) := by
            rw [show p.val.val-1 = (p.val.val-2)+1 by ring,Real.rpow_add hpz,Real.rpow_one]
          _ = _ := by rw [Real.mul_rpow (div_pos b.property hw).le (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope_pos p.property hz).le,
            Real.div_rpow b.property.le hw.le]
      have hpow : (ell t)^p.val.val = (ell t)^(p.val.val-1)*ell t := by
        calc
          _ = (ell t)^((p.val.val-1)+1) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add hw,Real.rpow_one]
      have hspace : deriv (fun ρ => |deriv (fun u => w (u,t)) ρ|^(p.val.val-2)*deriv (fun u => w (u,t)) ρ) r +
          ((n : ℝ)-1)/r*(|deriv (fun u => w (u,t)) r|^(p.val.val-2)*deriv (fun u => w (u,t)) r) =
          b.val^(p.val.val-1)/(ell t)^p.val.val*bracket ((R.val-r)/ell t) (ell t/r) := by
        rw [hrad.2,hflux]
        dsimp only [bracket]
        rw [hpow]
        field_simp
      refine ⟨by linarith only [hwle t ht,hr],ha.2,htder,hspace,?_⟩
      change 0 ≤ b.val*deriv ell t/ell t*((R.val-r)/ell t)*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val.val ((R.val-r)/ell t) -
        b.val^(p.val.val-1)/(ell t)^p.val.val*bracket ((R.val-r)/ell t) (ell t/r)
      change 0 ≤ b.val*deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val.val K b.val s) t/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val.val K b.val s t*((R.val-r)/ell t)*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val.val ((R.val-r)/ell t) - _
      rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_time_coefficient (by linarith [p.property]) hK b.property ht.1]
      have hbound := (le_max_left _ 0).trans (hscalar _ _ hz ha).2
      have hKA' : A ≤ K/p.val.val := (le_div_iff₀ (by linarith [p.property])).mpr (by nlinarith only [hKA])
      have hzg := mul_pos hz.1 (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope_pos p.property hz)
      have hm := mul_le_mul_of_nonneg_right hKA' hzg.le
      have hbnd : bracket ((R.val-r)/ell t) (ell t/r) ≤ K/p.val.val*((R.val-r)/ell t)*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val.val ((R.val-r)/ell t) := by
        exact hbound.trans (by simpa only [mul_assoc] using hm)
      exact sub_nonneg.mpr (by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hbnd (div_pos (Real.rpow_pos_of_pos b.property _) (Real.rpow_pos_of_pos hw _)).le)
    · exact fun y hy => (hregular y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hfluxreg y hy).continuousAt.continuousWithinAt
    · intro x t ht hx
      exact hfront t ⟨ht.1,ht.2.le.trans hST⟩ x hx
    · intro x t ht hx
      exact hlateral t ⟨ht.1,ht.2.le.trans hST⟩ x hx
    · intro x t _ht _hx
      exact ⟨rfl,rfl⟩
    · intro phi
      exact local_classical_distributional_identities p.val (PParabolic.euclideanBall R.val ×ˢ Ioo s S) B
        (fun y hy => hregular y ⟨by exact (show PParabolic.spatialLength y.1 < R.val from hy.1).le,hy.2⟩) hfluxreg τ L
        (hae.mono (fun _ h => congrArg Prod.fst h)) (hae.mono (fun _ h => congrArg Prod.snd h)) phi
    · refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Degenerate.local_contDiff_hasEnergyOnOpen p.val _ ((PParabolic.Analysis.isOpen_euclideanBall R.val).prod isOpen_Ioo) B
        (fun y hy => hregular y ⟨by exact (show PParabolic.spatialLength y.1 < R.val from hy.1).le,hy.2⟩),?_⟩
      intro phi hphi
      let psi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R.val ×ˢ Ioo s T) :=
        ⟨phi.val,phi.property.1,phi.property.2.1,fun y hy =>
          ⟨(phi.property.2.2 hy).1, (phi.property.2.2 hy).2.1,
            lt_of_lt_of_le (phi.property.2.2 hy).2.2 hST⟩⟩
      have hh := hweak.2 psi hphi
      change 0 ≤ ∫ y in PParabolic.euclideanBall R.val ×ˢ Ioo s S, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val B G phi.val y
      change 0 ≤ ∫ y in PParabolic.euclideanBall R.val ×ˢ Ioo s T, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val B G phi.val y at hh
      have hzero (y : PParabolic.Space n × ℝ) (hy : y ∉ PParabolic.euclideanBall R.val ×ˢ Ioo s S) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val B G phi.val y = 0 := by
        have hd := fderiv_of_notMem_tsupport ℝ (f := phi.val) (fun h => hy (phi.property.2.2 h))
        have ht0 : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y = 0 := by
          change fderiv ℝ phi.val y (0,1) = 0
          rw [hd,zero_apply]
        have hg0 : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val y = 0 := by
          apply PiLp.ext
          intro i
          change fderiv ℝ phi.val y (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
          rw [hd,zero_apply]
        simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,ht0,hg0,mul_zero,inner_zero_right,zero_add]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun (y : PParabolic.Space n × ℝ) (hy : y ∉ PParabolic.euclideanBall R.val ×ˢ Ioo s T) => hzero y (fun (h : y ∈ PParabolic.euclideanBall R.val ×ˢ Ioo s S) => hy ⟨h.1,h.2.1,lt_of_lt_of_le h.2.2 hST⟩))] at hh
      exact hh
end Wiener.LocalEnergy.Degenerate
