/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Mass.AnnularHeight
public import PParabolic.Regularity.Singular.Mass.OriginalEnergy
public import PParabolic.Regularity.Singular.Mass.JointFlux
public import PParabolic.Regularity.Singular.Mass.SpatialBound
public import PParabolic.Regularity.Singular.Mass.LossAlgebra
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Source mass persistence from original energy data, with every closed endpoint. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Singular
open Evolution Caccioppoli

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_mass_persistence_constants
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ R : ℝ, 0 < R → ∃ χ : PParabolic.Space n → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ PParabolic.euclideanBall (4*R) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ PParabolic.euclideanBall (7*R/2), χ x = 1) ∧
      (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖ ≤ C/R) ∧
      ∀ (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (T : ℝ) (hT : 0 < T) (a : ℝ)
        (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (6*R))) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (6*R)) 0 T),
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), 0 ≤ u0 x ∧ u0 x ≤ a) →
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), x ∉ PParabolic.euclideanBall R → u0 x = 0) →
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
          (PParabolic.Analysis.isBounded_euclideanBall (6*R)) hp hT u0 (fun _ _ _ => 0) u →
        0 < (∫ x in PParabolic.euclideanBall R, u0 x) →
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val →
          t.val ≤ c*(R^(p.val-(n:ℝ)*(2-p.val))*(∫ x in PParabolic.euclideanBall R, u0 x)^(2-p.val)) →
          (∫ x in PParabolic.euclideanBall R, u0 x)/2 ≤
            ∫ x, u t x*χ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)) := by
  obtain ⟨K,hK,hcut⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_mass_cutoffs n
  obtain ⟨Cp,hCp,henergy⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_mass_original_annular_caccioppoli_constant p
  obtain ⟨A,hA,hheight⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_mass_annular_height_constant n hn p hpLow hpHigh
  let H := A*((2:ℝ)^p.val)^(1/(2-p.val))
  let V : ℝ := (12:ℝ)^n
  let E := Cp*H^p.val*K^p.val*V
  let L := K*E^((p.val-1)/p.val)*V^(1/p.val)
  have hH : 0 < H := by dsimp [H]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  let c := (1/(2*L))^(2-p.val)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,K,hc,hK,?_⟩
  intro R hR
  obtain ⟨χ,η,hχ,hcχ,hsχ,hχ01,hχ1,hgradχ,hlocχ,hη,hcη,hsη,hη01,hη1,hgradη⟩ := hcut R hR
  refine ⟨χ,hχ,hcχ,hsχ,hχ01,fun x hx => hχ1 x hx.le,hgradχ,?_⟩
  intro hp T hT a u0 u hb hs hu hm t ht hsmall
  let D := PParabolic.euclideanBall (n := n) (6*R)
  let μ := PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D (PParabolic.FunctionSpaces.Evolution.initialTime hT) t
  let S := H*t.val^(1/(2-p.val))*R^(-p.val*(1/(2-p.val)))
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (6*R)).measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t) := by
    unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
    infer_instance
  let : IsFiniteMeasure μ := by dsimp [μ,PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure]; infer_instance
  obtain ⟨z,U,G,⟨d,hw⟩,hrep,hrange,hiG,hiS,he⟩ :=
    henergy n hn R hR hp T hT a u0 u hb hs hu η hη hcη hsη hη01
  have hjoint := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_joint_annular_height p hpHigh hR hA.le hT hrep.1
    (hrep.2.2.mono (fun _ h => h.1)) (hheight R hR hp T hT a u0 u hb hs hu) t
  have hlocal : ∀ᵐ y ∂μ,
      y.1 ∈ {x | 3*R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 9*R/2} → |U y| ≤ S := by
    filter_upwards [hjoint,hrange.filter_mono (ae_mono (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.cylinderSliceMeasure_le _ _))]
      with y hy hyr
    intro hya
    rw [abs_of_nonneg hyr.1]
    exact (hy hya).trans_eq (PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_annular_height_factor p hR t.property.1)
  have hwork := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_spatial_work_le p Prod.fst U hsη hS (div_nonneg hK.le hR.le)
    hlocal hgradη (hiS.mono_measure (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.cylinderSliceMeasure_le _ _))
  have hvol : μ.real univ ≤ V*R^(n:ℝ)*t.val := by
    simpa only [μ,D,V,PParabolic.FunctionSpaces.Evolution.initialTime,sub_zero] using
      PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_cylinder_slice_volume_le hR (PParabolic.FunctionSpaces.Evolution.initialTime hT) t t.property.1
  have hwork' : (∫ y, |U y|^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient η y.1‖^p.val ∂μ) ≤
      S^p.val*(K/R)^p.val*(V*R^(n:ℝ)*t.val) :=
    hwork.trans (mul_le_mul_of_nonneg_left hvol (by positivity))
  have henergy' : (∫ y, ‖G y‖^p.val*η y.1^p.val ∂μ) ≤
      E*t.val^(p.val*(1/(2-p.val))+1)*
        R^(-p.val*p.val*(1/(2-p.val))-p.val+(n:ℝ)) := by
    calc
      _ ≤ Cp*(S^p.val*(K/R)^p.val*(V*R^(n:ℝ)*t.val)) :=
        (he t).trans (mul_le_mul_of_nonneg_left hwork' hCp.le)
      _ = _ := by
        rw [show Cp*(S^p.val*(K/R)^p.val*(V*R^(n:ℝ)*t.val)) =
          Cp*S^p.val*(K/R)^p.val*(V*R^(n:ℝ)*t.val) by ring]
        exact PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_annular_energy_factor n p hR ht hH.le hK.le
  have hsχD : tsupport χ ⊆ D := by
    intro x hx
    have hh : PParabolic.spatialLength x < 4*R := hsχ hx
    change PParabolic.spatialLength x < 6*R
    linarith only [hh,hR]
  obtain ⟨_hiflux,hbalance⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_joint_cutoff_balance hp hT hw hrep (Lp.memLp G)
    χ hχ hcχ hsχD
  have hflux := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_joint_flux_holder (PParabolic.Analysis.isBounded_euclideanBall (6*R))
    (PParabolic.FunctionSpaces.Evolution.initialTime hT) t (Lp.memLp G) hχ hη.continuous hη01
    (fun x hx => hη1 x (hlocχ x hx).1.le (hlocχ x hx).2.le)
    (div_nonneg hK.le hR.le) hgradχ
  have hflux' : |∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1) ∂μ| ≤
      L*t.val^(1/(2-p.val))*R^((n:ℝ)-p.val/(2-p.val)) := by
    calc
      _ ≤ K/R*(E*t.val^(p.val*(1/(2-p.val))+1)*
          R^(-p.val*p.val*(1/(2-p.val))-p.val+(n:ℝ)))^((p.val-1)/p.val)*
          (V*R^(n:ℝ)*t.val)^(1/p.val) := by
        apply hflux.trans
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (integral_nonneg fun y => mul_nonneg
              (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (hη01 y.1).1 _)) henergy'
              (div_nonneg (sub_pos.mpr p.one_lt).le p.pos.le)) (by positivity)
        · exact Real.rpow_le_rpow (measureReal_nonneg) hvol (one_div_nonneg.mpr p.pos.le)
        · positivity
        · positivity
      _ = _ := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_annular_flux_factor n p hpHigh hR ht hE.le hV.le
  have hloss : (∫ x in PParabolic.euclideanBall R, u0 x) -
      (∫ x, u t x*χ x ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
      L*t.val^(1/(2-p.val))*R^((n:ℝ)-p.val/(2-p.val)) := by
    have heq := hbalance (PParabolic.FunctionSpaces.Evolution.initialTime hT) t t.property.1
    rw [hu.1,PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_initial_cutoff_integral hR u0 hs hχ1] at heq
    rw [heq]
    exact (le_abs_self _).trans hflux'
  have hhalf := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_loss_scale_le_half n p hpHigh hL hR hm t.property.1
    (by simpa only [c,mul_assoc] using hsmall)
  linarith only [hloss,hhalf]

end Wiener.LocalEnergy.Singular
