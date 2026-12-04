/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Lower
public import PParabolic.Equation.Weak.Basic.Definitions
import PParabolic.Regularity.Singular.Lower.Comparison
import PParabolic.Regularity.Singular.Normalized.Constants
import PParabolic.Regularity.Singular.Normalized.Endpoint
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower


/-! Mass-to-positivity estimate for the canonical lower limit in the normalized
setting. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Singular.Lower
open Evolution

theorem _root_.PParabolic.positivity_of_mass_singular :
  ∀ (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (_hpHigh : p.val < 2),
    ∃ m0 c1 : ℝ, 0 < m0 ∧ 0 < c1 ∧
    ∀ (T M : ℝ) (hT6 : 6 < T)
      (z0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) 64))
      (z : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) 0 T)
      (Z : PParabolic.Space n × ℝ → ℝ),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) 64), 0 ≤ z0 x ∧ z0 x ≤ M) →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) 64),
        x ∉ PParabolic.euclideanBall 2 → z0 x = 0) →
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
        (PParabolic.Analysis.isBounded_euclideanBall 64) (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
        (lt_trans (by norm_num : (0 : ℝ) < 6) hT6) z0 (fun _ _ _ => 0) z →
      AEStronglyMeasurable Z (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) 0 T) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior z t : PParabolic.Space n → ℝ)) →
      m0 ≤ (∫ x in PParabolic.euclideanBall 2, z0 x) →
      ∀ y : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) 64) 0 T,
        y.val.1 ∈ PParabolic.euclideanBall 2 → y.val.2 ∈ Icc (5/4 : ℝ) 5 →
        ((2 * c1 : ℝ) : EReal) ≤
          PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) 0 T) Z y := by
  intro n hn p hpLow hpHigh
  obtain ⟨cStar,c,hcStar,hc,hlower⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_energy_lower_constants n hn p hpLow hpHigh
  let m0 := (6/(cStar*(2:ℝ)^(p.val-(n:ℝ)*(2-p.val))))^(1/(2-p.val))
  let c1 := (c*(((5/4:ℝ)/(2:ℝ)^p.val)^(1/(2-p.val))))/2
  have hm0 : 0 < m0 := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.normalized_mass_threshold_pos n p.val cStar hcStar
  have hc1 : 0 < c1 := div_pos (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.normalized_lower_height_pos p.val c hc) (by norm_num)
  refine ⟨m0,c1,hm0,hc1,?_⟩
  intro T M hT6 z0 z Z hi hs hz hZ hshare hmass y hx ht
  have hT : 0 < T := lt_trans (by norm_num : (0:ℝ)<6) hT6
  let hp := PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow
  obtain ⟨v0,v,hv0,hv,hvb,hvz⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_inner_ball_evolution_below n hn p hp
    12 64 T M (by norm_num) (by norm_num) hT z0 z hi hz
  have h12_64 : PParabolic.euclideanBall (n := n) 12 ⊆ PParabolic.euclideanBall 64 :=
    fun _ h => h.trans (by norm_num : (12:ℝ)<64)
  have h2_12 : PParabolic.euclideanBall (n := n) 2 ⊆ PParabolic.euclideanBall 12 :=
    fun _ h => h.trans (by norm_num : (2:ℝ)<12)
  have hv0bounds := hvb (PParabolic.FunctionSpaces.Evolution.initialTime hT)
  rw [hv.1] at hv0bounds
  have hv0support : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 12),
      x ∉ PParabolic.euclideanBall 2 → v0 x = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset h12_64 hs,hv0] with x hx hvx hnot
    exact hvx.trans (hx hnot)
  have hmassEq : (∫ x in PParabolic.euclideanBall 2, v0 x) = ∫ x in PParabolic.euclideanBall 2, z0 x :=
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset h2_12 hv0)
  have hmassV : m0 ≤ ∫ x in PParabolic.euclideanBall 2, v0 x := by rw [hmassEq]; exact hmass
  have hmV : 0 < ∫ x in PParabolic.euclideanBall 2, v0 x := hm0.trans_le hmassV
  have hscale := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.normalized_critical_time_ge_six n p.val cStar
    (∫ x in PParabolic.euclideanBall 2, v0 x) hpHigh hcStar hmassV
  have hlower2 := hlower (2:ℝ) T M (by norm_num) hT
  rw [show (6:ℝ)*2 = 12 by norm_num] at hlower2
  have hpath : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val → t.val ≤ 6 →
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2),
        c*(t.val/(2:ℝ)^p.val)^(1/(2-p.val)) ≤ z t x := by
    intro t htt ht6
    have hEss := hlower2 v0 v hv0bounds hv0support hv hmV t htt (ht6.trans hscale)
    have hval : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2),
        essInf (fun x => (v t x : EReal)) (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2)) ≤ (v t x : EReal) :=
      ae_essInf_le
    have hvz2 := ae_restrict_of_ae_restrict_of_subset h2_12 (hvz t)
    filter_upwards [hval,hvz2] with x hlow horder
    exact (EReal.coe_le_coe_iff.mp (hEss.trans hlow)).trans horder
  have hcanonical := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.normalized_canonical_bound_of_path_slices n p.val c T hpHigh hc.le hT6
    z Z hZ hshare hpath y hx ht
  have htwo : 2*c1 = c*(((5/4:ℝ)/(2:ℝ)^p.val)^(1/(2-p.val))) := by
    dsimp only [c1]
    ring
  rw [htwo]
  exact hcanonical

end Wiener.LocalEnergy.Singular.Lower
