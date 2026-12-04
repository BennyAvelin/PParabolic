/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Singular.EnergySummary
public import PParabolic.Regularity.Moser.Cutoff.Cylinders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Singular
end Wiener.LocalEnergy.Moser.Singular


/-! Physical singular cylinders, with finite RHS proved from original data. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.LocalEnergy.Moser.Singular
open Wiener.LocalEnergy.Power

/-- The original source produces the actual transformed W10 slices and their
uniform energy bounds on every interior terminal window. The RHS is the full
outer source moment, and its finiteness is a conclusion. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.exists_physical_energy_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : p.val ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : PParabolic.Space n × ℝ → ℝ)
      (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (M : ℝ),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall 1) 0 1 w g →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1, 1 ≤ w y ∧ w y ≤ M) →
      ∀ rho sigma c m : ℝ, 1/2 ≤ rho → rho < sigma → sigma ≤ 3/4 →
      1-rho < c → c < 1 → 2 ≤ m →
      let U : Set (PParabolic.Space n) := PParabolic.euclideanBall (PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius rho sigma)
      let a := PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorBottom (1-sigma) (1-rho)
      let phi : PParabolic.Space n × ℝ → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCutoff rho sigma
      let B := ENNReal.ofReal (C*m^(p.val+2)/(sigma-rho)^p.val) *
        ∫⁻ y, ENNReal.ofReal (w y^m) ∂PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure sigma
      (∀ᵐ t ∂volume.restrict (Ioo a c), ∃ u : PParabolic.FunctionSpaces.W10pFunction U p.q,
        (fun x => PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedPower p.val m w phi (x,t)) =ᵐ[volume.restrict U] u.toW1pFunction.toFun ∧
        (fun x => PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedGradient p.val m w g phi (x,t)) =ᵐ[volume.restrict U]
          (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x))) ∧
      (essSup (fun t => ∫⁻ x in U, ENNReal.ofReal
        (|PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedPower p.val m w phi (x,t)|^(m/PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m)))
        (volume.restrict (Ioo a c)) ≤ B) ∧
      ((∫⁻ y, ENNReal.ofReal (‖PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedGradient p.val m w g phi y‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ≤ B) ∧ B ≠ ⊤ := by
  obtain ⟨C, hC, henergy⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.exists_energy_summary_constant n hn p hp
  obtain ⟨K, hK, hcutoff⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_singularCutoff_bound p
  refine ⟨C*K, mul_pos hC hK, ?_⟩
  intro w g M H hr rho sigma c m hrho hrs hsigma hbc hc hm
  let U : Set (PParabolic.Space n) := PParabolic.euclideanBall (PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius rho sigma)
  let a := PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorBottom (1-sigma) (1-rho)
  let phi : PParabolic.Space n × ℝ → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCutoff rho sigma
  let nu := PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (n := n) sigma
  let omega := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c
  let I := ∫⁻ y, ENNReal.ofReal (w y^m) ∂nu
  let B := ENNReal.ofReal ((C*K)*m^(p.val+2)/(sigma-rho)^p.val)*I
  have hrho0 : 0 ≤ rho := (by norm_num : (0:ℝ) ≤ 1/2).trans hrho
  have hsigma1 : sigma ≤ 1 := hsigma.trans (by norm_num)
  have hab : 1-sigma < 1-rho := by linarith only [hrs]
  have hUa : IsOpen U := PParabolic.Analysis.isOpen_euclideanBall _
  have hUc : IsCompact (closure U) := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.isCompact_closure_euclideanBall n _
  have hUDs : closure U ⊆ PParabolic.euclideanBall sigma := PParabolic.Regularity.Internal.LocalEnergy.Moser.closure_cutoffInteriorBall_subset hrs
  have hDs : PParabolic.euclideanBall (n := n) sigma ⊆ PParabolic.euclideanBall 1 :=
    fun _ hx => lt_of_lt_of_le hx hsigma1
  have hUD : closure U ⊆ PParabolic.euclideanBall 1 := hUDs.trans hDs
  have ha0 : 0 < a := by
    have h := PParabolic.Regularity.Internal.LocalEnergy.Moser.lt_cutoffInteriorBottom hab
    change 1-sigma < a at h
    linarith only [h, hsigma]
  have hac : a < c := (PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorBottom_lt hab).trans hbc
  have hphi : ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_singularCutoff n rho sigma).contDiffOn
  have hphi01 : ∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ phi y ∧ phi y ≤ 1 :=
    fun y _ => PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCutoff_bounds rho sigma y
  have hsphi : ∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U :=
    fun t _ => PParabolic.Regularity.Internal.LocalEnergy.Moser.tsupport_spaceTimeCutoff_slice_interior hrho0 hrs (1-sigma) (1-rho) t
  obtain ⟨d, had, hd⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff_bottom (n := n) (r := rho) (R := sigma) hab c
  have hbottom : ∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), phi (x,t) = 0 :=
    ⟨d, had, fun x _ t ht => hd x t ht⟩
  have hmus : omega ≤ nu := by
    apply PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUDs)
    intro t ht
    exact ⟨(PParabolic.Regularity.Internal.LocalEnergy.Moser.lt_cutoffInteriorBottom hab).trans ht.1, ht.2.trans hc⟩
  have hnu : nu ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1 := by
    apply PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hDs
    intro t ht
    exact ⟨(sub_nonneg.mpr hsigma1).trans_lt ht.1, ht.2⟩
  have hmusource : omega ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1 := hmus.trans hnu
  have hRangeU : ∀ᵐ y ∂omega, 1 ≤ w y ∧ w y ≤ M := ae_mono hmusource hr
  have hRangeNu : ∀ᵐ y ∂nu, 1 ≤ w y ∧ w y ≤ M := ae_mono hnu hr
  let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) sigma)) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall sigma).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo (1-sigma) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure nu := by dsimp only [nu, PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]; infer_instance
  have hwm := PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le
    (H.value_aestronglyMeasurable.mono_measure hnu) (hRangeNu.mono (fun _ hy => hy.1)) m
  have hwi : Integrable (fun y => w y^m) nu :=
    memLp_one_iff_integrable.mp (MemLp.of_bound hwm (max 1 (M^m))
      (hRangeNu.mono (fun _ hy => PParabolic.Regularity.Internal.LocalEnergy.Power.rpow_bound_of_one_le hy.1 hy.2)))
  have hwp0 : ∀ᵐ y ∂nu, 0 ≤ w y^m := hRangeNu.mono (fun _ hy =>
    Real.rpow_nonneg (zero_le_one.trans hy.1) _)
  have hIfin : I ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hwm hwp0).mpr hwi
  have hBfin : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIfin
  have hgappos : 0 < (sigma-rho)^p.val := Real.rpow_pos_of_pos (sub_pos.mpr hrs) _
  have hkgap0 : 0 ≤ K/(sigma-rho)^p.val := (div_pos hK hgappos).le
  have hR : (∫⁻ y, ENNReal.ofReal (w y^m *
      (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|)) ∂omega) ≤
      ENNReal.ofReal (K/(sigma-rho)^p.val)*I := by
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (K/(sigma-rho)^p.val)*ENNReal.ofReal (w y^m) ∂omega := by
        apply lintegral_mono_ae
        filter_upwards [hRangeU] with y hy
        rw [← ENNReal.ofReal_mul hkgap0]
        apply ENNReal.ofReal_le_ofReal
        have hcder := hcutoff n rho sigma hrho0 hrs hsigma1 y
        change 1+‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y| ≤ _ at hcder
        have hder : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y| ≤
            K/(sigma-rho)^p.val := by linarith only [hcder]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hder
          (Real.rpow_nonneg (zero_le_one.trans hy.1) m)
      _ = ENNReal.ofReal (K/(sigma-rho)^p.val)*∫⁻ y, ENNReal.ofReal (w y^m) ∂omega :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul_right (lintegral_mono' hmus (le_refl _)) _
  obtain ⟨hEt, hG⟩ := henergy (PParabolic.euclideanBall 1) 0 1 w g (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.toSubsolution (h := H))
    U hUa hUc hUD a c ha0 hac hc M hr m hm phi hphi hphi01 hsphi hbottom
  have hCoeff : ENNReal.ofReal (C*m^(p.val+2)) *
      (ENNReal.ofReal (K/(sigma-rho)^p.val)*I) = B := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ C*m^(p.val+2))]
    congr 2
    ring
  have hRbound := (mul_le_mul_right hR (ENNReal.ofReal (C*m^(p.val+2)))).trans_eq hCoeff
  refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localized_power_slices hn p hUa hUc hm
    (H.localEnergy U hUa hUc hUD a c ha0 hac hc) hRangeU hphi hsphi,
    hEt.trans hRbound, hG.trans hRbound, hBfin⟩

end Wiener.LocalEnergy.Moser.Singular
