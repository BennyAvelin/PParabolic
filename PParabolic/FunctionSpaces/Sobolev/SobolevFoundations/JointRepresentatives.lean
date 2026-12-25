/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletBanach
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletHigher
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
namespace Wiener
end Wiener
namespace Wiener.SobolevFoundations
end Wiener.SobolevFoundations

public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.SobolevFoundations
open Wiener.Evolution

/-- The z-only source lemma, with actual scalar Lp, gradient energy and H sections. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.SobolevFoundations.exists_joint_dirichlet_representatives {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (_hlip : PParabolic.Analysis.HasLipschitzBoundary D) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (b T : ℝ) (_hbt : b < T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb)
    (_hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n),
      StronglyMeasurable U ∧ StronglyMeasurable G ∧
      MemLp U p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧ MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => U (x,t)) ∧
        ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => G (x,t)) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => U (x,t)) (fun x i => G (x,t) i) ∧
        ∃ hv : MemLp (fun x => U (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure D),
          hv.toLp (fun x => U (x,t)) = PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t)) ∧
      (∫ y, ‖G y‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
        (∫ t, ‖z t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∫⁻ y, ‖G y‖ₑ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) < ⊤ := by
  let S : PParabolic.FunctionSpaces.DirichletSpace hn p hD hb →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    { PParabolic.FunctionSpaces.DirichletSpace.scalarLpLinear with cont := PParabolic.FunctionSpaces.DirichletSpace.continuous_scalarLp }
  have hv : MemLp (fun t => (z t).scalarLp) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    _hz.continuousLinearMap_comp S
  have hg : MemLp (fun t => (z t).gradientLp) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    _hz.continuousLinearMap_comp PParabolic.FunctionSpaces.DirichletSpace.gradientContinuousLinearMap
  obtain ⟨eU, _, heU⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hb b T (E := ℝ) p
  obtain ⟨eG, _, heG⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hb b T (E := PParabolic.HilbertVec n) p
  let U : Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := eU.symm (hv.toLp (fun t => (z t).scalarLp))
  let G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := eG.symm (hg.toLp (fun t => (z t).gradientLp))
  have hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => U (x,t)) := by
    filter_upwards [heU (hv.toLp (fun t => (z t).scalarLp)), hv.coeFn_toLp] with t ht heq
    rw [heq] at ht
    exact ht
  have hG : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => G (x,t)) := by
    filter_upwards [heG (hg.toLp (fun t => (z t).gradientLp)), hg.coeFn_toLp] with t ht heq
    rw [heq] at ht
    exact ht
  refine ⟨U, G, Lp.stronglyMeasurable U, Lp.stronglyMeasurable G,
    Lp.memLp U, Lp.memLp G, ?_, ?_, ?_⟩
  · filter_upwards [hU, hG] with t htU htG
    have hw : PParabolic.FunctionSpaces.HasWeakGradientOn D ((z t).scalarLp : PParabolic.Space n → ℝ)
        (fun x i => (z t).gradientLp x i) :=
      PParabolic.FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p hD (z t).toClass.property
    have hwU : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => U (x,t)) (fun x i => G (x,t) i) :=
      (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) htU (fun i => htG.fun_comp (fun v : PParabolic.HilbertVec n => v i)))
    have hH : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => U (x,t)) := (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (z t)).trans htU
    have hvH : MemLp (fun x => U (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
      (Lp.memLp (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t))).ae_eq hH
    refine ⟨htU, htG, hwU, hvH, ?_⟩
    exact Lp.ext (hvH.coeFn_toLp.trans hH.symm)
  · calc
      (∫ y, ‖G y‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) = ‖G‖ ^ p.val :=
        (PParabolic.Analysis.Internal.lp_norm_rpow_integral p G).symm
      _ = ‖hg.toLp (fun t => (z t).gradientLp)‖ ^ p.val := by
        rw [show ‖G‖ = ‖hg.toLp (fun t => (z t).gradientLp)‖ from eG.symm.norm_map _]
      _ = ∫ t, ‖hg.toLp (fun t => (z t).gradientLp) t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
        PParabolic.Analysis.Internal.lp_norm_rpow_integral p _
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hg.coeFn_toLp] with t ht
        rw [ht, ← PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient]
  · simpa only [ENNReal.toReal_ofReal p.pos.le] using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top (Lp.memLp G).eLpNorm_lt_top

end Wiener.SobolevFoundations