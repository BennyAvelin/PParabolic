/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Upper.Singular.InitialMass
import PParabolic.Regularity.LocalEnergy.Weak.Affine.Terminal
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Singular
end Wiener.LocalEnergy.Upper.Singular


/-! The actual continuous terminal representative of singular smoothing. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Wiener.LocalEnergy.Upper.Singular

/-- The raw essential estimate extends to the source terminal value by continuity.
No energy path or auxiliary mass estimate is an input. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.exists_initial_mass_smoothing_terminal_constant
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : PParabolic.Space n × ℝ → ℝ)
      (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (M : ℝ) (u0 : PParabolic.Space n → ℝ),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall 1) 0 1 u g →
      0 ≤ M →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1, |u y| ≤ M) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1, 0 ≤ u y) →
      Integrable u0 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 1)) →
      Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 1
        (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 1))) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 1) (𝓝 0) →
      ContinuousOn u (PParabolic.euclideanBall 1 ×ˢ Ioc (0 : ℝ) 1) →
      ∀ x ∈ PParabolic.euclideanBall (1/2), u (x,1) ≤
        C*((∫ x in PParabolic.euclideanBall 1, u0 x)^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+1) := by
  obtain ⟨C,hC,hsmooth⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.exists_initial_mass_smoothing_constant n hn p hpLow hpHigh
  refine ⟨C,hC,?_⟩
  intro u g M u0 h hM hb hnn hi ht hc x hx
  let Q : Measure (PParabolic.Space n × ℝ) := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (1/2)) (1/2) 1
  have hsub : Q ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1 :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
      (show PParabolic.euclideanBall (n := n) (1/2) ⊆ PParabolic.euclideanBall 1 from fun z hz =>
        lt_trans (show PParabolic.spatialLength z < (1/2:ℝ) from hz) (by norm_num))
      (fun _ ht => ⟨(by norm_num : (0:ℝ) ≤ 1/2).trans_lt ht.1,ht.2⟩)
  have hsmall : ∀ᵐ y ∂Q, |u y| ≤ M := ae_mono hsub hb
  have hhi : ∀ᵐ y ∂Q, u y ≤ M := hsmall.mono (fun _ hy => (le_abs_self _).trans hy)
  have hae : ∀ᵐ y ∂Q, u y ≤ essSup u Q := ae_le_essSup (isBoundedUnder_of_eventually_le hhi)
  have he := hsmooth u g M u0 h hM hb hnn hi ht
  have hfinal : ∀ᵐ y ∂Q, u y ≤
      C*((∫ z in PParabolic.euclideanBall 1, u0 z)^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+1) :=
    hae.mono (fun _ hy => hy.trans he)
  have hcont : ContinuousOn u (PParabolic.euclideanBall (1/2) ×ˢ Ioc (1/2:ℝ) 1) :=
    hc.mono (fun y hy => ⟨lt_trans (show PParabolic.spatialLength y.1 < (1/2:ℝ) from hy.1)
      (by norm_num), (by norm_num : (0:ℝ) ≤ 1/2).trans_lt hy.2.1,hy.2.2⟩)
  exact PParabolic.Regularity.Internal.LocalEnergy.Weak.continuousOn_le_of_ae_cylinder (PParabolic.Analysis.isOpen_euclideanBall (1/2))
    (by norm_num : (1/2:ℝ) < 1) hcont hfinal (x,1) ⟨hx,by norm_num,le_rfl⟩

end Wiener.LocalEnergy.Upper.Singular
