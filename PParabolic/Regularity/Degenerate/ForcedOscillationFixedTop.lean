/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedGoodBottomTimes
public import PParabolic.Regularity.Degenerate.ForcedSpatialTransport
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak

/-- Source forcing and the original tests restrict to an arbitrary smaller
open cylinder; all actual integrability clauses are retained. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.forced_equation_restrict_tests {n : ℕ} {p : PParabolic.Exponent}
    {Q U : Set (PParabolic.Space n × ℝ)} (hQU : Q ⊆ U)
    {u f : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (heq : ∀ Φ : PParabolic.Analysis.smoothTestSubmodule U,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val) (volume.restrict U) ∧
      Integrable (fun z => f z*Φ.val z) (volume.restrict U) ∧
      (∫ z in U,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val z) = ∫ z in U,f z*Φ.val z) :
    ∀ Φ : PParabolic.Analysis.smoothTestSubmodule Q,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val) (volume.restrict Q) ∧
      Integrable (fun z => f z*Φ.val z) (volume.restrict Q) ∧
      (∫ z in Q,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val z) = ∫ z in Q,f z*Φ.val z := by
  intro Φ
  let Ψ : PParabolic.Analysis.smoothTestSubmodule U := ⟨Φ.val,Φ.property.1,Φ.property.2.1,Φ.property.2.2.trans hQU⟩
  have hs := heq Ψ
  refine ⟨hs.1.mono_measure (Measure.restrict_mono hQU le_rfl),
    hs.2.1.mono_measure (Measure.restrict_mono hQU le_rfl),?_⟩
  have hi (E : Set (PParabolic.Space n × ℝ)) (hE : tsupport Φ.val ⊆ E) :
      (∫ z in E,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val z) = ∫ z,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G Φ.val (fun h => hz (hE h))
  have hf (E : Set (PParabolic.Space n × ℝ)) (hE : tsupport Φ.val ⊆ E) :
      (∫ z in E,f z*Φ.val z) = ∫ z,f z*Φ.val z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hE h)),mul_zero]
  have hs' := hs.2.2
  change (∫ z in U,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val z) = ∫ z in U,f z*Φ.val z at hs'
  rw [hi U (Φ.property.2.2.trans hQU),hf U (Φ.property.2.2.trans hQU)] at hs'
  rw [hi Q Φ.property.2.2,hf Q Φ.property.2.2]
  exact hs'

/-- The fixed-top radius formula gives an increasing spatial
exhaustion along any strictly decreasing good-bottom sequence. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_fixed_top_radii {p : PParabolic.Exponent} {K ω R s : ℝ}
    (hK : 0 < K) (hω : 0 < ω) (hR : 0 < R)
    (t : ℕ → ℝ) (ht : StrictAnti t) (hlim : Tendsto t atTop (𝓝 s))
    (hmem : ∀ j,t j ∈ Ioo s (s+K*ω^(2-p.val)*R^p.val)) :
    ∃ r : ℕ → ℝ,Monotone r ∧ Tendsto r atTop (𝓝 R) ∧
      ∀ j,0 < r j ∧ r j ≤ R ∧
        (r j)^p.val=R^p.val-(t j-s)/(K*ω^(2-p.val)) ∧
        t j+K*ω^(2-p.val)*(r j)^p.val=s+K*ω^(2-p.val)*R^p.val := by
  have hex (j : ℕ) := PParabolic.Regularity.Internal.LocalEnergy.exists_fixed_top_inner_radius p
    K ω R s (t j) hK hω hR (hmem j).1 (hmem j).2
  choose r hr hrR hp hclock using hex
  have hC : 0 < K*ω^(2-p.val) := mul_pos hK (Real.rpow_pos_of_pos hω _)
  have hmono : Monotone r := by
    intro i j hij
    apply (Real.rpow_le_rpow_iff (hr i).le (hr j).le p.pos).mp
    rw [hp i,hp j]
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (sub_le_sub_right (ht.antitone hij) s) hC.le) _
  have hformula (j : ℕ) : r j = (R^p.val-(t j-s)/(K*ω^(2-p.val)))^(1/p.val) := by
    rw [← hp j,one_div,Real.rpow_rpow_inv (hr j).le p.pos.ne']
  have hrlim := PParabolic.Regularity.Internal.LocalEnergy.fixed_top_inner_radii_tendsto p K ω R s hK hω hR t hlim
  have hfun : r = fun j => (R^p.val-(t j-s)/(K*ω^(2-p.val)))^(1/p.val) := funext hformula
  rw [← hfun] at hrlim
  exact ⟨r,hmono,hrlim,fun j => ⟨hr j,(hrR j).le,hp j,hclock j⟩⟩

end Wiener.LocalEnergy.Weak
