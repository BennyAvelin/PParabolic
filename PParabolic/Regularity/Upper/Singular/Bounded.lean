/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Singular.Estimate
public import PParabolic.Regularity.Upper.Singular.Absorption
public import PParabolic.Regularity.Upper.Singular.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Singular
end Wiener.LocalEnergy.Upper.Singular


/-! Interpolation closes the bounded singular Moser estimate in terms of mass. -/

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.LocalEnergy.Upper.Singular
open Moser

/-- Exact source exponent identities, with no loss in the mass power. -/
private theorem singular_beta_properties {n : ℕ} {p : PParabolic.Exponent}
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) :
    0 < PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.beta n p.val ∧ PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.beta n p.val < 1 ∧
      PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.beta n p.val/(1-PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.beta n p.val) = p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val := by
  have hl := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.lambda_pos hp
  have hd := add_pos p.pos hl
  refine ⟨div_pos p.pos hd, (div_lt_one hd).mpr (by linarith only [hl]), ?_⟩
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.beta]
  field_simp [hl.ne', hd.ne']
  ring

/-- A positive bounded original weak solution is controlled by its raw mass.
The mass premise is only an interpolation helper input; the original-data
initial smoothing theorem below produces it from the actual entropy trace. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.exists_bounded_mass_smoothing_constant (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : PParabolic.Space n × ℝ → ℝ)
      (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (M L : ℝ),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall 1) 0 1 w g →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1, 1 ≤ w y ∧ w y ≤ M) →
      0 ≤ L → (∫ y, w y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (3/4)) 0 1) ≤ L →
      essSup w (PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (1/2)) ≤ C*L^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val) := by
  obtain ⟨K,hK,hmoser⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.exists_singular_moser_constant n hn p hp hp2
  obtain ⟨hb0,hb1,hbeta⟩ := Wiener.LocalEnergy.Upper.Singular.singular_beta_properties hp
  have hA : 0 < PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gapExponent n p.val := by
    exact div_pos (mul_pos p.pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) p.pos))
      (add_pos p.pos (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.lambda_pos hp))
  obtain ⟨D,hD,hclose⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.exists_singular_radius_constant hb0 hb1 hA hK
  let C : ℝ := D*(1/4:ℝ)^(-(PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gapExponent n p.val/(1-PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.beta n p.val)))
  refine ⟨C,mul_pos hD (Real.rpow_pos_of_pos (by norm_num) _),?_⟩
  intro w g M L h hrange hL hmass
  let F : ℝ → ℝ := fun r => essSup w (PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure r)
  have hsource (r : ℝ) (hr : r ≤ 3/4) :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.singularMeasure_le_source (n := n) (hr.trans (by norm_num : (3/4:ℝ) ≤ 1))
  have hr (r : ℝ) (hr : r ≤ 3/4) : ∀ᵐ y ∂PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure r, 1 ≤ w y ∧ w y ≤ M :=
    ae_mono (hsource r hr) hrange
  have hF (r : ℝ) (hr0 : 1/2 ≤ r) (hr1 : r ≤ 3/4) :
      1 ≤ F r ∧ F r ≤ M ∧ ∀ᵐ y ∂PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure r, w y ≤ F r :=
    PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.real_essSup_bounds_of_bounded
      (PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.singularMeasure_ne_zero ((by norm_num : (0:ℝ) < 1/2).trans_le hr0))
      ((hr r hr1).mono (fun _ hy => hy.1)) ((hr r hr1).mono (fun _ hy => hy.2))
  have hs (r s : ℝ) (hrr : 1/2 ≤ r) (hrs : r < s) (hss : s < 3/4) :
      F r ≤ K*(s-r)^(-PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gapExponent n p.val)*(F s*L)^PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.beta n p.val := by
    let := PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.singularMeasure_finite n s
    let := PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.singularMeasure_finite n (3/4)
    have hmeas := h.value_aestronglyMeasurable.mono_measure (hsource s hss.le)
    have hlo := (hr s hss.le).mono (fun _ hy => hy.1)
    have hhi := (hr s hss.le).mono (fun _ hy => hy.2)
    have hs0 : 0 < s := (by norm_num : (0:ℝ) < 1/2).trans_le (hrr.trans hrs.le)
    have hinterp := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.integral_power_le_essSup_mul (q := 1) (r := 1)
      (PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.singularMeasure_ne_zero hs0) hmeas hlo hhi zero_le_one
    simp only [Real.rpow_one, show (1:ℝ)+1=2 by norm_num] at hinterp
    have hsub : PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (n := n) s ≤
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (3/4)) 0 1 := by
      apply PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
      · intro x hx
        exact lt_of_lt_of_le hx hss.le
      · intro t ht
        exact ⟨(by linarith only [hss,ht.1] : 0 < t),ht.2⟩
    have hfull := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
      (show PParabolic.euclideanBall (n := n) (3/4) ⊆ PParabolic.euclideanBall 1 from fun _ hx =>
        lt_trans (show PParabolic.spatialLength _ < (3/4:ℝ) from hx) (by norm_num)) (Subset.refl (Ioo (0:ℝ) 1))
    let := (show IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (3/4)) 0 1) from by
      let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) (3/4))) :=
        isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall _).measure_lt_top.ne
      let : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)) :=
        isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
      dsimp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
      infer_instance)
    have hfullrange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (3/4)) 0 1,
        1 ≤ w y ∧ w y ≤ M := ae_mono hfull hrange
    have hi : Integrable w (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (3/4)) 0 1) := by
      have hh := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.integrable_rpow_of_bounded
        (h.value_aestronglyMeasurable.mono_measure hfull)
        (hfullrange.mono (fun _ hy => hy.1)) (hfullrange.mono (fun _ hy => hy.2)) (r := 1)
      simpa only [Real.rpow_one] using hh
    have hmasss : (∫ y, w y ∂PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure s) ≤ L :=
      (integral_mono_measure hsub (hfullrange.mono (fun _ hy => zero_le_one.trans hy.1)) hi).trans hmass
    have hInt := hinterp.trans (mul_le_mul_of_nonneg_left hmasss
      (zero_le_one.trans (hF s (hrr.trans hrs.le) hss.le).1))
    have hInt0 : 0 ≤ ∫ y, w y^(2:ℝ) ∂PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure s :=
      integral_nonneg_of_ae (hlo.mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy) _))
    exact (hmoser w g M h hrange r s hrr hrs hss.le).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hInt0 hInt hb0.le)
        (mul_nonneg hK.le (Real.rpow_nonneg (sub_nonneg.mpr hrs.le) _)))
  have hh := hclose (F := F) (a := 1/2) (b := 3/4) (L := L) (H := M)
    (by norm_num) hL
    (fun r hr => zero_le_one.trans (hF r hr.1 hr.2.le).1)
    (fun r hr => (hF r hr.1 hr.2.le).2.1) hs
  rw [hbeta, show (3/4:ℝ)-1/2=1/4 by norm_num] at hh
  exact hh

end Wiener.LocalEnergy.Upper.Singular
