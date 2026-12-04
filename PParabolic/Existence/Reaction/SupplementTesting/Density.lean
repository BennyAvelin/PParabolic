/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/-
Finite-simple and scalar smooth approximation give density in the Bochner space.
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.MeasureAndDensity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.SupplementTesting
end Wiener.Evolution.SupplementTesting

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Evolution.SupplementTesting
/-- Arbitrary Banach time tests have actual finite smooth compact-time approximations.
-/
theorem _root_.PParabolic.Existence.Internal.Evolution.SupplementTesting.finite_rank_smooth_time_density
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (hbt : b < T) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (g : PParabolic.FunctionSpaces.Evolution.Time b T → X) (hg : MemLp g q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (v : Fin m → X) (ψ : Fin m → ℝ → ℝ),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧ tsupport (ψ i) ⊆ Ioo b T) ∧
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => (∑ i, ψ i t.val • v i) - g t)
        q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) < ENNReal.ofReal ε := by
  classical
  obtain ⟨S, hS, _hSmem⟩ := hg.exists_simpleFunc_eLpNorm_sub_lt hq
    (ne_of_gt (ENNReal.ofReal_pos.mpr (half_pos hε)))
  let C := {x // x ∈ S.range}
  let N : ℝ := 1 + ∑ c : C, ‖c.val‖
  have hN0 : 0 < N := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  let δ := ε/(4*N)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hN0)
  have hcut (c : C) : ∃ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo b T ∧
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ψ t.val -
        (S ⁻¹' {c.val}).indicator (fun _ => (1:ℝ)) t) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) < ENNReal.ofReal δ := by
    exact PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_scalar_smooth_approximation b T hbt q hq
      ((S ⁻¹' {c.val}).indicator (fun _ => (1:ℝ)))
      ((memLp_const (1:ℝ)).indicator (S.measurableSet_fiber c.val)) δ hδ
  choose ψ hψsm hψc hψs hψ using hcut
  let a : C → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun c t => ψ c t.val-
    (S ⁻¹' {c.val}).indicator (fun _ => (1:ℝ)) t
  let V : PParabolic.FunctionSpaces.Evolution.Time b T → X := fun t => ∑ c : C, ψ c t.val • c.val
  have ha (c : C) : AEStronglyMeasurable (a c) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    ((hψsm c).continuous.comp continuous_subtype_val).aestronglyMeasurable.sub
      ((stronglyMeasurable_const.indicator (S.measurableSet_fiber c.val)).aestronglyMeasurable)
  have hSrep (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      (∑ c : C, (S ⁻¹' {c.val}).indicator (fun _ => c.val) t) = S t := by
    let c0 : C := ⟨S t, S.mem_range_self t⟩
    rw [Finset.sum_eq_single c0]
    · change (S ⁻¹' {S t}).indicator (fun _ : PParabolic.FunctionSpaces.Evolution.Time b T => S t) t = S t
      exact Set.indicator_of_mem (show t ∈ S ⁻¹' {S t} from rfl) _
    · intro c _ hc
      apply Set.indicator_of_notMem
      intro ht
      exact hc (Subtype.ext ht.symm)
    · intro h
      exact False.elim (h (Finset.mem_univ c0))
  have heq : (fun t => V t-S t) = ∑ c : C, (fun t => a c t • c.val) := by
    funext t
    simp only [Finset.sum_apply, a, V, sub_smul, Finset.sum_sub_distrib]
    congr 1
    calc
      S t = ∑ c : C, (S ⁻¹' {c.val}).indicator (fun _ => c.val) t := (hSrep t).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases ht : t ∈ S ⁻¹' {c.val}
        · simp only [Set.indicator_of_mem ht, one_smul]
        · simp only [Set.indicator_of_notMem ht, zero_smul]
  have hnormc (c : C) : eLpNorm (fun t => a c t • c.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      ENNReal.ofReal ‖c.val‖ * ENNReal.ofReal δ := by
    have he : eLpNorm (fun t => a c t • c.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        ENNReal.ofReal ‖c.val‖ * eLpNorm (a c) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
      calc
        _ = eLpNorm (‖c.val‖ • a c) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
          eLpNorm_congr_norm_ae (Eventually.of_forall fun t => by
            simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg c.val)]
            exact mul_comm _ _)
        _ = _ := by rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (norm_nonneg c.val)]
    rw [he]
    exact mul_le_mul le_rfl (hψ c).le bot_le bot_le
  have hsum : eLpNorm (fun t => V t-S t) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal (ε/4) := by
    rw [heq]
    calc
      _ ≤ ∑ c : C, eLpNorm (fun t => a c t • c.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
        eLpNorm_sum_le (fun c _ => (ha c).smul_const c.val) Fact.out
      _ ≤ ∑ c : C, ENNReal.ofReal ‖c.val‖ * ENNReal.ofReal δ := Finset.sum_le_sum fun c _ => hnormc c
      _ = ENNReal.ofReal ((∑ c : C, ‖c.val‖)*δ) := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun c _ => norm_nonneg c.val),
          ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      _ ≤ ENNReal.ofReal (N*δ) := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ.le)
      _ = _ := by congr 1; dsimp only [δ]; field_simp
  have hV : AEStronglyMeasurable V (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have hs : AEStronglyMeasurable (∑ c : C, (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ψ c t.val • c.val))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      Finset.aestronglyMeasurable_sum Finset.univ fun c _ =>
        ((hψsm c).continuous.comp continuous_subtype_val).aestronglyMeasurable.smul_const c.val
    exact hs.congr (Eventually.of_forall fun t => by simp only [V, Finset.sum_apply])
  have herr : eLpNorm (fun t => V t-g t) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) < ENNReal.ofReal ε := by
    have hid : (fun t => V t-g t) = (fun t => V t-S t)+(fun t => S t-g t) := by
      funext t
      simp only [Pi.add_apply]
      abel
    rw [hid]
    calc
      _ ≤ eLpNorm (fun t => V t-S t) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
          eLpNorm (fun t => S t-g t) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
        eLpNorm_add_le (hV.sub S.stronglyMeasurable.aestronglyMeasurable)
          (S.stronglyMeasurable.aestronglyMeasurable.sub hg.aestronglyMeasurable) Fact.out
      _ ≤ ENNReal.ofReal (ε/4) + ENNReal.ofReal (ε/2) :=
        add_le_add hsum (((eLpNorm_sub_comm (S : PParabolic.FunctionSpaces.Evolution.Time b T → X) g q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ▸ hS).le)
      _ = ENNReal.ofReal (ε/4+ε/2) := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith only [hε])
  let e : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  refine ⟨Fintype.card C, fun i => (e i).val, fun i => ψ (e i), ?_, ?_⟩
  · intro i
    exact ⟨hψsm (e i), hψc (e i), hψs (e i)⟩
  · have hvsum (t : PParabolic.FunctionSpaces.Evolution.Time b T) : (∑ i : Fin (Fintype.card C), ψ (e i) t.val • (e i).val) = V t :=
      e.sum_comp (fun c => ψ c t.val • c.val)
    simpa only [hvsum] using herr

end Wiener.Evolution.SupplementTesting
