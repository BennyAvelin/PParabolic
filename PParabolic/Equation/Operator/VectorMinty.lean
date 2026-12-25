/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Monotone.VectorSuperposition
public import PParabolic.Analysis.Monotone.Nemytskii.Vitali
import PParabolic.Analysis.Monotone.Nemytskii.AEAdapter
public import PParabolic.Analysis.Monotone.ContinuousMinty
public import PParabolic.Equation.Operator.MintyIdentification
namespace Wiener
end Wiener


@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener


/-- Directional continuity of the source superposition pairing. -/
private theorem vector_superposition_directional (p : PParabolic.Exponent)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (G : α → PParabolic.HilbertVec n → PParabolic.HilbertVec n)
    (hm : ∀ r, AEStronglyMeasurable (fun x => G x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (G x))
    (g : α → ℝ) (hg : MemLp g p.dual.q μ) (C : ℝ)
    (hG : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤ C * (g x + ‖z‖ ^ (p.val - 1)))
    {u v w : α → PParabolic.HilbertVec n} (hu : MemLp u p.q μ)
    (hv : MemLp v p.q μ) (hw : MemLp w p.q μ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (htb : ∀ j, ‖t j‖ ≤ 1) :
    Tendsto (fun j => ∫ x, inner ℝ (G x (u x + t j • v x)) (w x) ∂μ)
      atTop (𝓝 (∫ x, inner ℝ (G x (u x)) (w x) ∂μ)) := by
  let B : α → ℝ := fun x => |C| * (‖g x‖ + (‖u x‖ + ‖v x‖) ^ (p.val - 1)) * ‖w x‖
  have hr := sub_pos.mpr p.one_lt
  have hp := (hu.norm.add hv.norm).norm_rpow_div (q := ENNReal.ofReal (p.val - 1))
    (Or.inl p.q_ne_zero) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at hp
  have he : p.q / ENNReal.ofReal (p.val - 1) = p.dual.q :=
    (ENNReal.ofReal_div_of_pos hr).symm
  rw [he] at hp
  have := p.holder_conjugate
  have hB : Integrable B μ := by
    simpa only [B, Pi.add_apply, Pi.mul_apply, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      abs_of_nonneg (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _),
      abs_of_nonneg (mul_nonneg (abs_nonneg C) (add_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _)))] using!
        ((hg.norm.add hp).const_mul |C|).integrable_mul hw.norm
  apply tendsto_integral_filter_of_dominated_convergence (bound := B)
  · exact Eventually.of_forall fun j =>
      (PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Analysis.Internal.vector_superposition_memLp p G hm hc g hg C hG
        (hu.add (hv.const_smul (t j)))) hw).1
  · exact Eventually.of_forall fun j => by
      filter_upwards [hG] with x hx
      have harg : ‖u x + t j • v x‖ ≤ ‖u x‖ + ‖v x‖ := by
        calc
          _ ≤ ‖u x‖ + ‖t j • v x‖ := norm_add_le _ _
          _ ≤ _ := by rw [norm_smul]; nlinarith [htb j, norm_nonneg (v x)]
      have hs : ‖G x (u x + t j • v x)‖ ≤
          |C| * (‖g x‖ + (‖u x‖ + ‖v x‖) ^ (p.val - 1)) := by
        calc
          _ ≤ |C * (g x + ‖u x + t j • v x‖ ^ (p.val - 1))| :=
            (hx _).trans (le_abs_self _)
          _ = |C| * |g x + ‖u x + t j • v x‖ ^ (p.val - 1)| := abs_mul _ _
          _ ≤ |C| * (‖g x‖ + ‖u x + t j • v x‖ ^ (p.val - 1)) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
            simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using
              abs_add_le (g x) (‖u x + t j • v x‖ ^ (p.val - 1))
          _ ≤ _ := by
            gcongr
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  · exact hB
  · filter_upwards [hc] with x hx
    have harg : Tendsto (fun j => u x + t j • v x) atTop (𝓝 (u x)) := by
      simpa only [zero_smul, add_zero] using (tendsto_const_nhds.add (ht.smul_const (v x)))
    exact ((hx.tendsto _).comp harg).inner tendsto_const_nhds

/-- The finite-index monotonicity inequality and its Minty limit. -/
private theorem vector_minty_variational (p : PParabolic.Exponent)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (G : α → PParabolic.HilbertVec n → PParabolic.HilbertVec n)
    (hm : ∀ r, AEStronglyMeasurable (fun x => G x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (G x))
    (g : α → ℝ) (hg : MemLp g p.dual.q μ) (C : ℝ)
    (hG : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤ C * (g x + ‖z‖ ^ (p.val - 1)))
    (hmono : ∀ᵐ x ∂μ, ∀ a b, 0 ≤ inner ℝ (G x a - G x b) (a - b))
    (u : ℕ → Lp (PParabolic.HilbertVec n) p.q μ) (z : Lp (PParabolic.HilbertVec n) p.q μ)
    (Y : Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (hu : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q μ),
      Tendsto (fun j => L (u j)) atTop (𝓝 (L z)))
    (hY : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q μ),
      Tendsto (fun j => L (PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C hG (u j))) atTop (𝓝 (L Y)))
    (hdiag : ∀ eps : ℝ, 0 < eps → ∀ᶠ j in atTop,
      (∫ x, inner ℝ (G x (u j x)) (u j x) ∂μ) ≤
        (∫ x, inner ℝ (Y x) (z x) ∂μ) + eps) :
    (∀ j : ℕ, ∀ w : Lp (PParabolic.HilbertVec n) p.q μ,
      0 ≤ ∫ x, inner ℝ (G x (u j x) - G x (w x)) (u j x - w x) ∂μ) ∧
    (∀ w : Lp (PParabolic.HilbertVec n) p.q μ,
      0 ≤ ∫ x, inner ℝ (Y x - G x (w x)) (z x - w x) ∂μ) := by
  let N := PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C hG
  let P := PParabolic.Analysis.Internal.fluxLpPairing (μ := μ) (n := n) p
  have hn (v : Lp (PParabolic.HilbertVec n) p.q μ) : N v =ᵐ[μ] fun x => G x (v x) :=
    PParabolic.Analysis.Internal.coeFn_vectorNemytskii p G hm hc g hg C hG v
  have hpair (j : ℕ) (w : Lp (PParabolic.HilbertVec n) p.q μ) :
      0 ≤ P (N (u j) - N w) (u j - w) := by
    rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
    apply integral_nonneg_of_ae
    filter_upwards [Lp.coeFn_sub (N (u j)) (N w), Lp.coeFn_sub (u j) w,
      hn (u j), hn w, hmono] with x h1 h2 h3 h4 h5
    simp only [Pi.sub_apply, h1, h2, h3, h4]
    exact h5 _ _
  have hrawEq (j : ℕ) (w : Lp (PParabolic.HilbertVec n) p.q μ) :
      P (N (u j) - N w) (u j - w) =
        ∫ x, inner ℝ (G x (u j x) - G x (w x)) (u j x - w x) ∂μ := by
    rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (N (u j)) (N w), Lp.coeFn_sub (u j) w,
      hn (u j), hn w] with x h1 h2 h3 h4
    simp only [Pi.sub_apply, h1, h2, h3, h4]
  have hfinite : ∀ j : ℕ, ∀ w : Lp (PParabolic.HilbertVec n) p.q μ,
      0 ≤ ∫ x, inner ℝ (G x (u j x) - G x (w x)) (u j x - w x) ∂μ := by
    intro j w
    rw [← hrawEq j w]
    exact hpair j w
  have hmono' (j : ℕ) (w : Lp (PParabolic.HilbertVec n) p.q μ) :
      0 ≤ P (N (u j)) (u j) - P (N (u j)) w - P (N w) (u j) + P (N w) w := by
    have h := hpair j w
    simp only [map_sub, sub_apply] at h
    linarith only [h]
  have hvi : ∀ w : Lp (PParabolic.HilbertVec n) p.q μ,
      0 ≤ ∫ x, inner ℝ (Y x - G x (w x)) (z x - w x) ∂μ := by
    intro w
    have hcross := ((hY (P.flip w)).add (hu (P (N w)))).sub
      (tendsto_const_nhds (x := P (N w) w))
    have hle (eps : ℝ) (heps : 0 < eps) :
        P Y w + P (N w) z - P (N w) w ≤ P Y z + eps := by
      apply le_of_tendsto hcross
      filter_upwards [hdiag eps heps] with j hj
      have hj' : P (N (u j)) (u j) ≤ P Y z + eps := by
        change PParabolic.Analysis.Internal.fluxLpPairing p (N (u j)) (u j) ≤ PParabolic.Analysis.Internal.fluxLpPairing p Y z + eps
        rw [PParabolic.Analysis.Internal.fluxLpPairing_apply, PParabolic.Analysis.Internal.fluxLpPairing_apply]
        apply le_trans _ hj
        apply le_of_eq
        apply integral_congr_ae
        filter_upwards [hn (u j)] with x hx
        rw [hx]
      have h := hmono' j w
      change P (N (u j)) w + P (N w) (u j) - _ ≤ _
      linarith only [h, hj']
    have hf : 0 ≤ P (Y - N w) (z - w) := by
      have h := le_of_forall_pos_le_add hle
      simp only [map_sub, sub_apply]
      linarith only [h]
    rw [PParabolic.Analysis.Internal.fluxLpPairing_apply] at hf
    convert hf using 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub Y (N w), Lp.coeFn_sub z w, hn w] with x h1 h2 h3
    simp only [h1, h2, h3, Pi.sub_apply]
  exact ⟨hfinite, hvi⟩

private theorem vector_minty_direction (p : PParabolic.Exponent)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (G : α → PParabolic.HilbertVec n → PParabolic.HilbertVec n)
    (hm : ∀ r, AEStronglyMeasurable (fun x => G x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (G x))
    (g : α → ℝ) (hg : MemLp g p.dual.q μ) (C : ℝ)
    (hG : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤ C * (g x + ‖z‖ ^ (p.val - 1)))
    (z : Lp (PParabolic.HilbertVec n) p.q μ) (Y : Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (hvi : ∀ w : Lp (PParabolic.HilbertVec n) p.q μ,
      0 ≤ ∫ x, inner ℝ (Y x - G x (w x)) (z x - w x) ∂μ)
    (Z : Lp (PParabolic.HilbertVec n) p.q μ) :
    0 ≤ ∫ x, inner ℝ (Y x - G x (z x)) (Z x) ∂μ := by
  let t : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have htpos (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  have htbound (k : ℕ) : ‖t k‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (htpos k)]
    exact (div_le_one₀ (by positivity)).2 (by linarith only [Nat.cast_nonneg (α := ℝ) k])
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := vector_superposition_directional p G hm hc g hg C hG (Lp.memLp z)
    (Lp.memLp Z).neg (Lp.memLp Z) ht htbound
  have hnonneg (k : ℕ) : 0 ≤ (∫ x, inner ℝ (Y x) (Z x) ∂μ) -
      ∫ x, inner ℝ (G x (z x + t k • (-Z x))) (Z x) ∂μ := by
    let w : Lp (PParabolic.HilbertVec n) p.q μ := z - t k • Z
    have hw : w =ᵐ[μ] fun x => z x + t k • (-Z x) := by
      filter_upwards [Lp.coeFn_sub z (t k • Z), Lp.coeFn_smul (t k) Z] with x h1 h2
      change (z - t k • Z) x = _
      rw [h1]
      simp only [Pi.sub_apply, h2, Pi.smul_apply, sub_eq_add_neg, smul_neg]
    have h := hvi w
    have hEq : (∫ x, inner ℝ (Y x - G x (w x)) (z x - w x) ∂μ) =
        t k * ((∫ x, inner ℝ (Y x) (Z x) ∂μ) -
          ∫ x, inner ℝ (G x (z x + t k • (-Z x))) (Z x) ∂μ) := by
      have hi : Integrable (fun x => inner ℝ (G x (z x + t k • (-Z x))) (Z x)) μ :=
        PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Analysis.Internal.vector_superposition_memLp p G hm hc g hg C hG
          ((Lp.memLp z).add ((Lp.memLp Z).neg.const_smul (t k)))) (Lp.memLp Z)
      rw [← integral_sub (PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp Y) (Lp.memLp Z)) hi,
        ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hw] with x hx
      rw [hx]
      have he : z x - (z x + t k • (-Z x)) = t k • Z x := by module
      rw [he, inner_smul_right, inner_sub_left]
    rw [hEq] at h
    exact (mul_nonneg_iff_of_pos_left (htpos k)).mp h
  have hzero : 0 ≤ (∫ x, inner ℝ (Y x) (Z x) ∂μ) -
      ∫ x, inner ℝ (G x (z x)) (Z x) ∂μ :=
    ge_of_tendsto (tendsto_const_nhds.sub hlim) (Eventually.of_forall hnonneg)
  rw [← integral_sub (PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp Y) (Lp.memLp Z))
    (PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Analysis.Internal.vector_superposition_memLp p G hm hc g hg C hG (Lp.memLp z))
      (Lp.memLp Z))] at hzero
  simpa only [inner_sub_left] using hzero

/-- The source vector flux is identified by its Minty variational inequality. -/
private theorem vector_eq_of_minty (p : PParabolic.Exponent)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (G : α → PParabolic.HilbertVec n → PParabolic.HilbertVec n)
    (hm : ∀ r, AEStronglyMeasurable (fun x => G x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (G x))
    (g : α → ℝ) (hg : MemLp g p.dual.q μ) (C : ℝ)
    (hG : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤ C * (g x + ‖z‖ ^ (p.val - 1)))
    (z : Lp (PParabolic.HilbertVec n) p.q μ) (Y : Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (hvi : ∀ w : Lp (PParabolic.HilbertVec n) p.q μ,
      0 ≤ ∫ x, inner ℝ (Y x - G x (w x)) (z x - w x) ∂μ) :
    Y =ᵐ[μ] fun x => G x (z x) := by
  let D : α → PParabolic.HilbertVec n := fun x => Y x - G x (z x)
  have hD : MemLp D p.dual.q μ := (Lp.memLp Y).sub
    (PParabolic.Analysis.Internal.vector_superposition_memLp p G hm hc g hg C hG (Lp.memLp z))
  have htest : MemLp (fun x => PParabolic.Equation.pFlux p.dual (D x)) p.q μ := by
    simpa only [← PParabolic.Exponent.dual_q, PParabolic.Exponent.dual_dual] using PParabolic.Equation.Internal.memLp_pFlux p.dual hD
  let Z := htest.toLp (fun x => PParabolic.Equation.pFlux p.dual (D x))
  have hpos := vector_minty_direction p G hm hc g hg C hG z Y hvi Z
  have hneg := vector_minty_direction p G hm hc g hg C hG z Y hvi (-Z)
  have hpairzero : (∫ x, inner ℝ (D x) (Z x) ∂μ) = 0 := by
    have heq : (∫ x, inner ℝ (D x) ((-Z) x) ∂μ) =
        -(∫ x, inner ℝ (D x) (Z x) ∂μ) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_neg Z] with x hx
      simp only [hx, Pi.neg_apply, inner_neg_right]
    change 0 ≤ ∫ x, inner ℝ (D x) (Z x) ∂μ at hpos
    change 0 ≤ ∫ x, inner ℝ (D x) ((-Z) x) ∂μ at hneg
    rw [heq] at hneg
    linarith only [hpos, hneg]
  have henergy : (fun x => inner ℝ (D x) (Z x)) =ᵐ[μ] fun x => ‖D x‖ ^ p.dual.val := by
    filter_upwards [MemLp.coeFn_toLp htest] with x hx
    rw [hx, PParabolic.Equation.Internal.inner_self_pFlux]
  have hi : Integrable (fun x => ‖D x‖ ^ p.dual.val) μ :=
    (PParabolic.Analysis.Internal.integrable_dual_inner p hD (Lp.memLp Z)).congr henergy
  have hz : (fun x => ‖D x‖ ^ p.dual.val) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all μ fun x => Real.rpow_nonneg (norm_nonneg _) _) hi).mp
        ((integral_congr_ae henergy).symm.trans hpairzero)
  filter_upwards [hz] with x hx
  have hn : ‖D x‖ = 0 := (Real.rpow_eq_zero (norm_nonneg _) p.dual.pos.ne').mp hx
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- The complete vector Minty identification on the source data. -/
theorem _root_.PParabolic.Equation.Internal.vector_minty_identification (p : PParabolic.Exponent)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (G : α → PParabolic.HilbertVec n → PParabolic.HilbertVec n)
    (hm : ∀ r, AEStronglyMeasurable (fun x => G x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (G x))
    (g : α → ℝ) (hg : MemLp g p.dual.q μ) (C : ℝ)
    (hG : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤ C * (g x + ‖z‖ ^ (p.val - 1)))
    (hmono : ∀ᵐ x ∂μ, ∀ a b, 0 ≤ inner ℝ (G x a - G x b) (a - b))
    (u : ℕ → Lp (PParabolic.HilbertVec n) p.q μ) (z : Lp (PParabolic.HilbertVec n) p.q μ)
    (Y : Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (hu : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q μ),
      Tendsto (fun j => L (u j)) atTop (𝓝 (L z)))
    (hY : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q μ),
      Tendsto (fun j => L (PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C hG (u j))) atTop (𝓝 (L Y)))
    (hdiag : ∀ eps : ℝ, 0 < eps → ∀ᶠ j in atTop,
      (∫ x, inner ℝ (G x (u j x)) (u j x) ∂μ) ≤
        (∫ x, inner ℝ (Y x) (z x) ∂μ) + eps)
    : (∀ j : ℕ, ∀ w : Lp (PParabolic.HilbertVec n) p.q μ,
      0 ≤ ∫ x, inner ℝ (G x (u j x) - G x (w x)) (u j x - w x) ∂μ) ∧
      (∀ w : Lp (PParabolic.HilbertVec n) p.q μ,
        0 ≤ ∫ x, inner ℝ (Y x - G x (w x)) (z x - w x) ∂μ) ∧
      Y =ᵐ[μ] fun x => G x (z x) := by
  have hvi := Wiener.vector_minty_variational p G hm hc g hg C hG hmono u z Y hu hY hdiag
  exact ⟨hvi.1, hvi.2, Wiener.vector_eq_of_minty p G hm hc g hg C hG z Y hvi.2⟩

/-- Both assertions of the source Minty identification. -/
private theorem minty_identification_general (p : PParabolic.Exponent)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (G : α → PParabolic.HilbertVec n → PParabolic.HilbertVec n)
    (hm : ∀ r, AEStronglyMeasurable (fun x => G x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (G x))
    (g : α → ℝ) (hg : MemLp g p.dual.q μ) (C : ℝ)
    (hG : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤ C * (g x + ‖z‖ ^ (p.val - 1)))
    (hmono : ∀ᵐ x ∂μ, ∀ a b, 0 ≤ inner ℝ (G x a - G x b) (a - b))
    (u : ℕ → Lp (PParabolic.HilbertVec n) p.q μ) (z : Lp (PParabolic.HilbertVec n) p.q μ)
    (Y : Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (hu : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q μ),
      Tendsto (fun j => L (u j)) atTop (𝓝 (L z)))
    (hY : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q μ),
      Tendsto (fun j => L (PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C hG (u j))) atTop (𝓝 (L Y)))
    (hdiag : ∀ eps : ℝ, 0 < eps → ∀ᶠ j in atTop,
      (∫ x, inner ℝ (G x (u j x)) (u j x) ∂μ) ≤
        (∫ x, inner ℝ (Y x) (z x) ∂μ) + eps)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X → StrongDual ℝ X) (hcontB : Continuous B)
    (hmonoB : ∀ x y, 0 ≤ (B x - B y) (x - y))
    (v : ℕ → X) (vlim : X) (b : StrongDual ℝ X)
    (hvB : ∀ L : StrongDual ℝ X, Tendsto (fun j => L (v j)) atTop (𝓝 (L vlim)))
    (hBB : ∀ x : X, Tendsto (fun j => B (v j) x) atTop (𝓝 (b x)))
    (hdiagB : ∀ eps : ℝ, 0 < eps → ∀ᶠ j in atTop, B (v j) (v j) ≤ b vlim + eps) :
    (Y =ᵐ[μ] fun x => G x (z x)) ∧ b = B vlim := by
  exact ⟨(PParabolic.Equation.Internal.vector_minty_identification p G hm hc g hg C hG hmono u z Y hu hY hdiag).2.2,
    PParabolic.Analysis.Internal.continuous_monotone_minty B hcontB hmonoB v vlim b hvB hBB hdiagB⟩


/-- The source Nemytskii map takes Lp into the dual Lp and is strongly continuous. -/
theorem _root_.PParabolic.Equation.Internal.vectorNemytskii_continuous {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {n : ℕ} (p : PParabolic.Exponent)
    (G : α → PParabolic.HilbertVec n → PParabolic.HilbertVec n)
    (hm : ∀ r, AEStronglyMeasurable (fun x => G x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (G x))
    (g : α → ℝ) (hg : MemLp g p.dual.q μ) (C : ℝ)
    (hG : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤ C * (g x + ‖z‖ ^ (p.val - 1))) :
    Continuous (PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C hG) := by
  let N := PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C hG
  have hr : (p.q / p.dual.q).toReal = p.val - 1 := by
    rw [ENNReal.toReal_div, PParabolic.Exponent.q_toReal, PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val]
    unfold PParabolic.Exponent.conjugate
    have hp : p.val ≠ 0 := p.pos.ne'
    have hp1 : p.val - 1 ≠ 0 := (sub_pos.mpr p.one_lt).ne'
    field_simp
  have hg' : MemLp (fun x => |C| * g x) p.dual.q μ := hg.const_mul |C|
  have hbound : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤
      |(|C| * g x)| + |C| * ‖z‖ ^ (p.q / p.dual.q).toReal := by
    filter_upwards [hG] with x hx
    intro z
    rw [hr, abs_mul, abs_abs]
    calc
      ‖G x z‖ ≤ |C * (g x + ‖z‖ ^ (p.val - 1))| := (hx z).trans (le_abs_self _)
      _ = |C| * |g x + ‖z‖ ^ (p.val - 1)| := abs_mul _ _
      _ ≤ |C| * (|g x| + ‖z‖ ^ (p.val - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
        simpa only [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using
          abs_add_le (g x) (‖z‖ ^ (p.val - 1))
      _ = _ := by ring
  apply continuous_iff_seqContinuous.mpr
  intro zs z hzs
  have hz : Tendsto
      (fun j => eLpNorm ((zs j : α → PParabolic.HilbertVec n) - (z : α → PParabolic.HilbertVec n)) p.q μ)
      atTop (𝓝 0) := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' zs z).mp hzs
  have huuₙ : PParabolic.Analysis.Internal.Function.ConvergesTo
      (fun j : ℕ => (zs j : α → PParabolic.HilbertVec n)) (z : α → PParabolic.HilbertVec n) p.q μ := hz
  have hdonor : (PParabolic.Analysis.Internal.Function.ConvergesTo (f := (fun j : ℕ => fun x : α => G x ((zs j : α → PParabolic.HilbertVec n) x)))
      (fun x : α => G x ((z : α → PParabolic.HilbertVec n) x)) p.dual.q μ) :=
    PParabolic.Analysis.Internal.seqContinuous_nemytskii_of_aeStronglyMeasurable
      (f := G) hm hc (show 1 ≤ p.q from Fact.out) p.q_lt_top.ne
      (show 1 ≤ p.dual.q from Fact.out) p.dual.q_lt_top.ne hg' (abs_nonneg C) hbound
      (uₙ := fun j : ℕ => (zs j : α → PParabolic.HilbertVec n))
      (fun j => Lp.aestronglyMeasurable (zs j)) (Lp.memLp z) huuₙ
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun j => N (zs j)) (N z)).mpr
  unfold PParabolic.Analysis.Internal.Function.ConvergesTo at hdonor
  convert hdonor using 1
  funext j
  apply eLpNorm_congr_ae
  filter_upwards [PParabolic.Analysis.Internal.coeFn_vectorNemytskii p G hm hc g hg C hG (zs j),
    PParabolic.Analysis.Internal.coeFn_vectorNemytskii p G hm hc g hg C hG z] with x h1 h2
  dsimp only [N, Pi.sub_apply]
  rw [h1, h2]

/-- Both claims in the Nemytskii continuity step. -/
private theorem vectorNemytskii_membership_and_continuity {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {n : ℕ} (p : PParabolic.Exponent)
    (G : α → PParabolic.HilbertVec n → PParabolic.HilbertVec n)
    (hm : ∀ r, AEStronglyMeasurable (fun x => G x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (G x))
    (g : α → ℝ) (hg : MemLp g p.dual.q μ) (C : ℝ)
    (hG : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤ C * (g x + ‖z‖ ^ (p.val - 1))) :
    (∀ z : Lp (PParabolic.HilbertVec n) p.q μ, MemLp (fun x => G x (z x)) p.dual.q μ) ∧
      Continuous (PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C hG) := by
  exact ⟨fun z => PParabolic.Analysis.Internal.vector_superposition_memLp p G hm hc g hg C hG (Lp.memLp z),
    PParabolic.Equation.Internal.vectorNemytskii_continuous p G hm hc g hg C hG⟩

/-- Both independent assertions of the source Minty identification. -/
private theorem minty_identification_complete {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (∀ (p : PParabolic.Exponent)
    (G : α → PParabolic.HilbertVec n → PParabolic.HilbertVec n)
    (hm : ∀ r, AEStronglyMeasurable (fun x => G x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (G x))
    (g : α → ℝ) (hg : MemLp g p.dual.q μ) (C : ℝ)
    (hG : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤ C * (g x + ‖z‖ ^ (p.val - 1)))
    (_hmono : ∀ᵐ x ∂μ, ∀ a b, 0 ≤ inner ℝ (G x a - G x b) (a - b))
    (u : ℕ → Lp (PParabolic.HilbertVec n) p.q μ) (z : Lp (PParabolic.HilbertVec n) p.q μ)
    (Y : Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (_hu : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q μ),
      Tendsto (fun j => L (u j)) atTop (𝓝 (L z)))
    (_hY : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q μ),
      Tendsto (fun j => L (PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C hG (u j))) atTop (𝓝 (L Y)))
    (_hdiag : ∀ eps : ℝ, 0 < eps → ∀ᶠ j in atTop,
      (∫ x, inner ℝ (G x (u j x)) (u j x) ∂μ) ≤
        (∫ x, inner ℝ (Y x) (z x) ∂μ) + eps), Y =ᵐ[μ] fun x => G x (z x)) ∧
    (∀ (B : X → StrongDual ℝ X) (_hcont : Continuous B)
    (_hmono : ∀ x y, 0 ≤ (B x - B y) (x - y))
    (v : ℕ → X) (u : X) (b : StrongDual ℝ X)
    (_hv : ∀ L : StrongDual ℝ X, Tendsto (fun j => L (v j)) atTop (𝓝 (L u)))
    (_hB : ∀ x : X, Tendsto (fun j => B (v j) x) atTop (𝓝 (b x)))
    (_hdiag : ∀ eps : ℝ, 0 < eps → ∀ᶠ j in atTop, B (v j) (v j) ≤ b u + eps), b = B u) := by
  constructor
  · intro p G hm hc g hg C hG hmono u z Y hu hY hdiag
    exact (PParabolic.Equation.Internal.vector_minty_identification p G hm hc g hg C hG hmono u z Y hu hY hdiag).2.2
  · intro B hcont hmono v u b hv hB hdiag
    exact PParabolic.Analysis.Internal.continuous_monotone_minty B hcont hmono v u b hv hB hdiag

end Wiener
