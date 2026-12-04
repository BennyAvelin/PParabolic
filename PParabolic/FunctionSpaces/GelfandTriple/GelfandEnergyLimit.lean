/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergy
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Conditional internal passage from actual smooth approximations to closed-time
are inputs here; constructing them for a raw weak path remains a separate task. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.Evolution

private theorem norm_toLp_eq_lpNorm {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] {μ : Measure α} {q : ℝ≥0∞} {f : α → X}
    (hf : MemLp f q μ) : ‖hf.toLp f‖ = lpNorm f q μ := by
  rw [Lp.norm_toLp, toReal_eLpNorm hf.aestronglyMeasurable]

private theorem tendsto_lpNorm_of_strong {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] {μ : Measure α} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f : ℕ → α → X} {z : α → X} (hf : ∀ j, MemLp (f j) q μ)
    (hz : MemLp z q μ)
    (h : Tendsto (fun j => eLpNorm (f j - z) q μ) atTop (𝓝 0)) :
    Tendsto (fun j => lpNorm (f j) q μ) atTop (𝓝 (lpNorm z q μ)) := by
  let : Fact (1 ≤ q) := ⟨hq⟩
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf z hz).2 h
  simpa only [norm_toLp_eq_lpNorm] using ht.norm

private theorem tendsto_lpNorm_sub_pair {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] {μ : Measure α} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f : ℕ → α → X} {z : α → X} (hf : ∀ j, MemLp (f j) q μ)
    (hz : MemLp z q μ)
    (h : Tendsto (fun j => eLpNorm (f j - z) q μ) atTop (𝓝 0)) :
    Tendsto (fun jk : ℕ × ℕ => lpNorm (f jk.1 - f jk.2) q μ)
      (atTop ×ˢ atTop) (𝓝 0) := by
  let : Fact (1 ≤ q) := ⟨hq⟩
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf z hz).2 h
  have hn := ((ht.comp tendsto_fst).sub (ht.comp tendsto_snd)).norm
  simpa only [Function.comp_apply, sub_self, norm_zero, ← MemLp.toLp_sub, norm_toLp_eq_lpNorm] using hn

private theorem integral_norm_sq_eq_lpNorm_sq {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] {μ : Measure α} {f : α → X}
    (hf : MemLp f 2 μ) : (∫ x, ‖f x‖ ^ 2 ∂μ) = lpNorm f 2 μ ^ 2 := by
  calc
    _ = ∫ x, ‖hf.toLp f x‖ ^ 2 ∂μ := integral_congr_ae
      (hf.coeFn_toLp.fun_comp (fun x => ‖x‖ ^ 2)).symm
    _ = ‖hf.toLp f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
    _ = _ := by rw [norm_toLp_eq_lpNorm]

/-- Hölder gives integrability of the actual dual evaluation, without any
separability assumption on the ambient dual. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time {b T : ℝ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (p : PParabolic.Exponent)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ X} {z : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Integrable (fun t => d t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  exact memLp_one_iff_integrable.1
    ((ContinuousLinearMap.apply ℝ ℝ).flip.memLp_of_bilin 1 hd hz)

/-- Actual L¹ convergence of dual pairings from strong Lp and Lp' convergence.
The proof uses the two terms `(d_j-d)(f_j)` and `d(f_j-z)`. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_norm_dual_pairing_sub_of_strong {b T : ℝ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (p : PParabolic.Exponent)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ X} {z : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {F : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → X} {G : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ X}
    (hF : ∀ j, MemLp (F j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hG : ∀ j, MemLp (G j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hFlim : Tendsto (fun j => eLpNorm (F j - z) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0))
    (hGlim : Tendsto (fun j => eLpNorm (G j - d) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ t, ‖G j t (F j t) - d t (z t)‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      atTop (𝓝 0) := by
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hFn := Wiener.Evolution.tendsto_lpNorm_of_strong p.q_one_lt.le hF hz hFlim
  have hF0 : Tendsto (fun j => lpNorm (F j - z) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero, toReal_eLpNorm ((hF _).sub hz).aestronglyMeasurable]
      using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hFlim
  have hG0 : Tendsto (fun j => lpNorm (G j - d) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero, toReal_eLpNorm ((hG _).sub hd).aestronglyMeasurable]
      using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hGlim
  have hlim : Tendsto (fun j =>
      lpNorm (G j - d) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) * lpNorm (F j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
      lpNorm d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) * lpNorm (F j - z) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
      atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, add_zero] using
      (hG0.mul hFn).add (hF0.const_mul (lpNorm d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  apply squeeze_zero (fun j => integral_nonneg fun t => norm_nonneg _) _ hlim
  intro j
  have hi₁ : Integrable (fun t => ‖(G j - d) t‖ * ‖F j t‖) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    ((hG j).sub hd).norm.integrable_mul (hF j).norm
  have hi₂ : Integrable (fun t => ‖d t‖ * ‖(F j - z) t‖) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hd.norm.integrable_mul ((hF j).sub hz).norm
  have hi := (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (hG j) (hF j)).sub
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd hz)
  calc
    _ ≤ ∫ t, ‖(G j - d) t‖ * ‖F j t‖ + ‖d t‖ * ‖(F j - z) t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      apply integral_mono_ae hi.norm (hi₁.add hi₂)
      exact Eventually.of_forall fun t => by
        have he : G j t (F j t) - d t (z t) = (G j t - d t) (F j t) + d t (F j t - z t) := by
          simp only [sub_apply, map_sub]; ring
        change ‖G j t (F j t) - d t (z t)‖ ≤
          ‖G j t - d t‖ * ‖F j t‖ + ‖d t‖ * ‖F j t - z t‖
        rw [he]
        exact (norm_add_le _ _).trans (add_le_add
          ((G j t - d t).le_opNorm _) ((d t).le_opNorm _))
    _ = (∫ t, ‖(G j - d) t‖ * ‖F j t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
        (∫ t, ‖d t‖ * ‖(F j - z) t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := integral_add hi₁ hi₂
    _ ≤ _ := by
      have h₁ := PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_mul_norm_le_time_Lp p ((hG j).sub hd) (hF j)
      have h₂ := PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_mul_norm_le_time_Lp p hd ((hF j).sub hz)
      simp only [toReal_eLpNorm ((hG j).sub hd).aestronglyMeasurable,
        toReal_eLpNorm (hF j).aestronglyMeasurable,
        toReal_eLpNorm hd.aestronglyMeasurable,
        toReal_eLpNorm ((hF j).sub hz).aestronglyMeasurable] at h₁ h₂
      exact add_le_add h₁ h₂

private theorem tendsto_slice_integral_of_integral_norm_sub {b T : ℝ}
    {F : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {g : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hF : ∀ j, Integrable (F j) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hlim : Tendsto (fun j => ∫ t, ‖F j t - g t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 0))
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    Tendsto (fun j => ∫ τ, F j τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) atTop
      (𝓝 (∫ τ, g τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun j => norm_nonneg _) _ hlim
  intro j
  change ‖(∫ τ, F j τ ∂(PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t)) -
    (∫ τ, g τ ∂(PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t))‖ ≤ _
  rw [← integral_sub (hF j).integrableOn hg.integrableOn]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral ((hF j).sub hg).norm (Eventually.of_forall fun _ => norm_nonneg _))

variable {b T : ℝ} {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- The literal closed H path of a continuous V profile. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.smoothGelfandPath
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (f : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (hf : Continuous f) : PParabolic.FunctionSpaces.Evolution.HPath D b T :=
  ⟨fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (f t.val),
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).continuous.comp
      (hf.comp continuous_subtype_val)⟩

/-- The canonical dual derivative of an actual globally smooth profile,
restricted to the original open time interval. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.smoothGelfandDualDerivative
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (f : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :=
  PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (deriv f t.val))

private theorem memLp_smoothGelfandDualDerivative
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {f : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    MemLp (PParabolic.FunctionSpaces.Internal.Evolution.smoothGelfandDualDerivative (b := b) (T := T) hp f) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp).continuous.comp
    ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).continuous.comp
      (hf.continuous_deriv (by norm_num)))) p.dual.q

/-- Strong convergence of the three actual approximation profiles implies
Cauchy convergence in the complete space of continuous closed H paths.
This is an internal approximation lemma, not a raw weak-path theorem. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.cauchySeq_smoothGelfandPath_of_strong_approximation
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)}
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hJz : MemLp (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t)) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (f : ℕ → ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j))
    (hzlim : Tendsto (fun j => eLpNorm ((fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f j t.val) - z)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0))
    (hdlim : Tendsto (fun j => eLpNorm (PParabolic.FunctionSpaces.Internal.Evolution.smoothGelfandDualDerivative hp (f j) - d)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0))
    (hJlim : Tendsto (fun j => eLpNorm ((fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (f j t.val)) -
      (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t))) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0)) :
    CauchySeq (fun j => PParabolic.FunctionSpaces.Internal.Evolution.smoothGelfandPath (b := b) (T := T) hp (f j) (hf j).continuous) := by
  let J := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp
  let I := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
  let F (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) := f j t.val
  let G (j : ℕ) := PParabolic.FunctionSpaces.Internal.Evolution.smoothGelfandDualDerivative (b := b) (T := T) hp (f j)
  let K (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) := J (f j t.val)
  have hF (j) : MemLp (F j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (hf j).continuous p.q
  have hG (j) : MemLp (G j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    Wiener.Evolution.memLp_smoothGelfandDualDerivative hp (hf j)
  have hK (j) : MemLp (K j) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (J.continuous.comp (hf j).continuous) 2
  let A (jk : ℕ × ℕ) := lpNorm (F jk.1 - F jk.2) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  let B (jk : ℕ × ℕ) := lpNorm (G jk.1 - G jk.2) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  let C (jk : ℕ × ℕ) := lpNorm (K jk.1 - K jk.2) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  have hA : Tendsto A (atTop ×ˢ atTop) (𝓝 0) :=
    Wiener.Evolution.tendsto_lpNorm_sub_pair p.q_one_lt.le hF hz hzlim
  have hB : Tendsto B (atTop ×ˢ atTop) (𝓝 0) :=
    Wiener.Evolution.tendsto_lpNorm_sub_pair p.dual.q_one_lt.le hG hd hdlim
  have hC : Tendsto C (atTop ×ˢ atTop) (𝓝 0) :=
    Wiener.Evolution.tendsto_lpNorm_sub_pair (by norm_num) hK hJz hJlim
  let R (jk : ℕ × ℕ) := (T - b)⁻¹ * C jk ^ 2 + 2 * B jk * A jk
  have hR : Tendsto R (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using
      ((hC.pow 2).const_mul (T - b)⁻¹).add ((hB.const_mul 2).mul hA)
  have hbound (jk : ℕ × ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      ‖J (f jk.1 t.val) - J (f jk.2 t.val)‖ ^ 2 ≤ R jk := by
    have he := PParabolic.FunctionSpaces.Internal.Evolution.smooth_gelfand_norm_sq_le_average_add_Lp hp hbt
      ((hf jk.1).sub (hf jk.2)) t
    have hder : deriv (f jk.1 - f jk.2) = deriv (f jk.1) - deriv (f jk.2) := by
      funext x
      exact deriv_sub ((hf jk.1).differentiable (by norm_num)).differentiableAt
        ((hf jk.2).differentiable (by norm_num)).differentiableAt
    change ‖J ((f jk.1 - f jk.2) t.val)‖ ^ 2 ≤
      (T - b)⁻¹ * (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, ‖J ((f jk.1 - f jk.2) τ.val)‖ ^ 2
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
      2 * (eLpNorm (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => I (J (deriv (f jk.1 - f jk.2) τ.val)))
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal *
        (eLpNorm (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => (f jk.1 - f jk.2) τ.val)
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal at he
    simp only [hder, Pi.sub_apply, map_sub] at he
    change ‖J (f jk.1 t.val) - J (f jk.2 t.val)‖ ^ 2 ≤
      (T - b)⁻¹ * (∫ τ, ‖(K jk.1 - K jk.2) τ‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
      2 * (eLpNorm (G jk.1 - G jk.2) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal *
        (eLpNorm (F jk.1 - F jk.2) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal at he
    rw [Wiener.Evolution.integral_norm_sq_eq_lpNorm_sq ((hK jk.1).sub (hK jk.2)),
      toReal_eLpNorm ((hG jk.1).sub (hG jk.2)).aestronglyMeasurable,
      toReal_eLpNorm ((hF jk.1).sub (hF jk.2)).aestronglyMeasurable] at he
    exact he
  have hnonneg (jk) : 0 ≤ R jk :=
    le_trans (sq_nonneg _) (hbound jk (PParabolic.FunctionSpaces.Evolution.initialTime hbt))
  apply cauchySeq_iff_tendsto_dist_atTop_0.2
  rw [← prod_atTop_atTop_eq]
  apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa only [Real.sqrt_zero] using hR.sqrt)
  intro jk
  rw [dist_eq_norm]
  apply (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).2
  intro t
  exact (Real.le_sqrt (norm_nonneg _) (hnonneg jk)).2 (hbound jk t)

/-- INTERNAL conditional energy-limit passage. Actual globally smooth V paths
with the three stated strong approximation limits determine one continuous
closed H representative, its uniform limit, and its exact energy identity at
all ordered closed endpoints. No initial value is prescribed. This theorem
does not construct the approximations of a raw weak path. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.existsUnique_closedTime_energy_limit_of_smooth_approximation
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)}
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hJz : MemLp (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t)) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (f : ℕ → ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j))
    (hzlim : Tendsto (fun j => eLpNorm ((fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f j t.val) - z)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0))
    (hdlim : Tendsto (fun j => eLpNorm (PParabolic.FunctionSpaces.Internal.Evolution.smoothGelfandDualDerivative hp (f j) - d)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0))
    (hJlim : Tendsto (fun j => eLpNorm ((fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (f j t.val)) -
      (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t))) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0)) :
    ∃! U : PParabolic.FunctionSpaces.Evolution.HPath D b T,
      (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] U.interior ∧
      Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.smoothGelfandPath hp (f j) (hf j).continuous) atTop (𝓝 U) ∧
      Integrable (fun t => d t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (1 / 2 : ℝ) * ‖U t‖ ^ 2 - (1 / 2 : ℝ) * ‖U s‖ ^ 2 =
          ∫ τ, d τ (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let J := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp
  let F (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) := f j t.val
  let G (j : ℕ) := PParabolic.FunctionSpaces.Internal.Evolution.smoothGelfandDualDerivative (b := b) (T := T) hp (f j)
  let K (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) := J (f j t.val)
  have hF (j) : MemLp (F j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (hf j).continuous p.q
  have hG (j) : MemLp (G j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    Wiener.Evolution.memLp_smoothGelfandDualDerivative hp (hf j)
  have hK (j) : MemLp (K j) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (J.continuous.comp (hf j).continuous) 2
  obtain ⟨U, hU⟩ := cauchySeq_tendsto_of_complete
    (PParabolic.FunctionSpaces.Internal.Evolution.cauchySeq_smoothGelfandPath_of_strong_approximation hp hbt hz hJz hd f hf hzlim hdlim hJlim)
  have hpoint (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : Tendsto (fun j => J (f j t.val)) atTop (𝓝 (U t)) :=
    (continuous_eval_const t).tendsto U |>.comp hU
  have hAE : (fun t => J (z t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] U.interior := by
    apply tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (fun j => (hK j).aestronglyMeasurable) hJz.aestronglyMeasurable hJlim)
    exact tendstoInMeasure_of_tendsto_ae (fun j => (hK j).aestronglyMeasurable)
      (Eventually.of_forall fun t => hpoint (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  have hpair := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd hz
  have hpairj (j) := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (hG j) (hF j)
  have hL1 := PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_norm_dual_pairing_sub_of_strong p hd hz hF hG hzlim hdlim
  refine ⟨U, ⟨hAE, hU, hpair, ?_⟩, ?_⟩
  · intro s t hst
    have hleft : Tendsto (fun j => (1 / 2 : ℝ) * ‖J (f j t.val)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖J (f j s.val)‖ ^ 2) atTop
        (𝓝 ((1 / 2 : ℝ) * ‖U t‖ ^ 2 - (1 / 2 : ℝ) * ‖U s‖ ^ 2)) :=
      (((hpoint t).norm.pow 2).const_mul (1 / 2 : ℝ)).sub
        (((hpoint s).norm.pow 2).const_mul (1 / 2 : ℝ))
    have hright := Wiener.Evolution.tendsto_slice_integral_of_integral_norm_sub hpairj hpair hL1 s t
    have he (j) := PParabolic.FunctionSpaces.Internal.Evolution.smooth_gelfand_energy_identity hp (hf j) s t hst
    exact tendsto_nhds_unique hleft
      (hright.congr' (Eventually.of_forall fun j => (he j).symm))
  · intro V hV
    exact PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt V U (hV.1.symm.trans hAE)

end Wiener.Evolution
end
