/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Truncation.Localization
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Order
end Wiener.Replacement.Order


/-! Actual positive parts and level-set locality in the full local Sobolev space. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped ENNReal ContDiff
namespace Wiener.Replacement.Order
open SobolevTruncation

/-- Full local Sobolev positive part, with the strict physical gradient. -/
def _root_.PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q) : PParabolic.FunctionSpaces.W1pFunction D p.q where
  toFun := fun x => max (u.toFun x) 0
  grad := fun x i => if 0 < u.toFun x then u.grad x i else 0
  memLp := by
    simpa only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart, sub_zero, neg_zero, max_self] using
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_centeredPositivePart u.memLp 0
  gradMemLp := fun i => PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient u.memLp.1 (u.gradMemLp i) 0
  hasWeakGradient := PParabolic.FunctionSpaces.Internal.Replacement.Order.local_positivePart_weakGradient p ho u

/-- Local weak gradients vanish on the zero level. This is derived from
the two strict positive-part chain rules and distributional uniqueness. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Replacement.Order.local_gradient_zero_on_zero {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.HilbertVec n}
    (hu : MemLp u p.q (volume.restrict D)) (hg : MemLp g p.q (volume.restrict D))
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn D u (fun x => (g x).toVec)) :
    ∀ᵐ x ∂volume.restrict D, u x = 0 → g x = 0 := by
  let a : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := u
      grad := fun x => (g x).toVec
      memLp := hu
      gradMemLp := fun i => hg.eval_piLp i
      hasWeakGradient := hw }
  let na : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := fun x => -u x
      grad := fun x i => -g x i
      memLp := hu.neg
      gradMemLp := fun i => (hg.eval_piLp i).neg
      hasWeakGradient := by
        simpa only [neg_one_smul] using PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1 : ℝ) hw }
  let ap := PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p p ho a
  let an := PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p p ho na
  have han : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => -an.toFun x) (fun x i => -an.grad x i) := by
    simpa only [neg_one_smul] using PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1 : ℝ) an.hasWeakGradient
  have hs := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp ho p ap.memLp an.memLp.neg
    ap.gradMemLp (fun i => (an.gradMemLp i).neg) ap.hasWeakGradient han
  have hidentity (t : ℝ) : max t 0 + -max (-t) 0 = t := by
    rcases le_total 0 t with ht | ht
    · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), neg_zero, add_zero]
    · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_add, neg_neg]
  have hs' : PParabolic.FunctionSpaces.HasWeakGradientOn D u (fun x i => ap.grad x i + -an.grad x i) := by
    simpa only [ap, an, PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p, a, na, Pi.neg_apply, hidentity] using hs
  have heq := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p ho (fun i => hg.eval_piLp i)
    (fun i => (ap.gradMemLp i).add (an.gradMemLp i).neg) hw hs'
  have hall := Filter.eventually_all.mpr heq
  filter_upwards [hall] with x hx hzero
  apply PiLp.ext
  intro i
  have hi := hx i
  simpa only [ap, an, PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p, a, na, Pi.add_apply, Pi.neg_apply, hzero, lt_self_iff_false,
    neg_zero, ite_false, add_zero, PParabolic.HilbertVec.toVec, PiLp.zero_apply] using hi

private theorem tendsto_levelGradient_zero_point {α X : Type*} [NormedAddCommGroup X]
    {us : ℕ → α → ℝ} {u : α → ℝ} {g : α → X} (x : α)
    (hu : Tendsto (fun k => us k x) atTop (𝓝 (u x)))
    (hz : u x = 0 → g x = 0) :
    Tendsto (fun k => PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (us k) g x) atTop (𝓝 (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 u g x)) := by
  by_cases heq : u x = 0
  · simp only [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, indicator_apply, hz heq, ite_self]
    exact tendsto_const_nhds
  · rcases lt_or_gt_of_ne heq with hlt | hgt
    · have hev := hu.eventually (gt_mem_nhds hlt)
      have hlim : PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 u g x = 0 :=
        indicator_of_notMem (show x ∉ {y | 0 < u y} from not_lt.mpr hlt.le) g
      rw [hlim]
      apply tendsto_const_nhds.congr'
      filter_upwards [hev] with k hk
      exact (indicator_of_notMem (show x ∉ {y | 0 < us k y} from not_lt.mpr hk.le) g).symm
    · have hev := hu.eventually (lt_mem_nhds hgt)
      have hlim : PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 u g x = g x :=
        indicator_of_mem (show x ∈ {y | 0 < u y} from hgt) g
      rw [hlim]
      apply tendsto_const_nhds.congr'
      filter_upwards [hev] with k hk
      exact (indicator_of_mem (show x ∈ {y | 0 < us k y} from hk) g).symm

/-- Strong local Sobolev convergence preserves the physical positive-part
gradient along a.e. value convergence. The exceptional zero level is handled
by the internally proved local weak-gradient locality theorem. -/
private theorem local_levelGradient_tendsto_of_ae {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.HilbertVec n}
    (hu : MemLp u p.q (volume.restrict D)) (hg : MemLp g p.q (volume.restrict D))
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn D u (fun x => (g x).toVec))
    {us : ℕ → PParabolic.Space n → ℝ} {gs : ℕ → PParabolic.Space n → PParabolic.HilbertVec n}
    (hus : ∀ k, AEStronglyMeasurable (us k) (volume.restrict D))
    (hgs : ∀ k, AEStronglyMeasurable (gs k) (volume.restrict D))
    (hvalue : ∀ᵐ x ∂volume.restrict D, Tendsto (fun k => us k x) atTop (𝓝 (u x)))
    (hgradient : Tendsto (fun k => eLpNorm (fun x => gs k x - g x) p.q
      (volume.restrict D)) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm
      (fun x => PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (us k) (gs k) x - PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 u g x)
      p.q (volume.restrict D)) atTop (𝓝 0) := by
  have hz := PParabolic.FunctionSpaces.Internal.Replacement.Order.local_gradient_zero_on_zero p ho hu hg hw
  let B : ℕ → PParabolic.Space n → PParabolic.HilbertVec n := fun k => PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (us k) g
  let target := PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 u g
  have hBm (k : ℕ) : MemLp (B k) p.q (volume.restrict D) :=
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient (hus k) hg 0
  have htm : MemLp target p.q (volume.restrict D) := PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient hu.1 hg 0
  have hBlim : Tendsto (fun k => eLpNorm (fun x => B k x - target x) p.q
      (volume.restrict D)) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
      (fun k => (hBm k).1) htm hg
    · intro k
      exact Eventually.of_forall fun x => norm_indicator_le_norm_self _ _
    · filter_upwards [hvalue, hz] with x hx hzx
      exact tendsto_levelGradient_zero_point x hx hzx
  let A : ℕ → PParabolic.Space n → PParabolic.HilbertVec n := fun k =>
    PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (us k) (fun x => gs k x - g x)
  have hAlim : Tendsto (fun k => eLpNorm (A k) p.q (volume.restrict D)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgradient
      (fun _ => zero_le) (fun k => PParabolic.FunctionSpaces.Internal.SobolevTruncation.eLpNorm_levelGradient_le 0 (us k) _)
  have hsplit (k : ℕ) :
      (fun x => PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (us k) (gs k) x - target x) =
      fun x => A k x + (B k x - target x) := by
    funext x
    dsimp only [A, B, PParabolic.FunctionSpaces.SobolevTruncation.levelGradient]
    by_cases hx : 0 < us k x <;>
      simp only [indicator_apply, mem_ofPred_eq, hx, ite_true, ite_false,
        zero_add, sub_add_sub_cancel, zero_sub]
  have hbound (k : ℕ) : eLpNorm
      (fun x => PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (us k) (gs k) x - target x) p.q (volume.restrict D) ≤
      eLpNorm (A k) p.q (volume.restrict D) +
        eLpNorm (fun x => B k x - target x) p.q (volume.restrict D) := by
    rw [hsplit k]
    exact eLpNorm_add_le
      (((hgs k).sub hg.1).indicator₀
        ((hus k).aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi))
      ((hBm k).1.sub htm.1) Fact.out
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using hAlim.add hBlim) (fun _ => zero_le) hbound

/-- Strong local Sobolev convergence preserves actual positive parts and their
gradients. No uniform state cap is imposed on the approximating profiles. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Replacement.Order.local_positivePart_tendsto {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.HilbertVec n}
    (hu : MemLp u p.q (volume.restrict D)) (hg : MemLp g p.q (volume.restrict D))
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn D u (fun x => (g x).toVec))
    {us : ℕ → PParabolic.Space n → ℝ} {gs : ℕ → PParabolic.Space n → PParabolic.HilbertVec n}
    (hus : ∀ k, AEStronglyMeasurable (us k) (volume.restrict D))
    (hgs : ∀ k, AEStronglyMeasurable (gs k) (volume.restrict D))
    (hvalue : Tendsto (fun k => eLpNorm (fun x => us k x - u x) p.q
      (volume.restrict D)) atTop (𝓝 0))
    (hgradient : Tendsto (fun k => eLpNorm (fun x => gs k x - g x) p.q
      (volume.restrict D)) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => max (us k x) 0 - max (u x) 0)
      p.q (volume.restrict D)) atTop (𝓝 0) ∧
    Tendsto (fun k => eLpNorm
      (fun x => PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (us k) (gs k) x - PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 u g x)
      p.q (volume.restrict D)) atTop (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvalue (fun _ => zero_le)
    intro k
    simpa only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart, sub_zero, neg_zero, max_self] using
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.eLpNorm_centeredPositivePart_sub_le (μ := volume.restrict D) 0 (us k) u
  · apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, hms, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
      (ENNReal.ofReal_pos.mpr p.pos).ne' (fun k => hus (ns k)) hu.1
      (hvalue.comp hns)).exists_seq_tendsto_ae
    exact ⟨ms, Wiener.Replacement.Order.local_levelGradient_tendsto_of_ae p ho hu hg hw
      (fun k => hus (ns (ms k))) (fun k => hgs (ns (ms k))) hae
      (hgradient.comp (hns.comp hms.tendsto_atTop))⟩

end Wiener.Replacement.Order
