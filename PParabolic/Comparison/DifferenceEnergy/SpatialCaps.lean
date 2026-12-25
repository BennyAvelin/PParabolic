/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.CompactCaps
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- Actual W10 data produce compact nonnegative caps in both original value L2 and gradient Lp. -/
theorem _root_.PParabolic.Comparison.Internal.exists_w10p_compact_mixed_caps {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (hu2 : MemLp u.toFun 2 (volume.restrict D))
    (hu0 : ∀ᵐ x ∂volume.restrict D, 0 ≤ u x) :
    ∃ c : ℕ → PParabolic.FunctionSpaces.W1pFunction D p.q, ∃ K : ℕ → Set (PParabolic.Space n),
      (∀ k, IsCompact (K k) ∧ K k ⊆ D ∧
        Function.support (c k).toFun ⊆ K k ∧
        MemLp (c k).toFun 2 (volume.restrict D) ∧ ∀ x, 0 ≤ c k x) ∧
      Tendsto (fun k => eLpNorm (fun x => c k x-u x) 2 (volume.restrict D)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => c k x-u x) p.q (volume.restrict D)) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun k => eLpNorm
        (fun x => (c k).grad x i-u.grad x i) p.q (volume.restrict D)) atTop (𝓝 0)) := by
  let a : ℕ → PParabolic.FunctionSpaces.W1pFunction D p.q := fun k =>
    { toFun := u.approx k
      grad := fun x i => fderiv ℝ (u.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i)
      memLp := ((u.approx_smooth k).continuous.memLp_of_hasCompactSupport
        (u.approx_hasCompactSupport k)).restrict D
      gradMemLp := fun i => (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (u.approx_smooth k)
        (u.approx_hasCompactSupport k)).eval_piLp i
      hasWeakGradient := PParabolic.FunctionSpaces.Internal.hasWeakGradientOn_supportedSmooth (u.approx_smooth k)
        (u.approx_hasCompactSupport k) (u.approx_support_subset k) }
  let up := PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p p hD u.toW1pFunction
  let v := fun k => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p p hD (a k)
  let gu := fun x => PParabolic.HilbertVec.ofVec (u.grad x)
  let ga := fun k x => PParabolic.HilbertVec.ofVec ((a k).grad x)
  have hgu : MemLp gu p.q (volume.restrict D) := MemLp.of_eval_piLp u.gradMemLp
  have hga (k : ℕ) : MemLp (ga k) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp (a k).gradMemLp
  have hag : Tendsto (fun k => eLpNorm (fun x => ga k x-gu x)
      p.q (volume.restrict D)) atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
      (fun k => ((hga k).sub hgu).aestronglyMeasurable) u.tendsto_approx_grad
  have ht := PParabolic.FunctionSpaces.Internal.Replacement.Order.local_positivePart_tendsto p hD u.memLp hgu
    u.hasWeakGradient (fun k => (a k).memLp.aestronglyMeasurable) (fun k => (hga k).aestronglyMeasurable)
    u.tendsto_approx hag
  have hvgrad (k : ℕ) (x : PParabolic.Space n) : PParabolic.HilbertVec.ofVec ((v k).grad x) =
      PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (u.approx k) (ga k) x := by
    apply PiLp.ext
    intro i
    by_cases hx : 0 < u.approx k x <;>
      simp only [v,a,PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p,PParabolic.FunctionSpaces.SobolevTruncation.levelGradient,
        indicator_apply,mem_ofPred_eq,hx,ite_true,ite_false,PiLp.zero_apply]
    rfl
  have hupgrad (x : PParabolic.Space n) : PParabolic.HilbertVec.ofVec (up.grad x) =
      PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 u.toFun gu x := by
    apply PiLp.ext
    intro i
    by_cases hx : 0 < u x <;>
      simp only [up,PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p,PParabolic.FunctionSpaces.SobolevTruncation.levelGradient,
        indicator_apply,mem_ofPred_eq,hx,ite_true,ite_false,PiLp.zero_apply]
    rfl
  have hvg : Tendsto (fun k => eLpNorm
      (fun x => PParabolic.HilbertVec.ofVec ((v k).grad x)-PParabolic.HilbertVec.ofVec (up.grad x))
        p.q (volume.restrict D)) atTop (𝓝 0) := by
    simpa only [hvgrad,hupgrad] using ht.2
  have heqv : up.toFun =ᵐ[volume.restrict D] u.toFun :=
    hu0.mono fun x hx => max_eq_left hx
  have hupweak : PParabolic.FunctionSpaces.HasWeakGradientOn D u.toFun up.grad :=
    (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := up.hasWeakGradient) heqv (fun _ => EventuallyEq.rfl))
  have heqg := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p hD u.gradMemLp up.gradMemLp
    u.hasWeakGradient hupweak
  let c : ℕ → PParabolic.FunctionSpaces.W1pFunction D p.q := fun k =>
    { toFun := fun x => min (up x) (v k x)
      grad := fun x i => up.grad x i - if 0 < up x-v k x then up.grad x i-(v k).grad x i else 0
      memLp := up.memLp.mono'
        (up.memLp.aestronglyMeasurable.inf (v k).memLp.aestronglyMeasurable) (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          rw [abs_of_nonneg (le_min (le_max_right _ _) (le_max_right _ _))]
          exact min_le_left _ _)
      gradMemLp := fun i => (up.gradMemLp i).sub
        (PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient
          (up.memLp.aestronglyMeasurable.sub (v k).memLp.aestronglyMeasurable) ((up.gradMemLp i).sub ((v k).gradMemLp i)) 0)
      hasWeakGradient := PParabolic.Comparison.Internal.min_weakGradient p D hD up (v k) }
  obtain ⟨σ,hσ,_,hcK,hL2⟩ := PParabolic.Comparison.Internal.exists_w10p_compact_caps_L2 p u hu2 hu0
  refine ⟨fun k => c (σ k),fun k => tsupport (u.approx (σ k)),?_,?_,?_,?_⟩
  · intro k
    refine ⟨(u.approx_hasCompactSupport _),u.approx_support_subset _,
      PParabolic.Comparison.Internal.compact_caps_support_subset _ _,?_,?_⟩
    · apply hu2.mono' (c (σ k)).memLp.aestronglyMeasurable
      filter_upwards [hu0] with x hx
      change ‖min (max (u x) 0) (max (u.approx (σ k) x) 0)‖ ≤ u x
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (le_max_right _ _) (le_max_right _ _))]
      exact (min_le_left _ _).trans_eq (max_eq_left hx)
    · intro x
      exact le_min (le_max_right _ _) (le_max_right _ _)
  · exact hL2
  · have hposv : Tendsto (fun k => eLpNorm (fun x => v k x-up x)
        p.q (volume.restrict D)) atTop (𝓝 0) := ht.1
    have hcapv : Tendsto (fun k => eLpNorm (fun x => c (σ k) x-up x)
        p.q (volume.restrict D)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hposv.comp hσ.tendsto_atTop) (fun _ => zero_le)
      intro k
      apply eLpNorm_mono (((c (σ k)).memLp.sub up.memLp).aestronglyMeasurable)
      intro x
      change ‖min (up x) (v (σ k) x)-up x‖ ≤ ‖v (σ k) x-up x‖
      by_cases hvx : v (σ k) x ≤ up x
      · rw [min_eq_right hvx]
      · rw [min_eq_left (le_of_not_ge hvx),sub_self,norm_zero]
        exact norm_nonneg _
    apply hcapv.congr
    intro k
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub heqv)
  · intro i
    have hcg := (PParabolic.Comparison.Internal.min_gradient_tendsto p up v hvg).comp hσ.tendsto_atTop
    have hci : Tendsto (fun k => eLpNorm
        (fun x => (c (σ k)).grad x i-up.grad x i) p.q (volume.restrict D)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcg
        (fun _ => zero_le) (fun k => eLpNorm_mono
          (((c (σ k)).gradMemLp i).sub (up.gradMemLp i)).aestronglyMeasurable (fun x =>
          PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec ((c (σ k)).grad x)-PParabolic.HilbertVec.ofVec (up.grad x)) i))
    apply hci.congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [heqg i] with x hx
    rw [hx]
end Wiener
