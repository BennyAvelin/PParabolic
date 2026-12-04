/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.LocalCylinder
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set Filter MeasureTheory Wiener Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
open Classical

/-- The boundary estimates in the notation of the cylinder interface. -/
private theorem dd36_project_boundary_fields {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (Nbox : ℕ) (lo hi : Fin Nbox → PParabolic.Space n)
    (hboxes : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin Nbox × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    {a T : ℝ} (hT : 0 < T) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a+T))
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T))
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)] U.interior)
    (f0 : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf0 : MemLp f0 p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hweak : ∀ (v : PParabolic.MixedGraph p hD) (η : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Ioo a (a+T) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T),
        f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) v * η t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T),
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv η t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
    (uraw : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsolution : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a (a+T)) uraw)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a (a+T)) uraw G)
    (huident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      uraw (x,t.val) = (u t).val.snd x + F.toFun (x,t.val))
    (hGident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      ∀ i : Fin n, G (x,t.val) i = (u t).val.fst.val.snd x i +
        fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))
    (M : ℝ) (hM : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D a (a+T)), |uraw z| ≤ M)
    (Q : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q)
    (hQcompact : IsCompact (closure Q))
    (hQtime : closure Q ⊆ univ ×ˢ Ioo a (a+T)) (k : ℝ)
    (horder : ∀ z ∈ Q, z.1 ∈ frontier D → F.toFun z ≤ k) :
    PParabolic.IsWeakSubsolution p Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k) ∧
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k) ∧
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k)
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D uraw k G) ∧
    (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D uraw k G z =
        if z.1 ∈ D ∧ k < uraw z then G z else 0) ∧
    (∀ H : ℝ, PParabolic.IsWeakSupersolution p Q
      (fun z => H - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k z)) := by
  have h := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_boundary_truncation_parent_boundary hn hD hDb Nbox lo hi hboxes hfaces hDbox
    hT p F u hu U hUrep f0 hf0 hweak uraw G hsolution hG huident hGident M hM
    Q hQ hQcompact hQtime k horder
  have hv : (fun z : PParabolic.Space n × ℝ => D.indicator (fun x => max (uraw (x,z.2)-k) 0) z.1) =
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k := by
    funext z
    by_cases hz : z.1 ∈ D <;> simp only [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation, Set.indicator_apply, hz, if_true, if_false]
  have hg : (fun z : PParabolic.Space n × ℝ =>
      D.indicator (fun x => if k < uraw (x,z.2) then G (x,z.2) else 0) z.1) =
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D uraw k G := by
    funext z
    by_cases hz : z.1 ∈ D <;>
      simp only [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient, Set.indicator_apply, hz, if_true, if_false,
        true_and, false_and]
  rw [hv,hg] at h
  refine ⟨h.2.2.1,h.2.2.1.1,h.2.1,?_,?_⟩
  · filter_upwards with z
    rfl
  · intro H
    exact (h.2.2.2.2 H).2
/-- Transfer a Bochner L1 Lebesgue-time statement to the original sections. -/
private theorem dd34_raw_lebesgue_times_of_profile {n : ℕ} (K : Set (PParabolic.Space n))
    (c d : ℝ) (v : PParabolic.Space n × ℝ → ℝ) (V : ℝ → Lp ℝ 1 (volume.restrict K))
    (hsections : ∀ᵐ t ∂volume.restrict (Ioo c d),
      (V t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict K] fun x => v (x,t))
    (htimes : ∀ᵐ t ∂volume.restrict (Ioo c d),
      Tendsto (fun r : ℝ => (2*r)⁻¹ * ∫ s in Ioo (t-r) (t+r), ‖V s - V t‖)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0)) :
    ∀ᵐ t ∂volume.restrict (Ioo c d),
      Tendsto (fun r : ℝ => (2*r)⁻¹ * ∫ s in Ioo (t-r) (t+r),
        ∫ x in K, |v (x,s)-v (x,t)|) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  filter_upwards [hsections,htimes,ae_restrict_mem measurableSet_Ioo] with t ht htime htd
  have hmargin : 0 < min (t-c) (d-t) := lt_min (sub_pos.mpr htd.1) (sub_pos.mpr htd.2)
  have hsmall : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), r < min (t-c) (d-t) :=
    (eventually_lt_nhds hmargin).filter_mono nhdsWithin_le_nhds
  have heq : (fun r : ℝ => (2*r)⁻¹ * ∫ s in Ioo (t-r) (t+r),
      ‖V s - V t‖) =ᶠ[nhdsWithin 0 (Ioi 0)]
      (fun r : ℝ => (2*r)⁻¹ * ∫ s in Ioo (t-r) (t+r),
        ∫ x in K, |v (x,s)-v (x,t)|) := by
    filter_upwards [hsmall] with r hr
    have hsub : Ioo (t-r) (t+r) ⊆ Ioo c d := by
      intro s hs
      have hc := (lt_min_iff.mp hr).1
      have hd := (lt_min_iff.mp hr).2
      rcases hs with ⟨hs₁,hs₂⟩
      constructor <;> linarith
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hsections] with s hs
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (V s) (V t),hs,ht] with x hsubx hsx htx
    change ‖(V s - V t) x‖ = |v (x,s)-v (x,t)|
    rw [hsubx]
    simp only [Pi.sub_apply,hsx,htx,Real.norm_eq_abs]
  exact htime.congr' heq
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_parent_to_dd34_cylinder {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (Nbox : ℕ) (lo hi : Fin Nbox → PParabolic.Space n)
    (hboxes : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin Nbox × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    {a T : ℝ} (hT : 0 < T) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a+T))
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T))
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)] U.interior)
    (f0 : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf0 : MemLp f0 p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hweak : ∀ (v : PParabolic.MixedGraph p hD) (η : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Ioo a (a+T) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T),
        f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) v * η t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T),
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv η t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
    (uraw : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsolution : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a (a+T)) uraw)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a (a+T)) uraw G)
    (huident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      uraw (x,t.val) = (u t).val.snd x + F.toFun (x,t.val))
    (hGident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      ∀ i : Fin n, G (x,t.val) i = (u t).val.fst.val.snd x i +
        fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))
    (M : ℝ) (hM : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D a (a+T)), |uraw z| ≤ M)
    (Q : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q)
    (hQcompact : IsCompact (closure Q))
    (hQtime : closure Q ⊆ univ ×ˢ Ioo a (a+T)) (k : ℝ)
    (horder : ∀ z ∈ Q, z.1 ∈ frontier D → F.toFun z ≤ k) :
    PParabolic.IsWeakSubsolution p Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k) ∧
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k) ∧
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k)
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D uraw k G) ∧
    (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D uraw k G z =
        if z.1 ∈ D ∧ k < uraw z then G z else 0) ∧
    (∀ (x' : PParabolic.Space n) (r' c d : ℝ), 0 < r' → c < d →
      Metric.closedBall x' r' ×ˢ Icc c d ⊆ Q →
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo c d),
        Tendsto (fun h : ℝ => (2*h)⁻¹ * ∫ s in Ioo (t-h) (t+h),
          ∫ x in Metric.closedBall x' r',
            |PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k (x,s)-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k (x,t)|)
          (nhdsWithin 0 (Ioi 0)) (𝓝 0)) ∧
    (∀ H : ℝ, PParabolic.IsWeakSupersolution p Q (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k z)) := by
  have hfields := Wiener.Resolutivity.Dirichlet.dd36_project_boundary_fields hn hD hDb Nbox lo hi hboxes hfaces hDbox
    hT p F u hu U hUrep f0 hf0 hweak uraw G hsolution hG huident hGident M hM
    Q hQ hQcompact hQtime k horder
  have hparent := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_boundary_truncation_parent_boundary hn hD hDb Nbox lo hi hboxes hfaces hDbox
    hT p F u hu U hUrep f0 hf0 hweak uraw G hsolution hG huident hGident M hM
    Q hQ hQcompact hQtime k horder
  have hv : (fun z : PParabolic.Space n × ℝ => D.indicator (fun x => max (uraw (x,z.2)-k) 0) z.1) =
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k := by
    funext z
    by_cases hz : z.1 ∈ D <;> simp only [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation, Set.indicator_apply, hz, if_true, if_false]
  rw [hv] at hparent
  refine ⟨hfields.1,hfields.2.1,hfields.2.2.1,hfields.2.2.2.1,?_,hfields.2.2.2.2⟩
  intro x' r' c d _hr hcd hKQ
  obtain ⟨_,V,_hV,hsections,htimes⟩ := hparent.2.2.2.1
    (Metric.closedBall x' r') (isCompact_closedBall x' r') c d hcd hKQ
  exact Wiener.Resolutivity.Dirichlet.dd34_raw_lebesgue_times_of_profile (Metric.closedBall x' r') c d
    (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k) V hsections htimes
end Wiener.Resolutivity.Dirichlet
