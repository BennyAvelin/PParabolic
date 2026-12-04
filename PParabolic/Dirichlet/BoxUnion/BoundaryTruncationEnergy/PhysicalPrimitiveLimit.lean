/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.NestedPrimitiveLimit
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.PhysicalPrimitive
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Smooth source primitives converge in the literal physical-time integral. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_physical_primitive_limit {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a T : ℝ}
    (F F₀ : PParabolic.Existence.Replacement.SmoothLifting D a (a+T)) (k : ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD)
    (U L : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T))
    (hU : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)] U.interior)
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+T), (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => F₀.toFun (x,t.val))
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (hnear : ∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc a (a+T) →
      F₀.toFun =ᶠ[𝓝 z] fun y => F.toFun y-k)
    {ε : ℝ} (hε : 0 < ε) :
    let J := fun (h : ℝ → ℝ) (t : PParabolic.FunctionSpaces.Evolution.Time a (a+T)) => ∫ x in D,
      (∫ r in (0 : ℝ)..((u t).val.snd x + F.toFun (x,t.val)-k), h r) *
        fderiv ℝ φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))
    Integrable (J (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
    (∀ δ : ℝ, 0 < δ → Integrable (J (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))) ∧
    Tendsto (fun δ : ℝ => ∫ t, J (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ t, J (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))) := by
  let dtφ : PParabolic.Space n × ℝ → ℝ := fun z => fderiv ℝ φ z ((0 : PParabolic.Space n),(1 : ℝ))
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hc : Continuous dtφ := (hφ1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hs : HasCompactSupport dtφ := hcφ.fderiv_apply ℝ ((0 : PParabolic.Space n),(1 : ℝ))
  obtain ⟨C,hC⟩ := hc.norm.bddAbove_range_of_hasCompactSupport hs.norm
  let weight : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a+T) → ℝ := fun y => dtφ (y.1,y.2.val)
  have hw : Measurable weight := (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).measurable
  have hbound : ∀ y, ‖weight y‖ ≤ max C 0 := fun y => le_trans (hC ⟨(y.1,y.2.val), rfl⟩) (le_max_left _ _)
  have hlim := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_nested_entropy_primitive_limit hDb (U+L) weight (max C 0) (le_max_right _ _) hw hbound hε
  let J : (ℝ → ℝ) → PParabolic.FunctionSpaces.Evolution.Time a (a+T) → ℝ := fun h t => ∫ x in D,
    (∫ r in (0 : ℝ)..((u t).val.snd x + F.toFun (x,t.val)-k), h r) * dtφ (x,t.val)
  let K : (ℝ → ℝ) → PParabolic.FunctionSpaces.Evolution.Time a (a+T) → ℝ := fun h t => ∫ x in D,
    weight (x,t) * (∫ r in (0 : ℝ)..((U+L).interior t x), h r)
  have heq (h : ℝ → ℝ) : K h =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)] J h := by
    filter_upwards [hU] with t ht
    have hl := hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    have ha := Lp.coeFn_add (U.interior t) (L.interior t)
    have hu : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) = U.interior t := ht
    apply integral_congr_ae
    filter_upwards [hl,ha,ae_restrict_mem hD.measurableSet] with x hlx hax hxD
    by_cases hz : dtφ (x,t.val) = 0
    · simp [weight,hz]
    · have hsup : (x,t.val) ∈ tsupport φ :=
        (tsupport_fderiv_apply_subset ℝ ((0 : PParabolic.Space n),(1 : ℝ))) (subset_tsupport _ hz)
      have he := (hnear (x,t.val) hsup ⟨subset_closure hxD,⟨t.property.1.le,t.property.2.le⟩⟩).self_of_nhds
      have hv : ((U+L).interior t : PParabolic.Space n → ℝ) x = (u t).val.snd x + F.toFun (x,t.val)-k := by
        change ((U.interior t + L.interior t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x = _
        rw [hax]
        change (U.interior t : PParabolic.Space n → ℝ) x + (L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.FunctionSpaces.ValueLp D) x = _
        rw [← hu,hlx]
        change (u t).val.snd x + F₀.toFun (x,t.val) = _
        rw [he]
        ring
      simp only [weight,hv, mul_comm]
  refine ⟨hlim.1.congr (heq _), fun δ hδ => (hlim.2.1 δ hδ).congr (heq _), ?_⟩
  have hchange (h : ℝ → ℝ) : (∫ t, K h t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) =
      ∫ t, J h t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T) := integral_congr_ae (heq h)
  rw [← hchange (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε)]
  apply hlim.2.2.congr'
  filter_upwards with δ
  exact hchange _
end Wiener.Resolutivity.Dirichlet
end
