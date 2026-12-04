/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceEntropyGraphLimit
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.FixedLiftNormalizedDual
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.UpperPairing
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
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.srcpairNAG {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.srcpairNS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.srcpairCS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    CompleteSpace (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_entropy_fixed_cutoff_upper_pairing {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a T : ℝ} (hT : 0 < T) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a+T))
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T))
    (hU : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)] U.interior)
    (f0 : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf0 : MemLp f0 p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hweak : ∀ (v : PParabolic.MixedGraph p hD) (η : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Ioo a (a+T) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) v * η t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv η t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a (a+T) → F.toFun z ≤ k)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ N) :
    ∃ F₀ : PParabolic.Existence.Replacement.SmoothLifting D a (a+T),
      (∀ t ∈ Icc a (a+T), ∀ x ∈ frontier D, F₀.toFun (x,t) ≤ 0) ∧
      (∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc a (a+T) →
        F₀.toFun =ᶠ[𝓝 z] fun y => F.toFun y-k) ∧
      ∃ L Ld : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T),
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+T),
          (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => F₀.toFun (x,t.val)) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+T),
          (Ld t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            fun x => fderiv ℝ F₀.toFun (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∧
      ∃ q : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD,
        MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
        (∀ t, (q t).val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t)) ∧
      let f : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → StrongDual ℝ (PParabolic.MixedGraph p hD) := fun t =>
        f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) + PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t)
      let g0 := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)
      let q0 := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => q (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)
      let Z0 : PParabolic.FunctionSpaces.Evolution.HPath D 0 T :=
        ⟨fun t => (U+L) (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t),
          (U+L).continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
      MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
      MemLp g0 p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+T), s.val ≤ t.val → ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) s)) v =
          ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) (Z0 t) -
          PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) (Z0 s) =
            ∫ τ, g0 τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      ∀ ε δ ρ : ℝ, 0 < ε → 0 < δ → (hρ : 0 < ρ) →
    let Hρ := {h : ℝ // 0 < h ∧ h < ρ}
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
        ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          φ (x,a+t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q0 t).val.snd x)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
        ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          φ (x,a+t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ
            ((u (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)).val.snd x + F.toFun (x,a+t.val)-k)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
        ((w t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          φ (x,a+t.val) • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ((q0 t).val.snd x) • (q0 t).val.fst.val.snd x) +
            PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q0 t).val.snd x) • PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,a+t.val)) x) ∧
      ∃ R : Hρ → PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) → PParabolic.MixedGraph p hD,
        (∀ h, MemLp (R h) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))) ∧
        (∀ h, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ),
          ((R h t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
            φ (x,a+t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ
              (Z0 (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ h.property.1 h.property.2 t) x)) ∧
        Tendsto (fun h : Hρ => eLpNorm (R h - PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w) p.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)))
          (Filter.comap (fun h : Hρ => h.val) (nhdsWithin 0 (Ioi 0))) (𝓝 0) ∧
        Tendsto (fun h : Hρ => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ),
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) Z0 hρ h.property.1 h.property.2 t (R h t)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))
          (Filter.comap (fun h : Hρ => h.val) (nhdsWithin 0 (Ioi 0)))
          (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ),
            PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g0 t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w t)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))) := by
  have hsource := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_entropy_fixed_cutoff_limit hn hD hDb hT p F u hu U hU N hN k horder φ hφ hcφ hsφ
  obtain ⟨F₀,hbd,hnear,L,hL,q,hq,hqval,hfamilies⟩ := hsource
  have hdual := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_fixed_lift_normalized_dual_increment hn hD hDb hT p u hu U hU f0 hf0 hweak F₀ L hL
  obtain ⟨Ld,hLd,hf,hg,hinc,hinc0⟩ := hdual
  refine ⟨F₀,hbd,hnear,L,Ld,hL,hLd,q,hq,hqval,hf,hg,hinc,hinc0,?_⟩
  dsimp only
  intro ε δ ρ hε hδ hρ
  have htst := hfamilies ε δ ρ hε hδ hρ
  obtain ⟨w,hw,hwv,hworig,hwg,R,hR,hRv,hlim⟩ := htst
  let Hρ := {h : ℝ // 0 < h ∧ h < ρ}
  have ht : Tendsto (fun h : Hρ => h.val)
      (Filter.comap (fun h : Hρ => h.val) (nhdsWithin 0 (Ioi 0))) (𝓝 0) :=
    Filter.tendsto_comap.mono_right nhdsWithin_le_nhds
  have hp := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_upper_pairing_of_graph_convergence hT (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD)
    ⟨fun t => (U+L) (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t),
      (U+L).continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
    hg hinc0 hw hρ (fun h : Hρ => h.property.1) (fun h : Hρ => h.property.2) ht R hR hlim
  exact ⟨w,hw,hwv,hworig,hwg,R,hR,hRv,hlim,hp⟩

end Wiener.Resolutivity.Dirichlet
end
