/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SmoothEntropyIdentifiedLimit
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.NormalizedPositive
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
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
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.srcNAG {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.srcNS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.srcCS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    CompleteSpace (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

/-- The source lift and positive graph are chosen once, and the fixed-cutoff
entropy tests converge strongly to the lower test for every admissible step. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_entropy_fixed_cutoff_limit {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a T : ℝ} (hT : 0 < T) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a+T))
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T))
    (hU : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)] U.interior)
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a (a+T) → F.toFun z ≤ k)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ N) :
    ∃ F₀ : PParabolic.Existence.Replacement.SmoothLifting D a (a+T),
      (∀ t ∈ Icc a (a+T), ∀ x ∈ frontier D, F₀.toFun (x,t) ≤ 0) ∧
      (∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc a (a+T) →
        F₀.toFun =ᶠ[𝓝 z] fun y => F.toFun y-k) ∧
      ∃ L : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T),
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+T),
          (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => F₀.toFun (x,t.val)) ∧
      ∃ q : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD,
        MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
        (∀ t, (q t).val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t)) ∧
      let q0 := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => q (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)
      let Z0 : PParabolic.FunctionSpaces.Evolution.HPath D 0 T :=
        ⟨fun t => (U+L) (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t),
          (U+L).continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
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
          (Filter.comap (fun h : Hρ => h.val) (nhdsWithin 0 (Ioi 0))) (𝓝 0) := by
  have hdata := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_local_ordered_positive_graph hn hD hDb (lt_add_of_pos_right a hT)
    p F u hu N hN k horder φ hcφ hsφ
  obtain ⟨F₀,hbd,hnear,L,hL,q,hq,hqval⟩ := hdata
  have hnormalized := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_normalized_positive_graph p hD u U L hU q hq hqval
  obtain ⟨hq0,hshare⟩ := hnormalized
  let ψ : PParabolic.Space n × ℝ → ℝ := fun z => φ (z.1,a+z.2)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd))
  have hcψ : HasCompactSupport ψ := by
    have ht := hcφ.comp_homeomorph (Homeomorph.addRight ((0,a) : PParabolic.Space n × ℝ))
    have he : ψ = φ ∘ (Homeomorph.addRight ((0,a) : PParabolic.Space n × ℝ)) := by
      funext z
      change φ (z.1,a+z.2) = φ (z+(0,a))
      congr 1
      apply Prod.ext <;> simp [add_comm]
    rw [he]
    exact ht
  refine ⟨F₀,hbd,hnear,L,hL,q,hq,hqval,?_⟩
  dsimp only
  intro ε δ ρ hε hδ hρ
  have htests := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_smooth_entropy_identified_fixed_cutoff_limit p hD hDb hρ hε hδ
    (fun t => q (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)) hq0
    ⟨fun t => (U+L) (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t),
      (U+L).continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
    hshare ψ hψ hcψ
  obtain ⟨w,hw,hwv,hwg,R,hR,hRv,hlim⟩ := htests
  refine ⟨w,hw,by simpa only [ψ] using hwv,?_,by simpa only [ψ] using hwg,R,hR,?_,hlim⟩
  · filter_upwards [hwv] with t ht
    let st := PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t
    have hl := hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed st)
    have hp := Lp.coeFn_posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u st) + L.interior st)
    have hadd := Lp.coeFn_add (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u st)) (L.interior st)
    filter_upwards [ht,hl,hp,hadd,ae_restrict_mem hD.measurableSet] with x hx hlx hpx hax hxD
    change (w t).val.snd x = φ (x,a+t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ
      ((u st).val.snd x + F.toFun (x,a+t.val)-k)
    rw [hx]
    by_cases hφx : φ (x,a+t.val) = 0
    · simp [ψ,hφx]
    · have hsupport : (x,a+t.val) ∈ tsupport φ := subset_tsupport φ hφx
      have htime : a+t.val ∈ Icc a (a+T) := by
        have hs := st.property
        change a < a+t.val ∧ a+t.val < a+T at hs
        exact ⟨hs.1.le,hs.2.le⟩
      have heq := (hnear (x,a+t.val) hsupport ⟨subset_closure hxD,htime⟩).self_of_nhds
      have hqpoint : (q st).val.snd x = max ((u st).val.snd x + F.toFun (x,a+t.val)-k) 0 := by
        rw [hqval st, hpx, hax]
        change max ((u st).val.snd x + (L (PParabolic.FunctionSpaces.Evolution.Time.toClosed st) : PParabolic.FunctionSpaces.ValueLp D) x) 0 = _
        rw [hlx]
        change max ((u st).val.snd x + F₀.toFun (x,a+t.val)) 0 = _
        rw [heq]
        congr 1
        ring
      have hzero (r : ℝ) : PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (max r 0) = PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r := by
        by_cases hr : 0 ≤ r
        · rw [max_eq_left hr]
        · have hz := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).2.2.1
          rw [max_eq_right (le_of_not_ge hr),hz 0 le_rfl,hz r (le_of_not_ge hr)]
      change φ (x,a+t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q st).val.snd x) = _
      rw [hqpoint,hzero]
  · intro h
    simpa only [ψ] using hRv h

end Wiener.Resolutivity.Dirichlet
end
