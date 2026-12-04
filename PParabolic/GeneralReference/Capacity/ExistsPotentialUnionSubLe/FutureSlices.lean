/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.ContinuationPotential
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.MaxObstacle
public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.GeneralReference.ObstaclePotential
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.ReferenceCylinder
import PParabolic.GeneralReference.Capacity.ExistsPotentialUnionSubLe.CommonHorizon
import PParabolic.GeneralReference.Capacity.ExistsPotentialUnionSubLe.CompactOuterLimit
import PParabolic.GeneralReference.Capacity.ExistsPotentialUnionSubLe.PenaltySmoothing
import PParabolic.GeneralReference.Capacity.ParabolicCapacityTopIndependent.Proof
import PParabolic.GeneralReference.Obstacle.ObstaclePotentialCharacterization
import Mathlib.Tactic

/-! Proof-specific simultaneous future-slice estimates for
`ExistsPotentialUnionSubLe`. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory Filter PParabolic.GeneralReference
open scoped Topology ENNReal

namespace PParabolic.Internal.TierC
namespace ExistsPotentialUnionSubLe

private theorem ae_all_future_of_finite_horizons
    {b a : ℝ} {P : ℝ → Prop}
    (hfinite : ∀ k : ℕ,
      ∀ᵐ t ∂volume.restrict (Ioo b (a + (k : ℝ) + 1)), P t) :
    ∀ᵐ t : {t : ℝ // b < t} ∂volume.comap (Subtype.val : {t : ℝ // b < t} → ℝ),
      P t.val := by
  have hambient : ∀ k : ℕ, ∀ᵐ t ∂volume,
      t ∈ Ioo b (a + (k : ℝ) + 1) → P t := by
    intro k
    exact (ae_restrict_iff' measurableSet_Ioo).mp (hfinite k)
  have hall : ∀ᵐ t ∂volume, ∀ k : ℕ,
      t ∈ Ioo b (a + (k : ℝ) + 1) → P t := ae_all_iff.2 hambient
  have hrestricted : ∀ᵐ t ∂volume.restrict (Ioi b), P t := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    filter_upwards [hall] with t ht hbt
    obtain ⟨k, hk⟩ := exists_nat_gt (t - a)
    have htk : t < a + (k : ℝ) + 1 := by
      have hk' : (t - a) < (k : ℝ) := hk
      have hks : (k : ℝ) < (k : ℝ) + 1 := by
        exact_mod_cast Nat.lt_succ_self k
      linarith
    exact ht k ⟨hbt, htk⟩
  exact (ae_restrict_iff_subtype measurableSet_Ioi).mp hrestricted

/-- The compact and continuous finite-horizon slice estimates extend to one almost-everywhere statement on the full future, keeping the original support capacity and actual spatial subtype measure. (manuscript, `thm:removal`) -/
theorem all_future_slices {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) :
    (∀ (d : GeneralReference.CapacityDatum n) (F : Set (Space n × ℝ))
      (hF : IsCompact F) (hFQ : F ⊆ GeneralReference.cylinder d.toReferenceCylinder)
      (tstar : ℝ), (∀ z ∈ F, z.2 ≤ tstar) →
      let dF : GeneralReference.CapacityDatum n :=
        { d with compactSet := F, isCompact := hF, subset := hFQ }
      let dU : GeneralReference.CapacityDatum n :=
        { d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ }
      let P := GeneralReference.continuationPotential hn p (Or.inr hp) d
      let V := GeneralReference.continuationPotential hn p (Or.inr hp) dU
      ∀ᵐ t ∂volume.comap (Subtype.val : {t : ℝ // d.bottom < t} → ℝ),
        let w := fun x : d.domain.carrier =>
          V ⟨(x.val, t.val), x.property, t.property⟩ -
          P ⟨(x.val, t.val), x.property, t.property⟩
        Integrable w (volume.comap (Subtype.val : d.domain.carrier → Space n)) ∧
        (∫ x, w x ∂volume.comap (Subtype.val : d.domain.carrier → Space n)) ≤
          (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal) ∧
    (∀ (Q : ReferenceCylinder n) (h : ℝ) (hh : 0 < h)
      (ψ φ : ObstacleDatum Q.domain Q.bottom)
      (_hψ : Continuous ψ.function) (_hφ : Continuous φ.function)
      (_hψh : ∀ z, ψ.function z ≤ h) (_hφh : ∀ z, φ.function z ≤ h)
      (F : Set (Space n × ℝ)) (hF : IsCompact F)
      (hFQ : F ⊆ cylinder Q) (_hφF : tsupport φ.function ⊆ F)
      (tstar : ℝ), (∀ z ∈ tsupport φ.function, z.2 ≤ tstar) →
      let dF : GeneralReference.CapacityDatum n :=
        { toReferenceCylinder := Q, height := h, height_pos := hh,
          compactSet := F, isCompact := hF, subset := hFQ }
      let P := GeneralReference.obstaclePotential hn p (Or.inr hp) Q.domain Q.bottom ψ
      let V := GeneralReference.obstaclePotential hn p (Or.inr hp) Q.domain Q.bottom
        (GeneralReference.maxObstacle ψ φ)
      ∀ᵐ t ∂volume.comap (Subtype.val : {t : ℝ // Q.bottom < t} → ℝ),
        let w := fun x : Q.domain.carrier =>
          V ⟨(x.val, t.val), x.property, t.property⟩ -
          P ⟨(x.val, t.val), x.property, t.property⟩
        Integrable w (volume.comap (Subtype.val : Q.domain.carrier → Space n)) ∧
        (∫ x, w x ∂volume.comap (Subtype.val : Q.domain.carrier → Space n)) ≤
          (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal) := by
  classical
  refine ⟨?_, ?_⟩
  · intro d F hF hFQ tstar hFtime dF dU P V
    let good : ℝ → Prop := fun t =>
      ∀ ht : d.bottom < t,
        let w := fun x : d.domain.carrier =>
          V ⟨(x.val, t), x.property, ht⟩ - P ⟨(x.val, t), x.property, ht⟩
        Integrable w (volume.comap (Subtype.val : d.domain.carrier → Space n)) ∧
          (∫ x, w x ∂volume.comap (Subtype.val : d.domain.carrier → Space n)) ≤
            (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal
    have hfinite : ∀ k : ℕ,
        ∀ᵐ t ∂volume.restrict (Ioo d.bottom (d.bottom + (k : ℝ) + 1)), good t := by
      intro k
      let T : ℝ := d.bottom + (k : ℝ) + 1
      have hT : d.bottom < T := by
        have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
        dsimp [T]
        linarith
      have hslices := compact_limit_slices hn p hp d F hF hFQ tstar hFtime T hT
      have hs' :
          ∀ᵐ t : {t : ℝ // t ∈ Ioo d.bottom T} ∂volume.comap (Subtype.val :
            {t : ℝ // t ∈ Ioo d.bottom T} → ℝ), good t.val := by
        filter_upwards [hslices] with t hslice
        intro ht
        have hEq : ht = t.property.1 := Subsingleton.elim _ _
        subst ht
        simpa [good, T, dF, dU, P, V] using hslice
      have hrestricted : ∀ᵐ t ∂volume.restrict (Ioo d.bottom T), good t :=
        (ae_restrict_iff_subtype measurableSet_Ioo).mpr hs'
      simpa [T] using hrestricted
    have hfuture := ae_all_future_of_finite_horizons
      (b := d.bottom) (a := d.bottom) hfinite
    filter_upwards [hfuture] with t ht
    exact ht t.property
  · intro Q h hh ψ φ _hψ _hφ _hψh _hφh F hF hFQ _hφF tstar htime dF P V
    obtain ⟨Q₀, _hQ₀D, hQ₀b, hQtop, _hψQ₀, _hφQ, _hφQ₀, _hmaxQ₀, _hallQ₀⟩ :=
        common_support_horizon Q ψ φ F hF hFQ _hφF
    let good : ℝ → Prop := fun t =>
      ∀ ht : Q.bottom < t,
        let w := fun x : Q.domain.carrier =>
          V ⟨(x.val, t), x.property, ht⟩ - P ⟨(x.val, t), x.property, ht⟩
        Integrable w (volume.comap (Subtype.val : Q.domain.carrier → Space n)) ∧
          (∫ x, w x ∂volume.comap (Subtype.val : Q.domain.carrier → Space n)) ≤
            (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal
    obtain ⟨_C, _hC, hsmooth⟩ := penalty_smoothing hn p hp
    have hfinite (k : ℕ) :
        ∀ᵐ t ∂volume.restrict (Ioo Q.bottom (Q₀.top + (k : ℝ) + 1)), good t := by
      let T : ℝ := Q₀.top + (k : ℝ) + 1
      have hT : Q.bottom < T := by
        have hbottomTop : Q.bottom < Q₀.top := by
          rw [← hQ₀b]
          exact Q₀.bottom_lt_top
        have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
        dsimp [T]
        linarith
      let Qk : ReferenceCylinder n :=
        { Q with top := T, bottom_lt_top := hT }
      have hQtopT : Q.top < T := by
        dsimp [T]
        have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
        linarith
      have hQ₀topT : Q₀.top < T := by
        dsimp [T]
        have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
        linarith
      have hFQk : F ⊆ cylinder Qk := by
        intro z hz
        have hzQ := hFQ hz
        refine ⟨hzQ.1, hzQ.2.1, ?_⟩
        dsimp [Qk]
        dsimp [cylinder] at hzQ ⊢
        exact lt_trans hzQ.2.2 hQtopT
      have hFQkt : F ⊆ spaceTimeCylinder Q.domain.carrier Q.bottom T := by
        intro z hz
        have hzQ := hFQ hz
        exact ⟨hzQ.1, hzQ.2.1, lt_trans hzQ.2.2 (lt_trans hQtop hQ₀topT)⟩
      have hcapTop :
          GeneralReference.parabolicCapacity hn p (Or.inr hp)
              { dF with top := T, bottom_lt_top := hT, subset := hFQk } =
            GeneralReference.parabolicCapacity hn p (Or.inr hp) dF := by
        exact parabolicCapacity_top_independent hn p (Or.inr hp) dF T hT (by
          simpa [dF] using hFQkt)
      have hdatum :
          ({ toReferenceCylinder := Qk, height := h, height_pos := hh, compactSet := F, isCompact := hF, subset := hFQk } : GeneralReference.CapacityDatum n) =
            { dF with top := T, bottom_lt_top := hT, subset := hFQk } := by
        rfl
      have hcapEq : GeneralReference.parabolicCapacity hn p (Or.inr hp)
          { toReferenceCylinder := Qk, height := h, height_pos := hh, compactSet := F, isCompact := hF, subset := hFQk } =
          GeneralReference.parabolicCapacity hn p (Or.inr hp) dF := by
        rw [hdatum]
        exact hcapTop
      obtain ⟨Uψ, Uχ, hcan, _hpoint, hforT⟩ :=
        hsmooth Qk h hh ψ φ _hψ _hφ _hψh _hφh F hF hFQk _hφF tstar htime
      have hslices := hforT T hT
      have hslicesSubtype :
          ∀ᵐ t : {t : ℝ // t ∈ Ioo Q.bottom T} ∂volume.comap (Subtype.val :
            {t : ℝ // t ∈ Ioo Q.bottom T} → ℝ),
          Integrable (fun x : Space n => Uχ (x, t.val) - Uψ (x, t.val))
              (volume.restrict Q.domain.carrier) ∧
            (∫ x in Q.domain.carrier, Uχ (x, t.val) - Uψ (x, t.val)) ≤
              (GeneralReference.parabolicCapacity hn p (Or.inr hp)
                { toReferenceCylinder := Qk, height := h, height_pos := hh,
                  compactSet := F, isCompact := hF, subset := hFQk }).toReal := by
        exact (ae_restrict_iff_subtype measurableSet_Ioo).mp hslices
      have hrepψ :
          (fun z : continuation Q.domain Q.bottom => Uψ z.val) =
            GeneralReference.obstaclePotential hn p (Or.inr hp) Q.domain Q.bottom ψ := by
        apply (GeneralReference.obstaclePotential_characterization hn p (Or.inr hp)
          Q.domain Q.bottom ψ _).mp
        intro z
        exact (hcan z).1
      have hrepχ :
          (fun z : continuation Q.domain Q.bottom => Uχ z.val) =
            GeneralReference.obstaclePotential hn p (Or.inr hp) Q.domain Q.bottom
              (GeneralReference.maxObstacle ψ φ) := by
        apply (GeneralReference.obstaclePotential_characterization hn p (Or.inr hp)
          Q.domain Q.bottom (GeneralReference.maxObstacle ψ φ) _).mp
        intro z
        exact (hcan z).2
      have hfiniteSubtype :
          ∀ᵐ t : {t : ℝ // t ∈ Ioo Q.bottom T} ∂volume.comap (Subtype.val :
            {t : ℝ // t ∈ Ioo Q.bottom T} → ℝ), good t.val := by
        filter_upwards [hslicesSubtype] with t ht
        rcases ht with ⟨htInt, htBound⟩
        have hbt : Q.bottom < t.val := t.property.1
        have hsourceInt : Integrable
            (fun x : Space n => Uχ (x, t.val) - Uψ (x, t.val))
            (volume.restrict Q.domain.carrier) := htInt
        have hsourceOn : IntegrableOn
            (fun x : Space n => Uχ (x, t.val) - Uψ (x, t.val))
            Q.domain.carrier volume := by
          simpa [IntegrableOn] using hsourceInt
        have hsourceSubtype : Integrable
            (fun x : Q.domain.carrier => Uχ (x.val, t.val) - Uψ (x.val, t.val))
            (volume.comap (Subtype.val : Q.domain.carrier → Space n)) :=
          (integrableOn_iff_comap_subtypeVal Q.domain.geometry.1.measurableSet).mp
            hsourceOn
        have hpointwise :
            (fun x : Q.domain.carrier =>
              V ⟨(x.val, t.val), x.property, hbt⟩ -
                P ⟨(x.val, t.val), x.property, hbt⟩) =
            (fun x : Q.domain.carrier => Uχ (x.val, t.val) - Uψ (x.val, t.val)) := by
          funext x
          dsimp [P, V]
          have hχ := congrFun hrepχ
            (⟨(x.val, t.val), x.property, hbt⟩ : continuation Q.domain Q.bottom)
          have hψ' := congrFun hrepψ
            (⟨(x.val, t.val), x.property, hbt⟩ : continuation Q.domain Q.bottom)
          rw [← hχ, ← hψ']
        have htargetInt := hsourceSubtype.congr
          (Eventually.of_forall fun x => (congrFun hpointwise x).symm)
        have hsourceIntegral :
            (∫ x : Q.domain.carrier,
              Uχ (x.val, t.val) - Uψ (x.val, t.val)
                ∂volume.comap (Subtype.val : Q.domain.carrier → Space n)) =
              ∫ x in Q.domain.carrier,
                Uχ (x, t.val) - Uψ (x, t.val) := by
          exact MeasureTheory.integral_subtype_comap Q.domain.geometry.1.measurableSet
            (fun x : Space n => Uχ (x, t.val) - Uψ (x, t.val))
        have htargetBound :
            (∫ x : Q.domain.carrier,
              V ⟨(x.val, t.val), x.property, hbt⟩ -
                P ⟨(x.val, t.val), x.property, hbt⟩
                ∂volume.comap (Subtype.val : Q.domain.carrier → Space n)) ≤
              (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal := by
          calc
            _ = ∫ x : Q.domain.carrier,
                Uχ (x.val, t.val) - Uψ (x.val, t.val)
                  ∂volume.comap (Subtype.val : Q.domain.carrier → Space n) := by
                    exact integral_congr_ae (Eventually.of_forall fun x => congrFun hpointwise x)
            _ = ∫ x in Q.domain.carrier, Uχ (x, t.val) - Uψ (x, t.val) :=
              hsourceIntegral
            _ ≤ (GeneralReference.parabolicCapacity hn p (Or.inr hp)
                { toReferenceCylinder := Qk, height := h, height_pos := hh,
                  compactSet := F, isCompact := hF, subset := hFQk }).toReal := by
              exact htBound
            _ = (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal :=
              congrArg ENNReal.toReal hcapEq
        have hgood : good t.val := by
          intro ht'
          have hEq : ht' = hbt := Subsingleton.elim _ _
          subst ht'
          simpa [good] using And.intro htargetInt htargetBound
        exact hgood
      have hfiniteRestricted :
          ∀ᵐ t ∂volume.restrict (Ioo Q.bottom T), good t :=
        (ae_restrict_iff_subtype measurableSet_Ioo).mpr hfiniteSubtype
      simpa [T] using hfiniteRestricted
    have hfuture := ae_all_future_of_finite_horizons
      (b := Q.bottom) (a := Q₀.top) hfinite
    filter_upwards [hfuture] with t ht
    exact ht t.property

end ExistsPotentialUnionSubLe
end PParabolic.Internal.TierC
