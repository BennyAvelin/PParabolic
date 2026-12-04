/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.Capacity.CapacitaryMeasureCharacterization
public import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization
public import PParabolic.GeneralReference.Obstacle.ObstaclePotentialCharacterization
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.ContinuationPotential
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.MaxObstacle
public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.GeneralReference.ObstaclePotential
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.ReferenceCylinder
public import PParabolic.GeneralReference.Capacity.ExistsPotentialUnionSubLe.FutureSlices
public import PParabolic.GeneralReference.Capacity.ExistsPotentialUnionSubLe.CompactOuterLimit
public import PParabolic.GeneralReference.Capacity.ExistsPotentialUnionSubLe.PenaltySmoothing
public import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory Filter PParabolic.GeneralReference
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC

private theorem c8_balayage_mono {n : ℕ} (p : Exponent)
    (D : ReferenceDomain n) (b : ℝ) (ψ φ : GeneralReference.ObstacleDatum D b)
    (hψφ : ∀ y, ψ.function y ≤ φ.function y) :
    ∀ z : GeneralReference.continuation D b,
      GeneralReference.balayage p D b ψ z ≤ GeneralReference.balayage p D b φ z := by
  intro z
  unfold GeneralReference.balayage Analysis.Comparison.lowerRegularization
    Analysis.Internal.Comparison.ballInfimum
  apply iSup_mono
  intro ρ
  apply iInf_mono
  intro y
  dsimp [Supersolutions.Comparison.pointwiseReduction,
    Supersolutions.Comparison.pointwiseMajorants]
  apply le_iInf
  intro v
  have hv : v.val ∈ Supersolutions.Comparison.pointwiseMajorants p
      (GeneralReference.continuation D b) ψ.function := by
    rcases v.property with ⟨hv, hmajor⟩
    refine ⟨hv, ?_⟩
    intro x hx
    exact ⟨(hmajor x hx).1,
      (EReal.coe_le_coe_iff.mpr (hψφ x)).trans (hmajor x hx).2⟩
  exact iInf_le_of_le ⟨v.val, hv⟩ le_rfl

private theorem c8_obstacleDatum_ext {n : ℕ} {D : ReferenceDomain n} {b : ℝ}
    (ψ φ : GeneralReference.ObstacleDatum D b) (h : ψ.function = φ.function) : ψ = φ := by
  cases ψ
  cases φ
  simp_all

private theorem c8_decay_factor_nonneg {n : ℕ}
    (p : Exponent) (cap : ℝ≥0∞) (s : ℝ) (hs : 0 < s) :
    0 ≤ cap.toReal ^ (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
      s ^ (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)) := by
  exact mul_nonneg
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    (Real.rpow_nonneg hs.le _)

/-- The compact limit and all-future slice results combine with the continuous obstacle smoothing estimate, enlarging only the decay constant. -/
theorem exists_potential_union_sub_le
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    --  compact obstacles, continued beyond the displayed finite top.
    (∀ (d : GeneralReference.CapacityDatum n) (F : Set (Space n × ℝ))
      (hF : IsCompact F) (hFQ : F ⊆ GeneralReference.cylinder d.toReferenceCylinder)
      (tstar : ℝ), (∀ z ∈ F, z.2 ≤ tstar) →
      let dF : GeneralReference.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
      let dU : GeneralReference.CapacityDatum n :=
        {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF,
                subset := union_subset d.subset hFQ}
      let P := GeneralReference.continuationPotential hn p (Or.inr hp) d
      let V := GeneralReference.continuationPotential hn p (Or.inr hp) dU
      (∀ z : GeneralReference.continuation d.domain d.bottom, 0 ≤ P z ∧ P z ≤ V z ∧ V z ≤ d.height) ∧
      (∀ z : GeneralReference.continuation d.domain d.bottom, tstar < z.val.2 →
        0 ≤ V z-P z ∧ V z-P z ≤ min d.height
          (C*(GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal^
            (p.val/((n:ℝ)*(p.val-2)+p.val)) *
            (z.val.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)))) ∧
      (∀ᵐ t ∂(volume.comap (Subtype.val : Ioi d.bottom → ℝ)),
        let w := fun x : d.domain.carrier =>
          V ⟨(x.val,t.val), x.property, t.property⟩ -
          P ⟨(x.val,t.val), x.property, t.property⟩
        Integrable w (volume.comap (Subtype.val : d.domain.carrier → Space n)) ∧
        (∫ x, w x ∂(volume.comap (Subtype.val : d.domain.carrier → Space n))) ≤
          (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal)) ∧
    --  continuous obstacles. The retained support need not lie below Q.top or tstar.
    (∀ (Q : GeneralReference.ReferenceCylinder n) (h : ℝ) (hh : 0 < h)
      (ψ φ : GeneralReference.ObstacleDatum Q.domain Q.bottom),
      Continuous ψ.function → Continuous φ.function →
      (∀ z, ψ.function z ≤ h) → (∀ z, φ.function z ≤ h) →
      ∀ (F : Set (Space n × ℝ)) (hF : IsCompact F)
        (hFQ : F ⊆ GeneralReference.cylinder Q), tsupport φ.function ⊆ F →
      ∀ tstar : ℝ, (∀ z ∈ tsupport φ.function, z.2 ≤ tstar) →
      let dF : GeneralReference.CapacityDatum n :=
        { toReferenceCylinder := Q, height := h, height_pos := hh,
          compactSet := F, isCompact := hF, subset := hFQ }
      let P := GeneralReference.obstaclePotential hn p (Or.inr hp) Q.domain Q.bottom ψ
      let V := GeneralReference.obstaclePotential hn p (Or.inr hp) Q.domain Q.bottom (GeneralReference.maxObstacle ψ φ)
      (∀ z : GeneralReference.continuation Q.domain Q.bottom, 0 ≤ P z ∧ P z ≤ V z ∧ V z ≤ h) ∧
      (∀ z : GeneralReference.continuation Q.domain Q.bottom, tstar < z.val.2 →
        0 ≤ V z-P z ∧ V z-P z ≤ min h
          (C*(GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal^
            (p.val/((n:ℝ)*(p.val-2)+p.val)) *
            (z.val.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)))) ∧
      (∀ᵐ t ∂(volume.comap (Subtype.val : Ioi Q.bottom → ℝ)),
        let w := fun x : Q.domain.carrier =>
          V ⟨(x.val,t.val), x.property, t.property⟩ -
          P ⟨(x.val,t.val), x.property, t.property⟩
        Integrable w (volume.comap (Subtype.val : Q.domain.carrier → Space n)) ∧
        (∫ x, w x ∂(volume.comap (Subtype.val : Q.domain.carrier → Space n))) ≤
          (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal)) := by
  classical
  obtain ⟨Cc, hCc, hcompact⟩ := PParabolic.Internal.TierC.ExistsPotentialUnionSubLe.compact_limit hn p hp
  obtain ⟨Cs, hCs, hsmooth⟩ := PParabolic.Internal.TierC.ExistsPotentialUnionSubLe.penalty_smoothing hn p hp
  let C := max Cc Cs
  have hC : 0 < C := lt_of_lt_of_le hCc (le_max_left _ _)
  refine ⟨C, hC, ?_, ?_⟩
  · intro d F hF hFQ tstar hFtime dF dU P V
    rcases hcompact d F hF hFQ tstar hFtime with ⟨hbounds, hpoint, _hslices⟩
    refine ⟨hbounds, ?_, ?_⟩
    · intro z hz
      rcases hpoint z hz with ⟨hnonneg, hle⟩
      refine ⟨hnonneg, le_trans hle ?_⟩
      apply min_le_min le_rfl
      have hfactor := c8_decay_factor_nonneg (n := n) p
        (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF) (z.val.2 - tstar) (by linarith)
      calc
        Cc * (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal ^
            (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
            (z.val.2 - tstar) ^
              (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)) =
          Cc * ((GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal ^
            (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
            (z.val.2 - tstar) ^
              (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val))) := by rw [mul_assoc]
        _ ≤ C * ((GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal ^
            (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
            (z.val.2 - tstar) ^
              (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val))) :=
          mul_le_mul_of_nonneg_right (le_max_left Cc Cs) hfactor
        _ = C * (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal ^
            (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
            (z.val.2 - tstar) ^
              (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)) := by rw [mul_assoc]
    · exact (PParabolic.Internal.TierC.ExistsPotentialUnionSubLe.all_future_slices hn p hp).1 d F hF hFQ tstar hFtime
  · intro Q h hh ψ φ hψ hφ hψh hφh F hF hFQ hφF tstar hφtime dF P V
    have hχbound : ∀ y, (GeneralReference.maxObstacle ψ φ).function y ≤ h := by
      intro y
      change max (ψ.function y) (φ.function y) ≤ h
      exact max_le (hψh y) (hφh y)
    obtain ⟨uψ, hcanψ, _, _, hnonnegψ, hboundψ, _, _, _⟩ :=
      PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
        Q.domain Q.bottom ψ
    obtain ⟨uχ, hcanχ, _, _, hnonnegχ, hboundχ, _, _, _⟩ :=
      PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
        Q.domain Q.bottom (GeneralReference.maxObstacle ψ φ)
    have hrepψ :
        (fun z : GeneralReference.continuation Q.domain Q.bottom => uψ z.val) =
          GeneralReference.obstaclePotential hn p (Or.inr hp) Q.domain Q.bottom ψ :=
      (obstaclePotential_characterization hn p (Or.inr hp) Q.domain Q.bottom ψ _).mp hcanψ
    have hrepχ :
        (fun z : GeneralReference.continuation Q.domain Q.bottom => uχ z.val) =
          GeneralReference.obstaclePotential hn p (Or.inr hp) Q.domain Q.bottom (GeneralReference.maxObstacle ψ φ) :=
      (obstaclePotential_characterization hn p (Or.inr hp) Q.domain Q.bottom
        (GeneralReference.maxObstacle ψ φ) _).mp hcanχ
    have hobsOrder : ∀ y, ψ.function y ≤ (GeneralReference.maxObstacle ψ φ).function y := by
      intro y
      change ψ.function y ≤ max (ψ.function y) (φ.function y)
      exact le_max_left _ _
    have hUOrder : ∀ z : GeneralReference.continuation Q.domain Q.bottom,
        uψ z.val ≤ uχ z.val := by
      intro z
      have hE : (uψ z.val : EReal) ≤ (uχ z.val : EReal) := by
        rw [hcanψ z, hcanχ z]
        exact c8_balayage_mono p Q.domain Q.bottom ψ (GeneralReference.maxObstacle ψ φ)
          hobsOrder z
      exact EReal.coe_le_coe_iff.mp hE
    have hψφ : ∀ z : GeneralReference.continuation Q.domain Q.bottom,
        GeneralReference.obstaclePotential hn p (Or.inr hp) Q.domain Q.bottom ψ z ≤
          GeneralReference.obstaclePotential hn p (Or.inr hp) Q.domain Q.bottom (GeneralReference.maxObstacle ψ φ) z := by
      intro z
      calc
        GeneralReference.obstaclePotential hn p (Or.inr hp) Q.domain Q.bottom ψ z =
            uψ z.val := (congrFun hrepψ z).symm
        _ ≤ uχ z.val := hUOrder z
        _ = GeneralReference.obstaclePotential hn p (Or.inr hp) Q.domain Q.bottom
              (GeneralReference.maxObstacle ψ φ) z := congrFun hrepχ z
    have hP (z : GeneralReference.continuation Q.domain Q.bottom) : P z = uψ z.val := by
      dsimp [P]
      exact (congrFun hrepψ z).symm
    have hV (z : GeneralReference.continuation Q.domain Q.bottom) : V z = uχ z.val := by
      dsimp [V]
      exact (congrFun hrepχ z).symm
    refine ⟨?_, ?_, ?_⟩
    · intro z
      refine ⟨?_, ?_, ?_⟩
      · rw [hP z]
        exact hnonnegψ z.val z.property
      · rw [hP z, hV z]
        exact hUOrder z
      · rw [hV z]
        exact hboundχ h hχbound z.val z.property
    · intro z hz
      obtain ⟨Uψ, Uχ, hcanonical, hdecay, _hslices⟩ :=
        hsmooth Q h hh ψ φ hψ hφ hψh hφh F hF hFQ hφF tstar hφtime
      have hrepUψ :
          (fun z : GeneralReference.continuation Q.domain Q.bottom => Uψ z.val) =
            GeneralReference.obstaclePotential hn p (Or.inr hp) Q.domain Q.bottom ψ :=
        (obstaclePotential_characterization hn p (Or.inr hp) Q.domain Q.bottom ψ _).mp
          (fun z => (hcanonical z).1)
      have hrepUχ :
          (fun z : GeneralReference.continuation Q.domain Q.bottom => Uχ z.val) =
            GeneralReference.obstaclePotential hn p (Or.inr hp) Q.domain Q.bottom (GeneralReference.maxObstacle ψ φ) :=
        (obstaclePotential_characterization hn p (Or.inr hp) Q.domain Q.bottom
          (GeneralReference.maxObstacle ψ φ) _).mp (fun z => (hcanonical z).2)
      have hUψ (z : GeneralReference.continuation Q.domain Q.bottom) : Uψ z.val = P z := by
        dsimp [P]
        exact congrFun hrepUψ z
      have hUχ (z : GeneralReference.continuation Q.domain Q.bottom) : Uχ z.val = V z := by
        dsimp [V]
        exact congrFun hrepUχ z
      have hmaxTime : max Q.bottom tstar < z.val.2 := by
        apply max_lt_iff.mpr
        exact ⟨z.property.2, hz⟩
      rcases hdecay z hmaxTime with ⟨hnonneg, hupper⟩
      by_cases hbottom : Q.bottom ≤ tstar
      · have htime : max Q.bottom tstar = tstar := max_eq_right hbottom
        have hfactor := c8_decay_factor_nonneg (n := n) p
          (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF) (z.val.2 - tstar) (by linarith)
        have hcoeff : Cs ≤ C := le_max_right Cc Cs
        have hmul : Cs *
            (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal ^
              (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
            (z.val.2 - tstar) ^
              (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)) ≤
          C * (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal ^
              (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
            (z.val.2 - tstar) ^
              (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoeff
              (Real.rpow_nonneg ENNReal.toReal_nonneg _))
            (Real.rpow_nonneg (sub_nonneg.mpr (le_of_lt (by linarith))) _)
        have hmin := min_le_min (le_refl h) hmul
        have hupper' : V z - P z ≤ min h
            (C * (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal ^
              (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
            (z.val.2 - tstar) ^
              (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val))) := by
          have hupperTime : Uχ z.val - Uψ z.val ≤ min h
              (Cs * (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal ^
                (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
              (z.val.2 - tstar) ^
                (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val))) := by
            simpa only [htime] using hupper
          rw [← hUχ z, ← hUψ z]
          exact hupperTime.trans hmin
        exact ⟨by simpa [hUχ z, hUψ z] using hnonneg, hupper'⟩
      · have htbottom : tstar < Q.bottom := lt_of_not_ge hbottom
        have hsupportEmpty : tsupport φ.function = ∅ := by
          ext y
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hy
          have hycont := φ.support_subset hy
          exact not_lt_of_ge
            (le_of_lt (lt_of_le_of_lt (hφtime y hy) htbottom)) hycont.2
        have hφzero (y : Space n × ℝ) : φ.function y = 0 := by
          have hy : y ∉ tsupport φ.function := by
            rw [hsupportEmpty]
            simp
          exact image_eq_zero_of_notMem_tsupport hy
        have hχψ : GeneralReference.maxObstacle ψ φ = ψ := by
          apply c8_obstacleDatum_ext
          funext y
          change max (ψ.function y) (φ.function y) = ψ.function y
          rw [hφzero y]
          exact max_eq_left (ψ.nonneg y)
        have hPV (z : GeneralReference.continuation Q.domain Q.bottom) : V z = P z := by
          dsimp [V, P]
          rw [hχψ]
        have hfactor := c8_decay_factor_nonneg (n := n) p
          (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF) (z.val.2 - tstar) (by linarith)
        have hright : 0 ≤ C *
            (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal ^
              (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
            (z.val.2 - tstar) ^
              (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)) := by
          have hmul := mul_nonneg hC.le hfactor
          simpa [mul_assoc] using hmul
        have hmin : 0 ≤ min h
            (C * (GeneralReference.parabolicCapacity hn p (Or.inr hp) dF).toReal ^
              (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
            (z.val.2 - tstar) ^
              (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val))) :=
          le_min hh.le hright
        have hzero : V z - P z = 0 := by rw [hPV z]; exact sub_self _
        rw [hzero]
        exact ⟨le_rfl, hmin⟩
    · exact (PParabolic.Internal.TierC.ExistsPotentialUnionSubLe.all_future_slices hn p hp).2 Q h hh ψ φ hψ hφ hψh hφh
        F hF hFQ hφF tstar hφtime

end PParabolic.Internal.TierC
