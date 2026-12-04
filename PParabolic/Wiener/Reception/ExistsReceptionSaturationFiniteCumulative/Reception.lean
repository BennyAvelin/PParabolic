/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Wiener.Reception.ExistsReceptionSaturationFiniteCumulative.SelectedFrame
public import PParabolic.GeneralReference.Geometry.IsReferenceDomainEuclideanBall.Proof
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.ParabolicCapacity

import PParabolic.GeneralReference.Capacity.CapacitaryPotentialOfBall.Proof
import PParabolic.GeneralReference.Reference.ExistsEqOfBall.Proof
import PParabolic.GeneralReference.Capacity.ParabolicCapacityOfBall.Proof

/-! Transport the fixed reception frame to the general-reference ball datum. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ExistsReceptionSaturationFiniteCumulative

/-- (manuscript, `lem:reception`):
transport one fixed selected frame's ball reception estimate to the exact
ball-shaped general-reference datum, with unchanged constants and thresholds. -/
theorem reception_of_selected_frame {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (F : C79SelectedFrame hn p hp) :
    ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
      let s := q ^ (2-p.val) * R ^ p.val
      ∀ (K : Set (Space n × ℝ)) (hK : IsCompact K),
        K ⊆ closure (euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
      ∀ (a : ℝ) (ha : 0 < a),
        ∃ hKQ : K ⊆ spaceTimeCylinder (euclideanBall (8*F.L*R)) (-5*s) s,
        let d : GeneralReference.CapacityDatum n :=
          { domain := ⟨euclideanBall (8*F.L*R),
              isReferenceDomain_euclideanBall (8*F.L*R) (by
                have hLpos : 0 < F.L := by linarith [F.hL]
                positivity)⟩
            bottom := -5*s, top := s,
            bottom_lt_top := by
              have hs : 0 < s := by dsimp [s]; positivity
              linarith
            height := a, height_pos := ha, compactSet := K,
            isCompact := hK, subset := hKQ }
        F.Cstar * (q*R^n) < (GeneralReference.parabolicCapacity hn p hp d).toReal →
        (2 < p.val → ∀ x ∈ euclideanBall (F.L*R), ∀ t ∈ Icc (-s) (s/2),
          ∃ hz : (x,t) ∈ GeneralReference.cylinder d.toReferenceCylinder,
            q ≤ GeneralReference.capacitaryPotential hn p hp d ⟨(x,t), hz⟩) ∧
        (p.val < 2 → ∀ x ∈ euclideanBall R, ∀ t ∈ Icc (-F.η*s) (F.η*s),
          ∃ hz : (x,t) ∈ GeneralReference.cylinder d.toReferenceCylinder,
            F.c₀*q ≤ GeneralReference.capacitaryPotential hn p hp d ⟨(x,t), hz⟩) := by
  intro q R hq hR
  dsimp only
  intro K hK hKsource a ha
  obtain ⟨hKQ, hsource⟩ := F.reception q R hq hR K hK hKsource a ha
  refine ⟨hKQ, ?_⟩
  intro hcapacity
  let s : ℝ := q ^ (2-p.val) * R ^ p.val
  let dBall : PParabolic.CapacityDatum n :=
    { radius := 8*F.L*R
      bottom := -5*s
      top := s
      height := a
      compactSet := K
      radius_pos := by
        have hLpos : 0 < F.L := by linarith [F.hL]
        positivity
      bottom_lt_top := by
        have hs : 0 < s := by dsimp [s]; positivity
        linarith
      height_pos := ha
      isCompact := hK
      subset := by
        simpa only [PParabolic.Capacity.cylinder] using hKQ }
  let dRef : GeneralReference.CapacityDatum n :=
    { domain := ⟨euclideanBall (8*F.L*R),
        isReferenceDomain_euclideanBall (8*F.L*R) (by
          have hLpos : 0 < F.L := by linarith [F.hL]
          positivity)⟩
      bottom := -5*s
      top := s
      bottom_lt_top := by
        have hs : 0 < s := by dsimp [s]; positivity
        linarith
      height := a
      height_pos := ha
      compactSet := K
      isCompact := hK
      subset := by
        simpa only [GeneralReference.cylinder] using hKQ }
  obtain ⟨dRecovered, hRecovered, hRecoveredRadius⟩ :=
    PParabolic.Internal.TierC.exists_eq_ofBall dRef dBall.radius dBall.radius_pos (by rfl)
  have hRecoveredEq : dRecovered = dBall := by
    have hbottom : dRecovered.bottom = dBall.bottom := by
      have h := congrArg (fun e : GeneralReference.CapacityDatum n => e.bottom) hRecovered
      simpa [dRef, dBall, GeneralReference.ofBall] using h.symm
    have htop : dRecovered.top = dBall.top := by
      have h := congrArg (fun e : GeneralReference.CapacityDatum n => e.top) hRecovered
      simpa [dRef, dBall, GeneralReference.ofBall] using h.symm
    have hheight : dRecovered.height = dBall.height := by
      have h := congrArg (fun e : GeneralReference.CapacityDatum n => e.height) hRecovered
      simpa [dRef, dBall, GeneralReference.ofBall] using h.symm
    have hcompact : dRecovered.compactSet = dBall.compactSet := by
      have h := congrArg (fun e : GeneralReference.CapacityDatum n => e.compactSet) hRecovered
      simpa [dRef, dBall, GeneralReference.ofBall] using h.symm
    dsimp only [dBall]
    cases dRecovered
    simp_all [dBall]
  have hRefEq : dRef = GeneralReference.ofBall dBall := by
    calc
      dRef = GeneralReference.ofBall dRecovered := hRecovered
      _ = GeneralReference.ofBall dBall := congrArg GeneralReference.ofBall hRecoveredEq
  change F.Cstar * (q*R^n) <
      (GeneralReference.parabolicCapacity hn p hp dRef).toReal at hcapacity
  have hcapacityBall :
      F.Cstar * (q*R^n) <
        (PParabolic.parabolicCapacity hn p hp dBall).toReal := by
    rw [← PParabolic.Internal.TierC.parabolicCapacity_ofBall hn p hp dBall,
      ← hRefEq]
    exact hcapacity
  have hcapacityOld :
      F.Cstar * (q*R^n) <
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dBall).toReal := by
    exact hcapacityBall
  have hreceivers := hsource hcapacityOld
  rcases hreceivers with ⟨hupper, hlower⟩
  constructor
  · intro hp₂ x hx t ht
    obtain ⟨hzOld, hvalue⟩ := hupper hp₂ x hx t ht
    change ∃ hz : (x,t) ∈ GeneralReference.cylinder dRef.toReferenceCylinder,
      q ≤ GeneralReference.capacitaryPotential hn p hp dRef ⟨(x,t), hz⟩
    rw [hRefEq]
    refine ⟨?_, ?_⟩
    · simpa only [GeneralReference.cylinder, GeneralReference.ofBall,
        PParabolic.Capacity.cylinder] using hzOld
    · let z : GeneralReference.cylinder (GeneralReference.ofBall dBall).toReferenceCylinder :=
        ⟨(x,t), by
          simpa only [GeneralReference.cylinder, GeneralReference.ofBall,
            PParabolic.Capacity.cylinder] using hzOld⟩
      have hpotential := PParabolic.Internal.TierC.capacitaryPotential_ofBall
        hn p hp dBall z
      have hvalueE : (q : EReal) ≤
          (GeneralReference.capacitaryPotential hn p hp (GeneralReference.ofBall dBall) z : EReal) := by
        rw [hpotential]
        exact hvalue
      exact EReal.coe_le_coe_iff.mp hvalueE
  · intro hp₂ x hx t ht
    obtain ⟨hzOld, hvalue⟩ := hlower hp₂ x hx t ht
    change ∃ hz : (x,t) ∈ GeneralReference.cylinder dRef.toReferenceCylinder,
      F.c₀*q ≤ GeneralReference.capacitaryPotential hn p hp dRef ⟨(x,t), hz⟩
    rw [hRefEq]
    refine ⟨?_, ?_⟩
    · simpa only [GeneralReference.cylinder, GeneralReference.ofBall,
        PParabolic.Capacity.cylinder] using hzOld
    · let z : GeneralReference.cylinder (GeneralReference.ofBall dBall).toReferenceCylinder :=
        ⟨(x,t), by
          simpa only [GeneralReference.cylinder, GeneralReference.ofBall,
            PParabolic.Capacity.cylinder] using hzOld⟩
      have hpotential := PParabolic.Internal.TierC.capacitaryPotential_ofBall
        hn p hp dBall z
      have hvalueE : (F.c₀*q : EReal) ≤
          (GeneralReference.capacitaryPotential hn p hp (GeneralReference.ofBall dBall) z : EReal) := by
        rw [hpotential]
        exact hvalue
      exact EReal.coe_le_coe_iff.mp hvalueE

end PParabolic.Internal.TierC.ExistsReceptionSaturationFiniteCumulative
