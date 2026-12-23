/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.HasZeroReferenceValues
import PParabolic.GeneralReference.IsPotentialRieszMeasure
public import PParabolic.GeneralReference.Capacity.TimeChange

import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties
import PParabolic.GeneralReference.Capacity.CapacitaryMeasureCharacterization
import PParabolic.GeneralReference.Continuation.CapacitaryMeasureContinuation
import PParabolic.GeneralReference.Capacity.CapacitaryPotentialCharacterization
import PParabolic.Supersolutions.Comparison.IntrinsicTransport

/-! Potential and capacitary measure laws under positive amplitude time changes. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.GeneralReference
private def withTopOrderIso {α β : Type} [Preorder α] [Preorder β]
    (e : α ≃o β) : WithTop α ≃o WithTop β where
  toFun := WithTop.map e
  invFun := WithTop.map e.symm
  left_inv := by intro x; cases x <;> simp
  right_inv := by intro x; cases x <;> simp
  map_rel_iff' := by intro x y; cases x <;> cases y <;> simp

private def withBotOrderIso {α β : Type} [Preorder α] [Preorder β]
    (e : α ≃o β) : WithBot α ≃o WithBot β where
  toFun := WithBot.map e
  invFun := WithBot.map e.symm
  left_inv := by intro x; cases x <;> simp
  right_inv := by intro x; cases x <;> simp
  map_rel_iff' := by intro x y; cases x <;> cases y <;> simp

private def eRealScaleOrderIso (c : ℝ) (hc : 0 < c) : EReal ≃o EReal :=
  PParabolic.GeneralReference.withBotOrderIso (PParabolic.GeneralReference.withTopOrderIso (OrderIso.mulLeft₀ c hc))

private theorem ereal_scale_order_iso_apply (c : ℝ) (hc : 0 < c) (x : EReal) :
    PParabolic.GeneralReference.eRealScaleOrderIso c hc x = (c : EReal) * x := by
  have hcE : 0 < (c : EReal) := by exact_mod_cast hc
  cases x with
  | bot =>
    change (⊥ : EReal) = (c : EReal) * ⊥
    symm
    apply (EReal.mul_eq_bot (c : EReal) (⊥ : EReal)).2
    exact Or.inr (Or.inl ⟨hcE, rfl⟩)
  | coe x =>
    change ((c * x : ℝ) : EReal) = (c : EReal) * (x : EReal)
    exact (EReal.coe_mul c x).symm
  | top =>
    change (⊤ : EReal) = (c : EReal) * ⊤
    symm
    apply (EReal.mul_eq_top (c : EReal) (⊤ : EReal)).2
    exact Or.inr (Or.inr (Or.inr ⟨hcE, rfl⟩))

private theorem ereal_scale_order_iso_apply_inv (c : ℝ) (hc : 0 < c) (x : EReal) :
    PParabolic.GeneralReference.eRealScaleOrderIso c hc ((c⁻¹ : ℝ) * x) = x := by
  have hcE : 0 < (c : EReal) := by exact_mod_cast hc
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  have hciE : 0 < ((c⁻¹ : ℝ) : EReal) := by exact_mod_cast hci
  cases x with
  | bot =>
    rw [PParabolic.GeneralReference.ereal_scale_order_iso_apply c hc]
    have hi : ((c⁻¹ : ℝ) : EReal) * ⊥ = ⊥ := by
      apply (EReal.mul_eq_bot _ _).2
      exact Or.inr (Or.inl ⟨hciE, rfl⟩)
    have ho : (c : EReal) * ⊥ = ⊥ := by
      apply (EReal.mul_eq_bot _ _).2
      exact Or.inr (Or.inl ⟨hcE, rfl⟩)
    rw [hi, ho]
  | coe x =>
    rw [PParabolic.GeneralReference.ereal_scale_order_iso_apply c hc]
    rw [← EReal.coe_mul c⁻¹ x, ← EReal.coe_mul c (c⁻¹ * x)]
    congr 1
    field_simp [hc.ne']
  | top =>
    rw [PParabolic.GeneralReference.ereal_scale_order_iso_apply c hc]
    have hi : ((c⁻¹ : ℝ) : EReal) * ⊤ = ⊤ := by
      apply (EReal.mul_eq_top _ _).2
      exact Or.inr (Or.inr (Or.inr ⟨hciE, rfl⟩))
    have ho : (c : EReal) * ⊤ = ⊤ := by
      apply (EReal.mul_eq_top _ _).2
      exact Or.inr (Or.inr (Or.inr ⟨hcE, rfl⟩))
    rw [hi, ho]

private theorem pointwise_reduction_scaling {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (U V : Set (Space n × ℝ)) (hU : IsOpen U)
    (q r b : ℝ) (hq : 0 < q) (hr : 0 < r)
    (T ι : Space n × ℝ → Space n × ℝ)
    (hT : T = PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r
      (q ^ (2 - p.val) * r ^ p.val))
    (hleft : ∀ x, T (ι x) = x) (hright : ∀ z, ι (T z) = z)
    (hpre : T ⁻¹' U = V)
    (ψ : Space n × ℝ → ℝ) (ψ' : Space n × ℝ → ℝ)
    (hψ : ∀ z, (ψ' z : EReal) =
      PParabolic.GeneralReference.eRealScaleOrderIso (q⁻¹) (inv_pos.mpr hq) (ψ (T z) : EReal)) :
    ∀ z, PParabolic.Supersolutions.Comparison.pointwiseReduction p V ψ' z =
      ((q⁻¹ : ℝ) : EReal) *
        PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ (T z) := by
  classical
  subst T
  let s : ℝ := q ^ (2 - p.val) * r ^ p.val
  let T₀ : Space n × ℝ → Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r s
  have hpre₀ : T₀ ⁻¹' U = V := by simpa only [T₀, s] using hpre
  have hqi : 0 < q⁻¹ := inv_pos.mpr hq
  let eInv := PParabolic.GeneralReference.eRealScaleOrderIso (q⁻¹) hqi
  let eQ := PParabolic.GeneralReference.eRealScaleOrderIso q hq
  have hleftScale (x : EReal) : eQ (eInv x) = x := by
    rw [PParabolic.GeneralReference.ereal_scale_order_iso_apply (q⁻¹) hqi x]
    exact PParabolic.GeneralReference.ereal_scale_order_iso_apply_inv q hq x
  have hrightScale (x : EReal) : eInv (eQ x) = x := by
    apply eQ.injective
    rw [hleftScale]
  let F : (Space n × ℝ → EReal) → (Space n × ℝ → EReal) :=
    fun u z => eInv (u (T₀ z))
  let G : (Space n × ℝ → EReal) → (Space n × ℝ → EReal) :=
    fun v x => eQ (v (ι x))
  have hFG (v : Space n × ℝ → EReal) : F (G v) = v := by
    funext z
    change eInv (eQ (v (ι (T₀ z)))) = v z
    rw [show ι (T₀ z) = z by simpa only [T₀, s] using hright z]
    exact hrightScale _
  have hGF (u : Space n × ℝ → EReal) : G (F u) = u := by
    funext x
    change eQ (eInv (u (T₀ (ι x)))) = u x
    rw [show T₀ (ι x) = x by simpa only [T₀, s] using hleft x]
    exact hleftScale _
  have hsuper (u : Space n × ℝ → EReal) :
      PParabolic.IsSuperparabolic p U u ↔ PParabolic.IsSuperparabolic p V (F u) := by
    have h := PParabolic.Supersolutions.Internal.Comparison.intrinsic_superparabolic_transport_source
      hn p hp U hU q r b hq hr u
    have h' : PParabolic.IsSuperparabolic p U u ↔
        PParabolic.IsSuperparabolic p (T₀ ⁻¹' U)
          (fun z => ((q⁻¹ : ℝ) : EReal) * u (T₀ z)) := by
      simpa only [s, T₀] using h
    have hF (u : Space n × ℝ → EReal) :
        (fun z => ((q⁻¹ : ℝ) : EReal) * u (T₀ z)) = F u := by
      funext z
      exact (PParabolic.GeneralReference.ereal_scale_order_iso_apply q⁻¹ hqi (u (T₀ z))).symm
    constructor
    · intro hu
      have hv := h'.mp hu
      rw [hpre₀, hF] at hv
      exact hv
    · intro hv
      have hv' := hv
      rw [← hF u, ← hpre₀] at hv'
      exact h'.mpr hv'
  let M := PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ
  let N := PParabolic.Supersolutions.Comparison.pointwiseMajorants p V ψ'
  have hFmaps : Set.MapsTo F M N := by
    intro u hu
    rcases hu with ⟨hus, hbounds⟩
    refine ⟨(hsuper u).1 hus, ?_⟩
    intro z hz
    have hTmem : T₀ z ∈ U := by
      have : z ∈ T₀ ⁻¹' U := by rw [hpre₀]; exact hz
      exact this
    rcases hbounds (T₀ z) hTmem with ⟨hpos, hmajor⟩
    have hzero : eInv (0 : EReal) = 0 := by
      rw [PParabolic.GeneralReference.ereal_scale_order_iso_apply (q⁻¹) hqi]
      simp
    refine ⟨?_, ?_⟩
    · calc
        (0 : EReal) = eInv 0 := hzero.symm
        _ ≤ eInv (u (T₀ z)) := eInv.monotone hpos
    · rw [show (ψ' z : EReal) = eInv (ψ (T₀ z) : EReal) by
        simpa only [T₀, s] using hψ z]
      exact eInv.monotone hmajor
  have hGmaps : Set.MapsTo G N M := by
    intro v hv
    rcases hv with ⟨hvs, hbounds⟩
    have hFsuper : PParabolic.IsSuperparabolic p V (F (G v)) := by
      simpa only [hFG v] using hvs
    refine ⟨(hsuper (G v)).2 hFsuper, ?_⟩
    intro x hx
    let z := ι x
    have hzV : z ∈ V := by
      rw [← hpre₀]
      change T₀ z ∈ U
      rw [show T₀ z = x by dsimp [z]; simpa only [T₀, s] using hleft x]
      exact hx
    rcases hbounds z hzV with ⟨hpos, hmajor⟩
    have hqzero : eQ (0 : EReal) = 0 := by
      rw [PParabolic.GeneralReference.ereal_scale_order_iso_apply q hq]
      simp
    have hpos' : (0 : EReal) ≤ eQ (v z) := by
      calc
        (0 : EReal) = eQ 0 := hqzero.symm
        _ ≤ eQ (v z) := eQ.monotone hpos
    have hTz : T₀ z = x := by dsimp [z]; simpa only [T₀, s] using hleft x
    have hsource : eInv (ψ x : EReal) ≤ v z := by
      calc
        eInv (ψ x : EReal) = eInv (ψ (T₀ z) : EReal) := by rw [hTz]
        _ = (ψ' z : EReal) := by
          exact (by simpa only [T₀, s] using (hψ z).symm)
        _ ≤ v z := hmajor
    have hGval : eInv (G v x) = v z := by
      change eInv (eQ (v (ι x))) = v z
      dsimp [z]
      exact hrightScale _
    have hmajor' : eInv (ψ x : EReal) ≤ eInv (G v x) := by
      rw [hGval]
      exact hsource
    have hmap : (ψ x : EReal) ≤ G v x := eInv.le_iff_le.mp hmajor'
    refine ⟨?_, hmap⟩
    simpa only [G, z] using hpos'
  have hBij : Set.BijOn F M N := by
    refine ⟨hFmaps, ?_, ?_⟩
    · intro u hu v hv huv
      have h := congrArg G huv
      simpa only [hGF] using h
    · intro v hv
      exact ⟨G v, hGmaps hv, hFG v⟩
  intro z
  change (⨅ v : N, v.val z) = ((q⁻¹ : ℝ) : EReal) * (⨅ u : M, u.val (T₀ z))
  have hred : (⨅ v : N, v.val z) = eInv (⨅ u : M, u.val (T₀ z)) := by
    apply le_antisymm
    · have haux : eQ (⨅ v : N, v.val z) ≤ ⨅ u : M, u.val (T₀ z) := by
        apply le_iInf
        intro u
        have hle : (⨅ v : N, v.val z) ≤ F u z :=
          iInf_le_of_le ⟨F u, hFmaps u.2⟩ le_rfl
        have hmap := eQ.monotone hle
        have hcancel : eQ (F u z) = u.val (T₀ z) := by
          change eQ (eInv (u.val (T₀ z))) = u.val (T₀ z)
          exact hleftScale _
        simpa only [hcancel] using hmap
      have hmap := eInv.monotone haux
      simpa only [hrightScale] using hmap
    · apply le_iInf
      intro v
      obtain ⟨u, hu, hFu⟩ := hBij.2.2 v.2
      have hle : (⨅ w : M, w.val (T₀ z)) ≤ u (T₀ z) :=
        iInf_le_of_le ⟨u, hu⟩ le_rfl
      have hmap := eInv.monotone hle
      have hFU : F u z = v.val z := congrFun hFu z
      simpa only [F, hFU] using hmap
  rw [hred, PParabolic.GeneralReference.ereal_scale_order_iso_apply (q⁻¹) hqi]

private theorem lower_regularization_scaling {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (U V : Set (Space n × ℝ)) (hU : IsOpen U)
    (q r b : ℝ) (hq : 0 < q) (hr : 0 < r)
    (T ι : Space n × ℝ → Space n × ℝ)
    (hT : T = PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r
      (q ^ (2 - p.val) * r ^ p.val))
    (hleft : ∀ x, T (ι x) = x) (hright : ∀ z, ι (T z) = z)
    (hpre : T ⁻¹' U = V)
    (ψ : Space n × ℝ → ℝ) (ψ' : Space n × ℝ → ℝ)
    (hψ : ∀ z, (ψ' z : EReal) =
      PParabolic.GeneralReference.eRealScaleOrderIso (q⁻¹) (inv_pos.mpr hq) (ψ (T z) : EReal)) :
    ∀ z ∈ V,
      PParabolic.Analysis.Comparison.lowerRegularization V
        (PParabolic.Supersolutions.Comparison.pointwiseReduction p V ψ') z =
      ((q⁻¹ : ℝ) : EReal) *
        PParabolic.Analysis.Comparison.lowerRegularization U
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ) (T z) := by
  classical
  subst T
  let s : ℝ := q ^ (2 - p.val) * r ^ p.val
  let T₀ : Space n × ℝ → Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r s
  have hpre₀ : T₀ ⁻¹' U = V := by simpa only [T₀, s] using hpre
  have hred := PParabolic.GeneralReference.pointwise_reduction_scaling hn p hp U V hU q r b hq hr T₀ ι rfl
    (by simpa only [T₀, s] using hleft) (by simpa only [T₀, s] using hright)
    hpre₀ ψ ψ' (by simpa only [T₀, s] using hψ)
  have hfun :
      (fun y => ((q⁻¹ : ℝ) : EReal) *
        PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ (T₀ y)) =
      PParabolic.Supersolutions.Comparison.pointwiseReduction p V ψ' := by
    funext y
    exact (hred y).symm
  have hfun' :
      (fun y => ((q⁻¹ : ℝ) : EReal) *
        PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r
            (q ^ (2 - p.val) * r ^ p.val) y)) =
      PParabolic.Supersolutions.Comparison.pointwiseReduction p V ψ' := by
    simpa only [T₀, s] using hfun
  have hLR := PParabolic.Supersolutions.Internal.Comparison.intrinsic_lower_regularization_transport_source
    p U hU q r b hq hr (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ)
  intro z hz
  have hz₀ : z ∈ T₀ ⁻¹' U := by rw [hpre₀]; exact hz
  have hLRz := hLR z hz₀
  rw [hpre₀] at hLRz
  change PParabolic.Analysis.Comparison.lowerRegularization V
      (fun y => ((q⁻¹ : ℝ) : EReal) *
        PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r
            (q ^ (2 - p.val) * r ^ p.val) y)) z = _ at hLRz
  rw [hfun'] at hLRz
  simpa only [T₀, s] using hLRz

private theorem balayage_scaling {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (source target : GeneralReference.CapacityDatum n)
    (q : ℝ) (hq : 0 < q)
    (S : (Space n × ℝ) ≃ₜ (Space n × ℝ))
    (T : Space n × ℝ → Space n × ℝ)
    (hT : T = PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 source.bottom 1
      (q ^ (2 - p.val) * 1 ^ p.val))
    (hleft : ∀ x, T (S x) = x) (hright : ∀ z, S (T z) = z)
    (hpre : T ⁻¹' GeneralReference.continuation source.domain source.bottom =
      GeneralReference.continuation target.domain target.bottom)
    (hK : target.compactSet = S '' source.compactSet)
    (hheight : target.height = source.height / q) :
    ∀ z (hz : z ∈ GeneralReference.continuation target.domain target.bottom),
      GeneralReference.balayage p target.domain target.bottom
        (GeneralReference.compactObstacle target) ⟨z, hz⟩ =
      ((q⁻¹ : ℝ) : EReal) *
        GeneralReference.balayage p source.domain source.bottom
          (GeneralReference.compactObstacle source) ⟨T z, by
            have hz' : z ∈ T ⁻¹' GeneralReference.continuation source.domain source.bottom := by
              rw [hpre]
              exact hz
            exact hz'⟩ := by
  classical
  let U := GeneralReference.continuation source.domain source.bottom
  let V := GeneralReference.continuation target.domain target.bottom
  let ψ := (GeneralReference.compactObstacle source).function
  let ψ' := (GeneralReference.compactObstacle target).function
  have hU : IsOpen U := source.domain.geometry.1.prod isOpen_Ioi
  have hmem (z : Space n × ℝ) : z ∈ target.compactSet ↔ T z ∈ source.compactSet := by
    rw [hK]
    constructor
    · rintro ⟨x, hx, hEq⟩
      have hxEq : x = T z := by
        calc
          x = T (S x) := (hleft x).symm
          _ = T z := congrArg T hEq
      simpa [hxEq] using hx
    · intro hz
      exact ⟨T z, hz, hright z⟩
  have hnum : target.height = q⁻¹ * source.height := by
    rw [hheight, div_eq_mul_inv]
    ring
  have hψ : ∀ z, (ψ' z : EReal) =
      PParabolic.GeneralReference.eRealScaleOrderIso (q⁻¹) (inv_pos.mpr hq)
        (ψ (T z) : EReal) := by
    intro z
    by_cases hz : T z ∈ source.compactSet
    · have hzt : z ∈ target.compactSet := (hmem z).2 hz
      simp [ψ, ψ', GeneralReference.compactObstacle, hz, hzt, hnum,
        PParabolic.GeneralReference.ereal_scale_order_iso_apply]
    · have hzt : z ∉ target.compactSet := fun h => hz ((hmem z).1 h)
      simp [ψ, ψ', GeneralReference.compactObstacle, hz, hzt,
        PParabolic.GeneralReference.ereal_scale_order_iso_apply]
  have hLR := PParabolic.GeneralReference.lower_regularization_scaling hn p hp U V hU q 1 source.bottom hq
    one_pos T S (by simpa using hT) hleft hright hpre ψ ψ' hψ
  intro z hz
  have hLRz := hLR z hz
  have hTmem : T z ∈ U := by
    have hz' : z ∈ T ⁻¹' GeneralReference.continuation source.domain source.bottom := by
      rw [hpre]
      exact hz
    exact hz'
  simpa only [GeneralReference.balayage, U, V, ψ, ψ', Subtype.coe_mk] using hLRz

private theorem capacitary_potential_scaling {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (source target : GeneralReference.CapacityDatum n)
    (q : ℝ) (hq : 0 < q)
    (S : (Space n × ℝ) ≃ₜ (Space n × ℝ))
    (T : Space n × ℝ → Space n × ℝ)
    (hT : T = PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 source.bottom 1
      (q ^ (2 - p.val) * 1 ^ p.val))
    (hleft : ∀ x, T (S x) = x) (hright : ∀ z, S (T z) = z)
    (hpre : T ⁻¹' GeneralReference.continuation source.domain source.bottom =
      GeneralReference.continuation target.domain target.bottom)
    (hCyl : S '' GeneralReference.cylinder source.toReferenceCylinder =
      GeneralReference.cylinder target.toReferenceCylinder)
    (hK : target.compactSet = S '' source.compactSet)
    (hheight : target.height = source.height / q) :
    ∀ z : GeneralReference.cylinder source.toReferenceCylinder,
      (GeneralReference.capacitaryPotential hn p hp source z : EReal) =
        ((q : ℝ) : EReal) *
          (GeneralReference.capacitaryPotential hn p hp target
            ⟨S z.val, by
              rw [← hCyl]
              exact ⟨z.val, z.property, rfl⟩⟩ : ℝ) := by
  classical
  have hbal := PParabolic.GeneralReference.balayage_scaling hn p hp source target q hq S T hT hleft hright
    hpre hK hheight
  have hTargetChar :=
    (GeneralReference.capacitaryPotential_characterization hn p hp target
      (GeneralReference.capacitaryPotential hn p hp target)).2 rfl
  let v : GeneralReference.cylinder source.toReferenceCylinder → ℝ := fun z =>
    q * GeneralReference.capacitaryPotential hn p hp target
      ⟨S z.val, by rw [← hCyl]; exact ⟨z.val, z.property, rfl⟩⟩
  have hformula : ∀ z, (v z : EReal) =
      GeneralReference.balayage p source.domain source.bottom
        (GeneralReference.compactObstacle source)
        ⟨z.val, ⟨z.property.1, z.property.2.1⟩⟩ := by
    intro z
    let w : GeneralReference.cylinder target.toReferenceCylinder :=
      ⟨S z.val, by rw [← hCyl]; exact ⟨z.val, z.property, rfl⟩⟩
    have hwcont : w.val ∈ GeneralReference.continuation target.domain target.bottom :=
      ⟨w.property.1, w.property.2.1⟩
    let wcont : GeneralReference.continuation target.domain target.bottom := ⟨w.val, hwcont⟩
    have hsourceMem : T w.val ∈ GeneralReference.continuation source.domain source.bottom := by
      change T (S z.val) ∈ GeneralReference.continuation source.domain source.bottom
      rw [hleft]
      exact ⟨z.property.1, z.property.2.1⟩
    have hbalz := hbal w.val hwcont
    have hsourceBal :
        GeneralReference.balayage p source.domain source.bottom
          (GeneralReference.compactObstacle source) ⟨T w.val, hsourceMem⟩ =
        ((q : ℝ) : EReal) *
          GeneralReference.balayage p target.domain target.bottom
            (GeneralReference.compactObstacle target) wcont := by
      have hscale := congrArg (PParabolic.GeneralReference.eRealScaleOrderIso q hq) hbalz
      rw [PParabolic.GeneralReference.ereal_scale_order_iso_apply_inv q hq] at hscale
      rw [PParabolic.GeneralReference.ereal_scale_order_iso_apply q hq] at hscale
      exact hscale.symm
    calc
      (v z : EReal) = ((q : ℝ) : EReal) *
          (GeneralReference.capacitaryPotential hn p hp target w : EReal) := by
            dsimp [v]
      _ = ((q : ℝ) : EReal) *
          GeneralReference.balayage p target.domain target.bottom
            (GeneralReference.compactObstacle target) wcont := by
              rw [hTargetChar w]
      _ = GeneralReference.balayage p source.domain source.bottom
          (GeneralReference.compactObstacle source)
            ⟨T w.val, hsourceMem⟩ := hsourceBal.symm
      _ = GeneralReference.balayage p source.domain source.bottom
          (GeneralReference.compactObstacle source)
            ⟨z.val, ⟨z.property.1, z.property.2.1⟩⟩ := by
              have hval : T w.val = z.val := by dsimp [w]; exact hleft z.val
              have hsub : (⟨T w.val, hsourceMem⟩ :
                  GeneralReference.continuation source.domain source.bottom) =
                  ⟨z.val, ⟨z.property.1, z.property.2.1⟩⟩ := Subtype.ext hval
              exact congrArg (fun w : GeneralReference.continuation source.domain source.bottom =>
                GeneralReference.balayage p source.domain source.bottom
                  (GeneralReference.compactObstacle source) w) hsub
  have hSourceChar :=
    (GeneralReference.capacitaryPotential_characterization hn p hp source v).mp hformula
  intro z
  have hvz := congrFun hSourceChar z
  calc
    (GeneralReference.capacitaryPotential hn p hp source z : EReal) = (v z : EReal) :=
      congrArg (fun x : ℝ => (x : EReal)) hvz.symm
    _ = ((q : ℝ) : EReal) *
        (GeneralReference.capacitaryPotential hn p hp target
          ⟨S z.val, by rw [← hCyl]; exact ⟨z.val, z.property, rfl⟩⟩ : ℝ) := by
          simp [v, EReal.coe_mul]

/-- The fixed capacitary potentials
transform by the height factor under the common time homeomorphism, both at
height `a` and at height `h`. -/
theorem capacitaryPotential_time_change {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n) (a h : ℝ)
    (ha : 0 < a) (hh : 0 < h) (hha : h ≤ a) :
    let S := PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph p a d.bottom ha
    let d₁ := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange p a d 1 ha (by norm_num)
    let dη := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange p a d (h / a) ha (div_pos hh ha)
    let dA : GeneralReference.CapacityDatum n :=
      { d with height := a, height_pos := ha }
    let dh : GeneralReference.CapacityDatum n :=
      { d with height := h, height_pos := hh }
    (∀ z : GeneralReference.cylinder d.toReferenceCylinder,
      (GeneralReference.capacitaryPotential hn p hp dA z : EReal) =
        ((a : ℝ) : EReal) *
          (GeneralReference.capacitaryPotential hn p hp d₁
            ⟨S z.val, by
              have hgeom := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange_spec p d a h ha hh hha
              rcases hgeom with ⟨_, _, _, _, _, _, _, _, _, ⟨hbox, _⟩, _⟩
              rw [← hbox]
              exact ⟨z.val, z.property, rfl⟩⟩ : ℝ)) ∧
    (∀ z : GeneralReference.cylinder d.toReferenceCylinder,
      (GeneralReference.capacitaryPotential hn p hp dh z : EReal) =
        ((a : ℝ) : EReal) *
          (GeneralReference.capacitaryPotential hn p hp dη
            ⟨S z.val, by
              have hgeom := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange_spec p d a h ha hh hha
              rcases hgeom with ⟨_, _, _, _, _, _, _, _, _, _, ⟨hbox, _⟩⟩
              rw [← hbox]
              exact ⟨z.val, z.property, rfl⟩⟩ : ℝ)) := by
  classical
  dsimp only
  let S : (Space n × ℝ) ≃ₜ (Space n × ℝ) :=
    PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph p a d.bottom ha
  let d₁ := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange p a d 1 ha (by norm_num)
  let dη := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange p a d (h / a) ha (div_pos hh ha)
  let dA : GeneralReference.CapacityDatum n := { d with height := a, height_pos := ha }
  let dh : GeneralReference.CapacityDatum n := { d with height := h, height_pos := hh }
  let T : Space n × ℝ → Space n × ℝ := S.symm
  have hT : T = PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 d.bottom 1
      (a ^ (2 - p.val) * 1 ^ p.val) := by
    dsimp only [T, S]
    exact PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph_symm_eq_affineSpaceTime p a d.bottom ha
  have hleft (x : Space n × ℝ) : T (S x) = x := by
    dsimp [T]
    exact S.symm_apply_apply x
  have hright (z : Space n × ℝ) : S (T z) = z := by
    dsimp [T]
    exact S.apply_symm_apply z
  rcases PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange_spec p d a h ha hh hha with
    ⟨_, _, _, _, _, _, hsets, _, _, himg₁, himgη⟩
  have hK₁ : d₁.compactSet = S '' dA.compactSet := by
    simpa [dA] using hsets.1
  have hKη : dη.compactSet = S '' dh.compactSet := by
    simpa [dh] using hsets.2
  have hheight₁ : d₁.height = dA.height / a := by
    change (1 : ℝ) = a / a
    field_simp [ha.ne']
  have hheightη : dη.height = dh.height / a := by
    rfl
  have hCyl₁ : S '' GeneralReference.cylinder dA.toReferenceCylinder =
      GeneralReference.cylinder d₁.toReferenceCylinder := by
    simpa [dA] using himg₁.1
  have hCylη : S '' GeneralReference.cylinder dh.toReferenceCylinder =
      GeneralReference.cylinder dη.toReferenceCylinder := by
    simpa [dh] using himgη.1
  have hcont₁ : S '' GeneralReference.continuation dA.domain dA.bottom =
      GeneralReference.continuation d₁.domain d₁.bottom := by
    simpa [dA] using himg₁.2
  have hcontη : S '' GeneralReference.continuation dh.domain dh.bottom =
      GeneralReference.continuation dη.domain dη.bottom := by
    simpa [dh] using himgη.2
  have hpre₁ := PParabolic.GeneralReference.preimage_inverse_eq_of_image_eq S T hleft hright
    (GeneralReference.continuation dA.domain dA.bottom)
    (GeneralReference.continuation d₁.domain d₁.bottom) hcont₁
  have hpreη := PParabolic.GeneralReference.preimage_inverse_eq_of_image_eq S T hleft hright
    (GeneralReference.continuation dh.domain dh.bottom)
    (GeneralReference.continuation dη.domain dη.bottom) hcontη
  have hpot₁ := PParabolic.GeneralReference.capacitary_potential_scaling hn p hp dA d₁ a ha S T hT
    hleft hright hpre₁ hCyl₁ hK₁ hheight₁
  have hpotη := PParabolic.GeneralReference.capacitary_potential_scaling hn p hp dh dη a ha S T hT
    hleft hright hpreη hCylη hKη hheightη
  constructor
  · intro z
    have hz := hpot₁ z
    simpa only [dA, d₁, S] using hz
  · intro z
    have hz := hpotη z
    simpa only [dh, dη, S] using hz

private theorem time_change_balayage_scaling_on_continuation {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (base source target : GeneralReference.CapacityDatum n) (a q : ℝ)
    (ha : 0 < a) (hq : 0 < q) (hqa : q ≤ a)
    (hsource : source = { base with height := q, height_pos := hq })
    (htarget : target = PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange p a base (q / a) ha (div_pos hq ha))
    (S : (Space n × ℝ) ≃ₜ (Space n × ℝ))
    (T : Space n × ℝ → Space n × ℝ)
    (hleft : ∀ x, T (S x) = x) (hright : ∀ z, S (T z) = z)
    (hSmap : S = PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph p a base.bottom ha)
    (z : GeneralReference.continuation target.domain target.bottom) :
    ∃ x : GeneralReference.continuation source.domain source.bottom,
      x.val = T z.val ∧
      GeneralReference.balayage p source.domain source.bottom
        (GeneralReference.compactObstacle source) x =
      (a : EReal) * GeneralReference.balayage p target.domain target.bottom
        (GeneralReference.compactObstacle target) z := by
  classical
  subst source
  subst target
  subst S
  let source0 : GeneralReference.CapacityDatum n :=
    { base with height := q, height_pos := hq }
  let target0 := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange p a base (q / a) ha (div_pos hq ha)
  let x : Space n × ℝ := T z.val
  have hsp : x.1 = z.val.1 := by
    have h := congrArg Prod.fst (hright z.val)
    simpa [x, PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph_apply] using h
  have hxdom : x.1 ∈ base.domain.carrier := hsp.symm ▸ z.property.1
  have htimeEq : PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a * (x.2 - base.bottom) = z.val.2 := by
    have h := congrArg Prod.snd (hright z.val)
    simpa [x, PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph_apply] using h
  have hscale : 0 < PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a := PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale_pos p a ha
  have htimePos : 0 < PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a * (x.2 - base.bottom) := by
    rw [htimeEq]
    exact z.property.2
  have hxAbove : base.bottom < x.2 := by
    have hdiv : 0 <
        (PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a * (x.2 - base.bottom)) / PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a :=
      div_pos htimePos hscale
    have hcancel :
        (PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a * (x.2 - base.bottom)) / PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a =
          x.2 - base.bottom := by
      field_simp [ne_of_gt hscale]
    rw [hcancel] at hdiv
    linarith
  have hwideTop : base.bottom < max base.top x.2 + 1 := by
    calc
      base.bottom < base.top := base.bottom_lt_top
      _ ≤ max base.top x.2 := le_max_left _ _
      _ < max base.top x.2 + 1 := by linarith
  let wide : GeneralReference.CapacityDatum n :=
    { base with
      top := max base.top x.2 + 1
      bottom_lt_top := hwideTop
      subset := by
        intro w hw
        have hwbase := base.subset hw
        change w.1 ∈ base.domain.carrier ∧
          w.2 ∈ Ioo base.bottom (max base.top x.2 + 1)
        exact ⟨hwbase.1, hwbase.2.1, by
          exact lt_of_lt_of_le hwbase.2.2 (by linarith [le_max_left base.top x.2])⟩ }
  let sourceWide : GeneralReference.CapacityDatum n :=
    { wide with height := q, height_pos := hq }
  let targetWide := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange p a wide (q / a) ha (div_pos hq ha)
  have hxTop : x.2 < max base.top x.2 + 1 := by
    have hmax : x.2 ≤ max base.top x.2 := le_max_right _ _
    linarith
  have hxWide : x ∈ GeneralReference.cylinder wide.toReferenceCylinder := by
    change x ∈ base.domain.carrier ×ˢ Ioo base.bottom (max base.top x.2 + 1)
    exact ⟨hxdom, hxAbove, hxTop⟩
  let xWide : GeneralReference.cylinder sourceWide.toReferenceCylinder :=
    ⟨x, by simpa [sourceWide, wide] using hxWide⟩
  have hgeom := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange_spec p wide a q ha hq hqa
  dsimp only at hgeom
  rcases hgeom with ⟨_, _, _, _, _, _, _, _, _, _, hgeomRatio⟩
  have hImage :
      PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph p a base.bottom ha ''
        GeneralReference.cylinder sourceWide.toReferenceCylinder =
      GeneralReference.cylinder targetWide.toReferenceCylinder := by
    simpa [sourceWide, targetWide, wide] using hgeomRatio.1
  have hzWideMem :
      PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph p a base.bottom ha x ∈
        GeneralReference.cylinder targetWide.toReferenceCylinder := by
    rw [← hImage]
    exact ⟨x, xWide.property, rfl⟩
  let zWide : GeneralReference.cylinder targetWide.toReferenceCylinder :=
    ⟨PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph p a base.bottom ha x, hzWideMem⟩
  have hzWideVal : zWide.val = z.val := by
    simpa [zWide, x] using hright z.val
  let zWideCont : GeneralReference.continuation targetWide.domain targetWide.bottom :=
    ⟨z.val, by simpa [targetWide, wide, PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange] using z.property⟩
  have hzWideCont : zWideCont = z := by
    apply Subtype.ext
    rfl
  let xCont : GeneralReference.continuation base.domain base.bottom :=
    ⟨x, ⟨hxdom, hxAbove⟩⟩
  have hpotential := PParabolic.GeneralReference.capacitaryPotential_time_change hn p hp wide a q ha hq hqa
  dsimp only at hpotential
  rcases hpotential with ⟨_, hpotentialRatio⟩
  have hpotentialPoint := hpotentialRatio xWide
  have hpotentialPoint' :
      (GeneralReference.capacitaryPotential hn p hp sourceWide xWide : EReal) =
        (a : EReal) *
          (GeneralReference.capacitaryPotential hn p hp targetWide zWide : ℝ) := by
    simpa only [sourceWide, targetWide, zWide] using hpotentialPoint
  have hsourceChar :=
    (GeneralReference.capacitaryPotential_characterization hn p hp sourceWide
      (GeneralReference.capacitaryPotential hn p hp sourceWide)).2 rfl xWide
  have hsourceChar' :
      (GeneralReference.capacitaryPotential hn p hp sourceWide xWide : EReal) =
        GeneralReference.balayage p base.domain base.bottom
          (GeneralReference.compactObstacle source0) xCont := by
    simpa [sourceWide, wide, GeneralReference.compactObstacle] using hsourceChar
  have htargetChar :=
    (GeneralReference.capacitaryPotential_characterization hn p hp targetWide
      (GeneralReference.capacitaryPotential hn p hp targetWide)).2 rfl zWide
  have htargetChar' :
      (GeneralReference.capacitaryPotential hn p hp targetWide zWide : EReal) =
        GeneralReference.balayage p targetWide.domain targetWide.bottom
          (GeneralReference.compactObstacle targetWide) zWideCont := by
    simpa [zWideCont, hzWideVal] using htargetChar
  have htargetBal :
      GeneralReference.balayage p targetWide.domain targetWide.bottom
          (GeneralReference.compactObstacle targetWide) zWideCont =
        GeneralReference.balayage p target0.domain target0.bottom
          (GeneralReference.compactObstacle target0) z := by
    have htargetObstacle :
        GeneralReference.compactObstacle targetWide =
          GeneralReference.compactObstacle target0 := by
      rfl
    calc
      GeneralReference.balayage p targetWide.domain targetWide.bottom
          (GeneralReference.compactObstacle targetWide) zWideCont =
        GeneralReference.balayage p targetWide.domain targetWide.bottom
          (GeneralReference.compactObstacle target0) z := by
            rw [htargetObstacle, hzWideCont]
      _ = GeneralReference.balayage p target0.domain target0.bottom
          (GeneralReference.compactObstacle target0) z := by
            rfl
  refine ⟨xCont, rfl, ?_⟩
  calc
    GeneralReference.balayage p base.domain base.bottom
        (GeneralReference.compactObstacle source0) xCont =
      (GeneralReference.capacitaryPotential hn p hp sourceWide xWide : EReal) :=
        hsourceChar'.symm
    _ = (a : EReal) *
        (GeneralReference.capacitaryPotential hn p hp targetWide zWide : ℝ) :=
      hpotentialPoint'
    _ = (a : EReal) * GeneralReference.balayage p target0.domain target0.bottom
        (GeneralReference.compactObstacle target0) z := by
      rw [htargetChar', htargetBal]

private theorem time_change_balayage_representative_scaling {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (base source target : GeneralReference.CapacityDatum n) (a q : ℝ)
    (ha : 0 < a) (hq : 0 < q) (hqa : q ≤ a)
    (hsource : source = { base with height := q, height_pos := hq })
    (htarget : target = PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange p a base (q / a) ha (div_pos hq ha))
    (S : (Space n × ℝ) ≃ₜ (Space n × ℝ))
    (T : Space n × ℝ → Space n × ℝ)
    (hleft : ∀ x, T (S x) = x) (hright : ∀ z, S (T z) = z)
    (hSmap : S = PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph p a base.bottom ha) :
    ∃ u v : Space n × ℝ → ℝ,
      (∀ z : GeneralReference.continuation source.domain source.bottom,
        (u z.val : EReal) = GeneralReference.balayage p source.domain source.bottom
          (GeneralReference.compactObstacle source) z) ∧
      GeneralReference.HasZeroReferenceValues p source.domain source.bottom u ∧
      (∀ z : GeneralReference.continuation target.domain target.bottom,
        (v z.val : EReal) = GeneralReference.balayage p target.domain target.bottom
          (GeneralReference.compactObstacle target) z) ∧
      GeneralReference.HasZeroReferenceValues p target.domain target.bottom v ∧
      ∀ z : GeneralReference.continuation target.domain target.bottom,
        v z.val = a⁻¹ * u (T z.val) := by
  classical
  obtain ⟨u, hu, _, _, _, _, huzero, _, _⟩ :=
    GeneralReference.balayage_properties hn p hp source.domain source.bottom
      (GeneralReference.compactObstacle source)
  obtain ⟨v, hv, _, _, _, _, hvzero, _, _⟩ :=
    GeneralReference.balayage_properties hn p hp target.domain target.bottom
      (GeneralReference.compactObstacle target)
  refine ⟨u, v, hu, huzero, hv, hvzero, ?_⟩
  intro z
  obtain ⟨x, hxval, hbal⟩ :=
    PParabolic.GeneralReference.time_change_balayage_scaling_on_continuation hn p hp base source target a q
      ha hq hqa hsource htarget S T hleft hright hSmap z
  have huT : (u (T z.val) : EReal) =
      GeneralReference.balayage p source.domain source.bottom
        (GeneralReference.compactObstacle source) x := by
    simpa only [hxval] using hu x
  have hvz : (v z.val : EReal) =
      GeneralReference.balayage p target.domain target.bottom
        (GeneralReference.compactObstacle target) z := hv z
  have hvalue : v z.val = a⁻¹ * u (T z.val) := by
    have huScale : u (T z.val) = a * v z.val := by
      apply EReal.coe_injective
      calc
        (u (T z.val) : EReal) =
            GeneralReference.balayage p source.domain source.bottom
              (GeneralReference.compactObstacle source) x := huT
        _ = (a : EReal) *
            GeneralReference.balayage p target.domain target.bottom
              (GeneralReference.compactObstacle target) z := hbal
        _ = (a : EReal) * (v z.val : EReal) :=
          congrArg (fun y : EReal => (a : EReal) * y) hvz.symm
        _ = (a * v z.val : EReal) := by rfl
    calc
      v z.val = a⁻¹ * (a * v z.val) := by field_simp [ha.ne']
      _ = a⁻¹ * u (T z.val) := by rw [← huScale]
  exact hvalue

private theorem time_change_scaled_measure_is_riesz {n : ℕ}
    (p : Exponent) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (v : Space n × ℝ → ℝ) (hv : IsWeakSupersolution p U v)
    (μ : Measure U) (hμloc : IsLocallyFiniteMeasure μ)
    (hμreg : Measure.Regular μ)
    (G : Space n × ℝ → HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U v G)
    (hμ : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ y) =
        ∫ y : U, φ.val y.val ∂μ) :
    PParabolic.IsRieszMeasure p U v μ := by
  obtain ⟨G₀, hG₀m, hG₀E, hG₀int, huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient
      p hU v hv.1
  refine ⟨hμloc, hμreg, G, hG, ?_⟩
  intro φ
  have hInt := (huniq G hG.1 hG.2).2 φ.val φ.property.1 φ.property.2.1
    φ.property.2.2 |>.1
  exact ⟨hInt, hμ φ⟩

private theorem time_change_capacitary_measure_scaling {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (source target : GeneralReference.CapacityDatum n) (a : ℝ) (ha : 0 < a)
    (base : GeneralReference.CapacityDatum n) (q : ℝ) (hq : 0 < q) (hqa : q ≤ a)
    (hsource : source = { base with height := q, height_pos := hq })
    (htarget : target = PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange p a base (q / a) ha (div_pos hq ha))
    (S : (Space n × ℝ) ≃ₜ (Space n × ℝ))
    (T : Space n × ℝ → Space n × ℝ)
    (hleft : ∀ x, T (S x) = x) (hright : ∀ z, S (T z) = z)
    (hTmap : T = S.symm)
    (hSmap : S = PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph p a base.bottom ha)
    (himage : S '' GeneralReference.cylinder source.toReferenceCylinder =
      GeneralReference.cylinder target.toReferenceCylinder)
    (hK : target.compactSet = S '' source.compactSet)
    (hpot : ∀ z : GeneralReference.cylinder source.toReferenceCylinder,
      (GeneralReference.capacitaryPotential hn p hp source z : EReal) =
        (a : EReal) * (GeneralReference.capacitaryPotential hn p hp target
          ⟨S z.val, by
            rw [← himage]
            exact ⟨z.val, z.property, rfl⟩⟩ : ℝ)) :
    (∀ F : Set (Space n × ℝ), MeasurableSet F →
      F ⊆ GeneralReference.cylinder target.toReferenceCylinder →
      ENNReal.ofReal a *
        GeneralReference.capacitaryMeasure hn p hp target (Subtype.val ⁻¹' F) =
      GeneralReference.capacitaryMeasure hn p hp source
        (Subtype.val ⁻¹' (T '' F))) ∧
    GeneralReference.parabolicCapacity hn p hp source =
      ENNReal.ofReal a * GeneralReference.parabolicCapacity hn p hp target ∧
    (GeneralReference.parabolicCapacity hn p hp source).toReal =
      a * (GeneralReference.parabolicCapacity hn p hp target).toReal ∧
    ∃ u v : Space n × ℝ → ℝ,
      (∀ z : GeneralReference.continuation source.domain source.bottom,
        (u z.val : EReal) = GeneralReference.balayage p source.domain source.bottom
          (GeneralReference.compactObstacle source) z) ∧
      GeneralReference.HasZeroReferenceValues p source.domain source.bottom u ∧
      (∀ z : GeneralReference.continuation target.domain target.bottom,
        (v z.val : EReal) = GeneralReference.balayage p target.domain target.bottom
          (GeneralReference.compactObstacle target) z) ∧
      GeneralReference.HasZeroReferenceValues p target.domain target.bottom v ∧
      ∀ z : GeneralReference.continuation target.domain target.bottom,
        v z.val = a⁻¹ * u (T z.val) := by
  classical
  let U := GeneralReference.cylinder source.toReferenceCylinder
  let V := GeneralReference.cylinder target.toReferenceCylinder
  let s : ℝ := a ^ (2 - p.val) * 1 ^ p.val
  have hTintrinsic : T = PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0
      source.bottom 1 s := by
    have hT' := PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph_symm_eq_affineSpaceTime (n := n) p a source.bottom ha
    rw [hTmap, hSmap]
    have hsourceBottom : source.bottom = base.bottom := by rw [hsource]
    simpa [s, hsourceBottom] using hT'
  have hTU : T ⁻¹' U = V :=
    PParabolic.GeneralReference.preimage_inverse_eq_of_image_eq S T hleft hright U V himage
  have hUopen : IsOpen U := by
    change IsOpen (source.domain.carrier ×ˢ Ioo source.bottom source.top)
    exact source.domain.geometry.1.prod isOpen_Ioo
  have hVopen : IsOpen V := by
    change IsOpen (target.domain.carrier ×ˢ Ioo target.bottom target.top)
    exact target.domain.geometry.1.prod isOpen_Ioo
  have hUcont : U ⊆ GeneralReference.continuation source.domain source.bottom := by
    intro z hz
    change z.1 ∈ source.domain.carrier ∧ z.2 ∈ Ioo source.bottom source.top at hz
    change z.1 ∈ source.domain.carrier ∧ z.2 ∈ Ioi source.bottom
    exact ⟨hz.1, hz.2.1⟩
  obtain ⟨u, hu, _, hweak, _, _, huzero, _, _⟩ :=
    GeneralReference.balayage_properties hn p hp source.domain source.bottom
      (GeneralReference.compactObstacle source)
  have hweakU : IsWeakSupersolution p U u :=
    PParabolic.IsWeakSupersolution.restrict_open p
      (GeneralReference.continuation source.domain source.bottom) U
      (source.domain.geometry.1.prod isOpen_Ioi) hUopen hUcont u hweak
  let μ := PParabolic.rieszMeasure p U hUopen u hweakU
  have hμspec : PParabolic.IsRieszMeasure p U u μ :=
    PParabolic.rieszMeasure_spec p U hUopen u hweakU
  rcases hμspec with ⟨hμloc, hμreg, G, hG, hrep⟩
  have hμpotential : GeneralReference.IsPotentialRieszMeasure p U
      (fun z : U => GeneralReference.balayage p source.domain source.bottom
        (GeneralReference.compactObstacle source)
        ⟨z.val, hUcont z.property⟩) μ := by
    refine ⟨hUopen, u, ?_, ⟨hμloc, hμreg, G, hG, hrep⟩⟩
    intro z
    exact hu ⟨z.val, hUcont z.property⟩
  have hμsource : μ = GeneralReference.capacitaryMeasure hn p hp source :=
    (GeneralReference.capacitaryMeasure_characterization hn p hp source μ).mp hμpotential
  have htransport :=
    @PParabolic.Equation.Internal.LocalEnergy.Weak.intrinsic_scaling_open_measure n p
      U hUopen u hweakU G hG μ hμloc (fun φ => (hrep φ).2)
      a 1 source.bottom ha one_pos
  dsimp only at htransport
  rw [← hTintrinsic] at htransport
  rw [hTU] at htransport
  rcases htransport with ⟨hweakV, _, μv, hμvloc, ⟨Gv, hGv, hμv⟩, hscale⟩
  let hv : Space n × ℝ → ℝ := fun z => a⁻¹ * u (T z)
  have hweakV' : IsWeakSupersolution p V hv := by
    change IsWeakSupersolution p V (fun y => a⁻¹ * u (T y))
    exact hweakV
  have hGv' : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V hv Gv := by
    change PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V
      (fun y => a⁻¹ * u (T y)) Gv
    exact hGv
  have hμv' : ∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
      (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p hv Gv φ y) =
        ∫ y : V, φ.val y.val ∂μv := by
    change ∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
      (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
        (fun y => a⁻¹ * u (T y)) Gv φ y) = ∫ y : V, φ.val y.val ∂μv
    exact hμv
  have hμvRegular : Measure.Regular μv := by
    let : LocallyCompactSpace V := hVopen.locallyCompactSpace
    let : SigmaCompactSpace V := inferInstance
    let : IsLocallyFiniteMeasure μv := hμvloc
    exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μv
  have hμvRiesz : PParabolic.IsRieszMeasure p V hv μv :=
    PParabolic.GeneralReference.time_change_scaled_measure_is_riesz p V hVopen hv hweakV' μv hμvloc hμvRegular Gv hGv' hμv'
  have hpotentialTarget : GeneralReference.IsPotentialRieszMeasure p V
      (fun z : V => GeneralReference.balayage p target.domain target.bottom
        (GeneralReference.compactObstacle target)
        ⟨z.val, z.property.1, z.property.2.1⟩) μv := by
    refine ⟨hVopen, hv, ?_, hμvRiesz⟩
    intro z
    have hzSource : T z.val ∈ U := by
      have hz' : z.val ∈ T ⁻¹' U := by rw [hTU]; exact z.property
      exact hz'
    let zSource : GeneralReference.cylinder source.toReferenceCylinder :=
      ⟨T z.val, hzSource⟩
    let zTarget : GeneralReference.cylinder target.toReferenceCylinder := z
    have hSz : S (T z.val) = z.val := hright z.val
    have hpotz := hpot zSource
    have hcapSource : (GeneralReference.capacitaryPotential hn p hp source zSource : EReal) =
        GeneralReference.balayage p source.domain source.bottom
          (GeneralReference.compactObstacle source)
            ⟨zSource.val, zSource.property.1, zSource.property.2.1⟩ := by
      exact (GeneralReference.capacitaryPotential_characterization hn p hp source
        (GeneralReference.capacitaryPotential hn p hp source)).2 rfl zSource
    have hcapTarget : (GeneralReference.capacitaryPotential hn p hp target zTarget : EReal) =
        GeneralReference.balayage p target.domain target.bottom
          (GeneralReference.compactObstacle target)
            ⟨zTarget.val, zTarget.property.1, zTarget.property.2.1⟩ := by
      exact (GeneralReference.capacitaryPotential_characterization hn p hp target
        (GeneralReference.capacitaryPotential hn p hp target)).2 rfl zTarget
    have huBal : (u zSource.val : EReal) =
        GeneralReference.balayage p source.domain source.bottom
          (GeneralReference.compactObstacle source)
            ⟨zSource.val, zSource.property.1, zSource.property.2.1⟩ :=
      hu ⟨zSource.val, hUcont zSource.property⟩
    have hvBal : (hv zTarget.val : EReal) =
        GeneralReference.balayage p target.domain target.bottom
          (GeneralReference.compactObstacle target)
            ⟨zTarget.val, zTarget.property.1, zTarget.property.2.1⟩ := by
      have hvalue : hv zTarget.val = GeneralReference.capacitaryPotential hn p hp target zTarget := by
        let zS : GeneralReference.cylinder target.toReferenceCylinder :=
          ⟨S zSource.val, by
                rw [← himage]
                exact ⟨zSource.val, zSource.property, rfl⟩⟩
        have hpotReal : GeneralReference.capacitaryPotential hn p hp source zSource =
            a * GeneralReference.capacitaryPotential hn p hp target zS := by
          apply EReal.coe_injective
          simpa only [EReal.coe_mul] using hpotz
        have hzS : zS = zTarget := Subtype.ext hSz
        have hpotReal' : GeneralReference.capacitaryPotential hn p hp source zSource =
            a * GeneralReference.capacitaryPotential hn p hp target zTarget := by
          simpa only [hzS] using hpotReal
        have huReal : u zSource.val =
            GeneralReference.capacitaryPotential hn p hp source zSource := by
          apply EReal.coe_injective
          exact huBal.trans hcapSource.symm
        dsimp [hv]
        rw [huReal, hpotReal']
        field_simp [ha.ne']
      exact (congrArg (fun r : ℝ => (r : EReal)) hvalue).trans hcapTarget
    exact hvBal
  have hμvTarget : μv = GeneralReference.capacitaryMeasure hn p hp target :=
    (GeneralReference.capacitaryMeasure_characterization hn p hp target μv).mp hpotentialTarget
  have hmassFormula (F : Set (Space n × ℝ)) (hF : MeasurableSet F)
      (hFV : F ⊆ V) :
      μv (Subtype.val ⁻¹' F) =
        ENNReal.ofReal ((a * 1 ^ n)⁻¹) * μ (Subtype.val ⁻¹' (T '' F)) :=
    hscale F hF hFV
  have hpush : ∀ F : Set (Space n × ℝ), MeasurableSet F → F ⊆ V →
      ENNReal.ofReal a *
        GeneralReference.capacitaryMeasure hn p hp target (Subtype.val ⁻¹' F) =
      GeneralReference.capacitaryMeasure hn p hp source
        (Subtype.val ⁻¹' (T '' F)) := by
    intro F hF hFV
    have hmass := hmassFormula F hF hFV
    have hfactor : ENNReal.ofReal a * ENNReal.ofReal ((a * 1 ^ n)⁻¹) = 1 := by
      rw [one_pow, mul_one, ← ENNReal.ofReal_mul ha.le]
      rw [mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one]
    calc
      ENNReal.ofReal a *
          GeneralReference.capacitaryMeasure hn p hp target (Subtype.val ⁻¹' F) =
        ENNReal.ofReal a * μv (Subtype.val ⁻¹' F) := by rw [← hμvTarget]
      _ = ENNReal.ofReal a *
          (ENNReal.ofReal ((a * 1 ^ n)⁻¹) * μ (Subtype.val ⁻¹' (T '' F))) := by rw [hmass]
      _ = μ (Subtype.val ⁻¹' (T '' F)) := by rw [← mul_assoc, hfactor, one_mul]
      _ = GeneralReference.capacitaryMeasure hn p hp source
          (Subtype.val ⁻¹' (T '' F)) := by rw [← hμsource]
  have hKinv : T '' target.compactSet = source.compactSet := by
    rw [hK, Set.image_image]
    rw [show (fun x => T (S x)) = id from funext hleft]
    exact Set.image_id _
  have hmassK := hpush target.compactSet target.isCompact.measurableSet target.subset
  have hmassK' : ENNReal.ofReal a *
        GeneralReference.capacitaryMeasure hn p hp target
          (Subtype.val ⁻¹' target.compactSet) =
      GeneralReference.capacitaryMeasure hn p hp source
        (Subtype.val ⁻¹' source.compactSet) := by
    simpa only [hKinv] using hmassK
  have hcapacity : GeneralReference.parabolicCapacity hn p hp source =
      ENNReal.ofReal a * GeneralReference.parabolicCapacity hn p hp target := by
    simpa only [GeneralReference.parabolicCapacity] using hmassK'.symm
  have hcapacityReal :
      (GeneralReference.parabolicCapacity hn p hp source).toReal =
        a * (GeneralReference.parabolicCapacity hn p hp target).toReal := by
    rw [hcapacity, ENNReal.toReal_mul]
    simp [ENNReal.toReal_ofReal ha.le]
  obtain ⟨u₀, v₀, hu₀, huzero₀, hv₀, hvzero₀, hrep₀⟩ :=
    PParabolic.GeneralReference.time_change_balayage_representative_scaling hn p hp base source target a q
      ha hq hqa hsource htarget S T hleft hright hSmap
  exact ⟨hpush, hcapacity, hcapacityReal,
    ⟨u₀, v₀, hu₀, huzero₀, hv₀, hvzero₀, hrep₀⟩⟩

/-- In dimension at least two and the Wiener exponent range, use a positive height scale a with 0 <
h ≤ a. For both heights, the physical potential is a times the normalized potential composed
with S. On the normalized cylinder, the pushforward of the physical measure under S equals a
times the normalized measure. The physical capacities equal a times the normalized capacities
(forthcoming revision of arXiv:2610.26466, `eq:height-capacity-scaling`). The zero-reference representatives obey the
same potential scaling. -/
theorem capacitaryMeasure_mass_time_change {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n) (a h : ℝ)
    (ha : 0 < a) (hh : 0 < h) (hha : h ≤ a) :
    let S := PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph p a d.bottom ha
    let d₁ := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange p a d 1 ha (by norm_num)
    let dη := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange p a d (h / a) ha (div_pos hh ha)
    let dA : GeneralReference.CapacityDatum n := { d with height := a, height_pos := ha }
    let dh : GeneralReference.CapacityDatum n := { d with height := h, height_pos := hh }
    (∀ z : GeneralReference.cylinder d.toReferenceCylinder,
      (GeneralReference.capacitaryPotential hn p hp dA z : EReal) =
        (a : EReal) * (GeneralReference.capacitaryPotential hn p hp d₁
          ⟨S z.val, by
            have hgeom := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange_spec p d a h ha hh hha
            rcases hgeom with ⟨_, _, _, _, _, _, _, _, _, himage, _⟩
            rw [← himage.1]
            exact ⟨z.val, z.property, rfl⟩⟩ : ℝ)) ∧
    (∀ z : GeneralReference.cylinder d.toReferenceCylinder,
      (GeneralReference.capacitaryPotential hn p hp dh z : EReal) =
        (a : EReal) * (GeneralReference.capacitaryPotential hn p hp dη
          ⟨S z.val, by
            have hgeom := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange_spec p d a h ha hh hha
            rcases hgeom with ⟨_, _, _, _, _, _, _, _, _, _, himage⟩
            rw [← himage.1]
            exact ⟨z.val, z.property, rfl⟩⟩ : ℝ)) ∧
    (∀ F : Set (Space n × ℝ), MeasurableSet F →
      F ⊆ GeneralReference.cylinder d₁.toReferenceCylinder →
      ENNReal.ofReal a * GeneralReference.capacitaryMeasure hn p hp d₁
        (Subtype.val ⁻¹' F) =
      GeneralReference.capacitaryMeasure hn p hp dA
        (Subtype.val ⁻¹' ((S.symm : Space n × ℝ → Space n × ℝ) '' F))) ∧
    (∀ F : Set (Space n × ℝ), MeasurableSet F →
      F ⊆ GeneralReference.cylinder dη.toReferenceCylinder →
      ENNReal.ofReal a * GeneralReference.capacitaryMeasure hn p hp dη
        (Subtype.val ⁻¹' F) =
      GeneralReference.capacitaryMeasure hn p hp dh
        (Subtype.val ⁻¹' ((S.symm : Space n × ℝ → Space n × ℝ) '' F))) ∧
    GeneralReference.parabolicCapacity hn p hp dA =
      ENNReal.ofReal a * GeneralReference.parabolicCapacity hn p hp d₁ ∧
    GeneralReference.parabolicCapacity hn p hp dh =
      ENNReal.ofReal a * GeneralReference.parabolicCapacity hn p hp dη ∧
    (GeneralReference.parabolicCapacity hn p hp dA).toReal =
      a * (GeneralReference.parabolicCapacity hn p hp d₁).toReal ∧
    (GeneralReference.parabolicCapacity hn p hp dh).toReal =
      a * (GeneralReference.parabolicCapacity hn p hp dη).toReal ∧
    (∃ uA u₁ : Space n × ℝ → ℝ,
      (∀ z : GeneralReference.continuation dA.domain dA.bottom,
        (uA z.val : EReal) = GeneralReference.balayage p dA.domain dA.bottom
          (GeneralReference.compactObstacle dA) z) ∧
      GeneralReference.HasZeroReferenceValues p dA.domain dA.bottom uA ∧
      (∀ z : GeneralReference.continuation d₁.domain d₁.bottom,
        (u₁ z.val : EReal) = GeneralReference.balayage p d₁.domain d₁.bottom
          (GeneralReference.compactObstacle d₁) z) ∧
      GeneralReference.HasZeroReferenceValues p d₁.domain d₁.bottom u₁ ∧
      ∀ z : GeneralReference.continuation d₁.domain d₁.bottom,
        u₁ z.val = a⁻¹ * uA
          ((S.symm : Space n × ℝ → Space n × ℝ) z.val)) ∧
    (∃ uh uη : Space n × ℝ → ℝ,
      (∀ z : GeneralReference.continuation dh.domain dh.bottom,
        (uh z.val : EReal) = GeneralReference.balayage p dh.domain dh.bottom
          (GeneralReference.compactObstacle dh) z) ∧
      GeneralReference.HasZeroReferenceValues p dh.domain dh.bottom uh ∧
      (∀ z : GeneralReference.continuation dη.domain dη.bottom,
        (uη z.val : EReal) = GeneralReference.balayage p dη.domain dη.bottom
          (GeneralReference.compactObstacle dη) z) ∧
      GeneralReference.HasZeroReferenceValues p dη.domain dη.bottom uη ∧
      ∀ z : GeneralReference.continuation dη.domain dη.bottom,
        uη z.val = a⁻¹ * uh
          ((S.symm : Space n × ℝ → Space n × ℝ) z.val)) := by
  classical
  dsimp only
  let S : (Space n × ℝ) ≃ₜ (Space n × ℝ) := PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph p a d.bottom ha
  let d₁ := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange p a d 1 ha (by norm_num)
  let dη := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange p a d (h / a) ha (div_pos hh ha)
  let dA : GeneralReference.CapacityDatum n := { d with height := a, height_pos := ha }
  let dh : GeneralReference.CapacityDatum n := { d with height := h, height_pos := hh }
  let T : Space n × ℝ → Space n × ℝ := S.symm
  have hleft (x : Space n × ℝ) : T (S x) = x := by
    dsimp [T]
    exact S.symm_apply_apply x
  have hright (z : Space n × ℝ) : S (T z) = z := by
    dsimp [T]
    exact S.apply_symm_apply z
  rcases PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange_spec p d a h ha hh hha with
    ⟨_, _, _, _, _, _, hsets, _, _, himage₁, himageη⟩
  have hK₁ : d₁.compactSet = S '' dA.compactSet := by
    simpa [dA, S] using hsets.1
  have hKη : dη.compactSet = S '' dh.compactSet := by
    simpa [dh, S] using hsets.2
  have hImage₁ : S '' GeneralReference.cylinder dA.toReferenceCylinder =
      GeneralReference.cylinder d₁.toReferenceCylinder := by
    simpa [dA, S] using himage₁.1
  have hImageη : S '' GeneralReference.cylinder dh.toReferenceCylinder =
      GeneralReference.cylinder dη.toReferenceCylinder := by
    simpa [dh, S] using himageη.1
  have hheight₁ : d₁.height = dA.height / a := by
    change (1 : ℝ) = a / a
    field_simp [ha.ne']
  have hheightη : dη.height = dh.height / a := rfl
  have hquot₁ : a / a = 1 := by field_simp [ha.ne']
  have htarget₁ : d₁ = PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange p a d (a / a) ha (div_pos ha ha) := by
    simpa [d₁] using
      (PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange_height_congr p a d ha hquot₁.symm one_pos (div_pos ha ha))
  have hsource₁ : dA = { d with height := a, height_pos := ha } := rfl
  have hsourceη : dh = { d with height := h, height_pos := hh } := rfl
  have htargetη : dη = PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange p a d (h / a) ha (div_pos hh ha) := rfl
  rcases PParabolic.GeneralReference.capacitaryPotential_time_change hn p hp d a h ha hh hha with
    ⟨hpot₁, hpotη⟩
  have hmass₁ := PParabolic.GeneralReference.time_change_capacitary_measure_scaling hn p hp dA d₁ a ha d a
    ha le_rfl hsource₁ htarget₁ S T hleft hright rfl rfl hImage₁ hK₁ hpot₁
  have hmassη := PParabolic.GeneralReference.time_change_capacitary_measure_scaling hn p hp dh dη a ha d h
    hh hha hsourceη htargetη S T hleft hright rfl rfl hImageη hKη hpotη
  exact ⟨hpot₁, hpotη, hmass₁.1, hmassη.1,
    hmass₁.2.1, hmassη.2.1, hmass₁.2.2.1, hmassη.2.2.1,
    hmass₁.2.2.2, hmassη.2.2.2⟩

end PParabolic.GeneralReference

end
