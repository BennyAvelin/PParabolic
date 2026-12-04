/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Existence.Evolution.HomogeneousSemigroup
public import PParabolic.GeneralReference.ReferenceDomain
import PParabolic.Supersolutions.Continuation.HomogeneousRay
import PParabolic.Supersolutions.Continuation.PastedEnergy
public import PParabolic.Supersolutions.Continuation.SeamPairings
import PParabolic.Regularity.Singular.Lower.RawOrder
import PParabolic.Supersolutions.Continuation.SignedDifference
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.UnifTight
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! The ordered limit of homogeneous continuations approaching the top time.-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PParabolic.Supersolutions.Internal.Continuation

private theorem continue_ae_le_of_time_sections
    {n : ℕ} {D : Set (PParabolic.Space n)} {a c : ℝ}
    {f g : PParabolic.Space n × ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (D ×ˢ Ioo a c)))
    (hg : AEStronglyMeasurable g (volume.restrict (D ×ˢ Ioo a c)))
    (hsections : ∀ᵐ t ∂volume.restrict (Ioo a c),
      ∀ᵐ x ∂volume.restrict D, f (x, t) ≤ g (x, t)) :
    f ≤ᵐ[volume.restrict (D ×ˢ Ioo a c)] g := by
  have hmeasure : (volume.restrict D).prod (volume.restrict (Ioo a c)) =
      volume.restrict (D ×ˢ Ioo a c) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hf' : AEStronglyMeasurable f ((volume.restrict D).prod
      (volume.restrict (Ioo a c))) := by
    rw [hmeasure]
    exact hf
  have hg' : AEStronglyMeasurable g ((volume.restrict D).prod
      (volume.restrict (Ioo a c))) := by
    rw [hmeasure]
    exact hg
  have hprod := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.ae_le_of_spatial_sections hf' hg' hsections
  rw [hmeasure] at hprod
  exact hprod

private theorem continue_semigroup_eq_finite_path
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (a S : ℝ) (haS : a < S)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (t : PParabolic.FunctionSpaces.Evolution.Time a S) :
    PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D a
      ⟨t.val - a, sub_nonneg.mpr (le_of_lt t.property.1)⟩ g =
      PParabolic.Equation.Evolution.homogeneousPath hn p hp D a g S haS
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
  obtain ⟨V, _hVinit, _hVcont, hVsemi, hpathFacts⟩ :=
    PParabolic.Supersolutions.Internal.Continuation.exists_homogeneous_ray_path hn p hp D a g
  obtain ⟨_z, _d, _U, _G, _hWitness, _hRepresentatives, _hEnergy, hpath⟩ :=
    hpathFacts S haS
  let tI : Set.Ici a := ⟨t.val, le_of_lt t.property.1⟩
  calc
    _ = V tI := (hVsemi tI).symm
    _ = PParabolic.Equation.Evolution.homogeneousPath hn p hp D a g S haS
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := hpath t

private theorem continue_ae_eq_of_valueLp_eq {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (f g : PParabolic.FunctionSpaces.ValueLp D.carrier) (h : f = g) :
    (f : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier]
      (g : PParabolic.Space n → ℝ) := by
  have hfg : (f : PParabolic.Space n → ℝ) ≤ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier]
      (g : PParabolic.Space n → ℝ) := (Lp.coeFn_le f g).mpr (le_of_eq h)
  have hgf : (g : PParabolic.Space n → ℝ) ≤ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier]
      (f : PParabolic.Space n → ℝ) := (Lp.coeFn_le g f).mpr (le_of_eq h.symm)
  filter_upwards [hfg, hgf] with x hfgx hgfx
  exact le_antisymm hfgx hgfx

private theorem continue_ray_semigroup_value {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {τ M : ℝ} (hM : 0 ≤ M)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M)
    (ray : PParabolic.Supersolutions.Internal.Continuation.HomogeneousSeamRay hn p hp D τ M hM g hg)
    {S t : ℝ} (hτt : τ < t) (htS : t < S) :
    ray.V ⟨t, le_of_lt hτt⟩ =
      PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D τ
        ⟨t - τ, sub_nonneg.mpr hτt.le⟩ g := by
  let t' : PParabolic.FunctionSpaces.Evolution.Time τ S :=
    ⟨t, hτt, htS⟩
  have hτS : τ < S := lt_trans hτt htS
  have hVpath := ray.same_path S hτS t'
  have hpath := continue_semigroup_eq_finite_path hn p hp D τ S hτS g t'
  change ray.V ⟨t, le_of_lt hτt⟩ = _ at hVpath
  calc
    ray.V ⟨t, le_of_lt hτt⟩ =
        PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t') := hVpath
    _ = PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D τ
        ⟨t - τ, sub_nonneg.mpr hτt.le⟩ g := hpath.symm

private theorem continue_rays_order_at_time {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {τi τj Mi Mj : ℝ} (hMi : 0 ≤ Mi) (hMj : 0 ≤ Mj)
    (gi gj : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hgi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ gi x ∧ gi x ≤ Mi)
    (hgj : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ gj x ∧ gj x ≤ Mj)
    (rayi : PParabolic.Supersolutions.Internal.Continuation.HomogeneousSeamRay hn p hp D τi Mi hMi gi hgi)
    (rayj : PParabolic.Supersolutions.Internal.Continuation.HomogeneousSeamRay hn p hp D τj Mj hMj gj hgj)
    (hτij : τi < τj)
    (hinit : rayi.V ⟨τj, le_of_lt hτij⟩ ≤ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] gj)
    {t : ℝ} (htj : τj < t) :
    rayi.V ⟨t, le_of_lt (lt_trans hτij htj)⟩ ≤ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        rayj.V ⟨t, le_of_lt htj⟩ := by
  let δ : Set.Ici (0 : ℝ) := ⟨τj - τi, sub_nonneg.mpr hτij.le⟩
  let η : Set.Ici (0 : ℝ) := ⟨t - τj, sub_nonneg.mpr htj.le⟩
  let ξ : Set.Ici (0 : ℝ) := ⟨t - τi, sub_nonneg.mpr (lt_trans hτij htj).le⟩
  have hsum : (⟨δ.val + η.val, by
      change 0 ≤ δ.val + η.val
      exact add_nonneg δ.property η.property⟩ : Set.Ici (0 : ℝ)) = ξ := by
    apply Subtype.ext
    dsimp [δ, η, ξ]
    ring
  have hbase : τi + δ.val = τj := by
    dsimp [δ]
    ring
  have hrestart := PParabolic.Equation.Evolution.homogeneousSemigroup_add hn p hp D τi δ η gi
  have hrestart' :
      PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D τi ξ gi =
        PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D τj η
          (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D τi δ gi) := by
    rw [hbase] at hrestart
    simpa only [← hsum] using hrestart
  have hleftτ := continue_ray_semigroup_value hn p hp D hMi gi hgi rayi
    hτij (lt_trans htj (by linarith : t < t + 1))
  have hleftt := continue_ray_semigroup_value hn p hp D hMi gi hgi rayi
    (lt_trans hτij htj) (by linarith : t < t + 1)
  have hrightt := continue_ray_semigroup_value hn p hp D hMj gj hgj rayj
    htj (by linarith : t < t + 1)
  have hshift : PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D τi ξ gi =
      PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D τi
        ⟨t - τi, sub_nonneg.mpr (lt_trans hτij htj).le⟩ gi := by
    rfl
  have hinitial : PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D τi δ gi =
      rayi.V ⟨τj, le_of_lt hτij⟩ := hleftτ.symm
  have hrestartValue' :
      PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D τi
          ⟨t - τi, sub_nonneg.mpr (lt_trans hτij htj).le⟩ gi =
        PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D τj η
          (rayi.V ⟨τj, le_of_lt hτij⟩) := by
    rw [← hshift, hrestart']
    rw [← hinitial]
  have hTS : τj < t + 1 := lt_trans htj (by linarith)
  let S := t + 1
  let t' : PParabolic.FunctionSpaces.Evolution.Time τj S := ⟨t, htj, by dsimp [S]; linarith⟩
  have horder := PParabolic.Supersolutions.Internal.Continuation.homogeneous_continuation_order hn p hp D τj S hTS
    (rayi.V ⟨τj, le_of_lt hτij⟩) gj hinit (PParabolic.FunctionSpaces.Evolution.Time.toClosed t')
  have hleftFinite := continue_semigroup_eq_finite_path hn p hp D τj S hTS
    (rayi.V ⟨τj, le_of_lt hτij⟩) t'
  have hrightFinite := continue_semigroup_eq_finite_path hn p hp D τj S hTS gj t'
  have hcompare : PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D τj η
      (rayi.V ⟨τj, le_of_lt hτij⟩) ≤ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier]
      PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D τj η gj := by
    filter_upwards [horder] with x hx
    rw [hleftFinite, hrightFinite]
    exact hx
  have hleftRaw := continue_ae_eq_of_valueLp_eq D
    (rayi.V ⟨t, le_of_lt (lt_trans hτij htj)⟩)
    (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D τi
      ⟨t - τi, sub_nonneg.mpr (lt_trans hτij htj).le⟩ gi) hleftt
  have hrightRaw := continue_ae_eq_of_valueLp_eq D
    (rayj.V ⟨t, le_of_lt htj⟩)
    (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D τj η gj) hrightt
  filter_upwards [hleftRaw, hrightRaw, hcompare] with x hleft hright hcmp
  rw [hleft, hrestartValue', hright]
  exact hcmp

private theorem continue_finite_horizon_representation {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {τ M : ℝ} (hM : 0 ≤ M)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M)
    (ray : PParabolic.Supersolutions.Internal.Continuation.HomogeneousSeamRay hn p hp D τ M hM g hg)
    {S : ℝ} (hτS : τ < S) :
    ∀ᵐ t ∂volume.restrict (Ioo τ S),
      ∀ ht : t ∈ Ioo τ S,
        (fun x => ray.v (x, t)) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS).interior
            ⟨t, ht.1, ht.2⟩ := by
  let P : ℝ → Prop := fun t => ∀ ht : t ∈ Ioo τ S,
    (fun x => ray.v (x, t)) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier]
      (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS).interior ⟨t, ht.1, ht.2⟩
  have htime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S, P t.val := by
    filter_upwards [(ray.finite_horizons S hτS).2.1] with t hfinite
    intro ht
    have ht' : (⟨t.val, ht.1, ht.2⟩ :
        PParabolic.FunctionSpaces.Evolution.Time τ S) = t := Subtype.ext rfl
    simpa only [P, ht'] using hfinite
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp htime

private theorem continue_future_raw_order {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {τi τj Mi Mj : ℝ} (hMi : 0 ≤ Mi) (hMj : 0 ≤ Mj)
    (gi gj : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hgi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ gi x ∧ gi x ≤ Mi)
    (hgj : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ gj x ∧ gj x ≤ Mj)
    (rayi : PParabolic.Supersolutions.Internal.Continuation.HomogeneousSeamRay hn p hp D τi Mi hMi gi hgi)
    (rayj : PParabolic.Supersolutions.Internal.Continuation.HomogeneousSeamRay hn p hp D τj Mj hMj gj hgj)
    (hτij : τi < τj)
    (hinit : rayi.V ⟨τj, le_of_lt hτij⟩ ≤ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] gj) :
    ∀ᵐ t ∂volume.restrict (Ioi τj),
      ∀ᵐ x ∂volume.restrict D.carrier, rayi.v (x, t) ≤ rayj.v (x, t) := by
  classical
  let intervals : ℕ → Set ℝ := fun k => Ioo τj (τj + (k : ℝ) + 1)
  have hcover : (⋃ k, intervals k) = Ioi τj := by
    ext t
    constructor
    · intro ht
      rcases mem_iUnion.mp ht with ⟨k, hk⟩
      exact hk.1
    · intro ht
      obtain ⟨k, hk⟩ := exists_nat_gt (t - τj)
      refine mem_iUnion.mpr ⟨k, ?_⟩
      dsimp [intervals]
      constructor
      · exact ht
      · have hk' : t - τj < (k : ℝ) := hk
        linarith
  have hinterval (k : ℕ) :
      ∀ᵐ t ∂volume.restrict (intervals k),
        ∀ᵐ x ∂volume.restrict D.carrier, rayi.v (x, t) ≤ rayj.v (x, t) := by
    let S : ℝ := τj + (k : ℝ) + 1
    have hτjS : τj < S := by
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      dsimp [S]
      linarith
    have hτiS : τi < S := lt_trans hτij hτjS
    have hrepI := continue_finite_horizon_representation hn p hp D hMi gi hgi rayi hτiS
    have hrepJ := continue_finite_horizon_representation hn p hp D hMj gj hgj rayj hτjS
    have hsubI : intervals k ⊆ Ioo τi S := by
      intro t ht
      exact ⟨lt_trans hτij ht.1, by simpa [S, intervals] using ht.2⟩
    have hsubJ : intervals k ⊆ Ioo τj S := by
      intro t ht
      simpa [S, intervals] using ht
    have hrepI' := hrepI.filter_mono (ae_mono
      (Measure.restrict_mono hsubI le_rfl))
    have hrepJ' := hrepJ.filter_mono (ae_mono
      (Measure.restrict_mono hsubJ le_rfl))
    have hsections : ∀ᵐ t ∂volume.restrict (intervals k),
        ∀ᵐ x ∂volume.restrict D.carrier, rayi.v (x, t) ≤ rayj.v (x, t) := by
      filter_upwards [ae_restrict_mem (by simp [intervals]), hrepI', hrepJ'] with t ht hri hrj
      have htimeOrder := continue_rays_order_at_time hn p hp D hMi hMj gi gj
        hgi hgj rayi rayj hτij hinit ht.1
      have htI := hsubI ht
      have htJ := hsubJ ht
      have hriT := hri htI
      have hrjT := hrj htJ
      let ti : PParabolic.FunctionSpaces.Evolution.Time τi S := ⟨t, htI.1, htI.2⟩
      let tj : PParabolic.FunctionSpaces.Evolution.Time τj S := ⟨t, htJ.1, htJ.2⟩
      have hVi := continue_ae_eq_of_valueLp_eq D
        (rayi.V ⟨t, htI.1.le⟩)
        ((PParabolic.Equation.Evolution.homogeneousPath hn p hp D τi gi S hτiS).interior ti)
        (rayi.same_path S hτiS ti)
      have hVj := continue_ae_eq_of_valueLp_eq D
        (rayj.V ⟨t, htJ.1.le⟩)
        ((PParabolic.Equation.Evolution.homogeneousPath hn p hp D τj gj S hτjS).interior tj)
        (rayj.same_path S hτjS tj)
      have hrawI : (fun x => rayi.V ⟨t, htI.1.le⟩ x) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => rayi.v (x, t) :=
        hVi.trans hriT.symm
      have hrawJ : (fun x => rayj.V ⟨t, htJ.1.le⟩ x) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => rayj.v (x, t) :=
        hVj.trans hrjT.symm
      filter_upwards [hrawI, hrawJ, htimeOrder] with x hxi hxj horder
      rw [← hxi, ← hxj]
      exact horder
    exact hsections
  have hfuture : ∀ᵐ t ∂volume.restrict (⋃ k, intervals k),
      ∀ᵐ x ∂volume.restrict D.carrier, rayi.v (x, t) ≤ rayj.v (x, t) :=
    (ae_restrict_iUnion_iff _ _).2 hinterval
  rw [hcover] at hfuture
  exact hfuture

private theorem continue_middle_raw_order {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T τi τj M : ℝ} (hbτi : b < τi) (hτjT : τj < T)
    (hM : 0 ≤ M)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M)
    (ray : PParabolic.Supersolutions.Internal.Continuation.HomogeneousSeamRay hn p hp D τi M hM g hg)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsource : PParabolic.IsWeakSupersolutionWith p
      (D.carrier ×ˢ Ioo b T) u G)
    (hτiT : τi < T)
    (hpathOrder : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τi T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τi g T hτiT
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) x ≤ u (x, t.val)) :
    (∀ᵐ t ∂volume.restrict (Ioo τi τj),
      ∀ᵐ x ∂volume.restrict D.carrier, ray.v (x, t) ≤ u (x, t)) ∧
    ray.v ≤ᵐ[volume.restrict (D.carrier ×ˢ Ioo τi τj)] u := by
  let P : ℝ → Prop := fun t => ∀ ht : t ∈ Ioo τi T,
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τi g T hτiT
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed
          ⟨t, ht.1, ht.2⟩)) x ≤ u (x, t)
  have htime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τi T, P t.val := by
    filter_upwards [hpathOrder] with t horder
    intro ht
    have ht' : (⟨t.val, ht.1, ht.2⟩ :
        PParabolic.FunctionSpaces.Evolution.Time τi T) = t := Subtype.ext rfl
    simpa only [P, ht'] using horder
  have horderReal :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp htime
  have hrep := continue_finite_horizon_representation hn p hp D hM g hg ray hτiT
  have hsub : Ioo τi τj ⊆ Ioo τi T := by
    intro t ht
    exact ⟨ht.1, lt_trans ht.2 hτjT⟩
  have horderSmall := horderReal.filter_mono
    (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hrepSmall := hrep.filter_mono
    (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hsourceLarge : AEStronglyMeasurable u
      ((volume.restrict D.carrier).prod (volume.restrict (Ioo b T))) := by
    have hsource' : AEStronglyMeasurable u
        (volume.restrict (D.carrier ×ˢ Ioo b T)) := hsource.1.1
    have hmeasure : (volume.restrict D.carrier).prod (volume.restrict (Ioo b T)) =
        volume.restrict (D.carrier ×ˢ Ioo b T) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hmeasure]
    exact hsource'
  have hrayLarge : AEStronglyMeasurable ray.v
      ((volume.restrict D.carrier).prod (volume.restrict (Ioo τi T))) := by
    exact (ray.finite_horizons T hτiT).1.value_memLp.aestronglyMeasurable
  have htimeSubset : Ioo τi τj ⊆ Ioo b T := by
    intro t ht
    exact ⟨lt_trans hbτi ht.1, lt_trans ht.2 hτjT⟩
  have hmeasureSource :
      (volume.restrict D.carrier).prod (volume.restrict (Ioo τi τj)) ≤
        (volume.restrict D.carrier).prod (volume.restrict (Ioo b T)) :=
    Measure.prod_mono le_rfl (Measure.restrict_mono htimeSubset le_rfl)
  have hmeasureRay :
      (volume.restrict D.carrier).prod (volume.restrict (Ioo τi τj)) ≤
        (volume.restrict D.carrier).prod (volume.restrict (Ioo τi T)) :=
    Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl)
  have hsourceSmall := hsourceLarge.mono_measure hmeasureSource
  have hraySmall := hrayLarge.mono_measure hmeasureRay
  have hmeasureSmall :
      (volume.restrict D.carrier).prod (volume.restrict (Ioo τi τj)) =
        volume.restrict (D.carrier ×ˢ Ioo τi τj) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hsourceSmall' : AEStronglyMeasurable u
      (volume.restrict (D.carrier ×ˢ Ioo τi τj)) := by
    rw [← hmeasureSmall]
    exact hsourceSmall
  have hraySmall' : AEStronglyMeasurable ray.v
      (volume.restrict (D.carrier ×ˢ Ioo τi τj)) := by
    rw [← hmeasureSmall]
    exact hraySmall
  have hsections : ∀ᵐ t ∂volume.restrict (Ioo τi τj),
      ∀ᵐ x ∂volume.restrict D.carrier, ray.v (x, t) ≤ u (x, t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, horderSmall, hrepSmall]
      with t ht horder hrep
    have htT : t ∈ Ioo τi T := ⟨ht.1, lt_trans ht.2 hτjT⟩
    have horder_t := horder htT
    have hrep_t := hrep htT
    filter_upwards [horder_t, hrep_t] with x hx hval
    rw [hval]
    exact hx
  exact ⟨hsections,
    continue_ae_le_of_time_sections hraySmall' hsourceSmall' hsections⟩

set_option linter.style.haveILetI false in
private theorem continue_finite_cylinder_measure {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b S : ℝ) (_hbS : b < S) :
    IsFiniteMeasure (volume.restrict (D.carrier ×ˢ Ioo b S)) := by
  letI : IsFiniteMeasure (volume.restrict D.carrier) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact D.geometry.2.2.1.measure_lt_top⟩
  letI : IsFiniteMeasure (volume.restrict (Ioo b S)) := ⟨by
    rw [Measure.restrict_apply_univ]
    have hbounded : Bornology.IsBounded (Ioo b S) :=
      (isCompact_Icc : IsCompact (Icc b S)).isBounded.subset Ioo_subset_Icc_self
    exact hbounded.measure_lt_top⟩
  have hmeasure : (volume.restrict D.carrier).prod (volume.restrict (Ioo b S)) =
      volume.restrict (D.carrier ×ˢ Ioo b S) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hfinite : IsFiniteMeasure
      ((volume.restrict D.carrier).prod (volume.restrict (Ioo b S))) := inferInstance
  rw [← hmeasure]
  exact hfinite

set_option linter.style.haveILetI false in
/-- the literal pastes are
ordered almost everywhere and converge monotonically almost everywhere to an
almost-everywhere bounded limit. The limit equals the source at every point of
the original cylinder, and the pastes converge in Lp on each finite cylinder.-/
theorem continue_ordered_limit {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T M : ℝ} (_hbt : b < T) (hM : 0 ≤ M)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsource : PParabolic.IsWeakSupersolutionWith p
      (D.carrier ×ˢ Ioo b T) u G)
    (hsourceBound : ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioo b T),
      0 ≤ u y ∧ u y ≤ M)
    (w : ℝ → PParabolic.SobolevZero p D.geometry.1)
    (τ : ℕ → ℝ) (g : ℕ → PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hτmono : StrictMono τ) (hτlim : Tendsto τ atTop (𝓝 T))
    (hgood : ∀ j, τ j ∈ Ioo b T ∧
      (g j : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (fun x => u (x, τ j)) ∧
      ((w (τ j)).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (fun x => u (x, τ j)) ∧
      Tendsto
        (fun δ : ℝ => PParabolic.Analysis.Internal.movingTimeAverage δ
          (Set.indicator (Ioo b T) w) (τ j))
        (𝓝[>] (0 : ℝ)) (𝓝 ((Set.indicator (Ioo b T) w) (τ j))))
    (hgbound : ∀ j,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        0 ≤ g j x ∧ g j x ≤ M)
    (ray : ∀ j, PParabolic.Supersolutions.Internal.Continuation.HomogeneousSeamRay hn p hp D (τ j) M hM (g j) (hgbound j))
    (hcomparison : ∀ i,
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (τ i) T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          (PParabolic.Equation.Evolution.homogeneousPath hn p hp D (τ i) (g i) T (hgood i).1.2
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) x ≤ u (x, t.val)) ∧
      ∀ σ (hτiσ : τ i < σ) (_hσT : σ < T)
        (_hactual : ((w σ).val.fst : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (fun x => u (x, σ)))
        (_havg : Tendsto
          (fun δ : ℝ => PParabolic.Analysis.Internal.movingTimeAverage δ
            (Set.indicator (Ioo b T) w) σ)
          (𝓝[>] (0 : ℝ)) (𝓝 ((Set.indicator (Ioo b T) w) σ))),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          (ray i).V ⟨σ, le_of_lt hτiσ⟩ x ≤ u (x, σ))
    (hpasteWeak : ∀ j,
      PParabolic.IsWeakSupersolutionWith p (D.carrier ×ˢ Ioi b)
        (fun y => if y.2 < τ j then u y else (ray j).v y)
        (fun y => if y.2 < τ j then G y else (ray j).K y))
    (hpasteBound : ∀ j,
      ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioi b),
        0 ≤ (if y.2 < τ j then u y else (ray j).v y) ∧
          (if y.2 < τ j then u y else (ray j).v y) ≤ M) :
    (let Uj : ℕ → PParabolic.Space n × ℝ → ℝ :=
      fun j y => if y.2 < τ j then u y else (ray j).v y
     ;
     (∀ i j, i ≤ j →
        Uj i ≤ᵐ[volume.restrict (D.carrier ×ˢ Ioi b)] Uj j) ∧
     ∃ U : PParabolic.Space n × ℝ → ℝ,
       (∀ y ∈ D.carrier ×ˢ Ioo b T, U y = u y) ∧
       AEStronglyMeasurable U (volume.restrict (D.carrier ×ˢ Ioi b)) ∧
       (∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioi b), 0 ≤ U y ∧ U y ≤ M) ∧
       (∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioi b),
         Monotone (fun j => Uj j y) ∧
           Tendsto (fun j => Uj j y) atTop (𝓝 (U y))) ∧
       ∀ S, b < S →
         Tendsto
           (fun j => eLpNorm (fun y => Uj j y - U y) p.q
             (volume.restrict (D.carrier ×ˢ Ioo b S)))
           atTop (𝓝 0)) := by
  classical
  let Uj : ℕ → PParabolic.Space n × ℝ → ℝ :=
    fun j y => if y.2 < τ j then u y else (ray j).v y
  let U : PParabolic.Space n × ℝ → ℝ := fun y =>
    if y.2 < T then u y else ⨆ j, Uj j y
  let muInf : Measure (PParabolic.Space n × ℝ) :=
    volume.restrict (D.carrier ×ˢ Ioi b)
  let muD : Measure (PParabolic.Space n) := volume.restrict D.carrier
  let muT : Measure ℝ := volume.restrict (Ioi b)
  have hmuInf : muD.prod muT = muInf := by
    dsimp [muInf, muD, muT]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hweakAESM (j : ℕ) : AEStronglyMeasurable (Uj j) muInf := by
    dsimp [Uj, muInf]
    exact (hpasteWeak j).1.1
  have hweakAESMProd (j : ℕ) : AEStronglyMeasurable (Uj j) (muD.prod muT) := by
    rw [hmuInf]
    exact hweakAESM j
  have hpair (i j : ℕ) (hij : i ≤ j) : Uj i ≤ᵐ[muInf] Uj j := by
    by_cases hEq : i = j
    · subst j
      exact Filter.Eventually.of_forall fun _ => le_rfl
    have hij' : i < j := lt_of_le_of_ne hij hEq
    have hτij : τ i < τ j := hτmono hij'
    have hmid := continue_middle_raw_order hn p hp D
      (hgood i).1.1 (hgood j).1.2 hM (g i)
      (hgbound i) (ray i) u G hsource (hgood i).1.2
      (hcomparison i).1
    have hendpoint := (hcomparison i).2 (τ j) hτij (hgood j).1.2
      (hgood j).2.2.1 (hgood j).2.2.2
    have hinit : (ray i).V ⟨τ j, le_of_lt hτij⟩ ≤ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] g j := by
      filter_upwards [hendpoint, (hgood j).2.1] with x hV hgu
      rw [hgu]
      exact hV
    have hfuture := continue_future_raw_order hn p hp D hM hM
      (g i) (g j) (hgbound i) (hgbound j) (ray i) (ray j) hτij hinit
    have hmidGlobal : ∀ᵐ t ∂volume, t ∈ Ioo (τ i) (τ j) →
        ∀ᵐ x ∂muD, (ray i).v (x, t) ≤ u (x, t) :=
      ae_imp_of_ae_restrict hmid.1
    have hfutureGlobal : ∀ᵐ t ∂volume, t ∈ Ioi (τ j) →
        ∀ᵐ x ∂muD, (ray i).v (x, t) ≤ (ray j).v (x, t) :=
      ae_imp_of_ae_restrict hfuture
    have hmidRestricted : ∀ᵐ t ∂muT,
        t ∈ Ioo (τ i) (τ j) → ∀ᵐ x ∂muD, (ray i).v (x, t) ≤ u (x, t) := by
      dsimp [muT]
      exact hmidGlobal.filter_mono (ae_mono Measure.restrict_le_self)
    have hfutureRestricted : ∀ᵐ t ∂muT,
        t ∈ Ioi (τ j) → ∀ᵐ x ∂muD, (ray i).v (x, t) ≤ (ray j).v (x, t) := by
      dsimp [muT]
      exact hfutureGlobal.filter_mono (ae_mono Measure.restrict_le_self)
    have hseams : ∀ᵐ t ∂muT, t ≠ τ i ∧ t ≠ τ j := by
      filter_upwards [(Measure.ae_ne volume (τ i)).filter_mono
          (ae_mono Measure.restrict_le_self),
        (Measure.ae_ne volume (τ j)).filter_mono
          (ae_mono Measure.restrict_le_self)] with t hti htj
      exact ⟨hti, htj⟩
    have hsections : ∀ᵐ t ∂muT, ∀ᵐ x ∂muD, Uj i (x, t) ≤ Uj j (x, t) := by
      filter_upwards [hmidRestricted, hfutureRestricted, hseams]
        with t hmid_t hfuture_t hseams_t
      by_cases ht_i : t < τ i
      · have ht_j : t < τ j := lt_trans ht_i hτij
        filter_upwards [] with x
        simp [Uj, ht_i, ht_j]
      · by_cases ht_j : t < τ j
        · have ht_i' : τ i < t := lt_of_le_of_ne (le_of_not_gt ht_i)
            (Ne.symm hseams_t.1)
          have hmid_order := hmid_t ⟨ht_i', ht_j⟩
          filter_upwards [hmid_order] with x hx
          simp only [Uj, not_lt.mpr ht_i'.le, if_false, ht_j, if_pos]
          exact hx
        · have ht_j' : τ j < t := lt_of_le_of_ne (le_of_not_gt ht_j)
            (Ne.symm hseams_t.2)
          have ht_i' : τ i < t := lt_trans hτij ht_j'
          have hfuture_order := hfuture_t ht_j'
          filter_upwards [hfuture_order] with x hx
          change (if t < τ i then u (x, t) else (ray i).v (x, t)) ≤
            (if t < τ j then u (x, t) else (ray j).v (x, t))
          rw [if_neg (not_lt.mpr ht_i'.le), if_neg (not_lt.mpr ht_j'.le)]
          exact hx
    have hpairProd := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.ae_le_of_spatial_sections
      (hweakAESMProd i) (hweakAESMProd j) hsections
    rw [hmuInf] at hpairProd
    exact hpairProd
  have hpairAll : ∀ᵐ y ∂muInf, ∀ i j, i ≤ j → Uj i y ≤ Uj j y := by
    have hpair' (i j : ℕ) : ∀ᵐ y ∂muInf,
        (if i ≤ j then Uj i y ≤ Uj j y else True) := by
      by_cases hij : i ≤ j
      · filter_upwards [hpair i j hij] with y hy
        simpa [hij] using hy
      · exact Filter.Eventually.of_forall fun _ => by simp [hij]
    filter_upwards [ae_all_iff.2 (fun i => ae_all_iff.2 (fun j => hpair' i j))]
      with y hy
    intro i j hij
    simpa [hij] using hy i j
  have hboundAll : ∀ᵐ y ∂muInf, ∀ j, 0 ≤ Uj j y ∧ Uj j y ≤ M := by
    rw [ae_all_iff]
    intro j
    change ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioi b),
      0 ≤ (if y.2 < τ j then u y else (ray j).v y) ∧
        (if y.2 < τ j then u y else (ray j).v y) ≤ M
    exact hpasteBound j
  have hlimit : ∀ᵐ y ∂muInf,
      Monotone (fun j => Uj j y) ∧
        Tendsto (fun j => Uj j y) atTop (𝓝 (U y)) := by
    filter_upwards [hpairAll, hboundAll] with y horders hbounds
    have hmono : Monotone (fun j => Uj j y) := by
      intro i j hij
      exact horders i j hij
    have hbdd : BddAbove (Set.range fun j => Uj j y) :=
      ⟨M, fun _ hz => by rcases hz with ⟨j, rfl⟩; exact (hbounds j).2⟩
    by_cases ht : y.2 < T
    · have heventually : ∀ᶠ j : ℕ in atTop, y.2 < τ j :=
        hτlim.eventually (Ioi_mem_nhds ht)
      have heq : (fun j => Uj j y) =ᶠ[atTop] fun _ => u y := by
        filter_upwards [heventually] with j hj
        simp [Uj, hj]
      have htend := (tendsto_congr' heq).2 tendsto_const_nhds
      simpa [U, ht] using ⟨hmono, htend⟩
    · have hsup := tendsto_atTop_ciSup hmono hbdd
      have hUeq : U y = ⨆ j, Uj j y := by simp [U, ht]
      rw [hUeq]
      exact ⟨hmono, hsup⟩
  have hsourceBoundGlobal : ∀ᵐ y ∂volume,
      y ∈ D.carrier ×ˢ Ioo b T → 0 ≤ u y ∧ u y ≤ M :=
    ae_imp_of_ae_restrict hsourceBound
  have hsourceBoundInf : ∀ᵐ y ∂muInf,
      y ∈ D.carrier ×ˢ Ioo b T → 0 ≤ u y ∧ u y ≤ M := by
    change ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioi b),
      y ∈ D.carrier ×ˢ Ioo b T → 0 ≤ u y ∧ u y ≤ M
    exact hsourceBoundGlobal.filter_mono (ae_mono Measure.restrict_le_self)
  have hmemInf : ∀ᵐ y ∂muInf, y ∈ D.carrier ×ˢ Ioi b := by
    change ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioi b),
      y ∈ D.carrier ×ˢ Ioi b
    exact ae_restrict_mem (D.geometry.1.measurableSet.prod measurableSet_Ioi)
  have hboundU : ∀ᵐ y ∂muInf, 0 ≤ U y ∧ U y ≤ M := by
    filter_upwards [hmemInf, hsourceBoundInf, hboundAll]
      with y hy hsource_y hbounds
    by_cases ht : y.2 < T
    · have hyold : y ∈ D.carrier ×ˢ Ioo b T := ⟨hy.1, hy.2, ht⟩
      simpa [U, ht] using hsource_y hyold
    · have hbdd : BddAbove (Set.range fun j => Uj j y) :=
        ⟨M, fun _ hz => by rcases hz with ⟨j, rfl⟩; exact (hbounds j).2⟩
      have hlow : 0 ≤ ⨆ j, Uj j y :=
        le_trans (hbounds 0).1 (le_ciSup hbdd 0)
      have hupp : (⨆ j, Uj j y) ≤ M := ciSup_le fun j => (hbounds j).2
      exact ⟨by simpa [U, ht] using hlow, by simpa [U, ht] using hupp⟩
  have hlimitTendsto : ∀ᵐ y ∂muInf,
      Tendsto (fun j => Uj j y) atTop (𝓝 (U y)) :=
    hlimit.mono fun _ hy => hy.2
  have hAESM_U_prod : AEStronglyMeasurable U (muD.prod muT) :=
    aestronglyMeasurable_of_tendsto_ae atTop hweakAESMProd
      (by simpa [hmuInf] using hlimitTendsto)
  have hAESM_U : AEStronglyMeasurable U muInf := by
    rw [← hmuInf]
    exact hAESM_U_prod
  have hLpConvergence : ∀ S, b < S →
      Tendsto
        (fun j => eLpNorm (fun y => Uj j y - U y) p.q
          (volume.restrict (D.carrier ×ˢ Ioo b S))) atTop (𝓝 0) := by
    intro S hbS
    let μS : Measure (PParabolic.Space n × ℝ) :=
      volume.restrict (D.carrier ×ˢ Ioo b S)
    have hsub : D.carrier ×ˢ Ioo b S ⊆ D.carrier ×ˢ Ioi b := by
      rintro ⟨x, t⟩ ⟨hx, ht, _⟩
      exact ⟨hx, ht⟩
    have hμSle : μS ≤ muInf := Measure.restrict_mono hsub le_rfl
    have hAESM_S (j : ℕ) : AEStronglyMeasurable (Uj j) μS :=
      (hweakAESM j).mono_measure hμSle
    have hAESM_US : AEStronglyMeasurable U μS := hAESM_U.mono_measure hμSle
    have hboundsS (j : ℕ) : ∀ᵐ y ∂μS, 0 ≤ Uj j y ∧ Uj j y ≤ M := by
      exact (hpasteBound j).filter_mono (ae_mono hμSle)
    have hboundUS : ∀ᵐ y ∂μS, U y ∈ Icc 0 M := by
      filter_upwards [(hboundU).filter_mono (ae_mono hμSle)] with y hy
      exact hy
    letI : IsFiniteMeasure μS := by
      dsimp [μS]
      exact continue_finite_cylinder_measure D b S hbS
    have hmemUS : MemLp U p.q μS :=
      memLp_of_bounded hboundUS hAESM_US p.q
    have hptwS : ∀ᵐ y ∂μS,
        Tendsto (fun j => Uj j y) atTop (𝓝 (U y)) :=
      (hlimit.filter_mono (ae_mono hμSle)).mono fun _ hy => hy.2
    have hUI : UnifIntegrable Uj p.q μS := by
      apply unifIntegrable_of p.q_one_lt.le p.q_lt_top.ne (fun j => hAESM_S j)
      intro ε hε
      let C : NNReal := ⟨M + 1, by linarith⟩
      refine ⟨C, fun j => ?_⟩
      have htail : {y | C ≤ ‖Uj j y‖₊}.indicator (Uj j) =ᵐ[μS] 0 := by
        filter_upwards [hboundsS j] with y hy
        have hnot : y ∉ {y | C ≤ ‖Uj j y‖₊} := by
          intro hC
          have hC' : (C : ℝ) ≤ ‖Uj j y‖ := by exact_mod_cast hC
          have hnorm : ‖Uj j y‖ ≤ M := by
            rw [Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [hy.1], hy.2⟩
          dsimp [C] at hC'
          have hC'' : M + 1 ≤ ‖Uj j y‖ := by exact_mod_cast hC'
          linarith
        simp [Set.indicator_of_notMem hnot]
      have hzero : eLpNorm ({y | C ≤ ‖Uj j y‖₊}.indicator (Uj j)) p.q μS = 0 := by
        rw [eLpNorm_congr_ae htail]
        simp
      exact hzero.trans_le (by positivity)
    exact tendsto_Lp_finite_of_tendsto_ae p.q_one_lt.le p.q_lt_top.ne
      hAESM_S hmemUS hUI hptwS
  change (∀ i j, i ≤ j → Uj i ≤ᵐ[
      volume.restrict (D.carrier ×ˢ Ioi b)] Uj j) ∧
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      (∀ y ∈ D.carrier ×ˢ Ioo b T, U y = u y) ∧
      AEStronglyMeasurable U (volume.restrict (D.carrier ×ˢ Ioi b)) ∧
      (∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioi b), 0 ≤ U y ∧ U y ≤ M) ∧
      (∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioi b),
        Monotone (fun j => Uj j y) ∧
          Tendsto (fun j => Uj j y) atTop (𝓝 (U y))) ∧
      ∀ S, b < S → Tendsto
        (fun j => eLpNorm (fun y => Uj j y - U y) p.q
          (volume.restrict (D.carrier ×ˢ Ioo b S))) atTop (𝓝 0)
  refine ⟨?_, U, ?_, ?_, ?_, ?_, hLpConvergence⟩
  · exact hpair
  · intro y hy
    have ht : y.2 < T := hy.2.2
    simp [U, ht]
  · exact hAESM_U
  · simpa [muInf] using hboundU
  · simpa [muInf] using hlimit

end PParabolic.Supersolutions.Internal.Continuation

end
