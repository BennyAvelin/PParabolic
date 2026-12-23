/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.Equation.Evolution.Equation
public import PParabolic.Equation.Scaling.Reception.TimeTranslation

import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness
import PParabolic.Equation.Evolution.MonotonicityPairings
import PParabolic.Existence.CauchyDirichlet.Uniqueness
import PParabolic.Existence.Reaction.HorizonCompatibilityProvider

/-! # Homogeneous evolution and its semigroup

This file constructs the zero-reaction evolution and records its continuity,
contraction, order, and restart properties.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Filter
open MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace PParabolic.Equation.Evolution

/-- (arXiv:2610.26466v1, `subsec:capacity-proof`): every finite future horizon admits the unique
zero-reaction evolution from the given L² datum, together with its coherent spatial
representatives and energy identity.
-/
theorem exists_homogeneous_joint_path {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (T : ℝ)
    (u0 : PParabolic.FunctionSpaces.ValueLp D.carrier) :
    ∃ hpE : PParabolic.IsEnergyExponent n p,
      ∀ S : ℝ, ∀ hTS : T < S,
      ∃! u : PParabolic.FunctionSpaces.Evolution.HPath D.carrier T S,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
          D.geometry.1 D.geometry.2.2.1
          hpE hTS
          u0 (fun _ _ _ => 0) u ∧
        ∃ (z : PParabolic.FunctionSpaces.Evolution.Time T S →
              PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
          (d : PParabolic.FunctionSpaces.Evolution.Time T S →
              PParabolic.FunctionSpaces.Evolution.DirichletDual hn p D.geometry.1 D.geometry.2.2.1)
          (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time T S → ℝ)
          (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time T S → PParabolic.HilbertVec n),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p
            D.geometry.1 D.geometry.2.2.1
            hpE
            (fun _ _ _ => 0) u z d ∧
          PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p
            D.geometry.1 D.geometry.2.2.1 u z U G ∧
          PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p
            (fun _ _ _ => 0) u U G := by
  have hpE : PParabolic.IsEnergyExponent n p := by
    rcases (PParabolic.isWienerExponent_iff n p).1 hp with ⟨hlo, _hhi⟩ | hhi
    · have hden1 : 0 < (n : ℝ) + 1 := by have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; linarith
      have hden2 : 0 < (n : ℝ) + 2 := by have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; linarith
      have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 2) <
          2 * (n : ℝ) / ((n : ℝ) + 1) := by
        rw [div_lt_div_iff₀ hden2 hden1]
        have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        nlinarith
      exact (PParabolic.isEnergyExponent_iff n p).2 (lt_trans hfrac hlo)
    · exact (PParabolic.isEnergyExponent_iff n p).2
        (PParabolic.old_energy_exponent_bridge hn hhi)
  refine ⟨hpE, ?_⟩
  intro S hTS
  have hreaction :
      PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D.carrier T S 0
        (fun _ _ _ => 0) := by
    refine ⟨⟨fun _ => measurable_const.nullMeasurable,
      Filter.Eventually.of_forall fun _ => continuous_const⟩,
      Filter.Eventually.of_forall fun _ => ?_⟩
    exact ⟨fun _ => by simp only [abs_zero, le_refl], antitone_const⟩
  obtain ⟨u, hu, hedge, huniq⟩ :=
    PParabolic.existsUnique_reaction_solution n hn p hpE D.carrier D.geometry.1
      D.geometry.2.2.1 D.geometry.2.2.2 T S hTS 0 (fun _ _ _ => 0)
      hreaction u0
  rcases hedge with ⟨z, d, U, G, hw, hrep, henergy, _hclip⟩
  refine ⟨u, ⟨hu, ⟨z, d, U, G, hw, hrep, henergy⟩⟩, ?_⟩
  intro v hv
  exact huniq v hv.1

/-- The identically zero reaction on a finite time cylinder. -/
def zeroReaction {n : ℕ} (_D : Set (PParabolic.Space n)) (b S : ℝ) :
    PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b S → ℝ → ℝ :=
  fun _ _ _ => 0

/-- The zero reaction satisfies the bounded monotone reaction conditions. -/
private theorem zero_reaction_bounded {n : ℕ} {D : Set (PParabolic.Space n)}
    {b S : ℝ} :
    PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b S 0
      (zeroReaction D b S) := by
  refine ⟨⟨fun _ => measurable_const.nullMeasurable,
    Filter.Eventually.of_forall fun _ => continuous_const⟩,
    Filter.Eventually.of_forall fun _ => ?_⟩
  exact ⟨fun _ => by simp [zeroReaction], antitone_const⟩

/-- Translate the interval `[0,H]` to `[a,a+H]`. -/
private def shiftTimeHomeomorph (a H : ℝ) :
    PParabolic.FunctionSpaces.Evolution.Time 0 H ≃ₜ
      PParabolic.FunctionSpaces.Evolution.Time a (a + H) where
  toFun := PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
  invFun := PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a
  left_inv := by
    intro t
    apply Subtype.ext
    simp [PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime,
      PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime]
  right_inv := by
    intro t
    apply Subtype.ext
    simp [PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime,
      PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime]
  continuous_toFun := PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a
  continuous_invFun := PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_unshiftTime a

/-- Pull a path on `[a,a+H]` back to `[0,H]`. -/
private def unshiftPath {n : ℕ} {D : Set (PParabolic.Space n)}
    {a H : ℝ} (u : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H)) :
    PParabolic.FunctionSpaces.Evolution.HPath D 0 H :=
  ⟨fun t => u (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t),
    u.continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩

/-- Time translation preserves a zero-reaction evolution solution. -/
private theorem unshift_solution {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (a H : ℝ) (hH : 0 < H)
    (g0 : PParabolic.FunctionSpaces.ValueLp D)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H))
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp
      (lt_add_of_pos_right a hH) g0 (fun _ _ _ => (0 : ℝ)) u) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hH g0
      (fun _ _ _ => (0 : ℝ)) (unshiftPath u) := by
  let v := unshiftPath u
  obtain ⟨hu0, z, d, hw⟩ := hu
  let f : PParabolic.FunctionSpaces.Evolution.Time 0 H →
      PParabolic.FunctionSpaces.Evolution.Time a (a + H) :=
    PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
  let z0 := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 H => z (f t)
  let d0 := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 H => d (f t)
  let hmp : MeasurePreserving f (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) :=
    ⟨(PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable,
      PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime a⟩
  have hinit : v (PParabolic.FunctionSpaces.Evolution.initialTime hH) = g0 := by
    change u (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a
      (PParabolic.FunctionSpaces.Evolution.initialTime hH)) = g0
    have he : PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a
        (PParabolic.FunctionSpaces.Evolution.initialTime hH) =
        PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH) := by
      apply Subtype.ext
      simp [PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime,
        PParabolic.FunctionSpaces.Evolution.initialTime]
    rw [he]
    exact hu0
  have hmemz : MemLp z0 p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) := by
    have hz : MemLp z p.q
        (Measure.map f (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H)) := by
      simpa [hmp.map_eq] using hw.1
    simpa [z0, Function.comp_def] using hz.comp_of_map hmp.measurable.aemeasurable
  have hmemd : MemLp d0 (ENNReal.ofReal p.conjugate)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) := by
    have hd : MemLp d (ENNReal.ofReal p.conjugate)
        (Measure.map f (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H)) := by
      simpa [hmp.map_eq] using hw.2.1
    simpa [d0, Function.comp_def] using hd.comp_of_map hmp.measurable.aemeasurable
  have hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H,
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z0 t) =
        PParabolic.FunctionSpaces.Evolution.HPath.interior v t := by
    exact hmp.quasiMeasurePreserving.ae hw.2.2.1
  have hderiv : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p ho hb hp v d0 := by
    intro w φ hφ hc hs
    let ψ : ℝ → ℝ := fun t => φ (t - a)
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (contDiff_id.sub contDiff_const)
    have heq : ψ = φ ∘ Homeomorph.subRight a := rfl
    have hcψ : HasCompactSupport ψ := by
      rw [heq]
      exact hc.comp_homeomorph _
    have hsψ : tsupport ψ ⊆ Ioo a (a + H) := by
      rw [heq, tsupport_comp_eq_preimage]
      intro x hx
      have hx' : x - a ∈ Ioo 0 H := hs hx
      rcases hx' with ⟨hx₁, hx₂⟩
      exact ⟨by linarith, by linarith⟩
    have hder (t : ℝ) : deriv ψ t = deriv φ (t - a) := by
      dsimp [ψ]
      rw [deriv_comp_sub_const]
    have hleft :
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 H,
          inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z0 t))
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
          inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) * deriv ψ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := by
      calc
        _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 H,
            inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u (f t))
              (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) * deriv ψ (f t).val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H := by
          apply integral_congr_ae
          filter_upwards [hrep] with t ht
          rw [ht]
          have hvint : v.interior t =
              PParabolic.FunctionSpaces.Evolution.HPath.interior u (f t) := by
            rfl
          rw [hvint]
          calc
            _ = inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u (f t))
                  (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) *
                  deriv ψ (f t).val := by
                    rw [hder]
                    congr 1
                    simp [f, PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime]
            _ = _ := rfl
        _ = _ := hmp.integral_comp (shiftTimeHomeomorph a H).measurableEmbedding
          (fun t => inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) * deriv ψ t.val)
    have hright :
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 H, d0 t w * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), d t w * ψ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := by
      calc
        _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 H, d (f t) w * ψ (f t).val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H := by
          apply integral_congr_ae
          filter_upwards [] with t
          change d (f t) w * φ t.val = d (f t) w * ψ (f t).val
          simp [ψ, f, PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime]
        _ = _ := hmp.integral_comp (shiftTimeHomeomorph a H).measurableEmbedding
          (fun t => d t w * ψ t.val)
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 H,
          inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z0 t))
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H := by
            apply integral_congr_ae
            filter_upwards [hrep] with t ht
            rw [ht]
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
          inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) * deriv ψ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := hleft
      _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), d t w * ψ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) :=
            hw.2.2.2.1 w ψ hψ hcψ hsψ
      _ = _ := by rw [hright]
  have hPDE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H,
      ∀ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        d0 t w +
          (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z0 t).gradientLp x))
            (w.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hw.2.2.2.2] with t ht
    intro w
    have h := ht w
    simpa [z0, d0, PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime] using h
  refine ⟨hinit, z0, d0, ?_⟩
  have hPDE' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H,
      ∀ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        d0 t w +
          (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z0 t).gradientLp x))
            (w.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          ∫ x, (fun _ _ _ => (0 : ℝ)) x t ((unshiftPath u).interior t x) *
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) x
            ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    filter_upwards [hPDE] with t ht
    intro w
    simpa using ht w
  exact ⟨hmemz, hmemd, hrep, hderiv, hPDE'⟩

/-- Include a later time interval in the original interval. -/
private def lateTimeInclusion {s H : ℝ} (hs : 0 ≤ s)
    (t : PParabolic.FunctionSpaces.Evolution.Time s (s + H)) :
    PParabolic.FunctionSpaces.Evolution.Time 0 (s + H) :=
  ⟨t.val, hs.trans_lt t.property.1, t.property.2⟩

/-- Identify a later interval with the corresponding open tail. -/
private def lateTimeHomeomorph {s H : ℝ} (hs : 0 ≤ s) :
    PParabolic.FunctionSpaces.Evolution.Time s (s + H) ≃ₜ
      {t : PParabolic.FunctionSpaces.Evolution.Time 0 (s + H) | s < t.val} where
  toFun := fun t => ⟨lateTimeInclusion hs t, t.property.1⟩
  invFun := fun t => ⟨t.val.val, t.property, t.val.property.2⟩
  left_inv := by
    intro t
    apply Subtype.ext
    rfl
  right_inv := by
    intro t
    apply Subtype.ext
    apply Subtype.ext
    rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The later interval measure maps to the restricted time measure. -/
private theorem map_late_time_inclusion {s H : ℝ} (hs : 0 ≤ s) :
    (PParabolic.FunctionSpaces.Evolution.timeMeasure s (s + H)).map
      (lateTimeInclusion hs) =
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (s + H)).restrict
        {t : PParabolic.FunctionSpaces.Evolution.Time 0 (s + H) | s < t.val} := by
  let A : Set (PParabolic.FunctionSpaces.Evolution.Time 0 (s + H)) := {t | s < t.val}
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_subtype_coe
  have hEmb : MeasurableEmbedding (lateTimeInclusion hs) :=
    (MeasurableEmbedding.subtype_coe hA).comp
      (lateTimeHomeomorph hs).measurableEmbedding
  ext E hE
  rw [Measure.map_apply hEmb.measurable hE, Measure.restrict_apply hE,
    PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply _ _ _
      (hE.preimage hEmb.measurable),
    PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply _ _ _ (hE.inter hA)]
  congr 1
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨lateTimeInclusion hs t, ⟨ht, t.property.1⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hst⟩, rfl⟩
    exact ⟨⟨t.val, hst, t.property.2⟩, ht, rfl⟩

/-- Restrict a path to a later interval. -/
private def lateRestrictedPath {n : ℕ} {D : Set (PParabolic.Space n)}
    {s H : ℝ} (hs : 0 ≤ s) (u : PParabolic.FunctionSpaces.Evolution.HPath D 0 (s + H)) :
    PParabolic.FunctionSpaces.Evolution.HPath D s (s + H) :=
  ⟨fun t => u ⟨t.val, le_trans hs t.property.1, t.property.2⟩,
    u.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

/-- A compactly supported test and its derivative vanish before its support interval. -/
private theorem compact_test_zero_before {s H : ℝ} {φ : ℝ → ℝ}
    (hs : tsupport φ ⊆ Ioo s H) {x : ℝ} (hx : ¬ s < x) : φ x = 0 ∧ deriv φ x = 0 := by
  have hn : x ∉ tsupport φ := fun h => hx (hs h).1
  exact ⟨Function.notMem_support.mp (fun h => hn (subset_tsupport φ h)),
    Function.notMem_support.mp (fun h => hn (support_deriv_subset h))⟩

/-- Restrict a homogeneous solution to a later starting time. -/
private theorem restrict_start_solution {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (s H : ℝ) (hs : 0 ≤ s) (hH : 0 < H)
    (g0 : PParabolic.FunctionSpaces.ValueLp D)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D 0 (s + H))
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp
      (lt_of_le_of_lt hs (lt_add_of_pos_right s hH)) g0 (fun _ _ _ => (0 : ℝ)) u) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp
      (lt_add_of_pos_right s hH)
      (u ⟨s, hs, le_add_of_nonneg_right hH.le⟩) (fun _ _ _ => (0 : ℝ))
      (lateRestrictedPath hs u) := by
  let v := lateRestrictedPath hs u
  obtain ⟨_, z, d, hw⟩ := hu
  let f : PParabolic.FunctionSpaces.Evolution.Time s (s + H) →
      PParabolic.FunctionSpaces.Evolution.Time 0 (s + H) := lateTimeInclusion hs
  let zS := fun t : PParabolic.FunctionSpaces.Evolution.Time s (s + H) => z (f t)
  let dS := fun t : PParabolic.FunctionSpaces.Evolution.Time s (s + H) => d (f t)
  have hEmb : MeasurableEmbedding f :=
    (MeasurableEmbedding.subtype_coe (s := {t : PParabolic.FunctionSpaces.Evolution.Time 0 (s + H) | s < t.val})
      (measurableSet_lt measurable_const measurable_subtype_coe)).comp
      (lateTimeHomeomorph hs).measurableEmbedding
  have hmap := map_late_time_inclusion (s := s) (H := H) hs
  let hmp : MeasurePreserving f (PParabolic.FunctionSpaces.Evolution.timeMeasure s (s + H))
      ((PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (s + H)).restrict
        {t : PParabolic.FunctionSpaces.Evolution.Time 0 (s + H) | s < t.val}) :=
    ⟨(continuous_subtype_val.subtype_mk _).measurable, hmap⟩
  have hinit : v (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right s hH)) =
      u ⟨s, hs, le_add_of_nonneg_right hH.le⟩ := by
    rfl
  have hmemz : MemLp zS p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure s (s + H)) := by
    have hz : MemLp z p.q (Measure.map f (PParabolic.FunctionSpaces.Evolution.timeMeasure s (s + H))) := by
      rw [hmap]
      exact hw.1.mono_measure Measure.restrict_le_self
    simpa [zS, Function.comp_def] using hz.comp_of_map hmp.measurable.aemeasurable
  have hmemd : MemLp dS (ENNReal.ofReal p.conjugate)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure s (s + H)) := by
    have hd : MemLp d (ENNReal.ofReal p.conjugate)
        (Measure.map f (PParabolic.FunctionSpaces.Evolution.timeMeasure s (s + H))) := by
      rw [hmap]
      exact hw.2.1.mono_measure Measure.restrict_le_self
    simpa [dS, Function.comp_def] using hd.comp_of_map hmp.measurable.aemeasurable
  have hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s (s + H),
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (zS t) = v.interior t := by
    have hAE := MeasureTheory.ae_mono
      (Measure.restrict_le_self (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (s + H))
        (s := {t : PParabolic.FunctionSpaces.Evolution.Time 0 (s + H) | s < t.val})) hw.2.2.1
    exact hmp.quasiMeasurePreserving.ae hAE
  have hderiv : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p ho hb hp v dS := by
    intro w φ hφ hc hsφ
    have hsOld : tsupport φ ⊆ Ioo 0 (s + H) := by
      intro x hx
      exact ⟨lt_of_le_of_lt hs (hsφ hx).1, (hsφ hx).2⟩
    let A : Set (PParabolic.FunctionSpaces.Evolution.Time 0 (s + H)) := {t | s < t.val}
    let Fleft := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 (s + H) =>
      inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) * deriv φ t.val
    let Fright := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 (s + H) => d t w * φ t.val
    have hleft :
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time s (s + H),
          inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (zS t))
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s (s + H)) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 (s + H), Fleft t
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (s + H) := by
      calc
        _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time s (s + H), Fleft (f t)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s (s + H) := by
          apply integral_congr_ae
          filter_upwards [hrep] with t ht
          rw [ht]
          rfl
        _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 (s + H), Fleft t
            ∂(PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (s + H)).restrict A := by
          simpa [A, f, lateTimeInclusion, Fleft] using
            hmp.integral_comp hEmb Fleft
        _ = _ := by
          exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
            have hz := compact_test_zero_before hsφ ht
            simp [Fleft, hz.2])
    have hright :
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time s (s + H), dS t w * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s (s + H)) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 (s + H), Fright t
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (s + H) := by
      calc
        _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time s (s + H), Fright (f t)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s (s + H) := by
          apply integral_congr_ae
          filter_upwards [] with t
          rfl
        _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 (s + H), Fright t
            ∂(PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (s + H)).restrict A := by
          simpa [A, f, lateTimeInclusion, Fright] using
            hmp.integral_comp hEmb Fright
        _ = _ := by
          exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
            have hz := compact_test_zero_before hsφ ht
            simp [Fright, hz.1])
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time s (s + H),
          inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (zS t))
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s (s + H) := by
            apply integral_congr_ae
            filter_upwards [hrep] with t ht
            rw [ht]
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 (s + H), Fleft t
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (s + H) := hleft
      _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 (s + H), Fright t
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (s + H)) := by
            simpa [Fleft, Fright] using hw.2.2.2.1 w φ hφ hc hsOld
      _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time s (s + H), dS t w * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s (s + H)) := by rw [hright]
  have hPDE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s (s + H),
      ∀ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        dS t w + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zS t).gradientLp x))
          (w.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
    have hAE := MeasureTheory.ae_mono
      (Measure.restrict_le_self (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (s + H))
        (s := {t : PParabolic.FunctionSpaces.Evolution.Time 0 (s + H) | s < t.val})) hw.2.2.2.2
    filter_upwards [hmp.quasiMeasurePreserving.ae hAE] with t ht
    intro w
    simpa [zS, dS, f, lateTimeInclusion] using ht w
  have hwS : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp
      (fun _ _ _ => (0 : ℝ)) v zS dS := by
    have hPDE' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s (s + H),
        ∀ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
          dS t w + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zS t).gradientLp x))
            (w.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
            ∫ x, (fun _ _ _ => (0 : ℝ)) x t (v.interior t x) *
              (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) x
              ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      filter_upwards [hPDE] with t ht
      intro w
      simpa using ht w
    exact ⟨hmemz, hmemd, hrep, hderiv, hPDE'⟩
  exact ⟨hinit, zS, dS, hwS⟩

/-- Normalize a restarted solution to begin at time zero. -/
private theorem restart_normalized_solution {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (s H : ℝ) (hs : 0 ≤ s) (hH : 0 < H)
    (g0 : PParabolic.FunctionSpaces.ValueLp D)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D 0 (s + H))
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp
      (lt_of_le_of_lt hs (lt_add_of_pos_right s hH)) g0 (fun _ _ _ => (0 : ℝ)) u) :
    ∃ v : PParabolic.FunctionSpaces.Evolution.HPath D 0 H,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hH
        (u ⟨s, hs, le_add_of_nonneg_right hH.le⟩) (fun _ _ _ => (0 : ℝ)) v ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H,
        v t = u ⟨s + t.val, add_nonneg hs t.property.1,
          add_le_add_right t.property.2 s⟩ := by
  let tail := lateRestrictedPath hs u
  have htail := restrict_start_solution hn p ho hb hp s H hs hH g0 u hu
  have hbase := unshift_solution hn p ho hb hp s H hH
    (u ⟨s, hs, le_add_of_nonneg_right hH.le⟩) tail htail
  refine ⟨unshiftPath tail, hbase, ?_⟩
  intro t
  change tail (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime s t) = _
  change u _ = _
  congr 1


/-- A fixed finite-horizon representative of the homogeneous evolution. (arXiv:2610.26466v1,
`subsec:capacity-proof`). -/
noncomputable def homogeneousPath {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (T : ℝ) (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (S : ℝ) (hTS : T < S) : PParabolic.FunctionSpaces.Evolution.HPath D.carrier T S := by
  let h := PParabolic.Equation.Evolution.exists_homogeneous_joint_path hn p hp D T g
  let hs := Classical.choose_spec h
  exact Classical.choose (ExistsUnique.exists (hs S hTS))

/-- The selected finite-horizon path is the zero-lateral homogeneous evolution with its original
energy and representative witnesses. (arXiv:2610.26466v1, `subsec:capacity-proof`). -/
theorem homogeneousPath_spec {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (T : ℝ) (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (S : ℝ) (hTS : T < S) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      D.geometry.1 D.geometry.2.2.1 (PParabolic.IsWienerExponent.isEnergyExponent hn p hp) hTS g
      (fun _ _ _ => (0 : ℝ))
      (homogeneousPath hn p hp D T g S hTS) ∧
    ∃ (z : PParabolic.FunctionSpaces.Evolution.Time T S →
          PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
      (d : PParabolic.FunctionSpaces.Evolution.Time T S →
          PParabolic.FunctionSpaces.Evolution.DirichletDual hn p D.geometry.1 D.geometry.2.2.1)
      (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time T S → ℝ)
      (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time T S → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p
        D.geometry.1 D.geometry.2.2.1 (PParabolic.IsWienerExponent.isEnergyExponent hn p hp)
        (fun _ _ _ => (0 : ℝ))
        (homogeneousPath hn p hp D T g S hTS) z d ∧
      PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p
        D.geometry.1 D.geometry.2.2.1
        (homogeneousPath hn p hp D T g S hTS) z U G ∧
      PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p
        (fun _ _ _ => (0 : ℝ))
        (homogeneousPath hn p hp D T g S hTS) U G := by
  let h := PParabolic.Equation.Evolution.exists_homogeneous_joint_path hn p hp D T g
  let hs := Classical.choose_spec h
  simpa [homogeneousPath, zeroReaction] using
    Classical.choose_spec (ExistsUnique.exists (hs S hTS))

/-- The finite-horizon homogeneous evolution is an L² contraction. -/
private theorem finite_path_contraction {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (T S : ℝ) (hTS : T < S) (f g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime T S) :
    ‖homogeneousPath hn p hp D T f S hTS t - homogeneousPath hn p hp D T g S hTS t‖ ≤
      ‖f - g‖ := by
  let u₁ := homogeneousPath hn p hp D T f S hTS
  let u₂ := homogeneousPath hn p hp D T g S hTS
  obtain ⟨hu₁, ⟨z₁, d₁, U₁, G₁, hw₁, _hrep₁, _henergy₁⟩⟩ :=
    homogeneousPath_spec hn p hp D T f S hTS
  obtain ⟨hu₂, ⟨z₂, d₂, U₂, G₂, hw₂, _hrep₂, _henergy₂⟩⟩ :=
    homogeneousPath_spec hn p hp D T g S hTS
  have hdiff := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness.difference_energy_identity
    (PParabolic.IsWienerExponent.isEnergyExponent hn p hp) hTS hw₁ hw₂
  have hnonpos := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness.ae_difference_pairing_nonpos
    (PParabolic.IsWienerExponent.isEnergyExponent hn p hp) (zero_reaction_bounded (D := D.carrier) (b := T) (S := S)) hw₁ hw₂
  let t₀ := PParabolic.FunctionSpaces.Evolution.initialTime hTS
  have hpairInt : MeasureTheory.Integrable (fun τ : PParabolic.FunctionSpaces.Evolution.Time T S =>
      (d₁ τ - d₂ τ) (z₁ τ - z₂ τ))
      (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure t₀ t) :=
    hdiff.1.mono_measure MeasureTheory.Measure.restrict_le_self
  have hpairAE : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure t₀ t,
      (d₁ τ - d₂ τ) (z₁ τ - z₂ τ) ≤ 0 := by
    exact hnonpos.filter_mono
      (MeasureTheory.ae_mono MeasureTheory.Measure.restrict_le_self)
  have hI : (∫ τ : PParabolic.FunctionSpaces.Evolution.Time T S,
      (d₁ τ - d₂ τ) (z₁ τ - z₂ τ)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure t₀ t) ≤ 0 :=
    MeasureTheory.integral_nonpos_of_ae hpairAE
  have hE := hdiff.2 t₀ t t.property.1
  have hinit : (u₁ - u₂) t₀ = f - g := by
    change u₁ t₀ - u₂ t₀ = f - g
    rw [hu₁.1, hu₂.1]
  have hsq : ‖(u₁ - u₂) t‖ ^ 2 ≤ ‖f - g‖ ^ 2 := by
    rw [hinit] at hE
    have : (1 / 2 : ℝ) * ‖(u₁ - u₂) t‖ ^ 2 -
        (1 / 2 : ℝ) * ‖f - g‖ ^ 2 ≤ 0 := by linarith
    nlinarith
  have hnorm₁ : 0 ≤ ‖(u₁ - u₂) t‖ := norm_nonneg _
  have hnorm₂ : 0 ≤ ‖f - g‖ := norm_nonneg _
  change ‖(u₁ - u₂) t‖ ≤ ‖f - g‖
  exact (sq_le_sq₀ hnorm₁ hnorm₂).1 hsq

/-- The selected finite-horizon paths agree on every horizon overlap. (arXiv:2610.26466v1,
`subsec:capacity-proof`). -/
theorem homogeneousPath_compatible {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (T S₁ S₂ : ℝ) (hTS : T < S₁) (hS : S₁ ≤ S₂)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime T S₁) :
    homogeneousPath hn p hp D T g S₁ hTS t =
      homogeneousPath hn p hp D T g S₂ (lt_of_lt_of_le hTS hS)
        ⟨t.val, t.property.1, t.property.2.trans hS⟩ := by
  have hu₁ := (homogeneousPath_spec hn p hp D T g S₁ hTS).1
  have hu₂ := (homogeneousPath_spec hn p hp D T g S₂ (lt_of_lt_of_le hTS hS)).1
  have hcompat := PParabolic.Existence.Internal.Evolution.HorizonCompatibilityProvider.reaction_evolution_horizon_compatible
    n hn p (PParabolic.IsWienerExponent.isEnergyExponent hn p hp) D.carrier D.geometry.1 D.geometry.2.2.1 D.geometry.2.2.2
    T S₁ S₂ hTS hS 0 (zeroReaction D.carrier T S₂)
    (zero_reaction_bounded (D := D.carrier) (b := T) (S := S₂)) g
    (homogeneousPath hn p hp D T g S₁ hTS)
    (homogeneousPath hn p hp D T g S₂ (lt_of_lt_of_le hTS hS))
    (by
      change PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        D.geometry.1 D.geometry.2.2.1 (PParabolic.IsWienerExponent.isEnergyExponent hn p hp) hTS g
        (fun _ _ _ => (0 : ℝ)) (homogeneousPath hn p hp D T g S₁ hTS)
      exact hu₁)
    hu₂ t
  exact hcompat

/-- Choose an observation point inside a finite horizon. -/
private def observationTime
    (T : ℝ) (τ : Set.Ici (0 : ℝ)) : PParabolic.FunctionSpaces.Evolution.ClosedTime T (T + τ.val + 1) :=
  ⟨T + τ.val, le_add_of_nonneg_right τ.property,
    by linarith [show 0 ≤ τ.val from τ.property]⟩

/-- The one globally selected homogeneous evolution, obtained from the finite horizon solutions and
their uniqueness on overlaps. (arXiv:2610.26466v1, `subsec:capacity-proof`). -/
noncomputable def homogeneousSemigroup {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (T : ℝ) : Set.Ici (0 : ℝ) → PParabolic.FunctionSpaces.ValueLp D.carrier →
      PParabolic.FunctionSpaces.ValueLp D.carrier := fun τ g =>
  homogeneousPath hn p hp D T g (T + τ.val + 1) (by have hτ : 0 ≤ τ.val := τ.property; linarith)
    ⟨T + τ.val, le_add_of_nonneg_right τ.property, by linarith [τ.property]⟩

/-- Clamp a nonnegative time to a finite horizon. -/
private def clampedTime
    (T H : ℝ) (hTH : T ≤ H) (τ : Set.Ici (0 : ℝ)) :
      PParabolic.FunctionSpaces.Evolution.ClosedTime T H :=
  ⟨min (T + τ.val) H,
    le_min (le_add_of_nonneg_right τ.property) hTH, min_le_right _ _⟩

/-- The clamped time map is continuous. -/
private theorem clamped_time_continuous (T H : ℝ) (hTH : T ≤ H) :
    Continuous (clampedTime T H hTH) := by
  change Continuous (fun τ : Set.Ici (0 : ℝ) =>
    (⟨min (T + τ.val) H, le_min (le_add_of_nonneg_right τ.property) hTH,
      min_le_right _ _⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime T H))
  exact (continuous_min.comp
    ((continuous_const.add continuous_subtype_val).prodMk continuous_const)).subtype_mk
      (fun τ => ⟨le_min (le_add_of_nonneg_right τ.property) hTH, min_le_right _ _⟩)

/-- The homogeneous semigroup is continuous at a given time. -/
private theorem semigroup_continuous_at {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (T : ℝ) (g : PParabolic.FunctionSpaces.ValueLp D.carrier) (r : Set.Ici (0 : ℝ)) :
    ContinuousAt (fun τ => homogeneousSemigroup hn p hp D T τ g) r := by
  have hr : 0 ≤ r.val := r.property
  let H := T + r.val + 2
  have hTH : T ≤ H := by dsimp [H]; linarith
  let u := homogeneousPath hn p hp D T g H (by dsimp [H]; linarith)
  have hu := (homogeneousPath_spec hn p hp D T g H (by dsimp [H]; linarith)).1
  let clamp := clampedTime T H hTH
  have hcont : Continuous (fun τ => u (clamp τ)) :=
    u.continuous.comp (clamped_time_continuous T H hTH)
  let q : Set.Ici (0 : ℝ) := ⟨r.val + 1, add_nonneg hr (by norm_num)⟩
  have hrq : r < q := by change r.val < r.val + 1; norm_num
  have hnear : ∀ᶠ τ : Set.Ici (0 : ℝ) in 𝓝 r, τ.val < r.val + 1 := by
    filter_upwards [Iio_mem_nhds hrq] with τ hτ
    change τ.val < q.val at hτ
    exact hτ
  have heq : (fun τ : Set.Ici (0 : ℝ) => homogeneousSemigroup hn p hp D T τ g) =ᶠ[𝓝 r]
      fun τ => u (clamp τ) := by
    filter_upwards [hnear] with τ hτ
    have hτ0 : 0 ≤ τ.val := τ.property
    have hS : T + τ.val + 1 ≤ H := by dsimp [H]; linarith [hτ]
    have hcompat := homogeneousPath_compatible hn p hp D T
      (T + τ.val + 1) H (by have hτ : 0 ≤ τ.val := τ.property; linarith)
      hS g (observationTime T τ)
    let tLong : PParabolic.FunctionSpaces.Evolution.ClosedTime T H :=
      PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hS
        (observationTime T τ)
    have hclamp : clamp τ = tLong := by
      apply Subtype.ext
      dsimp [clamp, clampedTime, tLong,
        PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion]
      exact min_eq_left (by dsimp [H]; linarith [hτ])
    have hcompat' :
        (homogeneousPath hn p hp D T g (T + τ.val + 1)
          (by have hτ : 0 ≤ τ.val := τ.property; linarith)) (observationTime T τ) =
        u tLong := by
      simpa only [u, tLong,
        PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion] using hcompat
    have hobs : observationTime T τ =
        (⟨T + τ.val, le_add_of_nonneg_right hτ0,
          by have hτ : 0 ≤ τ.val := τ.property; linarith⟩ :
            PParabolic.FunctionSpaces.Evolution.ClosedTime T (T + τ.val + 1)) := by
      apply Subtype.ext
      rfl
    rw [hobs] at hcompat'
    simpa only [homogeneousSemigroup, hclamp] using hcompat'
  exact hcont.continuousAt.congr heq.symm

/-- Strong continuity of the single chosen homogeneous evolution. (arXiv:2610.26466v1,
`subsec:capacity-proof`). -/
theorem continuous_homogeneousSemigroup {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (T : ℝ) (g : PParabolic.FunctionSpaces.ValueLp D.carrier) :
    Continuous (fun τ => homogeneousSemigroup hn p hp D T τ g) := by
  rw [continuous_iff_continuousAt]
  intro r
  exact semigroup_continuous_at hn p hp D T g r

/-- The chosen homogeneous evolution has the prescribed strong initial trace. (arXiv:2610.26466v1,
`subsec:capacity-proof`). -/
theorem homogeneousSemigroup_zero {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (T : ℝ) (g : PParabolic.FunctionSpaces.ValueLp D.carrier) :
    homogeneousSemigroup hn p hp D T ⟨0, by norm_num⟩ g = g := by
  let τ₀ : Set.Ici (0 : ℝ) := ⟨0, by norm_num⟩
  let S := T + τ₀.val + 1
  have hTS : T < S := by
    dsimp [S]
    have h0 : 0 ≤ τ₀.val := τ₀.property
    linarith
  have hspec := (homogeneousPath_spec hn p hp D T g S hTS).1
  have hobs : observationTime T τ₀ =
      PParabolic.FunctionSpaces.Evolution.initialTime hTS := by
    apply Subtype.ext
    simp [observationTime, τ₀]
  change homogeneousPath hn p hp D T g S hTS
      (observationTime T τ₀) = g
  rw [hobs]
  exact hspec.1

/-- L² contraction for the same selected evolution family, with coefficient one. (arXiv:2610.26466v1,
`subsec:capacity-proof`). -/
theorem norm_homogeneousSemigroup_sub_le {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (T : ℝ) (τ : Set.Ici (0 : ℝ)) (f g : PParabolic.FunctionSpaces.ValueLp D.carrier) :
    ‖homogeneousSemigroup hn p hp D T τ f - homogeneousSemigroup hn p hp D T τ g‖ ≤ ‖f - g‖ := by
  have hτ : 0 ≤ τ.val := τ.property
  have hTS : T < T + τ.val + 1 := by linarith
  have hfin := finite_path_contraction hn p hp D T (T + τ.val + 1) hTS f g
    (observationTime T τ)
  have hobs : observationTime T τ =
      (⟨T + τ.val, le_add_of_nonneg_right hτ, by linarith⟩ :
        PParabolic.FunctionSpaces.Evolution.ClosedTime T (T + τ.val + 1)) := by
    apply Subtype.ext
    rfl
  rw [hobs] at hfin
  simpa only [homogeneousSemigroup] using hfin

/-- The normalized homogeneous evolution satisfies the restart law. -/
private theorem semigroup_law {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (T : ℝ) (s t : Set.Ici (0 : ℝ)) (g : PParabolic.FunctionSpaces.ValueLp D.carrier) :
    homogeneousSemigroup hn p hp D T
        ⟨s.val + t.val, by change 0 ≤ s.val + t.val; exact add_nonneg s.property t.property⟩ g =
      homogeneousSemigroup hn p hp D (T + s.val) t
        (homogeneousSemigroup hn p hp D T s g) := by
  let a := s.val
  let b := t.val
  let J := b + 2
  let L := a + J
  let S := T + L
  have ha : 0 ≤ a := by dsimp [a]; exact s.property
  have hb : 0 ≤ b := by dsimp [b]; exact t.property
  have hJ : 0 < J := by dsimp [J]; linarith [hb]
  have hL : 0 < L := by dsimp [L, J]; linarith [ha, hb]
  have hTS : T < S := by dsimp [S]; linarith [hL]
  let u := homogeneousPath hn p hp D T g S hTS
  have hu := (homogeneousPath_spec hn p hp D T g S hTS).1
  have hNorm := unshift_solution hn p D.geometry.1 D.geometry.2.2.1
    (PParabolic.IsWienerExponent.isEnergyExponent hn p hp) T L hL g u hu
  let u0 := unshiftPath u
  obtain ⟨v0, hv0, hRestartEval⟩ :=
    restart_normalized_solution hn p D.geometry.1 D.geometry.2.2.1
      (PParabolic.IsWienerExponent.isEnergyExponent hn p hp) a J (by dsimp [a]; exact s.property) hJ g u0 hNorm
  let q := homogeneousSemigroup hn p hp D T s g
  let tA : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 L :=
    ⟨a, s.property, by dsimp [L, a, J]; linarith [t.property]⟩
  let tAB : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 L :=
    ⟨a + b, add_nonneg s.property t.property, by dsimp [L, a, b, J]; linarith [t.property]⟩
  let tB : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 J :=
    ⟨b, t.property, by dsimp [J, b]; linarith⟩
  let tOrigA : PParabolic.FunctionSpaces.Evolution.ClosedTime T S :=
    ⟨T + a, le_add_of_nonneg_right s.property,
      by dsimp [S, L, a, J]; linarith [t.property]⟩
  let tOrigAB : PParabolic.FunctionSpaces.Evolution.ClosedTime T S :=
    ⟨T + a + b, by
        calc
          T ≤ T + a := le_add_of_nonneg_right ha
          _ ≤ T + a + b := le_add_of_nonneg_right hb,
      by dsimp [S, L, a, b, J]; linarith [hb]⟩
  have hSsmall : T + a + 1 ≤ S := by dsimp [S, L, a, J]; linarith [hb]
  have hStartSmall : T < T + a + 1 := by linarith [ha]
  have hCompatA := homogeneousPath_compatible hn p hp D T
    (T + a + 1) S hStartSmall hSsmall g (observationTime T s)
  have hq : q = u tOrigA := by
    simpa [q, homogeneousSemigroup, observationTime, u, S, hTS,
      PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion] using hCompatA
  have hUnshiftA : u0 tA = u tOrigA := by
    change u (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime T tA) = _
    congr 1
  have hq0 : q = u0 tA := hq.trans hUnshiftA.symm
  let vAbs := PParabolic.Equation.Internal.Reception.TimeTranslation.shiftPath (T + a) v0
  have hAbs := PParabolic.Equation.Internal.Reception.TimeTranslation.shift_solution
    (H := J) hJ hv0 (T + a)
  let SR := (T + a) + b + 1
  have hRightHorizon : SR ≤ (T + a) + J := by
    dsimp [SR, J]
    linarith [hb]
  have hRightStart : T + a < T + a + b + 1 := by
    dsimp [a, b]
    linarith [hb]
  let uShort := homogeneousPath hn p hp D (T + a) q SR hRightStart
  have huShort := (homogeneousPath_spec hn p hp D (T + a) q SR hRightStart).1
  have hAbsShort := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.restrictHorizon
    hRightStart hRightHorizon hAbs
  have hAbsShortQ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      D.geometry.1 D.geometry.2.2.1 (PParabolic.IsWienerExponent.isEnergyExponent hn p hp) hRightStart q
      (fun _ _ _ => (0 : ℝ)) (vAbs.restrictHorizon hRightHorizon) := by
    rcases hAbsShort with ⟨hinit, z, d, hwAbs⟩
    have hinit' : (vAbs.restrictHorizon hRightHorizon)
        (PParabolic.FunctionSpaces.Evolution.initialTime hRightStart) = u0 tA := by
      simpa [tA] using hinit
    refine ⟨hinit'.trans hq0.symm, z, d, ?_⟩
    simpa [zeroReaction] using hwAbs
  have hEq := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq
    (PParabolic.IsWienerExponent.isEnergyExponent hn p hp) hRightStart
    (zero_reaction_bounded (D := D.carrier) (b := T + a) (S := SR)) huShort hAbsShortQ
  let tShort : PParabolic.FunctionSpaces.Evolution.ClosedTime (T + a) SR :=
    observationTime (T + a) t
  let tLong := PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime (T + a) tB
  have htime : PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion
      hRightHorizon tShort = tLong := by
      apply Subtype.ext
      change T + a + t.val = T + a + b
      rfl
  have hShiftEval : vAbs tLong = v0 tB := by
    change v0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftClosedTime (T + a) tLong) = _
    change v0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftClosedTime (T + a)
      (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime (T + a) tB)) = _
    congr 1
    simp [PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftClosedTime,
      PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime]
  have hRightEval :
      homogeneousSemigroup hn p hp D (T + a) t q = v0 tB := by
    calc
      _ = uShort tShort := by
        rfl
      _ = (vAbs.restrictHorizon hRightHorizon) tShort :=
            congrArg (fun w : PParabolic.FunctionSpaces.Evolution.HPath D.carrier (T + a) SR => w tShort) hEq
      _ = vAbs (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hRightHorizon tShort) := by
        rfl
      _ = vAbs tLong := by rw [htime]
      _ = v0 tB := hShiftEval
  let SL := T + (a + b) + 1
  have hTSL : T < SL := by dsimp [SL]; linarith [ha, hb]
  have hSLeft : SL ≤ S := by dsimp [SL, S, L, J]; linarith [hb]
  have hOriginalLeft := homogeneousPath_compatible hn p hp D T
    SL S hTSL hSLeft g
    (observationTime T ⟨a + b, by dsimp [a, b]; exact add_nonneg ha hb⟩)
  have hLeftRaw :
      homogeneousSemigroup hn p hp D T
          ⟨a + b, by dsimp [a, b]; exact add_nonneg ha hb⟩ g =
        u (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hSLeft
          (observationTime T ⟨a + b, by dsimp [a, b]; exact add_nonneg ha hb⟩)) := by
    simpa [homogeneousSemigroup, observationTime, u, S, a, b,
      PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion] using hOriginalLeft
  have hLeftTime : PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hSLeft
      (observationTime T ⟨a + b, by dsimp [a, b]; exact add_nonneg ha hb⟩) = tOrigAB := by
    apply Subtype.ext
    dsimp [observationTime, tOrigAB, a, b,
      PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion]
    ring
  have hLeftEval :
      homogeneousSemigroup hn p hp D T
          ⟨a + b, by dsimp [a, b]; exact add_nonneg ha hb⟩ g = u tOrigAB := by
    exact hLeftRaw.trans (congrArg u hLeftTime)
  have hRestartEval' : v0 tB = u0 tAB := hRestartEval tB
  have hUnshiftAB : u0 tAB = u tOrigAB := by
    change u (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime T tAB) = _
    congr 1
  calc
    _ = u tOrigAB := hLeftEval
    _ = v0 tB := hUnshiftAB.symm.trans hRestartEval'.symm
    _ = homogeneousSemigroup hn p hp D (T + a) t q := hRightEval.symm

/-- The selected homogeneous evolution satisfies the restart identity across its common
finite-horizon choices. (arXiv:2610.26466v1, `subsec:capacity-proof`). -/
theorem homogeneousSemigroup_add {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (T : ℝ) (s t : Set.Ici (0 : ℝ)) (g : PParabolic.FunctionSpaces.ValueLp D.carrier) :
    homogeneousSemigroup hn p hp D T
        ⟨s.val + t.val, by change 0 ≤ s.val + t.val; exact add_nonneg s.property t.property⟩ g =
      homogeneousSemigroup hn p hp D (T + s.val) t
        (homogeneousSemigroup hn p hp D T s g) :=
  semigroup_law hn p hp D T s t g

/-- The fixed homogeneous semigroup preserves the almost-everywhere order of its two initial values.
(arXiv:2610.26466v1, `subsec:capacity-proof`). -/
theorem homogeneousSemigroup_mono {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (T : ℝ)
    (f g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hfg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier, f x ≤ g x)
    (τ : Set.Ici (0 : ℝ)) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      homogeneousSemigroup hn p hp D T τ f x ≤ homogeneousSemigroup hn p hp D T τ g x := by
  let S : ℝ := T + τ.val + 1
  have hTS : T < S := by
    change T < T + τ.val + 1
    have hτ : 0 ≤ τ.val := τ.property
    have hpos : 0 < τ.val + 1 := add_pos_of_nonneg_of_pos hτ (by norm_num)
    calc
      T = T + 0 := by ring
      _ < T + (τ.val + 1) := by simpa using add_lt_add_right hpos T
      _ = T + τ.val + 1 := by ring
  let t : PParabolic.FunctionSpaces.Evolution.ClosedTime T S :=
    ⟨T + τ.val, le_add_of_nonneg_right τ.property, by
      change T + τ.val ≤ T + τ.val + 1
      exact le_add_of_nonneg_right (by norm_num)⟩
  have hfsolution := (homogeneousPath_spec hn p hp D T f S hTS).1
  have hgsolution := (homogeneousPath_spec hn p hp D T g S hTS).1
  have horder := hfsolution.le_of_initial_le
    (PParabolic.IsWienerExponent.isEnergyExponent hn p hp) hTS hgsolution hfg t
  simpa [homogeneousSemigroup, S, t] using horder

end PParabolic.Equation.Evolution
