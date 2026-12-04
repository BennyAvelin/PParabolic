/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.Existence.Reaction.HorizonRestriction
public import PParabolic.Equation.Evolution.Equation
public import PParabolic.Equation.Weak.Basic.Definitions
import PParabolic.Obstacle.Penalty.ClippedExistence
import PParabolic.Equation.Weak.Basic.Adapters
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.Equation.Weak.Basic.Profiles
import PParabolic.Obstacle.Penalty.PathUniqueness
import PParabolic.Obstacle.Penalty.ClippedPaths
import PParabolic.Obstacle.Penalty.ClippedLiteralEquivalence
import PParabolic.Obstacle.Penalty.SourceStep
import PParabolic.Capacity.Infrastructure.Necessity.RestrictedDensityHeightCapacity
import PParabolic.Existence.Reaction.HorizonCompatibilityProvider
import PParabolic.Obstacle.Penalty.SmoothTranslations

/-! Coherent finite-horizon restrictions for the obstacle penalty family. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Filter

namespace PParabolic.Obstacle.Penalty

/-- Extend a finite-horizon value representative by zero outside its time interval. -/
private def rawScalar {n : ℕ} {b T : ℝ}
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (y : PParabolic.Space n × ℝ) : ℝ :=
  if ht : y.2 ∈ Set.Ioo b T then U (y.1, ⟨y.2, ht.1, ht.2⟩) else 0

/-- Extend a finite-horizon gradient representative by zero outside its time interval. -/
private def rawGradient {n : ℕ} {b T : ℝ}
    (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  if ht : y.2 ∈ Set.Ioo b T then G (y.1, ⟨y.2, ht.1, ht.2⟩) else 0

/-- Clamp a real value to the interval from zero to `a`. -/
private def clip (a x : ℝ) : ℝ := max 0 (min a x)

/-- The clipping map is continuous. -/
private theorem clip_continuous (a : ℝ) :
    Continuous (fun x : ℝ => clip a x) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The clipping map takes values between zero and its upper endpoint. -/
private theorem clip_bounds {a x : ℝ} (ha : 0 ≤ a) :
    0 ≤ clip a x ∧ clip a x ≤ a := by
  constructor
  · exact le_max_left _ _
  · dsimp [clip]
    calc
      max 0 (min a x) ≤ max 0 a := max_le_max le_rfl (min_le_left _ _)
      _ = a := max_eq_right ha

/-- Clipping fixes every value already in the interval `[0,a]`. -/
private theorem clip_eq_of_bounds {a x : ℝ} (hx₀ : 0 ≤ x) (hxa : x ≤ a) :
    clip a x = x := by
  simp [clip, min_eq_right hxa, max_eq_right hx₀]

/-- The clipped reaction is bounded and nonincreasing on each finite horizon. -/
private theorem clipped_reaction_bounded {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψm : Measurable ψ)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (j : ℕ) :
    PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T
      (((j + 1 : ℕ) : ℝ) * a)
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) ψ) := by
  let N : ℝ := ((j + 1 : ℕ) : ℝ)
  let ψT : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
    fun x t => ψ (x, (t : ℝ))
  let g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ :=
    fun x t s => N * max (ψT x t - max s 0) 0
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hψTmeas : Measurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        ψ (y.1, (y.2 : ℝ))) := by
    apply hψm.comp
    exact measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  have hψTbounds : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      0 ≤ ψ (y.1, (y.2 : ℝ)) ∧ ψ (y.1, (y.2 : ℝ)) ≤ a :=
    Filter.Eventually.of_forall fun y => hψbounds (y.1, (y.2 : ℝ))
  have hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T
      (N * a) g := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro s
        exact (measurable_const.mul
          ((hψTmeas.sub measurable_const).max measurable_const)).nullMeasurable
      · exact Filter.Eventually.of_forall fun y =>
          continuous_const.mul
            ((continuous_const.sub (continuous_id.max continuous_const)).max continuous_const)
    · filter_upwards [hψTbounds] with y hy
      constructor
      · intro s
        have hnonneg : 0 ≤ max (ψT y.1 y.2 - max s 0) 0 := le_max_right _ _
        have hupper : max (ψT y.1 y.2 - max s 0) 0 ≤ a :=
          max_le ((sub_le_self _ (le_max_right s 0)).trans hy.2) ha
        rw [abs_of_nonneg (mul_nonneg hN hnonneg)]
        exact mul_le_mul_of_nonneg_left hupper hN
      · intro s t hst
        exact mul_le_mul_of_nonneg_left
          (max_le_max (sub_le_sub_left (max_le_max hst le_rfl) _) le_rfl) hN
  have heq : g = PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) ψ := by
    funext x t s
    simp [g, ψT, N, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty,
      Nat.cast_add]
  simpa [heq, N, Nat.cast_add] using hg

/-- Joint value and gradient representatives inherit the path's finite-horizon energy. -/
private theorem joint_has_energy_on {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b T : ℝ}
    (hp : PParabolic.IsEnergyExponent n p)
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hDb)
    (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness
      hn p hD hDb hp
      g u z d)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.HilbertVec n)
    (hrep : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p hD hDb u z U G) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T
      (rawScalar U) (rawGradient G) := by
  classical
  let zSob : ℝ → PParabolic.Sobolev p hD := fun t =>
    if ht : t ∈ Set.Ioo b T then
      PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD
        (z ⟨t, ht.1, ht.2⟩).toClass
    else 0
  let embed : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb →L[ℝ]
      PParabolic.Sobolev p hD :=
    (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD).toContinuousLinearMap.comp
      PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv.toContinuousLinearMap
  have hzTime : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => embed (z t))
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := embed.comp_memLp' hw.1
  have hzSob : MemLp zSob p.q (volume.restrict (Set.Ioo b T)) := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff]
    have hzSub : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => zSob t.val) =
        fun t => embed (z t) := by
      funext t
      have ht : t.val ∈ Set.Ioo b T := ⟨t.property.1, t.property.2⟩
      simp only [zSob, dif_pos ht, embed]
      have htime : (⟨t.val, ht.1, ht.2⟩ : PParabolic.FunctionSpaces.Evolution.Time b T) = t :=
        Subtype.ext rfl
      rw [htime]
      rfl
    rw [hzSub]
    exact hzTime
  have hU : AEStronglyMeasurable (rawScalar U)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T]
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
      (n := n) b T).aestronglyMeasurable_map_iff.mpr (by
        simpa [Function.comp_def, PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime,
          rawScalar] using hrep.1)
  have hG : AEStronglyMeasurable (rawGradient G)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T]
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
      (n := n) b T).aestronglyMeasurable_map_iff.mpr (by
        simpa [Function.comp_def, PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime,
          rawGradient] using hrep.2.1)
  have hshare : ∀ᵐ t ∂volume.restrict (Set.Ioo b T),
      ((zSob t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
          (fun x => rawScalar U (x, t)) ∧
      ((zSob t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
          volume.restrict D] (fun x => rawGradient G (x, t)) := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff]
    filter_upwards [hw.2.2.1, hrep.2.2] with t hpath hsections
    have hval := PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (z t)
    have hpathFun :
        (fun x : PParabolic.Space n =>
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t)) x) =
        fun x => (PParabolic.FunctionSpaces.Evolution.HPath.interior u t :
          PParabolic.Space n → ℝ) x :=
      congrArg (fun f : PParabolic.FunctionSpaces.ValueLp D =>
        (f : PParabolic.Space n → ℝ)) hpath
    have ht : (t.val : ℝ) ∈ Set.Ioo b T := ⟨t.property.1, t.property.2⟩
    have htime : (⟨t.val, ht.1, ht.2⟩ : PParabolic.FunctionSpaces.Evolution.Time b T) = t :=
      Subtype.ext rfl
    refine ⟨?_, ?_⟩
    · filter_upwards [hsections.1, hval] with x hU hscalar
      simp only [zSob, dif_pos ht, htime, rawScalar]
      change ((z t).toClass.val.fst : PParabolic.Space n → ℝ) x = _
      exact hscalar.symm.trans ((congrFun hpathFun x).trans hU.symm)
    · filter_upwards [hsections.2] with x hG
      simp only [zSob, dif_pos ht, htime, rawGradient]
      change ((z t).toClass.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x = _
      exact hG.symm
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_of_profile
    hD hDb zSob hzSob hU hG hshare

/-- (manuscript, `subsec:penalization`): on every finite horizon the fixed paths solve the actual
penalty equation and agree under restriction. One clipped global value family and its one
coherent gradient family retain the same path sections and full-horizon energy data. -/
theorem exists_coherent_penalty_horizons {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpW : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψm : Measurable ψ)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hψcompact : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ D.carrier ×ˢ Set.Ioi b) :
    ∃ hp : PParabolic.IsEnergyExponent n p,
      ∃ paths : ∀ _j T, b < T → PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T,
      ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        (∀ j T (hT : b < T),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
            D.geometry.1 D.geometry.2.2.1 hp hT 0
            (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0)
            (paths j T hT)) ∧
        (∀ j T (hT : b < T) v,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
            D.geometry.1 D.geometry.2.2.1 hp hT 0
            (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0) v →
          v = paths j T hT) ∧
        (∀ j T₁ (hT₁ : b < T₁) T₂ (hT₂ : b < T₂) (hT : T₁ ≤ T₂),
          paths j T₁ hT₁ = (paths j T₂ hT₂).restrictHorizon hT) ∧
        (∀ j T (hT : b < T),
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => u j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
              (paths j T hT).interior t) ∧
        (∀ j, AEStronglyMeasurable (u j) (volume.restrict (D.carrier ×ˢ Set.Ioi b))) ∧
        (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
        (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (D.carrier ×ˢ Set.Ioi b) (u j) (G j)) ∧
        (∀ j T (_hT : b < T),
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T (u j) (G j)) ∧
        (∀ j z, z ∉ D.carrier ×ˢ Set.Ioi b → u j z = 0) := by
  classical
  obtain ⟨hpLower, hp⟩ := PParabolic.IsWienerExponent.singular_threshold_and_energy hn p hpW
  have hbound := PParabolic.Obstacle.Penalty.clipped_penalty_paths_bounds
    hn p hpW D b a ha ψ hψm
    hψbounds hψcompact hψsupport
  obtain ⟨hp', hbound⟩ := hbound
  have hactual := PParabolic.Obstacle.Penalty.existsUnique_penalty_solution_on_finite_horizon hn p hpW D b a ha ψ
    hψm hψbounds hψcompact hψsupport
  obtain ⟨hp'', hactual⟩ := hactual
  let paths : ∀ j T, b < T → PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T :=
    fun j T hT => Classical.choose (ExistsUnique.exists (hbound j T hT))
  have hpathData (j : ℕ) (T : ℝ) (hT : b < T) :=
    Classical.choose_spec (ExistsUnique.exists (hbound j T hT))
  let z : ∀ j T (hT : b < T),
      PParabolic.FunctionSpaces.Evolution.Time b T →
        PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1 :=
    fun j T hT => Classical.choose (hpathData j T hT).2
  have hz j T hT := Classical.choose_spec (hpathData j T hT).2
  let d : ∀ j T (hT : b < T),
      PParabolic.FunctionSpaces.Evolution.Time b T →
        PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
          D.geometry.1 D.geometry.2.2.1 :=
    fun j T hT => Classical.choose (hz j T hT)
  have hd j T hT := Classical.choose_spec (hz j T hT)
  let U : ∀ j T (hT : b < T),
      PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
    fun j T hT => Classical.choose (hd j T hT)
  have hU j T hT := Classical.choose_spec (hd j T hT)
  let J : ∀ j T (hT : b < T),
      PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
        PParabolic.HilbertVec n :=
    fun j T hT => Classical.choose (hU j T hT)
  have hJ j T hT := Classical.choose_spec (hU j T hT)
  have hpayload j T hT := hJ j T hT
  let Uraw : ∀ j T (hT : b < T), PParabolic.Space n × ℝ → ℝ :=
    fun j T hT => rawScalar (U j T hT)
  let Graw : ∀ j T (hT : b < T), PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    fun j T hT => rawGradient (J j T hT)
  let Uclip : ∀ j T (hT : b < T), PParabolic.Space n × ℝ → ℝ :=
    fun j T hT y => clip a (Uraw j T hT y)
  have hpathActual (j : ℕ) (T : ℝ) (hT : b < T) :
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        D.geometry.1 D.geometry.2.2.1 hp hT 0
        (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0)
        (paths j T hT) := by
    obtain ⟨v, hv, huniq⟩ := hactual j T hT
    have hclip := (hpathData j T hT).1
    have hclipUnique : ∀ w : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
          D.geometry.1 D.geometry.2.2.1 hp hT 0
          (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) ψ) w →
          w = paths j T hT := by
      intro w hw
      exact PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hp hT
        (clipped_reaction_bounded D.carrier b T a ha ψ hψm hψbounds j) hw hclip
    have heq := (PParabolic.Obstacle.Internal.Evolution.Penalty.clipped_solution_and_eq_of_literal hn p
      D.geometry.1 D.geometry.2.2.1 hp hT (j + 1) ψ (paths j T hT) hclipUnique v hv).2.2
    rw [← heq]
    exact hv
  have hpathActualUnique (j : ℕ) (T : ℝ) (hT : b < T)
      (v : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T)
      (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        D.geometry.1 D.geometry.2.2.1 hp hT 0
        (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0) v) :
      v = paths j T hT := by
    obtain ⟨w, hw, huniq⟩ := hactual j T hT
    have hclip := (hpathData j T hT).1
    have hclipUnique : ∀ q : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
          D.geometry.1 D.geometry.2.2.1 hp hT 0
          (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) ψ) q →
          q = paths j T hT := by
      intro q hq
      exact PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hp hT
        (clipped_reaction_bounded D.carrier b T a ha ψ hψm hψbounds j) hq hclip
    have hEq := (PParabolic.Obstacle.Internal.Evolution.Penalty.clipped_solution_and_eq_of_literal hn p
      D.geometry.1 D.geometry.2.2.1 hp hT (j + 1) ψ (paths j T hT) hclipUnique w hw).2.2
    exact (huniq v hv).trans hEq
  have hcompat (j : ℕ) (T₁ : ℝ) (hT₁ : b < T₁) (T₂ : ℝ) (hT₂ : b < T₂)
      (hT : T₁ ≤ T₂) : paths j T₁ hT₁ = (paths j T₂ hT₂).restrictHorizon hT := by
    have hshort := (hpathActual j T₂ hT₂).restrictHorizon hT₁ hT
    have hshort' : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        D.geometry.1 D.geometry.2.2.1 hp hT₁ 0
        (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0)
        ((paths j T₂ hT₂).restrictHorizon hT) := by
      convert hshort using 1
      ext x t s
      rfl
    exact (hpathActualUnique j T₁ hT₁ _ hshort').symm
  have hrawEnergy (j : ℕ) (T : ℝ) (hT : b < T) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T
        (Uraw j T hT) (Graw j T hT) := by
    rcases hpayload j T hT with ⟨hw, hrep, _hidentity, _hslice, _hclip⟩
    let g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ :=
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) ψ
    exact joint_has_energy_on hn p D.geometry.1 D.geometry.2.2.1 hp g
      (paths j T hT) (z j T hT) (d j T hT) hw (U j T hT) (J j T hT) hrep
  have hμ (T : ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T =
        volume.restrict (PParabolic.spaceTimeCylinder D.carrier b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hUclipMeas (j : ℕ) (T : ℝ) (hT : b < T) :
      AEStronglyMeasurable (Uclip j T hT)
        (volume.restrict (PParabolic.spaceTimeCylinder D.carrier b T)) := by
    rw [← hμ T]
    exact (continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
      (hrawEnergy j T hT).value_memLp.aestronglyMeasurable
  have hUclipShare (j : ℕ) (T : ℝ) (hT : b < T) :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => Uclip j T hT (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (paths j T hT).interior t := by
    rcases hpayload j T hT with ⟨_hw, hrep, _hidentity, _hslice, hclip⟩
    have hbounds := hclip
    have hsections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hbounds
    filter_upwards [hrep.2.2, hsections] with t ht hb
    filter_upwards [ht.1, hb] with x hU hx
    have htime : (⟨t.val, t.property.1, t.property.2⟩ :
        PParabolic.FunctionSpaces.Evolution.Time b T) = t := Subtype.ext rfl
    change clip a (rawScalar (U j T hT) (x, t.val)) =
      (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t :
        PParabolic.Space n → ℝ) x
    rw [show rawScalar (U j T hT) (x, t.val) = U j T hT (x, t) by
      simp [rawScalar, htime]]
    rw [clip_eq_of_bounds hx.1 hx.2.1]
    exact hU
  have hUclipEnergy (j : ℕ) (T : ℝ) (hT : b < T) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T
        (Uclip j T hT) (Graw j T hT) := by
    have hclipAE : Uraw j T hT =ᵐ[
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T]
        Uclip j T hT := by
      rcases hpayload j T hT with ⟨_hw, _hrep, _hidentity, _hslice, hbounds⟩
      have hbounds' : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          D.carrier b T,
          0 ≤ U j T hT y ∧ U j T hT y ≤ a := by
        filter_upwards [hbounds] with y hy
        exact ⟨hy.1, hy.2.1⟩
      have hclip' : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          D.carrier b T,
          Uraw j T hT (y.1, y.2.val) = Uclip j T hT (y.1, y.2.val) := by
        filter_upwards [hbounds'] with y hy
        have ht : (y.2 : ℝ) ∈ Set.Ioo b T := ⟨y.2.property.1, y.2.property.2⟩
        simp only [Uraw, Uclip, rawScalar, dif_pos ht]
        exact (clip_eq_of_bounds hy.1 hy.2).symm
      exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff).mp hclip'
    exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (hrawEnergy j T hT) hclipAE Filter.EventuallyEq.rfl
  have hUclipSections (j : ℕ) (T : ℝ) (hT : b < T) :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => Uclip j T hT (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (paths j T hT).interior t := hUclipShare j T hT
  have hglue (j : ℕ) : ∃ v : PParabolic.Space n × ℝ → ℝ,
      AEStronglyMeasurable v (volume.restrict (D.carrier ×ˢ Set.Ioi b)) ∧
      ∀ T (hT : b < T),
        v =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D.carrier b T)] Uclip j T hT := by
    apply PParabolic.Capacity.Internal.Necessity.compatible_energy_paths_measurable_glue
      D.carrier D.geometry.1 b b (paths j) (fun T₁ h₁ T₂ h₂ t htb ht₁ ht₂ => ?_)
      (Uclip j) (hUclipMeas j) (hUclipShare j)
    let τ₁ : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₁ := ⟨t, htb, ht₁⟩
    by_cases hle : T₁ ≤ T₂
    · have he := congrArg
        (fun f : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T₁ => f τ₁)
        (hcompat j T₁ h₁ T₂ h₂ hle)
      let τ₂ : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₂ := ⟨t, htb, ht₂⟩
      have hτ : PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hle τ₁ = τ₂ := by
        apply Subtype.ext
        rfl
      simpa [τ₁, PParabolic.FunctionSpaces.Evolution.HPath.restrictHorizon, hτ] using he
    · have hlt : T₂ ≤ T₁ := le_of_not_ge hle
      let τ₂ : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₂ := ⟨t, htb, ht₂⟩
      have he := congrArg
        (fun f : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T₂ => f τ₂)
        (hcompat j T₂ h₂ T₁ h₁ hlt)
      have hτ : PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hlt τ₂ = τ₁ := by
        apply Subtype.ext
        rfl
      simpa [τ₂, PParabolic.FunctionSpaces.Evolution.HPath.restrictHorizon, hτ] using he.symm
  let uRaw : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => Classical.choose (hglue j)
  have huRaw (j : ℕ) := Classical.choose_spec (hglue j)
  let u : ℕ → PParabolic.Space n × ℝ → ℝ := fun j y =>
    if hy : y ∈ D.carrier ×ˢ Set.Ioi b then clip a (uRaw j y) else 0
  have huMeas (j : ℕ) : AEStronglyMeasurable (u j)
      (volume.restrict (D.carrier ×ˢ Set.Ioi b)) := by
    have hclip : AEStronglyMeasurable (fun y => clip a (uRaw j y))
        (volume.restrict (D.carrier ×ˢ Set.Ioi b)) :=
      (clip_continuous a).comp_aestronglyMeasurable (huRaw j).1
    have heq : u j =ᵐ[volume.restrict (D.carrier ×ˢ Set.Ioi b)]
        (fun y => clip a (uRaw j y)) := by
      filter_upwards [ae_restrict_mem (D.geometry.1.prod isOpen_Ioi).measurableSet] with y hy
      simp only [u, dif_pos hy]
    exact hclip.congr heq.symm
  have huBounds (j : ℕ) (y : PParabolic.Space n × ℝ) :
      0 ≤ u j y ∧ u j y ≤ a := by
    by_cases hy : y ∈ D.carrier ×ˢ Set.Ioi b
    · simp only [u, dif_pos hy]
      exact clip_bounds (a := a) (x := uRaw j y) ha
    · simp only [u, dif_neg hy]
      simp [ha]
  have huOutside (j : ℕ) (y : PParabolic.Space n × ℝ)
      (hy : y ∉ D.carrier ×ˢ Set.Ioi b) : u j y = 0 := by
    simp only [u, dif_neg hy]
  have huEq (j : ℕ) (T : ℝ) (hT : b < T) :
      u j =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D.carrier b T)] Uclip j T hT := by
    have hsubset : PParabolic.spaceTimeCylinder D.carrier b T ⊆ D.carrier ×ˢ Set.Ioi b := by
      intro y hy
      exact ⟨hy.1, hy.2.1⟩
    filter_upwards [(huRaw j).2 T hT,
      ae_restrict_mem (D.geometry.1.prod isOpen_Ioo).measurableSet] with y hy hyC
    have hclipBounds := clip_bounds (a := a) (x := Uraw j T hT y) ha
    have hfix : clip a (Uclip j T hT y) = Uclip j T hT y := by
      simpa [Uclip] using clip_eq_of_bounds hclipBounds.1 hclipBounds.2
    calc
      u j y = clip a (uRaw j y) := by
        simp only [u, dif_pos (hsubset hyC)]
      _ = clip a (Uclip j T hT y) := by
        simpa [uRaw] using congrArg (clip a) hy
      _ = Uclip j T hT y := hfix
  have hsections (j : ℕ) (T : ℝ) (hT : b < T) :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (paths j T hT).interior t := by
    have hlocal (T : ℝ) (hT : b < T) : AEStronglyMeasurable (u j)
        (volume.restrict (PParabolic.spaceTimeCylinder D.carrier b T)) := by
      have hsub : PParabolic.spaceTimeCylinder D.carrier b T ⊆ D.carrier ×ˢ Set.Ioi b := by
        intro y hy
        exact ⟨hy.1, hy.2.1⟩
      exact (huMeas j).mono_measure (Measure.restrict_mono hsub le_rfl)
    exact PParabolic.Capacity.Internal.Necessity.compatible_energy_paths_sections
      D.carrier b b (paths j) (Uclip j) (u j)
      hlocal
      (hUclipMeas j) (huEq j) (hUclipShare j) T hT
  let G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j =>
    Classical.choose ((PParabolic.Capacity.Internal.Necessity.finite_energy_representative_local
      p D.carrier D.geometry.1 b b (u j) (Uclip j) (huMeas j) (huEq j)
      (fun (T : ℝ) (hT : b < T) =>
        Exists.intro (Graw j T hT) (hUclipEnergy j T hT))).2)
  have hGdata (j : ℕ) := PParabolic.Capacity.Internal.Necessity.finite_energy_representative_local
      p D.carrier D.geometry.1 b b (u j) (Uclip j) (huMeas j) (huEq j)
      (fun (T : ℝ) (hT : b < T) =>
        Exists.intro (Graw j T hT) (hUclipEnergy j T hT))
  have hGcoh (j : ℕ) : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (D.carrier ×ˢ Set.Ioi b) (u j) (G j) := Classical.choose_spec (hGdata j).2
  have hGpair (j : ℕ) :=
    PParabolic.Capacity.Internal.Necessity.coherent_gradient_pairing_on_horizons
      p D.carrier D.geometry.1 b b (u j) (G j) (Uclip j) (Graw j)
      (PParabolic.Capacity.Internal.Necessity.finite_energy_representative_local
        p D.carrier D.geometry.1 b b (u j) (Uclip j) (huMeas j) (huEq j)
        (fun T hT => ⟨Graw j T hT, hUclipEnergy j T hT⟩)).1
      (hGcoh j) (huEq j) (hUclipEnergy j)
  have henergyGlobal (j : ℕ) (T : ℝ) (hT : b < T) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T (u j) (G j) := by
    have hvalue : Uclip j T hT =ᵐ[
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T] u j := by
      rw [hμ T]
      exact (huEq j T hT).symm
    have hgrad : Graw j T hT =ᵐ[
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T] G j := by
      rw [hμ T]
      exact (hGpair j).1 T hT |>.symm
    exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (hUclipEnergy j T hT) hvalue hgrad
  refine ⟨hp, paths, u, G, hpathActual, hpathActualUnique, hcompat, hsections,
    huMeas, huBounds, hGcoh, henergyGlobal, huOutside⟩

end PParabolic.Obstacle.Penalty
