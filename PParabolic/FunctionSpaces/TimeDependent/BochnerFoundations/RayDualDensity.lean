/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
public import PParabolic.FunctionSpaces.TimeDependent.RayIntervalTransport
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Module.DoubleDual

/-! Dual densities on a ray, built from coherent finite-interval representatives. -/

@[expose] public section
set_option autoImplicit false
noncomputable section


set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
open MeasureTheory Set Filter


namespace PParabolic.FunctionSpaces.Internal.BochnerFoundations

/-- The upper endpoint `b + k + 1` of the bounded intervals exhausting the ray. -/
def rayExhaustionTop (b : ℝ) (k : ℕ) : ℝ := b + (k : ℝ) + 1

/-- The measure on the bounded interval in the ray exhaustion. -/
abbrev rayExhaustionMeasure (b : ℝ) (k : ℕ) : Measure ℝ :=
  PParabolic.FunctionSpaces.Evolution.intervalVolume b (rayExhaustionTop b k)

private theorem integral_ray_restrict {b T : ℝ} (f : ℝ → ℝ) :
    ∫ t in Ioo b T, f t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b =
      ∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.intervalVolume b T := by
  have hμ : (PParabolic.FunctionSpaces.Evolution.rayVolume b).restrict (Ioo b T) = PParabolic.FunctionSpaces.Evolution.intervalVolume b T := by
    dsimp [PParabolic.FunctionSpaces.Evolution.rayVolume, PParabolic.FunctionSpaces.Evolution.intervalVolume]
    exact Measure.restrict_restrict_of_subset (fun _ ht => ht.1)
  rw [hμ]

private theorem pairing_reindex {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) {b T : ℝ} (_hbT : b < T)
    (px : PParabolic.FunctionSpaces.Internal.Evolution.RayIntervalTransport X p b T)
    (pd : PParabolic.FunctionSpaces.Internal.Evolution.RayIntervalTransport (StrongDual ℝ X) p.dual b T)
    (d : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.intervalVolume b T))
    (u : Lp X p.q (PParabolic.FunctionSpaces.Evolution.intervalVolume b T)) :
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.intervalVolume b T) d u =
      PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
        (pd.reindex d) (px.reindex u) := by
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let htime : MeasurePreserving
      (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      (PParabolic.FunctionSpaces.Evolution.intervalVolume b T) := by
    change MeasurePreserving (Subtype.val : Set.Ioo b T → ℝ)
      (volume.comap (Subtype.val : Set.Ioo b T → ℝ)) (volume.restrict (Ioo b T))
    exact measurePreserving_subtype_coe measurableSet_Ioo
  dsimp only [PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing]
  rw [ContinuousLinearMap.lpPairing_eq_integral,
    ContinuousLinearMap.lpPairing_eq_integral]
  calc
    (∫ t, ((NormedSpace.inclusionInDoubleDual ℝ X).flip (d t)) (u t)
        ∂PParabolic.FunctionSpaces.Evolution.intervalVolume b T) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
          d t.val (u t.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      exact (htime.integral_comp
        (MeasurableEmbedding.subtype_coe (α := ℝ) (s := Ioo b T) measurableSet_Ioo)
        (fun t => ((NormedSpace.inclusionInDoubleDual ℝ X).flip (d t)) (u t))).symm
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        (pd.reindex d) t (px.reindex u t)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      apply integral_congr_ae
      filter_upwards [pd.reindex_ae d, px.reindex_ae u] with t hd hu
      rw [hd, hu]

private theorem pairing_extension {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) {b T : ℝ}
    (px : PParabolic.FunctionSpaces.Internal.Evolution.RayIntervalTransport X p b T)
    (pd : PParabolic.FunctionSpaces.Internal.Evolution.RayIntervalTransport (StrongDual ℝ X) p.dual b T)
    (d : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.intervalVolume b T))
    (u : Lp X p.q (PParabolic.FunctionSpaces.Evolution.intervalVolume b T)) :
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.rayVolume b) (pd.extension d) (px.extension u) =
      PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.intervalVolume b T) d u := by
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  dsimp only [PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing]
  rw [ContinuousLinearMap.lpPairing_eq_integral,
    ContinuousLinearMap.lpPairing_eq_integral]
  have hmeasure : (PParabolic.FunctionSpaces.Evolution.rayVolume b).restrict (Ioo b T) = PParabolic.FunctionSpaces.Evolution.intervalVolume b T := by
    dsimp [PParabolic.FunctionSpaces.Evolution.rayVolume, PParabolic.FunctionSpaces.Evolution.intervalVolume]
    exact Measure.restrict_restrict_of_subset (fun _ ht => ht.1)
  calc
    (∫ t, (pd.extension d) t (px.extension u t) ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) =
        ∫ t, (Ioo b T).indicator (fun t => d t (u t)) t
          ∂PParabolic.FunctionSpaces.Evolution.rayVolume b := by
      apply integral_congr_ae
      filter_upwards [pd.extension_ae d, px.extension_ae u] with t hd hu
      rw [hd, hu]
      by_cases ht : t ∈ Ioo b T <;> simp [ht]
    _ = ∫ t in Ioo b T, d t (u t) ∂PParabolic.FunctionSpaces.Evolution.rayVolume b := by
      rw [integral_indicator measurableSet_Ioo]
    _ = ∫ t, d t (u t) ∂PParabolic.FunctionSpaces.Evolution.intervalVolume b T := by
      exact integral_ray_restrict (fun t => d t (u t))

private theorem pairing_restriction_extension {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) {b T : ℝ}
    (px : PParabolic.FunctionSpaces.Internal.Evolution.RayIntervalTransport X p b T)
    (pd : PParabolic.FunctionSpaces.Internal.Evolution.RayIntervalTransport (StrongDual ℝ X) p.dual b T)
    (d : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
    (u : Lp X p.q (PParabolic.FunctionSpaces.Evolution.intervalVolume b T)) :
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.intervalVolume b T) (pd.restriction d) u =
      PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.rayVolume b) d (px.extension u) := by
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  dsimp only [PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing]
  rw [ContinuousLinearMap.lpPairing_eq_integral,
    ContinuousLinearMap.lpPairing_eq_integral]
  calc
    (∫ t, (pd.restriction d) t (u t) ∂PParabolic.FunctionSpaces.Evolution.intervalVolume b T) =
        ∫ t, d t (u t) ∂PParabolic.FunctionSpaces.Evolution.intervalVolume b T := by
      apply integral_congr_ae
      filter_upwards [pd.restriction_ae d] with t hd
      rw [hd]
    _ = ∫ t, (Ioo b T).indicator (fun t => d t (u t)) t
          ∂PParabolic.FunctionSpaces.Evolution.rayVolume b := by
      rw [integral_indicator measurableSet_Ioo]
      exact (integral_ray_restrict (fun t => d t (u t))).symm
    _ = ∫ t, d t (px.extension u t) ∂PParabolic.FunctionSpaces.Evolution.rayVolume b := by
      apply integral_congr_ae
      filter_upwards [px.extension_ae u] with t hu
      by_cases ht : t ∈ Ioo b T <;> simp [hu, ht]

private theorem interval_subset {b : ℝ} {k m : ℕ} (hkm : k ≤ m) :
    Ioo b (rayExhaustionTop b k) ⊆ Ioo b (rayExhaustionTop b m) := by
  intro t ht
  constructor
  · exact ht.1
  · have htop : rayExhaustionTop b k ≤ rayExhaustionTop b m := by
      dsimp [rayExhaustionTop]
      have hk : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hkm
      linarith
    exact ht.2.trans_le htop

/-- The single coherent family of literal local dual densities. Each local
representative is chosen from the same original functional and the supplied
zero-extension family; finite pairing uniqueness gives overlap coherence. -/
theorem exists_compatible_ray_interval_dual_densities :
    ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (p : PParabolic.Exponent) (b : ℝ)
      (_hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
      (L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)))
      (Z : (k : ℕ) → Lp X p.q (rayExhaustionMeasure b k) →ₗᵢ[ℝ]
        Lp X p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)),
      (∀ k u, (Z k u : ℝ → X) =ᵐ[PParabolic.FunctionSpaces.Evolution.rayVolume b]
        (Ioo b (rayExhaustionTop b k)).indicator u) →
      ∃ d : (k : ℕ) → Lp (StrongDual ℝ X) p.dual.q (rayExhaustionMeasure b k),
        (∀ k, PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (rayExhaustionMeasure b k) (d k) =
          L.comp (Z k).toContinuousLinearMap) ∧
        (∀ k, ‖d k‖ ≤ ‖L‖) ∧
        (∀ k m, k ≤ m → (d m : ℝ → StrongDual ℝ X) =ᵐ[rayExhaustionMeasure b k] d k) := by
  intro X _ _ _ p b hX L Z hZ
  classical
  have hbt (k : ℕ) : b < rayExhaustionTop b k := by
    dsimp [rayExhaustionTop]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hportX (k : ℕ) : Nonempty (PParabolic.FunctionSpaces.Internal.Evolution.RayIntervalTransport X p b (rayExhaustionTop b k)) :=
    PParabolic.FunctionSpaces.Internal.Evolution.nonempty_rayIntervalTransport X p b (rayExhaustionTop b k) (hbt k)
  have hportDual (k : ℕ) :
      Nonempty (PParabolic.FunctionSpaces.Internal.Evolution.RayIntervalTransport (StrongDual ℝ X) p.dual b (rayExhaustionTop b k)) :=
    PParabolic.FunctionSpaces.Internal.Evolution.nonempty_rayIntervalTransport (StrongDual ℝ X) p.dual b
      (rayExhaustionTop b k) (hbt k)
  let px : (k : ℕ) → PParabolic.FunctionSpaces.Internal.Evolution.RayIntervalTransport X p b (rayExhaustionTop b k) :=
    fun k => Classical.choice (hportX k)
  let pd : (k : ℕ) → PParabolic.FunctionSpaces.Internal.Evolution.RayIntervalTransport (StrongDual ℝ X) p.dual b (rayExhaustionTop b k) :=
    fun k => Classical.choice (hportDual k)
  let F (k : ℕ) : StrongDual ℝ
      (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b (rayExhaustionTop b k))) :=
    (L.comp (Z k).toContinuousLinearMap).comp
      (px k).reindex.symm.toLinearIsometry.toContinuousLinearMap
  have hFbound (k : ℕ) : ‖F k‖ ≤ ‖L‖ := by
    have hFk : ‖(L.comp (Z k).toContinuousLinearMap).comp
        ((px k).reindex.symm.toLinearIsometry.toContinuousLinearMap)‖ ≤ ‖L‖ := by
      apply ((L.comp (Z k).toContinuousLinearMap).comp
        ((px k).reindex.symm.toLinearIsometry.toContinuousLinearMap)).opNorm_le_bound
        (norm_nonneg L)
      intro u
      change ‖L (Z k ((px k).reindex.symm u))‖ ≤ ‖L‖ * ‖u‖
      calc
        ‖L (Z k ((px k).reindex.symm u))‖ ≤
            ‖L‖ * ‖Z k ((px k).reindex.symm u)‖ := L.le_opNorm _
        _ = ‖L‖ * ‖u‖ := by rw [(Z k).norm_map, (px k).reindex.symm.norm_map]
    simpa [F] using hFk
  have hrepr (k : ℕ) : ∃ dE : Lp (StrongDual ℝ X) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b (rayExhaustionTop b k)),
      (PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.timeMeasure b (rayExhaustionTop b k))
        dE = F k) ∧ ‖dE‖ ≤ ‖L‖ := by
    obtain ⟨dE, hdE, hnorm⟩ :=
      PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_time_dual_density_norm_le p hX (F k)
    refine ⟨dE, ?_, hnorm.trans (hFbound k)⟩
    simpa [PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing] using hdE
  let d : (k : ℕ) → Lp (StrongDual ℝ X) p.dual.q (rayExhaustionMeasure b k) :=
    fun k => (pd k).reindex.symm (Classical.choose (hrepr k))
  have hrepr' (k : ℕ) :
      PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.timeMeasure b (rayExhaustionTop b k))
        (Classical.choose (hrepr k)) = F k := (Classical.choose_spec (hrepr k)).1
  have hnorm (k : ℕ) : ‖d k‖ ≤ ‖L‖ := by
    rw [(pd k).reindex.symm.norm_map]
    exact (Classical.choose_spec (hrepr k)).2
  have hrepresentation (k : ℕ) :
      PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (rayExhaustionMeasure b k) (d k) =
        L.comp (Z k).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro u
    have hp := pairing_reindex p (show b < rayExhaustionTop b k by
      dsimp [rayExhaustionTop]; have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)
      (px k) (pd k) (d k) u
    rw [hp]
    change PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b (rayExhaustionTop b k))
      ((pd k).reindex ((pd k).reindex.symm (Classical.choose (hrepr k))))
      ((px k).reindex u) = _
    rw [(pd k).reindex.apply_symm_apply, hrepr']
    simp [F, ContinuousLinearMap.comp_apply]
  have hcoherent (k m : ℕ) (hkm : k ≤ m) :
      (d m : ℝ → StrongDual ℝ X) =ᵐ[rayExhaustionMeasure b k] d k := by
    let dRay := (pd m).extension (d m)
    let e := (pd k).restriction dRay
    let uRay (u : Lp X p.q (rayExhaustionMeasure b k)) := (px k).extension u
    let uM (u : Lp X p.q (rayExhaustionMeasure b k)) := (px m).restriction (uRay u)
    have hZk_extension (u : Lp X p.q (rayExhaustionMeasure b k)) :
        Z k u = uRay u := by
      apply Lp.ext
      filter_upwards [hZ k u, (px k).extension_ae u] with t hZt hEt
      rw [hZt, hEt]
    have hZm_uM (u : Lp X p.q (rayExhaustionMeasure b k)) :
        Z m (uM u) = uRay u := by
      apply Lp.ext
      have hRt : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b,
          t ∈ Ioo b (rayExhaustionTop b m) → uM u t = uRay u t := by
        rw [← ae_restrict_iff' measurableSet_Ioo]
        have hmeasure : (PParabolic.FunctionSpaces.Evolution.rayVolume b).restrict (Ioo b (rayExhaustionTop b m)) =
            rayExhaustionMeasure b m := by
          dsimp [PParabolic.FunctionSpaces.Evolution.rayVolume, rayExhaustionMeasure, PParabolic.FunctionSpaces.Evolution.intervalVolume]
          exact Measure.restrict_restrict_of_subset (fun _ ht => ht.1)
        rw [hmeasure]
        exact (px m).restriction_ae (uRay u)
      filter_upwards [hZ m (uM u), hRt, (px k).extension_ae u] with t hZt hRt hKt
      rw [hZt]
      by_cases ht : t ∈ Ioo b (rayExhaustionTop b m)
      ·
        rw [Set.indicator_of_mem ht]
        exact hRt ht
      · have hsub : t ∉ Ioo b (rayExhaustionTop b k) := fun hs => ht (interval_subset hkm hs)
        rw [Set.indicator_of_notMem ht]
        have hzero : (px k).extension u t = 0 := by
          rw [hKt, Set.indicator_of_notMem hsub]
        exact hzero.symm
    have hExtm (u : Lp X p.q (rayExhaustionMeasure b k)) :
        (px m).extension (uM u) = uRay u := by
      have hE : (px m).extension (uM u) = Z m (uM u) := by
        apply Lp.ext
        filter_upwards [(px m).extension_ae (uM u), hZ m (uM u)] with t hE hZ'
        rw [hE, hZ']
      exact hE.trans (hZm_uM u)
    have hrepresentation_k (u : Lp X p.q (rayExhaustionMeasure b k)) :
        PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (rayExhaustionMeasure b k) (d k) u = L (Z k u) := by
      have heq := congrArg (fun G : StrongDual ℝ
          (Lp X p.q (rayExhaustionMeasure b k)) => G u) (hrepresentation k)
      exact heq
    have hrepresentation_m (u : Lp X p.q (rayExhaustionMeasure b k)) :
        PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (rayExhaustionMeasure b m) (d m) (uM u) = L (Z k u) := by
      have heq := congrArg (fun G : StrongDual ℝ
          (Lp X p.q (rayExhaustionMeasure b m)) => G (uM u)) (hrepresentation m)
      change PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (rayExhaustionMeasure b m) (d m) (uM u) =
        L (Z m (uM u)) at heq
      rw [hZm_uM] at heq
      rw [← hZk_extension u] at heq
      exact heq
    have hpair (u : Lp X p.q (rayExhaustionMeasure b k)) :
        PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (rayExhaustionMeasure b k) e u =
          PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (rayExhaustionMeasure b k) (d k) u := by
      calc
        PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (rayExhaustionMeasure b k) e u =
            PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.rayVolume b) dRay (uRay u) := by
          rw [pairing_restriction_extension p (px k) (pd k) dRay u]
        _ = PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.rayVolume b) dRay ((px m).extension (uM u)) := by
          exact congrArg (fun v => PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.rayVolume b) dRay v) (hExtm u).symm
        _ = PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (rayExhaustionMeasure b m) (d m) (uM u) :=
          pairing_extension p (px m) (pd m) (d m) (uM u)
        _ = L (Z k u) := hrepresentation_m u
        _ = PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (rayExhaustionMeasure b k) (d k) u :=
          (hrepresentation_k u).symm
    have hpairings : PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (rayExhaustionMeasure b k) e =
        PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (rayExhaustionMeasure b k) (d k) := by
      apply ContinuousLinearMap.ext
      intro u
      exact hpair u
    have heq : e = d k := PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing_injective_of_isFiniteMeasure (p := p) hpairings
    have hle : rayExhaustionMeasure b k ≤ PParabolic.FunctionSpaces.Evolution.rayVolume b := by
      dsimp [rayExhaustionMeasure, PParabolic.FunctionSpaces.Evolution.intervalVolume, PParabolic.FunctionSpaces.Evolution.rayVolume]
      exact Measure.restrict_mono (s := Ioo b (rayExhaustionTop b k)) (s' := Ioi b)
        (fun _ ht => ht.1) le_rfl
    have he_dm : (e : ℝ → StrongDual ℝ X) =ᵐ[rayExhaustionMeasure b k] d m := by
      have hdm := ae_mono hle ((pd m).extension_ae (d m))
      filter_upwards [(pd k).restriction_ae dRay, hdm,
        ae_restrict_mem measurableSet_Ioo] with t he hr ht
      have htm : t ∈ Ioo b (rayExhaustionTop b m) := interval_subset hkm ht
      calc
        e t = dRay t := he
        _ = (Ioo b (rayExhaustionTop b m)).indicator (d m) t := hr
        _ = d m t := Set.indicator_of_mem htm _
    exact he_dm.symm.trans (Lp.ext_iff.mp heq)
  exact ⟨d, hrepresentation, hnorm, hcoherent⟩

private def rayBand (b : ℝ) : ℕ → Set ℝ
  | 0 => Ioo b (rayExhaustionTop b 0)
  | k + 1 => Ico (rayExhaustionTop b k) (rayExhaustionTop b (k + 1))

private noncomputable def rayLocalRepresentative {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (p : PParabolic.Exponent) (b : ℝ)
    (d : (k : ℕ) → Lp (StrongDual ℝ X) p.dual.q (rayExhaustionMeasure b k))
    (k : ℕ) : ℝ → StrongDual ℝ X :=
  (Lp.aestronglyMeasurable (d k)).mk (μ := rayExhaustionMeasure b k)

private def rayBandPrefix {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (b : ℝ)
    (d : (k : ℕ) → Lp (StrongDual ℝ X) p.dual.q (rayExhaustionMeasure b k)) :
    ℕ → ℝ → StrongDual ℝ X := fun N t =>
  ∑ k ∈ Finset.range N,
    (rayBand b k).indicator (rayLocalRepresentative p b d k) t

private def rayIntervalApprox {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (b : ℝ)
    (d : (k : ℕ) → Lp (StrongDual ℝ X) p.dual.q (rayExhaustionMeasure b k)) :
    ℕ → ℝ → StrongDual ℝ X := fun n =>
  (Ioo b (rayExhaustionTop b n)).indicator (rayLocalRepresentative p b d n)

private noncomputable def rayGlue {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (b : ℝ)
    (d : (k : ℕ) → Lp (StrongDual ℝ X) p.dual.q (rayExhaustionMeasure b k)) :
    ℝ → StrongDual ℝ X := by
  classical
  exact fun t =>
    if h : ∃ k, t ∈ rayBand b k then
      rayLocalRepresentative p b d (Classical.choose h) t
    else 0

private theorem rayTop_succ (b : ℝ) (k : ℕ) :
    rayExhaustionTop b (k + 1) = rayExhaustionTop b k + 1 := by
  simp [rayExhaustionTop, Nat.cast_succ]
  ring

private theorem rayTop_mono (b : ℝ) {i j : ℕ} (hij : i ≤ j) :
    rayExhaustionTop b i ≤ rayExhaustionTop b j := by
  have hcast : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  dsimp [rayExhaustionTop]
  linarith

private theorem rayBand_measurable (b : ℝ) (k : ℕ) :
    MeasurableSet (rayBand b k) := by
  cases k with
  | zero => exact measurableSet_Ioo
  | succ k => exact measurableSet_Ico

private theorem rayBand_subset_local (b : ℝ) (k : ℕ) :
    rayBand b k ⊆ Ioo b (rayExhaustionTop b k) := by
  cases k with
  | zero => exact Subset.rfl
  | succ k =>
      intro t ht
      have hb : b < rayExhaustionTop b k := by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
        dsimp [rayExhaustionTop]
        linarith
      constructor
      · exact lt_of_lt_of_le hb ht.1
      · exact ht.2

private theorem rayBand_disjoint {b : ℝ} {i j : ℕ} (hij : i ≠ j) :
    Disjoint (rayBand b i) (rayBand b j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [Set.disjoint_left]
    intro t hi hj
    cases i with
    | zero =>
        cases j with
        | zero => omega
        | succ j =>
            have hleft := rayTop_mono b (Nat.zero_le j)
            exact not_lt_of_ge (le_trans hleft hj.1) hi.2
    | succ i =>
        cases j with
        | zero => omega
        | succ j =>
            have htop := rayTop_mono b (Nat.succ_le_iff.mpr (Nat.lt_of_succ_lt_succ h))
            exact not_lt_of_ge (le_trans htop hj.1) hi.2
  · rw [Set.disjoint_left]
    intro t hi hj
    cases j with
    | zero =>
        cases i with
        | zero => omega
        | succ i =>
            have hleft := rayTop_mono b (Nat.zero_le i)
            exact not_lt_of_ge (le_trans hleft hi.1) hj.2
    | succ j =>
        cases i with
        | zero => omega
        | succ i =>
            have htop := rayTop_mono b (Nat.succ_le_iff.mpr (Nat.lt_of_succ_lt_succ h))
            exact not_lt_of_ge (le_trans htop hi.1) hj.2

private theorem rayBands_union (b : ℝ) (N : ℕ) :
    (⋃ k ∈ Finset.range (N + 1), rayBand b k) = Ioo b (rayExhaustionTop b N) := by
  induction N with
  | zero => simp [rayBand]
  | succ N ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm, ih]
      change Ioo b (rayExhaustionTop b N) ∪
        Ico (rayExhaustionTop b N) (rayExhaustionTop b (N + 1)) =
          Ioo b (rayExhaustionTop b (N + 1))
      exact Ioo_union_Ico_eq_Ioo (by
        have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
        dsimp [rayExhaustionTop]
        linarith) (by rw [rayTop_succ]; linarith)

private theorem rayBand_cover {b t : ℝ} (ht : t ∈ Ioi b) :
    ∃ k, t ∈ rayBand b k := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t - b)
  have htN : t < rayExhaustionTop b N := by
    dsimp [rayExhaustionTop]
    linarith
  have htseg : t ∈ Ioo b (rayExhaustionTop b N) := ⟨ht, htN⟩
  rw [← rayBands_union b N] at htseg
  rcases Set.mem_iUnion.mp htseg with ⟨k, hk⟩
  rcases Set.mem_iUnion.mp hk with ⟨_, hband⟩
  exact ⟨k, hband⟩

private theorem rayInterval_subset {b : ℝ} {k n : ℕ} (hkn : k ≤ n) :
    Ioo b (rayExhaustionTop b k) ⊆ Ioo b (rayExhaustionTop b n) := by
  intro t ht
  exact ⟨ht.1, lt_of_lt_of_le ht.2 (rayTop_mono b hkn)⟩

private theorem rayLocalRepresentative_ae {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (p : PParabolic.Exponent) (b : ℝ)
    (d : (k : ℕ) → Lp (StrongDual ℝ X) p.dual.q (rayExhaustionMeasure b k))
    (k : ℕ) : rayLocalRepresentative p b d k =ᵐ[rayExhaustionMeasure b k] d k := by
  exact (Lp.aestronglyMeasurable (d k)).ae_eq_mk.symm

private theorem rayLocalRepresentative_coherent {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (p : PParabolic.Exponent) (b : ℝ)
    (d : (k : ℕ) → Lp (StrongDual ℝ X) p.dual.q (rayExhaustionMeasure b k))
    (hcoh : ∀ k m, k ≤ m → (d m : ℝ → StrongDual ℝ X) =ᵐ[rayExhaustionMeasure b k] d k)
    {k n : ℕ} (hkn : k ≤ n) :
    rayLocalRepresentative p b d n =ᵐ[rayExhaustionMeasure b k]
      rayLocalRepresentative p b d k := by
  have hknTop : rayExhaustionTop b k ≤ rayExhaustionTop b n := rayTop_mono b hkn
  have hμ : rayExhaustionMeasure b k ≤ rayExhaustionMeasure b n := by
    change volume.restrict (Ioo b (rayExhaustionTop b k)) ≤
      volume.restrict (Ioo b (rayExhaustionTop b n))
    refine Measure.restrict_mono ?_ le_rfl
    intro t ht
    exact ⟨ht.1, lt_of_lt_of_le ht.2 hknTop⟩
  calc
    rayLocalRepresentative p b d n =ᵐ[rayExhaustionMeasure b k] d n :=
      ae_mono hμ (rayLocalRepresentative_ae p b d n)
    _ =ᵐ[rayExhaustionMeasure b k] d k := hcoh k n hkn
    _ =ᵐ[rayExhaustionMeasure b k] rayLocalRepresentative p b d k :=
      (rayLocalRepresentative_ae p b d k).symm

private theorem ray_restrict_band_eq_local_restrict_band (b : ℝ) (k : ℕ) :
    (PParabolic.FunctionSpaces.Evolution.rayVolume b).restrict (rayBand b k) =
      (rayExhaustionMeasure b k).restrict (rayBand b k) := by
  have hray : rayBand b k ⊆ Ioi b := fun _ ht =>
    (rayBand_subset_local b k ht).1
  have hlocal : rayBand b k ⊆ Ioo b (rayExhaustionTop b k) :=
    rayBand_subset_local b k
  dsimp [PParabolic.FunctionSpaces.Evolution.rayVolume, rayExhaustionMeasure, PParabolic.FunctionSpaces.Evolution.intervalVolume]
  rw [Measure.restrict_restrict_of_subset hray,
    Measure.restrict_restrict_of_subset hlocal]

private theorem rayLocalRepresentative_coherent_on_band {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (p : PParabolic.Exponent) (b : ℝ)
    (d : (k : ℕ) → Lp (StrongDual ℝ X) p.dual.q (rayExhaustionMeasure b k))
    (hcoh : ∀ k m, k ≤ m → (d m : ℝ → StrongDual ℝ X) =ᵐ[rayExhaustionMeasure b k] d k)
    {k n : ℕ} (hkn : k ≤ n) :
    rayLocalRepresentative p b d n =ᵐ[(PParabolic.FunctionSpaces.Evolution.rayVolume b).restrict
      (rayBand b k)] rayLocalRepresentative p b d k := by
  rw [ray_restrict_band_eq_local_restrict_band]
  apply (ae_restrict_iff' (rayBand_measurable b k)).2
  filter_upwards [rayLocalRepresentative_coherent p b d hcoh hkn] with t ht _
  exact ht

private theorem rayGlue_eq_on_band {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (p : PParabolic.Exponent) (b : ℝ)
    (d : (k : ℕ) → Lp (StrongDual ℝ X) p.dual.q (rayExhaustionMeasure b k))
    {k : ℕ} {t : ℝ} (ht : t ∈ rayBand b k) :
    rayGlue p b d t = rayLocalRepresentative p b d k t := by
  classical
  let h : ∃ j, t ∈ rayBand b j := ⟨k, ht⟩
  let j := Classical.choose h
  have hj : t ∈ rayBand b j := Classical.choose_spec h
  have hEq : j = k := by
    by_contra hne
    exact Set.disjoint_left.mp (rayBand_disjoint hne) hj ht
  simp [rayGlue, h, j, hEq]

private theorem rayIntervalApprox_stronglyMeasurable {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (p : PParabolic.Exponent) (b : ℝ)
    (d : (k : ℕ) → Lp (StrongDual ℝ X) p.dual.q (rayExhaustionMeasure b k)) (n : ℕ) :
    StronglyMeasurable (rayIntervalApprox p b d n) := by
  exact ((Lp.aestronglyMeasurable (d n)).stronglyMeasurable_mk).indicator measurableSet_Ioo

private theorem ray_restrict_interval_eq_local (b : ℝ) (n : ℕ) :
    (PParabolic.FunctionSpaces.Evolution.rayVolume b).restrict (Ioo b (rayExhaustionTop b n)) =
      rayExhaustionMeasure b n := by
  dsimp [PParabolic.FunctionSpaces.Evolution.rayVolume, rayExhaustionMeasure, PParabolic.FunctionSpaces.Evolution.intervalVolume]
  exact Measure.restrict_restrict_of_subset (fun _ ht => ht.1)

private theorem rayIntervalApprox_norm_bound {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (p : PParabolic.Exponent) (b C : ℝ)
    (d : (k : ℕ) → Lp (StrongDual ℝ X) p.dual.q (rayExhaustionMeasure b k))
    (hbound : ∀ k, ‖d k‖ ≤ C) (n : ℕ) :
    eLpNorm (rayIntervalApprox p b d n) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) ≤
      ENNReal.ofReal C := by
  calc
    eLpNorm (rayIntervalApprox p b d n) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) =
        eLpNorm (rayLocalRepresentative p b d n) p.dual.q
          ((PParabolic.FunctionSpaces.Evolution.rayVolume b).restrict (Ioo b (rayExhaustionTop b n))) := by
      change eLpNorm ((Ioo b (rayExhaustionTop b n)).indicator
        (rayLocalRepresentative p b d n)) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) = _
      exact eLpNorm_indicator_eq_eLpNorm_restrict
        (α := ℝ) (ε := StrongDual ℝ X) (f := rayLocalRepresentative p b d n)
        (s := Ioo b (rayExhaustionTop b n)) (p := p.dual.q)
        (μ := PParabolic.FunctionSpaces.Evolution.rayVolume b) measurableSet_Ioo.nullMeasurableSet
    _ = eLpNorm (rayLocalRepresentative p b d n) p.dual.q
          (rayExhaustionMeasure b n) := by rw [ray_restrict_interval_eq_local]
    _ = eLpNorm (d n) p.dual.q (rayExhaustionMeasure b n) :=
      eLpNorm_congr_ae (rayLocalRepresentative_ae p b d n)
    _ = ‖d n‖ₑ := (Lp.enorm_def (d n)).symm
    _ ≤ ENNReal.ofReal C := by
      calc
        ‖d n‖ₑ = ENNReal.ofReal ‖d n‖ := by
          exact (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hbound n)

private theorem rayIntervalApprox_tendsto_ae {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (p : PParabolic.Exponent) (b : ℝ)
    (d : (k : ℕ) → Lp (StrongDual ℝ X) p.dual.q (rayExhaustionMeasure b k))
    (hcoh : ∀ k m, k ≤ m → (d m : ℝ → StrongDual ℝ X) =ᵐ[rayExhaustionMeasure b k] d k) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b,
      Tendsto (fun n => rayIntervalApprox p b d n t) atTop
        (𝓝 (rayGlue p b d t)) := by
  have hband (k : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b,
      t ∈ rayBand b k →
        Tendsto (fun n => rayIntervalApprox p b d n t) atTop
          (𝓝 (rayGlue p b d t)) := by
    have hrepall : ∀ᵐ t ∂(PParabolic.FunctionSpaces.Evolution.rayVolume b).restrict (rayBand b k),
        ∀ n, k ≤ n → rayLocalRepresentative p b d n t =
          rayLocalRepresentative p b d k t := by
      apply ae_all_iff.mpr
      intro n
      by_cases hkn : k ≤ n
      · exact (rayLocalRepresentative_coherent_on_band p b d hcoh hkn).mono
          (fun _ hEq _ => hEq)
      · filter_upwards with t
        intro hle
        exact (hkn hle).elim
    have hrepall' :=
      (ae_restrict_iff' (rayBand_measurable b k)).mp hrepall
    filter_upwards [hrepall'] with t hrep htband
    have hglue := rayGlue_eq_on_band p b d htband
    have heq : (fun n => rayIntervalApprox p b d n t) =ᶠ[atTop]
        fun _ => rayLocalRepresentative p b d k t := by
      filter_upwards [eventually_ge_atTop k] with n hkn
      have htlocal := rayBand_subset_local b k htband
      have htn := rayInterval_subset hkn htlocal
      simp [rayIntervalApprox, htn, hrep htband n hkn]
    rw [hglue]
    exact Tendsto.congr' heq.symm tendsto_const_nhds
  have hgood : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b,
      ∀ k, t ∈ rayBand b k →
        Tendsto (fun n => rayIntervalApprox p b d n t) atTop
          (𝓝 (rayGlue p b d t)) := by
    apply ae_all_iff.mpr
    exact hband
  filter_upwards [hgood, ae_restrict_mem measurableSet_Ioi] with t ht htIoi
  obtain ⟨k, htk⟩ := rayBand_cover htIoi
  exact ht k htk

private theorem rayGlue_ae_eq_local {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (p : PParabolic.Exponent) (b : ℝ)
    (d : (k : ℕ) → Lp (StrongDual ℝ X) p.dual.q (rayExhaustionMeasure b k))
    (hcoh : ∀ k m, k ≤ m → (d m : ℝ → StrongDual ℝ X) =ᵐ[rayExhaustionMeasure b k] d k)
    (k : ℕ) :
    rayGlue p b d =ᵐ[rayExhaustionMeasure b k] d k := by
  have hμ : rayExhaustionMeasure b k ≤ PParabolic.FunctionSpaces.Evolution.rayVolume b := by
    change volume.restrict (Ioo b (rayExhaustionTop b k)) ≤ volume.restrict (Ioi b)
    refine Measure.restrict_mono ?_ le_rfl
    intro t ht
    exact ht.1
  have hlim := ae_mono hμ (rayIntervalApprox_tendsto_ae p b d hcoh)
  have hrepall : ∀ᵐ t ∂rayExhaustionMeasure b k,
      ∀ n, k ≤ n → rayLocalRepresentative p b d n t =
        rayLocalRepresentative p b d k t := by
    apply ae_all_iff.mpr
    intro n
    by_cases hkn : k ≤ n
    · exact (rayLocalRepresentative_coherent p b d hcoh hkn).mono
        (fun _ hEq _ => hEq)
    · filter_upwards with t
      intro hle
      exact (hkn hle).elim
  filter_upwards [hlim, hrepall, rayLocalRepresentative_ae p b d k,
      ae_restrict_mem measurableSet_Ioo] with t hlimt hrep hrepK ht
  have heq : (fun n => rayIntervalApprox p b d n t) =ᶠ[atTop]
      fun _ => (d k : ℝ → StrongDual ℝ X) t := by
    filter_upwards [eventually_ge_atTop k] with n hkn
    have htn := rayInterval_subset hkn ht
    rw [rayIntervalApprox, Set.indicator_of_mem htn, hrep n hkn, hrepK]
  have hlimK : Tendsto (fun n => rayIntervalApprox p b d n t) atTop
      (𝓝 ((d k : ℝ → StrongDual ℝ X) t)) :=
    Tendsto.congr' heq.symm tendsto_const_nhds
  exact tendsto_nhds_unique hlimt hlimK

private theorem rayPrefix_eq_on_band {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (p : PParabolic.Exponent) (b : ℝ)
    (d : (k : ℕ) → Lp (StrongDual ℝ X) p.dual.q (rayExhaustionMeasure b k))
    {N k : ℕ} (hkN : k < N) {t : ℝ} (ht : t ∈ rayBand b k) :
    rayBandPrefix p b d N t = rayLocalRepresentative p b d k t := by
  classical
  unfold rayBandPrefix
  rw [Finset.sum_eq_single k]
  · simp [Set.indicator_of_mem ht]
  · intro j hj hne
    have hnot : t ∉ rayBand b j := by
      intro htj
      exact (Set.disjoint_left.mp (rayBand_disjoint hne.symm) ht htj)
    simp [Set.indicator_of_notMem hnot]
  · intro hk
    exact (hk (Finset.mem_range.mpr hkN)).elim

private theorem rayPrefix_stronglyMeasurable {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (p : PParabolic.Exponent) (b : ℝ)
    (d : (k : ℕ) → Lp (StrongDual ℝ X) p.dual.q (rayExhaustionMeasure b k))
    (N : ℕ) : StronglyMeasurable (rayBandPrefix p b d N) := by
  classical
  have hfun : rayBandPrefix p b d N =
      ∑ k ∈ Finset.range N,
        (rayBand b k).indicator (rayLocalRepresentative p b d k) := by
    funext t
    simp [rayBandPrefix]
  rw [hfun]
  apply Finset.stronglyMeasurable_sum
  intro k hk
  exact ((Lp.aestronglyMeasurable (d k)).stronglyMeasurable_mk).indicator
    (rayBand_measurable b k)

private theorem rayGlue_stronglyMeasurable {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (p : PParabolic.Exponent) (b : ℝ)
    (d : (k : ℕ) → Lp (StrongDual ℝ X) p.dual.q (rayExhaustionMeasure b k)) :
    StronglyMeasurable (rayGlue p b d) := by
  classical
  refine stronglyMeasurable_of_tendsto (u := atTop)
    (f := rayBandPrefix p b d) (g := rayGlue p b d) ?_ ?_
  · exact fun N => rayPrefix_stronglyMeasurable p b d N
  · rw [tendsto_pi_nhds]
    intro t
    by_cases h : ∃ k, t ∈ rayBand b k
    · let k := Classical.choose h
      have hk : t ∈ rayBand b k := Classical.choose_spec h
      have hEq : (fun N : ℕ => rayBandPrefix p b d N t) =ᶠ[atTop]
          fun _ => rayLocalRepresentative p b d k t := by
        filter_upwards [eventually_gt_atTop k] with N hN
        exact rayPrefix_eq_on_band p b d hN hk
      have hglue : rayGlue p b d t = rayLocalRepresentative p b d k t := by
        simp [rayGlue, h, k]
      rw [hglue]
      exact Tendsto.congr' hEq.symm tendsto_const_nhds
    · have hzero : ∀ N, rayBandPrefix p b d N t = 0 := by
        intro N
        unfold rayBandPrefix
        apply Finset.sum_eq_zero
        intro k hk
        simp [Set.indicator_of_notMem (fun ht => h ⟨k, ht⟩)]
      have hEq : (fun N : ℕ => rayBandPrefix p b d N t) =ᶠ[atTop]
          fun _ => rayGlue p b d t := by
        filter_upwards with N
        rw [hzero N]
        simp [rayGlue, h]
      exact Tendsto.congr' hEq.symm tendsto_const_nhds

/--
Glue the coherent, uniformly bounded finite-interval densities into one strongly measurable
whole-ray representative, retaining each local class and the same norm bound.
-/
theorem exists_memLp_glued_ray_density :
    ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (p : PParabolic.Exponent) (b C : ℝ) (_hC : 0 ≤ C)
      (d : (k : ℕ) → Lp (StrongDual ℝ X) p.dual.q (rayExhaustionMeasure b k)),
      (∀ k, ‖d k‖ ≤ C) →
      (∀ k m, k ≤ m →
        (d m : ℝ → StrongDual ℝ X) =ᵐ[rayExhaustionMeasure b k] d k) →
      ∃ g : ℝ → StrongDual ℝ X,
        StronglyMeasurable g ∧
        (∀ k, g =ᵐ[rayExhaustionMeasure b k] d k) ∧
        MemLp g p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) ∧
        eLpNorm g p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) ≤ ENNReal.ofReal C := by
  intro X _ _ _ p b C _hC d hbound hcoh
  let g := rayGlue p b d
  have hgmeas : StronglyMeasurable g := rayGlue_stronglyMeasurable p b d
  have hnorm : eLpNorm g p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) ≤ ENNReal.ofReal C := by
    change eLpNorm (rayGlue p b d) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) ≤ _
    exact Lp.eLpNorm_le_of_ae_tendsto
      (Eventually.of_forall fun n => rayIntervalApprox_norm_bound p b C d hbound n)
      (fun n => (rayIntervalApprox_stronglyMeasurable p b d n).aestronglyMeasurable)
      hgmeas.aestronglyMeasurable (rayIntervalApprox_tendsto_ae p b d hcoh)
  have hmem : MemLp g p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) := by
    exact (memLp_iff_eLpNorm_of_ne_zero p.dual.q_ne_zero).2
      (hnorm.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨g, hgmeas, ?_, hmem, hnorm⟩
  intro k
  exact rayGlue_ae_eq_local p b d hcoh k

private theorem ray_local_top_mono (b : ℝ) {k m : ℕ} (hkm : k ≤ m) :
    rayExhaustionTop b k ≤ rayExhaustionTop b m := by
  have hcast : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hkm
  dsimp [rayExhaustionTop]
  linarith

private theorem ray_truncated_sets_union (b : ℝ) (A : Set ℝ) :
    (⋃ k : ℕ, A ∩ Ioo b (rayExhaustionTop b k)) = A ∩ Ioi b := by
  ext t
  simp only [mem_iUnion, mem_inter_iff]
  constructor
  · rintro ⟨k, htA, htk⟩
    exact ⟨htA, htk.1⟩
  · rintro ⟨htA, htb⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (t - b)
    refine ⟨k, htA, htb, ?_⟩
    dsimp [rayExhaustionTop]
    linarith

private theorem ray_indicator_truncations_tendsto
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (b : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A)
    (hμA : PParabolic.FunctionSpaces.Evolution.rayVolume b A < ∞) (x : X) :
    Tendsto
      (fun k : ℕ => indicatorConstLp p.q
        (hA.inter (show MeasurableSet (Ioo b (rayExhaustionTop b k)) from measurableSet_Ioo))
        (ne_of_lt (show PParabolic.FunctionSpaces.Evolution.rayVolume b
            (A ∩ Ioo b (rayExhaustionTop b k)) < ∞ from
          (measure_mono (show A ∩ Ioo b (rayExhaustionTop b k) ⊆ A from Set.inter_subset_left)).trans_lt hμA)) x)
      atTop
      (𝓝 (indicatorConstLp p.q hA hμA.ne x)) := by
  let μ := PParabolic.FunctionSpaces.Evolution.rayVolume b
  let Aₖ : ℕ → Set ℝ := fun k => A ∩ Ioo b (rayExhaustionTop b k)
  have hAₖ_meas (k : ℕ) : MeasurableSet (Aₖ k) := hA.inter measurableSet_Ioo
  have hAₖ_sub (k : ℕ) : Aₖ k ⊆ A := Set.inter_subset_left
  have hAₖ_fin (k : ℕ) : μ (Aₖ k) < ∞ := by
    exact (measure_mono (hAₖ_sub k)).trans_lt hμA
  have hB_meas (k : ℕ) : NullMeasurableSet (A \ Aₖ k) μ :=
    (hA.diff (hAₖ_meas k)).nullMeasurableSet
  have hB_anti : Antitone (fun k : ℕ => A \ Aₖ k) := by
    intro k m hkm t ht
    refine ⟨ht.1, ?_⟩
    intro htAm
    exact ht.2 ⟨htAm.1, htAm.2.1,
      lt_of_lt_of_le htAm.2.2 (ray_local_top_mono b hkm)⟩
  have hB_fin : ∃ k : ℕ, μ (A \ Aₖ k) ≠ ∞ := by
    refine ⟨0, ne_of_lt ?_⟩
    exact (measure_mono (by intro t ht; exact ht.1)).trans_lt hμA
  have hB_lim := tendsto_measure_iInter_atTop hB_meas hB_anti hB_fin
  have hnull : μ (A \ Ioi b) = 0 := by
    change (volume.restrict (Ioi b)) (A \ Ioi b) = 0
    rw [Measure.restrict_apply (hA.diff measurableSet_Ioi)]
    simp
  have hInter : (⋂ k : ℕ, A \ Aₖ k) = A \ Ioi b := by
    ext t
    simp only [mem_iInter, Set.mem_sdiff]
    constructor
    · intro ht
      refine ⟨(ht 0).1, ?_⟩
      intro htb
      have htu : t ∈ ⋃ k : ℕ, Aₖ k := by
        rw [ray_truncated_sets_union]
        exact ⟨(ht 0).1, htb⟩
      obtain ⟨k, htk⟩ := mem_iUnion.mp htu
      exact (ht k).2 htk
    · rintro ⟨htA, htb⟩ k
      refine ⟨htA, ?_⟩
      intro htk
      exact htb htk.2.1
  have hB_tendsto : Tendsto (fun k : ℕ => μ (A \ Aₖ k)) atTop (𝓝 0) := by
    simpa [Function.comp_def, hInter, hnull] using hB_lim
  have hdiff (k : ℕ) : μ (symmDiff (Aₖ k) A) = μ (A \ Aₖ k) := by
    rw [symmDiff_def]
    have hzero : Aₖ k \ A = ∅ := sdiff_eq_empty.mpr (hAₖ_sub k)
    simp [hzero]
  have hset_tendsto : Tendsto (fun k : ℕ => μ (symmDiff (Aₖ k) A)) atTop (𝓝 0) := by
    convert hB_tendsto using 1
    funext k
    exact hdiff k
  exact tendsto_indicatorConstLp_set p.q_lt_top.ne hset_tendsto

private theorem ray_pairing_extension_restriction
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : PParabolic.Exponent) (b : ℝ) (k : ℕ)
    (d : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
    (g : ℝ → StrongDual ℝ X)
    (hg : (d : ℝ → StrongDual ℝ X) =ᵐ[PParabolic.FunctionSpaces.Evolution.rayVolume b] g)
    (dk : Lp (StrongDual ℝ X) p.dual.q (rayExhaustionMeasure b k))
    (hgk : g =ᵐ[rayExhaustionMeasure b k] dk)
    (ports : PParabolic.FunctionSpaces.Internal.Evolution.RayIntervalTransport X p b (rayExhaustionTop b k))
    (f : Lp X p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)) :
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.rayVolume b) d
        (ports.extension (ports.restriction f)) =
      PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (rayExhaustionMeasure b k) dk (ports.restriction f) := by
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hμ : (PParabolic.FunctionSpaces.Evolution.rayVolume b).restrict (Ioo b (rayExhaustionTop b k)) =
      rayExhaustionMeasure b k := by
    change (volume.restrict (Ioi b)).restrict (Ioo b (rayExhaustionTop b k)) =
      volume.restrict (Ioo b (rayExhaustionTop b k))
    exact Measure.restrict_restrict_of_subset (fun _ ht => ht.1)
  rw [PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing, PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing,
    ContinuousLinearMap.lpPairing_eq_integral,
    ContinuousLinearMap.lpPairing_eq_integral]
  change (∫ t, d t ((ports.extension (ports.restriction f)) t)
      ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) =
    ∫ t, dk t ((ports.restriction f) t) ∂rayExhaustionMeasure b k
  calc
    (∫ t, d t ((ports.extension (ports.restriction f)) t)
        ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) =
      ∫ t, (Ioo b (rayExhaustionTop b k)).indicator
        (fun t => g t ((ports.restriction f) t)) t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b := by
          apply integral_congr_ae
          filter_upwards [hg, ports.extension_ae (ports.restriction f)] with t hdt ht
          rw [ht]
          by_cases htk : t ∈ Ioo b (rayExhaustionTop b k)
          · simp [htk, hdt]
          · simp [htk]
    _ = ∫ t in Ioo b (rayExhaustionTop b k), g t ((ports.restriction f) t)
          ∂PParabolic.FunctionSpaces.Evolution.rayVolume b := by
          rw [integral_indicator measurableSet_Ioo]
    _ = ∫ t, g t ((ports.restriction f) t) ∂rayExhaustionMeasure b k := by
          rw [← hμ]
    _ = ∫ t, dk t ((ports.restriction f) t) ∂rayExhaustionMeasure b k := by
          apply integral_congr_ae
          exact hgk.mono fun t ht => congrArg (fun ℓ : StrongDual ℝ X => ℓ ((ports.restriction f) t)) ht

private theorem ray_pairing_norm_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : PParabolic.Exponent) (μ : Measure ℝ)
    (d : Lp (StrongDual ℝ X) p.dual.q μ) :
    ‖PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p μ d‖ ≤ ‖d‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg d)
  intro u
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have h := PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_holder_dual_pairing
    μ p.q p.dual.q u d
  change ‖PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p μ d u‖ ≤ ‖d‖ * ‖u‖
  rw [PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing, ContinuousLinearMap.lpPairing_eq_integral]
  simpa [Real.norm_eq_abs, mul_comm] using h.2

private theorem ray_pairing_agrees_on_truncation
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : PParabolic.Exponent) (b : ℝ)
    (d : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
    (L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)))
    (ports : (k : ℕ) → PParabolic.FunctionSpaces.Internal.Evolution.RayIntervalTransport X p b (rayExhaustionTop b k))
    (dlocal : (k : ℕ) → Lp (StrongDual ℝ X) p.dual.q (rayExhaustionMeasure b k))
    (hrep : ∀ k, PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (rayExhaustionMeasure b k) (dlocal k) =
      L.comp (ports k).extension.toContinuousLinearMap)
    (g : ℝ → StrongDual ℝ X)
    (hg : (d : ℝ → StrongDual ℝ X) =ᵐ[PParabolic.FunctionSpaces.Evolution.rayVolume b] g)
    (hglocal : ∀ k, g =ᵐ[rayExhaustionMeasure b k] dlocal k)
    (f : Lp X p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)) (k : ℕ) :
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.rayVolume b) d
        ((ports k).extension ((ports k).restriction f)) =
      L ((ports k).extension ((ports k).restriction f)) := by
  have hpair := ray_pairing_extension_restriction
    p b k d g hg (dlocal k) (hglocal k) (ports k) f
  have hrep_eval := congrArg (fun F : StrongDual ℝ
      (Lp X p.q (rayExhaustionMeasure b k)) => F ((ports k).restriction f)) (hrep k)
  calc
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.rayVolume b) d
        ((ports k).extension ((ports k).restriction f)) =
      PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (rayExhaustionMeasure b k) (dlocal k) ((ports k).restriction f) := hpair
    _ = L ((ports k).extension ((ports k).restriction f)) := by
      change PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (rayExhaustionMeasure b k) (dlocal k) ((ports k).restriction f) =
        (L.comp (ports k).extension.toContinuousLinearMap) ((ports k).restriction f)
      exact hrep_eval

private theorem ray_pairing_indicator
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : PParabolic.Exponent) (b : ℝ)
    (d : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
    (L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)))
    (ports : (k : ℕ) → PParabolic.FunctionSpaces.Internal.Evolution.RayIntervalTransport X p b (rayExhaustionTop b k))
    (dlocal : (k : ℕ) → Lp (StrongDual ℝ X) p.dual.q (rayExhaustionMeasure b k))
    (hrep : ∀ k, PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (rayExhaustionMeasure b k) (dlocal k) =
      L.comp (ports k).extension.toContinuousLinearMap)
    (g : ℝ → StrongDual ℝ X)
    (hg : (d : ℝ → StrongDual ℝ X) =ᵐ[PParabolic.FunctionSpaces.Evolution.rayVolume b] g)
    (hglocal : ∀ k, g =ᵐ[rayExhaustionMeasure b k] dlocal k)
    {A : Set ℝ} (hA : MeasurableSet A)
    (hμA : PParabolic.FunctionSpaces.Evolution.rayVolume b A < ∞) (x : X) :
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.rayVolume b) d
        (indicatorConstLp p.q hA hμA.ne x) =
      L (indicatorConstLp p.q hA hμA.ne x) := by
  let μ := PParabolic.FunctionSpaces.Evolution.rayVolume b
  let fA : Lp X p.q μ := indicatorConstLp p.q hA hμA.ne x
  let Aₖ : ℕ → Set ℝ := fun k => A ∩ Ioo b (rayExhaustionTop b k)
  have hAₖ_meas (k : ℕ) : MeasurableSet (Aₖ k) := hA.inter measurableSet_Ioo
  have hAₖ_sub (k : ℕ) : Aₖ k ⊆ A := Set.inter_subset_left
  have hAₖ_fin (k : ℕ) : μ (Aₖ k) < ∞ := by
    exact (measure_mono (hAₖ_sub k)).trans_lt hμA
  let fₖ : ℕ → Lp X p.q μ := fun k =>
    indicatorConstLp p.q (hAₖ_meas k) (ne_of_lt (hAₖ_fin k)) x
  have htruncate (k : ℕ) :
      (ports k).extension ((ports k).restriction fA) = fₖ k := by
    have hμrestrict : μ.restrict (Ioo b (rayExhaustionTop b k)) =
        rayExhaustionMeasure b k := by
      change (volume.restrict (Ioi b)).restrict (Ioo b (rayExhaustionTop b k)) =
        volume.restrict (Ioo b (rayExhaustionTop b k))
      exact Measure.restrict_restrict_of_subset (fun _ ht => ht.1)
    have hreslocal : (ports k).restriction fA =ᵐ[
        μ.restrict (Ioo b (rayExhaustionTop b k))] fA := by
      rw [hμrestrict]
      exact (ports k).restriction_ae fA
    have hres := (ae_restrict_iff' measurableSet_Ioo).mp hreslocal
    apply Lp.ext
    filter_upwards [
      (ports k).extension_ae ((ports k).restriction fA),
      indicatorConstLp_coeFn (p := p.q) (hs := hAₖ_meas k)
        (hμs := ne_of_lt (hAₖ_fin k)) (c := x),
      indicatorConstLp_coeFn (p := p.q) (hs := hA)
        (hμs := hμA.ne) (c := x), hres] with t hext hk hAeval hres
    rw [hext, hk]
    by_cases ht : t ∈ Ioo b (rayExhaustionTop b k)
    · simp only [Set.indicator_of_mem ht]
      rw [hres ht, hAeval]
      by_cases htA : t ∈ A
      · simp [Aₖ, htA, ht]
      · simp [Aₖ, htA, ht]
    · simp [ht, Aₖ]
  have hR_tendsto : Tendsto (fun k : ℕ => fₖ k) atTop (𝓝 fA) := by
    simpa [fₖ, fA, Aₖ] using
      ray_indicator_truncations_tendsto (X := X) p b hA hμA x
  have hR' : Tendsto
      (fun k : ℕ => (ports k).extension ((ports k).restriction fA))
      atTop (𝓝 fA) := by
    convert hR_tendsto using 1
    funext k
    exact htruncate k
  have hpair_eq (k : ℕ) := ray_pairing_agrees_on_truncation
    p b d L ports dlocal hrep g hg hglocal fA k
  have hleft := (PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p μ d).continuous.tendsto fA |>.comp hR'
  have hright := L.continuous.tendsto fA |>.comp hR'
  have hfunctions :
      (fun k : ℕ => PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p μ d
        ((ports k).extension ((ports k).restriction fA))) =
      (fun k : ℕ => L ((ports k).extension ((ports k).restriction fA))) := by
    funext k
    exact hpair_eq k
  have hleft' : Tendsto
      (fun k : ℕ => L ((ports k).extension ((ports k).restriction fA))) atTop
      (𝓝 (PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p μ d fA)) := by
    apply hleft.congr'
    filter_upwards with k
    exact hpair_eq k
  exact tendsto_nhds_unique hleft' hright

/--
Glue the coherent finite-interval representatives into the exact canonical
dual density on the full ray, with equality of the dual norms.
-/
theorem exists_ray_dual_density_norm_le :
    ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (p : PParabolic.Exponent) (b : ℝ)
      (_hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
      (L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))),
      ∃ d : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b),
        PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.rayVolume b) d = L ∧ ‖d‖ = ‖L‖ := by
  intro X _ _ _ p b hX L
  classical
  let ports : (k : ℕ) → PParabolic.FunctionSpaces.Internal.Evolution.RayIntervalTransport X p b (rayExhaustionTop b k) := fun k =>
    Classical.choice (PParabolic.FunctionSpaces.Internal.Evolution.nonempty_rayIntervalTransport X p b
      (rayExhaustionTop b k) (by
        dsimp [rayExhaustionTop]
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith))
  have hZ : ∀ k u, (ports k).extension u =ᵐ[PParabolic.FunctionSpaces.Evolution.rayVolume b]
      (Ioo b (rayExhaustionTop b k)).indicator u := by
    intro k u
    exact (ports k).extension_ae u
  obtain ⟨dlocal, hrep, hlocalNorm, hlocalCoherent⟩ :=
    exists_compatible_ray_interval_dual_densities p b hX L
      (fun k => (ports k).extension) hZ
  obtain ⟨g, hgStrong, hgLocal, hgMem, hgBound⟩ :=
    exists_memLp_glued_ray_density p b ‖L‖ (norm_nonneg L)
      dlocal hlocalNorm hlocalCoherent
  let d : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) := hgMem.toLp g
  have hglobal : (d : ℝ → StrongDual ℝ X) =ᵐ[PParabolic.FunctionSpaces.Evolution.rayVolume b] g :=
    hgMem.coeFn_toLp
  have hpair : PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.rayVolume b) d = L := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.induction p.q_lt_top.ne
      (fun f => PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.rayVolume b) d f = L f)
    · intro x A hA hμA
      exact ray_pairing_indicator p b d L ports dlocal hrep g hglobal hgLocal hA hμA x
    · intro f₁ f₂ _hf₁ _hf₂ _hdisj hf₁ hf₂
      rw [map_add, map_add, hf₁, hf₂]
    · exact isClosed_eq (PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.rayVolume b) d).continuous
        L.continuous
  have hdnorm : ‖d‖ ≤ ‖L‖ := by
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hgBound
    calc
      ‖d‖ = (eLpNorm g p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)).toReal :=
        Lp.norm_toLp g hgMem
      _ ≤ (ENNReal.ofReal ‖L‖).toReal := htoReal
      _ = ‖L‖ := ENNReal.toReal_ofReal (norm_nonneg L)
  have hLnorm : ‖L‖ ≤ ‖d‖ := by
    rw [← hpair]
    exact ray_pairing_norm_le p (PParabolic.FunctionSpaces.Evolution.rayVolume b) d
  exact ⟨d, hpair, le_antisymm hdnorm hLnorm⟩

end PParabolic.FunctionSpaces.Internal.BochnerFoundations

end
