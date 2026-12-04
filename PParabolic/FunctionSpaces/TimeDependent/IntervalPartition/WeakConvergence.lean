/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.ProductPairing
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Limit.FluxAverageDuality
public import PParabolic.Analysis.LpDuality.InnerPairing

import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.StrongApproximation
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach
import Mathlib.Tactic

/-! Weak limits of interval averages through their pairing errors. -/

public section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.FunctionSpaces.Evolution

private theorem product_isometry_ext_of_sections {n : ℕ} {D : Set (Space n)} {b T : ℝ}
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (e₁ e₂ : Lp (HilbertVec n) q (FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≃ₗᵢ[ℝ]
      Lp (Lp (HilbertVec n) q (FunctionSpaces.spatialMeasure D)) q
        (FunctionSpaces.Evolution.timeMeasure b T))
    (he₁ : ∀ u, ∀ᵐ τ ∂FunctionSpaces.Evolution.timeMeasure b T,
      (e₁ u τ : Space n → HilbertVec n) =ᵐ[FunctionSpaces.spatialMeasure D]
        fun x => u (x, τ))
    (he₂ : ∀ u, ∀ᵐ τ ∂FunctionSpaces.Evolution.timeMeasure b T,
      (e₂ u τ : Space n → HilbertVec n) =ᵐ[FunctionSpaces.spatialMeasure D]
        fun x => u (x, τ)) : e₁ = e₂ := by
  apply DFunLike.ext
  intro u
  apply Lp.ext
  filter_upwards [he₁ u, he₂ u] with τ h₁ h₂
  apply Lp.ext
  filter_upwards [h₁, h₂] with x h₁x h₂x
  exact h₁x.trans h₂x.symm

private theorem bochner_average_eq_raw_profile {n : ℕ} (p : Exponent)
    (D : Set (Space n)) {b T : ℝ} (hbt : b < T) (N : ℕ)
    (c : Fin (N + 1) → FunctionSpaces.Evolution.ClosedTime b T)
    (hc : StrictMono (fun k => (c k).val))
    (hfirst : (c 0).val = b) (hlast : (c (Fin.last N)).val = T)
    (g : Lp (Lp (HilbertVec n) p.dual.dual.q (FunctionSpaces.spatialMeasure D))
      p.dual.dual.q (FunctionSpaces.Evolution.timeMeasure b T))
    (hprofile : MemLp
      (fun t : FunctionSpaces.Evolution.Time b T =>
        ∑ k : Fin N,
          {r : FunctionSpaces.Evolution.Time b T |
            (c k.castSucc).val < r.val ∧ r.val ≤ (c k.succ).val}.indicator
            (fun _ => ((c k.succ).val - (c k.castSucc).val)⁻¹ •
              ∫ s : FunctionSpaces.Evolution.Time b T in
                {r : FunctionSpaces.Evolution.Time b T |
                  (c k.castSucc).val < r.val ∧ r.val ≤ (c k.succ).val},
                g s ∂FunctionSpaces.Evolution.timeMeasure b T) t)
      p.dual.dual.q (FunctionSpaces.Evolution.timeMeasure b T)) :
    hprofile.toLp
      (fun t : FunctionSpaces.Evolution.Time b T =>
        ∑ k : Fin N,
          {r : FunctionSpaces.Evolution.Time b T |
            (c k.castSucc).val < r.val ∧ r.val ≤ (c k.succ).val}.indicator
            (fun _ => ((c k.succ).val - (c k.castSucc).val)⁻¹ •
              ∫ s : FunctionSpaces.Evolution.Time b T in
                {r : FunctionSpaces.Evolution.Time b T |
                  (c k.castSucc).val < r.val ∧ r.val ≤ (c k.succ).val},
                g s ∂FunctionSpaces.Evolution.timeMeasure b T) t) =
      PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProductBochnerFamily D hbt p.dual
        (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints
          hbt N c hc hfirst hlast) g := by
  classical
  let P := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints hbt N c hc hfirst hlast
  let q := p.dual.dual.q
  let : Fact (1 ≤ q) := ⟨p.dual.dual.q_one_lt.le⟩
  have hspec := Classical.choose_spec
    (FunctionSpaces.Internal.Evolution.IntervalPartition.existsUnique_interval_average_family
      (X := Lp (HilbertVec n) q (FunctionSpaces.spatialMeasure D)) hbt q
      p.dual.dual.q_lt_top.ne).exists
  have hfamily : PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageOperatorFamily
      (X := Lp (HilbertVec n) p.dual.dual.q (FunctionSpaces.spatialMeasure D)) hbt
      p.dual.dual.q p.dual.dual.q_lt_top.ne P =
      PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageOperatorFamily
        (X := Lp (HilbertVec n) q (FunctionSpaces.spatialMeasure D)) hbt q
        p.dual.dual.q_lt_top.ne P := by
    rfl
  have hcellAll : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b T,
      ∀ k : Fin N, t ∈ FunctionSpaces.Internal.Evolution.IntervalPartition.cell P k →
        PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageOperatorFamily
      (X := Lp (HilbertVec n) p.dual.dual.q (FunctionSpaces.spatialMeasure D)) hbt
      p.dual.dual.q p.dual.dual.q_lt_top.ne P g t =
          (FunctionSpaces.Internal.Evolution.IntervalPartition.length P k)⁻¹ •
            ∫ s in FunctionSpaces.Internal.Evolution.IntervalPartition.cell P k, g s
              ∂FunctionSpaces.Evolution.timeMeasure b T := by
    apply ae_all_iff.mpr
    intro k
    have h := (PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageOperatorFamily_spec
      (X := Lp (HilbertVec n) q (FunctionSpaces.spatialMeasure D)) hbt q
      p.dual.dual.q_lt_top.ne).2.1 P g k
    simpa only [hfamily] using h.2.1
  have hprofile_eq :
      (fun t : FunctionSpaces.Evolution.Time b T =>
        ∑ k : Fin N,
          {r : FunctionSpaces.Evolution.Time b T |
            (c k.castSucc).val < r.val ∧ r.val ≤ (c k.succ).val}.indicator
            (fun _ => ((c k.succ).val - (c k.castSucc).val)⁻¹ •
              ∫ s : FunctionSpaces.Evolution.Time b T in
                {r : FunctionSpaces.Evolution.Time b T |
                  (c k.castSucc).val < r.val ∧ r.val ≤ (c k.succ).val},
                g s ∂FunctionSpaces.Evolution.timeMeasure b T) t) =ᵐ[
        FunctionSpaces.Evolution.timeMeasure b T]
      (PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageOperatorFamily
      (X := Lp (HilbertVec n) p.dual.dual.q (FunctionSpaces.spatialMeasure D)) hbt
      p.dual.dual.q p.dual.dual.q_lt_top.ne P g :
        FunctionSpaces.Evolution.Time b T → Lp (HilbertVec n) q
          (FunctionSpaces.spatialMeasure D)) := by
    filter_upwards [P.cover, hcellAll] with t ht hcell
    obtain ⟨kP, hkP⟩ := ht
    let k : Fin N := by
      exact kP
    have hk : t ∈ {r : FunctionSpaces.Evolution.Time b T |
        (c k.castSucc).val < r.val ∧ r.val ≤ (c k.succ).val} := by
      simpa [P, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints,
        FunctionSpaces.Internal.Evolution.IntervalPartition.cell] using hkP
    have hkEq : k = (show Fin N from kP) := by
      rfl
    have hterm :
        (∫ s : FunctionSpaces.Evolution.Time b T in
          {r : FunctionSpaces.Evolution.Time b T |
            (c k.castSucc).val < r.val ∧ r.val ≤ (c k.succ).val},
          g s ∂FunctionSpaces.Evolution.timeMeasure b T) =
        ∫ s in FunctionSpaces.Internal.Evolution.IntervalPartition.cell P kP,
          g s ∂FunctionSpaces.Evolution.timeMeasure b T := by
      congr 1
    have hlen :
        (c k.succ).val - (c k.castSucc).val =
          FunctionSpaces.Internal.Evolution.IntervalPartition.length P kP := by
      simpa [P, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints,
        FunctionSpaces.Internal.Evolution.IntervalPartition.length] using
        congrArg (fun i : Fin N => (c i.succ).val - (c i.castSucc).val) hkEq
    have hval :
        (∑ i : Fin N,
          {r : FunctionSpaces.Evolution.Time b T |
            (c i.castSucc).val < r.val ∧ r.val ≤ (c i.succ).val}.indicator
            (fun _ => ((c i.succ).val - (c i.castSucc).val)⁻¹ •
              ∫ s : FunctionSpaces.Evolution.Time b T in
                {r : FunctionSpaces.Evolution.Time b T |
                  (c i.castSucc).val < r.val ∧ r.val ≤ (c i.succ).val},
                g s ∂FunctionSpaces.Evolution.timeMeasure b T) t) =
        (FunctionSpaces.Internal.Evolution.IntervalPartition.length P kP)⁻¹ •
          ∫ s in FunctionSpaces.Internal.Evolution.IntervalPartition.cell P kP,
            g s ∂FunctionSpaces.Evolution.timeMeasure b T := by
      rw [Finset.sum_eq_single k]
      · simp only [Set.indicator_of_mem hk]
        rw [hterm, hlen]
      · intro i _ hik
        have hi : t ∉
            {r : FunctionSpaces.Evolution.Time b T |
              (c i.castSucc).val < r.val ∧ r.val ≤ (c i.succ).val} := by
          intro hit
          have hti : t ∈ FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i := by
            simpa [P, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints,
              FunctionSpaces.Internal.Evolution.IntervalPartition.cell] using hit
          have htk : t ∈ FunctionSpaces.Internal.Evolution.IntervalPartition.cell P kP := hkP
          have hikP : i ≠ kP := by
            intro h
            apply hik
            simpa [k, P, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints] using h
          exact (Set.disjoint_left.mp (P.disjoint hikP) hti) htk
        rw [Set.indicator_of_notMem hi]
      · intro h
        exact (h (Finset.mem_univ k)).elim
    have hfamilyval := hcell kP hkP
    calc
      _ = (FunctionSpaces.Internal.Evolution.IntervalPartition.length P kP)⁻¹ •
          ∫ s in FunctionSpaces.Internal.Evolution.IntervalPartition.cell P kP,
            g s ∂FunctionSpaces.Evolution.timeMeasure b T := hval
      _ = _ := hfamilyval.symm
  apply Lp.ext
  filter_upwards [hprofile_eq, hprofile.coeFn_toLp] with t ht hc
  rw [hc]
  exact ht

private theorem endpoint_average_eq_raw_average {n : ℕ}
    {b T : ℝ} (N : ℕ) (c : Fin (N + 1) → FunctionSpaces.Evolution.ClosedTime b T)
    (f : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n) :
    (fun z : Space n × FunctionSpaces.Evolution.Time b T =>
      ∑ k : Fin N,
        {t : FunctionSpaces.Evolution.Time b T |
          (c k.castSucc).val < t.val ∧ t.val ≤ (c k.succ).val}.indicator
          (fun _ => ((c k.succ).val - (c k.castSucc).val)⁻¹ •
            ∫ s : FunctionSpaces.Evolution.Time b T in
              {t : FunctionSpaces.Evolution.Time b T |
                (c k.castSucc).val < t.val ∧ t.val ≤ (c k.succ).val},
              f (z.1, s) ∂FunctionSpaces.Evolution.timeMeasure b T) z.2) =
      PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProductProfile N c f := by
  funext z
  simp [PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProductProfile, PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageCellMean,
    FunctionSpaces.Evolution.timeSliceMeasure,
    FunctionSpaces.Internal.Evolution.timeSlice]

/-- (manuscript, `bridge:averaging-pairing`): The fixed
primal tests have strongly convergent product averages, and their pairing
error against any uniformly bounded conjugate family tends to zero. -/
theorem tendsto_integral_inner_interval_average_sub
    {n : ℕ} (p : Exponent) (D : Set (Space n)) (hD : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T) {ι : Type*} (l : Filter ι)
    (N : ι → ℕ) (hN : ∀ j, 0 < N j)
    (c : (j : ι) → Fin (N j + 1) → FunctionSpaces.Evolution.ClosedTime b T)
    (hc : ∀ j, StrictMono (fun k => (c j k).val))
    (hfirst : ∀ j, (c j 0).val = b)
    (hlast : ∀ j, (c j (Fin.last (N j))).val = T)
    (hmesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, ∀ k : Fin (N j),
      (c j k.succ).val - (c j k.castSucc).val < ε)
    (F : ι → Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n)
    (hF : ∀ j, MemLp (F j) p.dual.q
      (FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (M : ℝ) (hM : ∀ j, ‖(hF j).toLp (F j)‖ ≤ M) :
    let E := fun (j : ι) (f : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n)
        (xt : Space n × FunctionSpaces.Evolution.Time b T) =>
      ∑ k : Fin (N j),
        {t : FunctionSpaces.Evolution.Time b T |
          (c j k.castSucc).val < t.val ∧ t.val ≤ (c j k.succ).val}.indicator
          (fun _ => ((c j k.succ).val - (c j k.castSucc).val)⁻¹ •
            ∫ s : FunctionSpaces.Evolution.Time b T in
              {t : FunctionSpaces.Evolution.Time b T |
                (c j k.castSucc).val < t.val ∧ t.val ≤ (c j k.succ).val},
              f (xt.1, s) ∂FunctionSpaces.Evolution.timeMeasure b T) xt.2
    ∃ _hAvg : ∀ j, MemLp (E j (F j)) p.dual.q
        (FunctionSpaces.Evolution.spaceTimeMeasure D b T),
      ∀ Φ : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n,
        MemLp Φ p.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
        ∃ _hPhiAvg : ∀ j, MemLp (E j Φ) p.q
            (FunctionSpaces.Evolution.spaceTimeMeasure D b T),
          Tendsto (fun j => eLpNorm (E j Φ - Φ) p.q
            (FunctionSpaces.Evolution.spaceTimeMeasure D b T)) l (𝓝 0) ∧
          Tendsto (fun j => ∫ xt,
            inner ℝ (E j (F j) xt - F j xt) (Φ xt)
              ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T) l (𝓝 0) := by
  classical
  let μ := FunctionSpaces.spatialMeasure D
  let ν := FunctionSpaces.Evolution.timeMeasure b T
  let μν := FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let E := fun (j : ι) (f : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n)
      (xt : Space n × FunctionSpaces.Evolution.Time b T) =>
    ∑ k : Fin (N j),
      {t : FunctionSpaces.Evolution.Time b T |
        (c j k.castSucc).val < t.val ∧ t.val ≤ (c j k.succ).val}.indicator
        (fun _ => ((c j k.succ).val - (c j k.castSucc).val)⁻¹ •
          ∫ s : FunctionSpaces.Evolution.Time b T in
            {t : FunctionSpaces.Evolution.Time b T |
              (c j k.castSucc).val < t.val ∧ t.val ≤ (c j k.succ).val},
            f (xt.1, s) ∂ν) xt.2
  have hEraw (j : ι)
      (f : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n) :
      E j f = PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProductProfile (N j) (c j) f := by
    simpa only [E, ν] using
      endpoint_average_eq_raw_average (N j) (c j) f
  have hOne (j : ι) (Φ : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n)
      (hΦ : MemLp Φ p.q μν) := by
    simpa only [E, μν] using
      PParabolic.FunctionSpaces.Evolution.integral_inner_interval_average_product
        p D hD hbt (N j) (hN j) (c j) (hc j) (hfirst j) (hlast j)
        (F j) Φ (hF j) hΦ
  refine ⟨fun j => (hOne j (fun _ => 0) MemLp.zero).1, ?_⟩
  intro Φ hΦ
  have hPhiOne (j : ι) := hOne j Φ hΦ
  refine ⟨fun j => (hPhiOne j).2.1, ?_⟩
  have hPhi' : MemLp Φ p.dual.dual.q μν := by
    simpa only [Exponent.dual_dual] using hΦ
  let q := p.dual.dual.q
  let : Fact (1 ≤ q) := ⟨p.dual.dual.q_one_lt.le⟩
  obtain ⟨e, he, _heSymm⟩ :=
    FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry
      (E := HilbertVec n) D b T q p.dual.dual.q_lt_top.ne
  let g : Lp (Lp (HilbertVec n) q μ) q ν := e (hPhi'.toLp Φ)
  have hg : MemLp (fun t : FunctionSpaces.Evolution.Time b T => g t) q ν :=
    Lp.memLp g
  let profile : ι → FunctionSpaces.Evolution.Time b T →
      Lp (HilbertVec n) q μ := fun j t =>
    ∑ k : Fin (N j),
      {r : FunctionSpaces.Evolution.Time b T |
        (c j k.castSucc).val < r.val ∧ r.val ≤ (c j k.succ).val}.indicator
        (fun _ => ((c j k.succ).val - (c j k.castSucc).val)⁻¹ •
          ∫ s : FunctionSpaces.Evolution.Time b T in
            {r : FunctionSpaces.Evolution.Time b T |
              (c j k.castSucc).val < r.val ∧ r.val ≤ (c j k.succ).val},
            g s ∂ν) t
  have hprofile := PParabolic.FunctionSpaces.Evolution.tendsto_interval_average_profile
    q p.dual.dual.q_one_lt.le p.dual.dual.q_lt_top.ne hbt l N hN c hc hfirst hlast
    hmesh (fun t => g t) hg
  have hprofileConv : Tendsto
      (fun j => eLpNorm (fun t => profile j t - g t)
        p.dual.dual.q ν) l (𝓝 0) := by
    change Tendsto (fun j => eLpNorm (fun t => profile j t - g t) q ν) l (𝓝 0)
    exact hprofile.2
  have hprofileMem (j : ι) : MemLp
      (profile j) q ν := by
    change MemLp (fun t : FunctionSpaces.Evolution.Time b T =>
      (∑ k : Fin (N j),
        {r : FunctionSpaces.Evolution.Time b T |
          (c j k.castSucc).val < r.val ∧ r.val ≤ (c j k.succ).val}.indicator
          (fun _ => ((c j k.succ).val - (c j k.castSucc).val)⁻¹ •
            ∫ s : FunctionSpaces.Evolution.Time b T in
              {r : FunctionSpaces.Evolution.Time b T |
                (c j k.castSucc).val < r.val ∧ r.val ≤ (c j k.succ).val},
              g s ∂ν) t)) q ν
    exact (hprofile.1 j).1
  have hprofileFamily (j : ι) :
      (hprofileMem j).toLp (profile j) =
        PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageOperatorFamily
      (X := Lp (HilbertVec n) p.dual.dual.q (FunctionSpaces.spatialMeasure D)) hbt
      p.dual.dual.q p.dual.dual.q_lt_top.ne
          (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints hbt (N j) (c j) (hc j) (hfirst j) (hlast j)) g := by
    change (hprofileMem j).toLp
        (fun t : FunctionSpaces.Evolution.Time b T =>
          ∑ k : Fin (N j),
            {r : FunctionSpaces.Evolution.Time b T |
              (c j k.castSucc).val < r.val ∧ r.val ≤ (c j k.succ).val}.indicator
              (fun _ => ((c j k.succ).val - (c j k.castSucc).val)⁻¹ •
                ∫ s : FunctionSpaces.Evolution.Time b T in
                  {r : FunctionSpaces.Evolution.Time b T |
                    (c j k.castSucc).val < r.val ∧ r.val ≤ (c j k.succ).val},
                  g s ∂ν) t) = _
    exact bochner_average_eq_raw_profile p D hbt (N j) (c j) (hc j)
      (hfirst j) (hlast j) g (hprofileMem j)
  have hfamilyNorm : Tendsto
      (fun j => ‖PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageOperatorFamily
      (X := Lp (HilbertVec n) p.dual.dual.q (FunctionSpaces.spatialMeasure D)) hbt
      p.dual.dual.q p.dual.dual.q_lt_top.ne
        (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints hbt (N j) (c j) (hc j) (hfirst j) (hlast j)) g - g‖)
      l (𝓝 0) := by
    have htoReal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hprofileConv
    simp only [ENNReal.toReal_zero] at htoReal
    apply htoReal.congr'
    filter_upwards [] with j
    rw [← hprofileFamily j, Lp.norm_def,
      eLpNorm_congr_ae (Lp.coeFn_sub _ _),
      eLpNorm_congr_ae ((hprofileMem j).coeFn_toLp.sub ae_eq_rfl)]
    rfl
  have hStrongReal : Tendsto
      (fun j => (eLpNorm (E j Φ - Φ) p.q μν).toReal) l (𝓝 0) := by
    apply hfamilyNorm.congr'
    filter_upwards [] with j
    have hPair := PParabolic.FunctionSpaces.Internal.Evolution.integral_inner_intervalAverageProductProfile
      p D hD hbt (N j) (hN j) (c j) (hc j) (hfirst j) (hlast j)
      (F j) Φ (hF j) hΦ
    rcases hPair with
      ⟨_hFAvg, _hPhiOriginal, _hPhiAvg, _eF, ePhi, _hFsection,
        hPhiSection, _hFid, _hPhiId, _hFnorm, hPhiNorm, _hLeft,
        _hRight, _hPairing, _hRawPhiLp⟩
    have hIso : ePhi = e :=
      product_isometry_ext_of_sections ePhi e hPhiSection he
    have hRawEq :
        (PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProductProfile (N j) (c j) Φ) = E j Φ := by
      exact (hEraw j Φ).symm
    have hMemPhiAvg : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProductProfile (N j) (c j) Φ)
        p.dual.dual.q μν := by
      simpa only [Exponent.dual_dual] using (_hRawPhiLp)
    have hPhiAvgE : MemLp (E j Φ) p.dual.dual.q μν := by
      simpa only [Exponent.dual_dual] using (hPhiOne j).2.1
    have hAvgEq :
        (_hPhiAvg.toLp (PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProductProfile (N j) (c j) Φ)) =
          (hPhiAvgE.toLp (E j Φ)) := by
      apply Lp.ext
      filter_upwards [_hPhiAvg.coeFn_toLp, hPhiAvgE.coeFn_toLp] with z ha hb
      rw [ha, hb, hRawEq]
    have hOrigEq : _hPhiOriginal.toLp Φ = hPhi'.toLp Φ := by
      apply Lp.ext
      filter_upwards [_hPhiOriginal.coeFn_toLp, hPhi'.coeFn_toLp] with z ha hb
      rfl
    have hDiff : MemLp (fun z : Space n × FunctionSpaces.Evolution.Time b T =>
        E j Φ z - Φ z) p.dual.dual.q μν := hPhiAvgE.sub hPhi'
    have hDiffLp : hDiff.toLp (fun z : Space n × FunctionSpaces.Evolution.Time b T =>
        E j Φ z - Φ z) = hPhiAvgE.toLp (E j Φ) - hPhi'.toLp Φ := by
      apply Lp.ext
      filter_upwards [hDiff.coeFn_toLp, hPhiAvgE.coeFn_toLp, hPhi'.coeFn_toLp,
        Lp.coeFn_sub (hPhiAvgE.toLp (E j Φ)) (hPhi'.toLp Φ)] with z hd ha ho hsub
      rw [hd, hsub]
      simp only [Pi.sub_apply, ha, ho]
    have hProductNorm' :
        (eLpNorm (E j Φ - Φ) p.dual.dual.q μν).toReal =
          ‖_hPhiAvg.toLp (PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProductProfile (N j) (c j) Φ) -
            _hPhiOriginal.toLp Φ‖ := by
      calc
        _ = (eLpNorm (hDiff.toLp
            (fun z : Space n × FunctionSpaces.Evolution.Time b T =>
              E j Φ z - Φ z)) p.dual.dual.q μν).toReal := by
          exact congrArg ENNReal.toReal
            (eLpNorm_congr_ae hDiff.coeFn_toLp).symm
        _ = ‖hDiff.toLp (fun z : Space n × FunctionSpaces.Evolution.Time b T =>
            E j Φ z - Φ z)‖ := (Lp.norm_def _).symm
        _ = ‖hPhiAvgE.toLp (E j Φ) - hPhi'.toLp Φ‖ := by rw [hDiffLp]
        _ = ‖_hPhiAvg.toLp (PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProductProfile (N j) (c j) Φ) -
              _hPhiOriginal.toLp Φ‖ := by rw [← hAvgEq, ← hOrigEq]
    have hProductNorm :
        (eLpNorm (E j Φ - Φ) p.q μν).toReal =
          ‖_hPhiAvg.toLp (PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProductProfile (N j) (c j) Φ) -
            _hPhiOriginal.toLp Φ‖ := by
      simpa only [Exponent.dual_dual] using hProductNorm'
    rw [hProductNorm]
    have heOrig : e (_hPhiOriginal.toLp Φ) = g := by
      rw [hOrigEq]
    have hPhiNorm' := hPhiNorm.symm
    rw [hIso,
      PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProductBochnerFamily,
      heOrig] at hPhiNorm'
    exact hPhiNorm' 
  have hStrong : Tendsto
      (fun j => eLpNorm (E j Φ - Φ) p.q μν) l (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_zero_iff (fun j =>
      ((hPhiOne j).2.1.sub hΦ).eLpNorm_lt_top.ne)).mp
    exact hStrongReal
  refine ⟨hStrong, ?_⟩
  have hErrorIdentity (j : ι) :
      (∫ xt, inner ℝ (E j (F j) xt - F j xt) (Φ xt) ∂μν) =
        PParabolic.Analysis.Internal.fluxLpPairing p
          ((hF j).toLp (F j))
          ((hPhiOne j).2.1.toLp (E j Φ) - hΦ.toLp Φ) := by
    have hPairLp :
        PParabolic.Analysis.Internal.fluxLpPairing p
            ((hOne j Φ hΦ).1.toLp (E j (F j))) (hΦ.toLp Φ) =
          PParabolic.Analysis.Internal.fluxLpPairing p
            ((hF j).toLp (F j)) ((hPhiOne j).2.1.toLp (E j Φ)) := by
      rw [PParabolic.Analysis.Internal.fluxLpPairing_apply,
        PParabolic.Analysis.Internal.fluxLpPairing_apply]
      calc
        _ = ∫ z, inner ℝ (E j (F j) z) (Φ z) ∂μν := by
          apply integral_congr_ae
          filter_upwards [(hOne j Φ hΦ).1.coeFn_toLp, hΦ.coeFn_toLp] with z hA hΦz
          rw [hA, hΦz]
        _ = ∫ z, inner ℝ (F j z) (E j Φ z) ∂μν :=
          (hOne j Φ hΦ).2.2.2.2
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [(hF j).coeFn_toLp,
            (hPhiOne j).2.1.coeFn_toLp] with z hFz hA
          rw [hFz, hA]
    calc
      _ = PParabolic.Analysis.Internal.fluxLpPairing p
          ((hOne j Φ hΦ).1.toLp (E j (F j)) - (hF j).toLp (F j))
          (hΦ.toLp Φ) := by
        rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub ((hOne j Φ hΦ).1.toLp (E j (F j)))
            ((hF j).toLp (F j)), (hOne j Φ hΦ).1.coeFn_toLp,
          (hF j).coeFn_toLp, hΦ.coeFn_toLp] with z hsub hA hFz hΦz
        rw [hsub]
        change inner ℝ (E j (F j) z - F j z) (Φ z) =
          inner ℝ (((hOne j Φ hΦ).1.toLp (E j (F j)) :
            Lp (HilbertVec n) p.dual.q μν) z -
            ((hF j).toLp (F j) : Lp (HilbertVec n) p.dual.q μν) z)
            ((hΦ.toLp Φ : Lp (HilbertVec n) p.q μν) z)
        rw [hA, hFz, hΦz]
      _ = PParabolic.Analysis.Internal.fluxLpPairing p
            ((hOne j Φ hΦ).1.toLp (E j (F j))) (hΦ.toLp Φ) -
          PParabolic.Analysis.Internal.fluxLpPairing p
            ((hF j).toLp (F j)) (hΦ.toLp Φ) := by
        simpa only [sub_apply] using congrArg
          (fun L : Lp (HilbertVec n) p.q μν →L[ℝ] ℝ => L (hΦ.toLp Φ))
          ((PParabolic.Analysis.Internal.fluxLpPairing p).map_sub
            ((hOne j Φ hΦ).1.toLp (E j (F j))) ((hF j).toLp (F j)))
      _ = PParabolic.Analysis.Internal.fluxLpPairing p
            ((hF j).toLp (F j)) ((hPhiOne j).2.1.toLp (E j Φ)) -
          PParabolic.Analysis.Internal.fluxLpPairing p
            ((hF j).toLp (F j)) (hΦ.toLp Φ) := by rw [hPairLp]
      _ = PParabolic.Analysis.Internal.fluxLpPairing p
            ((hF j).toLp (F j))
            ((hPhiOne j).2.1.toLp (E j Φ) - hΦ.toLp Φ) := by
        rw [← map_sub]
  have hBound (j : ι) :
      ‖PParabolic.Analysis.Internal.fluxLpPairing p
        ((hF j).toLp (F j))
        ((hPhiOne j).2.1.toLp (E j Φ) - hΦ.toLp Φ)‖ ≤
        ‖PParabolic.Analysis.Internal.fluxLpPairing (μ := μν) (n := n) p‖ * |M| *
          ‖(hPhiOne j).2.1.toLp (E j Φ) - hΦ.toLp Φ‖ := by
    calc
      _ ≤ ‖(PParabolic.Analysis.Internal.fluxLpPairing p)
            ((hF j).toLp (F j))‖ *
            ‖(hPhiOne j).2.1.toLp (E j Φ) - hΦ.toLp Φ‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖PParabolic.Analysis.Internal.fluxLpPairing (μ := μν) (n := n) p‖ * |M|) *
            ‖(hPhiOne j).2.1.toLp (E j Φ) - hΦ.toLp Φ‖ := by
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left ((hM j).trans (le_abs_self M))
            (norm_nonneg _))
      _ = _ := by ring
  have hPhiDiffNorm (j : ι) :
      ‖(hPhiOne j).2.1.toLp (E j Φ) - hΦ.toLp Φ‖ =
        (eLpNorm (E j Φ - Φ) p.q μν).toReal := by
    rw [Lp.norm_def]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub ((hPhiOne j).2.1.toLp (E j Φ))
        (hΦ.toLp Φ), (hPhiOne j).2.1.coeFn_toLp, hΦ.coeFn_toLp]
      with z hsub hAvg hPhi
    rw [hsub, Pi.sub_apply, hAvg, hPhi]
    rfl
  have hPhiDiffNormTendsto : Tendsto
      (fun j => ‖(hPhiOne j).2.1.toLp (E j Φ) - hΦ.toLp Φ‖) l (𝓝 0) := by
    apply hStrongReal.congr'
    filter_upwards [] with j
    exact (hPhiDiffNorm j).symm
  have hErrorTendsto : Tendsto
      (fun j => ∫ xt, inner ℝ (E j (F j) xt - F j xt) (Φ xt) ∂μν)
      l (𝓝 0) := by
    have hbound := hPhiDiffNormTendsto.const_mul
      (‖PParabolic.Analysis.Internal.fluxLpPairing (μ := μν) (n := n) p‖ * |M|)
    simp only [mul_zero] at hbound
    refine squeeze_zero_norm (fun j => ?_) hbound
    rw [hErrorIdentity j]
    simpa only [mul_assoc] using hBound j
  exact hErrorTendsto

/-- The original family converges weakly to a given limit if and only if its interval averages do. -/
theorem interval_average_weak_limit_iff
    {n : ℕ} (p : Exponent) (D : Set (Space n)) (hD : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T) {ι : Type*} (l : Filter ι)
    (N : ι → ℕ) (hN : ∀ j, 0 < N j)
    (c : (j : ι) → Fin (N j + 1) → FunctionSpaces.Evolution.ClosedTime b T)
    (hc : ∀ j, StrictMono (fun k => (c j k).val))
    (hfirst : ∀ j, (c j 0).val = b)
    (hlast : ∀ j, (c j (Fin.last (N j))).val = T)
    (hmesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, ∀ k : Fin (N j),
      (c j k.succ).val - (c j k.castSucc).val < ε)
    (F : ι → Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n)
    (hF : ∀ j, MemLp (F j) p.dual.q
      (FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (M : ℝ) (hM : ∀ j, ‖(hF j).toLp (F j)‖ ≤ M) :
    let E := fun (j : ι) (f : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n)
        (xt : Space n × FunctionSpaces.Evolution.Time b T) =>
      ∑ k : Fin (N j),
        {t : FunctionSpaces.Evolution.Time b T |
          (c j k.castSucc).val < t.val ∧ t.val ≤ (c j k.succ).val}.indicator
          (fun _ => ((c j k.succ).val - (c j k.castSucc).val)⁻¹ •
            ∫ s : FunctionSpaces.Evolution.Time b T in
              {t : FunctionSpaces.Evolution.Time b T |
                (c j k.castSucc).val < t.val ∧ t.val ≤ (c j k.succ).val},
              f (xt.1, s) ∂FunctionSpaces.Evolution.timeMeasure b T) xt.2
    ∃ hAvg : ∀ j, MemLp (E j (F j)) p.dual.q
        (FunctionSpaces.Evolution.spaceTimeMeasure D b T),
      (∀ Φ : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n,
        MemLp Φ p.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
        Tendsto (fun j => ∫ xt,
          inner ℝ (E j (F j) xt - F j xt) (Φ xt)
            ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T) l (𝓝 0)) ∧
      ∀ u : Lp (HilbertVec n) p.dual.q
          (FunctionSpaces.Evolution.spaceTimeMeasure D b T),
        ((∀ L : StrongDual ℝ
            (Lp (HilbertVec n) p.dual.q
              (FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
            Tendsto (fun j => L ((hAvg j).toLp (E j (F j)))) l (𝓝 (L u))) ↔
          (∀ L : StrongDual ℝ
            (Lp (HilbertVec n) p.dual.q
              (FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
            Tendsto (fun j => L ((hF j).toLp (F j))) l (𝓝 (L u)))) := by
  classical
  let μ := FunctionSpaces.spatialMeasure D
  let μν := FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let E := fun (j : ι) (f : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n)
      (xt : Space n × FunctionSpaces.Evolution.Time b T) =>
    ∑ k : Fin (N j),
      {t : FunctionSpaces.Evolution.Time b T |
        (c j k.castSucc).val < t.val ∧ t.val ≤ (c j k.succ).val}.indicator
        (fun _ => ((c j k.succ).val - (c j k.castSucc).val)⁻¹ •
          ∫ s : FunctionSpaces.Evolution.Time b T in
            {t : FunctionSpaces.Evolution.Time b T |
              (c j k.castSucc).val < t.val ∧ t.val ≤ (c j k.succ).val},
            f (xt.1, s) ∂FunctionSpaces.Evolution.timeMeasure b T) xt.2
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  let : IsFiniteMeasure μν := by
    change IsFiniteMeasure
      (μ.prod (FunctionSpaces.Evolution.timeMeasure b T))
    infer_instance
  obtain ⟨hAvg, hError⟩ :=
    PParabolic.FunctionSpaces.Evolution.tendsto_integral_inner_interval_average_sub p D hD hbt l N hN c hc
      hfirst hlast hmesh F hF M hM
  have hAvgLpEq (j : ι) :
      (hAvg j).toLp (E j (F j)) =
        (hAvg j).toLp
          (fun xt : Space n × FunctionSpaces.Evolution.Time b T =>
            ∑ k : Fin (N j),
              {t : FunctionSpaces.Evolution.Time b T |
                (c j k.castSucc).val < t.val ∧ t.val ≤ (c j k.succ).val}.indicator
                (fun _ => ((c j k.succ).val - (c j k.castSucc).val)⁻¹ •
                  ∫ s : FunctionSpaces.Evolution.Time b T in
                    {t : FunctionSpaces.Evolution.Time b T |
                      (c j k.castSucc).val < t.val ∧ t.val ≤ (c j k.succ).val},
                    F j (xt.1, s) ∂FunctionSpaces.Evolution.timeMeasure b T) xt.2) := by
    apply Lp.ext
    exact ae_eq_rfl
  have hDualError (L : StrongDual ℝ (Lp (HilbertVec n) p.dual.q μν)) :
      Tendsto
        (fun j => L ((hAvg j).toLp (E j (F j))) - L ((hF j).toLp (F j)))
        l (𝓝 0) := by
    obtain ⟨g, hg⟩ :=
      PParabolic.Existence.Internal.Replacement.FluxAverage.exists_eq_fluxLpPairing
        (μ := μν) p L
    obtain ⟨_hPhiAvg, _hStrong, hPairError⟩ :=
      hError (fun xt => g xt) (Lp.memLp g)
    have hPairError' : Tendsto
        (fun j => ∫ xt, inner ℝ (E j (F j) xt - F j xt) (g xt) ∂μν)
        l (𝓝 0) := by
      simpa only [E, μν] using hPairError
    have hEq (j : ι) :
        (∫ xt, inner ℝ (E j (F j) xt - F j xt) (g xt) ∂μν) =
          L ((hAvg j).toLp (E j (F j))) - L ((hF j).toLp (F j)) := by
      calc
        _ = PParabolic.Analysis.Internal.fluxLpPairing p
            ((hAvg j).toLp (E j (F j)) - (hF j).toLp (F j)) g := by
          rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_sub ((hAvg j).toLp (E j (F j)))
              ((hF j).toLp (F j)), (hAvg j).coeFn_toLp, (hF j).coeFn_toLp]
            with xt hsub havg hraw
          rw [hsub]
          change inner ℝ (E j (F j) xt - F j xt) (g xt) =
            inner ℝ (((hAvg j).toLp (E j (F j)) :
                Lp (HilbertVec n) p.dual.q μν) xt -
              ((hF j).toLp (F j) : Lp (HilbertVec n) p.dual.q μν) xt)
              ((g : Lp (HilbertVec n) p.q μν) xt)
          rw [havg, hraw]
        _ = PParabolic.Analysis.Internal.fluxLpPairing p
              ((hAvg j).toLp (E j (F j))) g -
            PParabolic.Analysis.Internal.fluxLpPairing p
              ((hF j).toLp (F j)) g := by
          exact congrArg (fun K : Lp (HilbertVec n) p.q μν →L[ℝ] ℝ => K g)
            ((PParabolic.Analysis.Internal.fluxLpPairing p).map_sub
              ((hAvg j).toLp (E j (F j))) ((hF j).toLp (F j)))
        _ = L ((hAvg j).toLp (E j (F j))) - L ((hF j).toLp (F j)) := by
          rw [hg]
          simp only [ContinuousLinearMap.flip_apply]
    exact hPairError'.congr' (Filter.Eventually.of_forall hEq)
  refine ⟨hAvg, ?_, ?_⟩
  · intro Φ hΦ
    obtain ⟨_hPhiAvg, _hStrong, hPairError⟩ := hError Φ hΦ
    simpa only [E, μν] using hPairError
  · intro u
    constructor
    · intro hAvgWeak L
      have hlim := (hAvgWeak L).sub (hDualError L)
      convert hlim using 1 <;> ext j <;> ring_nf
      all_goals
        have hEq := congrArg L (hAvgLpEq j)
        linear_combination hEq
    · intro hRawWeak L
      have hlim := (hRawWeak L).add (hDualError L)
      convert hlim using 1 <;> ext j <;> ring_nf
      all_goals
        have hEq := congrArg L (hAvgLpEq j)
        linear_combination hEq

end PParabolic.FunctionSpaces.Evolution

end
