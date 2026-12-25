/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.Euler.Equation
public import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Discrete.FiniteBounds
import PParabolic.Equation.Operator.ShiftedEnergy
import PParabolic.FunctionSpaces.TimeDependent.StepProductProfiles
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Geometry
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Joined and cell-averaged shifted flux profiles and their power bounds for homogeneous replacement. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace PParabolic.Existence.Internal.Replacement

/-- Join the finite-cell gradient classes and obtain the
product flux together with a strongly measurable Bochner representative whose sections are the
physical shifted flux on almost every time slice. -/
theorem exists_joint_shifted_flux_profile
    (p : Exponent) (_hp2 : 2 < p.val)
    {n : ℕ} (hn : 2 ≤ n)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (_hbt : b < T) (N : ℕ) (_hN : 0 < N)
    (c : Fin (N + 1) → FunctionSpaces.Evolution.ClosedTime b T)
    (_hc : StrictMono (fun k => (c k).val))
    (_hfirst : (c 0).val = b) (_hlast : (c (Fin.last N)).val = T)
    (a : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n)
    (ha : MemLp a p.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (z : Fin N → FunctionSpaces.DirichletSpace hn p ho hb) :
    let Q := fun k : Fin N => {t : FunctionSpaces.Evolution.Time b T |
      (c k.castSucc).val < t.val ∧ t.val ≤ (c k.succ).val}
    let Z := fun t : FunctionSpaces.Evolution.Time b T =>
      ∑ k : Fin N, (Q k).indicator (fun _ => z k) t
    let F := fun xt : Space n × FunctionSpaces.Evolution.Time b T =>
      Equation.pFlux p (a xt + (Z xt.2).gradientLp xt.1) - Equation.pFlux p (a xt)
    MemLp Z p.q (FunctionSpaces.Evolution.timeMeasure b T) ∧
    MemLp F p.dual.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    ∃ Fprofile : FunctionSpaces.Evolution.Time b T →
        Lp (HilbertVec n) p.dual.q (FunctionSpaces.spatialMeasure D),
      StronglyMeasurable Fprofile ∧
      MemLp Fprofile p.dual.q (FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b T,
        (Fprofile t : Space n → HilbertVec n) =ᵐ[FunctionSpaces.spatialMeasure D]
          (fun x => F (x, t))) ∧
      AEStronglyMeasurable F (FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  classical
  let Q := fun k : Fin N => {t : FunctionSpaces.Evolution.Time b T |
    (c k.castSucc).val < t.val ∧ t.val ≤ (c k.succ).val}
  let Z := fun t : FunctionSpaces.Evolution.Time b T =>
    ∑ k : Fin N, (Q k).indicator (fun _ => z k) t
  let F := fun xt : Space n × FunctionSpaces.Evolution.Time b T =>
    Equation.pFlux p (a xt + (Z xt.2).gradientLp xt.1) - Equation.pFlux p (a xt)
  have hQ (k : Fin N) : MeasurableSet (Q k) := by
    dsimp [Q]
    exact (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_le measurable_subtype_coe measurable_const)
  have hZ : MemLp Z p.q (FunctionSpaces.Evolution.timeMeasure b T) := by
    dsimp only [Z]
    exact memLp_finsetSum _ fun k _ =>
      (memLp_const (μ := FunctionSpaces.Evolution.timeMeasure b T)
        (p := p.q) (z k)).indicator (hQ k).nullMeasurableSet
  let active : FunctionSpaces.Evolution.Time b T → Finset (Fin N) := fun t =>
    Finset.univ.filter (fun k => t ∈ Q k)
  let stateCell : Finset (Fin N) → Set (FunctionSpaces.Evolution.Time b T) := fun s =>
    ⋂ k : Fin N, if k ∈ s then Q k else (Q k)ᶜ
  let stateValue : Finset (Fin N) → FunctionSpaces.DirichletSpace hn p ho hb := fun s =>
    ∑ k ∈ s, z k
  have hstate_measurable (s : Finset (Fin N)) : MeasurableSet (stateCell s) := by
    dsimp only [stateCell]
    exact MeasurableSet.iInter fun k => by
      split_ifs with hs
      · exact hQ k
      · exact (hQ k).compl
  have hactive_state (t : FunctionSpaces.Evolution.Time b T)
      (s : Finset (Fin N)) : t ∈ stateCell s ↔ active t = s := by
    constructor
    · intro ht
      dsimp only [stateCell] at ht
      simp only [Set.mem_iInter] at ht
      ext k
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hk : k ∈ s
      · have htk : t ∈ Q k := by simpa [hk] using ht k
        simp [hk, htk]
      · have htk : t ∉ Q k := by simpa [hk] using ht k
        simp [hk, htk]
    · intro hs
      subst s
      dsimp only [stateCell]
      simp only [Set.mem_iInter]
      intro k
      by_cases hk : t ∈ Q k <;> simp [active, hk]
  have hactive_mem (t : FunctionSpaces.Evolution.Time b T) :
      t ∈ stateCell (active t) := by
    dsimp only [stateCell]
    simp only [Set.mem_iInter]
    intro k
    by_cases hk : t ∈ Q k <;> simp [active, hk]
  have hZstate (t : FunctionSpaces.Evolution.Time b T) :
      Z t = stateValue (active t) := by
    dsimp [Z, stateValue, active]
    simp only [Set.indicator_apply]
    rw [← Finset.sum_filter]
  let G : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n := fun xt =>
    ∑ s : Finset (Fin N), (stateCell s).indicator
      (fun _ => (stateValue s).gradientLp xt.1) xt.2
  have hG : MemLp G p.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    dsimp only [G]
    exact memLp_finsetSum _ fun s _ =>
      ((Lp.memLp (stateValue s).gradientLp).comp_fst
        (FunctionSpaces.Evolution.timeMeasure b T)).indicator
          ((hstate_measurable s).preimage measurable_snd).nullMeasurableSet
  have hG_eq : G = fun xt => (Z xt.2).gradientLp xt.1 := by
    funext xt
    have hsum : G xt = (stateValue (active xt.2)).gradientLp xt.1 := by
      dsimp [G]
      rw [Finset.sum_eq_single (active xt.2)]
      · simp [hactive_mem]
      · intro s hs hne
        have hnot : xt.2 ∉ stateCell s := by
          intro ht
          have heq := (hactive_state xt.2 s).mp ht
          exact hne heq.symm
        simp [hnot]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    rw [hZstate xt.2]
    exact hsum
  have hgrad : MemLp (fun xt => (Z xt.2).gradientLp xt.1) p.q
      (FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    rw [← hG_eq]
    exact hG
  have hF : MemLp F p.dual.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    have h := Equation.Internal.Replacement.memLp_shiftedFlux p ha hgrad
    simpa only [F, Equation.Internal.Replacement.shiftedFlux, Exponent.dual_q] using h
  obtain ⟨e, he, _⟩ :=
    FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry
      (D := D) (b := b) (T := T) (E := HilbertVec n) p.dual.q p.dual.q_lt_top.ne
  let Fclass := hF.toLp F
  let Fprofile : FunctionSpaces.Evolution.Time b T →
      Lp (HilbertVec n) p.dual.q (FunctionSpaces.spatialMeasure D) :=
    fun t => e Fclass t
  have hraw : Fclass =ᵐ[FunctionSpaces.Evolution.spaceTimeMeasure D b T] F :=
    hF.coeFn_toLp
  have hraw_sections :=
    FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hraw
  refine ⟨hZ, hF, Fprofile, ?_, ?_, ?_, hF.aestronglyMeasurable⟩
  · change StronglyMeasurable (e Fclass)
    exact Lp.stronglyMeasurable (e Fclass)
  · change MemLp (e Fclass) p.dual.q (FunctionSpaces.Evolution.timeMeasure b T)
    exact Lp.memLp (e Fclass)
  · filter_upwards [he Fclass, hraw_sections] with t hprofile hraw_t
    filter_upwards [hprofile, hraw_t] with x hprofile_x hraw_x
    exact hprofile_x.trans hraw_x

/-- For p > 2 in dimension at least two and on a slab over a bounded open base, take time-cell means
of the gradient-dual image of the shifted flux with an L^p shift. The means lie in the conjugate
L^p space and satisfy the coefficient-one bound on every cell. -/
theorem exists_cell_average_shifted_flux_profile
    (p : Exponent) (hp2 : 2 < p.val)
    {n : ℕ} (hn : 2 ≤ n)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T) (N : ℕ) (hN : 0 < N)
    (c : Fin (N + 1) → FunctionSpaces.Evolution.ClosedTime b T)
    (hc : StrictMono (fun k => (c k).val))
    (hfirst : (c 0).val = b) (hlast : (c (Fin.last N)).val = T)
    (a : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n)
    (ha : MemLp a p.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (z : Fin N → FunctionSpaces.DirichletSpace hn p ho hb) :
    let Q := fun k : Fin N => {t : FunctionSpaces.Evolution.Time b T |
      (c k.castSucc).val < t.val ∧ t.val ≤ (c k.succ).val}
    let Z := fun t : FunctionSpaces.Evolution.Time b T =>
      ∑ k : Fin N, (Q k).indicator (fun _ => z k) t
    let F := fun xt : Space n × FunctionSpaces.Evolution.Time b T =>
      Equation.pFlux p (a xt + (Z xt.2).gradientLp xt.1) - Equation.pFlux p (a xt)
    ∃ Fprofile : FunctionSpaces.Evolution.Time b T →
        Lp (HilbertVec n) p.dual.q (FunctionSpaces.spatialMeasure D),
      StronglyMeasurable Fprofile ∧
      MemLp Fprofile p.dual.q (FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b T,
        (Fprofile t : Space n → HilbertVec n) =ᵐ[FunctionSpaces.spatialMeasure D]
          (fun x => F (x, t))) ∧
      AEStronglyMeasurable F (FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      let K := FunctionSpaces.DirichletSpace.fluxDensityToDual
        (hn := hn) (p := p) (ho := ho) (hb := hb)
      let B := fun t : FunctionSpaces.Evolution.Time b T => ∑ k : Fin N, (Q k).indicator
        (fun _ => ((c k.succ).val - (c k.castSucc).val)⁻¹ •
          ∫ s in Q k, K (Fprofile s) ∂FunctionSpaces.Evolution.timeMeasure b T) t
      MemLp B p.dual.q (FunctionSpaces.Evolution.timeMeasure b T) ∧
      (eLpNorm B p.dual.q (FunctionSpaces.Evolution.timeMeasure b T)).toReal ≤
        (eLpNorm Fprofile p.dual.q (FunctionSpaces.Evolution.timeMeasure b T)).toReal ∧
      ∀ k : Fin N,
        ((c k.succ).val - (c k.castSucc).val) *
          ‖((c k.succ).val - (c k.castSucc).val)⁻¹ •
            ∫ s in Q k, K (Fprofile s) ∂FunctionSpaces.Evolution.timeMeasure b T‖ ^
              p.dual.q.toReal ≤
          ∫ s in Q k, ‖Fprofile s‖ ^ p.dual.q.toReal
            ∂FunctionSpaces.Evolution.timeMeasure b T := by
  classical
  let Q := fun k : Fin N => {t : FunctionSpaces.Evolution.Time b T |
    (c k.castSucc).val < t.val ∧ t.val ≤ (c k.succ).val}
  let Z := fun t : FunctionSpaces.Evolution.Time b T =>
    ∑ k : Fin N, (Q k).indicator (fun _ => z k) t
  let F := fun xt : Space n × FunctionSpaces.Evolution.Time b T =>
    Equation.pFlux p (a xt + (Z xt.2).gradientLp xt.1) - Equation.pFlux p (a xt)
  obtain ⟨hZ, hF, Fprofile, hprofile_sm, hprofile_mem, hprofile_sections, hF_sm⟩ :=
    exists_joint_shifted_flux_profile p hp2 hn ho hb hbt N hN c hc hfirst hlast a ha z
  let K := FunctionSpaces.DirichletSpace.fluxDensityToDual
    (hn := hn) (p := p) (ho := ho) (hb := hb)
  let G := fun t : FunctionSpaces.Evolution.Time b T => K (Fprofile t)
  have hK : ‖K‖ ≤ 1 :=
    FunctionSpaces.DirichletSpace.norm_fluxDensityToDual_le
      (hn := hn) (p := p) (ho := ho) (hb := hb)
  have hG : MemLp G p.dual.q (FunctionSpaces.Evolution.timeMeasure b T) :=
    K.comp_memLp' hprofile_mem
  have hG_le (t : FunctionSpaces.Evolution.Time b T) : ‖G t‖ ≤ ‖Fprofile t‖ := by
    dsimp [G]
    calc
      ‖K (Fprofile t)‖ ≤ ‖K‖ * ‖Fprofile t‖ := K.le_opNorm _
      _ ≤ 1 * ‖Fprofile t‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)
      _ = ‖Fprofile t‖ := one_mul _
  have hG_norm :
      (eLpNorm G p.dual.q (FunctionSpaces.Evolution.timeMeasure b T)).toReal ≤
        (eLpNorm Fprofile p.dual.q (FunctionSpaces.Evolution.timeMeasure b T)).toReal := by
    apply ENNReal.toReal_mono hprofile_mem.eLpNorm_ne_top
    exact eLpNorm_mono hG.aestronglyMeasurable hG_le
  have hG_power : Integrable (fun t => ‖G t‖ ^ p.dual.q.toReal)
      (FunctionSpaces.Evolution.timeMeasure b T) :=
    hG.integrable_norm_rpow p.dual.q_ne_zero p.dual.q_lt_top.ne
  have hprofile_power : Integrable (fun t => ‖Fprofile t‖ ^ p.dual.q.toReal)
      (FunctionSpaces.Evolution.timeMeasure b T) :=
    hprofile_mem.integrable_norm_rpow p.dual.q_ne_zero p.dual.q_lt_top.ne
  have hpower_cell (k : Fin N) :
      ∫ s in Q k, ‖G s‖ ^ p.dual.q.toReal ∂FunctionSpaces.Evolution.timeMeasure b T ≤
        ∫ s in Q k, ‖Fprofile s‖ ^ p.dual.q.toReal
          ∂FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_mono hG_power.integrableOn hprofile_power.integrableOn
    intro s
    exact Real.rpow_le_rpow (norm_nonneg _) (hG_le s) (by positivity)
  let P := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints hbt N c hc hfirst hlast
  let f : Lp (FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q
      (FunctionSpaces.Evolution.timeMeasure b T) := hG.toLp G
  let B : FunctionSpaces.Evolution.Time b T →
      FunctionSpaces.Evolution.DirichletDual hn p ho hb := fun t =>
    ∑ k : Fin N, (Q k).indicator
      (fun _ => ((c k.succ).val - (c k.castSucc).val)⁻¹ •
        ∫ s in Q k, K (Fprofile s) ∂FunctionSpaces.Evolution.timeMeasure b T) t
  let : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  obtain ⟨E, ⟨hE_norm, hE_cell, _hE_continuous, _hE_triangle, _hE_limit⟩, _hE_unique⟩ :=
    FunctionSpaces.Internal.Evolution.IntervalPartition.existsUnique_interval_average_family
      (X := FunctionSpaces.Evolution.DirichletDual hn p ho hb) hbt p.dual.q p.dual.q_lt_top.ne
  have hcell_integral (k : Fin N) :
      ∫ s in FunctionSpaces.Internal.Evolution.IntervalPartition.cell P k,
        (f : FunctionSpaces.Evolution.Time b T → FunctionSpaces.Evolution.DirichletDual hn p ho hb) s
        ∂FunctionSpaces.Evolution.timeMeasure b T =
      ∫ s in Q k, G s ∂FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hG.coeFn_toLp] with s hs
    change f s = G s at hs
    simpa [P, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints, FunctionSpaces.Internal.Evolution.IntervalPartition.cell, Q] using hs
  have hcell_average (k : Fin N) :
      ((c k.succ).val - (c k.castSucc).val)⁻¹ •
        ∫ s in Q k, G s ∂FunctionSpaces.Evolution.timeMeasure b T =
      (FunctionSpaces.Internal.Evolution.IntervalPartition.length P k)⁻¹ •
        ∫ s in FunctionSpaces.Internal.Evolution.IntervalPartition.cell P k, f s
          ∂FunctionSpaces.Evolution.timeMeasure b T := by
    rw [← hcell_integral k]
    simp [P, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints,
      FunctionSpaces.Internal.Evolution.IntervalPartition.length,
      FunctionSpaces.Internal.Evolution.IntervalPartition.cell]
  have hE_formula : ∀ k : Fin N,
      ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b T,
        t ∈ FunctionSpaces.Internal.Evolution.IntervalPartition.cell P k →
          E P f t = ((c k.succ).val - (c k.castSucc).val)⁻¹ •
            ∫ s in Q k, G s ∂FunctionSpaces.Evolution.timeMeasure b T := by
    intro k
    filter_upwards [(hE_cell P f k).2.1] with t ht
    intro htk
    rw [hcell_average k]
    exact ht htk
  have hE_all : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b T,
      ∀ k : Fin N,
        t ∈ FunctionSpaces.Internal.Evolution.IntervalPartition.cell P k →
          E P f t = ((c k.succ).val - (c k.castSucc).val)⁻¹ •
            ∫ s in Q k, G s ∂FunctionSpaces.Evolution.timeMeasure b T := by
    apply ae_all_iff.mpr
    intro k
    exact hE_formula k
  have hcoverQ : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b T, ∃ k : Fin N, t ∈ Q k := by
    simpa [P, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints,
      FunctionSpaces.Internal.Evolution.IntervalPartition.cell, Q] using P.cover
  have hB_eq : B =ᵐ[FunctionSpaces.Evolution.timeMeasure b T]
      (E P f : FunctionSpaces.Evolution.Time b T →
        FunctionSpaces.Evolution.DirichletDual hn p ho hb) := by
    filter_upwards [hcoverQ, hE_all] with t ht hEt
    obtain ⟨k, hk⟩ := ht
    have hkP : t ∈ FunctionSpaces.Internal.Evolution.IntervalPartition.cell P k := by
      simpa [P, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints,
        FunctionSpaces.Internal.Evolution.IntervalPartition.cell, Q] using hk
    have hE := hEt k hkP
    dsimp only [B]
    rw [Fintype.sum_eq_single (α := Fin N) k]
    · simpa only [Set.indicator_of_mem hk] using hE.symm
    · intro j hjk
      have hnot : t ∉ Q j := by
        intro htj
        rcases lt_or_gt_of_ne hjk with hjk' | hkj'
        · have hidx : j.succ ≤ k.castSucc := Fin.succ_le_castSucc_iff.mpr hjk'
          have htime := hc.monotone hidx
          exact (not_lt_of_ge (htj.2.trans htime)) hk.1
        · have hidx : k.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hkj'
          have htime := hc.monotone hidx
          exact (not_lt_of_ge (hk.2.trans htime)) htj.1
      simp [hnot]
  have hB : MemLp B p.dual.q (FunctionSpaces.Evolution.timeMeasure b T) := by
    exact (memLp_congr_ae hB_eq).mpr (Lp.memLp (E P f))
  have hB_bound :
      (eLpNorm B p.dual.q (FunctionSpaces.Evolution.timeMeasure b T)).toReal ≤
        (eLpNorm Fprofile p.dual.q (FunctionSpaces.Evolution.timeMeasure b T)).toReal := by
    calc
      _ = ‖E P f‖ := by rw [Lp.norm_def, eLpNorm_congr_ae hB_eq]
      _ ≤ ‖f‖ := (E P).le_opNorm f |>.trans
        (mul_le_of_le_one_left (norm_nonneg f) (hE_norm P))
      _ = (eLpNorm G p.dual.q (FunctionSpaces.Evolution.timeMeasure b T)).toReal := by
        rw [Lp.norm_def, eLpNorm_congr_ae hG.coeFn_toLp]
      _ ≤ (eLpNorm Fprofile p.dual.q (FunctionSpaces.Evolution.timeMeasure b T)).toReal := hG_norm
  have hcell_norm_integral (k : Fin N) :
      ∫ s in FunctionSpaces.Internal.Evolution.IntervalPartition.cell P k,
        ‖(f : FunctionSpaces.Evolution.Time b T → FunctionSpaces.Evolution.DirichletDual hn p ho hb) s‖ ^
          p.dual.q.toReal ∂FunctionSpaces.Evolution.timeMeasure b T =
      ∫ s in Q k, ‖G s‖ ^ p.dual.q.toReal
        ∂FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hG.coeFn_toLp] with s hs
    change f s = G s at hs
    rw [hs]
  have hB_jensen (k : Fin N) :
      ((c k.succ).val - (c k.castSucc).val) *
        ‖((c k.succ).val - (c k.castSucc).val)⁻¹ •
          ∫ s in Q k, G s ∂FunctionSpaces.Evolution.timeMeasure b T‖ ^ p.dual.q.toReal ≤
        ∫ s in Q k, ‖Fprofile s‖ ^ p.dual.q.toReal
          ∂FunctionSpaces.Evolution.timeMeasure b T := by
    let kP : P.Cell := k
    have hj := (hE_cell P f kP).2.2
    have hAvg :
        ((c k.succ).val - (c k.castSucc).val)⁻¹ •
            ∫ s in Q k, G s ∂FunctionSpaces.Evolution.timeMeasure b T =
          (FunctionSpaces.Internal.Evolution.IntervalPartition.length P kP)⁻¹ •
            ∫ s in FunctionSpaces.Internal.Evolution.IntervalPartition.cell P kP, f s
              ∂FunctionSpaces.Evolution.timeMeasure b T := by
      simpa [P, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints,
        FunctionSpaces.Internal.Evolution.IntervalPartition.length,
        FunctionSpaces.Internal.Evolution.IntervalPartition.cell, Q] using hcell_average k
    have hNorm :
        ∫ s in FunctionSpaces.Internal.Evolution.IntervalPartition.cell P kP,
          ‖f s‖ ^ p.dual.q.toReal ∂FunctionSpaces.Evolution.timeMeasure b T =
        ∫ s in Q k, ‖G s‖ ^ p.dual.q.toReal ∂FunctionSpaces.Evolution.timeMeasure b T := by
      simpa [P, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints,
        FunctionSpaces.Internal.Evolution.IntervalPartition.cell, Q] using hcell_norm_integral k
    rw [← hAvg, hNorm] at hj
    have hj' := hj.trans (hpower_cell k)
    simpa [P, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints,
      FunctionSpaces.Internal.Evolution.IntervalPartition.length,
      FunctionSpaces.Internal.Evolution.IntervalPartition.cell, Q] using hj'
  refine ⟨Fprofile, hprofile_sm, hprofile_mem, hprofile_sections, hF_sm, hB,
    ⟨hB_bound, ?_⟩⟩
  exact hB_jensen

/-- For p > 2 in dimension at least two and on a slab over a bounded open base, choose a power
constant from p alone to bound the shifted flux pointwise and in product L^(p'). The joined
gradient energy is the time energy of the cell profile. -/
theorem exists_shifted_flux_integral_power_bound (p : Exponent) (hp2 : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (hn : 2 ≤ n)
      {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
      {b T : ℝ} (_hbt : b < T) (N : ℕ) (_hN : 0 < N)
      (c : Fin (N + 1) → FunctionSpaces.Evolution.ClosedTime b T)
      (_hc : StrictMono (fun k => (c k).val))
      (_hfirst : (c 0).val = b) (_hlast : (c (Fin.last N)).val = T)
      (a : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n)
      (_ha : MemLp a p.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T))
      (z : Fin N → FunctionSpaces.DirichletSpace hn p ho hb),
    let Q := fun k : Fin N => {t : FunctionSpaces.Evolution.Time b T |
      (c k.castSucc).val < t.val ∧ t.val ≤ (c k.succ).val}
    let Z := fun t : FunctionSpaces.Evolution.Time b T =>
      ∑ k : Fin N, (Q k).indicator (fun _ => z k) t
    let F := fun xt : Space n × FunctionSpaces.Evolution.Time b T =>
      Equation.pFlux p (a xt + (Z xt.2).gradientLp xt.1) - Equation.pFlux p (a xt)
    let G := fun xt : Space n × FunctionSpaces.Evolution.Time b T =>
      (Z xt.2).gradientLp xt.1
    MemLp F p.dual.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      (∀ xt, ‖F xt‖ ^ p.conjugate ≤ C *
        (‖a xt‖ ^ p.val + ‖G xt‖ ^ p.val)) ∧
      (∫ xt, ‖F xt‖ ^ p.conjugate
          ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T ≤
        C * ((∫ xt, ‖a xt‖ ^ p.val ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T) +
          ∫ t, ‖Z t‖ ^ p.val ∂FunctionSpaces.Evolution.timeMeasure b T)) ∧
      (∫ xt, ‖G xt‖ ^ p.val ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
        ∫ t, ‖Z t‖ ^ p.val ∂FunctionSpaces.Evolution.timeMeasure b T ∧
      (∫ t, ‖Z t‖ ^ p.val ∂FunctionSpaces.Evolution.timeMeasure b T) =
        ∑ k : Fin N, ((c k.succ).val - (c k.castSucc).val) * ‖z k‖ ^ p.val := by
  obtain ⟨E, hE, hP⟩ :=
    Existence.Internal.Replacement.exists_discrete_power_constant p
  refine ⟨E + 1, by linarith, ?_⟩
  intro n hn D ho hb b T hbt N hN c hc hfirst hlast a ha z
  classical
  let Q := fun k : Fin N => {t : FunctionSpaces.Evolution.Time b T |
    (c k.castSucc).val < t.val ∧ t.val ≤ (c k.succ).val}
  let Z := fun t : FunctionSpaces.Evolution.Time b T =>
    ∑ k : Fin N, (Q k).indicator (fun _ => z k) t
  let F := fun xt : Space n × FunctionSpaces.Evolution.Time b T =>
    Equation.pFlux p (a xt + (Z xt.2).gradientLp xt.1) - Equation.pFlux p (a xt)
  let G := fun xt : Space n × FunctionSpaces.Evolution.Time b T =>
    (Z xt.2).gradientLp xt.1
  obtain ⟨hZ, hF, _Fprofile, _hprofile_sm, _hprofile_mem, _hprofile_sections,
      _hF_sm⟩ :=
    exists_joint_shifted_flux_profile p hp2 hn ho hb hbt N hN c hc hfirst hlast a ha z
  have hQ (k : Fin N) : MeasurableSet (Q k) := by
    dsimp [Q]
    exact (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_le measurable_subtype_coe measurable_const)
  let active : FunctionSpaces.Evolution.Time b T → Finset (Fin N) := fun t =>
    Finset.univ.filter (fun k => t ∈ Q k)
  let stateCell : Finset (Fin N) → Set (FunctionSpaces.Evolution.Time b T) := fun s =>
    ⋂ k : Fin N, if k ∈ s then Q k else (Q k)ᶜ
  let stateValue : Finset (Fin N) → FunctionSpaces.DirichletSpace hn p ho hb := fun s =>
    ∑ k ∈ s, z k
  have hstate_measurable (s : Finset (Fin N)) : MeasurableSet (stateCell s) := by
    dsimp only [stateCell]
    exact MeasurableSet.iInter fun k => by
      split_ifs with hs
      · exact hQ k
      · exact (hQ k).compl
  have hactive_state (t : FunctionSpaces.Evolution.Time b T)
      (s : Finset (Fin N)) : t ∈ stateCell s ↔ active t = s := by
    constructor
    · intro ht
      dsimp only [stateCell] at ht
      simp only [Set.mem_iInter] at ht
      ext k
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hk : k ∈ s
      · have htk : t ∈ Q k := by simpa [hk] using ht k
        simp [hk, htk]
      · have htk : t ∉ Q k := by simpa [hk] using ht k
        simp [hk, htk]
    · intro hs
      subst s
      dsimp only [stateCell]
      simp only [Set.mem_iInter]
      intro k
      by_cases hk : t ∈ Q k <;> simp [active, hk]
  have hactive_mem (t : FunctionSpaces.Evolution.Time b T) :
      t ∈ stateCell (active t) := by
    dsimp only [stateCell]
    simp only [Set.mem_iInter]
    intro k
    by_cases hk : t ∈ Q k <;> simp [active, hk]
  have hZstate (t : FunctionSpaces.Evolution.Time b T) :
      Z t = stateValue (active t) := by
    dsimp [Z, stateValue, active]
    simp only [Set.indicator_apply]
    rw [← Finset.sum_filter]
  let Gstep : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n := fun xt =>
    ∑ s : Finset (Fin N), (stateCell s).indicator
      (fun _ => (stateValue s).gradientLp xt.1) xt.2
  have hGstep : MemLp Gstep p.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    change MemLp
      (fun xt => ∑ s : Finset (Fin N), (stateCell s).indicator
        (fun _ => (stateValue s).gradientLp xt.1) xt.2) p.q
      ((FunctionSpaces.spatialMeasure D).prod (FunctionSpaces.Evolution.timeMeasure b T))
    exact memLp_finsetSum _ fun s _ =>
      ((Lp.memLp (stateValue s).gradientLp).comp_fst
        (FunctionSpaces.Evolution.timeMeasure b T)).indicator
          ((hstate_measurable s).preimage measurable_snd).nullMeasurableSet
  have hG_eq : Gstep = fun xt => (Z xt.2).gradientLp xt.1 := by
    funext xt
    have hsum : Gstep xt = (stateValue (active xt.2)).gradientLp xt.1 := by
      dsimp [Gstep]
      rw [Finset.sum_eq_single (active xt.2)]
      · simp [hactive_mem]
      · intro s hs hne
        have hnot : xt.2 ∉ stateCell s := by
          intro ht
          have heq := (hactive_state xt.2 s).mp ht
          exact hne heq.symm
        simp [hnot]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    rw [hZstate xt.2]
    exact hsum
  have hgrad : MemLp (fun xt => (Z xt.2).gradientLp xt.1) p.q
      (FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    rw [← hG_eq]
    exact hGstep
  have henergy :
      (∫ xt, ‖G xt‖ ^ p.val ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
        ∫ t, ‖Z t‖ ^ p.val ∂FunctionSpaces.Evolution.timeMeasure b T := by
    have hpow := hgrad.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    calc
      _ = ∫ t, ∫ x, ‖(Z t).gradientLp x‖ ^ p.val
            ∂FunctionSpaces.spatialMeasure D
            ∂FunctionSpaces.Evolution.timeMeasure b T := by
        have hFubini := integral_prod_symm
          (fun xt : Space n × FunctionSpaces.Evolution.Time b T =>
            ‖(Z xt.2).gradientLp xt.1‖ ^ p.q.toReal) hpow
        simpa [FunctionSpaces.Evolution.spaceTimeMeasure, hG_eq, Exponent.q_toReal] using hFubini
      _ = ∫ t, ‖Z t‖ ^ p.val ∂FunctionSpaces.Evolution.timeMeasure b T := by
        congr 1
        funext t
        have hLp := FunctionSpaces.Internal.Evolution.integral_norm_rpow_lp
          (q := p.q) p.q_lt_top.ne (Z t).gradientLp
        simpa only [Exponent.q_toReal, FunctionSpaces.DirichletSpace.norm_eq_gradient] using hLp
  let P := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints hbt N c hc hfirst hlast
  have hQ_eq (k : Fin N) :
      Q k = FunctionSpaces.Internal.Evolution.IntervalPartition.cell P k := by
    simp [P, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints, FunctionSpaces.Internal.Evolution.IntervalPartition.cell, Q]
  have hcoverQ : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b T,
      ∃ k : Fin N, t ∈ Q k := by
    simpa [P, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints, FunctionSpaces.Internal.Evolution.IntervalPartition.cell, Q] using P.cover
  have hZcell (k : Fin N) (t : FunctionSpaces.Evolution.Time b T)
      (ht : t ∈ Q k) : Z t = z k := by
    dsimp only [Z]
    rw [Finset.sum_eq_single k]
    · simp only [Set.indicator_of_mem ht]
    · intro j _hjuniv hjk
      have hnot : t ∉ Q j := by
        have hd : Disjoint
            (FunctionSpaces.Internal.Evolution.IntervalPartition.cell P k)
            (FunctionSpaces.Internal.Evolution.IntervalPartition.cell P j) :=
          P.disjoint (Ne.symm hjk)
        exact fun htj => (Set.disjoint_left.mp hd) ((hQ_eq k).symm ▸ ht) ((hQ_eq j).symm ▸ htj)
      simp [hnot]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hpower_ae :
      (fun t => ‖Z t‖ ^ p.val) =ᵐ[FunctionSpaces.Evolution.timeMeasure b T]
        (fun t => ∑ k : Fin N, (Q k).indicator (fun _ => ‖z k‖ ^ p.val) t) := by
    filter_upwards [hcoverQ] with t ht
    obtain ⟨k, hk⟩ := ht
    rw [hZcell k t hk]
    have hsum :
        (∑ j : Fin N, (Q j).indicator (fun _ => ‖z j‖ ^ p.val) t) =
          ‖z k‖ ^ p.val := by
      rw [Finset.sum_eq_single k]
      · simp only [Set.indicator_of_mem hk]
      · intro j _hjuniv hjk
        have hnot : t ∉ Q j := by
          have hd : Disjoint
              (FunctionSpaces.Internal.Evolution.IntervalPartition.cell P k)
              (FunctionSpaces.Internal.Evolution.IntervalPartition.cell P j) :=
            P.disjoint (Ne.symm hjk)
          exact fun htj => (Set.disjoint_left.mp hd) ((hQ_eq k).symm ▸ hk) ((hQ_eq j).symm ▸ htj)
        simp [hnot]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    exact hsum.symm
  have hmeasure (k : Fin N) :
      (FunctionSpaces.Evolution.timeMeasure b T).real (Q k) =
        (c k.succ).val - (c k.castSucc).val := by
    have hgeom :=
      (FunctionSpaces.Internal.Evolution.IntervalPartition.partition_geometry P).2.2.2 k
    simpa [P, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition.ofEndpoints, FunctionSpaces.Internal.Evolution.IntervalPartition.cell,
      FunctionSpaces.Internal.Evolution.IntervalPartition.length, Q] using hgeom.2.2
  have hcellEnergy :
      (∫ t, ‖Z t‖ ^ p.val ∂FunctionSpaces.Evolution.timeMeasure b T) =
        ∑ k : Fin N, ((c k.succ).val - (c k.castSucc).val) * ‖z k‖ ^ p.val := by
    calc
      _ = ∫ t, ∑ k : Fin N, (Q k).indicator (fun _ => ‖z k‖ ^ p.val) t
            ∂FunctionSpaces.Evolution.timeMeasure b T := integral_congr_ae hpower_ae
      _ = ∑ k : Fin N, ∫ t, (Q k).indicator (fun _ => ‖z k‖ ^ p.val) t
            ∂FunctionSpaces.Evolution.timeMeasure b T := by
        exact integral_finsetSum Finset.univ fun k _ =>
          (integrable_const _).indicator (hQ k)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [integral_indicator_const _ (hQ k), smul_eq_mul, hmeasure]
  have hiA := Analysis.Internal.integrable_euclidean_norm_rpow p ha
  have hiG := Analysis.Internal.integrable_euclidean_norm_rpow p hgrad
  have hFi : Integrable (fun xt => ‖F xt‖ ^ p.conjugate)
      (FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    simpa only [Exponent.q_toReal, Exponent.dual_val] using
      hF.integrable_norm_rpow p.dual.q_ne_zero p.dual.q_lt_top.ne
  have hpointE (xt : Space n × FunctionSpaces.Evolution.Time b T) :
      ‖F xt‖ ^ p.conjugate ≤ E * (‖a xt‖ ^ p.val + ‖G xt‖ ^ p.val) := by
    let ξ := (Z xt.2).gradientLp xt.1
    have hnorm : ‖F xt‖ ≤
        (‖a xt‖ + ‖ξ‖) ^ (p.val - 1) + ‖a xt‖ ^ (p.val - 1) + 0 := by
      calc
        _ ≤ ‖Equation.pFlux p (a xt + ξ)‖ + ‖Equation.pFlux p (a xt)‖ := norm_sub_le _ _
        _ = ‖a xt + ξ‖ ^ (p.val - 1) + ‖a xt‖ ^ (p.val - 1) := by
          rw [Equation.Internal.norm_pFlux, Equation.Internal.norm_pFlux]
        _ ≤ _ := by
          rw [add_zero]
          exact add_le_add
            (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _)
              (sub_nonneg.mpr p.one_lt.le)) le_rfl
    have he := (Real.rpow_le_rpow (norm_nonneg _) hnorm p.dual.pos.le).trans
      (hP _ _ 0 (norm_nonneg _) (norm_nonneg _) le_rfl)
    have hc : p.conjugate ≠ 0 := p.dual.pos.ne'
    simpa only [Exponent.dual_val, Real.zero_rpow hc, add_zero] using he
  have hpoint (xt : Space n × FunctionSpaces.Evolution.Time b T) :
      ‖F xt‖ ^ p.conjugate ≤ (E + 1) * (‖a xt‖ ^ p.val + ‖G xt‖ ^ p.val) := by
    have hnonneg : 0 ≤ ‖a xt‖ ^ p.val + ‖G xt‖ ^ p.val := by positivity
    exact (hpointE xt).trans (mul_le_mul_of_nonneg_right (by linarith) hnonneg)
  have hIntegralE :
      (∫ xt, ‖F xt‖ ^ p.conjugate
          ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
        E * ((∫ xt, ‖a xt‖ ^ p.val
              ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T) +
            ∫ xt, ‖G xt‖ ^ p.val
              ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    calc
      _ ≤ ∫ xt, E * (‖a xt‖ ^ p.val + ‖G xt‖ ^ p.val)
            ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
        integral_mono hFi ((hiA.add hiG).const_mul E) hpointE
      _ = _ := by rw [integral_const_mul, integral_add hiA hiG]
  have hbase_nonneg : 0 ≤
      (∫ xt, ‖a xt‖ ^ p.val ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T) +
        ∫ t, ‖Z t‖ ^ p.val ∂FunctionSpaces.Evolution.timeMeasure b T :=
    add_nonneg
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hIntegral :
      (∫ xt, ‖F xt‖ ^ p.conjugate
          ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
        (E + 1) * ((∫ xt, ‖a xt‖ ^ p.val
              ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T) +
            ∫ t, ‖Z t‖ ^ p.val
              ∂FunctionSpaces.Evolution.timeMeasure b T) := by
    calc
      _ ≤ E * ((∫ xt, ‖a xt‖ ^ p.val
              ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T) +
            ∫ t, ‖Z t‖ ^ p.val
              ∂FunctionSpaces.Evolution.timeMeasure b T) := by
        simpa only [henergy] using hIntegralE
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hbase_nonneg
  exact ⟨hF, hpoint, hIntegral, henergy, hcellEnergy⟩

private theorem toReal_eLpNorm_rpow_eq_integral_norm_rpow {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (p : Exponent) (f : α → E)
    (hf : MemLp f p.q μ) :
    (eLpNorm f p.q μ).toReal ^ p.val = ∫ x, ‖f x‖ ^ p.val ∂μ := by
  change lpNorm f p.q μ ^ p.val = _
  rw [lpNorm_eq_integral_norm_rpow_toReal p.q_ne_zero p.q_lt_top.ne hf.aestronglyMeasurable,
    p.q_toReal]
  exact Real.rpow_inv_rpow
    (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
    p.pos.ne'

private theorem flux_norm_bound_from_power
    (p : Exponent) (hp2 : 2 < p.val) (Cpow : ℝ) (hCpow : 0 < Cpow)
    {n : ℕ} {D : Set (Space n)} {b T : ℝ}
    {V : Type*} [NormedAddCommGroup V]
    (a : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n)
    (ha : MemLp a p.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (Z : FunctionSpaces.Evolution.Time b T → V)
    (hZ : MemLp Z p.q (FunctionSpaces.Evolution.timeMeasure b T))
    (F : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n)
    (hF : MemLp F p.dual.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hIntegral :
      (∫ xt, ‖F xt‖ ^ p.conjugate
          ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
        Cpow * ((∫ xt, ‖a xt‖ ^ p.val
            ∂FunctionSpaces.Evolution.spaceTimeMeasure D b T) +
          ∫ t, ‖Z t‖ ^ p.val ∂FunctionSpaces.Evolution.timeMeasure b T)) :
    (eLpNorm F p.dual.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T)).toReal ≤
      Cpow ^ (1 / p.dual.val) *
        ((eLpNorm a p.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T)).toReal ^ (p.val - 1) +
          (eLpNorm Z p.q (FunctionSpaces.Evolution.timeMeasure b T)).toReal ^ (p.val - 1)) := by
  let μst := FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let μt := FunctionSpaces.Evolution.timeMeasure b T
  let rho : ℝ := 1 / p.dual.val
  have hqpow : p.dual.val * rho = 1 := by
    dsimp [rho]
    calc
      p.dual.val * (1 / p.dual.val) = p.dual.val / p.dual.val := by ring
      _ = 1 := div_self (ne_of_gt p.dual.pos)
  have hprho : p.val * rho = p.val - 1 := by
    dsimp [rho]
    rw [Exponent.conjugate]
    field_simp [ne_of_gt (sub_pos.mpr hp2)]
  have hrho_pos : 0 < rho := by
    dsimp [rho]
    exact one_div_pos.mpr p.dual.pos
  have hrho_le_one : rho ≤ 1 := by
    change 1 / p.dual.val ≤ 1
    exact (div_le_one₀ p.dual.pos).2 p.dual.one_lt.le
  have hFpower := toReal_eLpNorm_rpow_eq_integral_norm_rpow p.dual F hF
  have hapower := toReal_eLpNorm_rpow_eq_integral_norm_rpow p a ha
  have hzpower := toReal_eLpNorm_rpow_eq_integral_norm_rpow p Z hZ
  have hmoment :
      (eLpNorm F p.dual.q μst).toReal ^ p.dual.val ≤
        Cpow * ((eLpNorm a p.q μst).toReal ^ p.val +
          (eLpNorm Z p.q μt).toReal ^ p.val) := by
    calc
      _ = ∫ xt, ‖F xt‖ ^ p.conjugate ∂μst := by
        simpa only [Exponent.dual_val] using hFpower
      _ ≤ Cpow * ((∫ xt, ‖a xt‖ ^ p.val ∂μst) + ∫ t, ‖Z t‖ ^ p.val ∂μt) := hIntegral
      _ = Cpow * ((eLpNorm a p.q μst).toReal ^ p.val +
          (eLpNorm Z p.q μt).toReal ^ p.val) := by rw [← hapower, ← hzpower]
  have hu : 0 ≤ (eLpNorm F p.dual.q μst).toReal := ENNReal.toReal_nonneg
  have hv : 0 ≤ (eLpNorm a p.q μst).toReal := ENNReal.toReal_nonneg
  have hw : 0 ≤ (eLpNorm Z p.q μt).toReal := ENNReal.toReal_nonneg
  have hroot :
      (eLpNorm F p.dual.q μst).toReal ≤
        (Cpow * ((eLpNorm a p.q μst).toReal ^ p.val +
          (eLpNorm Z p.q μt).toReal ^ p.val)) ^ rho := by
    calc
      (eLpNorm F p.dual.q μst).toReal =
          ((eLpNorm F p.dual.q μst).toReal ^ p.dual.val) ^ rho := by
            rw [← Real.rpow_mul hu, hqpow, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hu _) hmoment hrho_pos.le
  calc
    (eLpNorm F p.dual.q μst).toReal ≤
        (Cpow * ((eLpNorm a p.q μst).toReal ^ p.val +
          (eLpNorm Z p.q μt).toReal ^ p.val)) ^ rho := hroot
    _ = Cpow ^ rho *
        ((eLpNorm a p.q μst).toReal ^ p.val +
          (eLpNorm Z p.q μt).toReal ^ p.val) ^ rho := by
      rw [Real.mul_rpow hCpow.le (add_nonneg (Real.rpow_nonneg hv _) (Real.rpow_nonneg hw _))]
    _ ≤ Cpow ^ rho *
        ((eLpNorm a p.q μst).toReal ^ (p.val - 1) +
          (eLpNorm Z p.q μt).toReal ^ (p.val - 1)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hCpow.le _)
      calc
        _ ≤ ((eLpNorm a p.q μst).toReal ^ p.val) ^ rho +
            ((eLpNorm Z p.q μt).toReal ^ p.val) ^ rho :=
          Real.rpow_add_le_add_rpow
            (p := rho) (a := (eLpNorm a p.q μst).toReal ^ p.val)
            (b := (eLpNorm Z p.q μt).toReal ^ p.val)
            (Real.rpow_nonneg hv _) (Real.rpow_nonneg hw _) hrho_pos.le hrho_le_one
        _ = _ := by rw [← Real.rpow_mul hv, ← Real.rpow_mul hw, hprho]
    _ = _ := rfl

/-- Transport the product flux estimate to its Bochner profile
and its cell averages, with one positive constant depending only on `p`, not on the partition. -/
theorem exists_averaged_shifted_flux_norm_bound (p : Exponent) (hp2 : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (hn : 2 ≤ n)
      {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
      {b T : ℝ} (_hbt : b < T) (N : ℕ) (_hN : 0 < N)
      (c : Fin (N + 1) → FunctionSpaces.Evolution.ClosedTime b T)
      (_hc : StrictMono (fun k => (c k).val))
      (_hfirst : (c 0).val = b) (_hlast : (c (Fin.last N)).val = T)
      (a : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n)
      (_ha : MemLp a p.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T))
      (z : Fin N → FunctionSpaces.DirichletSpace hn p ho hb),
    let Q := fun k : Fin N => {t : FunctionSpaces.Evolution.Time b T |
      (c k.castSucc).val < t.val ∧ t.val ≤ (c k.succ).val}
    let Z := fun t : FunctionSpaces.Evolution.Time b T =>
      ∑ k : Fin N, (Q k).indicator (fun _ => z k) t
    let F := fun xt : Space n × FunctionSpaces.Evolution.Time b T =>
      Equation.pFlux p (a xt + (Z xt.2).gradientLp xt.1) - Equation.pFlux p (a xt)
    let rhs := C * ((eLpNorm a p.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T)).toReal ^ (p.val - 1) +
      (eLpNorm Z p.q (FunctionSpaces.Evolution.timeMeasure b T)).toReal ^ (p.val - 1))
    ∃ Fprofile : FunctionSpaces.Evolution.Time b T →
        Lp (HilbertVec n) p.dual.q (FunctionSpaces.spatialMeasure D),
      StronglyMeasurable Fprofile ∧
      MemLp Fprofile p.dual.q (FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b T,
        (Fprofile t : Space n → HilbertVec n) =ᵐ[FunctionSpaces.spatialMeasure D]
          (fun x => F (x, t))) ∧
      AEStronglyMeasurable F (FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      let K := FunctionSpaces.DirichletSpace.fluxDensityToDual
        (hn := hn) (p := p) (ho := ho) (hb := hb)
      let B := fun t : FunctionSpaces.Evolution.Time b T => ∑ k : Fin N, (Q k).indicator
        (fun _ => ((c k.succ).val - (c k.castSucc).val)⁻¹ •
          ∫ s in Q k, K (Fprofile s) ∂FunctionSpaces.Evolution.timeMeasure b T) t
      MemLp B p.dual.q (FunctionSpaces.Evolution.timeMeasure b T) ∧
      (eLpNorm B p.dual.q (FunctionSpaces.Evolution.timeMeasure b T)).toReal ≤ rhs ∧
      (eLpNorm F p.dual.q (FunctionSpaces.Evolution.spaceTimeMeasure D b T)).toReal ≤ rhs ∧
      (eLpNorm Fprofile p.dual.q (FunctionSpaces.Evolution.timeMeasure b T)).toReal ≤ rhs := by
  obtain ⟨Cpow, hCpow, hPower⟩ := exists_shifted_flux_integral_power_bound p hp2
  let rho : ℝ := 1 / p.dual.val
  let C : ℝ := Cpow ^ rho
  have hC : 0 < C := by
    dsimp [C, rho]
    exact Real.rpow_pos_of_pos hCpow _
  refine ⟨C, hC, ?_⟩
  intro n hn D ho hb b T hbt N hN c hc hfirst hlast a ha z
  classical
  let Q := fun k : Fin N => {t : FunctionSpaces.Evolution.Time b T |
    (c k.castSucc).val < t.val ∧ t.val ≤ (c k.succ).val}
  let Z := fun t : FunctionSpaces.Evolution.Time b T =>
    ∑ k : Fin N, (Q k).indicator (fun _ => z k) t
  let F := fun xt : Space n × FunctionSpaces.Evolution.Time b T =>
    Equation.pFlux p (a xt + (Z xt.2).gradientLp xt.1) - Equation.pFlux p (a xt)
  have hPowerOut := hPower hn ho hb hbt N hN c hc hfirst hlast a ha z
  have hFmem := hPowerOut.1
  have hIntegral := hPowerOut.2.2.1
  have hJoinOut := exists_joint_shifted_flux_profile p hp2 hn ho hb hbt N hN c hc hfirst hlast a ha z
  have hZmem := hJoinOut.1
  obtain ⟨Fprofile, hprofileSM, hprofileMem, hprofileSections, hFsm,
      hBmem, ⟨hBaverage, _hCellJensen⟩⟩ :=
    exists_cell_average_shifted_flux_profile p hp2 hn ho hb hbt N hN c hc hfirst hlast a ha z
  let K := FunctionSpaces.DirichletSpace.fluxDensityToDual
    (hn := hn) (p := p) (ho := ho) (hb := hb)
  let B := fun t : FunctionSpaces.Evolution.Time b T => ∑ k : Fin N, (Q k).indicator
    (fun _ => ((c k.succ).val - (c k.castSucc).val)⁻¹ •
      ∫ s in Q k, K (Fprofile s) ∂FunctionSpaces.Evolution.timeMeasure b T) t
  have hFbound := flux_norm_bound_from_power p hp2 Cpow hCpow a ha Z
    hZmem F hFmem hIntegral
  let μst := FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let μt := FunctionSpaces.Evolution.timeMeasure b T
  obtain ⟨e, heSections, _heSymm⟩ :=
    FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry
      (D := D) (b := b) (T := T) (E := HilbertVec n) p.dual.q p.dual.q_lt_top.ne
  let Fclass := hFmem.toLp F
  let profileClass := hprofileMem.toLp Fprofile
  have hFclassSections :=
    FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hFmem.coeFn_toLp
  have hclassEq : e Fclass = profileClass := by
    apply Lp.ext
    filter_upwards [heSections Fclass, hFclassSections, hprofileSections,
      hprofileMem.coeFn_toLp] with t he hFsec hprofsec hprofileRep
    rw [hprofileRep]
    apply Lp.ext
    filter_upwards [he, hFsec, hprofsec] with x h1 h2 h3
    exact h1.trans (h2.trans h3.symm)
  have hFclassNorm :
      (eLpNorm F p.dual.q μst).toReal = ‖Fclass‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hFmem.coeFn_toLp]
  have hprofileClassNorm :
      (eLpNorm Fprofile p.dual.q μt).toReal = ‖profileClass‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hprofileMem.coeFn_toLp]
  have hprofileFNorm :
      (eLpNorm Fprofile p.dual.q μt).toReal =
        (eLpNorm F p.dual.q μst).toReal := by
    calc
      _ = ‖profileClass‖ := hprofileClassNorm
      _ = ‖e Fclass‖ := congrArg norm hclassEq.symm
      _ = ‖Fclass‖ := e.norm_map Fclass
      _ = _ := hFclassNorm.symm
  have hFbound' : (eLpNorm F p.dual.q μst).toReal ≤
      C * ((eLpNorm a p.q μst).toReal ^ (p.val - 1) +
        (eLpNorm Z p.q μt).toReal ^ (p.val - 1)) := by
    simpa only [C, rho] using hFbound
  have hprofileBound : (eLpNorm Fprofile p.dual.q μt).toReal ≤
      C * ((eLpNorm a p.q μst).toReal ^ (p.val - 1) +
        (eLpNorm Z p.q μt).toReal ^ (p.val - 1)) := hprofileFNorm.trans_le hFbound'
  have hBbound : (eLpNorm B p.dual.q μt).toReal ≤
      C * ((eLpNorm a p.q μst).toReal ^ (p.val - 1) +
        (eLpNorm Z p.q μt).toReal ^ (p.val - 1)) := hBaverage.trans hprofileBound
  refine ⟨Fprofile, hprofileSM, hprofileMem, hprofileSections, hFsm, hBmem,
    ⟨?_, ?_, ?_⟩⟩
  · simpa [μst, μt, B, Q, Z] using hBbound
  · simpa [μst, μt, F, Z] using hFbound'
  · simpa [μt] using hprofileBound

end PParabolic.Existence.Internal.Replacement
