/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.Analysis.SmoothApproximation.SpatialSectionsNorm
public import PParabolic.Obstacle.Penalty.DensityMeasures
import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.InitialStrip
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonFutureGradientIdentities
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceGraphGradientBound
public import PParabolic.GeneralReference.HasZeroReferenceValues
import PParabolic.Obstacle.Penalty.Sufficiency.ZeroTraceHorizonGluing
import PParabolic.Equation.Weak.RawCoherentAdapters

import PParabolic.GeneralReference.Continuation.ZeroReferenceValues

/-! Proof-specific global energy and initial-trace estimates for the selected penalty family. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate

/-- One fixed
penalty family has globally bounded gradient energy, global value and gradient
Lp membership, a single glued zero-trace profile, and the averaged initial
condition supplied by the initial zero strip. (manuscript, `lem:penalty`) -/
theorem energy_global {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpW : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψm : Measurable ψ)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hψcompact : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ D.carrier ×ˢ Ioi b) :
    ∃ hp : PParabolic.IsEnergyExponent n p,
      ∃ paths : ∀ _j T, b < T →
        PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T,
      ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      ∃ f : ℕ → PParabolic.Space n × ℝ → ℝ,
      ∃ M : ℕ → ℝ,
      ∃ B : ℝ,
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
        (∀ j, AEStronglyMeasurable (u j) (volume.restrict (D.carrier ×ˢ Ioi b))) ∧
        (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
        (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (D.carrier ×ˢ Ioi b) (u j) (G j)) ∧
        (∀ j T (_hT : b < T),
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T (u j) (G j)) ∧
        (∀ j z, z ∉ D.carrier ×ˢ Ioi b → u j z = 0) ∧
        f = (fun j y => ((j + 1 : ℕ) : ℝ) * max (ψ y - u j y) 0) ∧
        M = (fun j => ∫ y, f j y ∂volume.restrict (D.carrier ×ˢ Ioi b)) ∧
        (∀ j, (∀ y, 0 ≤ f j y) ∧ tsupport (f j) ⊆ tsupport ψ ∧
          (∀ y, f j y ≤ ((j + 1 : ℕ) : ℝ) * ψ y) ∧
          Integrable (f j) (volume.restrict (D.carrier ×ˢ Ioi b))) ∧
        (∀ j, 0 ≤ M j) ∧
        0 ≤ B ∧ (∀ j, M j ≤ B) ∧
        (∀ j T (hT : b < T),
          ‖paths j T hT (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 / 2 +
            (∫ τ, ∫ x, ‖G j (x, τ.val)‖ ^ p.val
              ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier
              ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
                (PParabolic.FunctionSpaces.Evolution.initialTime hT)
                (PParabolic.FunctionSpaces.Evolution.terminalTime hT)) ≤ a * M j) ∧
        (∃ b₀ : ℝ, b < b₀ ∧ ∀ j,
          ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioo b b₀), u j y = 0) ∧
        (∀ j, Integrable (fun y => ‖G j y‖ ^ p.val)
            (volume.restrict (D.carrier ×ˢ Ioi b)) ∧
          (∫ y in D.carrier ×ˢ Ioi b, ‖G j y‖ ^ p.val) ≤ a * M j ∧
          (∫ y in D.carrier ×ˢ Ioi b, ‖G j y‖ ^ p.val) ≤ a * B ∧
          MemLp (u j) p.q (volume.restrict (D.carrier ×ˢ Ioi b)) ∧
          MemLp (G j) p.q (volume.restrict (D.carrier ×ˢ Ioi b)) ∧
          PParabolic.GeneralReference.HasZeroReferenceValues p D b (u j)) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioi b
  obtain ⟨hp, paths, u, G, f, M, hfamily, hrest⟩ :=
    PParabolic.Obstacle.Penalty.penalty_mass_le_of_fixed_cutoff hn p hpW D b a ha ψ hψm
      hψbounds hψcompact hψsupport
  rcases hfamily with
    ⟨hsolve, hunique, hcompat, hsections, huMeas, huBounds, hGcoh,
      henergyOn, huOutside⟩
  rcases hrest with ⟨hfdef, hMdef, hfprops, hMnonneg, henergyBound, hcut⟩
  rcases hcut with
    ⟨_T, _hT, _χ, _ξ, _θ, B, _hχdef, _hχsmooth, _hχcompact, _hχsupport,
      _hχrange, _hχone, _hξsmooth, _hξcompact, _hξsupport, _hξrange,
      _hθsmooth, _hθcompact, _hθsupport, _hθrange, _hmassCut, _hBdef,
      hBnonneg, hBbound⟩
  obtain ⟨b₀, hb₀, hstrip⟩ := PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate.initial_strip
    hn p hpW D b a ha ψ hψm hψbounds hψcompact hψsupport hp paths u hsolve hsections huMeas
  have hnz : NeZero n := ⟨by omega⟩
  obtain ⟨C, hCnonneg, hCbound⟩ :=
    @PParabolic.FunctionSpaces.ZeroTraceClass.exists_graph_gradient_bound n hnz p
      D.carrier D.geometry.1 D.geometry.2.2.1
  have hΩmeas : MeasurableSet Ω := (D.geometry.1.prod isOpen_Ioi).measurableSet
  have hΩmeasure : (volume.restrict D.carrier).prod (volume.restrict (Ioi b)) =
      volume.restrict Ω := by
    dsimp [Ω]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have henergyGlobal (j : ℕ) :
      Integrable (fun y => ‖G j y‖ ^ p.val) (volume.restrict Ω) ∧
      (∫ y in Ω, ‖G j y‖ ^ p.val) ≤ a * M j := by
    have hfinite (T : ℝ) (hT : b < T) :
        Integrable (fun y => ‖G j y‖ ^ p.val)
          (volume.restrict (D.carrier ×ˢ Ioo b T)) ∧
        (∫ y in D.carrier ×ˢ Ioo b T, ‖G j y‖ ^ p.val) ≤ a * M j := by
      let hE := henergyOn j T hT
      have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T =
          volume.restrict (D.carrier ×ˢ Ioo b T) := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
          Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hGmemST : MemLp
          (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
            G j (y.1, y.2.val)) p.q
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) := by
        exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).mpr
          hE.gradient_memLp
      have hGintST : Integrable
          (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
            ‖G j (y.1, y.2.val)‖ ^ p.val)
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) := by
        simpa only [PParabolic.Exponent.q_toReal] using
          hGmemST.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
      have hGint : Integrable (fun y => ‖G j y‖ ^ p.val)
          (volume.restrict (D.carrier ×ˢ Ioo b T)) := by
        simpa only [hμ, PParabolic.Exponent.q_toReal] using hE.gradient_memLp.integrable_norm_rpow
          p.q_ne_zero p.q_lt_top.ne
      have hfull : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Evolution.initialTime hT)
          (PParabolic.FunctionSpaces.Evolution.terminalTime hT) =
          PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        have hset : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice
            (PParabolic.FunctionSpaces.Evolution.initialTime hT)
            (PParabolic.FunctionSpaces.Evolution.terminalTime hT) = Set.univ := by
          ext τ
          simp only [PParabolic.FunctionSpaces.Internal.Evolution.timeSlice,
            Set.mem_ofPred_eq, Set.mem_univ,
            PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val,
            PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val]
          constructor
          · intro _
            trivial
          · intro _
            exact ⟨τ.property.1, τ.property.2.le⟩
        unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        rw [hset, Measure.restrict_univ]
      have hiterEq :
          (∫ τ, ∫ x, ‖G j (x, τ.val)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
              (PParabolic.FunctionSpaces.Evolution.initialTime hT)
              (PParabolic.FunctionSpaces.Evolution.terminalTime hT)) =
          ∫ y in D.carrier ×ˢ Ioo b T, ‖G j y‖ ^ p.val := by
        calc
          _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
              ‖G j (y.1, y.2.val)‖ ^ p.val
                ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T := by
              rw [hfull]
              simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using
                (integral_prod_symm _ hGintST).symm
          _ = ∫ y, ‖G j y‖ ^ p.val
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T :=
              PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
                D.carrier b T (fun y => ‖G j y‖ ^ p.val)
          _ = ∫ y in D.carrier ×ˢ Ioo b T, ‖G j y‖ ^ p.val := by rw [hμ]
      have hiterBound :
          (∫ τ, ∫ x, ‖G j (x, τ.val)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
              (PParabolic.FunctionSpaces.Evolution.initialTime hT)
              (PParabolic.FunctionSpaces.Evolution.terminalTime hT)) ≤ a * M j := by
        have hterm : 0 ≤
            ‖paths j T hT (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 / 2 :=
          div_nonneg (sq_nonneg _) (by norm_num)
        linarith [henergyBound j T hT]
      refine ⟨hGint, ?_⟩
      rw [← hiterEq]
      exact hiterBound
    have hC : 0 ≤ a * M j := mul_nonneg ha (hMnonneg j)
    exact PParabolic.GeneralReference.integral_gradient_le_of_horizon_bounds p D.geometry.1 b (a * M j) hC (G j)
      (hGcoh j).1 hfinite
  have hGmem (j : ℕ) : MemLp (G j) p.q (volume.restrict Ω) := by
    apply (integrable_norm_rpow_iff (hGcoh j).1 p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [PParabolic.Exponent.q_toReal] using (henergyGlobal j).1
  let K (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal C * eLpNorm (G j) p.q (volume.restrict Ω)
  have hK (j : ℕ) : K j < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hGmem j).eLpNorm_lt_top
  have hprofiles (j : ℕ) : ∀ T : ℝ, b < T →
      ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1,
        MemLp w p.q (volume.restrict (Ioo b T)) ∧
        eLpNorm w p.q (volume.restrict (Ioo b T)) ≤ K j ∧
        ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D.carrier]
            fun x => u j (x,t) := by
    intro T hT
    rcases hsolve j T hT with ⟨_hinit, z, _d, hw⟩
    let classMap :=
      (PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
        (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)).toContinuousLinearMap
    let wT : PParabolic.FunctionSpaces.Evolution.Time b T →
        PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1 := fun t => classMap (z t)
    let w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1 :=
      Function.extend Subtype.val wT (fun _ => 0)
    have hwe (t : PParabolic.FunctionSpaces.Evolution.Time b T) : w t.val = wT t :=
      Subtype.val_injective.extend_apply _ _ t
    have hwclass : MemLp wT p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      classMap.comp_memLp' hw.1
    have hwMem : MemLp w p.q (volume.restrict (Ioo b T)) := by
      apply (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff).mp
      exact hwclass.ae_eq (Eventually.of_forall fun t => (hwe t).symm)
    have hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
        (D.carrier ×ˢ Ioo b T) (u j) (G j) := by
      have hrawΩ := PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy
        (huMeas j) (hGcoh j)
      have hQΩ : D.carrier ×ˢ Ioo b T ⊆ Ω := fun _ hz => ⟨hz.1, hz.2.1⟩
      refine ⟨(hrawΩ.1).mono_measure (Measure.restrict_mono_set volume hQΩ),
        (hrawΩ.2.1).mono_measure (Measure.restrict_mono_set volume hQΩ), ?_⟩
      intro U hU hUc s t hst hsub
      exact hrawΩ.2.2 U hU hUc s t hst (hsub.trans hQΩ)
    have hwval : ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D.carrier]
          fun x => u j (x,t) := by
      rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff]
      filter_upwards [hw.2.2.1, hsections j T hT] with t hvalue hslice
      rw [hwe t]
      change ((z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D.carrier] _
      have hval := PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (z t)
      have hvalPath := congrArg
        (fun v : PParabolic.FunctionSpaces.ValueLp D.carrier =>
          (v : PParabolic.Space n → ℝ)) hvalue
      filter_upwards [hval, hslice] with x hx hy
      exact hx.symm.trans ((congrFun hvalPath x).trans hy.symm)
    obtain ⟨_, hgrad⟩ :=
      PParabolic.Capacity.Internal.Necessity.zeroTrace_profile_matches_raw_gradient
        p D.geometry.1 D.geometry.2.2.1 (u j) (G j) hraw w hwMem hwval
    let ν : Measure ℝ := volume.restrict (Ioo b T)
    let Gclass : ℝ → Lp (PParabolic.HilbertVec n) p.q
        (volume.restrict D.carrier) := fun t => (w t).val.snd
    have hμν : (volume.restrict D.carrier).prod ν =
        volume.restrict (D.carrier ×ˢ Ioo b T) := by
      dsimp [ν]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hGmeasQ : AEStronglyMeasurable (G j)
        ((volume.restrict D.carrier).prod ν) := by
      rw [hμν]
      exact (hGcoh j).1.mono_measure
        (Measure.restrict_mono_set volume (fun _ hz => ⟨hz.1, hz.2.1⟩))
    have hnormEq : eLpNorm (G j) p.q
        ((volume.restrict D.carrier).prod ν) = eLpNorm Gclass p.q ν :=
      PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections p.q_lt_top.ne
        hGmeasQ Gclass hgrad
    have hbound : eLpNorm w p.q ν ≤ ENNReal.ofReal C * eLpNorm Gclass p.q ν := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hwMem.aestronglyMeasurable _ p.q
      exact Eventually.of_forall fun t => hCbound (w t)
    refine ⟨w, hwMem, ?_, hwval⟩
    calc
      _ ≤ ENNReal.ofReal C * eLpNorm Gclass p.q ν := hbound
      _ = ENNReal.ofReal C * eLpNorm (G j) p.q
            ((volume.restrict D.carrier).prod ν) := by rw [hnormEq]
      _ ≤ K j := by
        have hmono : eLpNorm (G j) p.q
              ((volume.restrict D.carrier).prod ν) ≤
            eLpNorm (G j) p.q (volume.restrict Ω) := by
          rw [hμν]
          exact eLpNorm_mono_measure (p := p.q) (G j)
            (Measure.restrict_mono_set volume
              (fun _ hz => ⟨hz.1, hz.2.1⟩))
        exact mul_le_mul_right hmono (ENNReal.ofReal C)
  have hprofile : ∀ j, ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1,
      MemLp w p.q (volume.restrict (Ioi b)) ∧
      ∀ᵐ t ∂volume.restrict (Ioi b),
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D.carrier]
          fun x => u j (x,t) := by
    intro j
    exact PParabolic.Obstacle.Internal.Sufficiency.Penalization.zeroTrace_global_of_uniform_horizon_profiles
      p D.carrier D.geometry.1 b (u j) (K j) (hK j) (hprofiles j)
  choose w hw hval using hprofile
  let firstMap : PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1 →L[ℝ]
      Lp ℝ p.q (volume.restrict D.carrier) :=
    (WithLp.fstL p.q ℝ (Lp ℝ p.q (volume.restrict D.carrier))
      (Lp (PParabolic.HilbertVec n) p.q (volume.restrict D.carrier))).comp
      (PParabolic.FunctionSpaces.zeroTraceGraph p D.geometry.1).subtypeL
  have huMem (j : ℕ) : MemLp (u j) p.q (volume.restrict Ω) := by
    have hwfirst : MemLp (fun t : ℝ => firstMap (w j t)) p.q
        (volume.restrict (Ioi b)) := firstMap.comp_memLp' (hw j)
    have hfirstEq : (fun t : ℝ => firstMap (w j t)) =
        fun t => (w j t).val.fst := by
      funext t
      rfl
    have hwfirst' : MemLp (fun t : ℝ => (w j t).val.fst) p.q
        (volume.restrict (Ioi b)) := by rw [← hfirstEq]; exact hwfirst
    have hmeasProd : AEStronglyMeasurable (u j)
        ((volume.restrict D.carrier).prod (volume.restrict (Ioi b))) := by
      rw [hΩmeasure]
      exact huMeas j
    have hnormEq : eLpNorm (u j) p.q
        ((volume.restrict D.carrier).prod (volume.restrict (Ioi b))) =
        eLpNorm (fun t : ℝ => (w j t).val.fst) p.q (volume.restrict (Ioi b)) :=
      PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections p.q_lt_top.ne
        hmeasProd (fun t => (w j t).val.fst) (hval j)
    apply (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
    rw [← hΩmeasure]
    rw [hnormEq]
    exact hwfirst'.eLpNorm_lt_top
  have hstripAverage (j : ℕ) :
      Tendsto (fun δ : ℝ => (ENNReal.ofReal δ)⁻¹ *
        ∫⁻ t in Ioo b (b + δ), ∫⁻ x in D.carrier,
          ENNReal.ofReal ((u j (x,t))^2))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) :=
    PParabolic.GeneralReference.tendsto_initial_average_of_zero_initial_path D.carrier b b₀ hb₀ (u j) (hstrip j)
  refine ⟨hp, paths, u, G, f, M, B, hsolve, hunique, hcompat, hsections, huMeas,
    huBounds, hGcoh, henergyOn, huOutside, hfdef, hMdef, hfprops, hMnonneg,
    hBnonneg, hBbound, henergyBound, ⟨b₀, hb₀, hstrip⟩, ?_⟩
  intro j
  have henergy := henergyGlobal j
  have hmassBound : a * M j ≤ a * B := mul_le_mul_of_nonneg_left (hBbound j) ha
  refine ⟨henergy.1, henergy.2, henergy.2.trans hmassBound, huMem j, hGmem j, ?_⟩
  exact ⟨huMeas j, ⟨w j, hw j, hval j⟩, hstripAverage j⟩

end PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate
end
