/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.WeakMajorantCappedTerminal
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty


public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open Wiener.LocalEnergy.Weak
open Wiener.Evolution.Penalty
open scoped ENNReal Topology ContDiff

namespace Wiener.Evolution.Penalty

/-- The original positive-part test inequality follows from the genuine
fixed-cap terminal inequalities by passing through natural caps. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.weakMajorant_cappedSteklov_positivePart_test
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T : ℝ) (hbt : b < T)
    (M : ℝ) (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (hu0 : u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0)
    (zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u zu du)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hv : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) v)
    (hve : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G)
    (hv0 : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), 0 ≤ v z)
    (zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho) (hzv : MemLp zv p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hzvs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((zv t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => v (x,t.val)) ∧
      ((zv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => G (x,t.val))) :
    let w := fun t => PParabolic.Existence.Internal.Replacement.Order.lowerTest (zv t) (-zu t)
    let dissipation := fun t => ∫ x, inner ℝ
      (PParabolic.Equation.pFlux p ((zu t).gradientLp x)-PParabolic.Equation.pFlux p ((zv t).val.snd x))
      ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D
    let load := fun t => ∫ x, g x t (u.interior t x)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D
    Integrable dissipation (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable load (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (1/2 : ℝ)*‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)‖^2 +
        (∫ τ, dissipation τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ≤
        ∫ τ, load τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
  dsimp only
  let w := fun t => PParabolic.Existence.Internal.Replacement.Order.lowerTest (zv t) (-zu t)
  let dissipation := fun t => ∫ x, inner ℝ
    (PParabolic.Equation.pFlux p ((zu t).gradientLp x)-PParabolic.Equation.pFlux p ((zv t).val.snd x))
    ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D
  let load := fun t => ∫ x, g x t (u.interior t x)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x)
    ∂PParabolic.FunctionSpaces.spatialMeasure D
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.Existence.Internal.Replacement.Order.memLp_lowerTest hzv hu.1.neg
  have hDiss : Integrable dissipation (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_flux_pairing_integrable
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zu t)) zv w
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap.comp_memLp' hu.1) hzv hw
  have hLoadData := PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_load_pairing_integrable hp hg hu zv hzv
  have hLoad : Integrable load (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hLoadData.1
  let E := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) =>
    ∫ x, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ((j:ℝ)+1) ((w t).scalarLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D
  let A := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) =>
    ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zu t).gradientLp x)-PParabolic.Equation.pFlux p ((zv t).val.snd x))
      (if 0 < (w t).scalarLp x ∧ (w t).scalarLp x ≤ (j:ℝ)+1
        then (w t).gradientLp x else 0) ∂PParabolic.FunctionSpaces.spatialMeasure D
  let L := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) =>
    ∫ x, g x t (u.interior t x)*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ((j:ℝ)+1) ((w t).scalarLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D
  have hterminal (j : ℕ) :
      Integrable (E j) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ Integrable (A j) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      Integrable (L j) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        E j t + (∫ τ, A j τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ≤
          ∫ τ, L j τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
    have h := PParabolic.Obstacle.Internal.Evolution.Penalty.weakMajorant_capped_terminal_energy hn p D ho hb hp b T hbt M g hg
      u hu0 zu du hu v G hv hve hv0 zv hzv hzvs ((j:ℝ)+1) (by positivity)
    simpa only [E,A,L,w] using h
  have hterminalAll : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ j : ℕ,
      E j t + (∫ τ, A j τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ≤
        ∫ τ, L j τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
    apply ae_all_iff.mpr
    intro j
    exact (hterminal j).2.2.2
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := Measure.prod_restrict D (Ioo b T)
  have hv0C : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ v z := by
    rw [hmeasure]
    exact hv0
  have hv0S := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hv0C)
  have h0s : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (zv t).val.fst x := by
    filter_upwards [hzvs,hv0S] with t hs ht
    filter_upwards [hs.1,ht] with x hx h
    rw [hx]
    exact h
  have hApoint : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      Tendsto (fun j : ℕ => A j τ) atTop (𝓝 (dissipation τ)) ∧
        ∀ j : ℕ, ‖A j τ‖ ≤ dissipation τ := by
    filter_upwards [h0s] with τ h0
    have htestτ := PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_positivePart_test hp (zu τ) (zv τ) h0
    dsimp only at htestτ
    let μ : Measure (PParabolic.Space n) := PParabolic.FunctionSpaces.spatialMeasure D
    let s : PParabolic.Space n → ℝ := fun x => (w τ).scalarLp x
    let d : PParabolic.Space n → ℝ := fun x => inner ℝ
      (PParabolic.Equation.pFlux p ((zu τ).gradientLp x)-PParabolic.Equation.pFlux p ((zv τ).val.snd x))
      ((w τ).gradientLp x)
    let dcap : ℕ → PParabolic.Space n → ℝ := fun j x =>
      if 0 < s x ∧ s x ≤ (j:ℝ)+1 then d x else 0
    have hsval : ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w τ)) hp) : PParabolic.Space n → ℝ) =ᵐ[μ] s :=
      (w τ).toValueLp_ae hp
    have hrel : s =ᵐ[μ] (fun x => max
        ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (zu τ)) hp x)-(zv τ).val.fst x) 0) := hsval.symm.trans htestτ.2.1
    have hgrad := htestτ.2.2.1
    have hdu : MemLp ((zu τ).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) p.q μ :=
      Lp.memLp (zu τ).gradientLp
    have hdv : MemLp ((zv τ).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) p.q μ :=
      Lp.memLp (zv τ).val.snd
    have hdw : MemLp ((w τ).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) p.q μ :=
      Lp.memLp (w τ).gradientLp
    have hd₁ := PParabolic.Equation.Internal.integrable_pFlux_inner p hdu hdw
    have hd₂ := PParabolic.Equation.Internal.integrable_pFlux_inner p hdv hdw
    have hd : Integrable d μ := by
      have hh : Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p ((zu τ).gradientLp x))
          ((w τ).gradientLp x) - inner ℝ (PParabolic.Equation.pFlux p ((zv τ).val.snd x))
          ((w τ).gradientLp x)) μ := hd₁.sub hd₂
      apply hh.congr
      filter_upwards with x
      simp [d, inner_sub_left]
    have hdnonneg : ∀ᵐ x ∂μ, 0 ≤ d x := by
      filter_upwards [hgrad] with x hx
      change 0 ≤ inner ℝ _ ((w τ).gradientLp x)
      rw [hx]
      exact PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_flux_pairing_nonneg p
        ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (zu τ)) hp x)) ((zv τ).val.fst x)
        ((zu τ).gradientLp x) ((zv τ).val.snd x)
    have hmask (j : ℕ) : NullMeasurableSet
        {x : PParabolic.Space n | 0 < s x ∧ s x ≤ (j:ℝ)+1} μ := by
      exact (nullMeasurableSet_lt aemeasurable_const
          (Lp.aestronglyMeasurable (w τ).scalarLp).aemeasurable).inter
        (nullMeasurableSet_le (Lp.aestronglyMeasurable (w τ).scalarLp).aemeasurable
          aemeasurable_const)
    have hdcapMeas (j : ℕ) : AEStronglyMeasurable (dcap j) μ := by
      apply (hd.1.indicator₀ (hmask j)).congr
      filter_upwards with x
      by_cases hx : 0 < s x ∧ s x ≤ (j:ℝ)+1
      · rw [Set.indicator_of_mem (s := {y : PParabolic.Space n | 0 < s y ∧ s y ≤ (j:ℝ)+1})
          (a := x) hx d]
        simp [dcap,hx]
      · rw [Set.indicator_of_notMem (s := {y : PParabolic.Space n | 0 < s y ∧ s y ≤ (j:ℝ)+1})
          (a := x) hx d]
        simp [dcap,hx]
    have hdcapInt (j : ℕ) : Integrable (dcap j) μ := by
      apply hd.mono' (hdcapMeas j)
      filter_upwards [hdnonneg] with x hdx
      by_cases hx : 0 < s x ∧ s x ≤ (j:ℝ)+1
      · change ‖(if 0 < s x ∧ s x ≤ (j:ℝ)+1 then d x else 0)‖ ≤ d x
        rw [if_pos hx, Real.norm_eq_abs, abs_of_nonneg hdx]
      · simp [dcap,hx]
        exact hdx
    have hdcapMono : ∀ᵐ x ∂μ, Monotone (fun j => dcap j x) := by
      filter_upwards [hdnonneg] with x hdx i j hij
      by_cases hi : 0 < s x ∧ s x ≤ (i:ℝ)+1
      · have hij' : (i:ℝ)+1 ≤ (j:ℝ)+1 := by
          have hn : i+1 ≤ j+1 := Nat.add_le_add_right hij 1
          exact_mod_cast hn
        have hj : 0 < s x ∧ s x ≤ (j:ℝ)+1 := ⟨hi.1,hi.2.trans hij'⟩
        simp [dcap,hi,hj]
      · by_cases hj : 0 < s x ∧ s x ≤ (j:ℝ)+1
        · have hilt : ¬ s x ≤ (i:ℝ)+1 := by
            intro hle
            exact hi ⟨hj.1,hle⟩
          simp [dcap,hj,hilt,hdx]
        · simp [dcap,hi,hj]
    have hdcapLimit : ∀ᵐ x ∂μ, Tendsto (fun j => dcap j x) atTop (𝓝 (d x)) := by
      filter_upwards [hgrad,hrel] with x hxgrad hxrel
      by_cases hx : 0 < (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (zu τ)) hp x)-(zv τ).val.fst x
      · have hspos : 0 < s x := by rw [hxrel,max_eq_left hx.le]; exact hx
        have hlarge : ∀ᶠ j : ℕ in atTop, s x ≤ (j:ℝ)+1 := by
          filter_upwards [((tendsto_natCast_atTop_atTop :
            Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop).eventually
              (eventually_gt_atTop (s x)))] with j hj
          linarith
        apply tendsto_const_nhds.congr'
        filter_upwards [hlarge] with j hj
        simp [dcap,hspos,hj]
      · have hgradzero : (w τ).gradientLp x = 0 := by
          rw [hxgrad]
          simp [hx]
        have hdzero : d x = 0 := by simp [d,hgradzero]
        apply tendsto_const_nhds.congr'
        filter_upwards with j
        simp [dcap,hdzero]
    have hAtend := integral_tendsto_of_tendsto_of_monotone hdcapInt hd
      hdcapMono hdcapLimit
    have hAeq (j : ℕ) : A j τ = ∫ x, dcap j x ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        by_cases hx : 0 < s x ∧ s x ≤ (j:ℝ)+1 <;> simp [dcap,d,s,hx]
    have hdissEq : dissipation τ = ∫ x, d x ∂μ := by rfl
    have hAseq : Tendsto (fun j : ℕ => A ((j:ℝ)) τ) atTop (𝓝 (dissipation τ)) := by
      have hseq := Tendsto.congr'
        (Filter.Eventually.of_forall fun j : ℕ => (hAeq j).symm) hAtend
      simpa only [hdissEq] using hseq
    have hAupper (j : ℕ) : A j τ ≤ dissipation τ := by
      rw [hAeq j,hdissEq]
      apply integral_mono_ae (hdcapInt j) hd
      filter_upwards [hdnonneg] with x hdx
      by_cases hx : 0 < s x ∧ s x ≤ (j:ℝ)+1 <;> simp [dcap,hx,hdx]
    have hAnonneg (j : ℕ) : 0 ≤ A j τ := by
      rw [hAeq j]
      exact integral_nonneg_of_ae (hdnonneg.mono fun x hx => by
        by_cases hcond : 0 < s x ∧ s x ≤ (j:ℝ)+1 <;> simp [dcap,hcond,hx])
    refine ⟨hAseq,?_⟩
    intro j
    rw [Real.norm_eq_abs,abs_of_nonneg (hAnonneg j)]
    exact hAupper j
  have hreactionMem := (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_time_reaction_memLp (hg := hg) u zu hu.1)
  have hreactionCond := (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_time_scalar_conditions (hg := hg) hb)
  let μ : Measure (PParabolic.Space n) := PParabolic.FunctionSpaces.spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : NeZero n := ⟨by omega⟩
  obtain ⟨C,hC,hPoincare⟩ :=
    PParabolic.FunctionSpaces.ZeroTraceClass.exists_value_poincare_constant p ho hb
  have hWNormInt : Integrable (fun τ => ‖w τ‖) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hw.norm.integrable p.q_one_lt.le
  have hPvalue (τ : PParabolic.FunctionSpaces.Evolution.Time b T) : ‖(w τ).scalarLp‖ ≤ C * ‖w τ‖ := by
    simpa [PParabolic.FunctionSpaces.DirichletSpace.scalarLp, PParabolic.FunctionSpaces.vNorm] using hPoincare (w τ).toClass
  let cμ : ℝ := (μ.real Set.univ) ^ (1 / p.conjugate)
  let K : ℝ := |M| * cμ * C
  have hHolder (τ : PParabolic.FunctionSpaces.Evolution.Time b T) :
      (∫ x, |(w τ).scalarLp x| ∂μ) ≤ ‖(w τ).scalarLp‖ * cμ := by
    have hsMem : MemLp (fun x => |(w τ).scalarLp x|) p.q μ :=
      (Lp.memLp (w τ).scalarLp).abs
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
      (μ := μ) p.real_holder_conjugate
      (f := fun x => |(w τ).scalarLp x|) (g := fun _ : PParabolic.Space n => (1 : ℝ))
      (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun _ => zero_le_one)
      hsMem (memLp_const 1)
    have hnormPower := PParabolic.Analysis.Internal.lp_norm_rpow_integral p (w τ).scalarLp
    simp only [Real.norm_eq_abs] at hnormPower
    have hfirst :
        (∫ x, |(w τ).scalarLp x| ^ p.val ∂μ) ^ (1 / p.val) =
          ‖(w τ).scalarLp‖ := by
      rw [← hnormPower]
      simpa only [one_div] using Real.rpow_rpow_inv (norm_nonneg _) p.pos.ne'
    have hsecond :
        (∫ _ : PParabolic.Space n, (1 : ℝ) ^ p.conjugate ∂μ) ^ (1 / p.conjugate) = cμ := by
      simp [cμ, measureReal_def]
    calc
      (∫ x, |(w τ).scalarLp x| ∂μ) =
          ∫ x, |(w τ).scalarLp x| * (1 : ℝ) ∂μ := by simp
      _ ≤ (∫ x, |(w τ).scalarLp x| ^ p.val ∂μ) ^ (1 / p.val) *
          (∫ _ : PParabolic.Space n, (1 : ℝ) ^ p.conjugate ∂μ) ^ (1 / p.conjugate) := hholder
      _ = _ := by rw [hfirst,hsecond]
  have hLpointTime : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      Tendsto (fun j : ℕ => L j τ) atTop (𝓝 (load τ)) := by
    filter_upwards [h0s,hLoadData.2,hreactionMem] with τ h0 hbase hgm
    have htestτ := PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_positivePart_test hp (zu τ) (zv τ) h0
    dsimp only at htestτ
    let s : PParabolic.Space n → ℝ := (w τ).scalarLp
    have hsval : ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w τ)) hp) : PParabolic.Space n → ℝ) =ᵐ[μ] s :=
      (w τ).toValueLp_ae hp
    have hsnonneg : ∀ᵐ x ∂μ, 0 ≤ s x := htestτ.2.2.2.1
    have hcapMeas (j : ℕ) : AEStronglyMeasurable
        (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ((j:ℝ)+1) (s x)) μ :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz ((j:ℝ)+1)).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (w τ).scalarLp)
    have hmeas (j : ℕ) : AEStronglyMeasurable
        (fun x => g x τ (u.interior τ x) * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ((j:ℝ)+1) (s x)) μ :=
      hgm.aestronglyMeasurable.mul (hcapMeas j)
    have hpoint : ∀ᵐ x ∂μ, Tendsto
        (fun j : ℕ => g x τ (u.interior τ x) *
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ((j:ℝ)+1) (s x)) atTop
        (𝓝 (g x τ (u.interior τ x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w τ)) hp x))) := by
      filter_upwards [hsnonneg,hsval] with x hs hxval
      have hlarge : ∀ᶠ j : ℕ in atTop, s x ≤ (j:ℝ)+1 := by
        filter_upwards [((tendsto_natCast_atTop_atTop :
          Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop).eventually
            (eventually_gt_atTop (s x)))] with j hj
        linarith
      apply tendsto_const_nhds.congr'
      filter_upwards [hlarge] with j hj
      simp [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_eq_left hs,min_eq_right hj,hxval]
    have hdom (j : ℕ) : ∀ᵐ x ∂μ,
        ‖g x τ (u.interior τ x) * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ((j:ℝ)+1) (s x)‖ ≤
          ‖g x τ (u.interior τ x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w τ)) hp x)‖ := by
      filter_upwards [hsnonneg,hsval] with x hs hxval
      have hcap : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ((j:ℝ)+1) (s x) ∧
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ((j:ℝ)+1) (s x) ≤ s x := by
        simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_eq_left hs]
        exact ⟨le_min (by positivity) hs,min_le_right _ _⟩
      rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs,abs_mul,hxval,
        abs_of_nonneg hcap.1,abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left hcap.2 (abs_nonneg _)
    have hconv := tendsto_integral_of_dominated_convergence
      (fun x => ‖g x τ (u.interior τ x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w τ)) hp x)‖)
      hmeas hbase.norm hdom hpoint
    simpa [L,load,μ,s,w] using hconv
  have hLdomTime : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ j : ℕ,
      ‖L j τ‖ ≤ K * ‖w τ‖ := by
    filter_upwards [h0s,hLoadData.2,hreactionMem,hreactionCond] with
      τ h0 hbase hgm hcond
    have htestτ := PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_positivePart_test hp (zu τ) (zv τ) h0
    dsimp only at htestτ
    let s : PParabolic.Space n → ℝ := (w τ).scalarLp
    have hsval : ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w τ)) hp) : PParabolic.Space n → ℝ) =ᵐ[μ] s :=
      (w τ).toValueLp_ae hp
    have hsnonneg : ∀ᵐ x ∂μ, 0 ≤ s x := htestτ.2.2.2.1
    have hbaseInt : Integrable
        (fun x => g x τ (u.interior τ x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w τ)) hp x)) μ := hbase
    have hbaseScalarInt : Integrable (fun x => |s x|) μ :=
      (Lp.memLp (w τ).scalarLp).abs.integrable p.q_one_lt.le
    have hdomInt : Integrable (fun x => |M| * |s x|) μ := by
      simpa only [mul_comm] using hbaseScalarInt.const_mul |M|
    have hcapMeas (j : ℕ) : AEStronglyMeasurable
        (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ((j:ℝ)+1) (s x)) μ :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz ((j:ℝ)+1)).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (w τ).scalarLp)
    have hmeas (j : ℕ) : AEStronglyMeasurable
        (fun x => g x τ (u.interior τ x) * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ((j:ℝ)+1) (s x)) μ :=
      hgm.aestronglyMeasurable.mul (hcapMeas j)
    have hbaseDom (j : ℕ) : ∀ᵐ x ∂μ,
        ‖g x τ (u.interior τ x) * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ((j:ℝ)+1) (s x)‖ ≤
          ‖g x τ (u.interior τ x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w τ)) hp x)‖ := by
      filter_upwards [hsnonneg,hsval] with x hs hxval
      have hcap : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ((j:ℝ)+1) (s x) ∧
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ((j:ℝ)+1) (s x) ≤ s x := by
        simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_eq_left hs]
        exact ⟨le_min (by positivity) hs,min_le_right _ _⟩
      rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs,abs_mul,hxval,
        abs_of_nonneg hcap.1,abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left hcap.2 (abs_nonneg _)
    have hspaceInt (j : ℕ) : Integrable
        (fun x => g x τ (u.interior τ x) * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ((j:ℝ)+1) (s x)) μ := by
      apply hbaseInt.norm.mono' (hmeas j)
      exact hbaseDom j
    have hcapDom (j : ℕ) : ∀ᵐ x ∂μ,
        ‖g x τ (u.interior τ x) * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ((j:ℝ)+1) (s x)‖ ≤
          |M| * |s x| := by
      filter_upwards [hsnonneg,hcond] with x hs hx
      have hbound : |g x τ (u.interior τ x)| ≤ |M| :=
        ((hx.2.1 (u.interior τ x)).trans (le_abs_self M))
      have hcap : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ((j:ℝ)+1) (s x) ∧
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ((j:ℝ)+1) (s x) ≤ s x := by
        simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_eq_left hs]
        exact ⟨le_min (by positivity) hs,min_le_right _ _⟩
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hcap.1,abs_of_nonneg hs]
      exact mul_le_mul hbound hcap.2 hcap.1 (abs_nonneg M)
    have hmono (j : ℕ) := integral_mono_ae (hspaceInt j).norm hdomInt (hcapDom j)
    have hnormEq (j : ℕ) : ‖L j τ‖ = |∫ x,
        g x τ (u.interior τ x) * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ((j:ℝ)+1) (s x) ∂μ| := by
      simp [L,μ,s,Real.norm_eq_abs]
    have hboundIntegral (j : ℕ) : ‖L j τ‖ ≤ |M| * (‖(w τ).scalarLp‖ * cμ) := by
      rw [hnormEq]
      calc
        |∫ x, g x τ (u.interior τ x) * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ((j:ℝ)+1) (s x) ∂μ|
            ≤ ∫ x, ‖g x τ (u.interior τ x) * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ((j:ℝ)+1) (s x)‖ ∂μ :=
              abs_integral_le_integral_abs
        _ ≤ ∫ x, |M| * |s x| ∂μ := hmono j
        _ = |M| * ∫ x, |s x| ∂μ := integral_const_mul _ _
        _ ≤ |M| * (‖(w τ).scalarLp‖ * cμ) :=
          mul_le_mul_of_nonneg_left (hHolder τ) (abs_nonneg M)
    have hboundW (j : ℕ) : ‖L j τ‖ ≤ K * ‖w τ‖ := by
      calc
        ‖L j τ‖ ≤ |M| * (‖(w τ).scalarLp‖ * cμ) := hboundIntegral j
        _ ≤ |M| * (C * ‖w τ‖ * cμ) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg M)
          exact mul_le_mul_of_nonneg_right (hPvalue τ) (by positivity)
        _ = K * ‖w τ‖ := by simp [K]; ring
    exact hboundW
  -- Cap removal and the final limiting inequality are below.
  refine ⟨hDiss,hLoad,?_⟩
  filter_upwards [hterminalAll,h0s,hzvs,hLoadData.2] with t ht h0 hsections hloadInt
  have htest := PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_positivePart_test hp (zu t) (zv t) h0
  dsimp only at htest
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let s := (w t).scalarLp
  have hsval : ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) : PParabolic.Space n → ℝ) =ᵐ[μ] s :=
    (w t).toValueLp_ae hp
  have hsquareVal : Integrable (fun x => (((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) : PParabolic.Space n → ℝ) x)^2) μ := by
    have hm : MemLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) : PParabolic.Space n → ℝ) 2 μ := Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp))
    simpa only [Real.norm_eq_abs,sq_abs] using hm.integrable_sq
  have hsquare : Integrable (fun x => (s x)^2) μ :=
    hsquareVal.congr (hsval.fun_comp fun r : ℝ => r^2)
  have hsquareNorm : (∫ x, (s x)^2 ∂μ) = ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)‖^2 := by
    calc
      (∫ x, (s x)^2 ∂μ) =
          ∫ x, (((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) : PParabolic.Space n → ℝ) x)^2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [hsval.symm] with x hx
        rw [hx]
      _ = ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)‖^2 := by
        have hn := PParabolic.Comparison.Internal.norm_sq_toLp_two μ (Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)))
        simpa only [Lp.toLp_coeFn,Real.norm_eq_abs,sq_abs] using hn.symm
  have henergyMeas (j : ℕ) : AEStronglyMeasurable
      (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ((j:ℝ)+1) (s x)) μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_contDiff ((j:ℝ)+1)).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (w t).scalarLp)
  have henergyBound (j : ℕ) : ∀ᵐ x ∂μ,
      ‖PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ((j:ℝ)+1) (s x)‖ ≤ (s x)^2 := by
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg
      (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg (by positivity : 0 ≤ (j:ℝ)+1) (s x))]
    have hquad := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_le_quadratic
      (by positivity : 0 ≤ (j:ℝ)+1) (s x)
    have hmax : (max (s x) 0)^2 ≤ (s x)^2 := by
      by_cases hx : 0 ≤ s x
      · rw [max_eq_left hx]
      · rw [max_eq_right (le_of_not_ge hx)]
        nlinarith [sq_nonneg (s x)]
    nlinarith
  have henergyPoint : ∀ᵐ x ∂μ, Tendsto
      (fun j : ℕ => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ((j:ℝ)+1) (s x)) atTop
      (𝓝 ((max (s x) 0)^2/2)) := by
    filter_upwards with x
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_cappedPositiveEnergy (s x)).comp
        ((tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop).comp
          (tendsto_add_atTop_nat 1))
  have henergyIntegral := tendsto_integral_of_dominated_convergence
    (fun x => (s x)^2) henergyMeas hsquare henergyBound henergyPoint
  have hscalarNonneg : ∀ᵐ x ∂μ, 0 ≤ s x := htest.2.2.2.1
  have hmaxEq : (fun x => (max (s x) 0)^2) =ᵐ[μ] (fun x => (s x)^2) := by
    filter_upwards [hscalarNonneg] with x hx
    rw [max_eq_left hx]
  have henergyLimit : (∫ x, (max (s x) 0)^2/2 ∂μ) =
      (1/2:ℝ)*‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)‖^2 := by
    calc
      (∫ x, (max (s x) 0)^2/2 ∂μ) =
          (1/2:ℝ)*(∫ x, (max (s x) 0)^2 ∂μ) := by
        rw [show (fun x => (max (s x) 0)^2/2) =
          (fun x => (1/2:ℝ)*(max (s x) 0)^2) by funext x; ring,
          integral_const_mul]
      _ = (1/2:ℝ)*(∫ x, (s x)^2 ∂μ) := by rw [integral_congr_ae hmaxEq]
      _ = _ := by rw [hsquareNorm]
  have henergyTendsto : Tendsto (fun j : ℕ => E j t) atTop
      (𝓝 ((1/2:ℝ)*‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)‖^2)) := by
    change Tendsto (fun j : ℕ => ∫ x, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ((j:ℝ)+1) (s x) ∂μ)
      atTop _
    simpa only [henergyLimit] using henergyIntegral
  let ν := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hνle : ν ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    dsimp only [ν,PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
    exact Measure.restrict_le_self
  have hAmeas (j : ℕ) : AEStronglyMeasurable (A j) ν :=
    ((hterminal j).2.1.aestronglyMeasurable).mono_measure hνle
  have hAint : Integrable dissipation ν := hDiss.mono_measure hνle
  have hAdom (j : ℕ) : ∀ᵐ τ ∂ν, ‖A j τ‖ ≤ dissipation τ := by
    filter_upwards [ae_mono hνle hApoint] with τ hτ
    exact hτ.2 j
  have hApointν : ∀ᵐ τ ∂ν,
      Tendsto (fun j : ℕ => A j τ) atTop (𝓝 (dissipation τ)) := by
    filter_upwards [ae_mono hνle hApoint] with τ hτ
    exact hτ.1
  have hAseqSlice : Tendsto (fun j : ℕ => ∫ τ, A j τ ∂ν) atTop
      (𝓝 (∫ τ, dissipation τ ∂ν)) :=
    tendsto_integral_of_dominated_convergence dissipation hAmeas hAint hAdom hApointν
  have hWdomInt : Integrable (fun τ => K * ‖w τ‖) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    simpa only [mul_comm] using hWNormInt.const_mul K
  have hLmeas (j : ℕ) : AEStronglyMeasurable (L j) ν :=
    ((hterminal j).2.2.1.aestronglyMeasurable).mono_measure hνle
  have hLdom (j : ℕ) : ∀ᵐ τ ∂ν, ‖L j τ‖ ≤ K * ‖w τ‖ := by
    filter_upwards [ae_mono hνle hLdomTime] with τ hτ
    exact hτ j
  have hLpointν : ∀ᵐ τ ∂ν,
      Tendsto (fun j : ℕ => L j τ) atTop (𝓝 (load τ)) := by
    filter_upwards [ae_mono hνle hLpointTime] with τ hτ
    exact hτ
  have hLseqSlice : Tendsto (fun j : ℕ => ∫ τ, L j τ ∂ν) atTop
      (𝓝 (∫ τ, load τ ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun τ => K * ‖w τ‖)
      hLmeas (hWdomInt.mono_measure hνle) hLdom hLpointν
  have hleft : Tendsto (fun j : ℕ => E j t + ∫ τ, A j τ ∂ν) atTop
      (𝓝 ((1/2:ℝ)*‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)‖^2 + ∫ τ, dissipation τ ∂ν)) :=
    henergyTendsto.add hAseqSlice
  have hright : Tendsto (fun j : ℕ => ∫ τ, L j τ ∂ν) atTop
      (𝓝 (∫ τ, load τ ∂ν)) := hLseqSlice
  have hlimit := le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall ht)
  simpa only [ν,dissipation,load,w] using hlimit

end Wiener.Evolution.Penalty
