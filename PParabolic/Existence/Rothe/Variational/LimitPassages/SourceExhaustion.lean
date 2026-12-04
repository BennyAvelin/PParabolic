/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Variational.LimitPassages.Euler
public import PParabolic.Equation.Operator.MintyIdentification
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace Wiener.Evolution.LimitPassages

private theorem restricted_minty {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {n : ℕ} (p : PParabolic.Exponent) (s : Set α)
    (a : ℕ → Lp (PParabolic.HilbertVec n) p.q μ) (z : Lp (PParabolic.HilbertVec n) p.q μ)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (ha : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q μ),
      Tendsto (fun j => L (a j)) atTop (𝓝 (L z)))
    (hF : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q μ),
      Tendsto (fun j => L (PParabolic.Equation.Internal.pFluxLp p (a j))) atTop (𝓝 (L F)))
    (hdiag : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      (∫ y in s, ‖a j y‖ ^ p.val ∂μ) ≤
        (∫ y in s, inner ℝ (F y) (z y) ∂μ) + ε) :
    F =ᵐ[μ.restrict s] fun y => PParabolic.Equation.pFlux p (z y) := by
  let R := Lp.LpToLpOfMeasureLeSMul (E := PParabolic.HilbertVec n) (p := p.q)
    (c := (1 : ℝ≥0∞)) ENNReal.one_ne_top (by simpa only [one_smul] using (Measure.restrict_le_self (μ := μ) (s := s)))
  let S := Lp.LpToLpOfMeasureLeSMul (E := PParabolic.HilbertVec n) (p := p.dual.q)
    (c := (1 : ℝ≥0∞)) ENNReal.one_ne_top (by simpa only [one_smul] using (Measure.restrict_le_self (μ := μ) (s := s)))
  have hR (v : Lp (PParabolic.HilbertVec n) p.q μ) : R v =ᵐ[μ.restrict s] v :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ v
  have hS (v : Lp (PParabolic.HilbertVec n) p.dual.q μ) : S v =ᵐ[μ.restrict s] v :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ v
  have hcomm (j : ℕ) : PParabolic.Equation.Internal.pFluxLp p (R (a j)) = S (PParabolic.Equation.Internal.pFluxLp p (a j)) := by
    apply Lp.ext
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p (R (a j)), hS (PParabolic.Equation.Internal.pFluxLp p (a j)),
      hR (a j), ae_restrict_of_ae (PParabolic.Equation.Internal.coeFn_pFluxLp p (a j))] with y h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  have hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      (∫ y, inner ℝ (PParabolic.Equation.pFlux p (R (a j) y)) (R (a j) y) ∂μ.restrict s) ≤
        (∫ y, inner ℝ (S F y) (R z y) ∂μ.restrict s) + ε := by
    intro ε hε
    filter_upwards [hdiag ε hε] with j hj
    have hleft : (∫ y, inner ℝ (PParabolic.Equation.pFlux p (R (a j) y)) (R (a j) y) ∂μ.restrict s) =
        ∫ y in s, ‖a j y‖ ^ p.val ∂μ := by
      apply integral_congr_ae
      filter_upwards [hR (a j)] with y hy
      rw [hy, PParabolic.Existence.Internal.inner_pFlux_self]
    have hright : (∫ y, inner ℝ (S F y) (R z y) ∂μ.restrict s) =
        ∫ y in s, inner ℝ (F y) (z y) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hS F, hR z] with y h1 h2
      rw [h1, h2]
    simpa only [hleft, hright] using hj
  have hid := (PParabolic.Equation.Internal.minty_identification p (fun j => R (a j)) (R z) (S F)
    (fun L => ha (L.comp R))
    (fun L => by simpa only [hcomm, ContinuousLinearMap.comp_apply] using hF (L.comp S)) hd).2
  filter_upwards [hid, hS F, hR z] with y h1 h2 h3
  simpa only [h2, h3] using h1
private theorem good_time_sequence {b T : ℝ} (hbt : b < T)
    (E : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (_hE : MeasurableSet E) (hfull : PParabolic.FunctionSpaces.Evolution.timeMeasure b T Eᶜ = 0) :
    ∃ tj : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T, StrictMono (fun j => (tj j).val) ∧
      Tendsto (fun j => (tj j).val) atTop (𝓝 T) ∧ ∀ j, tj j ∈ E := by
  have hcofinal (c : ℝ) (hc : c < T) : ∃ t ∈ E, c < t.val := by
    let B : Set (PParabolic.FunctionSpaces.Evolution.Time b T) := {t | max b c < t.val}
    have hBm : MeasurableSet B := measurableSet_lt measurable_const measurable_subtype_coe
    have himage : Subtype.val '' B = Ioo (max b c) T := by
      ext t
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨hu, u.property.2⟩
      · intro ht
        exact ⟨⟨t, (le_max_left b c).trans_lt ht.1, ht.2⟩, ht.1, rfl⟩
    have hpos : 0 < PParabolic.FunctionSpaces.Evolution.timeMeasure b T B := by
      rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply b T B hBm, himage, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt hbt hc))
    by_contra hnone
    have hsub : B ⊆ Eᶜ := by
      intro t ht hEt
      exact hnone ⟨t, hEt, (le_max_right b c).trans_lt ht⟩
    exact (ne_of_gt hpos) (measure_mono_null hsub hfull)
  have hlub : IsLUB (Subtype.val '' E) T := by
    constructor
    · rintro t ⟨u, _, rfl⟩
      exact u.property.2.le
    · intro c hc
      by_contra h
      obtain ⟨t, ht, hct⟩ := hcofinal c (lt_of_not_ge h)
      exact (not_lt_of_ge (hc ⟨t, ht, rfl⟩)) hct
  have hnon : (Subtype.val '' E).Nonempty := by
    obtain ⟨t, ht, _⟩ := hcofinal b hbt
    exact ⟨t.val, t, ht, rfl⟩
  obtain ⟨v, hv, _, hlim, hmem⟩ := hlub.exists_seq_strictMono_tendsto_of_notMem
    (by rintro ⟨t, _, he⟩; exact t.property.2.ne he) hnon
  choose tj hEjt heq using hmem
  refine ⟨tj, ?_, ?_, hEjt⟩
  · simpa only [heq] using hv
  · simpa only [heq] using hlim

private theorem exists_euler_source_shortened_limsup
    {n : ℕ} {D : Set (PParabolic.Space n)}
    (hn : 2 ≤ n) (ho : IsOpen D) (hb : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hDboundary : PParabolic.Analysis.HasLipschitzBoundary D) (b T : ℝ) (hbt : b < T)
    (q₀ : PParabolic.FunctionSpaces.ValueLp D) (M : ℝ) (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g) :
    ∃ (AF : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →L[ℝ]
        Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
      (AR : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →L[ℝ]
        Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      ‖AF‖ ≤ 1 ∧ ‖AR‖ ≤ PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb ∧
    ∃ C₁ C Cδ Binit : ℝ, 0 ≤ C₁ ∧ 0 ≤ C ∧ 0 ≤ Cδ ∧ 0 ≤ Binit ∧
    ∃ (v₀ : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (u : (j : ℕ) → Fin ((j + 1) + 1) → PParabolic.FunctionSpaces.ValueLp D)
      (w : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (d : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
    (
    let h := fun j : ℕ => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1)
    let E := (‖q₀‖ + 1) ^ 2 + C * (T - b) * |M| ^ p.conjugate
    let Bδ := Cδ * ((‖q₀‖ + 1) ^ 2 + (T - b) * |M| ^ p.conjugate)
    let Hbar := fun j => PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos j) (u j)
    let Vbar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (w j)
    let dstep := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j)
    let Vknots := fun j => Fin.cases (v₀ j) (w j)
    let Vhat := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (Vknots j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    let Uhat := fun j => PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (u j)
    let Hgap := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) => Uhat j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - Hbar j t
    let Dgap := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) =>
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp (Hgap j t)
    (∀ j, 0 < h j) ∧ Tendsto h atTop (𝓝 0) ∧
    Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) atTop (𝓝 q₀) ∧
    Tendsto (fun j => h j * ‖v₀ j‖ ^ p.val) atTop (𝓝 0) ∧
    (∀ j, ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)‖ ≤ ‖q₀‖ + 1) ∧
    (∀ j, h j * ‖v₀ j‖ ^ p.val ≤ Binit) ∧
    (∀ j, PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp (h j) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp))
      (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g) (u j)) ∧
    (∀ j k, u j k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w j k)) hp) ∧
      PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp (h j) (u j k.castSucc)
        (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g k) (w j k)) ∧
    (∀ j k v, d j k v = (h j)⁻¹ * inner ℝ (u j k.succ - u j k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) ∧
    (∀ j k v, d j k v +
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((w j k).gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, (∫ τ, g x τ (u j k.succ x) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos j) k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos j) k.succ)) / h j * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
    (∀ j t, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (Vbar j t)) hp) = Hbar j t) ∧
    (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (Vknots j) t)) hp) = Uhat j t) ∧
    (∀ j, Uhat j (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) ∧
    Tendsto (fun j => Uhat j (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) atTop (𝓝 q₀) ∧
    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (Uhat j) (dstep j)) ∧
    (∀ j (r : ℝ≥0∞), MemLp (Hbar j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (Vbar j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp (dstep j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (Vhat j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => Uhat j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (Hgap j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp (Dgap j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
    (∀ j t, ‖dstep j t‖ ≤ ‖Vbar j t‖ ^ (p.val - 1) + C₁ * |M|) ∧
    (∀ j k, ‖u j k‖ ^ 2 ≤ E) ∧
    (∀ j t, ‖Hbar j t‖ ^ 2 ≤ E) ∧
    (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T), ‖Uhat j t‖ ^ 2 ≤ E) ∧
    (∀ j, (∑ k : Fin (j + 1), ‖u j k.succ - u j k.castSucc‖ ^ 2) ≤ E) ∧
    (∀ j, (∫ t, ‖Vbar j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ E) ∧
    (∀ j, (∫ t, ‖dstep j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ Bδ) ∧
    (∀ j, (∫ t, ‖Vhat j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (2 : ℝ) ^ (p.val - 1) * (Binit + 2 * E)) ∧
    (∀ j t, ‖Hgap j t‖ ≤
      ‖u j (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos j) t).succ -
        u j (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos j) t).castSucc‖) ∧
    (∀ j t, Dgap j t =
      (-(1 - (t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos j)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos j) t).castSucc).val) / h j) * h j) • dstep j t) ∧
    (∀ j, (∫ t, ‖Hgap j t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      h j * ∑ k : Fin (j + 1), ‖u j k.succ - u j k.castSucc‖ ^ 2) ∧
    (∀ j, (∫ t, ‖Hgap j t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ h j * E) ∧
    Tendsto (fun j => ∫ t, ‖Hgap j t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 0) ∧
    (∀ j, (∫ t, ‖Dgap j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (h j) ^ p.conjugate * ∫ t, ‖dstep j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    (∀ j, (∫ t, ‖Dgap j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ (h j) ^ p.conjugate * Bδ) ∧
    Tendsto (fun j => ∫ t, ‖Dgap j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 0)
    ) ∧
    ∃ A B K : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ K ∧
    let Vknots := fun j => Fin.cases (v₀ j) (w j)
    let Vhat := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (Vknots j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    let Uhat := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (u j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    let Ubar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (fun k => u j k.succ)
    let UhatLp := fun j => (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (Nat.succ_pos j) (u j) p.q).toLp (Uhat j)
    let UbarLp := fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos j)
      (fun k => u j k.succ) p.q).toLp (Ubar j)
    Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) atTop (𝓝 q₀) ∧
    Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1) * ‖v₀ j‖ ^ p.val) atTop (𝓝 0) ∧
    (∀ j, PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1))
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g) (u j)) ∧
    (∀ j k, u j k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w j k)) hp) ∧
      PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1)) (u j k.castSucc)
        (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g k) (w j k)) ∧
    (∀ j k v, d j k v = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1))⁻¹ *
      inner ℝ (u j k.succ - u j k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) ∧
    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j) (u j) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j)) ∧
    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (u j))
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j))) ∧
    (∀ j t, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (Vhat j t)) hp) = Uhat j t) ∧
    (∀ j, (∫ t, ‖Vhat j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ A) ∧
    (∀ j, (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j) (u j) t‖ ^
      p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B) ∧
    (∀ j t, ‖Uhat j t‖ ≤ K) ∧
    TotallyBounded (range UhatLp) ∧
    (∀ r : ℝ, 1 ≤ r → Tendsto (fun j => eLpNorm (fun t => Uhat j t - Ubar j t)
      (ENNReal.ofReal r) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0)) ∧
    ∃ U : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (UhatLp ∘ φ) atTop (𝓝 U) ∧
      Tendsto (UbarLp ∘ φ) atTop (𝓝 U) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖U t‖ ≤ K) ∧
      ∃ z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) z = U ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp) = U t) ∧
        (∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
          Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos (φ j))
            (w (φ j)) p.q).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))))
            atTop (𝓝 (L z))) ∧
        ∃ hU2 : MemLp (fun t => U t) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
          Tendsto (fun j => (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (Nat.succ_pos (φ j)) (u (φ j)) 2).toLp
            (Uhat (φ j))) atTop (𝓝 (hU2.toLp (fun t => U t))) ∧
          Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos (φ j))
            (fun k => u (φ j) k.succ) 2).toLp (Ubar (φ j)))
            atTop (𝓝 (hU2.toLp (fun t => U t))) ∧
          ∃ G : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →ₗᵢ[ℝ]
              Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
            (∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
              G v (x, t) = (v t).gradientLp x) ∧
            (∀ j, G ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos j) (w j) p.q).toLp
                (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (w j))) =
              (PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt (Nat.succ_pos j) (w j)).toLp
                (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos j) (w j))) ∧
            (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
              Tendsto (fun j => L
                ((PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j))).toLp
                  (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))))
                atTop (𝓝 (L (G z)))) ∧
            ∃ F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
              (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
                Tendsto (fun j => L
                  ((PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j))).toLp
                    (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))))
                  atTop (𝓝 (L F))) ∧
              ∃ Ujoint : Lp ℝ 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
                (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
                  Ujoint (x, t) = U t x) ∧
                (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
                  Ujoint (x, t) = (z t).scalarLp x) ∧
                Tendsto (fun j =>
                  (PParabolic.Existence.Internal.Evolution.memLp_eulerHStepProductProfile (hb := hb) hbt (Nat.succ_pos (φ j)) (u (φ j))).toLp
                    (PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile hbt (Nat.succ_pos (φ j)) (u (φ j))))
                  atTop (𝓝 Ujoint) ∧
                ∃ hscalar : ∀ j, MemLp
                    (PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos j) (w j))
                    2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
                  Tendsto (fun j => (hscalar (φ j)).toLp
                    (PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j))))
                    atTop (𝓝 Ujoint) ∧
                  TendstoInMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)
                    (fun j => PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))
                    atTop (fun y => Ujoint y) ∧
                  AEStronglyMeasurable (fun y => g y.1 y.2 (Ujoint y)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
                  (∀ q : ℝ≥0∞, MemLp (fun y => g y.1 y.2 (Ujoint y)) q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) ∧
                  (∀ j q, MemLp (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j))
                    q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) ∧
                  (∀ q : ℝ, 1 ≤ q → Tendsto (fun j => eLpNorm (fun y =>
                    PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g (u (φ j)) y -
                      g y.1 y.2 (Ujoint y)) (ENNReal.ofReal q) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) atTop (𝓝 0)) ∧
                  (∀ r : PParabolic.Exponent, ∃ hR : MemLp (fun y => g y.1 y.2 (Ujoint y)) r.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
                    ∃ hRs : ∀ j, MemLp (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j))
                      r.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
                    Tendsto (fun j => (hRs (φ j)).toLp
                      (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g (u (φ j))))
                      atTop (𝓝 (hR.toLp (fun y => g y.1 y.2 (Ujoint y))))) ∧
                  (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ∀ j,
                    PParabolic.Equation.Internal.Evolution.frozenTimeAverage hbt (Nat.succ_pos j) g
                      (PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos j) (w j)) y =
                    PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j) y) ∧
                  (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ j, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
                    Integrable (fun x => inner ℝ
                      (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j) (x, t))
                      (v.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
                    Integrable (fun x => PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j)
                      (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
                    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j) t v +
                      (∫ x, inner ℝ (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j) (x, t))
                        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
                      ∫ x, PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j) (x, t) *
                        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
                  ∃ (hRdual : MemLp (fun y => g y.1 y.2 (Ujoint y))
                      p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
                    (hRfinite : ∀ j, MemLp (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt
                      (Nat.succ_pos j) g (u j)) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
                    (hd : ∀ j, MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j))
                      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
                    (dlimit : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
                    (W : PParabolic.FunctionSpaces.Evolution.HPath D b T),
                    dlimit = PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR
                      (F, hRdual.toLp (fun y => g y.1 y.2 (Ujoint y))) ∧
                    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ j,
                      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j) t =
                        PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR
                          ((PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j)).toLp
                            (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j)),
                           (hRfinite j).toLp
                             (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j))) t) ∧
                    (∀ j, (hd j).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j)) =
                      PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR
                        ((PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j)).toLp
                          (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j)),
                         (hRfinite j).toLp (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j)))) ∧
                    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp hp hbt (Nat.succ_pos (φ j)) (u (φ j)) =
                      (hd (φ j)).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (d (φ j)))) ∧
                    (∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
                      Tendsto (fun j => L ((hd (φ j)).toLp
                        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (d (φ j)))))
                        atTop (𝓝 (L dlimit))) ∧
                    PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p W = U ∧
                    (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] W.interior ∧
                    W (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = q₀ ∧
                    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ‖W t‖ ≤ K) ∧
                    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ‖W t‖ ^ 2 ≤
                      (‖q₀‖ + 1) ^ 2 + C * (T - b) * |M| ^ p.conjugate) ∧
                    MemLp (fun t => dlimit t) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                    Integrable (fun t => dlimit t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp W (fun t => dlimit t) ∧
                    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
                      (1/2 : ℝ) * ‖W t‖^2 - (1/2 : ℝ) * ‖W s‖^2 =
                        ∫ τ, dlimit τ (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
                    PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb W (fun t => z t)
                      (fun y => Ujoint y) (fun y => G z y) ∧
                    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
                      Integrable (fun x => inner ℝ (F (x, t)) (v.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
                      Integrable (fun x => g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
                      dlimit t v + (∫ x, inner ℝ (F (x, t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
                        ∫ x, g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
                    (∀ v : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
                      Integrable (fun t => dlimit t (v t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                      Integrable (fun t => ∫ x, inner ℝ (F (x,t)) ((v t).gradientLp x)
                        ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                      Integrable (fun t => ∫ x, g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x)
                        ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                      (∫ t, dlimit t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
                        (∫ t, ∫ x, inner ℝ (F (x,t)) ((v t).gradientLp x)
                          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
                        ∫ t, ∫ x, g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x)
                          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                    (∀ v : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
                      let av := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt (Nat.succ_pos (φ j))
                        (fun t => v t)
                      (∀ j, (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (d (φ j)) t (av j t)
                        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
                        (∫ t, ∫ x, inner ℝ
                          (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)) (x,t))
                          ((av j t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
                        ∫ t, ∫ x, PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j))
                          g (u (φ j)) (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (av j t)) hp x)
                          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                      Tendsto (fun j => ∫ t,
                        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (d (φ j)) t (av j t)
                        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 (∫ t, dlimit t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
                      Tendsto (fun j => ∫ t, ∫ x, inner ℝ
                        (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)) (x,t))
                        ((av j t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
                        atTop (𝓝 (∫ t, ∫ x, inner ℝ (F (x,t)) ((v t).gradientLp x)
                          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
                      Tendsto (fun j => ∫ t, ∫ x, PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt
                        (Nat.succ_pos (φ j)) g (u (φ j)) (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (av j t)) hp x)
                        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
                        atTop (𝓝 (∫ t, ∫ x, g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x)
                          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) ∧
                    ∃ E : Set (PParabolic.FunctionSpaces.Evolution.Time b T), MeasurableSet E ∧ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) Eᶜ = 0 ∧
                      ∀ t ∈ E,
                        Tendsto (fun j => PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos (φ j)) (u (φ j)) t)
                          atTop (𝓝 (W.interior t)) ∧
                        (∀ f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ,
                          (f = (fun τ => dlimit τ (z τ)) ∨
                           f = (fun τ => ∫ x, inner ℝ (F (x,τ)) ((z τ).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∨
                           f = (fun τ => ∫ x, g x τ (W.interior τ x) * W.interior τ x ∂PParabolic.FunctionSpaces.spatialMeasure D) ∨
                           (∃ j, f = (fun τ => ∫ x,
                             ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j))
                               (w (φ j)) (x,τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)) ∨
                           (∃ j, f = (fun τ => ∫ x,
                             PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g
                               (u (φ j)) (x,τ) * PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt
                               (Nat.succ_pos (φ j)) (u (φ j)) τ x ∂PParabolic.FunctionSpaces.spatialMeasure D))) →
                          Tendsto (fun r : ℝ =>
                            ((PParabolic.FunctionSpaces.Evolution.timeMeasure b T).real {τ | |τ.val-t.val| < r})⁻¹ *
                              ∫ τ in {τ : PParabolic.FunctionSpaces.Evolution.Time b T | |τ.val-t.val| < r}, |f τ-f t| ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
                            (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
                        (let k := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos (φ j)) t
                         let e := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos (φ j)) (k j).succ
                         Tendsto (fun j => (e j).val) atTop (𝓝 t.val) ∧
                         Tendsto (fun j => u (φ j) (k j).succ) atTop (𝓝 (W.interior t)) ∧
                         (∀ j,
                           ‖u (φ j) (k j).succ‖ ^ 2 / 2 +
                             (∑ i ∈ (Finset.univ : Finset (Fin (φ j+1))).filter (fun i => i ≤ k j),
                               ‖u (φ j) i.succ - u (φ j) i.castSucc‖ ^ 2) / 2 +
                             PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (φ j+1) *
                               ∑ i ∈ (Finset.univ : Finset (Fin (φ j+1))).filter (fun i => i ≤ k j),
                                 ‖w (φ j) i‖ ^ p.val =
                           ‖u (φ j) 0‖ ^ 2 / 2 + PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (φ j+1) *
                             ∑ i ∈ (Finset.univ : Finset (Fin (φ j+1))).filter (fun i => i ≤ k j),
                               ∫ x, PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos (φ j)) g i x
                                 (u (φ j) i.succ x) * u (φ j) i.succ x ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
                         (∀ j, |∫ τ, ∫ x,
                           PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g
                             (u (φ j)) (x,τ) * PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt
                             (Nat.succ_pos (φ j)) (u (φ j)) τ x
                             ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) (e j)| ≤
                           |M| * Real.sqrt ((PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ) * K *
                             PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (φ j+1))) ∧
                        Filter.limsup (fun j => ∫ τ, ∫ x,
                          ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j))
                            (w (φ j)) (x,τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D
                            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) atTop ≤
                          (∫ τ, ∫ x, g x τ (W.interior τ x) * W.interior τ x
                            ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) -
                            ‖W.interior t‖ ^ 2 / 2 + ‖q₀‖ ^ 2 / 2 ∧
                        (∫ τ, ∫ x, g x τ (W.interior τ x) * W.interior τ x
                          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) -
                          ‖W.interior t‖ ^ 2 / 2 + ‖q₀‖ ^ 2 / 2 =
                          ∫ τ, ∫ x, inner ℝ (F (x,τ)) ((z τ).gradientLp x)
                            ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
  exact PParabolic.Existence.Internal.Evolution.LimitPassages.exists_euler_integrated_good_time_limits hn ho hb p hp hDboundary b T hbt q₀ M g hg

private theorem exists_euler_good_time_exhaustion
    {n : ℕ} {D : Set (PParabolic.Space n)}
    (hn : 2 ≤ n) (ho : IsOpen D) (hb : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hDboundary : PParabolic.Analysis.HasLipschitzBoundary D) (b T : ℝ) (hbt : b < T)
    (q₀ : PParabolic.FunctionSpaces.ValueLp D) (M : ℝ) (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g) :
    ∃ (AF : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →L[ℝ]
        Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
      (AR : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →L[ℝ]
        Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      ‖AF‖ ≤ 1 ∧ ‖AR‖ ≤ PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb ∧
    ∃ C₁ C Cδ Binit : ℝ, 0 ≤ C₁ ∧ 0 ≤ C ∧ 0 ≤ Cδ ∧ 0 ≤ Binit ∧
    ∃ (v₀ : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (u : (j : ℕ) → Fin ((j + 1) + 1) → PParabolic.FunctionSpaces.ValueLp D)
      (w : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (d : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
    (
    let h := fun j : ℕ => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1)
    let E := (‖q₀‖ + 1) ^ 2 + C * (T - b) * |M| ^ p.conjugate
    let Bδ := Cδ * ((‖q₀‖ + 1) ^ 2 + (T - b) * |M| ^ p.conjugate)
    let Hbar := fun j => PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos j) (u j)
    let Vbar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (w j)
    let dstep := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j)
    let Vknots := fun j => Fin.cases (v₀ j) (w j)
    let Vhat := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (Vknots j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    let Uhat := fun j => PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (u j)
    let Hgap := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) => Uhat j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - Hbar j t
    let Dgap := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) =>
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp (Hgap j t)
    (∀ j, 0 < h j) ∧ Tendsto h atTop (𝓝 0) ∧
    Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) atTop (𝓝 q₀) ∧
    Tendsto (fun j => h j * ‖v₀ j‖ ^ p.val) atTop (𝓝 0) ∧
    (∀ j, ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)‖ ≤ ‖q₀‖ + 1) ∧
    (∀ j, h j * ‖v₀ j‖ ^ p.val ≤ Binit) ∧
    (∀ j, PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp (h j) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp))
      (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g) (u j)) ∧
    (∀ j k, u j k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w j k)) hp) ∧
      PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp (h j) (u j k.castSucc)
        (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g k) (w j k)) ∧
    (∀ j k v, d j k v = (h j)⁻¹ * inner ℝ (u j k.succ - u j k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) ∧
    (∀ j k v, d j k v +
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((w j k).gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, (∫ τ, g x τ (u j k.succ x) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos j) k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos j) k.succ)) / h j * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
    (∀ j t, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (Vbar j t)) hp) = Hbar j t) ∧
    (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (Vknots j) t)) hp) = Uhat j t) ∧
    (∀ j, Uhat j (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) ∧
    Tendsto (fun j => Uhat j (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) atTop (𝓝 q₀) ∧
    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (Uhat j) (dstep j)) ∧
    (∀ j (r : ℝ≥0∞), MemLp (Hbar j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (Vbar j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp (dstep j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (Vhat j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => Uhat j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (Hgap j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp (Dgap j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
    (∀ j t, ‖dstep j t‖ ≤ ‖Vbar j t‖ ^ (p.val - 1) + C₁ * |M|) ∧
    (∀ j k, ‖u j k‖ ^ 2 ≤ E) ∧
    (∀ j t, ‖Hbar j t‖ ^ 2 ≤ E) ∧
    (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T), ‖Uhat j t‖ ^ 2 ≤ E) ∧
    (∀ j, (∑ k : Fin (j + 1), ‖u j k.succ - u j k.castSucc‖ ^ 2) ≤ E) ∧
    (∀ j, (∫ t, ‖Vbar j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ E) ∧
    (∀ j, (∫ t, ‖dstep j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ Bδ) ∧
    (∀ j, (∫ t, ‖Vhat j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (2 : ℝ) ^ (p.val - 1) * (Binit + 2 * E)) ∧
    (∀ j t, ‖Hgap j t‖ ≤
      ‖u j (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos j) t).succ -
        u j (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos j) t).castSucc‖) ∧
    (∀ j t, Dgap j t =
      (-(1 - (t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos j)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos j) t).castSucc).val) / h j) * h j) • dstep j t) ∧
    (∀ j, (∫ t, ‖Hgap j t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      h j * ∑ k : Fin (j + 1), ‖u j k.succ - u j k.castSucc‖ ^ 2) ∧
    (∀ j, (∫ t, ‖Hgap j t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ h j * E) ∧
    Tendsto (fun j => ∫ t, ‖Hgap j t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 0) ∧
    (∀ j, (∫ t, ‖Dgap j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (h j) ^ p.conjugate * ∫ t, ‖dstep j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    (∀ j, (∫ t, ‖Dgap j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ (h j) ^ p.conjugate * Bδ) ∧
    Tendsto (fun j => ∫ t, ‖Dgap j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 0)
    ) ∧
    ∃ A B K : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ K ∧
    let Vknots := fun j => Fin.cases (v₀ j) (w j)
    let Vhat := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (Vknots j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    let Uhat := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (u j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    let Ubar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (fun k => u j k.succ)
    let UhatLp := fun j => (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (Nat.succ_pos j) (u j) p.q).toLp (Uhat j)
    let UbarLp := fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos j)
      (fun k => u j k.succ) p.q).toLp (Ubar j)
    Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) atTop (𝓝 q₀) ∧
    Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1) * ‖v₀ j‖ ^ p.val) atTop (𝓝 0) ∧
    (∀ j, PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1))
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g) (u j)) ∧
    (∀ j k, u j k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w j k)) hp) ∧
      PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1)) (u j k.castSucc)
        (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g k) (w j k)) ∧
    (∀ j k v, d j k v = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1))⁻¹ *
      inner ℝ (u j k.succ - u j k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) ∧
    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j) (u j) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j)) ∧
    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (u j))
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j))) ∧
    (∀ j t, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (Vhat j t)) hp) = Uhat j t) ∧
    (∀ j, (∫ t, ‖Vhat j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ A) ∧
    (∀ j, (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j) (u j) t‖ ^
      p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B) ∧
    (∀ j t, ‖Uhat j t‖ ≤ K) ∧
    TotallyBounded (range UhatLp) ∧
    (∀ r : ℝ, 1 ≤ r → Tendsto (fun j => eLpNorm (fun t => Uhat j t - Ubar j t)
      (ENNReal.ofReal r) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0)) ∧
    ∃ U : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (UhatLp ∘ φ) atTop (𝓝 U) ∧
      Tendsto (UbarLp ∘ φ) atTop (𝓝 U) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖U t‖ ≤ K) ∧
      ∃ z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) z = U ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp) = U t) ∧
        (∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
          Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos (φ j))
            (w (φ j)) p.q).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))))
            atTop (𝓝 (L z))) ∧
        ∃ hU2 : MemLp (fun t => U t) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
          Tendsto (fun j => (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (Nat.succ_pos (φ j)) (u (φ j)) 2).toLp
            (Uhat (φ j))) atTop (𝓝 (hU2.toLp (fun t => U t))) ∧
          Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos (φ j))
            (fun k => u (φ j) k.succ) 2).toLp (Ubar (φ j)))
            atTop (𝓝 (hU2.toLp (fun t => U t))) ∧
          ∃ G : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →ₗᵢ[ℝ]
              Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
            (∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
              G v (x, t) = (v t).gradientLp x) ∧
            (∀ j, G ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos j) (w j) p.q).toLp
                (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (w j))) =
              (PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt (Nat.succ_pos j) (w j)).toLp
                (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos j) (w j))) ∧
            (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
              Tendsto (fun j => L
                ((PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j))).toLp
                  (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))))
                atTop (𝓝 (L (G z)))) ∧
            ∃ F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
              (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
                Tendsto (fun j => L
                  ((PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j))).toLp
                    (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))))
                  atTop (𝓝 (L F))) ∧
              ∃ Ujoint : Lp ℝ 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
                (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
                  Ujoint (x, t) = U t x) ∧
                (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
                  Ujoint (x, t) = (z t).scalarLp x) ∧
                Tendsto (fun j =>
                  (PParabolic.Existence.Internal.Evolution.memLp_eulerHStepProductProfile (hb := hb) hbt (Nat.succ_pos (φ j)) (u (φ j))).toLp
                    (PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile hbt (Nat.succ_pos (φ j)) (u (φ j))))
                  atTop (𝓝 Ujoint) ∧
                ∃ hscalar : ∀ j, MemLp
                    (PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos j) (w j))
                    2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
                  Tendsto (fun j => (hscalar (φ j)).toLp
                    (PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j))))
                    atTop (𝓝 Ujoint) ∧
                  TendstoInMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)
                    (fun j => PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))
                    atTop (fun y => Ujoint y) ∧
                  AEStronglyMeasurable (fun y => g y.1 y.2 (Ujoint y)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
                  (∀ q : ℝ≥0∞, MemLp (fun y => g y.1 y.2 (Ujoint y)) q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) ∧
                  (∀ j q, MemLp (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j))
                    q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) ∧
                  (∀ q : ℝ, 1 ≤ q → Tendsto (fun j => eLpNorm (fun y =>
                    PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g (u (φ j)) y -
                      g y.1 y.2 (Ujoint y)) (ENNReal.ofReal q) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) atTop (𝓝 0)) ∧
                  (∀ r : PParabolic.Exponent, ∃ hR : MemLp (fun y => g y.1 y.2 (Ujoint y)) r.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
                    ∃ hRs : ∀ j, MemLp (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j))
                      r.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
                    Tendsto (fun j => (hRs (φ j)).toLp
                      (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g (u (φ j))))
                      atTop (𝓝 (hR.toLp (fun y => g y.1 y.2 (Ujoint y))))) ∧
                  (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ∀ j,
                    PParabolic.Equation.Internal.Evolution.frozenTimeAverage hbt (Nat.succ_pos j) g
                      (PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos j) (w j)) y =
                    PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j) y) ∧
                  (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ j, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
                    Integrable (fun x => inner ℝ
                      (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j) (x, t))
                      (v.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
                    Integrable (fun x => PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j)
                      (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
                    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j) t v +
                      (∫ x, inner ℝ (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j) (x, t))
                        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
                      ∫ x, PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j) (x, t) *
                        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
                  ∃ (hRdual : MemLp (fun y => g y.1 y.2 (Ujoint y))
                      p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
                    (hRfinite : ∀ j, MemLp (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt
                      (Nat.succ_pos j) g (u j)) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
                    (hd : ∀ j, MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j))
                      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
                    (dlimit : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
                    (W : PParabolic.FunctionSpaces.Evolution.HPath D b T),
                    dlimit = PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR
                      (F, hRdual.toLp (fun y => g y.1 y.2 (Ujoint y))) ∧
                    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ j,
                      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j) t =
                        PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR
                          ((PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j)).toLp
                            (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j)),
                           (hRfinite j).toLp
                             (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j))) t) ∧
                    (∀ j, (hd j).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j)) =
                      PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR
                        ((PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j)).toLp
                          (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j)),
                         (hRfinite j).toLp (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j)))) ∧
                    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp hp hbt (Nat.succ_pos (φ j)) (u (φ j)) =
                      (hd (φ j)).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (d (φ j)))) ∧
                    (∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
                      Tendsto (fun j => L ((hd (φ j)).toLp
                        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (d (φ j)))))
                        atTop (𝓝 (L dlimit))) ∧
                    PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p W = U ∧
                    (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] W.interior ∧
                    W (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = q₀ ∧
                    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ‖W t‖ ≤ K) ∧
                    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ‖W t‖ ^ 2 ≤
                      (‖q₀‖ + 1) ^ 2 + C * (T - b) * |M| ^ p.conjugate) ∧
                    MemLp (fun t => dlimit t) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                    Integrable (fun t => dlimit t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp W (fun t => dlimit t) ∧
                    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
                      (1/2 : ℝ) * ‖W t‖^2 - (1/2 : ℝ) * ‖W s‖^2 =
                        ∫ τ, dlimit τ (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
                    PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb W (fun t => z t)
                      (fun y => Ujoint y) (fun y => G z y) ∧
                    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
                      Integrable (fun x => inner ℝ (F (x, t)) (v.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
                      Integrable (fun x => g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
                      dlimit t v + (∫ x, inner ℝ (F (x, t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
                        ∫ x, g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
                    (∀ v : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
                      Integrable (fun t => dlimit t (v t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                      Integrable (fun t => ∫ x, inner ℝ (F (x,t)) ((v t).gradientLp x)
                        ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                      Integrable (fun t => ∫ x, g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x)
                        ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                      (∫ t, dlimit t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
                        (∫ t, ∫ x, inner ℝ (F (x,t)) ((v t).gradientLp x)
                          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
                        ∫ t, ∫ x, g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x)
                          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                    (∀ v : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
                      let av := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt (Nat.succ_pos (φ j))
                        (fun t => v t)
                      (∀ j, (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (d (φ j)) t (av j t)
                        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
                        (∫ t, ∫ x, inner ℝ
                          (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)) (x,t))
                          ((av j t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
                        ∫ t, ∫ x, PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j))
                          g (u (φ j)) (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (av j t)) hp x)
                          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                      Tendsto (fun j => ∫ t,
                        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (d (φ j)) t (av j t)
                        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 (∫ t, dlimit t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
                      Tendsto (fun j => ∫ t, ∫ x, inner ℝ
                        (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)) (x,t))
                        ((av j t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
                        atTop (𝓝 (∫ t, ∫ x, inner ℝ (F (x,t)) ((v t).gradientLp x)
                          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
                      Tendsto (fun j => ∫ t, ∫ x, PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt
                        (Nat.succ_pos (φ j)) g (u (φ j)) (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (av j t)) hp x)
                        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
                        atTop (𝓝 (∫ t, ∫ x, g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x)
                          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) ∧
                    ∃ E : Set (PParabolic.FunctionSpaces.Evolution.Time b T), MeasurableSet E ∧ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) Eᶜ = 0 ∧
                      (∃ tj : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T,
                        StrictMono (fun j => (tj j).val) ∧
                        Tendsto (fun j => (tj j).val) atTop (𝓝 T) ∧
                        (∀ j, tj j ∈ E) ∧
                        (∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n,
                          StronglyMeasurable G ∧
                          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
                            (z t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => G (x,t)) ∧
                          (∀ j, F =ᵐ[(PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T).restrict
                            (univ ×ˢ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed (tj j)))]
                            (fun y => PParabolic.Equation.pFlux p (G y))) ∧
                          F =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] (fun y => PParabolic.Equation.pFlux p (G y)))) ∧
                      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
                        dlimit t v + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x))
                          (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
                        ∫ x, g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
                      ∀ t ∈ E,
                        Tendsto (fun j => PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos (φ j)) (u (φ j)) t)
                          atTop (𝓝 (W.interior t)) ∧
                        (∀ f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ,
                          (f = (fun τ => dlimit τ (z τ)) ∨
                           f = (fun τ => ∫ x, inner ℝ (F (x,τ)) ((z τ).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∨
                           f = (fun τ => ∫ x, g x τ (W.interior τ x) * W.interior τ x ∂PParabolic.FunctionSpaces.spatialMeasure D) ∨
                           (∃ j, f = (fun τ => ∫ x,
                             ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j))
                               (w (φ j)) (x,τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)) ∨
                           (∃ j, f = (fun τ => ∫ x,
                             PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g
                               (u (φ j)) (x,τ) * PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt
                               (Nat.succ_pos (φ j)) (u (φ j)) τ x ∂PParabolic.FunctionSpaces.spatialMeasure D))) →
                          Tendsto (fun r : ℝ =>
                            ((PParabolic.FunctionSpaces.Evolution.timeMeasure b T).real {τ | |τ.val-t.val| < r})⁻¹ *
                              ∫ τ in {τ : PParabolic.FunctionSpaces.Evolution.Time b T | |τ.val-t.val| < r}, |f τ-f t| ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
                            (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
                        (let k := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos (φ j)) t
                         let e := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos (φ j)) (k j).succ
                         Tendsto (fun j => (e j).val) atTop (𝓝 t.val) ∧
                         Tendsto (fun j => u (φ j) (k j).succ) atTop (𝓝 (W.interior t)) ∧
                         (∀ j,
                           ‖u (φ j) (k j).succ‖ ^ 2 / 2 +
                             (∑ i ∈ (Finset.univ : Finset (Fin (φ j+1))).filter (fun i => i ≤ k j),
                               ‖u (φ j) i.succ - u (φ j) i.castSucc‖ ^ 2) / 2 +
                             PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (φ j+1) *
                               ∑ i ∈ (Finset.univ : Finset (Fin (φ j+1))).filter (fun i => i ≤ k j),
                                 ‖w (φ j) i‖ ^ p.val =
                           ‖u (φ j) 0‖ ^ 2 / 2 + PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (φ j+1) *
                             ∑ i ∈ (Finset.univ : Finset (Fin (φ j+1))).filter (fun i => i ≤ k j),
                               ∫ x, PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos (φ j)) g i x
                                 (u (φ j) i.succ x) * u (φ j) i.succ x ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
                         (∀ j, |∫ τ, ∫ x,
                           PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g
                             (u (φ j)) (x,τ) * PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt
                             (Nat.succ_pos (φ j)) (u (φ j)) τ x
                             ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) (e j)| ≤
                           |M| * Real.sqrt ((PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ) * K *
                             PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (φ j+1))) ∧
                        Filter.limsup (fun j => ∫ τ, ∫ x,
                          ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j))
                            (w (φ j)) (x,τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D
                            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) atTop ≤
                          (∫ τ, ∫ x, g x τ (W.interior τ x) * W.interior τ x
                            ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) -
                            ‖W.interior t‖ ^ 2 / 2 + ‖q₀‖ ^ 2 / 2 ∧
                        (∫ τ, ∫ x, g x τ (W.interior τ x) * W.interior τ x
                          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) -
                          ‖W.interior t‖ ^ 2 / 2 + ‖q₀‖ ^ 2 / 2 =
                          ∫ τ, ∫ x, inner ℝ (F (x,τ)) ((z τ).gradientLp x)
                            ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
  classical
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  obtain ⟨AF, AR, hAF, hAR, C₁, C, Cδ, Binit, htail₀⟩ :=
    exists_euler_source_shortened_limsup hn ho hb p hp hDboundary b T hbt q₀ M g hg
  obtain ⟨hC₁, hC, hCδ, hBinit, v₀, u, w, d, htail₁⟩ := htail₀
  obtain ⟨hfamily, A, B, K, hA, hB, hK, hlimits⟩ := htail₁
  dsimp only at hlimits
  obtain ⟨hinit, hweighted, hchain, hstep, haction, hcanonical, hdist, hJhat, htail₂⟩ := hlimits
  obtain ⟨hVhat, hD, hbound, ht, hgap, U, φ, hφ, htail₃⟩ := htail₂
  obtain ⟨hhat, hbar, hUbound, z, hJz, hJae, hweak, hU2, htail₄⟩ := htail₃
  obtain ⟨hhat2, hbar2, G, hGsec, hGstep, hgrad, F, hF, htail₅⟩ := htail₄
  obtain ⟨Ujoint, hUjoint, hUscalar, hHjoint, hscalar, hscalarlim, hmeasure, hRm, htail₆⟩ := htail₅
  obtain ⟨hR, hRs, hRlim, hRclasses, hRsame, hfinite, hRdual, hRfinite, htail₇⟩ := htail₆
  obtain ⟨hd, dlimit, W, hdlimit, hdae, hdclass, hcanonicalClass, hdweak, htail₈⟩ := htail₇
  obtain ⟨hWclass, hshared, hinitial, hWbound, hWsq, hdlimitMem, hpair, hderiv, htail₉⟩ := htail₈
  obtain ⟨hrawenergy, hrep, hPDE, hintegrated, hav, E, hE, hfull, hgood⟩ := htail₉
  let a := fun j => (PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt
    (Nat.succ_pos (φ j)) (w (φ j))).toLp
      (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))
  have ha (j : ℕ) : a j =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T]
      PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)) :=
    MemLp.coeFn_toLp _
  have hflux (j : ℕ) : PParabolic.Equation.Internal.pFluxLp p (a j) =
      (PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j))).toLp
        (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j))) := by
    apply Lp.ext
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p (a j), ha j,
      (PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j))).coeFn_toLp]
      with y h1 h2 h3
    rw [h1, h2, h3]
    rfl
  have hFweak : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
      Tendsto (fun j => L (PParabolic.Equation.Internal.pFluxLp p (a j))) atTop (𝓝 (L F)) := by
    intro L
    simpa only [hflux] using! hF L
  have hphysical (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
      (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      (∫ y in univ ×ˢ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t), f y
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ τ, ∫ x, f (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
      unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      infer_instance
    have hm : (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T).restrict
        (univ ×ˢ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) =
        (PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
      rw [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure, ← Measure.prod_restrict, Measure.restrict_univ]
      rfl
    rw [hm]
    exact integral_prod_symm _ (hf.mono_measure (by
      rw [← hm]
      exact Measure.restrict_le_self))
  have hsec : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      G z (x,τ) = (z τ).gradientLp x := hGsec z
  have hFpair : Integrable (fun y => inner ℝ (F y) (G z y)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp F) (Lp.memLp (G z))
  have hlocal (t : PParabolic.FunctionSpaces.Evolution.Time b T) (htE : t ∈ E) :
      F =ᵐ[(PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T).restrict
        (univ ×ˢ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))]
        (fun y => PParabolic.Equation.pFlux p (G z y)) := by
    let s : Set (PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) := univ ×ˢ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    have hgradInt (j : ℕ) : Integrable
        (fun y => ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j))
          (w (φ j)) y‖ ^ p.val) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
      simpa only [PParabolic.Exponent.q_toReal] using
        (PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j))
          (w (φ j))).integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    have he (j : ℕ) : (∫ y in s, ‖a j y‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
        ∫ τ, ∫ x, ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j))
          (w (φ j)) (x,τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
      rw [show (∫ y in s, ‖a j y‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
        ∫ y in s, ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j))
          (w (φ j)) y‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T from
        integral_congr_ae (Filter.EventuallyEq.fun_comp (ae_restrict_of_ae (ha j)) (fun v => ‖v‖ ^ p.val))]
      exact hphysical _ (hgradInt j) t
    have hlimit : (∫ y in s, inner ℝ (F y) (G z y) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
        ∫ τ, ∫ x, inner ℝ (F (x,τ)) ((z τ).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
      rw [hphysical _ hFpair t]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hsec] with τ hτ
      apply integral_congr_ae
      filter_upwards [hτ] with x hx
      rw [hx]
    have hbdd : IsBoundedUnder (· ≤ ·) atTop
        (fun j => ∫ y in s, ‖a j y‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
      apply isBoundedUnder_of_eventually_le (a := (‖q₀‖ + 1) ^ 2 + C * (T - b) * |M| ^ p.conjugate)
      apply Eventually.of_forall
      intro j
      have hboundV := hfamily.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (φ j)
      have hle : (∫ y in s, ‖a j y‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
          ∫ y, ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j))
            (w (φ j)) y‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
        calc
          _ ≤ ∫ y, ‖a j y‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
            integral_mono_measure Measure.restrict_le_self
              (ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg _) _) (by
                simpa only [PParabolic.Exponent.q_toReal] using
                  (Lp.memLp (a j)).integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne)
          _ = _ := integral_congr_ae ((ha j).mono fun y hy => congrArg (fun v => ‖v‖ ^ p.val) hy)
      exact hle.trans (by rw [PParabolic.Existence.Internal.Evolution.integral_gradientStepProductProfile]; exact hboundV)
    have hdiag : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        (∫ y in s, ‖a j y‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
          (∫ y in s, inner ℝ (F y) (G z y) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) + ε := by
      intro ε hε
      have hl : limsup (fun j => ∫ y in s, ‖a j y‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) atTop ≤
          ∫ y in s, inner ℝ (F y) (G z y) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
        simp only [he, hlimit]
        exact (hgood t htE).2.2.2.1.trans_eq (hgood t htE).2.2.2.2
      exact (eventually_lt_add_pos_of_limsup_le hbdd hl hε).mono (fun _ hj => hj.le)
    exact restricted_minty p s a (G z) F hgrad hFweak hdiag
  obtain ⟨tj, htj, htlim, htE⟩ := good_time_sequence hbt E hE hfull
  have hall : F =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T]
      (fun y => PParabolic.Equation.pFlux p (G z y)) := by
    have hlocals : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ∀ j,
        y ∈ univ ×ˢ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed (tj j)) →
          F y = PParabolic.Equation.pFlux p (G z y) := by
      apply ae_all_iff.mpr
      intro j
      exact (ae_restrict_iff' (MeasurableSet.univ.prod (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _))).mp
        (hlocal (tj j) (htE j))
    filter_upwards [hlocals] with y hy
    obtain ⟨j, hj⟩ := (htlim.eventually (lt_mem_nhds y.2.property.2)).exists
    exact hy j ⟨mem_univ _, y.2.property.1, hj.le⟩
  have hequation : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      dlimit t v + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x))
        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    filter_upwards [PParabolic.Existence.Internal.Evolution.ae_spatial_sections_of_ae_spaceTime hall, hsec, hPDE] with t hFt hGt hPt
    intro v
    have heq : (∫ x, inner ℝ (F (x,t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hFt, hGt] with x hx hGx
      rw [hx, hGx]
    rw [← heq]
    exact (hPt v).2.2
  exact ⟨AF, AR, hAF, hAR, C₁, C, Cδ, Binit, hC₁, hC, hCδ, hBinit,
    v₀, u, w, d, hfamily, A, B, K, hA, hB, hK, hinit, hweighted, hchain,
    hstep, haction, hcanonical, hdist, hJhat, hVhat, hD, hbound, ht, hgap,
    U, φ, hφ, hhat, hbar, hUbound, z, hJz, hJae, hweak, hU2, hhat2, hbar2,
    G, hGsec, hGstep, hgrad, F, hF, Ujoint, hUjoint, hUscalar, hHjoint,
    hscalar, hscalarlim, hmeasure, hRm, hR, hRs, hRlim, hRclasses, hRsame,
    hfinite, hRdual, hRfinite, hd, dlimit, W, hdlimit, hdae, hdclass,
    hcanonicalClass, hdweak, hWclass, hshared, hinitial, hWbound, hWsq,
    hdlimitMem, hpair, hderiv, hrawenergy, hrep, hPDE, hintegrated, hav,
    E, hE, hfull, ⟨tj, htj, htlim, htE, ⟨(fun y => G z y), Lp.stronglyMeasurable (G z),
      hsec.mono (fun _ h => Filter.EventuallyEq.symm h), fun j => hlocal (tj j) (htE j), hall⟩⟩,
    hequation, hgood⟩

end Wiener.Evolution.LimitPassages
end
