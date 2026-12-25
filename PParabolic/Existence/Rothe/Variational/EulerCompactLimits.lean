/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The compactness argument combines the original Euler family with affine and
step-function approximations to identify common limits. -/
module
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletTimeCompactness
public import PParabolic.Existence.Rothe.Variational.EulerTimeTranslations
public import PParabolic.Existence.Rothe.Variational.EulerGapConvergence
public import PParabolic.FunctionSpaces.TimeDependent.BochnerDirichlet
public import PParabolic.Existence.Rothe.Variational.EulerProductProfiles
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Common limits along one original Euler family.

The original equations, initial approximations and every finite-family budget
are retained literally. A strong H subsequence is refined by original time-V
weak extraction and then by physical product-flux weak extraction. Continuous
dual separation proves Jz = h. The source H bound upgrades convergence to L2,
and equal-exponent product Fubini identifies the joint scalar limit.
The nonlinear flux limit, limiting PDE, and energy inequality are not part of
this compactness result. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.Evolution
open scoped ENNReal Topology BigOperators
namespace Wiener.Evolution

/-- Finite-time Hölder followed by the source uniform-bound interpolation.
The shared bound is on H norms, and the input exponent can be below two. -/
private theorem tendsto_timeLp_of_uniform_bound
    {E : Type*} [NormedAddCommGroup E] {b T : ℝ} (p : PParabolic.Exponent)
    (f : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → E) (hf : ∀ j, MemLp (f j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (U : Lp E p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) {K : ℝ}
    (hb : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖f j t‖ ≤ K)
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖U t‖ ≤ K)
    (hlim : Tendsto (fun j => (hf j).toLp (f j)) atTop (𝓝 U))
    (r : PParabolic.Exponent) :
    ∃ hUr : MemLp (fun t => U t) r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      ∃ hfr : ∀ j, MemLp (f j) r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        Tendsto (fun j => (hfr j).toLp (f j)) atTop (𝓝 (hUr.toLp (fun t => U t))) := by
  let d := fun j t => f j t - U t
  have hd (j : ℕ) : MemLp (d j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := (hf j).sub (Lp.memLp U)
  have hdLp (j : ℕ) : (hd j).toLp (d j) = (hf j).toLp (f j) - U := by
    change (MemLp.sub (hf j) (Lp.memLp U)).toLp (f j - fun t => U t) = _
    rw [MemLp.toLp_sub (hf j) (Lp.memLp U), Lp.toLp_coeFn]
  have hnorm : Tendsto (fun j => ‖(hd j).toLp (d j)‖) atTop (𝓝 0) := by
    simp_rw [hdLp]
    simpa only [sub_self, norm_zero] using (hlim.sub_const U).norm
  have hmoment : Tendsto (fun j => ∫ t, ‖d j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 0) := by
    have heq (j : ℕ) : (∫ t, ‖d j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = ‖(hd j).toLp (d j)‖ ^ p.val := by
      rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p]
      exact (integral_congr_ae ((hd j).coeFn_toLp.fun_comp fun x => ‖x‖ ^ p.val)).symm
    simp_rw [heq]
    simpa only [Real.zero_rpow p.pos.ne'] using hnorm.rpow_const (Or.inr p.pos.le)
  have hfirst : Tendsto (fun j => ∫ t, ‖d j t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 0) := by
    have hroot := hmoment.rpow_const (Or.inr (inv_pos.mpr p.pos).le)
    have hu : Tendsto (fun j => (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).real Set.univ ^ (1 / p.conjugate) *
        (∫ t, ‖d j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ^ p.val⁻¹) atTop (𝓝 0) := by
      simpa only [Real.zero_rpow (inv_pos.mpr p.pos).ne', mul_zero] using
        hroot.const_mul ((PParabolic.FunctionSpaces.Evolution.timeMeasure b T).real Set.univ ^ (1 / p.conjugate))
    apply squeeze_zero (fun j => integral_nonneg fun t => norm_nonneg _) (fun j => ?_) hu
    have hc : p.val.HolderConjugate p.conjugate := Real.HolderConjugate.conjExponent p.one_lt
    have hh := integral_mul_le_Lp_mul_Lq_of_nonneg
      (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) hc.symm
      (f := fun _ => (1 : ℝ)) (g := fun t => ‖d j t‖)
      (Eventually.of_forall fun _ => zero_le_one)
      (Eventually.of_forall fun _ => norm_nonneg _) (memLp_const 1) (hd j).norm
    simpa only [one_mul, Real.one_rpow, integral_const, smul_eq_mul, mul_one, one_div] using hh
  have hdb (j : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖d j t‖ ≤ 2 * K := by
    filter_upwards [hb j, hU] with t ht hUt
    exact (norm_sub_le _ _).trans (by linarith only [ht, hUt])
  have he := PParabolic.Analysis.Internal.tendsto_eLpNorm_zero_of_uniform_bound r.one_lt.le
    (fun j => (hd j).integrable (inferInstance : Fact (1 ≤ p.q)).out) hdb hfirst
  have hfr (j : ℕ) : MemLp (f j) r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    MemLp.of_bound (hf j).aestronglyMeasurable K (hb j)
  have hUr : MemLp (fun t => U t) r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    MemLp.of_bound (Lp.memLp U).aestronglyMeasurable K hU
  refine ⟨hUr, hfr, ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hfin (j : ℕ) : eLpNorm (d j) r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≠ ∞ :=
    ((hfr j).sub hUr).eLpNorm_ne_top
  have hreal := (ENNReal.tendsto_toReal_zero_iff hfin).mpr he
  convert hreal using 1
  ext j
  rw [← MemLp.toLp_sub, Lp.norm_toLp]
  rfl

private theorem reindex_timeLp_tendsto
    {E : Type*} [NormedAddCommGroup E] {b T : ℝ} {q r : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (hqr : q = r) (f : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → E) (v : PParabolic.FunctionSpaces.Evolution.Time b T → E)
    (hv : MemLp v q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hf : ∀ j, MemLp (f j) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (ht : Tendsto (fun j => (hf j).toLp (f j)) atTop (𝓝 (hv.toLp v))) :
    ∃ hvr : MemLp v r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      ∃ hfr : ∀ j, MemLp (f j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        Tendsto (fun j => (hfr j).toLp (f j)) atTop (𝓝 (hvr.toLp v)) := by
  cases hqr
  exact ⟨hv, hf, ht⟩

private theorem productLp_eq_of_ae_sections
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {q : ℝ≥0∞} (f g : Lp E q (μ.prod ν))
    (h : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, f (x, t) = g (x, t)) : f = g := by
  apply Lp.ext
  have hm : MeasurableSet {z : α × β | f z = g z} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable f).measurable (Lp.stronglyMeasurable g).measurable
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr h)

private theorem exists_spaceTimeLtwo_equiv
    {n : ℕ} {D : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D) (b T : ℝ) :
    ∃ e : Lp ℝ 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≃ₗᵢ[ℝ]
        Lp (PParabolic.FunctionSpaces.ValueLp D) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      (∀ f, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (e f t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f (x, t)) ∧
      (∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (v t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => e.symm v (x, t)) := by
  let two : PParabolic.Exponent := ⟨2, by norm_num⟩
  have htwo : two.q = 2 := by norm_num [two, PParabolic.Exponent.q]
  have transport (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q = 2)
      (he : ∃ e : Lp ℝ q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≃ₗᵢ[ℝ]
          Lp (Lp ℝ q (PParabolic.FunctionSpaces.spatialMeasure D)) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        (∀ f, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (e f t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f (x, t)) ∧
        (∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (v t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => e.symm v (x, t))) :
      ∃ e : Lp ℝ 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≃ₗᵢ[ℝ] Lp (PParabolic.FunctionSpaces.ValueLp D) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        (∀ f, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (e f t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f (x, t)) ∧
        (∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (v t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => e.symm v (x, t)) := by
    cases hq
    exact he
  exact transport two.q htwo (PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hb b T two)

variable {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (p : PParabolic.Exponent)
  (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)

/-- One actual Euler family and one strict common subsequence carry the original
weak V limit, canonical strong H limit at p and two, weak physical gradient and
flux limits, and strong joint scalar L2 limit. The complete original Euler
conjunction is retained before the compactness conclusions. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.exists_euler_common_limits
    (hDboundary : PParabolic.Analysis.HasLipschitzBoundary D) (b T : ℝ) (hbt : b < T)
    (q₀ : PParabolic.FunctionSpaces.ValueLp D) (M : ℝ) (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g) :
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
                    atTop (fun y => Ujoint y) := by
  obtain ⟨C₁, C, Cδ, Binit, _hC₁, _hC, _hCδ, _hBinit, v₀, u, w, d, hfamily⟩ :=
    PParabolic.Existence.Internal.Evolution.exists_euler_approximation_family hn ho hb p hp hDboundary b T hbt q₀ M g hg
  have hfamilySaved := hfamily
  dsimp only at hfamily
  obtain ⟨_, _, hinit, hweighted, _, _, hchain, hstep, haction, _, _, hJhat, _, _, hdist,
    hmem, _, hknots, _, _, hjumps, hVbar, hD, hVhat, _⟩ := hfamily
  let Vknots : (j : ℕ) → Fin ((j + 1) + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
    fun j => Fin.cases (v₀ j) (w j)
  let Vhat := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (Vknots j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  let Uhat := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (u j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  let Ubar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (fun k => u j k.succ)
  let UhatLp := fun j => (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (Nat.succ_pos j) (u j) p.q).toLp (Uhat j)
  let UbarLp := fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos j)
    (fun k => u j k.succ) p.q).toLp (Ubar j)
  let E := (‖q₀‖ + 1) ^ 2 + C * (T - b) * |M| ^ p.conjugate
  let A := (2 : ℝ) ^ (p.val - 1) * (Binit + 2 * E)
  let B := Cδ * ((‖q₀‖ + 1) ^ 2 + (T - b) * |M| ^ p.conjugate)
  have hA0 : 0 ≤ A := (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _).trans (hVhat 0)
  have hB0 : 0 ≤ B := (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _).trans (hD 0)
  have hcanonical (j : ℕ) : PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j) (u j) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j) := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative, PParabolic.Existence.Internal.Evolution.affineDualSlopes_eq_of_action hn p ho hb hp (u j) (d j) (haction j)]
  have hDcanonical (j : ℕ) : (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j)
      (u j) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B := by
    rw [hcanonical]
    exact hD j
  have hVknots (j : ℕ) (k : Fin ((j + 1) + 1)) : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (Vknots j k)) hp) = u j k := by
    refine Fin.cases ?_ (fun k => ?_) k
    · exact (hchain j).1.symm
    · exact (hstep j k).1.symm
  have hfun (j : ℕ) : (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (Vknots j k)) hp)) = u j := funext (hVknots j)
  have hDknots (j : ℕ) : (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j)
      (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (Vknots j k)) hp)) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B := by
    rw [hfun]
    exact hDcanonical j
  have hmod := PParabolic.Existence.Internal.Evolution.uniform_affineTimeTranslation_H_modulus hn p ho hb hp hbt Vknots A B hVhat hDknots
  simp_rw [hfun] at hmod
  have hm (j : ℕ) : AEStronglyMeasurable (Uhat j) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (Nat.succ_pos j) (u j) p.q).aestronglyMeasurable
  have hbound (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) : ‖Uhat j t‖ ≤ Real.sqrt E :=
    PParabolic.FunctionSpaces.Internal.Evolution.norm_affineProfile_le hbt (Nat.succ_pos j) (u j)
      (fun k => Real.le_sqrt_of_sq_le (hknots j k)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have htrans : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ ρ : ℝ, ∀ hρ : 0 < ρ, ρ < min δ (T - b) → ∀ j,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ), ‖Uhat j (PParabolic.FunctionSpaces.Evolution.timeShift hρ.le t) - Uhat j (PParabolic.FunctionSpaces.Evolution.timeRestrict hρ.le t)‖
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤ η := hmod
  have ht : TotallyBounded (range UhatLp) :=
    PParabolic.FunctionSpaces.DirichletSpace.totallyBounded_range_timeLp hp hbt Vhat
      (fun j => PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (Nat.succ_pos j) (Vknots j) p.q) A hVhat Uhat hm hbound
      (fun j => Eventually.of_forall fun t => hJhat j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) htrans
  have hgap (r : ℝ) (hr : 1 ≤ r) : Tendsto (fun j => eLpNorm (fun t => Uhat j t - Ubar j t)
      (ENNReal.ofReal r) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) :=
    PParabolic.Existence.Internal.Evolution.tendsto_eLpNorm_affineProfile_sub_step_zero hbt u E E hknots hjumps r hr
  have hdistgap : Tendsto (fun j => dist (UhatLp j) (UbarLp j)) atTop (𝓝 0) := by
    have hfin (j : ℕ) : eLpNorm (fun t => Uhat j t - Ubar j t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≠ ∞ :=
      (PParabolic.Existence.Internal.Evolution.memLp_affineProfile_sub_step hbt (Nat.succ_pos j) (u j) p.q).eLpNorm_ne_top
    have hreal := (ENNReal.tendsto_toReal_zero_iff hfin).mpr (hgap p.val p.one_lt.le)
    convert hreal using 1
    ext j
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
    rfl
  obtain ⟨U, _, φ, hφ, hlim⟩ :=
    (ht.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq
      (fun j => subset_closure (mem_range_self j))
  have hbarlim : Tendsto (UbarLp ∘ φ) atTop (𝓝 U) :=
    hlim.congr_dist (hdistgap.comp hφ.tendsto_atTop)
  have hlimitbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖U t‖ ≤ Real.sqrt E :=
    PParabolic.FunctionSpaces.Internal.Evolution.ae_norm_le_of_tendsto_timeLp p (fun j => Uhat (φ j))
      (fun j => hm (φ j)) (fun j => hbound (φ j)) U hlim
  let Vbar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (w j)
  have hVm (j : ℕ) : MemLp (Vbar j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos j) (w j) p.q
  obtain ⟨z, ψ, hψ, hz⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_timeDirichlet_weak_subsequence_of_integral_bound b T
    (fun j => Vbar (φ j)) (fun j => hVm (φ j)) ⟨E, fun j => hVbar (φ j)⟩
  let σ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  have hhatσ := hlim.comp hψ.tendsto_atTop
  have hbarσ := hbarlim.comp hψ.tendsto_atTop
  let J : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
      Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  have hJbar (j : ℕ) : J ((hVm j).toLp (Vbar j)) = UbarLp j := by
    apply Lp.ext
    filter_upwards [(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).coeFn_compLpL
      ((hVm j).toLp (Vbar j)), (hVm j).coeFn_toLp,
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos j)
        (fun k => u j k.succ) p.q).coeFn_toLp] with t h1 h2 h3
    rw [h1, h2, h3]
    exact (hstep j (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos j) t)).1.symm
  have hJz : J z = U := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    intro L
    have hw := hz (L.comp J)
    have hs := L.continuous.tendsto U |>.comp hbarσ
    have heq : (fun j => (L.comp J) ((hVm (σ j)).toLp (Vbar (σ j)))) =
        (fun j => L (UbarLp (σ j))) := by
      funext j
      exact congrArg L (hJbar (σ j))
    change Tendsto (fun j => (L.comp J) ((hVm (σ j)).toLp (Vbar (σ j))))
      atTop (𝓝 ((L.comp J) z)) at hw
    rw [heq] at hw
    exact tendsto_nhds_unique hw hs
  have hJae : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp) = U t := by
    have hj := (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).coeFn_compLpL z
    rw [hJz] at hj
    exact hj.symm
  let two : PParabolic.Exponent := ⟨2, by norm_num⟩
  obtain ⟨hUtwo, hhatTwo, hhat2⟩ := Wiener.Evolution.tendsto_timeLp_of_uniform_bound p (fun j => Uhat (σ j))
    (fun j => PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (Nat.succ_pos (σ j)) (u (σ j)) p.q) U
    (fun j => Eventually.of_forall (hbound (σ j))) hlimitbound hhatσ two
  obtain ⟨hUtwoBar, hbarTwo, hbar2⟩ := Wiener.Evolution.tendsto_timeLp_of_uniform_bound p (fun j => Ubar (σ j))
    (fun j => PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos (σ j))
      (fun k => u (σ j) k.succ) p.q) U
    (fun j => Eventually.of_forall fun t =>
      Real.le_sqrt_of_sq_le (hknots (σ j) (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos (σ j)) t).succ))
    hlimitbound hbarσ two
  have htwo : two.q = 2 := by norm_num [two, PParabolic.Exponent.q]
  obtain ⟨hU2, _, hhat2'⟩ := Wiener.Evolution.reindex_timeLp_tendsto htwo (fun j => Uhat (σ j))
    (fun t => U t) hUtwo hhatTwo hhat2
  obtain ⟨_, _, hbar2'⟩ := Wiener.Evolution.reindex_timeLp_tendsto htwo (fun j => Ubar (σ j))
    (fun t => U t) hUtwoBar hbarTwo hbar2
  let flux := fun j =>
    (PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j)).toLp
      (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j))
  have hfluxbound (j : ℕ) : ‖flux j‖ ≤ E ^ p.conjugate⁻¹ := by
    rw [Lp.norm_toLp]
    have hh := (PParabolic.Existence.Internal.Evolution.gradient_flux_step_product_eLpNorm_bounds hbt (Nat.succ_pos j) (w j) (hVbar j)).2
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg ((sq_nonneg ‖u 0 0‖).trans (hknots 0 0)) _)] at hr
    exact hr
  obtain ⟨F, τ, hτ, hF⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTime_weak_subsequence hb b T p.dual
    (fun j => flux (σ j)) ⟨E ^ p.conjugate⁻¹, fun j => hfluxbound (σ j)⟩
  obtain ⟨G, hGsec, _, _⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeGradientLinearIsometry (hn := hn) (p := p) (ho := ho) (hb := hb) b T
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hGstep (j : ℕ) : G ((hVm j).toLp (Vbar j)) =
      (PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt (Nat.succ_pos j) (w j)).toLp
        (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos j) (w j)) := by
    apply Wiener.Evolution.productLp_eq_of_ae_sections
    have hprod := (Measure.measurePreserving_swap
      (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae
      (PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt (Nat.succ_pos j) (w j)).coeFn_toLp
    have hs := Measure.ae_ae_of_ae_prod hprod
    filter_upwards [hGsec ((hVm j).toLp (Vbar j)), (hVm j).coeFn_toLp, hs] with t ht hv hg
    rw [hv] at ht
    filter_upwards [ht, hg] with x hx hgx
    exact hx.trans hgx.symm
  have hgrad (L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))) :
      Tendsto (fun j => L
        ((PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt (Nat.succ_pos (σ (τ j)))
          (w (σ (τ j)))).toLp
          (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (σ (τ j))) (w (σ (τ j))))))
        atTop (𝓝 (L (G z))) := by
    have hh := (hz (L.comp G.toContinuousLinearMap)).comp hτ.tendsto_atTop
    change Tendsto (fun j => L (G ((hVm (σ (τ j))).toLp (Vbar (σ (τ j))))))
      atTop (𝓝 (L (G z))) at hh
    simpa only [hGstep] using hh
  obtain ⟨e, hesec, heinverse⟩ := Wiener.Evolution.exists_spaceTimeLtwo_equiv hb b T
  let U2 := hU2.toLp (fun t => U t)
  let Ujoint := e.symm U2
  have hUjoint : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      Ujoint (x, t) = U t x := by
    filter_upwards [heinverse U2, hU2.coeFn_toLp] with t ht hUt
    rw [hUt] at ht
    exact ht.symm
  have hUscalar : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      Ujoint (x, t) = (z t).scalarLp x := by
    filter_upwards [hUjoint, hJae] with t ht hJt
    filter_upwards [ht, PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (z t)] with x hx hzx
    rw [← hJt] at hx
    exact hx.trans hzx
  let H2 := fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos j)
    (fun k => u j k.succ) 2).toLp (Ubar j)
  let Hjoint := fun j =>
    (PParabolic.Existence.Internal.Evolution.memLp_eulerHStepProductProfile (hb := hb) hbt (Nat.succ_pos j) (u j)).toLp
      (PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile hbt (Nat.succ_pos j) (u j))
  have hHjoint (j : ℕ) : e.symm (H2 j) = Hjoint j := by
    apply Wiener.Evolution.productLp_eq_of_ae_sections
    have hp := (Measure.measurePreserving_swap
      (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae
        (PParabolic.Existence.Internal.Evolution.memLp_eulerHStepProductProfile (hb := hb) hbt (Nat.succ_pos j) (u j)).coeFn_toLp
    filter_upwards [heinverse (H2 j),
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos j) (fun k => u j k.succ) 2).coeFn_toLp,
      Measure.ae_ae_of_ae_prod hp] with t ht hH htprod
    rw [hH] at ht
    filter_upwards [ht, htprod] with x hx hprod
    exact hx.symm.trans hprod.symm
  have hjointlim : Tendsto (fun j => Hjoint (σ (τ j))) atTop (𝓝 Ujoint) := by
    have hh := e.symm.continuous.tendsto U2 |>.comp (hbar2'.comp hτ.tendsto_atTop)
    change Tendsto (fun j => e.symm (H2 (σ (τ j)))) atTop (𝓝 Ujoint) at hh
    simpa only [hHjoint] using hh
  have hscalarAE (j : ℕ) : PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos j) (w j)
      =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile hbt (Nat.succ_pos j) (u j) := by
    have hs : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ k : Fin (j + 1),
        (w j k).scalarLp x = u j k.succ x := by
      apply ae_all_iff.mpr
      intro k
      have hh := (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (w j k)).symm
      rw [← (hstep j k).1] at hh
      exact hh
    filter_upwards [(Measure.quasiMeasurePreserving_fst
      (μ := PParabolic.FunctionSpaces.spatialMeasure D) (ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).ae hs] with y hy
    exact hy (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos j) y.2)
  have hscalar (j : ℕ) : MemLp
      (PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos j) (w j)) 2
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (PParabolic.Existence.Internal.Evolution.memLp_eulerHStepProductProfile (hb := hb) hbt (Nat.succ_pos j) (u j)).ae_eq (hscalarAE j).symm
  have hscalarClass (j : ℕ) : (hscalar j).toLp
      (PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos j) (w j)) = Hjoint j := by
    apply Lp.ext
    exact (hscalar j).coeFn_toLp.trans ((hscalarAE j).trans
      (PParabolic.Existence.Internal.Evolution.memLp_eulerHStepProductProfile (hb := hb) hbt (Nat.succ_pos j) (u j)).coeFn_toLp.symm)
  have hscalarlim : Tendsto (fun j => (hscalar (σ (τ j))).toLp
      (PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos (σ (τ j))) (w (σ (τ j)))))
      atTop (𝓝 Ujoint) := by
    simpa only [hscalarClass] using hjointlim
  have hmeasure := tendstoInMeasure_of_tendsto_Lp
    (μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) hscalarlim
  have hmeasureActual := hmeasure.congr
    (fun j => (hscalar (σ (τ j))).coeFn_toLp) (EventuallyEq.refl _ _)
  refine ⟨C₁, C, Cδ, Binit, _hC₁, _hC, _hCδ, _hBinit, v₀, u, w, d,
    hfamilySaved, A, B, Real.sqrt E, hA0, hB0, Real.sqrt_nonneg E, ?_⟩
  dsimp only
  exact ⟨hinit, hweighted, hchain, hstep, haction, hcanonical, hdist,
    (fun j t => hJhat j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)), hVhat, hDcanonical, hbound, ht, hgap,
    U, σ ∘ τ, hσ.comp hτ, hhatσ.comp hτ.tendsto_atTop, hbarσ.comp hτ.tendsto_atTop,
    hlimitbound, z, hJz, hJae, (fun L => (hz L).comp hτ.tendsto_atTop), hU2,
    hhat2'.comp hτ.tendsto_atTop, hbar2'.comp hτ.tendsto_atTop,
    G, hGsec, hGstep, hgrad, F, hF, Ujoint, hUjoint, hUscalar,
    hjointlim, hscalar, hscalarlim, hmeasureActual⟩

end Wiener.Evolution
end
