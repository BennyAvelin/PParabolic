/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.FluxLimit
public import PParabolic.Equation.Weak.AveragedResidual.JointTimeIdentity
public import PParabolic.Equation.Weak.AveragedResidual.Pairing
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak


/-! Backward flux pairings are the forward Steklov pairings after translating
 time by the averaging width. -/
public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology

namespace Wiener.LocalEnergy.Weak
open AveragedResidual Renormalized

/-- A backward Steklov mean at `t+h` is the forward mean at `t`. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.backward_average_eq_forward_shift
    (f : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f (t+h) = PParabolic.Analysis.Internal.movingTimeAverage h f t := by
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_window f hh.le (t+h)]
  have ht : (t+h)-h = t := by ring
  rw [ht, PParabolic.Analysis.Internal.movingTimeAverage, smul_eq_mul]
  congr 1
  have hpre : (fun r : ℝ => t+r) ⁻¹' Ioc t (t+h) = Ioc 0 h := by
    ext r
    simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor <;> intro hr <;> constructor <;> linarith
  calc
    (∫ s in Ioc t (t+h), f s) =
        ∫ r in (fun r : ℝ => t+r) ⁻¹' Ioc t (t+h), f (t+r) := by
      exact ((measurePreserving_add_left (volume : Measure ℝ) t).setIntegral_preimage_emb
        (MeasurableEquiv.addLeft t).measurableEmbedding f (Ioc t (t+h))).symm
    _ = ∫ r in Ioc 0 h, f (t+r) := by rw [hpre]

/-- The scalar product under a backward translation is exactly the
forward-shifted product. This is the change of variables used for the averaged
flux and the capped test gradient. -/
private theorem backward_pairing_integral_eq_forward_shift
    {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent)
    (F H : PParabolic.Space n × ℝ → ℝ)
    (hF : MemLp F p.dual.q ((volume.restrict D).prod volume))
    (hH : MemLp H p.q ((volume.restrict D).prod volume)) (h : ℝ) :
    (∫ z, F (z.1,z.2-h)*H z ∂((volume.restrict D).prod volume)) =
      ∫ z, F z*H (z.1,z.2+h) ∂((volume.restrict D).prod volume) := by
  simpa only [sub_eq_add_neg, neg_neg] using
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integral_eq (volume.restrict D)
      p.dual p p.holder_conjugate (-h) F H hF hH)

/-- The same time-translation identity for the physical Hilbert flux pairing. -/
private theorem backward_inner_pairing_integral_eq_forward_shift
    {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent)
    (F H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hF : MemLp F p.dual.q ((volume.restrict D).prod volume))
    (hH : MemLp H p.q ((volume.restrict D).prod volume)) (h : ℝ) :
    (∫ z, inner ℝ (F (z.1,z.2-h)) (H z) ∂((volume.restrict D).prod volume)) =
      ∫ z, inner ℝ (F z) (H (z.1,z.2+h)) ∂((volume.restrict D).prod volume) := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hinner (A B : PParabolic.HilbertVec n) :
      (∑ i : Fin n, A i*B i) = inner ℝ A B := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hFleft := hF.comp_measurePreserving
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving (volume.restrict D) (-h))
  have hHright := hH.comp_measurePreserving
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving (volume.restrict D) h)
  have hleft :
      (∫ z, inner ℝ (F (z.1,z.2-h)) (H z) ∂((volume.restrict D).prod volume)) =
      ∑ i : Fin n, ∫ z, F (z.1,z.2-h) i * H z i
        ∂((volume.restrict D).prod volume) := by
    calc
      _ = ∫ z, ∑ i : Fin n, F (z.1,z.2-h) i * H z i
          ∂((volume.restrict D).prod volume) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z =>
          (hinner (F (z.1,z.2-h)) (H z)).symm
      _ = _ := integral_finsetSum Finset.univ (fun i _ =>
        ((hFleft.eval_piLp i).integrable_mul (hH.eval_piLp i)))
  have hright :
      (∫ z, inner ℝ (F z) (H (z.1,z.2+h)) ∂((volume.restrict D).prod volume)) =
      ∑ i : Fin n, ∫ z, F z i * H (z.1,z.2+h) i
        ∂((volume.restrict D).prod volume) := by
    calc
      _ = ∫ z, ∑ i : Fin n, F z i * H (z.1,z.2+h) i
          ∂((volume.restrict D).prod volume) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z =>
          (hinner (F z) (H (z.1,z.2+h))).symm
      _ = _ := integral_finsetSum Finset.univ (fun i _ =>
        ((hF.eval_piLp i).integrable_mul (hHright.eval_piLp i)))
  rw [hleft, hright]
  apply Finset.sum_congr rfl
  intro i _
  exact backward_pairing_integral_eq_forward_shift p (fun z => F z i)
    (fun z => H z i) (hF.eval_piLp i) (hH.eval_piLp i) h

/-- Assuming `hU` and `hV` give local energy data for the two functions, the
forward averaged p-flux converges when paired with the forward averaged
capped-difference gradient and the cutoff translated by the averaging width.
This is the forward form of the backward Steklov spatial term. -/
private theorem HasEnergyOn.capped_difference_flux_pairing_tendsto_shifted_cutoff
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {a b : ℝ}
    {U V : PParabolic.Space n × ℝ → ℝ} {GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b U GU) (hV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b V GV)
    (k : ℝ) (hk : 0 < k)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hη01 : ∀ t, 0 ≤ η t ∧ η t ≤ 1) {s : ℕ → ℝ}
    (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
    let N := fun y => -(U y-V y)
    let NG := fun y => -(GU y-GV y)
    let Hs := fun j y => if 0-k < PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b N y ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b N y < 0 then
      -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b NG y else 0
    let Fs := fun j (y : PParabolic.Space n × ℝ) => PParabolic.HilbertVec.ofVec (fun i =>
      PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
        (fun z => PParabolic.Equation.pFlux p (GU z) i) (y.1,t)) y.2 -
      PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
        (fun z => PParabolic.Equation.pFlux p (GV z) i) (y.1,t)) y.2)
    Tendsto (fun j => ∫ y, inner ℝ (Fs j y) (η (y.2+s j) • Hs j y) ∂μ) atTop
      (𝓝 (∫ y, inner ℝ (PParabolic.Equation.pFlux p (GU y)-PParabolic.Equation.pFlux p (GV y)) (η y.2 •
        (if 0 < U y-V y ∧ U y-V y ≤ k then GU y-GV y else 0)) ∂μ)) := by
  dsimp only
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  let Q : PParabolic.Space n × ℝ → ℝ := fun y => U y-V y
  let NG : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => -(GU y-GV y)
  let N : PParabolic.Space n × ℝ → ℝ := fun y => -Q y
  let H0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    if 0-k < N y ∧ N y < 0 then -NG y else 0
  let Hs : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j y =>
    if 0-k < PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b N y ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b N y < 0 then
      -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b NG y else 0
  let Hη : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => η y.2 • H0 y
  let Hηs : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j y =>
    η (y.2+s j) • Hs j y
  have hN : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b N NG := by
    simpa only [N, NG, Q] using (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient (hU := hU) hD hb hV))))
  have hcap := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_actual_averages_tendsto (hE := hN) hD hb 0 k hs hst)
  have hHbase : MemLp H0 p.q μ := by
    simpa only [H0] using ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower (h := hN) hD hb 0 k hk)).gradient_memLp
  have hHsbase (j : ℕ) : MemLp (Hs j) p.q μ := by
    have hav := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hb hN (hs j) a b
    simpa only [Hs] using ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower (h := hav) hD hb 0 k hk)).gradient_memLp
  have hηbase : AEStronglyMeasurable (fun y : PParabolic.Space n × ℝ => η y.2) μ :=
    (hη.continuous.comp continuous_snd).aestronglyMeasurable
  have hηLp : MemLp (fun y : PParabolic.Space n × ℝ => η y.2) ∞ μ :=
    MemLp.of_bound hηbase 1 (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hη01 y.2).1]
      exact (hη01 y.2).2)
  have hηshiftLp (j : ℕ) : MemLp (fun y : PParabolic.Space n × ℝ => η (y.2+s j)) ∞ μ :=
    MemLp.of_bound ((hη.continuous.comp (continuous_snd.add continuous_const)).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hη01 (y.2+s j)).1]
        exact (hη01 (y.2+s j)).2)
  have hHη : MemLp Hη p.q μ := by
    change MemLp (fun y => η y.2 • H0 y) p.q μ
    exact hηLp.smul hHbase
  have hHηs (j : ℕ) : MemLp (Hηs j) p.q μ := by
    change MemLp (fun y => η (y.2+s j) • Hs j y) p.q μ
    exact (hηshiftLp j).smul (hHsbase j)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcη hη (by simp)
  have hcut (j : ℕ) (y : PParabolic.Space n × ℝ) :
      |η (y.2+s j)-η y.2| ≤ (L : ℝ)*s j := by
    have hdist := hL.dist_le_mul y.2 (y.2+s j)
    rw [Real.dist_eq, Real.dist_eq] at hdist
    calc
      |η (y.2+s j)-η y.2| = |η y.2-η (y.2+s j)| := abs_sub_comm _ _
      _ ≤ (L : ℝ)*|y.2-(y.2+s j)| := hdist
      _ = (L : ℝ)*s j := by rw [show y.2-(y.2+s j) = -s j by ring, abs_neg, abs_of_pos (hs j)]
  have hfirst : Tendsto (fun j => eLpNorm
      (fun y => η (y.2+s j) • (Hs j y-H0 y)) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hcap.2 (C := 1)
    intro j
    filter_upwards with y
    rw [norm_smul, Real.norm_eq_abs]
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right
        (abs_le.mpr ⟨by linarith [(hη01 (y.2+s j)).1], (hη01 (y.2+s j)).2⟩)
        (norm_nonneg _))
    exact fun j => (hηshiftLp j).aestronglyMeasurable.smul
      (((hHsbase j).sub hHbase).aestronglyMeasurable)
  let Hmove : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j y =>
    (η (y.2+s j)-η y.2) • H0 y
  have hsecondBound (j : ℕ) : ∀ᵐ y ∂μ,
      ‖Hmove j y‖ ≤ (L : ℝ)*s j*‖H0 y‖ := by
    filter_upwards with y
    change ‖(η (y.2+s j)-η y.2) • H0 y‖ ≤ (L : ℝ)*s j*‖H0 y‖
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hcut j y) (norm_nonneg _)
  have hsecondNorm (j : ℕ) : eLpNorm (Hmove j) p.q μ ≤
      ENNReal.ofReal ((L : ℝ)*s j)*eLpNorm H0 p.q μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (((hηshiftLp j).aestronglyMeasurable.sub hηLp.aestronglyMeasurable).smul
        hHbase.aestronglyMeasurable) (hsecondBound j) p.q
  have hLnonneg : 0 ≤ (L : ℝ) := L.property
  have hsReal : Tendsto (fun j => (L : ℝ)*s j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hst.const_mul (L : ℝ)
  have hsENN : Tendsto (fun j => ENNReal.ofReal ((L : ℝ)*s j)) atTop (𝓝 0) :=
    by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hsReal
  have hHfinite : eLpNorm H0 p.q μ ≠ ∞ := hHbase.eLpNorm_lt_top.ne
  have hproduct : Tendsto (fun j => ENNReal.ofReal ((L : ℝ)*s j)*eLpNorm H0 p.q μ)
      atTop (𝓝 0) := by
    simpa only [mul_comm, zero_mul] using
      ENNReal.Tendsto.const_mul (a := eLpNorm H0 p.q μ) hsENN (Or.inr hHfinite)
  have hsecond : Tendsto (fun j => eLpNorm (Hmove j) p.q μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hproduct
      (fun _ => zero_le)
    exact fun j => hsecondNorm j
  have hsum : Tendsto (fun j =>
      eLpNorm (fun y => η (y.2+s j) • (Hs j y-H0 y)) p.q μ+
      eLpNorm (Hmove j) p.q μ) atTop (𝓝 0) := by
    simpa only [zero_add] using hfirst.add hsecond
  have hmoveMem (j : ℕ) : MemLp (Hmove j) p.q μ := by
    change MemLp (fun y => (η (y.2+s j)-η y.2) • H0 y) p.q μ
    exact ((hηshiftLp j).sub hηLp).smul hHbase
  have hfirstMem (j : ℕ) : MemLp
      (fun y => η (y.2+s j) • (Hs j y-H0 y)) p.q μ := by
    exact (hηshiftLp j).smul ((hHsbase j).sub hHbase)
  have hdecomp (j : ℕ) :
      (fun y => Hηs j y-Hη y) = fun y =>
        η (y.2+s j) • (Hs j y-H0 y)+Hmove j y := by
    funext y
    simp only [Hηs, Hη, Hmove, smul_sub, sub_smul]
    abel
  have hHt : Tendsto (fun j => eLpNorm (fun y => Hηs j y-Hη y) p.q μ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le)
    intro j
    calc
      eLpNorm (fun y => Hηs j y-Hη y) p.q μ =
          eLpNorm (fun y => η (y.2+s j) • (Hs j y-H0 y)+Hmove j y) p.q μ := by
        congr 1
        exact hdecomp j
      _ ≤ eLpNorm (fun y => η (y.2+s j) • (Hs j y-H0 y)) p.q μ+
          eLpNorm (Hmove j) p.q μ := eLpNorm_add_le (show 1 ≤ p.q from Fact.out)
  have hflux := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.difference_flux_pairing_tendsto (hU := hU) hV hb
    (H := Hη) (Hs := Hηs) hHη hHηs hHt hs hst)
  have hgradAE := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_difference_gradient_ae (hU := hU) hD hb hV k)
  have hlimit : (fun y => inner ℝ (PParabolic.Equation.pFlux p (GU y)-PParabolic.Equation.pFlux p (GV y)) (Hη y)) =ᵐ[μ]
      (fun y => inner ℝ (PParabolic.Equation.pFlux p (GU y)-PParabolic.Equation.pFlux p (GV y))
        (η y.2 • (if 0 < Q y ∧ Q y ≤ k then GU y-GV y else 0))) := by
    filter_upwards [hgradAE] with y hy
    change inner ℝ (PParabolic.Equation.pFlux p (GU y)-PParabolic.Equation.pFlux p (GV y)) (η y.2 • H0 y) =
      inner ℝ (PParabolic.Equation.pFlux p (GU y)-PParabolic.Equation.pFlux p (GV y))
        (η y.2 • (if 0 < Q y ∧ Q y ≤ k then GU y-GV y else 0))
    dsimp only [H0, N, NG, Q]
    rw [← hy]
  have hpairlim : ∫ y, inner ℝ (PParabolic.Equation.pFlux p (GU y)-PParabolic.Equation.pFlux p (GV y)) (Hη y) ∂μ =
      ∫ y, inner ℝ (PParabolic.Equation.pFlux p (GU y)-PParabolic.Equation.pFlux p (GV y))
        (η y.2 • (if 0 < Q y ∧ Q y ≤ k then GU y-GV y else 0)) ∂μ :=
    integral_congr_ae hlimit
  have hconv := hflux.2.2
  rw [hpairlim] at hconv
  simpa only [Hηs, Hs, Hη, H0, N, NG, Q] using hconv

/-- The backward pairing of already-averaged flux and capped-test gradient is
the forward pairing after translating time, with the cutoff shifted by the
averaging width. -/
private theorem tendsto_backward_shifted_capped_pairing_of_forward
    {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent) {s : ℕ → ℝ}
    (η : ℝ → ℝ)
    (hη : MemLp (fun y : PParabolic.Space n × ℝ => η y.2) ∞
      ((volume.restrict D).prod volume))
    (Fs Hs : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hF : ∀ j, MemLp (Fs j) p.dual.q ((volume.restrict D).prod volume))
    (hH : ∀ j, MemLp (Hs j) p.q ((volume.restrict D).prod volume))
    (target : ℝ)
    (hforward : Tendsto (fun j => ∫ y,
      inner ℝ (Fs j y) (η (y.2+s j) • Hs j y)
        ∂((volume.restrict D).prod volume)) atTop (𝓝 target)) :
    Tendsto (fun j => ∫ y,
      inner ℝ (Fs j (y.1,y.2-s j))
        (η y.2 • Hs j (y.1,y.2-s j))
        ∂((volume.restrict D).prod volume)) atTop (𝓝 target) := by
  have heq (j : ℕ) :
      (∫ y, inner ℝ (Fs j (y.1,y.2-s j))
        (η y.2 • Hs j (y.1,y.2-s j))
        ∂((volume.restrict D).prod volume)) =
      ∫ y, inner ℝ (Fs j y) (η (y.2+s j) • Hs j y)
        ∂((volume.restrict D).prod volume) := by
    let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
      η y.2 • Hs j (y.1,y.2-s j)
    have hHsShift : MemLp (fun y : PParabolic.Space n × ℝ => Hs j (y.1,y.2-s j)) p.q
        ((volume.restrict D).prod volume) :=
      (hH j).comp_measurePreserving
        (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving (volume.restrict D) (-s j))
    have hHmem : MemLp H p.q ((volume.restrict D).prod volume) := by
      change MemLp (fun y : PParabolic.Space n × ℝ => η y.2 • Hs j (y.1,y.2-s j)) p.q
        ((volume.restrict D).prod volume)
      exact hη.smul hHsShift
    have hpair := backward_inner_pairing_integral_eq_forward_shift p (Fs j) H
      (hF j) hHmem (s j)
    simpa only [H, add_sub_cancel_right] using hpair
  exact hforward.congr' (Eventually.of_forall fun j => (heq j).symm)

end Wiener.LocalEnergy.Weak
end
