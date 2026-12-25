/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.TruncatedEnergy
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.HasEnergyOn
end Wiener.LocalEnergy.Weak.HasEnergyOn


/-! The original nonlinear flux difference pairs continuously with the actual
capped spatial test gradients along Steklov averages. -/
public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak
open AveragedResidual Renormalized

/-- The nonlinear spatial pairing for the difference equation converges along
forward Steklov averages. Fluxes are averaged separately from the two original
energy fields, while the test gradient may be any strongly convergent Lp family
(in particular the actual capped positive-part gradients). -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.difference_flux_pairing_tendsto
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {a b : ℝ}
    {U V : PParabolic.Space n × ℝ → ℝ} {GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b U GU) (hV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b V GV)
    (hb : Bornology.IsBounded D)
    {H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} {Hs : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hH : MemLp H p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))
    (hHs : ∀ j, MemLp (Hs j) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))
    (hHt : Tendsto (fun j => eLpNorm (fun y => Hs j y-H y) p.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0))
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j)
    (hst : Tendsto s atTop (𝓝 0)) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
    let F := fun y : PParabolic.Space n × ℝ => PParabolic.Equation.pFlux p (GU y)-PParabolic.Equation.pFlux p (GV y)
    let Fs := fun j (y : PParabolic.Space n × ℝ) => PParabolic.HilbertVec.ofVec (fun i =>
      PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
        (fun z => PParabolic.Equation.pFlux p (GU z) i) (y.1,t)) y.2 -
      PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
        (fun z => PParabolic.Equation.pFlux p (GV z) i) (y.1,t)) y.2)
    (∀ j, Integrable (fun y => inner ℝ (Fs j y) (Hs j y)) μ) ∧
    Integrable (fun y => inner ℝ (F y) (H y)) μ ∧
    Tendsto (fun j => ∫ y, inner ℝ (Fs j y) (Hs j y) ∂μ) atTop
      (𝓝 (∫ y, inner ℝ (F y) (H y) ∂μ)) := by
  dsimp only
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let F := fun y : PParabolic.Space n × ℝ => PParabolic.Equation.pFlux p (GU y)-PParabolic.Equation.pFlux p (GV y)
  let Fs := fun j (y : PParabolic.Space n × ℝ) => PParabolic.HilbertVec.ofVec (fun i =>
    PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
      (fun z => PParabolic.Equation.pFlux p (GU z) i) (y.1,t)) y.2 -
    PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
      (fun z => PParabolic.Equation.pFlux p (GV z) i) (y.1,t)) y.2)
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hμ : μ ≤ (volume.restrict D).prod volume :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  have hF : MemLp F p.dual.q μ :=
    (PParabolic.Equation.Internal.memLp_pFlux p hU.gradient_memLp).sub (PParabolic.Equation.Internal.memLp_pFlux p hV.gradient_memLp)
  have hFU := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.actual_averages_tendsto (hE := hU) hs hst)
  have hFV := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.actual_averages_tendsto (hE := hV) hs hst)
  have hFs (j : ℕ) : MemLp (Fs j) p.dual.q μ := by
    apply MemLp.of_eval_piLp
    intro i
    have hu : MemLp (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t =>
        PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (GU z) i) (y.1,t)) y.2)
        p.dual.q μ := by
      apply (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict D) p.dual
        (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _
          ((PParabolic.Equation.Internal.memLp_pFlux p hU.gradient_memLp).eval_piLp i)) (hs j)).mono_measure hμ
    have hv : MemLp (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t =>
        PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (GV z) i) (y.1,t)) y.2)
        p.dual.q μ := by
      apply (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict D) p.dual
        (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _
          ((PParabolic.Equation.Internal.memLp_pFlux p hV.gradient_memLp).eval_piLp i)) (hs j)).mono_measure hμ
    exact hu.sub hv
  have hFcoord : ∀ i : Fin n,
      Tendsto (fun j => eLpNorm (fun y => Fs j y i-F y i) p.dual.q μ)
        atTop (𝓝 0) := by
    intro i
    have htu := hFU.2.2 i
    have htv := hFV.2.2 i
    have hsum : Tendsto (fun j =>
        eLpNorm (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t =>
          PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (GU z) i) (y.1,t)) y.2-
            PParabolic.Equation.pFlux p (GU y) i) p.dual.q μ +
        eLpNorm (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t =>
          PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (GV z) i) (y.1,t)) y.2-
            PParabolic.Equation.pFlux p (GV y) i) p.dual.q μ) atTop (𝓝 0) := by
      simpa only [zero_add] using htu.add htv
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le)
    intro j
    have hmu : MemLp (fun y => Fs j y i-F y i) p.dual.q μ :=
      ((hFs j).eval_piLp i).sub (hF.eval_piLp i)
    have hu : MemLp (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t =>
        PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (GU z) i) (y.1,t)) y.2-
          PParabolic.Equation.pFlux p (GU y) i) p.dual.q μ :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict D) p.dual
        (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _
          ((PParabolic.Equation.Internal.memLp_pFlux p hU.gradient_memLp).eval_piLp i)) (hs j)).mono_measure hμ |>.sub
        ((PParabolic.Equation.Internal.memLp_pFlux p hU.gradient_memLp).eval_piLp i)
    have hv : MemLp (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t =>
        PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (GV z) i) (y.1,t)) y.2-
          PParabolic.Equation.pFlux p (GV y) i) p.dual.q μ :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict D) p.dual
        (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _
          ((PParabolic.Equation.Internal.memLp_pFlux p hV.gradient_memLp).eval_piLp i)) (hs j)).mono_measure hμ |>.sub
        ((PParabolic.Equation.Internal.memLp_pFlux p hV.gradient_memLp).eval_piLp i)
    have heq : (fun y => Fs j y i-F y i) = fun y =>
        (PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
          (fun z => PParabolic.Equation.pFlux p (GU z) i) (y.1,t)) y.2-PParabolic.Equation.pFlux p (GU y) i) -
        (PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
          (fun z => PParabolic.Equation.pFlux p (GV z) i) (y.1,t)) y.2-PParabolic.Equation.pFlux p (GV y) i) := by
      funext y
      change (PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
          (fun z => PParabolic.Equation.pFlux p (GU z) i) (y.1,t)) y.2 -
        PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
          (fun z => PParabolic.Equation.pFlux p (GV z) i) (y.1,t)) y.2) -
        ((PParabolic.Equation.pFlux p (GU y)).ofLp i-(PParabolic.Equation.pFlux p (GV y)).ofLp i) = _
      ring
    calc
      eLpNorm (fun y => (Fs j y).ofLp i-(F y).ofLp i) p.dual.q μ =
          eLpNorm (fun y =>
            (PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
              (fun z => PParabolic.Equation.pFlux p (GU z) i) (y.1,t)) y.2-PParabolic.Equation.pFlux p (GU y) i)-
            (PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
              (fun z => PParabolic.Equation.pFlux p (GV z) i) (y.1,t)) y.2-PParabolic.Equation.pFlux p (GV y) i)) p.dual.q μ := by
            apply eLpNorm_congr_ae
            exact Eventually.of_forall fun y => congrFun heq y
      _ ≤ _ := eLpNorm_sub_le (show 1 ≤ p.dual.q from Fact.out)
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hpair (i : Fin n) :
      Tendsto (fun j => ∫ y, Fs j y i*Hs j y i ∂μ) atTop
        (𝓝 (∫ y, F y i*H y i ∂μ)) := by
    have hHtcoord : Tendsto (fun j => eLpNorm (fun y => Hs j y i-H y i)
        p.q μ) atTop (𝓝 0) := by
      apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hHt (C := 1)
      intro j
      filter_upwards with y
      change ‖(Hs j y-H y) i‖ ≤ 1*‖Hs j y-H y‖
      simpa only [one_mul] using PiLp.norm_apply_le (Hs j y-H y) i
      exact fun j => (((hHs j).sub hH).eval_piLp i).aestronglyMeasurable
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_integral_mul_of_strong_pair p (hF.eval_piLp i) (hH.eval_piLp i)
      (fun j => (hFs j).eval_piLp i) (fun j => (hHs j).eval_piLp i)
      (hFcoord i) hHtcoord
  have hinner (A B : PParabolic.HilbertVec n) : (∑ i : Fin n, A i*B i) = inner ℝ A B := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsum := tendsto_finsetSum Finset.univ (fun i (_ : i ∈ Finset.univ) => hpair i)
  have hpairInt (j : ℕ) : (∑ i : Fin n, ∫ y, Fs j y i*Hs j y i ∂μ) =
      ∫ y, inner ℝ (Fs j y) (Hs j y) ∂μ := by
    calc
      _ = ∫ y, ∑ i : Fin n, Fs j y i*Hs j y i ∂μ := by
        symm
        exact integral_finsetSum Finset.univ (fun i _ =>
          ((hFs j).eval_piLp i).integrable_mul ((hHs j).eval_piLp i))
      _ = _ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => hinner (Fs j y) (Hs j y)
  have hpairInt0 : (∑ i : Fin n, ∫ y, F y i*H y i ∂μ) =
      ∫ y, inner ℝ (F y) (H y) ∂μ := by
    calc
      _ = ∫ y, ∑ i : Fin n, F y i*H y i ∂μ := by
        symm
        exact integral_finsetSum Finset.univ (fun i _ =>
          (hF.eval_piLp i).integrable_mul (hH.eval_piLp i))
      _ = _ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => hinner (F y) (H y)
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact PParabolic.Analysis.Internal.integrable_dual_inner p (hFs j) (hHs j)
  · exact PParabolic.Analysis.Internal.integrable_dual_inner p hF hH
  · simpa only [hpairInt, hpairInt0] using hsum


/-- Full energy is stable under subtraction, with the literal difference of
physical weak gradients. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {a b : ℝ}
    {U V : PParabolic.Space n × ℝ → ℝ} {GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b U GU) (hV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b V GV) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b (fun y => U y-V y) (fun y => GU y-GV y) := by
  refine ⟨hU.value_memLp.sub hV.value_memLp,
    hU.gradient_memLp.sub hV.gradient_memLp, ?_⟩
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hU.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p hV.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p hU.gradient_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p hV.gradient_memLp,
    hU.weakGradient, hV.weakGradient] with t hu hv hGu hGv hwu hwv
  have hwvneg : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => -V (x,t))
      (fun x i => -GV (x,t) i) := by
    simpa only [smul_eq_mul, neg_one_mul] using PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) hwv
  have hsum := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hD p hu hv.neg
    (fun i => hGu.eval_piLp i) (fun i => (hGv.eval_piLp i).neg) hwu hwvneg
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hsum))
  · exact Eventually.of_forall fun x => by dsimp; ring
  · intro i
    exact Eventually.of_forall fun x => by
      change (GU (x,t)).ofLp i + -(GV (x,t)).ofLp i =
        (GU (x,t)-GV (x,t)).ofLp i
      simp only [PiLp.sub_apply]
      ring


/-- The strict-cap gradient used by the Lp limit agrees almost everywhere with
the weak-gradient formula of the lower-test source, including its cap level. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_difference_gradient_ae
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {a b : ℝ}
    {U V : PParabolic.Space n × ℝ → ℝ} {GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b U GU) (hV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b V GV)
    (k : ℝ) :
    let Q := fun y => U y-V y
    let N := fun y => -Q y
    let NG := fun y => -(GU y-GV y)
    let H := fun y => if 0-k < N y ∧ N y < 0 then -NG y else 0
    (fun y => if 0 < Q y ∧ Q y ≤ k then GU y-GV y else 0) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] H := by
  dsimp only
  let Q : PParabolic.Space n × ℝ → ℝ := fun y => U y-V y
  let N : PParabolic.Space n × ℝ → ℝ := fun y => -Q y
  let NG : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => -(GU y-GV y)
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    if 0-k < N y ∧ N y < 0 then -NG y else 0
  have hE := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient (hU := hU) hD hb hV)
  filter_upwards [(PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_zero_on_level (hE := hE) hD hb k)] with y hzero
  by_cases hq : Q y = k
  · have hgrad : GU y-GV y = 0 := by
      exact hzero (by simpa only [Q] using hq)
    have hnot : ¬ (0-k < N y ∧ N y < 0) := by
      intro hh
      dsimp only [N,Q] at hh
      linarith
    change (if 0 < Q y ∧ Q y ≤ k then GU y-GV y else 0) =
      (if 0-k < N y ∧ N y < 0 then -NG y else 0)
    have hleft : (if 0 < Q y ∧ Q y ≤ k then GU y-GV y else 0) = 0 := by
      by_cases hc : 0 < Q y ∧ Q y ≤ k
      · simp [hc,hgrad]
      · rw [if_neg hc]
    have hright : (if 0-k < N y ∧ N y < 0 then -NG y else 0) = 0 := by
      by_cases hc : 0-k < N y ∧ N y < 0
      · exact (hnot hc).elim
      · rw [if_neg hc]
    rw [hleft,hright]
  · have hcond : (0 < Q y ∧ Q y ≤ k) ↔ (0-k < N y ∧ N y < 0) := by
      constructor
      · rintro ⟨hpos,hle⟩
        have hlt : Q y < k := lt_of_le_of_ne hle hq
        constructor <;> dsimp only [N,Q] <;> linarith
      · rintro ⟨hlo,hhi⟩
        constructor <;> dsimp only [N,Q] at * <;> linarith
    change (if 0 < Q y ∧ Q y ≤ k then GU y-GV y else 0) =
      (if 0-k < N y ∧ N y < 0 then -NG y else 0)
    by_cases hcap : 0 < Q y ∧ Q y ≤ k
    · rw [if_pos hcap, if_pos (hcond.mp hcap)]
      simp [NG]
    · rw [if_neg hcap, if_neg (fun hh => hcap (hcond.mpr hh))]

/-- The source capped positive-difference test has a strongly convergent
physical gradient under forward Steklov averaging. This composes the actual
energy fields with the nonlinear difference-flux pairing limit. -/
private theorem HasEnergyOn.capped_difference_flux_pairing_tendsto
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {a b : ℝ}
    {U V : PParabolic.Space n × ℝ → ℝ} {GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b U GU) (hV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b V GV)
    (k : ℝ) (hk : 0 < k) {s : ℕ → ℝ}
    (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
    let N := fun y => -(U y-V y)
    let NG := fun y => -(GU y-GV y)
    let H := fun y => if 0-k < N y ∧ N y < 0 then -NG y else 0
    let Hs := fun j y => if 0-k < PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b N y ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b N y < 0 then
        -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b NG y else 0
    let F := fun y => PParabolic.Equation.pFlux p (GU y)-PParabolic.Equation.pFlux p (GV y)
    let Fs := fun j y => PParabolic.HilbertVec.ofVec (fun i =>
      PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
        (fun z => PParabolic.Equation.pFlux p (GU z) i) (y.1,t)) y.2 -
      PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
        (fun z => PParabolic.Equation.pFlux p (GV z) i) (y.1,t)) y.2)
    (∀ j, Integrable (fun y => inner ℝ (Fs j y) (Hs j y)) μ) ∧
    Integrable (fun y => inner ℝ (F y) (H y)) μ ∧
    Tendsto (fun j => ∫ y, inner ℝ (Fs j y) (Hs j y) ∂μ) atTop
      (𝓝 (∫ y, inner ℝ (F y) (H y) ∂μ)) := by
  dsimp only
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  let N : PParabolic.Space n × ℝ → ℝ := fun y => -(U y-V y)
  let NG : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => -(GU y-GV y)
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    if 0-k < N y ∧ N y < 0 then -NG y else 0
  let Hs : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j y =>
    if 0-k < PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b N y ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b N y < 0 then
      -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b NG y else 0
  have hN : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b N NG := by
    simpa only [N, NG] using (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient (hU := hU) hD hb hV))))
  have hHenergy := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower (h := hN) hD hb 0 k hk)
  have hH : MemLp H p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    simpa only [H] using hHenergy.gradient_memLp
  have hHs (j : ℕ) : MemLp (Hs j) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    have hAv := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hb hN (hs j) a b
    have hCapAv := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower (h := hAv) hD hb 0 k hk)
    simpa only [Hs] using hCapAv.gradient_memLp
  have hHt : Tendsto (fun j => eLpNorm (fun y => Hs j y-H y) p.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0) := by
    simpa only [Hs,H] using ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_actual_averages_tendsto (hE := hN) hD hb 0 k hs hst)).2
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.difference_flux_pairing_tendsto (hU := hU) hV hb hH hHs hHt hs hst)


/-- The paired limit is stated with the source's exact weak-gradient cap
condition `≤ k`; the strict formula from truncation is identified on the cap
level by vanishing of the original difference gradient. -/
private theorem HasEnergyOn.capped_difference_flux_pairing_tendsto_source_form
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {a b : ℝ}
    {U V : PParabolic.Space n × ℝ → ℝ} {GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b U GU) (hV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b V GV)
    (k : ℝ) (hk : 0 < k) {s : ℕ → ℝ}
    (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
    let N := fun y => -(U y-V y)
    let NG := fun y => -(GU y-GV y)
    let H := fun y => if 0 < U y-V y ∧ U y-V y ≤ k then GU y-GV y else 0
    let Hs := fun j y => if 0-k < PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b N y ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b N y < 0 then
        -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b NG y else 0
    let F := fun y => PParabolic.Equation.pFlux p (GU y)-PParabolic.Equation.pFlux p (GV y)
    let Fs := fun j (y : PParabolic.Space n × ℝ) => PParabolic.HilbertVec.ofVec (fun i =>
      PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
        (fun z => PParabolic.Equation.pFlux p (GU z) i) (y.1,t)) y.2 -
      PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
        (fun z => PParabolic.Equation.pFlux p (GV z) i) (y.1,t)) y.2)
    (∀ j, Integrable (fun y => inner ℝ (Fs j y) (Hs j y)) μ) ∧
    Integrable (fun y => inner ℝ (F y) (H y)) μ ∧
    Tendsto (fun j => ∫ y, inner ℝ (Fs j y) (Hs j y) ∂μ) atTop
      (𝓝 (∫ y, inner ℝ (F y) (H y) ∂μ)) := by
  dsimp only
  let N : PParabolic.Space n × ℝ → ℝ := fun y => -(U y-V y)
  let NG : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => -(GU y-GV y)
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    if 0 < U y-V y ∧ U y-V y ≤ k then GU y-GV y else 0
  let Hs : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j y =>
    if 0-k < PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b N y ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b N y < 0 then
      -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b NG y else 0
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.Equation.pFlux p (GU y)-PParabolic.Equation.pFlux p (GV y)
  let Fs : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j y => PParabolic.HilbertVec.ofVec (fun i =>
    PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
      (fun z => PParabolic.Equation.pFlux p (GU z) i) (y.1,t)) y.2 -
    PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
      (fun z => PParabolic.Equation.pFlux p (GV z) i) (y.1,t)) y.2)
  obtain ⟨hInts,hIstrict,hT⟩ :=
    (Wiener.LocalEnergy.Weak.HasEnergyOn.capped_difference_flux_pairing_tendsto (hU := hU) hD hb hV k hk hs hst)
  have hAE : (fun y => H y) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b]
      (fun y => if 0-k < N y ∧ N y < 0 then -NG y else 0) := by
    simpa only [H,N,NG] using (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_difference_gradient_ae (hU := hU) hD hb hV k)
  have hI : Integrable (fun y => inner ℝ (F y) (H y)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    apply hIstrict.congr
    filter_upwards [hAE] with y hy
    rw [hy]
  have hEq : (∫ y, inner ℝ (F y) (if 0-k < N y ∧ N y < 0 then -NG y else 0)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) =
      ∫ y, inner ℝ (F y) (H y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
    apply integral_congr_ae
    filter_upwards [hAE] with y hy
    rw [hy]
  have hT0 : Tendsto (fun j => ∫ y, inner ℝ (Fs j y) (Hs j y)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) atTop
      (𝓝 (∫ y, inner ℝ (F y)
        (if 0-k < N y ∧ N y < 0 then -NG y else 0) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) := by
    simpa only [Fs,Hs,F] using hT
  rw [hEq] at hT0
  exact ⟨hInts,hI,hT0⟩

end Wiener.LocalEnergy.Weak
