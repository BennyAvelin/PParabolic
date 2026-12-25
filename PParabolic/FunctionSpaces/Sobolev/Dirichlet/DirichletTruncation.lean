/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards

public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceTruncation
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletSpace
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace


/-! Existential spatial truncations in the original gradient-norm Dirichlet
space. Each witness has its full value/physical-gradient characterization. -/

@[expose] public section
namespace Wiener.DirichletSpace
open MeasureTheory SobolevTruncation
open scoped ENNReal
noncomputable section

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Actual source-class truncation, with the original Lp and H representatives,
strict physical gradient mask and exact gradient-norm contraction. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.exists_positivePartAt (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) {c : ℝ} (hc : 0 ≤ c) :
    ∃ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (v.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (u.scalarLp x - c) 0) ∧
      (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c (u.scalarLp : PParabolic.Space n → ℝ) (u.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) ∧
      ‖v‖ ≤ ‖u‖ ∧
      ∀ hp : PParabolic.IsEnergyExponent n p,
        ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => max ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x) - c) 0) ∧
        ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)‖ ≤ ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp)‖ := by
  obtain ⟨uw, huv, hug⟩ := u.toClass.property
  obtain ⟨w, hwv, hwg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_positivePart p uw hc
  let f : PParabolic.Space n → ℝ := fun x => max (u.scalarLp x - c) 0
  let g : PParabolic.Space n → PParabolic.HilbertVec n :=
    PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c (u.scalarLp : PParabolic.Space n → ℝ) (u.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)
  have hfm : MemLp f p.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
    simpa only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart, max_eq_right (neg_nonpos.mpr hc), sub_zero, Pi.sub_apply, id_eq] using
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_centeredPositivePart (Lp.memLp u.scalarLp) c
  have hgm : MemLp g p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient (Lp.memLp u.scalarLp).aestronglyMeasurable (Lp.memLp u.gradientLp) c
  let z : PParabolic.FunctionSpaces.SobolevLpPair p D := WithLp.toLp p.q (hfm.toLp f, hgm.toLp g)
  have hz : PParabolic.FunctionSpaces.Internal.IsZeroTracePair p D z := by
    refine ⟨w, ?_, ?_⟩
    · change (hfm.toLp f : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toFun
      apply hfm.coeFn_toLp.trans
      filter_upwards [huv] with x hx
      rw [hwv]
      exact congrArg (fun t => max (t - c) 0) hx
    · change (hgm.toLp g : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.HilbertVec.ofVec (w.grad x))
      apply hgm.coeFn_toLp.trans
      filter_upwards [huv, hug] with x hvx hgx
      apply PiLp.ext
      intro i
      change PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c (u.scalarLp : PParabolic.Space n → ℝ) (u.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) x i = w.grad x i
      rw [hwg]
      change PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c (u.scalarLp : PParabolic.Space n → ℝ) (u.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) x i =
        if c < uw.toFun x then uw.grad x i else 0
      change u.scalarLp x = uw.toFun x at hvx
      change u.gradientLp x = PParabolic.HilbertVec.ofVec (uw.grad x) at hgx
      by_cases hx : c < u.scalarLp x
      · have hxw : c < uw.toFun x := hvx ▸ hx
        simp only [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, Set.indicator_of_mem (show x ∈ {y | c < u.scalarLp y} from hx), hgx, if_pos hxw]
      · have hxw : ¬c < uw.toFun x := hvx ▸ hx
        simp only [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, Set.indicator_of_notMem (show x ∉ {y | c < u.scalarLp y} from hx),
          hxw, ite_false, PiLp.zero_apply]
  let v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := PParabolic.FunctionSpaces.DirichletSpace.fromClass ⟨z, hz⟩
  have hv : (v.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] f := hfm.coeFn_toLp
  have hg : (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] g := hgm.coeFn_toLp
  refine ⟨v, hv, hg, ?_, ?_⟩
  · rw [PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient, PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hg]
    exact ENNReal.toReal_mono (Lp.memLp u.gradientLp).eLpNorm_ne_top
      (PParabolic.FunctionSpaces.Internal.SobolevTruncation.eLpNorm_levelGradient_le c (u.scalarLp : PParabolic.Space n → ℝ) (u.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)
          (Lp.aestronglyMeasurable u.scalarLp) (Lp.aestronglyMeasurable u.gradientLp))
  · intro hp
    have hH : ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x) - c) 0) := by
      filter_upwards [v.toValueLp_ae hp, hv, u.toValueLp_ae hp] with x hvH hvx huH
      rw [hvH, hvx]
      exact congrArg (fun t => max (t - c) 0) huH.symm
    refine ⟨hH, ?_⟩
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hH]
    apply ENNReal.toReal_mono (Lp.memLp (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp)).eLpNorm_ne_top
    apply eLpNorm_mono
      (((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp)))
    intro x
    simpa only [Real.norm_eq_abs, PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart, max_eq_right (neg_nonpos.mpr hc), sub_zero, Pi.sub_apply, id_eq] using
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_centeredPositivePart_le c ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x))


open Filter Topology

/-- The literal zero extension of a source zero-trace witness has the
zero-extended physical weak gradient on the entire ambient space. -/
private theorem hasWeakGradient_zeroExtension_witness (ho : IsOpen D) (w : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (D.indicator w.toFun)
      (fun x i => D.indicator (fun y => w.grad y i) x) := by
  have hv : MemLp (D.indicator w.toFun) p.q volume :=
    (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).2 w.memLp
  have hg (i : Fin n) : MemLp (D.indicator (fun y => w.grad y i)) p.q volume :=
    (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).2 (w.gradMemLp i)
  have ham (k : ℕ) : MemLp (w.approx k) p.q volume :=
    (w.approx_smooth k).continuous.memLp_of_hasCompactSupport (w.approx_hasCompactSupport k)
  have hgm (k : ℕ) (i : Fin n) : MemLp
      (fun x => fderiv ℝ (w.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q volume :=
    (((w.approx_smooth k).continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((w.approx_hasCompactSupport k).fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i))
  have hvzero (k : ℕ) {x : PParabolic.Space n} (hx : x ∉ D) : w.approx k x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hs => hx (w.approx_support_subset k hs))
  have hgzero (k : ℕ) (i : Fin n) {x : PParabolic.Space n} (hx : x ∉ D) :
      fderiv ℝ (w.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ (w.approx k) y (PParabolic.FunctionSpaces.Internal.basisVec i)) (fun hs => hx
      (((tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)).trans (w.approx_support_subset k)) hs))
  have hval : Tendsto (fun k => eLpNorm
      (fun x => w.approx k x - D.indicator w.toFun x) p.q volume) atTop (𝓝 0) := by
    apply w.tendsto_approx.congr
    intro k
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict ho.measurableSet.nullMeasurableSet]
    congr 1
    funext x
    by_cases hx : x ∈ D
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, hvzero k hx, sub_zero]
  have hgrad (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => fderiv ℝ (w.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i) -
        D.indicator (fun y => w.grad y i) x) p.q volume) atTop (𝓝 0) := by
    apply (w.tendsto_approx_grad i).congr
    intro k
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict ho.measurableSet.nullMeasurableSet]
    congr 1
    funext x
    by_cases hx : x ∈ D
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, hgzero k i hx, sub_zero]
  apply PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.of_tendsto_eLpNorm p
  · simpa only [Measure.restrict_univ] using hv
  · intro i
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using hg i
  · intro k
    simpa only [Measure.restrict_univ] using ham k
  · intro k i
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using hgm k i
  · intro k i
    exact PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ ((w.approx_smooth k).of_le (by norm_num))
  · simpa only [Measure.restrict_univ] using hval
  · intro i
    simpa only [Measure.restrict_univ] using hgrad i

private theorem hasWeakGradient_zeroExtension (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (D.indicator (u.scalarLp : PParabolic.Space n → ℝ))
      (fun x => (D.indicator (u.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) x).toVec) := by
  obtain ⟨w, hv, hg⟩ := u.toClass.property
  change (u.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toFun at hv
  change (u.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
    (fun x => PParabolic.HilbertVec.ofVec (w.grad x)) at hg
  have hw := hasWeakGradient_zeroExtension_witness ho w
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw))
  · simpa only [Measure.restrict_univ] using
      (ae_eq_restrict_iff_indicator_ae_eq ho.measurableSet).1 hv.symm
  · intro i
    have hi := (ae_eq_restrict_iff_indicator_ae_eq ho.measurableSet).1 hg.symm
    have heq : (fun x => D.indicator (fun y => w.grad y i) x) =ᵐ[volume]
        (fun x => (D.indicator (u.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) x).toVec i) := by
      filter_upwards [hi] with x hx
      have hi := congrArg (fun z : PParabolic.HilbertVec n => z i) hx
      by_cases hxD : x ∈ D
      · simpa only [Set.indicator_of_mem hxD, PParabolic.HilbertVec.toVec, PiLp.toLp_apply] using hi
      · simp only [Set.indicator_of_notMem hxD, PParabolic.HilbertVec.toVec, PiLp.zero_apply]
    simpa only [Measure.restrict_univ] using heq

/-- Scalar positive-part representatives determine a unique original
Dirichlet element; no public selection is needed. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.positivePartAt_unique (u v w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (c : ℝ)
    (hv : (v.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (u.scalarLp x - c) 0))
    (hw : (w.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (u.scalarLp x - c) 0)) : v = w :=
  PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective (Lp.ext (hv.trans hw.symm))

private theorem tendsto_indicator_Lp {E : Type*} [NormedAddCommGroup E]
    {us : ℕ → Lp E p.q (PParabolic.FunctionSpaces.spatialMeasure D)} {u : Lp E p.q (PParabolic.FunctionSpaces.spatialMeasure D)}
    (ho : IsOpen D) (h : Tendsto us atTop (𝓝 u)) :
    Tendsto (fun k => eLpNorm
      (fun x => D.indicator (us k : PParabolic.Space n → E) x - D.indicator (u : PParabolic.Space n → E) x)
      p.q volume) atTop (𝓝 0) := by
  apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' us u).1 h).congr
  intro k
  rw [← Set.indicator_sub D (us k : PParabolic.Space n → E) (u : PParabolic.Space n → E),
    eLpNorm_indicator_eq_eLpNorm_restrict ho.measurableSet.nullMeasurableSet]
  rfl

private theorem indicator_levelGradient (c : ℝ) (f : PParabolic.Space n → ℝ)
    (g : PParabolic.Space n → PParabolic.HilbertVec n) :
    PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c (D.indicator f) (D.indicator g) = D.indicator (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c f g) := by
  funext x
  by_cases hx : x ∈ D
  · change (if c < D.indicator f x then D.indicator g x else 0) =
      D.indicator (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c f g) x
    simp only [Set.indicator_of_mem hx]
    rfl
  · simp only [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, Set.indicator_of_notMem hx, Set.indicator_apply, ite_self]

/-- Zero extension of the actual nonnegative-level positive part is exactly
the centered global formula, including outside the domain. -/
private theorem positivePartAt_zeroExtension (u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    {c : ℝ} (hc : 0 ≤ c)
    (hv : (v.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (u.scalarLp x - c) 0)) :
    D.indicator (v.scalarLp : PParabolic.Space n → ℝ) =ᵐ[volume]
      (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (D.indicator (u.scalarLp : PParabolic.Space n → ℝ) x)) := by
  apply ((ae_eq_restrict_iff_indicator_ae_eq ho.measurableSet).1 hv).trans
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ D
  · simp only [Set.indicator_of_mem hx, PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart,
      max_eq_right (neg_nonpos.mpr hc), sub_zero, Pi.sub_apply, id_eq]
  · simp only [Set.indicator_of_notMem hx, PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart, zero_sub, sub_self]

/-- Strong convergence in the original gradient-norm V preserves the actual
positive part. Only its source scalar representative is required of each
witness; existence and value injectivity supply its physical gradient. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.tendsto_positivePartAt {us vs : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb} {c : ℝ} (hc : 0 ≤ c)
    (hu : Tendsto us atTop (𝓝 u))
    (hvs : ∀ k, ((vs k).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max ((us k).scalarLp x - c) 0))
    (hv : (v.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (u.scalarLp x - c) 0)) :
    Tendsto vs atTop (𝓝 v) := by
  have hgrad (a b : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (h : (b.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (a.scalarLp x - c) 0)) :
      (b.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c (a.scalarLp : PParabolic.Space n → ℝ) (a.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
    obtain ⟨w, hw, hg, _, _⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_positivePartAt a hc
    exact (PParabolic.FunctionSpaces.DirichletSpace.positivePartAt_unique a b w c h hw).symm ▸ hg
  let : NeZero n := ⟨by omega⟩
  obtain ⟨C, _, hC⟩ := PParabolic.FunctionSpaces.ZeroTraceClass.exists_value_poincare_constant p ho hb
  let S : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    PParabolic.FunctionSpaces.DirichletSpace.scalarLpLinear.mkContinuous C (fun a => hC a.toClass)
  let G : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →ₗᵢ[ℝ] PParabolic.FunctionSpaces.GradientLp p D :=
    { PParabolic.FunctionSpaces.DirichletSpace.gradientLinear with norm_map' := fun _ => rfl }
  have hs : Tendsto (fun k => (us k).scalarLp) atTop (𝓝 u.scalarLp) :=
    (S.continuous.tendsto u).comp hu
  have hg : Tendsto (fun k => (us k).gradientLp) atTop (𝓝 u.gradientLp) :=
    (G.continuous.tendsto u).comp hu
  have hm (a : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      MemLp (D.indicator (a.scalarLp : PParabolic.Space n → ℝ)) p.q volume :=
    (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).2 (Lp.memLp a.scalarLp)
  have hgm (a : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      MemLp (D.indicator (a.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)) p.q volume :=
    (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).2 (Lp.memLp a.gradientLp)
  have ht := (PParabolic.FunctionSpaces.Internal.SobolevTruncation.global_truncation_tendsto p (hm u) (hgm u)
    (Wiener.DirichletSpace.hasWeakGradient_zeroExtension u) c (fun k => (hm (us k)).aestronglyMeasurable)
    (fun k => (hgm (us k)).aestronglyMeasurable) (Wiener.DirichletSpace.tendsto_indicator_Lp ho hs)
    (Wiener.DirichletSpace.tendsto_indicator_Lp ho hg)).2
  have hvg : Tendsto (fun k => (vs k).gradientLp) atTop (𝓝 v.gradientLp) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
    apply ht.congr
    intro k
    rw [Wiener.DirichletSpace.indicator_levelGradient, Wiener.DirichletSpace.indicator_levelGradient,
      ← Set.indicator_sub D, eLpNorm_indicator_eq_eLpNorm_restrict ho.measurableSet.nullMeasurableSet]
    exact eLpNorm_congr_ae ((hgrad (us k) (vs k) (hvs k)).sub (hgrad u v hv)).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient, PParabolic.FunctionSpaces.DirichletSpace.gradientLp_sub] using
    (tendsto_iff_norm_sub_tendsto_zero.1 hvg)

/-- Raw Bochner profiles admit actual original-V positive parts. Continuity
of the uniquely characterized truncation is proved inside the construction,
so measurability of the output is a conclusion. The threshold is the genuine
constant H class on the finite bounded spatial domain. Every characterization
holds at each raw time, hence on one common full-measure time set. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.exists_positivePart_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (z : α → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (hz : MemLp z p.q μ)
    {c : ℝ} (hc : 0 ≤ c) :
    ∃ threshold : PParabolic.FunctionSpaces.ValueLp D, ∃ w : α → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (threshold : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => c) ∧
      MemLp w p.q μ ∧
      ∀ t,
        ((w t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => max ((z t).scalarLp x - c) 0) ∧
        ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c ((z t).scalarLp : PParabolic.Space n → ℝ)
            ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) ∧
        ‖w t‖ ≤ ‖z t‖ ∧
        ∀ hp : PParabolic.IsEnergyExponent n p,
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Lp.posPart ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp) - threshold) ∧
          ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)‖ ≤ ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp)‖ := by
  have hex (a : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      ∃! b : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        (b.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => max (a.scalarLp x - c) 0) := by
    obtain ⟨b, hb, _, _, _⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_positivePartAt a hc
    exact ⟨b, hb, fun d hd => PParabolic.FunctionSpaces.DirichletSpace.positivePartAt_unique a d b c hd hb⟩
  let f : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
    fun a => (hex a).exists.choose
  have hf (a : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      ((f a).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (a.scalarLp x - c) 0) := (hex a).exists.choose_spec
  have hfull (a : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      ((f a).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c (a.scalarLp : PParabolic.Space n → ℝ) (a.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) ∧
      ‖f a‖ ≤ ‖a‖ ∧
      ∀ hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
        ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (f a)) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => max ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := a) hp x) - c) 0) ∧
        ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (f a)) hp)‖ ≤ ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := a) hp)‖ := by
    obtain ⟨b, hb, hg, hn, hH⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_positivePartAt a hc
    have heq : f a = b := PParabolic.FunctionSpaces.DirichletSpace.positivePartAt_unique a (f a) b c (hf a) hb
    rw [heq]
    exact ⟨hg, hn, hH⟩
  have hcont : Continuous f := by
    apply continuous_iff_seqContinuous.2
    intro us a hseq
    exact PParabolic.FunctionSpaces.DirichletSpace.tendsto_positivePartAt hc hseq (fun k => hf (us k)) (hf a)
  have hmem : MemLp (fun t => f (z t)) p.q μ :=
    hz.of_le_mul (c := 1) (hcont.comp_aestronglyMeasurable hz.aestronglyMeasurable)
      (Eventually.of_forall fun t => by simpa only [one_mul] using (hfull (z t)).2.1)
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let threshold : PParabolic.FunctionSpaces.ValueLp D := Lp.const 2 (PParabolic.FunctionSpaces.spatialMeasure D) c
  have hthreshold : (threshold : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => c) :=
    Lp.coeFn_const 2 (PParabolic.FunctionSpaces.spatialMeasure D) c
  refine ⟨threshold, (fun t => f (z t)), hthreshold, hmem, ?_⟩
  intro t
  refine ⟨hf (z t), (hfull (z t)).1, (hfull (z t)).2.1, ?_⟩
  intro hp
  refine ⟨?_, ((hfull (z t)).2.2 hp).2⟩
  apply Lp.ext
  filter_upwards [((hfull (z t)).2.2 hp).1,
    Lp.coeFn_posPart ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp) - threshold),
    Lp.coeFn_sub ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp)) threshold, hthreshold] with x hx hpos hsub hcst
  rw [hx, hpos, hsub, Pi.sub_apply, hcst]

end
end Wiener.DirichletSpace
