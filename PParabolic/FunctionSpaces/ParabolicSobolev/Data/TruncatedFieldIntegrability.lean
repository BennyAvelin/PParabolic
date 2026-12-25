/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Second estimate for homogeneous truncations. -/
module

public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.Graphs
import PParabolic.FunctionSpaces.ParabolicSobolev.Data.CutoffAdmissibility
import PParabolic.FunctionSpaces.Sobolev.SobolevLinear
import PParabolic.FunctionSpaces.Sobolev.CompactSobolevLocality
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Localization
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
namespace Wiener
end Wiener


@[expose] public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace Wiener

private def homtruncExponent (p : PParabolic.Exponent) : PParabolic.Exponent :=
  ⟨min p.val 2, by exact (lt_min_iff).2 ⟨p.one_lt, by norm_num⟩⟩

private theorem memLp_global_of_restrict {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    {r : ℝ≥0∞} {f : PParabolic.Space n → E}
    (hf : MemLp f r (volume.restrict D)) (hout : ∀ x, x ∉ D → f x = 0) :
    MemLp f r volume := by
  classical
  have hi : MemLp (D.indicator f) r volume :=
    (memLp_indicator_iff_restrict (μ := volume) (s := D) (p := r) (f := f)
      hD.measurableSet.nullMeasurableSet).2 hf
  have heq : D.indicator f =ᵐ[volume] f := by
    filter_upwards with x
    by_cases hx : x ∈ D
    · simp [hx]
    · simp [hx, hout x hx]
  exact hi.ae_eq heq

private theorem cutoffGradient_zero_outside {n : ℕ} {D : Set (PParabolic.Space n)}
    (χ : PParabolic.Space n → ℝ) (hχsupp : tsupport χ ⊆ D) {x : PParabolic.Space n} (hx : x ∉ D) :
    PParabolic.HilbertVec.ofVec (fun i => (fderiv ℝ χ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) = 0 := by
  apply PiLp.ext
  intro i
  have hnot : x ∉ tsupport (fun y : PParabolic.Space n => (fderiv ℝ χ y) (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    intro hm
    exact hx (hχsupp ((tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)) hm))
  change (fun y : PParabolic.Space n => (fderiv ℝ χ y) (PParabolic.FunctionSpaces.Internal.basisVec i)) x = 0
  exact image_eq_zero_of_notMem_tsupport
    (f := fun y : PParabolic.Space n => (fderiv ℝ χ y) (PParabolic.FunctionSpaces.Internal.basisVec i)) hnot

/-- Localize the actual homogeneous graph by a smooth compactly supported
multiplier, deriving its product rule from the graph's test identity. -/
private theorem homtrunc_A2_local_fields {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p)
    (D : Set (PParabolic.Space n)) (hD : Bornology.IsBounded D) (_hDo : IsOpen D)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) :
    let q : PParabolic.Exponent := homtruncExponent p
    let dχ : PParabolic.Space n → PParabolic.HilbertVec n := fun x =>
      PParabolic.HilbertVec.ofVec (fun i => (fderiv ℝ χ x) (PParabolic.FunctionSpaces.Internal.basisVec i))
    MemLp (fun x => χ x * z.val.fst x) q.q (volume.restrict D) ∧
    MemLp (fun x => χ x • z.val.snd x) q.q (volume.restrict D) ∧
    MemLp (fun x => z.val.fst x • dχ x) q.q (volume.restrict D) := by
  classical
  let q : PParabolic.Exponent := homtruncExponent p
  let dχ : PParabolic.Space n → PParabolic.HilbertVec n := fun x =>
    PParabolic.HilbertVec.ofVec (fun i => (fderiv ℝ χ x) (PParabolic.FunctionSpaces.Internal.basisVec i))
  have hA1 := PParabolic.FunctionSpaces.Internal.homtrunc_A1 p z D hD _hDo
  have huD : MemLp (z.val.fst : PParabolic.Space n → ℝ) q.q (volume.restrict D) := hA1.1
  have hGD : MemLp (fun x => z.val.snd x) q.q (volume.restrict D) := hA1.2.1
  have hχtop : MemLp χ ∞ volume :=
    hχ.continuous.memLp_top_of_hasCompactSupport hχc volume
  have hχD : MemLp χ ∞ (volume.restrict D) := hχtop.restrict D
  have hχuD : MemLp (fun x => χ x * z.val.fst x) q.q (volume.restrict D) :=
    hχD.fun_mul huD
  have hdχcont (i : Fin n) : Continuous (fun x => (fderiv ℝ χ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdχtop : MemLp dχ ∞ volume := by
    apply MemLp.of_eval_piLp
    intro i
    simpa only [dχ, PParabolic.HilbertVec.ofVec, PiLp.toLp_apply] using
      (hdχcont i).memLp_of_hasCompactSupport
        (hχc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i))
  have hdχD : MemLp dχ ∞ (volume.restrict D) := hdχtop.restrict D
  have hχGD : MemLp (fun x => χ x • z.val.snd x) q.q (volume.restrict D) :=
    hχD.smul hGD
  have hudχD : MemLp (fun x => z.val.fst x • dχ x) q.q (volume.restrict D) :=
    huD.smul hdχD
  exact ⟨hχuD, hχGD, hudχD⟩

private theorem homtrunc_A2_fields {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p)
    (D : Set (PParabolic.Space n)) (hD : Bornology.IsBounded D) (hDo : IsOpen D)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχsupp : tsupport χ ⊆ D) :
    let q : PParabolic.Exponent := homtruncExponent p
    let dχ : PParabolic.Space n → PParabolic.HilbertVec n := fun x =>
      PParabolic.HilbertVec.ofVec (fun i => (fderiv ℝ χ x) (PParabolic.FunctionSpaces.Internal.basisVec i))
    MemLp (fun x => χ x * z.val.fst x) q.q volume ∧
    MemLp (fun x => χ x • z.val.snd x) q.q volume ∧
    MemLp (fun x => z.val.fst x • dχ x) q.q volume := by
  classical
  let q : PParabolic.Exponent := homtruncExponent p
  let dχ : PParabolic.Space n → PParabolic.HilbertVec n := fun x =>
    PParabolic.HilbertVec.ofVec (fun i => (fderiv ℝ χ x) (PParabolic.FunctionSpaces.Internal.basisVec i))
  have hlocal := homtrunc_A2_local_fields p z D hD hDo χ hχ hχc
  have hχzero (x : PParabolic.Space n) (hx : x ∉ D) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport
      (f := χ) (fun hm => hx (hχsupp hm))
  have hχGDglobal : MemLp (fun x => χ x • z.val.snd x) q.q volume :=
    memLp_global_of_restrict hDo hlocal.2.1 (fun x hx => by rw [hχzero x hx]; simp)
  have hudχglobal : MemLp (fun x => z.val.fst x • dχ x) q.q volume :=
    memLp_global_of_restrict hDo hlocal.2.2 (fun x hx => by
      change z.val.fst x •
        PParabolic.HilbertVec.ofVec (fun i => (fderiv ℝ χ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) = 0
      rw [cutoffGradient_zero_outside χ hχsupp hx]
      simp)
  have hχuglobal : MemLp (fun x => χ x * z.val.fst x) q.q volume :=
    memLp_global_of_restrict hDo hlocal.1 (fun x hx => by rw [hχzero x hx]; simp)
  exact ⟨hχuglobal, hχGDglobal, hudχglobal⟩

/-- The cutoff product rule together with the associated source identities. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.homtrunc_A2 {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p)
    (D : Set (PParabolic.Space n)) (hD : Bornology.IsBounded D) (hDo : IsOpen D)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχsupp : tsupport χ ⊆ D) :
    let q : PParabolic.Exponent := ⟨min p.val 2, by
      exact (lt_min_iff).2 ⟨p.one_lt, by norm_num⟩⟩
    let dχ : PParabolic.Space n → PParabolic.HilbertVec n := fun x =>
      PParabolic.HilbertVec.ofVec (fun i => (fderiv ℝ χ x) (PParabolic.FunctionSpaces.Internal.basisVec i))
    MemLp (fun x => χ x * z.val.fst x) q.q volume ∧
    MemLp (fun x => χ x • z.val.snd x + z.val.fst x • dχ x) q.q volume ∧
    PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (fun x => χ x * z.val.fst x)
      (fun x => (χ x • z.val.snd x + z.val.fst x • dχ x).toVec) := by
  classical
  let q : PParabolic.Exponent := Wiener.homtruncExponent p
  let dχ : PParabolic.Space n → PParabolic.HilbertVec n := fun x =>
    PParabolic.HilbertVec.ofVec (fun i => (fderiv ℝ χ x) (PParabolic.FunctionSpaces.Internal.basisVec i))
  have hfields := Wiener.homtrunc_A2_fields p z D hD hDo χ hχ hχc hχsupp
  have hA1 := PParabolic.FunctionSpaces.Internal.homtrunc_A1 p z D hD hDo
  have hwD : PParabolic.FunctionSpaces.HasWeakGradientOn D (z.val.fst : PParabolic.Space n → ℝ)
      (fun x i => z.val.snd x i) :=
    PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (Set.subset_univ D) z.property
  let uD : PParabolic.FunctionSpaces.W1pFunction D q.q :=
    { toFun := z.val.fst
      grad := fun x i => z.val.snd x i
      memLp := hA1.1
      gradMemLp := fun i => hA1.2.1.eval_piLp i
      hasWeakGradient := hwD }
  let vD : PParabolic.FunctionSpaces.W1pFunction D q.q :=
    { toFun := fun x => χ x * z.val.fst x
      grad := fun x i =>
        (χ x • z.val.snd x + z.val.fst x • dχ x).toVec i
      memLp := hfields.1.restrict D
      gradMemLp := fun i => by
        have h1 : MemLp (fun x => (χ x • z.val.snd x).toVec i) q.q
            (volume.restrict D) := by
          simpa only [PParabolic.HilbertVec.toVec, Pi.smul_apply, smul_eq_mul] using
            (hfields.2.1.eval_piLp i).restrict D
        have h2 : MemLp (fun x => (z.val.fst x • dχ x).toVec i) q.q
            (volume.restrict D) := by
          simpa only [PParabolic.HilbertVec.toVec, PParabolic.HilbertVec.ofVec, PiLp.toLp_apply,
            Pi.smul_apply, smul_eq_mul] using (hfields.2.2.eval_piLp i).restrict D
        exact h1.add h2
      hasWeakGradient := by
        simpa [uD, dχ] using
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.weakGradient_compactSmooth_mul q hDo uD hχ }
  have hvzero : ∀ᵐ x ∂(volume.restrict D), x ∉ tsupport χ → vD.toFun x = 0 := by
    filter_upwards with x
    intro hx
    change χ x * z.val.fst x = 0
    rw [image_eq_zero_of_notMem_tsupport hx]
    simp
  have hcut := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_zeroExtension q hDo
    hχc.isCompact hχsupp vD hvzero
  have hχzero (x : PParabolic.Space n) (hx : x ∉ D) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => hx (hχsupp hm))
  have hval : D.indicator vD.toFun = (fun x => χ x * z.val.fst x) := by
    funext x
    by_cases hx : x ∈ D
    · simp [hx, vD]
    · simp [hx, vD, hχzero x hx]
  have hgrad (i : Fin n) :
      D.indicator (fun x => vD.grad x i) =
        fun x => (χ x • z.val.snd x + z.val.fst x • dχ x).toVec i := by
    funext x
    by_cases hx : x ∈ D
    · simp [hx, vD]
    · simp only [Set.indicator_of_notMem hx, vD]
      rw [hχzero x hx, zero_smul, zero_add]
      rw [show dχ x = 0 from Wiener.cutoffGradient_zero_outside χ hχsupp hx]
      simp
  have hweak := PParabolic.FunctionSpaces.Internal.weakGradient_congr_ae
    (Filter.Eventually.of_forall (fun x => congrFun hval x))
    (fun i => Filter.Eventually.of_forall (fun x => congrFun (hgrad i) x)) hcut
  refine ⟨hfields.1, hfields.2.1.add hfields.2.2, ?_⟩
  exact hweak

end Wiener
