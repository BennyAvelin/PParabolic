/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The source slice is embedded as its unique `L²` equivalence class. The
result gives its continuous representative, uniqueness, a joint space-time
Lipschitz estimate, and the source `L∞` bound. -/
module

public import PParabolic.Equation.Resolutivity.Data.Compare
import PParabolic.FunctionSpaces.ParabolicSobolev.Data.Translate
import PParabolic.FunctionSpaces.ParabolicSobolev.Data.RepDetail
public import PParabolic.Analysis.Euclidean
public import PParabolic.FunctionSpaces.Sobolev.SobolevClasses
import PParabolic.FunctionSpaces.ParabolicSobolev.Data.ExistCore
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Data
end Wiener.Resolutivity.Data


@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Wiener.Resolutivity.Data

local instance _root_.PParabolic.Equation.Internal.Resolutivity.Data.factTwoLp : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The compactly supported continuous datum on a source slice has its actual
L² equivalence class. -/
theorem _root_.PParabolic.Equation.Internal.Resolutivity.Data.sourceSlice_memLp {n : ℕ} {T : ℝ}
    (G : PParabolic.Space n × Icc (0 : ℝ) T → ℝ) (hG : Continuous G)
    (hSupport : ∃ K : Set (PParabolic.Space n), IsCompact K ∧
      ∀ t x, x ∉ K → G (x, t) = 0)
    (t : Icc (0 : ℝ) T) :
    MemLp (fun x : PParabolic.Space n => G (x, t)) (2 : ℝ≥0∞) volume := by
  rcases hSupport with ⟨K, hK, hzero⟩
  have hslice : Continuous (fun x : PParabolic.Space n => G (x, t)) := by
    exact hG.comp (continuous_id.prodMk continuous_const)
  have hcompact : HasCompactSupport (fun x : PParabolic.Space n => G (x, t)) := by
    apply HasCompactSupport.intro hK
    intro x hx
    exact hzero t x hx
  exact hslice.memLp_of_hasCompactSupport hcompact

/-- The L² class corresponding to a continuous source slice. It is the class
of the displayed function, so it does not select a representative. -/
noncomputable def _root_.PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp {n : ℕ} {T : ℝ}
    (G : PParabolic.Space n × Icc (0 : ℝ) T → ℝ) (hG : Continuous G)
    (hSupport : ∃ K : Set (PParabolic.Space n), IsCompact K ∧
      ∀ t x, x ∉ K → G (x, t) = 0)
    (t : Icc (0 : ℝ) T) :
    Lp ℝ 2 (volume : Measure (PParabolic.Space n)) :=
  (PParabolic.Equation.Internal.Resolutivity.Data.sourceSlice_memLp G hG hSupport t).toLp (fun x => G (x, t))

theorem _root_.PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp_ae {n : ℕ} {T : ℝ}
    (G : PParabolic.Space n × Icc (0 : ℝ) T → ℝ) (hG : Continuous G)
    (hSupport : ∃ K : Set (PParabolic.Space n), IsCompact K ∧
      ∀ t x, x ∉ K → G (x, t) = 0)
    (t : Icc (0 : ℝ) T) :
    (PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t : PParabolic.Space n → ℝ) =ᵐ[volume]
      fun x => G (x, t) :=
  (PParabolic.Equation.Internal.Resolutivity.Data.sourceSlice_memLp G hG hSupport t).coeFn_toLp

private theorem memLpTop_norm_le_of_abs_bound {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hmem : MemLp f (⊤ : ℝ≥0∞) μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂μ, |f x| ≤ C) :
    ‖hmem.toLp f‖ ≤ C := by
  have hEnormBound : (fun x => ‖f x‖ₑ) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal C := by
    filter_upwards [hbound] with x hx
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hx
  have hE : eLpNorm f (⊤ : ℝ≥0∞) μ ≤ ENNReal.ofReal C := by
    rw [eLpNorm_exponent_top hmem.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
    exact essSup_le_of_ae_le _ hEnormBound
  have hnorm : ‖hmem.toLp f‖ = (eLpNorm f (⊤ : ℝ≥0∞) μ).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp]
  calc
    ‖hmem.toLp f‖ = (eLpNorm f (⊤ : ℝ≥0∞) μ).toReal := hnorm
    _ ≤ (ENNReal.ofReal C).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
    _ = C := ENNReal.toReal_ofReal hC

private theorem memLpTop_abs_bound_of_norm {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hmem : MemLp f (⊤ : ℝ≥0∞) μ) {C : ℝ} (hC : 0 ≤ C)
    (hnorm : ‖hmem.toLp f‖ ≤ C) :
    ∀ᵐ x ∂μ, |f x| ≤ C := by
  have htop : eLpNorm f (⊤ : ℝ≥0∞) μ ≠ ∞ := hmem.eLpNorm_ne_top
  have hnormEq : ‖hmem.toLp f‖ = (eLpNorm f (⊤ : ℝ≥0∞) μ).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp]
  have hess : eLpNormEssSup f μ = ENNReal.ofReal ‖hmem.toLp f‖ := by
    calc
      eLpNormEssSup f μ = eLpNorm f (⊤ : ℝ≥0∞) μ :=
        (eLpNorm_exponent_top hmem.aestronglyMeasurable).symm
      _ = ENNReal.ofReal ((eLpNorm f (⊤ : ℝ≥0∞) μ).toReal) :=
        (ENNReal.ofReal_toReal htop).symm
      _ = ENNReal.ofReal ‖hmem.toLp f‖ := by rw [hnormEq]
  filter_upwards [enorm_ae_le_eLpNormEssSup f μ] with x hx
  have hx' : ENNReal.ofReal |f x| ≤ ENNReal.ofReal C := by
    calc
      ENNReal.ofReal |f x| = ‖f x‖ₑ := (Real.enorm_eq_ofReal_abs _).symm
      _ ≤ eLpNormEssSup f μ := hx
      _ = ENNReal.ofReal ‖hmem.toLp f‖ := hess
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hnorm
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hx'

private theorem resolvent_translation_ae {n : ℕ} (p : PParabolic.Exponent)
    (hn : 1 ≤ n) (lam : ℝ) (hlam : 0 < lam)
    (g : Lp ℝ 2 (volume : Measure (PParabolic.Space n)))
    (y : PParabolic.Space n) :
    ((PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam
        (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y g)).val.fst :
          PParabolic.Space n → ℝ) =ᵐ[volume]
      fun x => (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.fst (x + y) := by
  classical
  rcases PParabolic.FunctionSpaces.Internal.Resolutivity.Data.wholeSpaceResolvent_translation_commutes p hn lam hlam g y with
    ⟨u, hu, hunique⟩
  have hsourceMin : ∀ w : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule
      (n := n) p,
      PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g
          (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g) ≤
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g w := by
    change ∀ w, PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g
        (Classical.choose (ExistsUnique.exists
          (PParabolic.FunctionSpaces.Internal.Resolutivity.Data.exists_unique_wholeSpaceResolvent_minimizer p hn lam hlam g))) ≤
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g w
    exact Classical.choose_spec (ExistsUnique.exists
      (PParabolic.FunctionSpaces.Internal.Resolutivity.Data.exists_unique_wholeSpaceResolvent_minimizer p hn lam hlam g))
  rcases PParabolic.FunctionSpaces.Internal.Resolutivity.Data.exists_unique_wholeSpaceResolvent_minimizer p hn lam hlam g with
    ⟨z, hz, hzUnique⟩
  have hRtoZ : PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g = z :=
    hzUnique _ hsourceMin
  have huToZ : u = z := hzUnique _ hu.1
  have huR : u = PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g := huToZ.trans hRtoZ.symm
  let gShift := PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y g
  let uShift := PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y u
  have huShiftMin : ∀ w : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule
      (n := n) p,
      PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam gShift uShift ≤
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam gShift w := by
    exact (hu.2 uShift).2 rfl
  rcases PParabolic.FunctionSpaces.Internal.Resolutivity.Data.exists_unique_wholeSpaceResolvent_minimizer p hn lam hlam gShift with
    ⟨zShift, hzShift, hzShiftUnique⟩
  have hRShiftMin : ∀ w : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule
      (n := n) p,
      PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam gShift
          (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam gShift) ≤
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam gShift w := by
    change ∀ w, PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam gShift
        (Classical.choose (ExistsUnique.exists
          (PParabolic.FunctionSpaces.Internal.Resolutivity.Data.exists_unique_wholeSpaceResolvent_minimizer p hn lam hlam gShift))) ≤
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam gShift w
    exact Classical.choose_spec (ExistsUnique.exists
      (PParabolic.FunctionSpaces.Internal.Resolutivity.Data.exists_unique_wholeSpaceResolvent_minimizer p hn lam hlam gShift))
  have hRShiftToZ : PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam gShift = zShift :=
    hzShiftUnique _ hRShiftMin
  have huShiftToZ : uShift = zShift := hzShiftUnique _ huShiftMin
  have hRShiftEq : PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam gShift = uShift :=
    hRShiftToZ.trans huShiftToZ.symm
  have hresolventEq : PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam gShift =
    PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y
        (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g) := by
    calc
      PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam gShift = uShift := hRShiftEq
      _ = PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y
          (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g) :=
        congrArg (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y) huR
  have hvalueEq := congrArg (fun z => z.val.fst) hresolventEq
  have hvalueAE := (Lp.ext_iff).mp hvalueEq
  have hcomponents := PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous_components
    p y (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g)
  have htranslateAE :=
    ((Lp.ext_iff).mp hcomponents.1).trans
      (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp_ae (2 : ℝ≥0∞) y
        (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.fst)
  exact hvalueAE.trans htranslateAE

private theorem source_spatial_lipschitz_nonneg {n : ℕ} {T Lx : ℝ}
    (hn : 1 ≤ n) (hT : 0 < T)
    (G : PParabolic.Space n × Icc (0 : ℝ) T → ℝ)
    (hsp : ∀ t x y, |G (x, t) - G (y, t)| ≤
      Lx * PParabolic.spatialLength (x - y)) :
    0 ≤ Lx := by
  let t₀ : Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT.le⟩⟩
  let i : Fin n := ⟨0, Nat.zero_lt_one.trans_le hn⟩
  let y : PParabolic.Space n := Pi.single i (1 : ℝ)
  have hy : 0 < PParabolic.spatialLength y := by
    rw [PParabolic.spatialLength]
    have hterm : 0 < y i ^ 2 := by simp [y]
    have hsum : y i ^ 2 ≤ ∑ j : Fin n, y j ^ 2 :=
      Finset.single_le_sum (fun j hj => sq_nonneg (y j)) (Finset.mem_univ i)
    exact Real.sqrt_pos.2 (lt_of_lt_of_le hterm hsum)
  by_contra hnot
  have hneg : Lx < 0 := lt_of_not_ge hnot
  have hprod : Lx * PParabolic.spatialLength y < 0 :=
    mul_neg_of_neg_of_pos hneg hy
  have hvec : (0 : PParabolic.Space n) - (-y) = y := by
    ext j
    simp
  have hbound := hsp t₀ 0 (-y)
  rw [hvec] at hbound
  linarith [abs_nonneg (G (0, t₀) - G (-y, t₀))]

private theorem source_time_lipschitz_nonneg {T Lt : ℝ}
    (hT : 0 < T) {n : ℕ}
    (G : PParabolic.Space n × Icc (0 : ℝ) T → ℝ)
    (htime : ∀ x s t, |G (x, t) - G (x, s)| ≤
      Lt * |(t : ℝ) - (s : ℝ)|) :
    0 ≤ Lt := by
  let s₀ : Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT.le⟩⟩
  let t₀ : Icc (0 : ℝ) T := ⟨T, ⟨hT.le, le_rfl⟩⟩
  by_contra hnot
  have hneg : Lt < 0 := lt_of_not_ge hnot
  have hdist : |(t₀ : ℝ) - (s₀ : ℝ)| = T := by
    rw [show (t₀ : ℝ) = T by rfl, show (s₀ : ℝ) = 0 by rfl]
    simp [abs_of_pos hT]
  have hprod : Lt * |(t₀ : ℝ) - (s₀ : ℝ)| < 0 := by
    rw [hdist]
    exact mul_neg_of_neg_of_pos hneg hT
  have hbound := htime (0 : PParabolic.Space n) s₀ t₀
  linarith [abs_nonneg (G (0, t₀) - G (0, s₀))]

/-- Every resolvent slice of a compactly supported, separately Lipschitz
source has a unique jointly continuous representative. The spatial length in
the estimates is Euclidean, as in the source. -/
theorem _root_.PParabolic.Equation.Internal.Resolutivity.Data.exists_unique_jointly_continuous_resolvent_source
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {T Lx Lt : ℝ}
    (hT : 0 < T)
    (G : PParabolic.Space n × Icc (0 : ℝ) T → ℝ) (hG : Continuous G)
    (hSupport : ∃ K : Set (PParabolic.Space n), IsCompact K ∧
      ∀ t x, x ∉ K → G (x, t) = 0)
    (_hW1p : ∀ t : Icc (0 : ℝ) T,
      ∃ z : PParabolic.Sobolev p
        (isOpen_univ : IsOpen (Set.univ : Set (PParabolic.Space n))),
        (z.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => G (x, t))
    (hsp : ∀ t x y, |G (x, t) - G (y, t)| ≤
      Lx * PParabolic.spatialLength (x - y))
    (htime : ∀ x s t, |G (x, t) - G (x, s)| ≤
      Lt * |(t : ℝ) - (s : ℝ)|) :
    let data : Icc (0 : ℝ) T → Lp ℝ 2 (volume : Measure (PParabolic.Space n)) :=
      fun t => PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t
    let sourceSup : ℝ :=
      sSup (Set.range fun z : PParabolic.Space n × Icc (0 : ℝ) T => |G z|)
    ∀ lam : ℝ, (hlam : 0 < lam) →
      let resolventValue : Icc (0 : ℝ) T → PParabolic.Space n → ℝ := fun t x =>
        (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.fst x
      ∃ F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ,
        Continuous F ∧
        (∀ t, (fun x => F (x, t)) =ᵐ[volume] fun x => resolventValue t x) ∧
        (∀ H : PParabolic.Space n × Icc (0 : ℝ) T → ℝ, Continuous H →
          (∀ t, (fun x => H (x, t)) =ᵐ[volume] fun x => resolventValue t x) →
          H = F) ∧
        (∀ x y t s,
          |F (x, t) - F (y, s)| ≤
            Lx * PParabolic.spatialLength (x - y) + Lt * |(t : ℝ) - (s : ℝ)|) ∧
        (∀ x t, |F (x, t)| ≤ sourceSup) ∧
        sSup (Set.range fun z : PParabolic.Space n × Icc (0 : ℝ) T => |F z|) ≤ sourceSup := by
  classical
  intro data sourceSup lam hlam resolventValue
  rcases hSupport with ⟨K, hK, hzero⟩
  have hLx : 0 ≤ Lx := Wiener.Resolutivity.Data.source_spatial_lipschitz_nonneg hn hT G hsp
  have hLt : 0 ≤ Lt := Wiener.Resolutivity.Data.source_time_lipschitz_nonneg hT G htime
  let absG : PParabolic.Space n × Icc (0 : ℝ) T → ℝ := fun z => |G z|
  have hAbsG : Continuous absG := continuous_abs.comp hG
  have hKprod : IsCompact (K ×ˢ (Set.univ : Set (Icc (0 : ℝ) T))) :=
    hK.prod isCompact_univ
  have hAbsImage : IsCompact
      (absG '' (K ×ˢ (Set.univ : Set (Icc (0 : ℝ) T)))) :=
    hKprod.image hAbsG
  have hImageBdd : BddAbove
      (absG '' (K ×ˢ (Set.univ : Set (Icc (0 : ℝ) T)))) := hAbsImage.bddAbove
  rcases hImageBdd with ⟨B, hB⟩
  have hRangeSub : Set.range absG ⊆
      (absG '' (K ×ˢ (Set.univ : Set (Icc (0 : ℝ) T)))) ∪ {0} := by
    rintro r ⟨⟨x, t⟩, rfl⟩
    by_cases hx : x ∈ K
    · left
      exact ⟨(x, t), ⟨hx, Set.mem_univ t⟩, rfl⟩
    · right
      simp [absG, hzero t x hx]
  have hRangeBdd : BddAbove (Set.range absG) := by
    refine ⟨max B 0, ?_⟩
    intro r hr
    rcases hRangeSub hr with hImage | hr0
    · exact le_trans (hB hImage) (le_max_left _ _)
    · rw [Set.mem_singleton_iff.mp hr0]
      exact le_max_right _ _
  let tzero : Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT.le⟩⟩
  have hRangeNonempty : (Set.range absG).Nonempty :=
    ⟨absG (0, tzero), ⟨(0, tzero), rfl⟩⟩
  have hSourceBound (x : PParabolic.Space n) (t : Icc (0 : ℝ) T) :
      |G (x, t)| ≤ sourceSup :=
    le_csSup hRangeBdd ⟨(x, t), rfl⟩
  have hSourceSupNonneg : 0 ≤ sourceSup := by
    exact le_trans (abs_nonneg (G (0, tzero)))
      (hSourceBound 0 tzero)
  have hDataAE (t : Icc (0 : ℝ) T) :
      (data t : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => G (x, t) :=
    PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp_ae G hG ⟨K, hK, hzero⟩ t
  have hSliceCont (t : Icc (0 : ℝ) T) :
      Continuous (fun x : PParabolic.Space n => G (x, t)) := by
    exact hG.comp (continuous_id.prodMk continuous_const)
  have hSliceCompact (t : Icc (0 : ℝ) T) :
      HasCompactSupport (fun x : PParabolic.Space n => G (x, t)) := by
    apply HasCompactSupport.intro hK
    intro x hx
    exact hzero t x hx
  have hDataInf (t : Icc (0 : ℝ) T) :
      MemLp (fun x : PParabolic.Space n => data t x) (⊤ : ℝ≥0∞) volume := by
    have hGinf : MemLp (fun x : PParabolic.Space n => G (x, t))
        (⊤ : ℝ≥0∞) volume :=
      (hSliceCont t).memLp_top_of_hasCompactSupport (hSliceCompact t) volume
    exact hGinf.ae_eq (hDataAE t).symm
  have hDataInfBound (t : Icc (0 : ℝ) T) :
      ∀ᵐ x ∂volume, |data t x| ≤ sourceSup := by
    filter_upwards [hDataAE t] with x hx
    rw [hx]
    exact hSourceBound x t
  have hDataNormBound (t : Icc (0 : ℝ) T) :
      ‖(hDataInf t).toLp (fun x => data t x)‖ ≤ sourceSup :=
    Wiener.Resolutivity.Data.memLpTop_norm_le_of_abs_bound (hDataInf t) hSourceSupNonneg
      (hDataInfBound t)
  have hSpatialShift (t : Icc (0 : ℝ) T) (y : PParabolic.Space n) :
      ∀ᵐ x ∂volume,
        |resolventValue t (x + y) - resolventValue t x| ≤
          Lx * PParabolic.spatialLength y := by
    let dShift := PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y (data t)
    have hshiftData : (fun x : PParabolic.Space n => dShift x) =ᵐ[volume]
        fun x => data t (x + y) :=
      PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp_ae (2 : ℝ≥0∞) y (data t)
    have hpres : QuasiMeasurePreserving
        (fun x : PParabolic.Space n => x + y)
        volume volume :=
      (measurePreserving_add_right (volume : Measure (PParabolic.Space n)) y).quasiMeasurePreserving
    have hshiftSource : (fun x : PParabolic.Space n => data t (x + y)) =ᵐ[volume]
        fun x => G (x + y, t) := hpres.ae_eq_comp (hDataAE t)
    have hdataDiff : ∀ᵐ x ∂volume, |(dShift - data t) x| ≤
        Lx * PParabolic.spatialLength y := by
      filter_upwards [Lp.coeFn_sub dShift (data t), hshiftData,
        hshiftSource, hDataAE t] with x hsub hshift hshiftG hbase
      rw [hsub, Pi.sub_apply, hshift, hshiftG, hbase]
      have hvec : (x + y) - x = y := by abel
      simpa only [hvec] using hsp t (x + y) x
    have hlen : 0 ≤ PParabolic.spatialLength y := by
      unfold PParabolic.spatialLength
      exact Real.sqrt_nonneg _
    have hC : 0 ≤ Lx * PParabolic.spatialLength y := mul_nonneg hLx hlen
    have hdataDiffNorm : ∀ᵐ x ∂volume,
        ‖dShift x - data t x‖ ≤ Lx * PParabolic.spatialLength y := by
      filter_upwards [hdataDiff, Lp.coeFn_sub dShift (data t)] with x hx hsub
      rw [hsub, Pi.sub_apply] at hx
      simpa only [Real.norm_eq_abs] using hx
    have hdataDiffMem : MemLp (fun x : PParabolic.Space n => dShift x - data t x)
        (⊤ : ℝ≥0∞) volume :=
      memLp_top_of_bound
        ((Lp.aestronglyMeasurable dShift).sub (Lp.aestronglyMeasurable (data t)))
        (Lx * PParabolic.spatialLength y) hdataDiffNorm
    have hdataDiffMemLp : MemLp (fun x : PParabolic.Space n => (dShift - data t) x)
        (⊤ : ℝ≥0∞) volume :=
      hdataDiffMem.ae_eq (Lp.coeFn_sub dShift (data t)).symm
    obtain ⟨hOut, hOutBound⟩ :=
      (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent_linf_contraction p hn lam hlam).1
        dShift (data t) hdataDiffMemLp
    have hInputNorm := Wiener.Resolutivity.Data.memLpTop_norm_le_of_abs_bound hdataDiffMemLp hC hdataDiff
    have hOutAE := Wiener.Resolutivity.Data.memLpTop_abs_bound_of_norm hOut hC
      (hOutBound.trans hInputNorm)
    have htranslate := Wiener.Resolutivity.Data.resolvent_translation_ae p hn lam hlam (data t) y
    filter_upwards [hOutAE, htranslate] with x hbound htranslated
    rw [htranslated] at hbound
    exact hbound
  have hRepExists (t : Icc (0 : ℝ) T) :
      ∃ v : PParabolic.Space n → ℝ,
        (∀ x y, |v x - v y| ≤ Lx * PParabolic.spatialLength (x - y)) ∧
        Continuous v ∧
        (v =ᵐ[volume] fun x => resolventValue t x) ∧
        (∀ w : PParabolic.Space n → ℝ,
          (∀ x y, |w x - w y| ≤ Lx * PParabolic.spatialLength (x - y)) →
          Continuous w →
          (w =ᵐ[volume] fun x => resolventValue t x) → w = v) ∧
        (∀ w : PParabolic.Space n → ℝ, Continuous w → ∀ M : ℝ,
          (∀ᵐ x ∂volume, |resolventValue t x - w x| ≤ M) →
          ∀ x, |v x - w x| ≤ M) := by
    exact PParabolic.FunctionSpaces.Internal.Resolutivity.Data.translation_lipschitz_representative hn (resolventValue t)
      (Lp.memLp (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.fst)
      Lx hLx (hSpatialShift t)
  let selectedRepresentative : Icc (0 : ℝ) T → PParabolic.Space n → ℝ :=
    fun t => Classical.choose (hRepExists t)
  have hRepSpec (t : Icc (0 : ℝ) T) := Classical.choose_spec (hRepExists t)
  let F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ :=
    fun z => selectedRepresentative z.2 z.1
  have hFslice (t : Icc (0 : ℝ) T) :
      (fun x => F (x, t)) =ᵐ[volume] fun x => resolventValue t x :=
    (hRepSpec t).2.2.1
  have hFtime (s t : Icc (0 : ℝ) T) (x : PParabolic.Space n) :
      |selectedRepresentative t x - selectedRepresentative s x| ≤
        Lt * |(t : ℝ) - (s : ℝ)| := by
    have htimeCompare : ∀ᵐ z ∂volume,
        |resolventValue t z - resolventValue s z| ≤
          Lt * |(t : ℝ) - (s : ℝ)| := by
      let C := Lt * |(t : ℝ) - (s : ℝ)|
      have hdiff : ∀ᵐ z ∂volume,
          |(data t - data s) z| ≤ C := by
        filter_upwards [Lp.coeFn_sub (data t) (data s), hDataAE t,
          hDataAE s] with z hsub ht hs
        rw [hsub, Pi.sub_apply, ht, hs]
        exact htime z s t
      have hC : 0 ≤ C := mul_nonneg hLt (abs_nonneg _)
      have hdiffNorm : ∀ᵐ z ∂volume,
          ‖data t z - data s z‖ ≤ C := by
        filter_upwards [hdiff, Lp.coeFn_sub (data t) (data s)] with z hz hsub
        rw [hsub, Pi.sub_apply] at hz
        simpa only [Real.norm_eq_abs] using hz
      have hdiffMem : MemLp (fun z : PParabolic.Space n => data t z - data s z)
          (⊤ : ℝ≥0∞) volume :=
        memLp_top_of_bound
          ((Lp.aestronglyMeasurable (data t)).sub
            (Lp.aestronglyMeasurable (data s))) C hdiffNorm
      have hdiffMemLp : MemLp (fun z : PParabolic.Space n => (data t - data s) z)
          (⊤ : ℝ≥0∞) volume :=
        hdiffMem.ae_eq (Lp.coeFn_sub (data t) (data s)).symm
      obtain ⟨hOut, hOutBound⟩ :=
        (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent_linf_contraction p hn lam hlam).1
          (data t) (data s) hdiffMemLp
      have hInputNorm := Wiener.Resolutivity.Data.memLpTop_norm_le_of_abs_bound hdiffMemLp hC hdiff
      exact Wiener.Resolutivity.Data.memLpTop_abs_bound_of_norm hOut hC (hOutBound.trans hInputNorm)
    obtain ⟨_, hcontT, _, _, hupgradeT⟩ := hRepSpec t
    obtain ⟨_, hcontS, hAE_S, _, _⟩ := hRepSpec s
    have hcompareBar : ∀ᵐ z ∂volume,
        |resolventValue t z - selectedRepresentative s z| ≤
          Lt * |(t : ℝ) - (s : ℝ)| := by
      filter_upwards [htimeCompare, hAE_S] with z hcomp hs
      have hs' : resolventValue s z = selectedRepresentative s z := hs.symm
      rw [hs'] at hcomp
      exact hcomp
    exact hupgradeT (selectedRepresentative s) hcontS
      (Lt * |(t : ℝ) - (s : ℝ)|) hcompareBar x
  have hFjoint : ∀ x y t s,
      |F (x, t) - F (y, s)| ≤
        Lx * PParabolic.spatialLength (x - y) + Lt * |(t : ℝ) - (s : ℝ)| := by
    intro x y t s
    have hT := hFtime s t x
    have hX := (hRepSpec s).1 x y
    calc
      |F (x, t) - F (y, s)| ≤
          |selectedRepresentative t x - selectedRepresentative s x| +
            |selectedRepresentative s x - selectedRepresentative s y| :=
        abs_sub_le _ _ _
      _ ≤ Lt * |(t : ℝ) - (s : ℝ)| +
          Lx * PParabolic.spatialLength (x - y) := add_le_add hT hX
      _ = Lx * PParabolic.spatialLength (x - y) +
          Lt * |(t : ℝ) - (s : ℝ)| := by ring
  let jointConstantValue : ℝ :=
    Lx * ‖PParabolic.HilbertVec.ofVecL n‖ + Lt
  have hjointConstantNonneg : 0 ≤ jointConstantValue :=
    add_nonneg
      (mul_nonneg hLx (norm_nonneg (PParabolic.HilbertVec.ofVecL n))) hLt
  let jointConstant : NNReal := ⟨jointConstantValue, hjointConstantNonneg⟩
  have hSpatialMetric (x y : PParabolic.Space n) :
      PParabolic.spatialLength (x - y) ≤
        ‖PParabolic.HilbertVec.ofVecL n‖ * dist x y := by
    have hle := (PParabolic.HilbertVec.ofVecL n).le_opNorm (x - y)
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,
      PParabolic.HilbertVec.ofVecL_apply, dist_eq_norm] using hle
  have hFmetric : ∀ z w : PParabolic.Space n × Icc (0 : ℝ) T,
      dist (F z) (F w) ≤ (jointConstant : ℝ) * dist z w := by
    intro z w
    have hdx : dist z.1 w.1 ≤ dist z w := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    have hdt : dist z.2 w.2 ≤ dist z w := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    have htimeDist : |(z.2 : ℝ) - (w.2 : ℝ)| ≤ dist z w := by
      rw [← Real.dist_eq]
      exact hdt.trans (le_rfl)
    have hspaceDist : PParabolic.spatialLength (z.1 - w.1) ≤
        ‖PParabolic.HilbertVec.ofVecL n‖ * dist z w :=
      (hSpatialMetric z.1 w.1).trans
        (mul_le_mul_of_nonneg_left hdx (norm_nonneg _))
    calc
      dist (F z) (F w) = |F z - F w| := Real.dist_eq _ _
      _ ≤ Lx * PParabolic.spatialLength (z.1 - w.1) +
          Lt * |(z.2 : ℝ) - (w.2 : ℝ)| := hFjoint z.1 w.1 z.2 w.2
      _ ≤ Lx * (‖PParabolic.HilbertVec.ofVecL n‖ * dist z w) + Lt * dist z w :=
        add_le_add
          (mul_le_mul_of_nonneg_left hspaceDist hLx)
          (mul_le_mul_of_nonneg_left htimeDist hLt)
      _ = (Lx * ‖PParabolic.HilbertVec.ofVecL n‖ + Lt) * dist z w := by ring
      _ = (jointConstant : ℝ) * dist z w := rfl
  have hFcontinuous : Continuous F :=
    (LipschitzWith.of_dist_le_mul hFmetric).continuous
  have hFpointwise (x : PParabolic.Space n) (t : Icc (0 : ℝ) T) :
      |F (x, t)| ≤ sourceSup := by
    obtain ⟨_, hcont, _, _, hupgrade⟩ := hRepSpec t
    have hDataOutputBound : ∀ᵐ z ∂volume,
        |resolventValue t z| ≤ sourceSup := by
      have hGinf : MemLp (fun z : PParabolic.Space n => G (z, t))
          (⊤ : ℝ≥0∞) volume :=
        (hSliceCont t).memLp_top_of_hasCompactSupport (hSliceCompact t) volume
      have hdataInf : MemLp (fun z : PParabolic.Space n => data t z)
          (⊤ : ℝ≥0∞) volume := hDataInf t
      obtain ⟨hOut, hOutBound⟩ :=
        (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent_linf_contraction p hn lam hlam).2
          (data t) hdataInf
      have hOutNorm := hOutBound.trans (hDataNormBound t)
      exact Wiener.Resolutivity.Data.memLpTop_abs_bound_of_norm hOut hSourceSupNonneg hOutNorm
    have hpoint := hupgrade (fun _ => (0 : ℝ)) continuous_const
      sourceSup (by
        filter_upwards [hDataOutputBound] with z hz
        simpa using hz)
    simpa [F, selectedRepresentative] using hpoint x
  have hFRangeNonempty :
      (Set.range fun z : PParabolic.Space n × Icc (0 : ℝ) T => |F z|).Nonempty :=
    ⟨|F (0, tzero)|, ⟨(0, tzero), rfl⟩⟩
  have hFNorm :
      sSup (Set.range fun z : PParabolic.Space n × Icc (0 : ℝ) T => |F z|) ≤ sourceSup := by
    apply csSup_le hFRangeNonempty
    intro r hr
    rcases hr with ⟨z, rfl⟩
    exact hFpointwise z.1 z.2
  refine ⟨F, hFcontinuous, hFslice, ?_, hFjoint, ?_, hFNorm⟩
  · intro H hH hHslice
    funext z
    have hHsliceCont (t : Icc (0 : ℝ) T) :
        Continuous (fun x : PParabolic.Space n => H (x, t)) := by
      exact hH.comp (continuous_id.prodMk continuous_const)
    have hEq (t : Icc (0 : ℝ) T) :
        ∀ x, selectedRepresentative t x = H (x, t) := by
      obtain ⟨_, _, hFae, _, hupgrade⟩ := hRepSpec t
      have hzero : ∀ᵐ x ∂volume,
          |resolventValue t x - H (x, t)| ≤ 0 := by
        filter_upwards [hFslice t, hHslice t] with x hF hH'
        have huH : resolventValue t x = H (x, t) := hH'.symm
        rw [huH]
        simp
      have hpt := hupgrade (fun x => H (x, t)) (hHsliceCont t) 0 hzero
      intro x
      have := hpt x
      have habs : |selectedRepresentative t x - H (x, t)| = 0 :=
        le_antisymm this (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp habs)
    simpa [F] using (hEq z.2 z.1).symm
  · exact hFpointwise

end Wiener.Resolutivity.Data

end
