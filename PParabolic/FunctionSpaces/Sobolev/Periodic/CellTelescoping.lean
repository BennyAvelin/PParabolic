/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Periodic.SmoothGraph
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Pi

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace PParabolic.FunctionSpaces.Internal.Periodic

def cellSplice {n : ℕ} (k : ℕ) (x y : Space n) : Space n :=
  fun i => if (i : ℕ) < k then y i else x i

private def cellIcc (n : ℕ) (ℓ : ℝ) : Set (Space n) :=
  Set.univ.pi (fun _ : Fin n => Icc (-(ℓ / 2)) (ℓ / 2))

private def cellRestIoc (n : ℕ) (ℓ : ℝ) : Set (Space n) :=
  Set.univ.pi (fun _ : Fin n => Ioc (-(ℓ / 2)) (ℓ / 2))

private def cellRestIcc (n : ℕ) (ℓ : ℝ) : Set (Space n) :=
  Set.univ.pi (fun _ : Fin n => Icc (-(ℓ / 2)) (ℓ / 2))

private theorem cell_subset_cellIcc {n : ℕ} {ℓ : ℝ} :
    cell (n := n) ℓ 0 ⊆ cellIcc n ℓ := by
  intro x hx
  simp only [cell, Set.mem_ofPred_eq] at hx
  simp only [cellIcc, Set.mem_pi, Set.mem_univ, true_implies]
  intro i
  exact Ioc_subset_Icc_self (by simpa using hx i)

private theorem cellRestIoc_subset_cellRestIcc {n : ℕ} {ℓ : ℝ} :
    cellRestIoc n ℓ ⊆ cellRestIcc n ℓ := by
  intro x hx
  simp only [cellRestIoc, Set.mem_pi, Set.mem_univ, true_implies] at hx
  simp only [cellRestIcc, Set.mem_pi, Set.mem_univ, true_implies]
  intro i
  exact Ioc_subset_Icc_self (hx i)

private theorem cell_image_piFinSuccAbove {m : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    (i : Fin (m + 1)) :
    let e : Space (m + 1) ≃ᵐ ℝ × Space m :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    e '' cell (n := m + 1) ℓ 0 =
      Ioc (-(ℓ / 2)) (ℓ / 2) ×ˢ cellRestIoc m ℓ := by
  let e : Space (m + 1) ≃ᵐ ℝ × Space m :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  have hcell (x : Space (m + 1)) : x ∈ cell (n := m + 1) ℓ 0 ↔
      ∀ j, x j ∈ Ioc (-(ℓ / 2)) (ℓ / 2) := by
    simp [cell]
  have hrest (y : Space m) : y ∈ cellRestIoc m ℓ ↔
      ∀ j, y j ∈ Ioc (-(ℓ / 2)) (ℓ / 2) := by
    simp [cellRestIoc, Set.mem_pi]
  ext z
  rcases z with ⟨t, y⟩
  constructor
  · rintro ⟨x, hx, hxe⟩
    have hxEq : x = e.symm (t, y) := by
      rw [← e.symm_apply_apply x, hxe]
    subst x
    have ht : e.symm (t, y) i = t := by
      change Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) i t y i = t
      simp
    have hy (j : Fin m) : e.symm (t, y) (i.succAbove j) = y j := by
      change Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) i t y (i.succAbove j) = y j
      simp
    have hxQ := (hcell (e.symm (t, y))).1 hx
    refine ⟨?_, ?_⟩
    · simpa [ht] using hxQ i
    · apply (hrest y).mpr
      intro j
      simpa [hy j] using hxQ (i.succAbove j)
  · rintro ⟨ht, hy⟩
    have hyQ := (hrest y).1 hy
    have hs : e.symm (t, y) i = t := by
      change Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) i t y i = t
      simp
    have hs' (j : Fin m) : e.symm (t, y) (i.succAbove j) = y j := by
      change Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) i t y (i.succAbove j) = y j
      simp
    refine ⟨e.symm (t, y), ?_, e.apply_symm_apply _⟩
    apply (hcell _).mpr
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with hji | ⟨k, hji⟩
    · rw [hji]
      simpa [hs] using ht
    · rw [hji]
      simpa [hs' k] using hyQ k

private theorem integral_cell_update {m : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    (i : Fin (m + 1)) (F : Space (m + 1) → ℝ) (hF : Continuous F) :
    (∫ x in cell (n := m + 1) ℓ 0,
      (∫ t in Ioc (-(ℓ / 2)) (ℓ / 2), F (Function.update x i t) ∂volume) ∂volume) =
      ℓ * ∫ x in cell (n := m + 1) ℓ 0, F x ∂volume := by
  let e : Space (m + 1) ≃ᵐ ℝ × Space m :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  let E : (Space (m + 1) × ℝ) ≃ᵐ ((ℝ × Space m) × ℝ) :=
    MeasurableEquiv.prodCongr e (MeasurableEquiv.refl ℝ)
  let I : Set ℝ := Ioc (-(ℓ / 2)) (ℓ / 2)
  let Q : Set (Space (m + 1)) := cell (n := m + 1) ℓ 0
  let B : Set (Space m) := cellRestIoc m ℓ
  let A : Set (ℝ × Space m) := I ×ˢ B
  let G : Space (m + 1) × ℝ → ℝ := fun z => F (Function.update z.1 i z.2)
  let H : (ℝ × Space m) × ℝ → ℝ := fun z => F (e.symm (z.2, z.1.2))
  let K : Space m → ℝ := fun y => ∫ t in I, F (e.symm (t, y)) ∂volume
  have hℓ : 0 < ℓ := Fact.out
  have hIcc : IsCompact (Icc (-(ℓ / 2)) (ℓ / 2)) := isCompact_Icc
  have hBcc : IsCompact (cellRestIcc m ℓ) := by
    dsimp [cellRestIcc]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hQmeas : MeasurableSet Q := by
    simpa [Q, cell] using (MeasurableSet.univ_pi' (fun _ : Fin (m + 1) =>
      measurableSet_Ioc))
  have hBmeas : MeasurableSet B := by
    change MeasurableSet (Set.univ.pi (fun _ : Fin m => Ioc (-(ℓ / 2)) (ℓ / 2)))
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hAmeas : MeasurableSet A := MeasurableSet.prod
    (measurableSet_Ioc : MeasurableSet (Ioc (-(ℓ / 2)) (ℓ / 2))) hBmeas
  have hQcc : IsCompact (cellIcc (m + 1) ℓ) := by
    dsimp [cellIcc]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hQsub : Q ⊆ cellIcc (m + 1) ℓ := by
    exact cell_subset_cellIcc
  have hBsub : B ⊆ cellRestIcc m ℓ := by
    exact cellRestIoc_subset_cellRestIcc
  have he : MeasurePreserving e volume volume := by
    dsimp [e]
    exact volume_preserving_piFinSuccAbove _ i
  have hE : MeasurePreserving E volume volume := by
    dsimp [E]
    exact MeasurePreserving.prod he (MeasurePreserving.id volume)
  have heB := cell_image_piFinSuccAbove (ℓ := ℓ) i
  have heB' : e '' Q = A := by
    simpa [e, Q, A, B, I] using (cell_image_piFinSuccAbove (ℓ := ℓ) i)
  have hEimage : E '' (Q ×ˢ I) = A ×ˢ I := by
    ext z
    rcases z with ⟨⟨r, y⟩, t⟩
    simp only [Set.mem_image, Set.mem_prod]
    constructor
    · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, hz⟩
      have hz' : (e x, s) = ((r, y), t) := by
        change (e x, s) = ((r, y), t)
        exact hz
      obtain ⟨hfirst, hsecond⟩ := Prod.mk.inj hz'
      subst s
      have hA : (r, y) ∈ A := by
        rw [← hfirst, ← heB']
        exact ⟨x, hx, rfl⟩
      exact ⟨hA, hs⟩
    · rintro ⟨hA, ht⟩
      have hxe : (r, y) ∈ e '' Q := by rw [heB']; exact hA
      rcases hxe with ⟨x, hx, hxe⟩
      refine ⟨(x, t), ⟨hx, ht⟩, ?_⟩
      change (e x, t) = ((r, y), t)
      exact congrArg (fun q : ℝ × Space m => (q, t)) hxe
  have hupdate (x : Space (m + 1)) (t : ℝ) :
      Function.update x i t = e.symm (t, (e x).2) := by
    funext j
    rcases Fin.eq_self_or_eq_succAbove i j with hji | ⟨k, hji⟩
    · rw [hji]
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    · rw [hji]
      simp [Function.update, Fin.succAbove_ne, e,
        MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
  have heSymm : Continuous (fun z : ℝ × Space m => e.symm z) := by
    apply continuous_pi
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with hj | ⟨k, hj⟩
    · rw [hj]
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same]
      exact continuous_fst
    · rw [hj]
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_succAbove]
      exact (continuous_apply k).comp continuous_snd
  have hGcont : Continuous G := by fun_prop
  have hHcont : Continuous H := by
    apply hF.comp
    exact heSymm.comp (by fun_prop)
  have hKmap : ∀ x t, H (E (x, t)) = G (x, t) := by
    intro x t
    change F (e.symm (t, (e x).2)) = F (Function.update x i t)
    rw [← hupdate]
  have hGint : IntegrableOn G (Q ×ˢ I) (volume.prod volume) := by
    have hc := hGcont.continuousOn.integrableOn_compact
      (μ := volume.prod volume) (hQcc.prod hIcc)
    exact hc.mono_set (Set.prod_mono hQsub Ioc_subset_Icc_self)
  have hHint : IntegrableOn H (A ×ˢ I) ((volume.prod volume).prod volume) := by
    have hAcc : IsCompact (Icc (-(ℓ / 2)) (ℓ / 2) ×ˢ cellRestIcc m ℓ) :=
      hIcc.prod hBcc
    have hc := hHcont.continuousOn.integrableOn_compact
      (μ := (volume.prod volume).prod volume) (hAcc.prod hIcc)
    have hAub : A ⊆ Icc (-(ℓ / 2)) (ℓ / 2) ×ˢ cellRestIcc m ℓ :=
      Set.prod_mono Ioc_subset_Icc_self hBsub
    exact hc.mono_set (Set.prod_mono hAub Ioc_subset_Icc_self)
  have hH0cont : Continuous (fun z : ℝ × Space m => F (e.symm z)) := hF.comp heSymm
  have hH0int : IntegrableOn (fun z : ℝ × Space m => F (e.symm z)) A (volume.prod volume) := by
    have hc := hH0cont.continuousOn.integrableOn_compact
      (μ := volume.prod volume) (hIcc.prod hBcc)
    exact hc.mono_set (Set.prod_mono Ioc_subset_Icc_self hBsub)
  have hQset :
      (∫ x in Q, ∫ t in I, G (x, t) ∂volume) = ∫ z in Q ×ˢ I, G z ∂(volume.prod volume) :=
    (setIntegral_prod G hGint).symm
  have htrans :
      ∫ z in Q ×ˢ I, G z ∂(volume.prod volume) = ∫ z in A ×ˢ I, H z ∂((volume.prod volume).prod volume) := by
    calc
      _ = ∫ z in Q ×ˢ I, H (E z) ∂(volume.prod volume) := by
        apply setIntegral_congr_fun (hQmeas.prod measurableSet_Ioc)
        intro z hz
        exact (hKmap z.1 z.2).symm
      _ = ∫ z in E '' (Q ×ˢ I), H z ∂((volume.prod volume).prod volume) :=
        (hE.setIntegral_image_emb E.measurableEmbedding H (Q ×ˢ I)).symm
      _ = _ := by rw [hEimage]
  have htarget :
      ∫ z in A ×ˢ I, H z ∂((volume.prod volume).prod volume) =
        (∫ r in I, (1 : ℝ) ∂volume) * ∫ y in B, K y ∂volume := by
    calc
      _ = ∫ w in A, ∫ t in I, H (w, t) ∂volume ∂(volume.prod volume) :=
        setIntegral_prod H hHint
      _ = ∫ w in I ×ˢ B, K w.2 ∂(volume.prod volume) := by
        apply setIntegral_congr_fun hAmeas
        intro w hw
        rcases w with ⟨r, y⟩
        apply integral_congr_ae
        filter_upwards with t
        rfl
      _ = (∫ r in I, (1 : ℝ) ∂volume) * ∫ y in B, K y ∂volume := by
        simpa [smul_eq_mul] using
          (setIntegral_prod_mul (fun _ : ℝ => (1 : ℝ)) K I B)
  have hSwapInt : IntegrableOn
      (fun z : Space m × ℝ => F (e.symm z.swap)) (B ×ˢ I) (volume.prod volume) := by
    have hc := (hF.comp (heSymm.comp continuous_swap)).continuousOn.integrableOn_compact
      (μ := volume.prod volume) (hBcc.prod hIcc)
    exact hc.mono_set (Set.prod_mono hBsub Ioc_subset_Icc_self)
  have hrestIntegral : ∫ y in B, K y ∂volume = ∫ x in Q, F x ∂volume := by
    calc
      _ = ∫ z in B ×ˢ I, (fun z : Space m × ℝ => F (e.symm z.swap)) z
          ∂(volume.prod volume) := (setIntegral_prod _ hSwapInt).symm
      _ = ∫ z in A, (fun z : ℝ × Space m => F (e.symm z)) z
          ∂(volume.prod volume) := by
        rw [← setIntegral_prod_swap I B (fun z : ℝ × Space m => F (e.symm z))]
      _ = ∫ x in Q, F x ∂volume := by
        rw [← heB']
        rw [← Measure.volume_eq_prod ℝ (Space m)]
        simpa only [e.symm_apply_apply] using he.setIntegral_image_emb e.measurableEmbedding
          (fun z : ℝ × Space m => F (e.symm z)) Q
  have hconst : ∫ r in I, (1 : ℝ) ∂volume = ℓ := by
    simp [I, Real.volume_Ioc, hℓ.le]
  calc
    _ = ∫ z in Q ×ˢ I, G z ∂(volume.prod volume) := hQset
    _ = ∫ z in A ×ˢ I, H z ∂((volume.prod volume).prod volume) := htrans
    _ = _ := by rw [htarget, hconst, hrestIntegral]

private def splicePairMap {n : ℕ} (i : Fin n) (xy : Space n × Space n) : Space n × Space n :=
  (cellSplice (i : ℕ) xy.1 xy.2, cellSplice (i : ℕ) xy.2 xy.1)

private theorem measurable_splicePairMap {n : ℕ} (i : Fin n) :
    Measurable (splicePairMap i) := by
  change Measurable (fun xy : Space n × Space n =>
    ((fun (j : Fin n) => if (j : ℕ) < (i : ℕ) then xy.2 j else xy.1 j),
      fun (j : Fin n) => if (j : ℕ) < (i : ℕ) then xy.1 j else xy.2 j))
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr
    intro j
    by_cases hj : (j : ℕ) < (i : ℕ)
    · simp [hj]
      exact (measurable_pi_apply j).comp measurable_snd
    · simp [hj]
      exact (measurable_pi_apply j).comp measurable_fst
  · apply measurable_pi_iff.mpr
    intro j
    by_cases hj : (j : ℕ) < (i : ℕ)
    · simp [hj]
      exact (measurable_pi_apply j).comp measurable_fst
    · simp [hj]
      exact (measurable_pi_apply j).comp measurable_snd

private def splicePairEquiv {n : ℕ} (i : Fin n) :
    (Space n × Space n) ≃ᵐ (Space n × Space n) where
  toFun := splicePairMap i
  invFun := splicePairMap i
  left_inv := by
    intro xy
    rcases xy with ⟨x, y⟩
    ext j <;> by_cases hj : (j : ℕ) < (i : ℕ) <;>
      simp [splicePairMap, cellSplice, hj]
  right_inv := by
    intro xy
    rcases xy with ⟨x, y⟩
    ext j <;> by_cases hj : (j : ℕ) < (i : ℕ) <;>
      simp [splicePairMap, cellSplice, hj]
  measurable_toFun := measurable_splicePairMap i
  measurable_invFun := measurable_splicePairMap i

private theorem measurePreserving_splicePairMap {n : ℕ} (i : Fin n) :
    MeasurePreserving (splicePairMap i) volume volume := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  let coord : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun z j =>
    if (j : ℕ) < (i : ℕ) then (z j).swap else z j
  have hcoord (j : Fin n) : MeasurePreserving
      (fun z : ℝ × ℝ => if (j : ℕ) < (i : ℕ) then z.swap else z)
      (volume.prod volume) (volume.prod volume) := by
    by_cases hj : (j : ℕ) < (i : ℕ)
    · simpa only [if_pos hj] using (Measure.measurePreserving_swap :
        MeasurePreserving Prod.swap (volume.prod volume) (volume.prod volume))
    · simp only [if_neg hj]
      exact MeasurePreserving.id _
  have hp := measurePreserving_pi (fun _ : Fin n => volume.prod volume)
    (fun _ : Fin n => volume.prod volume) hcoord
  have he := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have hesymm : MeasurePreserving e.symm volume volume := MeasurePreserving.symm e he
  have h := he.comp (hp.comp hesymm)
  change MeasurePreserving (fun xy : Space n × Space n =>
    e (coord (e.symm xy))) volume volume at h
  convert h using 1
  · ext x j <;> by_cases hj : j < i <;>
      simp [splicePairMap, cellSplice, e, coord,
        MeasurableEquiv.arrowProdEquivProdArrow, hj]

private theorem measurePreserving_splicePairEquiv {n : ℕ} (i : Fin n) :
    MeasurePreserving (splicePairEquiv i) volume volume := by
  change MeasurePreserving (splicePairMap i) volume volume
  exact measurePreserving_splicePairMap i

private theorem splicePair_image_cell {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (i : Fin n) :
    splicePairEquiv i '' (cell ℓ (0 : Space n) ×ˢ cell ℓ 0) =
      cell ℓ (0 : Space n) ×ˢ cell ℓ 0 := by
  have hmaps : ∀ z, z ∈ cell ℓ (0 : Space n) ×ˢ cell ℓ 0 →
      splicePairEquiv i z ∈ cell ℓ (0 : Space n) ×ˢ cell ℓ 0 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    constructor
    · intro j
      by_cases hj : (j : ℕ) < (i : ℕ)
      · simpa [splicePairEquiv, splicePairMap, cellSplice, hj, cell] using hy j
      · simpa [splicePairEquiv, splicePairMap, cellSplice, hj, cell] using hx j
    · intro j
      by_cases hj : (j : ℕ) < (i : ℕ)
      · simpa [splicePairEquiv, splicePairMap, cellSplice, hj, cell] using hx j
      · simpa [splicePairEquiv, splicePairMap, cellSplice, hj, cell] using hy j
  apply Set.Subset.antisymm
  · intro w hw
    rcases hw with ⟨z, hz, hzw⟩
    rw [← hzw]
    exact hmaps z hz
  · intro z hz
    refine ⟨splicePairEquiv i z, hmaps z hz, ?_⟩
    exact (splicePairEquiv i).right_inv z

private theorem interval_difference_le_lp {c d : ℝ} (hcd : c < d)
    (g : ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (a b : ℝ)
    (ha : a ∈ Icc c d) (hb : b ∈ Icc c d) (p : Exponent) :
    |g b - g a| ≤ (d - c) ^ (1 / p.val.conjExponent) *
      (∫ t in Ioc c d, |deriv g t| ^ p.val) ^ (1 / p.val) := by
  let μ : Measure ℝ := volume.restrict (Ioc c d)
  have hDcont : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  have hcompact : IsCompact (Icc c d) := isCompact_Icc
  obtain ⟨C, hC⟩ := (hcompact.image hDcont).isBounded.exists_norm_le
  have hμfinite : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ, Real.volume_Ioc]
  let _ : IsFiniteMeasure μ := hμfinite
  have hbound : ∀ᵐ t ∂μ, ‖deriv g t‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hC (deriv g t) ⟨t, Ioc_subset_Icc_self ht, rfl⟩
  have hder : MemLp (deriv g) (ENNReal.ofReal p.val) μ :=
    MemLp.of_bound hDcont.aestronglyMeasurable C hbound
  let q : ℝ := p.val.conjExponent
  have hpq : p.val.HolderConjugate q := Real.HolderConjugate.conjExponent p.one_lt
  have hone : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal q) μ := by
    apply MemLp.of_bound aestronglyMeasurable_const 1
    exact ae_of_all _ fun _ => by norm_num
  have hholder := integral_mul_norm_le_Lp_mul_Lq hpq hder hone
  have hholder' :
      ∫ t in Ioc c d, |deriv g t| ≤
        (∫ t in Ioc c d, |deriv g t| ^ p.val) ^ (1 / p.val) *
          (d - c) ^ (1 / q) := by
    have hmu : μ.real univ = d - c := by
      simp [μ, hcd.le]
    simpa [μ, q, Real.norm_eq_abs, hmu, mul_comm] using hholder
  have hderInt : IntegrableOn (fun t => |deriv g t|) (Ioc c d) volume := by
    have hc := (hDcont.abs.continuousOn).integrableOn_compact (μ := volume) hcompact
    exact hc.mono_set Ioc_subset_Icc_self
  have huSubset : uIoc a b ⊆ Ioc c d := by
    rcases le_total a b with hab | hba
    · rw [uIoc_of_le hab]
      intro t ht
      exact ⟨lt_of_le_of_lt ha.1 ht.1, le_trans ht.2 hb.2⟩
    · rw [uIoc_of_ge hba]
      intro t ht
      exact ⟨lt_of_le_of_lt hb.1 ht.1, le_trans ht.2 ha.2⟩
  have hline : |g b - g a| ≤ ∫ t in Ioc c d, |deriv g t| := by
    have hFTC : ∫ t in a..b, deriv g t = g b - g a := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t ht
        exact (hg.differentiable (by norm_num) t).hasDerivAt
      · exact hDcont.intervalIntegrable a b
    calc
      |g b - g a| = ‖∫ t in a..b, deriv g t‖ := by rw [hFTC, Real.norm_eq_abs]
      _ ≤ ∫ t in uIoc a b, |deriv g t| := by
        simpa [Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := deriv g))
      _ ≤ ∫ t in Ioc c d, |deriv g t| :=
        setIntegral_mono_set hderInt (ae_of_all _ fun _ => abs_nonneg _)
          (ae_of_all _ huSubset)
  calc
    |g b - g a| ≤
        (∫ t in Ioc c d, |deriv g t| ^ p.val) ^ (1 / p.val) *
          (d - c) ^ (1 / q) := hline.trans hholder'
    _ = (d - c) ^ (1 / q) *
        (∫ t in Ioc c d, |deriv g t| ^ p.val) ^ (1 / p.val) := by ring

private theorem interval_difference_power_le {c d : ℝ} (hcd : c < d)
    (g : ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (a b : ℝ)
    (ha : a ∈ Icc c d) (hb : b ∈ Icc c d) (p : Exponent) :
    |g b - g a| ^ p.val ≤ (d - c) ^ (p.val - 1) *
      ∫ t in Ioc c d, |deriv g t| ^ p.val := by
  have hroot := interval_difference_le_lp hcd g hg a b ha hb p
  have hI : 0 ≤ ∫ t in Ioc c d, |deriv g t| ^ p.val := by
    apply setIntegral_nonneg_of_ae_restrict
    exact ae_of_all _ fun t => by positivity
  have hpow := Real.rpow_le_rpow (abs_nonneg _) hroot p.pos.le
  have hq : p.val.conjExponent ≠ 0 := (Real.HolderConjugate.conjExponent p.one_lt).symm.ne_zero
  have hexp : (1 / p.val.conjExponent) * p.val = p.val - 1 := by
    calc
      (1 / p.val.conjExponent) * p.val = p.val / p.val.conjExponent := by ring
      _ = p.val - 1 := (Real.HolderConjugate.conjExponent p.one_lt).div_conj_eq_sub_one
  calc
    |g b - g a| ^ p.val ≤
        ((d - c) ^ (1 / p.val.conjExponent) *
          (∫ t in Ioc c d, |deriv g t| ^ p.val) ^ (1 / p.val)) ^ p.val := hpow
    _ = (d - c) ^ (p.val - 1) *
        ∫ t in Ioc c d, |deriv g t| ^ p.val := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      rw [← Real.rpow_mul (le_of_lt (sub_pos.mpr hcd))]
      rw [hexp]
      rw [← Real.rpow_mul hI]
      rw [show (1 / p.val) * p.val = 1 by field_simp [p.pos.ne']]
      rw [Real.rpow_one]

private theorem cellSplice_step_eq_update {n : ℕ} (i : Fin n) (x y : Space n) :
    cellSplice ((i : ℕ) + 1) x y =
      Function.update (cellSplice (i : ℕ) x y) i (y i) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [cellSplice]
  · have hlt : (j : ℕ) < (i : ℕ) ∨ (i : ℕ) < (j : ℕ) := by omega
    rcases hlt with hlt | hgt
    · simp [cellSplice, hji, hlt, Nat.lt_succ_of_lt hlt]
    · have hnot : ¬ (j : ℕ) < (i : ℕ) + 1 := by omega
      have hjiNat : ¬ (j : ℕ) < (i : ℕ) := by omega
      simp [cellSplice, hji, hjiNat, hnot]

private theorem cell_splice_step_bound {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (p : Exponent)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin n)
    (x y : Space n) (hx : x ∈ cell (n := n) ℓ 0) (hy : y ∈ cell (n := n) ℓ 0) :
    |f (cellSplice ((i : ℕ) + 1) x y) - f (cellSplice (i : ℕ) x y)| ^ p.val ≤
      ℓ ^ (p.val - 1) *
        ∫ t in Ioc (-(ℓ / 2)) (ℓ / 2),
          |fderiv ℝ f (Function.update (cellSplice (i : ℕ) x y) i t)
            (PParabolic.FunctionSpaces.Internal.basisVec i)| ^ p.val := by
  let z : Space n := cellSplice (i : ℕ) x y
  let g : ℝ → ℝ := fun t => f (Function.update z i t)
  have hℓ : 0 < ℓ := Fact.out
  have hcd : -(ℓ / 2) < ℓ / 2 := by linarith
  have hxI : x i ∈ Icc (-(ℓ / 2)) (ℓ / 2) := by
    exact Ioc_subset_Icc_self (by simpa [cell] using hx i)
  have hyI : y i ∈ Icc (-(ℓ / 2)) (ℓ / 2) := by
    exact Ioc_subset_Icc_self (by simpa [cell] using hy i)
  have hzi : z i = x i := by simp [z, cellSplice]
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := by
    exact hf.comp (contDiff_update (k := (⊤ : ℕ∞)) z i)
  have hderiv (t : ℝ) :
      deriv g t = fderiv ℝ f (Function.update z i t)
        (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    have hcomp := fderiv_comp_deriv t (f := Function.update z i) (l := f)
      (hf.differentiable (by norm_num)).differentiableAt
      (hasDerivAt_update z i t).differentiableAt
    simpa [g, Function.comp_def, deriv_update,
      PParabolic.FunctionSpaces.Internal.basisVec] using hcomp
  have hstep := interval_difference_power_le hcd g hg (x i) (y i) hxI hyI p
  have hnew : f (cellSplice ((i : ℕ) + 1) x y) = g (y i) := by
    dsimp [g, z]
    rw [cellSplice_step_eq_update]
  have hold : f (cellSplice (i : ℕ) x y) = g (x i) := by
    change f z = f (Function.update z i (x i))
    rw [← hzi, Function.update_eq_self]
  rw [show ℓ / 2 - -(ℓ / 2) = ℓ by ring] at hstep
  rw [hnew, hold]
  simpa [g, z, hderiv] using hstep

private theorem cell_volume {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] :
    volume (cell (n := n) ℓ (0 : Space n)) = ENNReal.ofReal (ℓ ^ n) := by
  have hset : cell (n := n) ℓ (0 : Space n) =
      univ.pi (fun _ : Fin n => Ioc (-(ℓ / 2)) (ℓ / 2)) := by
    ext x
    simp [cell]
  rw [hset, volume_pi_pi]
  have hinterval : volume (Ioc (-(ℓ / 2)) (ℓ / 2)) = ENNReal.ofReal ℓ := by
    rw [Real.volume_Ioc]
    congr 1
    ring
  simp only [hinterval, Finset.prod_const, Finset.card_fin]
  exact (ENNReal.ofReal_pow (le_of_lt Fact.out) n).symm

theorem cell_coordinate_step {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (p : Exponent)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin n) :
    let Q := cell (n := n) ℓ 0
    (∫ x in Q, (∫ y in Q,
      |f (cellSplice (i + 1) x y) - f (cellSplice i x y)| ^ p.val ∂volume) ∂volume) ^
        (1 / p.val) ≤
      (ℓ ^ n) ^ (1 / p.val) * ℓ *
        (∫ x in Q, |fderiv ℝ f x (basisVec i)| ^ p.val ∂volume) ^ (1 / p.val) := by
  cases n with
  | zero =>
    exact Fin.elim0 i
  | succ m =>
    let n : ℕ := m + 1
    let Q : Set (Space n) := cell ℓ 0
    let QQ : Set (Space n × Space n) := Q ×ˢ Q
    let I : Set ℝ := Ioc (-(ℓ / 2)) (ℓ / 2)
    let D : Space n → ℝ := fun x => |fderiv ℝ f x (basisVec i)| ^ p.val
    let L : Space n × Space n → ℝ := fun xy =>
      |f (cellSplice ((i : ℕ) + 1) xy.1 xy.2) -
        f (cellSplice (i : ℕ) xy.1 xy.2)| ^ p.val
    let R : Space n → ℝ := fun x =>
      ℓ ^ (p.val - 1) * ∫ t in I, D (Function.update x i t) ∂volume
    have hℓ : 0 < ℓ := Fact.out
    have hQmeas : MeasurableSet Q := by
      simpa [Q, cell] using (MeasurableSet.univ_pi' (fun _ : Fin n => measurableSet_Ioc))
    have hQcc : IsCompact (cellIcc n ℓ) := by
      dsimp [cellIcc]
      exact isCompact_univ_pi fun _ => isCompact_Icc
    have hQsub : Q ⊆ cellIcc n ℓ := by
      exact cell_subset_cellIcc
    have hIcc : IsCompact (Icc (-(ℓ / 2)) (ℓ / 2)) := isCompact_Icc
    have hQQcc : IsCompact (cellIcc n ℓ ×ˢ cellIcc n ℓ) := hQcc.prod hQcc
    have hQQsub : QQ ⊆ cellIcc n ℓ ×ˢ cellIcc n ℓ := Set.prod_mono hQsub hQsub
    have hQQmeas : MeasurableSet QQ := hQmeas.prod hQmeas
    have hDder : Continuous (fun x : Space n => fderiv ℝ f x (basisVec i)) :=
      (hf.continuous_fderiv_apply (by norm_num)).comp
        (continuous_id.prodMk continuous_const)
    have hDcont : Continuous D := by
      dsimp [D]
      exact (Real.continuous_rpow_const p.pos.le).comp hDder.abs
    have hPhiCont : Continuous (fun z : Space n × ℝ =>
        D (Function.update z.1 i z.2)) := by
      apply hDcont.comp
      apply continuous_pi
      intro j
      by_cases hji : j = i
      · subst j
        simp [Function.update]
        fun_prop
      · simp [Function.update, hji]
        fun_prop
    have htripleCompact : IsCompact (cellIcc n ℓ ×ˢ Icc (-(ℓ / 2)) (ℓ / 2)) :=
      hQcc.prod hIcc
    have htripleSub : Q ×ˢ I ⊆
        cellIcc n ℓ ×ˢ Icc (-(ℓ / 2)) (ℓ / 2) :=
      Set.prod_mono hQsub Ioc_subset_Icc_self
    have hJoint : IntegrableOn (fun z : Space n × ℝ =>
        D (Function.update z.1 i z.2)) (Q ×ˢ I) (volume.prod volume) := by
      have hc := hPhiCont.continuousOn.integrableOn_compact
        (μ := volume.prod volume) htripleCompact
      exact hc.mono_set htripleSub
    have hRintBase : IntegrableOn (fun xy : Space n =>
          ∫ t in I, D (Function.update xy i t) ∂volume) Q volume := by
      have hj : Integrable (fun z : Space n × ℝ => D (Function.update z.1 i z.2))
          ((volume.restrict Q).prod (volume.restrict I)) := by
        simp only [← Measure.prod_restrict, IntegrableOn] at hJoint
        exact hJoint
      simpa [IntegrableOn] using hj.integral_prod_left
    have hRint : IntegrableOn R Q volume := by
      simpa [R, IntegrableOn] using hRintBase.const_mul (ℓ ^ (p.val - 1))
    have hLcont : Continuous L := by
      dsimp [L]
      have hsplice (k : ℕ) : Continuous
          (fun xy : Space n × Space n => cellSplice k xy.1 xy.2) := by
        apply continuous_pi
        intro j
        dsimp [cellSplice]
        split_ifs
        · exact (continuous_apply j).comp continuous_snd
        · exact (continuous_apply j).comp continuous_fst
      have hdiff : Continuous (fun xy : Space n × Space n =>
          f (cellSplice ((i : ℕ) + 1) xy.1 xy.2) -
            f (cellSplice (i : ℕ) xy.1 xy.2)) := by
        exact (hf.continuous.comp (hsplice ((i : ℕ) + 1))).sub
          (hf.continuous.comp (hsplice (i : ℕ)))
      exact (Real.continuous_rpow_const p.pos.le).comp hdiff.abs
    have hLint : IntegrableOn L QQ (volume.prod volume) := by
      have hc := hLcont.continuousOn.integrableOn_compact
        (μ := volume.prod volume) hQQcc
      exact hc.mono_set hQQsub
    have hQfinite : volume Q < ∞ := (measure_mono hQsub).trans_lt hQcc.measure_lt_top
    letI : IsFiniteMeasure (volume.restrict Q) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hQfinite⟩
    have hRfirstInt : IntegrableOn (fun xy : Space n × Space n => R xy.1)
        QQ (volume.prod volume) := by
      change Integrable (fun xy : Space n × Space n => R xy.1)
        ((volume.prod volume).restrict QQ)
      rw [← Measure.prod_restrict]
      simpa [mul_one] using hRint.mul_prod (integrable_const (1 : ℝ))
    have hImage : splicePairEquiv i '' QQ = QQ := by
      simpa [QQ, Q] using splicePair_image_cell (ℓ := ℓ) i
    have hPairInt : IntegrableOn (fun xy : Space n × Space n =>
        R (splicePairMap i xy).1) QQ (volume.prod volume) := by
      rw [← hImage] at hRfirstInt
      exact (measurePreserving_splicePairEquiv i).integrableOn_image
        (splicePairEquiv i).measurableEmbedding |>.mp hRfirstInt
    have hpoint (xy : Space n × Space n) (hxy : xy ∈ QQ) :
        L xy ≤ R (splicePairMap i xy).1 := by
      rcases hxy with ⟨hx, hy⟩
      simpa [L, R, D, splicePairMap, cellSplice] using
        cell_splice_step_bound p f hf i xy.1 xy.2 hx hy
    have hmono : (∫ xy in QQ, L xy ∂(volume.prod volume)) ≤
        ∫ xy in QQ, R (splicePairMap i xy).1 ∂(volume.prod volume) :=
      setIntegral_mono_on hLint hPairInt hQQmeas hpoint
    have hMP := measurePreserving_splicePairEquiv i
    have himage := splicePair_image_cell (ℓ := ℓ) i
    have hchange : (∫ xy in QQ, R (splicePairMap i xy).1 ∂(volume.prod volume)) =
        ∫ xy in QQ, R xy.1 ∂(volume.prod volume) := by
      calc
        _ = ∫ xy in splicePairEquiv i '' QQ, R xy.1 ∂(volume.prod volume) :=
          (hMP.setIntegral_image_emb (splicePairEquiv i).measurableEmbedding
            (fun xy : Space n × Space n => R xy.1) QQ).symm
        _ = _ := by rw [hImage]
    have hfactor : (∫ xy in QQ, R xy.1 ∂(volume.prod volume)) =
      (∫ x in Q, R x ∂volume) * (∫ y in Q, (1 : ℝ) ∂volume) := by
      simpa [QQ, R, smul_eq_mul] using
        (setIntegral_prod_mul (fun x : Space n => R x) (fun _ : Space n => (1 : ℝ)) Q Q)
    have hvol : ∫ y in Q, (1 : ℝ) ∂volume = ℓ ^ n := by
      rw [setIntegral_const]
      simp [Q, cell_volume, Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ ℓ ^ n)]
    have hRbase : ∫ x in Q, R x ∂volume =
        ℓ ^ (p.val - 1) * (ℓ * ∫ x in Q, D x ∂volume) := by
      change ∫ x in Q, ℓ ^ (p.val - 1) *
        (∫ t in I, D (Function.update x i t) ∂volume) ∂volume = _
      rw [integral_const_mul]
      rw [integral_cell_update (m := m) (ℓ := ℓ) (i := i) D hDcont]
    have hleftNonneg : 0 ≤ ∫ xy in QQ, L xy ∂(volume.prod volume) := by
      apply setIntegral_nonneg_of_ae_restrict
      exact ae_of_all _ fun xy => by positivity
    have hderNonneg : 0 ≤ ∫ x in Q, D x ∂volume := by
      apply setIntegral_nonneg_of_ae_restrict
      exact ae_of_all _ fun x => by positivity
    have htotal : (∫ x in Q, (∫ y in Q, L (x, y) ∂volume) ∂volume) ≤
        ℓ ^ (p.val - 1) * ((ℓ ^ n) * (ℓ * ∫ x in Q, D x ∂volume)) := by
      calc
        _ = ∫ xy in QQ, L xy ∂(volume.prod volume) := (setIntegral_prod L hLint).symm
        _ ≤ ∫ xy in QQ, R (splicePairMap i xy).1 ∂(volume.prod volume) := hmono
        _ = _ := by rw [hchange, hfactor, hvol, hRbase]; ring
    have hcoef : ℓ ^ (p.val - 1) * ℓ = ℓ ^ p.val := by
      have hne : p.val - 1 + 1 ≠ 0 := by
        rw [sub_add_cancel]
        exact p.pos.ne'
      rw [← Real.rpow_add_one' hℓ.le hne]
      congr 1 <;> ring
    have hboundCoeff : ℓ ^ (p.val - 1) *
        ((ℓ ^ n) * (ℓ * ∫ x in Q, D x ∂volume)) =
        (ℓ ^ n) * (ℓ ^ p.val) * (∫ x in Q, D x ∂volume) := by
      calc
        _ = (ℓ ^ n) * ((ℓ ^ (p.val - 1) * ℓ) * ∫ x in Q, D x ∂volume) := by ring
        _ = (ℓ ^ n) * (ℓ ^ p.val * ∫ x in Q, D x ∂volume) := by rw [hcoef]
        _ = _ := by ring
    have hleftNestedNonneg :
        0 ≤ ∫ x in Q, (∫ y in Q, L (x, y) ∂volume) ∂volume := by
      rw [(setIntegral_prod L hLint).symm]
      exact hleftNonneg
    have hexpNonneg : 0 ≤ 1 / p.val := one_div_nonneg.mpr p.pos.le
    have hfinal := Real.rpow_le_rpow hleftNestedNonneg htotal hexpNonneg
    have hroot :
        (ℓ ^ (p.val - 1) * ((ℓ ^ n) * (ℓ * ∫ x in Q, D x ∂volume))) ^
          (1 / p.val) = (ℓ ^ n) ^ (1 / p.val) * ℓ *
            (∫ x in Q, D x ∂volume) ^ (1 / p.val) := by
      rw [hboundCoeff]
      rw [Real.mul_rpow (by positivity : 0 ≤ ℓ ^ n * ℓ ^ p.val) hderNonneg]
      rw [Real.mul_rpow (by positivity : 0 ≤ ℓ ^ n) (by positivity : 0 ≤ ℓ ^ p.val)]
      have hpr : p.val * (1 / p.val) = 1 := by field_simp [p.pos.ne']
      rw [← Real.rpow_mul hℓ.le, hpr, Real.rpow_one]
    have hrootFinal := hfinal.trans_eq hroot
    simpa [Q, D, L] using hrootFinal

end PParabolic.FunctionSpaces.Internal.Periodic
